#!/usr/bin/env python3
"""
Independent Finite Sanity Checker, Strict Path-Consistent Manifest/Config/SHA-256 Auditor,
and Negative Tamper Suite for Erdős Problem #635:
  M_t(N) = ceil(N/2) + Theta_t(log N) for fixed real t > 1 (integer t >= 2).

Scope & honesty notice:
  - This script performs FINITE computational checks and manifest-checked
    source-hygiene audits. It does NOT invoke the Lean 4 kernel and does NOT
    prove the asymptotic O_t(log N) theorem.
  - The formal asymptotic proof is verified strictly by running inside lean/:
      lake exe cache get
      lake build Erdos635 Codex635Maximum
      lake env leanchecker --verbose Erdos635 Codex635Maximum
      lake build Erdos635.Codex635Windows
      lake env leanchecker --verbose Erdos635.Codex635Windows
  - For this fixed release, the auditor requires EXACTLY 54 Lean source files
    plus SHA-256 verification of all three Lake configuration files
    (`lean-toolchain`, `lakefile.toml`, `lake-manifest.json`), and explicitly
    reports which manifest snapshot is used as the reference (noting that
    custom user-supplied manifests are not provenance-attested by this script).
  - Finite counts and rational weights use Python `int` and `fractions.Fraction`.
  - Tested on Python 3.14.3 with OR-Tools 9.15.6755 (`pip install ortools`).

Usage:
  python verify_all.py                  # Run finite checks + manifest/config-checked Lean audit
  python verify_all.py --tamper         # Also run 23 negative + 2 positive external-copy tests
  python -O verify_all.py --tamper      # Same under Python -O optimization
  python verify_all.py --no-ortools     # Pure-Python exact solver only (skip CP-SAT)
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import re
import shutil
import sys
import tempfile
from fractions import Fraction
from functools import lru_cache
from pathlib import Path
from typing import Dict, Iterable, List, Optional, Set, Tuple

REPO_DIR = Path(__file__).resolve().parent
DEFAULT_LEAN_PROJECT = REPO_DIR / "lean"
DEFAULT_LEAN_DIR = DEFAULT_LEAN_PROJECT / "Erdos635"
DEFAULT_ROOT_LEAN = DEFAULT_LEAN_PROJECT / "Erdos635.lean"
DEFAULT_MANIFEST_PATH = REPO_DIR / "lean_manifest.json"
RELEASE_MANIFEST_SHA256 = "9cc882bbfb21363ec9af4b205313f0d81f14bbda91903fee4dcc411036582502"

FIXED_RELEASE_LEAN_FILE_COUNT = 54
REQUIRED_CONFIG_FILES = ("lean-toolchain", "lakefile.toml", "lake-manifest.json")
HEX64_RE = re.compile(r"^[0-9a-f]{64}$")


# ==============================================================================
# 1. Exact pure-int problem definitions (zero floats, zero asserts)
# ==============================================================================

def is_valid_set(t: int, N: int, A: Iterable[int]) -> Tuple[bool, str]:
    """Verify A ⊆ {1, ..., N} and ∀ a < b in A, b - a >= t => (b - a) ∤ b."""
    if not isinstance(t, int) or isinstance(t, bool) or t < 1:
        return False, f"invalid threshold t={t}"
    if not isinstance(N, int) or isinstance(N, bool) or N < 0:
        return False, f"invalid N={N}"
    elems = sorted(set(A))
    for x in elems:
        if not isinstance(x, int) or isinstance(x, bool) or x < 1 or x > N:
            return False, f"element {x} out of range [1, {N}]"
    n = len(elems)
    for i in range(n):
        a = elems[i]
        for j in range(i + 1, n):
            b = elems[j]
            d = b - a
            if d >= t and b % d == 0:
                return False, f"divisor conflict: a={a}, b={b}, b-a={d} >= {t}, {d} | {b}"
    return True, "OK"


def is_adj(t: int, a: int, b: int) -> bool:
    if a == b:
        return False
    lo, hi = (a, b) if a < b else (b, a)
    d = hi - lo
    return d >= t and (hi % d == 0)


def erdos_lower_set(N: int) -> List[int]:
    """All odd integers in [1, N] union {2^(2k+1) <= N}."""
    s = list(range(1, N + 1, 2))
    p = 2
    while p <= N:
        s.append(p)
        p *= 4
    return sorted(s)


def exact_bit_log2(N: int) -> int:
    if N < 1:
        raise ValueError(f"exact_bit_log2 requires N >= 1, got {N}")
    return N.bit_length() - 1


def two_part(n: int) -> int:
    if n <= 0:
        raise ValueError(f"two_part requires n > 0, got {n}")
    return n & (-n)


def odd_part(n: int) -> int:
    if n <= 0:
        raise ValueError(f"odd_part requires n > 0, got {n}")
    return n // two_part(n)


def exact_int_log2_surrogate(p: int, scale: int = 1000) -> int:
    """Pure integer surrogate floor(scale * log_2(p)) = bit_length(p^scale) - 1."""
    if p < 2:
        raise ValueError(f"prime p must be >= 2, got {p}")
    return (p ** scale).bit_length() - 1


# ==============================================================================
# 2. Exact fractional weight certificate checker (pure Fraction, zero floats)
# ==============================================================================

def verify_weight_certificate(
    t: int,
    N: int,
    A: Set[int],
    weights: Dict[Tuple[int, int], Fraction],
) -> Tuple[bool, str, Fraction]:
    ok, msg = is_valid_set(t, N, A)
    if not ok:
        return False, f"invalid set A: {msg}", Fraction(0)

    S = sorted(x for x in A if x % 2 == 0)
    S_set = set(S)
    odd_slots = set(range(1, N + 1, 2))

    slot_load: Dict[int, Fraction] = {z: Fraction(0) for z in odd_slots}
    sender_out: Dict[int, Fraction] = {x: Fraction(0) for x in S}

    for (x, z), w in weights.items():
        if not isinstance(w, Fraction):
            return False, f"non-Fraction weight at ({x}, {z})", Fraction(0)
        if w < 0:
            return False, f"negative weight {w} at ({x}, {z})", Fraction(0)
        if w == 0:
            continue
        if x not in S_set:
            return False, f"sender {x} not in S", Fraction(0)
        if z not in odd_slots:
            return False, f"slot {z} not in oddIcc({N})", Fraction(0)
        if not is_adj(t, x, z):
            return False, f"non-adjacent support ({x}, {z}) for t={t}", Fraction(0)
        slot_load[z] += w
        sender_out[x] += w

    for z, load in slot_load.items():
        if load > 1:
            return False, f"slot {z} capacity exceeded: {load} > 1", Fraction(0)

    shortfall = sum((max(Fraction(0), Fraction(1) - sender_out[x]) for x in S), Fraction(0))
    rhs = Fraction((N + 1) // 2) + shortfall
    if Fraction(len(A)) > rhs:
        return False, f"master inequality violated: |A|={len(A)} > {rhs}", shortfall
    return True, "OK", shortfall


def rational_surrogate_weights(t: int, N: int, S: List[int]) -> Dict[Tuple[int, int], Fraction]:
    spf = list(range(N + 1))
    for i in range(2, math.isqrt(N) + 1):
        if spf[i] == i:
            for j in range(i * i, N + 1, i):
                if spf[j] == j:
                    spf[j] = i

    prime_weight_cache: Dict[int, int] = {}

    def odd_prime_power_divisors(n: int) -> List[Tuple[int, int]]:
        res: List[Tuple[int, int]] = []
        x = odd_part(n)
        while x > 1:
            p = spf[x]
            q = 1
            while x % p == 0:
                x //= p
                q *= p
                if q >= t:
                    res.append((q, p))
        return res

    S_set = set(S)
    weights: Dict[Tuple[int, int], Fraction] = {}
    for z in range(1, N + 1, 2):
        divs = odd_prime_power_divisors(z)
        if not divs:
            continue
        total_num = 0
        entries: List[Tuple[int, int]] = []
        for d, p in divs:
            num_p = prime_weight_cache.get(p)
            if num_p is None:
                num_p = exact_int_log2_surrogate(p)
                prime_weight_cache[p] = num_p
            total_num += num_p
            entries.append((d, num_p))
        if total_num == 0:
            continue
        for d, num_p in entries:
            w = Fraction(num_p, total_num)
            for cand in (z - d, z + d):
                if 1 <= cand <= N and cand in S_set and is_adj(t, cand, z):
                    weights[(cand, z)] = weights.get((cand, z), Fraction(0)) + w
    return weights


# ==============================================================================
# 3. Two independent exact solvers for finite M_t(N)
# ==============================================================================

def exact_max_prefix_branch_and_bound(t: int, N_max: int) -> List[Tuple[int, List[int]]]:
    adj = [0] * N_max
    for d in range(t, N_max // 2 + 1):
        for a in range(d, N_max - d + 1, d):
            j, k = a - 1, a + d - 1
            adj[j] |= 1 << k
            adj[k] |= 1 << j

    for i in range(1, N_max + 1):
        mask = adj[i - 1]
        for j in range(1, N_max + 1):
            has_edge = bool(mask & (1 << (j - 1)))
            expected_edge = is_adj(t, i, j)
            if has_edge != expected_edge:
                raise RuntimeError(f"Adjacency mismatch at t={t}, ({i}, {j})")

    @lru_cache(maxsize=None)
    def solve(mask: int) -> Tuple[int, int]:
        if mask == 0:
            return 0, 0
        best_deg = -1
        chosen = 0
        todo = mask
        while todo:
            bit = todo & -todo
            todo ^= bit
            idx = bit.bit_length() - 1
            nb = adj[idx] & mask
            deg = nb.bit_count()
            if deg < 2:
                sz, wm = solve(mask ^ (bit | nb))
                return sz + 1, wm | bit
            if deg > best_deg:
                best_deg = deg
                chosen = idx
        bit = 1 << chosen
        rest = mask ^ bit
        sz_excl, wm_excl = solve(rest)
        sz_incl, wm_incl = solve(rest & ~adj[chosen])
        if sz_incl + 1 >= sz_excl:
            return sz_incl + 1, wm_incl | bit
        return sz_excl, wm_excl

    results: List[Tuple[int, List[int]]] = []
    for n in range(N_max + 1):
        sz, wm = solve((1 << n) - 1)
        witness = [i + 1 for i in range(n) if (wm >> i) & 1]
        if len(witness) != sz:
            raise RuntimeError(f"Witness length mismatch at t={t}, N={n}")
        ok, msg = is_valid_set(t, n, witness)
        if not ok:
            raise RuntimeError(f"Branch-and-bound witness invalid for t={t}, N={n}: {msg}")
        results.append((sz, witness))
    return results


def exact_max_card_cpsat(t: int, N: int) -> Tuple[int, List[int]]:
    from ortools.sat.python import cp_model

    model = cp_model.CpModel()
    x = {i: model.NewBoolVar(f"x_{i}") for i in range(1, N + 1)}
    for b in range(1, N + 1):
        for d in range(t, b):
            if b % d == 0:
                a = b - d
                model.Add(x[a] + x[b] <= 1)
    model.Maximize(sum(x.values()))
    solver = cp_model.CpSolver()
    solver.parameters.num_search_workers = 4
    status = solver.Solve(model)
    if status != cp_model.OPTIMAL:
        raise RuntimeError(f"CP-SAT not optimal for t={t}, N={N}: status={status}")
    witness = [i for i in range(1, N + 1) if solver.Value(x[i]) == 1]
    ok, msg = is_valid_set(t, N, witness)
    if not ok:
        raise RuntimeError(f"CP-SAT witness invalid for t={t}, N={N}: {msg}")
    return len(witness), witness


# ==============================================================================
# 4. Strict Fixed-Release Manifest, Lake Config, Path-Consistency & Lexical Audit
# ==============================================================================

FORBIDDEN_PATTERNS = [
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("axiom_decl", re.compile(r"(?m)^\s*(?:private\s+|protected\s+)?axiom\b")),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("unsafe", re.compile(r"\bunsafe\b")),
    ("implemented_by", re.compile(r"\bimplemented_by\b")),
    ("sorryAx", re.compile(r"\bsorryAx\b")),
    ("partial_def", re.compile(r"\bpartial\s+def\b")),
    ("extern_attr", re.compile(r"@\[[^\]]*\bextern\b")),
    ("run_tac", re.compile(r"\brun_tac\b")),
    ("run_elab", re.compile(r"\brun_elab\b")),
    ("trustCompiler", re.compile(r"\btrustCompiler\b")),
    ("ofReduceBool", re.compile(r"\bofReduceBool\b")),
    ("ofReduceNat", re.compile(r"\bofReduceNat\b")),
    ("bv_decide", re.compile(r"\bbv_decide\b")),
    ("opaque_decl", re.compile(r"(?m)^\s*(?:private\s+|protected\s+)?opaque\b")),
]


def strip_lean_comments_and_strings(src: str) -> str:
    out: List[str] = []
    i = 0
    n = len(src)
    depth = 0
    in_str = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                i += 2
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                i += 1
        elif in_str:
            if ch == "\\" and i + 1 < n:
                i += 2
            elif ch == '"':
                in_str = False
                i += 1
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                i += 1
        else:
            if ch == "/" and nxt == "-":
                depth = 1
                i += 2
            elif ch == "-" and nxt == "-":
                while i < n and src[i] != "\n":
                    i += 1
            elif ch == '"':
                in_str = True
                i += 1
            else:
                out.append(ch)
                i += 1
    return "".join(out)


def audit_lean_source(path: Path) -> List[Tuple[str, int, str]]:
    raw = path.read_text(encoding="utf-8")
    cleaned = strip_lean_comments_and_strings(raw)
    violations: List[Tuple[str, int, str]] = []
    for lineno, line in enumerate(cleaned.splitlines(), 1):
        if re.match(r"^\s*#print\s+axioms\b", line):
            continue
        for name, pat in FORBIDDEN_PATTERNS:
            if pat.search(line):
                violations.append((name, lineno, line.strip()))
    return violations


def resolve_lean_paths(
    lean_dir: Optional[Path],
    root_file: Optional[Path],
) -> Tuple[bool, str, Optional[Path], Optional[Path], Optional[Path]]:
    if lean_dir is None and root_file is None:
        ld = DEFAULT_LEAN_DIR.resolve(strict=False)
        rf = DEFAULT_ROOT_LEAN.resolve(strict=False)
    elif lean_dir is not None and root_file is None:
        ld = lean_dir.resolve(strict=False)
        if ld.name != "Erdos635":
            return (
                False,
                f"--lean-dir must name an 'Erdos635' directory, got '{ld.name}' ({ld})",
                None,
                ld,
                None,
            )
        rf = (ld.parent / "Erdos635.lean").resolve(strict=False)
    elif lean_dir is None and root_file is not None:
        rf = root_file.resolve(strict=False)
        if rf.name != "Erdos635.lean":
            return (
                False,
                f"--root-lean must name 'Erdos635.lean', got '{rf.name}' ({rf})",
                None,
                None,
                rf,
            )
        ld = (rf.parent / "Erdos635").resolve(strict=False)
    else:
        ld = lean_dir.resolve(strict=False)
        rf = root_file.resolve(strict=False)
        if ld.name != "Erdos635":
            return (
                False,
                f"--lean-dir must name an 'Erdos635' directory, got '{ld.name}' ({ld})",
                None,
                ld,
                rf,
            )
        if rf.name != "Erdos635.lean":
            return (
                False,
                f"--root-lean must name 'Erdos635.lean', got '{rf.name}' ({rf})",
                None,
                ld,
                rf,
            )
        if ld.parent != rf.parent:
            return (
                False,
                f"incompatible Lean paths from different roots: --lean-dir parent={ld.parent} "
                f"!= --root-lean parent={rf.parent}",
                None,
                ld,
                rf,
            )

    project_root = ld.parent
    if rf.parent != project_root:
        return (
            False,
            f"resolved paths diverge after symlink resolution: {ld.parent} != {rf.parent}",
            None,
            ld,
            rf,
        )
    return True, "OK", project_root, ld, rf


def describe_manifest_reference(manifest_path: Path) -> str:
    """Explicitly report which manifest snapshot is used as the reference."""
    res_m = manifest_path.resolve(strict=False)
    res_def = DEFAULT_MANIFEST_PATH.resolve(strict=False)
    m_sha = hashlib.sha256(res_m.read_bytes()).hexdigest() if res_m.exists() and res_m.is_file() else "MISSING"
    if res_m == res_def:
        if m_sha != RELEASE_MANIFEST_SHA256:
            return f"UNVERIFIED default release manifest ({res_m}, sha256={m_sha})"
        return f"TRUSTED default release manifest ({res_m}, sha256={m_sha})"
    def_note = ""
    if res_def.exists() and res_def.is_file():
        def_sha = hashlib.sha256(res_def.read_bytes()).hexdigest()
        if m_sha == def_sha:
            def_note = f"; bytes match default release manifest ({res_def})"
        else:
            def_note = (
                f"; DIFFERS from default release manifest ({res_def}, sha256={def_sha[:16]}...) "
                f"- custom manifest provenance is NOT attested by this script"
            )
    else:
        def_note = "; custom manifest provenance is NOT attested by this script"
    return f"CUSTOM user-supplied manifest ({res_m}, sha256={m_sha}{def_note})"


def audit_all_lean_files(
    lean_dir: Optional[Path] = None,
    root_file: Optional[Path] = None,
    manifest_path: Optional[Path] = DEFAULT_MANIFEST_PATH,
) -> Tuple[bool, str, int, Optional[Path], str]:
    """
    Fail-closed fixed-release Lean & Lake-config integrity and lexical audit:
      - Resolves --lean-dir and --root-lean to one consistent project root.
      - Requires EXACTLY 54 Lean files (FIXED_RELEASE_LEAN_FILE_COUNT == 54) in both
        the manifest and the discovered tree.
      - Verifies SHA-256 of ALL 3 Lake config files (`lean-toolchain`, `lakefile.toml`,
        `lake-manifest.json`) against `manifest["config_files"]`.
      - Verifies SHA-256 and comment-stripped forbidden-token scan of all 54 Lean files.
    Returns: (ok, message, verified_file_count, verified_project_root, manifest_reference_desc).
    """
    manifest_desc = (
        describe_manifest_reference(manifest_path)
        if manifest_path is not None
        else "NONE (missing manifest)"
    )

    ok_res, msg_res, project_root, ld, rf = resolve_lean_paths(lean_dir, root_file)
    if not ok_res or project_root is None or ld is None or rf is None:
        return False, msg_res, 0, project_root, manifest_desc

    if not ld.exists() or not ld.is_dir():
        return False, f"lean_dir does not exist or is not a directory: {ld}", 0, project_root, manifest_desc
    if not rf.exists() or not rf.is_file():
        return False, f"root_file does not exist or is not a file: {rf}", 0, project_root, manifest_desc

    max_lean = project_root / "Codex635Maximum.lean"
    if not max_lean.exists() or not max_lean.is_file():
        return False, f"missing required file: {max_lean}", 0, project_root, manifest_desc

    if manifest_path is None or not manifest_path.exists() or not manifest_path.is_file():
        return False, f"missing required Lean manifest: {manifest_path}", 0, project_root, manifest_desc

    try:
        raw = manifest_path.read_bytes()
        if (manifest_path.resolve() == DEFAULT_MANIFEST_PATH.resolve()
                and hashlib.sha256(raw).hexdigest() != RELEASE_MANIFEST_SHA256):
            return False, "default manifest SHA-256 mismatch", 0, project_root, manifest_desc
        manifest = json.loads(raw.decode("utf-8"))
    except Exception as exc:
        return False, f"failed to parse manifest {manifest_path}: {exc}", 0, project_root, manifest_desc

    if not isinstance(manifest, dict):
        return False, "manifest root must be a JSON object", 0, project_root, manifest_desc

    expected_files = manifest.get("files")
    expected_count = manifest.get("expected_file_count")
    if not isinstance(expected_files, dict) or len(expected_files) == 0:
        return False, "manifest contains no expected files", 0, project_root, manifest_desc
    if not isinstance(expected_count, int) or isinstance(expected_count, bool):
        return False, f"manifest expected_file_count must be int, got {expected_count!r}", 0, project_root, manifest_desc
    if expected_count != len(expected_files):
        return (
            False,
            f"manifest expected_file_count={expected_count} != len(files)={len(expected_files)}",
            0,
            project_root,
            manifest_desc,
        )
    # Fixed-release invariant: strictly 54 Lean source files (rejects 55-file custom manifests!)
    if expected_count != FIXED_RELEASE_LEAN_FILE_COUNT:
        return (
            False,
            f"fixed release requires exactly {FIXED_RELEASE_LEAN_FILE_COUNT} Lean files, "
            f"manifest specifies {expected_count}",
            0,
            project_root,
            manifest_desc,
        )
    for k, v in expected_files.items():
        if not isinstance(k, str) or not isinstance(v, str) or not HEX64_RE.match(v):
            return False, f"malformed manifest Lean file entry for {k!r}", 0, project_root, manifest_desc

    # Require SHA-256 digests for all 3 Lake config files (`lean-toolchain`, `lakefile.toml`, `lake-manifest.json`)
    config_files = manifest.get("config_files")
    if not isinstance(config_files, dict):
        return (
            False,
            "manifest missing required `config_files` SHA-256 map (lean-toolchain, lakefile.toml, lake-manifest.json)",
            0,
            project_root,
            manifest_desc,
        )
    if set(config_files.keys()) != set(REQUIRED_CONFIG_FILES):
        return (
            False,
            f"manifest config_files keys {sorted(config_files.keys())} != required {list(REQUIRED_CONFIG_FILES)}",
            0,
            project_root,
            manifest_desc,
        )
    for cfg_name in REQUIRED_CONFIG_FILES:
        exp_cfg_sha = config_files.get(cfg_name)
        if not isinstance(exp_cfg_sha, str) or not HEX64_RE.match(exp_cfg_sha):
            return False, f"malformed SHA-256 in config_files for {cfg_name}", 0, project_root, manifest_desc
        cfg_path = project_root / cfg_name
        if not cfg_path.exists() or not cfg_path.is_file():
            return False, f"missing required Lake config file: {cfg_path}", 0, project_root, manifest_desc
        actual_cfg_sha = hashlib.sha256(cfg_path.read_bytes()).hexdigest()
        if actual_cfg_sha != exp_cfg_sha:
            return (
                False,
                f"Lake config SHA-256 mismatch for {cfg_name}: expected {exp_cfg_sha[:12]}..., "
                f"got {actual_cfg_sha[:12]}...",
                0,
                project_root,
                manifest_desc,
            )

    # Also validate lakefile.toml / lake-manifest.json package name & toolchain text consistency
    try:
        lf_text = (project_root / "lakefile.toml").read_text(encoding="utf-8")
        m_name = re.search(r'(?m)^name\s*=\s*"([^"]+)"', lf_text)
        lm_json = json.loads((project_root / "lake-manifest.json").read_text(encoding="utf-8"))
        tc_text = (project_root / "lean-toolchain").read_text(encoding="utf-8").strip()
    except Exception as exc:
        return False, f"failed reading Lake config in {project_root}: {exc}", 0, project_root, manifest_desc
    expected_pkg = manifest.get("package_name", "erdos_635")
    expected_tc = manifest.get("lean_toolchain")
    if not m_name or m_name.group(1) != expected_pkg or lm_json.get("name") != expected_pkg:
        return (
            False,
            f"Lake package name mismatch: lakefile={m_name.group(1) if m_name else None}, "
            f"lake-manifest={lm_json.get('name')}, expected={expected_pkg}",
            0,
            project_root,
            manifest_desc,
        )
    if expected_tc and tc_text != expected_tc:
        return False, f"lean-toolchain mismatch: {tc_text!r} != {expected_tc!r}", 0, project_root, manifest_desc

    # Discover all .lean files under project_root (excluding .lake)
    discovered = sorted(
        p.relative_to(project_root).as_posix()
        for p in project_root.rglob("*.lean")
        if ".lake" not in p.parts
    )
    if not discovered:
        return False, f"0 .lean files found under {project_root}", 0, project_root, manifest_desc

    expected_set = set(expected_files.keys())
    discovered_set = set(discovered)
    if discovered_set != expected_set:
        missing = sorted(expected_set - discovered_set)
        extra = sorted(discovered_set - expected_set)
        return (
            False,
            f"Lean file set mismatch in {project_root} (expected {len(expected_set)}, "
            f"found {len(discovered_set)}; missing={missing[:5]}, extra={extra[:5]})",
            0,
            project_root,
            manifest_desc,
        )

    all_violations: List[Tuple[str, str, int, str]] = []
    for rel_posix, expected_sha in sorted(expected_files.items()):
        fpath = project_root / Path(rel_posix)
        try:
            raw_bytes = fpath.read_bytes()
        except Exception as exc:
            return False, f"unreadable file {rel_posix}: {exc}", 0, project_root, manifest_desc
        if len(raw_bytes) == 0:
            return False, f"empty Lean source file: {rel_posix}", 0, project_root, manifest_desc
        try:
            v = audit_lean_source(fpath)
        except Exception as exc:
            return False, f"UTF-8/lexical audit error on {rel_posix}: {exc}", 0, project_root, manifest_desc
        for name, ln, txt in v:
            all_violations.append((rel_posix, name, ln, txt))
        actual_sha = hashlib.sha256(raw_bytes).hexdigest()
        if actual_sha != expected_sha:
            if all_violations:
                return (
                    False,
                    f"FORBIDDEN TOKENS AND SHA-256 MISMATCH in {rel_posix}: {all_violations[:5]}",
                    0,
                    project_root,
                    manifest_desc,
                )
            return (
                False,
                f"SHA-256 mismatch for {rel_posix}: expected {expected_sha[:12]}..., got {actual_sha[:12]}...",
                0,
                project_root,
                manifest_desc,
            )

    if all_violations:
        return False, f"FORBIDDEN TOKENS FOUND: {all_violations[:10]}", 0, project_root, manifest_desc
    return (
        True,
        f"OK (single-root path consistency + 3 Lake config SHA-256 + exact {len(expected_files)}-file manifest + SHA-256 + lexical scan clean)",
        len(expected_files),
        project_root,
        manifest_desc,
    )


# ==============================================================================
# 5. Core finite mathematical verification (pure int/Fraction, zero asserts)
# ==============================================================================

def verify_core_lemmas(use_ortools: bool = True) -> Tuple[bool, str]:
    for N in (100, 1000, 100000):
        intervals = []
        for a in range(1, 15):
            A = 2 ** a
            lo = Fraction(A - 1, A + 1) * N
            hi = Fraction(A - 1, A) * N
            intervals.append((A, lo, hi))
        for i in range(len(intervals)):
            for j in range(i + 1, len(intervals)):
                A1, _, hi1 = intervals[i]
                A2, lo2, _ = intervals[j]
                if not (hi1 <= lo2):
                    return False, f"I_{A1} and I_{A2} overlap for N={N}"

    checked_prefixes = 0
    for t in (2, 3, 4, 5, 10):
        prefix: List[int] = []
        for N in range(1, 1001):
            in_set = (N % 2 == 1) or ((N & (N - 1)) == 0 and (N.bit_length() % 2 == 0))
            if in_set:
                for a in prefix:
                    d = N - a
                    if d >= t and N % d == 0:
                        return False, f"erdosLowerSet({N}) invalid for t={t}: {a}, {N}"
                prefix.append(N)
            expected_card = (N + 1) // 2 + (N.bit_length() // 2)
            if len(prefix) != expected_card:
                return False, f"erdosLowerSet({N}) card {len(prefix)} != {expected_card}"
            checked_prefixes += 1
        if prefix != erdos_lower_set(1000):
            return False, f"prefix mismatch with erdos_lower_set(1000) for t={t}"

    targets = [(1, 40, 20), (2, 80, 43), (3, 60, 33), (4, 60, 35)]
    total_instances = 0
    cpsat_checked = 0
    witness_cache: Dict[Tuple[int, int], List[int]] = {}

    for t, N_max, expected_final in targets:
        bb_table = exact_max_prefix_branch_and_bound(t, N_max)
        if bb_table[N_max][0] != expected_final:
            return False, f"M_{t}({N_max}) = {bb_table[N_max][0]} != {expected_final}"
        for N in range(1, N_max + 1):
            bb_opt, bb_wit = bb_table[N]
            if t == 1 and bb_opt != (N + 1) // 2:
                return False, f"M_1({N}) = {bb_opt} != {(N + 1) // 2}"
            if t == 2 and bb_opt != (N + 1) // 2 + (N.bit_length() // 2):
                return False, f"M_2({N}) = {bb_opt} != erdos_lower_set({N})"
            if use_ortools:
                cp_opt, cp_wit = exact_max_card_cpsat(t, N)
                if cp_opt != bb_opt:
                    return False, f"Solver disagreement at t={t}, N={N}: BB={bb_opt} vs CP-SAT={cp_opt}"
                cpsat_checked += 1
                witness_cache[(t, N)] = cp_wit
            else:
                witness_cache[(t, N)] = bb_wit
            total_instances += 1

    for t in (2, 3, 4):
        for N in (20, 40, 54, 60):
            wit = witness_cache[(t, N)]
            A = set(wit)
            S = [x for x in wit if x % 2 == 0]
            W = rational_surrogate_weights(t, N, S)
            ok, msg, _ = verify_weight_certificate(t, N, A, W)
            if not ok:
                return False, f"Weight certificate failed for t={t}, N={N}: {msg}"

    for N, S_list in (
        (54, [24, 42, 50, 54]),
        (132, [24, 42, 54, 90, 102, 124, 132]),
        (602, [24, 42, 54, 90, 102, 186, 198, 344, 378, 390, 508, 602]),
    ):
        ok, msg = is_valid_set(2, N, S_list)
        if not ok:
            return False, f"Stress-test S for N={N} failed validity: {msg}"
        W = rational_surrogate_weights(2, N, S_list)
        ok, msg, _ = verify_weight_certificate(2, N, set(S_list), W)
        if not ok:
            return False, f"Stress-test weight certificate N={N} failed: {msg}"

    solver_note = (
        f"BB + CP-SAT agreed on {cpsat_checked}/{total_instances}"
        if use_ortools
        else f"BB only ({total_instances})"
    )
    return (
        True,
        f"OK ({checked_prefixes} lower prefixes, {solver_note} exact extrema [20, 43, 33, 35], pure-int Fraction weights)",
    )


# ==============================================================================
# 6. Mandatory Tamper Suite (23 negative + 2 positive external-copy tests)
# ==============================================================================

def run_tamper_tests(
    verified_project_root: Path,
    manifest_path: Path,
) -> Tuple[bool, List[Tuple[str, bool, str]]]:
    results: List[Tuple[str, bool, str]] = []

    # T01..T07: Mathematical & fractional weight corruptions
    ok, msg = is_valid_set(2, 64, set(erdos_lower_set(64)) | {4})
    results.append(("T01_add_even_pow2", not ok, msg))

    ok, msg = is_valid_set(1, 30, set(range(1, 31, 2)) | {2})
    results.append(("T02_t1_add_even", not ok, msg))

    ok, msg = is_valid_set(3, 50, set(erdos_lower_set(50)) | {12})
    results.append(("T03_t3_divisor_conflict", not ok, msg))

    ok, msg = is_valid_set(2, 20, set(erdos_lower_set(20)) | {21})
    results.append(("T04_out_of_range", not ok, msg))

    A5 = {1, 5, 7, 11, 12}
    ok, msg, _ = verify_weight_certificate(2, 12, A5, {(12, 9): Fraction(1001, 1000)})
    results.append(("T05_slot_capacity_exceeded", not ok, msg))

    ok, msg, _ = verify_weight_certificate(2, 12, A5, {(12, 7): Fraction(1, 2)})
    results.append(("T06_non_adjacent_support", not ok, msg))

    ok, msg, _ = verify_weight_certificate(2, 12, A5, {(12, 9): Fraction(-1, 10)})
    results.append(("T07_negative_weight", not ok, msg))

    with tempfile.TemporaryDirectory() as td:
        tmp = Path(td)

        # T08..T09: Lexical detector checks
        p = tmp / "FakeSorry.lean"
        p.write_text("theorem fake : True := by\n  sorry\n", encoding="utf-8")
        v = audit_lean_source(p)
        results.append(("T08_lean_sorry_detected", len(v) > 0, str(v)))

        p2 = tmp / "FakeAxiom.lean"
        p2.write_text("axiom cheat : False\ntheorem bad : 1 = 1 := by native_decide\n", encoding="utf-8")
        v2 = audit_lean_source(p2)
        results.append(("T09_lean_axiom_native_decide_detected", len(v2) >= 2, str(v2)))

        # T10: Nonexistent directory rejected
        missing_dir = tmp / "does_not_exist" / "Erdos635"
        ok10, msg10, n10, _, _ = audit_all_lean_files(missing_dir, None, manifest_path)
        results.append(("T10_nonexistent_lean_dir_rejected", (not ok10) and n10 == 0, msg10))

        # T11: Empty existing folders rejected
        real_empty = tmp / "empty_folder"
        real_empty.mkdir()
        ok11a, msg11a, n11a, _, _ = audit_all_lean_files(real_empty, None, manifest_path)
        empty_named = tmp / "empty_copy" / "Erdos635"
        empty_named.mkdir(parents=True)
        ok11b, msg11b, n11b, _, _ = audit_all_lean_files(empty_named, None, manifest_path)
        results.append(
            (
                "T11_empty_existing_dirs_rejected",
                (not ok11a) and n11a == 0 and (not ok11b) and n11b == 0,
                f"empty_folder={msg11a}; empty_copy/Erdos635={msg11b}",
            )
        )

        # Clean external copies
        ext = tmp / "ext_clean_lean"
        shutil.copytree(verified_project_root, ext, ignore=shutil.ignore_patterns(".lake"))
        ext2 = tmp / "ext_second_lean"
        shutil.copytree(verified_project_root, ext2, ignore=shutil.ignore_patterns(".lake"))

        # T12: Incompatible paths
        ok12, msg12, _, _, _ = audit_all_lean_files(ext / "Erdos635", ext2 / "Erdos635.lean", manifest_path)
        results.append(("T12_incompatible_paths_rejected", not ok12, msg12))

        # T13: Wrong root filename
        wrong_root = ext2 / "WrongRoot.lean"
        shutil.copy2(ext2 / "Erdos635.lean", wrong_root)
        ok13, msg13, _, _, _ = audit_all_lean_files(None, wrong_root, manifest_path)
        results.append(("T13_wrong_root_filename_rejected", not ok13, msg13))
        wrong_root.unlink()

        # T14: Missing file
        iso_miss = tmp / "iso_missing"
        shutil.copytree(verified_project_root, iso_miss, ignore=shutil.ignore_patterns(".lake"))
        (iso_miss / "Erdos635" / "Basic.lean").unlink()
        ok14, msg14, _, _, _ = audit_all_lean_files(iso_miss / "Erdos635", None, manifest_path)
        results.append(("T14_missing_file_rejected", not ok14, msg14))

        # T15: Empty (0-byte) Lean file
        iso_emptyf = tmp / "iso_empty_file"
        shutil.copytree(verified_project_root, iso_emptyf, ignore=shutil.ignore_patterns(".lake"))
        (iso_emptyf / "Erdos635" / "Basic.lean").write_bytes(b"")
        ok15, msg15, _, _, _ = audit_all_lean_files(iso_emptyf / "Erdos635", None, manifest_path)
        results.append(("T15_empty_lean_file_rejected", not ok15, msg15))

        # T16: Modified Lean file (SHA-256 mismatch)
        iso_mod = tmp / "iso_modified"
        shutil.copytree(verified_project_root, iso_mod, ignore=shutil.ignore_patterns(".lake"))
        basic_p = iso_mod / "Erdos635" / "Basic.lean"
        basic_p.write_bytes(basic_p.read_bytes() + b"\n-- tampered byte\n")
        ok16, msg16, _, _, _ = audit_all_lean_files(iso_mod / "Erdos635", None, manifest_path)
        results.append(("T16_modified_file_sha256_rejected", not ok16, msg16))

        # T17: Unexpected extra .lean file
        iso_extra = tmp / "iso_extra"
        shutil.copytree(verified_project_root, iso_extra, ignore=shutil.ignore_patterns(".lake"))
        (iso_extra / "Erdos635" / "UnexpectedExtra.lean").write_text("theorem t : True := trivial\n", encoding="utf-8")
        ok17, msg17, _, _, _ = audit_all_lean_files(iso_extra / "Erdos635", None, manifest_path)
        results.append(("T17_extra_lean_file_rejected", not ok17, msg17))

        # T18: Corrupted JSON manifest & empty manifest
        bad_json = tmp / "corrupt_manifest.json"
        bad_json.write_text("{broken json!!!", encoding="utf-8")
        ok18a, msg18a, _, _, _ = audit_all_lean_files(ext / "Erdos635", None, bad_json)
        empty_json = tmp / "empty_manifest.json"
        empty_json.write_text(json.dumps({"expected_file_count": 0, "files": {}}), encoding="utf-8")
        ok18b, msg18b, _, _, _ = audit_all_lean_files(ext / "Erdos635", None, empty_json)
        results.append(
            (
                "T18_corrupted_and_empty_manifest_rejected",
                (not ok18a) and (not ok18b),
                f"corrupt={msg18a}; empty={msg18b}",
            )
        )

        # T19: Foreign copy with `sorry` passed via --lean-dir alone
        iso_sorry = tmp / "iso_foreign_sorry"
        shutil.copytree(verified_project_root, iso_sorry, ignore=shutil.ignore_patterns(".lake"))
        bs = iso_sorry / "Erdos635" / "Basic.lean"
        bs.write_text(bs.read_text(encoding="utf-8") + "\ntheorem injected_cheat : False := by sorry\n", encoding="utf-8")
        ok19, msg19, _, root19, _ = audit_all_lean_files(iso_sorry / "Erdos635", None, manifest_path)
        results.append(
            (
                "T19_foreign_copy_with_sorry_rejected",
                (not ok19) and (root19 == iso_sorry.resolve()) and ("sorry" in msg19),
                f"root={root19}; {msg19}",
            )
        )

        # T20: Altered lean-toolchain in isolated copy MUST fail!
        iso_tc = tmp / "iso_toolchain"
        shutil.copytree(verified_project_root, iso_tc, ignore=shutil.ignore_patterns(".lake"))
        (iso_tc / "lean-toolchain").write_text("leanprover/lean4:v4.34.0\n", encoding="utf-8")
        ok20, msg20, _, _, _ = audit_all_lean_files(iso_tc / "Erdos635", None, manifest_path)
        results.append(("T20_altered_lean_toolchain_rejected", not ok20, msg20))

        # T21: Altered lakefile.toml in isolated copy MUST fail!
        iso_lf = tmp / "iso_lakefile"
        shutil.copytree(verified_project_root, iso_lf, ignore=shutil.ignore_patterns(".lake"))
        lf_p = iso_lf / "lakefile.toml"
        lf_p.write_text(lf_p.read_text(encoding="utf-8").replace("autoImplicit = false", "autoImplicit = true"), encoding="utf-8")
        ok21, msg21, _, _, _ = audit_all_lean_files(iso_lf / "Erdos635", None, manifest_path)
        results.append(("T21_altered_lakefile_toml_rejected", not ok21, msg21))

        # T22: Altered Mathlib rev in lake-manifest.json MUST fail!
        iso_ml = tmp / "iso_mathlib_rev"
        shutil.copytree(verified_project_root, iso_ml, ignore=shutil.ignore_patterns(".lake"))
        lm_p = iso_ml / "lake-manifest.json"
        lm_data = json.loads(lm_p.read_text(encoding="utf-8"))
        for pkg in lm_data.get("packages", []):
            if pkg.get("name") == "mathlib":
                pkg["rev"] = "0" * 40
        lm_p.write_text(json.dumps(lm_data, indent=2) + "\n", encoding="utf-8")
        ok22, msg22, _, _, _ = audit_all_lean_files(iso_ml / "Erdos635", None, manifest_path)
        results.append(("T22_altered_mathlib_rev_rejected", not ok22, msg22))

        # T23: Consistent custom 55-file copy + 55-file custom manifest MUST fail fixed-release 54 check!
        iso_55 = tmp / "iso_55_files"
        shutil.copytree(verified_project_root, iso_55, ignore=shutil.ignore_patterns(".lake"))
        extra55 = iso_55 / "Erdos635" / "Extra55.lean"
        extra55.write_text("theorem extra55 : True := trivial\n", encoding="utf-8")
        m55_obj = json.loads(manifest_path.read_text(encoding="utf-8"))
        m55_obj["files"]["Erdos635/Extra55.lean"] = hashlib.sha256(extra55.read_bytes()).hexdigest()
        m55_obj["expected_file_count"] = 55
        m55_path = tmp / "manifest_55.json"
        m55_path.write_text(json.dumps(m55_obj, indent=2) + "\n", encoding="utf-8")
        ok23, msg23, _, _, _ = audit_all_lean_files(iso_55 / "Erdos635", None, m55_path)
        results.append(("T23_custom_55_file_manifest_rejected", not ok23, msg23))

        # P01 & P02: Positive tests on an intact external copy via single-flag path inference
        okp1, _, np1, rootp1, _ = audit_all_lean_files(ext / "Erdos635", None, manifest_path)
        results.append(
            (
                "P01_intact_external_copy_via_lean_dir_accepted",
                okp1 and np1 == 54 and rootp1 == ext.resolve(),
                f"root={rootp1}, files={np1}",
            )
        )
        okp2, _, np2, rootp2, _ = audit_all_lean_files(None, ext / "Erdos635.lean", manifest_path)
        results.append(
            (
                "P02_intact_external_copy_via_root_lean_accepted",
                okp2 and np2 == 54 and rootp2 == ext.resolve(),
                f"root={rootp2}, files={np2}",
            )
        )

    all_passed = all(passed for _, passed, _ in results)
    return all_passed, results


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Independent finite sanity checker & fixed-release manifest/config Lean auditor for Erdős #635."
    )
    parser.add_argument("--tamper", action="store_true", help="Run 23 negative tamper + 2 positive external-copy tests.")
    parser.add_argument("--no-ortools", action="store_true", help="Skip OR-Tools CP-SAT cross-check (pure Python BB only).")
    parser.add_argument(
        "--lean-dir",
        type=Path,
        default=None,
        help="Path to <project>/Erdos635 directory (if given alone, --root-lean is inferred from it).",
    )
    parser.add_argument(
        "--root-lean",
        type=Path,
        default=None,
        help="Path to <project>/Erdos635.lean (if given alone, --lean-dir is inferred from it).",
    )
    parser.add_argument(
        "--manifest",
        type=Path,
        default=DEFAULT_MANIFEST_PATH,
        help="Path to lean_manifest.json.",
    )
    args = parser.parse_args()

    print(f"Python {sys.version.split()[0]} (optimize={sys.flags.optimize}, assert_disabled={not __debug__})")
    print("=== [1/3] Finite Mathematical Sanity Checks (pure int/Fraction, zero floats) ===")
    ok_math, msg_math = verify_core_lemmas(use_ortools=not args.no_ortools)
    print(f"RESULT: {'PASS' if ok_math else 'FAIL'} ({msg_math})")
    if not ok_math:
        return 1

    print("=== [2/3] Fixed-Release Path, Config, Manifest & Lean 4 Lexical Audit ===")
    ok_lean, msg_lean, nfiles, verified_root, manifest_desc = audit_all_lean_files(
        args.lean_dir, args.root_lean, args.manifest
    )
    print(f"Verified Lean project root: {verified_root}")
    print(f"Manifest reference: {manifest_desc}")
    print(f"RESULT: {'PASS' if ok_lean else 'FAIL'} ({nfiles} .lean files verified; {msg_lean})")
    if not ok_lean or verified_root is None:
        return 1

    if args.tamper:
        print("=== [3/3] Mandatory Tamper & External-Copy Suite (23 negative + 2 positive tests) ===")
        ok_tamp, t_res = run_tamper_tests(verified_root, args.manifest)
        for name, passed, detail in t_res:
            label = "PASS (ACCEPTED)" if name.startswith("P") else "PASS (REJECTED)"
            fail_label = "FAIL (REJECTED INTACT COPY!)" if name.startswith("P") else "FAIL (ACCEPTED CORRUPT INPUT!)"
            status = label if passed else fail_label
            print(f"  [{status}] {name}: {detail}")
        if not ok_tamp:
            return 1

    print("ALL FINITE & SOURCE-HYGIENE GATES PASSED (EXIT 0).")
    print(
        "Note: For the asymptotic formal proof itself, run inside lean/: "
        "`lake build Erdos635 Codex635Maximum`, `lake env leanchecker --verbose Erdos635 Codex635Maximum`, "
        "`lake build Erdos635.Codex635Windows`, and `lake env leanchecker --verbose Erdos635.Codex635Windows`."
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
