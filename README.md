# The Logarithmic Order of the Excess in Erdős Problem 635

**[Eugene Volokitin](https://github.com/jeckside)**  
Saint Petersburg State University of Aerospace Instrumentation (SUAI), Saint Petersburg, Russia

[Paper](paper/main.pdf) · [LaTeX](paper/main.tex) · [Proof guide](GUIDE.md) · [Main theorem in Lean](lean/Codex635Maximum.lean#L66)

Let $M_t(N)$ be the largest size of a subset of $\{1,\ldots,N\}$ that contains no pair $kd,(k+1)d$ with positive integers $k,d$ and $d\ge t$. For every fixed real $t>1$ and every integer $N\ge 2$ the paper proves

$$
\frac{\log N}{4\log 2}\le M_t(N)-\left\lceil N/2\right\rceil \le C_t\log N .
$$

At $t=1$ the maximum is exactly $\lceil N/2\rceil$. For larger thresholds the construction of Erdős supplies the lower bound. For the upper bound we count the odd neighbors excluded by an independent set of even integers. Each such neighbor receives at most one unit of weight. The sum of the senders' deficits is logarithmic.

The theorem settles the order of the excess. The exact maximum for general parameters and a leading asymptotic constant are outside its scope. At $t=2$ even the explicit upper constant exceeds $10^{65000}$.

## Citation

Eugene Volokitin (2026). *The Logarithmic Order of the Excess in Erdős Problem 635*. Preprint with a Lean 4 formalization, [version 1.0.0](https://github.com/jeckside/erdos-635/releases/tag/v1.0.0).

For machine-readable metadata see [CITATION.cff](CITATION.cff). When checking this version, use the [tagged source](https://github.com/jeckside/erdos-635/tree/v1.0.0) and the [verification guide](GUIDE.md).

## Background

The [January 2026 discussion](https://www.erdosproblems.com/forum/thread/635) on [Problem 635](https://www.erdosproblems.com/635) records the qualitative bound $N/2+o_t(N)$ and Tao's suggestion of a logarithmic error in the count. [Zheng et al., Appendix C.4](https://arxiv.org/abs/2608.16977v1) give a quantitative bound $N/2+3N/\sqrt{\log\log N}$ for large $N$. The paper also compares the bounds of [Lopez](https://github.com/jmanuellb/erdos-635-lean/blob/4d13b854fa881343206737f6724e6ecfdefc695f/note/note.md) and [Arun](https://github.com/rohanarun/erdos-635-sharper-bound/blob/287b6192cb9c7c2885230e595aa7ddc69c9846ae/paper.tex). The logarithmic estimate is proved independently of the exact identity proposed in Lopez's Conjecture 6.1.

Two comments in the frozen sources need context. The heading in [Main.lean, line 10](lean/Erdos635/Main.lean#L10) refers to the order of growth. The factor comparison in [line 289](lean/Erdos635/Main.lean#L289) should be disregarded. The implication used is simply $O_t(\log N)\subset o_t(N)$.

## Check the proof

Install [elan](https://github.com/leanprover/elan) and Git. Run the following in a fresh checkout. The first run downloads dependencies. The toolchain is Lean 4.33.1 and [the lockfile](lean/lake-manifest.json) pins Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`.

```sh
cd lean
lake exe cache get
lake build Erdos635 Codex635Maximum
lake env leanchecker --verbose Erdos635 Codex635Maximum
lake build Erdos635.Codex635Windows
lake env leanchecker --verbose Erdos635.Codex635Windows
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false ../checks/Codex635Statement.lean
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false ../checks/Codex635Bridge.lean
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false ../checks/Codex635Axioms.lean
cd ..
```

The main proof has 51 local modules in its dependency closure. The first two targets include 53 modules altogether. The extra standalone dyadic windows file brings the total to 54. The three files under `checks/` are separate audits.

## Reproduce the finite calculations

From the repository root, use a Python environment with OR-Tools. The reference run used Python 3.14.3 and OR-Tools 9.15.6755.

```sh
python -m pip install ortools==9.15.6755
python verify_all.py --tamper
python -O verify_all.py --tamper
python checks/crosscheck.py
```

The two solvers agree on every prefix through the sizes below. The third solver in `crosscheck.py` independently recovers all 240 values.

| Threshold | Last size | Maximum at that size |
| ---: | ---: | ---: |
| 1 | 40 | 20 |
| 2 | 80 | 43 |
| 3 | 60 | 33 |
| 4 | 60 | 35 |

Without OR-Tools use `python verify_all.py --no-ortools` for the standard-library subset. The Python checks cover finite instances and verify the source inventory. Run Lean for the theorem.

The default verifier pins the digest of [the manifest](lean_manifest.json) and checks 54 sources and three configuration files. An explicit `--manifest` selects a user-supplied reference. Its provenance must be established separately. To check all distributed files against the included checksums, run `sha256sum -c SHA256SUMS.txt` from the root. These checks detect changes relative to the supplied reference. They do not authenticate the publisher.

## Build the paper

The PDF was built with pdfLaTeX and BibTeX from TeX Live 2025. The generated bibliography is included.

```sh
cd paper
pdflatex -no-shell-escape -halt-on-error main.tex
bibtex main
pdflatex -no-shell-escape -halt-on-error main.tex
pdflatex -no-shell-escape -halt-on-error main.tex
```

## Attribution and license

The manuscript discloses the use of NEON in Antigravity and OpenAI Codex for reasoning, formalization, checks and writing. The [MIT license](LICENSE) applies only to the project code. The article and its sources are licensed separately under [CC BY 4.0](paper/LICENSE.md). Dependencies retain their respective licenses.
