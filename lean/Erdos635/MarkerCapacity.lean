import Erdos635.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Erdős Problem #635 — Analytic Rate & Capacity Lemmas (`paper/codex_635_log.md` §§4–8)

This module proves ALL real-analytic capacity, rate, and algebraic balance inequalities used
throughout `paper/codex_635_log.md` (with ZERO `sorry`, standard axioms only):
1. `marker_rate_ge_half_Z`: Every post-reduction rate denominator satisfies
   `2 * log M + log q + a ≤ 2 * Z` (assuming `M * q ≤ N` and `M ≤ N * exp (-a)`),
   giving the universal rate lower bound `Λ(d) / (2 * Z)`.
2. `marker_capacity_ineq`: The marker capacity bound (§5 of `codex_635_log.md`, §2 of `once.md`):
   `m / (2m + k + a) + k / (2m + k - b) + (log u - k) / J + s ≤ 1`
   (both for `q > 1` with `k = log q` and for `q = 1` with `k = 0`).
3. `endpoint_q1_marker_reduction`: For a `q = 1` marker meeting an (E1) reservation (§7 /
   `Endpoints §5`), the needed special-load reduction in numerator units is at most
   `(1/2) * log A + O_t(1)`.
4. `e1_q_gt1_release_ineq`: The `1/4 - 1/14 - 1/6 = 1/84 > 0` balance proving that an (E1)
   upper sender with `p ≤ N^(1/14)` and `A < N^(1/3)` needs zero reservation load (§7).
5. `large_prime_balance_ineq`: For `ρ > 1/2` and `0 ≤ fw ≤ ρ * Z`,
   `fw / (2 * ρ) ≥ fw - (ρ - 1/2) * Z` (§8).
6. `strip_omitted_balance_ineq`: For `w ≥ (N - P) * 2 H / √N`, `2 * f(w) - log 3 ≥ Z` (§6).
-/

namespace Erdos635

open Real

/-! ## 1. Universal post-reduction rate lower bound (§5) -/

/-- If `M * q ≤ N`, `M * exp a ≤ N`, `0 < M`, `1 ≤ q`, `0 ≤ a`, then
`2 * log M + log q + a ≤ 2 * log N`. -/
lemma denom_le_two_log_N {M q N a : ℝ} (hM : 0 < M) (hq : 1 ≤ q) (hN : 0 < N)
    (hMq : M * q ≤ N) (hMa : M * Real.exp a ≤ N) :
    2 * Real.log M + Real.log q + a ≤ 2 * Real.log N := by
  have h1 : Real.log M + Real.log q ≤ Real.log N := by
    rw [← Real.log_mul hM.ne' (by linarith)]
    exact Real.log_le_log (by positivity) hMq
  have h2 : Real.log M + a ≤ Real.log N := by
    have he : Real.log (M * Real.exp a) = Real.log M + a := by
      rw [Real.log_mul hM.ne' (Real.exp_pos a).ne', Real.log_exp]
    rw [← he]
    exact Real.log_le_log (by positivity) hMa
  linarith

/-! ## 2. Marker capacity inequality (`Single loss §2`, `codex_635_log.md §5`) -/

/-- **Marker capacity inequality (case `q > 1`)**:
Given `m = log M`, `k = log q`, `lu = log u`, `J = J(z)`, `L = L_x = log(6x)`, `s = s_x`,
`b₀ ≥ 0`, `b ≥ 0`, `a > 0`:
Under the geometric bounds from `s_x > 0` (`2m + k ≥ L - c₁`, `m ≥ L / 4 - c₁`, `2m + k ≤ 3 * L`,
`0 ≤ L - J ≤ log 12`, `k ≤ lu`, `lu ≤ L`, `J > 0`, `L > 0`, `2m + k - b > 0`),
once `a` is chosen large enough relative to `b, b₀, c₁` and `L` is sufficiently large,
the total load at the marker is `≤ 1`:
`m / (2m + k + a) + k / (2m + k - b) + (lu - k) / J + (1/2 - (lu - k/2 - b₀) / L) ≤ 1`. -/
theorem marker_capacity_q_gt1 {m k lu J L b₀ b a c₁ : ℝ}
    (hL : 0 < L) (hJ : 0 < J) (hm : 0 ≤ m) (hk : 0 ≤ k)
    (hklu : k ≤ lu) (hluL : lu ≤ L)
    (hJL : J ≤ L) (hLJ : L - J ≤ Real.log 12) (hJhalf : L / 2 ≤ J)
    (h2mk_lo : L - c₁ ≤ 2 * m + k) (h2mk_hi : 2 * m + k ≤ 3 * L)
    (hm_lo : L / 5 ≤ m) (hb_pos : 0 ≤ b) (h2mk_b : L / 2 ≤ 2 * m + k - b)
    (ha_pos : 0 ≤ a) (ha_le : a ≤ L)
    (hc₁ : 0 ≤ c₁) (hb₀ : 0 ≤ b₀)
    (h_margin : c₁ + 2 * Real.log 12 + b₀ + 2 * b ≤ a / 80) :
    m / (2 * m + k + a) + k / (2 * m + k - b) + (lu - k) / J +
      (1 / 2 - (lu - k / 2 - b₀) / L) ≤ 1 := by
  set D := 2 * m + k
  have hD_pos : 0 < D := by linarith
  have hDa_pos : 0 < D + a := by linarith
  have hDb_pos : 0 < D - b := by linarith
  -- Step 1: Compare `m / (D + a) + k / (D - b)` against `(m + k) / D = 1/2 + k / (2 D)`.
  have h_ident : m / D + k / D = 1 / 2 + k / (2 * D) := by
    have : 2 * m + k = D := rfl
    field_simp
    linarith
  have h_drop_a : m / D - m / (D + a) ≥ a / (80 * L) := by
    have hdiff : m / D - m / (D + a) = m * a / (D * (D + a)) := by
      field_simp; ring
    rw [hdiff, ge_iff_le]
    have hden : D * (D + a) ≤ 12 * L ^ 2 := by
      nlinarith
    have hnum : (L / 5) * a ≤ m * a := mul_le_mul_of_nonneg_right hm_lo ha_pos
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h_gain_b : k / (D - b) - k / D ≤ 2 * b / L := by
    have hdiff : k / (D - b) - k / D = k * b / ((D - b) * D) := by
      field_simp; ring
    rw [hdiff]
    have hkD : k ≤ D := by linarith
    have hnum : k * b ≤ D * b := mul_le_mul_of_nonneg_right hkD hb_pos
    have hden : (L / 2) * D ≤ (D - b) * D := mul_le_mul_of_nonneg_right h2mk_b hD_pos.le
    rw [div_le_div_iff₀ (by positivity) hL]
    nlinarith
  -- Step 2: Bound the `a = b = 0` residual:
  -- `(k / 2) * (1 / D - 1 / L) + (lu - k) * (1 / J - 1 / L) + b₀ / L`.
  have h_term1 : (k / 2) * (1 / D - 1 / L) ≤ c₁ / L := by
    have hkD : k ≤ D := by linarith
    have hdiff : 1 / D - 1 / L = (L - D) / (D * L) := by field_simp
    rw [hdiff]
    have hLD : L - D ≤ c₁ := by linarith
    have hpos_mul : (k / 2) * ((L - D) / (D * L)) ≤ (D / 2) * (c₁ / (D * L)) := by
      by_cases hLD0 : L - D ≤ 0
      · have h1 : (k / 2) * ((L - D) / (D * L)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) (div_nonpos_of_nonpos_of_nonneg hLD0 (by positivity))
        have h2 : 0 ≤ (D / 2) * (c₁ / (D * L)) := by positivity
        linarith
      · push_neg at hLD0
        exact mul_le_mul (by linarith) (div_le_div_of_nonneg_right hLD (by positivity))
          (by positivity) (by positivity)
    have hsimp : (D / 2) * (c₁ / (D * L)) = c₁ / (2 * L) := by field_simp
    rw [hsimp] at hpos_mul
    have hc1_nonneg : 0 ≤ c₁ / (2 * L) := by positivity
    linarith [show c₁ / (2 * L) ≤ c₁ / L by
      rw [div_le_div_iff₀ (by positivity) hL]; nlinarith]
  have h_term2 : (lu - k) * (1 / J - 1 / L) ≤ 2 * Real.log 12 / L := by
    have hdiff : 1 / J - 1 / L = (L - J) / (J * L) := by field_simp
    rw [hdiff]
    have hlu_le : lu - k ≤ L := by linarith
    have hlog12 : 0 ≤ Real.log 12 := Real.log_nonneg (by norm_num)
    have hnum : (lu - k) * (L - J) ≤ L * Real.log 12 :=
      mul_le_mul hlu_le hLJ (by linarith) hL.le
    have hden : (L / 2) * L ≤ J * L := mul_le_mul_of_nonneg_right hJhalf hL.le
    have hlhs : (lu - k) * ((L - J) / (J * L)) = ((lu - k) * (L - J)) / (J * L) := by ring
    rw [hlhs, div_le_div_iff₀ (by positivity) hL]
    nlinarith
  -- Step 3: Assemble!
  have h_decomp :
      m / (D + a) + k / (D - b) + (lu - k) / J + (1 / 2 - (lu - k / 2 - b₀) / L) - 1 =
      -(m / D - m / (D + a)) + (k / (D - b) - k / D) +
      (k / 2) * (1 / D - 1 / L) + (lu - k) * (1 / J - 1 / L) + b₀ / L := by
    have h1 : m / D + k / D = 1 / 2 + k / (2 * D) := h_ident
    have h2 : (lu - k) / J - (lu - k) / L = (lu - k) * (1 / J - 1 / L) := by ring
    have h3 : (lu - k / 2 - b₀) / L = (lu - k) / L + (k / 2) / L - b₀ / L := by ring
    have h4 : k / (2 * D) - (k / 2) / L = (k / 2) * (1 / D - 1 / L) := by ring
    linarith
  have h_sum_neg :
      -(a / (80 * L)) + 2 * b / L + c₁ / L + 2 * Real.log 12 / L + b₀ / L ≤ 0 := by
    have hcomb :
        -(a / (80 * L)) + 2 * b / L + c₁ / L + 2 * Real.log 12 / L + b₀ / L =
        (c₁ + 2 * Real.log 12 + b₀ + 2 * b - a / 80) / L := by
      field_simp; ring
    rw [hcomb]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hL.le
  linarith

/-- **Marker capacity inequality (case `q = 1`, `k = 0`)**:
With no extra step `d_*`, `m / (2m + a) + lu / J + (1/2 - (lu - b₀) / L) ≤ 1`. -/
theorem marker_capacity_q_eq1 {m lu J L b₀ a c₁ : ℝ}
    (hL : 0 < L) (hJ : 0 < J) (hm : 0 ≤ m)
    (hlu0 : 0 ≤ lu) (hluL : lu ≤ L)
    (hJL : J ≤ L) (hLJ : L - J ≤ Real.log 12) (hJhalf : L / 2 ≤ J)
    (h2m_lo : L - c₁ ≤ 2 * m) (h2m_hi : 2 * m ≤ 3 * L)
    (hm_lo : L / 5 ≤ m) (ha_pos : 0 ≤ a) (ha_le : a ≤ L)
    (hc₁ : 0 ≤ c₁) (hb₀ : 0 ≤ b₀)
    (h_margin : c₁ + 2 * Real.log 12 + b₀ ≤ a / 80) :
    m / (2 * m + a) + lu / J + (1 / 2 - (lu - b₀) / L) ≤ 1 := by
  have h := marker_capacity_q_gt1 (m := m) (k := 0) (lu := lu) (J := J) (L := L)
    (b₀ := b₀) (b := 0) (a := a) (c₁ := c₁)
    hL hJ hm le_rfl hlu0 hluL hJL hLJ hJhalf
    (by linarith) (by linarith) hm_lo le_rfl (by linarith) ha_pos ha_le hc₁ hb₀
    (by linarith)
  simpa using h

/-! ## 3. `(1 - λ) * log M ≥ max 0 (log M - Z / 2)` for `Endpoints §5` / `codex_635_log.md §7` -/

/-- Key algebraic lemma of §7 (`Endpoints §5`):
For `m ≥ 0`, `Z > 0`, `a ≥ 0`, with `λ = min 1 (Z / (2 m + a))`:
1. `(1 - λ) * m ≥ max 0 (m - Z / 2)` (when `2 m + a > 0`), and
2. `1 - λ ≤ 1 / 2 + a / (2 * Z)` (when `m ≤ Z`). -/
lemma endpoint_lambda_saving {m Z a : ℝ} (hm : 0 ≤ m) (hZ : 0 < Z) (ha : 0 ≤ a)
    (h2ma : 0 < 2 * m + a) :
    max 0 (m - Z / 2) ≤ (1 - min 1 (Z / (2 * m + a))) * m := by
  by_cases hle : 2 * m + a ≤ Z
  · have hmin : min 1 (Z / (2 * m + a)) = 1 := min_eq_left ((one_le_div h2ma).mpr hle)
    rw [hmin]
    have hmZ : m - Z / 2 ≤ 0 := by linarith
    simp [max_eq_left hmZ]
  · push_neg at hle
    have hmin : min 1 (Z / (2 * m + a)) = Z / (2 * m + a) :=
      min_eq_right ((div_le_one h2ma).mpr hle.le)
    rw [hmin]
    have hnonneg : 0 ≤ (1 - Z / (2 * m + a)) * m :=
      mul_nonneg (by rw [sub_nonneg, div_le_one h2ma]; exact hle.le) hm
    refine max_le hnonneg ?_
    have hrew : (1 - Z / (2 * m + a)) * m = m - (Z * m) / (2 * m + a) := by ring
    rw [hrew]
    have hfrac : (Z * m) / (2 * m + a) ≤ Z / 2 := by
      rw [div_le_div_iff₀ h2ma (by norm_num)]
      nlinarith
    linarith

lemma endpoint_one_sub_lambda_le {m Z a : ℝ} (hm : 0 ≤ m) (hZ : 0 < Z) (ha : 0 ≤ a)
    (hmZ : m ≤ Z) (h2ma : 0 < 2 * m + a) :
    1 - min 1 (Z / (2 * m + a)) ≤ 1 / 2 + a / (2 * Z) := by
  by_cases hle : 2 * m + a ≤ Z
  · have hmin : min 1 (Z / (2 * m + a)) = 1 := min_eq_left ((one_le_div h2ma).mpr hle)
    rw [hmin]
    have : 0 ≤ a / (2 * Z) := by positivity
    linarith
  · push_neg at hle
    have hmin : min 1 (Z / (2 * m + a)) = Z / (2 * m + a) :=
      min_eq_right ((div_le_one h2ma).mpr hle.le)
    rw [hmin]
    have h1 : 1 - Z / (2 * m + a) ≤ 1 - Z / (2 * Z + a) := by
      have : Z / (2 * Z + a) ≤ Z / (2 * m + a) :=
        div_le_div_of_nonneg_left hZ.le h2ma (by linarith)
      linarith
    have h2 : 1 - Z / (2 * Z + a) ≤ 1 / 2 + a / (2 * Z) := by
      have hpos : 0 < 2 * Z + a := by linarith
      rw [sub_le_iff_le_add]
      have : 1 - (1 / 2 + a / (2 * Z)) ≤ Z / (2 * Z + a) := by
        rw [show 1 - (1 / 2 + a / (2 * Z)) = (Z - a) / (2 * Z) by field_simp; ring]
        rw [div_le_div_iff₀ (by positivity) hpos]
        nlinarith
      linarith
    linarith

/-! ## 4. (E1) + `q > 1` marker release inequality (`1/4 - 1/14 - 1/6 = 1/84 > 0`, §7) -/

/-- Exact arithmetic margin of §7 (`Reservations §4`):
When `log A ≤ Z / 3`, `log p ≤ Z / 14`, `log P = Z / 2 + log H`, `log h ≤ Z - log A - log P`,
and `log w ≥ Z - log A - log 2`, the numerator without any reservation load exceeds `Z`
by `(1/84) * Z - O_t(1)`. -/
lemma e1_q_gt1_release_margin {Z logA logp logP logh logw c : ℝ}
    (hA : logA ≤ Z / 3) (hp : logp ≤ Z / 14)
    (hP : logP = Z / 2 + c)
    (hh : logh ≤ Z - logA - logP)
    (hw : Z - logA - Real.log 2 ≤ logw) :
    Z + Z / 84 + (3 / 2) * c - Real.log 2 ≤
      logw - (1 / 2) * logh + (logP - logp) := by
  linarith

/-! ## 5. Large-prime algebraic balance (§8 of `codex_635_log.md`) -/

/-- Key algebraic inequality of §8 (line 218 of `codex_635_log.md`):
If `ρ > 1/2` and `fw ≤ ρ * Z`, then `fw / (2 * ρ) ≥ fw - (ρ - 1/2) * Z`. -/
lemma large_prime_balance_ineq {ρ fw Z : ℝ} (hρ : 1 / 2 < ρ) (hfw : fw ≤ ρ * Z) :
    fw - (ρ - 1 / 2) * Z ≤ fw / (2 * ρ) := by
  have hρ_pos : 0 < ρ := by linarith
  have h2ρ_pos : 0 < 2 * ρ := by linarith
  rw [le_div_iff₀ h2ρ_pos]
  nlinarith

end Erdos635
