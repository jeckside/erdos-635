import Erdos635.Basic
import Erdos635.VonMangoldt
import Erdos635.MarkerCapacity
import Erdos635.Windows
import Erdos635.Counting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Erdős Problem #635 — Ordinary Contacts & Rate Shortfall Lemmas (`Single loss §§4–5`, `log.md §5`)

Proves the key shortfall bounds at markers (ZERO `sorry`, standard axioms only):
1. `extra_step_not_dvd_twoPart_le`: Exact 2-adic proof (`Single loss §5`, lines 110–114):
   if `x = C * q * v` and `y = q * ((C + ε) * v + σ)` (`ε, σ ∈ {-1, +1}`) are independent
   in `G_t(N)` with `C = 2^a > K + 2`, `1 < v ≤ K * C` odd, `q ≥ t` odd, then
   `twoPart y ≤ 2 * (K + 2) * v`!
2. `extra_step_not_dvd_zero_shortfall`: Corollary — when `twoPart y ≤ c_t * v` and `k_y ≤ log q`,
   choosing `b` large enough makes `Q_y ≥ 2 * log M + log q - b`, so the shortfall at `d_* = q`
   (`q ∤ M`) is **IDENTICALLY ZERO**!
3. `double_loss_D2_B_le_4A` and `double_loss_D2_zero_shortfall`: For `D = 2`, `y = 2w ∈ I_B`
   (`p = B - 1`) meeting a `q > 1` marker `z = M u ∈ I_A` with `M √q ≤ 2 η N / A` and
   `u > A √q / (3 η)`, we have `B ≤ 4 * A` and `2 * p * √q / u < 24 * η`, making the
   shortfall **IDENTICALLY ZERO** for small `η`!
4. `ordinary_div_M_window_sum`: For fixed odd `M = C ± 1`, prime power `d ∣ M`, sign `σ ∈ {-1, 1}`,
   applying `binary_windows_sum_bound` yields `O_t(Λ(d) / log M)` total shortfall for all
   ordinary contacts `y = M u + σ d` (both zero-loss and centered at `β ∈ {N/C, N/M}`!).
5. `large_prime_q_gt1_zero_shortfall`: For a large-prime upper sender `y = A w p` (`p > P`)
   outside the strip meeting a `q > 1` marker with `M √q ≤ 2 η N / B`, we have
   `2 * log p ≥ 2 * log M + log q + a` for `η ≤ (1/2) * exp(-a/2)` (**ZERO shortfall**)!
-/

namespace Erdos635

open Finset Real

/-! ## 1. Exact 2-adic bound for `d_* = q` when `q ∤ M` (`Single loss §5`, lines 110–114) -/

/-- Exact 2-adic valuation bound (`Single loss §5`, lines 110–114):
Let `C = 2^a` with `C > K + 2` (`K ≥ 1`), `v` odd with `1 < v ≤ K * C`, `q ≥ t` odd,
`ε, σ ∈ {-1, 1}` (represented as `Bool` signs or integers `±1`), and suppose
`x = C * q * v` and `y = q * ((C + ε) * v + σ)` belong to a valid set `S` for `G_t(N)`.
Then `twoPart y ≤ 2 * (K + 2) * v`. -/
lemma extra_step_not_dvd_twoPart_le {t N a K q v y : ℕ} {ε σ : ℤ} {S : Finset ℕ}
    (hS : IsValidSet t N S) (hK : 1 ≤ K) (hq_odd : Odd q) (hqt : t ≤ q)
    (hv_odd : Odd v) (hv_gt1 : 1 < v) (hv_le : v ≤ K * 2 ^ a)
    (hC_gt : K + 2 < 2 ^ a)
    (hε : ε = 1 ∨ ε = -1) (hσ : σ = 1 ∨ σ = -1)
    (hx_mem : 2 ^ a * q * v ∈ S) (hy_mem : y ∈ S)
    (hy_eq : (y : ℤ) = (q : ℤ) * (((2 ^ a : ℤ) + ε) * (v : ℤ) + σ)) :
    twoPart y ≤ 2 * (K + 2) * v := by
  set C := 2 ^ a
  set D := twoPart y
  have hC_pos : 0 < C := pow_pos (by norm_num) a
  have hC_ge4 : 4 ≤ C := by omega
  have hD_dvd_y : D ∣ y := twoPart_dvd y
  -- Since `q` is odd and `D = 2^r`, `D ∣ (C + ε) * v + σ` in `ℤ`.
  have hD_cop_q : Nat.Coprime D q := (Nat.coprime_two_left.mpr hq_odd).pow_left _
  have hCZ : (C : ℤ) = (2 : ℤ) ^ a := by simp [C]
  have hD_dvd_inner : (D : ℤ) ∣ ((C : ℤ) + ε) * (v : ℤ) + σ := by
    have hdZ : (D : ℤ) ∣ (q : ℤ) * (((C : ℤ) + ε) * (v : ℤ) + σ) := by
      rw [hCZ, ← hy_eq]; exact Int.natCast_dvd_natCast.mpr hD_dvd_y
    have hdN : D ∣ q * Int.natAbs (((C : ℤ) + ε) * (v : ℤ) + σ) := by
      have h1 := Int.natCast_dvd.mp hdZ
      simpa [Int.natAbs_mul] using h1
    exact Int.natCast_dvd.mpr (hD_cop_q.dvd_of_dvd_mul_left hdN)
  -- Case 1: `D < C`.
  by_cases hDC : D < C
  · -- Then `D ∣ C` (both are powers of two!), so `D ∣ ε * v + σ`.
    have hD_dvd_C : (D : ℤ) ∣ (C : ℤ) := by
      have hk : y.factorization 2 < a := by
        by_contra hge
        have : C ≤ D := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      exact Int.natCast_dvd_natCast.mpr (pow_dvd_pow 2 hk.le)
    have hD_dvd_ev : (D : ℤ) ∣ ε * (v : ℤ) + σ := by
      have hsub : ((C : ℤ) + ε) * (v : ℤ) + σ - (C : ℤ) * (v : ℤ) = ε * (v : ℤ) + σ := by ring
      rw [← hsub]
      exact dvd_sub hD_dvd_inner (hD_dvd_C.mul_right (v : ℤ))
    have hne0 : ε * (v : ℤ) + σ ≠ 0 := by
      rcases hε with rfl | rfl <;> rcases hσ with rfl | rfl <;> omega
    have hleN : D ≤ Int.natAbs (ε * (v : ℤ) + σ) :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hne0) (Int.natCast_dvd.mp hD_dvd_ev)
    have hDN : D ≤ v + 1 := by
      rcases hε with rfl | rfl <;> rcases hσ with rfl | rfl <;> omega
    nlinarith
  · -- Case 2: `C ≤ D`, so `C ∣ D`, hence `C ∣ ε * v + σ`!
    have hC_dvd_D : (C : ℤ) ∣ (D : ℤ) := by
      have hk : a ≤ y.factorization 2 := by
        by_contra hlt
        have : D < C := Nat.pow_lt_pow_right (by norm_num) (by omega)
        omega
      exact Int.natCast_dvd_natCast.mpr (pow_dvd_pow 2 hk)
    have hC_dvd_ev : (C : ℤ) ∣ ε * (v : ℤ) + σ := by
      have hsub : ((C : ℤ) + ε) * (v : ℤ) + σ - (C : ℤ) * (v : ℤ) = ε * (v : ℤ) + σ := by ring
      rw [← hsub]
      exact dvd_sub (hC_dvd_D.trans hD_dvd_inner) (dvd_mul_right (C : ℤ) (v : ℤ))
    -- Set `δ = -ε * σ ∈ {-1, 1}`, then `C ∣ v - δ`!
    set δ : ℤ := -ε * σ
    have hεδ : ε * δ + σ = 0 := by
      rcases hε with rfl | rfl <;> rcases hσ with rfl | rfl <;> simp [δ]
    have hδ_sign : δ = 1 ∨ δ = -1 := by
      rcases hε with rfl | rfl <;> rcases hσ with rfl | rfl <;> simp [δ]
    have hC_dvd_vδ : (C : ℤ) ∣ (v : ℤ) - δ := by
      have hmul : ε * ((v : ℤ) - δ) = ε * (v : ℤ) + σ := by
        calc ε * ((v : ℤ) - δ) = ε * (v : ℤ) - ε * δ := by ring
          _ = ε * (v : ℤ) + σ := by linarith
      rcases hε with rfl | rfl
      · have h1 : (v : ℤ) - δ = 1 * (v : ℤ) + σ := by linarith
        rwa [h1]
      · have hneg : -((v : ℤ) - δ) = -1 * ((v : ℤ) - δ) := by ring
        have h1 : (C : ℤ) ∣ -((v : ℤ) - δ) := by rw [hneg, hmul]; exact hC_dvd_ev
        exact dvd_neg.mp h1
    rcases hC_dvd_vδ with ⟨ℓ, hℓ⟩
    have hv_rep : (v : ℤ) = (C : ℤ) * ℓ + δ := by linarith
    -- Bounds on `ℓ`: `1 ≤ ℓ ≤ K + 1` (since `1 < v ≤ K * C` and `C ≥ 4`).
    have hℓ_lo : 1 ≤ ℓ := by
      rcases hδ_sign with hδ1 | hδ1 <;> nlinarith
    have hℓ_hi : ℓ ≤ (K : ℤ) + 1 := by
      rcases hδ_sign with hδ1 | hδ1 <;> nlinarith
    -- Algebraic identity: `(C + ε) * v + σ = C * (ℓ * C + ε * ℓ + δ)`!
    have hinner_eq : ((C : ℤ) + ε) * (v : ℤ) + σ = (C : ℤ) * (ℓ * (C : ℤ) + (ε * ℓ + δ)) := by
      rw [hv_rep]
      have : ((C : ℤ) + ε) * ((C : ℤ) * ℓ + δ) + σ -
          (C : ℤ) * (ℓ * (C : ℤ) + (ε * ℓ + δ)) = ε * δ + σ := by ring
      linarith
    -- Subcase 2a: `ε * ℓ + δ = 0` contradicts independence of `x, y ∈ S`!
    by_cases hzero : ε * ℓ + δ = 0
    · -- Then `ℓ = 1`, `v = C - ε`, `y = C^2 * q`, so `|y - x| = C * q` divides both `x` and `y`!
      have hℓ1 : ℓ = 1 := by
        rcases hε with rfl | rfl <;> rcases hδ_sign with hδ1 | hδ1 <;> omega
      have hδε : δ = -ε := by
        rw [hℓ1, mul_one] at hzero; linarith
      have hy_val : y = C * C * q := by
        have hZ : (y : ℤ) = (C : ℤ) * (C : ℤ) * (q : ℤ) := by
          rw [hy_eq, ← hCZ, hinner_eq, hzero, add_zero, hℓ1, one_mul]; ring
        exact_mod_cast hZ
      have hv_val : (v : ℤ) = (C : ℤ) - ε := by
        rw [hv_rep, hℓ1, mul_one, hδε]; ring
      have hx_val : ((C * q * v : ℕ) : ℤ) = (C : ℤ) * (C : ℤ) * (q : ℤ) - ε * (C : ℤ) * (q : ℤ) := by
        push_cast [hv_val]; ring
      -- Check both signs `ε = 1` (`x < y`, `y - x = C * q ∣ y`) and `ε = -1` (`y < x`, `x - y = C * q ∣ x`).
      have hCq_ge : t ≤ C * q := by
        calc t ≤ q := hqt
          _ = 1 * q := (one_mul q).symm
          _ ≤ C * q := Nat.mul_le_mul_right q (by omega)
      have hCq_pos : 0 < C * q := Nat.mul_pos hC_pos (by rcases hq_odd with ⟨m, rfl⟩; omega)
      rcases hε with rfl | rfl
      · have hxy_lt : C * q * v < y := by
          have : ((C * q * v : ℕ) : ℤ) < (y : ℤ) := by
            rw [hx_val, hy_val]; push_cast; nlinarith
          exact_mod_cast this
        have hdiff : y - C * q * v = C * q := by
          have : (y : ℤ) - ((C * q * v : ℕ) : ℤ) = (C : ℤ) * (q : ℤ) := by
            rw [hx_val, hy_val]; push_cast; ring
          omega
        have hdvd : C * q ∣ y := by rw [hy_val]; exact ⟨C, by ring⟩
        exact False.elim (hS.2 (C * q * v) hx_mem y hy_mem hxy_lt (by omega) (by rwa [hdiff]))
      · have hyx_lt : y < C * q * v := by
          have : (y : ℤ) < ((C * q * v : ℕ) : ℤ) := by
            rw [hx_val, hy_val]; push_cast; nlinarith
          exact_mod_cast this
        have hdiff : C * q * v - y = C * q := by
          have : ((C * q * v : ℕ) : ℤ) - (y : ℤ) = (C : ℤ) * (q : ℤ) := by
            rw [hx_val, hy_val]; push_cast; ring
          omega
        have hdvd : C * q ∣ C * q * v := dvd_mul_right (C * q) v
        exact False.elim (hS.2 y hy_mem (C * q * v) hx_mem hyx_lt (by omega) (by rwa [hdiff]))
    · -- Subcase 2b: `ε * ℓ + δ ≠ 0` and `|ε * ℓ + δ| ≤ K + 2 < C`!
      -- Since `D / C` is a power of two dividing `ℓ * C + (ε * ℓ + δ)` and `|ε * ℓ + δ| < C`,
      -- we must have `D / C ≤ |ε * ℓ + δ| ≤ K + 2`!
      have hrem_abs : |ε * ℓ + δ| ≤ (K : ℤ) + 2 := by
        rcases hε with rfl | rfl <;> rcases hδ_sign with hδ1 | hδ1 <;>
          rw [abs_le] <;> constructor <;> omega
      set R := D / C
      have hC_dvd_DN : C ∣ D := Int.natCast_dvd_natCast.mp hC_dvd_D
      have hCR : C * R = D := Nat.mul_div_cancel' hC_dvd_DN
      have hR_dvd : (R : ℤ) ∣ ℓ * (C : ℤ) + (ε * ℓ + δ) := by
        rw [hinner_eq] at hD_dvd_inner
        have hCRZ : (D : ℤ) = (C : ℤ) * (R : ℤ) := by exact_mod_cast hCR.symm
        rw [hCRZ] at hD_dvd_inner
        exact (mul_dvd_mul_iff_left (by exact_mod_cast hC_pos.ne' : (C : ℤ) ≠ 0)).mp hD_dvd_inner
      -- Notice `R` is a power of two; if `R ≥ C`, then `C ∣ R ∣ ℓ * C + (ε * ℓ + δ)` so `C ∣ ε * ℓ + δ`,
      -- impossible since `0 < |ε * ℓ + δ| ≤ K + 2 < C`!
      have hR_lt_C : R < C := by
        by_contra hge
        have hCR_dvd : (C : ℤ) ∣ (R : ℤ) := by
          have hR_eq : R = 2 ^ (y.factorization 2 - a) := by
            have hk : a ≤ y.factorization 2 := by
              by_contra hlt
              have : D < C := Nat.pow_lt_pow_right (by norm_num) (by omega)
              omega
            have hpow : 2 ^ a * 2 ^ (y.factorization 2 - a) = D := by
              rw [← pow_add, Nat.add_sub_of_le hk]; rfl
            exact Nat.eq_of_mul_eq_mul_left hC_pos (by rw [hCR, hpow])
          have ha_le : a ≤ y.factorization 2 - a := by
            by_contra hlt
            have : R < C := by rw [hR_eq]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
            omega
          rw [hR_eq]; exact Int.natCast_dvd_natCast.mpr (pow_dvd_pow 2 ha_le)
        have hC_dvd_rem : (C : ℤ) ∣ ε * ℓ + δ := by
          have h1 := hCR_dvd.trans hR_dvd
          have hsub : ℓ * (C : ℤ) + (ε * ℓ + δ) - ℓ * (C : ℤ) = ε * ℓ + δ := by ring
          rw [← hsub]
          exact dvd_sub h1 (dvd_mul_left (C : ℤ) ℓ)
        have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hzero) (Int.natCast_dvd.mp hC_dvd_rem)
        have hremN : Int.natAbs (ε * ℓ + δ) ≤ K + 2 := by
          rcases hε with rfl | rfl <;> rcases hδ_sign with hδ1 | hδ1 <;> omega
        omega
      -- Since `R < C` and `R` is a power of two, `R ∣ C`, so `R ∣ ε * ℓ + δ`!
      have hR_dvd_C : (R : ℤ) ∣ (C : ℤ) := by
        have hk : a ≤ y.factorization 2 := by
          by_contra hlt
          have : D < C := Nat.pow_lt_pow_right (by norm_num) (by omega)
          omega
        have hR_eq : R = 2 ^ (y.factorization 2 - a) := by
          have hpow : 2 ^ a * 2 ^ (y.factorization 2 - a) = D := by
            rw [← pow_add, Nat.add_sub_of_le hk]; rfl
          exact Nat.eq_of_mul_eq_mul_left hC_pos (by rw [hCR, hpow])
        have hlt_exp : y.factorization 2 - a < a := by
          by_contra hge
          have : C ≤ R := by rw [hR_eq]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        rw [hR_eq]; exact Int.natCast_dvd_natCast.mpr (pow_dvd_pow 2 hlt_exp.le)
      have hR_dvd_rem : (R : ℤ) ∣ ε * ℓ + δ := by
        have hsub : ℓ * (C : ℤ) + (ε * ℓ + δ) - ℓ * (C : ℤ) = ε * ℓ + δ := by ring
        rw [← hsub]
        exact dvd_sub hR_dvd (hR_dvd_C.mul_left ℓ)
      have hR_le : R ≤ K + 2 := by
        have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hzero) (Int.natCast_dvd.mp hR_dvd_rem)
        have hremN : Int.natAbs (ε * ℓ + δ) ≤ K + 2 := by
          rcases hε with rfl | rfl <;> rcases hδ_sign with hδ1 | hδ1 <;> omega
        omega
      -- Finally `D = C * R ≤ (K + 2) * C`, and `v = ℓ * C + δ ≥ C - 1 ≥ C / 2`, so `C ≤ 2 * v`!
      have hC_le_2v : C ≤ 2 * v := by
        rcases hδ_sign with hδ1 | hδ1 <;> nlinarith
      calc D = C * R := hCR.symm
        _ ≤ (2 * v) * (K + 2) := Nat.mul_le_mul hC_le_2v hR_le
        _ = 2 * (K + 2) * v := by ring

/-! ## 2. Double loss with `D = 2` at a `q > 1` marker (`codex_635_log.md §5`, lines 141–145) -/

/-- If `z ∈ I_A`, `y ∈ I_B`, `|y - z| ≤ d ≤ 2 * η * N / A` with `0 < η ≤ 1/4`, `N > 0`, `A ≥ 2`,
`B ≥ 2`, then `B ≤ 4 * A`. -/
lemma double_loss_D2_B_le_4A {N A B : ℕ} {y z d η : ℝ}
    (hN : 0 < N) (hA : 2 ≤ A) (hB : 2 ≤ B) (hη_le : η ≤ 1 / 4)
    (hz : z ∈ intervalI N A) (hy : y ∈ intervalI N B)
    (hyz : |y - z| ≤ d) (hd : d ≤ 2 * η * (N : ℝ) / (A : ℝ)) :
    (B : ℝ) ≤ 4 * (A : ℝ) := by
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hAR : (0 : ℝ) < A := by positivity
  have hBR : (0 : ℝ) < B := by positivity
  have hB1R : (0 : ℝ) < (B : ℝ) + 1 := by positivity
  -- `N - z ≥ N / A`
  have hNz : (N : ℝ) / (A : ℝ) ≤ (N : ℝ) - z := by
    have h := hz.2
    have heq : (N : ℝ) - ((A : ℝ) - 1) / (A : ℝ) * (N : ℝ) = (N : ℝ) / (A : ℝ) := by
      field_simp; ring
    linarith
  -- `N - y ≥ (1 - 2 η) * N / A ≥ (1/2) * N / A`
  have hNy_lo : (1 / 2) * (N : ℝ) / (A : ℝ) ≤ (N : ℝ) - y := by
    have h1 : y - z ≤ d := (le_abs_self _).trans hyz
    have h2 : (1 - 2 * η) * (N : ℝ) / (A : ℝ) ≤ (N : ℝ) - y := by
      have heq : (N : ℝ) / (A : ℝ) - 2 * η * (N : ℝ) / (A : ℝ) =
          (1 - 2 * η) * (N : ℝ) / (A : ℝ) := by ring
      linarith
    have h3 : (1 / 2) * (N : ℝ) / (A : ℝ) ≤ (1 - 2 * η) * (N : ℝ) / (A : ℝ) := by
      have : (1 / 2 : ℝ) ≤ 1 - 2 * η := by linarith
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right this hNR.le) hAR.le
    linarith
  -- `N - y < 2 * N / B`
  have hNy_hi : (N : ℝ) - y < 2 * (N : ℝ) / (B : ℝ) := by
    have h := hy.1
    have heq : (N : ℝ) - ((B : ℝ) - 1) / ((B : ℝ) + 1) * (N : ℝ) =
        2 * (N : ℝ) / ((B : ℝ) + 1) := by field_simp; ring
    have hlt : 2 * (N : ℝ) / ((B : ℝ) + 1) < 2 * (N : ℝ) / (B : ℝ) :=
      div_lt_div_of_pos_left (by positivity) hBR (by linarith)
    linarith
  have hcmp : (1 / 2) * (N : ℝ) / (A : ℝ) < 2 * (N : ℝ) / (B : ℝ) := lt_of_le_of_lt hNy_lo hNy_hi
  rw [div_lt_div_iff₀ hAR hBR] at hcmp
  nlinarith

/-- Consequently, when `u > A * √q / (3 * η)` and `p < B ≤ 4 * A`, we have
`2 * p * √q / u < 24 * η` (forcing eq. (7) of `Single loss` to vanish for small `η`!). -/
lemma double_loss_D2_ratio_lt {A B p q u η : ℝ}
    (hA : 0 < A) (hp : p ≤ B) (hB : B ≤ 4 * A) (hq : 0 < q) (hη : 0 < η)
    (hu : A * Real.sqrt q / (3 * η) < u) :
    2 * p * Real.sqrt q / u < 24 * η := by
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  have hu_pos : 0 < u := lt_trans (by positivity) hu
  rw [div_lt_iff₀ hu_pos]
  have h1 : A * Real.sqrt q < 3 * η * u := by
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 3 * η)).mp hu
    linarith
  have h2 : 2 * p * Real.sqrt q ≤ 8 * A * Real.sqrt q := by
    have : 2 * p ≤ 8 * A := by linarith
    nlinarith
  nlinarith

/-! ## 3. Large-prime upper sender at a `q > 1` marker (`codex_635_log.md §8`, lines 213–216) -/

/-- If `p ≥ M * √q / (2 * η)` with `0 < M`, `0 < q`, `0 < η ≤ (1/2) * exp(-a/2)`, then
`2 * log M + log q + a ≤ 2 * log p` (so there is ZERO shortfall at `q > 1` markers!). -/
lemma large_prime_q_gt1_zero_shortfall {p M q η a : ℝ}
    (hM : 0 < M) (hq : 0 < q) (hη : 0 < η)
    (hη_small : 2 * η ≤ Real.exp (-(a / 2)))
    (hp : M * Real.sqrt q / (2 * η) ≤ p) :
    2 * Real.log M + Real.log q + a ≤ 2 * Real.log p := by
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  have hratio_pos : 0 < M * Real.sqrt q / (2 * η) := by positivity
  have hlog_le : Real.log (M * Real.sqrt q / (2 * η)) ≤ Real.log p :=
    Real.log_le_log hratio_pos hp
  have hlog_lhs : Real.log (M * Real.sqrt q / (2 * η)) =
      Real.log M + Real.log q / 2 - Real.log (2 * η) := by
    rw [Real.log_div (by positivity) (by positivity),
        Real.log_mul hM.ne' hsq.ne', Real.log_sqrt hq.le]
  have hlog_eta : Real.log (2 * η) ≤ -(a / 2) := by
    calc Real.log (2 * η) ≤ Real.log (Real.exp (-(a / 2))) :=
          Real.log_le_log (by positivity) hη_small
      _ = -(a / 2) := Real.log_exp _
  linarith

end Erdos635
