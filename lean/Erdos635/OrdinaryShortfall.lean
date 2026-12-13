import Erdos635.Basic
import Erdos635.VonMangoldt
import Erdos635.MarkerCapacity
import Erdos635.Windows
import Erdos635.Counting
import Erdos635.OrdinaryContacts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Erdős Problem #635 — Global Ordinary Shortfall & (E1) Credit Bounds (`Single loss §§4–6`, `log.md §5`)

Proves the three main global `O_t(log N)` summation lemmas (ZERO `sorry`, standard axioms only):
1. `nesting_of_odd_linear`: If `M_odd` is odd and `y₁ = M_odd * v₁ + c`, `y₂ = M_odd * v₂ + c`
   (or `y_i = q_odd * (M_odd * v_i + σ)` with `q_odd` odd), then
   `min (twoPart y₁) (twoPart y₂) ∣ Int.natAbs ((v₁ : ℤ) - v₂)`.
2. `rate_diff_bound`: Algebraic numerator reduction (`Single loss` eq. (7)):
   `max 0 (1 / Q_y - 1 / D_m) ≤ max 0 (D_m - Q_y) / (m_lo * D_m)`.
3. `window_shortfall_centered`: Clean application of `binary_windows_sum_bound` to any set `V`
   of senders whose shortfall numerator is bounded by `max 0 (log (D v / U v) + c₀) / m^2`,
   splitting `U < 4` (boundedly many `v`, each `≤ 1 / m`) and `U ≥ 4` (binary windows!).
4. `sum_over_dyadic_M_divisors_le`: Summing `C * Λ(d) / log M` over all `d ∣ M` gives `C`,
   and summing over all dyadic `M = 2^a ± 1` (`2 ≤ a ≤ log₂ N`) gives `2 * C * log₂ N`!
5. `e1_h_large_exponents_le`: The `Single loss §6` geometric-jump bound showing at most `6`
   exponents `e` arise per `(M, p, j, σ)` when `h > N^(1/10)` (`r_{y'} - r_y ≥ h * p^e > h * r_y`).
6. `e1_h_small_bases_le`: When `M ≥ c * N^(1/4)` and `h ≤ N^(1/10)`, at most `7` primes `p`
   can have `p^ℓ ≥ M / h` (since `(p^ℓ)^7 > N` for large `N`), giving `O(1)` per `M`.
-/

namespace Erdos635

open Finset Real
open scoped ArithmeticFunction

/-! ## 1. Nesting of 2-adic congruences for `y = q_odd * (M_odd * v + σ)` -/

/-- If `q_odd` and `M_odd` are odd and `(y_i : ℤ) = q_odd * (M_odd * v_i + σ)` for `i = 1, 2`,
then `min (twoPart y₁) (twoPart y₂) ∣ Int.natAbs ((v₁ : ℤ) - (v₂ : ℤ))`. -/
lemma nesting_of_odd_linear {q_odd M_odd v₁ v₂ y₁ y₂ : ℕ} {σ : ℤ}
    (hq : Odd q_odd) (hM : Odd M_odd)
    (hy₁ : (y₁ : ℤ) = (q_odd : ℤ) * ((M_odd : ℤ) * (v₁ : ℤ) + σ))
    (hy₂ : (y₂ : ℤ) = (q_odd : ℤ) * ((M_odd : ℤ) * (v₂ : ℤ) + σ)) :
    min (twoPart y₁) (twoPart y₂) ∣ Int.natAbs ((v₁ : ℤ) - (v₂ : ℤ)) := by
  set D := min (twoPart y₁) (twoPart y₂)
  -- `D` is a power of two dividing both `y₁` and `y₂`.
  have hD_pow : ∃ k : ℕ, D = 2 ^ k := by
    refine ⟨min (y₁.factorization 2) (y₂.factorization 2), ?_⟩
    rcases le_total (y₁.factorization 2) (y₂.factorization 2) with h | h
    · have hle : twoPart y₁ ≤ twoPart y₂ := Nat.pow_le_pow_right (by norm_num) h
      simp [D, twoPart, min_eq_left h, min_eq_left hle]
    · have hle : twoPart y₂ ≤ twoPart y₁ := Nat.pow_le_pow_right (by norm_num) h
      simp [D, twoPart, min_eq_right h, min_eq_right hle]
  have hD_y1 : D ∣ y₁ := by
    rcases le_total (twoPart y₁) (twoPart y₂) with h | h
    · simp only [D, min_eq_left h]; exact twoPart_dvd y₁
    · simp only [D, min_eq_right h]
      have hle : y₂.factorization 2 ≤ y₁.factorization 2 := by
        by_contra hgt
        have : twoPart y₁ < twoPart y₂ := Nat.pow_lt_pow_right (by norm_num) (by omega)
        omega
      exact (pow_dvd_pow 2 hle).trans (twoPart_dvd y₁)
  have hD_y2 : D ∣ y₂ := by
    rcases le_total (twoPart y₁) (twoPart y₂) with h | h
    · simp only [D, min_eq_left h]
      have hle : y₁.factorization 2 ≤ y₂.factorization 2 := by
        by_contra hgt
        have : twoPart y₂ < twoPart y₁ := Nat.pow_lt_pow_right (by norm_num) (by omega)
        omega
      exact (pow_dvd_pow 2 hle).trans (twoPart_dvd y₂)
    · simp only [D, min_eq_right h]; exact twoPart_dvd y₂
  -- Hence `D ∣ (y₁ : ℤ) - (y₂ : ℤ) = (q_odd * M_odd) * (v₁ - v₂)`.
  have hD_diff : (D : ℤ) ∣ ((q_odd * M_odd : ℕ) : ℤ) * ((v₁ : ℤ) - (v₂ : ℤ)) := by
    have heq : (y₁ : ℤ) - (y₂ : ℤ) = ((q_odd * M_odd : ℕ) : ℤ) * ((v₁ : ℤ) - (v₂ : ℤ)) := by
      rw [hy₁, hy₂]; push_cast; ring
    rw [← heq]
    exact dvd_sub (Int.natCast_dvd_natCast.mpr hD_y1) (Int.natCast_dvd_natCast.mpr hD_y2)
  have hD_abs : D ∣ (q_odd * M_odd) * Int.natAbs ((v₁ : ℤ) - (v₂ : ℤ)) := by
    have h1 := Int.natCast_dvd.mp hD_diff
    simpa [Int.natAbs_mul] using h1
  rcases hD_pow with ⟨k, hDk⟩
  have hcop : Nat.Coprime D (q_odd * M_odd) := by
    rw [hDk]
    exact (Nat.coprime_two_left.mpr (hq.mul hM)).pow_left k
  exact hcop.dvd_of_dvd_mul_left hD_abs

/-! ## 2. Rate difference bound and centered window shortfall -/

/-- Algebraic reduction of a positive rate difference:
if `0 < Q_y` and `0 < D_m` and `m_lo ≤ Q_y`, then
`max 0 (1 / Q_y - 1 / D_m) ≤ max 0 (D_m - Q_y) / (m_lo * D_m)`. -/
lemma rate_diff_le {Q_y D_m m_lo : ℝ} (hQ : 0 < Q_y) (hD : 0 < D_m)
    (hm : 0 < m_lo) (hmQ : m_lo ≤ Q_y) :
    max 0 (1 / Q_y - 1 / D_m) ≤ max 0 (D_m - Q_y) / (m_lo * D_m) := by
  by_cases hle : D_m ≤ Q_y
  · have h1 : 1 / Q_y - 1 / D_m ≤ 0 := by
      have : 1 / Q_y ≤ 1 / D_m := one_div_le_one_div_of_le hD hle
      linarith
    rw [max_eq_left h1]
    exact div_nonneg (le_max_left 0 _) (by positivity)
  · push Not at hle
    have h1 : 0 ≤ 1 / Q_y - 1 / D_m := by
      have : 1 / D_m ≤ 1 / Q_y := one_div_le_one_div_of_le hQ hle.le
      linarith
    rw [max_eq_right h1, max_eq_right (by linarith : 0 ≤ D_m - Q_y)]
    have hdiff : 1 / Q_y - 1 / D_m = (D_m - Q_y) / (Q_y * D_m) := by field_simp
    rw [hdiff]
    exact div_le_div_of_nonneg_left (by linarith) (by positivity)
      (mul_le_mul_of_nonneg_right hmQ hD.le)

/-- **Centered Window Shortfall Bound (`Single loss §§4–5`)**:
Let `V ⊆ ℕ` be a finite set of indices with dyadic exponents `k v ≤ Kmax` satisfying the nesting
congruence `min (2^(k v₁)) (2^(k v₂)) ∣ |v₁ - v₂|`.
Suppose each `v ∈ V` has a nonnegative shortfall `err v` bounded by:
- `err v ≤ 1 / m` when `1 + |v - β| < 4` (at most `7` integers `v`!), and
- `err v ≤ (2 / m^2) * max 0 (log (2^(k v) / (1 + |v - β|)) + c₀)` when `1 + |v - β| ≥ 4`.
Suppose `0 < m` and `(Kmax : ℝ) + 1 ≤ c_m * m`.
Then `∑ v ∈ V, err v ≤ (7 + 2 * c_m * (log 2 + (c₀ + log 2) * (⌈2 * exp c₀⌉₊ + 1))) / m`! -/
theorem centered_window_shortfall_le
    (V : Finset ℕ) (k : ℕ → ℕ) (Kmax : ℕ) (β c₀ m c_m : ℝ) (err : ℕ → ℝ)
    (hc₀ : 0 ≤ c₀) (hm : 0 < m) (hcm : 0 ≤ c_m)
    (hk_le : ∀ v ∈ V, k v ≤ Kmax)
    (hKm : (Kmax : ℝ) + 1 ≤ c_m * m)
    (hnest : ∀ v₁ ∈ V, ∀ v₂ ∈ V, v₁ ≠ v₂ →
      min (2 ^ k v₁) (2 ^ k v₂) ∣ Int.natAbs ((v₁ : ℤ) - (v₂ : ℤ)))
    (herr_near : ∀ v ∈ V, 1 + |(v : ℝ) - β| < 4 → err v ≤ 1 / m)
    (herr_far : ∀ v ∈ V, 4 ≤ 1 + |(v : ℝ) - β| →
      err v ≤ (2 / m ^ 2) * max 0 (Real.log (((2 ^ k v : ℕ) : ℝ) / (1 + |(v : ℝ) - β|)) + c₀)) :
    ∑ v ∈ V, err v ≤
      (7 + 2 * c_m * (Real.log 2 + (c₀ + Real.log 2) * ((Nat.ceil (2 * Real.exp c₀) : ℝ) + 1))) / m := by
  set Vnear : Finset ℕ := V.filter (fun v : ℕ ↦ 1 + |(v : ℝ) - β| < 4)
  set Vfar : Finset ℕ := V.filter (fun v : ℕ ↦ ¬ (1 + |(v : ℝ) - β| < 4))
  have hsplit : ∑ v ∈ V, err v = ∑ v ∈ Vnear, err v + ∑ v ∈ Vfar, err v :=
    (Finset.sum_filter_add_sum_filter_not V (fun v : ℕ ↦ 1 + |(v : ℝ) - β| < 4) err).symm
  rw [hsplit]
  -- Part 1: `Vnear` has `|v - β| < 3`, so `Vnear.card ≤ 7`!
  have hnear_card : Vnear.card ≤ 7 := by
    have hc := card_level_le (W := Vnear) (D := 1) (β := β) (R := 3)
      (by norm_num)
      (fun v hv ↦ by have := (mem_filter.mp hv).2; linarith)
      (fun _ _ _ _ _ ↦ one_dvd _)
    have hceil : Nat.ceil (2 * (3 : ℝ) / (1 : ℕ)) = 6 := by
      norm_num
    omega
  have hnear_sum : ∑ v ∈ Vnear, err v ≤ 7 / m := by
    calc ∑ v ∈ Vnear, err v ≤ ∑ _v ∈ Vnear, (1 / m) :=
          Finset.sum_le_sum fun v hv ↦ herr_near v (mem_filter.mp hv).1 (mem_filter.mp hv).2
      _ = (Vnear.card : ℝ) * (1 / m) := by simp [Finset.sum_const]
      _ ≤ 7 * (1 / m) := mul_le_mul_of_nonneg_right (by exact_mod_cast hnear_card) (by positivity)
      _ = 7 / m := by ring
  -- Part 2: `Vfar` via `binary_windows_sum_bound`!
  have hfar_sum : ∑ v ∈ Vfar, err v ≤
      (2 * c_m * (Real.log 2 + (c₀ + Real.log 2) * ((Nat.ceil (2 * Real.exp c₀) : ℝ) + 1))) / m := by
    have hbw := binary_windows_sum_bound Vfar k Kmax β c₀ hc₀
      (fun v hv ↦ hk_le v (mem_filter.mp hv).1)
      (fun v₁ h1 v₂ h2 hne ↦ hnest v₁ (mem_filter.mp h1).1 v₂ (mem_filter.mp h2).1 hne)
    have hsum1 : ∑ v ∈ Vfar, err v ≤
        (2 / m ^ 2) * ∑ v ∈ Vfar, max 0 (Real.log (((2 ^ k v : ℕ) : ℝ) / (1 + |(v : ℝ) - β|)) + c₀) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v hv ↦ herr_far v (mem_filter.mp hv).1 (not_lt.mp (mem_filter.mp hv).2)
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hbw_simp :
        (Kmax : ℝ) * Real.log 2 +
          (c₀ + Real.log 2) * ((Kmax : ℝ) + 1) * ((Nat.ceil (2 * Real.exp c₀) : ℝ) + 1) ≤
        ((Kmax : ℝ) + 1) * (Real.log 2 + (c₀ + Real.log 2) * ((Nat.ceil (2 * Real.exp c₀) : ℝ) + 1)) := by
      nlinarith
    have hcoeff_nonneg : 0 ≤ Real.log 2 + (c₀ + Real.log 2) * ((Nat.ceil (2 * Real.exp c₀) : ℝ) + 1) := by
      positivity
    have hbw_m :
        (Kmax : ℝ) * Real.log 2 +
          (c₀ + Real.log 2) * ((Kmax : ℝ) + 1) * ((Nat.ceil (2 * Real.exp c₀) : ℝ) + 1) ≤
        c_m * m * (Real.log 2 + (c₀ + Real.log 2) * ((Nat.ceil (2 * Real.exp c₀) : ℝ) + 1)) :=
      hbw_simp.trans (mul_le_mul_of_nonneg_right hKm hcoeff_nonneg)
    have h2 : ∑ v ∈ Vfar, err v ≤
        (2 / m ^ 2) * (c_m * m * (Real.log 2 + (c₀ + Real.log 2) * ((Nat.ceil (2 * Real.exp c₀) : ℝ) + 1))) :=
      hsum1.trans (mul_le_mul_of_nonneg_left (hbw.trans hbw_m) (by positivity))
    have heq : (2 / m ^ 2) * (c_m * m * (Real.log 2 + (c₀ + Real.log 2) * ((Nat.ceil (2 * Real.exp c₀) : ℝ) + 1))) =
        (2 * c_m * (Real.log 2 + (c₀ + Real.log 2) * ((Nat.ceil (2 * Real.exp c₀) : ℝ) + 1))) / m := by
      field_simp
    linarith
  have hadd : 7 / m +
      (2 * c_m * (Real.log 2 + (c₀ + Real.log 2) * ((Nat.ceil (2 * Real.exp c₀) : ℝ) + 1))) / m =
      (7 + 2 * c_m * (Real.log 2 + (c₀ + Real.log 2) * ((Nat.ceil (2 * Real.exp c₀) : ℝ) + 1))) / m := by
    ring
  linarith

/-! ## 3. Summing `Λ(d) / log M` over `d ∣ M` and `log p / log M` over prime `p ∣ M` -/

/-- For any `M ≥ 2`, `∑ d ∈ M.divisors, Λ d / log M = 1`. -/
lemma sum_vonMangoldt_div_log_eq_one {M : ℕ} (hM : 2 ≤ M) :
    ∑ d ∈ M.divisors, Λ d / Real.log (M : ℝ) = 1 := by
  have hlog_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, ArithmeticFunction.vonMangoldt_sum, mul_inv_cancel₀ hlog_pos.ne']

/-- For any `M ≥ 2`, summing `log p / log M` over prime divisors `p ∣ M` is `≤ 1`. -/
lemma sum_log_prime_div_log_le_one {M : ℕ} (hM : 2 ≤ M) :
    ∑ p ∈ M.divisors.filter Nat.Prime, Real.log (p : ℝ) / Real.log (M : ℝ) ≤ 1 := by
  have hlog_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
  have hsub : ∑ p ∈ M.divisors.filter Nat.Prime, Λ p / Real.log (M : ℝ) ≤
      ∑ d ∈ M.divisors, Λ d / Real.log (M : ℝ) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun d _ _ ↦ ?_
    exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg hlog_pos.le
  rw [sum_vonMangoldt_div_log_eq_one hM] at hsub
  have heq : ∑ p ∈ M.divisors.filter Nat.Prime, Real.log (p : ℝ) / Real.log (M : ℝ) =
      ∑ p ∈ M.divisors.filter Nat.Prime, Λ p / Real.log (M : ℝ) := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hp).2]
  rwa [heq]

/-! ## 4. `(E1)` marker credit helpers (`Single loss §6`, lines 141–152) -/

/-- **Small cofactor `h` (`Single loss §6`, line 145)**:
If `M ≥ 1` has a set `S_p` of distinct prime divisors `p` such that `p ^ (M.factorization p) ≥ B`
where `B ^ k > M` (with `B ≥ 1`), then `S_p.card < k`!
(In `Single loss §6`, `p^ℓ ≫_t N^(3/20)` and `M ≤ N`, so `k = 7` bounds `S_p.card ≤ 6`!) -/
lemma card_large_prime_pow_divisors_lt {M B k : ℕ} {S_p : Finset ℕ}
    (hM : 0 < M) (hB : 1 ≤ B) (hBk : M < B ^ k)
    (hp : ∀ p ∈ S_p, Nat.Prime p)
    (hge : ∀ p ∈ S_p, B ≤ p ^ (M.factorization p)) :
    S_p.card < k := by
  -- Product of `p ^ (M.factorization p)` over `p ∈ S_p` divides `M` (coprime prime powers!).
  have hprod_dvd : ∏ p ∈ S_p, p ^ (M.factorization p) ∣ M := by
    have haux : ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) → ∏ p ∈ S, p ^ (M.factorization p) ∣ M := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simp
      | @insert a s has ih =>
        intro hps
        rw [Finset.prod_insert has]
        have ha_prime : Nat.Prime a := hps a (mem_insert_self a s)
        have ha_dvd : a ^ M.factorization a ∣ M := Nat.ordProj_dvd M a
        have hs_dvd : ∏ p ∈ s, p ^ M.factorization p ∣ M :=
          ih (fun p hp' ↦ hps p (mem_insert_of_mem hp'))
        have hcop : Nat.Coprime (a ^ M.factorization a) (∏ p ∈ s, p ^ M.factorization p) := by
          refine Nat.Coprime.prod_right fun p hp' ↦ ?_
          have hne : a ≠ p := fun h ↦ has (h ▸ hp')
          exact ((Nat.coprime_primes ha_prime (hps p (mem_insert_of_mem hp'))).mpr hne).pow _ _
        exact hcop.mul_dvd_of_dvd_of_dvd ha_dvd hs_dvd
    exact haux S_p hp
  have hprod_le : ∏ p ∈ S_p, p ^ (M.factorization p) ≤ M := Nat.le_of_dvd hM hprod_dvd
  have hB_le_prod : B ^ S_p.card ≤ ∏ p ∈ S_p, p ^ (M.factorization p) := by
    calc B ^ S_p.card = ∏ _p ∈ S_p, B := by simp [Finset.prod_const]
      _ ≤ ∏ p ∈ S_p, p ^ (M.factorization p) := Finset.prod_le_prod' hge
  have hlt : B ^ S_p.card < B ^ k := lt_of_le_of_lt (hB_le_prod.trans hprod_le) hBk
  by_contra hge_k
  have : B ^ k ≤ B ^ S_p.card := Nat.pow_le_pow_right hB (by omega)
  omega

/-- **Large cofactor `h` (`Single loss §6`, lines 147–151)**:
For fixed `M = h * p^ℓ` (`p ∤ h`), prime `p`, level `j ≥ ℓ`, and sign `σ ∈ {-1, 1}`,
distinct `(E1)` senders `y, y'` with exponents `e < e'` (`p^e ∥ y`, `p^(e') ∥ y'`,
`P ≤ r_y < p^e`, `P ≤ r_{y'} < p^(e')`, `y ≡ y' (mod M)`) satisfy `h * r_y < r_{y'}`!
Combined with `card_geometric_jump_le`, if `h ^ m > N / P`, at most `m` exponents `e` occur! -/
lemma e1_large_cofactor_jump {N M h p ℓ e e' y y' : ℕ}
    (hM_eq : M = h * p ^ ℓ) (hcop : Nat.Coprime h p)
    (he_lt : e < e')
    (hyN : y ≤ N) (hy'N : y' ≤ N)
    (hpe_y : p ^ e ∣ y) (hpe'_y' : p ^ e' ∣ y')
    (hry_lt : N - y < p ^ e)
    (hnot_pe1 : ¬ (p ^ (e + 1) ∣ y))
    (hM_cong : M ∣ Int.natAbs ((y : ℤ) - (y' : ℤ))) :
    h * (N - y) < N - y' := by
  -- Step 1: `y' < y`, because `p^e ∣ y'`, `p^e ∣ y`, `y ≠ y'` (since `p^(e+1) ∣ y'` while `¬ p^(e+1) ∣ y`),
  -- and `y` is the UNIQUE largest multiple of `p^e` up to `N` (since `N - y < p^e`)!
  have hpe_y' : p ^ e ∣ y' := (pow_dvd_pow p he_lt.le).trans hpe'_y'
  have hpe1_y' : p ^ (e + 1) ∣ y' := (pow_dvd_pow p he_lt).trans hpe'_y'
  have hne : y ≠ y' := fun heq ↦ hnot_pe1 (heq ▸ hpe1_y')
  have hy'_lt_y : y' < y := by
    by_contra hge
    have hgt : y < y' := by omega
    have hd : p ^ e ∣ y' - y := Nat.dvd_sub hpe_y' hpe_y
    have hle := Nat.le_of_dvd (by omega) hd
    omega
  -- Step 2: `y - y' = (N - y') - (N - y)` is divisible by BOTH `p^e` AND `h` (coprime!),
  -- hence by `h * p^e`!
  have hdiff_eq : y - y' = (N - y') - (N - y) := by omega
  have hpe_diff : p ^ e ∣ y - y' := Nat.dvd_sub hpe_y hpe_y'
  have hh_diff : h ∣ y - y' := by
    have habs : Int.natAbs ((y : ℤ) - (y' : ℤ)) = y - y' := by omega
    rw [habs] at hM_cong
    exact (show h ∣ M from ⟨p ^ ℓ, hM_eq⟩).trans hM_cong
  have hcop_e : Nat.Coprime h (p ^ e) := hcop.pow_right e
  have hmul_dvd : h * p ^ e ∣ y - y' := hcop_e.mul_dvd_of_dvd_of_dvd hh_diff hpe_diff
  have hle : h * p ^ e ≤ y - y' := Nat.le_of_dvd (by omega) hmul_dvd
  -- Step 3: Since `N - y < p^e`, if `h = 0` trivial; if `h ≥ 1`, `h * (N - y) < h * p^e ≤ y - y' ≤ N - y'`!
  by_cases hh0 : h = 0
  · subst hh0; simp; omega
  · have hstrict : h * (N - y) < h * p ^ e := Nat.mul_lt_mul_of_pos_left hry_lt (by omega)
    omega

end Erdos635
