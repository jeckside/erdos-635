import Erdos635.MarkerSetup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Erdős Problem #635 — Global Weight Assignment & Slot Capacity (`≤ 1` at Every Odd Slot)
(`paper/codex_635_log.md` §§5–8)

Constructs the explicit global weight function

  `totalWeight t N S x z = wBudget t N S x z + wMark t N S x z + wRes t N S x z + wLP t N S x z`

and proves the three hypotheses required by `Basic.card_le_of_weight_assignment`:
1. `totalWeight_nonneg`: `0 ≤ totalWeight t N S x z`
2. `totalWeight_supp`: `totalWeight t N S x z ≠ 0 → Adj t x z`
3. `totalWeight_cap`: `∑ x ∈ S, totalWeight t N S x z ≤ 1` for EVERY `z ∈ oddIcc N`!
-/

namespace Erdos635

open Finset Real
open scoped ArithmeticFunction

/-! ## 1. Elementary Helpers & Large-Prime Properties -/

lemma oddPart_pos_of_pos {x : ℕ} (hx : 0 < x) : 0 < oddPart x := by
  have hCu := twoPart_mul_oddPart x
  by_contra h0
  have h0' : oddPart x = 0 := by omega
  rw [h0', mul_zero] at hCu
  omega

lemma odd_of_dvd_odd {z d : ℕ} (hz : Odd z) (hdz : d ∣ z) : Odd d := by
  rcases hdz with ⟨k, rfl⟩
  exact (Nat.odd_mul.mp hz).1

lemma P_val_pos {t N : ℕ} (hN : N₀_val t ≤ N) : 0 < P_val t N := by
  have hN1m : 1000000 ≤ N := (N₀_ge_million t).trans hN
  have hH10 : 10 ≤ H_val t := H_val_ge_ten t
  unfold P_val
  have hHR : (0 : ℝ) < (H_val t : ℝ) := by exact_mod_cast (by omega : 0 < H_val t)
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  positivity

/-- The unique large prime dividing `x` when `hasLargePrime t N x` holds, else `1`. -/
noncomputable def largePrimeOf (t N x : ℕ) : ℕ :=
  open scoped Classical in
  if h : hasLargePrime t N x then Classical.choose h else 1

lemma largePrimeOf_spec {t N x : ℕ} (h : hasLargePrime t N x) :
    isLargePrime t N (largePrimeOf t N x) ∧ largePrimeOf t N x ∣ x := by
  classical
  unfold largePrimeOf
  rw [dif_pos h]
  exact Classical.choose_spec h

lemma largePrimeOf_eq_of {t N x p : ℕ} (hN : N₀_val t ≤ N) (hx_pos : 0 < x) (hxN : x ≤ N)
    (hp : isLargePrime t N p) (hpx : p ∣ x) :
    largePrimeOf t N x = p := by
  have h : hasLargePrime t N x := ⟨p, hp, hpx⟩
  obtain ⟨hp', hpx'⟩ := largePrimeOf_spec h
  exact largePrime_unique hN hx_pos hxN hp' hp hpx' hpx

lemma largePrime_odd {t N p : ℕ} (hN : N₀_val t ≤ N) (hp : isLargePrime t N p) : Odd p := by
  refine hp.1.odd_of_ne_two (fun h2 ↦ ?_)
  subst h2
  have hP2 := P_sq_gt_N_add_one hN
  have hPpos := P_val_pos hN
  have hp2 : P_val t N < (2 : ℝ) := by exact_mod_cast hp.2.1
  have hNR : (1000000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (N₀_ge_million t).trans hN
  nlinarith

lemma largePrime_dvd_oddPart {t N x p : ℕ} (hN : N₀_val t ≤ N)
    (hp : isLargePrime t N p) (hpx : p ∣ x) : p ∣ oddPart x := by
  have hcop : Nat.Coprime p (twoPart x) := by
    unfold twoPart
    exact (Nat.coprime_two_right.mpr (largePrime_odd hN hp)).pow_right _
  exact hcop.dvd_of_dvd_mul_left (by rwa [twoPart_mul_oddPart])

lemma largePrime_ge_t {t N p : ℕ} (ht : 2 ≤ t) (hN : N₀_val t ≤ N) (hp : isLargePrime t N p) :
    t ≤ p := by
  have hH10 : 10 ≤ H_val t := H_val_ge_ten t
  have hU6 : 100 * (U₀_val t) ^ 6 ≤ N :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hN
  have ht_le_U : t ≤ U₀_val t := le_max_left _ _
  have hN_gt_t2 : t ^ 2 < N := by
    have ht2 : t ^ 2 ≤ (U₀_val t) ^ 2 := Nat.pow_le_pow_left ht_le_U 2
    have hU26 : (U₀_val t) ^ 2 ≤ (U₀_val t) ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have hU6_pos : 0 < (U₀_val t) ^ 6 := pow_pos (by omega) 6
    omega
  have ht_lt_sq : (t : ℝ) < Real.sqrt (N : ℝ) := by
    rw [Real.lt_sqrt (Nat.cast_nonneg t)]; exact_mod_cast hN_gt_t2
  have ht_lt_P : (t : ℝ) < P_val t N := by
    unfold P_val
    have hHR : (10 : ℝ) ≤ (H_val t : ℝ) := by exact_mod_cast hH10
    have hsq_pos : 0 < Real.sqrt (N : ℝ) := lt_of_le_of_lt (Nat.cast_nonneg t) ht_lt_sq
    nlinarith
  have : (t : ℝ) < (p : ℝ) := lt_trans ht_lt_P hp.2.1
  exact_mod_cast this.le

lemma largePrime_rho_gt_half {t N p : ℕ} (hN : N₀_val t ≤ N) (hp : isLargePrime t N p) :
    1 / 2 < Real.log (p : ℝ) / Real.log (N : ℝ) := by
  have hN1m : 1000000 ≤ N := (N₀_ge_million t).trans hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hZpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  rw [lt_div_iff₀ hZpos]
  have hp_sq : (N : ℝ) < (p : ℝ) ^ 2 := by
    have hP2 := P_sq_gt_N_add_one hN
    have hp_gt : P_val t N < (p : ℝ) := hp.2.1
    have hPpos := P_val_pos hN
    nlinarith
  have hlog := Real.log_lt_log hNpos hp_sq
  rw [Real.log_pow] at hlog; push_cast at hlog; linarith

lemma usualSteps_dvd_div_of_largePrime {t N z p d : ℕ} (hN : N₀_val t ≤ N)
    (hz_pos : 0 < z) (hzN : z ≤ N) (hp : isLargePrime t N p) (hpz : p ∣ z)
    (hd : d ∈ usualSteps t N z) :
    d ∣ z / p := by
  classical
  simp only [usualSteps, mem_filter, Nat.mem_divisors] at hd
  obtain ⟨⟨hdz, _⟩, _, hpp, hnlp⟩ := hd
  have hnot_p_dvd : ¬ (p ∣ d) := by
    intro hpd
    rcases hpp with ⟨r, k, hr, hk, rfl⟩
    have hpr : p ∣ r := hp.1.dvd_of_dvd_pow hpd
    have heq : p = r := (Nat.prime_dvd_prime_iff_eq hp.1 hr.nat_prime).mp hpr
    subst heq
    have hk1 : k = 1 := by
      by_contra hne
      have hk2 : 2 ≤ k := by omega
      have hp2_le : p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right hp.1.pos hk2
      have hp2_le_N : (p : ℝ) ^ 2 ≤ (N : ℝ) := by
        have : p ^ 2 ≤ N := (hp2_le.trans (Nat.le_of_dvd hz_pos hdz)).trans hzN
        exact_mod_cast this
      have hP2 := P_sq_gt_N_add_one hN
      have hPpos := P_val_pos hN
      nlinarith [hp.2.1]
    subst hk1
    rw [pow_one] at hnlp
    exact hnlp hp
  have hcop : Nat.Coprime d p := (hp.1.coprime_iff_not_dvd.mpr hnot_p_dvd).symm
  rcases hpz with ⟨m, rfl⟩
  rw [Nat.mul_div_cancel_left m hp.1.pos]
  exact hcop.dvd_of_dvd_mul_left hdz

lemma reserved_by_largePrime_isUpperLP {t N z y p : ℕ} {S : Finset ℕ}
    (hN : N₀_val t ≤ N) (hS : IsEvenIndep t N S)
    (hres : isReservedBy t N S z y) (hp : isLargePrime t N p) (hpz : p ∣ z) :
    isUpperLP t N y ∧ largePrimeOf t N y = p := by
  have hy_mem := mem_Icc.mp (hS.1.1 hres.1)
  have hC_ge2 := twoPart_ge_two_of_even hy_mem.1 (hS.2 y hres.1)
  rw [← hres.2.2] at hpz
  unfold resSlot at hpz
  have hpu : p ∣ oddPart y := by
    rcases hp.1.dvd_mul.mp hpz with hpC | hpu
    · exfalso
      apply hp.2.2
      refine ⟨hp.1, hp.2.1, y.factorization 2, ?_, ?_, Or.inl hpC⟩
      · by_contra h0
        have h0' : y.factorization 2 = 0 := by omega
        unfold twoPart at hC_ge2; rw [h0', pow_zero] at hC_ge2; omega
      · exact (Nat.le_of_dvd hy_mem.1 (twoPart_dvd y)).trans hy_mem.2
    · exact hpu
  have hpy : p ∣ y := hpu.trans (oddPart_dvd_self y)
  have hlp : hasLargePrime t N y := ⟨p, hp, hpy⟩
  have hpeq : largePrimeOf t N y = p := largePrimeOf_eq_of hN hy_mem.1 hy_mem.2 hp hpy
  rcases hres.2.1.1.1 with hupLP | hstrip | he1
  · exact ⟨hupLP, hpeq⟩
  · exact False.elim (hstrip.2.1 hlp)
  · exact False.elim (he1.2.1 hlp)

/-! ## 2. Step Rates & Capacity Bounds on `usualSteps` (§§5–8) -/

/-- The allowed rate `stepRate t N S z d` for step `d` at odd slot `z` (§5, Eq. (6)). -/
noncomputable def stepRate (t N : ℕ) (S : Finset ℕ) (z d : ℕ) : ℝ :=
  open scoped Classical in
  if isProhibitedStep t N S z d then 0
  else if hasRetainedMarker t N S z then
    if d ∣ z / oddPart (markerWinner t N S z) then
      min (Λ d / JVal N z)
        (Λ d / (2 * Real.log ((z / oddPart (markerWinner t N S z) : ℕ) : ℝ) +
          Real.log (qOrd t N S (markerWinner t N S z) : ℝ) + a_val t))
    else if 1 < qOrd t N S (markerWinner t N S z) ∧
        d = qOrd t N S (markerWinner t N S z) ^
          ((z / oddPart (markerWinner t N S z)).factorization (qOrd t N S (markerWinner t N S z)) + 1) then
      min (Λ d / JVal N z)
        (Λ d / (2 * Real.log ((z / oddPart (markerWinner t N S z) : ℕ) : ℝ) +
          Real.log (qOrd t N S (markerWinner t N S z) : ℝ) - b_val t))
    else
      Λ d / JVal N z
  else
    Λ d / JVal N z

lemma JVal_pos_of_mem_oddIcc {t N z : ℕ} (hN : N₀_val t ≤ N) (hz : z ∈ oddIcc N) :
    0 < JVal N z := by
  have hN1m : 1000000 ≤ N := (N₀_ge_million t).trans hN
  have hz1 : 1 ≤ z := (mem_Icc.mp (mem_filter.mp hz).1).1
  unfold JVal
  exact Real.log_pos (lt_min (by exact_mod_cast (by omega : 1 < N)) (by exact_mod_cast (by omega : 1 < 4 * z)))

/-- Clean helper proving positivity of BOTH marker rate denominators `2 log M + log q + a` and
`2 log M + log q - b` for a retained marker at `z`! -/
lemma marker_denoms_pos {t N z : ℕ} {S : Finset ℕ}
    (ht : 2 ≤ t) (hN : N₀_val t ≤ N) (hS : IsEvenIndep t N S)
    (hmark : hasRetainedMarker t N S z) :
    let x := markerWinner t N S z
    let M := z / oddPart x
    let q := qOrd t N S x
    (M = twoPart x - 1 ∨ M = twoPart x + 1) ∧
    M * oddPart x = z ∧
    3 ≤ M ∧
    0 < 2 * Real.log (M : ℝ) + Real.log (q : ℝ) + a_val t ∧
    0 < 2 * Real.log (M : ℝ) + Real.log (q : ℝ) - b_val t := by
  have hspec := (markerWinner_spec hmark.2).1
  set x := markerWinner t N S z
  have hx_mem := mem_Icc.mp (hS.1.1 hspec.1)
  have hap := active_marker_props ht hN hS hspec.1 hspec.2.1 hspec.2.2.1 hspec.2.2.2.1
  have hu0 : U₀_val t ≤ oddPart x := hspec.2.2.1
  have ht_le_U : t ≤ U₀_val t := le_max_left _ _
  have hu_pos : 0 < oddPart x := by omega
  have hC_ge4 : 4 ≤ twoPart x := hap.2.2.2.2.1
  have hCu : twoPart x * oddPart x = x := twoPart_mul_oddPart x
  have hzx : z + oddPart x = x ∨ z = x + oddPart x := hspec.2.2.2.2
  set M := z / oddPart x
  set q := qOrd t N S x
  have hM_or : M = twoPart x - 1 ∨ M = twoPart x + 1 := by
    rcases hzx with hzm | hzp
    · left
      have h1 : z = (twoPart x - 1) * oddPart x := by rw [Nat.sub_mul, one_mul, hCu]; omega
      simp only [M]; rw [h1, Nat.mul_div_cancel _ hu_pos]
    · right
      have h1 : z = (twoPart x + 1) * oddPart x := by rw [add_mul, one_mul, hCu]; omega
      simp only [M]; rw [h1, Nat.mul_div_cancel _ hu_pos]
  have hMu_eq : M * oddPart x = z := by
    rcases hzx with hzm | hzp
    · have h1 : z = (twoPart x - 1) * oddPart x := by rw [Nat.sub_mul, one_mul, hCu]; omega
      have h2 : M = twoPart x - 1 := by simp only [M]; rw [h1, Nat.mul_div_cancel _ hu_pos]
      rw [h2, ← h1]
    · have h1 : z = (twoPart x + 1) * oddPart x := by rw [add_mul, one_mul, hCu]; omega
      have h2 : M = twoPart x + 1 := by simp only [M]; rw [h1, Nat.mul_div_cancel _ hu_pos]
      rw [h2, ← h1]
  have hM_ge3 : 3 ≤ M := by rcases hM_or with h | h <;> omega
  have hC_le : 3 * twoPart x ≤ 4 * M := by rcases hM_or with h | h <;> omega
  have h6x_le : 6 * (x : ℝ) ≤ 12 * (K_val t : ℝ) ^ 2 * (M : ℝ) ^ 2 * (q : ℝ) :=
    six_x_le_twelve_K2_M2_q (K_val_ge_seven t) hCu hap.2.2.2.1 hC_le
  have hx_posR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx_mem.1
  have hK_posR : (0 : ℝ) < (K_val t : ℝ) := by
    have := K_val_ge_seven t; exact_mod_cast (by omega : 0 < K_val t)
  have hM_posR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hq_posR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hap.2.1
  have hlog := Real.log_le_log (by positivity) h6x_le
  rw [Real.log_mul (by norm_num) hx_posR.ne',
      Real.log_mul (by positivity) hq_posR.ne',
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  have hu_exp : Real.exp (a_val t) < (oddPart x : ℝ) := by
    have h1 : Nat.ceil (Real.exp (a_val t)) + 2 ≤ U₀_val t :=
      (le_max_left _ _).trans (le_max_right _ _)
    have h2 := Nat.le_ceil (Real.exp (a_val t))
    have h3 : (Nat.ceil (Real.exp (a_val t)) : ℝ) + 2 ≤ (oddPart x : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (Real.exp (a_val t)) + 2 ≤ oddPart x)
    linarith
  have hL_gt_a : a_val t < Real.log (6 * (x : ℝ)) := by
    have hux : (oddPart x : ℝ) < 6 * (x : ℝ) := by
      have : oddPart x ≤ x := Nat.le_of_dvd hx_mem.1 (oddPart_dvd_self x)
      have h1 : (oddPart x : ℝ) ≤ (x : ℝ) := by exact_mod_cast this
      have h2 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx_mem.1
      linarith
    calc a_val t = Real.log (Real.exp (a_val t)) := (Real.log_exp _).symm
      _ < Real.log (6 * (x : ℝ)) := Real.log_lt_log (Real.exp_pos _) (lt_trans hu_exp hux)
  rw [Real.log_mul (by norm_num) hx_posR.ne'] at hL_gt_a
  have ha_big : 2 * Real.log (K_val t : ℝ) + Real.log 12 + b_val t < a_val t := by
    unfold a_val
    have hK1 : 0 ≤ Real.log (K_val t : ℝ) := Real.log_nonneg (by exact_mod_cast K_val_ge_seven t)
    have h12 : 0 ≤ Real.log 12 := Real.log_nonneg (by norm_num)
    linarith [b₀_val_nonneg ht, b_val_nonneg ht]
  have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
  have hlogq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hap.2.1)
  exact ⟨hM_or, hMu_eq, hM_ge3, by linarith [a_val_pos ht], by linarith⟩

lemma stepRate_nonneg {t N z d : ℕ} {S : Finset ℕ}
    (ht : 2 ≤ t) (hN : N₀_val t ≤ N) (hS : IsEvenIndep t N S) (hz : z ∈ oddIcc N) :
    0 ≤ stepRate t N S z d := by
  classical
  have hJ : 0 < JVal N z := JVal_pos_of_mem_oddIcc hN hz
  have hΛ : 0 ≤ Λ d := ArithmeticFunction.vonMangoldt_nonneg
  unfold stepRate
  by_cases hproh : isProhibitedStep t N S z d
  · rw [if_pos hproh]
  · rw [if_neg hproh]
    by_cases hmark : hasRetainedMarker t N S z
    · rw [if_pos hmark]
      have hdp := marker_denoms_pos ht hN hS hmark
      split_ifs
      · exact le_min (div_nonneg hΛ hJ.le) (div_nonneg hΛ hdp.2.2.2.1.le)
      · exact le_min (div_nonneg hΛ hJ.le) (div_nonneg hΛ hdp.2.2.2.2.le)
      · exact div_nonneg hΛ hJ.le
    · rw [if_neg hmark]; exact div_nonneg hΛ hJ.le

lemma stepRate_le_J {t N z d : ℕ} {S : Finset ℕ}
    (hN : N₀_val t ≤ N) (hz : z ∈ oddIcc N) :
    stepRate t N S z d ≤ Λ d / JVal N z := by
  classical
  have hJ : 0 < JVal N z := JVal_pos_of_mem_oddIcc hN hz
  have hΛ : 0 ≤ Λ d := ArithmeticFunction.vonMangoldt_nonneg
  unfold stepRate
  by_cases hproh : isProhibitedStep t N S z d
  · rw [if_pos hproh]; exact div_nonneg hΛ hJ.le
  · rw [if_neg hproh]
    by_cases hmark : hasRetainedMarker t N S z
    · rw [if_pos hmark]
      split_ifs
      · exact min_le_left _ _
      · exact min_le_left _ _
      · exact le_rfl
    · rw [if_neg hmark]

lemma sum_stepRate_le_one {t N z : ℕ} {S : Finset ℕ}
    (hN : N₀_val t ≤ N) (hz : z ∈ oddIcc N) :
    ∑ d ∈ usualSteps t N z, stepRate t N S z d ≤ 1 := by
  classical
  have hz_mem := mem_Icc.mp (mem_filter.mp hz).1
  have hJ : 0 < JVal N z := JVal_pos_of_mem_oddIcc hN hz
  have hsub : usualSteps t N z ⊆ z.divisors := filter_subset _ _
  calc ∑ d ∈ usualSteps t N z, stepRate t N S z d
      ≤ ∑ d ∈ usualSteps t N z, Λ d / JVal N z :=
        Finset.sum_le_sum fun d _ ↦ stepRate_le_J hN hz
    _ = (∑ d ∈ usualSteps t N z, Λ d) / JVal N z := by
        simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul]
    _ ≤ (∑ d ∈ z.divisors, Λ d) / JVal N z :=
        div_le_div_of_nonneg_right
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg)
          hJ.le
    _ = Real.log (z : ℝ) / JVal N z := by rw [ArithmeticFunction.vonMangoldt_sum]
    _ ≤ 1 := by
        rw [div_le_one hJ]
        unfold JVal
        refine Real.log_le_log (by exact_mod_cast hz_mem.1) ?_
        exact le_min (by exact_mod_cast hz_mem.2) (by
          have : (0 : ℝ) ≤ (z : ℝ) := Nat.cast_nonneg z; linarith)

lemma sum_stepRate_add_marker_le_one {t N z : ℕ} {S : Finset ℕ}
    (ht : 2 ≤ t) (hN : N₀_val t ≤ N) (hS : IsEvenIndep t N S)
    (hz : z ∈ oddIcc N) (hmark : hasRetainedMarker t N S z) :
    (∑ d ∈ usualSteps t N z, stepRate t N S z d) + sOrd t N S (markerWinner t N S z) ≤ 1 := by
  classical
  have hJ : 0 < JVal N z := JVal_pos_of_mem_oddIcc hN hz
  set x := markerWinner t N S z
  have hspec := (markerWinner_spec hmark.2).1
  have hap := active_marker_props ht hN hS hspec.1 hspec.2.1 hspec.2.2.1 hspec.2.2.2.1
  have hdp := marker_denoms_pos ht hN hS hmark
  set u := oddPart x
  set q := qOrd t N S x
  set M := z / u
  have hM_or : M = twoPart x - 1 ∨ M = twoPart x + 1 := hdp.1
  have hMu_eq : M * u = z := hdp.2.1
  have hM_ge3 : 3 ≤ M := hdp.2.2.1
  have hden1_pos : 0 < 2 * Real.log (M : ℝ) + Real.log (q : ℝ) + a_val t := hdp.2.2.2.1
  have hden2_pos : 0 < 2 * Real.log (M : ℝ) + Real.log (q : ℝ) - b_val t := hdp.2.2.2.2
  have hu_pos : 0 < u := oddPart_pos_of_pos (mem_Icc.mp (hS.1.1 hspec.1)).1
  have hM_pos : 0 < M := by omega
  have hz_pos : 0 < z := by rw [← hMu_eq]; exact Nat.mul_pos hM_pos hu_pos
  have hcap_all := hap.2.2.2.2.2 M hM_or
  rw [hMu_eq] at hcap_all
  set dstar := q ^ (M.factorization q + 1)
  set U := usualSteps t N z
  set S₁ := U.filter (fun d ↦ d ∣ M)
  set S₂ := U.filter (fun d ↦ ¬ (d ∣ M) ∧ (1 < q ∧ d = dstar))
  set S₃ := U.filter (fun d ↦ ¬ (d ∣ M) ∧ ¬ (1 < q ∧ d = dstar))
  have hsum_split : ∑ d ∈ U, stepRate t N S z d =
      (∑ d ∈ S₁, stepRate t N S z d) +
      (∑ d ∈ S₂, stepRate t N S z d) +
      (∑ d ∈ S₃, stepRate t N S z d) := by
    have h12 : ∑ d ∈ U, stepRate t N S z d =
        ∑ d ∈ S₁, stepRate t N S z d + ∑ d ∈ U.filter (fun d ↦ ¬ (d ∣ M)), stepRate t N S z d :=
      (Finset.sum_filter_add_sum_filter_not U (fun d ↦ d ∣ M) _).symm
    have h23 : ∑ d ∈ U.filter (fun d ↦ ¬ (d ∣ M)), stepRate t N S z d =
        ∑ d ∈ S₂, stepRate t N S z d + ∑ d ∈ S₃, stepRate t N S z d := by
      have h := (Finset.sum_filter_add_sum_filter_not (U.filter (fun d ↦ ¬ (d ∣ M)))
        (fun d ↦ 1 < q ∧ d = dstar) (stepRate t N S z)).symm
      simpa only [Finset.filter_filter, S₂, S₃] using h
    linarith
  have hS₁_le : ∑ d ∈ S₁, stepRate t N S z d ≤
      Real.log (M : ℝ) / (2 * Real.log (M : ℝ) + Real.log (q : ℝ) + a_val t) := by
    have hterm : ∀ d ∈ S₁, stepRate t N S z d ≤
        Λ d / (2 * Real.log (M : ℝ) + Real.log (q : ℝ) + a_val t) := by
      intro d hd
      have hdM : d ∣ M := (mem_filter.mp hd).2
      unfold stepRate
      by_cases hproh : isProhibitedStep t N S z d
      · rw [if_pos hproh]; exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg hden1_pos.le
      · rw [if_neg hproh, if_pos hmark, if_pos hdM]; exact min_le_right _ _
    have hsubM : S₁ ⊆ M.divisors := fun d hd ↦
      Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2, hM_pos.ne'⟩
    calc ∑ d ∈ S₁, stepRate t N S z d
        ≤ ∑ d ∈ S₁, Λ d / (2 * Real.log (M : ℝ) + Real.log (q : ℝ) + a_val t) :=
          Finset.sum_le_sum hterm
      _ = (∑ d ∈ S₁, Λ d) / (2 * Real.log (M : ℝ) + Real.log (q : ℝ) + a_val t) := by
          simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul]
      _ ≤ (∑ d ∈ M.divisors, Λ d) / (2 * Real.log (M : ℝ) + Real.log (q : ℝ) + a_val t) :=
          div_le_div_of_nonneg_right
            (Finset.sum_le_sum_of_subset_of_nonneg hsubM fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg)
            hden1_pos.le
      _ = Real.log (M : ℝ) / (2 * Real.log (M : ℝ) + Real.log (q : ℝ) + a_val t) := by
          rw [ArithmeticFunction.vonMangoldt_sum]
  have hsum_notM : ∑ d ∈ z.divisors.filter (fun d ↦ ¬ (d ∣ M)), Λ d = Real.log (u : ℝ) := by
    have hpart := Finset.sum_filter_add_sum_filter_not z.divisors (fun d ↦ d ∣ M) Λ
    have hdvd_eq : z.divisors.filter (fun d ↦ d ∣ M) = M.divisors := by
      ext d; simp only [mem_filter, Nat.mem_divisors]
      exact ⟨fun h ↦ ⟨h.2, hM_pos.ne'⟩,
        fun h ↦ ⟨⟨h.1.trans ⟨u, hMu_eq.symm⟩, hz_pos.ne'⟩, h.1⟩⟩
    rw [hdvd_eq, ArithmeticFunction.vonMangoldt_sum, ArithmeticFunction.vonMangoldt_sum] at hpart
    have hlogz : Real.log (z : ℝ) = Real.log (M : ℝ) + Real.log (u : ℝ) := by
      rw [← hMu_eq, Nat.cast_mul, Real.log_mul (by exact_mod_cast hM_pos.ne') (by exact_mod_cast hu_pos.ne')]
    linarith
  by_cases hq1 : q = 1
  · have hS₂_empty : S₂ = ∅ := by
      ext d; simp only [S₂, mem_filter, notMem_empty, iff_false]; omega
    have hS₃_sub : S₃ ⊆ z.divisors.filter (fun d ↦ ¬ (d ∣ M)) := fun d hd ↦ by
      have h1 := mem_filter.mp hd
      exact mem_filter.mpr ⟨(mem_filter.mp h1.1).1, h1.2.1⟩
    have hS₃_le : ∑ d ∈ S₃, stepRate t N S z d ≤ Real.log (u : ℝ) / JVal N z := by
      calc ∑ d ∈ S₃, stepRate t N S z d
          ≤ ∑ d ∈ S₃, Λ d / JVal N z := Finset.sum_le_sum fun d _ ↦ stepRate_le_J hN hz
        _ = (∑ d ∈ S₃, Λ d) / JVal N z := by simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul]
        _ ≤ (∑ d ∈ z.divisors.filter (fun d ↦ ¬ (d ∣ M)), Λ d) / JVal N z :=
            div_le_div_of_nonneg_right
              (Finset.sum_le_sum_of_subset_of_nonneg hS₃_sub fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg)
              hJ.le
        _ = Real.log (u : ℝ) / JVal N z := by rw [hsum_notM]
    have hlogq0 : Real.log (q : ℝ) = 0 := by rw [hq1, Nat.cast_one, Real.log_one]
    rw [hlogq0, add_zero] at hS₁_le
    rw [hsum_split, hS₂_empty, Finset.sum_empty, add_zero]
    linarith [hcap_all.2.2.2.2 hq1]
  · have hq_gt1 : 1 < q := by have := hap.2.1; omega
    have hq_prime : Nat.Prime q := by
      have hpm := (prospMarker_bridge_inputs ht hN hS hspec).2.1
      rcases hpm with h1 | hpr
      · exact False.elim (hq1 h1)
      · exact hpr.1
    have hdstar_dvd_z : dstar ∣ z := by
      rw [← hMu_eq]
      have hqu : q ∣ u := hap.2.2.1
      have hfac_u : 1 ≤ u.factorization q :=
        (hq_prime.dvd_iff_one_le_factorization hu_pos.ne').mp hqu
      have hfac_z : M.factorization q + 1 ≤ (M * u).factorization q := by
        rw [Nat.factorization_mul hM_pos.ne' hu_pos.ne', Finsupp.add_apply]; omega
      exact (hq_prime.pow_dvd_iff_le_factorization (Nat.mul_ne_zero hM_pos.ne' hu_pos.ne')).mpr hfac_z
    have hdstar_not_M : ¬ (dstar ∣ M) := by
      intro hd
      have hle := (hq_prime.pow_dvd_iff_le_factorization hM_pos.ne').mp hd
      omega
    have hdstar_mem : dstar ∈ z.divisors.filter (fun d ↦ ¬ (d ∣ M)) :=
      mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdstar_dvd_z, hz_pos.ne'⟩, hdstar_not_M⟩
    have hΛ_dstar : Λ dstar = Real.log (q : ℝ) :=
      ArithmeticFunction.vonMangoldt_apply_pow (by omega : M.factorization q + 1 ≠ 0) |>.trans
        (ArithmeticFunction.vonMangoldt_apply_prime hq_prime)
    have hS₂_sub : S₂ ⊆ {dstar} := fun d hd ↦ mem_singleton.mpr (mem_filter.mp hd).2.2.2
    have hS₂_le : ∑ d ∈ S₂, stepRate t N S z d ≤
        Real.log (q : ℝ) / (2 * Real.log (M : ℝ) + Real.log (q : ℝ) - b_val t) := by
      have hterm : ∀ d ∈ S₂, stepRate t N S z d ≤
          Λ d / (2 * Real.log (M : ℝ) + Real.log (q : ℝ) - b_val t) := by
        intro d hd
        have hcond := (mem_filter.mp hd).2
        unfold stepRate
        by_cases hproh : isProhibitedStep t N S z d
        · rw [if_pos hproh]; exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg hden2_pos.le
        · rw [if_neg hproh, if_pos hmark, if_neg hcond.1, if_pos hcond.2]; exact min_le_right _ _
      calc ∑ d ∈ S₂, stepRate t N S z d
          ≤ ∑ d ∈ S₂, Λ d / (2 * Real.log (M : ℝ) + Real.log (q : ℝ) - b_val t) :=
            Finset.sum_le_sum hterm
        _ = (∑ d ∈ S₂, Λ d) / (2 * Real.log (M : ℝ) + Real.log (q : ℝ) - b_val t) := by
            simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul]
        _ ≤ (∑ d ∈ ({dstar} : Finset ℕ), Λ d) / (2 * Real.log (M : ℝ) + Real.log (q : ℝ) - b_val t) :=
            div_le_div_of_nonneg_right
              (Finset.sum_le_sum_of_subset_of_nonneg hS₂_sub fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg)
              hden2_pos.le
        _ = Real.log (q : ℝ) / (2 * Real.log (M : ℝ) + Real.log (q : ℝ) - b_val t) := by
            rw [Finset.sum_singleton, hΛ_dstar]
    have hS₃_sub : S₃ ⊆ (z.divisors.filter (fun d ↦ ¬ (d ∣ M))).erase dstar := by
      intro d hd
      have h1 := mem_filter.mp hd
      refine mem_erase.mpr ⟨?_, mem_filter.mpr ⟨(mem_filter.mp h1.1).1, h1.2.1⟩⟩
      intro heq
      exact h1.2.2 ⟨hq_gt1, heq⟩
    have hS₃_le : ∑ d ∈ S₃, stepRate t N S z d ≤ (Real.log (u : ℝ) - Real.log (q : ℝ)) / JVal N z := by
      calc ∑ d ∈ S₃, stepRate t N S z d
          ≤ ∑ d ∈ S₃, Λ d / JVal N z := Finset.sum_le_sum fun d _ ↦ stepRate_le_J hN hz
        _ = (∑ d ∈ S₃, Λ d) / JVal N z := by simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul]
        _ ≤ (∑ d ∈ (z.divisors.filter (fun d ↦ ¬ (d ∣ M))).erase dstar, Λ d) / JVal N z :=
            div_le_div_of_nonneg_right
              (Finset.sum_le_sum_of_subset_of_nonneg hS₃_sub fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg)
              hJ.le
        _ = (Real.log (u : ℝ) - Real.log (q : ℝ)) / JVal N z := by
            have herase := Finset.add_sum_erase (z.divisors.filter (fun d ↦ ¬ (d ∣ M))) Λ hdstar_mem
            rw [hsum_notM, hΛ_dstar] at herase
            congr 1; linarith
    rw [hsum_split]
    linarith [hcap_all.2.2.2.1 hq_gt1]

lemma sum_stepRate_at_res_le {t N z y : ℕ} {S : Finset ℕ}
    (ht : 2 ≤ t) (hN : N₀_val t ≤ N) (hS : IsEvenIndep t N S)
    (hres : isReservedBy t N S z y) :
    JVal N z = Real.log (N : ℝ) ∧
    (∑ d ∈ usualSteps t N z, stepRate t N S z d ≤ fVal t (oddPart y) / Real.log (N : ℝ)) ∧
    (∀ p, isLargePrime t N p → p ∣ y →
      ∑ d ∈ usualSteps t N z, stepRate t N S z d ≤ fVal t (oddPart y / p) / Real.log (N : ℝ)) := by
  classical
  have hy_mem := mem_Icc.mp (hS.1.1 hres.1)
  have hC_ge2 := twoPart_ge_two_of_even hy_mem.1 (hS.2 y hres.1)
  have hrp := resSlot_props ht hN hy_mem.1 hy_mem.2 (hS.2 y hres.1) hres.2.1.1
  rw [hres.2.2] at hrp
  have hN1m : 1000000 ≤ N := (N₀_ge_million t).trans hN
  have hZpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hJ_eq : JVal N z = Real.log (N : ℝ) := by
    unfold JVal; rw [min_eq_left (by linarith [hrp.2.2.2.1])]
  have hu_pos : 0 < oddPart y := oddPart_pos_of_pos hy_mem.1
  have hz_eq : z = (twoPart y - 1) * oddPart y := hres.2.2.symm
  set A_allow := (usualSteps t N z).filter (fun d ↦ ¬ (d ∣ lcmBelow t * (twoPart y - 1)))
  have hsum_eq_allow : ∑ d ∈ usualSteps t N z, stepRate t N S z d =
      ∑ d ∈ A_allow, stepRate t N S z d := by
    symm
    refine Finset.sum_subset (filter_subset _ _) fun d hd hna ↦ ?_
    have hdvd : d ∣ T_val t * (twoPart y - 1) := by
      simp only [A_allow, mem_filter] at hna
      push Not at hna
      exact hna hd
    unfold stepRate; rw [if_pos ⟨y, hres, hdvd⟩]
  refine ⟨hJ_eq, ?_, ?_⟩
  · have hsub : A_allow ⊆ ((twoPart y - 1) * oddPart y).divisors.filter
        (fun d ↦ t ≤ d ∧ ¬ (d ∣ lcmBelow t * (twoPart y - 1))) := by
      intro d hd
      simp only [A_allow, usualSteps, mem_filter] at hd
      rw [← hz_eq]
      exact mem_filter.mpr ⟨hd.1.1, hd.1.2.1, hd.2⟩
    rw [hsum_eq_allow]
    calc ∑ d ∈ A_allow, stepRate t N S z d
        ≤ ∑ d ∈ A_allow, Λ d / JVal N z := Finset.sum_le_sum fun d _ ↦ stepRate_le_J hN hrp.2.1
      _ = (∑ d ∈ A_allow, Λ d) / Real.log (N : ℝ) := by
          rw [hJ_eq]; simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul]
      _ ≤ (∑ d ∈ ((twoPart y - 1) * oddPart y).divisors.filter
            (fun d ↦ t ≤ d ∧ ¬ (d ∣ lcmBelow t * (twoPart y - 1))), Λ d) / Real.log (N : ℝ) :=
          div_le_div_of_nonneg_right
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg)
            hZpos.le
      _ = fVal t (oddPart y) / Real.log (N : ℝ) := by
          rw [sum_vonMangoldt_allowed_at_reservation hC_ge2 hu_pos]
  · intro p hp hpy
    have hpu : p ∣ oddPart y := largePrime_dvd_oddPart hN hp hpy
    have hw_pos : 0 < oddPart y / p := Nat.div_pos (Nat.le_of_dvd hu_pos hpu) hp.1.pos
    have hz_pos : 0 < z := (mem_Icc.mp (mem_filter.mp hrp.2.1).1).1
    have hz_leN : z ≤ N := (mem_Icc.mp (mem_filter.mp hrp.2.1).1).2
    have hpz : p ∣ z := by rw [hz_eq]; exact hpu.trans (dvd_mul_left _ _)
    have hz_div_eq : z / p = (twoPart y - 1) * (oddPart y / p) := by
      rw [hz_eq, Nat.mul_div_assoc _ hpu]
    have hsub : A_allow ⊆ ((twoPart y - 1) * (oddPart y / p)).divisors.filter
        (fun d ↦ t ≤ d ∧ ¬ (d ∣ lcmBelow t * (twoPart y - 1))) := by
      intro d hd
      have hdU := (mem_filter.mp hd).1
      have hndvd := (mem_filter.mp hd).2
      have hdd : d ∣ z / p := usualSteps_dvd_div_of_largePrime hN hz_pos hz_leN hp hpz hdU
      rw [hz_div_eq] at hdd
      refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdd, (Nat.mul_pos (by omega) hw_pos).ne'⟩, ?_, hndvd⟩
      exact (mem_filter.mp hdU).2.1
    rw [hsum_eq_allow]
    calc ∑ d ∈ A_allow, stepRate t N S z d
        ≤ ∑ d ∈ A_allow, Λ d / JVal N z := Finset.sum_le_sum fun d _ ↦ stepRate_le_J hN hrp.2.1
      _ = (∑ d ∈ A_allow, Λ d) / Real.log (N : ℝ) := by
          rw [hJ_eq]; simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul]
      _ ≤ (∑ d ∈ ((twoPart y - 1) * (oddPart y / p)).divisors.filter
            (fun d ↦ t ≤ d ∧ ¬ (d ∣ lcmBelow t * (twoPart y - 1))), Λ d) / Real.log (N : ℝ) :=
          div_le_div_of_nonneg_right
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg)
            hZpos.le
      _ = fVal t (oddPart y / p) / Real.log (N : ℝ) := by
          rw [sum_vonMangoldt_allowed_at_reservation hC_ge2 hw_pos]

lemma sum_stepRate_at_lp_le {t N z p : ℕ} {S : Finset ℕ}
    (hN : N₀_val t ≤ N) (hz : z ∈ oddIcc N) (hp : isLargePrime t N p) (hpz : p ∣ z) :
    ∑ d ∈ usualSteps t N z, stepRate t N S z d ≤ 1 - Real.log (p : ℝ) / Real.log (N : ℝ) := by
  have hz_mem := mem_Icc.mp (mem_filter.mp hz).1
  have hz_posR : (0 : ℝ) < (z : ℝ) := by exact_mod_cast hz_mem.1
  have hJ : 0 < JVal N z := JVal_pos_of_mem_oddIcc hN hz
  have hN1m : 1000000 ≤ N := (N₀_ge_million t).trans hN
  have hZpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hm_pos : 0 < z / p := Nat.div_pos (Nat.le_of_dvd hz_mem.1 hpz) hp.1.pos
  have hsub : usualSteps t N z ⊆ (z / p).divisors := fun d hd ↦
    Nat.mem_divisors.mpr ⟨usualSteps_dvd_div_of_largePrime hN hz_mem.1 hz_mem.2 hp hpz hd, hm_pos.ne'⟩
  have hle_log : ∑ d ∈ usualSteps t N z, stepRate t N S z d ≤ Real.log ((z / p : ℕ) : ℝ) / JVal N z := by
    calc ∑ d ∈ usualSteps t N z, stepRate t N S z d
        ≤ ∑ d ∈ usualSteps t N z, Λ d / JVal N z := Finset.sum_le_sum fun d _ ↦ stepRate_le_J hN hz
      _ = (∑ d ∈ usualSteps t N z, Λ d) / JVal N z := by simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul]
      _ ≤ (∑ d ∈ (z / p).divisors, Λ d) / JVal N z :=
          div_le_div_of_nonneg_right
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg)
            hJ.le
      _ = Real.log ((z / p : ℕ) : ℝ) / JVal N z := by rw [ArithmeticFunction.vonMangoldt_sum]
  refine hle_log.trans ?_
  have hzp_eq : (z : ℝ) = (p : ℝ) * ((z / p : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mul_div_cancel' hpz).symm
  have hlog_zp : Real.log ((z / p : ℕ) : ℝ) = Real.log (z : ℝ) - Real.log (p : ℝ) := by
    have h1 := congrArg Real.log hzp_eq
    rw [Real.log_mul (by exact_mod_cast hp.1.pos.ne') (by exact_mod_cast hm_pos.ne')] at h1
    linarith
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.1.one_lt)
  by_cases h4z : (N : ℝ) ≤ 4 * (z : ℝ)
  · have hJ_eq : JVal N z = Real.log (N : ℝ) := by unfold JVal; rw [min_eq_left h4z]
    rw [hJ_eq, hlog_zp, sub_div]
    have hlogz_le : Real.log (z : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log hz_posR (by exact_mod_cast hz_mem.2)
    have : Real.log (z : ℝ) / Real.log (N : ℝ) ≤ 1 := (div_le_one hZpos).mpr hlogz_le
    linarith
  · push Not at h4z
    have hJ_eq : JVal N z = Real.log (4 * (z : ℝ)) := by unfold JVal; rw [min_eq_right h4z.le]
    rw [hJ_eq]
    have hlog4z_le : Real.log (4 * (z : ℝ)) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by positivity) h4z.le
    have hlog4z_eq : Real.log (4 * (z : ℝ)) - Real.log ((z / p : ℕ) : ℝ) = Real.log (4 * (p : ℝ)) := by
      rw [Real.log_mul (by norm_num) hz_posR.ne',
          Real.log_mul (by norm_num) (by exact_mod_cast hp.1.pos.ne'), hlog_zp]
      ring
    have hlog4z_pos : 0 < Real.log (4 * (z : ℝ)) := by rwa [← hJ_eq]
    have hrew : Real.log ((z / p : ℕ) : ℝ) / Real.log (4 * (z : ℝ)) =
        1 - Real.log (4 * (p : ℝ)) / Real.log (4 * (z : ℝ)) := by
      rw [← hlog4z_eq, sub_div, div_self hlog4z_pos.ne']; ring
    rw [hrew]
    have h1 : Real.log (p : ℝ) ≤ Real.log (4 * (p : ℝ)) :=
      Real.log_le_log (by exact_mod_cast hp.1.pos) (by
        have : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p; linarith)
    have h2 : Real.log (p : ℝ) / Real.log (N : ℝ) ≤ Real.log (4 * (p : ℝ)) / Real.log (4 * (z : ℝ)) := by
      calc Real.log (p : ℝ) / Real.log (N : ℝ)
          ≤ Real.log (p : ℝ) / Real.log (4 * (z : ℝ)) :=
            div_le_div_of_nonneg_left hlogp_pos.le hlog4z_pos hlog4z_le
        _ ≤ Real.log (4 * (p : ℝ)) / Real.log (4 * (z : ℝ)) :=
            div_le_div_of_nonneg_right h1 hlog4z_pos.le
    linarith

/-! ## 3. Global Weight Function `totalWeight = wBudget + wMark + wRes + wLP` -/

noncomputable def budgetWeight (t N : ℕ) (S : Finset ℕ) (y z d : ℕ) : ℝ :=
  open scoped Classical in
  if y + d = z ∨ z + d = y then stepRate t N S z d
  else if (y + 3 * d = z ∨ z + 3 * d = y) ∧ 4 * d ∣ y ∧ 3 * d ∣ y then stepRate t N S z d
  else 0

noncomputable def wBudget (t N : ℕ) (S : Finset ℕ) (y z : ℕ) : ℝ :=
  ∑ d ∈ usualSteps t N z, budgetWeight t N S y z d

noncomputable def wMark (t N : ℕ) (S : Finset ℕ) (x z : ℕ) : ℝ :=
  open scoped Classical in
  if hasRetainedMarker t N S z ∧ markerWinner t N S z = x then sOrd t N S x else 0

noncomputable def wRes (t N : ℕ) (S : Finset ℕ) (y z : ℕ) : ℝ :=
  open scoped Classical in
  if isReservedBy t N S z y then
    if isUpperStrip t N y then
      1 - fVal t (oddPart y) / Real.log (N : ℝ)
    else if isUpperE1 t N y then
      if hasRetainedMarker t N S z then
        if qOrd t N S (markerWinner t N S z) = 1 then
          max 0 (min (1 - fVal t (oddPart y) / Real.log (N : ℝ))
            (1 - (∑ d ∈ usualSteps t N z, stepRate t N S z d) - sOrd t N S (markerWinner t N S z)))
        else 0
      else
        1 - fVal t (oddPart y) / Real.log (N : ℝ)
    else if isUpperLP t N y ∧ largePrimeOf t N y < oddPart y then
      1 / 2 - fVal t (oddPart y / largePrimeOf t N y) / Real.log (N : ℝ)
    else 0
  else 0

noncomputable def wLP (t N : ℕ) (_S : Finset ℕ) (y z : ℕ) : ℝ :=
  open scoped Classical in
  if hasLargePrime t N y ∧ largePrimeOf t N y ∣ z then
    if isPairedLP t N y ∧ (y + largePrimeOf t N y = z ∨ z + largePrimeOf t N y = y) then 1 / 2
    else if isUpperLP t N y then
      if hasRetainedRes t N y ∧ oddPart y = largePrimeOf t N y ∧ z + largePrimeOf t N y = y then 1
      else if isLowDyadicUpper t N y ∧ isOmittedUpper y ∧
          (z + largePrimeOf t N y = y ∨ z + 3 * largePrimeOf t N y = y) then 1 / 2
      else if hasRetainedRes t N y ∧ largePrimeOf t N y < oddPart y ∧ z + largePrimeOf t N y = y then
        Real.log (largePrimeOf t N y : ℝ) / Real.log (N : ℝ)
      else 0
    else 0
  else 0

noncomputable def totalWeight (t N : ℕ) (S : Finset ℕ) (x z : ℕ) : ℝ :=
  wBudget t N S x z + wMark t N S x z + wRes t N S x z + wLP t N S x z

/-! ## 4. Nonnegativity, Support (`Adj t x z`), and Budget Uniqueness -/

lemma fVal_le_log {t u : ℕ} (hu : 0 < u) : fVal t u ≤ Real.log (u : ℝ) := by
  unfold fVal
  have h1 : 1 ≤ Nat.gcd u (lcmBelow t) := Nat.gcd_pos_of_pos_left _ hu
  have h2 : 0 ≤ Real.log (Nat.gcd u (lcmBelow t) : ℝ) := Real.log_nonneg (by exact_mod_cast h1)
  linarith

lemma budgetWeight_unique {t N z d y₁ y₂ : ℕ} {S : Finset ℕ}
    (hS : IsEvenIndep t N S) (hz : z ∈ oddIcc N) (hd : d ∈ usualSteps t N z)
    (hy₁ : y₁ ∈ S) (hy₂ : y₂ ∈ S)
    (h1 : budgetWeight t N S y₁ z d ≠ 0) (h2 : budgetWeight t N S y₂ z d ≠ 0) :
    y₁ = y₂ := by
  classical
  simp only [usualSteps, mem_filter, Nat.mem_divisors] at hd
  obtain ⟨⟨hdz, hz0⟩, hdt, _, _⟩ := hd
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdz (Nat.pos_of_ne_zero hz0)
  have hz_odd : Odd z := (mem_filter.mp hz).2
  have hd_odd : Odd d := odd_of_dvd_odd hz_odd hdz
  have hclaim : ∀ y, budgetWeight t N S y z d ≠ 0 →
      (y + d = z ∨ z + d = y) ∨ ((y + 3 * d = z ∨ z + 3 * d = y) ∧ 4 * d ∣ y ∧ 3 * d ∣ y) := by
    intro y hne
    unfold budgetWeight at hne
    split_ifs at hne with ha hb
    · exact Or.inl ha
    · exact Or.inr hb
    · exact False.elim (hne rfl)
  rcases hclaim y₁ h1 with hd1 | ⟨hs1, h41, _⟩ <;> rcases hclaim y₂ h2 with hd2 | ⟨hs2, h42, _⟩
  · rcases hd1 with h1' | h1' <;> rcases hd2 with h2' | h2'
    · omega
    · exfalso
      have h1m := mem_Icc.mp (hS.1.1 hy₁)
      have hlt : d < z := by omega
      have hsub1 : z - d = y₁ := by omega
      exact not_both_step_neighbors hS.1 hz_odd hd_odd hdz (by omega) hlt
        ⟨hsub1 ▸ hy₁, h2' ▸ hy₂⟩
    · exfalso
      have h2m := mem_Icc.mp (hS.1.1 hy₂)
      have hlt : d < z := by omega
      have hsub2 : z - d = y₂ := by omega
      exact not_both_step_neighbors hS.1 hz_odd hd_odd hdz (by omega) hlt
        ⟨hsub2 ▸ hy₂, h1' ▸ hy₁⟩
    · omega
  · exfalso
    rcases hs2 with h2add | h2sub
    · have hex := subst_add_excludes_ordinary hS.1 hy₂ hd_pos hdt h42
      rw [h2add] at hex
      rcases hd1 with h1' | h1'
      · have heq : z - d = y₁ := by omega
        exact hex.1 (heq ▸ hy₁)
      · exact hex.2 (h1' ▸ hy₁)
    · have hex := subst_sub_excludes_ordinary hS.1 hy₂ hd_pos hdt h42
      have hsub : y₂ - 3 * d = z := by omega
      rw [hsub] at hex
      rcases hd1 with h1' | h1'
      · have heq : z - d = y₁ := by omega
        exact hex.2 (heq ▸ hy₁)
      · exact hex.1 (h1' ▸ hy₁)
  · exfalso
    rcases hs1 with h1add | h1sub
    · have hex := subst_add_excludes_ordinary hS.1 hy₁ hd_pos hdt h41
      rw [h1add] at hex
      rcases hd2 with h2' | h2'
      · have heq : z - d = y₂ := by omega
        exact hex.1 (heq ▸ hy₂)
      · exact hex.2 (h2' ▸ hy₂)
    · have hex := subst_sub_excludes_ordinary hS.1 hy₁ hd_pos hdt h41
      have hsub : y₁ - 3 * d = z := by omega
      rw [hsub] at hex
      rcases hd2 with h2' | h2'
      · have heq : z - d = y₂ := by omega
        exact hex.2 (heq ▸ hy₂)
      · exact hex.1 (h2' ▸ hy₂)
  · exact subst_3d_unique hd_pos h41 h42
      (by rcases hs1 with h | h; exact Or.inr h; exact Or.inl h)
      (by rcases hs2 with h | h; exact Or.inr h; exact Or.inl h)

lemma sum_wBudget_le_sum_stepRate {t N z : ℕ} {S : Finset ℕ}
    (ht : 2 ≤ t) (hN : N₀_val t ≤ N) (hS : IsEvenIndep t N S) (hz : z ∈ oddIcc N) :
    ∑ y ∈ S, wBudget t N S y z ≤ ∑ d ∈ usualSteps t N z, stepRate t N S z d := by
  unfold wBudget
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun d hd ↦ ?_
  have hsr_nn : 0 ≤ stepRate t N S z d := stepRate_nonneg ht hN hS hz
  by_cases hex : ∃ y ∈ S, budgetWeight t N S y z d ≠ 0
  · rcases hex with ⟨y₀, hy₀, hne⟩
    have hsingle : ∑ y ∈ S, budgetWeight t N S y z d = budgetWeight t N S y₀ z d := by
      refine Finset.sum_eq_single y₀ ?_ (fun h ↦ False.elim (h hy₀))
      intro y hy hyne
      by_contra h0
      exact hyne (budgetWeight_unique hS hz hd hy hy₀ h0 hne)
    rw [hsingle]
    classical
    unfold budgetWeight
    split_ifs <;> linarith
  · push Not at hex
    rw [Finset.sum_eq_zero hex]
    exact hsr_nn

theorem totalWeight_nonneg {t N x z : ℕ} {S : Finset ℕ}
    (ht : 2 ≤ t) (hN : N₀_val t ≤ N) (hS : IsEvenIndep t N S)
    (hx : x ∈ S) (hz : z ∈ oddIcc N) :
    0 ≤ totalWeight t N S x z := by
  classical
  have hx_mem := mem_Icc.mp (hS.1.1 hx)
  have hN1m : 1000000 ≤ N := (N₀_ge_million t).trans hN
  have hZpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have h1 : 0 ≤ wBudget t N S x z := by
    refine Finset.sum_nonneg fun d _ ↦ ?_
    unfold budgetWeight
    split_ifs <;> first | exact le_rfl | exact stepRate_nonneg ht hN hS hz
  have h2 : 0 ≤ wMark t N S x z := by
    unfold wMark
    split_ifs
    · exact le_max_left 0 _
    · exact le_rfl
  have h3 : 0 ≤ wRes t N S x z := by
    unfold wRes
    by_cases hres : isReservedBy t N S z x
    · rw [if_pos hres]
      have hu_pos : 0 < oddPart x := oddPart_pos_of_pos hx_mem.1
      have hu_le_N : oddPart x ≤ N := (Nat.le_of_dvd hx_mem.1 (oddPart_dvd_self x)).trans hx_mem.2
      have hfle : fVal t (oddPart x) ≤ Real.log (N : ℝ) :=
        (fVal_le_log hu_pos).trans (Real.log_le_log (by exact_mod_cast hu_pos) (by exact_mod_cast hu_le_N))
      have h1sub : 0 ≤ 1 - fVal t (oddPart x) / Real.log (N : ℝ) := by
        rw [sub_nonneg, div_le_one hZpos]; exact hfle
      by_cases hstrip : isUpperStrip t N x
      · rw [if_pos hstrip]; exact h1sub
      · rw [if_neg hstrip]
        by_cases he1 : isUpperE1 t N x
        · rw [if_pos he1]
          split_ifs
          · exact le_max_left 0 _
          · exact le_rfl
          · exact h1sub
        · rw [if_neg he1]
          by_cases hlp : isUpperLP t N x ∧ largePrimeOf t N x < oddPart x
          · rw [if_pos hlp]
            set p := largePrimeOf t N x
            have hlp_has : hasLargePrime t N x := by
              rcases hlp.1.2 with ⟨q, hq, hqx, _⟩; exact ⟨q, hq, hqx⟩
            obtain ⟨hp, _⟩ := largePrimeOf_spec hlp_has
            have hw_pos : 0 < oddPart x / p := Nat.div_pos (by omega) hp.1.pos
            have hwp_le_N : (oddPart x / p) * p ≤ N :=
              (Nat.div_mul_le_self _ _).trans hu_le_N
            have hw2_lt_N : ((oddPart x / p : ℕ) : ℝ) ^ 2 < (N : ℝ) := by
              have hPpos := P_val_pos hN
              have hsqN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < N))
              have hp_gt_sqN : Real.sqrt (N : ℝ) < (p : ℝ) := by
                have h1 : Real.sqrt (N : ℝ) < P_val t N := by
                  unfold P_val
                  have hH : (10 : ℝ) ≤ (H_val t : ℝ) := by exact_mod_cast H_val_ge_ten t
                  nlinarith
                exact lt_trans h1 hp.2.1
              have hwpR : ((oddPart x / p : ℕ) : ℝ) * (p : ℝ) ≤ (N : ℝ) := by exact_mod_cast hwp_le_N
              have hw_posR : (0 : ℝ) < ((oddPart x / p : ℕ) : ℝ) := by exact_mod_cast hw_pos
              have hw_lt_sqN : ((oddPart x / p : ℕ) : ℝ) < Real.sqrt (N : ℝ) := by
                have hmul : ((oddPart x / p : ℕ) : ℝ) * Real.sqrt (N : ℝ) < Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) := by
                  rw [Real.mul_self_sqrt (by exact_mod_cast (by omega : 0 ≤ N))]
                  nlinarith
                nlinarith
              have hsq := pow_lt_pow_left₀ hw_lt_sqN (Nat.cast_nonneg _) (by norm_num : 2 ≠ 0)
              rwa [Real.sq_sqrt (by exact_mod_cast (by omega : 0 ≤ N))] at hsq
            have hlogw : Real.log ((oddPart x / p : ℕ) : ℝ) < Real.log (N : ℝ) / 2 := by
              have h := Real.log_lt_log (by positivity) hw2_lt_N
              rw [Real.log_pow] at h; push_cast at h; linarith
            have hfw : fVal t (oddPart x / p) ≤ Real.log (N : ℝ) / 2 :=
              (fVal_le_log hw_pos).trans hlogw.le
            have : fVal t (oddPart x / p) / Real.log (N : ℝ) ≤ 1 / 2 := by
              rw [div_le_iff₀ hZpos]; linarith
            linarith
          · rw [if_neg hlp]
    · rw [if_neg hres]
  have h4 : 0 ≤ wLP t N S x z := by
    unfold wLP
    by_cases hlp : hasLargePrime t N x ∧ largePrimeOf t N x ∣ z
    · rw [if_pos hlp]
      have hp_spec := (largePrimeOf_spec hlp.1).1
      split_ifs
      · norm_num
      · norm_num
      · norm_num
      · exact div_nonneg (Real.log_nonneg (by exact_mod_cast hp_spec.1.one_le)) hZpos.le
      · exact le_rfl
      · exact le_rfl
    · rw [if_neg hlp]
  unfold totalWeight; linarith

theorem totalWeight_supp {t N x z : ℕ} {S : Finset ℕ}
    (ht : 2 ≤ t) (hN : N₀_val t ≤ N) (hS : IsEvenIndep t N S)
    (hx : x ∈ S) (hz : z ∈ oddIcc N) (hne : totalWeight t N S x z ≠ 0) :
    Adj t x z := by
  classical
  have hx_mem := mem_Icc.mp (hS.1.1 hx)
  have hz_mem := mem_Icc.mp (mem_filter.mp hz).1
  have hor : wBudget t N S x z ≠ 0 ∨ wMark t N S x z ≠ 0 ∨ wRes t N S x z ≠ 0 ∨ wLP t N S x z ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    unfold totalWeight
    rw [hall.1, hall.2.1, hall.2.2.1, hall.2.2.2]; ring
  rcases hor with hB | hM | hR | hL
  · obtain ⟨d, hd, hdb⟩ : ∃ d ∈ usualSteps t N z, budgetWeight t N S x z d ≠ 0 := by
      by_contra hall; push Not at hall
      exact hB (Finset.sum_eq_zero hall)
    simp only [usualSteps, mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨hdz, _⟩, hdt, _, _⟩ := hd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdz hz_mem.1
    unfold budgetWeight at hdb
    split_ifs at hdb with hdir hsub
    · rcases hdir with hadd | hsub'
      · have hdx : d ∣ x := by
          have : z - d = x := by omega
          rw [← this]; exact Nat.dvd_sub hdz dvd_rfl
        rw [← hadd]; exact adj_of_add_step hd_pos hdt hdx
      · have hdx : d ∣ x := by rw [← hsub']; exact dvd_add hdz dvd_rfl
        have hz_eq : z = x - d := by omega
        rw [hz_eq]; exact adj_of_sub_step hd_pos (by omega) hdt hdx
    · rcases hsub with ⟨h3eq, _, h3dx⟩
      rcases h3eq with hadd | hsub'
      · rw [← hadd]; exact adj_of_add_step (by omega) (by omega) h3dx
      · have hz_eq : z = x - 3 * d := by omega
        rw [hz_eq]; exact adj_of_sub_step (by omega) (by omega) (by omega) h3dx
    · exact False.elim (hdb rfl)
  · unfold wMark at hM
    by_cases hcond : hasRetainedMarker t N S z ∧ markerWinner t N S z = x
    · have hspec := (markerWinner_spec hcond.1.2).1
      rw [hcond.2] at hspec
      have hap := active_marker_props ht hN hS hspec.1 hspec.2.1 hspec.2.2.1 hspec.2.2.2.1
      have hCu := twoPart_mul_oddPart x
      rcases hspec.2.2.2.2 with hzm | hzp
      · have hz_eq : z = (twoPart x - 1) * oddPart x := by rw [Nat.sub_mul, one_mul, hCu]; omega
        rw [hz_eq]; exact (hap.2.2.2.2.2 (twoPart x - 1) (Or.inl rfl)).2.1
      · have hz_eq : z = (twoPart x + 1) * oddPart x := by rw [add_mul, one_mul, hCu]; omega
        rw [hz_eq]; exact (hap.2.2.2.2.2 (twoPart x + 1) (Or.inr rfl)).2.1
    · rw [if_neg hcond] at hM; exact False.elim (hM rfl)
  · unfold wRes at hR
    by_cases hres : isReservedBy t N S z x
    · have hrp := resSlot_props ht hN hx_mem.1 hx_mem.2 (hS.2 x hx) hres.2.1.1
      rw [← hres.2.2]; exact hrp.2.2.1
    · rw [if_neg hres] at hR; exact False.elim (hR rfl)
  · unfold wLP at hL
    by_cases hlp : hasLargePrime t N x ∧ largePrimeOf t N x ∣ z
    · rw [if_pos hlp] at hL
      obtain ⟨hp, hpx⟩ := largePrimeOf_spec hlp.1
      have htp := largePrime_ge_t ht hN hp
      split_ifs at hL with hpair hup h1 h2 h3
      · rcases hpair.2 with hadd | hsub
        · rw [← hadd]; exact adj_of_add_step hp.1.pos htp hpx
        · have hz_eq : z = x - largePrimeOf t N x := by omega
          rw [hz_eq]; exact adj_of_sub_step hp.1.pos (by omega) htp hpx
      · have hz_eq : z = x - largePrimeOf t N x := by omega
        rw [hz_eq]; exact adj_of_sub_step hp.1.pos (by omega) htp hpx
      · rcases h2.2.2 with hsub | hsub3
        · have hz_eq : z = x - largePrimeOf t N x := by omega
          rw [hz_eq]; exact adj_of_sub_step hp.1.pos (by omega) htp hpx
        · have hp_gt3 : 3 < largePrimeOf t N x := by
            have hP2 := P_sq_gt_N_add_one hN
            have hPpos := P_val_pos hN
            have hNR : (1000000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (N₀_ge_million t).trans hN
            have : (3 : ℝ) < P_val t N := by nlinarith
            exact_mod_cast lt_trans this hp.2.1
          have hcop3p : Nat.Coprime 3 (largePrimeOf t N x) :=
            Nat.prime_three.coprime_iff_not_dvd.mpr fun h3p ↦ by
              have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp.1).mp h3p; omega
          have h3x : 3 ∣ x := h2.2.1.2.trans (oddPart_dvd_self x)
          have h3px : 3 * largePrimeOf t N x ∣ x := hcop3p.mul_dvd_of_dvd_of_dvd h3x hpx
          have hz_eq : z = x - 3 * largePrimeOf t N x := by omega
          have h3p_pos : 0 < 3 * largePrimeOf t N x := by have := hp.1.pos; omega
          have h3p_lt : 3 * largePrimeOf t N x < x := by omega
          have ht_le_3p : t ≤ 3 * largePrimeOf t N x := by omega
          rw [hz_eq]; exact adj_of_sub_step h3p_pos h3p_lt ht_le_3p h3px
      · have hz_eq : z = x - largePrimeOf t N x := by omega
        rw [hz_eq]; exact adj_of_sub_step hp.1.pos (by omega) htp hpx
      · exact False.elim (hL rfl)
      · exact False.elim (hL rfl)
    · rw [if_neg hlp] at hL; exact False.elim (hL rfl)

/-! ## 5. Master Slot Capacity Theorem (`∑ x ∈ S, totalWeight t N S x z ≤ 1`) -/

/-- Helper: Case 1 of `totalWeight_cap` (when a large prime `p` divides `z`). -/
private lemma totalWeight_cap_of_lp {t N z p : ℕ} {S : Finset ℕ}
    (ht : 2 ≤ t) (hN : N₀_val t ≤ N) (hS : IsEvenIndep t N S) (hz : z ∈ oddIcc N)
    (hp : isLargePrime t N p) (hpz : p ∣ z) :
    (∑ x ∈ S, wBudget t N S x z) +
    (∑ x ∈ S, wMark t N S x z) +
    (∑ x ∈ S, wRes t N S x z) +
    (∑ x ∈ S, wLP t N S x z) ≤ 1 := by
  classical
  have hz_mem := mem_Icc.mp (mem_filter.mp hz).1
  have hz_odd : Odd z := (mem_filter.mp hz).2
  have hp_odd := largePrime_odd hN hp
  have htp := largePrime_ge_t ht hN hp
  have hrho_half := largePrime_rho_gt_half hN hp
  have hB_le := sum_wBudget_le_sum_stepRate ht hN hS hz
  have hB_lp := sum_stepRate_at_lp_le (S := S) hN hz hp hpz
  -- `∑ wMark = 0` (`no_large_prime_dvd_marker`)!
  have hM_zero : ∑ x ∈ S, wMark t N S x z = 0 := by
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    unfold wMark
    rw [if_neg]
    rintro ⟨hmk, _⟩
    have hspec := (markerWinner_spec hmk.2).1
    set w := markerWinner t N S z
    have hw_mem := mem_Icc.mp (hS.1.1 hspec.1)
    have hCu := twoPart_mul_oddPart w
    rcases hspec.2.2.2.2 with hzm | hzp
    · have hz_eq : z = (twoPart w - 1) * oddPart w := by rw [Nat.sub_mul, one_mul, hCu]; omega
      rw [hz_eq] at hpz
      exact no_large_prime_dvd_marker hw_mem.1 hw_mem.2 (hS.2 w hspec.1)
        (isOrdinary_not_hasLargePrime hspec.2.1) (Or.inl rfl) hp hpz
    · have hz_eq : z = (twoPart w + 1) * oddPart w := by rw [add_mul, one_mul, hCu]; omega
      rw [hz_eq] at hpz
      exact no_large_prime_dvd_marker hw_mem.1 hw_mem.2 (hS.2 w hspec.1)
        (isOrdinary_not_hasLargePrime hspec.2.1) (Or.inr rfl) hp hpz
  -- Every `x ∈ S` with `wLP x z ≠ 0` has `largePrimeOf t N x = p`!
  have hlp_eq_p : ∀ x ∈ S, wLP t N S x z ≠ 0 → largePrimeOf t N x = p := by
    intro x _ hne
    unfold wLP at hne
    by_cases hcond : hasLargePrime t N x ∧ largePrimeOf t N x ∣ z
    · exact largePrime_unique hN hz_mem.1 hz_mem.2 (largePrimeOf_spec hcond.1).1 hp hcond.2 hpz
    · rw [if_neg hcond] at hne; exact False.elim (hne rfl)
  -- At most one `x ∈ S` satisfies `x + p = z ∨ z + p = x`!
  have hpair_uniq : ∀ x₁ ∈ S, ∀ x₂ ∈ S,
      (x₁ + p = z ∨ z + p = x₁) → (x₂ + p = z ∨ z + p = x₂) → x₁ = x₂ := by
    intro x₁ hx₁ x₂ hx₂ h1 h2
    rcases h1 with h1' | h1' <;> rcases h2 with h2' | h2'
    · omega
    · exfalso
      have h1m := mem_Icc.mp (hS.1.1 hx₁)
      have hsub1 : z - p = x₁ := by omega
      exact not_both_step_neighbors hS.1 hz_odd hp_odd hpz (by omega) (by omega)
        ⟨hsub1 ▸ hx₁, h2' ▸ hx₂⟩
    · exfalso
      have h2m := mem_Icc.mp (hS.1.1 hx₂)
      have hsub2 : z - p = x₂ := by omega
      exact not_both_step_neighbors hS.1 hz_odd hp_odd hpz (by omega) (by omega)
        ⟨hsub2 ▸ hx₂, h1' ▸ hx₁⟩
    · omega
  -- At most one `y ∈ S` satisfies `isUpperLP t N y ∧ largePrimeOf t N y = p`!
  have hup_uniq : ∀ y₁ ∈ S, ∀ y₂ ∈ S,
      isUpperLP t N y₁ → largePrimeOf t N y₁ = p →
      isUpperLP t N y₂ → largePrimeOf t N y₂ = p → y₁ = y₂ := by
    intro y₁ hy₁ y₂ hy₂ hu1 hp1 hu2 hp2
    have h1m := mem_Icc.mp (hS.1.1 hy₁)
    have h2m := mem_Icc.mp (hS.1.1 hy₂)
    have hpy1 : p ∣ y₁ := by
      rcases hu1.2 with ⟨q, hq, hqy, _⟩
      have hqp := largePrimeOf_eq_of hN h1m.1 h1m.2 hq hqy
      rwa [← hp1, hqp]
    have hpy2 : p ∣ y₂ := by
      rcases hu2.2 with ⟨q, hq, hqy, _⟩
      have hqp := largePrimeOf_eq_of hN h2m.1 h2m.2 hq hqy
      rwa [← hp2, hqp]
    have hr1 : N - y₁ < p := by
      rcases hu1.2 with ⟨q, hq, hqy, hrq⟩
      have hqp := largePrimeOf_eq_of hN h1m.1 h1m.2 hq hqy
      rwa [← hp1, hqp]
    have hr2 : N - y₂ < p := by
      rcases hu2.2 with ⟨q, hq, hqy, hrq⟩
      have hqp := largePrimeOf_eq_of hN h2m.1 h2m.2 hq hqy
      rwa [← hp2, hqp]
    exact eq_of_dvd_and_near_top h1m.2 h2m.2 hr1 hr2 hpy1 hpy2
  -- Helper: if NO upper LP multiple of `p` has `wLP ≠ 0`, then `∑ x ∈ S, wLP x z ≤ 1/2`!
  have hpair_only_bound : (∀ x ∈ S, isUpperLP t N x → largePrimeOf t N x = p → wLP t N S x z = 0) →
      ∑ x ∈ S, wLP t N S x z ≤ 1 / 2 := by
    intro hno_up
    have hchar : ∀ x ∈ S, wLP t N S x z ≠ 0 →
        (x + p = z ∨ z + p = x) ∧ wLP t N S x z = 1 / 2 := by
      intro x hx hne
      have hxp := hlp_eq_p x hx hne
      unfold wLP at hne ⊢
      by_cases hcond : hasLargePrime t N x ∧ largePrimeOf t N x ∣ z
      · rw [if_pos hcond] at hne ⊢
        by_cases hpair : isPairedLP t N x ∧ (x + largePrimeOf t N x = z ∨ z + largePrimeOf t N x = x)
        · rw [if_pos hpair]; rw [hxp] at hpair; exact ⟨hpair.2, rfl⟩
        · rw [if_neg hpair] at hne
          by_cases hup : isUpperLP t N x
          · exfalso
            have h0 := hno_up x hx hup hxp
            unfold wLP at h0
            rw [if_pos hcond, if_neg hpair] at h0
            exact hne h0
          · rw [if_neg hup] at hne; exact False.elim (hne rfl)
      · rw [if_neg hcond] at hne; exact False.elim (hne rfl)
    by_cases hexp : ∃ x ∈ S, wLP t N S x z ≠ 0
    · rcases hexp with ⟨x₀, hx₀, hne⟩
      have hsingle : ∑ x ∈ S, wLP t N S x z = wLP t N S x₀ z := by
        refine Finset.sum_eq_single x₀ ?_ (fun h ↦ False.elim (h hx₀))
        intro x hx hne'
        by_contra h0
        exact hne' (hpair_uniq x hx x₀ hx₀ (hchar x hx h0).1 (hchar x₀ hx₀ hne).1)
      rw [hsingle, (hchar x₀ hx₀ hne).2]
    · push Not at hexp
      rw [Finset.sum_eq_zero hexp]; norm_num
  -- Split on whether `∃ y ∈ S, isUpperLP t N y ∧ largePrimeOf t N y = p`!
  by_cases hex_up : ∃ y ∈ S, isUpperLP t N y ∧ largePrimeOf t N y = p
  · rcases hex_up with ⟨y, hyS, hy_up, hy_p⟩
    have hy_mem := mem_Icc.mp (hS.1.1 hyS)
    have hpy : p ∣ y := by
      rcases hy_up.2 with ⟨q, hq, hqy, _⟩
      have hqp := largePrimeOf_eq_of hN hy_mem.1 hy_mem.2 hq hqy
      rwa [← hy_p, hqp]
    have hry : N - y < p := by
      rcases hy_up.2 with ⟨q, hq, hqy, hrq⟩
      have hqp := largePrimeOf_eq_of hN hy_mem.1 hy_mem.2 hq hqy
      rwa [← hy_p, hqp]
    have hnot_pair_y : ¬ isPairedLP t N y := by
      rintro ⟨_, q, hq, hqy, hge⟩
      have hqp := largePrimeOf_eq_of hN hy_mem.1 hy_mem.2 hq hqy
      rw [← hqp, hy_p] at hge; omega
    have hres_only_y : ∀ x ∈ S, isReservedBy t N S z x → x = y := by
      intro x hxS hres
      obtain ⟨hx_up, hx_p⟩ := reserved_by_largePrime_isUpperLP hN hS hres hp hpz
      exact hup_uniq x hxS y hyS hx_up hx_p hy_up hy_p
    -- Position (i): `z + p = y`
    by_cases hz_yp : z + p = y
    · have hno_other_LP : ∀ x ∈ S, x ≠ y → wLP t N S x z = 0 := by
        intro x hxS hxy
        by_contra hne
        have hxp := hlp_eq_p x hxS hne
        unfold wLP at hne
        by_cases hcond : hasLargePrime t N x ∧ largePrimeOf t N x ∣ z
        · rw [if_pos hcond] at hne
          by_cases hpair : isPairedLP t N x ∧ (x + largePrimeOf t N x = z ∨ z + largePrimeOf t N x = x)
          · rw [hxp] at hpair
            rcases hpair.2 with hadd | hsub
            · have h2py : 2 * p ∣ y :=
                (Nat.coprime_two_left.mpr hp_odd).mul_dvd_of_dvd_of_dvd
                  (even_iff_two_dvd.mp (hS.2 y hyS)) hpy
              have hx_mem := mem_Icc.mp (hS.1.1 hxS)
              have hx_eq : x = y - 2 * p := by omega
              have h2p_pos : 0 < 2 * p := by have := hp.1.pos; omega
              have h2p_lt : 2 * p < y := by omega
              exact (isValidSet_iff_indep.mp hS.1).2 y hyS x hxS
                (by rw [hx_eq]; exact adj_of_sub_step h2p_pos h2p_lt (by omega) h2py)
            · exact hxy (by omega)
          · rw [if_neg hpair] at hne
            by_cases hup : isUpperLP t N x
            · exact hxy (hup_uniq x hxS y hyS hup hxp hy_up hy_p)
            · rw [if_neg hup] at hne; exact hne rfl
        · rw [if_neg hcond] at hne; exact hne rfl
      have hLP_sum : ∑ x ∈ S, wLP t N S x z = wLP t N S y z :=
        Finset.sum_eq_single y (fun x hx hne ↦ hno_other_LP x hx hne) (fun h ↦ False.elim (h hyS))
      rw [hM_zero, hLP_sum]
      by_cases hw1 : hasRetainedRes t N y ∧ oddPart y = p
      · have hres_y : isReservedBy t N S z y := by
          refine ⟨hyS, hw1.1, ?_⟩
          unfold resSlot
          have hCu := twoPart_mul_oddPart y
          rw [hw1.2] at hCu ⊢
          rw [Nat.sub_mul, one_mul, hCu]; omega
        have hB_zero : ∑ d ∈ usualSteps t N z, stepRate t N S z d ≤ 0 := by
          have hsr := (sum_stepRate_at_res_le ht hN hS hres_y).2.2 p hp hpy
          rw [hw1.2, Nat.div_self hp.1.pos] at hsr
          have hf1 : fVal t 1 = 0 := by unfold fVal; simp
          rwa [hf1, zero_div] at hsr
        have hR_zero : ∑ x ∈ S, wRes t N S x z = 0 := by
          refine Finset.sum_eq_zero fun x hxS ↦ ?_
          unfold wRes
          by_cases hrx : isReservedBy t N S z x
          · have hxy := hres_only_y x hxS hrx; subst hxy
            rw [if_pos hrx, if_neg (fun h ↦ h.2.1 ⟨p, hp, hpy⟩),
                if_neg (fun h ↦ h.2.1 ⟨p, hp, hpy⟩),
                if_neg (fun h ↦ by rw [hy_p, hw1.2] at h; omega)]
          · rw [if_neg hrx]
        have hLP_le1 : wLP t N S y z ≤ 1 := by
          unfold wLP
          by_cases hcond : hasLargePrime t N y ∧ largePrimeOf t N y ∣ z
          · rw [if_pos hcond, if_neg (fun h ↦ hnot_pair_y h.1), if_pos hy_up]
            rw [if_pos ⟨hw1.1, by rw [hy_p]; exact hw1.2, by rw [hy_p]; exact hz_yp⟩]
          · rw [if_neg hcond]; norm_num
        linarith
      · have hR_zero : ∑ x ∈ S, wRes t N S x z = 0 := by
          refine Finset.sum_eq_zero fun x hxS ↦ ?_
          unfold wRes
          rw [if_neg]
          intro hrx
          have hxy := hres_only_y x hxS hrx; subst hxy
          have hres_eq : resSlot x = x - oddPart x := by
            unfold resSlot; rw [Nat.sub_mul, one_mul, twoPart_mul_oddPart]
          have hu_eq : oddPart x = p := by
            have := hrx.2.2; rw [hres_eq] at this
            have hu_le : oddPart x ≤ x := Nat.le_of_dvd hy_mem.1 (oddPart_dvd_self x)
            omega
          exact hw1 ⟨hrx.2.1, hu_eq⟩
        have hLP_le_rho : wLP t N S y z ≤ Real.log (p : ℝ) / Real.log (N : ℝ) := by
          unfold wLP
          by_cases hcond : hasLargePrime t N y ∧ largePrimeOf t N y ∣ z
          · rw [if_pos hcond, if_neg (fun h ↦ hnot_pair_y h.1), if_pos hy_up]
            rw [if_neg (fun h ↦ hw1 ⟨h.1, by rw [← hy_p]; exact h.2.1⟩)]
            split_ifs
            · linarith
            · rw [hy_p]
            · linarith
          · rw [if_neg hcond]; linarith
        linarith
    -- Position (ii): `z + 3 * p = y ∧ isLowDyadicUpper y ∧ isOmittedUpper y`
    · by_cases hz_y3p : z + 3 * p = y ∧ isLowDyadicUpper t N y ∧ isOmittedUpper y
      · have h4py : 4 * p ∣ y := by
          have hcop4p : Nat.Coprime 4 p := by
            simpa using (Nat.coprime_two_left.mpr hp_odd).pow_left 2
          exact hcop4p.mul_dvd_of_dvd_of_dvd (hz_y3p.2.2.1.trans (twoPart_dvd y)) hpy
        have hexcl := subst_sub_excludes_ordinary hS.1 hyS hp.1.pos htp h4py
        have hz_eq : y - 3 * p = z := by omega
        rw [hz_eq] at hexcl
        have hno_other_LP : ∀ x ∈ S, x ≠ y → wLP t N S x z = 0 := by
          intro x hxS hxy
          by_contra hne
          have hxp := hlp_eq_p x hxS hne
          unfold wLP at hne
          by_cases hcond : hasLargePrime t N x ∧ largePrimeOf t N x ∣ z
          · rw [if_pos hcond] at hne
            by_cases hpair : isPairedLP t N x ∧ (x + largePrimeOf t N x = z ∨ z + largePrimeOf t N x = x)
            · rw [hxp] at hpair
              rcases hpair.2 with hadd | hsub
              · have heq : z - p = x := by omega
                exact hexcl.2 (heq ▸ hxS)
              · exact hexcl.1 (hsub ▸ hxS)
            · rw [if_neg hpair] at hne
              by_cases hup : isUpperLP t N x
              · exact hxy (hup_uniq x hxS y hyS hup hxp hy_up hy_p)
              · rw [if_neg hup] at hne; exact hne rfl
          · rw [if_neg hcond] at hne; exact hne rfl
        have hLP_sum : ∑ x ∈ S, wLP t N S x z = wLP t N S y z :=
          Finset.sum_eq_single y (fun x hx hne ↦ hno_other_LP x hx hne) (fun h ↦ False.elim (h hyS))
        have hR_zero : ∑ x ∈ S, wRes t N S x z = 0 := by
          refine Finset.sum_eq_zero fun x hxS ↦ ?_
          unfold wRes; rw [if_neg]
          intro hrx
          have hxy := hres_only_y x hxS hrx; subst hxy
          exact hrx.2.1.2.1 hz_y3p.2.2
        have hLP_le_half : wLP t N S y z ≤ 1 / 2 := by
          unfold wLP
          by_cases hcond : hasLargePrime t N y ∧ largePrimeOf t N y ∣ z
          · rw [if_pos hcond, if_neg (fun h ↦ hnot_pair_y h.1), if_pos hy_up]
            rw [if_neg (fun h ↦ hz_yp (by rw [← hy_p]; exact h.2.2))]
            rw [if_pos ⟨hz_y3p.2.1, hz_y3p.2.2, Or.inr (by rw [hy_p]; exact hz_y3p.1)⟩]
          · rw [if_neg hcond]; norm_num
        rw [hM_zero, hR_zero, hLP_sum]; linarith
      -- Position (iii): neither `z + p = y` nor `(z + 3 p = y ∧ omitted)`
      · have hLP_y_zero : wLP t N S y z = 0 := by
          unfold wLP
          by_cases hcond : hasLargePrime t N y ∧ largePrimeOf t N y ∣ z
          · rw [if_pos hcond, if_neg (fun h ↦ hnot_pair_y h.1), if_pos hy_up]
            rw [if_neg (fun h ↦ hz_yp (by rw [← hy_p]; exact h.2.2)),
                if_neg (fun h ↦ by
                  rcases h.2.2 with h1 | h2
                  · exact hz_yp (by rw [← hy_p]; exact h1)
                  · exact hz_y3p ⟨by rw [← hy_p]; exact h2, h.1, h.2.1⟩),
                if_neg (fun h ↦ hz_yp (by rw [← hy_p]; exact h.2.2))]
          · rw [if_neg hcond]
        have hLP_le_half : ∑ x ∈ S, wLP t N S x z ≤ 1 / 2 :=
          hpair_only_bound fun x hx hup hxp ↦ by
            rw [hup_uniq x hx y hyS hup hxp hy_up hy_p]; exact hLP_y_zero
        by_cases hres_y : isReservedBy t N S z y
        · have hR_sum : ∑ x ∈ S, wRes t N S x z = wRes t N S y z :=
            Finset.sum_eq_single y (fun x hx hne ↦ by
              unfold wRes; rw [if_neg (fun hr ↦ hne (hres_only_y x hx hr))]) (fun h ↦ False.elim (h hyS))
          have hB_res := (sum_stepRate_at_res_le ht hN hS hres_y).2.2 p hp hpy
          rw [hM_zero, hR_sum]
          unfold wRes
          rw [if_pos hres_y, if_neg (fun h ↦ h.2.1 ⟨p, hp, hpy⟩), if_neg (fun h ↦ h.2.1 ⟨p, hp, hpy⟩)]
          by_cases hlp1 : isUpperLP t N y ∧ largePrimeOf t N y < oddPart y
          · rw [if_pos hlp1, hy_p]; linarith
          · rw [if_neg hlp1]; linarith
        · have hR_zero : ∑ x ∈ S, wRes t N S x z = 0 :=
            Finset.sum_eq_zero fun x hx ↦ by
              unfold wRes; rw [if_neg (fun hr ↦ hres_y (by rwa [← hres_only_y x hx hr]))]
          rw [hM_zero, hR_zero]; linarith
  -- No upper LP multiple of `p` in `S`!
  · have hR_zero : ∑ x ∈ S, wRes t N S x z = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      unfold wRes; rw [if_neg]
      intro hrx
      obtain ⟨hx_up, hx_p⟩ := reserved_by_largePrime_isUpperLP hN hS hrx hp hpz
      exact hex_up ⟨x, hx, hx_up, hx_p⟩
    have hLP_le_half : ∑ x ∈ S, wLP t N S x z ≤ 1 / 2 :=
      hpair_only_bound fun x hx hup hxp ↦ False.elim (hex_up ⟨x, hx, hup, hxp⟩)
    rw [hM_zero, hR_zero]; linarith

/-- Helper: Case 2 of `totalWeight_cap` (when NO large prime divides `z`). -/
private lemma totalWeight_cap_of_no_lp {t N z : ℕ} {S : Finset ℕ}
    (ht : 2 ≤ t) (hN : N₀_val t ≤ N) (hS : IsEvenIndep t N S) (hz : z ∈ oddIcc N)
    (hno_lp : ¬ ∃ p, isLargePrime t N p ∧ p ∣ z) :
    (∑ x ∈ S, wBudget t N S x z) +
    (∑ x ∈ S, wMark t N S x z) +
    (∑ x ∈ S, wRes t N S x z) +
    (∑ x ∈ S, wLP t N S x z) ≤ 1 := by
  classical
  have hB_le := sum_wBudget_le_sum_stepRate ht hN hS hz
  have hM_sum : ∑ x ∈ S, wMark t N S x z =
      if hasRetainedMarker t N S z then sOrd t N S (markerWinner t N S z) else 0 := by
    by_cases hmk : hasRetainedMarker t N S z
    · rw [if_pos hmk]
      have hwS : markerWinner t N S z ∈ S := (markerWinner_spec hmk.2).1.1
      rw [Finset.sum_eq_single (markerWinner t N S z)]
      · unfold wMark; rw [if_pos ⟨hmk, rfl⟩]
      · intro x _ hne; unfold wMark; rw [if_neg (fun h ↦ hne h.2.symm)]
      · intro h; exact False.elim (h hwS)
    · rw [if_neg hmk]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      unfold wMark; rw [if_neg (fun h ↦ hmk h.1)]
  have hLP_zero : ∑ x ∈ S, wLP t N S x z = 0 := by
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    unfold wLP; rw [if_neg]
    rintro ⟨hlp, hpz⟩
    exact hno_lp ⟨largePrimeOf t N x, (largePrimeOf_spec hlp).1, hpz⟩
  rw [hLP_zero, add_zero]
  by_cases hex_res : ∃ y, isReservedBy t N S z y
  · rcases hex_res with ⟨y, hres⟩
    have hres_uniq : ∀ x ∈ S, isReservedBy t N S z x → x = y := fun x hx hrx ↦
      resSlot_inj_on_retained ht hN hS hx hres.1 hrx.2.1 hres.2.1 (hrx.2.2.trans hres.2.2.symm)
    have hR_sum : ∑ x ∈ S, wRes t N S x z = wRes t N S y z :=
      Finset.sum_eq_single y (fun x hx hne ↦ by
        unfold wRes; rw [if_neg (fun hrx ↦ hne (hres_uniq x hx hrx))]) (fun h ↦ False.elim (h hres.1))
    rw [hR_sum]
    unfold wRes
    rw [if_pos hres]
    by_cases hstrip : isUpperStrip t N y
    · rw [if_pos hstrip]
      have hno_mk : ¬ hasRetainedMarker t N S z := fun hmk ↦ hmk.1 ⟨y, hres, hstrip⟩
      rw [hM_sum, if_neg hno_mk]
      linarith [(sum_stepRate_at_res_le ht hN hS hres).2.1]
    · rw [if_neg hstrip]
      by_cases he1 : isUpperE1 t N y
      · rw [if_pos he1]
        by_cases hmark : hasRetainedMarker t N S z
        · rw [if_pos hmark, hM_sum, if_pos hmark]
          have hmk_cap := sum_stepRate_add_marker_le_one ht hN hS hz hmark
          by_cases hq1 : qOrd t N S (markerWinner t N S z) = 1
          · rw [if_pos hq1]
            have hmin_le : min (1 - fVal t (oddPart y) / Real.log (N : ℝ))
                (1 - (∑ d ∈ usualSteps t N z, stepRate t N S z d) - sOrd t N S (markerWinner t N S z)) ≤
                1 - (∑ d ∈ usualSteps t N z, stepRate t N S z d) - sOrd t N S (markerWinner t N S z) :=
              min_le_right _ _
            have hmax_le : max 0 (min (1 - fVal t (oddPart y) / Real.log (N : ℝ))
                (1 - (∑ d ∈ usualSteps t N z, stepRate t N S z d) - sOrd t N S (markerWinner t N S z))) ≤
                1 - (∑ d ∈ usualSteps t N z, stepRate t N S z d) - sOrd t N S (markerWinner t N S z) :=
              max_le (by linarith) hmin_le
            linarith
          · rw [if_neg hq1]; linarith
        · rw [if_neg hmark, hM_sum, if_neg hmark]
          linarith [(sum_stepRate_at_res_le ht hN hS hres).2.1]
      · rw [if_neg he1]
        have hnot_lp : ¬ (isUpperLP t N y ∧ largePrimeOf t N y < oddPart y) := by
          rintro ⟨hupLP, _⟩
          rcases hupLP.2 with ⟨p, hp, hpy, _⟩
          have hpu := largePrime_dvd_oddPart hN hp hpy
          exact hno_lp ⟨p, hp, by rw [← hres.2.2]; exact hpu.trans (dvd_mul_left _ _)⟩
        rw [if_neg hnot_lp, hM_sum]
        split_ifs with hmk
        · linarith [sum_stepRate_add_marker_le_one ht hN hS hz hmk]
        · linarith [sum_stepRate_le_one (S := S) hN hz]
  · have hR_zero : ∑ x ∈ S, wRes t N S x z = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by unfold wRes; rw [if_neg (fun h ↦ hex_res ⟨x, h⟩)]
    rw [hR_zero, add_zero, hM_sum]
    split_ifs with hmk
    · linarith [sum_stepRate_add_marker_le_one ht hN hS hz hmk]
    · linarith [sum_stepRate_le_one (S := S) hN hz]

/-- **Master Slot Capacity Theorem (`codex_635_log.md` §§5–8)**:
For EVERY odd slot `z ∈ oddIcc N`, the total weight placed on `z` by all `x ∈ S` is at most `1`! -/
theorem totalWeight_cap {t N z : ℕ} {S : Finset ℕ}
    (ht : 2 ≤ t) (hN : N₀_val t ≤ N) (hS : IsEvenIndep t N S) (hz : z ∈ oddIcc N) :
    ∑ x ∈ S, totalWeight t N S x z ≤ 1 := by
  have hsum_decomp : ∑ x ∈ S, totalWeight t N S x z =
      (∑ x ∈ S, wBudget t N S x z) +
      (∑ x ∈ S, wMark t N S x z) +
      (∑ x ∈ S, wRes t N S x z) +
      (∑ x ∈ S, wLP t N S x z) := by
    unfold totalWeight
    simp only [Finset.sum_add_distrib]
  rw [hsum_decomp]
  by_cases hlp_z : ∃ p, isLargePrime t N p ∧ p ∣ z
  · rcases hlp_z with ⟨p, hp, hpz⟩
    exact totalWeight_cap_of_lp ht hN hS hz hp hpz
  · exact totalWeight_cap_of_no_lp ht hN hS hz hlp_z

end Erdos635
