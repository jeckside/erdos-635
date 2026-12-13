import Erdos635.SlotCapacity

/-! E1 reservations with no retained marker or a q=1 marker (§7).
For each divisor of the slot we count two fractions of its full weight.
The marker saves 1-λ on divisors of M and the reservation saves λ on
divisors of A-1. Even on their intersection the sum of these fractions is 1.
This gives the bound without any additive log T term. -/

namespace Erdos635.E1

open Finset Real
open scoped ArithmeticFunction

variable {N t y z x M B : ℕ} {S : Finset ℕ}

private lemma divisor_fraction (hz : 0 < z) (hb : B ∣ z) (c : ℝ) :
    (∑ d ∈ z.divisors, if d ∣ B then c * Λ d else 0) = c * log B := by
  have hb0 : B ≠ 0 := (Nat.pos_of_dvd_of_pos hb hz).ne'
  have he : z.divisors.filter (fun d => d ∣ B) = B.divisors := by
    ext d
    simp only [mem_filter, Nat.mem_divisors]
    exact ⟨fun h => ⟨h.2, hb0⟩, fun h => ⟨⟨h.1.trans hb, hz.ne'⟩, h.1⟩⟩
  rw [← sum_filter, he, ← mul_sum, ArithmeticFunction.vonMangoldt_sum]

private lemma weighted_step {d : ℕ} {l R : ℝ} (hl1 : l ≤ 1) (hr : R ≤ Λ d)
    (hm : d ∣ M → R ≤ l * Λ d) (hb : d ∣ B → R = 0) :
    R + (if d ∣ M then (1-l) * Λ d else 0) + (if d ∣ B then l * Λ d else 0) ≤ Λ d := by
  have hΛ : 0 ≤ Λ d := ArithmeticFunction.vonMangoldt_nonneg
  by_cases h : d ∣ B
  · rw [if_pos h, hb h]
    split_ifs
    · linarith
    · linarith [mul_le_of_le_one_left hΛ hl1]
  · rw [if_neg h, add_zero]
    split_ifs with he
    · linarith [hm he]
    · simpa

/-- Two simultaneous savings, summed over all divisors of the slot. -/
private lemma step_saving (ht : 2 ≤ t) (hN : N₀_val t ≤ N) (hS : IsEvenIndep t N S)
    (hz : z ∈ oddIcc N) (hr : isReservedBy t N S z y)
    (hm : hasRetainedMarker t N S z) (hq : qOrd t N S (markerWinner t N S z) = 1)
    (he : M = z / oddPart (markerWinner t N S z)) (hMd : M ∣ z)
    (hZ : 0 < log (N : ℝ)) (hD : 0 < 2 * log (M : ℝ) + a_val t) :
    let l := min 1 (log (N : ℝ) / (2 * log (M : ℝ) + a_val t))
    log (N : ℝ) * (∑ d ∈ usualSteps t N z, stepRate t N S z d) +
      (1-l) * log M + l * log ((twoPart y - 1 : ℕ) : ℝ) ≤ log z := by
  classical
  let Z := log (N : ℝ)
  let D := 2 * log (M : ℝ) + a_val t
  let l := min 1 (Z / D)
  let B := twoPart y - 1
  have hz0 : 0 < z := (mem_Icc.mp (mem_filter.mp hz).1).1
  have hBd : B ∣ z := ⟨oddPart y, hr.2.2.symm⟩
  have hl1 : l ≤ 1 := min_le_left _ _
  have hJ := (sum_stepRate_at_res_le ht hN hS hr).1
  have hstep : ∀ d : ℕ, Z * stepRate t N S z d +
      (if d ∣ M then (1-l) * Λ d else 0) + (if d ∣ B then l * Λ d else 0) ≤ Λ d := by
    intro d
    have hbase : Z * stepRate t N S z d ≤ Λ d := by
      have hh := stepRate_le_J (d := d) (S := S) hN hz
      rw [hJ] at hh
      exact (mul_comm _ _).le.trans ((le_div_iff₀ hZ).mp hh)
    apply weighted_step hl1 hbase
    · intro hd
      have hΛ : 0 ≤ Λ d := ArithmeticFunction.vonMangoldt_nonneg
      have hred : stepRate t N S z d ≤ Λ d / D := by
        unfold stepRate
        by_cases hp : isProhibitedStep t N S z d
        · rw [if_pos hp]
          exact div_nonneg hΛ hD.le
        · rw [if_neg hp, if_pos hm, ← he, if_pos hd, hq, Nat.cast_one, log_one, add_zero]
          exact min_le_right _ _
      unfold l
      rw [min_mul_of_nonneg _ _ hΛ, one_mul]
      refine le_min hbase ?_
      calc
        _ ≤ Z * (Λ d / D) := mul_le_mul_of_nonneg_left hred hZ.le
        _ = Z / D * Λ d := by ring
    · intro hd
      have hp : isProhibitedStep t N S z d := ⟨y, hr, dvd_mul_of_dvd_right hd _⟩
      unfold stepRate
      rw [if_pos hp, mul_zero]
  have htot := sum_le_sum (s := z.divisors) (fun d _ => hstep d)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, divisor_fraction hz0 hMd,
    divisor_fraction hz0 hBd, ArithmeticFunction.vonMangoldt_sum] at htot
  have hsub : usualSteps t N z ⊆ z.divisors := filter_subset _ _
  have hle : (∑ d ∈ usualSteps t N z, stepRate t N S z d) ≤
      ∑ d ∈ z.divisors, stepRate t N S z d :=
    sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => stepRate_nonneg ht hN hS hz)
  exact le_trans (add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_left hle hZ.le) _) _) htot

private lemma supplement_bound (hN : N₀_val t ≤ N) (hS : IsEvenIndep t N S)
    (hz : (N : ℝ) / 3 < z) (hp : isProspMarker t N S x z)
    (hk : kOrd t N S x = 0) (hMu : M * oddPart x = z) :
    log (N : ℝ) * sOrd t N S x ≤ log M - log N / 2 + b₀_val t + 10 := by
  have hn := (N₀_ge_million t).trans hN
  have hnp : 0 < (N : ℝ) := by positivity
  have hZ : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  obtain ⟨hx0, hxn⟩ := mem_Icc.mp (hS.1.1 hp.1)
  have hs := hp.2.2.2.1
  have hslot := hp.2.2.2.2
  have hu := oddPart_pos_of_pos hx0
  have hmul := Nat.le_of_dvd hx0 (oddPart_dvd_self x)
  have hzx : (z : ℝ) ≤ 2 * x := by exact_mod_cast (by omega : z ≤ 2*x)
  have hz0 : 0 < (z : ℝ) := by linarith
  have hM : 0 < M := by
    by_contra! h
    rw [show M = 0 by omega, zero_mul] at hMu
    exact (Nat.cast_pos.mp hz0).ne' hMu.symm
  have hl : log (N : ℝ) ≤ LVal x := by
    unfold LVal
    exact log_le_log hnp (by linarith)
  have hlp : 0 < LVal x := hZ.trans_le hl
  have hh : LVal x ≤ log N + 5 := by
    have h6 := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6)
    have hx : log (x : ℝ) ≤ log N := log_le_log (by positivity) (by exact_mod_cast hxn)
    unfold LVal
    rw [log_mul (by norm_num) (by positivity)]
    linarith
  have hzm : log (z : ℝ) = log M + log (oddPart x : ℝ) := by
    rw [← hMu, Nat.cast_mul, log_mul (by positivity) (by positivity)]
  have hzn : log (N : ℝ) ≤ 2 + log z := by
    have h3 := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
    have h := log_le_log hnp (show (N : ℝ) ≤ 3 * z by linarith)
    rw [log_mul (by norm_num) hz0.ne'] at h
    linarith
  have hpos : 0 < 1 / 2 - (log (oddPart x : ℝ) - b₀_val t) / LVal x := by
    have hh := hs
    unfold sOrd at hh
    simpa [hk] using hh
  calc
    _ ≤ LVal x * sOrd t N S x := mul_le_mul_of_nonneg_right hl hs.le
    _ = LVal x / 2 - log (oddPart x : ℝ) + b₀_val t := by
      unfold sOrd
      rw [hk, zero_div, sub_zero, max_eq_right hpos.le]
      field_simp
      ring
    _ ≤ _ := by linarith

private lemma reserve_algebra {Z m A b w s R a b₀ : ℝ}
    (hZ : 0 < Z) (hm : 0 ≤ m) (hmZ : m ≤ Z) (ha : 0 ≤ a)
    (hD : 0 < 2*m + a) (hb : 0 ≤ b) (hbA : b ≤ A) (hbZ : b ≤ Z)
    (hstep : Z * R + (1 - min 1 (Z / (2*m+a))) * m +
      min 1 (Z / (2*m+a)) * b ≤ b + w)
    (hs : Z * s ≤ m - Z / 2 + b₀ + 10) :
    Z - w - A/2 - (a/2 + b₀ + 10) ≤ Z * (1 - R - s) := by
  have hsave := (le_max_right 0 (m - Z/2)).trans (endpoint_lambda_saving hm hZ ha hD)
  have hb' : (1 - min 1 (Z / (2*m+a))) * b ≤ A/2 + a/2 := by
    calc
      _ ≤ (1/2 + a / (2*Z)) * b :=
        mul_le_mul_of_nonneg_right (endpoint_one_sub_lambda_le hm hZ ha hmZ hD) hb
      _ = b/2 + (a / (2*Z)) * b := by ring
      _ ≤ A/2 + (a / (2*Z)) * Z := by gcongr
      _ = A/2 + a/2 := by field_simp
  linarith

/-- Lower bound on the actual E1 reservation payment if the retained
marker is absent or has q = 1. -/
theorem reserve_lower {t N y : ℕ} {S : Finset ℕ}
    (ht : 2 ≤ t) (hN : N₀_val t ≤ N) (hS : IsEvenIndep t N S) (hy : y ∈ S)
    (he : isUpperE1 t N y) (hr : hasRetainedRes t N y)
    (hm : hasRetainedMarker t N S (resSlot y) →
      qOrd t N S (markerWinner t N S (resSlot y)) = 1) :
    log (N : ℝ) - log (oddPart y : ℝ) - log (twoPart y : ℝ)/2 -
      (a_val t/2 + b₀_val t + 10) ≤ log (N : ℝ) * wRes t N S y (resSlot y) := by
  classical
  have hn := (N₀_ge_million t).trans hN
  have hZ : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  obtain ⟨hy0, hyn⟩ := mem_Icc.mp (hS.1.1 hy)
  have hw := oddPart_pos_of_pos hy0
  have hA := twoPart_ge_two_of_even hy0 (hS.2 y hy)
  have ha := a_val_pos ht
  have hAlog : 0 ≤ log (twoPart y : ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ twoPart y by omega))
  have hbase : log (N : ℝ) - log (oddPart y : ℝ) - log (twoPart y : ℝ)/2 -
      (a_val t/2 + b₀_val t + 10) ≤ log (N : ℝ) * (1 - fVal t (oddPart y) / log N) := by
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hZ.ne']
    linarith [fVal_le_log (t := t) hw, b₀_val_nonneg ht]
  have hres : isReservedBy t N S (resSlot y) y := ⟨hy, hr, rfl⟩
  have hstrip : ¬ isUpperStrip t N y := fun h => (he.2.2.1).not_gt h.2.2
  unfold wRes
  rw [if_pos hres, if_neg hstrip, if_pos he]
  by_cases hmark : hasRetainedMarker t N S (resSlot y)
  · have hq := hm hmark
    rw [if_pos hmark, if_pos hq]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) hZ.le)
    rw [mul_min_of_nonneg _ _ hZ.le]
    refine le_min hbase ?_
    let z := resSlot y
    let x := markerWinner t N S z
    let M := z / oddPart x
    let B := twoPart y - 1
    have hz := resSlot_props ht hN hy0 hyn (hS.2 y hy) hr.1
    have hzn : z ≤ N := (mem_Icc.mp (mem_filter.mp hz.2.1).1).2
    have hp : isProspMarker t N S x z := (markerWinner_spec hmark.2).1
    have hk : kOrd t N S x = 0 := by
      have hh := (active_marker_props ht hN hS hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1).1
      have hqx : qOrd t N S x = 1 := hq
      rw [hqx, Nat.cast_one, log_one] at hh
      exact hh
    have hmp := marker_denoms_pos ht hN hS hmark
    have hM : 3 ≤ M := hmp.2.2.1
    have hMu : M * oddPart x = z := hmp.2.1
    have hMd : M ∣ z := ⟨_, hMu.symm⟩
    have hMle : M ≤ N := (Nat.div_le_self _ _).trans hzn
    have hm0 : 0 ≤ log (M : ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ M by omega))
    have hmZ : log (M : ℝ) ≤ log N := log_le_log (by positivity) (by exact_mod_cast hMle)
    have hD : 0 < 2 * log (M : ℝ) + a_val t := by linarith
    have hB : 0 < B := by unfold B; omega
    have hb : 0 ≤ log (B : ℝ) := log_nonneg (by exact_mod_cast hB)
    have hbA : log (B : ℝ) ≤ log (twoPart y : ℝ) :=
      log_le_log (by positivity) (by exact_mod_cast (Nat.sub_le (twoPart y) 1))
    have hbZ : log (B : ℝ) ≤ log N :=
      hbA.trans (log_le_log (by positivity) (by exact_mod_cast
        (Nat.le_of_dvd hy0 (twoPart_dvd _)).trans hyn))
    have hlogz : log (z : ℝ) = log B + log (oddPart y : ℝ) := by
      rw [show z = B * oddPart y from rfl, Nat.cast_mul, log_mul (by positivity) (by positivity)]
    exact reserve_algebra hZ hm0 hmZ ha.le hD hb hbA hbZ
      ((step_saving ht hN hS hz.2.1 hres hmark hq rfl hMd hZ hD).trans hlogz.le)
      (supplement_bound hN hS hz.2.2.2.1 hp hk hMu)
  · rw [if_neg hmark]
    exact hbase

#print axioms reserve_lower

end Erdos635.E1
