import Erdos635.SlotCapacity
import Erdos635.CodexMarkerBridge
import Erdos635.CodexStripCredits
import Erdos635.CodexTrimmingSum
import Erdos635.CodexOrdinaryBridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Erdős Problem #635 — Ordinary Senders Shortfall Bound (`paper/codex_635_log.md` §§3–5)

Proves:
1. `stepRate_ge_half_Z`: universal lower bound `Λ d / (2 * log N) ≤ stepRate t N S z d`
   for every unprohibited step `d` at every `z ∈ oddIcc N`.
2. `sum_lost_base_lt_t_le`: for any ordinary sender `y ∈ S`, all lost signs at prime bases `p < t`
   have total `Λ`-sum at most `2 * log (T_val t)` (so both signs together cost `≤ 4 * log T`,
   absorbed into `2 * b₀_val t = 6 * log (2 * T)` along with `2 * log gcd(u, T) ≤ 2 * log T`!).
3. `ordinary_single_shortfall_le`: pointwise decomposition for every ordinary sender `y ∈ S`
   with `U₀_val t ≤ oddPart y`:
     `max 0 (1 - ∑ z ∈ oddIcc N, totalWeight t N S y z) ≤ trimCred y + markCred y + rateCred y`.
4. `ordinary_total_shortfall_le`: summing over all `y ∈ S` with `isOrdinary t N y ∧ U₀_val t ≤ oddPart y`
   via `CodexTrimmingSum.trimming_sum_le`, `CodexMarkerBridge.removed_marker_sum`,
   `CodexStripCredits.strip_marker_omit_sum`, and `CodexOrdinaryBridge.ordinary_shortfall_sum_le`
   yields `≤ C_ord_tot t * Real.log (N : ℝ)`!
-/

namespace Erdos635

open Finset Real
open scoped ArithmeticFunction

/-! ## 1. Universal Lower Bound `Λ d / (2 * log N) ≤ stepRate t N S z d` (§5) -/

lemma stepRate_ge_half_Z {t N z d : ℕ} {S : Finset ℕ}
    (ht : 2 ≤ t) (hN : N₀_val t ≤ N) (hS : IsEvenIndep t N S)
    (hz : z ∈ oddIcc N) (hfree : ¬ isProhibitedStep t N S z d) :
    Λ d / (2 * Real.log (N : ℝ)) ≤ stepRate t N S z d := by
  classical
  have hN1m : 1000000 ≤ N := (N₀_ge_million t).trans hN
  have hZpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hJ : 0 < JVal N z := JVal_pos_of_mem_oddIcc hN hz
  have hΛ : 0 ≤ Λ d := ArithmeticFunction.vonMangoldt_nonneg
  have hJ_le_Z : JVal N z ≤ Real.log (N : ℝ) := by
    unfold JVal
    have hmin_pos : 0 < min (N : ℝ) (4 * (z : ℝ)) :=
      lt_min (by exact_mod_cast (by omega : 0 < N))
        (by have := (mem_Icc.mp (mem_filter.mp hz).1).1; exact_mod_cast (by omega : 0 < 4 * z))
    exact Real.log_le_log hmin_pos (min_le_left _ _)
  have hJ_le_2Z : Λ d / (2 * Real.log (N : ℝ)) ≤ Λ d / JVal N z :=
    div_le_div_of_nonneg_left hΛ hJ (by linarith)
  unfold stepRate
  rw [if_neg hfree]
  by_cases hmark : hasRetainedMarker t N S z
  · rw [if_pos hmark]
    have hdp := marker_denoms_pos ht hN hS hmark
    have hspec := (markerWinner_spec hmark.2).1
    have hap := active_marker_props ht hN hS hspec.1 hspec.2.1 hspec.2.2.1 hspec.2.2.2.1
    set x := markerWinner t N S z
    set M := z / oddPart x
    set q := qOrd t N S x
    have hdenom_le : 2 * Real.log (M : ℝ) + Real.log (q : ℝ) + a_val t ≤ 2 * Real.log (N : ℝ) :=
      (hap.2.2.2.2.2 M hdp.1).2.2.1
    have hdenom2_le : 2 * Real.log (M : ℝ) + Real.log (q : ℝ) - b_val t ≤ 2 * Real.log (N : ℝ) := by
      linarith [a_val_pos ht, b_val_nonneg ht]
    split_ifs
    · exact le_min hJ_le_2Z (div_le_div_of_nonneg_left hΛ hdp.2.2.2.1 hdenom_le)
    · exact le_min hJ_le_2Z (div_le_div_of_nonneg_left hΛ hdp.2.2.2.2 hdenom2_le)
    · exact hJ_le_2Z
  · rw [if_neg hmark]; exact hJ_le_2Z

/-! ## 2. Lost Signs at Prime Bases `< t` Absorbed into `b₀` (`Single loss §1`) -/

/-- All prime-power steps `d = p^i ≥ t` dividing `oddPart y` with prime base `p < t`
that lose at least one sign to a retained reservation have `∑ Λ d ≤ 2 * log (T_val t)`. -/
lemma sum_lost_base_lt_t_le {t N y : ℕ} {S : Finset ℕ}
    (ht : 2 ≤ t) (hN : N₀_val t ≤ N) (hS : IsEvenIndep t N S) (_hy : y ∈ S) :
    open scoped Classical in
    let L := ((oddPart y).divisors.filter fun d ↦
      t ≤ d ∧ IsPrimePow d ∧ (∃ p, Nat.Prime p ∧ p < t ∧ p ∣ d) ∧
      (isLostSign t N S y d false ∨ isLostSign t N S y d true))
    ∑ d ∈ L, Λ d ≤ 2 * Real.log (T_val t : ℝ) := by
  classical
  have hT_pos : 0 < T_val t := T_val_pos ht
  have hlogT_nn : 0 ≤ Real.log (T_val t : ℝ) := Real.log_nonneg (by exact_mod_cast hT_pos)
  set L := ((oddPart y).divisors.filter fun d ↦
    t ≤ d ∧ IsPrimePow d ∧ (∃ p, Nat.Prime p ∧ p < t ∧ p ∣ d) ∧
    (isLostSign t N S y d false ∨ isLostSign t N S y d true))
  by_cases hL : L.Nonempty
  · -- Pick any witness `d₀ ∈ L`, extract its prime `p₀ < t` and witnessing dyadic `A = 2^a`!
    rcases hL with ⟨d₀, hd₀⟩
    have hNpos : 0 < N := lt_of_lt_of_le (by omega : 0 < 1000000) ((N₀_ge_million t).trans hN)
    -- Helper: every `d ∈ L` yields `(p, i, a)` with `d = p^i`, `p < t` prime, `1 ≤ i`, `1 ≤ a`,
    -- `(y : ℝ) ∈ intervalI N (2^a)`, `p ∣ 2^a - 1`, `p^i ∣ T_val t * (2^a - 1)`,
    -- and `Nat.gcd y (2^a - 1) = Nat.gcd (p^i) (2^a - 1)`.
    have hstruct : ∀ d ∈ L, ∃ p i a : ℕ,
        d = p ^ i ∧ Nat.Prime p ∧ p < t ∧ 1 ≤ i ∧ 1 ≤ a ∧
        (y : ℝ) ∈ intervalI N (2 ^ a) ∧
        p ∣ 2 ^ a - 1 ∧ p ^ i ∣ T_val t * (2 ^ a - 1) ∧
        Nat.gcd y (2 ^ a - 1) = Nat.gcd (p ^ i) (2 ^ a - 1) := by
      intro d hd
      simp only [L, mem_filter, Nat.mem_divisors] at hd
      obtain ⟨⟨hdu, _⟩, hdt, ⟨p, i, hp_irred, hi_pos, rfl⟩, ⟨p', hp', hp'_lt, hp'_dvd⟩, hlost⟩ := hd
      have hp : Nat.Prime p := hp_irred.nat_prime
      have hpeq : p' = p := (Nat.prime_dvd_prime_iff_eq hp' hp).mp (hp'.dvd_of_dvd_pow hp'_dvd)
      subst hpeq
      have hproh : ∃ x_res z₀, isReservedBy t N S z₀ x_res ∧
          p' ^ i ∣ T_val t * (twoPart x_res - 1) ∧ (z₀ = y + p' ^ i ∨ y = z₀ + p' ^ i) := by
        rcases hlost with ⟨hlt, x_res, hres, hdvd⟩ | ⟨x_res, hres, hdvd⟩
        · exact ⟨x_res, y - p' ^ i, hres, hdvd, Or.inr (by omega)⟩
        · exact ⟨x_res, y + p' ^ i, hres, hdvd, Or.inl rfl⟩
      rcases hproh with ⟨x_res, z₀, hres, hdvd, hyz⟩
      have hx_mem := mem_Icc.mp (hS.1.1 hres.1)
      have hC_ge2 := twoPart_ge_two_of_even hx_mem.1 (hS.2 x_res hres.1)
      have ha1 : 1 ≤ x_res.factorization 2 := by
        by_contra h0; have h0' : x_res.factorization 2 = 0 := by omega
        unfold twoPart at hC_ge2; rw [h0', pow_zero] at hC_ge2; omega
      have hwell := hres.2.1.2.2; rw [hres.2.2] at hwell
      have hls := loss_structure_at_IA ht hC_ge2 hp' hi_pos hdt hdvd
        (by rw [← hres.2.2]; exact dvd_mul_right _ _) hyz hwell.1 hwell.2
      exact ⟨p', i, x_res.factorization 2, rfl, hp', hp'_lt, hi_pos, ha1,
        hls.1, hls.2.1, hdvd, hls.2.2.1⟩
    obtain ⟨p₀, i₀, a₀, _, hp₀, hp₀_lt, hi₀, ha₀, hyA₀, hp₀_A, _, hgcd₀⟩ := hstruct d₀ hd₀
    set A := 2 ^ a₀
    have hA_ge2 : 2 ≤ A := (show 2 = 2 ^ 1 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) ha₀
    set v := (Nat.gcd y (A - 1)).factorization p₀
    set eT := (T_val t).factorization p₀
    -- Every `d ∈ L` equals `p₀ ^ i` for some `i ∈ Icc v (v + eT)`!
    have hL_sub : L ⊆ (Icc v (v + eT)).image (fun i ↦ p₀ ^ i) := by
      intro d hd
      obtain ⟨p, i, a, rfl, hp, _, hi, ha, hyA, hp_A, hpi_TA, hgcd⟩ := hstruct d hd
      have ha_eq : a = a₀ := by
        by_contra hne
        exact Set.disjoint_left.mp (intervalI_disjoint hNpos ha ha₀ hne) hyA hyA₀
      subst ha_eq
      have hpeq : p = p₀ := by
        have hp_y : p ∣ y := by
          have hd_u : p ^ i ∣ oddPart y := (Nat.mem_divisors.mp (mem_filter.mp hd).1).1
          exact (dvd_pow_self p (by omega)).trans (hd_u.trans (oddPart_dvd_self y))
        have hp_gcd : p ∣ Nat.gcd y (A - 1) := Nat.dvd_gcd hp_y hp_A
        rw [hgcd₀] at hp_gcd
        have hp_p0i : p ∣ p₀ ^ i₀ := hp_gcd.trans (Nat.gcd_dvd_left _ _)
        exact (Nat.prime_dvd_prime_iff_eq hp hp₀).mp (hp.dvd_of_dvd_pow hp_p0i)
      subst hpeq
      -- Bound `v ≤ i ≤ v + eT`!
      have hAm1_ne : A - 1 ≠ 0 := by omega
      have hgcd_ne : Nat.gcd y (A - 1) ≠ 0 := (Nat.gcd_pos_of_pos_right y (by omega)).ne'
      have hpi_ne : p ^ i ≠ 0 := pow_ne_zero i hp.ne_zero
      have hgcd_fac : v = min i ((A - 1).factorization p) := by
        unfold v
        rw [hgcd, Nat.factorization_gcd hpi_ne hAm1_ne, Finsupp.inf_apply, hp.factorization_pow,
            Finsupp.single_eq_same]
      have hfac_TA : i ≤ eT + (A - 1).factorization p := by
        have hle := (hp.pow_dvd_iff_le_factorization (Nat.mul_ne_zero hT_pos.ne' hAm1_ne)).mp hpi_TA
        rwa [Nat.factorization_mul hT_pos.ne' hAm1_ne, Finsupp.add_apply] at hle
      have hi_mem : i ∈ Icc v (v + eT) := by
        rw [mem_Icc]
        omega
      exact mem_image.mpr ⟨i, hi_mem, rfl⟩
    -- Every `d ∈ L` has `Λ d ≤ Real.log p₀` (in fact `= Real.log p₀`)!
    have hΛ_le : ∀ d ∈ L, Λ d ≤ Real.log (p₀ : ℝ) := by
      intro d hd
      obtain ⟨i, _, rfl⟩ := mem_image.mp (hL_sub hd)
      by_cases hi0 : i = 0
      · subst hi0; simp [Real.log_nonneg (by exact_mod_cast hp₀.one_le : (1 : ℝ) ≤ (p₀ : ℝ))]
      · rw [ArithmeticFunction.vonMangoldt_apply_pow hi0, ArithmeticFunction.vonMangoldt_apply_prime hp₀]
    have hcard_le : L.card ≤ eT + 1 := by
      calc L.card ≤ ((Icc v (v + eT)).image (fun i ↦ p₀ ^ i)).card := card_le_card hL_sub
        _ ≤ (Icc v (v + eT)).card := card_image_le
        _ = eT + 1 := by rw [Nat.card_Icc]; omega
    -- `p₀ < t ⇒ p₀ ∣ T_val t`, so `p₀ ^ (eT + 1) ≤ (T_val t) ^ 2`!
    have hp₀_dvd_T : p₀ ∣ T_val t :=
      Finset.dvd_lcm (mem_Ico.mpr ⟨hp₀.one_le, hp₀_lt⟩)
    have hp₀_pow_le : p₀ ^ (eT + 1) ≤ (T_val t) ^ 2 := by
      have h1 : p₀ ^ eT ≤ T_val t := Nat.le_of_dvd hT_pos (Nat.ordProj_dvd (T_val t) p₀)
      have h2 : p₀ ≤ T_val t := Nat.le_of_dvd hT_pos hp₀_dvd_T
      rw [pow_succ, sq]
      exact Nat.mul_le_mul h1 h2
    have hlog_p0_nn : 0 ≤ Real.log (p₀ : ℝ) := Real.log_nonneg (by exact_mod_cast hp₀.one_le)
    calc ∑ d ∈ L, Λ d
        ≤ ∑ _d ∈ L, Real.log (p₀ : ℝ) := Finset.sum_le_sum hΛ_le
      _ = (L.card : ℝ) * Real.log (p₀ : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((eT + 1 : ℕ) : ℝ) * Real.log (p₀ : ℝ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) hlog_p0_nn
      _ = Real.log ((p₀ ^ (eT + 1) : ℕ) : ℝ) := by
          rw [Nat.cast_pow, Real.log_pow]
      _ ≤ Real.log (((T_val t) ^ 2 : ℕ) : ℝ) :=
          Real.log_le_log (by exact_mod_cast pow_pos hp₀.pos (eT + 1)) (by exact_mod_cast hp₀_pow_le)
      _ = 2 * Real.log (T_val t : ℝ) := by rw [Nat.cast_pow, Real.log_pow]; push_cast; ring
  · dsimp only
    rw [Finset.not_nonempty_iff_eq_empty.mp hL, Finset.sum_empty]
    linarith

/-! ## 3. Pointwise Ordinary Shortfall Decomposition -/

/-- Local trimming credit for ordinary sender `y` (`§4` line 106). -/
noncomputable def ordTrimCred (t N : ℕ) (S : Finset ℕ) (y : ℕ) : ℝ :=
  open scoped Classical in
  if isResetOrd t N S y then Real.log (lossQ t N S y : ℝ) / Real.log (N : ℝ) else 0

/-- Local marker omission/collision credit for ordinary sender `y` (`§4` line 117 & `§6` line 156). -/
noncomputable def ordMarkCred (t N : ℕ) (S : Finset ℕ) (y : ℕ) : ℝ :=
  open scoped Classical in
  (if isProspMarker t N S y (y - oddPart y) ∧
      ¬ (hasRetainedMarker t N S (y - oddPart y) ∧ markerWinner t N S (y - oddPart y) = y)
    then sOrd t N S y else 0) +
  (if isProspMarker t N S y (y + oddPart y) ∧
      ¬ (hasRetainedMarker t N S (y + oddPart y) ∧ markerWinner t N S (y + oddPart y) = y)
    then sOrd t N S y else 0)

/-- Local marker-rate reduction credit for ordinary sender `y` (`§5` line 140). -/
noncomputable def ordRateCred (t N : ℕ) (S : Finset ℕ) (y : ℕ) : ℝ :=
  open scoped Classical in
  ∑ d ∈ (oddPart y).divisors.filter (fun d ↦ t ≤ d ∧ IsPrimePow d),
    ((if ¬ isLostSign t N S y d false then
        max 0 (Λ d / QOrd t N S y - stepRate t N S (y - d) d) else 0) +
     (if ¬ isLostSign t N S y d true then
        max 0 (Λ d / QOrd t N S y - stepRate t N S (y + d) d) else 0))

/-- Core 3-line algebraic supply identity:
for `L > 0` and any `A_num : ℝ`, with `Q = max L A_num` and `s = max 0 (1/2 - A_num / (2 * L))`,
we ALWAYS have `A_num / Q + 2 * s ≥ 1`! -/
lemma supply_ge_one {L A_num : ℝ} (hL : 0 < L) :
    1 ≤ A_num / max L A_num + 2 * max 0 (1 / 2 - A_num / (2 * L)) := by
  by_cases hle : L ≤ A_num
  · have hApos : 0 < A_num := lt_of_lt_of_le hL hle
    rw [max_eq_right hle, div_self hApos.ne']
    have : 0 ≤ max 0 (1 / 2 - A_num / (2 * L)) := le_max_left _ _
    linarith
  · push Not at hle
    rw [max_eq_left hle.le]
    have hpos : 0 ≤ 1 / 2 - A_num / (2 * L) := by
      have : A_num / (2 * L) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    rw [max_eq_right hpos]
    have hrew : 2 * (1 / 2 - A_num / (2 * L)) = 1 - A_num / L := by field_simp
    linarith

/-- **Pointwise ordinary shortfall bound**:
For every ordinary sender `y ∈ S` with `U₀_val t ≤ oddPart y`,
`max 0 (1 - ∑ z ∈ oddIcc N, totalWeight t N S y z) ≤ ordTrimCred y + ordMarkCred y + ordRateCred y`! -/
theorem ordinary_single_shortfall_le {t N y : ℕ} {S : Finset ℕ}
    (ht : 2 ≤ t) (hN : N₀_val t ≤ N) (hS : IsEvenIndep t N S)
    (hy : y ∈ S) (hord : isOrdinary t N y) (hu0 : U₀_val t ≤ oddPart y) :
    max 0 (1 - ∑ z ∈ oddIcc N, totalWeight t N S y z) ≤
      ordTrimCred t N S y + ordMarkCred t N S y + ordRateCred t N S y := by
  classical
  have hy_mem := mem_Icc.mp (hS.1.1 hy)
  have hy_ev := hS.2 y hy
  have hN1m : 1000000 ≤ N := (N₀_ge_million t).trans hN
  have hZpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hu_pos : 0 < oddPart y := oddPart_pos_of_pos hy_mem.1
  have hu_odd : Odd (oddPart y) := odd_oddPart (by omega : y ≠ 0)
  have hL_pos : 0 < LVal y := by
    unfold LVal; exact Real.log_pos (by exact_mod_cast (by omega : 1 < 6 * y))
  have hQ_pos : 0 < QOrd t N S y := lt_of_lt_of_le hL_pos (le_max_left _ _)
  -- Nonnegativity of all 3 local credits:
  have htrim_nn : 0 ≤ ordTrimCred t N S y := by
    unfold ordTrimCred
    split_ifs with hr
    · have hspec := lossTriple_spec hr.2.2.2.1
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast hspec.1.one_le)) hZpos.le
    · exact le_rfl
  have hmark_nn : 0 ≤ ordMarkCred t N S y := by
    unfold ordMarkCred
    have hs_nn : 0 ≤ sOrd t N S y := le_max_left 0 _
    split_ifs <;> linarith
  have hrate_nn : 0 ≤ ordRateCred t N S y := by
    refine Finset.sum_nonneg fun d _ ↦ add_nonneg ?_ ?_ <;>
      (split_ifs <;> first | exact le_max_left (0 : ℝ) _ | exact le_rfl)
  -- It suffices to show `1 ≤ (∑ z ∈ oddIcc N, totalWeight y z) + ordTrimCred + ordMarkCred + ordRateCred`!
  refine max_le (by linarith) ?_
  suffices hsup : 1 ≤ (∑ z ∈ oddIcc N, totalWeight t N S y z) +
      ordTrimCred t N S y + ordMarkCred t N S y + ordRateCred t N S y by linarith
  -- Lower bound `∑ z ∈ oddIcc N, totalWeight y z ≥ ∑ z ∈ oddIcc N, wBudget y z + ∑ z ∈ oddIcc N, wMark y z`!
  have htot_ge : (∑ z ∈ oddIcc N, wBudget t N S y z) + (∑ z ∈ oddIcc N, wMark t N S y z) ≤
      ∑ z ∈ oddIcc N, totalWeight t N S y z := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun z hz ↦ ?_
    unfold totalWeight
    have hR : 0 ≤ wRes t N S y z := by
      unfold wRes; rw [if_neg]; intro hres
      exact hord.2.2 hres.2.1.1.1
    have hL : 0 ≤ wLP t N S y z := by
      unfold wLP; rw [if_neg]; rintro ⟨hlp, _⟩
      exact isOrdinary_not_hasLargePrime hord hlp
    linarith
  -- Step A: `∑ z ∈ oddIcc N, wMark y z + ordMarkCred y ≥ 2 * sOrd y`!
  have hmark_sup : 2 * sOrd t N S y ≤ (∑ z ∈ oddIcc N, wMark t N S y z) + ordMarkCred t N S y := by
    by_cases hs : 0 < sOrd t N S y
    · have hap := active_marker_props ht hN hS hy hord hu0 hs
      have hCu := twoPart_mul_oddPart y
      have hC_ge4 := hap.2.2.2.2.1
      have hzm_eq : (twoPart y - 1) * oddPart y = y - oddPart y := by rw [Nat.sub_mul, one_mul, hCu]
      have hzp_eq : (twoPart y + 1) * oddPart y = y + oddPart y := by rw [add_mul, one_mul, hCu]
      have hzm_mem : y - oddPart y ∈ oddIcc N := by rw [← hzm_eq]; exact (hap.2.2.2.2.2 _ (Or.inl rfl)).1
      have hzp_mem : y + oddPart y ∈ oddIcc N := by rw [← hzp_eq]; exact (hap.2.2.2.2.2 _ (Or.inr rfl)).1
      have hne_mp : y - oddPart y ≠ y + oddPart y := by omega
      have hpm_m : isProspMarker t N S y (y - oddPart y) :=
        ⟨hy, hord, hu0, hs, Or.inl (by
          have : oddPart y ≤ y := Nat.le_of_dvd hy_mem.1 (oddPart_dvd_self y); omega)⟩
      have hpm_p : isProspMarker t N S y (y + oddPart y) := ⟨hy, hord, hu0, hs, Or.inr rfl⟩
      have hsub_pair : ({y - oddPart y, y + oddPart y} : Finset ℕ) ⊆ oddIcc N := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have hmark_nn_z : ∀ z ∈ oddIcc N, 0 ≤ wMark t N S y z := fun z _ ↦ by
        unfold wMark; split_ifs <;> first | exact hs.le | exact le_rfl
      have hsum_ge : wMark t N S y (y - oddPart y) + wMark t N S y (y + oddPart y) ≤
          ∑ z ∈ oddIcc N, wMark t N S y z := by
        have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub_pair (fun z hz _ ↦ hmark_nn_z z hz)
        rwa [Finset.sum_pair hne_mp] at h1
      unfold wMark at hsum_ge ⊢
      unfold ordMarkCred
      by_cases hm : hasRetainedMarker t N S (y - oddPart y) ∧ markerWinner t N S (y - oddPart y) = y <;>
      by_cases hp : hasRetainedMarker t N S (y + oddPart y) ∧ markerWinner t N S (y + oddPart y) = y <;>
      simp [hm, hp, hpm_m, hpm_p] at hsum_ge ⊢ <;> linarith
    · push Not at hs
      have hs0 : sOrd t N S y = 0 := le_antisymm hs (le_max_left 0 _)
      have hsum_nn : 0 ≤ ∑ z ∈ oddIcc N, wMark t N S y z :=
        Finset.sum_nonneg fun z _ ↦ by unfold wMark; split_ifs <;> first | exact le_max_left (0 : ℝ) _ | exact le_rfl
      rw [hs0]; linarith
  -- Step B: Lower bound `∑ z ∈ oddIcc N, wBudget y z` via the pairwise-disjoint `(z, d)` sigma sum!
  set D_u := (oddPart y).divisors.filter (fun d ↦ t ≤ d ∧ IsPrimePow d)
  -- Helper: for every `d ∈ D_u`, both `y - d` and `y + d` lie in `oddIcc N` AND `d ∈ usualSteps t N (y ± d)`!
  have hd_props : ∀ d ∈ D_u,
      d < y ∧ y + d ≤ N ∧
      y - d ∈ oddIcc N ∧ y + d ∈ oddIcc N ∧
      d ∈ usualSteps t N (y - d) ∧ d ∈ usualSteps t N (y + d) := by
    intro d hd
    simp only [D_u, mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨hdu, _⟩, hdt, hpp⟩ := hd
    have hd_odd : Odd d := odd_of_dvd_odd hu_odd hdu
    have hd_y : d ∣ y := hdu.trans (oddPart_dvd_self y)
    have hrng := ordinary_steps_in_range hN hy_mem.1 hy_mem.2 hy_ev hord hd_odd hpp hd_y
    have hnlp : ¬ isLargePrime t N d := fun hlp ↦ isOrdinary_not_hasLargePrime hord ⟨d, hlp, hd_y⟩
    have hzm_odd : Odd (y - d) := by
      rcases hy_ev with ⟨m, hm⟩; rcases hd_odd with ⟨k, hk⟩; exact ⟨m - k - 1, by omega⟩
    have hzp_odd : Odd (y + d) := by
      rcases hy_ev with ⟨m, hm⟩; rcases hd_odd with ⟨k, hk⟩; exact ⟨m + k, by omega⟩
    have hzm_mem : y - d ∈ oddIcc N := mem_oddIcc_of (by omega) (by omega) hzm_odd
    have hzp_mem : y + d ∈ oddIcc N := mem_oddIcc_of (by omega) (by omega) hzp_odd
    have hdzm : d ∣ y - d := Nat.dvd_sub hd_y dvd_rfl
    have hdzp : d ∣ y + d := dvd_add hd_y dvd_rfl
    refine ⟨hrng.2.2, by omega, hzm_mem, hzp_mem, ?_, ?_⟩
    · simp only [usualSteps, mem_filter, Nat.mem_divisors]
      exact ⟨⟨hdzm, by omega⟩, hdt, hpp, hnlp⟩
    · simp only [usualSteps, mem_filter, Nat.mem_divisors]
      exact ⟨⟨hdzp, by omega⟩, hdt, hpp, hnlp⟩
  -- Build the finite set of `(z, d)` pairs claimed by `y`: direct `(y ± d, d)` + restoration `(y ± 3q, q)`!
  set P_dir_m : Finset (ℕ × ℕ) := D_u.image (fun d ↦ (y - d, d))
  set P_dir_p : Finset (ℕ × ℕ) := D_u.image (fun d ↦ (y + d, d))
  set q₀ := lossQ t N S y
  set P_rest : Finset (ℕ × ℕ) :=
    if isRestoredOrd t N S y then {(y - 3 * q₀, q₀), (y + 3 * q₀, q₀)} else ∅
  -- All pairs in `P_dir_m ∪ P_dir_p ∪ P_rest` lie in `(oddIcc N).sigma (usualSteps t N)` (as pairs)!
  have hdisj_mp : Disjoint P_dir_m P_dir_p := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    rcases mem_image.mp h1 with ⟨d₁, hd₁, rfl⟩
    rcases mem_image.mp h2 with ⟨d₂, hd₂, heq⟩
    have hpair := Prod.mk.inj heq
    have hdt1 : t ≤ d₁ := (mem_filter.mp hd₁).2.1
    omega
  have hdisj_mr : Disjoint (P_dir_m ∪ P_dir_p) P_rest := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    by_cases hrest : isRestoredOrd t N S y
    · simp only [P_rest, if_pos hrest] at h2
      simp only [mem_insert, mem_singleton] at h2
      have hany : hasAnyLossGeT t N S y := by
        by_contra hno; unfold isRestoredOrd lostSignCount at hrest
        rw [if_neg hno] at hrest; omega
      have hq₀_pos : 0 < q₀ := (lossTriple_spec hany).1.pos
      rcases mem_union.mp h1 with hm | hp
      · rcases mem_image.mp hm with ⟨d, hd, rfl⟩
        have hlt := (hd_props d hd).1
        rcases h2 with heq | heq
        · have ⟨h1', h2'⟩ := Prod.mk.inj heq; subst h2'; omega
        · have ⟨h1', h2'⟩ := Prod.mk.inj heq; subst h2'; omega
      · rcases mem_image.mp hp with ⟨d, hd, rfl⟩
        have hlt := (hd_props d hd).1
        rcases h2 with heq | heq
        · have ⟨h1', h2'⟩ := Prod.mk.inj heq; subst h2'; omega
        · have ⟨h1', h2'⟩ := Prod.mk.inj heq; subst h2'; omega
    · simp only [P_rest, if_neg hrest] at h2; exact notMem_empty p h2
  -- Extract restoration facts when `isRestoredOrd t N S y` holds!
  have hrest_val : (if isRestoredOrd t N S y then Real.log (q₀ : ℝ) / Real.log (N : ℝ) else 0) ≤
      ∑ p ∈ P_rest, budgetWeight t N S y p.1 p.2 ∧
      (∀ p ∈ P_rest, p.1 ∈ oddIcc N ∧ p.2 ∈ usualSteps t N p.1) := by
    by_cases hrest : isRestoredOrd t N S y
    · rw [if_pos hrest]; simp only [P_rest, if_pos hrest]
      have hany : hasAnyLossGeT t N S y := by
        by_contra hno; unfold isRestoredOrd lostSignCount at hrest
        rw [if_neg hno] at hrest; omega
      have hspec := lossTriple_spec hany
      have hcnt2 : lostSignCount t N S y = 2 := hrest.2.2.1
      have hboth : isLostSign t N S y (q₀ ^ lossI t N S y) false ∧
          isLostSign t N S y (q₀ ^ lossI t N S y) true := by
        unfold lostSignCount at hcnt2; rw [if_pos hany] at hcnt2; dsimp only at hcnt2
        split_ifs at hcnt2 with h1 h2 <;> first | exact ⟨h1, h2⟩ | omega
      rcases hboth.1 with ⟨hqi_lt, x_m, hxm, hdvd_m⟩
      rcases hboth.2 with ⟨x_p, hxp, hdvd_p⟩
      rcases hspec.2.2.2.2.1 with ⟨a, ha1, hAeq⟩
      have hq₀_prime := hspec.1
      have hq₀_odd : Odd q₀ := odd_of_dvd_odd hu_odd
        ((dvd_pow_self q₀ (by have := hspec.2.2.1; omega)).trans hspec.2.2.2.1)
      -- Both `x_m` and `x_p` have `twoPart = 2^a = lossA`!
      have htx_eq : ∀ x_r z₀, isReservedBy t N S z₀ x_r →
          q₀ ^ lossI t N S y ∣ T_val t * (twoPart x_r - 1) →
          (z₀ = y + q₀ ^ lossI t N S y ∨ y = z₀ + q₀ ^ lossI t N S y) →
          twoPart x_r = 2 ^ a := by
        intro x_r z₀ hrx hdvd_r hyz_r
        have hrm := mem_Icc.mp (hS.1.1 hrx.1)
        have hCr2 := twoPart_ge_two_of_even hrm.1 (hS.2 x_r hrx.1)
        have hwell := hrx.2.1.2.2; rw [hrx.2.2] at hwell
        have hi1 := hspec.2.2.1
        have hls := loss_structure_at_IA ht hCr2 hq₀_prime hi1
          (le_trans hspec.2.1 (Nat.le_self_pow (by omega) q₀))
          hdvd_r (by rw [← hrx.2.2]; exact dvd_mul_right _ _) hyz_r hwell.1 hwell.2
        have hNpos : 0 < N := by omega
        have hfr1 : 1 ≤ x_r.factorization 2 := by
          by_contra h0; have h0' : x_r.factorization 2 = 0 := by omega
          unfold twoPart at hCr2; rw [h0', pow_zero] at hCr2; omega
        have ha_eq : x_r.factorization 2 = a := by
          by_contra hne
          have h1 : (y : ℝ) ∈ intervalI N (2 ^ x_r.factorization 2) := hls.1
          have h2 : (y : ℝ) ∈ intervalI N (2 ^ a) := by rw [← hAeq]; exact hspec.2.2.2.2.2.1
          exact Set.disjoint_left.mp (intervalI_disjoint hNpos hfr1 ha1 hne) h1 h2
        unfold twoPart; rw [ha_eq]
      have htxm := htx_eq x_m (y - q₀ ^ lossI t N S y) hxm hdvd_m (Or.inr (by omega))
      have htxp := htx_eq x_p (y + q₀ ^ lossI t N S y) hxp hdvd_p (Or.inl rfl)
      have hminus : 2 ^ a - 1 ∣ y - q₀ ^ lossI t N S y := by
        rw [← htxm, ← hxm.2.2]; exact dvd_mul_right _ _
      have hplus : 2 ^ a - 1 ∣ y + q₀ ^ lossI t N S y := by
        rw [← htxp, ← hxp.2.2]; exact dvd_mul_right _ _
      have hqi_dvd : q₀ ^ lossI t N S y ∣ 2 ^ a - 1 := by rw [← hAeq]; exact hspec.2.2.2.2.2.2.1
      obtain ⟨hi1_eq, hAm1_q, h4A, hq₀_y, _⟩ :=
        double_loss_mersenne_and_three ha1 hq₀_prime hq₀_odd hspec.2.2.1 hqi_lt hqi_dvd hminus hplus
      have ha2 : 2 ≤ a := by
        by_contra hlt; have : a = 1 := by omega
        subst this; norm_num at h4A
      rw [hi1_eq, pow_one] at hxm hxp
      have hdrest := double_loss_restoration ht hN hS hy hrest.2.2.2 ha2 hq₀_prime hq₀_odd
        hspec.2.1 hAm1_q hq₀_y hxm htxm hxp htxp
      have hcop4q : Nat.Coprime 4 q₀ := by
        simpa using (Nat.coprime_two_left.mpr hq₀_odd).pow_left 2
      have h4qy : 4 * q₀ ∣ y := hcop4q.mul_dvd_of_dvd_of_dvd hrest.2.2.2 hq₀_y
      have h3qy : 3 * q₀ ∣ y := by
        rcases hdrest.1 with ⟨k, hk⟩
        have hqU : q₀ * (y / q₀) = y := Nat.mul_div_cancel' hq₀_y
        exact ⟨k, by rw [← hqU, hk]; ring⟩
      have h4q_le : 4 * q₀ ≤ y := Nat.le_of_dvd hy_mem.1 h4qy
      have hzm_free : ¬ isProhibitedStep t N S (y - 3 * q₀) q₀ := by
        rintro ⟨x', hx', _⟩; exact hdrest.2.2.2.2.2.2.2.1 x' hx'
      have hzp_free : ¬ isProhibitedStep t N S (y + 3 * q₀) q₀ := by
        rintro ⟨x', hx', _⟩; exact hdrest.2.2.2.2.2.2.2.2.1 x' hx'
      have hne_r : (y - 3 * q₀, q₀) ≠ (y + 3 * q₀, q₀) := by
        intro heq; have := (Prod.mk.inj heq).1; have := hq₀_prime.pos; omega
      have hzm_mem := hdrest.2.2.2.1
      have hzp_mem := hdrest.2.2.2.2.1
      have hnlp_q : ¬ isLargePrime t N q₀ := fun hlp ↦ isOrdinary_not_hasLargePrime hord ⟨q₀, hlp, hq₀_y⟩
      have hq_us_m : q₀ ∈ usualSteps t N (y - 3 * q₀) := by
        simp only [usualSteps, mem_filter, Nat.mem_divisors]
        refine ⟨⟨Nat.dvd_sub hq₀_y (dvd_mul_left q₀ 3), by have := hq₀_prime.pos; omega⟩,
          hspec.2.1, hq₀_prime.isPrimePow, hnlp_q⟩
      have hq_us_p : q₀ ∈ usualSteps t N (y + 3 * q₀) := by
        simp only [usualSteps, mem_filter, Nat.mem_divisors]
        refine ⟨⟨dvd_add hq₀_y (dvd_mul_left q₀ 3), by have := hq₀_prime.pos; omega⟩,
          hspec.2.1, hq₀_prime.isPrimePow, hnlp_q⟩
      constructor
      · rw [Finset.sum_pair hne_r]
        have hbw_m : budgetWeight t N S y (y - 3 * q₀) q₀ = stepRate t N S (y - 3 * q₀) q₀ := by
          unfold budgetWeight
          rw [if_neg (by have := hq₀_prime.pos; omega),
              if_pos ⟨Or.inr (by omega), h4qy, h3qy⟩]
        have hbw_p : budgetWeight t N S y (y + 3 * q₀) q₀ = stepRate t N S (y + 3 * q₀) q₀ := by
          unfold budgetWeight
          rw [if_neg (by have := hq₀_prime.pos; omega),
              if_pos ⟨Or.inl rfl, h4qy, h3qy⟩]
        rw [hbw_m, hbw_p]
        have h1 := stepRate_ge_half_Z ht hN hS hzm_mem hzm_free
        have h2 := stepRate_ge_half_Z ht hN hS hzp_mem hzp_free
        rw [ArithmeticFunction.vonMangoldt_apply_prime hq₀_prime] at h1 h2
        have hadd : Real.log (q₀ : ℝ) / (2 * Real.log (N : ℝ)) +
            Real.log (q₀ : ℝ) / (2 * Real.log (N : ℝ)) = Real.log (q₀ : ℝ) / Real.log (N : ℝ) := by
          field_simp; ring
        linarith
      · intro p hp; simp only [mem_insert, mem_singleton] at hp
        rcases hp with rfl | rfl
        · exact ⟨hzm_mem, hq_us_m⟩
        · exact ⟨hzp_mem, hq_us_p⟩
    · rw [if_neg hrest]; simp only [P_rest, if_neg hrest, Finset.sum_empty]
      exact ⟨le_rfl, fun p hp ↦ False.elim (notMem_empty p hp)⟩
  -- Now lower bound `∑ z ∈ oddIcc N, wBudget y z` by summing `budgetWeight` over `P_dir_m ∪ P_dir_p ∪ P_rest`!
  have hB_ge : (∑ d ∈ D_u, stepRate t N S (y - d) d) + (∑ d ∈ D_u, stepRate t N S (y + d) d) +
      (if isRestoredOrd t N S y then Real.log (q₀ : ℝ) / Real.log (N : ℝ) else 0) ≤
      ∑ z ∈ oddIcc N, wBudget t N S y z := by
    set AllPairs := (oddIcc N).biUnion (fun z ↦ (usualSteps t N z).image (fun d ↦ (z, d)))
    have hbiU_eq : ∑ z ∈ oddIcc N, wBudget t N S y z =
        ∑ p ∈ AllPairs, budgetWeight t N S y p.1 p.2 := by
      unfold wBudget AllPairs
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [Finset.sum_image]
        intro d₁ _ d₂ _ heq; exact (Prod.mk.inj heq).2
      · intro z₁ _ z₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p h1 h2
        rcases mem_image.mp h1 with ⟨d₁, _, rfl⟩
        rcases mem_image.mp h2 with ⟨d₂, _, heq⟩
        exact hne (Prod.mk.inj heq).1.symm
    have hsub_all : P_dir_m ∪ P_dir_p ∪ P_rest ⊆ AllPairs := by
      intro p hp
      simp only [AllPairs, mem_biUnion, mem_image]
      rcases mem_union.mp hp with hmp | hr
      · rcases mem_union.mp hmp with hm | hp'
        · rcases mem_image.mp hm with ⟨d, hd, rfl⟩
          have hp' := hd_props d hd
          exact ⟨y - d, hp'.2.2.1, d, hp'.2.2.2.2.1, rfl⟩
        · rcases mem_image.mp hp' with ⟨d, hd, rfl⟩
          have hp' := hd_props d hd
          exact ⟨y + d, hp'.2.2.2.1, d, hp'.2.2.2.2.2, rfl⟩
      · have hr' := hrest_val.2 p hr
        exact ⟨p.1, hr'.1, p.2, hr'.2, rfl⟩
    have hbw_nn : ∀ p ∈ AllPairs, 0 ≤ budgetWeight t N S y p.1 p.2 := by
      intro p hp
      simp only [AllPairs, mem_biUnion, mem_image] at hp
      rcases hp with ⟨z, hz, d, _, rfl⟩
      unfold budgetWeight
      split_ifs <;> first | exact le_rfl | exact stepRate_nonneg ht hN hS hz
    have hsum_sub := Finset.sum_le_sum_of_subset_of_nonneg hsub_all (fun p hp _ ↦ hbw_nn p hp)
    rw [← hbiU_eq] at hsum_sub
    rw [Finset.sum_union hdisj_mr, Finset.sum_union hdisj_mp] at hsum_sub
    have hm_eq : ∑ p ∈ P_dir_m, budgetWeight t N S y p.1 p.2 = ∑ d ∈ D_u, stepRate t N S (y - d) d := by
      rw [Finset.sum_image (fun d₁ _ d₂ _ h ↦ (Prod.mk.inj h).2)]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hlt := (hd_props d hd).1
      unfold budgetWeight; rw [if_pos (Or.inr (by omega))]
    have hp_eq : ∑ p ∈ P_dir_p, budgetWeight t N S y p.1 p.2 = ∑ d ∈ D_u, stepRate t N S (y + d) d := by
      rw [Finset.sum_image (fun d₁ _ d₂ _ h ↦ (Prod.mk.inj h).2)]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      unfold budgetWeight; rw [if_pos (Or.inl rfl)]
    rw [hm_eq, hp_eq] at hsum_sub
    linarith [hrest_val.1]
  -- Step C: Combine `wBudget + ordRateCred`!
  -- For every `d ∈ D_u` and sign `σ`, `stepRate + (if ¬ lost then max 0 (Λ d / Q - stepRate) else 0) ≥ if ¬ lost then Λ d / Q else 0`!
  have hBR_ge :
      (∑ d ∈ D_u, ((if ¬ isLostSign t N S y d false then Λ d / QOrd t N S y else 0) +
                   (if ¬ isLostSign t N S y d true then Λ d / QOrd t N S y else 0))) ≤
      (∑ d ∈ D_u, stepRate t N S (y - d) d) + (∑ d ∈ D_u, stepRate t N S (y + d) d) +
        ordRateCred t N S y := by
    unfold ordRateCred
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun d hd ↦ ?_
    have hp' := hd_props d hd
    have hsm_nn := stepRate_nonneg ht hN hS hp'.2.2.1 (d := d)
    have hsp_nn := stepRate_nonneg ht hN hS hp'.2.2.2.1 (d := d)
    have h1 : (if ¬ isLostSign t N S y d false then Λ d / QOrd t N S y else 0) ≤
        stepRate t N S (y - d) d + (if ¬ isLostSign t N S y d false then
          max 0 (Λ d / QOrd t N S y - stepRate t N S (y - d) d) else 0) := by
      by_cases hl : isLostSign t N S y d false
      · simp only [hl, not_true_eq_false, ↓reduceIte]; linarith
      · simp only [hl, not_false_eq_true, ↓reduceIte]
        linarith [le_max_right (0 : ℝ) (Λ d / QOrd t N S y - stepRate t N S (y - d) d)]
    have h2 : (if ¬ isLostSign t N S y d true then Λ d / QOrd t N S y else 0) ≤
        stepRate t N S (y + d) d + (if ¬ isLostSign t N S y d true then
          max 0 (Λ d / QOrd t N S y - stepRate t N S (y + d) d) else 0) := by
      by_cases hl : isLostSign t N S y d true
      · simp only [hl, not_true_eq_false, ↓reduceIte]; linarith
      · simp only [hl, not_false_eq_true, ↓reduceIte]
        linarith [le_max_right (0 : ℝ) (Λ d / QOrd t N S y - stepRate t N S (y + d) d)]
    linarith
  -- Step D: Evaluate the sum of available `Λ d` over `D_u`!
  -- `∑ d ∈ D_u, Λ d = fVal t (oddPart y) = log u - log gcd(u, T)`!
  have hsum_Du : ∑ d ∈ D_u, Λ d = fVal t (oddPart y) := by
    rw [← sum_vonMangoldt_ge_eq_fVal hu_pos]
    refine Finset.sum_subset (fun d hd ↦ by
      simp only [D_u, mem_filter] at hd ⊢; exact ⟨hd.1, hd.2.1⟩) (fun d hd hnd ↦ ?_)
    simp only [mem_filter] at hd
    simp only [D_u, mem_filter] at hnd
    have hnot_pp : ¬ IsPrimePow d := fun hpp ↦ hnd ⟨hd.1, hd.2, hpp⟩
    exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnot_pp
  -- Subtract lost signs: `∑ d ∈ D_u, ((if lost⁻ then Λ d else 0) + (if lost⁺ then Λ d else 0)) ≤ 4 log T + lostSignCount * log q₀`!
  have hlost_bound :
      ∑ d ∈ D_u, ((if isLostSign t N S y d false then Λ d else 0) +
                  (if isLostSign t N S y d true then Λ d else 0)) ≤
      4 * Real.log (T_val t : ℝ) + (lostSignCount t N S y : ℝ) * Real.log (q₀ : ℝ) := by
    -- Split `D_u` into prime bases `< t` and prime bases `≥ t`!
    set D_lt := D_u.filter (fun d ↦ ∃ p, Nat.Prime p ∧ p < t ∧ p ∣ d)
    set D_ge := D_u.filter (fun d ↦ ¬ (∃ p, Nat.Prime p ∧ p < t ∧ p ∣ d))
    have hsplit_D := (Finset.sum_filter_add_sum_filter_not D_u
      (fun d ↦ ∃ p, Nat.Prime p ∧ p < t ∧ p ∣ d)
      (fun d ↦ (if isLostSign t N S y d false then Λ d else 0) +
               (if isLostSign t N S y d true then Λ d else 0))).symm
    rw [hsplit_D]
    -- Part 1 (`D_lt`): `≤ 2 * (2 * log T) = 4 * log T` via `sum_lost_base_lt_t_le`!
    set L_lt := ((oddPart y).divisors.filter fun d ↦
      t ≤ d ∧ IsPrimePow d ∧ (∃ p, Nat.Prime p ∧ p < t ∧ p ∣ d) ∧
      (isLostSign t N S y d false ∨ isLostSign t N S y d true))
    have hpart_lt : ∑ d ∈ D_lt, ((if isLostSign t N S y d false then Λ d else 0) +
        (if isLostSign t N S y d true then Λ d else 0)) ≤ 4 * Real.log (T_val t : ℝ) := by
      have hle_2L : ∑ d ∈ D_lt, ((if isLostSign t N S y d false then Λ d else 0) +
          (if isLostSign t N S y d true then Λ d else 0)) ≤ ∑ d ∈ L_lt, (2 * Λ d) := by
        have hsub_eq : ∑ d ∈ D_lt, ((if isLostSign t N S y d false then Λ d else 0) +
            (if isLostSign t N S y d true then Λ d else 0)) =
            ∑ d ∈ L_lt, ((if isLostSign t N S y d false then Λ d else 0) +
            (if isLostSign t N S y d true then Λ d else 0)) := by
          symm
          refine Finset.sum_subset (fun d hd ↦ by
            simp only [L_lt, D_lt, D_u, mem_filter] at hd ⊢
            exact ⟨⟨hd.1, hd.2.1, hd.2.2.1⟩, hd.2.2.2.1⟩) (fun d hd hnl ↦ ?_)
          simp only [D_lt, D_u, mem_filter] at hd
          simp only [L_lt, mem_filter] at hnl
          have hno : ¬ (isLostSign t N S y d false ∨ isLostSign t N S y d true) :=
            fun hor ↦ hnl ⟨hd.1.1, hd.1.2.1, hd.1.2.2, hd.2, hor⟩
          push Not at hno
          rw [if_neg hno.1, if_neg hno.2, add_zero]
        rw [hsub_eq]
        refine Finset.sum_le_sum fun d _ ↦ ?_
        have hΛ : 0 ≤ Λ d := ArithmeticFunction.vonMangoldt_nonneg
        split_ifs <;> linarith
      rw [← Finset.mul_sum] at hle_2L
      have hLlt := sum_lost_base_lt_t_le ht hN hS hy
      dsimp only at hLlt
      linarith
    -- Part 2 (`D_ge`): ONLY the unique `d_* = q₀ ^ (lossI y)` can have any lost sign!
    have hpart_ge : ∑ d ∈ D_ge, ((if isLostSign t N S y d false then Λ d else 0) +
        (if isLostSign t N S y d true then Λ d else 0)) ≤
        (lostSignCount t N S y : ℝ) * Real.log (q₀ : ℝ) := by
      by_cases hany : hasAnyLossGeT t N S y
      · set d_uniq := q₀ ^ lossI t N S y
        have hspec := lossTriple_spec hany
        have hi1 := hspec.2.2.1
        have hΛ_uniq : Λ d_uniq = Real.log (q₀ : ℝ) :=
          (ArithmeticFunction.vonMangoldt_apply_pow (by omega : lossI t N S y ≠ 0)).trans
            (ArithmeticFunction.vonMangoldt_apply_prime hspec.1)
        have hzero_other : ∀ d ∈ D_ge, d ≠ d_uniq →
            (if isLostSign t N S y d false then Λ d else 0) +
            (if isLostSign t N S y d true then Λ d else 0) = 0 := by
          intro d hd hne
          simp only [D_ge, D_u, mem_filter, Nat.mem_divisors] at hd
          obtain ⟨⟨⟨hdu, _⟩, _, ⟨p, i, hp_irred, hi_pos, rfl⟩⟩, hnot_lt⟩ := hd
          have hp : Nat.Prime p := hp_irred.nat_prime
          have htp : t ≤ p := by
            by_contra hlt; push Not at hlt
            exact hnot_lt ⟨p, hp, hlt, dvd_pow_self p (by omega)⟩
          have hno : ∀ σ, ¬ isLostSign t N S y (p ^ i) σ := by
            intro σ hlost
            obtain ⟨A, hA⟩ := hasLostBaseAt_of_lostSign ht hN hS hy hp htp hi_pos hdu hlost
            obtain ⟨hq_eq, hi_eq, _⟩ := lossTriple_eq_of hN hA
            exact hne (by unfold d_uniq q₀; rw [hq_eq, hi_eq])
          rw [if_neg (hno false), if_neg (hno true), add_zero]
        have hval_uniq : (if isLostSign t N S y d_uniq false then Λ d_uniq else 0) +
            (if isLostSign t N S y d_uniq true then Λ d_uniq else 0) =
            (lostSignCount t N S y : ℝ) * Real.log (q₀ : ℝ) := by
          unfold lostSignCount
          rw [if_pos hany]; dsimp only
          change (if isLostSign t N S y d_uniq false then Λ d_uniq else 0) +
            (if isLostSign t N S y d_uniq true then Λ d_uniq else 0) =
            (((if isLostSign t N S y d_uniq false then 1 else 0) +
              (if isLostSign t N S y d_uniq true then 1 else 0) : ℕ) : ℝ) * Real.log (q₀ : ℝ)
          rw [hΛ_uniq]
          split_ifs <;> push_cast <;> ring
        by_cases hmem : d_uniq ∈ D_ge
        · rw [Finset.sum_eq_single d_uniq hzero_other (fun h ↦ False.elim (h hmem)), hval_uniq]
        · rw [Finset.sum_eq_zero (fun d hd ↦ hzero_other d hd (fun heq ↦ hmem (heq ▸ hd)))]
          exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hspec.1.one_le))
      · rw [Finset.sum_eq_zero]
        · unfold lostSignCount; rw [if_neg hany]; simp
        · intro d hd
          simp only [D_ge, D_u, mem_filter, Nat.mem_divisors] at hd
          obtain ⟨⟨⟨hdu, _⟩, _, ⟨p, i, hp_irred, hi_pos, rfl⟩⟩, hnot_lt⟩ := hd
          have hp : Nat.Prime p := hp_irred.nat_prime
          have htp : t ≤ p := by
            by_contra hlt; push Not at hlt
            exact hnot_lt ⟨p, hp, hlt, dvd_pow_self p (by omega)⟩
          have hno : ∀ σ, ¬ isLostSign t N S y (p ^ i) σ := fun σ hlost ↦ by
            obtain ⟨A, hA⟩ := hasLostBaseAt_of_lostSign ht hN hS hy hp htp hi_pos hdu hlost
            exact hany ⟨p, i, A, hA⟩
          rw [if_neg (hno false), if_neg (hno true), add_zero]
    linarith
  -- Step E: Compare `(restored + reset) * log q₀ / log N` vs `(restored + reset) * log q₀ / QOrd y`!
  -- Whenever `hasAnyLossGeT`, `y ∈ I_A ⇒ y > N / 3 ⇒ LVal y = log(6 y) > log(2 N) > log N`, so `log N ≤ QOrd y`!
  have hlogN_le_Q_of_loss : hasAnyLossGeT t N S y → Real.log (N : ℝ) ≤ QOrd t N S y := by
    intro hany
    have hspec := lossTriple_spec hany
    have hA_ge2 : 2 ≤ lossA t N S y := by
      rcases hspec.2.2.2.2.1 with ⟨a, ha, hAeq⟩
      rw [hAeq]; exact (show 2 = 2 ^ 1 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) ha
    have hy_gt_N3 : (N : ℝ) / 3 < (y : ℝ) := by
      have h1 : (1 / 3 : ℝ) ≤ ((lossA t N S y : ℝ) - 1) / ((lossA t N S y : ℝ) + 1) := by
        have : (2 : ℝ) ≤ (lossA t N S y : ℝ) := by exact_mod_cast hA_ge2
        rw [le_div_iff₀ (by linarith)]; linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) N)
      linarith [hspec.2.2.2.2.2.1.1]
    have hN_lt_6y : (N : ℝ) ≤ 6 * (y : ℝ) := by linarith
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    exact (Real.log_le_log hNpos hN_lt_6y).trans (le_max_left _ _)
  -- Relate `lostSignCount * log q₀ - (j + e) * log q₀ = kOrd y`!
  have hnet_loss :
      (lostSignCount t N S y : ℝ) * Real.log (q₀ : ℝ) / QOrd t N S y -
      ((if isRestoredOrd t N S y then Real.log (q₀ : ℝ) / Real.log (N : ℝ) else 0) +
        ordTrimCred t N S y) ≤
      kOrd t N S y / QOrd t N S y := by
    have hj_ge : (if isRestoredOrd t N S y then Real.log (q₀ : ℝ) / QOrd t N S y else 0) ≤
        (if isRestoredOrd t N S y then Real.log (q₀ : ℝ) / Real.log (N : ℝ) else 0) := by
      split_ifs with hr
      · have hany : hasAnyLossGeT t N S y := by
          by_contra hno; unfold isRestoredOrd lostSignCount at hr; rw [if_neg hno] at hr; omega
        have hq1 := (lossTriple_spec hany).1.one_le
        exact div_le_div_of_nonneg_left (Real.log_nonneg (by exact_mod_cast hq1)) hZpos
          (hlogN_le_Q_of_loss hany)
      · exact le_rfl
    have he_ge : (if isResetOrd t N S y then Real.log (q₀ : ℝ) / QOrd t N S y else 0) ≤
        ordTrimCred t N S y := by
      unfold ordTrimCred
      split_ifs with hr
      · have hany := hr.2.2.2.1
        have hq1 := (lossTriple_spec hany).1.one_le
        exact div_le_div_of_nonneg_left (Real.log_nonneg (by exact_mod_cast hq1)) hZpos
          (hlogN_le_Q_of_loss hany)
      · exact le_rfl
    -- Check exact identity `(lostSignCount - j - e) * log q₀ ≤ kOrd y` in all cases!
    have hnum_le : (lostSignCount t N S y : ℝ) * Real.log (q₀ : ℝ) -
        (if isRestoredOrd t N S y then Real.log (q₀ : ℝ) else 0) -
        (if isResetOrd t N S y then Real.log (q₀ : ℝ) else 0) ≤ kOrd t N S y := by
      by_cases hres : isResetOrd t N S y
      · -- Reset: `sPrelim y > 0`, so `lostSignCount ≤ 1 ∨ (lostSignCount = 2 ∧ 4 ∣ y)`!
        unfold kOrd; rw [if_pos hres]
        have hany := hres.2.2.2.1
        have hlogq_nn : 0 ≤ Real.log (q₀ : ℝ) := Real.log_nonneg (by exact_mod_cast (lossTriple_spec hany).1.one_le)
        have hcnt_le2 : lostSignCount t N S y ≤ 2 := by
          unfold lostSignCount; rw [if_pos hany]; dsimp only; split_ifs <;> omega
        by_cases hcnt2 : lostSignCount t N S y = 2
        · have h4y : 4 ∣ y := by
            by_contra hnd4
            have h0 := double_loss_D2_sPrelim_zero ht hN hS hy hcnt2 hnd4
            linarith [hres.2.2.1]
          have hrest : isRestoredOrd t N S y := ⟨hord, hu0, hcnt2, h4y⟩
          rw [if_pos hrest, if_pos hres, hcnt2]; push_cast; linarith
        · have hcnt_le1 : (lostSignCount t N S y : ℝ) ≤ 1 := by exact_mod_cast (by omega : lostSignCount t N S y ≤ 1)
          rw [if_pos hres]
          have h1 : (lostSignCount t N S y : ℝ) * Real.log (q₀ : ℝ) ≤ 1 * Real.log (q₀ : ℝ) :=
            mul_le_mul_of_nonneg_right hcnt_le1 hlogq_nn
          split_ifs <;> linarith
      · -- Not reset: `kOrd y = kPrelim y`!
        unfold kOrd kPrelim; rw [if_neg hres, if_neg hres]
        by_cases h0 : lostSignCount t N S y = 0
        · rw [if_pos h0, h0]
          have hnr : ¬ isRestoredOrd t N S y := fun hr ↦ by have := hr.2.2.1; omega
          rw [if_neg hnr]; simp
        · rw [if_neg h0]
          have hany : hasAnyLossGeT t N S y := by
            by_contra hno; unfold lostSignCount at h0; rw [if_neg hno] at h0; exact h0 rfl
          have hlogq_nn : 0 ≤ Real.log (q₀ : ℝ) := Real.log_nonneg (by exact_mod_cast (lossTriple_spec hany).1.one_le)
          have hcnt_le2 : lostSignCount t N S y ≤ 2 := by
            unfold lostSignCount; rw [if_pos hany]; dsimp only; split_ifs <;> omega
          by_cases h1 : lostSignCount t N S y = 1
          · rw [if_pos (Or.inl h1), h1]
            have hnr : ¬ isRestoredOrd t N S y := fun hr ↦ by have := hr.2.2.1; omega
            rw [if_neg hnr]; push_cast; linarith
          · have hcnt2 : lostSignCount t N S y = 2 := by omega
            by_cases h4y : 4 ∣ y
            · rw [if_pos (Or.inr h4y), if_pos ⟨hord, hu0, hcnt2, h4y⟩, hcnt2]; push_cast; linarith
            · have hnot14 : ¬ (lostSignCount t N S y = 1 ∨ 4 ∣ y) := fun hor ↦ hor.elim h1 h4y
              have hnotr : ¬ isRestoredOrd t N S y := fun hr ↦ h4y hr.2.2.2
              rw [if_neg hnot14, if_neg hnotr, hcnt2]
              push_cast; linarith
    have hdiv_le := div_le_div_of_nonneg_right hnum_le hQ_pos.le
    have hrew1 : ((if isRestoredOrd t N S y then Real.log (q₀ : ℝ) else 0) / QOrd t N S y) =
        (if isRestoredOrd t N S y then Real.log (q₀ : ℝ) / QOrd t N S y else 0) := by
      split_ifs <;> simp
    have hrew2 : ((if isResetOrd t N S y then Real.log (q₀ : ℝ) else 0) / QOrd t N S y) =
        (if isResetOrd t N S y then Real.log (q₀ : ℝ) / QOrd t N S y else 0) := by
      split_ifs <;> simp
    rw [sub_div, sub_div, hrew1, hrew2] at hdiv_le
    linarith
  -- Step F: Final assembly!
  have hgcd_le : Real.log (Nat.gcd (oddPart y) (lcmBelow t) : ℝ) ≤ Real.log (T_val t : ℝ) := by
    have hT_pos : 0 < T_val t := T_val_pos ht
    have hgcd_pos : 0 < Nat.gcd (oddPart y) (lcmBelow t) := Nat.gcd_pos_of_pos_left _ hu_pos
    have hle : Nat.gcd (oddPart y) (lcmBelow t) ≤ T_val t :=
      Nat.le_of_dvd hT_pos (Nat.gcd_dvd_right _ _)
    exact Real.log_le_log (by exact_mod_cast hgcd_pos) (by exact_mod_cast hle)
  have h6logT_le : 6 * Real.log (T_val t : ℝ) ≤ 2 * b₀_val t := by
    unfold b₀_val
    have hT_pos : (0 : ℝ) < (T_val t : ℝ) := by exact_mod_cast T_val_pos ht
    have hlog_le : Real.log (T_val t : ℝ) ≤ Real.log (2 * (T_val t : ℝ)) :=
      Real.log_le_log hT_pos (by linarith)
    linarith
  -- Rewrite available `Λ d / QOrd y` sum as `2 * fVal / QOrd - lost / QOrd`!
  have havail_id :
      ∑ d ∈ D_u, ((if ¬ isLostSign t N S y d false then Λ d / QOrd t N S y else 0) +
                  (if ¬ isLostSign t N S y d true then Λ d / QOrd t N S y else 0)) =
      (2 * fVal t (oddPart y) -
        ∑ d ∈ D_u, ((if isLostSign t N S y d false then Λ d else 0) +
                    (if isLostSign t N S y d true then Λ d else 0))) / QOrd t N S y := by
    rw [← hsum_Du, Finset.mul_sum, ← Finset.sum_sub_distrib]
    simp_rw [div_eq_mul_inv]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    split_ifs <;> ring
  have hA_ge : (2 * Real.log (oddPart y : ℝ) - kOrd t N S y - 2 * b₀_val t) / QOrd t N S y +
      2 * sOrd t N S y ≤
      (∑ z ∈ oddIcc N, totalWeight t N S y z) +
      ordTrimCred t N S y + ordMarkCred t N S y + ordRateCred t N S y := by
    have h1 : (2 * Real.log (oddPart y : ℝ) - 2 * b₀_val t -
        (lostSignCount t N S y : ℝ) * Real.log (q₀ : ℝ)) / QOrd t N S y ≤
        ∑ d ∈ D_u, ((if ¬ isLostSign t N S y d false then Λ d / QOrd t N S y else 0) +
                    (if ¬ isLostSign t N S y d true then Λ d / QOrd t N S y else 0)) := by
      rw [havail_id]
      refine div_le_div_of_nonneg_right ?_ hQ_pos.le
      unfold fVal; linarith
    have hrew_sub : (2 * Real.log (oddPart y : ℝ) - kOrd t N S y - 2 * b₀_val t) / QOrd t N S y =
        (2 * Real.log (oddPart y : ℝ) - 2 * b₀_val t) / QOrd t N S y - kOrd t N S y / QOrd t N S y := by
      ring
    have hrew_sub2 : (2 * Real.log (oddPart y : ℝ) - 2 * b₀_val t -
        (lostSignCount t N S y : ℝ) * Real.log (q₀ : ℝ)) / QOrd t N S y =
        (2 * Real.log (oddPart y : ℝ) - 2 * b₀_val t) / QOrd t N S y -
        (lostSignCount t N S y : ℝ) * Real.log (q₀ : ℝ) / QOrd t N S y := by
      ring
    rw [hrew_sub2] at h1
    rw [hrew_sub]
    linarith
  -- Apply `supply_ge_one` to `A_num = 2 * log u - kOrd y - 2 * b₀_val t`!
  have hsup1 := supply_ge_one (A_num := 2 * Real.log (oddPart y : ℝ) - kOrd t N S y - 2 * b₀_val t) hL_pos
  have hrew_s : 1 / 2 - (2 * Real.log (oddPart y : ℝ) - kOrd t N S y - 2 * b₀_val t) / (2 * LVal y) =
      1 / 2 - (Real.log (oddPart y : ℝ) - kOrd t N S y / 2 - b₀_val t) / LVal y := by
    field_simp
  rw [hrew_s] at hsup1
  exact hsup1.trans hA_ge

/-! ## 4. Global Ordinary Shortfall Sum `≤ C_ord_tot t * Real.log N` -/

noncomputable def C_ord_tot (t : ℕ) : ℝ :=
  C_trim t + Collision.C_hit (Real.log 6 + 2 * b₀_val t) (K_val t) +
    C_strip_omit t + C_ordinary t

lemma C_ord_tot_nonneg {t : ℕ} (ht : 2 ≤ t) : 0 ≤ C_ord_tot t := by
  unfold C_ord_tot
  have h1 := C_trim_nonneg t
  have h2 := Collision.C_hit_nonneg (c := Real.log 6 + 2 * b₀_val t) (V := K_val t)
    (add_nonneg (Real.log_nonneg (by norm_num)) (by linarith [b₀_val_nonneg ht]))
  have h3 : 0 ≤ C_strip_omit t := by
    unfold C_strip_omit; have := Strip.width_pos t; linarith
  have h4 := C_ordinary_nonneg ht
  linarith

/-- A `q > 1` prospective marker CANNOT land on a retained strip reservation (`§6` line 156):
by Eq. (4)–(5), a `q > 1` marker in `I_B` stays at distance `> P` from `((B-1)/B) N`,
whereas a strip reservation `z_0 = ((A-1)/A) y` (`N - y < P`) is within `P` of `((A-1)/A) N`! -/
lemma strip_reserved_marker_q_eq_one {t N x y z : ℕ} {S : Finset ℕ}
    (ht : 2 ≤ t) (hN : N₀_val t ≤ N) (hS : IsEvenIndep t N S)
    (hpm : isProspMarker t N S x z)
    (hres : isReservedBy t N S z y) (hstrip : isUpperStrip t N y) :
    qOrd t N S x = 1 := by
  classical
  by_contra hq_ne1
  have hany : hasAnyLossGeT t N S x := by
    by_contra hno; apply hq_ne1; unfold qOrd; rw [if_pos (Or.inl hno)]
  have hnot_res : ¬ isResetOrd t N S x := by
    intro hr; apply hq_ne1; unfold qOrd; rw [if_pos (Or.inr hr)]
  have hspec := lossTriple_spec hany
  have hsp_pos : 0 < sPrelim t N S x := by
    have hs := hpm.2.2.2.1
    unfold sOrd kOrd at hs; unfold sPrelim; rwa [if_neg hnot_res] at hs
  have hnot_eq4 : ¬ (N ≤ lossA t N S x ^ 3 ∨
      ¬ (((lossA t N S x : ℝ) - 1) / ((lossA t N S x : ℝ) + 1) * (N : ℝ) +
          (3 * P_val t N + 3 * (N : ℝ) / (twoPart x : ℝ)) < (x : ℝ) ∧
        (x : ℝ) + (3 * P_val t N + 3 * (N : ℝ) / (twoPart x : ℝ)) <
          ((lossA t N S x : ℝ) - 1) / (lossA t N S x : ℝ) * (N : ℝ)) ∨
      η_val t * (N : ℝ) / ((lossA t N S x : ℝ) * Real.sqrt (lossQ t N S x : ℝ)) ≤ (twoPart x : ℝ)) :=
    fun hdisj ↦ hnot_res ⟨hpm.2.1, hpm.2.2.1, hsp_pos, hany, hdisj⟩
  push Not at hnot_eq4
  obtain ⟨_, ⟨hdist_lo, hdist_hi⟩, hC_lt⟩ := hnot_eq4
  rcases hspec.2.2.2.2.1 with ⟨b, hb1, hBeq⟩
  have hB_ge2 : 2 ≤ lossA t N S x := by
    rw [hBeq]; exact (show 2 = 2 ^ 1 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) hb1
  have hx_mem := mem_Icc.mp (hS.1.1 hpm.1)
  have hC_ge2 := twoPart_ge_two_of_even hx_mem.1 (hS.2 x hpm.1)
  have hCu := twoPart_mul_oddPart x
  have hM_or : ∃ M, (M = twoPart x - 1 ∨ M = twoPart x + 1) ∧ M * oddPart x = z := by
    rcases hpm.2.2.2.2 with hzm | hzp
    · exact ⟨twoPart x - 1, Or.inl rfl, by rw [Nat.sub_mul, one_mul, hCu]; omega⟩
    · exact ⟨twoPart x + 1, Or.inr rfl, by rw [add_mul, one_mul, hCu]; omega⟩
  rcases hM_or with ⟨M, hM, hMu⟩
  have heq5 := eq5_marker_properties (t := t) (N := N) (A := lossA t N S x)
    (C := twoPart x) (u := oddPart x) (M := M) (q := lossQ t N S x)
    hB_ge2 hC_ge2 hspec.1.one_le (by rw [hCu]; exact hx_mem.2) hM
    (by rwa [hCu]) (by rwa [hCu]) hC_lt
  have hPpos := P_val_pos hN
  have hz_inB := heq5.1 0 (by simp; exact hPpos.le)
  have hz_plusP := heq5.1 (P_val t N) (by rw [abs_of_pos hPpos])
  rw [hMu, add_zero] at hz_inB
  rw [hMu] at hz_plusP
  -- Compare with `z = resSlot y ∈ I_{twoPart y}` → `twoPart y = lossA t N S x`!
  have hy_mem := mem_Icc.mp (hS.1.1 hres.1)
  have hrp := resSlot_props ht hN hy_mem.1 hy_mem.2 (hS.2 y hres.1) hres.2.1.1
  rw [hres.2.2] at hrp
  have hA_ge2 := twoPart_ge_two_of_even hy_mem.1 (hS.2 y hres.1)
  have hfy1 : 1 ≤ y.factorization 2 := by
    by_contra h0; have h0' : y.factorization 2 = 0 := by omega
    unfold twoPart at hA_ge2; rw [h0', pow_zero] at hA_ge2; omega
  have hNpos : 0 < N := lt_of_lt_of_le (by omega : 0 < 1000000) ((N₀_ge_million t).trans hN)
  have hba_eq : y.factorization 2 = b := by
    by_contra hne
    have h1 : (z : ℝ) ∈ intervalI N (2 ^ y.factorization 2) := hrp.1
    have h2 : (z : ℝ) ∈ intervalI N (2 ^ b) := by rw [← hBeq]; exact hz_inB
    exact Set.disjoint_left.mp (intervalI_disjoint hNpos hfy1 hb1 hne) h1 h2
  have hty_eq : twoPart y = lossA t N S x := by unfold twoPart; rw [hba_eq, hBeq]
  -- Now `((A-1)/A) * N - z = ((A-1)/A) * (N - y) < P_val t N`, contradicting `z + P_val t N ≤ ((A-1)/A) * N`!
  have hzy_eq : (z : ℝ) = ((twoPart y : ℝ) - 1) / (twoPart y : ℝ) * (y : ℝ) := by
    have h1 : twoPart y * z = (twoPart y - 1) * y := by
      have hz_eq : z = (twoPart y - 1) * oddPart y := hres.2.2.symm
      have hCu_y := twoPart_mul_oddPart y
      calc twoPart y * z = twoPart y * ((twoPart y - 1) * oddPart y) := by rw [hz_eq]
        _ = (twoPart y - 1) * (twoPart y * oddPart y) := by ring
        _ = (twoPart y - 1) * y := by rw [hCu_y]
    have h1R : (twoPart y : ℝ) * (z : ℝ) = ((twoPart y : ℝ) - 1) * (y : ℝ) := by
      have : ((twoPart y * z : ℕ) : ℝ) = (((twoPart y - 1) * y : ℕ) : ℝ) := by exact_mod_cast h1
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ twoPart y), Nat.cast_one] at this
      exact this
    have hApos : (0 : ℝ) < (twoPart y : ℝ) := by exact_mod_cast (by omega : 0 < twoPart y)
    field_simp; linarith
  have hgap : ((twoPart y : ℝ) - 1) / (twoPart y : ℝ) * (N : ℝ) - (z : ℝ) < P_val t N := by
    rw [hzy_eq]
    have hrew : ((twoPart y : ℝ) - 1) / (twoPart y : ℝ) * (N : ℝ) -
        ((twoPart y : ℝ) - 1) / (twoPart y : ℝ) * (y : ℝ) =
        (((twoPart y : ℝ) - 1) / (twoPart y : ℝ)) * ((N : ℝ) - (y : ℝ)) := by ring
    rw [hrew]
    have hfrac_le : ((twoPart y : ℝ) - 1) / (twoPart y : ℝ) ≤ 1 := by
      rw [div_le_one (by exact_mod_cast (by omega : 0 < twoPart y))]; linarith
    have hNy_nn : (0 : ℝ) ≤ (N : ℝ) - (y : ℝ) := by
      have hyN_R : (y : ℝ) ≤ (N : ℝ) := by exact_mod_cast hy_mem.2
      linarith
    have hNy_lt : (N : ℝ) - (y : ℝ) < P_val t N := by
      rw [← Nat.cast_sub hy_mem.2]; exact hstrip.2.2
    have hmul := mul_le_mul_of_nonneg_right hfrac_le hNy_nn
    linarith
  rw [hty_eq] at hgap
  linarith [hz_plusP.2]

/-- **Master Ordinary Shortfall Theorem (`§§3–5`)**:
Total shortfall across ALL ordinary senders `y ∈ S` with `U₀_val t ≤ oddPart y` is
at most `C_ord_tot t * Real.log N`! -/
theorem ordinary_total_shortfall_le {t N : ℕ} {S : Finset ℕ}
    (ht : 2 ≤ t) (hN : N₀_val t ≤ N) (hS : IsEvenIndep t N S) :
    open scoped Classical in
    ∑ y ∈ S.filter (fun y ↦ isOrdinary t N y ∧ U₀_val t ≤ oddPart y),
      max 0 (1 - ∑ z ∈ oddIcc N, totalWeight t N S y z) ≤
      C_ord_tot t * Real.log (N : ℝ) := by
  classical
  set S_ord := S.filter (fun y ↦ isOrdinary t N y ∧ U₀_val t ≤ oddPart y)
  have hN2 : 2 ≤ N := by have := (N₀_ge_million t).trans hN; omega
  -- Apply `ordinary_single_shortfall_le` pointwise!
  have hpt : ∑ y ∈ S_ord, max 0 (1 - ∑ z ∈ oddIcc N, totalWeight t N S y z) ≤
      (∑ y ∈ S_ord, ordTrimCred t N S y) +
      (∑ y ∈ S_ord, ordMarkCred t N S y) +
      (∑ y ∈ S_ord, ordRateCred t N S y) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y hy ↦ ?_
    have h1 := mem_filter.mp hy
    exact ordinary_single_shortfall_le ht hN hS h1.1 h1.2.1 h1.2.2
  -- Bound 1: `∑ y ∈ S_ord, ordTrimCred y ≤ C_trim t * log N` (`CodexTrimmingSum.trimming_sum_le`)!
  have hB1 : ∑ y ∈ S_ord, ordTrimCred t N S y ≤ C_trim t * Real.log (N : ℝ) := by
    set X_res := S_ord.filter (fun y ↦ isResetOrd t N S y)
    have heq : ∑ y ∈ S_ord, ordTrimCred t N S y =
        ∑ y ∈ X_res, Real.log (lossQ t N S y : ℝ) / Real.log (N : ℝ) := by
      unfold ordTrimCred
      rw [← Finset.sum_filter]
    rw [heq]
    exact trimming_sum_le ht hN hS X_res ((filter_subset _ _).trans (filter_subset _ _))
      (fun y hy ↦ (mem_filter.mp hy).2)
  -- Bound 2: `∑ y ∈ S_ord, ordMarkCred y ≤ (C_hit + C_strip_omit) * log N`!
  have hB2 : ∑ y ∈ S_ord, ordMarkCred t N S y ≤
      (Collision.C_hit (Real.log 6 + 2 * b₀_val t) (K_val t) + C_strip_omit t) * Real.log (N : ℝ) := by
    -- Build finite set of removed prospective marker pairs `(x, z)`!
    set AllRem := S_ord.biUnion fun y ↦
      ({y - oddPart y, y + oddPart y} : Finset ℕ).filter (fun z ↦
        isProspMarker t N S y z ∧ ¬ (hasRetainedMarker t N S z ∧ markerWinner t N S z = y))
      |>.image (fun z ↦ (y, z))
    have hmark_eq : ∑ y ∈ S_ord, ordMarkCred t N S y = ∑ p ∈ AllRem, sOrd t N S p.1 := by
      unfold AllRem
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun y hy ↦ ?_
        rw [Finset.sum_image (fun z₁ _ z₂ _ h ↦ (Prod.mk.inj h).2)]
        have hyS := (mem_filter.mp hy).1
        have hu_pos := oddPart_pos_of_pos (mem_Icc.mp (hS.1.1 hyS)).1
        have hne : y - oddPart y ≠ y + oddPart y := by omega
        unfold ordMarkCred
        rw [Finset.sum_filter, Finset.sum_pair hne]
      · intro y₁ _ y₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p h1 h2
        rcases mem_image.mp h1 with ⟨z₁, _, rfl⟩
        rcases mem_image.mp h2 with ⟨z₂, _, heq⟩
        exact hne (Prod.mk.inj heq).1.symm
    rw [hmark_eq]
    -- Split `AllRem` into `Rem_strip` (`isStripReserved z`) and `Rem_coll` (`¬ isStripReserved z`)!
    set Rem_strip := AllRem.filter (fun p ↦ isStripReserved t N S p.2)
    set Rem_coll := AllRem.filter (fun p ↦ ¬ isStripReserved t N S p.2)
    rw [(Finset.sum_filter_add_sum_filter_not AllRem (fun p ↦ isStripReserved t N S p.2)
      (fun p ↦ sOrd t N S p.1)).symm]
    -- Part 2a (`Rem_coll`): every `(x, z) ∈ Rem_coll` has `hasRetainedMarker z` and `markerWinner z ≠ x`!
    have hcoll_le : ∑ p ∈ Rem_coll, sOrd t N S p.1 ≤
        Collision.C_hit (Real.log 6 + 2 * b₀_val t) (K_val t) * Real.log (N : ℝ) := by
      refine Collision.removed_marker_sum Rem_coll (sOrd t N S) (qOrd t N S) (b₀_val t)
        hN2 (b₀_val_nonneg ht) (six_exp_le_K_val t) ?_ ?_ ?_ ?_
      · intro p hp
        have hpm : isProspMarker t N S p.1 p.2 := by
          have hpA := (mem_filter.mp hp).1
          simp only [AllRem, mem_biUnion, mem_image, mem_filter] at hpA
          rcases hpA with ⟨y, _, z, ⟨_, hpm, _⟩, rfl⟩; exact hpm
        exact (prospMarker_bridge_inputs ht hN hS hpm).1
      · intro p hp
        have h1 := mem_filter.mp hp
        have hpA := h1.1; have hns := h1.2
        simp only [AllRem, mem_biUnion, mem_image, mem_filter] at hpA
        rcases hpA with ⟨y, hyO, z, ⟨_, hpm, hnotwin⟩, rfl⟩
        have hne_own : (prospOwners t N S z).Nonempty :=
          ⟨y, mem_filter.mpr ⟨hpm.1, hpm⟩⟩
        have hret_mk : hasRetainedMarker t N S z := ⟨hns, hne_own⟩
        have hw_spec := markerWinner_spec hne_own
        refine ⟨markerWinner t N S z, (prospMarker_bridge_inputs ht hN hS hw_spec.1).1, ?_, ?_⟩
        · intro heq; exact hnotwin ⟨hret_mk, heq.symm⟩
        · exact hw_spec.2 y (mem_filter.mpr ⟨hpm.1, hpm⟩)
      · intro p hp
        have hpA := (mem_filter.mp hp).1
        simp only [AllRem, mem_biUnion, mem_image, mem_filter] at hpA
        rcases hpA with ⟨y, _, z, ⟨_, hpm, _⟩, rfl⟩
        exact (prospMarker_bridge_inputs ht hN hS hpm).2.1
      · intro p hp
        have hpA := (mem_filter.mp hp).1
        simp only [AllRem, mem_biUnion, mem_image, mem_filter] at hpA
        rcases hpA with ⟨y, _, z, ⟨_, hpm, _⟩, rfl⟩
        exact (prospMarker_bridge_inputs ht hN hS hpm).2.2
    -- Part 2b (`Rem_strip`): every `(x, z) ∈ Rem_strip` meets a unique strip reservation `y_strip`!
    have hstrip_le : ∑ p ∈ Rem_strip, sOrd t N S p.1 ≤ C_strip_omit t * Real.log (N : ℝ) := by
      have hex_y : ∀ p ∈ Rem_strip, ∃ y, isReservedBy t N S p.2 y ∧ isUpperStrip t N y :=
        fun p hp ↦ (mem_filter.mp hp).2
      choose! y_of hy_of using hex_y
      refine strip_marker_omit_sum hN Rem_strip (fun p ↦ p.1) y_of (fun p ↦ sOrd t N S p.1) ?_ ?_
      · intro p₁ hp₁ p₂ hp₂ hx hy_eq
        apply Prod.ext hx
        have h1 := (hy_of p₁ hp₁).1.2.2
        have h2 := (hy_of p₂ hp₂).1.2.2
        rw [← h1, ← h2, hy_eq]
      · intro p hp
        have hpA := (mem_filter.mp hp).1
        simp only [AllRem, mem_biUnion, mem_image, mem_filter] at hpA
        rcases hpA with ⟨x, _, z, ⟨_, hpm, _⟩, rfl⟩
        obtain ⟨hres, hst⟩ := hy_of (x, z) hp
        have hx_mem := mem_Icc.mp (hS.1.1 hpm.1)
        have hy_mem := mem_Icc.mp (hS.1.1 hres.1)
        have hq1 := strip_reserved_marker_q_eq_one ht hN hS hpm hres hst
        have hap := active_marker_props ht hN hS hpm.1 hpm.2.1 hpm.2.2.1 hpm.2.2.2.1
        have hu_le : oddPart x ≤ K_val t * twoPart x := by
          have := hap.2.2.2.1; rwa [hq1, mul_one] at this
        have hs_le1 : sOrd t N S x ≤ 1 := by
          have hL_pos : 0 < LVal x := by
            unfold LVal; exact Real.log_pos (by exact_mod_cast (by omega : 1 < 6 * x))
          have hsup := (prospMarker_bridge_inputs ht hN hS hpm).2.2
          have hu_ge_exp : Real.exp (a_val t) < (oddPart x : ℝ) := by
            have h1 : Nat.ceil (Real.exp (a_val t)) + 2 ≤ U₀_val t :=
              (le_max_left _ _).trans (le_max_right _ _)
            have h2 := Nat.le_ceil (Real.exp (a_val t))
            have h3 : (Nat.ceil (Real.exp (a_val t)) : ℝ) + 2 ≤ (oddPart x : ℝ) := by
              exact_mod_cast (by have := hpm.2.2.1; omega : Nat.ceil (Real.exp (a_val t)) + 2 ≤ oddPart x)
            linarith
          have ha_gt_b0 : b₀_val t < a_val t := by
            unfold a_val
            have hK1 : 0 ≤ Real.log (K_val t : ℝ) := Real.log_nonneg (by exact_mod_cast K_val_ge_seven t)
            have h12 : 0 ≤ Real.log 12 := Real.log_nonneg (by norm_num)
            linarith [b₀_val_nonneg ht, b_val_nonneg ht]
          have hlog_u_gt : b₀_val t < Real.log (oddPart x : ℝ) := by
            calc b₀_val t < a_val t := ha_gt_b0
              _ = Real.log (Real.exp (a_val t)) := (Real.log_exp _).symm
              _ < Real.log (oddPart x : ℝ) := Real.log_lt_log (Real.exp_pos _) hu_ge_exp
          have hq0 : Real.log (qOrd t N S x : ℝ) = 0 := by rw [hq1, Nat.cast_one, Real.log_one]
          have hdiv_nn : 0 ≤ (Real.log (oddPart x : ℝ) - Real.log (qOrd t N S x : ℝ) / 2 - b₀_val t) / LVal x :=
            div_nonneg (by linarith) hL_pos.le
          have h12 := hsup.2
          unfold LVal at hdiv_nn
          linarith
        refine ⟨hx_mem.2, hu_le, hy_mem.1, hy_mem.2,
          twoPart_ge_two_of_even hy_mem.1 (hS.2 _ hres.1), hst.2.2, ?_, hs_le1⟩
        rw [hres.2.2]; exact hpm.2.2.2.2
    linarith
  -- Bound 3: `∑ y ∈ S_ord, ordRateCred y ≤ C_ordinary t * log N` (`CodexOrdinaryBridge.ordinary_shortfall_sum_le`)!
  have hB3 : ∑ y ∈ S_ord, ordRateCred t N S y ≤ C_ordinary t * Real.log (N : ℝ) := by
    set Triples := S_ord.biUnion fun y ↦
      ((oddPart y).divisors.filter (fun d ↦ t ≤ d ∧ IsPrimePow d)).biUnion fun d ↦
        (if ¬ isLostSign t N S y d false then {(y, y - d, d)} else ∅) ∪
        (if ¬ isLostSign t N S y d true then {(y, y + d, d)} else ∅)
    have hrate_eq : ∑ y ∈ S_ord, ordRateCred t N S y =
        ∑ p ∈ Triples, max 0 (Λ p.2.2 / QOrd t N S p.1 - stepRate t N S p.2.1 p.2.2) := by
      unfold Triples ordRateCred
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun y hy ↦ ?_
        rw [Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun d hd ↦ ?_
          have hdt : t ≤ d := (mem_filter.mp hd).2.1
          have hdisj : Disjoint
              (if ¬ isLostSign t N S y d false then ({(y, y - d, d)} : Finset (ℕ × ℕ × ℕ)) else ∅)
              (if ¬ isLostSign t N S y d true then ({(y, y + d, d)} : Finset (ℕ × ℕ × ℕ)) else ∅) := by
            split_ifs <;> simp only [disjoint_empty_left, disjoint_empty_right, disjoint_singleton]
            intro heq; have := (Prod.mk.inj (Prod.mk.inj heq).2).1; omega
          rw [Finset.sum_union hdisj]
          congr 1 <;> (split_ifs <;> simp)
        · intro d₁ _ d₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro p h1 h2
          have h1d : p.2.2 = d₁ := by
            rcases mem_union.mp h1 with ha | hb
            · split_ifs at ha <;> simp at ha; rw [ha]
            · split_ifs at hb <;> simp at hb; rw [hb]
          have h2d : p.2.2 = d₂ := by
            rcases mem_union.mp h2 with ha | hb
            · split_ifs at ha <;> simp at ha; rw [ha]
            · split_ifs at hb <;> simp at hb; rw [hb]
          exact hne (h1d.symm.trans h2d)
      · intro y₁ _ y₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p h1 h2
        have h1y : p.1 = y₁ := by
          simp only [mem_biUnion, mem_union] at h1
          rcases h1 with ⟨d₁, _, ha | hb⟩
          · split_ifs at ha <;> simp at ha; rw [ha]
          · split_ifs at hb <;> simp at hb; rw [hb]
        have h2y : p.1 = y₂ := by
          simp only [mem_biUnion, mem_union] at h2
          rcases h2 with ⟨d₂, _, hc | hd⟩
          · split_ifs at hc <;> simp at hc; rw [hc]
          · split_ifs at hd <;> simp at hd; rw [hd]
        exact hne (h1y.symm.trans h2y)
    rw [hrate_eq]
    refine ordinary_shortfall_sum_le ht hN hS Triples (fun p ↦ p.1) (fun p ↦ p.2.1) (fun p ↦ p.2.2) ?_ ?_
    · intro p₁ _ p₂ _ h1 h2 h3
      exact Prod.ext h1 (Prod.ext h2 h3)
    · intro p hp
      simp only [Triples, mem_biUnion, mem_union] at hp
      rcases hp with ⟨y, hyO, d, hd, hcase⟩
      have hyS := (mem_filter.mp hyO).1
      have hord := (mem_filter.mp hyO).2.1
      have hy_mem := mem_Icc.mp (hS.1.1 hyS)
      have hy_ev := hS.2 y hyS
      have hdu : d ∣ oddPart y := (Nat.mem_divisors.mp (mem_filter.mp hd).1).1
      have hdt : t ≤ d := (mem_filter.mp hd).2.1
      have hpp : IsPrimePow d := (mem_filter.mp hd).2.2
      have hd_odd : Odd d := odd_of_dvd_odd (odd_oddPart (by omega : y ≠ 0)) hdu
      have hrng := ordinary_steps_in_range hN hy_mem.1 hy_mem.2 hy_ev hord hd_odd hpp
        (hdu.trans (oddPart_dvd_self y))
      rcases hcase with hm | hp'
      · by_cases hnotm : ¬ isLostSign t N S y d false
        · rw [if_pos hnotm, mem_singleton] at hm; subst hm
          dsimp only
          have hzm_odd : Odd (y - d) := by
            rcases hy_ev with ⟨m, hm'⟩; rcases hd_odd with ⟨k, hk⟩; exact ⟨m - k - 1, by omega⟩
          have hdlty : d < y := hrng.2.2
          refine ⟨hyS, mem_oddIcc_of (by omega) (by omega) hzm_odd, Or.inl (by omega), hdu, ?_⟩
          intro hproh; exact hnotm ⟨hrng.2.2, hproh⟩
        · rw [if_neg hnotm] at hm; exact False.elim (notMem_empty p hm)
      · by_cases hnotp : ¬ isLostSign t N S y d true
        · rw [if_pos hnotp, mem_singleton] at hp'; subst hp'
          dsimp only
          have hzp_odd : Odd (y + d) := by
            rcases hy_ev with ⟨m, hm'⟩; rcases hd_odd with ⟨k, hk⟩; exact ⟨m + k, by omega⟩
          have hleN : d ≤ N - y := hrng.2.1
          exact ⟨hyS, mem_oddIcc_of (by omega) (by omega) hzp_odd, Or.inr rfl, hdu, hnotp⟩
        · rw [if_neg hnotp] at hp'; exact False.elim (notMem_empty p hp')
  unfold C_ord_tot
  linarith

end Erdos635
