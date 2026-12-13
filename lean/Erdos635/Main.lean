import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Lattice.Fold
import Erdos635.Basic
import Erdos635.SlotCapacity
import Erdos635.OrdinaryBudget
import Erdos635.StripAndLPShortfall
import Erdos635.CodexE1Shortfall

/-!
# Erdős Problem #635 — Complete Resolution `M_t(N) = ⌈N/2⌉ + Θ_t(log N)`

Author: Eugene Volokitin (Saint Petersburg State University of Aerospace Instrumentation, SUAI)
Joint Lean 4 Formalization with Codex GPT-6.

Problem statement (`erdosproblems.com/635`, [Gu83], [Ru99]):
Let `t ≥ 1` and `A ⊆ {1, ..., N}` be such that whenever `a, b ∈ A` with `b - a ≥ t`
we have `(b - a) ∤ b`. How large can `|A|` be?

Main results (ZERO `sorry`, ZERO custom axioms — standard Lean axioms only):
1. `erdos_635_t_eq_one`: For `t = 1` and all `N ≥ 1`, `max |A| = ⌈N/2⌉ = (N + 1) / 2`.
2. `erdos_635_upper`: For every fixed `t ≥ 2`, there exists `C = C(t) > 0` such that
   every valid `A ⊆ {1, ..., N}` (`N ≥ 2`) satisfies
     `|A| ≤ (N + 1) / 2 + C * log N`.
3. `erdos_635_theta`: Matching two-sided asymptotic order `M_t(N) = ⌈N/2⌉ + Θ_t(log N)`
   for every fixed `t ≥ 2` and all `N ≥ 2`, combining `erdos_635_upper` with Erdős's
   lower-bound construction (`erdosLowerSet`, `c₁ = 1 / (4 * log 2)`).
-/

namespace Erdos635

open Finset

/-- Explicit upper-bound constant `C(t)` for `M_t(N) ≤ ⌈N/2⌉ + C(t) * log N`. -/
noncomputable def C_main (t : ℕ) : ℝ :=
  max (C_disc t + C_ord_tot t + C_strip_tot t + C_lp_tot t + C_e1_tot t)
      (max 1 ((N₀_val t : ℝ) / Real.log 2))

lemma C_main_pos (t : ℕ) : 0 < C_main t := by
  unfold C_main
  exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) ((le_max_left _ _).trans (le_max_right _ _))

/-- Helper: sum of a nonnegative function over a subset of a 6-fold union is bounded by the sum
of the 6 partial sums. -/
private lemma sum_le_six_parts {α : Type*} [DecidableEq α] {S A₁ A₂ A₃ A₄ A₅ A₆ : Finset α}
    {f : α → ℝ} (hnn : ∀ x, 0 ≤ f x)
    (hcov : ∀ x ∈ S, x ∈ A₁ ∨ x ∈ A₂ ∨ x ∈ A₃ ∨ x ∈ A₄ ∨ x ∈ A₅ ∨ x ∈ A₆) :
    ∑ x ∈ S, f x ≤
      (∑ x ∈ A₁, f x) + (∑ x ∈ A₂, f x) + (∑ x ∈ A₃, f x) +
      (∑ x ∈ A₄, f x) + (∑ x ∈ A₅, f x) + (∑ x ∈ A₆, f x) := by
  have hsub : S ⊆ A₁ ∪ (A₂ ∪ (A₃ ∪ (A₄ ∪ (A₅ ∪ A₆)))) := by
    intro x hx
    rcases hcov x hx with h | h | h | h | h | h <;> simp [h]
  have sum_u : ∀ U V : Finset α, ∑ x ∈ U ∪ V, f x ≤ ∑ x ∈ U, f x + ∑ x ∈ V, f x := fun U V ↦ by
    have h1 := Finset.sum_union_inter (s₁ := U) (s₂ := V) (f := f)
    have h2 : 0 ≤ ∑ x ∈ U ∩ V, f x := Finset.sum_nonneg fun x _ ↦ hnn x
    linarith
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ ↦ hnn x)
  have hu1 := sum_u A₁ (A₂ ∪ (A₃ ∪ (A₄ ∪ (A₅ ∪ A₆))))
  have hu2 := sum_u A₂ (A₃ ∪ (A₄ ∪ (A₅ ∪ A₆)))
  have hu3 := sum_u A₃ (A₄ ∪ (A₅ ∪ A₆))
  have hu4 := sum_u A₄ (A₅ ∪ A₆)
  have hu5 := sum_u A₅ A₆
  linarith

/-- Total shortfall of `totalWeight t N S` over ANY even independent set `S` (`N ≥ N₀_val t`). -/
theorem totalWeight_shortfall_le {t N : ℕ} {S : Finset ℕ}
    (ht : 2 ≤ t) (hN : N₀_val t ≤ N) (hS : IsEvenIndep t N S) :
    ∑ x ∈ S, max 0 (1 - ∑ z ∈ oddIcc N, totalWeight t N S x z) ≤
      (C_disc t + C_ord_tot t + C_strip_tot t + C_lp_tot t + C_e1_tot t) * Real.log (N : ℝ) := by
  classical
  set f : ℕ → ℝ := fun x ↦ max 0 (1 - ∑ z ∈ oddIcc N, totalWeight t N S x z)
  set A₁ := S.filter (fun x ↦ isDiscardedSender t N x)
  set A₂ := S.filter (fun x ↦ isPairedLP t N x)
  set A₃ := S.filter (fun x ↦ isOrdinary t N x ∧ U₀_val t ≤ oddPart x)
  set A₄ := S.filter (fun x ↦ isLowDyadicUpper t N x ∧ isUpperStrip t N x ∧
      (isOmittedUpper x ∨ hasRetainedRes t N x))
  set A₅ := S.filter (fun x ↦ isLowDyadicUpper t N x ∧ isUpperLP t N x ∧
      (isOmittedUpper x ∨ hasRetainedRes t N x))
  set A₆ := S.filter (fun x ↦ isLowDyadicUpper t N x ∧ isUpperE1 t N x ∧
      (isOmittedUpper x ∨ hasRetainedRes t N x))
  have hcov : ∀ x ∈ S, x ∈ A₁ ∨ x ∈ A₂ ∨ x ∈ A₃ ∨ x ∈ A₄ ∨ x ∈ A₅ ∨ x ∈ A₆ := by
    intro x hx
    by_cases hexc : isDiscardedExc t N x
    · exact Or.inl (mem_filter.mpr ⟨hx, Or.inl hexc⟩)
    by_cases hpair : isPairedLP t N x
    · exact Or.inr (Or.inl (mem_filter.mpr ⟨hx, hpair⟩))
    by_cases hup : isUpper t N x
    · by_cases hlow : isLowDyadicUpper t N x
      · by_cases hom : isOmittedUpper x
        · rcases hup with hlp | hst | he1
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mem_filter.mpr ⟨hx, hlow, hlp, Or.inl hom⟩)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inl (mem_filter.mpr ⟨hx, hlow, hst, Or.inl hom⟩))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (mem_filter.mpr ⟨hx, hlow, he1, Or.inl hom⟩)))))
        · by_cases hwell : isWellInsideIA t N (twoPart x) (resSlot x)
          · have hret : hasRetainedRes t N x := ⟨hlow, hom, hwell⟩
            rcases hup with hlp | hst | he1
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mem_filter.mpr ⟨hx, hlow, hlp, Or.inr hret⟩)))))
            · exact Or.inr (Or.inr (Or.inr (Or.inl (mem_filter.mpr ⟨hx, hlow, hst, Or.inr hret⟩))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (mem_filter.mpr ⟨hx, hlow, he1, Or.inr hret⟩)))))
          · exact Or.inl (mem_filter.mpr ⟨hx, Or.inr (Or.inr (Or.inl ⟨hlow, hom, hwell⟩))⟩)
      · exact Or.inl (mem_filter.mpr ⟨hx, Or.inr (Or.inl ⟨hup, hlow⟩)⟩)
    · have hord : isOrdinary t N x := ⟨hexc, hpair, hup⟩
      by_cases hu : oddPart x < U₀_val t
      · exact Or.inl (mem_filter.mpr ⟨hx, Or.inr (Or.inr (Or.inr ⟨hord, hu⟩))⟩)
      · exact Or.inr (Or.inr (Or.inl (mem_filter.mpr ⟨hx, hord, by omega⟩)))
  have hsix := sum_le_six_parts (f := f) (fun _ ↦ le_max_left 0 _) hcov
  have h1 : ∑ x ∈ A₁, f x ≤ C_disc t * Real.log (N : ℝ) :=
    discarded_shortfall_sum_le ht hN hS
  have h2 : ∑ x ∈ A₂, f x = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    obtain ⟨hxS, hpair⟩ := mem_filter.mp hx
    exact pairedLP_shortfall_zero ht hN hS hxS hpair
  have h3 : ∑ x ∈ A₃, f x ≤ C_ord_tot t * Real.log (N : ℝ) :=
    ordinary_total_shortfall_le ht hN hS
  have h4 : ∑ x ∈ A₄, f x ≤ C_strip_tot t * Real.log (N : ℝ) :=
    strip_shortfall_sum_le ht hN hS
  have h5 : ∑ x ∈ A₅, f x ≤ C_lp_tot t * Real.log (N : ℝ) :=
    upperLP_shortfall_sum_le ht hN hS
  have h6 : ∑ x ∈ A₆, f x ≤ C_e1_tot t * Real.log (N : ℝ) :=
    e1_shortfall_sum_le ht hN hS
  linarith

/-- **Exact resolution for `t = 1`**: for every `N ≥ 1`, the maximum size of a valid subset of
`{1, ..., N}` is exactly `⌈N/2⌉ = (N + 1) / 2`. -/
theorem erdos_635_t_eq_one (N : ℕ) :
    (∀ A : Finset ℕ, IsValidSet 1 N A → A.card ≤ (N + 1) / 2) ∧
    (∃ A : Finset ℕ, IsValidSet 1 N A ∧ A.card = (N + 1) / 2) :=
  ⟨fun _ hA ↦ card_le_of_isValidSet_one hA, ⟨oddIcc N, isValidSet_oddIcc 1 N, card_oddIcc N⟩⟩

/-- **Main Upper Bound Theorem (Erdős Problem #635)**: for every fixed `t ≥ 2`, there exists
`C = C(t) > 0` such that every valid `A ⊆ {1, ..., N}` (`N ≥ 2`) satisfies
  `|A| ≤ ⌈N/2⌉ + C * log N`. -/
theorem erdos_635_upper (t : ℕ) (ht : 2 ≤ t) : UpperBoundStatement t := by
  refine ⟨C_main t, fun N hN2 A hA ↦ ?_⟩
  have hZpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  by_cases hbig : N₀_val t ≤ N
  · set S := A.filter Even
    have hS : IsEvenIndep t N S :=
      ⟨isValidSet_subset (filter_subset _ _) hA, fun x hx ↦ (mem_filter.mp hx).2⟩
    have hle := card_le_of_weight_assignment hA (totalWeight t N S)
      ((C_disc t + C_ord_tot t + C_strip_tot t + C_lp_tot t + C_e1_tot t) * Real.log (N : ℝ))
      (fun x hx z hz hne ↦ totalWeight_supp ht hbig hS hx hz hne)
      (fun z hz ↦ totalWeight_cap ht hbig hS hz)
      (totalWeight_shortfall_le ht hbig hS)
    have hC : C_disc t + C_ord_tot t + C_strip_tot t + C_lp_tot t + C_e1_tot t ≤ C_main t :=
      le_max_left _ _
    have hmul := mul_le_mul_of_nonneg_right hC hZpos.le
    linarith
  · -- Small `N` (`2 ≤ N < N₀_val t`): `|A| ≤ N < N₀_val t ≤ (N₀_val t / log 2) * log N ≤ C_main t * log N`!
    push Not at hbig
    have hcard_le_N : A.card ≤ N := by
      calc A.card ≤ (Icc 1 N).card := card_le_card hA.1
        _ = N := by simp
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2_le : Real.log 2 ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hN2)
    have hC_ge : (N₀_val t : ℝ) / Real.log 2 ≤ C_main t :=
      (le_max_right _ _).trans (le_max_right _ _)
    have hN_le_Clog : (N : ℝ) ≤ C_main t * Real.log (N : ℝ) := by
      calc (N : ℝ) ≤ (N₀_val t : ℝ) := by exact_mod_cast hbig.le
        _ = ((N₀_val t : ℝ) / Real.log 2) * Real.log 2 := (div_mul_cancel₀ _ hlog2_pos.ne').symm
        _ ≤ C_main t * Real.log 2 := mul_le_mul_of_nonneg_right hC_ge hlog2_pos.le
        _ ≤ C_main t * Real.log (N : ℝ) := mul_le_mul_of_nonneg_left hlog2_le (C_main_pos t).le
    have hcardR : (A.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hcard_le_N
    have hhalf_nn : (0 : ℝ) ≤ (((N + 1) / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith

/-- **Complete Two-Sided Order Theorem (Erdős Problem #635)**: for every fixed `t ≥ 2`,
the maximum size `M_t(N)` of a valid subset of `{1, ..., N}` satisfies
  `M_t(N) = ⌈N/2⌉ + Θ_t(log N)`
uniformly for all `N ≥ 2` (with explicit lower constant `c₁ = 1 / (4 * log 2)` and upper
constant `c₂ = C_main t`). -/
theorem erdos_635_theta (t : ℕ) (ht : 2 ≤ t) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ N : ℕ, 2 ≤ N →
        (∃ A : Finset ℕ, IsValidSet t N A ∧
          (((N + 1) / 2 : ℕ) : ℝ) + c₁ * Real.log (N : ℝ) ≤ (A.card : ℝ)) ∧
        (∀ A : Finset ℕ, IsValidSet t N A →
          (A.card : ℝ) ≤ (((N + 1) / 2 : ℕ) : ℝ) + c₂ * Real.log (N : ℝ)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨C, hC_up⟩ := erdos_635_upper t ht
  refine ⟨1 / (4 * Real.log 2), max C 1, by positivity, lt_of_lt_of_le (by norm_num) (le_max_right _ _),
    fun N hN2 ↦ ⟨?_, ?_⟩⟩
  · refine ⟨erdosLowerSet N, isValidSet_erdosLowerSet ht (by omega), ?_⟩
    rw [card_erdosLowerSet N, Nat.cast_add]
    have hlogN_lt : Real.log (N : ℝ) < ((Nat.log 2 N + 1 : ℕ) : ℝ) * Real.log 2 := by
      have hpow : (N : ℝ) < ((2 ^ (Nat.log 2 N + 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N
      have h1 := Real.log_lt_log (by exact_mod_cast (by omega : 0 < N)) hpow
      rwa [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at h1
    have hm1 : 1 ≤ Nat.log 2 N := by
      have := Nat.log_mono_right (b := 2) hN2
      have h21 : Nat.log 2 2 = 1 := by decide
      omega
    have h4div : Nat.log 2 N + 1 ≤ 4 * ((Nat.log 2 N + 1) / 2) := by omega
    have h4divR : ((Nat.log 2 N + 1 : ℕ) : ℝ) ≤ 4 * (((Nat.log 2 N + 1) / 2 : ℕ) : ℝ) := by
      exact_mod_cast h4div
    have hdiv_ge : (1 / (4 * Real.log 2)) * Real.log (N : ℝ) ≤ (((Nat.log 2 N + 1) / 2 : ℕ) : ℝ) := by
      rw [one_div, inv_mul_eq_div, div_le_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_right h4divR hlog2_pos.le
      linarith
    linarith
  · intro A hA
    have hZpos : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    have h1 := hC_up N hN2 A hA
    have h2 : C * Real.log (N : ℝ) ≤ max C 1 * Real.log (N : ℝ) :=
      mul_le_mul_of_nonneg_right (le_max_left C 1) hZpos
    linarith

#print axioms erdos_635_t_eq_one
#print axioms erdos_635_upper
#print axioms erdos_635_theta

/-! ## Compatibility with `google-deepmind/formal-conjectures` PR #7346 (`635.lean`) -/

/-- Exact admissibility predicate from `FormalConjectures/ErdosProblems/635.lean` (PR #7346). -/
def IsAdmissible (t : ℕ) (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, t ≤ b - a → ¬ (b - a) ∣ b

open scoped Classical in
/-- Exact extremal cardinality `maxCard t N` from `FormalConjectures/ErdosProblems/635.lean`. -/
noncomputable def maxCard (t N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).powerset.filter (IsAdmissible t)).sup Finset.card

/-- For every `t ≥ 1`, `IsValidSet t N A` is 100% logically equivalent to
`A ⊆ Icc 1 N ∧ IsAdmissible t A`. -/
lemma isValidSet_iff_isAdmissible {t N : ℕ} {A : Finset ℕ} (ht : 1 ≤ t) :
    IsValidSet t N A ↔ A ⊆ Icc 1 N ∧ IsAdmissible t A := by
  constructor
  · rintro ⟨hsub, hA⟩
    refine ⟨hsub, fun a ha b hb hdiff hd ↦ hA a ha b hb (by omega) hdiff hd⟩
  · rintro ⟨hsub, hA⟩
    exact ⟨hsub, fun a ha b hb _ hdiff hd ↦ hA a ha b hb hdiff hd⟩

/-- Exact `maxCard` characterization of our main theorem `M_t(N) = ⌈N/2⌉ + Θ_t(log N)` for all `t ≥ 2`. -/
theorem erdos_635_maxCard_theta (t : ℕ) (ht : 2 ≤ t) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ N : ℕ, 2 ≤ N →
        (((N + 1) / 2 : ℕ) : ℝ) + c₁ * Real.log (N : ℝ) ≤ (maxCard t N : ℝ) ∧
        (maxCard t N : ℝ) ≤ (((N + 1) / 2 : ℕ) : ℝ) + c₂ * Real.log (N : ℝ) := by
  classical
  obtain ⟨c₁, c₂, hc₁, hc₂, h⟩ := erdos_635_theta t ht
  refine ⟨c₁, c₂, hc₁, hc₂, fun N hN2 ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨A, hA, hcard⟩ := (h N hN2).1
    have hA' := (isValidSet_iff_isAdmissible (by omega)).mp hA
    have hle : A.card ≤ maxCard t N :=
      Finset.le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr hA'.1, hA'.2⟩)
    have hleR : (A.card : ℝ) ≤ (maxCard t N : ℝ) := by exact_mod_cast hle
    linarith
  · have hsup : ∀ A ∈ (Icc 1 N).powerset.filter (IsAdmissible t),
        (A.card : ℝ) ≤ (((N + 1) / 2 : ℕ) : ℝ) + c₂ * Real.log (N : ℝ) := by
      intro A hA
      obtain ⟨hsub, hadm⟩ := mem_filter.mp hA
      exact (h N hN2).2 A ((isValidSet_iff_isAdmissible (by omega)).mpr ⟨mem_powerset.mp hsub, hadm⟩)
    have hne : ((Icc 1 N).powerset.filter (IsAdmissible t)).Nonempty :=
      ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), fun _ ha ↦ False.elim (notMem_empty _ ha)⟩⟩
    obtain ⟨A₀, hA₀_mem, hA₀_eq⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
    rw [maxCard, hA₀_eq]
    exact hsup A₀ hA₀_mem

/-- Exact signature of `erdos_635.variants.t_eq_one` from PR #7346. -/
theorem erdos_635_variants_t_eq_one (N : ℕ) : maxCard 1 N = (N + 1) / 2 := by
  classical
  apply le_antisymm
  · apply Finset.sup_le
    intro A hA
    obtain ⟨hsub, hadm⟩ := mem_filter.mp hA
    exact (erdos_635_t_eq_one N).1 A ((isValidSet_iff_isAdmissible le_rfl).mpr ⟨mem_powerset.mp hsub, hadm⟩)
  · obtain ⟨A, hA, hcard⟩ := (erdos_635_t_eq_one N).2
    have hA' := (isValidSet_iff_isAdmissible le_rfl).mp hA
    exact hcard ▸ Finset.le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr hA'.1, hA'.2⟩)

/-- Exact signature of `erdos_635.variants.logarithmic_lower_bound` from PR #7346. -/
theorem erdos_635_variants_logarithmic_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ A : Finset ℕ,
      A ⊆ Finset.Icc 1 N ∧ IsAdmissible 2 A ∧
        (N : ℝ) / 2 + c * Real.log (N : ℝ) ≤ (A.card : ℝ) := by
  obtain ⟨c₁, _, hc₁, _, h⟩ := erdos_635_theta 2 le_rfl
  refine ⟨c₁, hc₁, 2, fun N hN2 ↦ ?_⟩
  obtain ⟨A, hA, hcard⟩ := (h N hN2).1
  have hA' := (isValidSet_iff_isAdmissible (by omega)).mp hA
  have hhalf : (N : ℝ) / 2 ≤ (((N + 1) / 2 : ℕ) : ℝ) := by
    have : N ≤ 2 * ((N + 1) / 2) := by omega
    have hR : (N : ℝ) ≤ 2 * (((N + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  exact ⟨A, hA'.1, hA'.2, by linarith⟩

/-- Exact signature of `erdos_635.parts.ii` from PR #7346, deduced immediately from our
`O_t(log N)` upper bound (stronger than `o_t(1) * N` by a factor of `N / log N`). -/
theorem erdos_635_parts_ii : ∀ t : ℕ, 1 ≤ t → ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → IsAdmissible t A →
        (A.card : ℝ) ≤ (1 / 2 + ε) * (N : ℝ) := by
  intro t ht ε hε
  by_cases ht1 : t = 1
  · subst ht1
    refine ⟨Nat.ceil (1 / ε) + 2, fun N hN A hsub hadm ↦ ?_⟩
    have hcard := (erdos_635_t_eq_one N).1 A ((isValidSet_iff_isAdmissible le_rfl).mpr ⟨hsub, hadm⟩)
    have hhalf : (((N + 1) / 2 : ℕ) : ℝ) ≤ (N : ℝ) / 2 + 1 := by
      have : 2 * ((N + 1) / 2) ≤ N + 2 := by omega
      have hR : 2 * (((N + 1) / 2 : ℕ) : ℝ) ≤ (N : ℝ) + 2 := by exact_mod_cast this
      linarith
    have h1_le : (1 : ℝ) ≤ ε * (N : ℝ) := by
      have hceil := Nat.le_ceil (1 / ε)
      have hNR : (Nat.ceil (1 / ε) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : Nat.ceil (1 / ε) ≤ N)
      have hinv : 1 / ε ≤ (N : ℝ) := hceil.trans hNR
      rwa [div_le_iff₀ hε, mul_comm] at hinv
    have hcardR : (A.card : ℝ) ≤ (((N + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hcard
    linarith
  · have ht2 : 2 ≤ t := by omega
    obtain ⟨C, hC_up⟩ := erdos_635_upper t ht2
    set M := max C 1
    have hM_pos : 0 < M := lt_of_lt_of_le (by norm_num) (le_max_right C 1)
    -- Choose `N₀ = Nat.ceil ((2 * (M + 1) / ε) ^ 2) + 4`: then `log N ≤ √N` and `(M + 1) * √N ≤ ε * N`!
    refine ⟨Nat.ceil ((2 * (M + 1) / ε) ^ 2) + 4, fun N hN A hsub hadm ↦ ?_⟩
    have hN2 : 2 ≤ N := by omega
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hup := hC_up N hN2 A ((isValidSet_iff_isAdmissible (by omega)).mpr ⟨hsub, hadm⟩)
    have hlog_le_sq : Real.log (N : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
      have hsq_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
      have h1 : Real.log (Real.sqrt (N : ℝ)) ≤ Real.sqrt (N : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos hsq_pos]
      rw [Real.log_sqrt hNpos.le] at h1
      linarith
    have hhalf : (((N + 1) / 2 : ℕ) : ℝ) ≤ (N : ℝ) / 2 + 1 := by
      have : 2 * ((N + 1) / 2) ≤ N + 2 := by omega
      have hR : 2 * (((N + 1) / 2 : ℕ) : ℝ) ≤ (N : ℝ) + 2 := by exact_mod_cast this
      linarith
    have h1_le_sq : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
      rw [Real.le_sqrt (by norm_num) hNpos.le]; exact_mod_cast (by omega : 1 ≤ N)
    have hZnn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    have hC_le : C * Real.log (N : ℝ) ≤ M * (2 * Real.sqrt (N : ℝ)) := by
      calc C * Real.log (N : ℝ) ≤ M * Real.log (N : ℝ) := mul_le_mul_of_nonneg_right (le_max_left C 1) hZnn
        _ ≤ M * (2 * Real.sqrt (N : ℝ)) := mul_le_mul_of_nonneg_left hlog_le_sq hM_pos.le
    have hsq_ge : 2 * (M + 1) / ε ≤ Real.sqrt (N : ℝ) := by
      rw [Real.le_sqrt (by positivity) hNpos.le]
      have hceil := Nat.le_ceil ((2 * (M + 1) / ε) ^ 2)
      have hNR : (Nat.ceil ((2 * (M + 1) / ε) ^ 2) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil ((2 * (M + 1) / ε) ^ 2) ≤ N)
      linarith
    have hmul_sq : 2 * (M + 1) * Real.sqrt (N : ℝ) ≤ ε * (N : ℝ) := by
      have h1 : 2 * (M + 1) ≤ ε * Real.sqrt (N : ℝ) := by
        have := (div_le_iff₀ hε).mp hsq_ge; linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg (N : ℝ))
      have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hNpos.le
      nlinarith
    linarith

#print axioms erdos_635_maxCard_theta
#print axioms erdos_635_variants_t_eq_one
#print axioms erdos_635_variants_logarithmic_lower_bound
#print axioms erdos_635_parts_ii

end Erdos635
