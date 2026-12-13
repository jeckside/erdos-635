import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Erdős Problem #635 — Core Definitions, Lower Bound, and Master Reductions

Author: Eugene Volokitin (SUAI)
Collaboration: Joint formalization framework with Codex GPT-6.

Problem statement (`erdosproblems.com/635`, [Gu83], [Ru99]):
Let `t ≥ 1` and `A ⊆ {1, ..., N}` be such that whenever `a, b ∈ A` with `b - a ≥ t`
we have `¬ (b - a ∣ b)`. How large can `|A|` be?

This module establishes (with ZERO `sorry` and standard axioms only):
1. Canonical definitions (`IsValidSet`, `IsEvenIndep`, `oddIcc`, `evenIcc`, `twoPart`, `oddPart`,
   `intervalI`).
2. Exact resolution for `t = 1`: `|A| ≤ (N + 1) / 2`, tight via `oddIcc N`.
3. Erdős's lower bound for all `t ≥ 2`: `|A| ≥ (N + 1) / 2 + (Nat.log 2 N + 1) / 2`.
4. Global fractional-matching / weight-distribution master theorem reducing the upper bound
   `|A| ≤ (N + 1) / 2 + E` for arbitrary valid sets `A` to a capacity-1 odd-neighbor
   weight assignment on even independent sets `S` with total shortfall `≤ E`.
5. Exact clique-cover master theorem for `t = 2`: an integer odd-divisor cover of all
   non-power-of-two even integers in `[1, N]` immediately yields the exact equality
   `max |A| = (N + 1) / 2 + (Nat.log 2 N + 1) / 2`.
6. Disjointness of the dyadic intervals `I_A = ((A - 1)/(A + 1) * N, (A - 1)/A * N]` and
   core arithmetic facts for the `O_t(log N)` proof (`paper/codex_635_log.md`).
-/

namespace Erdos635

open Finset

/-! ## 1. Canonical definitions -/

/-- A finite subset `A ⊆ {1, ..., N}` is valid for Erdős Problem #635 with threshold `t`
if whenever `a < b` in `A` satisfy `b - a ≥ t`, we have `¬ (b - a ∣ b)`. -/
def IsValidSet (t N : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ Icc 1 N ∧ ∀ a ∈ A, ∀ b ∈ A, a < b → t ≤ b - a → ¬ (b - a ∣ b)

/-- Symmetric adjacency relation for the graph `G_t(N)`: distinct `a, b` with
`|b - a| ≥ t` and `|b - a| ∣ max a b` (equivalently `|b - a| ∣ a` and `|b - a| ∣ b`). -/
def Adj (t a b : ℕ) : Prop :=
  (a < b ∧ t ≤ b - a ∧ (b - a) ∣ b) ∨ (b < a ∧ t ≤ a - b ∧ (a - b) ∣ a)

/-- Odd integers in `{1, ..., N}`. -/
def oddIcc (N : ℕ) : Finset ℕ :=
  (Icc 1 N).filter Odd

/-- Even integers in `{1, ..., N}`. -/
def evenIcc (N : ℕ) : Finset ℕ :=
  (Icc 1 N).filter Even

/-- An even independent set in `G_t(N)`. -/
def IsEvenIndep (t N : ℕ) (S : Finset ℕ) : Prop :=
  IsValidSet t N S ∧ ∀ x ∈ S, Even x

/-- The dyadic part `2^{v_2(n)}` of a positive integer `n`. -/
def twoPart (n : ℕ) : ℕ :=
  2 ^ n.factorization 2

/-- The odd part `n / 2^{v_2(n)}` of `n`. -/
def oddPart (n : ℕ) : ℕ :=
  n / twoPart n

/-- The dyadic interval `I_A = ((A - 1)/(A + 1) * N, (A - 1)/A * N]` in `ℝ`. -/
def intervalI (N A : ℕ) : Set ℝ :=
  Set.Ioc (((A : ℝ) - 1) / ((A : ℝ) + 1) * (N : ℝ)) (((A : ℝ) - 1) / (A : ℝ) * (N : ℝ))

/-- `T(t) = lcm(1, ..., t - 1)`. -/
def lcmBelow (t : ℕ) : ℕ :=
  (Ico 1 t).lcm id

/-! ## 2. Basic arithmetic and graph lemmas -/

lemma adj_symm {t a b : ℕ} : Adj t a b ↔ Adj t b a := by
  unfold Adj; tauto

lemma dvd_of_sub_dvd {a b : ℕ} (hab : a ≤ b) (hd : (b - a) ∣ b) : (b - a) ∣ a := by
  have h : b - a ∣ b - (b - a) := Nat.dvd_sub hd dvd_rfl
  rwa [Nat.sub_sub_self hab] at h

lemma isValidSet_iff_indep {t N : ℕ} {A : Finset ℕ} :
    IsValidSet t N A ↔ A ⊆ Icc 1 N ∧ ∀ a ∈ A, ∀ b ∈ A, ¬ Adj t a b := by
  constructor
  · rintro ⟨hsub, hA⟩
    refine ⟨hsub, fun a ha b hb hadj ↦ ?_⟩
    rcases hadj with ⟨hlt, ht, hd⟩ | ⟨hlt, ht, hd⟩
    · exact hA a ha b hb hlt ht hd
    · exact hA b hb a ha hlt ht hd
  · rintro ⟨hsub, hA⟩
    refine ⟨hsub, fun a ha b hb hlt ht hd ↦ hA a ha b hb (Or.inl ⟨hlt, ht, hd⟩)⟩

lemma isValidSet_subset {t N : ℕ} {A B : Finset ℕ} (hAB : A ⊆ B) (hB : IsValidSet t N B) :
    IsValidSet t N A :=
  ⟨hAB.trans hB.1, fun a ha b hb hlt ht hd ↦ hB.2 a (hAB ha) b (hAB hb) hlt ht hd⟩

lemma adj_of_add_step {t x d : ℕ} (hd_pos : 0 < d) (ht : t ≤ d) (hdiv : d ∣ x) :
    Adj t x (x + d) := by
  left
  refine ⟨by omega, by omega, ?_⟩
  rw [Nat.add_sub_cancel_left]
  exact dvd_add hdiv dvd_rfl

lemma adj_of_sub_step {t x d : ℕ} (hd_pos : 0 < d) (hdx : d < x) (ht : t ≤ d) (hdiv : d ∣ x) :
    Adj t x (x - d) := by
  right
  refine ⟨by omega, by omega, ?_⟩
  have hsub : x - (x - d) = d := Nat.sub_sub_self hdx.le
  rw [hsub]
  exact hdiv

/-- At any odd slot `z` and odd divisor `d ∣ z` with `t ≤ 2 * d`, at most one of `z - d` and `z + d`
can belong to an independent set `S`. -/
lemma not_both_step_neighbors {t N z d : ℕ} {S : Finset ℕ}
    (hS : IsValidSet t N S) (hz : Odd z) (hd_odd : Odd d) (hdz : d ∣ z)
    (ht : t ≤ 2 * d) (hdz_lt : d < z) :
    ¬ (z - d ∈ S ∧ z + d ∈ S) := by
  rintro ⟨h1, h2⟩
  have hd_pos : 0 < d := by
    rcases hd_odd with ⟨k, rfl⟩; omega
  have hlt : z - d < z + d := by omega
  have hdiff : (z + d) - (z - d) = 2 * d := by omega
  have h2_even : Even (z + d) := Odd.add_odd hz hd_odd
  have hd_add : d ∣ z + d := dvd_add hdz dvd_rfl
  have h2_dvd : 2 ∣ z + d := even_iff_two_dvd.mp h2_even
  have hcop : Nat.Coprime 2 d := Nat.coprime_two_left.mpr hd_odd
  have h2d_dvd : 2 * d ∣ z + d := hcop.mul_dvd_of_dvd_of_dvd h2_dvd hd_add
  exact hS.2 (z - d) h1 (z + d) h2 hlt (by omega) (by rw [hdiff]; exact h2d_dvd)

lemma twoPart_pos (n : ℕ) : 0 < twoPart n :=
  pow_pos (by norm_num) _

lemma twoPart_dvd (n : ℕ) : twoPart n ∣ n :=
  Nat.ordProj_dvd n 2

lemma twoPart_mul_oddPart (n : ℕ) : twoPart n * oddPart n = n :=
  Nat.mul_div_cancel' (twoPart_dvd n)

lemma odd_oddPart {n : ℕ} (hn : n ≠ 0) : Odd (oddPart n) := by
  rw [Nat.odd_iff]
  by_contra h
  have h2 : 2 ∣ oddPart n := Nat.dvd_of_mod_eq_zero (by omega)
  have hmul : twoPart n * 2 ∣ n := by
    have h0 : twoPart n * 2 ∣ twoPart n * oddPart n := mul_dvd_mul_left (twoPart n) h2
    rwa [twoPart_mul_oddPart n] at h0
  have hpow : 2 ^ (n.factorization 2 + 1) ∣ n := by
    simpa [twoPart, pow_succ] using hmul
  exact Nat.pow_succ_factorization_not_dvd hn Nat.prime_two hpow

lemma oddPart_eq_one_iff {n : ℕ} (hn : n ≠ 0) :
    oddPart n = 1 ↔ ∃ k : ℕ, n = 2 ^ k := by
  constructor
  · intro h
    refine ⟨n.factorization 2, ?_⟩
    have := twoPart_mul_oddPart n
    rw [h, mul_one] at this
    exact this.symm
  · rintro ⟨k, rfl⟩
    have hf : (2 ^ k).factorization 2 = k := by
      simp [Nat.Prime.factorization_pow Nat.prime_two]
    rw [oddPart, twoPart, hf, Nat.div_self (pow_pos (by norm_num) k)]

/-! ## 3. Cardinality of `oddIcc N` and partition of `Icc 1 N` -/

lemma card_oddIcc (N : ℕ) : (oddIcc N).card = (N + 1) / 2 := by
  have hbij : oddIcc N = (range ((N + 1) / 2)).image (fun k ↦ 2 * k + 1) := by
    ext x
    simp only [oddIcc, mem_filter, mem_Icc, mem_image, mem_range]
    constructor
    · rintro ⟨⟨h1, hN⟩, ⟨k, rfl⟩⟩
      exact ⟨k, by omega, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨⟨by omega, by omega⟩, ⟨k, rfl⟩⟩
  rw [hbij, card_image_of_injective _ (fun a b h ↦ by omega), card_range]

lemma oddIcc_union_evenIcc (N : ℕ) : oddIcc N ∪ evenIcc N = Icc 1 N := by
  ext x
  simp only [oddIcc, evenIcc, mem_union, mem_filter]
  constructor
  · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  · intro hx
    rcases Nat.even_or_odd x with he | ho
    · exact Or.inr ⟨hx, he⟩
    · exact Or.inl ⟨hx, ho⟩

lemma disjoint_oddIcc_evenIcc (N : ℕ) : Disjoint (oddIcc N) (evenIcc N) := by
  rw [Finset.disjoint_left]
  intro x ho he
  simp only [oddIcc, evenIcc, mem_filter] at ho he
  exact (Nat.not_even_iff_odd.mpr ho.2) he.2

/-! ## 4. Exact resolution for `t = 1` and Erdős's lower bound for `t ≥ 2` -/

/-- All odd numbers in `{1, ..., N}` form a valid set for every `t ≥ 1`. -/
lemma isValidSet_oddIcc (t N : ℕ) : IsValidSet t N (oddIcc N) := by
  refine ⟨filter_subset _ _, fun a ha b hb hlt _ hd ↦ ?_⟩
  simp only [oddIcc, mem_filter] at ha hb
  have hev : Even (b - a) := by
    rcases ha.2 with ⟨ka, rfl⟩
    rcases hb.2 with ⟨kb, rfl⟩
    refine ⟨kb - ka, by omega⟩
  have hb_even : Even b := even_iff_two_dvd.mpr ((even_iff_two_dvd.mp hev).trans hd)
  exact (Nat.not_even_iff_odd.mpr hb.2) hb_even

/-- Exact upper bound for `t = 1`: every valid set has size at most `(N + 1) / 2`. -/
theorem card_le_of_isValidSet_one {N : ℕ} {A : Finset ℕ} (hA : IsValidSet 1 N A) :
    A.card ≤ (N + 1) / 2 := by
  -- Map each `x ∈ A` to its pair index `(x - 1) / 2 ∈ range ((N + 1) / 2)`.
  have hmaps : ∀ x ∈ A, (x - 1) / 2 ∈ range ((N + 1) / 2) := by
    intro x hx
    have hxI := mem_Icc.mp (hA.1 hx)
    rw [mem_range]; omega
  have hinj : Set.InjOn (fun x ↦ (x - 1) / 2) A := by
    intro a ha b hb heq
    dsimp only at heq
    have haI := mem_Icc.mp (hA.1 ha)
    have hbI := mem_Icc.mp (hA.1 hb)
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hdiff : b - a = 1 := by omega
      exact hA.2 a ha b hb hlt (by omega) (by rw [hdiff]; exact one_dvd b)
    · have hdiff : a - b = 1 := by omega
      exact hA.2 b hb a ha hlt (by omega) (by rw [hdiff]; exact one_dvd a)
  calc
    A.card = (A.image (fun x ↦ (x - 1) / 2)).card := (card_image_of_injOn hinj).symm
    _ ≤ (range ((N + 1) / 2)).card := card_le_card (image_subset_iff.mpr hmaps)
    _ = (N + 1) / 2 := card_range _

/-- Odd powers of two up to `N`: `{2^1, 2^3, 2^5, ...} ∩ [1, N]`. -/
def oddPowersOfTwo (N : ℕ) : Finset ℕ :=
  (range ((Nat.log 2 N + 1) / 2)).image (fun k ↦ 2 ^ (2 * k + 1))

/-- Erdős's lower-bound construction for `t ≥ 2`: all odds in `[1, N]` plus all odd powers of `2`. -/
def erdosLowerSet (N : ℕ) : Finset ℕ :=
  oddIcc N ∪ oddPowersOfTwo N

lemma mem_oddPowersOfTwo_le {N x : ℕ} (hN : 1 ≤ N) (hx : x ∈ oddPowersOfTwo N) :
    x ∈ Icc 1 N := by
  simp only [oddPowersOfTwo, mem_image, mem_range] at hx
  rcases hx with ⟨k, hk, rfl⟩
  rw [mem_Icc]
  refine ⟨Nat.one_le_pow _ _ (by norm_num), ?_⟩
  have hle : 2 * k + 1 ≤ Nat.log 2 N := by omega
  exact (Nat.pow_le_pow_right (by norm_num) hle).trans (Nat.pow_log_le_self 2 (by omega))

lemma even_of_mem_oddPowersOfTwo {N x : ℕ} (hx : x ∈ oddPowersOfTwo N) : Even x := by
  simp only [oddPowersOfTwo, mem_image, mem_range] at hx
  rcases hx with ⟨k, _, rfl⟩
  rw [even_iff_two_dvd]
  exact dvd_pow_self 2 (by omega)

lemma card_erdosLowerSet (N : ℕ) :
    (erdosLowerSet N).card = (N + 1) / 2 + (Nat.log 2 N + 1) / 2 := by
  have hdisj : Disjoint (oddIcc N) (oddPowersOfTwo N) := by
    rw [Finset.disjoint_left]
    intro x ho hp
    have he := even_of_mem_oddPowersOfTwo hp
    have ho' := (mem_filter.mp ho).2
    exact (Nat.not_even_iff_odd.mpr ho') he
  have hinj : Function.Injective (fun k : ℕ ↦ 2 ^ (2 * k + 1)) := by
    intro a b h
    have hpow := Nat.pow_right_injective (by norm_num : 2 ≤ 2) h
    omega
  rw [erdosLowerSet, card_union_of_disjoint hdisj, card_oddIcc, oddPowersOfTwo,
      card_image_of_injective _ hinj, card_range]

/-- Erdős's construction is valid for every `t ≥ 2` and `N ≥ 1`. -/
theorem isValidSet_erdosLowerSet {t N : ℕ} (ht : 2 ≤ t) (hN : 1 ≤ N) :
    IsValidSet t N (erdosLowerSet N) := by
  refine ⟨union_subset (filter_subset _ _) (fun x hx ↦ mem_oddPowersOfTwo_le hN hx), ?_⟩
  intro a ha b hb hlt hdiff hd
  simp only [erdosLowerSet, mem_union] at ha hb
  rcases ha with haO | haP <;> rcases hb with hbO | hbP
  · -- Both odd
    exact (isValidSet_oddIcc t N).2 a haO b hbO hlt hdiff hd
  · -- `a` odd, `b = 2^(2k+1)`: `b - a` is odd and ≥ 2, so cannot divide a power of 2
    have ha_odd : Odd a := (mem_filter.mp haO).2
    rcases mem_image.mp hbP with ⟨k, _, rfl⟩
    have hba_odd : Odd (2 ^ (2 * k + 1) - a) := by
      have hb_even : Even (2 ^ (2 * k + 1)) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
      rcases hb_even with ⟨m, hm⟩
      rcases ha_odd with ⟨r, rfl⟩
      refine ⟨m - r - 1, by omega⟩
    have hcop : Nat.Coprime (2 ^ (2 * k + 1) - a) (2 ^ (2 * k + 1)) :=
      (Nat.coprime_two_right.mpr hba_odd).pow_right _
    have h1 : 2 ^ (2 * k + 1) - a = 1 :=
      Nat.eq_one_of_dvd_one (hcop.dvd_of_dvd_mul_left (by simpa using hd))
    omega
  · -- `a = 2^(2k+1)`, `b` odd: `b - a` is odd, wait: `d = b - a ∣ b` and `d ∣ a`!
    -- Since `d ∣ a = 2^(2k+1)` and `d` is odd, `d = 1`, contradicting `t ≤ d`.
    have hb_odd : Odd b := (mem_filter.mp hbO).2
    rcases mem_image.mp haP with ⟨k, _, rfl⟩
    have hd_a : b - 2 ^ (2 * k + 1) ∣ 2 ^ (2 * k + 1) := dvd_of_sub_dvd hlt.le hd
    have hba_odd : Odd (b - 2 ^ (2 * k + 1)) := by
      have ha_even : Even (2 ^ (2 * k + 1)) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
      rcases ha_even with ⟨m, hm⟩
      rcases hb_odd with ⟨r, rfl⟩
      refine ⟨r - m, by omega⟩
    have hcop : Nat.Coprime (b - 2 ^ (2 * k + 1)) (2 ^ (2 * k + 1)) :=
      (Nat.coprime_two_right.mpr hba_odd).pow_right _
    have h1 : b - 2 ^ (2 * k + 1) = 1 :=
      Nat.eq_one_of_dvd_one (hcop.dvd_of_dvd_mul_left (by simpa using hd_a))
    omega
  · -- Both odd powers of 2: `a = 2^(2i+1) < 2^(2j+1) = b`, so `b - a = 2^(2i+1) * (2^(2(j-i)) - 1)`
    rcases mem_image.mp haP with ⟨i, _, rfl⟩
    rcases mem_image.mp hbP with ⟨j, _, rfl⟩
    have hij : i < j := by
      by_contra hge
      have hle : 2 * j + 1 ≤ 2 * i + 1 := by omega
      exact not_le_of_gt hlt (Nat.pow_le_pow_right (by norm_num) hle)
    have hfactor : 2 ^ (2 * j + 1) - 2 ^ (2 * i + 1) =
        2 ^ (2 * i + 1) * (2 ^ (2 * (j - i)) - 1) := by
      have hpow : 2 ^ (2 * j + 1) = 2 ^ (2 * i + 1) * 2 ^ (2 * (j - i)) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow, Nat.mul_sub_one]
    have hodd_fac_ge3 : 3 ≤ 2 ^ (2 * (j - i)) - 1 := by
      have h2 : 4 ≤ 2 ^ (2 * (j - i)) := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (2 * (j - i)) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hodd_fac : Odd (2 ^ (2 * (j - i)) - 1) := by
      have hev : Even (2 ^ (2 * (j - i))) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
      rcases hev with ⟨m, hm⟩
      exact ⟨m - 1, by omega⟩
    have hd_fac : 2 ^ (2 * (j - i)) - 1 ∣ 2 ^ (2 * j + 1) := by
      rw [hfactor] at hd
      exact dvd_of_mul_left_dvd hd
    have hcop : Nat.Coprime (2 ^ (2 * (j - i)) - 1) (2 ^ (2 * j + 1)) :=
      (Nat.coprime_two_right.mpr hodd_fac).pow_right _
    have h1 : 2 ^ (2 * (j - i)) - 1 = 1 :=
      Nat.eq_one_of_dvd_one (hcop.dvd_of_dvd_mul_left (by simpa using hd_fac))
    omega

/-! ## 5. Global Fractional-Matching / Weight-Distribution Master Theorem -/

/-- **Master Weight-Distribution Theorem (for `paper/codex_635_log.md`)**:
Let `A` be any valid set for `G_t(N)`, and let `S = A.filter Even`.
Suppose `w : ℕ → ℕ → ℝ` assigns nonnegative weights from `x ∈ S` to odd neighbors `z ∈ oddIcc N`
(zero whenever `¬ Adj t x z`) such that:
1. Every odd slot `z ∈ oddIcc N` receives total load `∑ x ∈ S, w x z ≤ 1`;
2. The total shortfall `∑ x ∈ S, max 0 (1 - ∑ z ∈ oddIcc N, w x z) ≤ E`.
Then `(A.card : ℝ) ≤ ((N + 1) / 2 : ℕ) + E`. -/
theorem card_le_of_weight_assignment {t N : ℕ} {A : Finset ℕ} (hA : IsValidSet t N A)
    (w : ℕ → ℕ → ℝ) (E : ℝ)
    (hw_supp : ∀ x ∈ A.filter Even, ∀ z ∈ oddIcc N, w x z ≠ 0 → Adj t x z)
    (hw_cap : ∀ z ∈ oddIcc N, ∑ x ∈ A.filter Even, w x z ≤ 1)
    (hw_short : ∑ x ∈ A.filter Even, max 0 (1 - ∑ z ∈ oddIcc N, w x z) ≤ E) :
    (A.card : ℝ) ≤ ((N + 1) / 2 : ℕ) + E := by
  set S := A.filter Even
  set O := A.filter Odd
  set M := oddIcc N \ O
  -- Step 1: `A.card = S.card + O.card`
  have hA_split : A.card = S.card + O.card := by
    have hdisj : Disjoint S O := by
      rw [Finset.disjoint_left]
      intro x hxS hxO
      exact (Nat.not_even_iff_odd.mpr (mem_filter.mp hxO).2) (mem_filter.mp hxS).2
    have hunion : S ∪ O = A := by
      ext x
      simp only [S, O, mem_union, mem_filter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        rcases Nat.even_or_odd x with he | ho
        · exact Or.inl ⟨hx, he⟩
        · exact Or.inr ⟨hx, ho⟩
    rw [← card_union_of_disjoint hdisj, hunion]
  -- Step 2: `O ⊆ oddIcc N`, so `M.card + O.card = (N + 1) / 2`
  have hO_sub : O ⊆ oddIcc N := by
    intro x hx
    simp only [O, oddIcc, mem_filter] at hx ⊢
    exact ⟨hA.1 hx.1, hx.2⟩
  have hMO : M.card + O.card = (N + 1) / 2 := by
    rw [← card_oddIcc N, card_sdiff_add_card_eq_card hO_sub]
  -- Step 3: For every `x ∈ S` and `z ∈ O`, `w x z = 0` (since `A` is independent!)
  have hw_zero_O : ∀ x ∈ S, ∀ z ∈ O, w x z = 0 := by
    intro x hx z hz
    by_contra hne
    have hadj := hw_supp x hx z (hO_sub hz) hne
    exact (isValidSet_iff_indep.mp hA).2 x (mem_filter.mp hx).1 z (mem_filter.mp hz).1 hadj
  -- Step 4: Total weight sent by `S` into `oddIcc N` equals total weight received by `M`, hence `≤ M.card`
  have hsum_eq :
      ∑ x ∈ S, ∑ z ∈ oddIcc N, w x z = ∑ z ∈ M, ∑ x ∈ S, w x z := by
    rw [Finset.sum_comm]
    have hpart : oddIcc N = M ∪ O := (sdiff_union_of_subset hO_sub).symm
    rw [hpart, Finset.sum_union disjoint_sdiff_self_left]
    have hzero : ∑ z ∈ O, ∑ x ∈ S, w x z = 0 := by
      refine Finset.sum_eq_zero fun z hz ↦ Finset.sum_eq_zero fun x hx ↦ hw_zero_O x hx z hz
    rw [hzero, add_zero]
  have hsum_le_M : ∑ x ∈ S, ∑ z ∈ oddIcc N, w x z ≤ (M.card : ℝ) := by
    rw [hsum_eq]
    calc
      ∑ z ∈ M, ∑ x ∈ S, w x z ≤ ∑ _z ∈ M, (1 : ℝ) :=
        Finset.sum_le_sum fun z hz ↦ hw_cap z (sdiff_subset hz)
      _ = (M.card : ℝ) := by simp
  -- Step 5: Combine `S.card - ∑∑ w ≤ ∑ max 0 (1 - ∑ w) ≤ E`
  have hS_le : (S.card : ℝ) ≤ (M.card : ℝ) + E := by
    have h1 : (S.card : ℝ) - ∑ x ∈ S, ∑ z ∈ oddIcc N, w x z ≤
        ∑ x ∈ S, max 0 (1 - ∑ z ∈ oddIcc N, w x z) := by
      have hcard : (S.card : ℝ) = ∑ _x ∈ S, (1 : ℝ) := by simp
      rw [hcard, ← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun x _ ↦ le_max_right 0 _
    linarith
  have hA_real : (A.card : ℝ) = (S.card : ℝ) + (O.card : ℝ) := by
    exact_mod_cast hA_split
  have hMO_real : (M.card : ℝ) + (O.card : ℝ) = ((N + 1) / 2 : ℕ) := by
    exact_mod_cast hMO
  linarith

/-! ## 6. Exact Clique-Cover Master Theorem for `t = 2` -/

/-- **Exact Clique-Cover Theorem for `t = 2`**:
If for each odd `z ∈ oddIcc N` we can choose `d z` (either `0` or an odd divisor `≥ 3` of `z`)
such that every even `x ∈ evenIcc N` with `oddPart x ≥ 3` equals `z - d z` or `z + d z`
for some `z ∈ oddIcc N`, then EVERY valid set `A` for `t = 2` satisfies
`A.card ≤ (N + 1) / 2 + (Nat.log 2 N + 1) / 2` — matching Erdős's lower bound EXACTLY! -/
theorem card_le_of_exact_label_cover {N : ℕ} {A : Finset ℕ} (hA : IsValidSet 2 N A)
    (d : ℕ → ℕ)
    (hd_valid : ∀ z ∈ oddIcc N, d z = 0 ∨ (Odd (d z) ∧ 3 ≤ d z ∧ d z ∣ z))
    (hcover : ∀ x ∈ evenIcc N, 3 ≤ oddPart x →
      ∃ z ∈ oddIcc N, d z ≠ 0 ∧ (x = z - d z ∨ x = z + d z)) :
    A.card ≤ (N + 1) / 2 + (Nat.log 2 N + 1) / 2 := by
  -- Split `A` into powers of two `A_pow` and non-powers-of-two `A_rest`.
  set A_pow := A.filter (fun x ↦ Even x ∧ oddPart x = 1)
  set A_rest := A.filter (fun x ↦ ¬ (Even x ∧ oddPart x = 1))
  have hsplit : A.card = A_rest.card + A_pow.card := by
    have hdisj : Disjoint A_rest A_pow := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      exact (mem_filter.mp h1).2 (mem_filter.mp h2).2
    have hunion : A_rest ∪ A_pow = A := by
      ext x
      simp only [A_rest, A_pow, mem_union, mem_filter]
      tauto
    rw [← card_union_of_disjoint hdisj, hunion]
  -- Part 1: `A_pow.card ≤ (Nat.log 2 N + 1) / 2` (pairing `{2^(2k+1), 2^(2k+2)}`).
  have hpow_le : A_pow.card ≤ (Nat.log 2 N + 1) / 2 := by
    have hmaps : ∀ x ∈ A_pow, (x.factorization 2 - 1) / 2 ∈ range ((Nat.log 2 N + 1) / 2) := by
      intro x hx
      have hxA := (mem_filter.mp hx).1
      have hxI := mem_Icc.mp (hA.1 hxA)
      have hxEven := (mem_filter.mp hx).2.1
      have hxOdd1 := (mem_filter.mp hx).2.2
      have hx_eq : x = 2 ^ x.factorization 2 := by
        have := twoPart_mul_oddPart x
        rw [hxOdd1, mul_one] at this
        exact this.symm
      have hf_pos : 1 ≤ x.factorization 2 := by
        by_contra h0
        have hzero : x.factorization 2 = 0 := by omega
        rw [hzero, pow_zero] at hx_eq
        rw [hx_eq] at hxEven
        exact (by decide : ¬ Even 1) hxEven
      have hf_le : x.factorization 2 ≤ Nat.log 2 N := by
        refine Nat.le_log_of_pow_le (by norm_num) ?_
        rw [← hx_eq]; exact hxI.2
      rw [mem_range]; omega
    have hinj : Set.InjOn (fun x : ℕ ↦ (x.factorization 2 - 1) / 2) A_pow := by
      intro a ha b hb heq
      dsimp only at heq
      have haA := (mem_filter.mp ha).1
      have hbA := (mem_filter.mp hb).1
      have ha_eq : a = 2 ^ a.factorization 2 := by
        have := twoPart_mul_oddPart a
        rw [(mem_filter.mp ha).2.2, mul_one] at this; exact this.symm
      have hb_eq : b = 2 ^ b.factorization 2 := by
        have := twoPart_mul_oddPart b
        rw [(mem_filter.mp hb).2.2, mul_one] at this; exact this.symm
      have ha_pos : 1 ≤ a.factorization 2 := by
        by_contra h0
        have : a.factorization 2 = 0 := by omega
        rw [this, pow_zero] at ha_eq
        exact (by decide : ¬ Even 1) (ha_eq ▸ (mem_filter.mp ha).2.1)
      have hb_pos : 1 ≤ b.factorization 2 := by
        by_contra h0
        have : b.factorization 2 = 0 := by omega
        rw [this, pow_zero] at hb_eq
        exact (by decide : ¬ Even 1) (hb_eq ▸ (mem_filter.mp hb).2.1)
      by_contra hne
      have hfne : a.factorization 2 ≠ b.factorization 2 := by
        intro hf; exact hne (by rw [ha_eq, hb_eq, hf])
      -- Then their 2-adic exponents differ by 1, so one is `2^k` and the other `2^(k+1)`.
      rcases lt_or_gt_of_ne hfne with hlt | hlt
      · have hstep : b.factorization 2 = a.factorization 2 + 1 := by omega
        have hba : b = 2 * a := by rw [hb_eq, ha_eq, hstep, pow_succ']
        have h2a : 2 ≤ a := by
          rw [ha_eq]
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ a.factorization 2 := Nat.pow_le_pow_right (by norm_num) ha_pos
        have hdiff : b - a = a := by omega
        exact hA.2 a haA b hbA (by omega) (by omega)
          (by rw [hdiff, hba]; exact dvd_mul_left a 2)
      · have hstep : a.factorization 2 = b.factorization 2 + 1 := by omega
        have hab : a = 2 * b := by rw [ha_eq, hb_eq, hstep, pow_succ']
        have h2b : 2 ≤ b := by
          rw [hb_eq]
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ b.factorization 2 := Nat.pow_le_pow_right (by norm_num) hb_pos
        have hdiff : a - b = b := by omega
        exact hA.2 b hbA a haA (by omega) (by omega)
          (by rw [hdiff, hab]; exact dvd_mul_left b 2)
    calc
      A_pow.card = (A_pow.image (fun x ↦ (x.factorization 2 - 1) / 2)).card :=
        (card_image_of_injOn hinj).symm
      _ ≤ (range ((Nat.log 2 N + 1) / 2)).card := card_le_card (image_subset_iff.mpr hmaps)
      _ = (Nat.log 2 N + 1) / 2 := card_range _
  -- Part 2: `A_rest.card ≤ (oddIcc N).card = (N + 1) / 2`, mapping each `x ∈ A_rest`
  -- to its covering odd center `z ∈ oddIcc N` (each clique `{z, z - d z, z + d z}` hits `A` ≤ 1 time).
  have hrest_le : A_rest.card ≤ (N + 1) / 2 := by
    have hex : ∀ x ∈ A_rest, ∃ z ∈ oddIcc N,
        x = z ∨ (d z ≠ 0 ∧ (x = z - d z ∨ x = z + d z)) := by
      intro x hx
      have hxA := (mem_filter.mp hx).1
      have hxNotPow := (mem_filter.mp hx).2
      have hxI := hA.1 hxA
      rcases Nat.even_or_odd x with he | ho
      · have hx0 : x ≠ 0 := by have := (mem_Icc.mp hxI).1; omega
        have hodd : Odd (oddPart x) := odd_oddPart hx0
        have hne1 : oddPart x ≠ 1 := fun h1 ↦ hxNotPow ⟨he, h1⟩
        have hge3 : 3 ≤ oddPart x := by
          rcases hodd with ⟨k, hk⟩; omega
        obtain ⟨z, hz, hd0, hxz⟩ := hcover x (mem_filter.mpr ⟨hxI, he⟩) hge3
        exact ⟨z, hz, Or.inr ⟨hd0, hxz⟩⟩
      · exact ⟨x, mem_filter.mpr ⟨hxI, ho⟩, Or.inl rfl⟩
    choose f hf_mem hf_rel using hex
    have hinj : ∀ x (hx : x ∈ A_rest) y (hy : y ∈ A_rest), f x hx = f y hy → x = y := by
      intro x hx y hy hfeq
      set z := f x hx
      have hz : z ∈ oddIcc N := hf_mem x hx
      have hrelX := hf_rel x hx
      have hrelY := hfeq ▸ hf_rel y hy
      have hxA := (mem_filter.mp hx).1
      have hyA := (mem_filter.mp hy).1
      have hz_odd : Odd z := (mem_filter.mp hz).2
      -- Helper: if `d z ≠ 0`, extract `Odd (d z)`, `3 ≤ d z`, `d z ∣ z`.
      have getD : d z ≠ 0 → Odd (d z) ∧ 3 ≤ d z ∧ d z ∣ z := fun h0 ↦
        (hd_valid z hz).resolve_left h0
      have hsub_lt : ∀ w, w ∈ A → d z ≠ 0 → w = z - d z → d z < z := by
        intro w hw _ hweq
        have hw1 := (mem_Icc.mp (hA.1 hw)).1
        omega
      rcases hrelX with hxEq | ⟨hd0, hxEq | hxEq⟩ <;> rcases hrelY with hyEq | ⟨hd0', hyEq | hyEq⟩
      · rw [hxEq, hyEq]
      · obtain ⟨_, h3, hdiv⟩ := getD hd0'
        have hlt := hsub_lt _ hyA hd0' hyEq
        rw [hxEq] at hxA
        rw [hyEq] at hyA
        exact False.elim ((isValidSet_iff_indep.mp hA).2 z hxA (z - d z) hyA
          (adj_of_sub_step (by omega) hlt (by omega) hdiv))
      · obtain ⟨_, h3, hdiv⟩ := getD hd0'
        rw [hxEq] at hxA
        rw [hyEq] at hyA
        exact False.elim ((isValidSet_iff_indep.mp hA).2 z hxA (z + d z) hyA
          (adj_of_add_step (by omega) (by omega) hdiv))
      · obtain ⟨_, h3, hdiv⟩ := getD hd0
        have hlt := hsub_lt _ hxA hd0 hxEq
        rw [hxEq] at hxA
        rw [hyEq] at hyA
        exact False.elim ((isValidSet_iff_indep.mp hA).2 z hyA (z - d z) hxA
          (adj_of_sub_step (by omega) hlt (by omega) hdiv))
      · rw [hxEq, hyEq]
      · obtain ⟨hodd, h3, hdiv⟩ := getD hd0
        have hlt := hsub_lt _ hxA hd0 hxEq
        rw [hxEq] at hxA
        rw [hyEq] at hyA
        exact False.elim (not_both_step_neighbors hA hz_odd hodd hdiv (by omega) hlt ⟨hxA, hyA⟩)
      · obtain ⟨_, h3, hdiv⟩ := getD hd0
        rw [hxEq] at hxA
        rw [hyEq] at hyA
        exact False.elim ((isValidSet_iff_indep.mp hA).2 z hyA (z + d z) hxA
          (adj_of_add_step (by omega) (by omega) hdiv))
      · obtain ⟨hodd, h3, hdiv⟩ := getD hd0
        have hlt := hsub_lt _ hyA hd0 hyEq
        rw [hxEq] at hxA
        rw [hyEq] at hyA
        exact False.elim (not_both_step_neighbors hA hz_odd hodd hdiv (by omega) hlt ⟨hyA, hxA⟩)
      · rw [hxEq, hyEq]
    -- Use `Finset.card_le_card_of_injOn` via `attach`.
    rw [← card_oddIcc N]
    have hcard_att : A_rest.attach.card = A_rest.card := card_attach
    rw [← hcard_att]
    refine Finset.card_le_card_of_injOn (fun x ↦ f x.1 x.2) (fun x _ ↦ hf_mem x.1 x.2) ?_
    intro x _ y _ hEq
    exact Subtype.ext (hinj x.1 x.2 y.1 y.2 hEq)
  omega

/-! ## 7. Dyadic Interval Disjointness (`I_A`) -/

/-- For distinct powers of two `2^a ≠ 2^b` (`a, b ≥ 1`) and `N > 0`, the intervals `I_{2^a}` and
`I_{2^b}` are disjoint. -/
lemma intervalI_disjoint {N a b : ℕ} (hN : 0 < N) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≠ b) :
    Disjoint (intervalI N (2 ^ a)) (intervalI N (2 ^ b)) := by
  wlog hlt : a < b generalizing a b
  · exact (this hb ha hab.symm (by omega)).symm
  rw [Set.disjoint_left]
  intro x hxa hxb
  simp only [intervalI, Set.mem_Ioc] at hxa hxb
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h2a_pos : (0 : ℝ) < (2 : ℝ) ^ a := by positivity
  have h2b_ge : (2 : ℝ) * (2 : ℝ) ^ a ≤ (2 : ℝ) ^ b := by
    have : 2 * 2 ^ a ≤ 2 ^ b := by
      calc 2 * 2 ^ a = 2 ^ (a + 1) := by rw [pow_succ']
        _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hlt
    exact_mod_cast this
  have hA : (2 : ℝ) ^ a ≥ 2 := by
    have : 2 ≤ 2 ^ a := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
    exact_mod_cast this
  have hcmp : ((2 : ℝ) ^ a - 1) / (2 : ℝ) ^ a < ((2 : ℝ) ^ b - 1) / ((2 : ℝ) ^ b + 1) := by
    rw [div_lt_div_iff₀ h2a_pos (by linarith)]
    nlinarith
  have hmul : ((2 : ℝ) ^ a - 1) / (2 : ℝ) ^ a * (N : ℝ) <
      ((2 : ℝ) ^ b - 1) / ((2 : ℝ) ^ b + 1) * (N : ℝ) :=
    mul_lt_mul_of_pos_right hcmp hNR
  have hcastA : ((2 ^ a : ℕ) : ℝ) = (2 : ℝ) ^ a := by push_cast; rfl
  have hcastB : ((2 ^ b : ℕ) : ℝ) = (2 : ℝ) ^ b := by push_cast; rfl
  rw [hcastA] at hxa
  rw [hcastB] at hxb
  linarith

/-! ## 8. Interface Signatures for Parallel Formalization (`Codex635*.lean`)

These target theorem statements match `paper/codex_635_log.md` and can be proved independently
in `Codex635Collisions.lean`, `Codex635Windows.lean`, `Codex635Once.lean`, etc. -/

/-- Statement of the `O_t(log N)` upper bound (the main theorem of `paper/codex_635_log.md`). -/
def UpperBoundStatement (t : ℕ) : Prop :=
  ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N → ∀ A : Finset ℕ, IsValidSet t N A →
    (A.card : ℝ) ≤ ((N + 1) / 2 : ℕ) + C * Real.log (N : ℝ)

end Erdos635
