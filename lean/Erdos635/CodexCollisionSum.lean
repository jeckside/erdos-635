import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The summation over the exponent gcd in the dyadic marker estimate. -/

namespace Erdos635.Collision
open Finset
open scoped BigOperators


/-- The factor 2 follows from the telescoping differences of square roots. -/
theorem sum_inv_sqrt_le (n : ℕ) :
    (∑ i ∈ range n, 1 / Real.sqrt ((i : ℝ) + 1)) ≤ 2 * Real.sqrt n := by
  let f : ℕ → ℝ := fun i => 2 * Real.sqrt i
  calc
    _ ≤ ∑ i ∈ range n, (f (i + 1) - f i) := by
      apply sum_le_sum
      intro i _
      unfold f
      push_cast
      have h : Real.sqrt (i : ℝ) ≤ Real.sqrt ((i : ℝ) + 1) :=
        Real.sqrt_le_sqrt (by linarith)
      have hp : 0 < Real.sqrt ((i : ℝ) + 1) := by positivity
      rw [div_le_iff₀ hp]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ i by positivity),
        Real.sq_sqrt (show 0 ≤ (i : ℝ) + 1 by positivity),
        sq_nonneg (Real.sqrt ((i : ℝ) + 1) - Real.sqrt i)]
    _ = _ := by rw [sum_range_sub]; simp [f]

/-- At most one element of a residue class in every block of length g. -/
theorem multiples_card {s : Finset ℕ} {g : ℕ} (hg : 0 < g)
    (hd : ∀ i ∈ s, g ∣ i) {center width : ℝ} (hw : 0 ≤ width)
    (hl : ∀ i ∈ s, center ≤ (i : ℝ)) (hu : ∀ i ∈ s, (i : ℝ) ≤ center + width) :
    (s.card : ℝ) * g ≤ width + g := by
  rcases s.eq_empty_or_nonempty with h | hs
  · simp [h]; positivity
  let a := s.min' hs
  let b := s.max' hs
  have ha : a ∈ s := min'_mem _ _
  have hb : b ∈ s := max'_mem _ _
  have hab : a ≤ b := min'_le _ _ hb
  have hdiv : ∀ i ∈ s, g ∣ i - a := fun i hi => Nat.dvd_sub (hd i hi) (hd a ha)
  have hc : s.card ≤ (b - a) / g + 1 := by
    rw [← card_range ((b - a) / g + 1)]
    apply card_le_card_of_injOn (fun i => (i - a) / g)
    · intro i hi
      have hib : i ≤ b := le_max' s i hi
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.sub_le_sub_right hib a)))
    · intro i hi j hj h
      have eq := congrArg (fun z : ℕ => z * g) h
      change (i - a) / g * g = (j - a) / g * g at eq
      rw [Nat.div_mul_cancel (hdiv i hi), Nat.div_mul_cancel (hdiv j hj)] at eq
      have hai : a ≤ i := min'_le _ _ hi
      have haj : a ≤ j := min'_le _ _ hj
      omega
  have hcn : s.card * g ≤ (b - a) + g := by
    have := Nat.mul_le_mul_right g hc
    rwa [Nat.add_mul, Nat.div_mul_cancel (hdiv b hb), one_mul] at this
  have hcast : (s.card : ℝ) * g ≤ ((b-a : ℕ) : ℝ) + g := by exact_mod_cast hcn
  rw [Nat.cast_sub hab] at hcast
  linarith [hl a ha, hu b hb]

/-- Count the positive multiples of g up through n. -/
theorem multiples_card_pos {s : Finset ℕ} {g n : ℕ} (hg : 0 < g)
    (hd : ∀ i ∈ s, g ∣ i) (hp : ∀ i ∈ s, 0 < i) (hn : ∀ i ∈ s, i ≤ n) :
    s.card * g ≤ n := by
  have hc : s.card ≤ n / g := by
    rw [← show (Icc 1 (n / g)).card = n / g by simp]
    apply card_le_card_of_injOn (fun i => i / g)
    · intro i hi
      have hgi := Nat.le_of_dvd (hp i hi) (hd i hi)
      exact mem_Icc.mpr ⟨Nat.div_pos hgi hg, Nat.div_le_div_right (hn i hi)⟩
    · intro i hi j hj h
      have eq := congrArg (fun z : ℕ => z * g) h
      change i / g * g = j / g * g at eq
      rwa [Nat.div_mul_cancel (hd i hi), Nat.div_mul_cancel (hd j hj)] at eq
  exact le_trans (Nat.mul_le_mul_right g hc) (Nat.div_mul_le_self n g)


/-- For a fixed exponent a and divisor g we split at sqrt(n) sqrt(g).
The smaller prime logarithms allow few b and the larger ones allow few q. -/
theorem count_exponents {ι : Type*} (s : Finset ι) (b q : ι → ℕ) (R : ℕ → ℝ)
    {g n B : ℕ} (hg : 0 < g) (hgn : g ≤ n) {c center : ℝ} (hc : 0 ≤ c)
    (hd : ∀ i ∈ s, g ∣ b i)
    (hplace : ∀ i ∈ s, |(b i : ℝ) - center| ≤ c * R (q i))
    (hr : ∀ p ∈ s.image q, 0 ≤ R p)
    (hbudget : (∑ p ∈ s.image q, R p) ≤ c * n)
    (hb : ∀ j, #{i ∈ s | b i = j} ≤ B)
    (hq : ∀ j, #{i ∈ s | q i = j} ≤ B) :
    (s.card : ℝ) * Real.sqrt g ≤ B * (3 * c + 1) * Real.sqrt n := by
  classical
  let X := Real.sqrt (n : ℝ)
  let Y := Real.sqrt (g : ℝ)
  let A := s.filter (fun i => R (q i) ≤ X * Y)
  let D := s.filter (fun i => ¬ R (q i) ≤ X * Y)
  have ha : A ⊆ s := filter_subset _ _
  have hd' : D ⊆ s := filter_subset _ _
  have hnp : 0 < n := hg.trans_le hgn
  have hx : 0 < X := Real.sqrt_pos_of_pos (by exact_mod_cast hnp)
  have hy : 0 < Y := Real.sqrt_pos_of_pos (by exact_mod_cast hg)
  have hxy : Y ≤ X := Real.sqrt_le_sqrt (by exact_mod_cast hgn)
  have hx2 : X * X = n := Real.mul_self_sqrt (by positivity)
  have hy2 : Y * Y = g := Real.mul_self_sqrt (by positivity)
  have ha1 : A.card ≤ B * (A.image b).card := by
    apply card_le_mul_card_image_of_maps_to (f := b) (fun i hi => mem_image_of_mem b hi)
    intro j _
    exact (card_le_card (filter_subset_filter _ ha)).trans (hb j)
  have hba : ∀ j ∈ A.image b, |(j : ℝ) - center| ≤ c * (X * Y) := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    exact (hplace i (ha hi)).trans (mul_le_mul_of_nonneg_left (mem_filter.mp hi).2 hc)
  have ha2 : ((A.image b).card : ℝ) * Y ≤ (2 * c + 1) * X := by
    have hu : ∀ j ∈ A.image b, g ∣ j := by
      intro j hj
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
      exact hd i (ha hi)
    have h := multiples_card hg hu (center := center - c * (X * Y))
      (width := 2 * c * (X * Y)) (by positivity)
      (by intro j hj; linarith [(abs_le.mp (hba j hj)).1])
      (by intro j hj; linarith [(abs_le.mp (hba j hj)).2])
    apply le_of_mul_le_mul_right _ hy
    rw [← hy2] at h
    linarith [mul_le_mul_of_nonneg_right hxy hy.le]
  have hd1 : D.card ≤ B * (D.image q).card := by
    apply card_le_mul_card_image_of_maps_to (f := q) (fun i hi => mem_image_of_mem q hi)
    intro j _
    exact (card_le_card (filter_subset_filter _ hd')).trans (hq j)
  have hd2 : ((D.image q).card : ℝ) * Y ≤ c * X := by
    have hsub : D.image q ⊆ s.image q := image_subset_image hd'
    have h : ((D.image q).card : ℝ) * (X * Y) ≤ c * n := by
      calc
        _ = ∑ _p ∈ D.image q, X * Y := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ p ∈ D.image q, R p := by
          apply sum_le_sum
          intro p hp
          obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
          exact (lt_of_not_ge (mem_filter.mp hi).2).le
        _ ≤ ∑ p ∈ s.image q, R p :=
          sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ => hr p hp)
        _ ≤ _ := hbudget
    apply le_of_mul_le_mul_right _ hx
    rw [← hx2] at h
    linarith
  have hcA : (A.card : ℝ) ≤ B * ((A.image b).card : ℝ) := by exact_mod_cast ha1
  have hcD : (D.card : ℝ) ≤ B * ((D.image q).card : ℝ) := by exact_mod_cast hd1
  have hcBoth : s.card = A.card + D.card :=
    (card_filter_add_card_filter_not (s := s) (fun i => R (q i) ≤ X * Y)).symm
  rw [hcBoth, Nat.cast_add]
  change ((A.card : ℝ) + D.card) * Y ≤ _ * X
  linarith [mul_le_mul_of_nonneg_right hcA hy.le, mul_le_mul_of_nonneg_right hcD hy.le,
    mul_le_mul_of_nonneg_left ha2 (Nat.cast_nonneg (α := ℝ) B),
    mul_le_mul_of_nonneg_left hd2 (Nat.cast_nonneg (α := ℝ) B)]


/-- Sum over all exponents a that are positive multiples of g. -/
theorem sum_multiple_fibers {ι : Type*} (s : Finset ι) (a : ι → ℕ) (cost : ι → ℝ)
    {g n : ℕ} (hg : 0 < g) (ha : ∀ i ∈ s, 0 < a i ∧ a i ≤ n ∧ g ∣ a i)
    {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ u, (∑ i ∈ s with a i = u, cost i) ≤ (g : ℝ) * M) :
    (∑ i ∈ s, cost i) ≤ (n : ℝ) * M := by
  have hp : ∀ j ∈ s.image a, 0 < j ∧ j ≤ n ∧ g ∣ j := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    exact ha i hi
  have hcard := multiples_card_pos (s := s.image a) (n := n) hg
    (fun j hj => (hp j hj).2.2) (fun j hj => (hp j hj).1) (fun j hj => (hp j hj).2.1)
  have hc : ((s.image a).card : ℝ) * g ≤ n := by exact_mod_cast hcard
  calc
    _ = ∑ u ∈ s.image a, ∑ i ∈ s with a i = u, cost i :=
      (sum_fiberwise_of_maps_to (g := a) (fun i hi => mem_image_of_mem a hi) cost).symm
    _ ≤ (s.image a).card • ((g : ℝ) * M) :=
      sum_le_card_nsmul _ _ _ (fun u _ => hf u)
    _ ≤ _ := by
      rw [nsmul_eq_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hc hM

/-- Abstract summation lemma for the remaining terms of the collision bound.
Here g is a common divisor of the two exponents a and b. For each fixed a,g,
the two fiber bounds limit the multiplicities of b and q independently.
The function R will be the binary logarithm of the prime q. -/
theorem sum_collision_cost {ι : Type*} (s : Finset ι)
    (a b g q : ι → ℕ) (R : ℕ → ℝ) (cost : ι → ℝ)
    (n B : ℕ) {c center : ℝ} (hc : 0 ≤ c)
    (ha : ∀ i ∈ s, 0 < a i ∧ a i ≤ n ∧ 0 < g i ∧ g i ∣ a i ∧ g i ∣ b i)
    (hplace : ∀ i ∈ s, |(b i : ℝ) - center| ≤ c * R (q i))
    (hr : ∀ i ∈ s, 0 ≤ R (q i))
    (hbudget : ∀ u, (∑ p ∈ (s.filter (fun i => a i = u)).image q, R p) ≤ c * n)
    (hb : ∀ u j, #{i ∈ s | a i = u ∧ b i = j} ≤ B)
    (hq : ∀ u d j, #{i ∈ s | a i = u ∧ g i = d ∧ q i = j} ≤ B)
    (hcost : ∀ i ∈ s, cost i ≤ c * (g i : ℝ)) :
    (∑ i ∈ s, cost i) ≤ 2 * c * B * (3 * c + 1) * (n : ℝ)^2 := by
  classical
  let X := Real.sqrt (n : ℝ)
  let F := c * (B : ℝ) * (3 * c + 1) * X
  have hX : 0 ≤ X := Real.sqrt_nonneg _
  have hF : 0 ≤ F := by unfold F; positivity
  have hmap : ∀ i ∈ s, g i - 1 ∈ range n := by
    intro i hi
    obtain ⟨hai, han, hgi, hd, _⟩ := ha i hi
    have := Nat.le_of_dvd hai hd
    exact mem_range.mpr (by omega)
  calc
    _ = ∑ j ∈ range n, ∑ i ∈ s with g i - 1 = j, cost i :=
      (sum_fiberwise_of_maps_to (g := fun i => g i - 1) hmap cost).symm
    _ ≤ ∑ j ∈ range n, (n : ℝ) * F * (1 / Real.sqrt ((j : ℝ) + 1)) := by
      apply sum_le_sum
      intro j hj
      let d := j + 1
      let t := s.filter (fun i => g i - 1 = j)
      have hd : 0 < d := Nat.succ_pos _
      have hdn : d ≤ n := mem_range.mp hj
      have ht : ∀ i ∈ t, i ∈ s ∧ g i = d := by
        intro i hi
        obtain ⟨hi', he⟩ := mem_filter.mp hi
        have hgi := (ha i hi').2.2.1
        exact ⟨hi', by unfold d; omega⟩
      have hta : ∀ i ∈ t, 0 < a i ∧ a i ≤ n ∧ d ∣ a i := by
        intro i hi
        obtain ⟨hi', he⟩ := ht i hi
        obtain ⟨hai, han, _, hda, _⟩ := ha i hi'
        exact ⟨hai, han, he ▸ hda⟩
      have heq : (j : ℝ) + 1 = (d : ℝ) := by unfold d; push_cast; rfl
      rw [heq, mul_assoc]
      apply sum_multiple_fibers t a cost hd hta (by positivity)
      intro u
      let v := t.filter (fun i => a i = u)
      have hv : ∀ i ∈ v, i ∈ s ∧ a i = u ∧ g i = d := by
        intro i hi
        obtain ⟨ht', hu⟩ := mem_filter.mp hi
        exact ⟨(ht i ht').1, hu, (ht i ht').2⟩
      have hba : (∑ p ∈ v.image q, R p) ≤ c * n := by
        refine le_trans (sum_le_sum_of_subset_of_nonneg (image_subset_image ?_) ?_) (hbudget u)
        · exact fun i hi => mem_filter.mpr ⟨(hv i hi).1, (hv i hi).2.1⟩
        · intro p hp _
          obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
          exact hr i (mem_filter.mp hi).1
      have hcV : (v.card : ℝ) * Real.sqrt d ≤ (B : ℝ) * (3 * c + 1) * X := by
        apply count_exponents v b q R hd hdn (center := center) hc
        · intro i hi
          rw [← (hv i hi).2.2]
          exact (ha i (hv i hi).1).2.2.2.2
        · exact fun i hi => hplace i (hv i hi).1
        · intro p hp
          obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
          exact hr i (hv i hi).1
        · exact hba
        · intro k
          refine le_trans (card_le_card ?_) (hb u k)
          intro i hi
          obtain ⟨hi', he⟩ := mem_filter.mp hi
          exact mem_filter.mpr ⟨(hv i hi').1, (hv i hi').2.1, he⟩
        · intro k
          refine le_trans (card_le_card ?_) (hq u d k)
          intro i hi
          obtain ⟨hi', he⟩ := mem_filter.mp hi
          exact mem_filter.mpr ⟨(hv i hi').1, (hv i hi').2.1, (hv i hi').2.2, he⟩
      have hcost' : ∀ i ∈ v, cost i ≤ c * (d : ℝ) := by
        intro i hi
        rw [← (hv i hi).2.2]
        exact hcost i (hv i hi).1
      have hry : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos_of_pos (by exact_mod_cast hd)
      calc
        _ ≤ v.card • (c * (d : ℝ)) := sum_le_card_nsmul v cost _ hcost'
        _ = (d : ℝ) * (c * (v.card : ℝ)) := by rw [nsmul_eq_mul]; ring
        _ ≤ (d : ℝ) * (F * (1 / Real.sqrt (d : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          rw [← mul_div_assoc, mul_one, le_div_iff₀ hry]
          unfold F
          linarith [mul_le_mul_of_nonneg_left hcV hc]
    _ ≤ _ := by
      rw [← mul_sum]
      have h := mul_le_mul_of_nonneg_left (sum_inv_sqrt_le n)
        (show 0 ≤ (n : ℝ) * F by positivity)
      refine le_trans h ?_
      unfold F X
      apply le_of_eq
      calc
        _ = 2 * c * (B : ℝ) * (3*c+1) * n * (Real.sqrt (n : ℝ))^2 := by ring
        _ = _ := by rw [Real.sq_sqrt (Nat.cast_nonneg _)]; ring

#print axioms sum_inv_sqrt_le
#print axioms multiples_card
#print axioms multiples_card_pos
#print axioms count_exponents
#print axioms sum_multiple_fibers
#print axioms sum_collision_cost

end Erdos635.Collision
