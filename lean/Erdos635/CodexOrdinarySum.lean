import Erdos635.CodexOrdinaryRate
import Erdos635.CodexE1Local

/-! Summation of ordinary marker shortfalls by dyadic coefficients, divisors
and fixed signed offsets. No implicit constants are used. -/
namespace Erdos635.Ordinary

open Real Finset
open scoped ArithmeticFunction

variable {ι : Type*} {N H M J : ℕ} {a b₀ : ℝ} {shift : Bool}

theorem one_window_sum (hH : 1 ≤ H) (hM : 2 ≤ M) (hj : M ≤ J) (ho : Odd J)
    (ha : 0 ≤ a) (hb : 0 ≤ b₀) (s : Finset ι) (y z : ι → ℕ) (err : ι → ℝ)
    (σ : ℤ) (hu : Set.InjOn z (s : Set ι))
    (hoff : ∀ i ∈ s, (y i : ℤ) = (z i : ℤ) + σ)
    (hc : ∀ i ∈ s, WindowInput N H M J (y i) (z i) shift a b₀ (err i)) :
    ∑ i ∈ s, err i ≤ winConst H a b₀ / log M := by
  classical
  have hm := log_pos (show (1 : ℝ) < M by exact_mod_cast hM)
  rcases s.eq_empty_or_nonempty with h | ⟨i₀, _⟩
  · rw [h, sum_empty]
    exact div_nonneg (winConst_nonneg _ ha hb) hm.le
  let : Nonempty ι := ⟨i₀⟩
  let v : ι → ℕ := fun i => z i / J
  have he : ∀ i ∈ s, z i = J * v i :=
    fun i hi => (Nat.mul_div_cancel' (hc i hi).2.2.1).symm
  have hinj : Set.InjOn v (s : Set ι) := by
    intro i hi j hj' h
    exact hu hi hj' (by rw [he i hi, he j hj', h])
  let g := Function.invFunOn v (s : Set ι)
  have hg : ∀ i ∈ s, g (v i) = i := fun _ hi => hinj.leftInvOn_invFunOn hi
  let V := s.image v
  have hsum : ∑ i ∈ s, err i = ∑ w ∈ V, err (g w) := by
    rw [show V = s.image v from rfl, sum_image hinj]
    exact sum_congr rfl fun i hi => by rw [hg i hi]
  have hlin : ∀ w ∈ V, (y (g w) : ℤ) = (1 : ℕ) * ((J : ℤ) * (w : ℤ) + σ) := by
    intro w hw
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hw
    rw [hg i hi, hoff i hi, he i hi, Nat.cast_mul, Nat.cast_one, one_mul]
  have hmargin : 0 ≤ margin a b₀ := by
    unfold margin
    have := log_nonneg (by norm_num : (1:ℝ) ≤ 36)
    positivity
  rw [hsum]
  refine centered_window_shortfall_le V (fun w => (y (g w)).factorization 2)
    (Nat.log 2 (H * M^4)) (center N J shift) (margin a b₀) (log M) (logScale H)
    (fun w => err (g w)) hmargin hm (by unfold logScale; positivity) ?_
    (logScale_bound hH hM) ?_ ?_ ?_
  · intro w hw
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hw
    rw [hg i hi]
    obtain ⟨hz, _, _, hy, hh, _⟩ := hc i hi
    exact Nat.le_log_of_pow_le (by norm_num)
      ((Nat.le_of_dvd (show 0 < y i by omega) (twoPart_dvd _)).trans hh)
  · intro w hw r hr _
    exact nesting_of_odd_linear odd_one ho (hlin w hw) (hlin r hr)
  · intro w hw _
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hw
    rw [hg i hi]
    exact (hc i hi).near hM hj ha
  · intro w hw hfar
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hw
    rw [hg i hi]
    exact (hc i hi).far hM hj ha (he i hi) hfar


def labelM (N M : ℕ) : Prop :=
  2 ≤ M ∧ ∃ c : ℕ, 1 ≤ c ∧ 2^c ≤ N ∧ (M + 1 = 2^c ∨ M = 2^c + 1)

def coeff (M j : ℕ) (extra : Bool) : ℕ := if extra then M * j else M

def step (M j : ℕ) (extra : Bool) : ℕ :=
  if extra then j ^ (M.factorization j + 1) else j

def offset (d : ℕ) (pos : Bool) : ℤ := if pos then d else -(d : ℤ)

def Contact (N H : ℕ) (a b₀ : ℝ) (y z d : ℕ) (price : ℝ) : Prop :=
  ∃ (M j : ℕ) (e sh sg : Bool) (err : ℝ),
    labelM N M ∧ j ∣ M ∧ M ≤ coeff M j e ∧ Odd (coeff M j e) ∧
    d = step M j e ∧ (y : ℤ) = z + offset d sg ∧
    price ≤ Λ j * err ∧ WindowInput N H M (coeff M j e) y z sh a b₀ err

def Unique (s : Finset ι) (y z d : ι → ℕ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, y i = y j → z i = z j → d i = d j → i = j

theorem Unique.sub {s t : Finset ι} {y z d : ι → ℕ} (hu : Unique s y z d)
    (ht : t ⊆ s) : Unique t y z d :=
  fun i hi j hj => hu i (ht hi) j (ht hj)

theorem one_label_sum {j : ℕ} {e sg : Bool} (hH : 1 ≤ H) (hM : 2 ≤ M)
    (ha : 0 ≤ a) (hb : 0 ≤ b₀) (s : Finset ι) (y z d : ι → ℕ) (price err : ι → ℝ)
    (hu : Unique s y z d)
    (hc : ∀ i ∈ s, M ≤ coeff M j e ∧ Odd (coeff M j e) ∧
      d i = step M j e ∧ (y i : ℤ) = z i + offset (d i) sg ∧
      price i ≤ Λ j * err i ∧ WindowInput N H M (coeff M j e) (y i) (z i) shift a b₀ (err i)) :
    ∑ i ∈ s, price i ≤ Λ j / log (M:ℝ) * winConst H a b₀ := by
  have hΛ : 0 ≤ Λ j := ArithmeticFunction.vonMangoldt_nonneg
  rcases s.eq_empty_or_nonempty with h | ⟨i₀, hi₀⟩
  · rw [h, sum_empty]
    exact mul_nonneg (div_nonneg hΛ (log_nonneg (by exact_mod_cast (show 1 ≤ M by omega))))
      (winConst_nonneg _ ha hb)
  have he : ∀ i ∈ s, (y i : ℤ) = z i + offset (step M j e) sg := by
    intro i hi
    obtain ⟨_, _, hd, hy, _⟩ := hc i hi
    rwa [hd] at hy
  have huz : Set.InjOn z (s : Set ι) := by
    intro i hi k hk hz
    refine hu i hi k hk ?_ hz ((hc i hi).2.2.1.trans (hc k hk).2.2.1.symm)
    exact_mod_cast (show (y i:ℤ) = y k by rw [he i hi, he k hk, hz])
  calc
    _ ≤ ∑ i ∈ s, Λ j * err i := sum_le_sum fun i hi => (hc i hi).2.2.2.2.1
    _ = Λ j * ∑ i ∈ s, err i := (mul_sum _ _ _).symm
    _ ≤ Λ j * (winConst H a b₀ / log M) := mul_le_mul_of_nonneg_left
      (one_window_sum hH hM (hc i₀ hi₀).1 (hc i₀ hi₀).2.1 ha hb s y z err _
        huz he (fun i hi => (hc i hi).2.2.2.2.2)) hΛ
    _ = _ := by ring

theorem labelM_card (s : Finset ι) (f : ι → ℕ) (hc : ∀ i ∈ s, labelM N (f i)) :
    (s.image f).card ≤ 2 * Nat.log 2 N := by
  let L := Icc 1 (Nat.log 2 N)
  have h : s.image f ⊆ (L.image (fun c => 2^c - 1)) ∪ (L.image (fun c => 2^c + 1)) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨_, c, hc₁, hc₂, he⟩ := hc i hi
    have hcL : c ∈ L := mem_Icc.mpr ⟨hc₁, Nat.le_log_of_pow_le (by norm_num) hc₂⟩
    rw [mem_union]
    rcases he with he | he
    · exact Or.inl (mem_image.mpr ⟨c, hcL, by omega⟩)
    · exact Or.inr (mem_image.mpr ⟨c, hcL, he.symm⟩)
  have hn : L.card = Nat.log 2 N := by simp [L]
  refine (card_le_card h).trans ((card_union_le _ _).trans ?_)
  rw [two_mul, ← hn]
  exact Nat.add_le_add card_image_le card_image_le


theorem one_coeff_sum (hH : 1 ≤ H) (hM : 2 ≤ M) (ha : 0 ≤ a) (hb : 0 ≤ b₀)
    (s : Finset ι) (y z d : ι → ℕ) (price err : ι → ℝ)
    (j : ι → ℕ) (e sh sg : ι → Bool) (hu : Unique s y z d)
    (hc : ∀ i ∈ s, j i ∣ M ∧ M ≤ coeff M (j i) (e i) ∧ Odd (coeff M (j i) (e i)) ∧
      d i = step M (j i) (e i) ∧ (y i : ℤ) = z i + offset (d i) (sg i) ∧
      price i ≤ Λ (j i) * err i ∧
      WindowInput N H M (coeff M (j i) (e i)) (y i) (z i) (sh i) a b₀ (err i)) :
    ∑ i ∈ s, price i ≤ 8 * winConst H a b₀ := by
  classical
  let f := fun i => (e i, sh i, sg i)
  have hc8 : (univ : Finset (Bool × Bool × Bool)).card = 8 := by decide
  rw [← show ((univ : Finset (Bool × Bool × Bool)).card : ℝ) = 8 by rw [hc8]; norm_num]
  apply E1.sum_fibers_const s price f univ (fun _ _ => mem_univ _)
  rintro ⟨E, Sh, Sg⟩ _
  let t := s.filter (fun i => f i = (E, Sh, Sg))
  have hd : ∀ i ∈ t, j i ∈ M.divisors :=
    fun i hi => Nat.mem_divisors.mpr ⟨(hc i (mem_filter.mp hi).1).1, by omega⟩
  have heq : ∑ r ∈ M.divisors, Λ r / log (M:ℝ) * winConst H a b₀ = winConst H a b₀ := by
    rw [← sum_mul, sum_vonMangoldt_div_log_eq_one hM, one_mul]
  refine le_trans (E1.sum_fibers t price j M.divisors hd
    (fun r => Λ r / log (M:ℝ) * winConst H a b₀) ?_) heq.le
  intro r _
  refine one_label_sum (N := N) (j := r) (e := E) (shift := Sh) (sg := Sg) hH hM ha hb
    _ y z d price err (hu.sub (Subset.trans (filter_subset _ _) (filter_subset _ _))) ?_
  intro i hi
  obtain ⟨hit, hr⟩ := mem_filter.mp hi
  obtain ⟨his, hf⟩ := mem_filter.mp hit
  simp only [f, Prod.mk.injEq] at hf
  have h := (hc i his).2
  rw [hr, hf.1, hf.2.1, hf.2.2] at h
  exact h

noncomputable def C_ord (H : ℕ) (a b₀ : ℝ) : ℝ := 32 * winConst H a b₀

theorem C_ord_nonneg (H : ℕ) (ha : 0 ≤ a) (hb : 0 ≤ b₀) : 0 ≤ C_ord H a b₀ :=
  mul_nonneg (by norm_num) (winConst_nonneg _ ha hb)

theorem ordinary_sum_le (hN : 2 ≤ N) (hH : 1 ≤ H) (ha : 0 ≤ a) (hb : 0 ≤ b₀)
    (s : Finset ι) (y z d : ι → ℕ) (price : ι → ℝ) (hu : Unique s y z d)
    (hc : ∀ i ∈ s, 0 < price i → Contact N H a b₀ (y i) (z i) (d i) (price i)) :
    ∑ i ∈ s, price i ≤ C_ord H a b₀ * log N := by
  classical
  let t := s.filter (fun i => 0 < price i)
  have hc' : ∀ i ∈ t, Contact N H a b₀ (y i) (z i) (d i) (price i) :=
    fun i hi => hc i (mem_filter.mp hi).1 (mem_filter.mp hi).2
  unfold Contact at hc'
  choose! f j e sh sg err hc' using hc'
  have hu' : Unique t y z d := hu.sub (filter_subset _ _)
  have hcard : ((t.image f).card : ℝ) ≤ 4 * log N := by
    have hc₁ := labelM_card t f (fun i hi => (hc' i hi).1)
    have hc₂ : ((t.image f).card : ℝ) ≤ 2 * (Nat.log 2 N : ℝ) := by exact_mod_cast hc₁
    linarith [Collision.n_log_le (show 0 < N by omega)]
  calc
    _ ≤ ∑ i ∈ t, price i := by
      rw [← sum_filter_add_sum_filter_not s (fun i => 0 < price i) price]
      exact add_le_of_nonpos_right (sum_nonpos fun i hi => le_of_not_gt (mem_filter.mp hi).2)
    _ ≤ (t.image f).card * (8 * winConst H a b₀) := by
      apply E1.sum_fibers_const t price f (t.image f) (fun i hi => mem_image_of_mem f hi)
      intro m hm
      obtain ⟨r, hr, rfl⟩ := mem_image.mp hm
      refine one_coeff_sum (N := N) hH (hc' r hr).1.1 ha hb _ y z d price err j e sh sg
        (hu'.sub (filter_subset _ _)) ?_
      intro i hi
      obtain ⟨hit, he⟩ := mem_filter.mp hi
      rw [← he]
      exact (hc' i hit).2
    _ ≤ (4 * log N) * (8 * winConst H a b₀) := mul_le_mul_of_nonneg_right hcard
      (mul_nonneg (by norm_num) (winConst_nonneg _ ha hb))
    _ = _ := by unfold C_ord; ring

#print axioms one_window_sum
#print axioms Unique.sub
#print axioms one_label_sum
#print axioms labelM_card
#print axioms one_coeff_sum
#print axioms C_ord_nonneg
#print axioms ordinary_sum_le

end Erdos635.Ordinary
