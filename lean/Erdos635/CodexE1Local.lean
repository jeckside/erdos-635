import Erdos635.OrdinaryShortfall

/-! E1 contacts at reservations and at a single signed marker coefficient. -/

namespace Erdos635

open Finset Real
open scoped ArithmeticFunction

/-- All information needed about one sender and one active step. -/
structure E1Step (N y p j : ℕ) : Prop where
  hy : 0 < y
  hyN : y < N
  hp : p.Prime
  hj : 0 < j
  hje : j ≤ y.factorization p
  hr : N - y < p ^ y.factorization p

/-- A structural interval charge. This includes the extra level p when
p does not divide the marker coefficient and the sender lies in the same interval. -/
def E1Interval (N T y p j : ℕ) : Prop :=
  ∃ a : ℕ, 2 ≤ 2^a ∧ 2^a ≤ N ∧ (y : ℝ) ∈ intervalI N (2^a) ∧ p^j ∣ T * (2^a - 1)

/-- The positive sign refers to the slot y + p^j. -/
def E1At (M y p j : ℕ) (σ : Bool) : Prop :=
  p ∣ M ∧ j ≤ M.factorization p + 1 ∧ (if σ then M ∣ y + p^j else M ∣ y - p^j)

/-- The marker may reduce every level dividing M and one further level. -/
def E1Marker (N y p j : ℕ) (σ : Bool) : Prop :=
  ∃ a M : ℕ, 2 ≤ 2^a ∧ 2^a ≤ N ∧ (M + 1 = 2^a ∨ M = 2^a + 1) ∧ M ≤ N ∧ E1At M y p j σ

def E1Credit (N T y p j : ℕ) (σ : Bool) : Prop :=
  E1Step N y p j ∧ (E1Interval N T y p j ∨ E1Marker N y p j σ)

def E1Unique {ι : Type*} (s : Finset ι) (y p j : ι → ℕ) (σ : ι → Bool) : Prop :=
  ∀ i ∈ s, ∀ k ∈ s, y i = y k → p i = p k → j i = j k → σ i = σ k → i = k

namespace E1

variable {N M T y p j : ℕ} {σ : Bool} {ι : Type*}

lemma step_dvd (h : E1Step N y p j) : p^j ∣ y :=
  (pow_dvd_pow p h.hje).trans (Nat.ordProj_dvd _ _)

lemma step_le (h : E1Step N y p j) : p^j ≤ y := Nat.le_of_dvd h.hy (step_dvd h)

lemma log_budget {b : ℕ} (hN : 0 < N) (hb : 0 < b) :
    (Nat.log b N : ℝ) * log (b : ℝ) ≤ log N := by
  have he : (b : ℝ) ^ Nat.log b N ≤ N := by exact_mod_cast Nat.pow_log_le_self b hN.ne'
  simpa only [Real.log_pow] using Real.log_le_log (by positivity) he

lemma unique_sub {s t : Finset ι} {Y P J : ι → ℕ} {S : ι → Bool}
    (hu : E1Unique s Y P J S) (ht : t ⊆ s) : E1Unique t Y P J S :=
  fun i hi k hk => hu i (ht hi) k (ht hk)

/-- Sum by fibers and apply a common upper bound within each fiber. -/
lemma sum_fibers {κ : Type*} [DecidableEq κ] (s : Finset ι) (f : ι → ℝ)
    (g : ι → κ) (t : Finset κ) (hmap : ∀ i ∈ s, g i ∈ t) (B : κ → ℝ)
    (h : ∀ b ∈ t, ∑ i ∈ s with g i = b, f i ≤ B b) :
    ∑ i ∈ s, f i ≤ ∑ b ∈ t, B b :=
  (sum_fiberwise_of_maps_to hmap f).symm.le.trans (sum_le_sum h)

lemma sum_fibers_const {κ : Type*} [DecidableEq κ] (s : Finset ι) (f : ι → ℝ)
    (g : ι → κ) (t : Finset κ) (hmap : ∀ i ∈ s, g i ∈ t) (B : ℝ)
    (h : ∀ b ∈ t, ∑ i ∈ s with g i = b, f i ≤ B) :
    ∑ i ∈ s, f i ≤ t.card * B := by
  simpa only [sum_const, nsmul_eq_mul] using sum_fibers s f g t hmap (fun _ => B) h

/-- Distinct prime-power charges dividing the same integer cost at most its log. -/
lemma sum_distinct (s : Finset ι) (P J : ι → ℕ) {B : ℕ} (hB : 0 < B)
    (hp : ∀ i ∈ s, (P i).Prime) (hj : ∀ i ∈ s, 0 < J i)
    (hd : ∀ i ∈ s, P i ^ J i ∣ B)
    (hu : ∀ i ∈ s, ∀ k ∈ s, P i = P k → J i = J k → i = k) :
    ∑ i ∈ s, log (P i : ℝ) ≤ log B := by
  let f := fun i => P i ^ J i
  have hi : Set.InjOn f s := by
    intro i hi k hk he
    change P i ^ J i = P k ^ J k at he
    have hdk : P i ∣ P k ^ J k := he ▸ dvd_pow_self _ (hj i hi).ne'
    have hpk := (Nat.prime_dvd_prime_iff_eq (hp i hi) (hp k hk)).mp
      ((hp i hi).dvd_of_dvd_pow hdk)
    rw [← hpk] at he
    exact hu i hi k hk hpk ((Nat.pow_right_injective (hp i hi).one_lt) he)
  have hsub : s.image f ⊆ B.divisors := image_subset_iff.mpr fun i h =>
    Nat.mem_divisors.mpr ⟨hd i h, hB.ne'⟩
  calc
    _ = ∑ i ∈ s, Λ (f i) := by
      refine sum_congr rfl fun i h => ?_
      unfold f
      rw [ArithmeticFunction.vonMangoldt_apply_pow (hj i h).ne',
        ArithmeticFunction.vonMangoldt_apply_prime (hp i h)]
    _ = ∑ d ∈ s.image f, Λ d := (sum_image hi).symm
    _ ≤ ∑ d ∈ B.divisors, Λ d :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
    _ = log B := ArithmeticFunction.vonMangoldt_sum

lemma low_level_last (h : E1Step N y p j) (hm : E1At M y p j σ)
    (hl : j < M.factorization p) : N - y < p^j := by
  have hj : j = y.factorization p := by
    by_contra he
    have hy : p^(j+1) ∣ y :=
      (pow_dvd_pow p (show j+1 ≤ y.factorization p from lt_of_le_of_ne h.hje he)).trans
        (Nat.ordProj_dvd _ _)
    have hM : p^(j+1) ∣ M := (pow_dvd_pow p hl).trans (Nat.ordProj_dvd _ _)
    have hd : p^(j+1) ∣ p^j := by
      have hh := hm.2.2
      cases σ
      · exact (Nat.dvd_sub_iff_right (step_le h) hy).mp (hM.trans hh)
      · exact (Nat.dvd_add_right hy).mp (hM.trans hh)
    exact (Nat.not_succ_le_self j) ((Nat.pow_dvd_pow_iff_le_right h.hp.one_lt).mp hd)
  rw [hj]
  exact h.hr

lemma same_congruence {z : ℕ} (hy : E1Step N y p j) (hz : E1Step N z p j)
    (hym : E1At M y p j σ) (hzm : E1At M z p j σ) :
    M ∣ Int.natAbs ((y : ℤ) - z) := by
  have h1 := hym.2.2
  have h2 := hzm.2.2
  have hd : ∃ a b : ℕ, M ∣ a ∧ M ∣ b ∧ (y : ℤ) - z = (a : ℤ) - b := by
    cases σ
    · exact ⟨y - p^j, z - p^j, h1, h2, by
        rw [Nat.cast_sub (step_le hy), Nat.cast_sub (step_le hz)]; ring⟩
    · exact ⟨y + p^j, z + p^j, h1, h2, by push_cast; ring⟩
  obtain ⟨a, b, ha, hb, he⟩ := hd
  rw [he, ← Int.natCast_dvd_natCast, Int.dvd_natAbs]
  exact dvd_sub (Int.natCast_dvd_natCast.mpr ha) (Int.natCast_dvd_natCast.mpr hb)

lemma remainder (h : E1Step N y p j) :
    N % (p ^ y.factorization p) = N - y := by
  conv_lhs => rw [← Nat.sub_add_cancel h.hyN.le]
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (Nat.ordProj_dvd _ _), add_zero,
      Nat.mod_eq_of_lt h.hr, Nat.mod_eq_of_lt h.hr]

/-- At fixed M,p,j and sign, distinct senders inject into their final exponents.
A cofactor of size at least √M gives the second, geometric upper bound. -/
lemma fixed_card (s : Finset ι) (Y : ι → ℕ) (hM : 2 ≤ M)
    (hp : p.Prime) (hu : Set.InjOn Y s)
    (hc : ∀ i ∈ s, E1Step N (Y i) p j ∧ E1At M (Y i) p j σ) :
    s.card ≤ Nat.log p N ∧
      ((p ^ M.factorization p)^2 ≤ M → s.card ≤ 2 * (Nat.log M N + 1)) := by
  let f := fun i => (Y i).factorization p
  let E := s.image f
  have hi : Set.InjOn f s := by
    intro i hi k hk he
    have hx := (hc i hi).1
    have hz := (hc k hk).1
    apply hu hi hk
    change (Y i).factorization p = (Y k).factorization p at he
    exact eq_of_dvd_and_near_top hx.hyN.le hz.hyN.le hx.hr (he.symm ▸ hz.hr)
      (Nat.ordProj_dvd _ _) (by rw [he]; exact Nat.ordProj_dvd _ _)
  rw [← card_image_of_injOn hi]
  change E.card ≤ _ ∧ (_ → E.card ≤ _)
  constructor
  · have hs : E ⊆ Icc 1 (Nat.log p N) := by
      intro e he
      obtain ⟨i, hi, rfl⟩ := mem_image.mp he
      have hx := (hc i hi).1
      exact mem_Icc.mpr ⟨hx.hj.trans_le hx.hje,
        Nat.le_log_of_pow_le hp.one_lt ((Nat.ordProj_le p hx.hy.ne').trans hx.hyN.le)⟩
    simpa using card_le_card hs
  · intro hs
    let h := M / p ^ M.factorization p
    have hh : 0 < h := Nat.ordCompl_pos p (by omega)
    have heq : M = h * p ^ M.factorization p := (Nat.div_mul_cancel (Nat.ordProj_dvd M p)).symm
    have hco : Nat.Coprime h p :=
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp (by omega))).symm
    have hsq : M ≤ h^2 := by
      let d := p ^ M.factorization p
      have hd : 0 < d := Nat.ordProj_pos _ _
      have hdh : d ≤ h := Nat.le_of_mul_le_mul_right
        (show d * d ≤ h * d from (pow_two d).symm.le.trans (hs.trans heq.le)) hd
      exact heq.le.trans ((Nat.mul_le_mul_left h hdh).trans (pow_two h).symm.le)
    apply card_geometric_jump_le (r := fun e => N % p^e) (P := 1) (N := N) (h := h)
        (by decide) hh _ (fun _ _ => Nat.mod_le _ _) _ _
    · rw [mul_one, pow_mul]
      exact (Nat.lt_pow_succ_log_self (show 1 < M from hM) N).trans_le
        (Nat.pow_le_pow_left hsq _)
    · intro e he
      obtain ⟨i, hi, rfl⟩ := mem_image.mp he
      have hx := (hc i hi).1
      unfold f
      rw [remainder hx]
      exact Nat.sub_pos_of_lt hx.hyN
    · intro e he e' he' hlt
      obtain ⟨i, hi, rfl⟩ := mem_image.mp he
      obtain ⟨k, hk, rfl⟩ := mem_image.mp he'
      obtain ⟨hx, hxm⟩ := hc i hi
      obtain ⟨hz, hzm⟩ := hc k hk
      unfold f at *
      rw [remainder hx, remainder hz]
      exact (e1_large_cofactor_jump heq hco hlt hx.hyN.le hz.hyN.le
        (Nat.ordProj_dvd _ _) (Nat.ordProj_dvd _ _) hx.hr
        (Nat.pow_succ_factorization_not_dvd hx.hy.ne' hp) (same_congruence hx hz hxm hzm)).le

end E1

end Erdos635
