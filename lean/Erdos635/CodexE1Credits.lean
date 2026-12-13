import Erdos635.CodexE1Marker
import Erdos635.CodexCollisionLog

/-! E1 credits in §6 of codex_635_once.md, after the trimming in (5) of
codex_635_log.md. For the extra level with p ∤ M that trimming puts y in
the owner's interval. This case is included in E1Interval below. -/

namespace Erdos635

open Finset Real

noncomputable def C_e1 (T : ℕ) : ℝ := 8 * log T + 92

theorem C_e1_nonneg {T : ℕ} (hT : 1 ≤ T) : 0 ≤ C_e1 T := by
  unfold C_e1
  have ht : 0 ≤ log (T : ℝ) := log_nonneg (by exact_mod_cast hT)
  positivity

namespace E1

variable {N T : ℕ} {ι : Type*} {σ : Bool}

/-- A finite cover suffices. Each index can be assigned to any one witness. -/
private lemma sum_cover (s : Finset ι) (f : ι → ℝ) (t : Finset ℕ) (r : ι → ℕ → Prop)
    (hmap : ∀ i ∈ s, ∃ a ∈ t, r i a) (B : ℝ)
    (h : ∀ a ∈ t, ∀ u ⊆ s, (∀ i ∈ u, r i a) → ∑ i ∈ u, f i ≤ B) :
    ∑ i ∈ s, f i ≤ t.card * B := by
  classical
  let g := fun i => if hi : i ∈ s then (hmap i hi).choose else 0
  have hg : ∀ i ∈ s, g i ∈ t ∧ r i (g i) := by
    intro i hi
    simp only [g, dif_pos hi]
    exact (hmap i hi).choose_spec
  apply sum_fibers_const s f g t (fun i hi => (hg i hi).1)
  intro a ha
  apply h a ha _ (filter_subset _ _)
  intro i hi
  obtain ⟨his, he⟩ := mem_filter.mp hi
  rw [← he]
  exact (hg i his).2

private lemma exp_mem {a : ℕ} (ha : 2 ≤ 2^a) (hn : 2^a ≤ N) :
    a ∈ Icc 1 (Nat.log 2 N) := by
  refine mem_Icc.mpr ⟨?_, Nat.le_log_of_pow_le (by decide) hn⟩
  exact Nat.pos_of_ne_zero (by intro h; simp [h] at ha)

private lemma sum_interval (hN : 2 ≤ N) (hT : 1 ≤ T)
    (s : Finset ι) (Y P J : ι → ℕ) (hu : E1Unique s Y P J (fun _ => σ))
    (hc : ∀ i ∈ s, E1Step N (Y i) (P i) (J i) ∧ E1Interval N T (Y i) (P i) (J i)) :
    ∑ i ∈ s, log (P i : ℝ) ≤ (4 * log T + 2) * (log N)^2 := by
  let D := Icc 1 (Nat.log 2 N)
  let r := fun i a => (Y i : ℝ) ∈ intervalI N (2^a) ∧ P i ^ J i ∣ T * (2^a - 1)
  have hmap : ∀ i ∈ s, ∃ a ∈ D, r i a := by
    intro i hi
    obtain ⟨a, ha, hn, hr⟩ := (hc i hi).2
    exact ⟨a, exp_mem ha hn, hr⟩
  have hn : 0 < N := by omega
  have hz : (1 : ℝ) / 2 ≤ log N :=
    Collision.log2_half.trans (log_le_log (by norm_num) (by exact_mod_cast hN))
  have ht : 0 ≤ log (T : ℝ) := log_nonneg (by exact_mod_cast hT)
  refine le_trans (sum_cover s (fun i => log (P i : ℝ)) D r hmap (log T + log N) ?_) ?_
  · intro a ha u hus hr
    obtain ⟨ha', haN⟩ := mem_Icc.mp ha
    have ha2 : 2 ≤ 2^a := Nat.one_lt_pow (by omega) (by decide)
    have hpos : 0 < T * (2^a - 1) := Nat.mul_pos hT (by omega)
    refine le_trans (sum_distinct u P J hpos
      (fun i hi => (hc i (hus hi)).1.hp) (fun i hi => (hc i (hus hi)).1.hj)
      (fun i hi => (hr i hi).2) ?_) ?_
    · intro i hi k hk hp hj
      have hx := (hc i (hus hi)).1
      have hy := (hc k (hus hk)).1
      have hd := Nat.ordProj_dvd (Y k) (P k)
      have hh := hy.hr
      rw [← hp] at hd hh
      exact hu i (hus hi) k (hus hk) (eq_of_e1_in_IA ha2 (hr i hi).1 (hr k hk).1
        hx.hyN.le hy.hyN.le (Nat.ordProj_dvd _ _) hd hx.hr hh) hp hj rfl
    · have hA := (Nat.le_log_iff_pow_le (by decide : 1 < 2) hn.ne').mp haN
      have hB := Nat.mul_le_mul_left T (show 2^a - 1 ≤ N by omega)
      rw [← Real.log_mul (by positivity) (by positivity)]
      exact log_le_log (by positivity) (by exact_mod_cast hB)
  · have hd : (D.card : ℝ) ≤ 2 * log N := by
      simpa [D] using Collision.n_log_le hn
    have ht' : log (T : ℝ) + log N ≤ (2 * log T + 1) * log N := by
      nlinarith
    exact (mul_le_mul hd ht' (by linarith) (by linarith)).trans (by ring_nf; exact le_rfl)

private lemma sum_marker (hN : 2 ≤ N) (s : Finset ι) (Y P J : ι → ℕ)
    (hu : E1Unique s Y P J (fun _ => σ))
    (hc : ∀ i ∈ s, E1Step N (Y i) (P i) (J i) ∧ E1Marker N (Y i) (P i) (J i) σ) :
    ∑ i ∈ s, log (P i : ℝ) ≤ 44 * (log N)^2 := by
  let D := (Icc 1 (Nat.log 2 N)) ×ˢ (univ : Finset Bool)
  let f := fun x : ℕ × Bool => if x.2 then 2^x.1 + 1 else 2^x.1 - 1
  let R := (D.image f).filter (fun M => 2 ≤ M ∧ M ≤ N)
  let r := fun i M => E1At M (Y i) (P i) (J i) σ
  have hmap : ∀ i ∈ s, ∃ M ∈ R, r i M := by
    intro i hi
    obtain ⟨hx, a, M, ha, hn, hs, hMN, hm⟩ := hc i hi
    have hM : 2 ≤ M := hx.hp.two_le.trans (Nat.le_of_dvd (by omega) hm.1)
    refine ⟨M, mem_filter.mpr ⟨?_, hM, hMN⟩, hm⟩
    rcases hs with hs | hs
    · exact mem_image.mpr ⟨(a, false), mem_product.mpr ⟨exp_mem ha hn, mem_univ _⟩,
        by simp [f]; omega⟩
    · exact mem_image.mpr ⟨(a, true), mem_product.mpr ⟨exp_mem ha hn, mem_univ _⟩,
        by simp [f, hs]⟩
  refine le_trans (sum_cover s (fun i => log (P i : ℝ)) R r hmap (11 * log N) ?_) ?_
  · intro M hm u hus hr
    obtain ⟨_, hM, hMN⟩ := mem_filter.mp hm
    exact sum_at u Y P J hM hMN (unique_sub hu hus) fun i hi =>
      ⟨(hc i (hus hi)).1, hr i hi⟩
  · have hcard : R.card ≤ Nat.log 2 N * 2 := by
      have hd : R.card ≤ D.card := (card_filter_le _ _).trans card_image_le
      simpa [D] using hd
    have hd : (R.card : ℝ) ≤ (Nat.log 2 N : ℝ) * 2 := by exact_mod_cast hcard
    have hd' : (R.card : ℝ) ≤ 4 * log N := by linarith [Collision.n_log_le (show 0 < N by omega)]
    have hz : 0 ≤ log (N : ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
    exact (mul_le_mul_of_nonneg_right hd' (by positivity : 0 ≤ 11 * log N)).trans
      (by ring_nf; exact le_rfl)

private lemma sum_sign (hN : 2 ≤ N) (hT : 1 ≤ T) (s : Finset ι) (Y P J : ι → ℕ)
    (hu : E1Unique s Y P J (fun _ => σ))
    (hc : ∀ i ∈ s, E1Credit N T (Y i) (P i) (J i) σ) :
    ∑ i ∈ s, log (P i : ℝ) ≤ (4 * log T + 46) * (log N)^2 := by
  classical
  let r := fun i => E1Interval N T (Y i) (P i) (J i)
  let A := s.filter r
  let B := s.filter (fun i => ¬ r i)
  have ha := sum_interval hN hT A Y P J (unique_sub hu (filter_subset _ _)) (by
    intro i hi
    exact ⟨(hc i (mem_filter.mp hi).1).1, (mem_filter.mp hi).2⟩)
  have hb := sum_marker hN B Y P J (unique_sub hu (filter_subset _ _)) (by
    intro i hi
    obtain ⟨his, hnot⟩ := mem_filter.mp hi
    exact ⟨(hc i his).1, (hc i his).2.resolve_left hnot⟩)
  have hs : ∑ i ∈ s, log (P i : ℝ) = ∑ i ∈ A, log (P i : ℝ) + ∑ i ∈ B, log (P i : ℝ) :=
    (sum_filter_add_sum_filter_not _ _ _).symm
  linarith

end E1

/-- All prohibited or reduced original E1 signs, including the additional level.
No lower bound on the marker coefficient in terms of N is needed. -/
theorem e1_credit_sum_le {ι : Type*} {N T : ℕ} (hN : 2 ≤ N) (hT : 1 ≤ T)
    (s : Finset ι) (y p j : ι → ℕ) (σ : ι → Bool) (hu : E1Unique s y p j σ)
    (hc : ∀ i ∈ s, E1Credit N T (y i) (p i) (j i) (σ i)) :
    ∑ i ∈ s, log (p i : ℝ) / log N ≤ C_e1 T * log N := by
  have hz : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← div_eq_mul_inv, div_le_iff₀ hz]
  refine le_trans (E1.sum_fibers_const s (fun i => log (p i : ℝ)) σ univ
    (fun _ _ => mem_univ _) ((4 * log T + 46) * (log N)^2) ?_) ?_
  · intro b _
    apply E1.sum_sign (σ := b) hN hT _ y p j
    · intro i hi k hk hy hp hj _
      obtain ⟨his, hsi⟩ := mem_filter.mp hi
      obtain ⟨hks, hsk⟩ := mem_filter.mp hk
      exact hu i his k hks hy hp hj (hsi.trans hsk.symm)
    · intro i hi
      obtain ⟨his, hsi⟩ := mem_filter.mp hi
      rw [← hsi]
      exact hc i his
  · simp only [Finset.card_univ, Fintype.card_bool, Nat.cast_ofNat, C_e1]
    ring_nf
    exact le_rfl

/-- Convert the two actual marker reductions to credits. Only when the
extra base does not divide M do we use the trimmed interval condition (5),
and only at distance q. In this case the level is necessarily one. -/
theorem E1Credit.of_reduction {N T y p j a M z q : ℕ} {σ : Bool}
    (h : E1Step N y p j) (ha : 2 ≤ 2^a) (haN : 2^a ≤ N)
    (hs : M + 1 = 2^a ∨ M = 2^a + 1) (hm : M ≤ N)
    (hz : z = if σ then y + p^j else y - p^j) (hd : M ∣ z)
    (hr : p^j ∣ M ∨ (q.Prime ∧ p^j = q^(M.factorization q + 1) ∧
      (¬ q ∣ M → ∃ b : ℕ, 2 ≤ 2^b ∧ 2^b ≤ N ∧ q ∣ 2^b - 1 ∧
        (z : ℝ) - q ∈ intervalI N (2^b) ∧ (z : ℝ) + q ∈ intervalI N (2^b)))) :
    E1Credit N T y p j σ := by
  refine ⟨h, ?_⟩
  have hmk : p ∣ M → j ≤ M.factorization p + 1 → E1Marker N y p j σ := by
    intro hp hj
    refine ⟨a, M, ha, haN, hs, hm, hp, hj, ?_⟩
    rw [hz] at hd
    cases σ <;> exact hd
  rcases hr with hdiv | ⟨hq, he, ht⟩
  · have hM0 : M ≠ 0 := by omega
    exact Or.inr (hmk ((dvd_pow_self p h.hj.ne').trans hdiv)
      (((h.hp.pow_dvd_iff_le_factorization hM0).mp hdiv).trans (Nat.le_succ _)))
  · have hqp : p = q := by
      have hh : p ∣ q^(M.factorization q + 1) := he ▸ dvd_pow_self _ h.hj.ne'
      exact (Nat.prime_dvd_prime_iff_eq h.hp hq).mp (h.hp.dvd_of_dvd_pow hh)
    subst q
    have hj := Nat.pow_right_injective h.hp.one_lt he
    by_cases hp : p ∣ M
    · exact Or.inr (hmk hp hj.le)
    · obtain ⟨b, hb, hbN, hpb, hminus, hplus⟩ := ht hp
      rw [Nat.factorization_eq_zero_of_not_dvd hp, zero_add] at hj
      have hle := E1.step_le h
      rw [hj, pow_one] at hle hz
      rw [hj]
      left
      refine ⟨b, hb, hbN, ?_, by rw [pow_one]; exact dvd_mul_of_dvd_right hpb _⟩
      cases σ
      · simp only [Bool.false_eq_true, if_false] at hz
        rw [hz, Nat.cast_sub hle, sub_add_cancel] at hplus
        exact hplus
      · simp only [if_true] at hz
        rw [hz, Nat.cast_add, add_sub_cancel_right] at hminus
        exact hminus

#print axioms E1Credit.of_reduction
#print axioms C_e1_nonneg
#print axioms e1_credit_sum_le

end Erdos635
