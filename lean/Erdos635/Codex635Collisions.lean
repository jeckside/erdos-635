import Erdos635.CodexHitCount
import Erdos635.CodexCollisionLog

/-! Sum of discarded supplements at shared dyadic markers for Erdős problem 635.
The proof uses the square-root split in Section 4 of codex_635_collisions.md. -/

namespace Erdos635.Collision
open Real Finset

variable {ι : Type*} {N V : ℕ}

theorem UniqueHits.subset {s t : Finset ι} {f : ι → Hit N V}
    (hu : UniqueHits s f) (ht : t ⊆ s) : UniqueHits t f :=
  fun i hi j hj => hu i (ht hi) j (ht hj)

private theorem sum_levels (s : Finset ι) (d : ι → ℕ) (w : ι → ℝ)
    (n : ℕ) (C : ℝ) (hd : ∀ i ∈ s, d i ∈ Icc 1 n)
    (hs : ∀ j ∈ Icc 1 n, (∑ i ∈ s with d i = j, w i) ≤ C) :
    (∑ i ∈ s, w i) ≤ (n : ℝ) * C := by
  rw [← sum_fiberwise_of_maps_to hd w]
  apply le_trans (sum_le_card_nsmul _ _ _ hs)
  simp [nsmul_eq_mul]

private theorem count_fixed_b (s : Finset ι) (f : ι → Hit N V)
    (hu : UniqueHits s f) (b A : ℕ) (ha : ∀ i ∈ s, (f i).b = b → (f i).a ≤ A) :
    (s.filter (fun i => (f i).b = b)).card ≤ hitBound V * A := by
  have hc : (Icc 1 A).card = A := by simp
  rw [← hc] -- rewrite also changes A only on the right
  apply card_le_mul_card_image_of_maps_to (f := fun i => (f i).a)
  · intro i hi
    obtain ⟨hi', he⟩ := mem_filter.mp hi
    exact mem_Icc.mpr ⟨(f i).hb.trans_le (f i).hab, ha i hi' he⟩
  · intro a _
    refine le_trans (card_le_card ?_) (count_hits_ab s f hu a b)
    intro i hi
    obtain ⟨hi', he⟩ := mem_filter.mp hi
    obtain ⟨hi'', he'⟩ := mem_filter.mp hi'
    exact mem_filter.mpr ⟨hi'', he, he'⟩

private theorem sum_q_one (s : Finset ι) (f : ι → Hit N V) (w : ι → ℝ)
    {c : ℝ} (hc : 0 ≤ c) (hu : UniqueHits s f)
    (hw : ∀ i ∈ s, (f i).Pays c (w i)) (hp : ∀ i ∈ s, (f i).q = 1) :
    (∑ i ∈ s, w i) ≤ (Nat.log 2 N : ℝ) * (hitBound V * ((V : ℝ) + 4) * (2 * (c + 2))) := by
  apply sum_levels s (fun i => (f i).b) w _ _ (fun i _ => mem_Icc.mpr ⟨(f i).hb, (f i).hb_le⟩)
  intro b hb
  have hb' : (0 : ℝ) < b := by exact_mod_cast (mem_Icc.mp hb).1
  let t := s.filter (fun i => (f i).b = b)
  have hc1 : t.card ≤ hitBound V * ((V + 4) * b) := by
    apply count_fixed_b s f hu
    intro i hi he
    rw [← he]
    exact (f i).small_q_exponents (hp i hi)
  have hcard : (t.card : ℝ) ≤ hitBound V * (((V : ℝ) + 4) * b) := by exact_mod_cast hc1
  apply le_of_mul_le_mul_right _ hb'
  rw [sum_mul]
  calc
    _ ≤ t.card • (2 * (c + 2)) := by
      apply sum_le_card_nsmul
      intro i hi
      obtain ⟨hi', he⟩ := mem_filter.mp hi
      rw [← he]
      exact (f i).small_q_cost (hw i hi') (hp i hi')
    _ ≤ _ := by
      rw [nsmul_eq_mul]
      linarith [mul_le_mul_of_nonneg_right hcard (show 0 ≤ 2*(c+2) by positivity)]

private theorem sum_bounded (s : Finset ι) (f : ι → Hit N V) (w : ι → ℝ)
    {c : ℝ} (hc : 0 ≤ c) (hu : UniqueHits s f)
    (hw : ∀ i ∈ s, (f i).Pays c (w i)) (hp : ∀ i ∈ s, (f i).q ≠ 1)
    (hm : ∀ i ∈ s, (f i).q ≤ (f i).m) :
    (∑ i ∈ s, w i * (Nat.log 2 N : ℝ)) ≤
      (Nat.log 2 N : ℝ) * (hitBound V * (Nat.log 2 N : ℝ) * (4 * (c + 2))) := by
  apply sum_levels s (fun i => (f i).b) _ _ _ (fun i _ => mem_Icc.mpr ⟨(f i).hb, (f i).hb_le⟩)
  intro b _
  let t := s.filter (fun i => (f i).b = b)
  have hc1 : t.card ≤ hitBound V * Nat.log 2 N :=
    count_fixed_b s f hu b _ (fun i _ _ => Nat.le_log_of_pow_le (by decide) (f i).haN)
  have hcard : (t.card : ℝ) ≤ (hitBound V : ℝ) * Nat.log 2 N := by exact_mod_cast hc1
  refine le_trans (sum_le_card_nsmul t _ (4 * (c + 2)) ?_) ?_
  · intro i hi
    have hi' := (mem_filter.mp hi).1
    exact (f i).pay_bounded (hw i hi') (hp i hi') (hm i hi')
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard (by positivity)


/-- A witness to the spacing estimate, with the same larger coefficient and prime. -/
def Later (x y : Hit N V) : Prop :=
  x.a = y.a ∧ x.K = y.K ∧ x.q = y.q ∧ x.b < y.b

private theorem peak_card (s : Finset ι) (f : ι → Hit N V)
    (hu : UniqueHits s f) (htop : ∀ i ∈ s, ∀ j ∈ s, ¬ Later (f i) (f j))
    (a p : ℕ) :
    ((s.filter (fun i => (f i).a = a)).filter (fun i => (f i).q = p)).card ≤ hitBound V * 2 := by
  let t := (s.filter (fun i => (f i).a = a)).filter (fun i => (f i).q = p)
  have ht : ∀ i ∈ t, i ∈ s ∧ (f i).a = a ∧ (f i).q = p := by
    intro i hi
    obtain ⟨hi', he⟩ := mem_filter.mp hi
    exact ⟨(mem_filter.mp hi').1, (mem_filter.mp hi').2, he⟩
  let ks : Finset ℕ := {2^a - 1, 2^a + 1}
  have hk : ks.card ≤ 2 := (card_insert_le _ _).trans (by simp)
  refine le_trans ?_ (Nat.mul_le_mul_left (hitBound V) hk)
  apply card_le_mul_card_image_of_maps_to (f := fun i => (f i).K)
  · intro i hi
    obtain ⟨_, hai, _⟩ := ht i hi
    have hc := (f i).hK
    rw [hai] at hc
    simp only [ks, mem_insert, mem_singleton]
    unfold MarkerCoeff at hc
    omega
  · intro k _
    let r := t.filter (fun i => (f i).K = k)
    rcases r.eq_empty_or_nonempty with h | h
    · change r.card ≤ _
      simp [h]
    obtain ⟨j, hj⟩ := h
    obtain ⟨hj', hkj⟩ := mem_filter.mp hj
    obtain ⟨hjs, haj, hpj⟩ := ht j hj'
    refine le_trans (card_le_card ?_) (count_hits_ab s f hu a (f j).b)
    intro i hi
    obtain ⟨hi', hki⟩ := mem_filter.mp hi
    obtain ⟨his, hai, hpi⟩ := ht i hi'
    refine mem_filter.mpr ⟨his, hai, ?_⟩
    rcases lt_trichotomy (f i).b (f j).b with hlt | heq | hgt
    · exact (htop i his j hjs
        ⟨hai.trans haj.symm, hki.trans hkj.symm, hpi.trans hpj.symm, hlt⟩).elim
    · exact heq
    · exact (htop j hjs i his
        ⟨haj.trans hai.symm, hkj.trans hki.symm, hpj.trans hpi.symm, hgt⟩).elim

private theorem sum_peaks (s : Finset ι) (f : ι → Hit N V) (w : ι → ℝ)
    {c : ℝ} (hc : 0 ≤ c) (hu : UniqueHits s f)
    (hw : ∀ i ∈ s, (f i).Pays c (w i)) (hp : ∀ i ∈ s, (f i).q ≠ 1)
    (hm : ∀ i ∈ s, (f i).m < (f i).q)
    (htop : ∀ i ∈ s, ∀ j ∈ s, ¬ Later (f i) (f j)) :
    (∑ i ∈ s, w i * (Nat.log 2 N : ℝ)) ≤
      (Nat.log 2 N : ℝ) * ((hitBound V : ℝ) * 2 * (8*c+20) * (2 * Nat.log 2 N)) := by
  apply sum_levels s (fun i => (f i).a) _ _ _ (fun i _ =>
    mem_Icc.mpr ⟨(f i).hb.trans_le (f i).hab, Nat.le_log_of_pow_le (by decide) (f i).haN⟩)
  intro a _
  let t := s.filter (fun i => (f i).a = a)
  let Q := t.image (fun i => (f i).q)
  let D := (hitBound V : ℝ) * 2 * (8*c+20)
  have hD : 0 ≤ D := by unfold D; positivity
  have ht : ∀ i ∈ t, (f i).q ∈ Q := fun i hi => mem_image_of_mem _ hi
  rw [← sum_fiberwise_of_maps_to ht]
  calc
    _ ≤ ∑ p ∈ Q, D * log (p : ℝ) := by
      apply sum_le_sum
      intro p hp'
      let r := t.filter (fun i => (f i).q = p)
      have hc1 : (r.card : ℝ) ≤ (hitBound V : ℝ) * 2 := by
        exact_mod_cast peak_card s f hu htop a p
      have hp1 : (1 : ℝ) ≤ p := by
        obtain ⟨i, _, rfl⟩ := mem_image.mp hp'
        exact_mod_cast (f i).hqpos
      refine le_trans (sum_le_card_nsmul r _ ((8*c+20) * log (p : ℝ)) ?_) ?_
      · intro i hi
        obtain ⟨hi', hpi⟩ := mem_filter.mp hi
        have his := (mem_filter.mp hi').1
        rw [← hpi]
        exact (f i).pay_prime hc (hw i his) (hp i his)
      · rw [nsmul_eq_mul]
        unfold D
        rw [mul_assoc ((hitBound V : ℝ) * 2)]
        exact mul_le_mul_of_nonneg_right hc1 (mul_nonneg (by positivity) (log_nonneg hp1))
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (Hit.prime_budget s f hp hm a) hD

noncomputable def hitScale (c : ℝ) (V : ℕ) : ℝ := 4*c + 2*V + 200

private theorem sum_with_later (s : Finset ι) (f : ι → Hit N V) (w : ι → ℝ)
    {c : ℝ} (hc : 0 ≤ c) (hu : UniqueHits s f)
    (hw : ∀ i ∈ s, (f i).Pays c (w i)) (hp : ∀ i ∈ s, (f i).q ≠ 1)
    (hm : ∀ i ∈ s, (f i).m < (f i).q)
    (hl : ∀ i ∈ s, ∃ y : Hit N V, Later (f i) y) :
    (∑ i ∈ s, w i * (Nat.log 2 N : ℝ)) ≤
      2 * hitScale c V * hitBound V * (3 * hitScale c V + 1) * (Nat.log 2 N : ℝ)^2 := by
  have hk : 0 ≤ hitScale c V := by unfold hitScale; positivity
  apply sum_collision_cost s (fun i => (f i).a) (fun i => (f i).b)
    (fun i => Nat.gcd (f i).a (f i).b) (fun i => (f i).q) (fun p => log (p : ℝ)) _
    (Nat.log 2 N) (hitBound V) (center := log (N : ℝ) / (2 * log 2)) hk
  · intro i _
    exact ⟨(f i).hb.trans_le (f i).hab, Nat.le_log_of_pow_le (by decide) (f i).haN,
      Nat.gcd_pos_of_pos_right _ (f i).hb, Nat.gcd_dvd_left _ _, Nat.gcd_dvd_right _ _⟩
  · intro i hi
    exact le_trans ((f i).place (hp i hi))
      (mul_le_mul_of_nonneg_right (by unfold hitScale; linarith)
        (log_nonneg (by exact_mod_cast (f i).hqpos)))
  · intro i _
    exact log_nonneg (by exact_mod_cast (f i).hqpos)
  · intro u
    exact le_trans (Hit.prime_budget s f hp hm u)
      (mul_le_mul_of_nonneg_right (by unfold hitScale; linarith [Nat.cast_nonneg (α := ℝ) V])
        (Nat.cast_nonneg _))
  · exact count_hits_ab s f hu
  · intro u d j
    by_cases hj : j = 1
    · have h0 : (s.filter (fun i => (f i).a = u ∧ Nat.gcd (f i).a (f i).b = d ∧
          (f i).q = j)) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro i hi
        have h := mem_filter.mp hi
        exact hp i h.1 (h.2.2.2.trans hj)
      rw [h0, card_empty]
      exact Nat.zero_le _
    · exact count_hits_agq s f hu u d j hj
  · intro i hi
    obtain ⟨y, ha, hK, hq, hb⟩ := hl i hi
    have he := hit_spacing (f i) y ha hK hq (hp i hi) hb
    exact le_trans ((f i).pay_smaller hc (hw i hi) (hp i hi) hb.le he)
      (mul_le_mul_of_nonneg_right (by unfold hitScale; linarith [Nat.cast_nonneg (α := ℝ) V])
        (Nat.cast_nonneg _))


/-- Explicit constant for the logarithmic error in the collision lemma. -/
noncomputable def C_hit (c : ℝ) (V : ℕ) : ℝ :=
  2 * (hitBound V * ((V : ℝ) + 4) * (2 * (c + 2)) +
       hitBound V * (4 * (c + 2)) +
       (hitBound V : ℝ) * 2 * (8*c+20) * 2 +
       2 * hitScale c V * hitBound V * (3 * hitScale c V + 1))

theorem C_hit_nonneg {c : ℝ} (hc : 0 ≤ c) (V : ℕ) : 0 ≤ C_hit c V := by
  unfold C_hit hitScale
  positivity

/-- Each item in s represents a removed marker. The cost is its supplement.
The larger coefficient and the larger owner's odd part do not otherwise
enter the hypotheses. A prime label 1 denotes an uncorrected supplement. -/
theorem collision_sum_bound (s : Finset ι) (f : ι → Hit N V) (w : ι → ℝ)
    (c : ℝ) (hN : 2 ≤ N) (hc : 0 ≤ c)
    (hu : UniqueHits s f) (hw : ∀ i ∈ s, (f i).Pays c (w i)) :
    (∑ i ∈ s, w i) ≤ C_hit c V * Real.log (N : ℝ) := by
  classical
  let n := Nat.log 2 N
  let r := s.filter (fun i => (f i).q = 1)
  let t := s.filter (fun i => (f i).q ≠ 1)
  let u := t.filter (fun i => (f i).q ≤ (f i).m)
  let v := t.filter (fun i => ¬ (f i).q ≤ (f i).m)
  let P := fun i => ∃ j ∈ v, Later (f i) (f j)
  let l := v.filter P
  let k := v.filter (fun i => ¬ P i)
  have hrs : r ⊆ s := filter_subset _ _
  have hts : t ⊆ s := filter_subset _ _
  have hus : u ⊆ s := (filter_subset _ t).trans hts
  have hvs : v ⊆ s := (filter_subset _ t).trans hts
  have hkv : k ⊆ v := filter_subset _ _
  have hlv : l ⊆ v := filter_subset _ _
  have hks : k ⊆ s := hkv.trans hvs
  have hls : l ⊆ s := hlv.trans hvs
  have ht : ∀ i ∈ t, (f i).q ≠ 1 := fun i hi => (mem_filter.mp hi).2
  have hv : ∀ i ∈ v, (f i).m < (f i).q := fun i hi => lt_of_not_ge (mem_filter.mp hi).2
  have hvp : ∀ i ∈ v, (f i).q ≠ 1 := fun i hi => ht i (mem_filter.mp hi).1
  have h₁ := sum_q_one r f w hc (hu.subset hrs) (fun i hi => hw i (hrs hi))
    (fun i hi => (mem_filter.mp hi).2)
  have h₂ := sum_bounded u f w hc (hu.subset hus) (fun i hi => hw i (hus hi))
    (fun i hi => ht i (mem_filter.mp hi).1) (fun i hi => (mem_filter.mp hi).2)
  have h₃ := sum_peaks k f w hc (hu.subset hks) (fun i hi => hw i (hks hi))
    (fun i hi => hvp i (hkv hi)) (fun i hi => hv i (hkv hi))
    (fun i hi j hj h => (mem_filter.mp hi).2 ⟨j, hkv hj, h⟩)
  have h₄ := sum_with_later l f w hc (hu.subset hls) (fun i hi => hw i (hls hi))
    (fun i hi => hvp i (hlv hi)) (fun i hi => hv i (hlv hi)) (by
      intro i hi
      obtain ⟨j, _, hj⟩ := (mem_filter.mp hi).2
      exact ⟨f j, hj⟩)
  have hs : ∑ i ∈ s, w i = (∑ i ∈ r, w i) + (∑ i ∈ t, w i) :=
    (sum_filter_add_sum_filter_not s (fun i => (f i).q = 1) w).symm
  have ht' : ∑ i ∈ t, w i = (∑ i ∈ u, w i) + (∑ i ∈ v, w i) :=
    (sum_filter_add_sum_filter_not t (fun i => (f i).q ≤ (f i).m) w).symm
  have hv' : ∑ i ∈ v, w i = (∑ i ∈ l, w i) + (∑ i ∈ k, w i) :=
    (sum_filter_add_sum_filter_not v P w).symm
  rw [← sum_mul] at h₂ h₃ h₄
  have hn : (0 : ℝ) < n := by
    have h : 1 ≤ n := Nat.le_log_of_pow_le (by decide) (by simpa using hN)
    exact_mod_cast h
  have hm : (∑ i ∈ s, w i) ≤ C_hit c V / 2 * n := by
    apply le_of_mul_le_mul_right _ hn
    rw [hs, ht', hv']
    have h₁' := mul_le_mul_of_nonneg_right h₁ hn.le
    unfold C_hit n at *
    linarith only [h₁', h₂, h₃, h₄]
  refine hm.trans ?_
  have hN' : 0 < N := by omega
  have h := mul_le_mul_of_nonneg_left (n_log_le hN') (C_hit_nonneg hc V)
  unfold n
  linarith

#print axioms UniqueHits.subset
#print axioms C_hit_nonneg
#print axioms collision_sum_bound

end Erdos635.Collision
