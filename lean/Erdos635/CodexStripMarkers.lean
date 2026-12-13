import Erdos635.CodexStripLocal

/-! Marker credits for the strip, substitutions, and large primes. -/

namespace Erdos635

open Finset Real
open scoped ArithmeticFunction

variable {ι : Type*} {N t M : ℕ}

namespace Strip

private lemma three (a b c : ℕ) : ({a,b,c} : Finset ℕ).card ≤ 3 := by
  refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  simp

/-- At fixed step and slot only three different sender locations are possible. -/
private lemma by_slot (s : Finset ι) (y z d : ι → ℕ) (hu : Ordinary.Unique s y z d)
    {r : ℕ} (hc : ∀ i ∈ s, d i = r ∧ Contact (y i) (z i) r) :
    s.card ≤ 3 * (s.image z).card := by
  apply card_le_mul_card_image_of_maps_to (f := z) (fun i hi => mem_image_of_mem z hi)
  intro x _
  refine le_trans (card_le_card_of_injOn y ?_ ?_) (three (x-r) (x+r) (x+3*r))
  · intro i hi
    obtain ⟨his, he⟩ := mem_filter.mp hi
    have h := (hc i his).2
    rw [he] at h
    simp only [mem_coe, mem_insert, mem_singleton]
    unfold Contact at h
    omega
  · intro i hi k hk he
    obtain ⟨his, hzi⟩ := mem_filter.mp hi
    obtain ⟨hks, hzk⟩ := mem_filter.mp hk
    exact hu i his k hks he (hzi.trans hzk.symm) ((hc i his).1.trans (hc k hks).1.symm)

/-- Under a common distance bound R*M, slots are multiples of M in a
window of length (R+4)M. This covers both small strip steps and large primes. -/
private lemma near_card (s : Finset ι) (y z d : ι → ℕ) (hu : Ordinary.Unique s y z d)
    (hM : 2 ≤ M) {r : ℕ} (hr : r ∣ M) {R : ℝ} (hR : 0 ≤ R)
    (hc : ∀ i ∈ s, d i = r ∧ Contact (y i) (z i) r ∧ M ∣ z i ∧ y i ≤ N ∧
      ((N - y i : ℕ) : ℝ) < R * M) :
    (s.card : ℝ) ≤ 3 * (R + 5) := by
  have hm : 0 < (M : ℝ) := by positivity
  have hz : ∀ x ∈ s.image z, (N : ℝ) - (R + 3) * M < x ∧ (x : ℝ) ≤ N + (M : ℝ) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨_, h, _, hy, hdist⟩ := hc i hi
    have hle := Nat.le_of_dvd (show 0 < M by omega) hr
    have hlo : (y i : ℝ) ≤ z i + 3*(M : ℝ) := by
      exact_mod_cast (show y i ≤ z i + 3*M by unfold Contact at h; omega)
    rw [Nat.cast_sub hy] at hdist
    exact ⟨by linarith, by exact_mod_cast (show z i ≤ N + M by unfold Contact at h; omega)⟩
  have hcount := card_mul_in_Ioc_le (S := s.image z) (m := M) (by omega)
    (by nlinarith) hz (by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      exact (hc i hi).2.2.1)
  have he : ((N : ℝ) + M - (N - (R + 3)*M)) / M = R + 4 := by field_simp; ring
  rw [he] at hcount
  have hcard : (s.card : ℝ) ≤ 3 * ((s.image z).card : ℝ) := by
    exact_mod_cast by_slot s y z d hu (r := r) (fun i hi => ⟨(hc i hi).1, (hc i hi).2.1⟩)
  linarith

lemma near_sum (hN : 2 ≤ N) (s : Finset ι) (y z d : ι → ℕ) (hu : Ordinary.Unique s y z d)
    {R : ℝ} (hR : 0 ≤ R)
    (hc : ∀ i ∈ s, ∃ M : ℕ, Ordinary.labelM N M ∧ M ≤ N ∧ d i ∣ M ∧
      Contact (y i) (z i) (d i) ∧ M ∣ z i ∧ y i ≤ N ∧ ((N - y i : ℕ) : ℝ) < R * M) :
    ∑ i ∈ s, Λ (d i) / log N ≤ 12 * (R + 5) * log N := by
  classical
  choose! f hf using hc
  rw [show (12 : ℝ) * (R + 5) = 4 * (3 * (R + 5)) by ring]
  apply sum_labels hN s f d _ (by positivity) (fun i hi => (hf i hi).1)
  intro m hm
  obtain ⟨k, hk, rfl⟩ := mem_image.mp hm
  have hM := (hf k hk).1.1
  have hle : log (f k : ℝ) ≤ log N :=
    log_le_log (by positivity) (by exact_mod_cast (hf k hk).2.1)
  refine le_trans (sum_divisors _ d (f k) (3 * (R + 5)) (by omega) ?_ ?_)
    (mul_le_mul_of_nonneg_left hle (by positivity))
  · intro i hi
    obtain ⟨his, he⟩ := mem_filter.mp hi
    rw [← he]
    exact (hf i his).2.2.1
  · intro r hr
    apply near_card _ y z d (hu.sub ((filter_subset _ _).trans (filter_subset _ _))) hM
      (Nat.mem_divisors.mp hr).1 hR
    intro i hi
    obtain ⟨hit, he⟩ := mem_filter.mp hi
    obtain ⟨his, hfi⟩ := mem_filter.mp hit
    refine ⟨he, ?_⟩
    rw [← he, ← hfi]
    exact (hf i his).2.2.2

private lemma last_card (s : Finset ι) (y z d : ι → ℕ) (hu : Ordinary.Unique s y z d)
    {r : ℕ} (hc : ∀ i ∈ s, d i = r ∧ y i ≤ N ∧ N - y i < r ∧ r ∣ y i ∧
      Contact (y i) (z i) r) : s.card ≤ 3 := by
  rcases s.eq_empty_or_nonempty with h | ⟨i₀, hi₀⟩
  · simp [h]
  obtain ⟨_, hn, hr, hd, _⟩ := hc i₀ hi₀
  have he : ∀ i ∈ s, y i = y i₀ := by
    intro i hi
    obtain ⟨_, hn', hr', hd', _⟩ := hc i hi
    exact eq_of_dvd_and_near_top hn' hn hr' hr hd' hd
  refine le_trans (card_le_card_of_injOn z ?_ ?_) (three (y i₀ + r) (y i₀ - r) (y i₀ - 3*r))
  · intro i hi
    have h := (hc i hi).2.2.2.2
    rw [he i hi] at h
    simp only [mem_coe, mem_insert, mem_singleton]
    unfold Contact at h
    omega
  · intro i hi k hk hz
    exact hu i hi k hk ((he i hi).trans (he k hk).symm) hz ((hc i hi).1.trans (hc k hk).1.symm)

private lemma last_coeff (s : Finset ι) (y z d j : ι → ℕ) (hu : Ordinary.Unique s y z d)
    (hM : 2 ≤ M) (hMN : M ≤ N) (e : Bool)
    (hc : ∀ i ∈ s, j i ∣ M ∧ d i = Ordinary.step M (j i) e ∧ y i ≤ N ∧
      N - y i < d i ∧ d i ∣ y i ∧ Contact (y i) (z i) (d i)) :
    ∑ i ∈ s, Λ (d i) ≤ 3 * log N := by
  have hle : log (M : ℝ) ≤ log N := log_le_log (by positivity) (by exact_mod_cast hMN)
  calc
    _ = ∑ i ∈ s, Λ (j i) := by
      refine sum_congr rfl fun i hi => ?_
      rw [(hc i hi).2.1]
      cases e
      · rfl
      · exact ArithmeticFunction.vonMangoldt_apply_pow (Nat.succ_ne_zero _)
    _ ≤ 3 * log M := by
      apply sum_divisors s j M 3 (by omega) (fun i hi => (hc i hi).1)
      intro r _
      have h := last_card (N := N) (r := Ordinary.step M r e) _ y z d
        (hu.sub (filter_subset (fun i => j i = r) s)) (by
          intro i hi
          obtain ⟨his, hj⟩ := mem_filter.mp hi
          obtain ⟨_, hd, hrest⟩ := hc i his
          rw [hj] at hd
          rw [← hd]
          exact ⟨rfl, hrest⟩)
      exact_mod_cast h
    _ ≤ _ := by linarith

end Strip

/-- All reduced strip signs at distance at most P, including y-3d. -/
theorem strip_small_step_marker_sum (hN : N₀_val t ≤ N)
    (s : Finset ι) (y z d : ι → ℕ) (hu : Ordinary.Unique s y z d)
    (hc : ∀ i ∈ s, Strip.Small t N (y i) (z i) (d i)) :
    ∑ i ∈ s, Λ (d i) / log N ≤ C_strip_small t * log N := by
  apply Strip.near_sum (Strip.N_two hN) s y z d hu (Strip.width_pos t).le
  intro i hi
  obtain ⟨hy, hr, hd, hct, m, u, hm, hmn, hdv, hz, hup⟩ := hc i hi
  have hl := (Strip.near_top hy hr hd hct).1
  rw [hz, Nat.cast_mul] at hl
  have hM := hm.1
  have hmp := mul_le_mul_of_nonneg_left hup (Nat.cast_nonneg (α := ℝ) m)
  have hP := P_lt_N_div_ten hN
  have hw : P_val t N ≤ Strip.width t * m := Strip.width_bound hN (by linarith)
  exact ⟨m, hm, hmn, hdv, hct, ⟨u, hz⟩, hy, hr.trans_le hw⟩

/-- The large-prime reduction condition r_y < p < exp(a/2) M enters
only through the resulting upper bound for r_y. -/
theorem lp_q1_marker_sum (hN : 2 ≤ N)
    (s : Finset ι) (y z d : ι → ℕ) (hu : Ordinary.Unique s y z d)
    (hc : ∀ i ∈ s, Strip.Large t N (y i) (z i) (d i)) :
    ∑ i ∈ s, Λ (d i) / log N ≤ C_lp_q1 t * log N := by
  apply Strip.near_sum hN s y z d hu (exp_pos (a_val t / 2)).le
  intro i hi
  obtain ⟨hy, hct, m, hm, hmn, hd, hz, hr⟩ := hc i hi
  exact ⟨m, hm, hmn, hd, hct, hz, hy, hr⟩

/-- Main and extra levels above the residual. Each level determines the
last multiple and permits at most three slots. -/
theorem last_multiple_marker_sum (hN : 2 ≤ N)
    (s : Finset ι) (y z d : ι → ℕ) (hu : Ordinary.Unique s y z d)
    (hc : ∀ i ∈ s, Strip.Last N (y i) (z i) (d i)) :
    ∑ i ∈ s, Λ (d i) / log N ≤ 24 * log N := by
  classical
  have hh : ∀ i ∈ s, ∃ (m r : ℕ) (e : Bool), Ordinary.labelM N m ∧ m ≤ N ∧ r ∣ m ∧
      d i = Ordinary.step m r e := by
    intro i hi
    obtain ⟨_, _, _, _, m, hm, hmn, hd | ⟨q, hq, he⟩⟩ := hc i hi
    · exact ⟨m, d i, false, hm, hmn, hd, rfl⟩
    · exact ⟨m, q, true, hm, hmn, hq, he⟩
  choose! f j e hf using hh
  rw [show (24 : ℝ) = 4 * 6 by norm_num]
  apply Strip.sum_labels hN s f d _ (by norm_num) (fun i hi => (hf i hi).1)
  intro m hm
  obtain ⟨k, hk, rfl⟩ := mem_image.mp hm
  rw [show (6 : ℝ) * log N = (univ : Finset Bool).card * (3 * log N) by simp; ring]
  apply E1.sum_fibers_const _ (fun i => Λ (d i)) e univ (fun _ _ => mem_univ _)
  intro b _
  apply Strip.last_coeff _ y z d j (hu.sub ((filter_subset _ _).trans (filter_subset _ _)))
    (hf k hk).1.1 (hf k hk).2.1 b
  intro i hi
  obtain ⟨hit, he⟩ := mem_filter.mp hi
  obtain ⟨his, hfi⟩ := mem_filter.mp hit
  obtain ⟨hy, hr, hd, hct, _⟩ := hc i his
  rw [← hfi, ← he]
  exact ⟨(hf i his).2.2.1, (hf i his).2.2.2, hy, hr, hd, hct⟩

#print axioms strip_small_step_marker_sum
#print axioms lp_q1_marker_sum
#print axioms last_multiple_marker_sum

end Erdos635
