import Erdos635.CodexStripLocal

/-! Charges for prohibited downward substitutions in the strip. -/

namespace Erdos635

open Finset Real
open scoped ArithmeticFunction

variable {ι : Type*} {N t B : ℕ}

namespace Strip

private lemma prohibited_coeff (ht : 2 ≤ t) (hN : N₀_val t ≤ N)
    (s : Finset ι) (y z d : ι → ℕ) (hu : Ordinary.Unique s y z d)
    (hB : 2 ≤ B) (hBN : B ≤ N)
    (hc : ∀ i ∈ s, y i = z i + 3*d i ∧ d i ∣ T_val t * (B - 1) ∧ B - 1 ∣ z i ∧
      (N : ℝ) - 4 * P_val t N < z i ∧ z i ≤ N ∧ (z i : ℝ) ∈ intervalI N B) :
    ∑ i ∈ s, Λ (d i) ≤ (4 * width t + 1) * ((2 * log (T_val t : ℝ) + 1) * log N) := by
  have hb : 0 < B - 1 := by omega
  have hbr : 0 < ((B - 1 : ℕ) : ℝ) := by positivity
  have ht' := T_val_pos ht
  have hP := P_pos hN
  have hw := width_pos t
  have hZ : (1 : ℝ) / 2 ≤ log N :=
    Collision.log2_half.trans (log_le_log (by norm_num) (by exact_mod_cast N_two hN))
  have hT : 0 ≤ log (T_val t : ℝ) := log_nonneg (by exact_mod_cast ht')
  have hlog : log ((T_val t * (B - 1) : ℕ) : ℝ) ≤
      (2 * log (T_val t : ℝ) + 1) * log N := by
    rw [Nat.cast_mul, log_mul (by positivity) hbr.ne']
    have hle : log ((B - 1 : ℕ) : ℝ) ≤ log N :=
      log_le_log hbr (by exact_mod_cast (show B - 1 ≤ N by omega))
    nlinarith
  refine le_trans (sum_divisors s d _ (4 * width t + 1) (Nat.mul_pos ht' hb)
    (fun i hi => (hc i hi).2.1) ?_) (mul_le_mul_of_nonneg_left hlog (by positivity))
  intro r _
  let U := s.filter (fun i => d i = r)
  have hus : U ⊆ s := filter_subset _ _
  have hinj : Set.InjOn z U := by
    intro i hi k hk he
    have hd := (mem_filter.mp hi).2.trans (mem_filter.mp hk).2.symm
    exact hu i (hus hi) k (hus hk) (by rw [(hc i (hus hi)).1, (hc k (hus hk)).1, he, hd]) he hd
  change (U.card : ℝ) ≤ _
  rcases U.eq_empty_or_nonempty with h | ⟨i₀, hi₀⟩
  · rw [h, card_empty, Nat.cast_zero]; positivity
  obtain ⟨_, _, _, hlo, _, hi⟩ := hc i₀ (hus hi₀)
  have htop : (z i₀ : ℝ) * B ≤ ((B : ℝ) - 1) * N := by
    have h := hi.2
    rw [div_mul_eq_mul_div] at h
    exact (le_div_iff₀ (by positivity)).mp h
  have hwidth : P_val t N ≤ width t * ((B - 1 : ℕ) : ℝ) := by
    apply width_bound hN
    rw [Nat.cast_sub (by omega : 1 ≤ B), Nat.cast_one]
    have hb2 : (2 : ℝ) ≤ B := by exact_mod_cast hB
    nlinarith [mul_lt_mul_of_pos_right hlo (by positivity : 0 < (B : ℝ))]
  rw [← card_image_of_injOn hinj]
  have hbound := card_mul_in_Ioc_le (S := U.image z) (m := B - 1)
    (a := (N : ℝ) - 4 * P_val t N) (b := N) hb (by linarith) (by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      obtain ⟨_, _, _, h1, h2, _⟩ := hc i (hus hi)
      exact ⟨h1, by exact_mod_cast h2⟩) (by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      exact (hc i (hus hi)).2.2.1)
  refine hbound.trans ?_
  gcongr
  rw [div_le_iff₀ hbr]
  linarith

end Strip

/-- Prohibited y-3d replacements of strip senders. -/
theorem strip_prohibited_subst_sum {S : Finset ℕ}
    (ht : 2 ≤ t) (hN : N₀_val t ≤ N) (hS : IsEvenIndep t N S)
    (s : Finset ι) (y z d : ι → ℕ) (hu : Ordinary.Unique s y z d)
    (hc : ∀ i ∈ s, Strip.Prohibited t N S (y i) (z i) (d i)) :
    ∑ i ∈ s, Λ (d i) / log N ≤ C_strip_prohibited t * log N := by
  classical
  have hx : ∀ i ∈ s, ∃ x, isReservedBy t N S (z i) x ∧ d i ∣ T_val t * (twoPart x - 1) :=
    fun i hi => (hc i hi).2.2.2.2
  choose! X hX using hx
  let f := fun i => twoPart (X i)
  have hX' : ∀ i ∈ s, 0 < X i ∧ X i ≤ N ∧ 2 ≤ twoPart (X i) := by
    intro i hi
    have hmem := (hX i hi).1.1
    have hn := mem_Icc.mp (hS.1.1 hmem)
    exact ⟨hn.1, hn.2, twoPart_ge_two_of_even hn.1 (hS.2 _ hmem)⟩
  have hcount := Strip.dyadic_card s X hX'
  have hc' : ((s.image f).card : ℝ) ≤ 2 * log N :=
    le_trans (by exact_mod_cast hcount) (Collision.n_log_le (by have := Strip.N_two hN; omega))
  let L := (4 * Strip.width t + 1) * ((2 * log (T_val t : ℝ) + 1) * log N)
  have hh : ∀ b ∈ s.image f, ∑ i ∈ s with f i = b, Λ (d i) ≤ L := by
    intro b hb
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hb
    obtain ⟨hk0, hkn, hkb⟩ := hX' k hk
    have hbN : f k ≤ N := (Nat.le_of_dvd hk0 (twoPart_dvd _)).trans hkn
    apply Strip.prohibited_coeff ht hN _ y z d (hu.sub (filter_subset _ _)) hkb hbN
    intro i hi
    obtain ⟨his, he⟩ := mem_filter.mp hi
    obtain ⟨hy, hr, hd, heq, _⟩ := hc i his
    obtain ⟨⟨hxS, hres, hz⟩, hdiv⟩ := hX i his
    obtain ⟨hx0, hxn, _⟩ := hX' i his
    have hiA := (resSlot_props ht hN hx0 hxn (hS.2 _ hxS) hres.1).1
    have hlo := (Strip.near_top hy hr hd (Or.inr (Or.inr heq))).1
    change twoPart (X i) = twoPart (X k) at he
    rw [← he]
    exact ⟨heq, hdiv, ⟨oddPart (X i), hz.symm⟩, hlo, by omega, hz ▸ hiA⟩
  have hN2 := Strip.N_two hN
  have hZ : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hT : 0 ≤ log (T_val t : ℝ) := log_nonneg (by exact_mod_cast T_val_pos ht)
  have hL : 0 ≤ L := by have := Strip.width_pos t; unfold L; positivity
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul, ← div_eq_mul_inv, div_le_iff₀ hZ]
  refine le_trans (E1.sum_fibers_const s (fun i => Λ (d i)) f (s.image f)
    (fun i hi => mem_image_of_mem f hi) L hh) ?_
  exact (mul_le_mul_of_nonneg_right hc' hL).trans (by unfold L C_strip_prohibited; ring_nf; exact le_rfl)

#print axioms strip_prohibited_subst_sum

end Erdos635
