import Erdos635.CodexStripProhibited
import Erdos635.CodexStripMarkers

/-! Strip reservations which coincide with active q=1 markers.
This module also exports the four step estimates for §6 and §8. -/

namespace Erdos635

open Finset Real

variable {ι : Type*} {N t A : ℕ}

namespace Strip

private noncomputable def endpoint (N A : ℕ) : ℝ := ((A : ℝ) - 1) / A * N

/-- At fixed reservation index A all marker owners lie in a window of
length 3P. Their dyadic parts are large enough for a uniform count. -/
private lemma omit_window {x y : ℕ} {price : ℝ} (hN : N₀_val t ≤ N)
    (hc : Omit t N x y price) (ha : twoPart y = A) :
    endpoint N A - 2 * P_val t N < x ∧ (x : ℝ) ≤ endpoint N A + P_val t N ∧
      P_val t N ≤ width t * twoPart x := by
  obtain ⟨hx, hu, _, hy, hA, hr, hslot, _⟩ := hc
  rw [ha] at hA
  have ha2 : (2 : ℝ) ≤ A := by exact_mod_cast hA
  have hap : 0 < (A : ℝ) := by linarith
  let c := ((A : ℝ) - 1) / A
  have hc1 : c ≤ 1 := (div_le_one hap).mpr (by linarith)
  have hc2 : 1/2 ≤ c := (le_div_iff₀ hap).mpr (by linarith)
  have he : (resSlot y : ℝ) = c * y := by
    have hmul : (y : ℝ) = A * (oddPart y : ℝ) := by
      exact_mod_cast (show y = A * oddPart y by rw [← ha, twoPart_mul_oddPart])
    unfold resSlot c
    rw [ha, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ A), Nat.cast_one, hmul]
    field_simp
  have hres : (resSlot y : ℝ) ≤ endpoint N A := by
    rw [he]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hy) (by linarith : 0 ≤ c)
  have hres' : endpoint N A - P_val t N < resSlot y := by
    rw [he]
    change c * N - P_val t N < c * y
    rw [Nat.cast_sub hy] at hr
    have hle : (y : ℝ) ≤ N := by exact_mod_cast hy
    linarith [mul_le_of_le_one_left (sub_nonneg.mpr hle) hc1]
  have hup := odd_le_P hN hx hu
  have hlo : (resSlot y : ℝ) ≤ x + (oddPart x : ℝ) := by
    exact_mod_cast (show resSlot y ≤ x + oddPart x by omega)
  have hhi : (x : ℝ) ≤ resSlot y + (oddPart x : ℝ) := by
    exact_mod_cast (show x ≤ resSlot y + oddPart x by omega)
  refine ⟨by linarith, by linarith, width_bound hN ?_⟩
  have hh : (N : ℝ)/2 ≤ endpoint N A := by
    change (N : ℝ) / 2 ≤ c * N
    linarith [mul_le_mul_of_nonneg_right hc2 (Nat.cast_nonneg (α := ℝ) N)]
  have hx' : (x : ℝ) ≤ twoPart x * P_val t N := by
    have hm := mul_le_mul_of_nonneg_left hup (Nat.cast_nonneg (α := ℝ) (twoPart x))
    rw [← Nat.cast_mul, twoPart_mul_oddPart] at hm
    exact hm
  linarith [P_lt_N_div_ten hN]

private lemma omit_card (hN : N₀_val t ≤ N)
    (s : Finset ι) (x y : ι → ℕ) (price : ι → ℝ)
    (hu : ∀ i ∈ s, ∀ k ∈ s, x i = x k → y i = y k → i = k)
    (hc : ∀ i ∈ s, Omit t N (x i) (y i) (price i)) (hA : 2 ≤ A)
    (ha : ∀ i ∈ s, twoPart (y i) = A) :
    (s.card : ℝ) ≤ 2 * (3 * width t + 1) := by
  have hw := width_pos t
  rcases s.eq_empty_or_nonempty with h | hs
  · rw [h, card_empty, Nat.cast_zero]; positivity
  have hcw := fun i hi => omit_window hN (hc i hi) (ha i hi)
  let f := fun i => twoPart (x i)
  let C := (s.image f).min' (hs.image f)
  have hcm : C ∈ s.image f := min'_mem _ _
  obtain ⟨i₀, hi₀, h₀⟩ := mem_image.mp hcm
  have hcp : 0 < C := h₀ ▸ twoPart_pos _
  have hwidth : P_val t N ≤ width t * C := by
    rw [← h₀]
    exact (hcw i₀ hi₀).2.2
  have hd : ∀ u ∈ s.image x, C ∣ u := by
    intro u hu
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
    have hle : C ≤ f i := min'_le (s.image f) (f i) (mem_image_of_mem f hi)
    rw [← h₀] at hle ⊢
    have he : (x i₀).factorization 2 ≤ (x i).factorization 2 :=
      (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle
    exact (pow_dvd_pow 2 he).trans (twoPart_dvd _)
  have hP := P_pos hN
  have hbound := card_mul_in_Ioc_le (S := s.image x) (m := C)
    (a := endpoint N A - 2 * P_val t N) (b := endpoint N A + P_val t N)
    hcp (by linarith) (by
      intro u hu
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
      exact ⟨(hcw i hi).1, (hcw i hi).2.1⟩) hd
  have hcount : ((s.image x).card : ℝ) ≤ 3 * width t + 1 := by
    refine hbound.trans ?_
    gcongr
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hcard : s.card ≤ 2 * (s.image x).card := by
    apply card_le_mul_card_image_of_maps_to (f := x) (fun i hi => mem_image_of_mem x hi)
    intro u _
    have htwo : ({u - oddPart u, u + oddPart u} : Finset ℕ).card ≤ 2 := by
      exact (card_insert_le _ _).trans (by simp)
    refine le_trans (card_le_card_of_injOn (fun i => resSlot (y i)) ?_ ?_) htwo
    · intro i hi
      obtain ⟨his, he⟩ := mem_filter.mp hi
      have hh := (hc i his).2.2.2.2.2.2.1
      rw [he] at hh
      simp only [mem_coe, mem_insert, mem_singleton]
      omega
    · intro i hi k hk he
      obtain ⟨his, hiu⟩ := mem_filter.mp hi
      obtain ⟨hks, hku⟩ := mem_filter.mp hk
      apply hu i his k hks (hiu.trans hku.symm)
      simp only [resSlot, ha i his, ha k hks] at he
      have hw := Nat.eq_of_mul_eq_mul_left (show 0 < A - 1 by omega) he
      calc
        y i = twoPart (y i) * oddPart (y i) := (twoPart_mul_oddPart _).symm
        _ = twoPart (y k) * oddPart (y k) := by rw [ha i his, ha k hks, hw]
        _ = y k := twoPart_mul_oddPart _
  exact le_trans (by exact_mod_cast hcard) (mul_le_mul_of_nonneg_left hcount (by norm_num))

end Strip

/-- Supplements omitted where a strip reservation occupies the marker slot.
An owner may have a different reservation at each of its two slots. -/
theorem strip_marker_omit_sum (hN : N₀_val t ≤ N)
    (s : Finset ι) (x y : ι → ℕ) (price : ι → ℝ)
    (hu : ∀ i ∈ s, ∀ k ∈ s, x i = x k → y i = y k → i = k)
    (hc : ∀ i ∈ s, Strip.Omit t N (x i) (y i) (price i)) :
    ∑ i ∈ s, price i ≤ C_strip_omit t * log N := by
  let f := fun i => twoPart (y i)
  have hh : ∀ i ∈ s, 0 < y i ∧ y i ≤ N ∧ 2 ≤ twoPart (y i) := by
    intro i hi
    obtain ⟨_, _, h1, h2, h3, _⟩ := hc i hi
    exact ⟨h1, h2, h3⟩
  have hcard : ((s.image f).card : ℝ) ≤ 2 * log N :=
    le_trans (by exact_mod_cast Strip.dyadic_card s y hh)
      (Collision.n_log_le (by have := Strip.N_two hN; omega))
  let L := 2 * (3 * Strip.width t + 1)
  have hL : 0 ≤ L := by have := Strip.width_pos t; unfold L; positivity
  refine le_trans (E1.sum_fibers_const s price f (s.image f)
    (fun i hi => mem_image_of_mem f hi) L ?_) ?_
  · intro a ha
    obtain ⟨j, hj, rfl⟩ := mem_image.mp ha
    let U := s.filter (fun i => f i = f j)
    have hsub : U ⊆ s := filter_subset _ _
    have hcount := Strip.omit_card hN U x y price
      (fun i hi k hk => hu i (hsub hi) k (hsub hk)) (fun i hi => hc i (hsub hi))
      (hh j hj).2.2 (fun i hi => (mem_filter.mp hi).2)
    calc
      ∑ i ∈ U, price i ≤ U.card • (1 : ℝ) :=
        sum_le_card_nsmul _ _ _ fun i hi => (hc i (hsub hi)).2.2.2.2.2.2.2
      _ ≤ L := by simpa [L] using hcount
  · exact (mul_le_mul_of_nonneg_right hcard hL).trans (by
      unfold L C_strip_omit
      ring_nf
      exact le_rfl)

theorem C_strip_omit_nonneg (t : ℕ) : 0 ≤ C_strip_omit t := by
  have := Strip.width_pos t
  unfold C_strip_omit
  positivity

theorem C_strip_prohibited_nonneg (ht : 2 ≤ t) : 0 ≤ C_strip_prohibited t := by
  have := Strip.width_pos t
  have hT : 0 ≤ log (T_val t : ℝ) := log_nonneg (by exact_mod_cast T_val_pos ht)
  unfold C_strip_prohibited
  positivity

theorem C_strip_small_nonneg (t : ℕ) : 0 ≤ C_strip_small t := by
  have := Strip.width_pos t
  unfold C_strip_small
  positivity

theorem C_lp_q1_nonneg (t : ℕ) : 0 ≤ C_lp_q1 t := by
  unfold C_lp_q1
  positivity

#print axioms strip_marker_omit_sum
#print axioms strip_prohibited_subst_sum
#print axioms strip_small_step_marker_sum
#print axioms last_multiple_marker_sum
#print axioms lp_q1_marker_sum

end Erdos635
