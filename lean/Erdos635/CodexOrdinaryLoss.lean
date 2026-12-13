import Erdos635.CodexOrdinaryTrim
import Erdos635.Reservations

/-! Uniqueness of the band and the base at a loss, and useful forms of (5). -/
namespace Erdos635.Ordinary
open Real Finset

variable {t N M C u q y z d A B c v p i : ℕ} {S : Finset ℕ}

theorem dyadic_two (h : ∃ a : ℕ, 1 ≤ a ∧ A = 2^a) : 2 ≤ A := by
  obtain ⟨a,ha,rfl⟩ := h
  exact Nat.pow_le_pow_right (by norm_num : 0 < (2:ℕ)) ha

theorem dyadic_unique (hN : 0 < N)
    (hA : ∃ a : ℕ, 1 ≤ a ∧ A = 2^a) (hB : ∃ b : ℕ, 1 ≤ b ∧ B = 2^b)
    (hyA : (y:ℝ) ∈ intervalI N A) (hyB : (y:ℝ) ∈ intervalI N B) :
    A = B := by
  obtain ⟨a,ha,rfl⟩ := hA
  obtain ⟨b,hb,rfl⟩ := hB
  have he : a = b := by
    by_contra hn
    exact Set.disjoint_left.mp (intervalI_disjoint hN ha hb hn) hyA hyB
  rw [he]

theorem prohibited_index (ht : 2 ≤ t) (hN : N₀_val t ≤ N) (hS : IsEvenIndep t N S)
    (hp : p.Prime) (hi : 1 ≤ i) (htp : t ≤ p)
    (ha : ∃ a : ℕ, 1 ≤ a ∧ A = 2^a) (hy : (y:ℝ) ∈ intervalI N A)
    (hyz : z = y + p^i ∨ y = z + p^i) (hz : isProhibitedStep t N S z (p^i)) :
    A-1 ∣ z := by
  obtain ⟨x, ⟨hx,hres,he⟩,hd⟩ := hz
  have hx0 := (mem_Icc.mp (hS.1.1 hx)).1
  have hc := twoPart_ge_two_of_even hx0 (hS.2 x hx)
  have hc' : 1 ≤ x.factorization 2 := by
    by_contra! h
    have := show x.factorization 2 = 0 by omega
    simp [twoPart,this] at hc
  have hw := hres.2.2
  rw [he] at hw
  have hz' : twoPart x - 1 ∣ z := he ▸ dvd_mul_right _ (oddPart x)
  have hd' := htp.trans (Nat.le_self_pow (by omega : i ≠ 0) p)
  have hb := (loss_structure_at_IA ht hc hp hi hd' hd hz' hyz hw.1 hw.2).1
  have hn : 0 < N := by have := (N₀_ge_million t).trans hN; omega
  rw [dyadic_unique hn ha ⟨x.factorization 2,hc',rfl⟩ hy hb]
  exact hz'

theorem double_step (ht : 2 ≤ t) (hN : N₀_val t ≤ N) (hS : IsEvenIndep t N S)
    (hp : p.Prime) (hi : 1 ≤ i) (htp : t ≤ p)
    (ha : ∃ a : ℕ, 1 ≤ a ∧ A = 2^a) (hy : (y:ℝ) ∈ intervalI N A)
    (hd : p^i ∣ A-1) (hm : p^i < y)
    (h₁ : isProhibitedStep t N S (y - p^i) (p^i))
    (h₂ : isProhibitedStep t N S (y + p^i) (p^i)) : i = 1 := by
  have hminus := prohibited_index ht hN hS hp hi htp ha hy (Or.inr (Nat.sub_add_cancel hm.le).symm) h₁
  have hplus := prohibited_index ht hN hS hp hi htp ha hy (Or.inl rfl) h₂
  have hA := dyadic_two ha
  obtain ⟨a,ha,rfl⟩ := ha
  have ho : Odd (2^a - 1 : ℕ) := by
    obtain ⟨r, hr⟩ := (even_two : Even (2:ℕ)).pow_of_ne_zero (show a ≠ 0 by omega)
    exact ⟨r-1, by omega⟩
  have hp' : Odd p := by
    obtain ⟨r,he⟩ := (dvd_pow_self p (by omega : i ≠ 0)).trans hd
    rw [he] at ho
    exact (Nat.odd_mul.mp ho).1
  exact (double_loss_mersenne_and_three ha hp hp' hi hm hd hminus hplus).1

theorem twoPart_eq_two (hy : 0 < y) (he : Even y) (h : ¬ 4 ∣ y) : twoPart y = 2 := by
  have h₁ := twoPart_ge_two_of_even hy he
  have h₂ : y.factorization 2 < 2 := by
    by_contra! h'
    exact h ((pow_dvd_pow 2 h').trans (twoPart_dvd y))
  have h₃ : twoPart y ≤ 2 := Nat.pow_le_pow_right (by norm_num : 0 < (2:ℕ))
    (by omega : y.factorization 2 ≤ 1)
  omega


structure Trim (t N A M u q z : ℕ) : Prop where
  hA : ∃ a : ℕ, 1 ≤ a ∧ A = 2^a
  hp : q.Prime
  hqt : t ≤ q
  hqa : q ∣ A-1
  hqN : q^2 ≤ N
  hzA : (z:ℝ) ∈ intervalI N A
  hnear : ∀ y : ℕ, (y = z+q ∨ z = y+q) → (y:ℝ) ∈ intervalI N A
  htrim : (M:ℝ) ≤ 2*η_val t*N/A
  huA : (A:ℝ)*sqrt q/(3*η_val t) < u

theorem Trim.make (ha : ∃ a : ℕ, 1 ≤ a ∧ A = 2^a) (hp : q.Prime) (hqt : t ≤ q)
    (hqa : q ∣ A-1) (haN : A^3 < N) (hz : z = M*u)
    (h₁ : ∀ h : ℝ, |h| ≤ P_val t N → ((M*u:ℕ):ℝ) + h ∈ intervalI N A)
    (h₂ : (M:ℝ)*sqrt q ≤ 2*η_val t*N/A) (h₃ : (A:ℝ)*sqrt q/(3*η_val t) < u) :
    Trim t N A M u q z := by
  have ha' := dyadic_two ha
  have hqA : q ≤ A := (Nat.le_of_dvd (by omega) hqa).trans (by omega)
  have hqN : q^2 ≤ N := (Nat.pow_le_pow_left hqA 2).trans
    ((Nat.pow_le_pow_right (by omega : 0 < A) (by norm_num : 2 ≤ 3)).trans haN.le)
  have hqP : (q:ℝ) ≤ P_val t N := by
    have hh : (1:ℝ) ≤ H_val t := by
      exact_mod_cast (show 1 ≤ H_val t from le_trans (by norm_num) (H_val_ge_ten t))
    refine le_trans (Real.le_sqrt_of_sq_le (show (q:ℝ)^2 ≤ N by exact_mod_cast hqN)) ?_
    exact le_mul_of_one_le_left (sqrt_nonneg _) hh
  have hs : (1:ℝ) ≤ sqrt q := Real.one_le_sqrt.mpr (by exact_mod_cast hp.one_le)
  refine ⟨ha,hp,hqt,hqa,hqN,?_,?_,(le_mul_of_one_le_right (Nat.cast_nonneg _) hs).trans h₂,h₃⟩
  · rw [hz]
    simpa using h₁ 0 (by rw [abs_zero]; exact le_trans (Nat.cast_nonneg _) hqP)
  · intro y hy
    rw [← hz] at h₁
    rcases hy with h | h
    · rw [h,Nat.cast_add]
      exact h₁ _ (by rwa [abs_of_nonneg (Nat.cast_nonneg _)])
    · have h' := h₁ (-(q:ℝ)) (by rwa [abs_neg,abs_of_nonneg (Nat.cast_nonneg _)])
      simpa [h] using h'

theorem Trim.q_le (h : Trim t N A M u q z) : q ≤ A := by
  have := dyadic_two h.hA
  exact (Nat.le_of_dvd (by omega) h.hqa).trans (by omega)

theorem Trim.sq (h : Trim t N A M u q z) : q^2 ≤ 3*z := by
  exact h.hqN.trans (by exact_mod_cast (band_bounds (dyadic_two h.hA) h.hzA).1)

theorem Trim.same_base (h : Trim t N A M u q z) (hN : 0 < N)
    (hqu : q ∣ u) (hz : z = M*u) (hyz : y = z+q ∨ z = y+q) (hp : p.Prime)
    (hB : ∃ b : ℕ, 1 ≤ b ∧ B = 2^b)
    (hb : (y:ℝ) ∈ intervalI N B) (hg : Nat.gcd y (B-1) = p^i) : p = q := by
  have he := dyadic_unique hN h.hA hB (h.hnear y hyz) hb
  rw [← he] at hg
  have hd : q ∣ z := by rw [hz]; exact dvd_mul_of_dvd_right hqu _
  have hdy : q ∣ y := by
    rcases hyz with e | e
    · rw [e]; exact dvd_add hd (dvd_refl _)
    · rw [e] at hd
      exact (Nat.dvd_add_iff_left (dvd_refl _)).mpr hd
  have hh := Nat.dvd_gcd hdy h.hqa
  rw [hg] at hh
  exact ((Nat.prime_dvd_prime_iff_eq h.hp hp).mp (h.hp.dvd_of_dvd_pow hh)).symm

#print axioms dyadic_two
#print axioms dyadic_unique
#print axioms prohibited_index
#print axioms double_step
#print axioms twoPart_eq_two
#print axioms Trim.make
#print axioms Trim.q_le
#print axioms Trim.sq
#print axioms Trim.same_base

end Erdos635.Ordinary
