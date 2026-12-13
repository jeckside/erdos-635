import Erdos635.CodexOrdinaryActual
import Erdos635.SlotCapacity

/-! E1 cofactor signs. A double prohibition forces y ≤ 2d(N-y).
Since 2db ≤ y and N-y < b, this is impossible. -/

namespace Erdos635.E1

open Real Finset

variable {t N y z d b h A : ℕ} {S : Finset ℕ}

private theorem T_le_H (ht : 2 ≤ t) : (T_val t:ℝ) ≤ H_val t := by
  have he : 1 ≤ exp (a_val t + b₀_val t + 20) :=
    Real.one_le_exp_iff.mpr (by linarith [a_val_pos ht, b₀_val_nonneg ht])
  have hl : (T_val t : ℝ) * exp (a_val t + b₀_val t + 20) ≤
      (Nat.ceil (max (sqrt (K_val t : ℝ) + 10)
        (max ((T_val t : ℝ) * exp (a_val t + b₀_val t + 20))
             (1 / η_val t + 10))) : ℝ) :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (Nat.le_ceil _))
  unfold H_val
  push_cast
  linarith [le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) (T_val t)) he]

theorem large_free (ht : 2 ≤ t) (hN : N₀_val t ≤ N) (hS : IsEvenIndep t N S)
    (hd : P_val t N < (d:ℝ)) : ¬ isProhibitedStep t N S z d := by
  rintro ⟨x,⟨hx,hres,_⟩,hdx⟩
  have hcx := twoPart_ge_two_of_even (mem_Icc.mp (hS.1.1 hx)).1 (hS.2 x hx)
  have htA : 0 < T_val t * (twoPart x - 1) := Nat.mul_pos (T_val_pos ht) (by omega)
  have h₁ : (d:ℝ) ≤ T_val t * ((twoPart x - 1 : ℕ):ℝ) := by
    exact_mod_cast Nat.le_of_dvd htA hdx
  have hh : (10:ℝ) ≤ H_val t := by exact_mod_cast H_val_ge_ten t
  have h₂ : ((twoPart x - 1 : ℕ):ℝ) ≤ sqrt N := by
    have hc : ((twoPart x - 1 : ℕ):ℝ) ≤ (twoPart x:ℝ) := by exact_mod_cast Nat.sub_le _ _
    have hn : (0:ℝ) < N := by
      exact_mod_cast (show 0 < N by have := (N₀_ge_million t).trans hN; omega)
    exact hc.trans (hres.1.2.trans (div_le_self (by positivity) (by linarith)))
  exact hd.not_ge (h₁.trans (mul_le_mul (T_le_H ht) h₂ (by positivity) (by positivity)))

private theorem blocked_band (ht : 2 ≤ t) (hS : IsEvenIndep t N S) (hdp : IsPrimePow d)
    (hdt : t ≤ d) (hyz : z = y + d ∨ y = z + d) (hz : isProhibitedStep t N S z d) :
    ∃ A, (∃ a : ℕ, 1 ≤ a ∧ A = 2^a) ∧ (y:ℝ) ∈ intervalI N A ∧ A-1 ∣ z := by
  obtain ⟨x,⟨hx,hres,he⟩,hd⟩ := hz
  have hc := twoPart_ge_two_of_even (mem_Icc.mp (hS.1.1 hx)).1 (hS.2 x hx)
  have hc' : 1 ≤ x.factorization 2 := by
    by_contra! h
    simp [twoPart,show x.factorization 2 = 0 by omega] at hc
  have hw := hres.2.2
  rw [he] at hw
  have hz' : twoPart x - 1 ∣ z := he ▸ dvd_mul_right _ (oddPart x)
  obtain ⟨p,i,hp,hi,rfl⟩ := hdp
  exact ⟨twoPart x,⟨x.factorization 2,hc',rfl⟩,
    (loss_structure_at_IA ht hc hp.nat_prime hi hdt hd hz' hyz hw.1 hw.2).1,hz'⟩

private theorem band_gap (ha : 2 ≤ A) (hy : (y:ℝ) ∈ intervalI N A) (hyn : y ≤ N) :
    y ≤ (A-1)*(N-y) := by
  have h : (y:ℝ) * A ≤ ((A:ℝ)-1)*N := by
    have hh := hy.2
    rw [div_mul_eq_mul_div] at hh
    exact (le_div_iff₀ (by positivity)).mp hh
  have h' : (y:ℝ) ≤ ((A:ℝ)-1)*((N:ℝ)-y) := by linarith
  rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub (show 1 ≤ A by omega), ← Nat.cast_sub hyn] at h'
  exact_mod_cast h'

theorem cofactor_sign (ht : 2 ≤ t) (hN : N₀_val t ≤ N) (hS : IsEvenIndep t N S)
    (hy : y ∈ S) (hr : P_val t N ≤ ((N-y:ℕ):ℝ)) (hb : N-y < b)
    (hw : oddPart y = b*h) (hd : d ∣ h) (hdp : IsPrimePow d) (hdt : t ≤ d) :
    y + d ≤ N ∧ (¬ isProhibitedStep t N S (y-d) d ∨ ¬ isProhibitedStep t N S (y+d) d) := by
  have hym := mem_Icc.mp (hS.1.1 hy)
  have hdy : d*b ∣ oddPart y := by
    rw [hw,mul_comm b]
    exact Nat.mul_dvd_mul hd (dvd_refl _)
  have hdb : 2*d*b ≤ y := by
    rw [mul_assoc]; exact Ordinary.step_small hS hy hdy
  have hdl : d ≤ y := by
    have := Nat.le_mul_of_pos_right (2*d) (show 0 < b by omega)
    omega
  constructor
  · have hsq : N < (N-y)^2 := by
      have hh := pow_le_pow_left₀ (P_val_pos hN).le hr 2
      have hN' : (N:ℝ) < ((N-y:ℕ):ℝ)^2 := by linarith [P_sq_gt_N_add_one hN]
      exact_mod_cast hN'
    by_contra! h
    have h' : N-y ≤ d := by omega
    have hp : (N-y)^2 ≤ 2*d*b := by
      rw [pow_two]
      exact Nat.mul_le_mul (by omega) hb.le
    omega
  · by_contra! h
    obtain ⟨A,ha,hA,hm⟩ := blocked_band ht hS hdp hdt (Or.inr (Nat.sub_add_cancel hdl).symm) h.1
    obtain ⟨B,hb',hB,hp⟩ := blocked_band ht hS hdp hdt (Or.inl rfl) h.2
    have he := Ordinary.dyadic_unique (by omega) ha hb' hA hB
    rw [← he] at hp
    have hd' := Nat.dvd_sub hp hm
    rw [show y+d-(y-d) = 2*d by omega] at hd'
    have hbound := Nat.le_of_dvd (show 0 < 2*d by omega) hd'
    have htop : y < 2*d*b :=
      calc
        y ≤ (A-1)*(N-y) := band_gap (Ordinary.dyadic_two ha) hA hym.2
        _ ≤ 2*d*(N-y) := Nat.mul_le_mul_right _ hbound
        _ < 2*d*b := Nat.mul_lt_mul_of_pos_left hb (by omega)
    exact htop.not_ge hdb






#print axioms large_free
#print axioms cofactor_sign

end Erdos635.E1
