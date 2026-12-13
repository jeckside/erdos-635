import Erdos635.SlotCapacity
import Erdos635.CodexE1Delivery

/-! E1. The full primary divisor b and the largest level l that
still has both signs at the upper boundary. -/

namespace Erdos635.E1

structure Powers (t N y p b h l : ℕ) : Prop where
  hb : b = p^y.factorization p
  hw : oddPart y = b*h
  hc : Nat.Coprime b h
  hb0 : 0 < b
  hh0 : 0 < h
  hl0 : 0 < l
  hl : l ∣ b
  hlr : l ≤ N-y
  hl2 : P_val t N ≤ (l:ℝ)^2
  hlp : P_val t N ≤ (l:ℝ)*p

variable {t N y p b h l d : ℕ}

theorem powers (hy : 0 < y) (hp : p.Prime) (ho : Odd p) (hr : P_val t N ≤ ((N-y:ℕ):ℝ))
    (hpp : (p:ℝ) ≤ P_val t N) (hb : N-y < p^y.factorization p) :
    ∃ b h l, Powers t N y p b h l := by
  let b := p ^ y.factorization p
  have hb0 : 0 < b := pow_pos hp.pos _
  have hcop : Nat.Coprime b (twoPart y) :=
    ((Nat.coprime_two_right.mpr ho).pow_right _).pow_left _
  have hdiv : b ∣ oddPart y :=
    hcop.dvd_of_dvd_mul_left (by rw [twoPart_mul_oddPart]; exact Nat.ordProj_dvd _ _)
  obtain ⟨h,hw⟩ := hdiv
  have hh0 : 0 < h := by
    have hu := oddPart_pos_of_pos hy
    by_contra! hle
    rw [hw,show h = 0 by omega,mul_zero] at hu
    omega
  have hc : Nat.Coprime b h := by
    refine (hp.coprime_iff_not_dvd.mpr ?_).pow_left _
    intro hph
    apply Nat.pow_succ_factorization_not_dvd hy.ne' hp
    rw [pow_succ]
    exact (show b * p ∣ oddPart y by rw [hw]; exact Nat.mul_dvd_mul_left _ hph).trans
      (oddPart_dvd_self y)
  let a := Nat.log p (N-y)
  let l := p^a
  have hpr : p ≤ N-y := by exact_mod_cast hpp.trans hr
  have hp0 := hp.pos
  have ha : 1 ≤ a := Nat.le_log_of_pow_le hp.one_lt (by rwa [pow_one])
  have hl0 : 0 < l := pow_pos hp.pos _
  have hlr : l ≤ N-y := Nat.pow_log_le_self _ (by omega)
  have he : a ≤ y.factorization p := (Nat.pow_le_pow_iff_right hp.one_lt).mp (hlr.trans hb.le)
  have hpl : p ≤ l := Nat.le_self_pow (by omega : a ≠ 0) p
  have hll : N-y < l*p := by
    have hh := Nat.lt_pow_succ_log_self hp.one_lt (N-y)
    rw [pow_succ] at hh
    exact hh
  have hlp : P_val t N ≤ (l:ℝ)*p := hr.trans (by exact_mod_cast hll.le)
  exact ⟨b,h,l,rfl,hw,hc,hb0,hh0,hl0,pow_dvd_pow p he,hlr,
    hlp.trans (by rw [pow_two]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hpl) (by positivity)),
    hlp⟩

theorem to_step (hs : Powers t N y p b h l) (hy0 : 0 < y) (hyN : y < N) (hp : p.Prime)
    (hr : N-y < p^y.factorization p) (hd : d ∣ b) (hd2 : 2 ≤ d) :
    ∃ j, d = p^j ∧ E1Step N y p j := by
  rw [hs.hb] at hd
  obtain ⟨j,hj,he⟩ := (Nat.dvd_prime_pow hp).mp hd
  refine ⟨j,he,hy0,hyN,hp,?_,hj,hr⟩
  by_contra! hzero
  rw [he,show j = 0 by omega,pow_zero] at hd2
  omega

theorem omitted_aux (hs : Powers t N y p b h l) (hom : isOmittedUpper y) (hp : p.Prime)
    (hd : d ∣ b) : 3*d ∣ y ∨ (p=3 ∧ d=b) := by
  have hh := hom.2
  rw [hs.hw] at hh
  rcases Nat.prime_three.dvd_mul.mp hh with hb | hh
  · have hb' := hb
    rw [hs.hb] at hb'
    have h3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
      (Nat.prime_three.dvd_of_dvd_pow hb')
    by_cases hdb : d = b
    · exact Or.inr ⟨h3.symm,hdb⟩
    rw [hs.hb] at hd
    obtain ⟨j,hj,he⟩ := (Nat.dvd_prime_pow hp).mp hd
    have hj' : j < y.factorization p := lt_of_le_of_ne hj fun h =>
      hdb (by rw [he,hs.hb,h])
    left
    apply dvd_trans _ (oddPart_dvd_self y)
    rw [hs.hw,hs.hb,he,h3,mul_comm p,← pow_succ]
    exact dvd_mul_of_dvd_left (pow_dvd_pow p hj') _
  · left
    apply dvd_trans _ (oddPart_dvd_self y)
    rw [hs.hw,mul_comm b]
    exact Nat.mul_dvd_mul hh hd






#print axioms powers
#print axioms to_step
#print axioms omitted_aux

end Erdos635.E1
