import Erdos635.CodexE1Rates
import Erdos635.CodexE1Powers
import Erdos635.CodexE1Cofactor
import Erdos635.CodexE1Combine

/-! E1. Contributions of the special base and its coprime cofactor. -/

namespace Erdos635.E1
open Real Finset
open scoped ArithmeticFunction

variable {N t y z d p j b h l : ℕ} {S : Finset ℕ}

def Half (t N : ℕ) (S : Finset ℕ) : Prop :=
  ∀ z ∈ oddIcc N, ∀ d, ¬ isProhibitedStep t N S z d →
    Λ d / (2 * log N) ≤ stepRate t N S z d

theorem single_cash (ht : 2 ≤ t) (hN : N₀_val t ≤ N) (hS : IsEvenIndep t N S)
    (hy : y ∈ S) (he : isUpperE1 t N y) (hs : E1Step N y p j)
    (hd : p^j ∣ oddPart y) (htd : t ≤ p^j) (hp : IsPrimePow (p^j)) :
    Λ (p^j) ≤ cash t N S y (p^j) := by
  have hsmall := Ordinary.step_small hS hy hd
  have hn := hs.hyN
  obtain ⟨hz,heq⟩ := standard_piece (z := y-p^j) hS hy he htd hd hp (by omega) (by omega)
  have hl := price_standard (σ := false) ht hN hS hs htd hz rfl
  rw [← heq] at hl
  exact hl.trans (one_piece ht hN hS _ _ hz)

theorem both_cash (ht : 2 ≤ t) (hN : N₀_val t ≤ N) (hS : IsEvenIndep t N S)
    (hy : y ∈ S) (he : isUpperE1 t N y) (hs : E1Step N y p j)
    (hd : p^j ∣ oddPart y) (htd : t ≤ p^j) (hp : IsPrimePow (p^j)) (hr : p^j ≤ N-y) :
    2 * Λ (p^j) ≤ cash t N S y (p^j) := by
  have hsmall := Ordinary.step_small hS hy hd
  have hn := hs.hyN
  obtain ⟨hz,heq⟩ := standard_piece (z := y-p^j) hS hy he htd hd hp (by omega) (by omega)
  obtain ⟨hz',heq'⟩ := standard_piece (z := y+p^j) hS hy he htd hd hp (by omega) (Or.inr rfl)
  have hl := price_standard (σ := false) ht hN hS hs htd hz rfl
  have hu := price_standard (σ := true) ht hN hS hs htd hz' rfl
  rw [← heq] at hl
  rw [← heq'] at hu
  refine le_trans ?_ (two_pieces ht hN hS y (p^j) hz hz' (by omega))
  linarith [lastFee_nonneg N y (p^j)]

theorem swapped_cash (ht : 2 ≤ t) (hN : N₀_val t ≤ N) (hS : IsEvenIndep t N S)
    (hy : y ∈ S) (he : isUpperE1 t N y) (hom : isOmittedUpper y) (hs : E1Step N y p j)
    (hd : p^j ∣ oddPart y) (htd : t ≤ p^j) (hp : IsPrimePow (p^j)) (hr : N-y < p^j)
    (h3 : 3*p^j ∣ y) :
    2 * Λ (p^j) ≤ cash t N S y (p^j) := by
  have hsmall := Ordinary.step_small hS hy hd
  have hn := hs.hyN
  obtain ⟨hz,heq⟩ := standard_piece (z := y-p^j) hS hy he htd hd hp (by omega) (by omega)
  obtain ⟨hz',heq',hyz⟩ := subst_piece hS hy he hom htd hd hp h3
  have hP := he.2.2.1.trans_lt (show ((N-y:ℕ):ℝ) < ((p^j:ℕ):ℝ) by exact_mod_cast hr)
  have hl := price_standard (σ := false) ht hN hS hs htd hz rfl
  have hu := price_subst ht hN hS hn.le hz' hyz (hd.trans (oddPart_dvd_self y)) hr hP
    (large_free ht hN hS hP)
  rw [← heq] at hl
  rw [← heq'] at hu
  refine le_trans ?_ (two_pieces ht hN hS y (p^j) hz hz' (by omega))
  linarith [fee_nonneg t N y (p^j) true]

theorem coprime_cash (ht : 2 ≤ t) (hN : N₀_val t ≤ N) (hS : IsEvenIndep t N S)
    (half : Half t N S) (hy : y ∈ S) (he : isUpperE1 t N y)
    (hb : N-y < b) (hw : oddPart y = b*h) (hd : d ∣ h) (htd : t ≤ d) (hp : IsPrimePow d) :
    Λ d / 2 ≤ cash t N S y d := by
  obtain ⟨hn,hsg⟩ := cofactor_sign ht hN hS hy he.2.2.1 hb hw hd hp htd
  have hd' : d ∣ oddPart y := by rw [hw]; exact dvd_mul_of_dvd_right hd _
  have hsmall := Ordinary.step_small hS hy hd'
  obtain ⟨z,hz,hzy,hfree⟩ :
      ∃ z, z ≤ N ∧ (y = z+d ∨ z = y+d) ∧ ¬ isProhibitedStep t N S z d := by
    rcases hsg with h | h
    · exact ⟨y-d,by omega,by omega,h⟩
    · exact ⟨y+d,hn,Or.inr rfl,h⟩
  obtain ⟨hm,hval⟩ := standard_piece hS hy he htd hd' hp hz hzy
  refine le_trans ?_ (one_piece ht hN hS y d hm)
  rw [hval]
  have h₁ := half z hm d hfree
  rw [div_le_iff₀ (by have := Z_pos hN; positivity)] at h₁
  linarith [fee_nonneg t N y d false]

theorem cash_omit (ht : 2 ≤ t) (hN : N₀_val t ≤ N) (hS : IsEvenIndep t N S)
    (hy : y ∈ S) (he : isUpperE1 t N y) (hom : isOmittedUpper y)
    (hs : Powers t N y p b h l) (hyN : y < N) (hp : p.Prime) (hb : N-y < p^y.factorization p) :
    2*fVal t b - log 3 ≤ ∑ d ∈ Icc 1 N, cash t N S y d := by
  have hy0 : 0 < y := (mem_Icc.mp (hS.1.1 hy)).1
  have hbu : b ∣ oddPart y := ⟨h,hs.hw⟩
  have hbn := (Nat.le_of_dvd hy0 (hbu.trans (oddPart_dvd_self y))).trans hyN.le
  refine combine_omit _ (cash_nonneg ht hN hS y) hs.hb0 hbn ?_
  intro d hd htd hdp
  obtain ⟨j,rfl,hj⟩ := to_step hs hy0 hyN hp hb hd (ht.trans htd)
  have h0 : 0 ≤ (if p^j = b then log (3:ℝ) else 0) := by
    split_ifs <;> first | exact le_rfl | exact log_nonneg (by norm_num)
  rcases le_or_gt (p^j) (N-y) with hr | hr
  · exact (both_cash ht hN hS hy he hj (hd.trans hbu) htd hdp hr).trans (le_add_of_nonneg_right h0)
  rcases omitted_aux hs hom hp hd with h3 | ⟨hp',heq⟩
  · exact (swapped_cash ht hN hS hy he hom hj (hd.trans hbu) htd hdp hr h3).trans
      (le_add_of_nonneg_right h0)
  have hl := single_cash ht hN hS hy he hj (hd.trans hbu) htd hdp
  have hΛ : Λ (p^j) = log 3 := by
    rw [ArithmeticFunction.vonMangoldt_apply_pow hj.hj.ne',ArithmeticFunction.vonMangoldt_apply_prime hp,
      hp',Nat.cast_ofNat]
  rw [if_pos heq]
  linarith

theorem cash_regular (ht : 2 ≤ t) (hN : N₀_val t ≤ N) (hS : IsEvenIndep t N S)
    (half : Half t N S) (hy : y ∈ S) (he : isUpperE1 t N y)
    (hs : Powers t N y p b h l) (hyN : y < N) (hp : p.Prime) (hb : N-y < p^y.factorization p) :
    fVal t b + fVal t l + (fVal t h)/2 ≤ ∑ d ∈ Icc 1 N, cash t N S y d := by
  have hy0 : 0 < y := (mem_Icc.mp (hS.1.1 hy)).1
  have hbu : b ∣ oddPart y := ⟨h,hs.hw⟩
  have hbn : b*h ≤ N := by
    rw [← hs.hw]
    exact (Nat.le_of_dvd hy0 (oddPart_dvd_self y)).trans hyN.le
  refine combine _ (cash_nonneg ht hN hS y) hs.hb0 hs.hh0 hs.hl hs.hl0 hbn hs.hc ?_ ?_ ?_
  · intro d hd htd hdp
    obtain ⟨j,rfl,hj⟩ := to_step hs hy0 hyN hp hb hd (ht.trans htd)
    exact single_cash ht hN hS hy he hj (hd.trans hbu) htd hdp
  · intro d hd htd hdp
    obtain ⟨j,rfl,hj⟩ := to_step hs hy0 hyN hp hb (hd.trans hs.hl) (ht.trans htd)
    exact both_cash ht hN hS hy he hj (hd.trans (hs.hl.trans hbu)) htd hdp
      ((Nat.le_of_dvd hs.hl0 hd).trans hs.hlr)
  · exact fun _ => coprime_cash ht hN hS half hy he (hs.hb.symm ▸ hb) hs.hw

#print axioms single_cash
#print axioms both_cash
#print axioms swapped_cash
#print axioms coprime_cash
#print axioms cash_omit
#print axioms cash_regular

end Erdos635.E1
