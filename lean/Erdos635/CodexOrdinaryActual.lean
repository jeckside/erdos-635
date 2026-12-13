import Erdos635.CodexOrdinaryContact
import Erdos635.MarkerSetup

/-! Mapping actual marker reductions to the abstract ordinary estimate. -/
namespace Erdos635.Ordinary
open Real Finset
open scoped ArithmeticFunction

variable {t N M x y z d p i A : ℕ} {S : Finset ℕ} {price : ℝ}

theorem lost_le {p i A : ℕ} (h : hasLostBaseAt t N S y p i A) :
    p ∣ A-1 ∧ p ≤ A := by
  obtain ⟨_,_,hi,_,ha,_,hd,_⟩ := h
  have ha' := dyadic_two ha
  have hpa := (dvd_pow_self p (by omega : i ≠ 0)).trans hd
  exact ⟨hpa,(Nat.le_of_dvd (by omega) hpa).trans (by omega)⟩

theorem count_two (h : hasAnyLossGeT t N S y)
    (h₀ : lostSignCount t N S y ≠ 0) (h₁ : lostSignCount t N S y ≠ 1) :
    let d := lossQ t N S y ^ lossI t N S y
    (d < y ∧ isProhibitedStep t N S (y - d) d) ∧ isProhibitedStep t N S (y + d) d := by
  classical
  unfold lostSignCount at h₀ h₁
  rw [if_pos h] at h₀ h₁
  simp only [isLostSign, Bool.false_eq_true, if_false, if_true] at h₀ h₁
  dsimp only
  split_ifs at h₀ h₁ <;> first | exact ⟨by assumption, by assumption⟩ | omega

theorem actual_loss (ht : 2 ≤ t) (hN : N₀_val t ≤ N) (hS : IsEvenIndep t N S)
    (hy : y ∈ S) (hyz : y = z+d ∨ z = y+d) (hfree : ¬ isProhibitedStep t N S z d) :
    SenderLoss N y d (kOrd t N S y) := by
  classical
  unfold kOrd kPrelim
  by_cases hr : isResetOrd t N S y
  · rw [if_pos hr]; exact Or.inl le_rfl
  rw [if_neg hr]
  by_cases h₀ : lostSignCount t N S y = 0
  · rw [if_pos h₀]; exact Or.inl le_rfl
  rw [if_neg h₀]
  have h : hasAnyLossGeT t N S y := by
    by_contra hn
    exact h₀ (by simp [lostSignCount,hn])
  have hs := lossTriple_spec h
  have hB := (lost_le hs).2
  obtain ⟨hp,htp,hi,_,ha,hyA,hd,hg,_⟩ := hs
  refine Or.inr ⟨_,_,_,hp,ha,hB,hyA,hg,?_⟩
  split_ifs with h₁
  · exact Or.inl le_rfl
  obtain ⟨⟨hm,hminus⟩,hplus⟩ := count_two h h₀ (fun he => h₁ (Or.inl he))
  have hi1 := double_step ht hN hS hp hi htp ha hyA hd hm hminus hplus
  refine Or.inr ⟨rfl,twoPart_eq_two (mem_Icc.mp (hS.1.1 hy)).1 (hS.2 y hy)
    (fun hd => h₁ (Or.inr hd)),?_⟩
  intro he
  rw [hi1,pow_one,← he] at hminus hplus
  apply hfree
  rcases hyz with he | he
  · rwa [he,Nat.add_sub_cancel] at hminus
  · rwa [he]

theorem actual_trim (hS : IsEvenIndep t N S)
    (hpm : isProspMarker t N S x z)
    (hM : M = twoPart x - 1 ∨ M = twoPart x + 1) (hz : z = M*oddPart x)
    (hq : 1 < qOrd t N S x) :
    ∃ A, Trim t N A M (oddPart x) (qOrd t N S x) z := by
  classical
  obtain ⟨hx,ho,hu,hs,_⟩ := hpm
  have hnr : ¬ (¬ hasAnyLossGeT t N S x ∨ isResetOrd t N S x) := by
    intro h
    simp [qOrd,h] at hq
  have h := not_not.mp (not_or.mp hnr).1
  have hr := (not_or.mp hnr).2
  have hsp : 0 < sPrelim t N S x := by
    unfold sOrd kOrd at hs
    rwa [if_neg hr] at hs
  have hm := mem_Icc.mp (hS.1.1 hx)
  have hc := twoPart_ge_two_of_even hm.1 (hS.2 x hx)
  have hh := lossTriple_spec h
  have hqa := (lost_le hh).1
  obtain ⟨hp,htq,_,_,ha,_⟩ := hh
  unfold isResetOrd at hr
  have hno := fun hc' => hr ⟨ho,hu,hsp,h,hc'⟩
  obtain ⟨hn,hh⟩ := not_or.mp hno
  obtain ⟨hg,hc'⟩ := not_or.mp hh
  obtain ⟨hl,hu'⟩ := not_not.mp hg
  have hcu := twoPart_mul_oddPart x
  have he := eq5_marker_properties (t := t) (N := N) (u := oddPart x)
    (dyadic_two ha) hc hp.one_le (by rw [hcu]; exact hm.2) hM
    (by rwa [hcu]) (by rwa [hcu]) (lt_of_not_ge hc')
  unfold qOrd
  rw [if_neg hnr]
  exact ⟨_,Trim.make ha hp htq hqa (lt_of_not_ge hn) hz he.1 he.2.1 he.2.2⟩


theorem step_small (hS : IsEvenIndep t N S) (hy : y ∈ S) (hd : d ∣ oddPart y) :
    2*d ≤ y := by
  have hp := (mem_Icc.mp (hS.1.1 hy)).1
  have hu : 0 < oddPart y := by
    by_contra! h
    have := twoPart_mul_oddPart y
    rw [show oddPart y = 0 by omega, mul_zero] at this
    omega
  exact (Nat.mul_le_mul (twoPart_ge_two_of_even hp (hS.2 y hy)) (Nat.le_of_dvd hu hd)).trans_eq
    (twoPart_mul_oddPart y)

theorem marker_M (hpm : isProspMarker t N S x z) :
    let M := z / oddPart x
    (M = twoPart x - 1 ∨ M = twoPart x + 1) ∧ z = M*oddPart x := by
  have hu : 0 < oddPart x := by
    have := hpm.2.2.1
    unfold U₀_val at this
    omega
  have h : ∃ M, (M = twoPart x - 1 ∨ M = twoPart x + 1) ∧ z = M*oddPart x := by
    rcases hpm.2.2.2.2 with he | he
    · exact ⟨_,Or.inl rfl,by rw [Nat.sub_mul,one_mul,twoPart_mul_oddPart]; omega⟩
    · exact ⟨_,Or.inr rfl,by rw [Nat.add_mul,one_mul,twoPart_mul_oddPart,he]⟩
  obtain ⟨M,hm,hz⟩ := h
  dsimp only
  rw [hz,Nat.mul_div_cancel _ hu]
  exact ⟨hm,rfl⟩

theorem actual_contact (ht : 2 ≤ t) (hN : N₀_val t ≤ N) (hS : IsEvenIndep t N S)
    (hy : y ∈ S) (hz : z ∈ oddIcc N) (hyz : y = z+d ∨ z = y+d) (hd : d ∣ oddPart y)
    (hfree : ¬ isProhibitedStep t N S z d) (hpm : isProspMarker t N S x z)
    (hpos : 0 < price) (hr : Reduction t (z / oddPart x) (qOrd t N S x) d (QOrd t N S y) price) :
    Contact N (48*(K_val t)^2) (a_val t) (b₀_val t) y z d price := by
  have hx := hpm.1
  have hxm := mem_Icc.mp (hS.1.1 hx)
  have he := twoPart_mul_oddPart x
  have hx' : twoPart x * oddPart x ∈ S := he.symm ▸ hx
  have hcN := (Nat.le_of_dvd hxm.1 (twoPart_dvd x)).trans hxm.2
  obtain ⟨hm,hz'⟩ := marker_M hpm
  obtain ⟨_,hq,hqu,hu,hc,_⟩ := active_marker_props ht hN hS hx hpm.2.1 hpm.2.2.1 hpm.2.2.2.1
  have hQ : 2 * log ((y:ℝ)/twoPart y) - kOrd t N S y - 2*b₀_val t ≤ QOrd t N S y := by
    have hu' : (y:ℝ)/twoPart y = (oddPart y:ℝ) := by
      rw [div_eq_iff (by exact_mod_cast (twoPart_pos y).ne'),mul_comm]
      exact_mod_cast (twoPart_mul_oddPart y).symm
    rw [hu']
    exact le_max_right _ _
  have hn : 0 < N := by omega
  exact contact_of_reduction (c := x.factorization 2) ht hn hS.1 hx' hy hc hcN hm
    (odd_oddPart (show 0 < x by omega).ne') hpm.2.2.1 hu hq hqu (actual_trim hS hpm hm hz') hz'
    (mem_Icc.mp (mem_filter.mp hz).1).2 hyz (step_small hS hy hd) (le_max_left _ _)
    hQ (actual_loss ht hN hS hy hyz hfree) hpos hr

#print axioms lost_le
#print axioms count_two
#print axioms actual_loss
#print axioms actual_trim
#print axioms step_small
#print axioms marker_M
#print axioms actual_contact

end Erdos635.Ordinary
