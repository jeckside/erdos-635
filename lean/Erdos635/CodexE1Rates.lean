import Erdos635.CodexE1Delivery

/-! E1. Every reduction in an actual standard or substituted step is charged. -/
namespace Erdos635.E1
open Real Finset
open scoped ArithmeticFunction

variable {N t x y z d p j A M q u : ℕ} {S : Finset ℕ} {σ : Bool}

theorem trim_index_le (h : Ordinary.Trim t N A M u q z) : A ≤ N := by
  have ha := Ordinary.dyadic_two h.hA
  have ha' : (2:ℝ) ≤ A := by exact_mod_cast ha
  have hh := (h.hnear (z+q) (Or.inl rfl)).2
  rw [Nat.cast_add,div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hh
  have hg := (Ordinary.band_bounds ha h.hzA).2
  rw [le_div_iff₀ (by positivity)] at hg
  have hq : (2:ℝ) ≤ q := by exact_mod_cast h.hp.two_le
  exact_mod_cast (show (A:ℝ) ≤ N by nlinarith)

theorem lost_charged (ht : 2 ≤ t) (hS : IsEvenIndep t N S) (h : E1Step N y p j)
    (hd : t ≤ p^j) (hz : z = if σ then y+p^j else y-p^j)
    (hp : isProhibitedStep t N S z (p^j)) :
    Charged t N y (p^j) σ := by
  obtain ⟨x, ⟨hx,hres,he⟩,hd'⟩ := hp
  have hx0 := mem_Icc.mp (hS.1.1 hx)
  have hc := twoPart_ge_two_of_even hx0.1 (hS.2 x hx)
  have hcN := (Nat.le_of_dvd hx0.1 (twoPart_dvd x)).trans hx0.2
  have hw := hres.2.2
  rw [he] at hw
  have hz' : twoPart x - 1 ∣ z := he ▸ dvd_mul_right _ (oddPart x)
  have hyz : z = y + p^j ∨ y = z + p^j := by
    have := step_le h
    cases σ <;> simp only [Bool.false_eq_true,if_false,if_true] at hz <;> omega
  have hb := (loss_structure_at_IA ht hc h.hp h.hj hd hd' hz' hyz hw.1 hw.2).1
  exact ⟨p,j,rfl,h,Or.inl ⟨x.factorization 2,hc,hcN,hb,hd'⟩⟩

def Change (t N z d : ℕ) : Prop :=
  ∃ M : ℕ, Ordinary.labelM N M ∧ M ≤ N ∧ M ∣ z ∧
    (d ∣ M ∨ ∃ q u A : ℕ, Ordinary.Trim t N A M u q z ∧ d = q^(M.factorization q + 1))

theorem rate_or_change (ht : 2 ≤ t) (hN : N₀_val t ≤ N) (hS : IsEvenIndep t N S)
    (hz : z ∈ oddIcc N) (hfree : ¬ isProhibitedStep t N S z d) :
    Λ d ≤ log N * stepRate t N S z d ∨ Change t N z d := by
  classical
  have hn := two_le_N hN
  have hz' := mem_Icc.mp (mem_filter.mp hz).1
  have hz0 : 0 < z := hz'.1
  have hJ : JVal N z ≤ log N :=
    log_le_log (by positivity) (min_le_left (N:ℝ) (4*(z:ℝ)))
  have hb : Λ d ≤ log N * (Λ d / JVal N z) := by
    rw [← mul_div_assoc,le_div_iff₀ (JVal_pos_of_mem_oddIcc hN hz),mul_comm (log _)]
    exact mul_le_mul_of_nonneg_left hJ ArithmeticFunction.vonMangoldt_nonneg
  unfold stepRate
  rw [if_neg hfree]
  by_cases hm : hasRetainedMarker t N S z
  · rw [if_pos hm]
    let x := markerWinner t N S z
    let M := z / oddPart x
    have hpm : isProspMarker t N S x z := (markerWinner_spec hm.2).1
    have hx := mem_Icc.mp (hS.1.1 hpm.1)
    have hc := (active_marker_props ht hN hS hpm.1 hpm.2.1 hpm.2.2.1 hpm.2.2.2.1).2.2.2.2.1
    have hcN := (Nat.le_of_dvd hx.1 (twoPart_dvd x)).trans hx.2
    have ha : 1 ≤ x.factorization 2 := by
      by_contra! h
      simp [twoPart,show x.factorization 2 = 0 by omega] at hc
    obtain ⟨hM,hzM⟩ := Ordinary.marker_M hpm
    have hl : Ordinary.labelM N M := by
      change M = twoPart x - 1 ∨ M = twoPart x + 1 at hM
      exact ⟨by omega,x.factorization 2,ha,hcN,
        (show M+1 = twoPart x ∨ M = twoPart x+1 by omega)⟩
    have hdiv : M ∣ z := ⟨oddPart x,hzM⟩
    have hmN := (Nat.le_of_dvd hz'.1 hdiv).trans hz'.2
    split_ifs with h₁ h₂
    · exact Or.inr ⟨M,hl,hmN,hdiv,Or.inl h₁⟩
    · obtain ⟨A,hA⟩ := Ordinary.actual_trim hS hpm hM hzM h₂.1
      exact Or.inr ⟨M,hl,hmN,hdiv,Or.inr ⟨_,_,A,hA,h₂.2⟩⟩
    · exact Or.inl hb
  · rw [if_neg hm]
    exact Or.inl hb

theorem change_charged (h : E1Step N y p j) (hz : z = if σ then y+p^j else y-p^j)
    (hc : Change t N z (p^j)) : Charged t N y (p^j) σ := by
  obtain ⟨M, hM, hmN, hd, hc⟩ := hc
  obtain ⟨hm,a,ha,haN,he⟩ := hM
  have ha' : 2 ≤ 2^a := Ordinary.dyadic_two ⟨a,ha,rfl⟩
  have hmk : p ∣ M → j ≤ M.factorization p + 1 → E1Marker N y p j σ := by
    intro hp hj
    refine ⟨a,M,ha',haN,he,hmN,hp,hj,?_⟩
    rw [hz] at hd
    cases σ <;> exact hd
  refine ⟨p,j,rfl,h,?_⟩
  rcases hc with hdiv | ⟨q,u,A,hA,heq⟩
  · exact Or.inr (hmk ((dvd_pow_self _ h.hj.ne').trans hdiv)
      (((h.hp.pow_dvd_iff_le_factorization (by omega : M ≠ 0)).mp hdiv).trans (Nat.le_succ _)))
  have hpq := (Nat.prime_dvd_prime_iff_eq h.hp hA.hp).mp
    (h.hp.dvd_of_dvd_pow (heq ▸ dvd_pow_self p h.hj.ne' : p ∣ q^(M.factorization q+1)))
  subst q
  have hj := Nat.pow_right_injective h.hp.one_lt heq
  by_cases hp : p ∣ M
  · exact Or.inr (hmk hp hj.le)
  rw [Nat.factorization_eq_zero_of_not_dvd hp,zero_add] at hj
  have hle := step_le h
  rw [hj,pow_one] at hle hz
  have hy : (y:ℝ) ∈ intervalI N A := hA.hnear y (by
    cases σ <;> simp only [Bool.false_eq_true,if_true,if_false] at hz <;> omega)
  rw [hj]
  have hb := Ordinary.dyadic_two hA.hA
  have hbN := trim_index_le hA
  obtain ⟨b,_,rfl⟩ := hA.hA
  exact Or.inl ⟨b,hb,hbN,hy,by rw [pow_one]; exact dvd_mul_of_dvd_right hA.hqa _⟩


theorem price_standard (ht : 2 ≤ t) (hN : N₀_val t ≤ N) (hS : IsEvenIndep t N S)
    (h : E1Step N y p j) (hd : t ≤ p^j) (hz : z ∈ oddIcc N)
    (he : z = if σ then y+p^j else y-p^j) :
    Λ (p^j) ≤ log N * stepRate t N S z (p^j) + fee t N y (p^j) σ := by
  classical
  by_cases hc : Charged t N y (p^j) σ
  · unfold fee
    rw [if_pos hc]
    exact le_add_of_nonneg_left (mul_nonneg (Z_pos hN).le (stepRate_nonneg ht hN hS hz))
  have hfree := fun hp => hc (lost_charged ht hS h hd he hp)
  have hl := (rate_or_change ht hN hS hz hfree).resolve_right (fun hr => hc (change_charged h he hr))
  exact hl.trans (le_add_of_nonneg_right (fee_nonneg _ _ _ _ _))

theorem price_subst (ht : 2 ≤ t) (hN : N₀_val t ≤ N) (hS : IsEvenIndep t N S)
    (hy : y ≤ N) (hz : z ∈ oddIcc N) (he : y = z+3*d)
    (hd : d ∣ y) (hr : N-y < d) (hp : P_val t N < (d:ℝ))
    (hf : ¬ isProhibitedStep t N S z d) :
    Λ d ≤ log N * stepRate t N S z d + lastFee N y d := by
  classical
  rcases rate_or_change ht hN hS hz hf with hl | ⟨M,hm,hmN,_,h⟩
  · exact hl.trans (le_add_of_nonneg_right (lastFee_nonneg _ _ _))
  have hh : Strip.Last N y z d := by
    refine ⟨hy,hr,hd,Or.inr (Or.inr he),M,hm,hmN,?_⟩
    rcases h with h | ⟨q,u,A,hA,hq⟩
    · exact Or.inl h
    refine Or.inr ⟨q,?_,hq⟩
    by_contra hn
    rw [Nat.factorization_eq_zero_of_not_dvd hn,zero_add,pow_one] at hq
    have hqP : (q:ℝ) ≤ P_val t N := by
      have hH : (1:ℝ) ≤ H_val t := by
        exact_mod_cast (show 1 ≤ H_val t from le_trans (by norm_num) (H_val_ge_ten t))
      exact (Real.le_sqrt_of_sq_le (show (q:ℝ)^2 ≤ N by exact_mod_cast hA.hqN)).trans
        (le_mul_of_one_le_left (sqrt_nonneg _) hH)
    rw [hq] at hp
    exact hp.not_ge hqP
  unfold lastFee
  rw [show y - 3*d = z by omega,if_pos hh]
  exact le_add_of_nonneg_left (mul_nonneg (Z_pos hN).le (stepRate_nonneg ht hN hS hz))

theorem usual (he : isUpperE1 t N y) (_hy0 : 0 < y)
    (hd : d ∣ oddPart y) (htd : t ≤ d) (hdp : IsPrimePow d)
    (hz : 0 < z) (hdz : d ∣ z) : d ∈ usualSteps t N z := by
  classical
  exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdz,hz.ne'⟩,htd,hdp,
    fun h => he.2.1 ⟨d,h,hd.trans (oddPart_dvd_self y)⟩⟩

theorem standard_piece (hS : IsEvenIndep t N S) (hy : y ∈ S)
    (he : isUpperE1 t N y) (htd : t ≤ d) (hd : d ∣ oddPart y) (hdp : IsPrimePow d)
    (hz : z ≤ N) (h : y = z+d ∨ z = y+d) :
    z ∈ oddIcc N ∧ piece t N S y d z = stepRate t N S z d := by
  classical
  have hy0 : 0 < y := (mem_Icc.mp (hS.1.1 hy)).1
  have hy' := hS.2 y hy
  have hd' := odd_of_dvd_odd (odd_oddPart hy0.ne') hd
  have hdy := hd.trans (oddPart_dvd_self y)
  have hsmall := Ordinary.step_small hS hy hd
  have hz0 : 0 < z := by omega
  have ho : Odd z := by
    obtain ⟨m,hm⟩ := hy'
    obtain ⟨n,hn⟩ := hd'
    rcases h with h | h
    · exact ⟨m-n-1, by omega⟩
    · exact ⟨m+n, by omega⟩
  have hdz : d ∣ z := by
    rcases h with h | h
    · rw [h] at hdy
      exact (Nat.dvd_add_iff_left (dvd_refl _)).mpr hdy
    · rw [h]
      exact dvd_add hdy (dvd_refl _)
  have hu := usual he hy0 hd htd hdp hz0 hdz
  have hw : y+d=z ∨ z+d=y := by omega
  exact ⟨mem_oddIcc_of hz0 hz ho,by simp [piece,hu,budgetWeight,hw]⟩

theorem subst_piece (hS : IsEvenIndep t N S) (hy : y ∈ S)
    (he : isUpperE1 t N y) (hom : isOmittedUpper y) (htd : t ≤ d)
    (hd : d ∣ oddPart y) (hdp : IsPrimePow d) (h3 : 3*d ∣ y) :
    let z := y - 3*d
    z ∈ oddIcc N ∧ piece t N S y d z = stepRate t N S z d ∧ y = z + 3*d := by
  classical
  let z := y-3*d
  have hym := mem_Icc.mp (hS.1.1 hy)
  have hy0 : 0 < y := hym.1
  have hy' := hS.2 y hy
  have hd' := odd_of_dvd_odd (odd_oddPart hy0.ne') hd
  have h4 : 4*d ∣ y := (Nat.mul_dvd_mul hom.1 hd).trans (by rw [twoPart_mul_oddPart])
  have h4' := Nat.le_of_dvd hy0 h4
  have hdz : d ∣ z := Nat.dvd_sub (hd.trans (oddPart_dvd_self y)) (dvd_mul_left _ _)
  have hz0 : 0 < z := by unfold z; omega
  have hze : y = z+3*d := by unfold z; omega
  have ho : Odd z := by
    obtain ⟨m,hm⟩ := hy'
    obtain ⟨n,hn⟩ := hd'
    exact ⟨m-3*n-2,by omega⟩
  have hu := usual he hy0 hd htd hdp hz0 hdz
  have hw : (y+3*d=z ∨ z+3*d=y) ∧ 4*d ∣ y ∧ 3*d ∣ y := ⟨Or.inr hze.symm,h4,h3⟩
  refine ⟨mem_oddIcc_of hz0 (by omega) ho,?_,hze⟩
  change piece t N S y d z = stepRate t N S z d
  unfold piece budgetWeight
  rw [if_pos hu,if_pos hw]
  exact ite_self _

#print axioms trim_index_le
#print axioms lost_charged
#print axioms rate_or_change
#print axioms change_charged
#print axioms price_standard
#print axioms price_subst
#print axioms usual
#print axioms standard_piece
#print axioms subst_piece

end Erdos635.E1
