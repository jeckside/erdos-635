import Erdos635.CodexOrdinaryActual
import Erdos635.SlotCapacity

/-! E1 reservations coinciding with a positive-loss marker.
The dyadic index is below the cube root of N. A large exceptional
prime of a sender must divide the marker coefficient. -/

namespace Erdos635.E1

open Real Finset

def Shift (t N : ℕ) (S : Finset ℕ) (y : ℕ) : Prop :=
  hasRetainedRes t N y ∧ hasRetainedMarker t N S (resSlot y) ∧
  qOrd t N S (markerWinner t N S (resSlot y)) ≠ 1

variable {t N M y x z q p : ℕ} {S : Finset ℕ}

private theorem marker_band (hS : IsEvenIndep t N S)
    (hpm : isProspMarker t N S x z)
    (hM : M = twoPart x - 1 ∨ M = twoPart x + 1) (hz : z = M*oddPart x)
    (hq : qOrd t N S x ≠ 1) :
    ∃ A, A^3 < N ∧ (∃ a : ℕ, 1 ≤ a ∧ A = 2^a) ∧
      (z:ℝ) ∈ intervalI N A ∧ qOrd t N S x ∣ A - 1 := by
  classical
  obtain ⟨hx,ho,hu,hs,_⟩ := hpm
  have hnr : ¬ (¬ hasAnyLossGeT t N S x ∨ isResetOrd t N S x) := by
    intro h
    exact hq (by simp [qOrd,h])
  have h := not_not.mp (not_or.mp hnr).1
  have hr := (not_or.mp hnr).2
  have hsp : 0 < sPrelim t N S x := by
    unfold sOrd kOrd at hs
    rwa [if_neg hr] at hs
  have hm := mem_Icc.mp (hS.1.1 hx)
  have hc := twoPart_ge_two_of_even hm.1 (hS.2 x hx)
  have hh := lossTriple_spec h
  have hqa := (Ordinary.lost_le hh).1
  obtain ⟨hp,_,_,_,ha,_⟩ := hh
  unfold isResetOrd at hr
  have hno := fun hc' => hr ⟨ho,hu,hsp,h,hc'⟩
  obtain ⟨hn,hh⟩ := not_or.mp hno
  obtain ⟨hg,hc'⟩ := not_or.mp hh
  obtain ⟨hl,hu'⟩ := not_not.mp hg
  have hcu := twoPart_mul_oddPart x
  have he := eq5_marker_properties (t := t) (N := N) (u := oddPart x)
    (Ordinary.dyadic_two ha) hc hp.one_le (by rw [hcu]; exact hm.2) hM
    (by rwa [hcu]) (by rwa [hcu]) (lt_of_not_ge hc')
  refine ⟨_,lt_of_not_ge hn,ha,?_,?_⟩
  · rw [hz]
    simpa using he.1 0 (by rw [abs_zero]; unfold P_val; positivity)
  · unfold qOrd
    rwa [if_neg hnr]

private theorem shift_index (ht : 2 ≤ t) (hN : N₀_val t ≤ N) (hS : IsEvenIndep t N S)
    (hy : y ∈ S) (hs : Shift t N S y) :
    (twoPart y)^3 < N ∧ qOrd t N S (markerWinner t N S (resSlot y)) ∣ twoPart y - 1 := by
  have hpm := (markerWinner_spec hs.2.1.2).1
  obtain ⟨hm,hz⟩ := Ordinary.marker_M hpm
  obtain ⟨A,hAN,ha,hza,hq⟩ := marker_band hS hpm hm hz hs.2.2
  have hym := mem_Icc.mp (hS.1.1 hy)
  have hr := (resSlot_props ht hN hym.1 hym.2 (hS.2 y hy) hs.1.1).1
  have hg := twoPart_ge_two_of_even hym.1 (hS.2 y hy)
  have hj : 1 ≤ y.factorization 2 := by
    by_contra! h
    simp [twoPart,show y.factorization 2 = 0 by omega] at hg
  have hn : 0 < N := by omega
  have he : A = twoPart y := Ordinary.dyadic_unique hn ha ⟨y.factorization 2,hj,rfl⟩ hza hr
  rw [← he]
  exact ⟨hAN,hq⟩

theorem shift_dyadic (ht : 2 ≤ t) (hN : N₀_val t ≤ N) (hS : IsEvenIndep t N S)
    (hy : y ∈ S) (hs : Shift t N S y) : (twoPart y)^3 < N :=
  (shift_index ht hN hS hy hs).1

private theorem cofactor_le (hN : N₀_val t ≤ N) (hx : x ≤ N)
    (hq : 1 ≤ q) (hqu : q ∣ oddPart x) (hu : oddPart x ≤ K_val t * twoPart x * q) :
    ∃ v, oddPart x = q*v ∧ (v:ℝ) ≤ P_val t N := by
  obtain ⟨v,hv⟩ := hqu
  refine ⟨v,hv,?_⟩
  have hv' : v ≤ K_val t * twoPart x := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < q by omega)
    rw [mul_comm v,← hv]
    exact hu
  have hvu : v ≤ oddPart x := hv.symm ▸ Nat.le_mul_of_pos_left _ hq
  have h1 : v^2 ≤ K_val t * N := by
    rw [pow_two]
    calc
      _ ≤ K_val t * twoPart x * oddPart x := Nat.mul_le_mul hv' hvu
      _ ≤ _ := by rw [mul_assoc, twoPart_mul_oddPart]; exact Nat.mul_le_mul_left _ hx
  have h2 : (v : ℝ)^2 ≤ (K_val t : ℝ) * N := by exact_mod_cast h1
  have hK : (K_val t : ℝ) ≤ (H_val t : ℝ)^2 := by
    have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) (sqrt_K_lt_H t).le 2
    rwa [Real.sq_sqrt (Nat.cast_nonneg _)] at hh
  have h3 : (v : ℝ)^2 ≤ (P_val t N)^2 := by
    unfold P_val
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    exact h2.trans (mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg _))
  nlinarith [P_val_pos hN]


private theorem shift_prime (ht : 2 ≤ t) (hN : N₀_val t ≤ N) (hS : IsEvenIndep t N S)
    (hy : y ∈ S) (hs : Shift t N S y) (hp : Nat.Prime p) (hpo : Odd p)
    (hP : P_val t N ≤ ((N-y:ℕ):ℝ)) (htop : N-y < p^y.factorization p) :
    ∃ M, Ordinary.labelM N M ∧ M ≤ N ∧ p ∣ M := by
  let x := markerWinner t N S (resSlot y)
  let q := qOrd t N S x
  let M := resSlot y / oddPart x
  have hpm : isProspMarker t N S x (resSlot y) := (markerWinner_spec hs.2.1.2).1
  obtain ⟨hm,hz⟩ := Ordinary.marker_M hpm
  obtain ⟨hx,ho,hu,hsupp,_⟩ := hpm
  have hxm := mem_Icc.mp (hS.1.1 hx)
  obtain ⟨_,hq,hqu,hub,hc,_⟩ := active_marker_props ht hN hS hx ho hu hsupp
  change M = twoPart x - 1 ∨ M = twoPart x + 1 at hm
  change resSlot y = M * oddPart x at hz
  have hcN := (Nat.le_of_dvd hxm.1 (twoPart_dvd x)).trans hxm.2
  have hc' : 1 ≤ x.factorization 2 := by
    by_contra! h
    simp [twoPart,show x.factorization 2 = 0 by omega] at hc
  have hmN : M ≤ N := by
    have hym := mem_Icc.mp (hS.1.1 hy)
    have hz' := (resSlot_props ht hN hym.1 hym.2 (hS.2 y hy) hs.1.1).2.1
    have hu' := oddPart_pos_of_pos hxm.1
    exact (Nat.le_mul_of_pos_right _ hu').trans (hz ▸ (mem_Icc.mp (mem_filter.mp hz').1).2)
  refine ⟨M,⟨by omega,x.factorization 2,hc',hcN,?_⟩,hmN,?_⟩
  · change M + 1 = twoPart x ∨ M = twoPart x + 1
    omega
  obtain ⟨v,hv,hvP⟩ := cofactor_le hN hxm.2 hq hqu hub
  have hv0 : 0 < v := by
    have hxp := oddPart_pos_of_pos hxm.1
    by_contra! h
    rw [hv, show v = 0 by omega,mul_zero] at hxp
    omega
  obtain ⟨a,ha⟩ := (shift_index ht hN hS hy hs).2
  change twoPart y - 1 = q * a at ha
  change oddPart x = q*v at hv
  have hd : oddPart y ∣ M*v := by
    refine ⟨a,?_⟩
    apply Nat.eq_of_mul_eq_mul_left (show 0 < q from hq)
    unfold resSlot at hz
    rw [ha,hv] at hz
    calc
      q*(M*v) = M*(q*v) := by ring
      _ = q*a*oddPart y := hz.symm
      _ = _ := by ring
  have hcop : Nat.Coprime (p ^ y.factorization p) (twoPart y) :=
    ((Nat.coprime_two_right.mpr hpo).pow_right _).pow_left _
  have hdiv : p ^ y.factorization p ∣ oddPart y :=
    hcop.dvd_of_dvd_mul_left (by rw [twoPart_mul_oddPart]; exact Nat.ordProj_dvd _ _)
  by_contra hnd
  have hdiv' := ((hp.coprime_iff_not_dvd.mpr hnd).pow_left _).dvd_of_dvd_mul_left (hdiv.trans hd)
  have he : p ^ y.factorization p ≤ v := Nat.le_of_dvd hv0 hdiv'
  have hl : (N - y:ℕ) < v := htop.trans_le he
  exact (not_lt_of_ge (hvP.trans hP)) (by exact_mod_cast hl)


private theorem count_primes (hM : 0 < M) (hMN : M ≤ N) (R : Finset ℕ)
    (h : ∀ p ∈ R, p.Prime ∧ p ∣ M ∧ p^14 > N) : R.card ≤ 13 := by
  rcases R.eq_empty_or_nonempty with hem | hn
  · simp [hem]
  let B := R.min' hn
  have hB := h B (R.min'_mem hn)
  have hc := card_large_prime_pow_divisors_lt (S_p := R) hM hB.1.one_le
    (hMN.trans_lt hB.2.2) (fun p hp => (h p hp).1) (by
      intro p hp
      have hh := h p hp
      have he : 1 ≤ M.factorization p :=
        (hh.1.pow_dvd_iff_le_factorization hM.ne').mp (by simpa using hh.2.1)
      exact (R.min'_le p hp).trans (Nat.le_self_pow (by omega) _))
  omega

private theorem fixed_bad_card (hM : 0 < M) (hMN : M ≤ N)
    (X : Finset ℕ) (P : ℕ → ℕ)
    (h : ∀ y ∈ X, 0 < y ∧ y < N ∧ (P y).Prime ∧ P y ∣ M ∧ P y^14 > N ∧
      N-y < P y ^ y.factorization (P y)) : X.card ≤ 169 := by
  let R := X.image P
  have hc := count_primes hM hMN R (by
    intro p hp
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hp
    obtain ⟨_,_,hpr,hd,hbig,_⟩ := h y hy
    exact ⟨hpr,hd,hbig⟩)
  let f := fun y : ℕ => (P y, y.factorization (P y))
  have hi : Set.InjOn f X := by
    intro x hx y hy he
    obtain ⟨h1,h2⟩ := Prod.mk.inj he
    obtain ⟨_,hxn,_,_,_,hrx⟩ := h x hx
    obtain ⟨_,hyn,_,_,_,hry⟩ := h y hy
    have hh : P x ^ x.factorization (P x) = P y ^ y.factorization (P y) :=
      congrArg₂ (fun a b : ℕ => a^b) h1 h2
    exact eq_of_dvd_and_near_top hxn.le hyn.le hrx (by rwa [hh])
      (Nat.ordProj_dvd _ _) (by rw [hh]; exact Nat.ordProj_dvd _ _)
  have hsub : X.image f ⊆ R ×ˢ (Icc 1 13) := by
    intro e he
    obtain ⟨y,hy,rfl⟩ := mem_image.mp he
    obtain ⟨hy0,hyn,hp,_,hbig,hr⟩ := h y hy
    have hlt : y.factorization (P y) < 14 := by
      by_contra! hge
      exact hbig.not_ge ((Nat.pow_le_pow_right hp.pos hge).trans
        ((Nat.ordProj_le _ hy0.ne').trans hyn.le))
    have hgt : 1 ≤ y.factorization (P y) := by
      by_contra! hzero
      rw [show y.factorization (P y) = 0 by omega, pow_zero] at hr
      omega
    exact mem_product.mpr ⟨mem_image_of_mem P hy,mem_Icc.mpr ⟨hgt,show y.factorization (P y) ≤ 13 by omega⟩⟩
  rw [← card_image_of_injOn hi]
  refine (card_le_card hsub).trans ?_
  rw [card_product]
  have h13 : (Icc 1 13 : Finset ℕ).card = 13 := by simp
  rw [h13]
  omega


/-- For each coefficient M there are at most thirteen possible large
primes and thirteen exponents. A given pair determines its last multiple. -/
theorem bad_card (ht : 2 ≤ t) (hN : N₀_val t ≤ N) (hS : IsEvenIndep t N S)
    (X : Finset ℕ) (hX : X ⊆ S)
    (hbad : ∀ y ∈ X, Shift t N S y ∧ ∃ p : ℕ, Nat.Prime p ∧ Odd p ∧ p^14 > N ∧
      P_val t N ≤ ((N-y:ℕ):ℝ) ∧ N-y < p^y.factorization p) :
    (X.card:ℝ) ≤ 676 * log (N:ℝ) := by
  classical
  have hn : 0 < N := by have := (N₀_ge_million t).trans hN; omega
  choose! P hp using fun y hy => (hbad y hy).2
  have hdata : ∀ y ∈ X, ∃ M, Ordinary.labelM N M ∧ M ≤ N ∧ P y ∣ M := by
    intro y hy
    obtain ⟨hpr,hpo,_,hry,htop⟩ := hp y hy
    exact shift_prime ht hN hS (hX hy) (hbad y hy).1 hpr hpo hry htop
  choose! M hm using hdata
  have hcard : ((X.image M).card:ℝ) ≤ 4 * log N := by
    have hc := Ordinary.labelM_card X M (fun y hy => (hm y hy).1)
    have hc' : ((X.image M).card:ℝ) ≤ 2 * (Nat.log 2 N:ℝ) := by exact_mod_cast hc
    linarith [Collision.n_log_le hn]
  have h := sum_fibers_const X (fun _ => (1:ℝ)) M (X.image M)
    (fun y hy => mem_image_of_mem _ hy) 169 (by
      intro m hmem
      obtain ⟨r, hr, rfl⟩ := mem_image.mp hmem
      have hmr := hm r hr
      have hmr' : 0 < M r := by have := hmr.1.1; omega
      have hfix := fixed_bad_card hmr' hmr.2.1 (X.filter (fun y => M y = M r)) P (by
        intro y hy
        obtain ⟨hxy,he⟩ := mem_filter.mp hy
        obtain ⟨hpr,_,hbig,hl,hr'⟩ := hp y hxy
        have hyl := (mem_Icc.mp (hS.1.1 (hX hxy))).1
        have hgt : 0 < N-y := by exact_mod_cast (P_val_pos hN).trans_le hl
        exact ⟨hyl,by omega,hpr,by rw [← he]; exact (hm y hxy).2.2,hbig,hr'⟩)
      simp only [sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast hfix)
  simp only [sum_const,nsmul_eq_mul,mul_one] at h
  linarith



#print axioms shift_dyadic
#print axioms bad_card

end Erdos635.E1
