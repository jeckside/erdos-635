import Erdos635.CodexOrdinarySum
import Erdos635.OrdinaryContacts
import Erdos635.Setup

/-! Local input for the ordinary-contact sum. The step, its endpoint, the
loss parameter of the sender and the trimming conditions are kept separate. -/

namespace Erdos635.Ordinary
open Real Finset
open scoped ArithmeticFunction

variable {N K C M u q y z d A B J : ℕ} {a b₀ b price k Q : ℝ}

theorem band_bounds (hA : 2 ≤ A) (hz : (z : ℝ) ∈ intervalI N A) :
    (N : ℝ) ≤ 3 * z ∧ (N : ℝ) - z ≤ 2*N/A := by
  obtain ⟨hl, hh⟩ := hz
  have ha : (2 : ℝ) ≤ A := by exact_mod_cast hA
  have h1 : (1:ℝ)/3 ≤ ((A:ℝ)-1)/(A+1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hn := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) N)
  have hl' : ((A : ℝ) - 1) * N < z * ((A : ℝ)+1) := by
    rw [div_mul_eq_mul_div] at hl
    exact (div_lt_iff₀ (by positivity)).mp hl
  have hh' : (z : ℝ) * A ≤ ((A : ℝ)-1) * N := by
    rw [div_mul_eq_mul_div] at hh
    exact (le_div_iff₀ (by linarith)).mp hh
  have hz' : (z : ℝ) ≤ N := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < A by linarith)
    linarith [(Nat.cast_nonneg (α := ℝ) N)]
  refine ⟨by linarith, ?_⟩
  rw [le_div_iff₀ (by linarith)]
  linarith

def BandLoss (N y : ℕ) (k : ℝ) : Prop :=
  k ≤ 0 ∨ ∃ B : ℕ, 2 ≤ B ∧ (y : ℝ) ∈ intervalI N B ∧ k ≤ 2 * log B

def SingleLoss (N y : ℕ) (k : ℝ) : Prop :=
  k ≤ 0 ∨ ∃ B : ℕ, 2 ≤ B ∧ (y : ℝ) ∈ intervalI N B ∧ k ≤ log B

theorem SingleLoss.band (h : SingleLoss N y k) : BandLoss N y k := by
  rcases h with hk | ⟨B,hB,hy,hk⟩
  · exact Or.inl hk
  have hl : 0 ≤ log (B:ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ B by omega))
  exact Or.inr ⟨B,hB,hy,by linarith⟩

theorem center_plain (hl : BandLoss N y k) (hy : y ≤ 2*z) (hd : y ≤ z+J) :
    ∃ sh, CenterOK N J z sh k 0 := by
  rcases hl with hk | ⟨B,hB,hb,hk⟩
  · exact ⟨false, by simp [CenterOK, hk]⟩
  have hy' : (y : ℝ) ≤ 2*z := by exact_mod_cast hy
  have hd' : (y : ℝ) ≤ z + (J:ℝ) := by exact_mod_cast hd
  obtain ⟨h₁,h₂⟩ := band_bounds hB hb
  refine ⟨true, ?_⟩
  simp only [CenterOK, if_true]
  exact ⟨B, by positivity, by linarith, by linarith, by linarith⟩

theorem center_shifted (hA : 2 ≤ A) (hz : (z:ℝ) ∈ intervalI N A)
    (hq : 1 ≤ q) (hqa : q ≤ A) (hk : SingleLoss N y k) (hd : y ≤ z+J) :
    CenterOK N J z true k (log q) := by
  have hq' : 0 < (q:ℝ) := by positivity
  have hl := log_le_log hq' (show (q:ℝ) ≤ A by exact_mod_cast hqa)
  have hA' : 0 ≤ log (A:ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ A by omega))
  have hd' : (y : ℝ) ≤ z + (J:ℝ) := by exact_mod_cast hd
  obtain ⟨h₁,h₂⟩ := band_bounds hA hz
  simp only [CenterOK, if_true]
  rcases hk with h | ⟨B,hB,hy,h⟩
  · exact ⟨A, by positivity, by linarith, by linarith, by linarith⟩
  rcases le_total A B with hle | hle
  · have hb := log_le_log (by positivity : 0 < (A:ℝ)) (by exact_mod_cast hle : (A:ℝ) ≤ B)
    exact ⟨B, by positivity, by linarith, by linarith, by linarith [(band_bounds hB hy).2]⟩
  · have hb := log_le_log (by positivity : 0 < (B:ℝ)) (by exact_mod_cast hle : (B:ℝ) ≤ A)
    exact ⟨A, by positivity, by linarith, by linarith, by linarith⟩

theorem height_bound (hq : 1 ≤ q) (hC : C ≤ 2*M) (hu : u ≤ K*C*q)
    (hz : z = M*u) (hs : q^2 ≤ 3*z) (hy : y ≤ 2*z) :
    y ≤ 48*K^2 * M^4 := by
  have hu' : u ≤ 2*K*M*q := hu.trans (by
    calc
      _ ≤ K*(2*M)*q := Nat.mul_le_mul_right q (Nat.mul_le_mul_left K hC)
      _ = _ := by ring)
  have hz' : z ≤ 2*K*M^2*q := by
    rw [hz]
    exact (Nat.mul_le_mul_left M hu').trans_eq (by ring)
  have hq' : q ≤ 6*K*M^2 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < q by omega)
    rw [← pow_two]
    exact hs.trans ((Nat.mul_le_mul_left 3 hz').trans_eq (by ring))
  calc
    _ ≤ 2 * (2*K*M^2*(6*K*M^2)) := hy.trans (Nat.mul_le_mul_left _ (hz'.trans
      (Nat.mul_le_mul_left _ hq')))
    _ = 24 * K^2 * M^4 := by ring
    _ ≤ _ := by gcongr; norm_num


structure Edge (N K M u q y z d : ℕ) (b₀ k Q : ℝ) : Prop where
  hm : labelM N M
  ho : Odd M
  hu : 0 < u
  hz : z = M*u
  hzN : z ≤ N
  hq : 1 ≤ q
  hyz : y = z+d ∨ z = y+d
  hsize : 2*z ≤ 3*y
  hlow : y ≤ 2*z
  hheight : y ≤ 48*K^2 * M^4
  hL : log (M:ℝ) ≤ Q
  hQ : 2 * log ((y:ℝ)/twoPart y) - k - 2*b₀ ≤ Q

theorem Edge.of_step {c : ℕ} (hc : 4 ≤ 2^c) (hcN : 2^c ≤ N)
    (hM : M = 2^c - 1 ∨ M = 2^c + 1)
    (hu : 0 < u) (hu' : u ≤ K*2^c*q) (hz : z = M*u) (hzN : z ≤ N) (hq : 1 ≤ q)
    (hs : q^2 ≤ 3*z) (hyz : y = z+d ∨ z = y+d) (hy : 2*d ≤ y)
    (hL : log (6*(y:ℝ)) ≤ Q)
    (hQ : 2 * log ((y:ℝ)/twoPart y) - k - 2*b₀ ≤ Q) :
    Edge N K M u q y z d b₀ k Q := by
  have hc' : 1 ≤ c := by
    by_contra! h
    have := show c = 0 by omega
    simp [this] at hc
  have hm : 2 ≤ M := by omega
  have he : Even (2^c : ℕ) := even_two.pow_of_ne_zero (by omega)
  have ho : Odd M := by
    rcases he with ⟨r, hr⟩
    rcases hM with h | h
    · exact ⟨r-1, by omega⟩
    · exact ⟨r, by omega⟩
  have hsize : 2*z ≤ 3*y := by omega
  have hlow : y ≤ 2*z := by omega
  have hmz : M ≤ z := hz.symm ▸ Nat.le_mul_of_pos_right _ hu
  refine ⟨⟨hm,c,hc',hcN,by omega⟩,ho,hu,hz,hzN,hq,hyz,hsize,hlow,
    height_bound hq (by omega) hu' hz hs hlow, ?_, hQ⟩
  exact (log_le_log (by positivity) (show (M:ℝ) ≤ 6*y by
    exact_mod_cast (show M ≤ 6*y by omega))).trans hL

variable (he : Edge N K M u q y z d b₀ k Q)
include he

theorem Edge.sign : ∃ sg, (y:ℤ) = z + offset d sg := by
  rcases he.hyz with h | h
  · exact ⟨true, by simp [offset, h]⟩
  · exact ⟨false, by simp [offset, h]⟩

theorem Edge.main (hd : d ∣ M)
    (hc : (q = 1 ∧ BandLoss N y k) ∨
      (∃ A : ℕ, 2 ≤ A ∧ q ≤ A ∧ (z:ℝ) ∈ intervalI N A ∧ SingleLoss N y k))
    (hprice : price ≤ Λ d * max 0 (1 / Q - 1 / (2 * log (M:ℝ) + log q + a))) :
    Contact N (48*K^2) a b₀ y z d price := by
  have hm := he.hm.1
  have hy : y ≤ z+M := by
    have := Nat.le_of_dvd (show 0 < M by omega) hd
    have := he.hyz
    omega
  obtain ⟨sg, hsg⟩ := he.sign
  have hcent : ∃ sh, CenterOK N M z sh k (log q) := by
    rcases hc with ⟨hq,hk⟩ | ⟨A,hA,hqa,hz,hk⟩
    · rw [hq,Nat.cast_one,log_one]
      exact center_plain hk he.hlow hy
    · exact ⟨true,center_shifted hA hz he.hq hqa hk hy⟩
  obtain ⟨sh,hsh⟩ := hcent
  have hz : 0 < z := by rw [he.hz]; exact Nat.mul_pos (by omega) he.hu
  exact ⟨M,d,false,sh,sg,_,he.hm,hd,le_rfl,he.ho,rfl,hsg,hprice,hz,he.hzN,
    ⟨u,he.hz⟩,he.hsize,he.hheight,Q,k,log q,log_nonneg (by exact_mod_cast he.hq),
    he.hL,he.hQ,hsh,le_rfl⟩

theorem Edge.extra (ha : 0 ≤ a) (hb : 0 ≤ b) (ho : Odd q)
    (hd : d = q ^ (M.factorization q + 1)) (hqm : q ∣ M) (hqu : q ∣ u)
    (hk : BandLoss N y k) (hpos : 0 < 2 * log (M:ℝ) + log q - b)
    (hprice : price ≤ Λ d * max 0 (1 / Q - 1 / (2 * log (M:ℝ) + log q - b))) :
    Contact N (48*K^2) a b₀ y z d price := by
  have hm := he.hm.1
  have hq := he.hq
  have hd' : d ∣ M*q := by
    rw [hd,pow_succ]
    exact Nat.mul_dvd_mul (Nat.ordProj_dvd M q) (dvd_refl q)
  have hy : y ≤ z+M*q := by
    have := Nat.le_of_dvd (show 0 < M*q by positivity) hd'
    have := he.hyz
    omega
  obtain ⟨sh,hsh⟩ := center_plain hk he.hlow hy
  obtain ⟨sg,hsg⟩ := he.sign
  have hz : 0 < z := by rw [he.hz]; exact Nat.mul_pos (by omega) he.hu
  have hz' : M*q ∣ z := by rw [he.hz]; exact Nat.mul_dvd_mul_left _ hqu
  have hΛ : Λ d = Λ q := by
    rw [hd,ArithmeticFunction.vonMangoldt_apply_pow (Nat.succ_ne_zero _)]
  rw [hΛ] at hprice
  refine ⟨M,q,true,sh,sg,_,he.hm,hqm,Nat.le_mul_of_pos_right _ hq,he.ho.mul ho,hd,hsg,
    hprice,hz,he.hzN,hz',he.hsize,he.hheight,Q,k,0,le_rfl,he.hL,he.hQ,hsh,?_⟩
  apply max_le_max le_rfl
  apply sub_le_sub_left
  apply one_div_le_one_div_of_le hpos
  simp only [coeff,if_true,Nat.cast_mul,log_mul (by positivity : (M:ℝ) ≠ 0)
    (by positivity : (q:ℝ) ≠ 0)]
  linarith [log_nonneg (show (1:ℝ) ≤ q by exact_mod_cast hq)]

#print axioms band_bounds
#print axioms SingleLoss.band
#print axioms center_plain
#print axioms center_shifted
#print axioms height_bound
#print axioms Edge.of_step
#print axioms Edge.sign
#print axioms Edge.main
#print axioms Edge.extra

end Erdos635.Ordinary
