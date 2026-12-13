import Erdos635.CodexOrdinaryLoss

/-! Ordinary deficits at the main steps and the extra prime-power level. -/
namespace Erdos635.Ordinary
open Real Finset
open scoped ArithmeticFunction

variable {t N M C u q y z d A B c p i : ℕ} {S : Finset ℕ} {price k Q : ℝ}

/-- The exceptional double loss with dyadic part 2 precludes the base step. -/
def SenderLoss (N y d : ℕ) (k : ℝ) : Prop :=
  k ≤ 0 ∨ ∃ p i B : ℕ, p.Prime ∧ (∃ b : ℕ, 1 ≤ b ∧ B = 2^b) ∧
    p ≤ B ∧ (y:ℝ) ∈ intervalI N B ∧ Nat.gcd y (B-1) = p^i ∧
    (k ≤ log p ∨ (k = 2*log p ∧ twoPart y = 2 ∧ d ≠ p))

theorem SenderLoss.band (h : SenderLoss N y d k) : BandLoss N y k := by
  rcases h with hk | ⟨p,i,B,hp,hB,hpb,hy,_,hk⟩
  · exact Or.inl hk
  have h₁ := log_le_log (by exact_mod_cast hp.pos : 0 < (p:ℝ)) (by exact_mod_cast hpb : (p:ℝ) ≤ B)
  have h₂ := log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast hp.one_le)
  refine Or.inr ⟨B,dyadic_two hB,hy,?_⟩
  rcases hk with h | ⟨h,_,_⟩ <;> linarith

theorem SenderLoss.local_bound (h : SenderLoss N y d k) (hN : 0 < N)
    (ht : Trim t N A M u q z) (hqu : q ∣ u) (hz : z = M*u)
    (hyz : y = z+d ∨ z = y+d) (hd : d = q) : k ≤ log q := by
  subst d
  rcases h with hk | ⟨p,i,B,hp,hB,_,hy,hg,hk⟩
  · exact hk.trans (log_nonneg (by exact_mod_cast ht.hp.one_le))
  have he := ht.same_base hN hqu hz hyz hp hB hy hg
  rw [← he]
  exact hk.resolve_right (fun h => h.2.2 he.symm)

def Reduction (t M q d : ℕ) (Q price : ℝ) : Prop :=
  (d ∣ M ∧ price ≤ Λ d * max 0 (1 / Q - 1 / (2 * log (M:ℝ) + log q + a_val t))) ∨
  (1 < q ∧ d = q ^ (M.factorization q + 1) ∧
    price ≤ Λ d * max 0 (1 / Q - 1 / (2 * log (M:ℝ) + log q - b_val t)))

theorem Edge.main_shifted (ht : 2 ≤ t) (hN : 0 < N)
    (he : Edge N (K_val t) M u q y z d (b₀_val t) k Q)
    (hl : SenderLoss N y d k) (ha : Trim t N A M u q z) (hd : d ∣ M) (hpos : 0 < price)
    (hprice : price ≤ Λ d * max 0 (1 / Q - 1 / (2 * log (M:ℝ) + log q + a_val t))) :
    Contact N (48*(K_val t)^2) (a_val t) (b₀_val t) y z d price := by
  refine he.main hd (Or.inr ⟨A,dyadic_two ha.hA,ha.q_le,ha.hzA,?_⟩) hprice
  rcases hl with hk | ⟨p,i,B,hp,hB,hpb,hy,_,hk⟩
  · exact Or.inl hk
  rcases hk with hk | ⟨hk,hD,_⟩
  · exact Or.inr ⟨B,dyadic_two hB,hy,hk.trans (log_le_log
      (by exact_mod_cast hp.pos) (by exact_mod_cast hpb))⟩
  have hm := he.hm.1
  have hd' := Nat.le_of_dvd (show 0 < M by omega) hd
  have hdist : |(y:ℝ)-z| ≤ M := by
    have h₁ : (y:ℝ) ≤ z+(M:ℝ) := by
      exact_mod_cast (show y ≤ z+M by have := he.hyz; omega)
    have h₂ : (z:ℝ) ≤ y+(M:ℝ) := by
      exact_mod_cast (show z ≤ y+M by have := he.hyz; omega)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hQ := he.hQ
  rw [hk] at hQ
  have h := double_zero ht hN (dyadic_two ha.hA) (dyadic_two hB) hp.pos hpb ha.hp.one_lt
    hm he.hu he.hz ha.hzA hy he.hsize hdist ha.htrim ha.huA hD hQ
  have h₁ := log_pos (show (1:ℝ) < M by exact_mod_cast hm)
  have h₂ := log_pos (show (1:ℝ) < q by exact_mod_cast ha.hp.one_lt)
  exact (hpos.not_ge (no_price (by linarith [a_val_pos ht]) h hprice)).elim

theorem contact_of_reduction (ht : 2 ≤ t) (hN : 0 < N) (hS : IsValidSet t N S)
    (hx : 2^c*u ∈ S) (hy : y ∈ S)
    (hc : 4 ≤ 2^c) (hcN : 2^c ≤ N) (hM : M = 2^c-1 ∨ M = 2^c+1)
    (ho : Odd u) (hu0 : U₀_val t ≤ u) (hu : u ≤ K_val t * 2^c * q)
    (hq : 1 ≤ q) (hqu : q ∣ u)
    (ha : 1 < q → ∃ A, Trim t N A M u q z)
    (hz : z = M*u) (hzN : z ≤ N) (hyz : y = z+d ∨ z = y+d) (hd : 2*d ≤ y)
    (hL : log (6*(y:ℝ)) ≤ Q)
    (hQ : 2 * log ((y:ℝ)/twoPart y) - k - 2*b₀_val t ≤ Q)
    (hl : SenderLoss N y d k) (hpos : 0 < price) (hr : Reduction t M q d Q price) :
    Contact N (48*(K_val t)^2) (a_val t) (b₀_val t) y z d price := by
  have hU : 0 < u := lt_of_lt_of_le (by unfold U₀_val; omega : 0 < U₀_val t) hu0
  have hm : 2 ≤ M := by omega
  have hs : q^2 ≤ 3*z := by
    rcases eq_or_lt_of_le hq with h | h
    · have := Nat.mul_pos (by omega : 0 < M) hU
      rw [← h,one_pow]
      omega
    · obtain ⟨A,hA⟩ := ha h
      exact hA.sq
  have he := Edge.of_step hc hcN hM hU hu hz hzN hq hs hyz hd hL hQ
  rcases hr with ⟨hd,h⟩ | ⟨h₁,hd,h⟩
  · rcases eq_or_lt_of_le hq with hq | hq
    · exact he.main hd (Or.inl ⟨hq.symm,hl.band⟩) h
    · obtain ⟨A,hA⟩ := ha hq
      exact he.main_shifted ht hN hl hA hd hpos h
  · obtain ⟨A,hA⟩ := ha h₁
    have h₀ := extra_pos ht hm (by omega : 2^c ≤ 2*M) hq hu0 hu
    by_cases hqm : q ∣ M
    · have hqo : Odd q := by
        obtain ⟨r,hr⟩ := hqu
        rw [hr] at ho
        exact (Nat.odd_mul.mp ho).1
      exact he.extra (a_val_pos ht).le (b_val_nonneg ht) hqo hd hqm hqu hl.band h₀ h
    · have hdq : d = q := by simpa [Nat.factorization_eq_zero_of_not_dvd hqm] using hd
      have hk := hl.local_bound hN hA hqu hz hyz hdq
      rw [hdq] at hyz
      have hzero := extra_zero_of_step ht hS hx hy ho hA.hqt h₁ hqu hA.q_le
        hM hm hu hA.huA hz hyz he.hsize hk hQ
      exact (hpos.not_ge (no_price h₀ hzero h)).elim

#print axioms SenderLoss.band
#print axioms SenderLoss.local_bound
#print axioms Edge.main_shifted
#print axioms contact_of_reduction

end Erdos635.Ordinary
