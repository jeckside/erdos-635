import Erdos635.CodexOrdinaryGeometry
import Erdos635.CodexOrdinaryZero

/-! Trimming the marker gives sufficient separation for the two zero-cost
cases. This module does not need the choice of a particular marker winner. -/

namespace Erdos635.Ordinary
open Real Finset
open scoped ArithmeticFunction

variable {t N M C u q y z d A B c v : ℕ} {S : Finset ℕ} {price k Q : ℝ}

theorem a_lower (ht : 2 ≤ t) :
    2 * log (K_val t : ℝ) + log 2 + b_val t ≤ a_val t := by
  have hk := log_nonneg (show (1:ℝ) ≤ K_val t by exact_mod_cast K_val_ge_seven t)
  have hl := log_nonneg (show (1:ℝ) ≤ 12 by norm_num)
  unfold a_val
  linarith [b_val_nonneg ht, b₀_val_nonneg ht, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem extra_pos (ht : 2 ≤ t) (hM : 2 ≤ M) (hC : C ≤ 2*M) (hq : 1 ≤ q)
    (hu : U₀_val t ≤ u) (hv : u ≤ K_val t * C * q) :
    0 < 2 * log (M:ℝ) + log q - b_val t := by
  have hK := K_val_ge_seven t
  have h1 : exp (a_val t) ≤ (u:ℝ) := by
    refine (Nat.le_ceil _).trans ?_
    have h2 : Nat.ceil (exp (a_val t)) ≤ u := by unfold U₀_val at hu; omega
    exact_mod_cast h2
  have h2 : (u:ℝ) ≤ K_val t * (2*(M:ℝ)) * q := by
    exact_mod_cast hv.trans (Nat.mul_le_mul_right q (Nat.mul_le_mul_left _ hC))
  have hl := log_le_log (exp_pos _) (h1.trans h2)
  rw [log_exp, log_mul (by positivity) (by positivity), log_mul (by positivity)
    (by positivity), log_mul (by norm_num) (by positivity)] at hl
  have hm := log_pos (show (1:ℝ) < M by exact_mod_cast hM)
  linarith [log_nonneg (show (1:ℝ) ≤ K_val t by exact_mod_cast hK), a_lower ht]

theorem trim_eta_bound (ht : 2 ≤ t) : 3 * η_val t * (K_val t:ℝ)^2 ≤ 1 / 8 := by
  have hK : 0 < (K_val t : ℝ) := by exact_mod_cast K_val_ge_seven t
  have hη : η_val t ≤ 1 / 24 * exp (-(a_val t + 2*b₀_val t + 20)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have he : exp (-(a_val t + 2*b₀_val t + 20)) ≤ ((K_val t:ℝ)^2)⁻¹ := by
    rw [← exp_log (by positivity : 0 < (K_val t:ℝ)^2), ← exp_neg, exp_le_exp, log_pow]
    norm_num
    linarith [a_lower ht, b_val_nonneg ht, b₀_val_nonneg ht,
      log_nonneg (show (1:ℝ) ≤ 2 by norm_num)]
  have he' := mul_le_mul_of_nonneg_right he (sq_nonneg (K_val t:ℝ))
  rw [inv_mul_cancel₀ (by positivity)] at he'
  linarith [mul_le_mul_of_nonneg_right hη (sq_nonneg (K_val t:ℝ))]

theorem trim_owner_bounds (ht : 2 ≤ t) (hq : 1 < q) (hqa : q ≤ A)
    (hv : v ≤ K_val t * C)
    (htrim : (A:ℝ) * sqrt q / (3*η_val t) < ((q*v:ℕ):ℝ)) :
    1 < v ∧ K_val t + 2 < C := by
  have hk : (1:ℝ) ≤ K_val t := by exact_mod_cast K_val_ge_seven t
  have hη := η_val_pos t
  have hq' : (1:ℝ) < q := by exact_mod_cast hq
  have hs : (1:ℝ) ≤ sqrt q := Real.one_le_sqrt.mpr hq'.le
  have hqA : (q:ℝ) ≤ A := by exact_mod_cast hqa
  rw [Nat.cast_mul, div_lt_iff₀ (by positivity)] at htrim
  have h1 : 1 < 3 * η_val t * v := by
    apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ q by positivity)
    linarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) A)]
  have hv' : 3 * (K_val t:ℝ)^2 < v := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 3 * η_val t by positivity)
    linarith [trim_eta_bound ht]
  have h2 : 3 * (K_val t)^2 < v := by exact_mod_cast hv'
  have h3 := K_val_ge_seven t
  refine ⟨by nlinarith, ?_⟩
  by_contra! h
  nlinarith [Nat.mul_le_mul_left (K_val t) h]


theorem extra_zero_of_step (ht : 2 ≤ t) (hS : IsValidSet t N S) (hx : 2^c*u ∈ S)
    (hy : y ∈ S) (ho : Odd u) (hqt : t ≤ q) (hq : 1 < q) (hqu : q ∣ u) (hqa : q ≤ A)
    (hM : M = 2^c - 1 ∨ M = 2^c + 1) (hm : 2 ≤ M)
    (hu : u ≤ K_val t * 2^c * q) (htrim : (A:ℝ) * sqrt q / (3*η_val t) < u)
    (hz : z = M*u) (hyz : y = z+q ∨ z = y+q) (hsize : 2*z ≤ 3*y)
    (hk : k ≤ log q)
    (hQ : 2 * log ((y:ℝ)/twoPart y) - k - 2*b₀_val t ≤ Q) :
    2 * log (M:ℝ) + log q - b_val t ≤ Q := by
  obtain ⟨v,rfl⟩ := hqu
  have hv : v ≤ K_val t * 2^c := Nat.le_of_mul_le_mul_right
    (by rw [mul_comm v]; exact hu) (by omega : 0 < q)
  obtain ⟨hv', hc⟩ := trim_owner_bounds ht hq hqa hv htrim
  rw [← mul_assoc] at hx
  obtain ⟨hqo,hvo⟩ := Nat.odd_mul.mp ho
  obtain ⟨ε, hε, hMe⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ (M:ℤ) = (2:ℤ)^c + ε := by
    rcases hM with h | h
    · exact ⟨-1,Or.inr rfl,by rw [show (2:ℤ)^c = ((2^c:ℕ):ℤ) by simp]; omega⟩
    · exact ⟨1,Or.inl rfl,by simp [h]⟩
  obtain ⟨σ, hσ, he⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ (y:ℤ) = (z:ℤ) + (q:ℤ)*σ := by
    rcases hyz with h | h
    · exact ⟨1,Or.inl rfl,by simp [h]⟩
    · exact ⟨-1,Or.inr rfl,by simp [h]⟩
  have he' : (y:ℤ) = q * (((2:ℤ)^c + ε) * v + σ) := by
    rw [he,hz,Nat.cast_mul,Nat.cast_mul,hMe]
    ring
  exact extra_zero ht hq hm (by omega : 0 < v) hz hsize
    (extra_step_not_dvd_twoPart_le hS (K_val_ge_seven t) hqo hqt hvo hv' hv hc hε hσ hx hy he') hk hQ

theorem no_price {D : ℝ} (hd : 0 < D) (hQ : D ≤ Q)
    (hprice : price ≤ Λ d * max 0 (1 / Q - 1 / D)) : price ≤ 0 := by
  rwa [max_eq_left (sub_nonpos.mpr (one_div_le_one_div_of_le hd hQ)), mul_zero] at hprice

#print axioms a_lower
#print axioms extra_pos
#print axioms trim_eta_bound
#print axioms trim_owner_bounds
#print axioms extra_zero_of_step
#print axioms no_price

end Erdos635.Ordinary
