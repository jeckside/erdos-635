import Erdos635.Setup
import Erdos635.OrdinaryContacts

/-! Vanishing ordinary deficits at two kinds of retained markers in §5. -/

namespace Erdos635.Ordinary

open Real

private lemma log_contact {M u z y : ℕ} (hM : 2 ≤ M) (hu : 0 < u)
    (hz : z = M * u) (hsize : 2 * z ≤ 3 * y) :
    0 < (y : ℝ) ∧ log (M : ℝ) + log u ≤ log y + 2 := by
  have hz0 : 0 < z := hz.symm ▸ Nat.mul_pos (by omega) hu
  have hy : 0 < (y : ℝ) := by exact_mod_cast (show 0 < y by omega)
  have he : (M : ℝ) * u ≤ 3 * (y : ℝ) := by
    exact_mod_cast (show M * u ≤ 3 * y by omega)
  have hl := log_le_log (by positivity) he
  rw [log_mul (by positivity) (by positivity), log_mul (by norm_num) hy.ne'] at hl
  exact ⟨hy, by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]⟩

/-- At a double loss with dyadic part 2, the trimmed marker makes the
main-step denominator no larger than the sender's request denominator. -/
theorem double_zero {t N A B p q M u z y : ℕ} {Q : ℝ}
    (ht : 2 ≤ t) (hN : 0 < N) (hA : 2 ≤ A) (hB : 2 ≤ B)
    (hp : 0 < p) (hpb : p ≤ B) (hq : 1 < q) (hM : 2 ≤ M) (hu : 0 < u)
    (hz : z = M * u) (hzA : (z : ℝ) ∈ intervalI N A) (hyB : (y : ℝ) ∈ intervalI N B)
    (hsize : 2 * z ≤ 3 * y) (hdist : |(y : ℝ) - z| ≤ M)
    (htrim : (M : ℝ) ≤ 2 * η_val t * N / A)
    (huA : (A : ℝ) * Real.sqrt q / (3 * η_val t) < u)
    (hD : twoPart y = 2)
    (hQ : 2 * log ((y : ℝ) / twoPart y) - 2 * log p - 2 * b₀_val t ≤ Q) :
    2 * log (M : ℝ) + log q + a_val t ≤ Q := by
  obtain ⟨hy, hlog⟩ := log_contact hM hu hz hsize
  have hBA := double_loss_D2_B_le_4A hN hA hB (η_val_le_quarter t) hzA hyB hdist htrim
  have hq0 : 0 < (q : ℝ) := by positivity
  have hr := double_loss_D2_ratio_lt (by positivity)
    (show (p : ℝ) ≤ B by exact_mod_cast hpb) hBA hq0 (η_val_pos t) huA
  have hη : η_val t ≤ 1 / 24 * exp (-(a_val t + 2 * b₀_val t + 20)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hsmall : 2 * (p : ℝ) * Real.sqrt q / u ≤ exp (-(a_val t + 2 * b₀_val t + 20)) :=
    hr.le.trans (by linarith)
  have hl := log_le_log (by positivity) hsmall
  rw [log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by norm_num) (by positivity), log_sqrt hq0.le, log_exp] at hl
  rw [hD, Nat.cast_ofNat, log_div hy.ne' (by norm_num)] at hQ
  linarith [a_val_pos ht, b₀_val_nonneg ht]

/-- At the extra step q outside the marker coefficient, the dyadic bound
in terms of v = u / q suffices whenever k ≤ log q. -/
theorem extra_zero {t q M v z y : ℕ} {k Q : ℝ}
    (ht : 2 ≤ t) (hq : 1 < q) (hM : 2 ≤ M) (hv : 0 < v)
    (hz : z = M * (q * v)) (hsize : 2 * z ≤ 3 * y)
    (hD : twoPart y ≤ 2 * (K_val t + 2) * v) (hk : k ≤ log q)
    (hQ : 2 * log ((y : ℝ) / twoPart y) - k - 2 * b₀_val t ≤ Q) :
    2 * log (M : ℝ) + log q - b_val t ≤ Q := by
  obtain ⟨hy, hl⟩ := log_contact hM (Nat.mul_pos (by omega) hv) hz hsize
  rw [Nat.cast_mul, log_mul (by positivity) (by positivity)] at hl
  have hd : 0 < (twoPart y : ℝ) := by exact_mod_cast twoPart_pos y
  have hd' : (twoPart y : ℝ) ≤ 2 * ((K_val t : ℝ) + 2) * v := by exact_mod_cast hD
  have hK : 0 < 2 * ((K_val t : ℝ) + 2) := by
    have h₀ : exp 0 ≤ exp (2 * b₀_val t) := exp_le_exp.mpr (by linarith [b₀_val_nonneg ht])
    rw [exp_zero] at h₀
    linarith [six_exp_le_K_val t]
  have hlog := log_le_log hd hd'
  rw [log_mul hK.ne' (by positivity)] at hlog
  rw [log_div hy.ne' hd.ne'] at hQ
  unfold b_val
  linarith

#print axioms double_zero
#print axioms extra_zero

end Erdos635.Ordinary
