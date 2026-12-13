import Erdos635.OrdinaryShortfall
import Erdos635.CodexCollisionLog

/-! Uniform bounds for individual ordinary deficits. -/

namespace Erdos635.Ordinary
open Real Finset

theorem window_rate_bound {m J v z y D U F k h Q a b₀ : ℝ} (hm : 0 < m)
    (hj : m ≤ Real.log J) (hJ : 0 < J) (hv : 0 < v) (hz : z = J*v)
    (hy : 2*z ≤ 3*y) (hd : 0 < D) (hu : 0 < U) (hf : 0 < F)
    (hk : k+h ≤ 2*Real.log F) (hU : U*F ≤ 24*v)
    (hq : m ≤ Q) (hQ : 2*Real.log (y/D) - k - 2*b₀ ≤ Q)
    (hh : 0 ≤ h) (ha : 0 ≤ a) :
    max 0 (1 / Q - 1 / (2 * Real.log J + h + a)) ≤
      (2 / m^2) * max 0 (Real.log (D / U) + (Real.log 36 + a + b₀)) := by
  have hyp : 0 < y := by nlinarith
  have h1 : J * (U * F) ≤ 36 * y := by
    linarith [mul_le_mul_of_nonneg_left hU hJ.le]
  have hl := log_le_log (by positivity) h1
  rw [log_mul hJ.ne' (by positivity), log_mul hu.ne' hf.ne',
    log_mul (by norm_num) hyp.ne'] at hl
  rw [log_div hyp.ne' hd.ne'] at hQ
  rw [log_div hd.ne' hu.ne']
  have hb : 2 * log J + h + a - Q ≤
      2 * ((log D - log U) + (log 36 + a + b₀)) := by linarith
  have hm' : m ≤ 2 * log J + h + a := by linarith
  have hpos := hm.trans_le hm'
  have he := rate_diff_le (hm.trans_le hq) hpos hm hq
  refine he.trans ?_
  have hnum : max 0 (2 * log J + h + a - Q) ≤
      2 * max 0 ((log D - log U) + (log 36 + a + b₀)) := by
    rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), mul_zero]
    exact max_le_max le_rfl hb
  calc
    _ ≤ max 0 (2*log J+h+a-Q) / m^2 :=
      div_le_div_of_nonneg_left (le_max_left _ _) (by positivity)
        (by rw [pow_two]; exact mul_le_mul_of_nonneg_left hm' hm.le)
    _ ≤ 2 * max 0 (log D - log U + (log 36 + a + b₀)) / m^2 :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _ = _ := by ring

theorem window_center_bound {N A J v z : ℝ} (ha : 0 < A) (hj : 0 < J)
    (hz : z = J*v) (hzN : z ≤ N) (hzn : N ≤ 6*z) (hgap : N-z ≤ 2*N/A + J)
    (hfar : 4 ≤ 1 + |v - N/J|) : (1 + |v - N/J|)*A ≤ 24*v := by
  have h1 : v ≤ N/J := (le_div_iff₀ hj).mpr (by rw [mul_comm, ← hz]; exact hzN)
  rw [abs_of_nonpos (sub_nonpos.mpr h1)] at hfar ⊢
  have h2 : (N-z-J)*A ≤ 2*N := (le_div_iff₀ ha).mp (by linarith)
  have he : N/J*J = N := div_mul_cancel₀ _ hj.ne'
  have h3 := mul_le_mul_of_nonneg_right hfar hj.le
  have h4 : J * (1 + -(v-N/J)) ≤ 2*(N-z-J) := by linarith
  apply le_of_mul_le_mul_left _ hj
  rw [← mul_assoc]
  linarith [mul_le_mul_of_nonneg_right h4 ha.le]

theorem window_zero_bound {v : ℝ} (hv : 1 ≤ v) :
    (1 + |v - 0|)*1 ≤ 24 * v := by rw [sub_zero, abs_of_nonneg (by linarith)]; linarith


/-- For a fixed odd coefficient J and a fixed step, centering at 0 handles
uncorrected rates. Centering at N/J permits a loss parameter up to the
corresponding interval index F. -/
def CenterOK (N J z : ℕ) (shift : Bool) (k h : ℝ) : Prop :=
  if shift then ∃ F : ℝ, 0 < F ∧ k+h ≤ 2*log F ∧
    (N : ℝ) ≤ 6*z ∧ (N : ℝ)-z ≤ 2*N/F + J
  else k+h ≤ 0

/-- Conditions for an individual contact. Its price excludes the factor Λ(d).
For a main step J=M. For the extra level over a prime q dividing M, J=Mq.
H bounds y/M^4 and need not be the same as the constant in the strip width. -/
def WindowInput (N H M J y z : ℕ) (shift : Bool) (a b₀ err : ℝ) : Prop :=
  0 < z ∧ z ≤ N ∧ J ∣ z ∧ 2*z ≤ 3*y ∧ y ≤ H * M^4 ∧
  ∃ Q k h : ℝ, 0 ≤ h ∧ log (M : ℝ) ≤ Q ∧
    2 * log ((y : ℝ) / twoPart y) - k - 2*b₀ ≤ Q ∧ CenterOK N J z shift k h ∧
    err ≤ max 0 (1 / Q - 1 / (2 * log (J : ℝ) + h + a))

variable {N H M J y z : ℕ} {a b₀ err : ℝ} {shift : Bool}

noncomputable def center (N J : ℕ) (shift : Bool) : ℝ :=
  if shift then (N : ℝ)/J else 0

noncomputable def logScale (H : ℕ) : ℝ := 4 * (H : ℝ) + 10

noncomputable def margin (a b₀ : ℝ) : ℝ := log 36 + a + b₀

noncomputable def winConst (H : ℕ) (a b₀ : ℝ) : ℝ :=
  7 + 2 * logScale H * (log 2 + (margin a b₀ + log 2) *
    ((Nat.ceil (2 * Real.exp (margin a b₀)) : ℝ) + 1))

theorem winConst_nonneg (H : ℕ) (ha : 0 ≤ a) (hb : 0 ≤ b₀) : 0 ≤ winConst H a b₀ := by
  unfold winConst logScale margin
  have h2 : 0 ≤ log 2 := log_nonneg (by norm_num)
  have h36 : 0 ≤ log 36 := log_nonneg (by norm_num)
  positivity

theorem logScale_bound (hH : 1 ≤ H) (hM : 2 ≤ M) :
    (Nat.log 2 (H * M^4) : ℝ) + 1 ≤ logScale H * log (M : ℝ) := by
  have hM' : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hn := Collision.n_log_le (show 0 < H*M^4 by positivity)
  have hm := Collision.log2_half.trans (log_le_log (by norm_num) hM')
  rw [Nat.cast_mul, Nat.cast_pow, log_mul (by positivity) (by positivity), log_pow] at hn
  norm_num at hn
  unfold logScale
  nlinarith [log_le_sub_one_of_pos (show (0:ℝ) < H by positivity)]

theorem CenterOK.control {k h : ℝ} {v : ℕ} (hc : CenterOK N J z shift k h)
    (hj : 0 < J) (hz : z ≤ N) (hv : 0 < v) (he : z = J * v)
    (hfar : 4 ≤ 1 + |(v : ℝ) - center N J shift|) :
    ∃ F : ℝ, 0 < F ∧ k+h ≤ 2*log F ∧
      (1 + |(v : ℝ) - center N J shift|) * F ≤ 24*v := by
  cases shift with
  | false =>
    refine ⟨1, by norm_num, ?_, ?_⟩
    · simpa [CenterOK] using hc
    · exact window_zero_bound (by exact_mod_cast hv)
  | true =>
    simp only [CenterOK, if_true] at hc
    obtain ⟨F, hf, hk, hN, hgap⟩ := hc
    exact ⟨F, hf, hk, window_center_bound hf (by positivity : 0 < (J:ℝ))
      (show (z:ℝ) = J * (v:ℝ) by exact_mod_cast he)
      (by exact_mod_cast hz) hN hgap hfar⟩

theorem WindowInput.near (he : WindowInput N H M J y z shift a b₀ err)
    (hM : 2 ≤ M) (hj : M ≤ J) (ha : 0 ≤ a) : err ≤ 1 / log (M : ℝ) := by
  obtain ⟨_, _, _, _, _, Q, k, h, hh, hq, _, _, herr⟩ := he
  have hp : (1 : ℝ) < M := by exact_mod_cast hM
  have hm := log_pos hp
  have hmj := log_le_log (by positivity : 0 < (M:ℝ)) (by exact_mod_cast hj : (M:ℝ) ≤ J)
  refine herr.trans (max_le (by positivity) ?_)
  exact le_trans (sub_le_self _ (one_div_nonneg.mpr (by linarith)))
    (one_div_le_one_div_of_le hm hq)

theorem WindowInput.far (hi : WindowInput N H M J y z shift a b₀ err)
    (hM : 2 ≤ M) (hj : M ≤ J) (ha : 0 ≤ a) {v : ℕ} (he : z = J * v)
    (hfar : 4 ≤ 1 + |(v : ℝ) - center N J shift|) :
    err ≤ (2 / log (M : ℝ)^2) *
      max 0 (log ((twoPart y : ℝ) / (1 + |(v : ℝ) - center N J shift|)) + margin a b₀) := by
  obtain ⟨hz, hzN, _, hy, _, Q, k, h, hh, hq, hQ, hc, herr⟩ := hi
  have hp : (1 : ℝ) < M := by exact_mod_cast hM
  have hm := log_pos hp
  have hmj := log_le_log (by positivity : 0 < (M:ℝ)) (by exact_mod_cast hj : (M:ℝ) ≤ J)
  have hv : 0 < v := Nat.pos_of_ne_zero (fun ht => by rw [he, ht, mul_zero] at hz; omega)
  obtain ⟨F, hf, hk, hu⟩ := hc.control (by omega) hzN hv he hfar
  have hJ : 0 < J := by omega
  exact herr.trans (window_rate_bound hm hmj (by positivity)
    (show (0 : ℝ) < v by positivity) (by exact_mod_cast he : (z : ℝ) = J * (v:ℝ))
    (by exact_mod_cast hy) (by exact_mod_cast twoPart_pos y) (by positivity) hf hk hu hq hQ hh ha)

#print axioms window_rate_bound
#print axioms window_center_bound
#print axioms window_zero_bound
#print axioms winConst_nonneg
#print axioms logScale_bound
#print axioms CenterOK.control
#print axioms WindowInput.near
#print axioms WindowInput.far

end Erdos635.Ordinary
