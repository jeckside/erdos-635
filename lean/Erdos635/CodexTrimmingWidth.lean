import Erdos635.CodexOrdinaryLoss

/-! Uniform count of potential owners discarded by (4), for a fixed band,
step and sign. All three tests use the same residue modulo A-1. -/

namespace Erdos635.Trimming
open Real Finset

variable {N A x q t : ℕ}

noncomputable def lower (N A : ℕ) : ℝ := ((A:ℝ)-1)/(A+1)*N
noncomputable def upper (N A : ℕ) : ℝ := ((A:ℝ)-1)/A*N
noncomputable def width (t N x : ℕ) : ℝ := 3 * P_val t N + 3*(N:ℝ)/twoPart x
noncomputable def R (t : ℕ) : ℝ := 3 * (K_val t:ℝ)
noncomputable def limit (t : ℕ) : ℝ :=
  4 * (R t + 1 / η_val t) + 12 * ((H_val t:ℝ) + 1) * R t
noncomputable def spacing (x A : ℕ) : ℝ := (twoPart x:ℝ) * ((A:ℝ)-1)

theorem R_one (t : ℕ) : 1 ≤ R t := by
  have h : (1:ℝ) ≤ K_val t := by exact_mod_cast K_val_ge_seven t
  unfold R
  linarith

theorem limit_pos (t : ℕ) : 0 < limit t := by
  have hr : 0 < R t := lt_of_lt_of_le zero_lt_one (R_one t)
  have := η_val_pos t
  unfold limit
  positivity

theorem width_pos (t N x : ℕ) (hN : 0 < N) : 0 < width t N x := by
  have := twoPart_pos x
  unfold width P_val
  positivity

theorem width_anti {y : ℕ} (h : twoPart x ≤ twoPart y) : width t N y ≤ width t N x := by
  have := twoPart_pos x
  exact add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity)
    (by positivity) (by exact_mod_cast h))

theorem spacing_pos (hA : 2 ≤ A) : 0 < spacing x A := by
  have ha : (2:ℝ) ≤ A := by exact_mod_cast hA
  have := twoPart_pos x
  exact mul_pos (by positivity) (by linarith)

theorem width_bound (hA : 2 ≤ A) (hn : (N:ℝ) ≤ R t * (twoPart x:ℝ)^2 * A) :
    2 * width t N x ≤ limit t * spacing x A := by
  let C : ℝ := twoPart x
  have ha : (2:ℝ) ≤ A := by exact_mod_cast hA
  have hc : 0 < C := by unfold C; exact_mod_cast twoPart_pos x
  have hr := R_one t
  have h1 : (N:ℝ) / C ≤ R t*C*A := by
    rw [div_le_iff₀ hc]
    exact hn.trans_eq (by unfold C; ring)
  have h2 : sqrt N ≤ R t*C*A := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, hn.trans ?_⟩
    change R t * C^2 * A ≤ _
    have haa : 1 ≤ R t * A := by nlinarith
    exact (le_mul_of_one_le_right (by positivity : 0 ≤ R t * C^2 * A) haa).trans_eq (by ring)
  have h3 : R t*C*A ≤ 2 * R t * spacing x A := by
    have := mul_le_mul_of_nonneg_left (show (A:ℝ) ≤ 2*((A:ℝ)-1) by linarith)
      (by positivity : 0 ≤ R t*C)
    change R t*C*A ≤ 2 * R t * (C*((A:ℝ)-1))
    linarith
  have h4 := mul_le_mul_of_nonneg_left (h2.trans h3) (Nat.cast_nonneg (α := ℝ) (H_val t))
  have hs : 0 < spacing x A := spacing_pos hA
  have := η_val_pos t
  have h5 : 0 ≤ 4 * (R t + 1 / η_val t) * spacing x A := by positivity
  have h6 : 3 * (N:ℝ) / C ≤ 3 * (2 * R t * spacing x A) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (h1.trans h3) (by norm_num)
  unfold limit width P_val
  unfold C at h6
  linarith

theorem big_bound (hA : 2 ≤ A) (hq : 1 ≤ q) (hqa : q ≤ A)
    (hn : (N:ℝ) ≤ R t * (twoPart x:ℝ)^2 * A)
    (hbig : N ≤ A^3 ∨ η_val t*N/((A:ℝ)*sqrt q) ≤ (twoPart x:ℝ)) :
    2 * (N:ℝ) / A ≤ limit t * spacing x A := by
  let C : ℝ := twoPart x
  have ha : (2:ℝ) ≤ A := by exact_mod_cast hA
  have hc : 0 < C := by unfold C; exact_mod_cast twoPart_pos x
  have he := η_val_pos t
  have hr := R_one t
  have h1 : (N:ℝ) ≤ (R t + 1/η_val t) * C * (A:ℝ)^2 := by
    rcases hbig with h | h
    · have h' : (N:ℝ) ≤ (A:ℝ)^3 := by exact_mod_cast h
      have hh : (N:ℝ) ≤ R t * C * (A:ℝ)^2 := by
        rcases le_total C (A:ℝ) with hca | hca
        · calc
            _ ≤ R t * C * A * C := hn.trans_eq (by unfold C; ring)
            _ ≤ R t * C * A * A := mul_le_mul_of_nonneg_left hca (by positivity)
            _ = _ := by ring
        · calc
            _ ≤ (A:ℝ) * (A:ℝ)^2 := h'.trans_eq (by ring)
            _ ≤ R t * C * (A:ℝ)^2 := by
              exact mul_le_mul_of_nonneg_right (hca.trans (le_mul_of_one_le_left hc.le hr)) (by positivity)
      exact hh.trans (by gcongr; exact le_add_of_nonneg_right (by positivity))
    · have hs : sqrt q ≤ (A:ℝ) :=
        Real.sqrt_le_iff.mpr ⟨by positivity, (show (q:ℝ) ≤ A by exact_mod_cast hqa).trans (by nlinarith)⟩
      have hh : η_val t * N ≤ C * ((A:ℝ) * sqrt q) := (div_le_iff₀ (by positivity)).mp h
      have hh' : (N:ℝ) ≤ (1/η_val t) * C * (A:ℝ)^2 := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ he]
        linarith [mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ C*A)]
      exact hh'.trans (by gcongr; exact le_add_of_nonneg_left (by linarith))
  have h2 : 2*(N:ℝ)/A ≤ 2*(R t + 1/η_val t)*C*(A:ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h3 := mul_le_mul_of_nonneg_left (show (A:ℝ) ≤ 2*((A:ℝ)-1) by linarith)
    (by positivity : 0 ≤ 2*(R t + 1/η_val t)*C)
  have hs : 0 < spacing x A := spacing_pos hA
  have h4 : 0 ≤ 12 * ((H_val t:ℝ) + 1) * R t * spacing x A := by positivity
  unfold limit
  unfold spacing at h4 ⊢
  unfold C at h2 h3
  linarith

#print axioms R_one
#print axioms limit_pos
#print axioms width_pos
#print axioms width_anti
#print axioms spacing_pos
#print axioms width_bound
#print axioms big_bound

end Erdos635.Trimming
