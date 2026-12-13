import Erdos635.CodexTrimmingCount
import Erdos635.CodexStripLocal

/-! Summation of trimming charges over regions, signs, dyadic bands and steps. -/

namespace Erdos635

open Finset Real
open scoped ArithmeticFunction

noncomputable def C_trim (t : ℕ) : ℝ := 48 * (Trimming.limit t + 1)

theorem C_trim_nonneg (t : ℕ) : 0 ≤ C_trim t := by
  have := Trimming.limit_pos t
  unfold C_trim
  positivity

namespace Trimming

variable {N t B : ℕ}

private lemma band_card (X : Finset ℕ) (A : ℕ → ℕ)
    (ha : ∀ x ∈ X, ∃ a : ℕ, 1 ≤ a ∧ A x = 2^a ∧ A x ≤ 2*N) :
    (X.image A).card ≤ Nat.log 2 (2*N) := by
  have hs : X.image A ⊆ (Icc 1 (Nat.log 2 (2*N))).image (fun a => 2^a) := by
    intro b hb
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hb
    obtain ⟨a, ha, he, hn⟩ := ha x hx
    rw [he] at hn
    exact mem_image.mpr ⟨a, mem_Icc.mpr ⟨ha, Nat.le_log_of_pow_le (by decide) hn⟩, he.symm⟩
  simpa using (card_le_card hs).trans card_image_le

private lemma six_classes (hN : 0 < N) (hB : 2 ≤ B) (ho : Odd (B-1))
    (X : Finset ℕ) (σ : ℕ → Bool) (j : ℕ → Fin 3)
    (hr : ∀ x ∈ X, Region t N B x (j x))
    (hc : ∀ x ∈ X, ∀ y ∈ X, x ≤ y → σ x = σ y → B-1 ∣ y-x) :
    (X.card : ℝ) ≤ 6 * (limit t + 1) := by
  let f := fun x => (σ x, j x)
  have he : (X.card : ℝ) = ∑ _x ∈ X, (1 : ℝ) := by simp
  have hs : ((univ : Finset (Bool × Fin 3)).card : ℝ) = 6 := by simp
  rw [he, ← hs]
  apply E1.sum_fibers_const X (fun _ => 1) f univ (fun _ _ => mem_univ _)
  rintro ⟨b, k⟩ _
  let Y := X.filter (fun x => f x = (b, k))
  have hy : ∀ x ∈ Y, x ∈ X ∧ σ x = b ∧ j x = k := by
    intro x hx
    simpa only [Y, mem_filter, f, Prod.mk.injEq] using hx
  have hcard := region_card (t := t) (j := k) hN hB ho Y (by
    intro x hx
    rw [← (hy x hx).2.2]
    exact hr x (hy x hx).1) (by
    intro x hx y hy' hxy
    exact hc x (hy x hx).1 y (hy y hy').1 hxy ((hy x hx).2.1.trans (hy y hy').2.1.symm))
  simpa only [sum_const, nsmul_eq_mul, mul_one] using hcard

/-- Each band and prime power carries at most six fibers of size limit t + 1. -/
theorem aggregate (hN : 2 ≤ N) (X : Finset ℕ) (A d : ℕ → ℕ) (σ : ℕ → Bool) (j : ℕ → Fin 3)
    (ha : ∀ x ∈ X, ∃ a : ℕ, 1 ≤ a ∧ A x = 2^a ∧ A x ≤ 2*N)
    (hd : ∀ x ∈ X, d x ∣ A x - 1)
    (hr : ∀ x ∈ X, Region t N (A x) x (j x))
    (hcong : ∀ x ∈ X, ∀ y ∈ X, x ≤ y → A x = A y → d x = d y → σ x = σ y → A x - 1 ∣ y-x) :
    ∑ x ∈ X, Λ (d x) / Real.log N ≤ C_trim t * Real.log N := by
  have hn : 0 < N := by omega
  have hZ : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have h2N : log ((2*N : ℕ) : ℝ) ≤ 2 * log N := by
    rw [Nat.cast_mul, Nat.cast_ofNat, log_mul (by norm_num) (by positivity)]
    linarith [log_le_log (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast hN : (2 : ℝ) ≤ N)]
  have hcard : ((X.image A).card : ℝ) ≤ 4 * log N := by
    have h₁ : ((X.image A).card : ℝ) ≤ (Nat.log 2 (2*N) : ℝ) :=
      by exact_mod_cast band_card X A ha
    linarith [Collision.n_log_le (show 0 < 2*N by omega)]
  let L := 6 * (limit t + 1)
  have hL : 0 ≤ L := by have := limit_pos t; unfold L; positivity
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul, ← div_eq_mul_inv, div_le_iff₀ hZ]
  refine le_trans (E1.sum_fibers_const X (fun x => Λ (d x)) A (X.image A)
    (fun x hx => mem_image_of_mem A hx) (L * (2 * log N)) ?_) ?_
  · intro b hb
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hb
    obtain ⟨a, ha', he, hkn⟩ := ha k hk
    have hb2 : 2 ≤ A k := by rw [he]; exact Nat.one_lt_pow (by omega) (by decide)
    have hodd : Odd (A k - 1) := by
      have hev : Even (A k) := even_iff_two_dvd.mpr (he.symm ▸ dvd_pow_self 2 (by omega))
      obtain ⟨u, hu⟩ := hev
      exact ⟨u - 1, by omega⟩
    have hb0 : 0 < A k - 1 := by omega
    have hlog : log ((A k - 1 : ℕ) : ℝ) ≤ 2 * log N :=
      (log_le_log (by positivity) (by exact_mod_cast (show A k - 1 ≤ 2*N by omega))).trans h2N
    refine le_trans (Strip.sum_divisors _ d (A k - 1) L hb0 ?_ ?_)
      (mul_le_mul_of_nonneg_left hlog hL)
    · intro x hx
      obtain ⟨hx, hA⟩ := mem_filter.mp hx
      rw [← hA]
      exact hd x hx
    · intro r _
      apply six_classes hn hb2 hodd _ σ j
      · intro x hx
        obtain ⟨hx', hA⟩ := mem_filter.mp (mem_filter.mp hx).1
        rw [← hA]
        exact hr x hx'
      · intro x hx y hy hxy hσ
        obtain ⟨hx', hdx⟩ := mem_filter.mp hx
        obtain ⟨hy', hdy⟩ := mem_filter.mp hy
        obtain ⟨hxx, hax⟩ := mem_filter.mp hx'
        obtain ⟨hyy, hay⟩ := mem_filter.mp hy'
        rw [← hax]
        exact hcong x hxx y hyy hxy (hax.trans hay.symm) (hdx.trans hdy.symm) hσ
  · exact (mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ L * (2 * log N))).trans
      (by unfold L C_trim; ring_nf; exact le_rfl)

#print axioms C_trim_nonneg
#print axioms aggregate

end Trimming

end Erdos635
