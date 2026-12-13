import Erdos635.Reservations
import Erdos635.CodexOrdinarySum

/-! Common definitions and counting bounds for strip and large-prime credits. -/

namespace Erdos635

open Finset Real
open scoped ArithmeticFunction

namespace Strip

noncomputable def width (t : ℕ) : ℝ := 8 * (H_val t : ℝ)^2

/-- A usual sign or a downward substitution at distance 3d. -/
def Contact (y z d : ℕ) : Prop := y + d = z ∨ y = z + d ∨ y = z + 3*d

def Omit (t N x y : ℕ) (price : ℝ) : Prop :=
  x ≤ N ∧ oddPart x ≤ K_val t * twoPart x ∧
  0 < y ∧ y ≤ N ∧ 2 ≤ twoPart y ∧ ((N - y : ℕ) : ℝ) < P_val t N ∧
  (resSlot y + oddPart x = x ∨ resSlot y = x + oddPart x) ∧ price ≤ 1

def Prohibited (t N : ℕ) (S : Finset ℕ) (y z d : ℕ) : Prop :=
  y ≤ N ∧ ((N - y : ℕ) : ℝ) < P_val t N ∧ (d : ℝ) ≤ P_val t N ∧
  y = z + 3*d ∧ isProhibitedStep t N S z d

def Small (t N y z d : ℕ) : Prop :=
  y ≤ N ∧ ((N - y : ℕ) : ℝ) < P_val t N ∧ (d : ℝ) ≤ P_val t N ∧ Contact y z d ∧
  ∃ M u : ℕ, Ordinary.labelM N M ∧ M ≤ N ∧ d ∣ M ∧ z = M * u ∧ (u : ℝ) ≤ P_val t N

def Last (N y z d : ℕ) : Prop :=
  y ≤ N ∧ N - y < d ∧ d ∣ y ∧ Contact y z d ∧
  ∃ M : ℕ, Ordinary.labelM N M ∧ M ≤ N ∧
    (d ∣ M ∨ ∃ q : ℕ, q ∣ M ∧ d = q ^ (M.factorization q + 1))

def Large (t N y z d : ℕ) : Prop :=
  y ≤ N ∧ Contact y z d ∧ ∃ M : ℕ, Ordinary.labelM N M ∧ M ≤ N ∧ d ∣ M ∧ M ∣ z ∧
    ((N - y : ℕ) : ℝ) < exp (a_val t / 2) * M

end Strip

noncomputable def C_strip_omit (t : ℕ) : ℝ := 4 * (3 * Strip.width t + 1)
noncomputable def C_strip_prohibited (t : ℕ) : ℝ :=
  2 * (4 * Strip.width t + 1) * (2 * log (T_val t : ℝ) + 1)
noncomputable def C_strip_small (t : ℕ) : ℝ := 12 * (Strip.width t + 5)
noncomputable def C_lp_q1 (t : ℕ) : ℝ := 12 * (exp (a_val t / 2) + 5)

namespace Strip

variable {ι : Type*} {N t M y z d : ℕ}

lemma width_pos (t : ℕ) : 0 < width t := by
  have hh := H_val_ge_ten t
  unfold width
  positivity

lemma N_two (hN : N₀_val t ≤ N) : 2 ≤ N := by
  have := (N₀_ge_million t).trans hN
  omega

lemma P_pos (hN : N₀_val t ≤ N) : 0 < P_val t N := by
  have hn := N_two hN
  have hh := H_val_ge_ten t
  unfold P_val
  positivity

/-- The active q=1 condition gives the only bound on the odd part needed here. -/
lemma odd_le_P {x : ℕ} (hN : N₀_val t ≤ N) (hx : x ≤ N)
    (hu : oddPart x ≤ K_val t * twoPart x) : (oddPart x : ℝ) ≤ P_val t N := by
  have h1 : oddPart x ^ 2 ≤ K_val t * N := by
    rw [pow_two]
    calc
      _ ≤ K_val t * twoPart x * oddPart x := Nat.mul_le_mul_right _ hu
      _ ≤ _ := by rw [mul_assoc, twoPart_mul_oddPart]; exact Nat.mul_le_mul_left _ hx
  have h2 : (oddPart x : ℝ)^2 ≤ (K_val t : ℝ) * N := by exact_mod_cast h1
  have hK : (K_val t : ℝ) ≤ (H_val t : ℝ)^2 := by
    have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) (sqrt_K_lt_H t).le 2
    rwa [Real.sq_sqrt (Nat.cast_nonneg _)] at hh
  have h3 : (oddPart x : ℝ)^2 ≤ (P_val t N)^2 := by
    unfold P_val
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    exact h2.trans (mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg _))
  nlinarith [P_pos hN]

lemma width_bound (hN : N₀_val t ≤ N) (h : (N : ℝ) ≤ 8 * M * P_val t N) :
    P_val t N ≤ width t * M := by
  apply le_of_mul_le_mul_right _ (P_pos hN)
  calc
    _ = (H_val t : ℝ)^2 * N := by
      rw [← pow_two]
      unfold P_val
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    _ ≤ (H_val t : ℝ)^2 * (8 * M * P_val t N) :=
      mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = _ := by unfold width; ring

lemma near_top (hy : y ≤ N) (hr : ((N - y : ℕ) : ℝ) < P_val t N)
    (hd : (d : ℝ) ≤ P_val t N) (hc : Contact y z d) :
    (N : ℝ) - 4 * P_val t N < z ∧ (z : ℝ) ≤ N + P_val t N := by
  have h₁ : y ≤ z + 3*d := by unfold Contact at hc; omega
  have h₂ : z ≤ y + d := by unfold Contact at hc; omega
  have h1 : (y : ℝ) ≤ z + 3*(d : ℝ) := by exact_mod_cast h₁
  have h2 : (z : ℝ) ≤ y + (d : ℝ) := by exact_mod_cast h₂
  rw [Nat.cast_sub hy] at hr
  have hy' : (y : ℝ) ≤ N := by exact_mod_cast hy
  constructor <;> linarith

lemma dyadic_card (s : Finset ι) (Y : ι → ℕ)
    (hc : ∀ i ∈ s, 0 < Y i ∧ Y i ≤ N ∧ 2 ≤ twoPart (Y i)) :
    (s.image (fun i => twoPart (Y i))).card ≤ Nat.log 2 N := by
  have hs : s.image (fun i => twoPart (Y i)) ⊆
      (Icc 1 (Nat.log 2 N)).image (fun a => 2^a) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨hy, hn, h2⟩ := hc i hi
    have he : 1 ≤ (Y i).factorization 2 := by
      by_contra h
      have hz : (Y i).factorization 2 = 0 := by omega
      simp [twoPart, hz] at h2
    exact mem_image.mpr ⟨(Y i).factorization 2, mem_Icc.mpr ⟨he,
      Nat.le_log_of_pow_le (by decide) ((Nat.le_of_dvd hy (twoPart_dvd _)).trans hn)⟩, rfl⟩
  simpa using (card_le_card hs).trans card_image_le

/-- Nonnegative divisor charges, controlled by multiplicity for each divisor. -/
lemma sum_divisors (s : Finset ι) (D : ι → ℕ) (B : ℕ) (L : ℝ)
    (hB : 0 < B) (hd : ∀ i ∈ s, D i ∣ B)
    (hc : ∀ d ∈ B.divisors, ((s.filter (fun i => D i = d)).card : ℝ) ≤ L) :
    ∑ i ∈ s, Λ (D i) ≤ L * log B := by
  have hm : ∀ i ∈ s, D i ∈ B.divisors :=
    fun i hi => Nat.mem_divisors.mpr ⟨hd i hi, hB.ne'⟩
  refine le_trans (E1.sum_fibers s (fun i => Λ (D i)) D B.divisors hm (fun d => L * Λ d) ?_) ?_
  · intro d hd
    calc
      _ = ∑ _i ∈ s with D _i = d, Λ d :=
        sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hc d hd) ArithmeticFunction.vonMangoldt_nonneg
  · rw [← mul_sum, ArithmeticFunction.vonMangoldt_sum]

lemma sum_labels (hN : 2 ≤ N) (s : Finset ι) (M D : ι → ℕ) (L : ℝ)
    (hl : 0 ≤ L) (hm : ∀ i ∈ s, Ordinary.labelM N (M i))
    (hf : ∀ m ∈ s.image M, ∑ i ∈ s with M i = m, Λ (D i) ≤ L * log N) :
    ∑ i ∈ s, Λ (D i) / log N ≤ 4 * L * log N := by
  have hZ : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hc := Ordinary.labelM_card s M hm
  have hcr : ((s.image M).card : ℝ) ≤ 2 * (Nat.log 2 N : ℝ) := by exact_mod_cast hc
  have hcr' : ((s.image M).card : ℝ) ≤ 4 * log N := by
    linarith [Collision.n_log_le (show 0 < N by omega)]
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul, ← div_eq_mul_inv, div_le_iff₀ hZ]
  refine le_trans (E1.sum_fibers_const s (fun i => Λ (D i)) M (s.image M)
    (fun i hi => mem_image_of_mem M hi) _ hf) ?_
  exact (mul_le_mul_of_nonneg_right hcr' (mul_nonneg hl hZ.le)).trans (by ring_nf; exact le_rfl)

end Strip

end Erdos635
