import Erdos635.CodexTrimmingWidth
import Erdos635.CodexE1Local

/-! Counting on a fixed band, prime power and sign. -/
namespace Erdos635.Trimming

open Real Finset

variable {N A x q t d : ℕ}

def Region (t N A x : ℕ) (j : Fin 3) : Prop :=
  (x:ℝ) ∈ intervalI N A ∧ (N:ℝ) ≤ R t * (twoPart x:ℝ)^2 * A ∧
  ((j = 0 ∧ 2 * (N:ℝ)/A ≤ limit t * spacing x A) ∨
   (j = 1 ∧ (x:ℝ) ≤ lower N A + width t N x) ∨
   (j = 2 ∧ upper N A ≤ (x:ℝ) + width t N x))

theorem region_of_cut (hA : 2 ≤ A) (hq : 1 ≤ q) (hqa : q ≤ A)
    (hx : (x:ℝ) ∈ intervalI N A) (hu : oddPart x ≤ K_val t * twoPart x * q)
    (hcut : N ≤ A^3 ∨
      ¬ (lower N A + width t N x < (x:ℝ) ∧ (x:ℝ) + width t N x < upper N A) ∨
      η_val t * N / ((A:ℝ)*sqrt q) ≤ (twoPart x:ℝ)) :
    ∃ j, Region t N A x j := by
  have hn : (N:ℝ) ≤ R t * (twoPart x:ℝ)^2 * A := by
    refine (Ordinary.band_bounds hA hx).1.trans ?_
    unfold R
    have hh : x ≤ K_val t * twoPart x ^ 2 * A := by
      calc
        x = twoPart x * oddPart x := (twoPart_mul_oddPart x).symm
        _ ≤ twoPart x * (K_val t * twoPart x * A) := Nat.mul_le_mul_left _
          (hu.trans (Nat.mul_le_mul_left _ hqa))
        _ = _ := by ring
    exact_mod_cast (Nat.mul_le_mul_left 3 hh).trans_eq (by ring :
      3 * (K_val t * twoPart x ^ 2 * A) = 3 * K_val t * twoPart x ^ 2 * A)
  rcases hcut with h | h | h
  · exact ⟨0,hx,hn,Or.inl ⟨rfl,big_bound hA hq hqa hn (Or.inl h)⟩⟩
  · by_cases hl : lower N A + width t N x < (x:ℝ)
    · exact ⟨2,hx,hn,Or.inr (Or.inr ⟨rfl,le_of_not_gt (fun he => h ⟨hl,he⟩)⟩)⟩
    · exact ⟨1,hx,hn,Or.inr (Or.inl ⟨rfl,le_of_not_gt hl⟩)⟩
  · exact ⟨0,hx,hn,Or.inl ⟨rfl,big_bound hA hq hqa hn (Or.inr h)⟩⟩

theorem region_card {j : Fin 3} (hN : 0 < N) (hA : 2 ≤ A) (ho : Odd (A-1))
    (X : Finset ℕ) (hx : ∀ x ∈ X, Region t N A x j)
    (hc : ∀ x ∈ X, ∀ y ∈ X, x ≤ y → A-1 ∣ y-x) :
    (X.card:ℝ) ≤ limit t + 1 := by
  have hlim := limit_pos t
  rcases X.eq_empty_or_nonempty with h | h
  · simp [h]; linarith
  obtain ⟨m,hm,hmin⟩ := X.exists_min_image twoPart h
  have hmp : 0 < (twoPart m:ℝ) := by exact_mod_cast twoPart_pos m
  have hwidth : ∀ x ∈ X, width t N x ≤ width t N m := fun x h => width_anti (hmin x h)
  have hc' : ∀ a b : ℝ, b-a ≤ limit t * spacing m A →
      (∀ x ∈ X, a < (x:ℝ) ∧ (x:ℝ) ≤ b) → (X.card:ℝ) ≤ limit t + 1 := by
    intro a b hab hw
    have hab' := (hw m hm).1.le.trans (hw m hm).2
    have h := card_trimmed_congr_le hA ho hmp hab' X hw (fun x he => by exact_mod_cast hmin x he) hc
    exact h.trans (add_le_add_left ((div_le_iff₀ (spacing_pos hA)).mpr hab) _)
  have hw := width_bound hA (hx m hm).2.1
  have hl : lower N A < (m:ℝ) := (hx m hm).1.1
  have hu : (m:ℝ) ≤ upper N A := (hx m hm).1.2
  have hpos := width_pos t N m hN
  rcases (hx m hm).2.2 with ⟨rfl,hb⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩
  · have hgap : upper N A - lower N A ≤ 2*(N:ℝ)/A := by
      have ha : (2:ℝ) ≤ A := by exact_mod_cast hA
      unfold lower upper
      field_simp
      nlinarith [(Nat.cast_nonneg (α := ℝ) N)]
    exact hc' _ _ (hgap.trans hb) (fun x h => (hx x h).1)
  · apply hc' (lower N A) (lower N A + width t N m) (by linarith)
    intro x h
    refine ⟨(hx x h).1.1, ?_⟩
    rcases (hx x h).2.2 with ⟨e,_⟩ | ⟨_,he⟩ | ⟨e,_⟩
    · contradiction
    · linarith [hwidth x h]
    · contradiction
  · apply hc' (upper N A - 2*width t N m) (upper N A) (by linarith)
    intro x h
    refine ⟨?_,(hx x h).1.2⟩
    rcases (hx x h).2.2 with ⟨e,_⟩ | ⟨e,_⟩ | ⟨_,he⟩
    · contradiction
    · contradiction
    · linarith [hwidth x h]

#print axioms region_of_cut
#print axioms region_card

end Erdos635.Trimming
