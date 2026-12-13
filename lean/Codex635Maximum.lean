import Erdos635.Main
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max

/-!
Independent formulation of the maximum in Erdős problem 635.
Thresholds may be real. The premise compares a signed real difference to
the threshold. Only in the divisibility test do we use natural subtraction.
-/

namespace Codex635

open Finset

def admissible (t : ℝ) (N : ℕ) (A : Finset ℕ) : Prop :=
  (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) ∧
  ∀ a ∈ A, ∀ b ∈ A, t ≤ (b : ℝ) - (a : ℝ) → ¬ (b - a ∣ b)

theorem admissible_iff {t : ℝ} (ht : 1 ≤ t) (N : ℕ) (A : Finset ℕ) :
    admissible t N A ↔ Erdos635.IsValidSet ⌈t⌉₊ N A := by
  constructor
  · rintro ⟨hr, hd⟩
    refine ⟨fun a ha ↦ mem_Icc.mpr (hr a ha), ?_⟩
    intro a ha b hb hab h
    apply hd a ha b hb
    simpa only [Nat.cast_sub hab.le] using Nat.ceil_le.mp h
  · rintro ⟨hr, hd⟩
    refine ⟨fun a ha ↦ mem_Icc.mp (hr ha), ?_⟩
    intro a ha b hb h
    have hab : a < b := by
      exact_mod_cast (show (a : ℝ) < (b : ℝ) by linarith)
    apply hd a ha b hb hab
    rw [Nat.ceil_le, Nat.cast_sub hab.le]
    exact h

open scoped Classical in
noncomputable def family (t : ℝ) (N : ℕ) : Finset (Finset ℕ) :=
  (Icc 1 N).powerset.filter (admissible t N)

theorem mem_family {t : ℝ} {N : ℕ} {A : Finset ℕ} :
    A ∈ family t N ↔ admissible t N A := by
  classical
  rw [family, mem_filter, mem_powerset]
  exact ⟨And.right, fun h ↦ ⟨fun a ha ↦ mem_Icc.mpr (h.1 a ha), h⟩⟩

noncomputable def M (t : ℝ) (N : ℕ) : ℕ := (family t N).sup Finset.card

theorem attained (t : ℝ) (N : ℕ) :
    ∃ A : Finset ℕ, admissible t N A ∧ A.card = M t N := by
  have hn : (family t N).Nonempty :=
    ⟨∅, mem_family.mpr (by simp [admissible])⟩
  obtain ⟨A, hA, hmax⟩ := Finset.exists_max_image (family t N) Finset.card hn
  exact ⟨A, mem_family.mp hA, le_antisymm (Finset.le_sup (f := Finset.card) hA)
    (Finset.sup_le_iff.mpr hmax)⟩

theorem card_le {t : ℝ} {N : ℕ} {A : Finset ℕ} (hA : admissible t N A) :
    A.card ≤ M t N := Finset.le_sup (f := Finset.card) (mem_family.mpr hA)

theorem M_one (N : ℕ) : M 1 N = (N + 1) / 2 := by
  have h (A : Finset ℕ) : admissible 1 N A ↔ Erdos635.IsValidSet 1 N A := by
    simpa using admissible_iff (t := 1) le_rfl N A
  obtain ⟨hu, B, hB, he⟩ := Erdos635.erdos_635_t_eq_one N
  obtain ⟨A, hA, ha⟩ := attained 1 N
  exact le_antisymm (ha ▸ hu A ((h A).mp hA)) (he ▸ card_le ((h B).mpr hB))

theorem M_excess (t : ℝ) (ht : 1 < t) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      c * Real.log (N : ℝ) ≤ (M t N : ℝ) - (((N+1)/2 : ℕ) : ℝ) ∧
      (M t N : ℝ) - (((N+1)/2 : ℕ) : ℝ) ≤ C * Real.log (N : ℝ) := by
  have hceil : 2 ≤ ⌈t⌉₊ := by
    by_contra! h
    have ht' := (Nat.ceil_le (a := t) (n := 1)).mp (by omega)
    norm_num at ht'
    exact ht.not_ge ht'
  obtain ⟨c, C, hc, hC, both⟩ := Erdos635.erdos_635_theta _ hceil
  refine ⟨c, C, hc, hC, fun N hN ↦ ?_⟩
  obtain ⟨⟨B, hB, hlow⟩, hu⟩ := both N hN
  obtain ⟨A, hA, ha⟩ := attained t N
  have bound := hu A ((admissible_iff ht.le N A).mp hA)
  rw [ha] at bound
  have hle : (B.card : ℝ) ≤ (M t N : ℝ) := by
    exact_mod_cast card_le ((admissible_iff ht.le N B).mpr hB)
  constructor <;> linarith

#print axioms admissible_iff
#print axioms attained
#print axioms card_le
#print axioms M_one
#print axioms M_excess

end Codex635
