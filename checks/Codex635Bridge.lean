import Erdos635
import Codex635Maximum

/- Compare both maxima and check three propositions in the shape used by
Formal Conjectures PR 7346 (4bc2265a). Only the local library is imported. -/
namespace Audit635
open Erdos635 Finset

theorem same_maximum (t N : ℕ) (ht : 1 ≤ t) :
    Codex635.M (t : ℝ) N = maxCard t N := by
  classical
  have families : Codex635.family t N = ((Icc 1 N).powerset.filter (IsAdmissible t)) := by
    ext A
    have hr : (1:ℝ) ≤ t := by exact_mod_cast ht
    rw [Codex635.mem_family, Codex635.admissible_iff hr, Nat.ceil_natCast,
        mem_filter, mem_powerset, isValidSet_iff_isAdmissible ht]
  unfold Codex635.M maxCard
  rw [families]

example (N : ℕ) : maxCard 1 N = (N + 1) / 2 :=
  erdos_635_variants_t_eq_one N

example : ∀ t : ℕ, 1 ≤ t → ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → IsAdmissible t A →
      (A.card : ℝ) ≤ (1 / 2 + ε) * N :=
  erdos_635_parts_ii

example : ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ A : Finset ℕ,
    A ⊆ Finset.Icc 1 N ∧ IsAdmissible 2 A ∧
    (N : ℝ) / 2 + c * Real.log N ≤ A.card :=
  erdos_635_variants_logarithmic_lower_bound

#print axioms same_maximum
end Audit635
