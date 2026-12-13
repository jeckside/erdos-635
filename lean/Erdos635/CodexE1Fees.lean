import Erdos635.CodexE1Credits
import Erdos635.CodexStripCredits
import Erdos635.CodexOrdinaryActual
import Erdos635.SlotCapacity

/-! Charges for E1 senders. The two usual signs and the possible extra
negative sign at distance 3d are accounted for separately. -/

namespace Erdos635.E1
open Real Finset
open scoped ArithmeticFunction

variable {N t y z d p j : ℕ} {S : Finset ℕ} {σ : Bool}

def Charged (t N y d : ℕ) (σ : Bool) : Prop :=
  ∃ p j : ℕ, d = p^j ∧ E1Credit N (T_val t) y p j σ

noncomputable def fee (t N y d : ℕ) (σ : Bool) : ℝ :=
  open scoped Classical in
  if Charged t N y d σ then Λ d else 0

noncomputable def lastFee (N y d : ℕ) : ℝ :=
  open scoped Classical in
  if Strip.Last N y (y-3*d) d then Λ d else 0

noncomputable def charges (t N y : ℕ) : ℝ :=
  (∑ d ∈ Icc 1 N, (fee t N y d false + fee t N y d true + lastFee N y d)) / log N

theorem fee_nonneg (t N y d : ℕ) (σ : Bool) : 0 ≤ fee t N y d σ := by
  unfold fee
  split_ifs
  exacts [ArithmeticFunction.vonMangoldt_nonneg, le_rfl]

theorem lastFee_nonneg (N y d : ℕ) : 0 ≤ lastFee N y d := by
  unfold lastFee
  split_ifs
  exacts [ArithmeticFunction.vonMangoldt_nonneg, le_rfl]

theorem charges_nonneg (hN : 2 ≤ N) (t y : ℕ) : 0 ≤ charges t N y := by
  have hn : 0 ≤ log (N:ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  exact div_nonneg (sum_nonneg fun d _ => add_nonneg
    (add_nonneg (fee_nonneg _ _ _ _ _) (fee_nonneg _ _ _ _ _)) (lastFee_nonneg _ _ _)) hn

theorem fee_sum (ht : 2 ≤ t) (hN : 2 ≤ N) (s : Finset (ℕ × ℕ)) (σ : Bool) :
    ∑ i ∈ s, fee t N i.1 i.2 σ / log N ≤ C_e1 (T_val t) * log N := by
  classical
  let r := s.filter (fun i => Charged t N i.1 i.2 σ)
  have hc : ∀ i ∈ r, Charged t N i.1 i.2 σ := fun i hi => (mem_filter.mp hi).2
  unfold Charged at hc
  choose! P J he hcredit using hc
  have hu : E1Unique r Prod.fst P J (fun _ => σ) := by
    intro i hi k hk h₁ h₂ h₃ _
    exact Prod.ext h₁ (by rw [he i hi,he k hk,h₂,h₃])
  have hh : ∑ i ∈ s, fee t N i.1 i.2 σ / log N = ∑ i ∈ r, Λ i.2 / log N := by
    unfold r fee
    rw [sum_filter]
    exact sum_congr rfl fun i _ => by split_ifs <;> simp
  rw [hh]
  refine le_trans (le_of_eq ?_) (e1_credit_sum_le hN (T_val_pos ht) r Prod.fst P J
    (fun _ => σ) hu hcredit)
  refine sum_congr rfl fun i hi => ?_
  have h := (hcredit i hi).1
  rw [he i hi,ArithmeticFunction.vonMangoldt_apply_pow h.hj.ne',
    ArithmeticFunction.vonMangoldt_apply_prime h.hp]

theorem lastFee_sum (hN : 2 ≤ N) (s : Finset (ℕ × ℕ)) :
    ∑ i ∈ s, lastFee N i.1 i.2 / log N ≤ 24 * log N := by
  classical
  let r := s.filter (fun i => Strip.Last N i.1 (i.1-3*i.2) i.2)
  have hh : ∑ i ∈ s, lastFee N i.1 i.2 / log N = ∑ i ∈ r, Λ i.2 / log N := by
    unfold r lastFee
    rw [sum_filter]
    exact sum_congr rfl fun i _ => by split_ifs <;> simp
  rw [hh]
  exact last_multiple_marker_sum hN r Prod.fst (fun i => i.1-3*i.2) Prod.snd
    (fun _ _ _ _ h₁ _ h₂ => Prod.ext h₁ h₂) (fun _ hi => (mem_filter.mp hi).2)

theorem charges_sum (ht : 2 ≤ t) (hN : 2 ≤ N) (X : Finset ℕ) :
    ∑ y ∈ X, charges t N y ≤ (2*C_e1 (T_val t) + 24)*log N := by
  let s := X ×ˢ Icc 1 N
  have hh : ∑ y ∈ X, charges t N y =
      ∑ i ∈ s, (fee t N i.1 i.2 false + fee t N i.1 i.2 true + lastFee N i.1 i.2)/log N := by
    unfold s charges
    rw [sum_product]
    simp only [div_eq_mul_inv, sum_mul]
  rw [hh]
  simp only [add_div,sum_add_distrib]
  linarith [fee_sum ht hN s false,fee_sum ht hN s true,lastFee_sum hN s]

#print axioms fee_nonneg
#print axioms lastFee_nonneg
#print axioms charges_nonneg
#print axioms fee_sum
#print axioms lastFee_sum
#print axioms charges_sum

end Erdos635.E1
