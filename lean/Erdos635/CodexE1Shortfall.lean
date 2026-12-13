import Erdos635.CodexE1Payments
import Erdos635.CodexE1Reserve
import Erdos635.CodexE1Bad
import Erdos635.CodexE1Balances
import Erdos635.OrdinaryBudget

/-! E1. Total loss at the non-strip upper senders with a large prime power.
All charges are made to actual divisors and to at most one copy of each sign. -/
namespace Erdos635

open Real Finset
open scoped ArithmeticFunction Classical

variable {t N y : ℕ} {S : Finset ℕ}

noncomputable def C_e1_tot (t : ℕ) : ℝ := 2 * C_e1 (T_val t) + 24 + 676

theorem C_e1_tot_nonneg (ht : 2 ≤ t) : 0 ≤ C_e1_tot t := by
  unfold C_e1_tot
  have := C_e1_nonneg (T_val_pos ht)
  positivity

def E1.Exceptional (t N : ℕ) (S : Finset ℕ) (y : ℕ) : Prop :=
  E1.Shift t N S y ∧ ∃ p : ℕ, Nat.Prime p ∧ Odd p ∧ p^14 > N ∧
    P_val t N ≤ ((N-y:ℕ):ℝ) ∧ N-y < p^y.factorization p

open E1

theorem E1.single_shortfall (ht : 2 ≤ t) (hN : N₀_val t ≤ N) (hS : IsEvenIndep t N S)
    (hy : y ∈ S) (hlo : isLowDyadicUpper t N y) (he : isUpperE1 t N y)
    (hcase : isOmittedUpper y ∨ hasRetainedRes t N y) (hgood : ¬ E1.Exceptional t N S y) :
    max 0 (1 - ∑ z ∈ oddIcc N, totalWeight t N S y z) ≤ charges t N y := by
  have hm := mem_Icc.mp (hS.1.1 hy)
  have hy0 : 0 < y := hm.1
  have hr := he.2.2.1
  have hyN : y < N := by
    have := Nat.cast_pos.mp ((P_val_pos hN).trans_le hr)
    omega
  have hA := twoPart_ge_two_of_even hy0 (hS.2 y hy)
  obtain ⟨p,hp,ho,hpp,_,hb⟩ := he.2.2.2
  obtain ⟨b,h,l,hs⟩ := powers hy0 hp ho hr hpp hb
  have hby : N-y < b := hs.hb.symm ▸ hb
  have hbP := hr.trans_lt (show ((N-y:ℕ):ℝ) < (b:ℝ) by exact_mod_cast hby)
  have hres := mul_nonneg (Z_pos hN).le (res_nonneg_e1 hN hy hS he (resSlot y))
  have hsum : log N ≤ log N * ((∑ z ∈ oddIcc N, totalWeight t N S y z) + charges t N y) := by
    refine le_trans ?_ (cash_total hN hS hy he hlo ht)
    rcases hcase with hom | hrr
    · exact (omit_balance ht hN hbP).trans ((cash_omit ht hN hS hy he hom hs hyN hp hb).trans
        (le_add_of_nonneg_right hres))
    have hh : Half t N S := fun _ hz _ hf => stepRate_ge_half_Z ht hN hS hz hf
    have hc := cash_regular ht hN hS hh hy he hs hyN hp hb
    by_cases hsh : Shift t N S y
    · have hsmall : p^14 ≤ N := le_of_not_gt fun hgt => hgood ⟨hsh,p,hp,ho,hgt,hr,hb⟩
      have ha := shift_dyadic ht hN hS hy hsh
      exact (shift_balance ht hN hy0 hyN.le hA (twoPart_mul_oddPart y).symm hs.hw hbP hby
        hs.hl0 hs.hlp hp.two_le ha hsmall).trans (hc.trans (le_add_of_nonneg_right hres))
    · have hqm : hasRetainedMarker t N S (resSlot y) →
          qOrd t N S (markerWinner t N S (resSlot y)) = 1 :=
        fun hm => Classical.byContradiction fun hn => hsh ⟨hrr,hm,hn⟩
      have hw := reserve_lower ht hN hS hy he hrr hqm
      exact (reserve_balance ht hN hy0 hyN.le hA (twoPart_mul_oddPart y).symm hs.hw
        hbP hs.hl0 hs.hl2).trans (add_le_add hc hw)
  have h1 : 1 ≤ (∑ z ∈ oddIcc N, totalWeight t N S y z) + charges t N y :=
    le_of_mul_le_mul_left (by rw [mul_one]; exact hsum) (Z_pos hN)
  exact max_le (charges_nonneg (two_le_N hN) t y) (by linarith)

theorem e1_shortfall_sum_le (ht : 2 ≤ t) (hN : N₀_val t ≤ N) (hS : IsEvenIndep t N S) :
    ∑ x ∈ S.filter (fun x => isLowDyadicUpper t N x ∧ isUpperE1 t N x ∧
        (isOmittedUpper x ∨ hasRetainedRes t N x)),
      max 0 (1 - ∑ z ∈ oddIcc N, totalWeight t N S x z) ≤ C_e1_tot t * log (N:ℝ) := by
  let X := S.filter (fun x => isLowDyadicUpper t N x ∧ isUpperE1 t N x ∧
    (isOmittedUpper x ∨ hasRetainedRes t N x))
  let B := X.filter (E1.Exceptional t N S)
  have hB := bad_card ht hN hS B (Subset.trans (filter_subset _ _) (filter_subset _ _))
    (fun _ hx => (mem_filter.mp hx).2)
  calc
    _ ≤ ∑ y ∈ X, (charges t N y + if E1.Exceptional t N S y then (1:ℝ) else 0) := by
      apply sum_le_sum
      intro y hy
      obtain ⟨hys,hlo,he,hcase⟩ := mem_filter.mp hy
      split_ifs with hbad
      · have hpos : 0 ≤ ∑ z ∈ oddIcc N, totalWeight t N S y z :=
          sum_nonneg fun _ hz => totalWeight_nonneg ht hN hS hys hz
        have := charges_nonneg (two_le_N hN) t y
        exact max_le (by linarith) (by linarith)
      · rw [add_zero]
        exact E1.single_shortfall ht hN hS hys hlo he hcase hbad
    _ = (∑ y ∈ X, charges t N y) + B.card := by
      rw [sum_add_distrib,← sum_filter]
      simp only [B,sum_const,nsmul_eq_mul,mul_one]
    _ ≤ _ := by
      unfold C_e1_tot
      linarith [charges_sum ht (two_le_N hN) X]

#print axioms C_e1_tot_nonneg
#print axioms E1.single_shortfall
#print axioms e1_shortfall_sum_le

end Erdos635
