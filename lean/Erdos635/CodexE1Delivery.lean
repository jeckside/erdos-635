import Erdos635.CodexE1Fees

/-! E1. Bounds for the budget at one divisor and for the total assignment. -/
namespace Erdos635.E1
open Real Finset
open scoped ArithmeticFunction

variable {N t y z z' d : ℕ} {S : Finset ℕ}

theorem two_le_N (hN : N₀_val t ≤ N) : 2 ≤ N := by
  have := (N₀_ge_million t).trans hN
  omega

theorem Z_pos (hN : N₀_val t ≤ N) : 0 < log (N:ℝ) :=
  log_pos (by exact_mod_cast two_le_N hN)

noncomputable def piece (t N : ℕ) (S : Finset ℕ) (y d z : ℕ) : ℝ :=
  if d ∈ usualSteps t N z then budgetWeight t N S y z d else 0

noncomputable def cash (t N : ℕ) (S : Finset ℕ) (y d : ℕ) : ℝ :=
  log N * (∑ z ∈ oddIcc N, piece t N S y d z) + fee t N y d false + fee t N y d true + lastFee N y d

theorem piece_nonneg (ht : 2 ≤ t) (hN : N₀_val t ≤ N) (hS : IsEvenIndep t N S)
    (y d : ℕ) (hz : z ∈ oddIcc N) : 0 ≤ piece t N S y d z := by
  unfold piece budgetWeight
  split_ifs <;> first | exact le_rfl | exact stepRate_nonneg ht hN hS hz

theorem cash_nonneg (ht : 2 ≤ t) (hN : N₀_val t ≤ N) (hS : IsEvenIndep t N S)
    (y d : ℕ) : 0 ≤ cash t N S y d :=
  add_nonneg (add_nonneg (add_nonneg (mul_nonneg (Z_pos hN).le
    (sum_nonneg fun _ hz => piece_nonneg ht hN hS y d hz))
    (fee_nonneg _ _ _ _ _)) (fee_nonneg _ _ _ _ _)) (lastFee_nonneg _ _ _)

theorem one_piece (ht : 2 ≤ t) (hN : N₀_val t ≤ N) (hS : IsEvenIndep t N S)
    (y d : ℕ) (hz : z ∈ oddIcc N) :
    log N * piece t N S y d z + fee t N y d false ≤ cash t N S y d := by
  have h := single_le_sum (f := piece t N S y d)
    (fun _ hw => piece_nonneg ht hN hS y d hw) hz
  unfold cash
  linarith [mul_le_mul_of_nonneg_left h (Z_pos hN).le,
    fee_nonneg t N y d true,lastFee_nonneg N y d]

theorem two_pieces (ht : 2 ≤ t) (hN : N₀_val t ≤ N) (hS : IsEvenIndep t N S)
    (y d : ℕ) (hz : z ∈ oddIcc N) (hz' : z' ∈ oddIcc N) (hne : z ≠ z') :
    log N * piece t N S y d z + log N * piece t N S y d z' +
      fee t N y d false + fee t N y d true + lastFee N y d ≤ cash t N S y d := by
  have hs : ({z,z'} : Finset ℕ) ⊆ oddIcc N := by
    intro i hi
    rcases mem_insert.mp hi with rfl | h
    · exact hz
    · rwa [mem_singleton.mp h]
  have h := sum_le_sum_of_subset_of_nonneg (f := piece t N S y d) hs
    (fun i hi _ => piece_nonneg ht hN hS y d hi)
  rw [sum_pair hne] at h
  unfold cash
  linarith [mul_le_mul_of_nonneg_left h (Z_pos hN).le]

theorem sum_pieces (hz : z ∈ oddIcc N) (t y : ℕ) (S : Finset ℕ) :
    ∑ d ∈ Icc 1 N, piece t N S y d z = wBudget t N S y z := by
  classical
  have hsub : usualSteps t N z ⊆ Icc 1 N := by
    intro d hd
    have h := Nat.mem_divisors.mp (mem_filter.mp hd).1
    exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos h.1 (Nat.pos_of_ne_zero h.2),
      (Nat.le_of_dvd (Nat.pos_of_ne_zero h.2) h.1).trans (mem_Icc.mp (mem_filter.mp hz).1).2⟩
  have he : (Icc 1 N).filter (fun d => d ∈ usualSteps t N z) = usualSteps t N z := by
    ext d
    exact mem_filter.trans (and_iff_right_of_imp fun h => hsub h)
  unfold piece wBudget
  rw [← sum_filter, he]

theorem mark_lp_nonneg (he : isUpperE1 t N y) (z : ℕ) (S : Finset ℕ) :
    0 ≤ wMark t N S y z ∧ 0 ≤ wLP t N S y z := by
  constructor
  · unfold wMark
    split_ifs <;> first | exact le_rfl | exact le_max_left _ _
  · unfold wLP
    rw [if_neg (fun h => he.2.1 h.1)]

theorem res_nonneg_e1 (hN : N₀_val t ≤ N) (hy : y ∈ S) (hS : IsEvenIndep t N S)
    (he : isUpperE1 t N y) (z : ℕ) : 0 ≤ wRes t N S y z := by
  have hm := mem_Icc.mp (hS.1.1 hy)
  have hu := oddPart_pos_of_pos hm.1
  have huN := (Nat.le_of_dvd hm.1 (oddPart_dvd_self y)).trans hm.2
  have h1 : 0 ≤ 1 - fVal t (oddPart y) / log N := by
    rw [sub_nonneg,div_le_one (Z_pos hN)]
    exact (fVal_le_log hu).trans (log_le_log (by positivity) (by exact_mod_cast huN))
  unfold wRes
  simp only [if_pos he]
  split_ifs <;> first | exact h1 | exact le_rfl | exact le_max_left _ _

theorem cash_total (hN : N₀_val t ≤ N) (hS : IsEvenIndep t N S)
    (hy : y ∈ S) (he : isUpperE1 t N y) (hlo : isLowDyadicUpper t N y) (ht : 2 ≤ t) :
    ∑ d ∈ Icc 1 N, cash t N S y d + log N * wRes t N S y (resSlot y) ≤
      log N * ((∑ z ∈ oddIcc N, totalWeight t N S y z) + charges t N y) := by
  have hm := mem_Icc.mp (hS.1.1 hy)
  have hr := (resSlot_props ht hN hm.1 hm.2 (hS.2 y hy) hlo).2.1
  have h1 : wRes t N S y (resSlot y) ≤ ∑ z ∈ oddIcc N, wRes t N S y z :=
    single_le_sum (fun z _ => res_nonneg_e1 hN hy hS he z) hr
  have h2 : (∑ z ∈ oddIcc N, wBudget t N S y z) + wRes t N S y (resSlot y) ≤
      ∑ z ∈ oddIcc N, totalWeight t N S y z := by
    refine le_trans (add_le_add le_rfl h1) ?_
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro z _
    obtain ⟨h₁,h₂⟩ := mark_lp_nonneg he z S
    unfold totalWeight
    linarith
  have h3 : ∑ d ∈ Icc 1 N, ∑ z ∈ oddIcc N, piece t N S y d z =
      ∑ z ∈ oddIcc N, wBudget t N S y z := by
    rw [sum_comm]
    exact sum_congr rfl fun z hz => sum_pieces hz t y S
  unfold cash charges
  simp only [sum_add_distrib, ← mul_sum,h3]
  rw [mul_add (log (N:ℝ)) _ (_ / _),mul_div_cancel₀ _ (Z_pos hN).ne']
  linarith [mul_le_mul_of_nonneg_left h2 (Z_pos hN).le]

#print axioms two_le_N
#print axioms Z_pos
#print axioms piece_nonneg
#print axioms cash_nonneg
#print axioms one_piece
#print axioms two_pieces
#print axioms sum_pieces
#print axioms mark_lp_nonneg
#print axioms res_nonneg_e1
#print axioms cash_total

end Erdos635.E1
