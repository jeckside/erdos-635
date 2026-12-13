import Erdos635.CodexOrdinaryActual
import Erdos635.SlotCapacity

/-! Ordinary deficits for the actual slot assignment of §5. -/
namespace Erdos635

open Finset Real
open scoped ArithmeticFunction

variable {ι : Type*} {t N y z d : ℕ} {S : Finset ℕ}

noncomputable def C_ordinary (t : ℕ) : ℝ :=
  Ordinary.C_ord (48*(K_val t)^2) (a_val t) (b₀_val t)

theorem C_ordinary_nonneg (ht : 2 ≤ t) : 0 ≤ C_ordinary t :=
  Ordinary.C_ord_nonneg _ (a_val_pos ht).le (b₀_val_nonneg ht)

theorem Ordinary.base_rate_le (hN : N₀_val t ≤ N) (hS : IsEvenIndep t N S)
    (hy : y ∈ S) (hz : z ∈ oddIcc N) (hyz : y = z+d ∨ z = y+d) (hd : d ∣ oddPart y) :
    Λ d / QOrd t N S y ≤ Λ d / JVal N z := by
  refine div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg
    (JVal_pos_of_mem_oddIcc hN hz) (le_trans ?_ (le_max_left _ _))
  have hs := Ordinary.step_small hS hy hd
  have hn := (N₀_ge_million t).trans hN
  have hz0 := (mem_Icc.mp (mem_filter.mp hz).1).1
  unfold JVal LVal
  exact log_le_log (by positivity) ((min_le_right _ _).trans (by
    exact_mod_cast (show 4*z ≤ 6*y by omega)))

theorem Ordinary.min_price {Q J D : ℝ}
    (h : Λ d / Q ≤ Λ d / J) (hp : 0 < max 0 (Λ d / Q - min (Λ d / J) (Λ d / D))) :
    max 0 (Λ d / Q - min (Λ d / J) (Λ d / D)) ≤ Λ d * max 0 (1 / Q - 1 / D) := by
  have hl := sub_pos.mp ((lt_max_iff.mp hp).resolve_left (lt_irrefl _))
  have he : Λ d / D ≤ Λ d / J := by
    by_contra! h'
    rw [min_eq_left h'.le] at hl
    exact hl.not_ge h
  rw [min_eq_right he, mul_max_of_nonneg _ _ ArithmeticFunction.vonMangoldt_nonneg, mul_zero,
    mul_sub, mul_one_div, mul_one_div]

theorem Ordinary.contact_of_price (ht : 2 ≤ t) (hN : N₀_val t ≤ N) (hS : IsEvenIndep t N S)
    (hy : y ∈ S) (hz : z ∈ oddIcc N) (hyz : y = z+d ∨ z = y+d) (hd : d ∣ oddPart y)
    (hfree : ¬ isProhibitedStep t N S z d)
    (hp : 0 < max 0 (Λ d / QOrd t N S y - stepRate t N S z d)) :
    Ordinary.Contact N (48*(K_val t)^2) (a_val t) (b₀_val t) y z d
      (max 0 (Λ d / QOrd t N S y - stepRate t N S z d)) := by
  classical
  have h := Ordinary.base_rate_le hN hS hy hz hyz hd
  have hzero := (max_eq_left (sub_nonpos.mpr h)).le
  unfold stepRate at hp ⊢
  rw [if_neg hfree] at hp ⊢
  split_ifs at hp ⊢ with hm hdM he
  · exact Ordinary.actual_contact ht hN hS hy hz hyz hd hfree (markerWinner_spec hm.2).1
      hp (Or.inl ⟨hdM, Ordinary.min_price h hp⟩)
  · exact Ordinary.actual_contact ht hN hS hy hz hyz hd hfree (markerWinner_spec hm.2).1
      hp (Or.inr ⟨he.1,he.2,Ordinary.min_price h hp⟩)
  · exact (hp.not_ge hzero).elim
  · exact (hp.not_ge hzero).elim

theorem ordinary_shortfall_sum_le (ht : 2 ≤ t) (hN : N₀_val t ≤ N) (hS : IsEvenIndep t N S)
    (s : Finset ι) (y z d : ι → ℕ) (hu : Ordinary.Unique s y z d)
    (hc : ∀ i ∈ s, y i ∈ S ∧ z i ∈ oddIcc N ∧ (y i = z i + d i ∨ z i = y i + d i) ∧
      d i ∣ oddPart (y i) ∧ ¬ isProhibitedStep t N S (z i) (d i)) :
    ∑ i ∈ s, max 0 (Λ (d i) / QOrd t N S (y i) - stepRate t N S (z i) (d i)) ≤
      C_ordinary t * log N := by
  have hn : 2 ≤ N := by have := (N₀_ge_million t).trans hN; omega
  have hk := K_val_ge_seven t
  refine Ordinary.ordinary_sum_le hn (by exact Nat.succ_le_of_lt (by positivity : 0 < 48*(K_val t)^2)) (a_val_pos ht).le
    (b₀_val_nonneg ht) s y z d _ hu ?_
  intro i hi hp
  obtain ⟨hy,hz,hyz,hd,hfree⟩ := hc i hi
  exact Ordinary.contact_of_price ht hN hS hy hz hyz hd hfree hp

#print axioms C_ordinary_nonneg
#print axioms Ordinary.base_rate_le
#print axioms Ordinary.min_price
#print axioms Ordinary.contact_of_price
#print axioms ordinary_shortfall_sum_le

end Erdos635
