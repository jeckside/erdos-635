import Erdos635.CodexTrimmingAggregate
import Erdos635.CodexOrdinaryActual

/-! The three reset conditions for actual ordinary senders cost O_t(log N). -/
namespace Erdos635
open Real Finset
open scoped ArithmeticFunction

variable {t N x y A d p i : ℕ} {S : Finset ℕ}

theorem Trimming.band_le (hN : 0 < N) (ha : 2 ≤ A) (hx : (x:ℝ) ∈ intervalI N A) :
    A ≤ 2*N := by
  have ha' : (2:ℝ) ≤ A := by exact_mod_cast ha
  have hx' : (x:ℝ) < N := by
    refine hx.2.trans_lt ?_
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    linarith [(show (0:ℝ) < N by positivity)]
  have hn : x < N := by exact_mod_cast hx'
  have hg : (x:ℝ)+1 ≤ N := by exact_mod_cast hn
  have h := (Ordinary.band_bounds ha hx).2
  rw [le_div_iff₀ (by positivity)] at h
  exact_mod_cast (show (A:ℝ) ≤ 2*N by nlinarith)

theorem Trimming.sign_of_loss (ht : 2 ≤ t) (hN : N₀_val t ≤ N) (hS : IsEvenIndep t N S)
    (h : hasLostBaseAt t N S x p i A) :
    ∃ σ : Bool, if σ then A-1 ∣ x+p^i else p^i < x ∧ A-1 ∣ x-p^i := by
  obtain ⟨hp,htp,hi,_,ha,hx,_,_,hm⟩ := h
  rcases hm with hm | hm
  · have hm' : p^i < x ∧ isProhibitedStep t N S (x-p^i) (p^i) := hm
    exact ⟨false,hm'.1,Ordinary.prohibited_index ht hN hS hp hi htp ha hx
      (Or.inr (Nat.sub_add_cancel hm'.1.le).symm) hm'.2⟩
  · exact ⟨true,Ordinary.prohibited_index ht hN hS hp hi htp ha hx (Or.inl rfl) hm⟩

theorem Trimming.reset_region (ht : 2 ≤ t) (hN : N₀_val t ≤ N) (hS : IsEvenIndep t N S)
    (hx : x ∈ S) (hr : isResetOrd t N S x) :
    ∃ j, Trimming.Region t N (lossA t N S x) x j := by
  classical
  obtain ⟨_,_,hs,hany,hcut⟩ := hr
  have hs' := lossTriple_spec hany
  have hp := hs'.1
  have ha := Ordinary.dyadic_two hs'.2.2.2.2.1
  have hxA := hs'.2.2.2.2.2.1
  have hk : kPrelim t N S x ≤ log (lossQ t N S x:ℝ) := by
    unfold kPrelim
    split_ifs with h₀ h₁
    · exact log_nonneg (by exact_mod_cast hp.one_le)
    · exact le_rfl
    · have hcnt : lostSignCount t N S x = 2 := by
        have hle : lostSignCount t N S x ≤ 2 := by
          unfold lostSignCount
          rw [if_pos hany]
          dsimp only
          split_ifs <;> omega
        omega
      exact (hs.ne' (double_loss_D2_sPrelim_zero ht hN hS hx hcnt
        (fun h => h₁ (Or.inr h)))).elim
  have hx0 := (mem_Icc.mp (hS.1.1 hx)).1
  have hL : 0 < LVal x := by
    apply log_pos
    have hx' : (1:ℝ) ≤ x := by exact_mod_cast hx0
    linarith
  have hsup : Collision.SupplementBound x (lossQ t N S x) (b₀_val t) 0 := by
    unfold sPrelim at hs
    have hh := (lt_max_iff.mp hs).resolve_left (lt_irrefl _)
    refine ⟨le_rfl,hh.le.trans ?_⟩
    exact sub_le_sub_left (div_le_div_of_nonneg_right (by linarith) hL.le) _
  have hu := hsup.active hx0 hp.pos (six_exp_le_K_val t)
  exact Trimming.region_of_cut ha hp.one_le (Ordinary.lost_le hs').2 hxA hu hcut

theorem trimming_sum_le (ht : 2 ≤ t) (hN : N₀_val t ≤ N) (hS : IsEvenIndep t N S)
    (X : Finset ℕ) (hX : X ⊆ S) (hreset : ∀ x ∈ X, isResetOrd t N S x) :
    ∑ x ∈ X, log (lossQ t N S x : ℝ) / log N ≤ C_trim t * log N := by
  classical
  let A := lossA t N S
  let d := fun x => lossQ t N S x ^ lossI t N S x
  have hn : 2 ≤ N := by have := (N₀_ge_million t).trans hN; omega
  have hspec := fun x hx => lossTriple_spec (hreset x hx).2.2.2.1
  choose! σ hσ using fun x hx => Trimming.sign_of_loss ht hN hS (hspec x hx)
  choose! j hj using fun x hx => Trimming.reset_region ht hN hS (hX hx) (hreset x hx)
  have heq : ∑ x ∈ X, log (lossQ t N S x:ℝ) / log N = ∑ x ∈ X, Λ (d x) / log N := by
    apply sum_congr rfl
    intro x hx
    have h := hspec x hx
    have hi := h.2.2.1
    unfold d
    rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega : lossI t N S x ≠ 0),
      ArithmeticFunction.vonMangoldt_apply_prime h.1]
  rw [heq]
  refine Trimming.aggregate hn X A d σ j ?_ (fun x hx => (hspec x hx).2.2.2.2.2.2.1) hj ?_
  · intro x hx
    have hs := hspec x hx
    have ha := hs.2.2.2.2.1
    have hle := Trimming.band_le (by omega) (Ordinary.dyadic_two ha) hs.2.2.2.2.2.1
    obtain ⟨a,ha,he⟩ := ha
    exact ⟨a,ha,he,hle⟩
  · intro x hx y hy hxy ha hd he
    have hx' : if σ x then A x - 1 ∣ x + d x else d x < x ∧ A x - 1 ∣ x - d x := hσ x hx
    have hy' : if σ y then A y - 1 ∣ y + d y else d y < y ∧ A y - 1 ∣ y - d y := hσ y hy
    rw [← ha,← hd,← he] at hy'
    split_ifs at hx' hy' with h
    · simpa only [Nat.add_sub_add_right] using Nat.dvd_sub hy' hx'
    · have h1 := hx'.1
      have h2 := hy'.1
      have h3 := Nat.dvd_sub hy'.2 hx'.2
      rwa [show y-d x-(x-d x) = y-x by omega] at h3

#print axioms Trimming.band_le
#print axioms Trimming.sign_of_loss
#print axioms Trimming.reset_region
#print axioms trimming_sum_le

end Erdos635
