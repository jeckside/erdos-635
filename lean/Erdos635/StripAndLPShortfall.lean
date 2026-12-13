import Erdos635.OrdinaryBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Erdős Problem #635 — Discarded, Paired LP, Strip, and Upper LP Shortfall Bounds
(`paper/codex_635_log.md` §§2, 4, 6, 8)

Proves the complete `O_t(log N)` shortfall bounds for FOUR of the five remaining sender classes:
1. `discarded_shortfall_sum_le`: discarded exceptional, high-dyadic uppers, endpoint-trimmed
   uppers, and small-odd-part ordinary senders (`≤ C_disc t * log N`).
2. `pairedLP_shortfall_zero`: every paired large-prime sender (`isPairedLP t N y`) has shortfall `= 0`.
3. `strip_shortfall_sum_le`: all retained and omitted strip senders (`isLowDyadicUpper ∧ isUpperStrip`)
   have total shortfall `≤ C_strip_tot t * log N` (via `CodexStripCredits`).
4. `upperLP_shortfall_sum_le`: all retained and omitted upper large-prime senders
   (`isLowDyadicUpper ∧ isUpperLP`) have total shortfall `≤ C_lp_tot t * log N`
   (via `large_prime_balance_ineq`, `large_prime_q_gt1_zero_shortfall`, and `CodexStripCredits`).
-/

namespace Erdos635

open Finset Real
open scoped ArithmeticFunction

/-! ## 1. Elementary `Nat.log 2 N + 1 ≤ 3 * Real.log N` & `4096 * H^6 < N` Helpers -/

lemma nat_log2_add_one_le {t N : ℕ} (hN : N₀_val t ≤ N) :
    ((Nat.log 2 N + 1 : ℕ) : ℝ) ≤ 3 * Real.log (N : ℝ) := by
  have hN1m : 1000000 ≤ N := (N₀_ge_million t).trans hN
  have h1 : (Nat.log 2 N : ℝ) ≤ 2 * Real.log (N : ℝ) := Collision.n_log_le (by omega)
  have h2 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
    have h2e : Real.exp 1 ≤ (N : ℝ) := by
      have he : Real.exp 1 ≤ 4 := by
        have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
          linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
        have h2 : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
          have hsq := pow_le_pow_left₀ (by norm_num) h1 2
          rw [← Real.exp_nat_mul] at hsq; norm_num at hsq; exact hsq
        rw [Real.exp_neg] at h2
        have hpos := Real.exp_pos 1
        have hmul := mul_le_mul_of_nonneg_right h2 hpos.le
        rw [inv_mul_cancel₀ hpos.ne'] at hmul; linarith
      have hNR : (1000000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1m
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos 1) h2e
  push_cast; linarith

/-- From `N ≥ N₀_val t ≥ exp(20*(a+b+b₀+20))`, we have `(4 * H_val t)^6 < N` (so `4 * P < N^(2/3)`). -/
lemma four_H_pow6_lt_N {t N : ℕ} (ht : 2 ≤ t) (hN : N₀_val t ≤ N) :
    (4 * (H_val t : ℝ)) ^ 6 < (N : ℝ) := by
  -- Use `N₀_val t ≥ 100 * H^6`? Wait: `4^6 = 4096 > 100`, so use `N₀_val t ≥ exp(20 * (a + b + b₀ + 20))`!
  -- Actually `H_val t ≤ 2 * max(√K + 10, T * exp(a+b₀+20), 1/η + 10)`, and EVERY term is `< exp(2 a + 2 b₀ + 40)`!
  -- Check each of the 3 terms in `H_val t`:
  -- 1. `√K + 10 < K + 10 ≤ exp(a)` (since `a ≥ 160 log K + 1600`)
  -- 2. `T * exp(a + b₀ + 20) ≤ exp(a + 2 b₀ + 20)` (since `T ≤ 2 T ≤ exp(b₀)`)
  -- 3. `1 / η + 10 ≤ 24 * exp(a + 2 b₀ + 20) + 10 < exp(a + 2 b₀ + 25)`!
  -- So `4 * H_val t < exp(a + 2 b₀ + 30)`, hence `(4 * H_val t)^6 < exp(6 a + 12 b₀ + 180) < exp(20 (a + b + b₀ + 20)) ≤ N`!
  have ha_pos := a_val_pos ht
  have hb_nn := b_val_nonneg ht
  have hb0_nn := b₀_val_nonneg ht
  have h1_lt_T : (1 : ℝ) ≤ (T_val t : ℝ) := by exact_mod_cast T_val_pos ht
  have hT_le_eb0 : (T_val t : ℝ) ≤ Real.exp (b₀_val t) := by
    have h1 : Real.log (T_val t : ℝ) ≤ b₀_val t := by
      unfold b₀_val
      have h2 : Real.log (T_val t : ℝ) ≤ Real.log (2 * (T_val t : ℝ)) :=
        Real.log_le_log (by linarith) (by linarith)
      have h3 : 0 ≤ Real.log (2 * (T_val t : ℝ)) := Real.log_nonneg (by linarith)
      linarith
    calc (T_val t : ℝ) = Real.exp (Real.log (T_val t : ℝ)) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp (b₀_val t) := Real.exp_le_exp.mpr h1
  have hK_le_ea : (K_val t : ℝ) ≤ Real.exp (a_val t) := by
    have hKpos : (0 : ℝ) < (K_val t : ℝ) := by
      have := K_val_ge_seven t; exact_mod_cast (by omega : 0 < K_val t)
    have hlogK_le : Real.log (K_val t : ℝ) ≤ a_val t := by
      unfold a_val
      have hK1 : 0 ≤ Real.log (K_val t : ℝ) := Real.log_nonneg (by exact_mod_cast K_val_ge_seven t)
      have h12 : 0 ≤ Real.log 12 := Real.log_nonneg (by norm_num)
      linarith
    calc (K_val t : ℝ) = Real.exp (Real.log (K_val t : ℝ)) := (Real.exp_log hKpos).symm
      _ ≤ Real.exp (a_val t) := Real.exp_le_exp.mpr hlogK_le
  have hsqK_le : Real.sqrt (K_val t : ℝ) + 10 ≤ 24 * Real.exp (a_val t + 2 * b₀_val t + 20) + 10 := by
    have h1 : Real.sqrt (K_val t : ℝ) ≤ (K_val t : ℝ) := by
      have hK1 : (1 : ℝ) ≤ (K_val t : ℝ) := by exact_mod_cast K_val_ge_seven t
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    have h2 : Real.exp (a_val t) ≤ Real.exp (a_val t + 2 * b₀_val t + 20) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith [Real.exp_pos (a_val t + 2 * b₀_val t + 20)]
  have hTexp_le : (T_val t : ℝ) * Real.exp (a_val t + b₀_val t + 20) ≤
      24 * Real.exp (a_val t + 2 * b₀_val t + 20) + 10 := by
    have h1 : (T_val t : ℝ) * Real.exp (a_val t + b₀_val t + 20) ≤
        Real.exp (b₀_val t) * Real.exp (a_val t + b₀_val t + 20) :=
      mul_le_mul_of_nonneg_right hT_le_eb0 (Real.exp_pos _).le
    rw [← Real.exp_add] at h1
    have heq : b₀_val t + (a_val t + b₀_val t + 20) = a_val t + 2 * b₀_val t + 20 := by ring
    rw [heq] at h1
    linarith [Real.exp_pos (a_val t + 2 * b₀_val t + 20)]
  have hinv_η_le : 1 / η_val t + 10 ≤ 24 * Real.exp (a_val t + 2 * b₀_val t + 20) + 10 := by
    have hη_ge : (1 / 24 : ℝ) * Real.exp (-(a_val t + 2 * b₀_val t + 20)) ≤ η_val t := by
      unfold η_val
      refine le_min ?_ (le_min ?_ le_rfl)
      · have : Real.exp (-(a_val t + 2 * b₀_val t + 20)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        linarith
      · have : Real.exp (-(a_val t + 2 * b₀_val t + 20)) ≤ Real.exp (-(a_val t / 2)) :=
          Real.exp_le_exp.mpr (by linarith)
        linarith [Real.exp_pos (-(a_val t / 2))]
    have hrec : 1 / η_val t ≤ 24 * Real.exp (a_val t + 2 * b₀_val t + 20) := by
      rw [div_le_iff₀ (η_val_pos t)]
      have h1 := mul_le_mul_of_nonneg_left hη_ge (by positivity : (0 : ℝ) ≤ 24 * Real.exp (a_val t + 2 * b₀_val t + 20))
      have h2 : 24 * Real.exp (a_val t + 2 * b₀_val t + 20) *
          ((1 / 24 : ℝ) * Real.exp (-(a_val t + 2 * b₀_val t + 20))) = 1 := by
        rw [show 24 * Real.exp (a_val t + 2 * b₀_val t + 20) *
            ((1 / 24 : ℝ) * Real.exp (-(a_val t + 2 * b₀_val t + 20))) =
            Real.exp (a_val t + 2 * b₀_val t + 20) * Real.exp (-(a_val t + 2 * b₀_val t + 20)) by ring]
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      linarith
    linarith
  have hH_le : (H_val t : ℝ) ≤ 25 * Real.exp (a_val t + 2 * b₀_val t + 20) := by
    unfold H_val
    set M := max (Real.sqrt (K_val t : ℝ) + 10)
      (max ((T_val t : ℝ) * Real.exp (a_val t + b₀_val t + 20)) (1 / η_val t + 10))
    have hM_le : M ≤ 24 * Real.exp (a_val t + 2 * b₀_val t + 20) + 10 :=
      max_le hsqK_le (max_le hTexp_le hinv_η_le)
    have hM_nn : 0 ≤ M := le_trans (by positivity : (0 : ℝ) ≤ Real.sqrt (K_val t : ℝ) + 10) (le_max_left _ _)
    have hceil : ((Nat.ceil M : ℕ) : ℝ) < M + 1 := Nat.ceil_lt_add_one hM_nn
    have hexp_big : (21 : ℝ) ≤ Real.exp (a_val t + 2 * b₀_val t + 20) := by
      have := Real.add_one_le_exp (a_val t + 2 * b₀_val t + 20)
      linarith
    push_cast; linarith
  have h4H_lt : 4 * (H_val t : ℝ) < Real.exp (a_val t + 2 * b₀_val t + 25) := by
    have h100 : (100 : ℝ) < Real.exp 5 := by
      have h26 : (2.6 : ℝ) ≤ Real.exp 1 := by
        have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 5
        simp [Finset.sum_range_succ, Nat.factorial] at this; linarith
      have h5 := pow_le_pow_left₀ (by norm_num) h26 5
      rw [← Real.exp_nat_mul] at h5; norm_num at h5; linarith
    calc 4 * (H_val t : ℝ)
        ≤ 100 * Real.exp (a_val t + 2 * b₀_val t + 20) := by linarith
      _ < Real.exp 5 * Real.exp (a_val t + 2 * b₀_val t + 20) :=
          mul_lt_mul_of_pos_right h100 (Real.exp_pos _)
      _ = Real.exp (a_val t + 2 * b₀_val t + 25) := by rw [← Real.exp_add]; ring_nf
  have hpow6 : (4 * (H_val t : ℝ)) ^ 6 < Real.exp (20 * (a_val t + b_val t + b₀_val t + 20)) := by
    have h1 := pow_lt_pow_left₀ h4H_lt (by positivity) (by norm_num : 6 ≠ 0)
    rw [← Real.exp_nat_mul] at h1
    refine h1.trans_le (Real.exp_le_exp.mpr ?_)
    push_cast; linarith
  have hN_ge_exp : Real.exp (20 * (a_val t + b_val t + b₀_val t + 20)) ≤ (N : ℝ) := by
    have h1 : Nat.ceil (Real.exp (20 * (a_val t + b_val t + b₀_val t + 20))) + 100 ≤ N :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _))))).trans hN
    have h2 := Nat.le_ceil (Real.exp (20 * (a_val t + b_val t + b₀_val t + 20)))
    have h3 : (Nat.ceil (Real.exp (20 * (a_val t + b_val t + b₀_val t + 20))) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (Real.exp (20 * (a_val t + b_val t + b₀_val t + 20))) ≤ N)
    linarith
  linarith

/-! ## 2. Discarded Senders Shortfall (`≤ C_disc t * Real.log N`) -/

def isDiscardedSender (t N x : ℕ) : Prop :=
  isDiscardedExc t N x ∨
  (isUpper t N x ∧ ¬ isLowDyadicUpper t N x) ∨
  (isLowDyadicUpper t N x ∧ ¬ isOmittedUpper x ∧ ¬ isWellInsideIA t N (twoPart x) (resSlot x)) ∨
  (isOrdinary t N x ∧ oddPart x < U₀_val t)

noncomputable def C_disc (t : ℕ) : ℝ :=
  6 + (4 * (H_val t : ℝ) ^ 2 + 1) + 3 * (20 * (T_val t : ℝ) + 2) + 3 * (U₀_val t : ℝ)

lemma C_disc_nonneg (t : ℕ) : 0 ≤ C_disc t := by
  unfold C_disc; positivity

/-- Every high-dyadic upper sender (`isUpper ∧ twoPart x > √N / (2 H)`) lies in `(N - 2 P, N]` (§2). -/
lemma high_dyadic_upper_near_top {t N x : ℕ} (hN : N₀_val t ≤ N)
    (hx_pos : 0 < x) (hxN : x ≤ N)
    (hup : isUpper t N x) (hhi : ¬ isLowDyadicUpper t N x) :
    (N : ℝ) - 2 * P_val t N < (x : ℝ) := by
  have hN1m : 1000000 ≤ N := (N₀_ge_million t).trans hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hHpos : (0 : ℝ) < (H_val t : ℝ) := by
    have := H_val_ge_ten t; exact_mod_cast (by omega : 0 < H_val t)
  have hC_gt : Real.sqrt (N : ℝ) / (2 * (H_val t : ℝ)) < (twoPart x : ℝ) := by
    by_contra hle; push Not at hle; exact hhi ⟨hup, hle⟩
  have hCu : (twoPart x : ℝ) * (oddPart x : ℝ) = (x : ℝ) := by exact_mod_cast twoPart_mul_oddPart x
  have hu_lt_2P : (oddPart x : ℝ) < 2 * P_val t N := by
    have h1 : (Real.sqrt (N : ℝ) / (2 * (H_val t : ℝ))) * (oddPart x : ℝ) < (x : ℝ) := by
      have hu_posR : (0 : ℝ) < (oddPart x : ℝ) := by exact_mod_cast oddPart_pos_of_pos hx_pos
      rw [← hCu]; exact mul_lt_mul_of_pos_right hC_gt hu_posR
    have hx_le : (x : ℝ) ≤ (N : ℝ) := by exact_mod_cast hxN
    have hmul := mul_lt_mul_of_pos_left (lt_of_lt_of_le h1 hx_le)
      (by positivity : (0 : ℝ) < 2 * (H_val t : ℝ))
    have hsq_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
    have hrew1 : 2 * (H_val t : ℝ) * (Real.sqrt (N : ℝ) / (2 * (H_val t : ℝ)) * (oddPart x : ℝ)) =
        Real.sqrt (N : ℝ) * (oddPart x : ℝ) := by field_simp
    have hrew2 : 2 * (H_val t : ℝ) * (N : ℝ) = Real.sqrt (N : ℝ) * (2 * P_val t N) := by
      unfold P_val
      have : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hNpos.le
      nlinarith
    rw [hrew1, hrew2] at hmul
    nlinarith
  -- In every upper case, `N - x < P` (strip) OR `N - x < oddPart x < 2 P` (LP / E1)!
  rcases hup with ⟨_, p, hp, hpx, hrx⟩ | ⟨_, _, hstrip⟩ | ⟨_, _, _, p, hp, hp_odd, _, _, hrx⟩
  · have hpu := largePrime_dvd_oddPart hN hp hpx
    have hp_le_u : p ≤ oddPart x := Nat.le_of_dvd (oddPart_pos_of_pos hx_pos) hpu
    have hrx_R : (N : ℝ) - (x : ℝ) < (oddPart x : ℝ) := by
      rw [← Nat.cast_sub hxN]; exact_mod_cast lt_of_lt_of_le hrx hp_le_u
    linarith
  · have hPpos := P_val_pos hN
    have hrx_R : (N : ℝ) - (x : ℝ) < P_val t N := by rw [← Nat.cast_sub hxN]; exact hstrip
    linarith
  · have hpe_dvd : p ^ x.factorization p ∣ x := Nat.ordProj_dvd x p
    have hcop : Nat.Coprime (p ^ x.factorization p) (twoPart x) := by
      unfold twoPart; exact (Nat.coprime_two_right.mpr hp_odd.pow).pow_right _
    have hpe_u : p ^ x.factorization p ∣ oddPart x := hcop.dvd_of_dvd_mul_left (by rwa [twoPart_mul_oddPart])
    have hpe_le_u : p ^ x.factorization p ≤ oddPart x := Nat.le_of_dvd (oddPart_pos_of_pos hx_pos) hpe_u
    have hrx_R : (N : ℝ) - (x : ℝ) < (oddPart x : ℝ) := by
      rw [← Nat.cast_sub hxN]; exact_mod_cast lt_of_lt_of_le hrx hpe_le_u
    linarith

theorem discarded_shortfall_sum_le {t N : ℕ} {S : Finset ℕ}
    (ht : 2 ≤ t) (hN : N₀_val t ≤ N) (hS : IsEvenIndep t N S) :
    open scoped Classical in
    ∑ x ∈ S.filter (fun x ↦ isDiscardedSender t N x),
      max 0 (1 - ∑ z ∈ oddIcc N, totalWeight t N S x z) ≤ C_disc t * Real.log (N : ℝ) := by
  classical
  have hN1m : 1000000 ≤ N := (N₀_ge_million t).trans hN
  have hZ_ge1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
    have h2e : Real.exp 1 ≤ (N : ℝ) := by
      have he : Real.exp 1 ≤ 4 := by
        have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
          linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
        have h2 : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
          have hsq := pow_le_pow_left₀ (by norm_num) h1 2
          rw [← Real.exp_nat_mul] at hsq; norm_num at hsq; exact hsq
        rw [Real.exp_neg] at h2
        have hpos := Real.exp_pos 1
        have hmul := mul_le_mul_of_nonneg_right h2 hpos.le
        rw [inv_mul_cancel₀ hpos.ne'] at hmul; linarith
      have hNR : (1000000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1m
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos 1) h2e
  set D := S.filter (fun x ↦ isDiscardedSender t N x)
  -- Each discarded sender contributes `≤ 1` to shortfall!
  have hle_card : ∑ x ∈ D, max 0 (1 - ∑ z ∈ oddIcc N, totalWeight t N S x z) ≤ (D.card : ℝ) := by
    calc ∑ x ∈ D, max 0 (1 - ∑ z ∈ oddIcc N, totalWeight t N S x z)
        ≤ ∑ _x ∈ D, (1 : ℝ) := Finset.sum_le_sum fun x hx ↦ by
          have hsum_nn : 0 ≤ ∑ z ∈ oddIcc N, totalWeight t N S x z :=
            Finset.sum_nonneg fun z hz ↦ totalWeight_nonneg ht hN hS (mem_filter.mp hx).1 hz
          exact max_le (by norm_num) (by linarith)
      _ = (D.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  refine hle_card.trans ?_
  set D₁ := S.filter (fun x ↦ isDiscardedExc t N x)
  set D₂ := S.filter (fun x ↦ isUpper t N x ∧ ¬ isLowDyadicUpper t N x)
  set D₃ := S.filter (fun x ↦ isLowDyadicUpper t N x ∧ ¬ isOmittedUpper x ∧
    ¬ isWellInsideIA t N (twoPart x) (resSlot x))
  set D₄ := S.filter (fun x ↦ isOrdinary t N x ∧ oddPart x < U₀_val t)
  have hsub : D ⊆ D₁ ∪ D₂ ∪ D₃ ∪ D₄ := by
    intro x hx
    obtain ⟨hxS, hdisc⟩ := mem_filter.mp hx
    simp only [mem_union, D₁, D₂, D₃, D₄, mem_filter]
    rcases hdisc with h1 | h2 | h3 | h4
    · exact Or.inl (Or.inl (Or.inl ⟨hxS, h1⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨hxS, h2⟩))
    · exact Or.inl (Or.inr ⟨hxS, h3⟩)
    · exact Or.inr ⟨hxS, h4⟩
  have hcard_sum : (D.card : ℝ) ≤ (D₁.card : ℝ) + (D₂.card : ℝ) + (D₃.card : ℝ) + (D₄.card : ℝ) := by
    have h1 : D.card ≤ D₁.card + D₂.card + D₃.card + D₄.card :=
      (card_le_card hsub).trans ((card_union_le _ _).trans
        (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _))
    exact_mod_cast h1
  have hlog2 := nat_log2_add_one_le hN
  have hD₁ : (D₁.card : ℝ) ≤ 6 * Real.log (N : ℝ) := by
    have h := card_discarded_exceptional_le (by omega) (P_sq_gt_N_add_one hN) S
      (fun x hx ↦ (mem_Icc.mp (hS.1.1 hx)).2) D₁ (filter_subset _ _) (fun x hx ↦ (mem_filter.mp hx).2)
    have hR : (D₁.card : ℝ) ≤ 2 * ((Nat.log 2 N + 1 : ℕ) : ℝ) := by exact_mod_cast h
    linarith
  have hD₂ : (D₂.card : ℝ) ≤ (4 * (H_val t : ℝ) ^ 2 + 1) * Real.log (N : ℝ) := by
    have h := card_high_dyadic_upper_le (t := t) (N := N) (by omega) D₂
      (fun x hx ↦ by
        have hxm := mem_Icc.mp (hS.1.1 (mem_filter.mp hx).1)
        exact ⟨high_dyadic_upper_near_top hN hxm.1 hxm.2 (mem_filter.mp hx).2.1 (mem_filter.mp hx).2.2,
          by exact_mod_cast hxm.2⟩)
      (fun x hx ↦ by
        have h2 := (mem_filter.mp hx).2
        by_contra hle; push Not at hle; exact h2.2 ⟨h2.1, hle⟩)
    have hnn : 0 ≤ 4 * (H_val t : ℝ) ^ 2 + 1 := by positivity
    nlinarith
  have hD₃ : (D₃.card : ℝ) ≤ 3 * (20 * (T_val t : ℝ) + 2) * Real.log (N : ℝ) := by
    have h := card_all_endpoint_trimmed_le ht (by omega) D₃
      (fun x hx ↦ by
        have hxS := (mem_filter.mp hx).1
        have hxm := mem_Icc.mp (hS.1.1 hxS)
        exact ⟨hxm.1, hxm.2, hS.2 x hxS⟩)
      (fun x hx ↦ by
        have hxS := (mem_filter.mp hx).1
        have hxm := mem_Icc.mp (hS.1.1 hxS)
        exact (resSlot_props ht hN hxm.1 hxm.2 (hS.2 x hxS) (mem_filter.mp hx).2.1).1)
      (fun x hx ↦ (mem_filter.mp hx).2.2.2)
    have hnn : 0 ≤ 20 * (T_val t : ℝ) + 2 := by positivity
    nlinarith
  have hD₄ : (D₄.card : ℝ) ≤ 3 * (U₀_val t : ℝ) * Real.log (N : ℝ) := by
    have h := card_small_oddPart_le (N := N) (U₀ := U₀_val t) (by omega) D₄
      (fun x hx ↦ by
        have hxm := mem_Icc.mp (hS.1.1 (mem_filter.mp hx).1)
        exact ⟨hxm.1, hxm.2, (mem_filter.mp hx).2.2⟩)
    have hR : (D₄.card : ℝ) ≤ (U₀_val t : ℝ) * ((Nat.log 2 N + 1 : ℕ) : ℝ) := by exact_mod_cast h
    nlinarith [Nat.cast_nonneg (α := ℝ) (U₀_val t)]
  unfold C_disc
  linarith

/-! ## 3. Paired Large-Prime Senders (`shortfall = 0` identically, §8) -/

theorem pairedLP_shortfall_zero {t N y : ℕ} {S : Finset ℕ}
    (ht : 2 ≤ t) (hN : N₀_val t ≤ N) (hS : IsEvenIndep t N S)
    (hy : y ∈ S) (hpair : isPairedLP t N y) :
    max 0 (1 - ∑ z ∈ oddIcc N, totalWeight t N S y z) = 0 := by
  classical
  have hy_mem := mem_Icc.mp (hS.1.1 hy)
  have hy_ev := hS.2 y hy
  rcases hpair.2 with ⟨p, hp, hpy, hge⟩
  have hpeq : largePrimeOf t N y = p := largePrimeOf_eq_of hN hy_mem.1 hy_mem.2 hp hpy
  have hp_odd := largePrime_odd hN hp
  have h2py : 2 * p ∣ y :=
    (Nat.coprime_two_left.mpr hp_odd).mul_dvd_of_dvd_of_dvd (even_iff_two_dvd.mp hy_ev) hpy
  have h2p_le : 2 * p ≤ y := Nat.le_of_dvd hy_mem.1 h2py
  have hzm_odd : Odd (y - p) := by
    rcases hy_ev with ⟨m, hm⟩; rcases hp_odd with ⟨k, hk⟩; exact ⟨m - k - 1, by omega⟩
  have hzp_odd : Odd (y + p) := by
    rcases hy_ev with ⟨m, hm⟩; rcases hp_odd with ⟨k, hk⟩; exact ⟨m + k, by omega⟩
  have hzm_mem : y - p ∈ oddIcc N := mem_oddIcc_of (by have := hp.1.pos; omega) (by omega) hzm_odd
  have hzp_mem : y + p ∈ oddIcc N := mem_oddIcc_of (by omega) (by omega) hzp_odd
  have hne : y - p ≠ y + p := by have := hp.1.pos; omega
  have hsub : ({y - p, y + p} : Finset ℕ) ⊆ oddIcc N := by
    intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
  have hsum_ge : totalWeight t N S y (y - p) + totalWeight t N S y (y + p) ≤
      ∑ z ∈ oddIcc N, totalWeight t N S y z := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun z hz _ ↦ totalWeight_nonneg ht hN hS hy hz)
    rwa [Finset.sum_pair hne] at h1
  have hlp_m : wLP t N S y (y - p) = 1 / 2 := by
    unfold wLP
    rw [if_pos ⟨⟨p, hp, hpy⟩, by rw [hpeq]; exact Nat.dvd_sub hpy dvd_rfl⟩,
        if_pos ⟨hpair, Or.inr (by rw [hpeq]; omega)⟩]
  have hlp_p : wLP t N S y (y + p) = 1 / 2 := by
    unfold wLP
    rw [if_pos ⟨⟨p, hp, hpy⟩, by rw [hpeq]; exact dvd_add hpy dvd_rfl⟩,
        if_pos ⟨hpair, Or.inl (by rw [hpeq])⟩]
  have htot_ge : ∀ z ∈ oddIcc N, wLP t N S y z ≤ totalWeight t N S y z := fun z hz ↦ by
    unfold totalWeight
    have hB : 0 ≤ wBudget t N S y z := Finset.sum_nonneg fun d _ ↦ by
      unfold budgetWeight; split_ifs <;> first | exact le_rfl | exact stepRate_nonneg ht hN hS hz
    have hM : 0 ≤ wMark t N S y z := by
      unfold wMark; split_ifs <;> first | exact le_max_left (0 : ℝ) _ | exact le_rfl
    have hR : 0 ≤ wRes t N S y z := by
      unfold wRes; rw [if_neg]; intro hres
      rcases hres.2.1.1.1 with hupLP | hst | he1
      · rcases hupLP.2 with ⟨q, hq, hqy, hlt⟩
        have := largePrime_unique hN hy_mem.1 hy_mem.2 hp hq hpy hqy; subst this; omega
      · exact hst.2.1 ⟨p, hp, hpy⟩
      · exact he1.2.1 ⟨p, hp, hpy⟩
    linarith
  have hge1 : 1 ≤ ∑ z ∈ oddIcc N, totalWeight t N S y z := by
    have h1 := htot_ge (y - p) hzm_mem
    have h2 := htot_ge (y + p) hzp_mem
    linarith
  exact max_eq_left (by linarith)

/-! ## 4. Strip Senders Shortfall (`≤ C_strip_tot t * Real.log N`, §6) -/

/-- No direct sign `y ± d` (`d ∣ oddPart y`, `d ≥ t`, `IsPrimePow d`) of a strip sender (`N - y < P`)
can EVER be prohibited by a retained reservation! -/
lemma strip_direct_not_prohibited {t N y z d : ℕ} {S : Finset ℕ}
    (ht : 2 ≤ t) (hN : N₀_val t ≤ N) (hS : IsEvenIndep t N S)
    (hy : y ∈ S) (hstrip : ((N - y : ℕ) : ℝ) < P_val t N)
    (hdt : t ≤ d) (hpp : IsPrimePow d) (hyz : z = y + d ∨ y = z + d) :
    ¬ isProhibitedStep t N S z d := by
  rintro ⟨x_r, hres, hdvd⟩
  rcases hpp with ⟨p, i, hp_irred, hi_pos, rfl⟩
  have hx_mem := mem_Icc.mp (hS.1.1 hres.1)
  have hC_ge2 := twoPart_ge_two_of_even hx_mem.1 (hS.2 x_r hres.1)
  have hwell := hres.2.1.2.2; rw [hres.2.2] at hwell
  have hls := loss_structure_at_IA ht hC_ge2 hp_irred.nat_prime hi_pos hdt hdvd
    (by rw [← hres.2.2]; exact dvd_mul_right _ _) hyz hwell.1 hwell.2
  have hy_mem := mem_Icc.mp (hS.1.1 hy)
  -- `y ∈ I_A` with `A = twoPart x_r ≤ √N / (2 H)` ⇒ `N - y ≥ N / A ≥ 2 H √N = 2 P`!
  set A := twoPart x_r
  have hA_le : (A : ℝ) ≤ Real.sqrt (N : ℝ) / (2 * (H_val t : ℝ)) := hres.2.1.1.2
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
  have hH_pos : (0 : ℝ) < (H_val t : ℝ) := by
    have := H_val_ge_ten t; exact_mod_cast (by omega : 0 < H_val t)
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have := (N₀_ge_million t).trans hN; exact_mod_cast (by omega : 0 < N)
  have hgap : (N : ℝ) / (A : ℝ) ≤ (N : ℝ) - (y : ℝ) := by
    have hhi := hls.1.2
    have hrew : (N : ℝ) - ((A : ℝ) - 1) / (A : ℝ) * (N : ℝ) = (N : ℝ) / (A : ℝ) := by field_simp; ring
    linarith
  have h2P_le : 2 * P_val t N ≤ (N : ℝ) / (A : ℝ) := by
    rw [le_div_iff₀ hA_pos]
    unfold P_val
    have hmul := mul_le_mul_of_nonneg_left hA_le (by positivity : (0 : ℝ) ≤ 2 * (H_val t : ℝ) * Real.sqrt (N : ℝ))
    have hrew : 2 * (H_val t : ℝ) * Real.sqrt (N : ℝ) * (Real.sqrt (N : ℝ) / (2 * (H_val t : ℝ))) = (N : ℝ) := by
      have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hNpos.le
      field_simp; linarith
    linarith
  have hNy_lt : (N : ℝ) - (y : ℝ) < P_val t N := by rw [← Nat.cast_sub hy_mem.2]; exact hstrip
  linarith [P_val_pos hN]

/-- For `d > P_val t N`, NO step `d` can EVER be prohibited by a retained reservation! -/
lemma step_gt_P_not_prohibited {t N z d : ℕ} {S : Finset ℕ}
    (ht : 2 ≤ t) (hN : N₀_val t ≤ N) (hS : IsEvenIndep t N S)
    (hd_gt : P_val t N < (d : ℝ)) :
    ¬ isProhibitedStep t N S z d := by
  rintro ⟨x_r, hres, hdvd⟩
  have hx_mem := mem_Icc.mp (hS.1.1 hres.1)
  have hC_ge2 := twoPart_ge_two_of_even hx_mem.1 (hS.2 x_r hres.1)
  have hA_le : (twoPart x_r : ℝ) ≤ Real.sqrt (N : ℝ) / (2 * (H_val t : ℝ)) := hres.2.1.1.2
  have hT_pos := T_val_pos ht
  have hd_le : d ≤ T_val t * (twoPart x_r - 1) := Nat.le_of_dvd (Nat.mul_pos hT_pos (by omega)) hdvd
  have hd_le_R : (d : ℝ) ≤ (T_val t : ℝ) * (twoPart x_r : ℝ) := by
    have : d ≤ T_val t * twoPart x_r := hd_le.trans (Nat.mul_le_mul_left _ (by omega))
    exact_mod_cast this
  have hH_gt_T : (T_val t : ℝ) < (H_val t : ℝ) := by
    unfold H_val
    have h1 := Nat.le_ceil (max (Real.sqrt (K_val t : ℝ) + 10)
      (max ((T_val t : ℝ) * Real.exp (a_val t + b₀_val t + 20)) (1 / η_val t + 10)))
    have h2 : (T_val t : ℝ) * Real.exp (a_val t + b₀_val t + 20) ≤
        max (Real.sqrt (K_val t : ℝ) + 10)
          (max ((T_val t : ℝ) * Real.exp (a_val t + b₀_val t + 20)) (1 / η_val t + 10)) :=
      (le_max_left _ _).trans (le_max_right _ _)
    have hexp1 : (1 : ℝ) ≤ Real.exp (a_val t + b₀_val t + 20) :=
      Real.one_le_exp (by linarith [a_val_pos ht, b₀_val_nonneg ht])
    have hT_nn : (0 : ℝ) ≤ (T_val t : ℝ) := Nat.cast_nonneg _
    have hle1 : (T_val t : ℝ) ≤ (T_val t : ℝ) * Real.exp (a_val t + b₀_val t + 20) :=
      le_mul_of_one_le_right hT_nn hexp1
    push_cast; linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by have := (N₀_ge_million t).trans hN; exact_mod_cast (by omega : 0 < N)
  have hHpos : (0 : ℝ) < (H_val t : ℝ) := by have := H_val_ge_ten t; exact_mod_cast (by omega : 0 < H_val t)
  have hTA_lt : (T_val t : ℝ) * (twoPart x_r : ℝ) < P_val t N := by
    have h1 : (T_val t : ℝ) * (twoPart x_r : ℝ) ≤ (T_val t : ℝ) * (Real.sqrt (N : ℝ) / (2 * (H_val t : ℝ))) :=
      mul_le_mul_of_nonneg_left hA_le (Nat.cast_nonneg _)
    have h2 : (T_val t : ℝ) * (Real.sqrt (N : ℝ) / (2 * (H_val t : ℝ))) < Real.sqrt (N : ℝ) := by
      have hsq : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
      rw [show (T_val t : ℝ) * (Real.sqrt (N : ℝ) / (2 * (H_val t : ℝ))) =
          ((T_val t : ℝ) / (2 * (H_val t : ℝ))) * Real.sqrt (N : ℝ) by ring]
      have hfrac : (T_val t : ℝ) / (2 * (H_val t : ℝ)) < 1 := by
        rw [div_lt_one (by positivity)]; linarith
      nlinarith
    unfold P_val
    have hH10 : (10 : ℝ) ≤ (H_val t : ℝ) := by exact_mod_cast H_val_ge_ten t
    have hsq : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
    nlinarith
  linarith

/-- Any strip contact `(y, z, d)` (`N - y < P`, `d ∣ y`, `¬ isProhibitedStep z d`) where
`stepRate t N S z d < Λ d / Real.log N` satisfies EITHER `Strip.Small t N y z d` (if `d ≤ P`)
OR `Strip.Last N y z d` (if `d > P`)! -/
lemma strip_reduction_class {t N y z d : ℕ} {S : Finset ℕ}
    (ht : 2 ≤ t) (hN : N₀_val t ≤ N) (hS : IsEvenIndep t N S)
    (hy_le : y ≤ N) (hstrip : ((N - y : ℕ) : ℝ) < P_val t N)
    (hdy : d ∣ y) (hz : z ∈ oddIcc N) (hcont : Strip.Contact y z d)
    (hfree : ¬ isProhibitedStep t N S z d)
    (hlt : stepRate t N S z d < Λ d / Real.log (N : ℝ)) :
    ((d : ℝ) ≤ P_val t N → Strip.Small t N y z d) ∧
    (P_val t N < (d : ℝ) → Strip.Last N y z d) := by
  classical
  have hN1m : 1000000 ≤ N := (N₀_ge_million t).trans hN
  have hZpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hJ : 0 < JVal N z := JVal_pos_of_mem_oddIcc hN hz
  have hJ_le_Z : JVal N z ≤ Real.log (N : ℝ) := by
    unfold JVal
    exact Real.log_le_log (lt_min (by exact_mod_cast (by omega : 0 < N))
      (by have := (mem_Icc.mp (mem_filter.mp hz).1).1; exact_mod_cast (by omega : 0 < 4 * z)))
      (min_le_left _ _)
  have hZ_le_J : Λ d / Real.log (N : ℝ) ≤ Λ d / JVal N z :=
    div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg hJ hJ_le_Z
  -- Since `stepRate < Λ d / log N ≤ Λ d / JVal`, `z` MUST have a retained marker and `d` must hit a reduction branch!
  have hmark : hasRetainedMarker t N S z := by
    by_contra hnm; unfold stepRate at hlt; rw [if_neg hfree, if_neg hnm] at hlt; linarith
  set x := markerWinner t N S z with hx_def
  set M := z / oddPart x with hM_def
  set q := qOrd t N S x with hq_def
  have hspec : isProspMarker t N S x z := (markerWinner_spec hmark.2).1
  have hap := active_marker_props ht hN hS hspec.1 hspec.2.1 hspec.2.2.1 hspec.2.2.2.1
  have hdp := marker_denoms_pos ht hN hS hmark
  change (M = twoPart x - 1 ∨ M = twoPart x + 1) ∧ M * oddPart x = z ∧ 3 ≤ M ∧
      0 < 2 * Real.log (M : ℝ) + Real.log (q : ℝ) + a_val t ∧
      0 < 2 * Real.log (M : ℝ) + Real.log (q : ℝ) - b_val t at hdp
  have hx_mem := mem_Icc.mp (hS.1.1 hspec.1)
  have hM_ge3 : 3 ≤ M := hdp.2.2.1
  have hC_ge4 : 4 ≤ twoPart x := hap.2.2.2.2.1
  have hlabelM : Ordinary.labelM N M := by
    refine ⟨by omega, x.factorization 2, ?_, ?_, ?_⟩
    · by_contra h0; have h0' : x.factorization 2 = 0 := by omega
      unfold twoPart at hC_ge4; rw [h0', pow_zero] at hC_ge4; omega
    · exact (Nat.le_of_dvd hx_mem.1 (twoPart_dvd x)).trans hx_mem.2
    · rcases hdp.1 with h1 | h2
      · left; unfold twoPart at h1 hC_ge4; omega
      · right; exact h2
  have hM_le_N : M ≤ N := by
    have hzN := (mem_Icc.mp (mem_filter.mp hz).1).2
    have hu_pos := oddPart_pos_of_pos hx_mem.1
    calc M ≤ M * oddPart x := Nat.le_mul_of_pos_right M hu_pos
      _ = z := hdp.2.1
      _ ≤ N := hzN
  have hbranch : d ∣ M ∨ (1 < q ∧ d = q ^ (M.factorization q + 1)) := by
    unfold stepRate at hlt
    rw [if_neg hfree, if_pos hmark] at hlt
    by_cases hdM : d ∣ M
    · exact Or.inl hdM
    · rw [if_neg hdM] at hlt
      by_cases hds : 1 < q ∧ d = q ^ (M.factorization q + 1)
      · exact Or.inr hds
      · rw [if_neg hds] at hlt; linarith
  -- Prove BOTH branches cleanly: `d ≤ P → Small` and `P < d → Last`!
  constructor
  · -- Case `d ≤ P`: `z ≥ y - 3 d > N - 4 P`, which forces `q = 1`!
    intro hdP
    have hq1 : q = 1 := by
      by_contra hq_ne1
      -- Since `q > 1`, Eq. (4)-(5) put `z ∈ I_B` with `B^3 < N`, so `N - z ≥ N / B > N^(2/3) > 4 P`,
      -- contradicting `N - z ≤ (N - y) + 3 d < 4 P`!
      have hany : hasAnyLossGeT t N S x := by
        by_contra hno; apply hq_ne1; unfold q qOrd; rw [if_pos (Or.inl hno)]
      have hnot_res : ¬ isResetOrd t N S x := by
        intro hr; apply hq_ne1; unfold q qOrd; rw [if_pos (Or.inr hr)]
      have hsp_pos : 0 < sPrelim t N S x := by
        have hs := hspec.2.2.2.1; unfold sOrd kOrd at hs; unfold sPrelim; rwa [if_neg hnot_res] at hs
      have hnot_eq4 : ¬ (N ≤ lossA t N S x ^ 3 ∨
          ¬ (((lossA t N S x : ℝ) - 1) / ((lossA t N S x : ℝ) + 1) * (N : ℝ) +
              (3 * P_val t N + 3 * (N : ℝ) / (twoPart x : ℝ)) < (x : ℝ) ∧
            (x : ℝ) + (3 * P_val t N + 3 * (N : ℝ) / (twoPart x : ℝ)) <
              ((lossA t N S x : ℝ) - 1) / (lossA t N S x : ℝ) * (N : ℝ)) ∨
          η_val t * (N : ℝ) / ((lossA t N S x : ℝ) * Real.sqrt (lossQ t N S x : ℝ)) ≤ (twoPart x : ℝ)) :=
        fun hdisj ↦ hnot_res ⟨hspec.2.1, hspec.2.2.1, hsp_pos, hany, hdisj⟩
      push Not at hnot_eq4
      obtain ⟨hB3_lt, ⟨hdist_lo, hdist_hi⟩, hC_lt⟩ := hnot_eq4
      have hspecL := lossTriple_spec hany
      set B := lossA t N S x
      have hB_ge2 : 2 ≤ B := by
        rcases hspecL.2.2.2.2.1 with ⟨b, hb, hBeq⟩
        rw [hBeq]; exact (show 2 = 2 ^ 1 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) hb
      have hCu := twoPart_mul_oddPart x
      have heq5 := eq5_marker_properties (t := t) (N := N) (A := B) (C := twoPart x)
        (u := oddPart x) (M := M) (q := lossQ t N S x) hB_ge2 (by omega)
        hspecL.1.one_le (by rw [hCu]; exact hx_mem.2) hdp.1 (by rwa [hCu]) (by rwa [hCu]) hC_lt
      have hz_inB := heq5.1 0 (by simp; exact (P_val_pos hN).le)
      rw [hdp.2.1, add_zero] at hz_inB
      have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
      have hgapB : (N : ℝ) / (B : ℝ) ≤ (N : ℝ) - (z : ℝ) := by
        have hhi := hz_inB.2
        have hrew : (N : ℝ) - ((B : ℝ) - 1) / (B : ℝ) * (N : ℝ) = (N : ℝ) / (B : ℝ) := by field_simp; ring
        linarith
      -- Meanwhile `N - z < 4 * P_val t N`!
      have hNz_lt : (N : ℝ) - (z : ℝ) < 4 * P_val t N := by
        have hNy_lt : (N : ℝ) - (y : ℝ) < P_val t N := by rw [← Nat.cast_sub hy_le]; exact hstrip
        rcases hcont with h1 | h2 | h3
        · have : (z : ℝ) = (y : ℝ) + (d : ℝ) := by exact_mod_cast h1.symm
          linarith [P_val_pos hN, Nat.cast_nonneg (α := ℝ) d]
        · have : (y : ℝ) = (z : ℝ) + (d : ℝ) := by exact_mod_cast h2
          linarith
        · have : (y : ℝ) = (z : ℝ) + 3 * (d : ℝ) := by exact_mod_cast h3
          linarith
      -- So `N / B < 4 * P = 4 * H * √N`, hence `N < 4 * H * √N * B`, square: `N^2 < 16 H^2 N B^2`,
      -- cube: `N^3 < (4 H)^6 * B^6 < N * N^2 = N^3`, contradiction!
      have hN_lt_mul : (N : ℝ) < (4 * P_val t N) * (B : ℝ) := by
        have h1 : (N : ℝ) / (B : ℝ) < 4 * P_val t N := lt_of_le_of_lt hgapB hNz_lt
        exact (div_lt_iff₀ hBpos).mp h1
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hsq : (N : ℝ) ^ 2 < (4 * P_val t N) ^ 2 * (B : ℝ) ^ 2 := by
        have h := pow_lt_pow_left₀ hN_lt_mul hNpos.le (by norm_num : 2 ≠ 0)
        rwa [mul_pow] at h
      have hP2 : (4 * P_val t N) ^ 2 = (4 * (H_val t : ℝ)) ^ 2 * (N : ℝ) := by
        unfold P_val; rw [mul_pow, mul_pow, Real.sq_sqrt hNpos.le]; ring
      rw [hP2] at hsq
      have hN_lt_H2B2 : (N : ℝ) < (4 * (H_val t : ℝ)) ^ 2 * (B : ℝ) ^ 2 := by
        have hrew : (N : ℝ) ^ 2 = (N : ℝ) * (N : ℝ) := sq _
        have hrew2 : (4 * (H_val t : ℝ)) ^ 2 * (N : ℝ) * (B : ℝ) ^ 2 =
            ((4 * (H_val t : ℝ)) ^ 2 * (B : ℝ) ^ 2) * (N : ℝ) := by ring
        rw [hrew, hrew2] at hsq
        exact lt_of_mul_lt_mul_right hsq hNpos.le
      have hcube := pow_lt_pow_left₀ hN_lt_H2B2 hNpos.le (by norm_num : 3 ≠ 0)
      rw [mul_pow, ← pow_mul, ← pow_mul] at hcube
      norm_num at hcube
      have hB6 : (B : ℝ) ^ 6 < (N : ℝ) ^ 2 := by
        have hB3R : (B : ℝ) ^ 3 < (N : ℝ) := by exact_mod_cast hB3_lt
        have h := pow_lt_pow_left₀ hB3R (by positivity) (by norm_num : 2 ≠ 0)
        rwa [← pow_mul] at h
      have hH6 := four_H_pow6_lt_N ht hN
      have hprod : (4 * (H_val t : ℝ)) ^ 6 * (B : ℝ) ^ 6 < (N : ℝ) * (N : ℝ) ^ 2 :=
        mul_lt_mul'' hH6 hB6 (by positivity) (by positivity)
      have hN3 : (N : ℝ) * (N : ℝ) ^ 2 = (N : ℝ) ^ 3 := by ring
      linarith
    have hdM : d ∣ M := hbranch.resolve_right (fun h ↦ by omega)
    have hu_le : oddPart x ≤ K_val t * twoPart x := by
      have := hap.2.2.2.1; rw [← hq_def, hq1, mul_one] at this; exact this
    refine ⟨hy_le, hstrip, hdP, hcont, M, oddPart x, hlabelM, hM_le_N, hdM, hdp.2.1.symm,
      Strip.odd_le_P hN hx_mem.2 hu_le⟩
  · -- Case `P < d`: `N - y < P < d`, and if `1 < q ∧ d = q^(v_q(M)+1)` then `q ∣ M`!
    intro hdP
    have hr_lt_d : N - y < d := by exact_mod_cast lt_trans hstrip hdP
    refine ⟨hy_le, hr_lt_d, hdy, hcont, M, hlabelM, hM_le_N, ?_⟩
    rcases hbranch with hdM | ⟨hq_gt1, hd_eq⟩
    · exact Or.inl hdM
    · right
      refine ⟨q, ?_, hd_eq⟩
      -- Show `q ∣ M`: if `¬ q ∣ M`, then `M.factorization q = 0`, so `d = q ≤ lossA ≤ √N / (2 H) < P < d`!
      by_contra hnqM
      have hfac0 : M.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd hnqM
      rw [hfac0, zero_add, pow_one] at hd_eq
      have hq_le_P : (q : ℝ) ≤ P_val t N := by
        have hany : hasAnyLossGeT t N S x := by
          by_contra hno; have : q = 1 := by unfold q qOrd; rw [if_pos (Or.inl hno)]
          omega
        have hnot_res : ¬ isResetOrd t N S x := by
          intro hr; have : q = 1 := by unfold q qOrd; rw [if_pos (Or.inr hr)]
          omega
        have hq_eq : q = lossQ t N S x := by
          unfold q qOrd; rw [if_neg (by push Not; exact ⟨hany, hnot_res⟩)]
        have hspecL := lossTriple_spec hany
        have hsp_pos : 0 < sPrelim t N S x := by
          have hs := hspec.2.2.2.1; unfold sOrd kOrd at hs; unfold sPrelim; rwa [if_neg hnot_res] at hs
        have hA3_lt : lossA t N S x ^ 3 < N := by
          by_contra hge; exact hnot_res ⟨hspec.2.1, hspec.2.2.1, hsp_pos, hany, Or.inl (by omega)⟩
        have hA_ge2 : 2 ≤ lossA t N S x := by
          rcases hspecL.2.2.2.2.1 with ⟨b, hb, hBeq⟩
          rw [hBeq]; exact (show 2 = 2 ^ 1 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) hb
        have hq_le_A : q ≤ lossA t N S x := by
          rw [hq_eq]
          have hi1 := hspecL.2.2.1
          have hd := (dvd_pow_self _ (by omega : lossI t N S x ≠ 0)).trans hspecL.2.2.2.2.2.2.1
          have := Nat.le_of_dvd (by omega) hd; omega
        have hq2_lt_N : (q : ℝ) ^ 2 < (N : ℝ) := by
          have hq3 : q ^ 3 < N := lt_of_le_of_lt (Nat.pow_le_pow_left hq_le_A 3) hA3_lt
          have hq2 : q ^ 2 ≤ q ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
          exact_mod_cast lt_of_le_of_lt hq2 hq3
        have hP2 := P_sq_gt_N_add_one hN
        have hPpos := P_val_pos hN
        nlinarith
      rw [hd_eq] at hdP
      linarith

noncomputable def C_strip_tot (t : ℕ) : ℝ :=
  C_strip_prohibited t + C_strip_small t + 24

lemma C_strip_tot_nonneg (t : ℕ) : 0 ≤ C_strip_tot t := by
  unfold C_strip_tot C_strip_prohibited C_strip_small
  have hwp := Strip.width_pos t
  have hT_nn : 0 ≤ Real.log (T_val t : ℝ) := by
    by_cases hT0 : T_val t = 0
    · simp [hT0]
    · exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ T_val t))
  positivity

/-- **Master Strip Shortfall Theorem (`§6`)**:
Total shortfall across ALL retained and omitted strip senders `y ∈ S` is at most
`C_strip_tot t * Real.log N`! -/
theorem strip_shortfall_sum_le {t N : ℕ} {S : Finset ℕ}
    (ht : 2 ≤ t) (hN : N₀_val t ≤ N) (hS : IsEvenIndep t N S) :
    open scoped Classical in
    ∑ y ∈ S.filter (fun y ↦ isLowDyadicUpper t N y ∧ isUpperStrip t N y ∧
        (isOmittedUpper y ∨ hasRetainedRes t N y)),
      max 0 (1 - ∑ z ∈ oddIcc N, totalWeight t N S y z) ≤ C_strip_tot t * Real.log (N : ℝ) := by
  classical
  have hN1m : 1000000 ≤ N := (N₀_ge_million t).trans hN
  have hN2 : 2 ≤ N := by omega
  have hZpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  set S_st := S.filter (fun y ↦ isLowDyadicUpper t N y ∧ isUpperStrip t N y ∧
      (isOmittedUpper y ∨ hasRetainedRes t N y))
  -- For each `y ∈ S_st`, define its set of claimed `(z, d)` pairs (direct + omitted `3d`-subst)!
  let pairsOf (y : ℕ) : Finset (ℕ × ℕ) :=
    let D := (oddPart y).divisors.filter (fun d ↦ t ≤ d ∧ IsPrimePow d)
    if isOmittedUpper y then
      (D.image (fun d ↦ (y - d, d))) ∪
      ((D.filter (fun d ↦ y + d ≤ N)).image (fun d ↦ (y + d, d))) ∪
      ((D.filter (fun d ↦ N < y + d ∧ d ≠ 3 ^ ((oddPart y).factorization 3))).image (fun d ↦ (y - 3 * d, d)))
    else
      D.image (fun d ↦ (y - d, d))
  -- Every `(z, d) ∈ pairsOf y` has `z ∈ oddIcc N`, `d ∈ usualSteps t N z`, `Strip.Contact y z d`,
  -- `budgetWeight y z d = stepRate z d`, AND the shortfall `max 0 (1 - ∑ totalWeight y z)` is bounded by
  -- `∑ p ∈ pairsOf y, if stepRate p.1 p.2 < Λ p.2 / log N then Λ p.2 / log N else 0`!
  have hpt : ∀ y ∈ S_st,
      max 0 (1 - ∑ z ∈ oddIcc N, totalWeight t N S y z) ≤
      ∑ p ∈ pairsOf y, (if stepRate t N S p.1 p.2 < Λ p.2 / Real.log (N : ℝ) then
        Λ p.2 / Real.log (N : ℝ) else 0) := by
    intro y hy
    obtain ⟨hyS, hlow, hst, hor⟩ := mem_filter.mp hy
    have hy_mem := mem_Icc.mp (hS.1.1 hyS)
    have hy_ev := hS.2 y hyS
    have hu_pos := oddPart_pos_of_pos hy_mem.1
    have hu_odd := odd_oddPart (by omega : y ≠ 0)
    have hC_ge2 := twoPart_ge_two_of_even hy_mem.1 hy_ev
    set D := (oddPart y).divisors.filter (fun d ↦ t ≤ d ∧ IsPrimePow d)
    have hsum_D : ∑ d ∈ D, Λ d = fVal t (oddPart y) := by
      rw [← sum_vonMangoldt_ge_eq_fVal hu_pos]
      refine Finset.sum_subset (fun d hd ↦ by
        simp only [D, mem_filter] at hd ⊢; exact ⟨hd.1, hd.2.1⟩) (fun d hd hnd ↦ ?_)
      simp only [mem_filter] at hd; simp only [D, mem_filter] at hnd
      exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr (fun hpp ↦ hnd ⟨hd.1, hd.2, hpp⟩)
    -- Every `d ∈ D` satisfies `d < y`, `y - d ∈ oddIcc N`, `d ∈ usualSteps (y - d)`, `budgetWeight = stepRate`!
    have hd_lo : ∀ d ∈ D, d < y ∧ y - d ∈ oddIcc N ∧ d ∈ usualSteps t N (y - d) ∧
        budgetWeight t N S y (y - d) d = stepRate t N S (y - d) d := by
      intro d hd
      simp only [D, mem_filter, Nat.mem_divisors] at hd
      obtain ⟨⟨hdu, _⟩, hdt, hpp⟩ := hd
      have hd_odd := odd_of_dvd_odd hu_odd hdu
      have hd_y : d ∣ y := hdu.trans (oddPart_dvd_self y)
      have hd_le_u : d ≤ oddPart y := Nat.le_of_dvd hu_pos hdu
      have hd_lt_y : d < y := by
        have := twoPart_mul_oddPart y; nlinarith
      have hzm_odd : Odd (y - d) := by
        rcases hy_ev with ⟨m, hm⟩; rcases hd_odd with ⟨k, hk⟩; exact ⟨m - k - 1, by omega⟩
      have hzm_mem : y - d ∈ oddIcc N := mem_oddIcc_of (by omega) (by omega) hzm_odd
      have hnlp : ¬ isLargePrime t N d := fun hlp ↦ hst.2.1 ⟨d, hlp, hd_y⟩
      have hus : d ∈ usualSteps t N (y - d) := by
        simp only [usualSteps, mem_filter, Nat.mem_divisors]
        exact ⟨⟨Nat.dvd_sub hd_y dvd_rfl, by omega⟩, hdt, hpp, hnlp⟩
      have hbw : budgetWeight t N S y (y - d) d = stepRate t N S (y - d) d := by
        unfold budgetWeight; rw [if_pos (Or.inr (by omega))]
      exact ⟨hd_lt_y, hzm_mem, hus, hbw⟩
    -- Nonnegativity of RHS:
    have hrhs_nn : 0 ≤ ∑ p ∈ pairsOf y, (if stepRate t N S p.1 p.2 < Λ p.2 / Real.log (N : ℝ) then
        Λ p.2 / Real.log (N : ℝ) else 0) :=
      Finset.sum_nonneg fun p _ ↦ by
        split_ifs
        · exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg hZpos.le
        · exact le_rfl
    refine max_le hrhs_nn ?_
    suffices h1 : 1 ≤ (∑ z ∈ oddIcc N, totalWeight t N S y z) +
        ∑ p ∈ pairsOf y, (if stepRate t N S p.1 p.2 < Λ p.2 / Real.log (N : ℝ) then
          Λ p.2 / Real.log (N : ℝ) else 0) by linarith
    -- Helper: `∑ z ∈ oddIcc N, wBudget y z = ∑ p ∈ AllPairs, budgetWeight y p.1 p.2`!
    set AllPairs := (oddIcc N).biUnion (fun z ↦ (usualSteps t N z).image (fun d ↦ (z, d)))
    have hbiU_eq : ∑ z ∈ oddIcc N, wBudget t N S y z =
        ∑ p ∈ AllPairs, budgetWeight t N S y p.1 p.2 := by
      unfold wBudget AllPairs
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [Finset.sum_image (fun d₁ _ d₂ _ h ↦ (Prod.mk.inj h).2)]
      · intro z₁ _ z₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
        intro p h1 h2
        rcases mem_image.mp h1 with ⟨d₁, _, rfl⟩
        rcases mem_image.mp h2 with ⟨d₂, _, heq⟩
        exact hne (Prod.mk.inj heq).1.symm
    have hbw_nn : ∀ p ∈ AllPairs, 0 ≤ budgetWeight t N S y p.1 p.2 := fun p hp ↦ by
      simp only [AllPairs, mem_biUnion, mem_image] at hp
      rcases hp with ⟨z, hz, d, _, rfl⟩
      unfold budgetWeight; split_ifs <;> first | exact le_rfl | exact stepRate_nonneg ht hN hS hz
    have htot_split : (∑ z ∈ oddIcc N, wBudget t N S y z) + (∑ z ∈ oddIcc N, wRes t N S y z) ≤
        ∑ z ∈ oddIcc N, totalWeight t N S y z := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun z _ ↦ ?_
      unfold totalWeight
      have hM : 0 ≤ wMark t N S y z := by
        unfold wMark; split_ifs <;> first | exact le_max_left (0 : ℝ) _ | exact le_rfl
      have hL : 0 ≤ wLP t N S y z := by
        unfold wLP; rw [if_neg]; rintro ⟨hlp, _⟩; exact hst.2.1 hlp
      linarith
    -- Case split: `isOmittedUpper y` vs `¬ isOmittedUpper y` (`hasRetainedRes t N y`)!
    by_cases hom : isOmittedUpper y
    · -- Omitted strip sender (`4 ∣ A ∧ 3 ∣ u`): target `2 * fVal t u - log 3 ≥ log N`!
      set P1 := D.image (fun d ↦ (y - d, d))
      set P2 := (D.filter (fun d ↦ y + d ≤ N)).image (fun d ↦ (y + d, d))
      set P3 := (D.filter (fun d ↦ N < y + d ∧ d ≠ 3 ^ ((oddPart y).factorization 3))).image
        (fun d ↦ (y - 3 * d, d))
      have hpairs_eq : pairsOf y = P1 ∪ P2 ∪ P3 := by simp only [pairsOf, if_pos hom, P1, P2, P3, D]
      -- Verify `P1, P2, P3` are pairwise disjoint and `⊆ AllPairs`!
      have hd_up : ∀ d ∈ D.filter (fun d ↦ y + d ≤ N),
          y + d ∈ oddIcc N ∧ d ∈ usualSteps t N (y + d) ∧
          budgetWeight t N S y (y + d) d = stepRate t N S (y + d) d := by
        intro d hd
        obtain ⟨hdD, hleN⟩ := mem_filter.mp hd
        simp only [D, mem_filter, Nat.mem_divisors] at hdD
        obtain ⟨⟨hdu, _⟩, hdt, hpp⟩ := hdD
        have hd_odd := odd_of_dvd_odd hu_odd hdu
        have hd_y : d ∣ y := hdu.trans (oddPart_dvd_self y)
        have hzp_odd : Odd (y + d) := by
          rcases hy_ev with ⟨m, hm⟩; rcases hd_odd with ⟨k, hk⟩; exact ⟨m + k, by omega⟩
        have hzp_mem : y + d ∈ oddIcc N := mem_oddIcc_of (by omega) hleN hzp_odd
        have hnlp : ¬ isLargePrime t N d := fun hlp ↦ hst.2.1 ⟨d, hlp, hd_y⟩
        refine ⟨hzp_mem, ?_, by unfold budgetWeight; rw [if_pos (Or.inl rfl)]⟩
        simp only [usualSteps, mem_filter, Nat.mem_divisors]
        exact ⟨⟨dvd_add hd_y dvd_rfl, by omega⟩, hdt, hpp, hnlp⟩
      have hd_sub3 : ∀ d ∈ D.filter (fun d ↦ N < y + d ∧ d ≠ 3 ^ ((oddPart y).factorization 3)),
          4 * d ∣ y ∧ 3 * d ∣ y ∧ 3 * d < y ∧
          y - 3 * d ∈ oddIcc N ∧ d ∈ usualSteps t N (y - 3 * d) ∧
          budgetWeight t N S y (y - 3 * d) d = stepRate t N S (y - 3 * d) d := by
        intro d hd
        obtain ⟨hdD, _, hne3⟩ := mem_filter.mp hd
        simp only [D, mem_filter, Nat.mem_divisors] at hdD
        obtain ⟨⟨hdu, _⟩, hdt, hpp⟩ := hdD
        have hd_odd := odd_of_dvd_odd hu_odd hdu
        have hd_y : d ∣ y := hdu.trans (oddPart_dvd_self y)
        have hcop4d : Nat.Coprime 4 d := by
          simpa using (Nat.coprime_two_left.mpr hd_odd).pow_left 2
        have h4dy : 4 * d ∣ y := hcop4d.mul_dvd_of_dvd_of_dvd (hom.1.trans (twoPart_dvd y)) hd_y
        have h4d_le : 4 * d ≤ y := Nat.le_of_dvd hy_mem.1 h4dy
        -- Show `3 * d ∣ oddPart y`: `d = p^j`; if `p ≠ 3`, `Coprime 3 d` + `3 ∣ u`; if `p = 3`, `j < u.factorization 3`!
        have h3du : 3 * d ∣ oddPart y := by
          rcases hpp with ⟨p, j, hp_irred, hj_pos, rfl⟩
          have hp := hp_irred.nat_prime
          by_cases hp3 : p = 3
          · subst hp3
            have hle := (Nat.prime_three.pow_dvd_iff_le_factorization hu_pos.ne').mp hdu
            have hlt : j < (oddPart y).factorization 3 := by
              by_contra hge; exact hne3 (by congr 1; omega)
            have hpow : 3 ^ (j + 1) ∣ oddPart y :=
              (Nat.prime_three.pow_dvd_iff_le_factorization hu_pos.ne').mpr (by omega)
            rwa [pow_succ'] at hpow
          · have hcop3 : Nat.Coprime 3 (p ^ j) :=
              ((Nat.coprime_primes Nat.prime_three hp).mpr (Ne.symm hp3)).pow_right j
            exact hcop3.mul_dvd_of_dvd_of_dvd hom.2 hdu
        have h3dy : 3 * d ∣ y := h3du.trans (oddPart_dvd_self y)
        have h4d_le : 4 * d ≤ y := Nat.le_of_dvd hy_mem.1 h4dy
        have h3d_lt : 3 * d < y := by omega
        have hz3_odd : Odd (y - 3 * d) := by
          rcases hy_ev with ⟨m, hm⟩; rcases hd_odd with ⟨k, hk⟩; exact ⟨m - 3 * k - 2, by omega⟩
        have hz3_mem : y - 3 * d ∈ oddIcc N := mem_oddIcc_of (by omega) (by omega) hz3_odd
        have hnlp : ¬ isLargePrime t N d := fun hlp ↦ hst.2.1 ⟨d, hlp, hd_y⟩
        have hus : d ∈ usualSteps t N (y - 3 * d) := by
          simp only [usualSteps, mem_filter, Nat.mem_divisors]
          exact ⟨⟨Nat.dvd_sub hd_y (dvd_mul_left d 3), by omega⟩, hdt, hpp, hnlp⟩
        have hbw : budgetWeight t N S y (y - 3 * d) d = stepRate t N S (y - 3 * d) d := by
          unfold budgetWeight
          rw [if_neg (by omega), if_pos ⟨Or.inr (by omega), h4dy, h3dy⟩]
        exact ⟨h4dy, h3dy, h3d_lt, hz3_mem, hus, hbw⟩
      have hdisj12 : Disjoint P1 P2 := by
        rw [Finset.disjoint_left]; intro p h1 h2
        rcases mem_image.mp h1 with ⟨d₁, hd₁, rfl⟩
        rcases mem_image.mp h2 with ⟨d₂, _, heq⟩
        have h1' := Prod.mk.inj heq; have : t ≤ d₁ := (mem_filter.mp hd₁).2.1; omega
      have hdisj123 : Disjoint (P1 ∪ P2) P3 := by
        rw [Finset.disjoint_left]; intro p h1 h2
        rcases mem_image.mp h2 with ⟨d₃, hd₃, rfl⟩
        have hd3D := (mem_filter.mp hd₃).1
        have hdt3 : t ≤ d₃ := (mem_filter.mp hd3D).2.1
        rcases mem_union.mp h1 with h1' | h2'
        · rcases mem_image.mp h1' with ⟨d₁, _, heq⟩
          have := Prod.mk.inj heq; have := (hd_sub3 d₃ hd₃).2.2.1; omega
        · rcases mem_image.mp h2' with ⟨d₂, _, heq⟩
          have := Prod.mk.inj heq; omega
      have hsub_all : pairsOf y ⊆ AllPairs := by
        rw [hpairs_eq]; intro p hp
        simp only [AllPairs, mem_biUnion, mem_image]
        rcases mem_union.mp hp with h12 | h3
        · rcases mem_union.mp h12 with h1 | h2
          · rcases mem_image.mp h1 with ⟨d, hd, rfl⟩
            have h := hd_lo d hd; exact ⟨y - d, h.2.1, d, h.2.2.1, rfl⟩
          · rcases mem_image.mp h2 with ⟨d, hd, rfl⟩
            have h := hd_up d hd; exact ⟨y + d, h.1, d, h.2.1, rfl⟩
        · rcases mem_image.mp h3 with ⟨d, hd, rfl⟩
          have h := hd_sub3 d hd; exact ⟨y - 3 * d, h.2.2.2.1, d, h.2.2.2.2.1, rfl⟩
      have hB_ge : ∑ p ∈ pairsOf y, stepRate t N S p.1 p.2 ≤ ∑ z ∈ oddIcc N, wBudget t N S y z := by
        have hsub := Finset.sum_le_sum_of_subset_of_nonneg hsub_all (fun p hp _ ↦ hbw_nn p hp)
        rw [← hbiU_eq] at hsub
        refine le_trans ?_ hsub
        refine le_of_eq (Finset.sum_congr rfl fun p hp ↦ ?_)
        rw [hpairs_eq] at hp
        rcases mem_union.mp hp with h12 | h3
        · rcases mem_union.mp h12 with h1 | h2
          · rcases mem_image.mp h1 with ⟨d, hd, rfl⟩; exact (hd_lo d hd).2.2.2.symm
          · rcases mem_image.mp h2 with ⟨d, hd, rfl⟩; exact (hd_up d hd).2.2.symm
        · rcases mem_image.mp h3 with ⟨d, hd, rfl⟩; exact (hd_sub3 d hd).2.2.2.2.2.symm
      -- Adding the credit `if stepRate < Λ d / Z then Λ d / Z else 0` brings EVERY pair `p ∈ pairsOf y` up to `≥ Λ p.2 / Z`!
      have hsum_cred : ∑ p ∈ pairsOf y, Λ p.2 / Real.log (N : ℝ) ≤
          (∑ p ∈ pairsOf y, stepRate t N S p.1 p.2) +
          ∑ p ∈ pairsOf y, (if stepRate t N S p.1 p.2 < Λ p.2 / Real.log (N : ℝ) then
            Λ p.2 / Real.log (N : ℝ) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun p hp ↦ ?_
        have hzp : p.1 ∈ oddIcc N := by
          have := hsub_all hp; simp only [AllPairs, mem_biUnion, mem_image] at this
          rcases this with ⟨z, hz, d, _, heq⟩; rw [← (Prod.mk.inj heq).1]; exact hz
        have hsr_nn := stepRate_nonneg ht hN hS hzp (d := p.2)
        split_ifs with hlt
        · linarith
        · push Not at hlt; linarith
      -- Evaluate `∑ p ∈ pairsOf y, Λ p.2 / Z ≥ (2 * fVal t (oddPart y) - log 3) / Z`!
      have htarget_ge : (2 * fVal t (oddPart y) - Real.log 3) / Real.log (N : ℝ) ≤
          ∑ p ∈ pairsOf y, Λ p.2 / Real.log (N : ℝ) := by
        rw [hpairs_eq, Finset.sum_union hdisj123, Finset.sum_union hdisj12]
        rw [Finset.sum_image (fun d₁ _ d₂ _ h ↦ (Prod.mk.inj h).2),
            Finset.sum_image (fun d₁ _ d₂ _ h ↦ (Prod.mk.inj h).2),
            Finset.sum_image (fun d₁ _ d₂ _ h ↦ (Prod.mk.inj h).2)]
        simp_rw [div_eq_mul_inv]
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← add_mul, ← add_mul]
        refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hZpos.le)
        -- `∑ D + ∑ (D_in) + ∑ (D_out \ {3^v}) ≥ 2 * ∑ D - log 3`!
        have hpart_D := (Finset.sum_filter_add_sum_filter_not D (fun d ↦ y + d ≤ N) Λ).symm
        have hD_out : ∑ d ∈ D.filter (fun d ↦ ¬ y + d ≤ N), Λ d ≤
            (∑ d ∈ D.filter (fun d ↦ N < y + d ∧ d ≠ 3 ^ ((oddPart y).factorization 3)), Λ d) +
            Real.log 3 := by
          set D_out := D.filter (fun d ↦ ¬ y + d ≤ N)
          set d3 := 3 ^ ((oddPart y).factorization 3)
          have hsp := (Finset.sum_filter_add_sum_filter_not D_out (fun d ↦ d ≠ d3) Λ).symm
          have hrew1 : D_out.filter (fun d ↦ d ≠ d3) =
              D.filter (fun d ↦ N < y + d ∧ d ≠ d3) := by
            ext d; simp only [D_out, mem_filter]; constructor
            · rintro ⟨⟨hd, hlt⟩, hne⟩; exact ⟨hd, by omega, hne⟩
            · rintro ⟨hd, hlt, hne⟩; exact ⟨⟨hd, by omega⟩, hne⟩
          have hsub3 : D_out.filter (fun d ↦ ¬ d ≠ d3) ⊆ {d3} := fun d hd ↦ by
            simp only [mem_filter, not_not, mem_singleton] at hd ⊢; exact hd.2
          have hΛ3 : Λ d3 ≤ Real.log 3 := by
            by_cases hf0 : (oddPart y).factorization 3 = 0
            · simp [d3, hf0, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)]
            · exact le_of_eq (by
                rw [ArithmeticFunction.vonMangoldt_apply_pow hf0,
                    ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_three]; norm_num)
          have hle3 : ∑ d ∈ D_out.filter (fun d ↦ ¬ d ≠ d3), Λ d ≤ Real.log 3 := by
            calc ∑ d ∈ D_out.filter (fun d ↦ ¬ d ≠ d3), Λ d
                ≤ ∑ d ∈ ({d3} : Finset ℕ), Λ d :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub3 fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg
              _ = Λ d3 := Finset.sum_singleton _ _
              _ ≤ Real.log 3 := hΛ3
          rw [hrew1] at hsp; linarith
        linarith
      -- Finally check `2 * fVal t (oddPart y) - log 3 ≥ log N` (from `oddPart y > P = H √N`)!
      have h2f_ge_Z : Real.log (N : ℝ) ≤ 2 * fVal t (oddPart y) - Real.log 3 := by
        have hu_gt_P := (lowDyadicUpper_oddPart_gt hN hy_mem.1 hy_mem.2 hlow).2
        have hgcd_le : Real.log (Nat.gcd (oddPart y) (lcmBelow t) : ℝ) ≤ Real.log (T_val t : ℝ) :=
          Real.log_le_log (by exact_mod_cast Nat.gcd_pos_of_pos_left _ hu_pos)
            (by exact_mod_cast Nat.le_of_dvd (T_val_pos ht) (Nat.gcd_dvd_right _ _))
        have hH_ge : (T_val t : ℝ) * Real.exp 20 ≤ (H_val t : ℝ) := by
          unfold H_val
          have h1 := Nat.le_ceil (max (Real.sqrt (K_val t : ℝ) + 10)
            (max ((T_val t : ℝ) * Real.exp (a_val t + b₀_val t + 20)) (1 / η_val t + 10)))
          have h2 : (T_val t : ℝ) * Real.exp (a_val t + b₀_val t + 20) ≤
              max (Real.sqrt (K_val t : ℝ) + 10)
                (max ((T_val t : ℝ) * Real.exp (a_val t + b₀_val t + 20)) (1 / η_val t + 10)) :=
            (le_max_left _ _).trans (le_max_right _ _)
          have h3 : Real.exp 20 ≤ Real.exp (a_val t + b₀_val t + 20) :=
            Real.exp_le_exp.mpr (by linarith [a_val_pos ht, b₀_val_nonneg ht])
          have h4 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) (T_val t))
          push_cast; linarith
        have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
        have hTpos : (0 : ℝ) < (T_val t : ℝ) := by exact_mod_cast T_val_pos ht
        have hP_ge : (T_val t : ℝ) * Real.exp 20 * Real.sqrt (N : ℝ) ≤ P_val t N := by
          unfold P_val; exact mul_le_mul_of_nonneg_right hH_ge (Real.sqrt_nonneg _)
        have hu_sq : 3 * (T_val t : ℝ) ^ 2 * (N : ℝ) ≤ (oddPart y : ℝ) ^ 2 := by
          have h1 : (T_val t : ℝ) * Real.exp 20 * Real.sqrt (N : ℝ) ≤ (oddPart y : ℝ) :=
            hP_ge.trans hu_gt_P.le
          have h2 := pow_le_pow_left₀ (by positivity) h1 2
          rw [mul_pow, mul_pow, Real.sq_sqrt hNpos.le] at h2
          have he40 : (3 : ℝ) ≤ (Real.exp 20) ^ 2 := by
            have := Real.add_one_le_exp (20 : ℝ); nlinarith
          have h3 := mul_le_mul_of_nonneg_right he40 (by positivity : (0 : ℝ) ≤ (T_val t : ℝ) ^ 2 * (N : ℝ))
          linarith
        have hlog := Real.log_le_log (by positivity) hu_sq
        rw [Real.log_mul (by positivity) hNpos.ne', Real.log_mul (by norm_num) (by positivity),
            Real.log_pow, Real.log_pow] at hlog
        push_cast at hlog
        unfold fVal; linarith
      have hres_nn : 0 ≤ ∑ z ∈ oddIcc N, wRes t N S y z := Finset.sum_nonneg fun z _ ↦ by
        unfold wRes; rw [if_neg]; intro hres; exact hres.2.1.2.1 hom
      have h1_le_div : 1 ≤ (2 * fVal t (oddPart y) - Real.log 3) / Real.log (N : ℝ) :=
        (one_le_div hZpos).mpr h2f_ge_Z
      linarith
    · -- Retained strip sender (`hasRetainedRes t N y`): `wRes = 1 - f(u)/Z`, plus lower steps `P1`!
      have hret : hasRetainedRes t N y := hor.resolve_left hom
      set P1 := D.image (fun d ↦ (y - d, d))
      have hpairs_eq : pairsOf y = P1 := by simp only [pairsOf, if_neg hom, P1, D]
      have hsub_all : P1 ⊆ AllPairs := by
        intro p hp; rcases mem_image.mp hp with ⟨d, hd, rfl⟩
        have h := hd_lo d hd
        simp only [AllPairs, mem_biUnion, mem_image]; exact ⟨y - d, h.2.1, d, h.2.2.1, rfl⟩
      have hB_ge : ∑ p ∈ P1, stepRate t N S p.1 p.2 ≤ ∑ z ∈ oddIcc N, wBudget t N S y z := by
        have hsub := Finset.sum_le_sum_of_subset_of_nonneg hsub_all (fun p hp _ ↦ hbw_nn p hp)
        rw [← hbiU_eq] at hsub
        refine le_trans ?_ hsub
        refine le_of_eq (Finset.sum_congr rfl fun p hp ↦ ?_)
        rcases mem_image.mp hp with ⟨d, hd, rfl⟩; exact (hd_lo d hd).2.2.2.symm
      have hsum_cred : fVal t (oddPart y) / Real.log (N : ℝ) ≤
          (∑ p ∈ P1, stepRate t N S p.1 p.2) +
          ∑ p ∈ P1, (if stepRate t N S p.1 p.2 < Λ p.2 / Real.log (N : ℝ) then
            Λ p.2 / Real.log (N : ℝ) else 0) := by
        have hlhs : fVal t (oddPart y) / Real.log (N : ℝ) = ∑ p ∈ P1, Λ p.2 / Real.log (N : ℝ) := by
          rw [Finset.sum_image (fun d₁ _ d₂ _ h ↦ (Prod.mk.inj h).2)]
          simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul, hsum_D]
        rw [hlhs, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun p hp ↦ ?_
        rcases mem_image.mp hp with ⟨d, hd, rfl⟩
        have hsr_nn := stepRate_nonneg ht hN hS (hd_lo d hd).2.1 (d := d)
        split_ifs with hlt
        · linarith
        · push Not at hlt; linarith
      -- Reservation load `wRes y (resSlot y) = 1 - fVal t (oddPart y) / log N`!
      have hrp := resSlot_props ht hN hy_mem.1 hy_mem.2 hy_ev hret.1
      have hres_mem : resSlot y ∈ oddIcc N := hrp.2.1
      have hres_nn_z : ∀ z ∈ oddIcc N, 0 ≤ wRes t N S y z := fun z _ ↦ by
        unfold wRes
        by_cases hr : isReservedBy t N S z y
        · rw [if_pos hr, if_pos hst, sub_nonneg, div_le_one hZpos]
          exact (fVal_le_log hu_pos).trans (Real.log_le_log (by exact_mod_cast hu_pos)
            (by exact_mod_cast (Nat.le_of_dvd hy_mem.1 (oddPart_dvd_self y)).trans hy_mem.2))
        · rw [if_neg hr]
      have hres_ge : 1 - fVal t (oddPart y) / Real.log (N : ℝ) ≤ ∑ z ∈ oddIcc N, wRes t N S y z := by
        have h1 := Finset.single_le_sum hres_nn_z hres_mem
        have h2 : wRes t N S y (resSlot y) = 1 - fVal t (oddPart y) / Real.log (N : ℝ) := by
          unfold wRes; rw [if_pos ⟨hyS, hret, rfl⟩, if_pos hst]
        linarith
      rw [hpairs_eq]; linarith
  -- Sum the pointwise credits over `y ∈ S_st` and classify into `Prohibited`, `Small`, `Last`!
  set AllT := S_st.biUnion fun y ↦
    ((pairsOf y).filter (fun p ↦ stepRate t N S p.1 p.2 < Λ p.2 / Real.log (N : ℝ))).image
      (fun p ↦ (y, p.1, p.2))
  have hsum_eq : ∑ y ∈ S_st, ∑ p ∈ pairsOf y,
      (if stepRate t N S p.1 p.2 < Λ p.2 / Real.log (N : ℝ) then Λ p.2 / Real.log (N : ℝ) else 0) =
      ∑ q ∈ AllT, Λ q.2.2 / Real.log (N : ℝ) := by
    unfold AllT
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.sum_image (fun p₁ _ p₂ _ h ↦ Prod.ext (Prod.mk.inj (Prod.mk.inj h).2).1
        (Prod.mk.inj (Prod.mk.inj h).2).2), Finset.sum_filter]
    · intro y₁ _ y₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
      intro q h1 h2
      rcases mem_image.mp h1 with ⟨p₁, _, rfl⟩
      rcases mem_image.mp h2 with ⟨p₂, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  -- Partition `AllT` into `T_proh` (`isProhibitedStep`), `T_sm` (`¬ proh ∧ Small`), `T_last` (`¬ proh ∧ ¬ Small`)!
  set T_proh := AllT.filter (fun q ↦ isProhibitedStep t N S q.2.1 q.2.2)
  set T_free := AllT.filter (fun q ↦ ¬ isProhibitedStep t N S q.2.1 q.2.2)
  set T_sm := T_free.filter (fun q ↦ Strip.Small t N q.1 q.2.1 q.2.2)
  set T_last := T_free.filter (fun q ↦ ¬ Strip.Small t N q.1 q.2.1 q.2.2)
  have hT_split : ∑ q ∈ AllT, Λ q.2.2 / Real.log (N : ℝ) =
      (∑ q ∈ T_proh, Λ q.2.2 / Real.log (N : ℝ)) +
      (∑ q ∈ T_sm, Λ q.2.2 / Real.log (N : ℝ)) +
      (∑ q ∈ T_last, Λ q.2.2 / Real.log (N : ℝ)) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not AllT
      (fun q ↦ isProhibitedStep t N S q.2.1 q.2.2) (fun q ↦ Λ q.2.2 / Real.log (N : ℝ))).symm
    have h2 := (Finset.sum_filter_add_sum_filter_not T_free
      (fun q ↦ Strip.Small t N q.1 q.2.1 q.2.2) (fun q ↦ Λ q.2.2 / Real.log (N : ℝ))).symm
    linarith
  have huniq : ∀ U : Finset (ℕ × ℕ × ℕ), Ordinary.Unique U (fun q ↦ q.1) (fun q ↦ q.2.1) (fun q ↦ q.2.2) :=
    fun _ _ _ _ _ h1 h2 h3 ↦ Prod.ext h1 (Prod.ext h2 h3)
  -- Helper extracting properties of any `q = (y, z, d) ∈ AllT`!
  have hq_info : ∀ q ∈ AllT,
      q.1 ∈ S ∧ q.1 ≤ N ∧ ((N - q.1 : ℕ) : ℝ) < P_val t N ∧
      t ≤ q.2.2 ∧ IsPrimePow q.2.2 ∧ q.2.2 ∣ q.1 ∧
      q.2.1 ∈ oddIcc N ∧ Strip.Contact q.1 q.2.1 q.2.2 ∧
      stepRate t N S q.2.1 q.2.2 < Λ q.2.2 / Real.log (N : ℝ) ∧
      (isProhibitedStep t N S q.2.1 q.2.2 → q.1 = q.2.1 + 3 * q.2.2 ∧ (q.2.2 : ℝ) ≤ P_val t N) := by
    intro q hq
    simp only [AllT, mem_biUnion, mem_image, mem_filter] at hq
    rcases hq with ⟨y, hySt, ⟨z, d⟩, ⟨hpairs, hlt⟩, rfl⟩
    dsimp only at hlt ⊢
    obtain ⟨hyS, hlow, hst, _⟩ := mem_filter.mp hySt
    have hy_mem := mem_Icc.mp (hS.1.1 hyS)
    have hy1 : 1 ≤ y := hy_mem.1
    have hyN : y ≤ N := hy_mem.2
    have hy_ev := hS.2 y hyS
    have hu_pos := oddPart_pos_of_pos hy_mem.1
    have hu_odd := odd_oddPart (by omega : y ≠ 0)
    have hC_ge2 := twoPart_ge_two_of_even hy_mem.1 hy_ev
    -- Unpack `(z, d) ∈ pairsOf y`:
    have hcases : (d ∈ (oddPart y).divisors.filter (fun d ↦ t ≤ d ∧ IsPrimePow d)) ∧
        ((z = y - d ∧ d < y) ∨ (z = y + d ∧ y + d ≤ N) ∨
         (z = y - 3 * d ∧ isOmittedUpper y ∧ N < y + d ∧ d ≠ 3 ^ ((oddPart y).factorization 3))) := by
      dsimp only [pairsOf] at hpairs
      split_ifs at hpairs with hom
      · rcases mem_union.mp hpairs with h12 | h3
        · rcases mem_union.mp h12 with h1 | h2
          · rcases mem_image.mp h1 with ⟨d', hd', heq⟩
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
            have hd_le := Nat.le_of_dvd hu_pos (Nat.mem_divisors.mp (mem_filter.mp hd').1).1
            have := twoPart_mul_oddPart y
            exact ⟨hd', Or.inl ⟨rfl, by nlinarith⟩⟩
          · rcases mem_image.mp h2 with ⟨d', hd', heq⟩
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
            exact ⟨(mem_filter.mp hd').1, Or.inr (Or.inl ⟨rfl, (mem_filter.mp hd').2⟩)⟩
        · rcases mem_image.mp h3 with ⟨d', hd', heq⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          exact ⟨(mem_filter.mp hd').1, Or.inr (Or.inr ⟨rfl, hom, (mem_filter.mp hd').2⟩)⟩
      · rcases mem_image.mp hpairs with ⟨d', hd', heq⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        have hd_le := Nat.le_of_dvd hu_pos (Nat.mem_divisors.mp (mem_filter.mp hd').1).1
        have := twoPart_mul_oddPart y
        exact ⟨hd', Or.inl ⟨rfl, by nlinarith⟩⟩
    obtain ⟨hdD, hpos⟩ := hcases
    have hdu := (Nat.mem_divisors.mp (mem_filter.mp hdD).1).1
    have hdt := (mem_filter.mp hdD).2.1
    have hpp := (mem_filter.mp hdD).2.2
    have hd_y := hdu.trans (oddPart_dvd_self y)
    have hd_odd := odd_of_dvd_odd hu_odd hdu
    rcases hpos with ⟨rfl, hlt_y⟩ | ⟨rfl, hle_N⟩ | ⟨rfl, hom, _, _⟩
    · have hz_odd : Odd (y - d) := by
        rcases hy_ev with ⟨m, hm⟩; rcases hd_odd with ⟨k, hk⟩; exact ⟨m - k - 1, by omega⟩
      refine ⟨hyS, hy_mem.2, hst.2.2, hdt, hpp, hd_y, mem_oddIcc_of (by omega) (by omega) hz_odd,
        Or.inr (Or.inl (by omega)), hlt, fun hproh ↦
          False.elim (strip_direct_not_prohibited ht hN hS hyS hst.2.2 hdt hpp (Or.inr (by omega)) hproh)⟩
    · have hz_odd : Odd (y + d) := by
        rcases hy_ev with ⟨m, hm⟩; rcases hd_odd with ⟨k, hk⟩; exact ⟨m + k, by omega⟩
      refine ⟨hyS, hy_mem.2, hst.2.2, hdt, hpp, hd_y, mem_oddIcc_of (by omega) hle_N hz_odd,
        Or.inl rfl, hlt, fun hproh ↦
          False.elim (strip_direct_not_prohibited ht hN hS hyS hst.2.2 hdt hpp (Or.inl rfl) hproh)⟩
    · have hcop4d : Nat.Coprime 4 d := by simpa using (Nat.coprime_two_left.mpr hd_odd).pow_left 2
      have h4d_le : 4 * d ≤ y := Nat.le_of_dvd hy_mem.1 (hcop4d.mul_dvd_of_dvd_of_dvd (hom.1.trans (twoPart_dvd y)) hd_y)
      have hz_odd : Odd (y - 3 * d) := by
        rcases hy_ev with ⟨m, hm⟩; rcases hd_odd with ⟨k, hk⟩; exact ⟨m - 3 * k - 2, by omega⟩
      refine ⟨hyS, hy_mem.2, hst.2.2, hdt, hpp, hd_y, mem_oddIcc_of (by omega) (by omega) hz_odd,
        Or.inr (Or.inr (by omega)), hlt, fun hproh ↦ ⟨by omega, ?_⟩⟩
      by_contra hgt; push Not at hgt
      exact step_gt_P_not_prohibited ht hN hS hgt hproh
  have h1 : ∑ q ∈ T_proh, Λ q.2.2 / Real.log (N : ℝ) ≤ C_strip_prohibited t * Real.log (N : ℝ) := by
    refine strip_prohibited_subst_sum ht hN hS T_proh (fun q ↦ q.1) (fun q ↦ q.2.1) (fun q ↦ q.2.2)
      (huniq T_proh) fun q hq ↦ ?_
    obtain ⟨hqA, hproh⟩ := mem_filter.mp hq
    have hi := hq_info q hqA
    have hp := hi.2.2.2.2.2.2.2.2.2 hproh
    exact ⟨hi.2.1, hi.2.2.1, hp.2, hp.1, hproh⟩
  have h2 : ∑ q ∈ T_sm, Λ q.2.2 / Real.log (N : ℝ) ≤ C_strip_small t * Real.log (N : ℝ) :=
    strip_small_step_marker_sum hN T_sm (fun q ↦ q.1) (fun q ↦ q.2.1) (fun q ↦ q.2.2)
      (huniq T_sm) fun q hq ↦ (mem_filter.mp hq).2
  have h3 : ∑ q ∈ T_last, Λ q.2.2 / Real.log (N : ℝ) ≤ 24 * Real.log (N : ℝ) := by
    refine last_multiple_marker_sum hN2 T_last (fun q ↦ q.1) (fun q ↦ q.2.1) (fun q ↦ q.2.2)
      (huniq T_last) fun q hq ↦ ?_
    obtain ⟨hqF, hnsm⟩ := mem_filter.mp hq
    obtain ⟨hqA, hfree⟩ := mem_filter.mp hqF
    have hi := hq_info q hqA
    have hcls := strip_reduction_class ht hN hS hi.2.1 hi.2.2.1 hi.2.2.2.2.2.1 hi.2.2.2.2.2.2.1
      hi.2.2.2.2.2.2.2.1 hfree hi.2.2.2.2.2.2.2.2.1
    exact hcls.2 (lt_of_not_ge fun hle ↦ hnsm (hcls.1 hle))
  have hpt_sum := Finset.sum_le_sum hpt
  unfold C_strip_tot
  linarith

/-! ## 5. Upper Large-Prime Senders Shortfall (`≤ C_lp_tot t * Real.log N`, §8) -/

noncomputable def C_lp_tot (t : ℕ) : ℝ :=
  C_strip_small t + C_lp_q1 t

lemma C_lp_tot_nonneg (t : ℕ) : 0 ≤ C_lp_tot t := by
  unfold C_lp_tot C_strip_small C_lp_q1
  have := Strip.width_pos t; positivity

/-- Outside the strip (`P ≤ N - y`), an upper LP sender `y = A w p` (`r_y < p`, `w > 1`) has
BOTH signs `y ± d` in range for every `d ∣ w`, and AT MOST ONE can be prohibited (§8 line 212)! -/
lemma upperLP_at_most_one_prohibited {t N y p d : ℕ} {S : Finset ℕ}
    (ht : 2 ≤ t) (hN : N₀_val t ≤ N) (hS : IsEvenIndep t N S)
    (hy : y ∈ S) (hp : isLargePrime t N p) (hpy : p ∣ y) (hry : N - y < p)
    (hdt : t ≤ d) (hpp : IsPrimePow d) (hdw : d ∣ oddPart y / p)
    (hd_lt : d < y) :
    ¬ (isProhibitedStep t N S (y - d) d ∧ isProhibitedStep t N S (y + d) d) := by
  rintro ⟨⟨x₁, hres₁, hdvd₁⟩, ⟨x₂, hres₂, hdvd₂⟩⟩
  rcases hpp with ⟨q, i, hq_irred, hi_pos, rfl⟩
  have hq := hq_irred.nat_prime
  have hy_mem := mem_Icc.mp (hS.1.1 hy)
  have hy1 : 1 ≤ y := hy_mem.1
  have hyN : y ≤ N := hy_mem.2
  have hNpos : 0 < N := lt_of_lt_of_le (by omega : 0 < 1000000) ((N₀_ge_million t).trans hN)
  -- Both reservations put `y ∈ I_{twoPart x_i}`, so `twoPart x₁ = twoPart x₂ =: B`!
  have h1m := mem_Icc.mp (hS.1.1 hres₁.1)
  have h2m := mem_Icc.mp (hS.1.1 hres₂.1)
  have hC1 := twoPart_ge_two_of_even h1m.1 (hS.2 x₁ hres₁.1)
  have hC2 := twoPart_ge_two_of_even h2m.1 (hS.2 x₂ hres₂.1)
  have hw1 := hres₁.2.1.2.2; rw [hres₁.2.2] at hw1
  have hw2 := hres₂.2.1.2.2; rw [hres₂.2.2] at hw2
  have hls1 := loss_structure_at_IA (y := y) ht hC1 hq hi_pos hdt hdvd₁
    (by rw [← hres₁.2.2]; exact dvd_mul_right _ _) (Or.inr (by omega)) hw1.1 hw1.2
  have hls2 := loss_structure_at_IA (y := y) ht hC2 hq hi_pos hdt hdvd₂
    (by rw [← hres₂.2.2]; exact dvd_mul_right _ _) (Or.inl rfl) hw2.1 hw2.2
  have hf1 : 1 ≤ x₁.factorization 2 := by
    by_contra h0; have h0' : x₁.factorization 2 = 0 := by omega
    unfold twoPart at hC1; rw [h0', pow_zero] at hC1; omega
  have hf2 : 1 ≤ x₂.factorization 2 := by
    by_contra h0; have h0' : x₂.factorization 2 = 0 := by omega
    unfold twoPart at hC2; rw [h0', pow_zero] at hC2; omega
  have hfeq : x₁.factorization 2 = x₂.factorization 2 := by
    by_contra hne
    exact Set.disjoint_left.mp (intervalI_disjoint hNpos hf1 hf2 hne) hls1.1 hls2.1
  set B := twoPart x₁
  have hB2 : twoPart x₂ = B := by unfold B twoPart; rw [hfeq]
  -- `B - 1 ∣ (y + q^i) - (y - q^i) = 2 * q^i`, and `B - 1` is odd ⇒ `B - 1 ∣ q^i` ⇒ `B - 1 ≤ q^i ≤ w`!
  have hm_dvd : B - 1 ∣ y - q ^ i := by rw [← hres₁.2.2]; exact dvd_mul_right _ _
  have hp_dvd : B - 1 ∣ y + q ^ i := by rw [← hB2, ← hres₂.2.2]; exact dvd_mul_right _ _
  have h2qi : B - 1 ∣ 2 * q ^ i := by
    have hdiff : (y + q ^ i) - (y - q ^ i) = 2 * q ^ i := by omega
    rw [← hdiff]; exact Nat.dvd_sub hp_dvd hm_dvd
  have hB_odd : Odd (B - 1) := by
    have h2B : 2 ∣ B := (show 2 = 2 ^ 1 by norm_num) ▸ pow_dvd_pow 2 hf1
    rcases even_iff_two_dvd.mpr h2B with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
  have hBm1_dvd : B - 1 ∣ q ^ i := (Nat.coprime_two_right.mpr hB_odd).dvd_of_dvd_mul_left h2qi
  have hpu := largePrime_dvd_oddPart hN hp hpy
  have hw_pos : 0 < oddPart y / p := Nat.div_pos (Nat.le_of_dvd (oddPart_pos_of_pos hy_mem.1) hpu) hp.1.pos
  have hBm1_le_w : B - 1 ≤ oddPart y / p :=
    (Nat.le_of_dvd (pow_pos hq.pos i) hBm1_dvd).trans (Nat.le_of_dvd hw_pos hdw)
  -- Meanwhile `y ∈ I_B` gives `N / B ≤ N - y < p`, so `B > N / p ≥ y / p = twoPart y * w ≥ 2 * w`,
  -- hence `B - 1 ≥ 2 * w > w`, contradiction!
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
  have hgap : (N : ℝ) / (B : ℝ) ≤ (N : ℝ) - (y : ℝ) := by
    have hhi : (y : ℝ) ≤ ((B : ℝ) - 1) / (B : ℝ) * (N : ℝ) := hls1.1.2
    have hrew : (N : ℝ) - ((B : ℝ) - 1) / (B : ℝ) * (N : ℝ) = (N : ℝ) / (B : ℝ) := by field_simp; ring
    linarith
  have hNy_lt_p : (N : ℝ) - (y : ℝ) < (p : ℝ) := by rw [← Nat.cast_sub hy_mem.2]; exact_mod_cast hry
  have hN_lt_Bp : N < B * p := by
    have h1 : (N : ℝ) / (B : ℝ) < (p : ℝ) := lt_of_le_of_lt hgap hNy_lt_p
    have h2 := (div_lt_iff₀ hB_pos).mp h1
    exact_mod_cast (show (N : ℝ) < ((B * p : ℕ) : ℝ) by push_cast; linarith)
  have h2wp_le_N : 2 * (oddPart y / p) * p ≤ N := by
    have hCy2 := twoPart_ge_two_of_even hy_mem.1 (hS.2 y hy)
    have hwp : (oddPart y / p) * p = oddPart y := Nat.div_mul_cancel hpu
    calc 2 * (oddPart y / p) * p = 2 * ((oddPart y / p) * p) := by ring
      _ = 2 * oddPart y := by rw [hwp]
      _ ≤ twoPart y * oddPart y := Nat.mul_le_mul_right _ hCy2
      _ = y := twoPart_mul_oddPart y
      _ ≤ N := hy_mem.2
  have h2w_lt_B : 2 * (oddPart y / p) < B := by nlinarith [hp.1.pos]
  omega

/-- Helper for `upperLP_shortfall_sum_le`: outside-strip LP contact `(y, z, d)` with
`stepRate z d < Λ d / (2 log p)` satisfies `Strip.Large t N y z d` (`q = 1` marker, `p < e^{a/2} M`). -/
private lemma upperLP_outside_strip_large {t N y z d p : ℕ} {S : Finset ℕ}
    (ht : 2 ≤ t) (hN : N₀_val t ≤ N) (hS : IsEvenIndep t N S)
    (hy_le : y ≤ N) (hp : isLargePrime t N p) (hry : N - y < p)
    (hd_lt_P : (d : ℝ) < P_val t N) (hyz : y = z + d ∨ z = y + d)
    (hz_mem : z ∈ oddIcc N) (hfree : ¬ isProhibitedStep t N S z d)
    (hlt : stepRate t N S z d < Λ d / (2 * Real.log (p : ℝ))) :
    Strip.Large t N y z d := by
  classical
  have hN1m : 1000000 ≤ N := (N₀_ge_million t).trans hN
  have hZpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have h2logp_gt : Real.log (N : ℝ) < 2 * Real.log (p : ℝ) := by
    have := (lt_div_iff₀ hZpos).mp (largePrime_rho_gt_half hN hp); linarith
  have hJ := JVal_pos_of_mem_oddIcc hN hz_mem
  have hJ_le_Z : JVal N z ≤ Real.log (N : ℝ) := by
    unfold JVal
    exact Real.log_le_log (lt_min (by exact_mod_cast (by omega : 0 < N))
      (by have := (mem_Icc.mp (mem_filter.mp hz_mem).1).1; exact_mod_cast (by omega : 0 < 4 * z)))
      (min_le_left _ _)
  have h2lp_le_J : Λ d / (2 * Real.log (p : ℝ)) ≤ Λ d / JVal N z :=
    div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg hJ (by linarith)
  have hmark : hasRetainedMarker t N S z := by
    by_contra hnm; unfold stepRate at hlt; rw [if_neg hfree, if_neg hnm] at hlt; linarith
  set x := markerWinner t N S z with hx_def
  set M := z / oddPart x with hM_def
  set q := qOrd t N S x with hq_def
  have hspec : isProspMarker t N S x z := (markerWinner_spec hmark.2).1
  have hap := active_marker_props ht hN hS hspec.1 hspec.2.1 hspec.2.2.1 hspec.2.2.2.1
  have hdp := marker_denoms_pos ht hN hS hmark
  change (M = twoPart x - 1 ∨ M = twoPart x + 1) ∧ M * oddPart x = z ∧ 3 ≤ M ∧
      0 < 2 * Real.log (M : ℝ) + Real.log (q : ℝ) + a_val t ∧
      0 < 2 * Real.log (M : ℝ) + Real.log (q : ℝ) - b_val t at hdp
  have hx_mem := mem_Icc.mp (hS.1.1 hspec.1)
  have hM_ge3 : 3 ≤ M := hdp.2.2.1
  have hC_ge4 : 4 ≤ twoPart x := hap.2.2.2.2.1
  have hq_ge1 : 1 ≤ q := by rw [hq_def]; exact hap.2.1
  have hq1 : q = 1 := by
    by_contra hq_ne1
    have hany : hasAnyLossGeT t N S x := by
      by_contra hno; apply hq_ne1; unfold q qOrd; rw [if_pos (Or.inl hno)]
    have hnot_res : ¬ isResetOrd t N S x := by
      intro hr; apply hq_ne1; unfold q qOrd; rw [if_pos (Or.inr hr)]
    have hq_eq : q = lossQ t N S x := by
      unfold q qOrd; rw [if_neg (by push Not; exact ⟨hany, hnot_res⟩)]
    have hsp_pos : 0 < sPrelim t N S x := by
      have hs := hspec.2.2.2.1; unfold sOrd kOrd at hs; unfold sPrelim; rwa [if_neg hnot_res] at hs
    have hnot_eq4 : ¬ (N ≤ lossA t N S x ^ 3 ∨
        ¬ (((lossA t N S x : ℝ) - 1) / ((lossA t N S x : ℝ) + 1) * (N : ℝ) +
            (3 * P_val t N + 3 * (N : ℝ) / (twoPart x : ℝ)) < (x : ℝ) ∧
          (x : ℝ) + (3 * P_val t N + 3 * (N : ℝ) / (twoPart x : ℝ)) <
            ((lossA t N S x : ℝ) - 1) / (lossA t N S x : ℝ) * (N : ℝ)) ∨
        η_val t * (N : ℝ) / ((lossA t N S x : ℝ) * Real.sqrt (lossQ t N S x : ℝ)) ≤ (twoPart x : ℝ)) :=
      fun hdisj ↦ hnot_res ⟨hspec.2.1, hspec.2.2.1, hsp_pos, hany, hdisj⟩
    push Not at hnot_eq4
    obtain ⟨_, ⟨hdist_lo, hdist_hi⟩, hC_lt⟩ := hnot_eq4
    have hspecL := lossTriple_spec hany
    set B := lossA t N S x
    have hB_ge2 : 2 ≤ B := by
      rcases hspecL.2.2.2.2.1 with ⟨b, hb, hBeq⟩
      rw [hBeq]; exact (show 2 = 2 ^ 1 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) hb
    have hCu := twoPart_mul_oddPart x
    have heq5 := eq5_marker_properties (t := t) (N := N) (A := B) (C := twoPart x)
      (u := oddPart x) (M := M) (q := lossQ t N S x) hB_ge2 (by omega)
      hspecL.1.one_le (by rw [hCu]; exact hx_mem.2) hdp.1 (by rwa [hCu]) (by rwa [hCu]) hC_lt
    have hy_inB : (y : ℝ) ∈ intervalI N B := by
      rcases hyz with h1' | h2'
      · have h := heq5.1 (d : ℝ) (by rw [abs_of_nonneg (Nat.cast_nonneg d)]; exact hd_lt_P.le)
        rw [hdp.2.1] at h
        have heq : (z : ℝ) + (d : ℝ) = (y : ℝ) := by exact_mod_cast h1'.symm
        rwa [heq] at h
      · have h := heq5.1 (-(d : ℝ)) (by rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg d)]; exact hd_lt_P.le)
        rw [hdp.2.1] at h
        have heq : (z : ℝ) + -(d : ℝ) = (y : ℝ) := by
          have : (z : ℝ) = (y : ℝ) + (d : ℝ) := by exact_mod_cast h2'
          linarith
        rwa [heq] at h
    have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
    have hgapB : (N : ℝ) / (B : ℝ) ≤ (N : ℝ) - (y : ℝ) := by
      have hhi := hy_inB.2
      have hrew : (N : ℝ) - ((B : ℝ) - 1) / (B : ℝ) * (N : ℝ) = (N : ℝ) / (B : ℝ) := by field_simp; ring
      linarith
    have hNy_lt_p : (N : ℝ) - (y : ℝ) < (p : ℝ) := by rw [← Nat.cast_sub hy_le]; exact_mod_cast hry
    have hMsq_le : (M : ℝ) * Real.sqrt (q : ℝ) ≤ 2 * η_val t * (N : ℝ) / (B : ℝ) := by
      rw [hq_eq]; exact heq5.2.1
    have hη_le : η_val t ≤ (1 / 2) * Real.exp (-(a_val t / 2)) :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hp_ge : (M : ℝ) * Real.sqrt (q : ℝ) / (2 * η_val t) ≤ (p : ℝ) := by
      have hηpos := η_val_pos t
      have h1 : (M : ℝ) * Real.sqrt (q : ℝ) / (2 * η_val t) ≤ (N : ℝ) / (B : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        have hrew : (N : ℝ) / (B : ℝ) * (2 * η_val t) = 2 * η_val t * (N : ℝ) / (B : ℝ) := by ring
        linarith
      exact h1.trans (lt_of_le_of_lt hgapB hNy_lt_p).le
    have h2logp_ge : 2 * Real.log (M : ℝ) + Real.log (q : ℝ) + a_val t ≤ 2 * Real.log (p : ℝ) :=
      large_prime_q_gt1_zero_shortfall (by exact_mod_cast (by omega : 0 < M))
        (by exact_mod_cast (by omega : 0 < q)) (η_val_pos t) (by linarith) hp_ge
    have hden2_le : 2 * Real.log (M : ℝ) + Real.log (q : ℝ) - b_val t ≤ 2 * Real.log (p : ℝ) := by
      linarith [a_val_pos ht, b_val_nonneg ht]
    unfold stepRate at hlt
    rw [if_neg hfree, if_pos hmark] at hlt
    rw [← hx_def, ← hM_def, ← hq_def] at hlt
    split_ifs at hlt
    · have := le_min h2lp_le_J (div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg hdp.2.2.2.1 h2logp_ge)
      linarith
    · have := le_min h2lp_le_J (div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg hdp.2.2.2.2 hden2_le)
      linarith
    · linarith
  have hdM : d ∣ M := by
    unfold stepRate at hlt; rw [if_neg hfree, if_pos hmark] at hlt
    rw [← hx_def, ← hM_def, ← hq_def] at hlt
    by_cases h : d ∣ M
    · exact h
    · rw [if_neg h, if_neg (by omega)] at hlt; linarith
  have h2lp_lt : 2 * Real.log (p : ℝ) < 2 * Real.log (M : ℝ) + a_val t := by
    by_contra hge; push Not at hge
    have hlogq0 : Real.log (q : ℝ) = 0 := by rw [hq1, Nat.cast_one, Real.log_one]
    have hge' : 2 * Real.log (M : ℝ) + Real.log (q : ℝ) + a_val t ≤ 2 * Real.log (p : ℝ) := by linarith
    unfold stepRate at hlt
    rw [if_neg hfree, if_pos hmark] at hlt
    rw [← hx_def, ← hM_def, ← hq_def, if_pos hdM] at hlt
    have := le_min h2lp_le_J (div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg hdp.2.2.2.1 hge')
    linarith
  have hp_lt_eM : (p : ℝ) < Real.exp (a_val t / 2) * (M : ℝ) := by
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.1.pos
    have hlog_lt : Real.log (p : ℝ) < Real.log (Real.exp (a_val t / 2) * (M : ℝ)) := by
      rw [Real.log_mul (Real.exp_pos _).ne' hMpos.ne', Real.log_exp]; linarith
    exact (Real.log_lt_log_iff hppos (by positivity)).mp hlog_lt
  have hlabelM : Ordinary.labelM N M := by
    refine ⟨by omega, x.factorization 2, ?_, ?_, ?_⟩
    · by_contra h0; have h0' : x.factorization 2 = 0 := by omega
      unfold twoPart at hC_ge4; rw [h0', pow_zero] at hC_ge4; omega
    · exact (Nat.le_of_dvd hx_mem.1 (twoPart_dvd x)).trans hx_mem.2
    · rcases hdp.1 with h1 | h2
      · left; unfold twoPart at h1 hC_ge4; omega
      · right; exact h2
  have hM_le_N : M ≤ N := by
    have hzN := (mem_Icc.mp (mem_filter.mp hz_mem).1).2
    have hu_pos := oddPart_pos_of_pos hx_mem.1
    calc M ≤ M * oddPart x := Nat.le_mul_of_pos_right M hu_pos
      _ = z := hdp.2.1
      _ ≤ N := hzN
  refine ⟨hy_le, by rcases hyz with h | h; exact Or.inr (Or.inl h); exact Or.inl h.symm,
    M, hlabelM, hM_le_N, hdM, ⟨oddPart x, hdp.2.1.symm⟩, ?_⟩
  have hNy_lt : ((N - y : ℕ) : ℝ) < (p : ℝ) := by exact_mod_cast hry
  linarith

/-- **Master Upper Large-Prime Shortfall Theorem (`§8`)**:
Total shortfall across ALL retained and omitted upper LP senders `y ∈ S` is at most
`C_lp_tot t * Real.log N`! -/
theorem upperLP_shortfall_sum_le {t N : ℕ} {S : Finset ℕ}
    (ht : 2 ≤ t) (hN : N₀_val t ≤ N) (hS : IsEvenIndep t N S) :
    open scoped Classical in
    ∑ y ∈ S.filter (fun y ↦ isLowDyadicUpper t N y ∧ isUpperLP t N y ∧
        (isOmittedUpper y ∨ hasRetainedRes t N y)),
      max 0 (1 - ∑ z ∈ oddIcc N, totalWeight t N S y z) ≤ C_lp_tot t * Real.log (N : ℝ) := by
  classical
  have hN1m : 1000000 ≤ N := (N₀_ge_million t).trans hN
  have hN2 : 2 ≤ N := by omega
  have hZpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  set S_lp := S.filter (fun y ↦ isLowDyadicUpper t N y ∧ isUpperLP t N y ∧
      (isOmittedUpper y ∨ hasRetainedRes t N y))
  -- For `y ∈ S_lp` with `hasRetainedRes t N y ∧ largePrimeOf t N y < oddPart y`, choose ONE
  -- unprohibited sign `zSign y d ∈ {y - d, y + d}` for each `d ∣ oddPart y / p`!
  let zSign (y d : ℕ) : ℕ :=
    if ((N - y : ℕ) : ℝ) < P_val t N then y - d
    else if ¬ isProhibitedStep t N S (y - d) d then y - d
    else y + d
  let stepsOf (y : ℕ) : Finset ℕ :=
    if hasRetainedRes t N y ∧ largePrimeOf t N y < oddPart y then
      (oddPart y / largePrimeOf t N y).divisors.filter (fun d ↦ t ≤ d ∧ IsPrimePow d)
    else ∅
  -- Pointwise shortfall bound for EVERY `y ∈ S_lp`:
  have hpt : ∀ y ∈ S_lp,
      max 0 (1 - ∑ z ∈ oddIcc N, totalWeight t N S y z) ≤
      ∑ d ∈ stepsOf y, (if stepRate t N S (zSign y d) d < Λ d / (2 * Real.log (largePrimeOf t N y : ℝ)) then
        Λ d / Real.log (N : ℝ) else 0) := by
    intro y hy
    obtain ⟨hyS, hlow, hupLP, hor⟩ := mem_filter.mp hy
    have hy_mem := mem_Icc.mp (hS.1.1 hyS)
    have hy_ev := hS.2 y hyS
    have hu_pos := oddPart_pos_of_pos hy_mem.1
    have hu_odd := odd_oddPart (by omega : y ≠ 0)
    have hC_ge2 := twoPart_ge_two_of_even hy_mem.1 hy_ev
    rcases hupLP.2 with ⟨p, hp, hpy, hry⟩
    have hpeq : largePrimeOf t N y = p := largePrimeOf_eq_of hN hy_mem.1 hy_mem.2 hp hpy
    have hp_odd := largePrime_odd hN hp
    have hpu := largePrime_dvd_oddPart hN hp hpy
    have hnot_pair : ¬ isPairedLP t N y := by
      rintro ⟨_, q, hq, hqy, hge⟩
      have := largePrime_unique hN hy_mem.1 hy_mem.2 hp hq hpy hqy; subst this; omega
    have h2py : 2 * p ∣ y :=
      (Nat.coprime_two_left.mpr hp_odd).mul_dvd_of_dvd_of_dvd (even_iff_two_dvd.mp hy_ev) hpy
    have h2p_le : 2 * p ≤ y := Nat.le_of_dvd hy_mem.1 h2py
    have hyp_odd : Odd (y - p) := by
      rcases hy_ev with ⟨m, hm⟩; rcases hp_odd with ⟨k, hk⟩; exact ⟨m - k - 1, by omega⟩
    have hyp_mem : y - p ∈ oddIcc N := mem_oddIcc_of (by have := hp.1.pos; omega) (by omega) hyp_odd
    have hrhs_nn : 0 ≤ ∑ d ∈ stepsOf y, (if stepRate t N S (zSign y d) d <
        Λ d / (2 * Real.log (largePrimeOf t N y : ℝ)) then Λ d / Real.log (N : ℝ) else 0) :=
      Finset.sum_nonneg fun d _ ↦ by
        split_ifs
        · exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg hZpos.le
        · exact le_rfl
    refine max_le hrhs_nn ?_
    suffices h1 : 1 ≤ (∑ z ∈ oddIcc N, totalWeight t N S y z) +
        ∑ d ∈ stepsOf y, (if stepRate t N S (zSign y d) d <
          Λ d / (2 * Real.log (largePrimeOf t N y : ℝ)) then Λ d / Real.log (N : ℝ) else 0) by linarith
    -- Helper: `wLP y z ≤ totalWeight y z`!
    have htot_ge_lp : ∀ z ∈ oddIcc N, wLP t N S y z ≤ totalWeight t N S y z := fun z hz ↦ by
      unfold totalWeight
      have hB : 0 ≤ wBudget t N S y z := Finset.sum_nonneg fun d _ ↦ by
        unfold budgetWeight; split_ifs <;> first | exact le_rfl | exact stepRate_nonneg ht hN hS hz
      have hM : 0 ≤ wMark t N S y z := by
        unfold wMark; split_ifs <;> first | exact le_max_left (0 : ℝ) _ | exact le_rfl
      have hR : 0 ≤ wRes t N S y z := by
        unfold wRes; by_cases hr : isReservedBy t N S z y
        · rw [if_pos hr, if_neg (fun h ↦ h.2.1 ⟨p, hp, hpy⟩), if_neg (fun h ↦ h.2.1 ⟨p, hp, hpy⟩)]
          by_cases hgt : isUpperLP t N y ∧ largePrimeOf t N y < oddPart y
          · rw [if_pos hgt]
            have hw_pos : 0 < oddPart y / p := Nat.div_pos (by rw [hpeq] at hgt; omega) hp.1.pos
            have hwp_le : (oddPart y / p) * p ≤ N :=
              (Nat.div_mul_le_self _ _).trans ((Nat.le_of_dvd hy_mem.1 (oddPart_dvd_self y)).trans hy_mem.2)
            have hw2_lt : ((oddPart y / p : ℕ) : ℝ) ^ 2 < (N : ℝ) := by
              have hP2 := P_sq_gt_N_add_one hN; have hPpos := P_val_pos hN
              have hsqN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < N))
              have hp_gt : Real.sqrt (N : ℝ) < (p : ℝ) := by
                have hH10 : (10 : ℝ) ≤ (H_val t : ℝ) := by exact_mod_cast H_val_ge_ten t
                have : Real.sqrt (N : ℝ) < P_val t N := by unfold P_val; nlinarith
                exact lt_trans this hp.2.1
              have hwpR : ((oddPart y / p : ℕ) : ℝ) * (p : ℝ) ≤ (N : ℝ) := by exact_mod_cast hwp_le
              have hw_lt : ((oddPart y / p : ℕ) : ℝ) < Real.sqrt (N : ℝ) := by
                have hwR : (0 : ℝ) < ((oddPart y / p : ℕ) : ℝ) := by exact_mod_cast hw_pos
                have : ((oddPart y / p : ℕ) : ℝ) * Real.sqrt (N : ℝ) < Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) := by
                  rw [Real.mul_self_sqrt (by exact_mod_cast (by omega : 0 ≤ N))]; nlinarith
                nlinarith
              have := pow_lt_pow_left₀ hw_lt (Nat.cast_nonneg _) (by norm_num : 2 ≠ 0)
              rwa [Real.sq_sqrt (by exact_mod_cast (by omega : 0 ≤ N))] at this
            have hlogw : Real.log ((oddPart y / p : ℕ) : ℝ) < Real.log (N : ℝ) / 2 := by
              have h := Real.log_lt_log (by positivity) hw2_lt
              rw [Real.log_pow] at h; push_cast at h; linarith
            rw [hpeq]
            have hfw : fVal t (oddPart y / p) / Real.log (N : ℝ) ≤ 1 / 2 := by
              rw [div_le_iff₀ hZpos]; linarith [fVal_le_log (t := t) hw_pos]
            linarith
          · rw [if_neg hgt]
        · rw [if_neg hr]
      linarith
    -- Subcase A: `isOmittedUpper y` → `wLP y (y - p) + wLP y (y - 3 * p) = 1`!
    by_cases hom : isOmittedUpper y
    · have h4py : 4 * p ∣ y := by
        have hcop4p : Nat.Coprime 4 p := by simpa using (Nat.coprime_two_left.mpr hp_odd).pow_left 2
        exact hcop4p.mul_dvd_of_dvd_of_dvd (hom.1.trans (twoPart_dvd y)) hpy
      have h4p_le : 4 * p ≤ y := Nat.le_of_dvd hy_mem.1 h4py
      have hy3p_odd : Odd (y - 3 * p) := by
        rcases hy_ev with ⟨m, hm⟩; rcases hp_odd with ⟨k, hk⟩; exact ⟨m - 3 * k - 2, by omega⟩
      have hy3p_mem : y - 3 * p ∈ oddIcc N := mem_oddIcc_of (by have := hp.1.pos; omega) (by omega) hy3p_odd
      have hne : y - p ≠ y - 3 * p := by have := hp.1.pos; omega
      have hsub : ({y - p, y - 3 * p} : Finset ℕ) ⊆ oddIcc N := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
      have hsum_ge := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun z hz _ ↦ totalWeight_nonneg ht hN hS hyS hz)
      rw [Finset.sum_pair hne] at hsum_ge
      have hlp1 : wLP t N S y (y - p) = 1 / 2 := by
        unfold wLP
        rw [if_pos ⟨⟨p, hp, hpy⟩, by rw [hpeq]; exact Nat.dvd_sub hpy dvd_rfl⟩,
            if_neg (fun h ↦ hnot_pair h.1), if_pos hupLP,
            if_neg (fun h ↦ h.1.2.1 hom),
            if_pos ⟨hlow, hom, Or.inl (by rw [hpeq]; omega)⟩]
      have hlp3 : wLP t N S y (y - 3 * p) = 1 / 2 := by
        unfold wLP
        rw [if_pos ⟨⟨p, hp, hpy⟩, by rw [hpeq]; exact Nat.dvd_sub hpy (dvd_mul_left p 3)⟩,
            if_neg (fun h ↦ hnot_pair h.1), if_pos hupLP,
            if_neg (fun h ↦ h.1.2.1 hom),
            if_pos ⟨hlow, hom, Or.inr (by rw [hpeq]; omega)⟩]
      linarith [htot_ge_lp (y - p) hyp_mem, htot_ge_lp (y - 3 * p) hy3p_mem]
    · -- Not omitted, so `hasRetainedRes t N y`!
      have hret : hasRetainedRes t N y := hor.resolve_left hom
      -- Subcase B: `oddPart y = p` (`w = 1`) → `wLP y (y - p) = 1`!
      by_cases hw1 : oddPart y = p
      · have hlp1 : wLP t N S y (y - p) = 1 := by
          unfold wLP
          rw [if_pos ⟨⟨p, hp, hpy⟩, by rw [hpeq]; exact Nat.dvd_sub hpy dvd_rfl⟩,
              if_neg (fun h ↦ hnot_pair h.1), if_pos hupLP,
              if_pos ⟨hret, by rw [hpeq]; exact hw1, by rw [hpeq]; omega⟩]
        have h1 := Finset.single_le_sum (fun z hz ↦ totalWeight_nonneg ht hN hS hyS hz) hyp_mem
        linarith [htot_ge_lp (y - p) hyp_mem]
      · -- Subcase C: `p < oddPart y` (`w = oddPart y / p > 1`)!
        have hp_lt_u : p < oddPart y := by
          have := Nat.le_of_dvd hu_pos hpu; omega
        set w := oddPart y / p
        have hwp_eq : w * p = oddPart y := Nat.div_mul_cancel hpu
        have hw_pos : 0 < w := Nat.div_pos (by omega) hp.1.pos
        have hw_odd : Odd w := by
          have := hwp_eq ▸ hu_odd; exact (Nat.odd_mul.mp this).1
        have hw_lt_P : (w : ℝ) < P_val t N := by
          have hwp_le : w * p ≤ N := hwp_eq.le.trans ((Nat.le_of_dvd hy_mem.1 (oddPart_dvd_self y)).trans hy_mem.2)
          have hP2 := P_sq_gt_N_add_one hN; have hPpos := P_val_pos hN
          have hwpR : (w : ℝ) * (p : ℝ) ≤ (N : ℝ) := by exact_mod_cast hwp_le
          have hwR : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw_pos
          nlinarith [hp.2.1]
        have hsteps_eq : stepsOf y = w.divisors.filter (fun d ↦ t ≤ d ∧ IsPrimePow d) := by
          have hcond : hasRetainedRes t N y ∧ largePrimeOf t N y < oddPart y := ⟨hret, by rwa [hpeq]⟩
          simp only [stepsOf, if_pos hcond, hpeq, w]
        set D_w := w.divisors.filter (fun d ↦ t ≤ d ∧ IsPrimePow d)
        -- 1. `wLP y (y - p) = ρ = log p / Z` and `wRes y (resSlot y) = 1/2 - fVal t w / Z`!
        have hlp_yp : wLP t N S y (y - p) = Real.log (p : ℝ) / Real.log (N : ℝ) := by
          unfold wLP
          rw [if_pos ⟨⟨p, hp, hpy⟩, by rw [hpeq]; exact Nat.dvd_sub hpy dvd_rfl⟩,
              if_neg (fun h ↦ hnot_pair h.1), if_pos hupLP,
              if_neg (fun h ↦ hw1 (by rw [← hpeq]; exact h.2.1)),
              if_neg (fun h ↦ hom h.2.1),
              if_pos ⟨hret, by rw [hpeq]; exact hp_lt_u, by rw [hpeq]; omega⟩, hpeq]
        have hrp := resSlot_props ht hN hy_mem.1 hy_mem.2 hy_ev hret.1
        have hres_slot : wRes t N S y (resSlot y) = 1 / 2 - fVal t w / Real.log (N : ℝ) := by
          unfold wRes
          rw [if_pos ⟨hyS, hret, rfl⟩, if_neg (fun h ↦ h.2.1 ⟨p, hp, hpy⟩),
              if_neg (fun h ↦ h.2.1 ⟨p, hp, hpy⟩), if_pos ⟨hupLP, by rw [hpeq]; exact hp_lt_u⟩, hpeq]
        have htot_split : (∑ z ∈ oddIcc N, wBudget t N S y z) +
            wRes t N S y (resSlot y) + wLP t N S y (y - p) ≤
            ∑ z ∈ oddIcc N, totalWeight t N S y z := by
          have h1 : (∑ z ∈ oddIcc N, wBudget t N S y z) +
              (∑ z ∈ oddIcc N, wRes t N S y z) + (∑ z ∈ oddIcc N, wLP t N S y z) ≤
              ∑ z ∈ oddIcc N, totalWeight t N S y z := by
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun z _ ↦ ?_
            unfold totalWeight
            have hM : 0 ≤ wMark t N S y z := by
              unfold wMark; split_ifs <;> first | exact le_max_left (0 : ℝ) _ | exact le_rfl
            linarith
          have hR_le := Finset.single_le_sum (f := fun z ↦ wRes t N S y z) (fun z hz ↦ by
            have := totalWeight_nonneg ht hN hS hyS hz
            unfold wRes
            by_cases hr : isReservedBy t N S z y
            · rw [if_pos hr, if_neg (fun h ↦ h.2.1 ⟨p, hp, hpy⟩), if_neg (fun h ↦ h.2.1 ⟨p, hp, hpy⟩),
                  if_pos ⟨hupLP, by rw [hpeq]; exact hp_lt_u⟩, hpeq]
              have hrho := largePrime_rho_gt_half hN hp
              have hlogw_le : fVal t w ≤ Real.log (N : ℝ) - Real.log (p : ℝ) := by
                have hwp_le : (w : ℝ) * (p : ℝ) ≤ (N : ℝ) := by
                  exact_mod_cast hwp_eq.le.trans ((Nat.le_of_dvd hy_mem.1 (oddPart_dvd_self y)).trans hy_mem.2)
                have hlog := Real.log_le_log (mul_pos (by exact_mod_cast hw_pos) (by exact_mod_cast hp.1.pos)) hwp_le
                rw [Real.log_mul (by exact_mod_cast hw_pos.ne') (by exact_mod_cast hp.1.pos.ne')] at hlog
                linarith [fVal_le_log (t := t) hw_pos]
              have : fVal t w / Real.log (N : ℝ) ≤ 1 / 2 := by
                rw [div_le_iff₀ hZpos]
                have := (lt_div_iff₀ hZpos).mp hrho; linarith
              linarith
            · rw [if_neg hr]) hrp.2.1
          have hL_le := Finset.single_le_sum (f := fun z ↦ wLP t N S y z) (fun z _ ↦ by
            unfold wLP
            by_cases hc : hasLargePrime t N y ∧ largePrimeOf t N y ∣ z
            · rw [if_pos hc, hpeq]
              have hlp_nn : 0 ≤ Real.log (p : ℝ) / Real.log (N : ℝ) :=
                div_nonneg (Real.log_nonneg (by exact_mod_cast hp.1.one_le)) hZpos.le
              split_ifs <;> linarith
            · rw [if_neg hc]) hyp_mem
          linarith
        -- 2. For every `d ∈ D_w`, `zSign y d ∈ oddIcc N`, `d ∈ usualSteps (zSign y d)`, `budgetWeight = stepRate`!
        have hd_ok : ∀ d ∈ D_w, zSign y d ∈ oddIcc N ∧ d ∈ usualSteps t N (zSign y d) ∧
            budgetWeight t N S y (zSign y d) d = stepRate t N S (zSign y d) d := by
          intro d hd
          simp only [D_w, mem_filter, Nat.mem_divisors] at hd
          obtain ⟨⟨hdw, _⟩, hdt, hpp⟩ := hd
          have hd_odd := odd_of_dvd_odd hw_odd hdw
          have hd_le_w : d ≤ w := Nat.le_of_dvd hw_pos hdw
          have hd_u : d ∣ oddPart y := hdw.trans ⟨p, hwp_eq.symm⟩
          have hd_y : d ∣ y := hd_u.trans (oddPart_dvd_self y)
          have hd_lt_y : d < y := by
            have := twoPart_mul_oddPart y
            have : w ≤ oddPart y := by rw [← hwp_eq]; exact Nat.le_mul_of_pos_right w hp.1.pos
            nlinarith
          have hnlp_d : ¬ isLargePrime t N d := by
            intro hlpd
            have : (d : ℝ) ≤ (w : ℝ) := by exact_mod_cast hd_le_w
            linarith [hlpd.2.1]
          have hzm_odd : Odd (y - d) := by
            rcases hy_ev with ⟨m, hm⟩; rcases hd_odd with ⟨k, hk⟩; exact ⟨m - k - 1, by omega⟩
          have hzm_mem : y - d ∈ oddIcc N := mem_oddIcc_of (by omega) (by omega) hzm_odd
          have hzm_us : d ∈ usualSteps t N (y - d) := by
            simp only [usualSteps, mem_filter, Nat.mem_divisors]
            exact ⟨⟨Nat.dvd_sub hd_y dvd_rfl, by omega⟩, hdt, hpp, hnlp_d⟩
          have hzm_bw : budgetWeight t N S y (y - d) d = stepRate t N S (y - d) d := by
            unfold budgetWeight; rw [if_pos (Or.inr (by omega))]
          dsimp only [zSign]
          by_cases hst_y : ((N - y : ℕ) : ℝ) < P_val t N
          · rw [if_pos hst_y]; exact ⟨hzm_mem, hzm_us, hzm_bw⟩
          · rw [if_neg hst_y]
            by_cases hfm : ¬ isProhibitedStep t N S (y - d) d
            · rw [if_pos hfm]; exact ⟨hzm_mem, hzm_us, hzm_bw⟩
            · rw [if_neg hfm]
              push Not at hst_y
              have hd_lt_r : d < N - y := by
                have hd_lt_P : (d : ℝ) < P_val t N := lt_of_le_of_lt (by exact_mod_cast hd_le_w) hw_lt_P
                exact_mod_cast lt_of_lt_of_le hd_lt_P hst_y
              have hzp_odd : Odd (y + d) := by
                rcases hy_ev with ⟨m, hm⟩; rcases hd_odd with ⟨k, hk⟩; exact ⟨m + k, by omega⟩
              refine ⟨mem_oddIcc_of (by omega) (by omega) hzp_odd, ?_,
                by unfold budgetWeight; rw [if_pos (Or.inl rfl)]⟩
              simp only [usualSteps, mem_filter, Nat.mem_divisors]
              exact ⟨⟨dvd_add hd_y dvd_rfl, by omega⟩, hdt, hpp, hnlp_d⟩
        -- 3. `∑ d ∈ D_w, stepRate (zSign y d) d ≤ ∑ z ∈ oddIcc N, wBudget y z`!
        have hB_ge : ∑ d ∈ D_w, stepRate t N S (zSign y d) d ≤ ∑ z ∈ oddIcc N, wBudget t N S y z := by
          set AllPairs := (oddIcc N).biUnion (fun z ↦ (usualSteps t N z).image (fun d ↦ (z, d)))
          have hbiU_eq : ∑ z ∈ oddIcc N, wBudget t N S y z =
              ∑ q ∈ AllPairs, budgetWeight t N S y q.1 q.2 := by
            unfold wBudget AllPairs
            rw [Finset.sum_biUnion]
            · refine Finset.sum_congr rfl fun z _ ↦ ?_
              rw [Finset.sum_image (fun d₁ _ d₂ _ h ↦ (Prod.mk.inj h).2)]
            · intro z₁ _ z₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
              intro q h1 h2
              rcases mem_image.mp h1 with ⟨d₁, _, rfl⟩
              rcases mem_image.mp h2 with ⟨d₂, _, heq⟩
              exact hne (Prod.mk.inj heq).1.symm
          have hsub : D_w.image (fun d ↦ (zSign y d, d)) ⊆ AllPairs := by
            intro q hq; rcases mem_image.mp hq with ⟨d, hd, rfl⟩
            have h := hd_ok d hd
            simp only [AllPairs, mem_biUnion, mem_image]; exact ⟨zSign y d, h.1, d, h.2.1, rfl⟩
          have hbw_nn : ∀ q ∈ AllPairs, 0 ≤ budgetWeight t N S y q.1 q.2 := fun q hq ↦ by
            simp only [AllPairs, mem_biUnion, mem_image] at hq
            rcases hq with ⟨z, hz, d, _, rfl⟩
            unfold budgetWeight; split_ifs <;> first | exact le_rfl | exact stepRate_nonneg ht hN hS hz
          have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q hq _ ↦ hbw_nn q hq)
          rw [← hbiU_eq, Finset.sum_image (fun d₁ _ d₂ _ h ↦ (Prod.mk.inj h).2)] at h1
          refine le_trans ?_ h1
          exact le_of_eq (Finset.sum_congr rfl fun d hd ↦ (hd_ok d hd).2.2.symm)
        -- 4. Adding credit gives `≥ fVal t w / (2 * log p)`!
        have hsum_Dw : ∑ d ∈ D_w, Λ d = fVal t w := by
          rw [← sum_vonMangoldt_ge_eq_fVal hw_pos]
          refine Finset.sum_subset (fun d hd ↦ by
            simp only [D_w, mem_filter] at hd ⊢; exact ⟨hd.1, hd.2.1⟩) (fun d hd hnd ↦ ?_)
          simp only [mem_filter] at hd; simp only [D_w, mem_filter] at hnd
          exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr (fun hpp ↦ hnd ⟨hd.1, hd.2, hpp⟩)
        have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.1.one_lt)
        have h2logp_gt_Z : Real.log (N : ℝ) < 2 * Real.log (p : ℝ) := by
          have := (lt_div_iff₀ hZpos).mp (largePrime_rho_gt_half hN hp); linarith
        have hB_cred : fVal t w / (2 * Real.log (p : ℝ)) ≤
            (∑ d ∈ D_w, stepRate t N S (zSign y d) d) +
            ∑ d ∈ D_w, (if stepRate t N S (zSign y d) d < Λ d / (2 * Real.log (p : ℝ)) then
              Λ d / Real.log (N : ℝ) else 0) := by
          have hlhs : fVal t w / (2 * Real.log (p : ℝ)) = ∑ d ∈ D_w, Λ d / (2 * Real.log (p : ℝ)) := by
            simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul, hsum_Dw]
          rw [hlhs, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun d hd ↦ ?_
          have hsr_nn := stepRate_nonneg ht hN hS (hd_ok d hd).1 (d := d)
          split_ifs with hlt
          · have hle : Λ d / (2 * Real.log (p : ℝ)) ≤ Λ d / Real.log (N : ℝ) :=
              div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg hZpos h2logp_gt_Z.le
            linarith
          · push Not at hlt; linarith
        -- 5. Apply `MarkerCapacity.large_prime_balance_ineq`!
        have hfw_le_rhoZ : fVal t w ≤ (Real.log (p : ℝ) / Real.log (N : ℝ)) * Real.log (N : ℝ) := by
          rw [div_mul_cancel₀ _ hZpos.ne']
          have hwp_le : (w : ℝ) * (p : ℝ) ≤ (N : ℝ) := by
            exact_mod_cast hwp_eq.le.trans ((Nat.le_of_dvd hy_mem.1 (oddPart_dvd_self y)).trans hy_mem.2)
          have hlog := Real.log_le_log (mul_pos (by exact_mod_cast hw_pos) (by exact_mod_cast hp.1.pos)) hwp_le
          rw [Real.log_mul (by exact_mod_cast hw_pos.ne') (by exact_mod_cast hp.1.pos.ne')] at hlog
          linarith [fVal_le_log (t := t) hw_pos]
        have hbal := large_prime_balance_ineq (largePrime_rho_gt_half hN hp) hfw_le_rhoZ
        have hbal_div : fVal t w / Real.log (N : ℝ) - (Real.log (p : ℝ) / Real.log (N : ℝ) - 1 / 2) ≤
            fVal t w / (2 * Real.log (p : ℝ)) := by
          have h1 := div_le_div_of_nonneg_right hbal hZpos.le
          have hrew1 : (fVal t w - (Real.log (p : ℝ) / Real.log (N : ℝ) - 1 / 2) * Real.log (N : ℝ)) / Real.log (N : ℝ) =
              fVal t w / Real.log (N : ℝ) - (Real.log (p : ℝ) / Real.log (N : ℝ) - 1 / 2) := by
            field_simp
          have hrew2 : fVal t w / (2 * (Real.log (p : ℝ) / Real.log (N : ℝ))) / Real.log (N : ℝ) =
              fVal t w / (2 * Real.log (p : ℝ)) := by
            field_simp
          rwa [hrew1, hrew2] at h1
        rw [hsteps_eq, hpeq]
        linarith
  -- Sum over all `y ∈ S_lp` and classify EVERY credited `(y, zSign y d, d)` into `Strip.Small` (strip)
  -- or `Strip.Large` (outside strip, `q = 1` marker; `q > 1` markers have ZERO shortfall by `large_prime_q_gt1_zero_shortfall`!)!
  set AllT := S_lp.biUnion fun y ↦
    ((stepsOf y).filter (fun d ↦ stepRate t N S (zSign y d) d <
      Λ d / (2 * Real.log (largePrimeOf t N y : ℝ)))).image (fun d ↦ (y, zSign y d, d))
  have hsum_eq : ∑ y ∈ S_lp, ∑ d ∈ stepsOf y,
      (if stepRate t N S (zSign y d) d < Λ d / (2 * Real.log (largePrimeOf t N y : ℝ)) then
        Λ d / Real.log (N : ℝ) else 0) =
      ∑ q ∈ AllT, Λ q.2.2 / Real.log (N : ℝ) := by
    unfold AllT
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.sum_image (fun d₁ _ d₂ _ h ↦ (Prod.mk.inj (Prod.mk.inj h).2).2), Finset.sum_filter]
    · intro y₁ _ y₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
      intro q h1 h2
      rcases mem_image.mp h1 with ⟨d₁, _, rfl⟩
      rcases mem_image.mp h2 with ⟨d₂, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  set T_st := AllT.filter (fun q ↦ ((N - q.1 : ℕ) : ℝ) < P_val t N)
  set T_out := AllT.filter (fun q ↦ ¬ ((N - q.1 : ℕ) : ℝ) < P_val t N)
  have hT_split := (Finset.sum_filter_add_sum_filter_not AllT
    (fun q ↦ ((N - q.1 : ℕ) : ℝ) < P_val t N) (fun q ↦ Λ q.2.2 / Real.log (N : ℝ))).symm
  have huniq : ∀ U : Finset (ℕ × ℕ × ℕ), Ordinary.Unique U (fun q ↦ q.1) (fun q ↦ q.2.1) (fun q ↦ q.2.2) :=
    fun _ _ _ _ _ h1 h2 h3 ↦ Prod.ext h1 (Prod.ext h2 h3)
  -- Part 1 (`T_st`): strip LP senders (`N - y < P`, `d ≤ w < P`) → `Strip.Small`!
  have h1 : ∑ q ∈ T_st, Λ q.2.2 / Real.log (N : ℝ) ≤ C_strip_small t * Real.log (N : ℝ) := by
    refine strip_small_step_marker_sum hN T_st (fun q ↦ q.1) (fun q ↦ q.2.1) (fun q ↦ q.2.2)
      (huniq T_st) fun q hq ↦ ?_
    obtain ⟨hqA, hst_y⟩ := mem_filter.mp hq
    simp only [AllT, mem_biUnion, mem_image, mem_filter] at hqA
    rcases hqA with ⟨y, hyLP, d, ⟨hdSt, hlt⟩, rfl⟩
    obtain ⟨hyS, _, hupLP, _⟩ := mem_filter.mp hyLP
    have hy_mem := mem_Icc.mp (hS.1.1 hyS)
    have hy1 : 1 ≤ y := hy_mem.1
    have hyN : y ≤ N := hy_mem.2
    have hy_ev := hS.2 y hyS
    rcases hupLP.2 with ⟨p, hp, hpy, hry⟩
    have hpeq := largePrimeOf_eq_of hN hy_mem.1 hy_mem.2 hp hpy
    have hret_gt : hasRetainedRes t N y ∧ largePrimeOf t N y < oddPart y := by
      by_contra hno; simp only [stepsOf, if_neg hno] at hdSt; exact notMem_empty d hdSt
    simp only [stepsOf, if_pos hret_gt, hpeq, mem_filter, Nat.mem_divisors] at hdSt
    obtain ⟨⟨hdw, hw_ne0⟩, hdt, hpp⟩ := hdSt
    have hpu := largePrime_dvd_oddPart hN hp hpy
    have hwp_eq : (oddPart y / p) * p = oddPart y := Nat.div_mul_cancel hpu
    have hd_y : d ∣ y := (hdw.trans ⟨p, hwp_eq.symm⟩).trans (oddPart_dvd_self y)
    have hd_le_w : d ≤ oddPart y / p := Nat.le_of_dvd (Nat.pos_of_ne_zero hw_ne0) hdw
    have hd_lt_P : (d : ℝ) < P_val t N := by
      have hwp_le : (oddPart y / p) * p ≤ N := hwp_eq.le.trans ((Nat.le_of_dvd hy_mem.1 (oddPart_dvd_self y)).trans hy_mem.2)
      have hP2 := P_sq_gt_N_add_one hN; have hPpos := P_val_pos hN
      have h1' : ((oddPart y / p : ℕ) : ℝ) * (p : ℝ) ≤ (N : ℝ) := by exact_mod_cast hwp_le
      have h2' : (d : ℝ) ≤ ((oddPart y / p : ℕ) : ℝ) := by exact_mod_cast hd_le_w
      have hwR : (0 : ℝ) < ((oddPart y / p : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hw_ne0
      nlinarith [hp.2.1]
    have hz_eq : zSign y d = y - d := by dsimp only [zSign]; rw [if_pos hst_y]
    rw [hz_eq] at hlt ⊢
    have hlt_y : d < y := by
      have hCy2 := twoPart_ge_two_of_even hy_mem.1 hy_ev
      have : oddPart y / p ≤ oddPart y := Nat.div_le_self _ _
      have := twoPart_mul_oddPart y; nlinarith
    have hd_odd := odd_of_dvd_odd (odd_oddPart (by omega : y ≠ 0)) (hdw.trans ⟨p, hwp_eq.symm⟩)
    have hz_odd : Odd (y - d) := by
      rcases hy_ev with ⟨m, hm⟩; rcases hd_odd with ⟨k, hk⟩; exact ⟨m - k - 1, by omega⟩
    have hz_mem : y - d ∈ oddIcc N := mem_oddIcc_of (by omega) (by omega) hz_odd
    have hfree := strip_direct_not_prohibited (z := y - d) ht hN hS hyS hst_y hdt hpp (Or.inr (by omega))
    have h2logp_gt : Real.log (N : ℝ) < 2 * Real.log (p : ℝ) := by
      have := (lt_div_iff₀ hZpos).mp (largePrime_rho_gt_half hN hp); linarith
    have hlt_Z : stepRate t N S (y - d) d < Λ d / Real.log (N : ℝ) := by
      rw [hpeq] at hlt
      exact lt_of_lt_of_le hlt (div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg hZpos h2logp_gt.le)
    exact (strip_reduction_class ht hN hS hy_mem.2 hst_y hd_y hz_mem
      (Or.inr (Or.inl (by omega))) hfree hlt_Z).1 hd_lt_P.le
  -- Part 2 (`T_out`): outside-strip LP senders (`P ≤ N - y < p`) → `Strip.Large` (`lp_q1_marker_sum`)!
  have h2 : ∑ q ∈ T_out, Λ q.2.2 / Real.log (N : ℝ) ≤ C_lp_q1 t * Real.log (N : ℝ) := by
    refine lp_q1_marker_sum hN2 T_out (fun q ↦ q.1) (fun q ↦ q.2.1) (fun q ↦ q.2.2)
      (huniq T_out) fun q hq ↦ ?_
    obtain ⟨hqA, hnst_y⟩ := mem_filter.mp hq
    push Not at hnst_y
    simp only [AllT, mem_biUnion, mem_image, mem_filter] at hqA
    rcases hqA with ⟨y, hyLP, d, ⟨hdSt, hlt⟩, rfl⟩
    obtain ⟨hyS, _, hupLP, _⟩ := mem_filter.mp hyLP
    have hy_mem := mem_Icc.mp (hS.1.1 hyS)
    have hy_ev := hS.2 y hyS
    rcases hupLP.2 with ⟨p, hp, hpy, hry⟩
    have hpeq := largePrimeOf_eq_of hN hy_mem.1 hy_mem.2 hp hpy
    rw [hpeq] at hlt
    have hret_gt : hasRetainedRes t N y ∧ largePrimeOf t N y < oddPart y := by
      by_contra hno; simp only [stepsOf, if_neg hno] at hdSt; exact notMem_empty d hdSt
    simp only [stepsOf, if_pos hret_gt, hpeq, mem_filter, Nat.mem_divisors] at hdSt
    obtain ⟨⟨hdw, hw_ne0⟩, hdt, hpp⟩ := hdSt
    have hpu := largePrime_dvd_oddPart hN hp hpy
    have hwp_eq : (oddPart y / p) * p = oddPart y := Nat.div_mul_cancel hpu
    have hd_le_w : d ≤ oddPart y / p := Nat.le_of_dvd (Nat.pos_of_ne_zero hw_ne0) hdw
    have hd_lt_P : (d : ℝ) < P_val t N := by
      have hwp_le : (oddPart y / p) * p ≤ N := hwp_eq.le.trans ((Nat.le_of_dvd hy_mem.1 (oddPart_dvd_self y)).trans hy_mem.2)
      have hP2 := P_sq_gt_N_add_one hN; have hPpos := P_val_pos hN
      have h1' : ((oddPart y / p : ℕ) : ℝ) * (p : ℝ) ≤ (N : ℝ) := by exact_mod_cast hwp_le
      have h2' : (d : ℝ) ≤ ((oddPart y / p : ℕ) : ℝ) := by exact_mod_cast hd_le_w
      have hwR : (0 : ℝ) < ((oddPart y / p : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hw_ne0
      nlinarith [hp.2.1]
    have hlt_y : d < y := by
      have hCy2 := twoPart_ge_two_of_even hy_mem.1 hy_ev
      have : oddPart y / p ≤ oddPart y := Nat.div_le_self _ _
      have := twoPart_mul_oddPart y; nlinarith
    have hd_lt_r : d < N - y := by exact_mod_cast lt_of_lt_of_le hd_lt_P hnst_y
    -- `z = zSign y d` is UNPROHIBITED (`upperLP_at_most_one_prohibited`) and `z ∈ oddIcc N`!
    set z := zSign y d
    have hz_info : (y = z + d ∨ z = y + d) ∧ z ∈ oddIcc N ∧ ¬ isProhibitedStep t N S z d := by
      have hd_odd := odd_of_dvd_odd (odd_oddPart (by omega : y ≠ 0)) (hdw.trans ⟨p, hwp_eq.symm⟩)
      have hnot_both := upperLP_at_most_one_prohibited ht hN hS hyS hp hpy hry hdt hpp hdw hlt_y
      have hzm_odd : Odd (y - d) := by
        rcases hy_ev with ⟨m, hm⟩; rcases hd_odd with ⟨k, hk⟩; exact ⟨m - k - 1, by omega⟩
      have hzp_odd : Odd (y + d) := by
        rcases hy_ev with ⟨m, hm⟩; rcases hd_odd with ⟨k, hk⟩; exact ⟨m + k, by omega⟩
      simp only [z, zSign, if_neg (not_lt.mpr hnst_y)]
      by_cases hfm : ¬ isProhibitedStep t N S (y - d) d
      · rw [if_pos hfm]; exact ⟨Or.inl (by omega), mem_oddIcc_of (by omega) (by omega) hzm_odd, hfm⟩
      · rw [if_neg hfm]; push Not at hfm
        exact ⟨Or.inr rfl, mem_oddIcc_of (by omega) (by omega) hzp_odd, fun hfp ↦ hnot_both ⟨hfm, hfp⟩⟩
    obtain ⟨hyz, hz_mem, hfree⟩ := hz_info
    exact upperLP_outside_strip_large ht hN hS hy_mem.2 hp hry hd_lt_P hyz hz_mem hfree hlt
  have hpt_sum := Finset.sum_le_sum hpt
  unfold C_lp_tot
  linarith

end Erdos635
