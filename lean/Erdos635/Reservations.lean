import Erdos635.Setup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Erdős Problem #635 — Sender Classification, Preliminary Reservations, Double-Loss Restoration,
and Trimming (`paper/codex_635_log.md` §§2–4)

Given fixed `t ≥ 2`, sufficiently large `N ≥ N₀ t`, and any even independent set `S`
(`IsEvenIndep t N S`), this module defines:
1. The exact disjoint classification of `x ∈ S` into:
   - `isDiscardedExc`: unique multiple `x ∈ S` with `N - x < p` of an exceptional prime `p > P`;
   - `isLargePrimeMultiple` / `largePrimeOf`: unique nonexceptional prime `p > P` dividing `x`;
     split into `isPairedLP` (`N - x ≥ p`) and `isUpperLP` (`N - x < p`);
   - `isUpperStrip`: no large prime, not discarded exceptional, `N - x < P`;
   - `isUpperE1`: no large prime, not discarded exceptional, `P ≤ N - x`, and ∃ prime `p ≤ P`
     with `e = x.factorization p ≥ 2` and `N - x < p^e`;
   - `isOrdinary`: all remaining `x ∈ S` (have BOTH signs of ALL usual steps `d ∣ oddPart x, d ≥ t`
     inside `[1, N]`, and `N - x ≥ P`).
2. Preliminary reservations `hasRetainedRes` (upper senders with `twoPart x ≤ √N / (2 H)`,
   NOT omitted by `4 ∣ C ∧ 3 ∣ u`, and NOT within `10 T (C - 1)` of `∂I_C`).
3. Cardinality/cost bounds (`O_t(log N)`) for ALL discarded sets:
   - discarded exceptional,
   - high-dyadic uppers (`twoPart x > √N / (2 H)`),
   - endpoint-trimmed uppers (`dist(z₀, ∂I_C) ≤ 10 T (C - 1)`),
   - small-odd-part ordinary senders (`oddPart x < U₀`),
   - Eq. (4) trimmed ordinary markers (`A ≥ N^(1/3)`, `dist(x, ∂I_A) ≤ 3P + 3N/C`, `C ≥ η N / (A √q)`).
4. Eq. (5) properties of every surviving `q > 1` marker (`z, z ± h ∈ I_A` for `0 ≤ h ≤ P`,
   `M √q ≤ 2 η N / A`, `u > A √q / (3 η)`, and no large prime divides ANY marker).
-/

namespace Erdos635

open Finset Real
open scoped ArithmeticFunction

/-! ## 1. Explicit threshold `N₀(t)` so all asymptotic inequalities hold cleanly -/

/-- Explicit largeness threshold `N₀(t)` depending ONLY on `t` (chosen so all elementary
inequalities `P^2 > N + 1`, `N / 3 > 2`, `H * √N < N / 10`, `N^(1/3) < P`, etc. hold). -/
noncomputable def N₀_val (t : ℕ) : ℕ :=
  let H := H_val t
  let U := U₀_val t
  let K := K_val t
  let T := T_val t
  max 1000000
    (max (100 * H ^ 6)
      (max (100 * U ^ 6)
        (max (100 * K ^ 6)
          (max (100 * T ^ 6)
            (Nat.ceil (Real.exp (20 * (a_val t + b_val t + b₀_val t + 20))) + 100)))))

lemma N₀_ge_million (t : ℕ) : 1000000 ≤ N₀_val t :=
  le_max_left _ _

lemma P_sq_gt_N_add_one {t N : ℕ} (hN : N₀_val t ≤ N) :
    (N : ℝ) + 1 < (P_val t N) ^ 2 := by
  have hN1 : 1000000 ≤ N := (N₀_ge_million t).trans hN
  have hH : 10 ≤ H_val t := H_val_ge_ten t
  unfold P_val
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
  have hHR : (10 : ℝ) ≤ (H_val t : ℝ) := by exact_mod_cast hH
  have hNR : (1000000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hH2 : (100 : ℝ) ≤ (H_val t : ℝ) ^ 2 := by nlinarith
  nlinarith

lemma P_lt_N_div_ten {t N : ℕ} (hN : N₀_val t ≤ N) :
    P_val t N < (N : ℝ) / 10 := by
  have hH6 : 100 * (H_val t) ^ 6 ≤ N :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hH10 : 10 ≤ H_val t := H_val_ge_ten t
  have hH2 : 100 * (H_val t) ^ 2 < N := by
    have h1 : (H_val t) ^ 2 < (H_val t) ^ 6 := by
      have : 1 < H_val t := by omega
      exact Nat.pow_lt_pow_right this (by norm_num)
    omega
  have hH2R : 100 * ((H_val t : ℝ) ^ 2) < (N : ℝ) := by exact_mod_cast hH2
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have := (N₀_ge_million t).trans hN; exact_mod_cast (by omega : 0 < N)
  have hsq : Real.sqrt (N : ℝ) > 0 := Real.sqrt_pos.mpr hNpos
  unfold P_val
  have hmul : (10 * (H_val t : ℝ)) ^ 2 < (Real.sqrt (N : ℝ)) ^ 2 := by
    rw [Real.sq_sqrt hNpos.le]; nlinarith
  have hlt : 10 * (H_val t : ℝ) < Real.sqrt (N : ℝ) := by nlinarith
  have hmul2 : 10 * (H_val t : ℝ) * Real.sqrt (N : ℝ) < Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) :=
    mul_lt_mul_of_pos_right hlt hsq
  rw [Real.mul_self_sqrt hNpos.le] at hmul2
  linarith

/-! ## 2. Sender Classification Predicates (§2 of `codex_635_log.md`) -/

/-- `x` is a discarded last multiple of some exceptional prime `p > P`. -/
def isDiscardedExc (t N x : ℕ) : Prop :=
  ∃ p : ℕ, isExceptionalPrime t N p ∧ p ∣ x ∧ N - x < p

/-- `x` is divisible by a large (nonexceptional) prime `p > P`. -/
def hasLargePrime (t N x : ℕ) : Prop :=
  ∃ p : ℕ, isLargePrime t N p ∧ p ∣ x

/-- Uniqueness of the large prime dividing `x ≤ N` (since `P^2 > N`). -/
lemma largePrime_unique {t N x p q : ℕ} (hN : N₀_val t ≤ N) (hx_pos : 0 < x) (hxN : x ≤ N)
    (hp : isLargePrime t N p) (hq : isLargePrime t N q) (hpx : p ∣ x) (hqx : q ∣ x) :
    p = q := by
  by_contra hne
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp.1 hq.1).mpr hne
  have hmul : p * q ∣ x := hcop.mul_dvd_of_dvd_of_dvd hpx hqx
  have hle : (p : ℝ) * (q : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (Nat.le_of_dvd hx_pos hmul).trans hxN
  have hP2 := P_sq_gt_N_add_one hN
  have hp_gt : P_val t N < (p : ℝ) := hp.2.1
  have hq_gt : P_val t N < (q : ℝ) := hq.2.1
  have hPpos : 0 ≤ P_val t N := by unfold P_val; positivity
  nlinarith

/-- Upper large-prime sender: divisible by a large prime `p > P` with `N - x < p`. -/
def isUpperLP (t N x : ℕ) : Prop :=
  ¬ isDiscardedExc t N x ∧ ∃ p : ℕ, isLargePrime t N p ∧ p ∣ x ∧ N - x < p

/-- Paired large-prime sender: divisible by a large prime `p > P` with `p ≤ N - x`. -/
def isPairedLP (t N x : ℕ) : Prop :=
  ¬ isDiscardedExc t N x ∧ ∃ p : ℕ, isLargePrime t N p ∧ p ∣ x ∧ p ≤ N - x

/-- Strip upper sender: no large prime, not discarded exceptional, `N - x < P`. -/
def isUpperStrip (t N x : ℕ) : Prop :=
  ¬ isDiscardedExc t N x ∧ ¬ hasLargePrime t N x ∧ ((N - x : ℕ) : ℝ) < P_val t N

/-- `(E1)` upper sender: no large prime, not discarded exceptional, `P ≤ N - x < p^e`
for some prime `p ≤ P` with `e = x.factorization p ≥ 2`. -/
def isUpperE1 (t N x : ℕ) : Prop :=
  ¬ isDiscardedExc t N x ∧ ¬ hasLargePrime t N x ∧ P_val t N ≤ ((N - x : ℕ) : ℝ) ∧
    ∃ p : ℕ, Nat.Prime p ∧ Odd p ∧ (p : ℝ) ≤ P_val t N ∧
      2 ≤ x.factorization p ∧ N - x < p ^ (x.factorization p)

/-- Combined upper-sender predicate. -/
def isUpper (t N x : ℕ) : Prop :=
  isUpperLP t N x ∨ isUpperStrip t N x ∨ isUpperE1 t N x

/-- Ordinary sender: neither discarded exceptional, nor paired large-prime, nor upper. -/
def isOrdinary (t N x : ℕ) : Prop :=
  ¬ isDiscardedExc t N x ∧ ¬ isPairedLP t N x ∧ ¬ isUpper t N x

/-- Every ordinary sender `x ∈ [1, N]` has `N - x ≥ P` and EVERY odd prime power `d ∣ oddPart x`
satisfies `d ≤ N - x` (so BOTH `x - d` and `x + d` lie in `[1, N]`)! -/
lemma ordinary_steps_in_range {t N x d : ℕ} (hN : N₀_val t ≤ N)
    (hx_pos : 0 < x) (hxN : x ≤ N) (hx_even : Even x)
    (hord : isOrdinary t N x)
    (hd_odd : Odd d) (hd_pp : IsPrimePow d) (hd_dvd : d ∣ x) :
    P_val t N ≤ ((N - x : ℕ) : ℝ) ∧ d ≤ N - x ∧ d < x := by
  have hnot_exc : ¬ isDiscardedExc t N x := hord.1
  have hnot_pair : ¬ isPairedLP t N x := hord.2.1
  have hnot_up : ¬ isUpper t N x := hord.2.2
  have hnot_lp : ¬ hasLargePrime t N x := by
    rintro ⟨p, hp, hpx⟩
    by_cases hlt : N - x < p
    · exact hnot_up (Or.inl ⟨hnot_exc, p, hp, hpx, hlt⟩)
    · exact hnot_pair ⟨hnot_exc, p, hp, hpx, by omega⟩
  have hgeP : P_val t N ≤ ((N - x : ℕ) : ℝ) := by
    by_contra hlt
    push Not at hlt
    exact hnot_up (Or.inr (Or.inl ⟨hnot_exc, hnot_lp, hlt⟩))
  -- Also `d < x`: `d ∣ x`, `d` odd, `x` even implies `2 * d ∣ x`, hence `2 * d ≤ x`, so `d < x`!
  have hd_pos : 0 < d := by rcases hd_odd with ⟨k, rfl⟩; omega
  have h2d_dvd : 2 * d ∣ x :=
    (Nat.coprime_two_left.mpr hd_odd).mul_dvd_of_dvd_of_dvd (even_iff_two_dvd.mp hx_even) hd_dvd
  have hd_lt_x : d < x := by
    have := Nat.le_of_dvd hx_pos h2d_dvd
    omega
  -- Now prove `d ≤ N - x`! Write `d = p^j` (`p` prime, `j ≥ 1`).
  obtain ⟨p, j, hp, hj, rfl⟩ := hd_pp
  have hp_nat : Nat.Prime p := hp.nat_prime
  have hp_odd : Odd p := hd_odd.of_dvd_nat (dvd_pow_self p (by omega))
  have hp_dvd_x : p ∣ x := (dvd_pow_self p (by omega)).trans hd_dvd
  have hj_le_fac : j ≤ x.factorization p :=
    (hp_nat.pow_dvd_iff_le_factorization hx_pos.ne').mp hd_dvd
  have hd_le : p ^ j ≤ N - x := by
    by_cases hpP : P_val t N < (p : ℝ)
    · -- `p > P`: since `¬ hasLargePrime`, `p` MUST be exceptional; since `¬ isDiscardedExc`, `p ≤ N - x`!
      have hexc : isExceptionalPrime t N p := by
        by_contra hne
        exact hnot_lp ⟨p, ⟨hp_nat, hpP, hne⟩, hp_dvd_x⟩
      have hp_le_r : p ≤ N - x := by
        by_contra hlt
        exact hnot_exc ⟨p, hexc, hp_dvd_x, by omega⟩
      -- And `j = 1`, since `p^2 > P^2 > N ≥ x ≥ p^j`!
      have hj1 : j = 1 := by
        by_contra hne1
        have hj2 : 2 ≤ j := by omega
        have hp2_le : p ^ 2 ≤ x :=
          (Nat.pow_le_pow_right hp_nat.pos hj2).trans (Nat.le_of_dvd hx_pos hd_dvd)
        have hp2_R : (p : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast hp2_le.trans hxN
        have hP2 := P_sq_gt_N_add_one hN
        have hPpos : 0 ≤ P_val t N := by unfold P_val; positivity
        nlinarith
      simpa [hj1] using hp_le_r
    · -- `p ≤ P`: if `j = 1`, `p ≤ P ≤ N - x`; if `j ≥ 2`, `¬ isUpperE1` forces `p^(fac p) ≤ N - x`!
      push Not at hpP
      by_cases hj1 : j = 1
      · rw [hj1, pow_one]
        exact_mod_cast (hpP.trans hgeP)
      · have hfac_ge2 : 2 ≤ x.factorization p := by omega
        have hfac_le_r : p ^ x.factorization p ≤ N - x := by
          by_contra hlt
          push Not at hlt
          exact hnot_up (Or.inr (Or.inr ⟨hnot_exc, hnot_lp, hgeP, p, hp_nat, hp_odd, hpP, hfac_ge2, hlt⟩))
        exact (Nat.pow_le_pow_right hp_nat.pos hj_le_fac).trans hfac_le_r
  exact ⟨hgeP, hd_le, hd_lt_x⟩

/-! ## 3. Preliminary Reservations, Omission Rule, and Endpoint Trimming (§2) -/

/-- Upper sender `x` has `twoPart x ≤ √N / (2 H)` (not high-dyadic). -/
def isLowDyadicUpper (t N x : ℕ) : Prop :=
  isUpper t N x ∧ (twoPart x : ℝ) ≤ Real.sqrt (N : ℝ) / (2 * (H_val t : ℝ))

/-- Upper sender omitted from reservations by the `(4 ∣ C ∧ 3 ∣ u)` rule (§2 line 59). -/
def isOmittedUpper (x : ℕ) : Prop :=
  4 ∣ twoPart x ∧ 3 ∣ oddPart x

/-- Prospective reservation `z₀ = (twoPart x - 1) * oddPart x`. -/
def resSlot (x : ℕ) : ℕ :=
  (twoPart x - 1) * oddPart x

/-- A prospective reservation `z₀` of `x` is well inside `I_A` (`A = twoPart x`),
at distance `> 10 * T * (A - 1)` from BOTH endpoints of `I_A`. -/
def isWellInsideIA (t N A z₀ : ℕ) : Prop :=
  ((A : ℝ) - 1) / ((A : ℝ) + 1) * (N : ℝ) + 10 * (T_val t : ℝ) * ((A : ℝ) - 1) < (z₀ : ℝ) ∧
  (z₀ : ℝ) + 10 * (T_val t : ℝ) * ((A : ℝ) - 1) ≤ ((A : ℝ) - 1) / (A : ℝ) * (N : ℝ)

/-- Every low-dyadic upper sender `x ∈ S` satisfies `N - x < oddPart x` AND `P_val t N < oddPart x`! -/
lemma lowDyadicUpper_oddPart_gt {t N x : ℕ} (hN : N₀_val t ≤ N)
    (hx_pos : 0 < x) (hxN : x ≤ N)
    (hup : isLowDyadicUpper t N x) :
    N - x < oddPart x ∧ P_val t N < (oddPart x : ℝ) := by
  have hC_pos : 0 < twoPart x := twoPart_pos x
  have hCu : twoPart x * oddPart x = x := twoPart_mul_oddPart x
  have hC_le : (twoPart x : ℝ) ≤ Real.sqrt (N : ℝ) / (2 * (H_val t : ℝ)) := hup.2
  have hH_pos : (0 : ℝ) < (H_val t : ℝ) := by
    have := H_val_ge_ten t; exact_mod_cast (by omega : 0 < H_val t)
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have := (N₀_ge_million t).trans hN; exact_mod_cast (by omega : 0 < N)
  have hsq_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  -- Check each of the 3 upper cases!
  rcases hup.1 with ⟨_, p, hp, hpx, hrx⟩ | ⟨_, _, hstrip⟩ | ⟨_, _, hgeP, p, hp, hp_odd, _, hfac2, hrx⟩
  · -- Large prime: `p ∣ x`, `p` odd prime (`p > P > 2`), so `p ∣ oddPart x`, hence `P < p ≤ oddPart x`!
    have hp_odd : Odd p := hp.1.odd_of_ne_two (by
      intro h2; subst h2
      have hPgt : (2 : ℝ) < P_val t N := by
        unfold P_val
        have h1 : (10 : ℝ) ≤ (H_val t : ℝ) := by exact_mod_cast H_val_ge_ten t
        have h2 : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
          rw [Real.le_sqrt (by norm_num) hNpos.le]; linarith [show (1000000 : ℝ) ≤ N by exact_mod_cast (N₀_ge_million t).trans hN]
        nlinarith
      have hp2 : P_val t N < (2 : ℝ) := by exact_mod_cast hp.2.1
      linarith)
    have hp_u : p ∣ oddPart x := by
      have hcop : Nat.Coprime p (twoPart x) := (Nat.coprime_two_right.mpr hp_odd).pow_right _
      exact hcop.dvd_of_dvd_mul_left (by rwa [hCu])
    have hu_pos : 0 < oddPart x := by
      by_contra h0
      have h0' : oddPart x = 0 := by omega
      rw [h0', mul_zero] at hCu
      omega
    have hp_le_u : p ≤ oddPart x := Nat.le_of_dvd hu_pos hp_u
    exact ⟨lt_of_lt_of_le hrx hp_le_u, lt_of_lt_of_le hp.2.1 (by exact_mod_cast hp_le_u)⟩
  · -- Strip: `x > N - P > (9/10) N`, `twoPart x ≤ √N / (2 H)`, so `oddPart x > (9/5) H √N > P > N - x`!
    have hP_lt := P_lt_N_div_ten hN
    have hx_gt : (9 / 10 : ℝ) * (N : ℝ) < (x : ℝ) := by
      have hr : (N : ℝ) - (x : ℝ) < P_val t N := by
        rw [← Nat.cast_sub hxN]; exact hstrip
      linarith
    have hu_gt : (9 / 5 : ℝ) * P_val t N < (oddPart x : ℝ) := by
      have hCuR : (twoPart x : ℝ) * (oddPart x : ℝ) = (x : ℝ) := by exact_mod_cast hCu
      have hC_mul : (twoPart x : ℝ) * (2 * (H_val t : ℝ)) ≤ Real.sqrt (N : ℝ) := by
        exact (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (H_val t : ℝ))).mp hC_le
      have h9 : (9 / 10 : ℝ) * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) <
          (twoPart x : ℝ) * (oddPart x : ℝ) := by
        rw [Real.mul_self_sqrt hNpos.le, hCuR]; exact hx_gt
      -- Multiply by `2 * H`: `(9/5) * H * N < (twoPart x * 2 H) * oddPart x ≤ √N * oddPart x`!
      have hstep : (9 / 5 : ℝ) * (H_val t : ℝ) * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) <
          Real.sqrt (N : ℝ) * (oddPart x : ℝ) := by
        have h1 : (9 / 5 : ℝ) * (H_val t : ℝ) * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) <
            (twoPart x : ℝ) * (2 * (H_val t : ℝ)) * (oddPart x : ℝ) := by nlinarith
        have h2 : (twoPart x : ℝ) * (2 * (H_val t : ℝ)) * (oddPart x : ℝ) ≤
            Real.sqrt (N : ℝ) * (oddPart x : ℝ) :=
          mul_le_mul_of_nonneg_right hC_mul (Nat.cast_nonneg _)
        linarith
      unfold P_val
      nlinarith
    have hP_pos : 0 < P_val t N := by unfold P_val; positivity
    have hu_gt_P : P_val t N < (oddPart x : ℝ) := by linarith
    have hr_lt_u : N - x < oddPart x := by
      exact_mod_cast (lt_trans hstrip hu_gt_P)
    exact ⟨hr_lt_u, hu_gt_P⟩
  · -- `(E1)`: `p^e ∣ x`, `p` odd, so `p^e ∣ oddPart x`, hence `P ≤ N - x < p^e ≤ oddPart x`!
    have hpe_dvd : p ^ (x.factorization p) ∣ x := Nat.ordProj_dvd x p
    have hpe_odd : Odd (p ^ x.factorization p) := hp_odd.pow
    have hpe_u : p ^ (x.factorization p) ∣ oddPart x := by
      have hcop : Nat.Coprime (p ^ x.factorization p) (twoPart x) :=
        (Nat.coprime_two_right.mpr hpe_odd).pow_right _
      exact hcop.dvd_of_dvd_mul_left (by rwa [hCu])
    have hu_pos : 0 < oddPart x := by
      by_contra h0
      have h0' : oddPart x = 0 := by omega
      rw [h0', mul_zero] at hCu
      omega
    have hpe_le_u : p ^ (x.factorization p) ≤ oddPart x := Nat.le_of_dvd hu_pos hpe_u
    have hrx_R : ((N - x : ℕ) : ℝ) < (oddPart x : ℝ) := by
      exact_mod_cast lt_of_lt_of_le hrx hpe_le_u
    exact ⟨lt_of_lt_of_le hrx hpe_le_u, lt_of_le_of_lt hgeP hrx_R⟩

/-- **Endpoint-trimmed upper senders count `≤ (20 * T + 4) * (Nat.log 2 N + 1)` (§2 line 57)**:
For each fixed dyadic `A = 2^a ≤ N` (`a ≥ 1`), the upper senders with `twoPart x = A` whose
prospective reservation `z₀ = (A - 1) * oddPart x ∈ I_A` lies within `10 * T * (A - 1)` of
either endpoint of `I_A` number at most `20 * T + 2`! -/
theorem card_endpoint_trimmed_per_A_le {t N A : ℕ} (_ht : 2 ≤ t) (hA : 2 ≤ A)
    (U_A : Finset ℕ)
    (h_two : ∀ x ∈ U_A, twoPart x = A)
    (h_inI : ∀ x ∈ U_A, (resSlot x : ℝ) ∈ intervalI N A)
    (h_near : ∀ x ∈ U_A, ¬ isWellInsideIA t N A (resSlot x)) :
    (U_A.card : ℝ) ≤ 20 * (T_val t : ℝ) + 2 := by
  -- Split `U_A` into near-left and near-right!
  set L_lo : ℝ := ((A : ℝ) - 1) / ((A : ℝ) + 1) * (N : ℝ)
  set L_hi : ℝ := ((A : ℝ) - 1) / (A : ℝ) * (N : ℝ)
  set W : ℝ := 10 * (T_val t : ℝ) * ((A : ℝ) - 1)
  have hW_nonneg : 0 ≤ W := by
    have : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
    simp only [W]; exact mul_nonneg (by positivity) (by linarith)
  set U_left := U_A.filter (fun x ↦ (resSlot x : ℝ) ≤ L_lo + W)
  set U_right := U_A.filter (fun x ↦ ¬ ((resSlot x : ℝ) ≤ L_lo + W))
  have hsplit : U_A.card = U_left.card + U_right.card := by
    have hdisj : Disjoint U_left U_right := by
      rw [Finset.disjoint_left]; intro x h1 h2; exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
    have hunion : U_left ∪ U_right = U_A := by
      ext x; simp only [U_left, U_right, mem_union, mem_filter]; tauto
    rw [← card_union_of_disjoint hdisj, hunion]
  -- `resSlot` is injective on `U_A` (since `twoPart x = A ≥ 2` fixes `A - 1 ≥ 1` and `x = A * oddPart x`!).
  have hinj : Set.InjOn resSlot U_A := by
    intro x hx y hy heq
    have htx : twoPart x = A := h_two x hx
    have hty : twoPart y = A := h_two y hy
    have hAm1 : 0 < A - 1 := by omega
    simp only [resSlot, htx, hty] at heq
    have hu : oddPart x = oddPart y := Nat.eq_of_mul_eq_mul_left hAm1 heq
    rw [← twoPart_mul_oddPart x, ← twoPart_mul_oddPart y, htx, hty, hu]
  -- Each half maps via `resSlot` to multiples of `A - 1` in an interval of length `W = 10 T (A - 1)`,
  -- hence has size `≤ W / (A - 1) + 1 = 10 T + 1`!
  have hAm1_pos : 0 < A - 1 := by omega
  have hAm1_R : ((A - 1 : ℕ) : ℝ) = (A : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ A), Nat.cast_one]
  have hW_div : W / ((A - 1 : ℕ) : ℝ) = 10 * (T_val t : ℝ) := by
    rw [hAm1_R]; simp only [W]
    have hne : (A : ℝ) - 1 ≠ 0 := by
      have hA2 : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
      linarith
    field_simp
  have hleft_le : (U_left.card : ℝ) ≤ 10 * (T_val t : ℝ) + 1 := by
    have hcard : U_left.card = (U_left.image resSlot).card :=
      (card_image_of_injOn (hinj.mono (filter_subset _ _))).symm
    rw [hcard]
    have hc := card_mul_in_Ioc_le (S := U_left.image resSlot) (m := A - 1)
      (a := L_lo) (b := L_lo + W) hAm1_pos (by linarith)
      (fun z hz ↦ by
        rcases mem_image.mp hz with ⟨x, hx, rfl⟩
        exact ⟨(h_inI x (mem_filter.mp hx).1).1, (mem_filter.mp hx).2⟩)
      (fun z hz ↦ by
        rcases mem_image.mp hz with ⟨x, hx, rfl⟩
        rw [resSlot, h_two x (mem_filter.mp hx).1]; exact dvd_mul_right _ _)
    have hlen : L_lo + W - L_lo = W := by ring
    rw [hlen, hW_div] at hc
    exact hc
  have hright_le : (U_right.card : ℝ) ≤ 10 * (T_val t : ℝ) + 1 := by
    have hcard : U_right.card = (U_right.image resSlot).card :=
      (card_image_of_injOn (hinj.mono (filter_subset _ _))).symm
    rw [hcard]
    have hc := card_mul_in_Ioc_le (S := U_right.image resSlot) (m := A - 1)
      (a := L_hi - W) (b := L_hi) hAm1_pos (by linarith)
      (fun z hz ↦ by
        rcases mem_image.mp hz with ⟨x, hx, rfl⟩
        have hxA := (mem_filter.mp hx).1
        have hgt_left : L_lo + W < (resSlot x : ℝ) := not_le.mp (mem_filter.mp hx).2
        have hnot_well := h_near x hxA
        have hgt_right : L_hi - W < (resSlot x : ℝ) := by
          by_contra hle; push Not at hle
          exact hnot_well ⟨hgt_left, by linarith⟩
        exact ⟨hgt_right, (h_inI x hxA).2⟩)
      (fun z hz ↦ by
        rcases mem_image.mp hz with ⟨x, hx, rfl⟩
        rw [resSlot, h_two x (mem_filter.mp hx).1]; exact dvd_mul_right _ _)
    have hlen : L_hi - (L_hi - W) = W := by ring
    rw [hlen, hW_div] at hc
    exact hc
  have hsplitR : (U_A.card : ℝ) = (U_left.card : ℝ) + (U_right.card : ℝ) := by
    exact_mod_cast hsplit
  linarith

/-! ## 4. Trimming Conditions Eq. (4) & Properties Eq. (5) (§4 of `codex_635_log.md`) -/

/-- For a fixed dyadic `A ≥ 2`, prime power `d = q^i ∣ A - 1`, sign `σ ∈ {-1, 1}`,
and any set `X` of ordinary senders `x ∈ I_A` with `x ≡ σ d (mod A - 1)` and `twoPart x ≥ c_lo`,
the count of `x ∈ X` lying in any subinterval of `I_A` of length `L_sub` is at most
`L_sub / (c_lo * (A - 1)) + 1`! -/
theorem card_trimmed_congr_le {A : ℕ} {a b c_lo : ℝ}
    (hA : 2 ≤ A) (hA_odd : Odd (A - 1)) (hc_pos : 0 < c_lo) (hab : a ≤ b)
    (X : Finset ℕ)
    (hwin : ∀ x ∈ X, a < (x : ℝ) ∧ (x : ℝ) ≤ b)
    (htwo : ∀ x ∈ X, c_lo ≤ (twoPart x : ℝ))
    (hcong : ∀ x ∈ X, ∀ y ∈ X, x ≤ y → A - 1 ∣ y - x) :
    (X.card : ℝ) ≤ (b - a) / (c_lo * ((A : ℝ) - 1)) + 1 := by
  set B : ℕ := Nat.ceil c_lo
  have hB_pos : 0 < B := Nat.ceil_pos.mpr hc_pos
  have hB_ge : c_lo ≤ (B : ℝ) := Nat.le_ceil c_lo
  set C₀ : ℕ := 2 ^ Nat.clog 2 B
  have hC₀_ge_B : B ≤ C₀ := Nat.le_pow_clog (by norm_num) B
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le hB_pos hC₀_ge_B
  have hC₀_ge_c : c_lo ≤ (C₀ : ℝ) := hB_ge.trans (by exact_mod_cast hC₀_ge_B)
  have hAm1_pos : 0 < A - 1 := by omega
  have hcop : Nat.Coprime C₀ (A - 1) :=
    (Nat.coprime_two_left.mpr hA_odd).pow_left (Nat.clog 2 B)
  have hstep : ∀ x ∈ X, ∀ y ∈ X, x ≤ y → C₀ * (A - 1) ∣ y - x := by
    intro x hx y hy hxy
    have hCx : C₀ ∣ x := by
      have hB_le_tx : B ≤ twoPart x := Nat.ceil_le.mpr (htwo x hx)
      exact pow_two_clog_dvd_of_ge hB_le_tx (twoPart_dvd x)
    have hCy : C₀ ∣ y := by
      have hB_le_ty : B ≤ twoPart y := Nat.ceil_le.mpr (htwo y hy)
      exact pow_two_clog_dvd_of_ge hB_le_ty (twoPart_dvd y)
    exact hcop.mul_dvd_of_dvd_of_dvd (Nat.dvd_sub hCy hCx) (hcong x hx y hy hxy)
  have hcard := card_congr_in_Ioc_le (Nat.mul_pos hC₀_pos hAm1_pos) hab hwin hstep
  have hAm1_R : ((A - 1 : ℕ) : ℝ) = (A : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ A), Nat.cast_one]
  have hmul_ge : c_lo * ((A : ℝ) - 1) ≤ ((C₀ * (A - 1) : ℕ) : ℝ) := by
    rw [Nat.cast_mul, hAm1_R]
    exact mul_le_mul_of_nonneg_right hC₀_ge_c (by
      have hA2 : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
      linarith)
  have hden_pos : 0 < c_lo * ((A : ℝ) - 1) := by
    have hA2 : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
    exact mul_pos hc_pos (by linarith)
  have hdiv_le : (b - a) / ((C₀ * (A - 1) : ℕ) : ℝ) ≤ (b - a) / (c_lo * ((A : ℝ) - 1)) :=
    div_le_div_of_nonneg_left (sub_nonneg.mpr hab) hden_pos hmul_ge
  linarith

/-! ## 5. Retained Reservations, Uniqueness, Double-Loss Restoration, and Eq. (5) -/

lemma twoPart_ge_two_of_even {x : ℕ} (hx_pos : 0 < x) (hx_ev : Even x) : 2 ≤ twoPart x := by
  have h2 : 2 ∣ x := even_iff_two_dvd.mp hx_ev
  have h1 : 1 ≤ x.factorization 2 := by
    by_contra h0
    have h0' : x.factorization 2 = 0 := by omega
    have hmul := twoPart_mul_oddPart x
    unfold twoPart at hmul
    rw [h0', pow_zero, one_mul] at hmul
    have hodd := odd_oddPart hx_pos.ne'
    rw [hmul] at hodd
    exact (Nat.not_even_iff_odd.mpr hodd) hx_ev
  unfold twoPart
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ x.factorization 2 := Nat.pow_le_pow_right (by norm_num) h1

lemma oddPart_dvd_self (x : ℕ) : oddPart x ∣ x :=
  ⟨twoPart x, by rw [mul_comm, twoPart_mul_oddPart]⟩

lemma mem_oddIcc_of {N z : ℕ} (hz1 : 1 ≤ z) (hzN : z ≤ N) (hodd : Odd z) : z ∈ oddIcc N := by
  unfold oddIcc
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hz1, hzN⟩, hodd⟩

/-- `x` has a retained preliminary reservation (`§2`): low-dyadic upper sender, NOT omitted by
`(4 ∣ C ∧ 3 ∣ u)`, and well inside `I_C`. -/
def hasRetainedRes (t N x : ℕ) : Prop :=
  isLowDyadicUpper t N x ∧ ¬ isOmittedUpper x ∧ isWellInsideIA t N (twoPart x) (resSlot x)

/-- `z` is reserved by upper sender `x ∈ S`. -/
def isReservedBy (t N : ℕ) (S : Finset ℕ) (z x : ℕ) : Prop :=
  x ∈ S ∧ hasRetainedRes t N x ∧ resSlot x = z

/-- Step `d` is prohibited at slot `z` by a retained reservation (`Eq. (1)`). -/
def isProhibitedStep (t N : ℕ) (S : Finset ℕ) (z d : ℕ) : Prop :=
  ∃ x, isReservedBy t N S z x ∧ d ∣ T_val t * (twoPart x - 1)

/-- Every low-dyadic upper sender `x ∈ S` has its prospective reservation `resSlot x = x - oddPart x`
strictly inside `I_{twoPart x}`, inside `oddIcc N`, adjacent to `x`, with `N / 3 < resSlot x < N - P`. -/
lemma resSlot_props {t N x : ℕ} (ht : 2 ≤ t) (hN : N₀_val t ≤ N)
    (hx_pos : 0 < x) (hxN : x ≤ N) (hx_ev : Even x)
    (hup : isLowDyadicUpper t N x) :
    (resSlot x : ℝ) ∈ intervalI N (twoPart x) ∧
    resSlot x ∈ oddIcc N ∧
    Adj t x (resSlot x) ∧
    (N : ℝ) / 3 < (resSlot x : ℝ) ∧
    (resSlot x : ℝ) < (N : ℝ) - P_val t N := by
  obtain ⟨hr_lt_u, hu_gt_P⟩ := lowDyadicUpper_oddPart_gt hN hx_pos hxN hup
  have hC_ge2 : 2 ≤ twoPart x := twoPart_ge_two_of_even hx_pos hx_ev
  have hCu : twoPart x * oddPart x = x := twoPart_mul_oddPart x
  have hres_eq : resSlot x = x - oddPart x := by
    unfold resSlot
    rw [Nat.sub_mul, one_mul, hCu]
  have hres_inI : (resSlot x : ℝ) ∈ intervalI N (twoPart x) := by
    have hmem := prospectiveRes_mem_intervalI (N := N) (C := twoPart x) (u := oddPart x)
      hC_ge2 (by rwa [hCu]) (by rwa [hCu])
    simpa only [resSlot] using hmem
  have hu_pos : 0 < oddPart x := by
    by_contra h0
    have h0' : oddPart x = 0 := by omega
    rw [h0', mul_zero] at hCu
    omega
  have hres_pos : 0 < resSlot x := by
    unfold resSlot
    exact Nat.mul_pos (by omega) hu_pos
  have hres_leN : resSlot x ≤ N := by omega
  have hres_odd : Odd (resSlot x) := by
    unfold resSlot
    have hCm1_odd : Odd (twoPart x - 1) := by
      have hev : Even (twoPart x) := even_iff_two_dvd.mpr (by
        have h1 : 1 ≤ x.factorization 2 := by
          by_contra h0
          have h0' : x.factorization 2 = 0 := by omega
          unfold twoPart at hC_ge2
          rw [h0', pow_zero] at hC_ge2
          omega
        exact (show 2 = 2 ^ 1 by norm_num) ▸ pow_dvd_pow 2 h1)
      rcases hev with ⟨m, hm⟩
      exact ⟨m - 1, by omega⟩
    exact hCm1_odd.mul (odd_oddPart hx_pos.ne')
  have hres_mem : resSlot x ∈ oddIcc N :=
    mem_oddIcc_of hres_pos hres_leN hres_odd
  -- `oddPart x > P > t`, so `Adj t x (resSlot x)`!
  have ht_le_u : t ≤ oddPart x := by
    have hH10 : 10 ≤ H_val t := H_val_ge_ten t
    have hU6 : 100 * (U₀_val t) ^ 6 ≤ N :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hN
    have ht_le_U : t ≤ U₀_val t := le_max_left _ _
    have hN_ge_t2 : t ^ 2 < N := by
      have ht_le_U2 : t ^ 2 ≤ (U₀_val t) ^ 2 := Nat.pow_le_pow_left ht_le_U 2
      have hU2_le_U6 : (U₀_val t) ^ 2 ≤ (U₀_val t) ^ 6 :=
        Nat.pow_le_pow_right (by omega) (by norm_num)
      have hU6_pos : 0 < (U₀_val t) ^ 6 := pow_pos (by omega) 6
      omega
    have ht_lt_sq : (t : ℝ) < Real.sqrt (N : ℝ) := by
      rw [Real.lt_sqrt (Nat.cast_nonneg t)]
      exact_mod_cast hN_ge_t2
    have ht_lt_P : (t : ℝ) < P_val t N := by
      unfold P_val
      have hHR : (10 : ℝ) ≤ (H_val t : ℝ) := by exact_mod_cast hH10
      have hsq_pos : 0 < Real.sqrt (N : ℝ) := lt_of_le_of_lt (Nat.cast_nonneg t) ht_lt_sq
      nlinarith
    have : (t : ℝ) < (oddPart x : ℝ) := lt_trans ht_lt_P hu_gt_P
    exact_mod_cast this.le
  have hadj : Adj t x (resSlot x) := by
    rw [hres_eq]
    have hu_lt_x : oddPart x < x := by
      have : 2 * oddPart x ≤ twoPart x * oddPart x := Nat.mul_le_mul_right _ hC_ge2
      omega
    exact adj_of_sub_step hu_pos hu_lt_x ht_le_u (oddPart_dvd_self x)
  have hgt_N3 : (N : ℝ) / 3 < (resSlot x : ℝ) := by
    have h1 : (1 / 3 : ℝ) ≤ ((twoPart x : ℝ) - 1) / ((twoPart x : ℝ) + 1) := by
      have hC2 : (2 : ℝ) ≤ (twoPart x : ℝ) := by exact_mod_cast hC_ge2
      rw [le_div_iff₀ (by linarith)]
      linarith
    have h2 : (1 / 3 : ℝ) * (N : ℝ) ≤ ((twoPart x : ℝ) - 1) / ((twoPart x : ℝ) + 1) * (N : ℝ) :=
      mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg N)
    linarith [hres_inI.1]
  have hlt_NP : (resSlot x : ℝ) < (N : ℝ) - P_val t N := by
    have hsub : (resSlot x : ℝ) = (x : ℝ) - (oddPart x : ℝ) := by
      rw [hres_eq, Nat.cast_sub (by omega)]
    have hxR : (x : ℝ) ≤ (N : ℝ) := by exact_mod_cast hxN
    linarith
  exact ⟨hres_inI, hres_mem, hadj, hgt_N3, hlt_NP⟩

/-- **Unique reserving sender per slot (`§2`)**: two retained upper senders in `S` cannot have the
same reservation slot `resSlot x = resSlot y` unless `x = y`. -/
lemma resSlot_inj_on_retained {t N : ℕ} {S : Finset ℕ}
    (ht : 2 ≤ t) (hN : N₀_val t ≤ N) (hS : IsEvenIndep t N S)
    {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S)
    (hretx : hasRetainedRes t N x) (hrety : hasRetainedRes t N y)
    (heq : resSlot x = resSlot y) : x = y := by
  have hx_mem := mem_Icc.mp (hS.1.1 hx)
  have hy_mem := mem_Icc.mp (hS.1.1 hy)
  have hpx := resSlot_props ht hN hx_mem.1 hx_mem.2 (hS.2 x hx) hretx.1
  have hpy := resSlot_props ht hN hy_mem.1 hy_mem.2 (hS.2 y hy) hrety.1
  have hNpos : 0 < N := lt_of_lt_of_le (by omega : 0 < 1000000) ((N₀_ge_million t).trans hN)
  have hfx1 : 1 ≤ x.factorization 2 := by
    have h2 := twoPart_ge_two_of_even hx_mem.1 (hS.2 x hx)
    by_contra h0
    have h0' : x.factorization 2 = 0 := by omega
    unfold twoPart at h2; rw [h0', pow_zero] at h2; omega
  have hfy1 : 1 ≤ y.factorization 2 := by
    have h2 := twoPart_ge_two_of_even hy_mem.1 (hS.2 y hy)
    by_contra h0
    have h0' : y.factorization 2 = 0 := by omega
    unfold twoPart at h2; rw [h0', pow_zero] at h2; omega
  have htx_eq : twoPart x = twoPart y := by
    by_contra hne
    have hdisj := intervalI_disjoint (N := N) (a := x.factorization 2) (b := y.factorization 2)
      hNpos hfx1 hfy1
      (by
        intro hab
        apply hne
        unfold twoPart
        rw [hab])
    have hxI : (resSlot x : ℝ) ∈ intervalI N (2 ^ x.factorization 2) := hpx.1
    have hyI : (resSlot x : ℝ) ∈ intervalI N (2 ^ y.factorization 2) := by
      rw [heq]; exact hpy.1
    exact Set.disjoint_left.mp hdisj hxI hyI
  have hC_ge2 : 2 ≤ twoPart x := twoPart_ge_two_of_even hx_mem.1 (hS.2 x hx)
  unfold resSlot at heq
  rw [htx_eq] at heq
  have hu_eq : oddPart x = oddPart y := Nat.eq_of_mul_eq_mul_left (by omega) heq
  rw [← twoPart_mul_oddPart x, ← twoPart_mul_oddPart y, htx_eq, hu_eq]

/-- **Double-loss restoration lemma (`§3`, Eq. (2))**:
Suppose `y ∈ S` (`IsEvenIndep t N S`) has `4 ∣ y`, `A = 2^a` (`a ≥ 2`), `A - 1 = q` is an odd prime
with `t ≤ q`, `q ∣ y`, `q < y`, and BOTH `y - q` and `y + q` are reserved by retained upper senders
`x_m, x_p ∈ S` with `twoPart x_m = A` and `twoPart x_p = A`.
Then `3 ∣ y / q`, and BOTH restoration slots `z_m = y - 3 * q` and `z_p = y + 3 * q`:
1. lie strictly inside `intervalI N A` and in `oddIcc N`,
2. are adjacent to `y` in `G_t(N)`,
3. are NOT reserved by ANY retained upper sender in `S` (by the `(4 ∣ C, 3 ∣ u)` omission rule!),
4. have NO ordinary step-`q` users (`z_m ± q ∉ S` and `z_p ± q ∉ S`). -/
theorem double_loss_restoration {t N a q y x_m x_p : ℕ} {S : Finset ℕ}
    (ht : 2 ≤ t) (hN : N₀_val t ≤ N) (hS : IsEvenIndep t N S)
    (hy : y ∈ S) (h4y : 4 ∣ y)
    (ha : 2 ≤ a) (hq : Nat.Prime q) (hq_odd : Odd q) (htq : t ≤ q)
    (hAm1 : 2 ^ a - 1 = q) (hqy : q ∣ y)
    (hxm : isReservedBy t N S (y - q) x_m) (htxm : twoPart x_m = 2 ^ a)
    (hxp : isReservedBy t N S (y + q) x_p) (htxp : twoPart x_p = 2 ^ a) :
    3 ∣ y / q ∧
    ((y - 3 * q : ℕ) : ℝ) ∈ intervalI N (2 ^ a) ∧ ((y + 3 * q : ℕ) : ℝ) ∈ intervalI N (2 ^ a) ∧
    (y - 3 * q) ∈ oddIcc N ∧ (y + 3 * q) ∈ oddIcc N ∧
    Adj t y (y - 3 * q) ∧ Adj t y (y + 3 * q) ∧
    (∀ x', ¬ isReservedBy t N S (y - 3 * q) x') ∧
    (∀ x', ¬ isReservedBy t N S (y + 3 * q) x') ∧
    ((y - 3 * q) + q ∉ S ∧ (y - 3 * q) - q ∉ S) ∧
    ((y + 3 * q) - q ∉ S ∧ (y + 3 * q) + q ∉ S) := by
  have hy_mem := mem_Icc.mp (hS.1.1 hy)
  have hq_pos : 0 < q := hq.pos
  have h4A : 4 ∣ 2 ^ a := (show 4 = 2 ^ 2 by norm_num) ▸ pow_dvd_pow 2 ha
  have hcop4q : Nat.Coprime 4 q := by
    have : Nat.Coprime (2 ^ 2) q := (Nat.coprime_two_left.mpr hq_odd).pow_left 2
    simpa using this
  have h4qy : 4 * q ∣ y := hcop4q.mul_dvd_of_dvd_of_dvd h4y hqy
  have h4q_le_y : 4 * q ≤ y := Nat.le_of_dvd hy_mem.1 h4qy
  rcases hqy with ⟨U, rfl⟩
  have h4U : 4 ∣ U := by
    rcases h4qy with ⟨k, hk⟩
    exact ⟨k, by nlinarith⟩
  have hU_ge4 : 4 ≤ U := by nlinarith
  have hum : oddPart x_m = U - 1 := by
    have h1 := hxm.2.2
    unfold resSlot at h1
    rw [htxm, hAm1] at h1
    have h2 : q * U - q = q * (U - 1) := by rw [Nat.mul_sub_one]
    rw [h2] at h1
    exact Nat.eq_of_mul_eq_mul_left hq_pos h1
  have hup : oddPart x_p = U + 1 := by
    have h1 := hxp.2.2
    unfold resSlot at h1
    rw [htxp, hAm1] at h1
    have h2 : q * U + q = q * (U + 1) := by ring
    rw [h2] at h1
    exact Nat.eq_of_mul_eq_mul_left hq_pos h1
  have h3nm : ¬ (3 ∣ U - 1) := fun h3 ↦ hxm.2.1.2.1 ⟨by rwa [htxm], by rwa [hum]⟩
  have h3np : ¬ (3 ∣ U + 1) := fun h3 ↦ hxp.2.1.2.1 ⟨by rwa [htxp], by rwa [hup]⟩
  have h3U : 3 ∣ U := by
    have hmod : U % 3 = 0 ∨ U % 3 = 1 ∨ U % 3 = 2 := by omega
    rcases hmod with h0 | h1 | h2
    · exact Nat.dvd_of_mod_eq_zero h0
    · exfalso; exact h3nm (Nat.dvd_of_mod_eq_zero (by omega))
    · exfalso; exact h3np (Nat.dvd_of_mod_eq_zero (by omega))
  have h3y_div : 3 ∣ q * U / q := by rwa [Nat.mul_div_cancel_left U hq_pos]
  have hwell_m := hxm.2.1.2.2
  have hwell_p := hxp.2.1.2.2
  rw [htxm, hxm.2.2] at hwell_m
  rw [htxp, hxp.2.2] at hwell_p
  have hT_ge1 : (1 : ℝ) ≤ (T_val t : ℝ) := by exact_mod_cast T_val_pos ht
  have hAm1_R : ((2 ^ a : ℕ) : ℝ) - 1 = (q : ℝ) := by
    have h4_le : 4 ≤ 2 ^ a := Nat.le_of_dvd (pow_pos (by norm_num) a) h4A
    have : ((2 ^ a - 1 : ℕ) : ℝ) = ((2 ^ a : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 ^ a), Nat.cast_one]
    rw [← this, hAm1]
  have hzm_inI : ((q * U - 3 * q : ℕ) : ℝ) ∈ intervalI N (2 ^ a) := by
    rw [intervalI, Set.mem_Ioc, hAm1_R]
    have hcast1 : ((q * U - 3 * q : ℕ) : ℝ) = (q * U : ℝ) - 3 * (q : ℝ) := by
      rw [Nat.cast_sub (by nlinarith), Nat.cast_mul, Nat.cast_mul]; push_cast; ring
    have hcast2 : ((q * U - q : ℕ) : ℝ) = (q * U : ℝ) - (q : ℝ) := by
      rw [Nat.cast_sub (by nlinarith), Nat.cast_mul]
    rw [hcast1]
    rw [isWellInsideIA, hcast2, hAm1_R] at hwell_m
    have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
    constructor <;> nlinarith
  have hzp_inI : ((q * U + 3 * q : ℕ) : ℝ) ∈ intervalI N (2 ^ a) := by
    rw [intervalI, Set.mem_Ioc, hAm1_R]
    have hcast1 : ((q * U + 3 * q : ℕ) : ℝ) = (q * U : ℝ) + 3 * (q : ℝ) := by
      push_cast; ring
    have hcast2 : ((q * U + q : ℕ) : ℝ) = (q * U : ℝ) + (q : ℝ) := by
      push_cast; ring
    rw [hcast1]
    rw [isWellInsideIA, hcast2, hAm1_R] at hwell_p
    have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
    constructor <;> nlinarith
  have hzm_leN : q * U - 3 * q ≤ N := by omega
  have hzp_leN : q * U + 3 * q ≤ N := by
    have h2 : ((q * U + 3 * q : ℕ) : ℝ) ≤ (N : ℝ) := by
      have hhi := hzp_inI.2
      have hfrac : (((2 ^ a : ℕ) : ℝ) - 1) / ((2 ^ a : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      have := mul_le_mul_of_nonneg_right hfrac (Nat.cast_nonneg (α := ℝ) N)
      linarith
    exact_mod_cast h2
  have hU_ev : Even U := even_iff_two_dvd.mpr ((show 2 ∣ 4 by norm_num).trans h4U)
  have hzm_odd : Odd (q * U - 3 * q) := by
    have hfac : q * U - 3 * q = q * (U - 3) := by
      have : q * (U - 3) = q * U - q * 3 := Nat.mul_sub_left_distrib q U 3
      omega
    rw [hfac]
    exact hq_odd.mul (by rcases hU_ev with ⟨m, hm⟩; exact ⟨m - 2, by omega⟩)
  have hzp_odd : Odd (q * U + 3 * q) := by
    have hfac : q * U + 3 * q = q * (U + 3) := by ring
    rw [hfac]
    exact hq_odd.mul (by rcases hU_ev with ⟨m, hm⟩; exact ⟨m + 1, by omega⟩)
  have hzm_mem : q * U - 3 * q ∈ oddIcc N :=
    mem_oddIcc_of (by omega) hzm_leN hzm_odd
  have hzp_mem : q * U + 3 * q ∈ oddIcc N :=
    mem_oddIcc_of (by omega) hzp_leN hzp_odd
  have h3q_dvd : 3 * q ∣ q * U := by
    rcases h3U with ⟨m, rfl⟩; exact ⟨m, by ring⟩
  have hadj_m : Adj t (q * U) (q * U - 3 * q) :=
    adj_of_sub_step (by omega) (by nlinarith) (by omega) h3q_dvd
  have hadj_p : Adj t (q * U) (q * U + 3 * q) :=
    adj_of_add_step (by omega) (by omega) h3q_dvd
  have hNpos : 0 < N := lt_of_lt_of_le (by omega : 0 < 1000000) ((N₀_ge_million t).trans hN)
  have hno_res_m : ∀ x', ¬ isReservedBy t N S (q * U - 3 * q) x' := by
    intro x' hx'
    have hx'_mem := mem_Icc.mp (hS.1.1 hx'.1)
    have hpx' := resSlot_props ht hN hx'_mem.1 hx'_mem.2 (hS.2 x' hx'.1) hx'.2.1.1
    have hfx'1 : 1 ≤ x'.factorization 2 := by
      have h2 := twoPart_ge_two_of_even hx'_mem.1 (hS.2 x' hx'.1)
      by_contra h0
      have h0' : x'.factorization 2 = 0 := by omega
      unfold twoPart at h2; rw [h0', pow_zero] at h2; omega
    have htx' : twoPart x' = 2 ^ a := by
      by_contra hne
      have hdisj := intervalI_disjoint (N := N) (a := x'.factorization 2) (b := a)
        hNpos hfx'1 (by omega) (by
          intro hab; apply hne; unfold twoPart; rw [hab])
      have h1 : ((q * U - 3 * q : ℕ) : ℝ) ∈ intervalI N (2 ^ x'.factorization 2) := by
        rw [← hx'.2.2]; exact hpx'.1
      exact Set.disjoint_left.mp hdisj h1 hzm_inI
    have hu' : oddPart x' = U - 3 := by
      have h1 := hx'.2.2
      unfold resSlot at h1
      rw [htx', hAm1] at h1
      have h2 : q * U - 3 * q = q * (U - 3) := by
        have := Nat.mul_sub_left_distrib q U 3; omega
      rw [h2] at h1
      exact Nat.eq_of_mul_eq_mul_left hq_pos h1
    exact hx'.2.1.2.1 ⟨by rwa [htx'], by rw [hu']; omega⟩
  have hno_res_p : ∀ x', ¬ isReservedBy t N S (q * U + 3 * q) x' := by
    intro x' hx'
    have hx'_mem := mem_Icc.mp (hS.1.1 hx'.1)
    have hpx' := resSlot_props ht hN hx'_mem.1 hx'_mem.2 (hS.2 x' hx'.1) hx'.2.1.1
    have hfx'1 : 1 ≤ x'.factorization 2 := by
      have h2 := twoPart_ge_two_of_even hx'_mem.1 (hS.2 x' hx'.1)
      by_contra h0
      have h0' : x'.factorization 2 = 0 := by omega
      unfold twoPart at h2; rw [h0', pow_zero] at h2; omega
    have htx' : twoPart x' = 2 ^ a := by
      by_contra hne
      have hdisj := intervalI_disjoint (N := N) (a := x'.factorization 2) (b := a)
        hNpos hfx'1 (by omega) (by
          intro hab; apply hne; unfold twoPart; rw [hab])
      have h1 : ((q * U + 3 * q : ℕ) : ℝ) ∈ intervalI N (2 ^ x'.factorization 2) := by
        rw [← hx'.2.2]; exact hpx'.1
      exact Set.disjoint_left.mp hdisj h1 hzp_inI
    have hu' : oddPart x' = U + 3 := by
      have h1 := hx'.2.2
      unfold resSlot at h1
      rw [htx', hAm1] at h1
      have h2 : q * U + 3 * q = q * (U + 3) := by ring
      rw [h2] at h1
      exact Nat.eq_of_mul_eq_mul_left hq_pos h1
    exact hx'.2.1.2.1 ⟨by rwa [htx'], by rw [hu']; omega⟩
  have hexcl_m := subst_sub_excludes_ordinary hS.1 hy hq_pos htq h4qy
  have hexcl_p := subst_add_excludes_ordinary hS.1 hy hq_pos htq h4qy
  exact ⟨h3y_div, hzm_inI, hzp_inI, hzm_mem, hzp_mem, hadj_m, hadj_p,
    hno_res_m, hno_res_p, hexcl_m, hexcl_p⟩

/-- **Eq. (5) properties of every untrimmed `q > 1` marker (`§4` of `codex_635_log.md`)**:
If `x = C * u ≤ N` lies in `I_A` (`A ≥ 2`), `M = C - 1` or `M = C + 1` (`C ≥ 2`),
`dist(x, ∂I_A) > 3 * P + 3 * N / C`, and `C < η N / (A √q)` (with `q ≥ 1`), then:
1. For every `h : ℝ` with `|h| ≤ P`, `(M * u : ℝ) + h ∈ intervalI N A` (in particular `M * u ∈ I_A`),
2. `(M : ℝ) * √q ≤ 2 * η * N / A`,
3. `(A : ℝ) * √q / (3 * η) < (u : ℝ)`. -/
theorem eq5_marker_properties {t N A C u M q : ℕ}
    (hA : 2 ≤ A) (hC : 2 ≤ C) (hq : 1 ≤ q)
    (hxN : C * u ≤ N)
    (hM : M = C - 1 ∨ M = C + 1)
    (hdist_lo : ((A : ℝ) - 1) / ((A : ℝ) + 1) * (N : ℝ) +
        (3 * P_val t N + 3 * (N : ℝ) / (C : ℝ)) < ((C * u : ℕ) : ℝ))
    (hdist_hi : ((C * u : ℕ) : ℝ) +
        (3 * P_val t N + 3 * (N : ℝ) / (C : ℝ)) < ((A : ℝ) - 1) / (A : ℝ) * (N : ℝ))
    (hC_lt : (C : ℝ) < η_val t * (N : ℝ) / ((A : ℝ) * Real.sqrt (q : ℝ))) :
    (∀ h : ℝ, |h| ≤ P_val t N → ((M * u : ℕ) : ℝ) + h ∈ intervalI N A) ∧
    (M : ℝ) * Real.sqrt (q : ℝ) ≤ 2 * η_val t * (N : ℝ) / (A : ℝ) ∧
    (A : ℝ) * Real.sqrt (q : ℝ) / (3 * η_val t) < (u : ℝ) := by
  have hC_pos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast (by omega : 0 < C)
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
  have hsq_pos : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hq)
  have hη_pos : 0 < η_val t := η_val_pos t
  have hP_nonneg : 0 ≤ P_val t N := by unfold P_val; positivity
  have hu_le : (u : ℝ) ≤ (N : ℝ) / (C : ℝ) := by
    rw [le_div_iff₀ hC_pos]
    have : ((C * u : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hxN
    push_cast at this; linarith
  have hMu_diff : |((M * u : ℕ) : ℝ) - ((C * u : ℕ) : ℝ)| ≤ (N : ℝ) / (C : ℝ) := by
    rcases hM with rfl | rfl
    · have hsub : ((C - 1) * u : ℕ) = C * u - u := by rw [Nat.sub_mul, one_mul]
      have hu_le_Cu : u ≤ C * u := Nat.le_mul_of_pos_left u (by omega)
      rw [hsub, Nat.cast_sub hu_le_Cu]
      have : ((((C * u : ℕ) : ℝ) - (u : ℝ)) - ((C * u : ℕ) : ℝ)) = -(u : ℝ) := by ring
      rw [this, abs_neg, abs_of_nonneg (Nat.cast_nonneg u)]
      exact hu_le
    · have hadd : ((C + 1) * u : ℕ) = C * u + u := by ring
      rw [hadd, Nat.cast_add]
      have : (((C * u : ℕ) : ℝ) + (u : ℝ) - ((C * u : ℕ) : ℝ)) = (u : ℝ) := by ring
      rw [this, abs_of_nonneg (Nat.cast_nonneg u)]
      exact hu_le
  have h3NC : 3 * (N : ℝ) / (C : ℝ) = 3 * ((N : ℝ) / (C : ℝ)) := by ring
  refine ⟨?_, ?_, ?_⟩
  · intro h hh
    rw [intervalI, Set.mem_Ioc]
    have hdiff_bounds := abs_le.mp hMu_diff
    have hh_bounds := abs_le.mp hh
    have hNC_nonneg : 0 ≤ (N : ℝ) / (C : ℝ) := by positivity
    rw [h3NC] at hdist_lo hdist_hi
    constructor <;> linarith
  · have hM_le : (M : ℝ) ≤ 2 * (C : ℝ) := by
      rcases hM with rfl | rfl
      · have : C - 1 ≤ 2 * C := by omega
        exact_mod_cast this
      · have : C + 1 ≤ 2 * C := by omega
        exact_mod_cast this
    have h1 : (C : ℝ) * Real.sqrt (q : ℝ) < η_val t * (N : ℝ) / (A : ℝ) := by
      have hmul := (lt_div_iff₀ (mul_pos hA_pos hsq_pos)).mp hC_lt
      rw [lt_div_iff₀ hA_pos]
      linarith
    have h2 : (M : ℝ) * Real.sqrt (q : ℝ) ≤ 2 * ((C : ℝ) * Real.sqrt (q : ℝ)) := by
      nlinarith
    have h3 : 2 * (η_val t * (N : ℝ) / (A : ℝ)) = 2 * η_val t * (N : ℝ) / (A : ℝ) := by ring
    linarith
  · have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have h1 : (N : ℝ) / 3 < ((C * u : ℕ) : ℝ) := by
      have hfrac : (1 / 3 : ℝ) ≤ ((A : ℝ) - 1) / ((A : ℝ) + 1) := by
        have hA2 : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
        rw [le_div_iff₀ (by linarith)]
        linarith
      have h3 := mul_le_mul_of_nonneg_right hfrac hN_nonneg
      have hNC_nonneg : 0 ≤ 3 * (N : ℝ) / (C : ℝ) := by positivity
      linarith
    have hCu_eq : ((C * u : ℕ) : ℝ) = (C : ℝ) * (u : ℝ) := by push_cast; ring
    rw [hCu_eq] at h1
    have hN_pos : (0 : ℝ) < (N : ℝ) := by
      by_contra h0
      have hN0 : (N : ℝ) = 0 := le_antisymm (not_lt.mp h0) hN_nonneg
      rw [hN0, mul_zero, zero_div] at hC_lt
      linarith
    have hCu_lt : (C : ℝ) * (u : ℝ) ≤ (η_val t * (N : ℝ) / ((A : ℝ) * Real.sqrt (q : ℝ))) * (u : ℝ) :=
      mul_le_mul_of_nonneg_right hC_lt.le (Nat.cast_nonneg u)
    have h2 : (N : ℝ) / 3 < (η_val t * (N : ℝ) / ((A : ℝ) * Real.sqrt (q : ℝ))) * (u : ℝ) :=
      lt_of_lt_of_le h1 hCu_lt
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 3 * η_val t)]
    have hA_sq_pos : 0 < (A : ℝ) * Real.sqrt (q : ℝ) := mul_pos hA_pos hsq_pos
    have hmul : (N : ℝ) * ((A : ℝ) * Real.sqrt (q : ℝ)) < 3 * η_val t * (N : ℝ) * (u : ℝ) := by
      have h3 := (lt_div_iff₀ hA_sq_pos).mp (by
        have heq : (η_val t * (N : ℝ) / ((A : ℝ) * Real.sqrt (q : ℝ))) * (u : ℝ) =
            (η_val t * (N : ℝ) * (u : ℝ)) / ((A : ℝ) * Real.sqrt (q : ℝ)) := by ring
        rw [heq] at h2; exact h2)
      linarith
    nlinarith

/-- **No large prime divides any ordinary marker `M * u` (`§4` line 115)**:
Because `p` is non-exceptional (`¬ isExceptionalPrime`), `p ∤ C ± 1 = M`, and because `x = C * u`
is ordinary (`¬ hasLargePrime`), `p ∤ u`! -/
lemma no_large_prime_dvd_marker {t N x M p : ℕ}
    (hx_pos : 0 < x) (hxN : x ≤ N) (hx_ev : Even x)
    (hno_lp : ¬ hasLargePrime t N x)
    (hM : M = twoPart x - 1 ∨ M = twoPart x + 1)
    (hp : isLargePrime t N p) :
    ¬ (p ∣ M * oddPart x) := by
  intro hdvd
  rcases hp.1.dvd_mul.mp hdvd with hpM | hpu
  · apply hp.2.2
    refine ⟨hp.1, hp.2.1, x.factorization 2, ?_, ?_, ?_⟩
    · have h2 : 2 ≤ twoPart x := twoPart_ge_two_of_even hx_pos hx_ev
      by_contra h0
      have h0' : x.factorization 2 = 0 := by omega
      unfold twoPart at h2
      rw [h0', pow_zero] at h2
      omega
    · exact (Nat.le_of_dvd hx_pos (twoPart_dvd x)).trans hxN
    · rcases hM with rfl | rfl
      · exact Or.inl hpM
      · exact Or.inr hpM
  · exact hno_lp ⟨p, hp, hpu.trans (oddPart_dvd_self x)⟩

/-- **Small odd-part ordinary discard count (`§4` line 92)**:
The number of `x ∈ [1, N]` with `oddPart x < U₀` is at most `U₀ * (Nat.log 2 N + 1)`. -/
theorem card_small_oddPart_le {N U₀ : ℕ} (hN : 1 ≤ N)
    (X : Finset ℕ)
    (hsub : ∀ x ∈ X, 1 ≤ x ∧ x ≤ N ∧ oddPart x < U₀) :
    X.card ≤ U₀ * (Nat.log 2 N + 1) := by
  let f : ℕ → ℕ × ℕ := fun x ↦ (x.factorization 2, oddPart x)
  have hinj : Set.InjOn f X := by
    intro x _ y _ heq
    have hpair : (x.factorization 2, oddPart x) = (y.factorization 2, oddPart y) := heq
    obtain ⟨h1, h2⟩ := Prod.mk.inj hpair
    rw [← twoPart_mul_oddPart x, ← twoPart_mul_oddPart y]
    unfold twoPart; rw [h1, h2]
  have himg : X.image f ⊆ range (Nat.log 2 N + 1) ×ˢ range U₀ := by
    intro p hp
    rcases mem_image.mp hp with ⟨x, hx, rfl⟩
    obtain ⟨hx1, hxN, hu⟩ := hsub x hx
    refine mem_product.mpr ⟨mem_range.mpr ?_, mem_range.mpr hu⟩
    have h2le : 2 ^ x.factorization 2 ≤ N :=
      (Nat.le_of_dvd (by omega) (twoPart_dvd x)).trans hxN
    have hlog : x.factorization 2 ≤ Nat.log 2 N :=
      (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr h2le
    change x.factorization 2 < Nat.log 2 N + 1
    omega
  calc X.card = (X.image f).card := (card_image_of_injOn hinj).symm
    _ ≤ (range (Nat.log 2 N + 1) ×ˢ range U₀).card := card_le_card himg
    _ = (Nat.log 2 N + 1) * U₀ := by simp [card_product]
    _ = U₀ * (Nat.log 2 N + 1) := mul_comm _ _

/-- **Total endpoint-trimmed upper senders (`§2` line 57)**:
Summing `card_endpoint_trimmed_per_A_le` over all dyadic `A = 2^a ≤ N` (`1 ≤ a ≤ Nat.log 2 N`)
gives at most `(20 * T + 2) * (Nat.log 2 N + 1)`. -/
theorem card_all_endpoint_trimmed_le {t N : ℕ} (ht : 2 ≤ t) (hN : 1 ≤ N)
    (U : Finset ℕ)
    (hmem : ∀ x ∈ U, 1 ≤ x ∧ x ≤ N ∧ Even x)
    (h_inI : ∀ x ∈ U, (resSlot x : ℝ) ∈ intervalI N (twoPart x))
    (h_near : ∀ x ∈ U, ¬ isWellInsideIA t N (twoPart x) (resSlot x)) :
    (U.card : ℝ) ≤ (20 * (T_val t : ℝ) + 2) * ((Nat.log 2 N + 1 : ℕ) : ℝ) := by
  have hpart : U.card = ∑ a ∈ Icc 1 (Nat.log 2 N), (U.filter (fun x ↦ x.factorization 2 = a)).card := by
    rw [← card_biUnion]
    · congr 1
      ext x
      simp only [mem_biUnion, mem_Icc, mem_filter]
      constructor
      · intro hx
        obtain ⟨hx1, hxN, hxev⟩ := hmem x hx
        have h2le : 2 ≤ twoPart x := twoPart_ge_two_of_even hx1 hxev
        have ha1 : 1 ≤ x.factorization 2 := by
          by_contra h0
          have h0' : x.factorization 2 = 0 := by omega
          unfold twoPart at h2le
          rw [h0', pow_zero] at h2le
          omega
        have haN : x.factorization 2 ≤ Nat.log 2 N :=
          (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr
            ((Nat.le_of_dvd (by omega) (twoPart_dvd x)).trans hxN)
        exact ⟨x.factorization 2, ⟨ha1, haN⟩, hx, rfl⟩
      · rintro ⟨a, _, hx, _⟩; exact hx
    · intro a _ b _ hab
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact hab ((mem_filter.mp hx1).2.symm.trans (mem_filter.mp hx2).2)
  have hR : (U.card : ℝ) = ∑ a ∈ Icc 1 (Nat.log 2 N),
      ((U.filter (fun x ↦ x.factorization 2 = a)).card : ℝ) := by
    rw [hpart, Nat.cast_sum]
  rw [hR]
  have hterm : ∀ a ∈ Icc 1 (Nat.log 2 N),
      ((U.filter (fun x ↦ x.factorization 2 = a)).card : ℝ) ≤ 20 * (T_val t : ℝ) + 2 := by
    intro a ha
    have ha1 : 1 ≤ a := (mem_Icc.mp ha).1
    have h2a : 2 ≤ 2 ^ a := calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha1
    refine card_endpoint_trimmed_per_A_le (N := N) ht h2a _ ?_ ?_ ?_
    · intro x hx; unfold twoPart; rw [(mem_filter.mp hx).2]
    · intro x hx
      have hxU := (mem_filter.mp hx).1
      have htx : twoPart x = 2 ^ a := by unfold twoPart; rw [(mem_filter.mp hx).2]
      rw [← htx]; exact h_inI x hxU
    · intro x hx
      have hxU := (mem_filter.mp hx).1
      have htx : twoPart x = 2 ^ a := by unfold twoPart; rw [(mem_filter.mp hx).2]
      rw [← htx]; exact h_near x hxU
  calc ∑ a ∈ Icc 1 (Nat.log 2 N), ((U.filter (fun x ↦ x.factorization 2 = a)).card : ℝ)
      ≤ ∑ _a ∈ Icc 1 (Nat.log 2 N), (20 * (T_val t : ℝ) + 2) := Finset.sum_le_sum hterm
    _ = ((Icc 1 (Nat.log 2 N)).card : ℝ) * (20 * (T_val t : ℝ) + 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((Nat.log 2 N + 1 : ℕ) : ℝ) * (20 * (T_val t : ℝ) + 2) := by
        have hcard_le : (Icc 1 (Nat.log 2 N)).card ≤ Nat.log 2 N + 1 := by
          rw [Nat.card_Icc]; omega
        have hnonneg : 0 ≤ 20 * (T_val t : ℝ) + 2 := by positivity
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) hnonneg
    _ = (20 * (T_val t : ℝ) + 2) * ((Nat.log 2 N + 1 : ℕ) : ℝ) := mul_comm _ _

end Erdos635
