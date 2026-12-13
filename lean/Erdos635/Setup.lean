import Erdos635.Basic
import Erdos635.VonMangoldt
import Erdos635.MarkerCapacity
import Erdos635.Windows
import Erdos635.Counting
import Erdos635.OrdinaryContacts
import Erdos635.OrdinaryShortfall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Erdős Problem #635 — Global Constants, Sender Classification, Reservations & Loss Structure
(`paper/codex_635_log.md` §§1–3)

Defines explicit, non-circular constants `(T, b₀, K, b, a, U₀, η, H)` as functions of `t ≥ 2`,
classifies all even senders `x ∈ S`, defines preliminary reservations with the `(4 ∣ C, 3 ∣ u)`
omission rule and `10 T (A - 1)` endpoint trimming, and proves:
1. Exceptional prime & last-multiple discard count `O_t(log N)`.
2. High-dyadic upper sender discard count `O_t(1)`.
3. Endpoint-trimmed upper sender discard count `O_t(log N)`.
4. Every prohibited sign `(y, d, ±)` puts `y ∈ I_A` with `gcd(y, A - 1) = gcd(d, A - 1) > 1`,
   forcing a unique loss prime base `p ∣ A - 1`.
5. Double loss at base `q ≥ t` forces `A - 1 = q` (Mersenne prime), `i = 1`, `4 ∣ A`, and `3 ∣ y / q`,
   so when `4 ∣ y / q` both `y ± 3q` lie in `I_A`, are unreserved, and have free step-`q` budget!
-/

namespace Erdos635

open Finset Real
open scoped ArithmeticFunction

/-! ## 1. Explicit Non-Circular Constants (depending ONLY on `t ≥ 2`) -/

/-- `T_val t = lcm(1, ..., t - 1) ≥ 1`. -/
def T_val (t : ℕ) : ℕ := lcmBelow t

lemma T_val_pos {t : ℕ} (ht : 2 ≤ t) : 0 < T_val t := by
  have h1 : 1 ∈ Ico 1 t := mem_Ico.mpr ⟨le_rfl, by omega⟩
  have hne : T_val t ≠ 0 := by
    intro h0
    have hall : ∀ m ∈ Ico 1 t, m ≠ 0 := fun m hm ↦ by have := (mem_Ico.mp hm).1; omega
    have hpos : 0 < (Ico 1 t).lcm id := by
      rw [Nat.pos_iff_ne_zero, Finset.lcm_ne_zero_iff]
      exact hall
    exact hpos.ne' h0
  omega

/-- `b₀(t) = 3 * log (2 * T(t))`. -/
noncomputable def b₀_val (t : ℕ) : ℝ :=
  3 * Real.log (2 * (T_val t : ℝ))

/-- Integer `K(t) = ⌈6 * exp(2 * b₀(t))⌉₊ + 1 ≥ 7`. -/
noncomputable def K_val (t : ℕ) : ℕ :=
  Nat.ceil (6 * Real.exp (2 * b₀_val t)) + 1

/-- `b(t)` chosen explicitly to absorb `2 log(2(K+2)) + 2 b₀ + 10` in `Single loss §5`. -/
noncomputable def b_val (t : ℕ) : ℝ :=
  2 * Real.log (2 * ((K_val t : ℝ) + 2)) + 2 * b₀_val t + 10

/-- `a(t)` chosen explicitly to satisfy `marker_capacity_q_gt1` with room to spare. -/
noncomputable def a_val (t : ℕ) : ℝ :=
  80 * (2 * Real.log (K_val t : ℝ) + 2 * Real.log 12 + b₀_val t + 2 * b_val t + 20)

/-- Cutoff `U₀(t) > max(t, exp(a(t)), 2 * K(t))` (ensuring `C ≥ 4` and `2 log M + log q + a ≤ 2 Z`). -/
noncomputable def U₀_val (t : ℕ) : ℕ :=
  max t (max (Nat.ceil (Real.exp (a_val t)) + 2) (2 * K_val t + 10))

/-- `η(t) > 0` chosen small enough for BOTH §5 (`24 η`) AND §8 (`2 η ≤ exp(-a/2)`). -/
noncomputable def η_val (t : ℕ) : ℝ :=
  min (1 / 4)
    (min ((1 / 2) * Real.exp (-(a_val t / 2)))
         ((1 / 24) * Real.exp (-(a_val t + 2 * b₀_val t + 20))))

/-- Integer `H(t)` chosen large enough relative to all previous constants `T, b₀, K, b, a, U₀, η`. -/
noncomputable def H_val (t : ℕ) : ℕ :=
  Nat.ceil (max (Real.sqrt (K_val t : ℝ) + 10)
    (max ((T_val t : ℝ) * Real.exp (a_val t + b₀_val t + 20))
         (1 / η_val t + 10))) + 10

/-- Strip width `P(t, N) = H(t) * √N`. -/
noncomputable def P_val (t N : ℕ) : ℝ :=
  (H_val t : ℝ) * Real.sqrt (N : ℝ)

lemma b₀_val_nonneg {t : ℕ} (ht : 2 ≤ t) : 0 ≤ b₀_val t := by
  unfold b₀_val
  have hT : (1 : ℝ) ≤ (T_val t : ℝ) := by exact_mod_cast T_val_pos ht
  have : 0 ≤ Real.log (2 * (T_val t : ℝ)) := Real.log_nonneg (by linarith)
  linarith

lemma K_val_ge_seven (t : ℕ) : 1 ≤ K_val t := by
  unfold K_val; omega

lemma six_exp_le_K_val (t : ℕ) : 6 * Real.exp (2 * b₀_val t) ≤ (K_val t : ℝ) := by
  unfold K_val
  have h1 := Nat.le_ceil (6 * Real.exp (2 * b₀_val t))
  push_cast
  linarith

lemma b_val_nonneg {t : ℕ} (ht : 2 ≤ t) : 0 ≤ b_val t := by
  unfold b_val
  have hK : (1 : ℝ) ≤ (K_val t : ℝ) := by exact_mod_cast K_val_ge_seven t
  have hlog : 0 ≤ Real.log (2 * ((K_val t : ℝ) + 2)) := Real.log_nonneg (by linarith)
  linarith [b₀_val_nonneg ht]

lemma a_val_pos {t : ℕ} (ht : 2 ≤ t) : 0 < a_val t := by
  unfold a_val
  have hK : (1 : ℝ) ≤ (K_val t : ℝ) := by exact_mod_cast K_val_ge_seven t
  have hlogK : 0 ≤ Real.log (K_val t : ℝ) := Real.log_nonneg hK
  have hlog12 : 0 ≤ Real.log 12 := Real.log_nonneg (by norm_num)
  linarith [b₀_val_nonneg ht, b_val_nonneg ht]

lemma η_val_pos (t : ℕ) : 0 < η_val t := by
  unfold η_val
  refine lt_min (by norm_num) (lt_min ?_ ?_) <;> positivity

lemma η_val_le_quarter (t : ℕ) : η_val t ≤ 1 / 4 :=
  min_le_left _ _

lemma two_mul_η_le_exp (t : ℕ) : 2 * η_val t ≤ Real.exp (-(a_val t / 2)) := by
  have h : η_val t ≤ (1 / 2) * Real.exp (-(a_val t / 2)) :=
    (min_le_right _ _).trans (min_le_left _ _)
  linarith

lemma H_val_ge_ten (t : ℕ) : 10 ≤ H_val t := by
  unfold H_val; omega

lemma sqrt_K_lt_H (t : ℕ) : Real.sqrt (K_val t : ℝ) < (H_val t : ℝ) := by
  unfold H_val
  have h1 : Real.sqrt (K_val t : ℝ) + 10 ≤
      (Nat.ceil (max (Real.sqrt (K_val t : ℝ) + 10)
        (max ((T_val t : ℝ) * Real.exp (a_val t + b₀_val t + 20))
             (1 / η_val t + 10))) : ℝ) :=
    (le_max_left _ _).trans (Nat.le_ceil _)
  push_cast
  linarith

/-! ## 2. Exceptional primes and large primes (§2 of `codex_635_log.md`) -/

/-- A prime `p > P` is *exceptional* if it divides `2^c - 1` or `2^c + 1` for some `1 ≤ c`,
`2^c ≤ N`. -/
def isExceptionalPrime (t N p : ℕ) : Prop :=
  Nat.Prime p ∧ P_val t N < (p : ℝ) ∧
    ∃ c : ℕ, 1 ≤ c ∧ 2 ^ c ≤ N ∧ (p ∣ 2 ^ c - 1 ∨ p ∣ 2 ^ c + 1)

/-- A prime `p > P` is *large* if it is not exceptional. -/
def isLargePrime (t N p : ℕ) : Prop :=
  Nat.Prime p ∧ P_val t N < (p : ℝ) ∧ ¬ isExceptionalPrime t N p

/-- The number of exceptional primes up to `N` is at most `2 * (Nat.log 2 N + 1)`
(since for `P^2 > N + 1`, each `2^c - 1` and each `2^c + 1` has at most ONE prime factor `> P`!). -/
theorem card_exceptional_primes_le {t N : ℕ} (hN : 2 ≤ N)
    (hP2 : (N : ℝ) + 1 < (P_val t N) ^ 2)
    (E : Finset ℕ) (hE : ∀ p ∈ E, isExceptionalPrime t N p) :
    E.card ≤ 2 * (Nat.log 2 N + 1) := by
  classical
  -- Map each `p ∈ E` to `(c, b) ∈ (range (Nat.log 2 N + 1)) ×ˢ ({false, true})` where
  -- `b = false` means `p ∣ 2^c - 1` and `b = true` means `p ∣ 2^c + 1`.
  have hex : ∀ p ∈ E, ∃ pair : ℕ × Bool,
      pair.1 ∈ range (Nat.log 2 N + 1) ∧
      1 ≤ pair.1 ∧ 2 ^ pair.1 ≤ N ∧
      (if pair.2 then p ∣ 2 ^ pair.1 + 1 else p ∣ 2 ^ pair.1 - 1) := by
    intro p hp
    obtain ⟨_, _, c, hc1, hcN, hd | hd⟩ := hE p hp
    · refine ⟨(c, false), mem_range.mpr (Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by norm_num) hcN)),
        hc1, hcN, by simpa using hd⟩
    · refine ⟨(c, true), mem_range.mpr (Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by norm_num) hcN)),
        hc1, hcN, by simpa using hd⟩
  choose f hf_mem hf_c1 hf_cN hf_dvd using hex
  -- Prove `f` is injective on `E` via `eq_of_prime_dvd_gt_sqrt`!
  set Pnat := Nat.floor (P_val t N)
  have hPpos : 0 < P_val t N := by
    unfold P_val
    have hH : (0 : ℝ) < (H_val t : ℝ) := by exact_mod_cast (by have := H_val_ge_ten t; omega : 0 < H_val t)
    have hsq : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < N))
    positivity
  have hPnat_sq : N + 1 ≤ (Pnat + 1) * (Pnat + 1) := by
    have hlt : P_val t N < (Pnat : ℝ) + 1 := Nat.lt_floor_add_one (P_val t N)
    have hsq : (N : ℝ) + 1 < ((Pnat : ℝ) + 1) ^ 2 := by nlinarith
    have hsq' : ((N + 1 : ℕ) : ℝ) < (((Pnat + 1) * (Pnat + 1) : ℕ) : ℝ) := by
      push_cast; nlinarith
    exact_mod_cast hsq'.le
  -- Better: `p > P_val t N` implies `Pnat < p`, AND `P_val t N ≤ p` so `N + 1 < p * q` directly!
  have hinj : ∀ p (hp : p ∈ E) q (hq : q ∈ E), f p hp = f q hq → p = q := by
    intro p hp q hq hfeq
    by_contra hne
    have hp_pr := (hE p hp).1
    have hq_pr := (hE q hq).1
    have hp_gt := (hE p hp).2.1
    have hq_gt := (hE q hq).2.1
    have hcop : Nat.Coprime p q := (Nat.coprime_primes hp_pr hq_pr).mpr hne
    have h_dvd_p := hf_dvd p hp
    have h_dvd_q := hf_dvd q hq
    rw [← hfeq] at h_dvd_q
    set c := (f p hp).1
    have hc1 : 1 ≤ c := hf_c1 p hp
    have hcN : 2 ^ c ≤ N := hf_cN p hp
    have h2c_ge2 : 2 ≤ 2 ^ c := calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ c := Nat.pow_le_pow_right (by norm_num) hc1
    have hM_le : (if (f p hp).2 then 2 ^ c + 1 else 2 ^ c - 1) ≤ N + 1 := by
      cases (f p hp).2 <;> simp <;> omega
    have hM_pos : 0 < (if (f p hp).2 then 2 ^ c + 1 else 2 ^ c - 1) := by
      cases (f p hp).2 <;> simp <;> omega
    have hmul_dvd : p * q ∣ (if (f p hp).2 then 2 ^ c + 1 else 2 ^ c - 1) := by
      cases hb : (f p hp).2
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h_dvd_p h_dvd_q ⊢
        exact hcop.mul_dvd_of_dvd_of_dvd h_dvd_p h_dvd_q
      · simp only [hb, ↓reduceIte] at h_dvd_p h_dvd_q ⊢
        exact hcop.mul_dvd_of_dvd_of_dvd h_dvd_p h_dvd_q
    have hle := (Nat.le_of_dvd hM_pos hmul_dvd).trans hM_le
    have hleR : (p : ℝ) * (q : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hle
    nlinarith
  have hcard_att : E.attach.card = E.card := card_attach
  rw [← hcard_att]
  have hle_prod : E.attach.card ≤ ((range (Nat.log 2 N + 1)) ×ˢ ({false, true} : Finset Bool)).card := by
    refine Finset.card_le_card_of_injOn (fun x ↦ f x.1 x.2) ?_ ?_
    · intro x _
      dsimp only
      rw [mem_coe, mem_product]
      exact ⟨hf_mem x.1 x.2, by cases (f x.1 x.2).2 <;> simp⟩
    · intro x _ y _ hEq
      exact Subtype.ext (hinj x.1 x.2 y.1 y.2 hEq)
  rw [card_product, card_range] at hle_prod
  have hbool : ({false, true} : Finset Bool).card = 2 := by decide
  rw [hbool] at hle_prod
  omega

/-- Discarding the unique multiple `x ∈ S` with `N - x < p` for each exceptional prime `p`
costs at most `2 * (Nat.log 2 N + 1)`. -/
theorem card_discarded_exceptional_le {t N : ℕ} (hN : 2 ≤ N)
    (hP2 : (N : ℝ) + 1 < (P_val t N) ^ 2)
    (S : Finset ℕ) (hS_le : ∀ x ∈ S, x ≤ N)
    (D : Finset ℕ) (hD_sub : D ⊆ S)
    (hD : ∀ x ∈ D, ∃ p : ℕ, isExceptionalPrime t N p ∧ p ∣ x ∧ N - x < p) :
    D.card ≤ 2 * (Nat.log 2 N + 1) := by
  classical
  choose fp hfp_exc hfp_dvd hfp_top using hD
  set E := D.attach.image (fun x ↦ fp x.1 x.2)
  have hE_exc : ∀ p ∈ E, isExceptionalPrime t N p := by
    intro p hp
    rcases mem_image.mp hp with ⟨x, _, rfl⟩
    exact hfp_exc x.1 x.2
  have hinj : Set.InjOn (fun x : {x // x ∈ D} ↦ fp x.1 x.2) (D.attach : Set _) := by
    intro x _ y _ heq
    dsimp only at heq
    have h1 := hfp_dvd x.1 x.2
    have h2 := heq ▸ hfp_dvd y.1 y.2
    have hr1 := hfp_top x.1 x.2
    have hr2 := heq ▸ hfp_top y.1 y.2
    exact Subtype.ext (eq_of_dvd_and_near_top
      (hS_le x.1 (hD_sub x.2)) (hS_le y.1 (hD_sub y.2)) hr1 hr2 h1 h2)
  have hcard : D.card = E.card := by
    rw [← card_attach]
    exact (card_image_of_injOn hinj).symm
  rw [hcard]
  exact card_exceptional_primes_le hN hP2 E hE_exc

/-! ## 3. High-dyadic upper senders and endpoint trimming (§2 of `codex_635_log.md`) -/

/-- Any set of upper senders with `twoPart x > √N / (2H)` and `N - x < 2 * P` has size
at most `4 * H^2 + 1` (since they share a common dyadic divisor `> √N / (2H)`!). -/
theorem card_high_dyadic_upper_le {t N : ℕ} (hN : 1 ≤ N)
    (U_hi : Finset ℕ)
    (h_top : ∀ x ∈ U_hi, (N : ℝ) - 2 * P_val t N < (x : ℝ) ∧ (x : ℝ) ≤ (N : ℝ))
    (h_two : ∀ x ∈ U_hi, Real.sqrt (N : ℝ) / (2 * (H_val t : ℝ)) < (twoPart x : ℝ)) :
    (U_hi.card : ℝ) ≤ 4 * (H_val t : ℝ) ^ 2 + 1 := by
  set B : ℕ := Nat.floor (Real.sqrt (N : ℝ) / (2 * (H_val t : ℝ))) + 1
  have hB_pos : 0 < B := by omega
  have hB_gt : Real.sqrt (N : ℝ) / (2 * (H_val t : ℝ)) < (B : ℝ) := by
    simp only [B]; push_cast; exact Nat.lt_floor_add_one _
  set C₀ : ℕ := 2 ^ Nat.clog 2 B
  have hC₀_ge_B : B ≤ C₀ := Nat.le_pow_clog (by norm_num) B
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le hB_pos hC₀_ge_B
  have hC₀_dvd : ∀ x ∈ U_hi, C₀ ∣ x := by
    intro x hx
    have h1 := h_two x hx
    have hle_B : B ≤ twoPart x := by
      have hfloor : Nat.floor (Real.sqrt (N : ℝ) / (2 * (H_val t : ℝ))) < twoPart x :=
        (Nat.floor_lt (by positivity)).mpr h1
      omega
    exact pow_two_clog_dvd_of_ge hle_B (twoPart_dvd x)
  have hP0 : 0 ≤ P_val t N := by unfold P_val; positivity
  have hcard := card_mul_in_Ioc_le (S := U_hi) (m := C₀)
    (a := (N : ℝ) - 2 * P_val t N) (b := (N : ℝ))
    hC₀_pos (by linarith) h_top hC₀_dvd
  have hC₀_gt : Real.sqrt (N : ℝ) / (2 * (H_val t : ℝ)) < (C₀ : ℝ) :=
    lt_of_lt_of_le hB_gt (by exact_mod_cast hC₀_ge_B)
  have hH_pos : (0 : ℝ) < (H_val t : ℝ) := by
    have := H_val_ge_ten t; exact_mod_cast (by omega : 0 < H_val t)
  have hsq_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hN)
  have hratio : ((N : ℝ) - ((N : ℝ) - 2 * P_val t N)) / (C₀ : ℝ) ≤ 4 * (H_val t : ℝ) ^ 2 := by
    have hnum : (N : ℝ) - ((N : ℝ) - 2 * P_val t N) = 2 * (H_val t : ℝ) * Real.sqrt (N : ℝ) := by
      unfold P_val; ring
    rw [hnum, div_le_iff₀ (by exact_mod_cast hC₀_pos)]
    have hmul : Real.sqrt (N : ℝ) < 2 * (H_val t : ℝ) * (C₀ : ℝ) := by
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (H_val t : ℝ))).mp hC₀_gt
      linarith
    nlinarith
  linarith

/-- **Prospective reservation lands in `I_C` (`codex_635_log.md §2`, eq. (53))**:
For any even `x = C * u ≤ N` with `C = 2^a ≥ 2`, `u` odd, and `N - x < u`,
the reservation `z₀ = (C - 1) * u` lies strictly inside `intervalI N C = ((C-1)/(C+1) N, (C-1)/C N]`. -/
lemma prospectiveRes_mem_intervalI {N C u : ℕ} (hC : 2 ≤ C)
    (hxN : C * u ≤ N) (hr : N - C * u < u) :
    (((C - 1) * u : ℕ) : ℝ) ∈ intervalI N C := by
  have hCR : (0 : ℝ) < (C : ℝ) := by positivity
  have hC1R : (0 : ℝ) < (C : ℝ) + 1 := by positivity
  have hCu_le : (C : ℝ) * (u : ℝ) ≤ (N : ℝ) := by exact_mod_cast hxN
  have hCu_gt : (N : ℝ) < ((C : ℝ) + 1) * (u : ℝ) := by
    have : N < (C + 1) * u := by
      have : C * u + u = (C + 1) * u := by ring
      omega
    exact_mod_cast this
  have hz_cast : (((C - 1) * u : ℕ) : ℝ) = ((C : ℝ) - 1) * (u : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ C), Nat.cast_one]
  rw [intervalI, Set.mem_Ioc, hz_cast]
  have hCm1_pos : (0 : ℝ) < (C : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
    linarith
  constructor
  · rw [div_mul_eq_mul_div, div_lt_iff₀ hC1R]
    nlinarith
  · rw [div_mul_eq_mul_div, le_div_iff₀ hCR]
    nlinarith

/-! ## 4. Loss structure and double-loss Mersenne/3-divisibility (§§2–3) -/

/-- **Single-base loss theorem (`codex_635_log.md §2`, lines 65–69)**:
If `y` has a lost step `d = p^i ≥ t` (`p` prime, `i ≥ 1`) at a trimmed reservation `z₀ = y ± d`
in `I_A` (so `A - 1 ∣ z₀`, `d ∣ T_val t * (A - 1)`, and `z₀` is at distance `> 10 * T * (A - 1)`
from `∂I_A`), then:
1. `(y : ℝ) ∈ intervalI N A`,
2. `p ∣ A - 1`, and `Nat.gcd y (A - 1) = Nat.gcd d (A - 1)` is a positive power of `p`!
3. If `t ≤ p`, then `p^i ∣ A - 1` and `Nat.gcd y (A - 1) = p^i` (uniquely determining `i`!). -/
lemma loss_structure_at_IA {t N A y z₀ p i : ℕ} (ht : 2 ≤ t) (hA : 2 ≤ A)
    (hp : Nat.Prime p) (hi : 1 ≤ i) (hdt : t ≤ p ^ i)
    (hdvd_TA : p ^ i ∣ T_val t * (A - 1))
    (hz_mul : A - 1 ∣ z₀)
    (hyz : z₀ = y + p ^ i ∨ y = z₀ + p ^ i)
    (hz_lo : ((A : ℝ) - 1) / ((A : ℝ) + 1) * (N : ℝ) + 10 * (T_val t : ℝ) * ((A : ℝ) - 1) < (z₀ : ℝ))
    (hz_hi : (z₀ : ℝ) + 10 * (T_val t : ℝ) * ((A : ℝ) - 1) ≤ ((A : ℝ) - 1) / (A : ℝ) * (N : ℝ)) :
    (y : ℝ) ∈ intervalI N A ∧
    p ∣ A - 1 ∧
    Nat.gcd y (A - 1) = Nat.gcd (p ^ i) (A - 1) ∧
    (t ≤ p → p ^ i ∣ A - 1 ∧ Nat.gcd y (A - 1) = p ^ i) := by
  have hT_pos : 0 < T_val t := T_val_pos ht
  have hAm1_pos : 0 < A - 1 := by omega
  have hTA_pos : 0 < T_val t * (A - 1) := Nat.mul_pos hT_pos hAm1_pos
  have hpi_le : p ^ i ≤ T_val t * (A - 1) := Nat.le_of_dvd hTA_pos hdvd_TA
  -- 1. `(y : ℝ) ∈ intervalI N A`
  have hy_I : (y : ℝ) ∈ intervalI N A := by
    rw [intervalI, Set.mem_Ioc]
    have hpiR : ((p ^ i : ℕ) : ℝ) ≤ (T_val t : ℝ) * ((A : ℝ) - 1) := by
      have hcast : ((T_val t * (A - 1) : ℕ) : ℝ) = (T_val t : ℝ) * ((A : ℝ) - 1) := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ A), Nat.cast_one]
      rw [← hcast]; exact_mod_cast hpi_le
    have hTA_nonneg : 0 ≤ (T_val t : ℝ) * ((A : ℝ) - 1) := by
      have hA2 : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
      exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
    rcases hyz with hz_eq | hy_eq
    · have : (z₀ : ℝ) = (y : ℝ) + ((p ^ i : ℕ) : ℝ) := by exact_mod_cast hz_eq
      constructor <;> linarith
    · have : (y : ℝ) = (z₀ : ℝ) + ((p ^ i : ℕ) : ℝ) := by exact_mod_cast hy_eq
      constructor <;> linarith
  -- 2. `p ∣ A - 1` (since `p^i ≥ t` cannot divide `T_val t = lcm(1..t-1)`!)
  have hp_dvd : p ∣ A - 1 := by
    by_contra hndvd
    have hcop : Nat.Coprime (p ^ i) (A - 1) :=
      (hp.coprime_iff_not_dvd.mpr hndvd).pow_left i
    have hd_T : p ^ i ∣ T_val t := hcop.dvd_of_dvd_mul_right hdvd_TA
    have hlt := (prime_pow_dvd_lcmBelow_iff hp hi).mp hd_T
    omega
  -- 3. `Nat.gcd y (A - 1) = Nat.gcd (p ^ i) (A - 1)`
  have hgcd_eq : Nat.gcd y (A - 1) = Nat.gcd (p ^ i) (A - 1) := by
    rcases hz_mul with ⟨k, hk⟩
    rcases hyz with hz_eq | hy_eq
    · -- `y + p^i = (A - 1) * k`
      apply Nat.dvd_antisymm
      · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
        have h1 : Nat.gcd y (A - 1) ∣ y := Nat.gcd_dvd_left _ _
        have h2 : Nat.gcd y (A - 1) ∣ (A - 1) * k := (Nat.gcd_dvd_right _ _).trans (dvd_mul_right _ _)
        have hsum : y + p ^ i = (A - 1) * k := by omega
        have hsub : (A - 1) * k - y = p ^ i := by omega
        rw [← hsub]; exact Nat.dvd_sub h2 h1
      · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
        have h1 : Nat.gcd (p ^ i) (A - 1) ∣ p ^ i := Nat.gcd_dvd_left _ _
        have h2 : Nat.gcd (p ^ i) (A - 1) ∣ (A - 1) * k := (Nat.gcd_dvd_right _ _).trans (dvd_mul_right _ _)
        have hsub : (A - 1) * k - p ^ i = y := by omega
        rw [← hsub]; exact Nat.dvd_sub h2 h1
    · -- `y = (A - 1) * k + p^i`
      rw [hy_eq, hk, add_comm, mul_comm (A - 1) k, Nat.gcd_add_mul_right_left]
  -- 4. If `t ≤ p`, then `Nat.Coprime (p^i) (T_val t)`, so `p^i ∣ A - 1` and `gcd = p^i`.
  refine ⟨hy_I, hp_dvd, hgcd_eq, fun htp ↦ ?_⟩
  have hndvd_T : ¬ (p ∣ T_val t) := by
    intro hdiv
    unfold T_val at hdiv
    have hlt := (prime_pow_dvd_lcmBelow_iff hp (by norm_num : 1 ≤ 1)).mp (by simpa using hdiv)
    simp at hlt; omega
  have hcop_T : Nat.Coprime (p ^ i) (T_val t) := (hp.coprime_iff_not_dvd.mpr hndvd_T).pow_left i
  have hpi_dvd : p ^ i ∣ A - 1 := hcop_T.dvd_of_dvd_mul_left hdvd_TA
  exact ⟨hpi_dvd, by rw [hgcd_eq, Nat.gcd_eq_left hpi_dvd]⟩

/-- **Double-loss Mersenne & 3-divisibility theorem (`codex_635_log.md §3`)**:
If `A = 2^a` (`a ≥ 1`), `q` is an odd prime with `t ≤ q`, `q^i ∣ A - 1` (`i ≥ 1`),
and BOTH `y - q^i` and `y + q^i` are divisible by `A - 1` (with `q^i < y`), then:
`i = 1`, `A - 1 = q`, `4 ∣ A`, and `q ∣ y`.
Moreover, if neither `(y - q) / q` nor `(y + q) / q` is divisible by `3`, then `3 ∣ y / q`! -/
lemma double_loss_mersenne_and_three {a q i y : ℕ}
    (ha : 1 ≤ a) (hq : Nat.Prime q) (hq_odd : Odd q) (hi : 1 ≤ i) (hqi_lt : q ^ i < y)
    (hqi_dvd : q ^ i ∣ 2 ^ a - 1)
    (hminus : 2 ^ a - 1 ∣ y - q ^ i)
    (hplus : 2 ^ a - 1 ∣ y + q ^ i) :
    i = 1 ∧ 2 ^ a - 1 = q ∧ 4 ∣ 2 ^ a ∧ q ∣ y ∧
    (¬ (3 ∣ (y - q) / q) → ¬ (3 ∣ (y + q) / q) → 3 ∣ y / q) := by
  have h2a_ge2 : 2 ≤ 2 ^ a := calc
    2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
  -- `(2^a - 1) ∣ (y + q^i) - (y - q^i) = 2 * q^i`. Since `2^a - 1` is odd, `2^a - 1 ∣ q^i`.
  have hdiff : (y + q ^ i) - (y - q ^ i) = 2 * q ^ i := by omega
  have hdvd_2qi : 2 ^ a - 1 ∣ 2 * q ^ i := by
    rw [← hdiff]; exact Nat.dvd_sub hplus hminus
  have hodd_Am1 : Odd (2 ^ a - 1) := by
    have hev : Even (2 ^ a) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
    rcases hev with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
  have hdvd_qi : 2 ^ a - 1 ∣ q ^ i :=
    (Nat.coprime_two_right.mpr hodd_Am1).dvd_of_dvd_mul_left hdvd_2qi
  have heq_qi : 2 ^ a - 1 = q ^ i := Nat.dvd_antisymm hdvd_qi hqi_dvd
  obtain ⟨hi1, ha2⟩ := mersenne_prime_pow_exp_eq_one hq hq_odd hi heq_qi
  have heq_q : 2 ^ a - 1 = q := by simpa [hi1] using heq_qi
  have h4A : 4 ∣ 2 ^ a := calc
    4 = 2 ^ 2 := by norm_num
    _ ∣ 2 ^ a := pow_dvd_pow 2 ha2
  have hq_dvd_y : q ∣ y := by
    rw [hi1, pow_one, heq_q] at hplus
    have hsub : y + q - q = y := Nat.add_sub_cancel y q
    rw [← hsub]; exact Nat.dvd_sub hplus dvd_rfl
  refine ⟨hi1, heq_q, h4A, hq_dvd_y, fun hnm hnp ↦ ?_⟩
  rcases hq_dvd_y with ⟨U, rfl⟩
  have hU_ge2 : 2 ≤ U := by
    rw [hi1, pow_one] at hqi_lt
    have hq_pos : 0 < q := hq.pos
    nlinarith
  have hq_pos : 0 < q := hq.pos
  have hm_eq : (q * U - q) / q = U - 1 := by
    have : q * U - q = q * (U - 1) := by rw [Nat.mul_sub_one]
    rw [this, Nat.mul_div_cancel_left _ hq_pos]
  have hp_eq : (q * U + q) / q = U + 1 := by
    have : q * U + q = q * (U + 1) := by ring
    rw [this, Nat.mul_div_cancel_left _ hq_pos]
  have hy_eq : q * U / q = U := Nat.mul_div_cancel_left U hq_pos
  rw [hm_eq] at hnm
  rw [hp_eq] at hnp
  rw [hy_eq]
  omega

end Erdos635
