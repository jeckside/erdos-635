import Erdos635.Reservations
import Erdos635.CodexMarkerBridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Erdős Problem #635 — Ordinary Loss Classification, Eq. (4) Trimming & Winning Markers
(`paper/codex_635_log.md` §§3–5)

For fixed `t ≥ 2`, `N ≥ N₀_val t`, and an even independent set `S` (`IsEvenIndep t N S`),
this module defines:
1. `usualSteps t N z`: odd prime-power divisors `d ≥ t` of `z` that are not large primes.
2. Exact loss classification at each ordinary sender `y ∈ S` (`U₀_val t ≤ oddPart y`):
   - `hasLostBaseAt t N S y q i A`: lost sign(s) of prime power `q^i` (`q ≥ t` prime, `i ≥ 1`)
     at a retained reservation in `I_A`.
   - Uniqueness of `(q, i, A)` (`loss_triple_unique`) via `loss_structure_at_IA` + `intervalI_disjoint`.
   - `lostSignCount t N S y` (`∈ {0, 1, 2}`), `isRestoredOrd`, `isResetOrd` (Eq. (4) trimming).
   - Final parameters `qOrd`, `kOrd`, `QOrd`, `sOrd`.
3. Key structural theorems for every active marker (`sOrd x > 0`):
   - `sOrd_pos_bounds`: `kOrd x = log (qOrd x)`, `oddPart x ≤ K * twoPart x * qOrd x`, `4 ≤ twoPart x`,
     both `x ± oddPart x ∈ oddIcc N` and adjacent to `x`, Eq. (5) properties when `qOrd x > 1`,
     and ALL hypotheses of `marker_capacity_q_gt1` / `marker_capacity_q_eq1` & `denom_le_two_log_N`!
4. Winning marker selection at each slot `z ∈ oddIcc N`:
   - `isProspMarker`, `isStripReserved`, `hasRetainedMarker`, `markerWinner`,
     proving uniqueness and `twoPart x' ≤ twoPart (markerWinner z)` (plugging straight into
     `CodexMarkerBridge.removed_marker_sum`!).
-/

namespace Erdos635

open Finset Real
open scoped ArithmeticFunction

/-! ## 1. Usual Steps & Ordinary Loss Structure -/

/-- Every ordinary sender has no large prime dividing it. -/
lemma isOrdinary_not_hasLargePrime {t N x : ℕ} (hord : isOrdinary t N x) :
    ¬ hasLargePrime t N x := by
  rintro ⟨p, hp, hpx⟩
  by_cases hlt : N - x < p
  · exact hord.2.2 (Or.inl ⟨hord.1, p, hp, hpx, hlt⟩)
  · exact hord.2.1 ⟨hord.1, p, hp, hpx, by omega⟩

/-- All prime-power divisors `d ≥ t` of `z` that are not large primes `p > P`. -/
noncomputable def usualSteps (t N z : ℕ) : Finset ℕ :=
  open scoped Classical in
  z.divisors.filter (fun d ↦ t ≤ d ∧ IsPrimePow d ∧ ¬ isLargePrime t N d)

/-- `y` loses sign `σ` (`false` = minus `y - d`, `true` = plus `y + d`) at step `d`
to a retained reservation in `S`. -/
def isLostSign (t N : ℕ) (S : Finset ℕ) (y d : ℕ) (σ : Bool) : Prop :=
  if σ then isProhibitedStep t N S (y + d) d
  else d < y ∧ isProhibitedStep t N S (y - d) d

/-- `y` has at least one lost sign at prime-power step `q^i` (`q ≥ t` prime, `i ≥ 1`)
witnessed by a retained reservation with dyadic index `A = 2^a`. -/
def hasLostBaseAt (t N : ℕ) (S : Finset ℕ) (y q i A : ℕ) : Prop :=
  Nat.Prime q ∧ t ≤ q ∧ 1 ≤ i ∧ q ^ i ∣ oddPart y ∧
  (∃ a, 1 ≤ a ∧ A = 2 ^ a) ∧
  (y : ℝ) ∈ intervalI N A ∧
  q ^ i ∣ A - 1 ∧ Nat.gcd y (A - 1) = q ^ i ∧
  (isLostSign t N S y (q ^ i) false ∨ isLostSign t N S y (q ^ i) true)

/-- Extracting `hasLostBaseAt` from any lost usual sign `q^i` with prime `q ≥ t`. -/
lemma hasLostBaseAt_of_lostSign {t N y q i : ℕ} {σ : Bool} {S : Finset ℕ}
    (ht : 2 ≤ t) (hN : N₀_val t ≤ N) (hS : IsEvenIndep t N S)
    (_hy : y ∈ S) (hq : Nat.Prime q) (htq : t ≤ q) (hi : 1 ≤ i) (hqi_u : q ^ i ∣ oddPart y)
    (hlost : isLostSign t N S y (q ^ i) σ) :
    ∃ A, hasLostBaseAt t N S y q i A := by
  have hqi_ge_t : t ≤ q ^ i := le_trans htq (Nat.le_self_pow (by omega) q)
  have hqi_y : q ^ i ∣ y := hqi_u.trans (oddPart_dvd_self y)
  have hNpos : 0 < N := lt_of_lt_of_le (by omega : 0 < 1000000) ((N₀_ge_million t).trans hN)
  -- Extract the witnessing retained reservation `x_res` with `A = twoPart x_res`!
  have hproh : ∃ x_res z₀, isReservedBy t N S z₀ x_res ∧
      q ^ i ∣ T_val t * (twoPart x_res - 1) ∧ (z₀ = y + q ^ i ∨ y = z₀ + q ^ i) := by
    cases σ
    · rcases hlost with ⟨hlt, x_res, hres, hdvd⟩
      exact ⟨x_res, y - q ^ i, hres, hdvd, Or.inr (by omega)⟩
    · rcases hlost with ⟨x_res, hres, hdvd⟩
      exact ⟨x_res, y + q ^ i, hres, hdvd, Or.inl rfl⟩
  rcases hproh with ⟨x_res, z₀, hres, hdvd, hyz⟩
  have hx_mem := mem_Icc.mp (hS.1.1 hres.1)
  have hC_ge2 : 2 ≤ twoPart x_res := twoPart_ge_two_of_even hx_mem.1 (hS.2 x_res hres.1)
  have ha1 : 1 ≤ x_res.factorization 2 := by
    by_contra h0
    have h0' : x_res.factorization 2 = 0 := by omega
    unfold twoPart at hC_ge2; rw [h0', pow_zero] at hC_ge2; omega
  have hwell := hres.2.1.2.2
  rw [hres.2.2] at hwell
  have hz_mul : twoPart x_res - 1 ∣ z₀ := by
    rw [← hres.2.2]; exact dvd_mul_right _ _
  have hls := loss_structure_at_IA ht hC_ge2 hq hi hqi_ge_t hdvd hz_mul hyz hwell.1 hwell.2
  obtain ⟨hqi_A, hgcd⟩ := hls.2.2.2 htq
  refine ⟨twoPart x_res, hq, htq, hi, hqi_u, ⟨x_res.factorization 2, ha1, rfl⟩,
    hls.1, hqi_A, hgcd, ?_⟩
  cases σ
  · exact Or.inl hlost
  · exact Or.inr hlost

/-- **Uniqueness of `(q, i, A)`**: an integer `y` can have `hasLostBaseAt` for AT MOST ONE
triple `(q, i, A)`! -/
lemma loss_triple_unique {t N y q₁ i₁ A₁ q₂ i₂ A₂ : ℕ} {S : Finset ℕ}
    (hN : N₀_val t ≤ N)
    (h1 : hasLostBaseAt t N S y q₁ i₁ A₁)
    (h2 : hasLostBaseAt t N S y q₂ i₂ A₂) :
    q₁ = q₂ ∧ i₁ = i₂ ∧ A₁ = A₂ := by
  have hNpos : 0 < N := lt_of_lt_of_le (by omega : 0 < 1000000) ((N₀_ge_million t).trans hN)
  rcases h1.2.2.2.2.1 with ⟨a₁, ha₁, rfl⟩
  rcases h2.2.2.2.2.1 with ⟨a₂, ha₂, rfl⟩
  have ha_eq : a₁ = a₂ := by
    by_contra hne
    have hdisj := intervalI_disjoint hNpos ha₁ ha₂ hne
    exact Set.disjoint_left.mp hdisj h1.2.2.2.2.2.1 h2.2.2.2.2.2.1
  subst ha_eq
  have hpow_eq : q₁ ^ i₁ = q₂ ^ i₂ :=
    h1.2.2.2.2.2.2.2.1.symm.trans h2.2.2.2.2.2.2.2.1
  have hq_eq : q₁ = q₂ := by
    have hi1 : 1 ≤ i₁ := h1.2.2.1
    have h1_dvd : q₁ ∣ q₂ ^ i₂ := hpow_eq ▸ dvd_pow_self q₁ (by omega)
    have h1_q2 : q₁ ∣ q₂ := h1.1.dvd_of_dvd_pow h1_dvd
    exact (Nat.prime_dvd_prime_iff_eq h1.1 h2.1).mp h1_q2
  subst hq_eq
  have hi_eq : i₁ = i₂ := Nat.pow_right_injective h1.1.two_le hpow_eq
  exact ⟨rfl, hi_eq, rfl⟩

/-- `y` has at least one lost sign at a prime base `≥ t`. -/
def hasAnyLossGeT (t N : ℕ) (S : Finset ℕ) (y : ℕ) : Prop :=
  ∃ q i A, hasLostBaseAt t N S y q i A

/-- The unique witnessing loss triple `(q, i, A)` when `hasAnyLossGeT` holds, else `(1, 0, 2)`. -/
noncomputable def lossTriple (t N : ℕ) (S : Finset ℕ) (y : ℕ) : ℕ × ℕ × ℕ :=
  open scoped Classical in
  if h : hasAnyLossGeT t N S y then
    let q := Classical.choose h
    let hq := Classical.choose_spec h
    let i := Classical.choose hq
    let hi := Classical.choose_spec hq
    let A := Classical.choose hi
    (q, i, A)
  else (1, 0, 2)

noncomputable def lossQ (t N : ℕ) (S : Finset ℕ) (y : ℕ) : ℕ := (lossTriple t N S y).1
noncomputable def lossI (t N : ℕ) (S : Finset ℕ) (y : ℕ) : ℕ := (lossTriple t N S y).2.1
noncomputable def lossA (t N : ℕ) (S : Finset ℕ) (y : ℕ) : ℕ := (lossTriple t N S y).2.2

lemma lossTriple_spec {t N y : ℕ} {S : Finset ℕ} (h : hasAnyLossGeT t N S y) :
    hasLostBaseAt t N S y (lossQ t N S y) (lossI t N S y) (lossA t N S y) := by
  classical
  unfold lossQ lossI lossA lossTriple
  rw [dif_pos h]
  exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))

lemma lossTriple_eq_of {t N y q i A : ℕ} {S : Finset ℕ} (hN : N₀_val t ≤ N)
    (hl : hasLostBaseAt t N S y q i A) :
    lossQ t N S y = q ∧ lossI t N S y = i ∧ lossA t N S y = A := by
  have h : hasAnyLossGeT t N S y := ⟨q, i, A, hl⟩
  exact loss_triple_unique hN (lossTriple_spec h) hl

/-- Number of lost signs (`0, 1, 2`) at the unique prime base `≥ t`. -/
noncomputable def lostSignCount (t N : ℕ) (S : Finset ℕ) (y : ℕ) : ℕ :=
  open scoped Classical in
  if hasAnyLossGeT t N S y then
    let d := (lossQ t N S y) ^ (lossI t N S y)
    (if isLostSign t N S y d false then 1 else 0) +
    (if isLostSign t N S y d true then 1 else 0)
  else 0

/-- `y` is an ordinary double-loss sender restored via `y ± 3q` (§3, Eq. (2)). -/
def isRestoredOrd (t N : ℕ) (S : Finset ℕ) (y : ℕ) : Prop :=
  isOrdinary t N y ∧ U₀_val t ≤ oddPart y ∧ lostSignCount t N S y = 2 ∧ 4 ∣ y

/-- Preliminary loss parameter `k_prelim` (§4 line 85). -/
noncomputable def kPrelim (t N : ℕ) (S : Finset ℕ) (y : ℕ) : ℝ :=
  open scoped Classical in
  if lostSignCount t N S y = 0 then 0
  else if lostSignCount t N S y = 1 ∨ 4 ∣ y then Real.log (lossQ t N S y : ℝ)
  else 2 * Real.log (lossQ t N S y : ℝ)

/-- Preliminary supplement `s_prelim` (§4 line 88). -/
noncomputable def sPrelim (t N : ℕ) (S : Finset ℕ) (y : ℕ) : ℝ :=
  max 0 (1 / 2 - (Real.log (oddPart y : ℝ) - kPrelim t N S y / 2 - b₀_val t) / LVal y)

/-- Eq. (4) trimming / reset predicate (§4 lines 98–105): applies ONLY when
`isOrdinary`, `U₀ ≤ oddPart y`, `sPrelim y > 0`, and `hasAnyLossGeT`! -/
def isResetOrd (t N : ℕ) (S : Finset ℕ) (y : ℕ) : Prop :=
  isOrdinary t N y ∧ U₀_val t ≤ oddPart y ∧ 0 < sPrelim t N S y ∧ hasAnyLossGeT t N S y ∧
  let A := lossA t N S y
  let q := lossQ t N S y
  let C := twoPart y
  let W := 3 * P_val t N + 3 * (N : ℝ) / (C : ℝ)
  N ≤ A ^ 3 ∨
  ¬ (((A : ℝ) - 1) / ((A : ℝ) + 1) * (N : ℝ) + W < (y : ℝ) ∧
     (y : ℝ) + W < ((A : ℝ) - 1) / (A : ℝ) * (N : ℝ)) ∨
  η_val t * (N : ℝ) / ((A : ℝ) * Real.sqrt (q : ℝ)) ≤ (C : ℝ)

/-- Final loss prime `qOrd` (`1` if no loss or reset by Eq. (4), else `lossQ`). -/
noncomputable def qOrd (t N : ℕ) (S : Finset ℕ) (y : ℕ) : ℕ :=
  open scoped Classical in
  if ¬ hasAnyLossGeT t N S y ∨ isResetOrd t N S y then 1 else lossQ t N S y

/-- Final loss parameter `kOrd` (`0` if reset, else `kPrelim`). -/
noncomputable def kOrd (t N : ℕ) (S : Finset ℕ) (y : ℕ) : ℝ :=
  open scoped Classical in
  if isResetOrd t N S y then 0 else kPrelim t N S y

/-- Final ordinary denominator `QOrd` (§4 line 87). -/
noncomputable def QOrd (t N : ℕ) (S : Finset ℕ) (y : ℕ) : ℝ :=
  max (LVal y) (2 * Real.log (oddPart y : ℝ) - kOrd t N S y - 2 * b₀_val t)

/-- Final ordinary supplement `sOrd` (§4 line 88). -/
noncomputable def sOrd (t N : ℕ) (S : Finset ℕ) (y : ℕ) : ℝ :=
  max 0 (1 / 2 - (Real.log (oddPart y : ℝ) - kOrd t N S y / 2 - b₀_val t) / LVal y)

/-! ## 2. Basic Properties of `sPrelim`, `qOrd`, `kOrd`, `sOrd`, and Eq. (3) & (5) -/

lemma log_12_lt_three : Real.log 12 < 3 := by
  have h1 : (12 : ℝ) < Real.exp 3 := by
    have h4 : (2.5 : ℝ) ≤ Real.exp 1 := by
      have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 4
      simp [Finset.sum_range_succ, Nat.factorial] at this
      linarith
    have h5 : (2.5 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) h4 3
    rw [← Real.exp_nat_mul] at h5
    norm_num at h5
    linarith
  calc Real.log 12 < Real.log (Real.exp 3) := Real.log_lt_log (by norm_num) h1
    _ = 3 := Real.log_exp 3

lemma ten_K_le_H {t : ℕ} (ht : 2 ≤ t) : 10 * (K_val t : ℝ) ≤ (H_val t : ℝ) := by
  have hH_exp : (T_val t : ℝ) * Real.exp (a_val t + b₀_val t + 20) ≤ (H_val t : ℝ) := by
    unfold H_val
    have h1' := Nat.le_ceil (max (Real.sqrt (K_val t : ℝ) + 10)
      (max ((T_val t : ℝ) * Real.exp (a_val t + b₀_val t + 20)) (1 / η_val t + 10)))
    have h2' : (T_val t : ℝ) * Real.exp (a_val t + b₀_val t + 20) ≤
        max (Real.sqrt (K_val t : ℝ) + 10)
          (max ((T_val t : ℝ) * Real.exp (a_val t + b₀_val t + 20)) (1 / η_val t + 10)) :=
      (le_max_left _ _).trans (le_max_right _ _)
    push_cast; linarith
  have hT1 : (1 : ℝ) ≤ (T_val t : ℝ) := by exact_mod_cast T_val_pos ht
  have hK_pos' : (0 : ℝ) < (K_val t : ℝ) := by
    have := K_val_ge_seven t; exact_mod_cast (by omega : 0 < K_val t)
  have hlogK : 0 ≤ Real.log (K_val t : ℝ) := Real.log_nonneg (by exact_mod_cast K_val_ge_seven t)
  have hlog12 : 0 ≤ Real.log 12 := Real.log_nonneg (by norm_num)
  have ha_ge : Real.log (K_val t : ℝ) ≤ a_val t := by
    unfold a_val; linarith [b₀_val_nonneg ht, b_val_nonneg ht]
  have hexp_ge : (K_val t : ℝ) * Real.exp 20 ≤ Real.exp (a_val t + b₀_val t + 20) := by
    have hb0 := b₀_val_nonneg ht
    calc (K_val t : ℝ) * Real.exp 20
        = Real.exp (Real.log (K_val t : ℝ)) * Real.exp 20 := by rw [Real.exp_log hK_pos']
      _ = Real.exp (Real.log (K_val t : ℝ) + 20) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (a_val t + b₀_val t + 20) := Real.exp_le_exp.mpr (by linarith)
  have hexp20 : (10 : ℝ) ≤ Real.exp 20 := by
    have := Real.add_one_le_exp (20 : ℝ); linarith
  calc 10 * (K_val t : ℝ)
      = (K_val t : ℝ) * 10 := mul_comm _ _
    _ ≤ (K_val t : ℝ) * Real.exp 20 := mul_le_mul_of_nonneg_left hexp20 hK_pos'.le
    _ ≤ Real.exp (a_val t + b₀_val t + 20) := hexp_ge
    _ ≤ (T_val t : ℝ) * Real.exp (a_val t + b₀_val t + 20) :=
        le_mul_of_one_le_left (Real.exp_pos _).le hT1
    _ ≤ (H_val t : ℝ) := hH_exp

lemma six_x_le_twelve_K2_M2_q {x K C u M q : ℕ}
    (hK : 1 ≤ K) (hCu : C * u = x) (hu : u ≤ K * C * q) (hCM : 3 * C ≤ 4 * M) :
    6 * (x : ℝ) ≤ 12 * (K : ℝ) ^ 2 * (M : ℝ) ^ 2 * (q : ℝ) := by
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have huR : (u : ℝ) ≤ (K : ℝ) * (C : ℝ) * (q : ℝ) := by exact_mod_cast hu
  have hCuR : (x : ℝ) = (C : ℝ) * (u : ℝ) := by exact_mod_cast hCu.symm
  have hCR : (C : ℝ) ≤ (4 / 3 : ℝ) * (M : ℝ) := by
    have : 3 * (C : ℝ) ≤ 4 * (M : ℝ) := by exact_mod_cast hCM
    linarith
  have hC2 : (C : ℝ) ^ 2 ≤ (16 / 9 : ℝ) * (M : ℝ) ^ 2 := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg C) hCR 2
    rw [mul_pow] at h1; norm_num at h1; exact h1
  have hK2 : (K : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
  calc 6 * (x : ℝ)
      = 6 * ((C : ℝ) * (u : ℝ)) := by rw [hCuR]
    _ ≤ 6 * ((C : ℝ) * ((K : ℝ) * (C : ℝ) * (q : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left huR (Nat.cast_nonneg C)) (by norm_num)
    _ = 6 * (K : ℝ) * (C : ℝ) ^ 2 * (q : ℝ) := by ring
    _ ≤ 6 * (K : ℝ) ^ 2 * ((16 / 9 : ℝ) * (M : ℝ) ^ 2) * (q : ℝ) := by
        have h1 : 6 * (K : ℝ) * (C : ℝ) ^ 2 ≤ 6 * (K : ℝ) ^ 2 * ((16 / 9 : ℝ) * (M : ℝ) ^ 2) :=
          mul_le_mul (by linarith) hC2 (sq_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg q)
    _ ≤ 12 * (K : ℝ) ^ 2 * (M : ℝ) ^ 2 * (q : ℝ) := by
        have hnn : 0 ≤ (K : ℝ) ^ 2 * (M : ℝ) ^ 2 * (q : ℝ) := by positivity
        linarith

/-- For a double-loss sender with `twoPart y = 2` (`¬ 4 ∣ y`), `sPrelim y = 0` (§4 line 90)! -/
lemma double_loss_D2_sPrelim_zero {t N y : ℕ} {S : Finset ℕ}
    (ht : 2 ≤ t) (hN : N₀_val t ≤ N) (hS : IsEvenIndep t N S)
    (hy : y ∈ S) (h2 : lostSignCount t N S y = 2) (hndvd4 : ¬ 4 ∣ y) :
    sPrelim t N S y = 0 := by
  have hy_mem := mem_Icc.mp (hS.1.1 hy)
  have hC2 : twoPart y = 2 := by
    have hge2 := twoPart_ge_two_of_even hy_mem.1 (hS.2 y hy)
    have hlt4 : twoPart y < 4 := by
      by_contra hge4
      have h4 : 4 ∣ twoPart y := by
        unfold twoPart at hge4 ⊢
        have hk2 : 2 ≤ y.factorization 2 := by
          by_contra hk
          have : y.factorization 2 ≤ 1 := by omega
          have : 2 ^ y.factorization 2 ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) this
          omega
        exact (show 4 = 2 ^ 2 by norm_num) ▸ pow_dvd_pow 2 hk2
      exact hndvd4 (h4.trans (twoPart_dvd y))
    unfold twoPart at hge2 hlt4 ⊢
    have hk : y.factorization 2 = 1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h0 | h2'
      · have : y.factorization 2 = 0 := by omega
        rw [this, pow_zero] at hge2; omega
      · have : 4 ≤ 2 ^ y.factorization 2 :=
          (show 4 = 2 ^ 2 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
    rw [hk, pow_one]
  -- Extract `hasAnyLossGeT` and `q ≤ A - 1 ≤ √N / (2 H)`!
  have hany : hasAnyLossGeT t N S y := by
    by_contra hno
    unfold lostSignCount at h2
    rw [if_neg hno] at h2
    omega
  have hspec := lossTriple_spec hany
  set q := lossQ t N S y
  set A := lossA t N S y
  have hA_ge2 : 2 ≤ A := by
    rcases hspec.2.2.2.2.1 with ⟨a, ha, hAeq⟩
    rw [hAeq]
    exact (show 2 = 2 ^ 1 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) ha
  -- Since `y ∈ I_A`, `y > N / 3`, so `oddPart y = y / 2 > N / 6`!
  have hy_gt_N3 : (N : ℝ) / 3 < (y : ℝ) := by
    have h1 : (1 / 3 : ℝ) ≤ ((A : ℝ) - 1) / ((A : ℝ) + 1) := by
      have hA2 : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA_ge2
      rw [le_div_iff₀ (by linarith)]; linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) N)
    linarith [hspec.2.2.2.2.2.1.1]
  have hy_eq_2u : 2 * oddPart y = y := by
    have := twoPart_mul_oddPart y; rwa [hC2] at this
  have hu_gt : (N : ℝ) / 6 < (oddPart y : ℝ) := by
    have hR : 2 * (oddPart y : ℝ) = (y : ℝ) := by exact_mod_cast hy_eq_2u
    linarith
  -- Moreover, `A ≤ √N / (2 H)` because `y` lost a sign to a retained low-dyadic reservation in `I_A`!
  have hA_le : (A : ℝ) ≤ Real.sqrt (N : ℝ) / (2 * (H_val t : ℝ)) := by
    -- Witnessing reservation has `twoPart x_res = A` (by `intervalI_disjoint`) and `isLowDyadicUpper`!
    have hlost := hspec.2.2.2.2.2.2.2.2
    have hex : ∃ z₀ x_res, isReservedBy t N S z₀ x_res ∧
        q ^ lossI t N S y ∣ T_val t * (twoPart x_res - 1) ∧
        (z₀ = y + q ^ lossI t N S y ∨ y = z₀ + q ^ lossI t N S y) := by
      rcases hlost with ⟨hlt, x_res, hres, hdvd⟩ | ⟨x_res, hres, hdvd⟩
      · exact ⟨y - q ^ lossI t N S y, x_res, hres, hdvd, Or.inr (by omega)⟩
      · exact ⟨y + q ^ lossI t N S y, x_res, hres, hdvd, Or.inl rfl⟩
    rcases hex with ⟨z₀, x_res, hres, hdvd, hyz⟩
    have hx_mem := mem_Icc.mp (hS.1.1 hres.1)
    have hCx_ge2 := twoPart_ge_two_of_even hx_mem.1 (hS.2 x_res hres.1)
    have hwell := hres.2.1.2.2
    rw [hres.2.2] at hwell
    have hi1 : 1 ≤ lossI t N S y := hspec.2.2.1
    have hqi_ge_t : t ≤ q ^ lossI t N S y :=
      le_trans hspec.2.1 (Nat.le_self_pow (by omega) q)
    have hls := loss_structure_at_IA ht hCx_ge2 hspec.1 hi1 hqi_ge_t
      hdvd (by rw [← hres.2.2]; exact dvd_mul_right _ _) hyz hwell.1 hwell.2
    -- Now `y ∈ I_{twoPart x_res}` AND `y ∈ I_A`, so `twoPart x_res = A`!
    have hNpos : 0 < N := lt_of_lt_of_le (by omega : 0 < 1000000) ((N₀_ge_million t).trans hN)
    rcases hspec.2.2.2.2.1 with ⟨a, ha, hAeq⟩
    have hfx1 : 1 ≤ x_res.factorization 2 := by
      by_contra h0
      have h0' : x_res.factorization 2 = 0 := by omega
      unfold twoPart at hCx_ge2; rw [h0', pow_zero] at hCx_ge2; omega
    have ha_eq : x_res.factorization 2 = a := by
      by_contra hne
      have hdisj := intervalI_disjoint hNpos hfx1 ha hne
      have h1 : (y : ℝ) ∈ intervalI N (2 ^ x_res.factorization 2) := hls.1
      have h2' : (y : ℝ) ∈ intervalI N (2 ^ a) := by rw [← hAeq]; exact hspec.2.2.2.2.2.1
      exact Set.disjoint_left.mp hdisj h1 h2'
    have htx_A : twoPart x_res = A := by unfold twoPart; rw [ha_eq, hAeq]
    rw [← htx_A]
    exact hres.2.1.1.2
  -- So `q ≤ A < √N / (2 H)`, hence `oddPart y / q > (N / 6) / (√N / (2 H)) = H √N / 3 > 6 e^{b₀} √N`!
  have hq_le_A : (q : ℝ) ≤ (A : ℝ) := by
    have hi1 : 1 ≤ lossI t N S y := hspec.2.2.1
    have hq_dvd : q ∣ A - 1 :=
      (dvd_pow_self q (by omega : lossI t N S y ≠ 0)).trans hspec.2.2.2.2.2.2.1
    have hq_le : q ≤ A - 1 := Nat.le_of_dvd (by omega) hq_dvd
    have : q ≤ A := by omega
    exact_mod_cast this
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have := (N₀_ge_million t).trans hN; exact_mod_cast (by omega : 0 < N)
  have hH_pos : (0 : ℝ) < (H_val t : ℝ) := by
    have := H_val_ge_ten t; exact_mod_cast (by omega : 0 < H_val t)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hspec.1.pos
  have hu_pos : (0 : ℝ) < (oddPart y : ℝ) := by linarith
  have hk_eq : kPrelim t N S y = 2 * Real.log (q : ℝ) := by
    unfold kPrelim
    rw [if_neg (by omega), if_neg (by push Not; exact ⟨by omega, hndvd4⟩)]
  -- Show `1/2 - (log u - log q - b₀) / LVal y ≤ 0`, i.e., `LVal y ≤ 2 * (log u - log q - b₀)`,
  -- i.e., `6 * y * q^2 * exp(2 b₀) ≤ u^2`!
  have hL_pos : 0 < LVal y := by
    unfold LVal
    have : (1 : ℝ) < 6 * (y : ℝ) := by
      have : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy_mem.1
      linarith
    exact Real.log_pos this
  unfold sPrelim
  rw [hk_eq, max_eq_left_iff]
  rw [sub_nonpos, le_div_iff₀ hL_pos]
  -- Goal: `(1 / 2) * LVal y ≤ log u - (2 * log q) / 2 - b₀`, i.e. `log(6 y) ≤ 2 log u - 2 log q - 2 b₀`!
  have hy_le_N : (y : ℝ) ≤ (N : ℝ) := by exact_mod_cast hy_mem.2
  have h6exp : 6 * Real.exp (2 * b₀_val t) ≤ (K_val t : ℝ) := six_exp_le_K_val t
  have h10K_le_H : 10 * (K_val t : ℝ) ≤ (H_val t : ℝ) := ten_K_le_H ht
  have hH10 : (10 : ℝ) ≤ (H_val t : ℝ) := by exact_mod_cast H_val_ge_ten t
  have hK_le_H2 : (K_val t : ℝ) < (H_val t : ℝ) ^ 2 / 10 := by
    have hK_nn : (0 : ℝ) ≤ (K_val t : ℝ) := Nat.cast_nonneg _
    have hH2_ge : 10 * (H_val t : ℝ) ≤ (H_val t : ℝ) ^ 2 := by
      have : (10 : ℝ) * (H_val t : ℝ) ≤ (H_val t : ℝ) * (H_val t : ℝ) :=
        mul_le_mul_of_nonneg_right hH10 hH_pos.le
      rwa [sq]
    linarith
  -- Now `6 * y * q^2 * exp(2 b₀) ≤ u^2`!
  have hy_posR : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy_mem.1
  have hq2_le : (q : ℝ) ^ 2 ≤ (N : ℝ) / (4 * (H_val t : ℝ) ^ 2) := by
    have hq_le' : (q : ℝ) ≤ Real.sqrt (N : ℝ) / (2 * (H_val t : ℝ)) := hq_le_A.trans hA_le
    have hsq := pow_le_pow_left₀ hq_pos.le hq_le' 2
    rw [div_pow, Real.sq_sqrt hNpos.le] at hsq
    have hrew : (2 * (H_val t : ℝ)) ^ 2 = 4 * (H_val t : ℝ) ^ 2 := by ring
    rwa [hrew] at hsq
  have hineq : 6 * (y : ℝ) * (q : ℝ) ^ 2 * Real.exp (2 * b₀_val t) ≤ (oddPart y : ℝ) ^ 2 := by
    have h1 : 6 * (y : ℝ) * (q : ℝ) ^ 2 * Real.exp (2 * b₀_val t) =
        (y : ℝ) * (6 * Real.exp (2 * b₀_val t)) * (q : ℝ) ^ 2 := by ring
    rw [h1]
    have h2 : (y : ℝ) * (6 * Real.exp (2 * b₀_val t)) * (q : ℝ) ^ 2 ≤
        (N : ℝ) * (K_val t : ℝ) * ((N : ℝ) / (4 * (H_val t : ℝ) ^ 2)) := by
      have h_a : (y : ℝ) * (6 * Real.exp (2 * b₀_val t)) ≤ (N : ℝ) * (K_val t : ℝ) :=
        mul_le_mul hy_le_N h6exp (by positivity) hNpos.le
      exact mul_le_mul h_a hq2_le (by positivity) (by positivity)
    have h4 : (K_val t : ℝ) / (4 * (H_val t : ℝ) ^ 2) ≤ 1 / 40 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have h5 : (N : ℝ) ^ 2 / 36 ≤ (oddPart y : ℝ) ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hu_gt.le 2
      rw [div_pow] at hsq; norm_num at hsq; exact hsq
    have h6 : (N : ℝ) * (K_val t : ℝ) * ((N : ℝ) / (4 * (H_val t : ℝ) ^ 2)) ≤ (N : ℝ) ^ 2 / 40 := by
      have hrew : (N : ℝ) * (K_val t : ℝ) * ((N : ℝ) / (4 * (H_val t : ℝ) ^ 2)) =
          (N : ℝ) ^ 2 * ((K_val t : ℝ) / (4 * (H_val t : ℝ) ^ 2)) := by ring
      rw [hrew]
      have := mul_le_mul_of_nonneg_left h4 (sq_nonneg (N : ℝ))
      linarith
    have hN2_nn : (0 : ℝ) ≤ (N : ℝ) ^ 2 := sq_nonneg (N : ℝ)
    linarith
  have hlog := Real.log_le_log (by positivity) hineq
  rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_exp, Real.log_pow] at hlog
  unfold LVal
  push_cast at hlog
  linarith

/-- **Key structural theorem for every active marker (`sOrd x > 0`)**:
For `x ∈ S` ordinary with `U₀_val t ≤ oddPart x` and `0 < sOrd t N S x`:
1. `kOrd x = Real.log (qOrd x)` (never `2 log q`), `1 ≤ qOrd x`, `qOrd x ∣ oddPart x`,
2. `oddPart x ≤ K_val t * twoPart x * qOrd x` (Eq. (3)),
3. `4 ≤ twoPart x`,
4. For `M ∈ {twoPart x - 1, twoPart x + 1}`, `z = M * oddPart x` satisfies:
   - `z ∈ oddIcc N` and `Adj t x z`,
   - `2 * log M + log (qOrd x) + a_val t ≤ 2 * log N`,
   - ALL hypotheses of `marker_capacity_q_gt1` (when `1 < qOrd x`) or `marker_capacity_q_eq1` (when `qOrd x = 1`)! -/
theorem active_marker_props {t N x : ℕ} {S : Finset ℕ}
    (ht : 2 ≤ t) (hN : N₀_val t ≤ N) (hS : IsEvenIndep t N S)
    (hx : x ∈ S) (hord : isOrdinary t N x) (hu0 : U₀_val t ≤ oddPart x)
    (hs : 0 < sOrd t N S x) :
    kOrd t N S x = Real.log (qOrd t N S x : ℝ) ∧
    1 ≤ qOrd t N S x ∧
    qOrd t N S x ∣ oddPart x ∧
    oddPart x ≤ K_val t * twoPart x * qOrd t N S x ∧
    4 ≤ twoPart x ∧
    (∀ M : ℕ, (M = twoPart x - 1 ∨ M = twoPart x + 1) →
      let z := M * oddPart x
      let q := qOrd t N S x
      z ∈ oddIcc N ∧ Adj t x z ∧
      2 * Real.log (M : ℝ) + Real.log (q : ℝ) + a_val t ≤ 2 * Real.log (N : ℝ) ∧
      (1 < q →
        Real.log (M : ℝ) / (2 * Real.log (M : ℝ) + Real.log (q : ℝ) + a_val t) +
        Real.log (q : ℝ) / (2 * Real.log (M : ℝ) + Real.log (q : ℝ) - b_val t) +
        (Real.log (oddPart x : ℝ) - Real.log (q : ℝ)) / JVal N z + sOrd t N S x ≤ 1) ∧
      (q = 1 →
        Real.log (M : ℝ) / (2 * Real.log (M : ℝ) + a_val t) +
        Real.log (oddPart x : ℝ) / JVal N z + sOrd t N S x ≤ 1)) := by
  have hx_mem := mem_Icc.mp (hS.1.1 hx)
  have hC_ge2 : 2 ≤ twoPart x := twoPart_ge_two_of_even hx_mem.1 (hS.2 x hx)
  have hCu : twoPart x * oddPart x = x := twoPart_mul_oddPart x
  have hu_pos : 0 < oddPart x := by
    have : t ≤ U₀_val t := le_max_left _ _; omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have := (N₀_ge_million t).trans hN; exact_mod_cast (by omega : 0 < N)
  -- First, prove `kOrd x = log (qOrd x)` AND `1 ≤ qOrd x` AND `qOrd x ∣ oddPart x`!
  have hk_q : kOrd t N S x = Real.log (qOrd t N S x : ℝ) ∧ 1 ≤ qOrd t N S x ∧ qOrd t N S x ∣ oddPart x := by
    classical
    by_cases hres : isResetOrd t N S x
    · unfold kOrd qOrd
      rw [if_pos hres, if_pos (Or.inr hres)]
      exact ⟨by simp, le_rfl, one_dvd _⟩
    · by_cases hany : hasAnyLossGeT t N S x
      · unfold kOrd qOrd
        rw [if_neg hres, if_neg (by push Not; exact ⟨hany, hres⟩)]
        have hspec := lossTriple_spec hany
        have hi1 : 1 ≤ lossI t N S x := hspec.2.2.1
        have hq_ge1 : 1 ≤ lossQ t N S x := hspec.1.one_le
        have hq_dvd : lossQ t N S x ∣ oddPart x :=
          (dvd_pow_self _ (by omega : lossI t N S x ≠ 0)).trans hspec.2.2.2.1
        have hcnt_pos : lostSignCount t N S x ≠ 0 := by
          unfold lostSignCount
          rw [if_pos hany]
          dsimp only
          rcases hspec.2.2.2.2.2.2.2.2 with hl | hr
          · rw [if_pos hl]; omega
          · rw [if_pos hr]; omega
        have hnot_D2 : lostSignCount t N S x = 1 ∨ 4 ∣ x := by
          by_contra hbad
          push Not at hbad
          have hcnt_le2 : lostSignCount t N S x ≤ 2 := by
            unfold lostSignCount; rw [if_pos hany]; dsimp only
            split_ifs <;> omega
          have hcnt2 : lostSignCount t N S x = 2 := by omega
          have hsp0 := double_loss_D2_sPrelim_zero ht hN hS hx hcnt2 hbad.2
          have hs_eq : sOrd t N S x = sPrelim t N S x := by
            unfold sOrd sPrelim kOrd; rw [if_neg hres]
          linarith
        unfold kPrelim
        rw [if_neg hcnt_pos, if_pos hnot_D2]
        exact ⟨rfl, hq_ge1, hq_dvd⟩
      · unfold kOrd qOrd
        rw [if_neg hres, if_pos (Or.inl hany)]
        have hcnt0 : lostSignCount t N S x = 0 := by unfold lostSignCount; rw [if_neg hany]
        unfold kPrelim
        rw [if_pos hcnt0]
        exact ⟨by simp, le_rfl, one_dvd _⟩
  obtain ⟨hk_eq, hq_ge1, hq_dvd⟩ := hk_q
  set q := qOrd t N S x
  set C := twoPart x
  set u := oddPart x
  -- Derive `u ≤ K * C * q` directly from `CodexMarkerBridge.SupplementBound.active`!
  have hs_bound : Collision.SupplementBound x q (b₀_val t) (sOrd t N S x) := by
    refine ⟨hs.le, ?_⟩
    unfold sOrd at hs ⊢
    rw [hk_eq] at hs ⊢
    have hpos_inner : 0 < 1 / 2 - (Real.log (u : ℝ) - Real.log (q : ℝ) / 2 - b₀_val t) / LVal x := by
      by_contra hle; push Not at hle; rw [max_eq_left hle] at hs; linarith
    rw [max_eq_right hpos_inner.le]
    rfl
  have hu_le_KCq : u ≤ K_val t * C * q :=
    hs_bound.active hx_mem.1 hq_ge1 (six_exp_le_K_val t)
  -- Show `4 ≤ C` (rule out `C = 2`):
  have hC_ge4 : 4 ≤ C := by
    by_contra hlt4
    have hC2 : C = 2 := by
      unfold C twoPart at hC_ge2 hlt4 ⊢
      have hk : x.factorization 2 = 1 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h0 | h2'
        · have : x.factorization 2 = 0 := by omega
          rw [this, pow_zero] at hC_ge2; omega
        · have : 4 ≤ 2 ^ x.factorization 2 :=
            (show 4 = 2 ^ 2 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
      rw [hk, pow_one]
    by_cases hq1 : q = 1
    · -- `u ≤ 2 * K < U₀ ≤ u`!
      have h2K : 2 * K_val t + 10 ≤ U₀_val t :=
        (le_max_right _ _).trans (le_max_right _ _)
      rw [hC2, hq1, mul_one] at hu_le_KCq
      omega
    · -- `q > 1`: `x` is not reset, so `x ∈ I_A` (`A^3 < N`), `y > N / 3`, `u = x / 2 > N / 6`,
      -- while `q ≤ A < N^(1/3)`, so `u ≤ 2 * K * q < 2 * K * N^(1/3) < N / 6`, contradiction!
      have hany : hasAnyLossGeT t N S x := by
        by_contra hno
        apply hq1
        classical
        unfold q qOrd
        rw [if_pos (Or.inl hno)]
      have hnot_res : ¬ isResetOrd t N S x := by
        intro hr
        apply hq1
        classical
        unfold q qOrd
        rw [if_pos (Or.inr hr)]
      have hq_eq_loss : q = lossQ t N S x := by
        classical
        unfold q qOrd
        rw [if_neg (by push Not; exact ⟨hany, hnot_res⟩)]
      have hspec := lossTriple_spec hany
      have hi1 : 1 ≤ lossI t N S x := hspec.2.2.1
      have hsp_pos : 0 < sPrelim t N S x := by
        classical
        unfold sOrd kOrd at hs
        unfold sPrelim
        rwa [if_neg hnot_res] at hs
      have hA3_lt : lossA t N S x ^ 3 < N := by
        by_contra hge
        exact hnot_res ⟨hord, hu0, hsp_pos, hany, Or.inl (by omega)⟩
      have hA_ge2 : 2 ≤ lossA t N S x := by
        rcases hspec.2.2.2.2.1 with ⟨a, ha, hAeq⟩
        rw [hAeq]
        exact (show 2 = 2 ^ 1 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) ha
      have hq_lt_A : q < lossA t N S x := by
        rw [hq_eq_loss]
        have hd : lossQ t N S x ∣ lossA t N S x - 1 :=
          (dvd_pow_self _ (by omega : lossI t N S x ≠ 0)).trans hspec.2.2.2.2.2.2.1
        have := Nat.le_of_dvd (by omega) hd
        omega
      have hx_gt_N3 : (N : ℝ) / 3 < (x : ℝ) := by
        have h1 : (1 / 3 : ℝ) ≤ ((lossA t N S x : ℝ) - 1) / ((lossA t N S x : ℝ) + 1) := by
          have : (2 : ℝ) ≤ (lossA t N S x : ℝ) := by exact_mod_cast hA_ge2
          rw [le_div_iff₀ (by linarith)]; linarith
        have h2 := mul_le_mul_of_nonneg_right h1 hNpos.le
        linarith [hspec.2.2.2.2.2.1.1]
      have hu_gt_N6 : N < 6 * u := by
        have hx2u : (x : ℝ) = 2 * (u : ℝ) := by exact_mod_cast (by rw [← hCu, hC2] : x = 2 * u)
        have : (N : ℝ) < 6 * (u : ℝ) := by linarith
        exact_mod_cast this
      have hK6 : 100 * (K_val t) ^ 6 ≤ N :=
        ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hN
      -- `N < 6 * u ≤ 12 * K * q < 12 * K * A`, cube: `N^3 < 1728 * K^3 * A^3 < 1728 * K^3 * N`,
      -- so `N^2 < 1728 * K^3`, contradicting `N ≥ 100 * K^6` and `N ≥ 10^6`!
      have hN_lt : N < 12 * K_val t * lossA t N S x := by
        rw [hC2] at hu_le_KCq
        have h1 : u ≤ 2 * K_val t * lossA t N S x := by
          calc u ≤ K_val t * 2 * q := hu_le_KCq
            _ ≤ K_val t * 2 * lossA t N S x := Nat.mul_le_mul_left _ hq_lt_A.le
            _ = 2 * K_val t * lossA t N S x := by ring
        calc N < 6 * u := hu_gt_N6
          _ ≤ 6 * (2 * K_val t * lossA t N S x) := Nat.mul_le_mul_left 6 h1
          _ = 12 * K_val t * lossA t N S x := by ring
      have hcube : N ^ 3 < (12 * K_val t) ^ 3 * (lossA t N S x) ^ 3 := by
        calc N ^ 3 < (12 * K_val t * lossA t N S x) ^ 3 := Nat.pow_lt_pow_left hN_lt (by norm_num)
          _ = (12 * K_val t) ^ 3 * (lossA t N S x) ^ 3 := Nat.mul_pow _ _ 3
      have hN2 : N ^ 2 < 1728 * (K_val t) ^ 3 := by
        have h1 : N ^ 3 < (12 * K_val t) ^ 3 * N :=
          lt_of_lt_of_le hcube (Nat.mul_le_mul_left _ hA3_lt.le)
        have h2 : N ^ 2 * N < (12 * K_val t) ^ 3 * N := by
          have : N ^ 2 * N = N ^ 3 := by ring
          rwa [this]
        have h3 := Nat.lt_of_mul_lt_mul_right h2
        have h4 : (12 * K_val t) ^ 3 = 1728 * (K_val t) ^ 3 := by ring
        omega
      have hN1m : 1000000 ≤ N := (N₀_ge_million t).trans hN
      have hK1 : 1 ≤ K_val t := K_val_ge_seven t
      have hK3_le : (K_val t) ^ 3 ≤ (K_val t) ^ 6 :=
        Nat.pow_le_pow_right hK1 (by norm_num)
      have hN_ge_100K3 : 100 * (K_val t) ^ 3 ≤ N := le_trans (Nat.mul_le_mul_left 100 hK3_le) hK6
      have hN2_ge : 1000000 * (100 * (K_val t) ^ 3) ≤ N ^ 2 := by
        calc 1000000 * (100 * (K_val t) ^ 3) ≤ N * N := Nat.mul_le_mul hN1m hN_ge_100K3
          _ = N ^ 2 := (sq N).symm
      omega
  refine ⟨hk_eq, hq_ge1, hq_dvd, hu_le_KCq, hC_ge4, ?_⟩
  -- Now prove ALL marker properties for `M ∈ {C - 1, C + 1}`!
  intro M hM
  set z := M * u
  have hM_ge3 : 3 ≤ M := by rcases hM with rfl | rfl <;> omega
  have hM_pos : 0 < M := by omega
  have hz_pos : 0 < z := Nat.mul_pos hM_pos hu_pos
  have hM_odd : Odd M := by
    have hC_ev : Even C := even_iff_two_dvd.mpr ((show 2 ∣ 4 by norm_num).trans (by
      unfold C twoPart at hC_ge4 ⊢
      have hk2 : 2 ≤ x.factorization 2 := by
        by_contra hk
        have : x.factorization 2 ≤ 1 := by omega
        have : 2 ^ x.factorization 2 ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) this
        omega
      exact (show 4 = 2 ^ 2 by norm_num) ▸ pow_dvd_pow 2 hk2))
    rcases hC_ev with ⟨m, hm⟩
    rcases hM with rfl | rfl
    · exact ⟨m - 1, by omega⟩
    · exact ⟨m, by omega⟩
  have hz_odd : Odd z := hM_odd.mul (odd_oddPart (by omega : x ≠ 0))
  -- Show `z ≤ N` (for `q = 1`: `u ≤ √(K N) < P ≤ N - x`; for `q > 1`: Eq. (5) puts `z ∈ I_A ⊆ [1, N]`!)
  have hz_le_N : z ≤ N := by
    rcases hM with rfl | rfl
    · have : (C - 1) * u ≤ C * u := Nat.mul_le_mul_right u (by omega)
      omega
    · have hz_eq : (C + 1) * u = x + u := by rw [add_mul, one_mul, hCu]
      change (C + 1) * u ≤ N
      rw [hz_eq]
      by_cases hq1 : q = 1
      · -- `q = 1`: `u^2 ≤ (K C) * u = K x ≤ K N`, so `u ≤ √(K N) < H √N = P ≤ N - x`!
        have hu2 : u * u ≤ K_val t * N := by
          rw [hq1, mul_one] at hu_le_KCq
          calc u * u ≤ (K_val t * C) * u := Nat.mul_le_mul_right u hu_le_KCq
            _ = K_val t * (C * u) := by ring
            _ = K_val t * x := by rw [hCu]
            _ ≤ K_val t * N := Nat.mul_le_mul_left _ hx_mem.2
        have hH_gt : Real.sqrt (K_val t : ℝ) + 10 ≤ (H_val t : ℝ) := by
          unfold H_val
          have h1 := Nat.le_ceil (max (Real.sqrt (K_val t : ℝ) + 10)
            (max ((T_val t : ℝ) * Real.exp (a_val t + b₀_val t + 20)) (1 / η_val t + 10)))
          have h2 : Real.sqrt (K_val t : ℝ) + 10 ≤
              max (Real.sqrt (K_val t : ℝ) + 10)
                (max ((T_val t : ℝ) * Real.exp (a_val t + b₀_val t + 20)) (1 / η_val t + 10)) :=
            le_max_left _ _
          push_cast; linarith
        have hu_lt_P : (u : ℝ) < P_val t N := by
          have hu2R : (u : ℝ) ^ 2 ≤ (K_val t : ℝ) * (N : ℝ) := by
            have : ((u * u : ℕ) : ℝ) ≤ ((K_val t * N : ℕ) : ℝ) := by exact_mod_cast hu2
            rw [Nat.cast_mul, Nat.cast_mul, ← sq] at this; exact this
          have hP2 : (K_val t : ℝ) * (N : ℝ) < (P_val t N) ^ 2 := by
            unfold P_val
            rw [mul_pow, Real.sq_sqrt hNpos.le]
            have hKlt : (K_val t : ℝ) < (H_val t : ℝ) ^ 2 := by
              have hsqK := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (K_val t))
              have hsq_lt : Real.sqrt (K_val t : ℝ) < (H_val t : ℝ) := by linarith
              have := pow_lt_pow_left₀ hsq_lt (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
              rwa [hsqK] at this
            exact mul_lt_mul_of_pos_right hKlt hNpos
          have hH_posR : (0 : ℝ) < (H_val t : ℝ) := by
            have := H_val_ge_ten t; exact_mod_cast (by omega : 0 < H_val t)
          have hPpos : 0 < P_val t N := by unfold P_val; positivity
          have hlt2 : (u : ℝ) ^ 2 < (P_val t N) ^ 2 := lt_of_le_of_lt hu2R hP2
          by_contra hge
          push Not at hge
          have := pow_le_pow_left₀ hPpos.le hge 2
          linarith
        have hP_le_r : P_val t N ≤ ((N - x : ℕ) : ℝ) := by
          by_contra hlt
          push Not at hlt
          exact hord.2.2 (Or.inr (Or.inl ⟨hord.1, isOrdinary_not_hasLargePrime hord, hlt⟩))
        have hu_lt_r : u < N - x := by
          exact_mod_cast lt_of_lt_of_le hu_lt_P hP_le_r
        omega
      · -- `q > 1`: not reset, so Eq. (5) puts `(C + 1) * u ∈ intervalI N A ⊆ (0, N]`!
        have hany : hasAnyLossGeT t N S x := by
          by_contra hno
          apply hq1
          classical
          unfold q qOrd
          rw [if_pos (Or.inl hno)]
        have hnot_res : ¬ isResetOrd t N S x := by
          intro hr
          apply hq1
          classical
          unfold q qOrd
          rw [if_pos (Or.inr hr)]
        have hq_eq_loss : q = lossQ t N S x := by
          classical
          unfold q qOrd
          rw [if_neg (by push Not; exact ⟨hany, hnot_res⟩)]
        have hsp_pos : 0 < sPrelim t N S x := by
          classical
          unfold sOrd kOrd at hs
          unfold sPrelim
          rwa [if_neg hnot_res] at hs
        have hspec := lossTriple_spec hany
        have hA_ge2 : 2 ≤ lossA t N S x := by
          rcases hspec.2.2.2.2.1 with ⟨a, ha, hAeq⟩
          rw [hAeq]
          exact (show 2 = 2 ^ 1 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) ha
        have hnot_eq4 : ¬ (N ≤ lossA t N S x ^ 3 ∨
            ¬ (((lossA t N S x : ℝ) - 1) / ((lossA t N S x : ℝ) + 1) * (N : ℝ) +
                (3 * P_val t N + 3 * (N : ℝ) / (C : ℝ)) < (x : ℝ) ∧
              (x : ℝ) + (3 * P_val t N + 3 * (N : ℝ) / (C : ℝ)) <
                ((lossA t N S x : ℝ) - 1) / (lossA t N S x : ℝ) * (N : ℝ)) ∨
            η_val t * (N : ℝ) / ((lossA t N S x : ℝ) * Real.sqrt (lossQ t N S x : ℝ)) ≤ (C : ℝ)) :=
          fun hdisj ↦ hnot_res ⟨hord, hu0, hsp_pos, hany, hdisj⟩
        push Not at hnot_eq4
        obtain ⟨_, ⟨hdist_lo, hdist_hi⟩, hC_lt⟩ := hnot_eq4
        have heq5 := eq5_marker_properties (t := t) (N := N) (A := lossA t N S x)
          (C := C) (u := u) (M := C + 1) (q := lossQ t N S x)
          hA_ge2 (by omega) hspec.1.one_le (by rw [hCu]; exact hx_mem.2) (Or.inr rfl)
          (by rwa [hCu]) (by rwa [hCu]) hC_lt
        have hz_inI := heq5.1 0 (by simp; unfold P_val; positivity)
        simp only [add_zero] at hz_inI
        have hz_le_R : (((C + 1) * u : ℕ) : ℝ) ≤ (N : ℝ) := by
          have hfrac : ((lossA t N S x : ℝ) - 1) / (lossA t N S x : ℝ) ≤ 1 := by
            rw [div_le_one (by exact_mod_cast (by omega : 0 < lossA t N S x))]
            linarith
          have := mul_le_mul_of_nonneg_right hfrac hNpos.le
          linarith [hz_inI.2]
        have hz_le : (C + 1) * u ≤ N := by exact_mod_cast hz_le_R
        omega
  have hz_mem : z ∈ oddIcc N := mem_oddIcc_of hz_pos hz_le_N hz_odd
  have ht_le_u : t ≤ u := le_trans (le_max_left _ _) hu0
  have hadj : Adj t x z := by
    rcases hM with rfl | rfl
    · have hz_eq : z = x - u := by
        simp only [z]; rw [Nat.sub_mul, one_mul, hCu]
      rw [hz_eq]
      have hu_lt_x : u < x := by
        have : 2 * u ≤ C * u := Nat.mul_le_mul_right u (by omega)
        omega
      exact adj_of_sub_step hu_pos hu_lt_x ht_le_u (oddPart_dvd_self x)
    · have hz_eq : z = x + u := by
        simp only [z]; rw [add_mul, one_mul, hCu]
      rw [hz_eq]
      exact adj_of_add_step hu_pos ht_le_u (oddPart_dvd_self x)
  -- `2 * log M + log q + a_val t ≤ 2 * log N` via `denom_le_two_log_N`!
  have hu_ge_exp_a : Real.exp (a_val t) < (u : ℝ) := by
    have h1 : Nat.ceil (Real.exp (a_val t)) + 2 ≤ U₀_val t :=
      (le_max_left _ _).trans (le_max_right _ _)
    have h2 : Real.exp (a_val t) ≤ (Nat.ceil (Real.exp (a_val t)) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (Real.exp (a_val t)) : ℝ) + 2 ≤ (u : ℝ) := by exact_mod_cast (by omega : Nat.ceil (Real.exp (a_val t)) + 2 ≤ u)
    linarith
  have hq_le_u : q ≤ u := Nat.le_of_dvd hu_pos hq_dvd
  have hdenom : 2 * Real.log (M : ℝ) + Real.log (q : ℝ) + a_val t ≤ 2 * Real.log (N : ℝ) := by
    refine denom_le_two_log_N (by exact_mod_cast hM_pos) (by exact_mod_cast hq_ge1) hNpos ?_ ?_
    · have hMq : M * q ≤ N := (Nat.mul_le_mul_left M hq_le_u).trans hz_le_N
      exact_mod_cast hMq
    · have hMz : (M : ℝ) * (u : ℝ) ≤ (N : ℝ) := by exact_mod_cast hz_le_N
      have hM_posR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
      nlinarith
  -- Common bounds for BOTH `marker_capacity_q_gt1` and `marker_capacity_q_eq1`!
  have ha_pos : 0 < a_val t := a_val_pos ht
  have hb_nn : 0 ≤ b_val t := b_val_nonneg ht
  have hb0_nn : 0 ≤ b₀_val t := b₀_val_nonneg ht
  have hM_ge3R : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge3
  have hm_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by linarith)
  have hk_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq_ge1)
  have hklu : Real.log (q : ℝ) ≤ Real.log (u : ℝ) :=
    Real.log_le_log (by exact_mod_cast hq_ge1) (by exact_mod_cast hq_le_u)
  have hL_gt_a : a_val t < LVal x := by
    unfold LVal
    have hux : (u : ℝ) < 6 * (x : ℝ) := by
      have : u ≤ x := Nat.le_of_dvd hx_mem.1 (oddPart_dvd_self x)
      have h1 : (u : ℝ) ≤ (x : ℝ) := by exact_mod_cast this
      have h2 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx_mem.1
      linarith
    calc a_val t = Real.log (Real.exp (a_val t)) := (Real.log_exp _).symm
      _ < Real.log (6 * (x : ℝ)) := Real.log_lt_log (Real.exp_pos _) (lt_trans hu_ge_exp_a hux)
  have hL_pos : 0 < LVal x := lt_trans ha_pos hL_gt_a
  have hluL : Real.log (u : ℝ) ≤ LVal x := by
    unfold LVal
    have h1 : u ≤ 6 * x := by
      have := Nat.le_of_dvd hx_mem.1 (oddPart_dvd_self x); omega
    exact Real.log_le_log (by exact_mod_cast hu_pos) (by exact_mod_cast h1)
  have hJL : JVal N z ≤ LVal x := by
    unfold JVal LVal
    have h4z_pos : (0 : ℝ) < min (N : ℝ) (4 * (z : ℝ)) :=
      lt_min hNpos (by positivity)
    have h4z_le : min (N : ℝ) (4 * (z : ℝ)) ≤ 6 * (x : ℝ) := by
      refine (min_le_right _ _).trans ?_
      have hM_le : 4 * M ≤ 6 * C := by rcases hM with rfl | rfl <;> omega
      have : 4 * z ≤ 6 * x := by
        calc 4 * (M * u) = (4 * M) * u := by ring
          _ ≤ (6 * C) * u := Nat.mul_le_mul_right u hM_le
          _ = 6 * (C * u) := by ring
          _ = 6 * x := by rw [hCu]
      exact_mod_cast this
    exact Real.log_le_log h4z_pos h4z_le
  have hLJ : LVal x - JVal N z ≤ Real.log 12 := by
    unfold LVal JVal
    have hx_posR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
    have hmin_pos : (0 : ℝ) < min (N : ℝ) (4 * (z : ℝ)) := lt_min hNpos (by positivity)
    rw [← Real.log_div (by positivity) hmin_pos.ne']
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_iff₀ hmin_pos]
    have h1 : 6 * (x : ℝ) ≤ 12 * (N : ℝ) := by
      have hxN_R : (x : ℝ) ≤ (N : ℝ) := by exact_mod_cast hx_mem.2
      linarith
    have h2 : 6 * (x : ℝ) ≤ 12 * (4 * (z : ℝ)) := by
      have hC_le_2M : C ≤ 2 * M := by rcases hM with rfl | rfl <;> omega
      have hx2z : x ≤ 2 * z := by
        calc x = C * u := hCu.symm
          _ ≤ (2 * M) * u := Nat.mul_le_mul_right u hC_le_2M
          _ = 2 * z := by ring
      have hx2z_R : (x : ℝ) ≤ 2 * (z : ℝ) := by exact_mod_cast hx2z
      linarith
    exact le_min h1 h2 |>.trans (by rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 12)])
  have hlog12_lt : Real.log 12 < 3 := log_12_lt_three
  have ha_ge_1600 : 1600 ≤ a_val t := by
    unfold a_val
    have hK1 : 0 ≤ Real.log (K_val t : ℝ) := Real.log_nonneg (by exact_mod_cast K_val_ge_seven t)
    have h12 : 0 ≤ Real.log 12 := Real.log_nonneg (by norm_num)
    linarith
  have hJhalf : LVal x / 2 ≤ JVal N z := by linarith
  have hJ_pos : 0 < JVal N z := by linarith
  set c₁ : ℝ := 2 * Real.log (K_val t : ℝ) + Real.log 12
  have hc₁_nn : 0 ≤ c₁ := by
    have hK1 : 0 ≤ Real.log (K_val t : ℝ) := Real.log_nonneg (by exact_mod_cast K_val_ge_seven t)
    have h12 : 0 ≤ Real.log 12 := Real.log_nonneg (by norm_num)
    linarith
  have h2mk_lo : LVal x - c₁ ≤ 2 * Real.log (M : ℝ) + Real.log (q : ℝ) := by
    have hx_posR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
    have hK_posR : (0 : ℝ) < (K_val t : ℝ) := by
      have := K_val_ge_seven t; exact_mod_cast (by omega : 0 < K_val t)
    have hM_posR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
    have hq_posR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_ge1
    have hC_le : 3 * C ≤ 4 * M := by rcases hM with rfl | rfl <;> omega
    have h6x_le : 6 * (x : ℝ) ≤ 12 * (K_val t : ℝ) ^ 2 * (M : ℝ) ^ 2 * (q : ℝ) :=
      six_x_le_twelve_K2_M2_q (K_val_ge_seven t) hCu hu_le_KCq hC_le
    have hlog := Real.log_le_log (by positivity) h6x_le
    rw [Real.log_mul (by positivity) hq_posR.ne',
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by norm_num) (by positivity),
        Real.log_pow, Real.log_pow] at hlog
    unfold LVal
    rw [Real.log_mul (by norm_num) hx_posR.ne']
    push_cast at hlog
    linarith
  have h2mk_hi : 2 * Real.log (M : ℝ) + Real.log (q : ℝ) ≤ 3 * LVal x := by
    have hx_posR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
    have hM_posR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
    have hq_posR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_ge1
    have hM2q : (M : ℝ) ^ 2 * (q : ℝ) ≤ (6 * (x : ℝ)) ^ 3 := by
      have hMx : (M : ℝ) ≤ 6 * (x : ℝ) := by
        have h1 : M ≤ 2 * C := by rcases hM with rfl | rfl <;> omega
        have h2 : C ≤ x := Nat.le_of_dvd hx_mem.1 (twoPart_dvd x)
        exact_mod_cast (by omega : M ≤ 6 * x)
      have hqx : (q : ℝ) ≤ 6 * (x : ℝ) := by
        have : q ≤ x := hq_le_u.trans (Nat.le_of_dvd hx_mem.1 (oddPart_dvd_self x))
        exact_mod_cast (by omega : q ≤ 6 * x)
      calc (M : ℝ) ^ 2 * (q : ℝ)
          ≤ (6 * (x : ℝ)) ^ 2 * (6 * (x : ℝ)) :=
            mul_le_mul (pow_le_pow_left₀ hM_posR.le hMx 2) hqx hq_posR.le (by positivity)
        _ = (6 * (x : ℝ)) ^ 3 := by ring
    have hlog := Real.log_le_log (by positivity) hM2q
    rw [Real.log_mul (by positivity) hq_posR.ne', Real.log_pow, Real.log_pow] at hlog
    unfold LVal; push_cast at hlog; linarith
  have hmargin : c₁ + 2 * Real.log 12 + b₀_val t + 2 * b_val t ≤ a_val t / 80 := by
    unfold a_val c₁
    linarith
  have h2mk_b : LVal x / 2 ≤ 2 * Real.log (M : ℝ) + Real.log (q : ℝ) - b_val t := by
    have hcb : c₁ + b_val t ≤ a_val t / 80 := by
      have h12 : 0 ≤ Real.log 12 := Real.log_nonneg (by norm_num)
      linarith
    linarith
  have hs_val : sOrd t N S x = 1 / 2 - (Real.log (u : ℝ) - Real.log (q : ℝ) / 2 - b₀_val t) / LVal x := by
    unfold sOrd at hs ⊢
    rw [hk_eq] at hs ⊢
    have hpos_in : 0 < 1 / 2 - (Real.log (u : ℝ) - Real.log (q : ℝ) / 2 - b₀_val t) / LVal x := by
      by_contra hle; push Not at hle; rw [max_eq_left hle] at hs; linarith
    exact max_eq_right hpos_in.le
  refine ⟨hz_mem, hadj, hdenom, ?_, ?_⟩
  · -- Case `1 < q`: need `LVal x / 5 ≤ log M`, from `log q < (1/3) * log N < (1/3) * LVal x`!
    intro hq_gt1
    have hany : hasAnyLossGeT t N S x := by
      by_contra hno
      have : q = 1 := by
        classical
        unfold q qOrd
        rw [if_pos (Or.inl hno)]
      omega
    have hnot_res : ¬ isResetOrd t N S x := by
      intro hr
      have : q = 1 := by
        classical
        unfold q qOrd
        rw [if_pos (Or.inr hr)]
      omega
    have hq_eq_loss : q = lossQ t N S x := by
      classical
      unfold q qOrd
      rw [if_neg (by push Not; exact ⟨hany, hnot_res⟩)]
    have hsp_pos : 0 < sPrelim t N S x := by
      classical
      unfold sOrd kOrd at hs
      unfold sPrelim
      rwa [if_neg hnot_res] at hs
    have hspec := lossTriple_spec hany
    have hi1 : 1 ≤ lossI t N S x := hspec.2.2.1
    have hA_ge2 : 2 ≤ lossA t N S x := by
      rcases hspec.2.2.2.2.1 with ⟨a, ha, hAeq⟩
      rw [hAeq]
      exact (show 2 = 2 ^ 1 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) ha
    have hA3_lt : lossA t N S x ^ 3 < N := by
      by_contra hge; exact hnot_res ⟨hord, hu0, hsp_pos, hany, Or.inl (by omega)⟩
    have hq_le_A : q ≤ lossA t N S x := by
      rw [hq_eq_loss]
      have hd : lossQ t N S x ∣ lossA t N S x - 1 :=
        (dvd_pow_self _ (by omega : lossI t N S x ≠ 0)).trans hspec.2.2.2.2.2.2.1
      have := Nat.le_of_dvd (by omega) hd
      omega
    have hq3_lt_N : (q : ℝ) ^ 3 < (N : ℝ) := by
      have : q ^ 3 < N := lt_of_le_of_lt (Nat.pow_le_pow_left hq_le_A 3) hA3_lt
      exact_mod_cast this
    have hx_gt_N3 : (N : ℝ) / 3 < (x : ℝ) := by
      have h1 : (1 / 3 : ℝ) ≤ ((lossA t N S x : ℝ) - 1) / ((lossA t N S x : ℝ) + 1) := by
        have : (2 : ℝ) ≤ (lossA t N S x : ℝ) := by exact_mod_cast hA_ge2
        rw [le_div_iff₀ (by linarith)]; linarith
      have h2 := mul_le_mul_of_nonneg_right h1 hNpos.le
      linarith [hspec.2.2.2.2.2.1.1]
    have hlogN_le_L : Real.log (N : ℝ) ≤ LVal x := by
      unfold LVal
      exact Real.log_le_log hNpos (by linarith)
    have h3logq : 3 * Real.log (q : ℝ) < Real.log (N : ℝ) := by
      have h := Real.log_lt_log (by positivity) hq3_lt_N
      rw [Real.log_pow] at h; push_cast at h; exact h
    have hm_lo : LVal x / 5 ≤ Real.log (M : ℝ) := by
      have hc1_le : c₁ ≤ a_val t / 80 := by
        have h12 : 0 ≤ Real.log 12 := Real.log_nonneg (by norm_num)
        linarith
      linarith
    rw [hs_val]
    exact marker_capacity_q_gt1 hL_pos hJ_pos hm_nn hk_nn hklu hluL hJL hLJ hJhalf
      h2mk_lo h2mk_hi hm_lo hb_nn h2mk_b ha_pos.le hL_gt_a.le hc₁_nn hb0_nn hmargin
  · -- Case `q = 1`: `log q = 0`, `2 log M ≥ L - c₁`, so `log M ≥ L / 5`!
    intro hq1
    have hk0 : Real.log (q : ℝ) = 0 := by rw [hq1, Nat.cast_one, Real.log_one]
    have hm_lo : LVal x / 5 ≤ Real.log (M : ℝ) := by
      have hc1_le : c₁ ≤ a_val t / 80 := by
        have h12 : 0 ≤ Real.log 12 := Real.log_nonneg (by norm_num)
        linarith
      linarith
    rw [hs_val, hk0, zero_div, sub_zero]
    exact marker_capacity_q_eq1 hL_pos hJ_pos hm_nn (Real.log_nonneg (by exact_mod_cast hu_pos))
      hluL hJL hLJ hJhalf (by linarith) (by linarith) hm_lo ha_pos.le hL_gt_a.le
      hc₁_nn hb0_nn (by linarith)

/-! ## 3. Prospective & Retained Markers + Winning Owner Selection (`§4` & `§6`) -/

/-- `x` has a prospective marker at odd slot `z` (`§4`). -/
def isProspMarker (t N : ℕ) (S : Finset ℕ) (x z : ℕ) : Prop :=
  x ∈ S ∧ isOrdinary t N x ∧ U₀_val t ≤ oddPart x ∧ 0 < sOrd t N S x ∧
  (z + oddPart x = x ∨ z = x + oddPart x)

/-- `z` is a retained reservation of a strip sender (`§6` line 156 — omits coincident markers!). -/
def isStripReserved (t N : ℕ) (S : Finset ℕ) (z : ℕ) : Prop :=
  ∃ y, isReservedBy t N S z y ∧ isUpperStrip t N y

/-- Finite set of prospective marker owners at slot `z`. -/
noncomputable def prospOwners (t N : ℕ) (S : Finset ℕ) (z : ℕ) : Finset ℕ :=
  open scoped Classical in
  S.filter (fun x ↦ isProspMarker t N S x z)

/-- `z` has a retained marker (not strip-reserved, and at least one prospective owner). -/
def hasRetainedMarker (t N : ℕ) (S : Finset ℕ) (z : ℕ) : Prop :=
  ¬ isStripReserved t N S z ∧ (prospOwners t N S z).Nonempty

/-- Deterministic winning marker owner at `z`: maximizes `twoPart x`, breaking ties by max `x`. -/
noncomputable def markerWinner (t N : ℕ) (S : Finset ℕ) (z : ℕ) : ℕ :=
  open scoped Classical in
  if h : (prospOwners t N S z).Nonempty then
    let M2 := ((prospOwners t N S z).image twoPart).max' (h.image twoPart)
    let tops := (prospOwners t N S z).filter (fun x ↦ twoPart x = M2)
    if ht : tops.Nonempty then tops.max' ht else 0
  else 0

lemma markerWinner_spec {t N z : ℕ} {S : Finset ℕ}
    (h : (prospOwners t N S z).Nonempty) :
    let w := markerWinner t N S z
    isProspMarker t N S w z ∧
    ∀ x ∈ prospOwners t N S z, twoPart x ≤ twoPart w := by
  classical
  set P := prospOwners t N S z
  set M2 := (P.image twoPart).max' (h.image twoPart)
  set tops := P.filter (fun x ↦ twoPart x = M2)
  have hM2_mem : M2 ∈ P.image twoPart := Finset.max'_mem _ _
  have htops_ne : tops.Nonempty := by
    rcases mem_image.mp hM2_mem with ⟨x, hxP, hx2⟩
    exact ⟨x, mem_filter.mpr ⟨hxP, hx2⟩⟩
  have hw_eq : markerWinner t N S z = tops.max' htops_ne := by
    unfold markerWinner
    rw [dif_pos h, dif_pos htops_ne]
  have hw_mem_tops : markerWinner t N S z ∈ tops := by
    rw [hw_eq]; exact Finset.max'_mem tops htops_ne
  have hw_mem_P : markerWinner t N S z ∈ P := (mem_filter.mp hw_mem_tops).1
  have hw_two : twoPart (markerWinner t N S z) = M2 := (mem_filter.mp hw_mem_tops).2
  refine ⟨(mem_filter.mp hw_mem_P).2, fun x hxP ↦ ?_⟩
  rw [hw_two]
  exact Finset.le_max' (P.image twoPart) (twoPart x) (mem_image_of_mem twoPart hxP)

/-- Every prospective marker satisfies `Collision.AtSlot` and `Collision.LossLabel` and
`Collision.SupplementBound` — plugging DIRECTLY into `CodexMarkerBridge.removed_marker_sum`! -/
lemma prospMarker_bridge_inputs {t N x z : ℕ} {S : Finset ℕ}
    (ht : 2 ≤ t) (hN : N₀_val t ≤ N) (hS : IsEvenIndep t N S)
    (hpm : isProspMarker t N S x z) :
    Collision.AtSlot N x z ∧
    Collision.LossLabel N x (qOrd t N S x) ∧
    Collision.SupplementBound x (qOrd t N S x) (b₀_val t) (sOrd t N S x) := by
  obtain ⟨hxS, hord, hu0, hs, hz⟩ := hpm
  have hx_mem := mem_Icc.mp (hS.1.1 hxS)
  have hap := active_marker_props ht hN hS hxS hord hu0 hs
  refine ⟨⟨hx_mem.1, hx_mem.2, hS.2 x hxS, hz⟩, ?_, ?_⟩
  · -- `LossLabel N x (qOrd x)`
    by_cases hq1 : qOrd t N S x = 1
    · exact Or.inl hq1
    · right
      have hany : hasAnyLossGeT t N S x := by
        by_contra hno
        apply hq1
        classical
        unfold qOrd
        rw [if_pos (Or.inl hno)]
      have hnot_res : ¬ isResetOrd t N S x := by
        intro hr
        apply hq1
        classical
        unfold qOrd
        rw [if_pos (Or.inr hr)]
      have hq_eq : qOrd t N S x = lossQ t N S x := by
        classical
        unfold qOrd
        rw [if_neg (by push Not; exact ⟨hany, hnot_res⟩)]
      have hspec := lossTriple_spec hany
      have hi1 : 1 ≤ lossI t N S x := hspec.2.2.1
      have hA_ge2 : 2 ≤ lossA t N S x := by
        rcases hspec.2.2.2.2.1 with ⟨a, ha, hAeq⟩
        rw [hAeq]
        exact (show 2 = 2 ^ 1 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) ha
      rw [hq_eq]
      refine ⟨hspec.1, (dvd_pow_self _ (by omega : lossI t N S x ≠ 0)).trans hspec.2.2.2.1,
        lossA t N S x, ?_, hspec.2.2.2.2.2.1⟩
      have hd : lossQ t N S x ∣ lossA t N S x - 1 :=
        (dvd_pow_self _ (by omega : lossI t N S x ≠ 0)).trans hspec.2.2.2.2.2.2.1
      have := Nat.le_of_dvd (by omega) hd
      omega
  · -- `SupplementBound`
    refine ⟨hs.le, ?_⟩
    unfold sOrd at hs ⊢
    rw [hap.1] at hs ⊢
    have hpos_in : 0 < 1 / 2 - (Real.log (oddPart x : ℝ) - Real.log (qOrd t N S x : ℝ) / 2 - b₀_val t) / LVal x := by
      by_contra hle; push Not at hle; rw [max_eq_left hle] at hs; linarith
    rw [max_eq_right hpos_in.le]
    rfl

end Erdos635
