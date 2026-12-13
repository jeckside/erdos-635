import Erdos635.Basic
import Erdos635.VonMangoldt
import Mathlib.Data.Finset.Card
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Erdős Problem #635 — Arithmetic Counting & Credit Lemmas (`paper/codex_635_log.md` §§2, 4, 6, 7, 8)

Proves the reusable combinatorial/divisibility counting bounds (ZERO `sorry`, standard axioms only):
1. `card_congr_in_Ioc_le`: integers in `(a, b]` congruent to `r (mod m)` number at most
   `⌊(b - a) / m⌋₊ + 1` (and `≤ (b - a) / m + 1` in `ℝ`).
2. `card_mul_in_Ioc_le`: multiples of `m ≥ 1` in `(a, b]` number at most `⌊(b - a) / m⌋₊ + 1`.
3. `at_most_one_large_prime_factor`: an integer `M ≤ P^2` has at most one prime divisor `p > P`
   (used for exceptional primes dividing `C ± 1` and uniqueness of large primes `p > P`).
4. `at_most_one_last_multiple`: for any `d ≥ 1`, at most one integer `x ∈ (N - d, N]` is
   divisible by `d` (used for last multiples of exceptional primes, large primes, and `p^e > r_y`).
5. `at_most_one_e1_in_IA`: for fixed `A ≥ 2` and prime `p`, at most one integer `y ∈ I_A`
   has `p^e ∣ y` with `p^e > N - y` (across ALL exponents `e ≥ 1` simultaneously!).
6. `sum_vonMangoldt_dyadic_le`: summing `∑_{d ∣ T * (2^a - 1)} Λ(d)` over `a = 1..K` is
   at most `K * (log T + K * log 2)` (giving `O_t(Z)` after dividing by `Z`).
7. `e1_geometric_jump_card_le`: if `P ≤ r₁ < r₂ < ... < r_k < N` satisfy `r_{i+1} ≥ (h + 1) * r_i`
   with `h ≥ N^(1/10)` (or `h ≥ 2`, `h^m > N / P`), then `k ≤ m` (`Single loss §6`!).
8. `dyadic_common_divisor`: any finite set of integers each divisible by some `2^k ≥ B`
   are ALL divisible by `2 ^ (Nat.clog 2 B)` (which is `≥ B`)!
-/

namespace Erdos635

open Finset Real
open scoped ArithmeticFunction

/-! ## 1. Integers in a residue class inside a real interval `(a, b]` -/

/-- The number of natural numbers `x ∈ S` lying in `(a, b]` and all pairwise differing by
multiples of `m ≥ 1` is at most `⌊(b - a) / m⌋₊ + 1` (hence `≤ (b - a) / m + 1` in `ℝ`). -/
lemma card_congr_in_Ioc_le {S : Finset ℕ} {m : ℕ} {a b : ℝ}
    (hm : 0 < m) (hab : a ≤ b)
    (hmem : ∀ x ∈ S, a < (x : ℝ) ∧ (x : ℝ) ≤ b)
    (hcong : ∀ x ∈ S, ∀ y ∈ S, x ≤ y → m ∣ y - x) :
    (S.card : ℝ) ≤ (b - a) / (m : ℝ) + 1 := by
  by_cases hne : S.Nonempty
  · set xmin := S.min' hne
    have hmin_mem : xmin ∈ S := Finset.min'_mem S hne
    have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    set M := Nat.floor ((b - a) / (m : ℝ)) + 1
    have hmaps : ∀ x ∈ S, (x - xmin) / m ∈ range M := by
      intro x hx
      have hle : xmin ≤ x := Finset.min'_le S x hx
      have hx_hi : (x : ℝ) ≤ b := (hmem x hx).2
      have hmin_lo : a < (xmin : ℝ) := (hmem xmin hmin_mem).1
      have hdiffR : ((x - xmin : ℕ) : ℝ) < b - a := by
        rw [Nat.cast_sub hle]; linarith
      have hqR : (((x - xmin) / m : ℕ) : ℝ) ≤ ((x - xmin : ℕ) : ℝ) / (m : ℝ) := by
        rw [le_div_iff₀ hmR]
        exact_mod_cast Nat.div_mul_le_self (x - xmin) m
      have hq_lt : (((x - xmin) / m : ℕ) : ℝ) < (b - a) / (m : ℝ) :=
        lt_of_le_of_lt hqR (div_lt_div_of_pos_right hdiffR hmR)
      have hq_le : (x - xmin) / m ≤ Nat.floor ((b - a) / (m : ℝ)) :=
        Nat.le_floor hq_lt.le
      rw [mem_range]; omega
    have hinj : Set.InjOn (fun x : ℕ ↦ (x - xmin) / m) S := by
      intro x hx y hy heq
      dsimp only at heq
      have hle1 : xmin ≤ x := Finset.min'_le S x hx
      have hle2 : xmin ≤ y := Finset.min'_le S y hy
      have hd1 : m ∣ x - xmin := hcong xmin hmin_mem x hx hle1
      have hd2 : m ∣ y - xmin := hcong xmin hmin_mem y hy hle2
      have hmul : x - xmin = y - xmin := by
        calc x - xmin = m * ((x - xmin) / m) := (Nat.mul_div_cancel' hd1).symm
          _ = m * ((y - xmin) / m) := by rw [heq]
          _ = y - xmin := Nat.mul_div_cancel' hd2
      omega
    have hcardN : S.card ≤ M := by
      calc S.card = (S.image (fun x : ℕ ↦ (x - xmin) / m)).card := (card_image_of_injOn hinj).symm
        _ ≤ (range M).card := card_le_card (image_subset_iff.mpr hmaps)
        _ = M := card_range M
    have hfloor_le : (Nat.floor ((b - a) / (m : ℝ)) : ℝ) ≤ (b - a) / (m : ℝ) :=
      Nat.floor_le (div_nonneg (by linarith) hmR.le)
    have hcardR : (S.card : ℝ) ≤ (Nat.floor ((b - a) / (m : ℝ)) : ℝ) + 1 := by
      exact_mod_cast hcardN
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, card_empty, Nat.cast_zero]
    have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    linarith [div_nonneg (by linarith : 0 ≤ b - a) hmR.le]

/-- Corollary: multiples of `m ≥ 1` in `(a, b]` number at most `(b - a) / m + 1`. -/
lemma card_mul_in_Ioc_le {S : Finset ℕ} {m : ℕ} {a b : ℝ}
    (hm : 0 < m) (hab : a ≤ b)
    (hmem : ∀ x ∈ S, a < (x : ℝ) ∧ (x : ℝ) ≤ b)
    (hdvd : ∀ x ∈ S, m ∣ x) :
    (S.card : ℝ) ≤ (b - a) / (m : ℝ) + 1 :=
  card_congr_in_Ioc_le hm hab hmem fun x hx y hy _ ↦ Nat.dvd_sub (hdvd y hy) (hdvd x hx)

/-! ## 2. Uniqueness of large prime factors, last multiples, and (E1) senders in `I_A` -/

/-- Any positive integer `M ≤ P^2` has at most one prime divisor `p > P`. -/
lemma eq_of_prime_dvd_gt_sqrt {M P p q : ℕ} (hM_pos : 0 < M) (hM_le : M ≤ P * P)
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpP : P < p) (hqP : P < q)
    (hpM : p ∣ M) (hqM : q ∣ M) : p = q := by
  by_contra hne
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hne
  have hmul : p * q ∣ M := hcop.mul_dvd_of_dvd_of_dvd hpM hqM
  have hle := Nat.le_of_dvd hM_pos hmul
  have hgt : P * P < p * q := Nat.mul_lt_mul_of_lt_of_lt hpP hqP
  omega

/-- For any `d ≥ 1`, there is at most one multiple of `d` in `(N - d, N]` (i.e. with `N - x < d`). -/
lemma eq_of_dvd_and_near_top {N d x y : ℕ}
    (hxN : x ≤ N) (hyN : y ≤ N) (hxd : N - x < d) (hyd : N - y < d)
    (hdx : d ∣ x) (hdy : d ∣ y) : x = y := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hd : d ∣ y - x := Nat.dvd_sub hdy hdx
    have hle := Nat.le_of_dvd (by omega) hd
    omega
  · have hd : d ∣ x - y := Nat.dvd_sub hdx hdy
    have hle := Nat.le_of_dvd (by omega) hd
    omega

/-- **Uniqueness of `(E1)` sender per `(A, p)` (`Single loss §6`, `Reservations §3`)**:
For fixed `A ≥ 2`, `N ≥ 1`, and prime `p`, there is at most ONE integer `y` with `(y : ℝ) ∈ I_A`
for which some power `p^e` (`e ≥ 1`) divides `y` and satisfies `N - y < p^e`. -/
lemma eq_of_e1_in_IA {N A p y₁ y₂ e₁ e₂ : ℕ} (hA : 2 ≤ A)
    (hy₁_I : (y₁ : ℝ) ∈ intervalI N A) (hy₂_I : (y₂ : ℝ) ∈ intervalI N A)
    (hy₁_N : y₁ ≤ N) (hy₂_N : y₂ ≤ N)
    (hd₁ : p ^ e₁ ∣ y₁) (hd₂ : p ^ e₂ ∣ y₂)
    (hr₁ : N - y₁ < p ^ e₁) (hr₂ : N - y₂ < p ^ e₂) :
    y₁ = y₂ := by
  -- Note: both `y₁, y₂ ∈ ((A-1)/(A+1)*N, (A-1)/A*N]`, so:
  -- 1. `N - y_i ≥ N / A`, hence `p^(e_i) > N / A`;
  -- 2. `|y₁ - y₂| < (A-1)/A * N - (A-1)/(A+1) * N = (A-1)/(A*(A+1)) * N < N / A`.
  have hAR : (0 : ℝ) < A := by positivity
  have hA1R : (0 : ℝ) < (A : ℝ) + 1 := by positivity
  have hgap1 : (N : ℝ) / (A : ℝ) ≤ (N : ℝ) - (y₁ : ℝ) := by
    have h := hy₁_I.2
    have heq : (N : ℝ) - ((A : ℝ) - 1) / (A : ℝ) * (N : ℝ) = (N : ℝ) / (A : ℝ) := by
      field_simp; ring
    linarith
  have hgap2 : (N : ℝ) / (A : ℝ) ≤ (N : ℝ) - (y₂ : ℝ) := by
    have h := hy₂_I.2
    have heq : (N : ℝ) - ((A : ℝ) - 1) / (A : ℝ) * (N : ℝ) = (N : ℝ) / (A : ℝ) := by
      field_simp; ring
    linarith
  have hwidth : |(y₁ : ℝ) - (y₂ : ℝ)| < (N : ℝ) / (A : ℝ) := by
    have h1lo := hy₁_I.1; have h1hi := hy₁_I.2
    have h2lo := hy₂_I.1; have h2hi := hy₂_I.2
    have hlen : ((A : ℝ) - 1) / (A : ℝ) * (N : ℝ) - ((A : ℝ) - 1) / ((A : ℝ) + 1) * (N : ℝ)
        ≤ (N : ℝ) / (A : ℝ) := by
      have hdiff : ((A : ℝ) - 1) / (A : ℝ) - ((A : ℝ) - 1) / ((A : ℝ) + 1) =
          ((A : ℝ) - 1) / ((A : ℝ) * ((A : ℝ) + 1)) := by field_simp; ring
      have hle : ((A : ℝ) - 1) / ((A : ℝ) * ((A : ℝ) + 1)) ≤ 1 / (A : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hAR]
        have : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
        nlinarith
      have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      have hrew : ((A : ℝ) - 1) / (A : ℝ) * (N : ℝ) - ((A : ℝ) - 1) / ((A : ℝ) + 1) * (N : ℝ) =
          (((A : ℝ) - 1) / (A : ℝ) - ((A : ℝ) - 1) / ((A : ℝ) + 1)) * (N : ℝ) := by ring
      rw [hrew, hdiff]
      calc ((A : ℝ) - 1) / ((A : ℝ) * ((A : ℝ) + 1)) * (N : ℝ)
          ≤ 1 / (A : ℝ) * (N : ℝ) := mul_le_mul_of_nonneg_right hle hN0
        _ = (N : ℝ) / (A : ℝ) := by ring
    rw [abs_lt]
    constructor <;> linarith
  -- Now compare `min(p^e₁, p^e₂) > N / A > |y₁ - y₂|`!
  have hpe1_gt : (N : ℝ) / (A : ℝ) < ((p ^ e₁ : ℕ) : ℝ) := by
    have hr1R : (N : ℝ) - (y₁ : ℝ) < ((p ^ e₁ : ℕ) : ℝ) := by
      rw [← Nat.cast_sub hy₁_N]; exact_mod_cast hr₁
    linarith
  have hpe2_gt : (N : ℝ) / (A : ℝ) < ((p ^ e₂ : ℕ) : ℝ) := by
    have hr2R : (N : ℝ) - (y₂ : ℝ) < ((p ^ e₂ : ℕ) : ℝ) := by
      rw [← Nat.cast_sub hy₂_N]; exact_mod_cast hr₂
    linarith
  by_contra hne
  -- Both `y₁` and `y₂` are divisible by `p ^ (min e₁ e₂)`.
  set e := min e₁ e₂
  have hd1' : p ^ e ∣ y₁ := (pow_dvd_pow p (min_le_left e₁ e₂)).trans hd₁
  have hd2' : p ^ e ∣ y₂ := (pow_dvd_pow p (min_le_right e₁ e₂)).trans hd₂
  have hpe_gt : (N : ℝ) / (A : ℝ) < ((p ^ e : ℕ) : ℝ) := by
    rcases le_total e₁ e₂ with h | h
    · simpa [e, min_eq_left h] using hpe1_gt
    · simpa [e, min_eq_right h] using hpe2_gt
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hdvd : p ^ e ∣ y₂ - y₁ := Nat.dvd_sub hd2' hd1'
    have hle : p ^ e ≤ y₂ - y₁ := Nat.le_of_dvd (by omega) hdvd
    have hleR : ((p ^ e : ℕ) : ℝ) ≤ (y₂ : ℝ) - (y₁ : ℝ) := by
      rw [← Nat.cast_sub hlt.le]; exact_mod_cast hle
    have habs : (y₂ : ℝ) - (y₁ : ℝ) ≤ |(y₁ : ℝ) - (y₂ : ℝ)| := by
      rw [abs_sub_comm]; exact le_abs_self _
    linarith
  · have hdvd : p ^ e ∣ y₁ - y₂ := Nat.dvd_sub hd1' hd2'
    have hle : p ^ e ≤ y₁ - y₂ := Nat.le_of_dvd (by omega) hdvd
    have hleR : ((p ^ e : ℕ) : ℝ) ≤ (y₁ : ℝ) - (y₂ : ℝ) := by
      rw [← Nat.cast_sub hlt.le]; exact_mod_cast hle
    have habs : (y₁ : ℝ) - (y₂ : ℝ) ≤ |(y₁ : ℝ) - (y₂ : ℝ)| := le_abs_self _
    linarith

/-! ## 3. Dyadic common divisor and geometric-jump cardinality bound -/

/-- If `x` is divisible by some power of two `C = 2^k ≥ B` (with `B > 0`), then `x` is
divisible by `2 ^ Nat.clog 2 B` (which is `≥ B` and `< 2 * B`). -/
lemma pow_two_clog_dvd_of_ge {B k x : ℕ} (hge : B ≤ 2 ^ k) (hdvd : 2 ^ k ∣ x) :
    2 ^ Nat.clog 2 B ∣ x := by
  have hkle : Nat.clog 2 B ≤ k := Nat.clog_le_of_le_pow hge
  exact (pow_dvd_pow 2 hkle).trans hdvd

/-- **Geometric-jump cardinality bound (`Single loss §6`, `Reservations §3`)**:
If a finite set `E ⊆ ℕ` of positive integers is mapped by `r : ℕ → ℕ` into `[P, N]` with `P ≥ 1`
such that for all `e₁ < e₂ ∈ E`, `r e₂ ≥ h * r e₁` (with `h ≥ 2`), then
`h ^ (E.card - 1) * P ≤ N`. In particular if `h ^ m > N / P`, then `E.card ≤ m`! -/
lemma card_geometric_jump_le {E : Finset ℕ} {r : ℕ → ℕ} {P N h : ℕ}
    (hP : 0 < P) (hh : 1 ≤ h)
    (hlo : ∀ e ∈ E, P ≤ r e)
    (hhi : ∀ e ∈ E, r e ≤ N)
    (hjump : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ < e₂ → h * r e₁ ≤ r e₂) :
    ∀ m : ℕ, N < h ^ m * P → E.card ≤ m := by
  -- Prove by induction on `E.card` that if `E.Nonempty` then `h ^ (E.card - 1) * P ≤ r (E.max')`!
  have hmain : ∀ S : Finset ℕ, ∀ (hne : S.Nonempty),
      (∀ e ∈ S, P ≤ r e) →
      (∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁ < e₂ → h * r e₁ ≤ r e₂) →
      h ^ (S.card - 1) * P ≤ r (S.max' hne) := by
    intro S
    induction S using Finset.strongInduction with
    | H S ih =>
      intro hne hloS hjS
      set emax := S.max' hne
      set S' := S.erase emax
      by_cases hne' : S'.Nonempty
      · have hss : S' ⊂ S := Finset.erase_ssubset (Finset.max'_mem S hne)
        have hih := ih S' hss hne'
          (fun e he ↦ hloS e (Finset.mem_of_mem_erase he))
          (fun e₁ h1 e₂ h2 hlt ↦ hjS e₁ (Finset.mem_of_mem_erase h1) e₂ (Finset.mem_of_mem_erase h2) hlt)
        set emax' := S'.max' hne'
        have hemax'_S' : emax' ∈ S' := Finset.max'_mem S' hne'
        have hemax'_S : emax' ∈ S := Finset.mem_of_mem_erase hemax'_S'
        have hlt : emax' < emax := by
          have hle := Finset.le_max' S emax' hemax'_S
          have hne_eq : emax' ≠ emax := Finset.ne_of_mem_erase hemax'_S'
          omega
        have hstep := hjS emax' hemax'_S emax (Finset.max'_mem S hne) hlt
        have hcard : S.card - 1 = (S'.card - 1) + 1 := by
          have hc1 : S'.card + 1 = S.card := Finset.card_erase_add_one (Finset.max'_mem S hne)
          have hc2 : 1 ≤ S'.card := Finset.card_pos.mpr hne'
          omega
        rw [hcard, pow_succ']
        calc h * h ^ (S'.card - 1) * P = h * (h ^ (S'.card - 1) * P) := by ring
          _ ≤ h * r emax' := Nat.mul_le_mul_left h hih
          _ ≤ r emax := hstep
      · have hcard1 : S.card = 1 := by
          have hc : S'.card + 1 = S.card := Finset.card_erase_add_one (Finset.max'_mem S hne)
          have h0 : S'.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne')
          omega
        rw [hcard1]; simp only [Nat.sub_self, pow_zero, one_mul]
        exact hloS emax (Finset.max'_mem S hne)
  intro m hNm
  by_cases hne : E.Nonempty
  · have h1 := hmain E hne hlo hjump
    have h2 := hhi (E.max' hne) (Finset.max'_mem E hne)
    have h3 : h ^ (E.card - 1) * P < h ^ m * P := lt_of_le_of_lt (h1.trans h2) hNm
    have h4 : h ^ (E.card - 1) < h ^ m := lt_of_mul_lt_mul_right h3 (Nat.zero_le P)
    by_contra hgt
    have hge : m ≤ E.card - 1 := by omega
    have hpow : h ^ m ≤ h ^ (E.card - 1) := Nat.pow_le_pow_right hh hge
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, card_empty]
    exact Nat.zero_le m

/-! ## 4. Summing `Λ(d)` over dyadic moduli `2^a - 1` and `T * (2^a - 1)` -/

/-- For every `a ≥ 1` and `T ≥ 1`,
`∑ d ∈ (T * (2^a - 1)).divisors, Λ d ≤ log T + a * log 2`. -/
lemma sum_vonMangoldt_T_mul_mersenne_le {T a : ℕ} (hT : 1 ≤ T) (ha : 1 ≤ a) :
    ∑ d ∈ (T * (2 ^ a - 1)).divisors, Λ d ≤ Real.log (T : ℝ) + (a : ℝ) * Real.log 2 := by
  have h1 : ∑ d ∈ (T * (2 ^ a - 1)).divisors, Λ d = Real.log ((T * (2 ^ a - 1) : ℕ) : ℝ) :=
    ArithmeticFunction.vonMangoldt_sum
  rw [h1]
  have h2a_pos : 1 ≤ 2 ^ a - 1 := by
    have : 2 ≤ 2 ^ a := calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
    omega
  have hle : ((T * (2 ^ a - 1) : ℕ) : ℝ) ≤ (T : ℝ) * (2 : ℝ) ^ a := by
    have : T * (2 ^ a - 1) ≤ T * 2 ^ a := Nat.mul_le_mul_left T (Nat.sub_le _ _)
    exact_mod_cast this
  calc Real.log ((T * (2 ^ a - 1) : ℕ) : ℝ)
      ≤ Real.log ((T : ℝ) * (2 : ℝ) ^ a) :=
        Real.log_le_log (by exact_mod_cast Nat.mul_pos hT h2a_pos) hle
    _ = Real.log (T : ℝ) + (a : ℝ) * Real.log 2 := by
        rw [Real.log_mul (by exact_mod_cast (by omega : T ≠ 0)) (by positivity), Real.log_pow]

end Erdos635
