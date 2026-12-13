import Erdos635.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Erdős Problem #635 — Arithmetic & Substitution Lemmas (`paper/codex_635_log.md` §§1–3)

Targeted-import module proving:
1. Elementary Catalan/Mersenne prime-power lemma: `2^a - 1 = q^i` (`q` odd prime, `i ≥ 1`)
   forces `i = 1` and `a ≥ 2` (so `4 ∣ 2^a`).
2. `3d`-substitution exclusion and uniqueness:
   - If `y ∈ S` has `4 * d ∣ y` and `3 * d ∣ y` with `d ≥ t`, then `z = y ± 3 * d` is adjacent
     to `y`, neither `z - d` nor `z + d` belongs to `S`, and no distinct `y' ∈ S` with `4 * d ∣ y'`
     can use the same `(z, d)` as a `3d`-substitution.
3. Exact von Mangoldt / prime-power sum identities for `f(u) = log u - log gcd(u, T)`
   and for prohibited steps `d ∣ T * (A - 1)` at `z_0 = (A - 1) * u`.
-/

namespace Erdos635

open Finset
open scoped ArithmeticFunction

/-! ## 1. Elementary Mersenne prime-power lemma (§3 of `codex_635_log.md`) -/

/-- If `2^a - 1 = q^i` for a prime `q` and `a ≥ 1, i ≥ 1`, then `i = 1` and `a ≥ 2` (when `q ≥ 3`).
Elementary proof: even `i` is impossible mod 4; odd `i ≥ 3` gives `2^a = (q + 1) * ∑ (-q)^j`
where the second factor is odd and `> 1`. -/
lemma mersenne_prime_pow_exp_eq_one {a q i : ℕ} (hq : Nat.Prime q) (hq_odd : Odd q)
    (hi : 1 ≤ i) (heq : 2 ^ a - 1 = q ^ i) :
    i = 1 ∧ 2 ≤ a := by
  have hq3 : 3 ≤ q := by
    have h2 := hq.two_le
    rcases hq_odd with ⟨k, rfl⟩
    omega
  have ha2 : 2 ≤ a := by
    by_contra hlt
    have hle1 : a ≤ 1 := by omega
    rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl
    · simp at heq
      have : 1 ≤ q ^ i := Nat.one_le_pow i q (by omega)
      omega
    · simp at heq
      have : 3 ≤ q ^ i := calc
        3 ≤ q := hq3
        _ = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ i := Nat.pow_le_pow_right (by omega) hi
      omega
  refine ⟨?_, ha2⟩
  -- First rule out even `i`: `2^a - 1 ≡ 3 (mod 4)` while `(odd)^(2m) ≡ 1 (mod 4)`.
  have hi_odd : Odd i := by
    by_contra hnot
    obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.mp hnot
    have hm' : i = 2 * m := by omega
    have h4_2a : 4 ∣ 2 ^ a := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ∣ 2 ^ a := pow_dvd_pow 2 ha2
    have h2a_mod : 2 ^ a % 4 = 0 := Nat.mod_eq_zero_of_dvd h4_2a
    have h2a_ge : 4 ≤ 2 ^ a := Nat.le_of_dvd (pow_pos (by norm_num) a) h4_2a
    have hlhs : (2 ^ a - 1) % 4 = 3 := by omega
    have hq2_mod : (q ^ 2) % 4 = 1 := by
      rcases hq_odd with ⟨k, rfl⟩
      have : (2 * k + 1) ^ 2 = 4 * (k * k + k) + 1 := by ring
      rw [this]; omega
    have hrhs : (q ^ i) % 4 = 1 := by
      rw [hm', pow_mul]
      have : ∀ n : ℕ, ((q ^ 2) ^ n) % 4 = 1 := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ, Nat.mul_mod, ih, hq2_mod]
      exact this m
    omega
  -- Now `i` is odd; suppose `i ≥ 3` and derive an odd divisor `> 1` of `2^a`.
  by_contra hi_ne1
  have hi3 : 3 ≤ i := by
    rcases hi_odd with ⟨k, rfl⟩; omega
  have h2a_eq : 2 ^ a = q ^ i + 1 := by
    have : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by norm_num)
    omega
  -- Over `ℤ`, `q^i + 1 = (q + 1) * ∑_{j < i} (-1)^j * q^j` (since `i` is odd).
  have hsum_id : ((q : ℤ) + 1) * ∑ j ∈ range i, ((-1 : ℤ) ^ j * (q : ℤ) ^ j) =
      (q : ℤ) ^ i + 1 := by
    have hgeom := geom_sum_mul (-(q : ℤ)) i
    have hpow : (-(q : ℤ)) ^ i = -((q : ℤ) ^ i) := by
      rw [neg_pow]
      have hneg : (-1 : ℤ) ^ i = -1 := Odd.neg_one_pow hi_odd
      rw [hneg, neg_one_mul]
    have hsimp : ∑ j ∈ range i, (-(q : ℤ)) ^ j =
        ∑ j ∈ range i, ((-1 : ℤ) ^ j * (q : ℤ) ^ j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [neg_eq_neg_one_mul, mul_pow]
    rw [hsimp, hpow] at hgeom
    linarith
  set S : ℤ := ∑ j ∈ range i, ((-1 : ℤ) ^ j * (q : ℤ) ^ j)
  -- `S` is odd: each term `(-1)^j * q^j ≡ 1 (mod 2)`, so `S ≡ i ≡ 1 (mod 2)`.
  have hS_odd : Odd S := by
    have hq_mod : (q : ℤ) % 2 = 1 := by
      rcases hq_odd with ⟨k, rfl⟩; omega
    have hqp_all : ∀ n : ℕ, ((q : ℤ) ^ n) % 2 = 1 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, Int.mul_emod, ih, hq_mod]; norm_num
    have hterm : ∀ j ∈ range i, ((-1 : ℤ) ^ j * (q : ℤ) ^ j) % 2 = 1 := by
      intro j _
      have hqp := hqp_all j
      rcases Nat.even_or_odd j with hj | hj
      · rw [Even.neg_one_pow hj, one_mul]; exact hqp
      · rw [Odd.neg_one_pow hj, neg_one_mul]; omega
    have hS_mod : S % 2 = (i : ℤ) % 2 := by
      -- Sum of `i` odd integers has same parity as `i`.
      have hsub : (2 : ℤ) ∣ ∑ j ∈ range i, (((-1 : ℤ) ^ j * (q : ℤ) ^ j) - 1) := by
        refine Finset.dvd_sum fun j hj ↦ ?_
        have := hterm j hj
        omega
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one] at hsub
      omega
    have hi_mod : (i : ℤ) % 2 = 1 := by
      rcases hi_odd with ⟨k, rfl⟩; omega
    have : S % 2 = 1 := hS_mod.trans hi_mod
    exact Int.odd_iff.mpr this
  -- `S > 1` because `(q + 1) * S = q^i + 1 > q + 1` (since `q ≥ 3, i ≥ 3`).
  have hS_gt1 : 1 < S := by
    have hqi : (q : ℤ) + 1 < (q : ℤ) ^ i + 1 := by
      have : q < q ^ i := by
        calc q = q ^ 1 := (pow_one q).symm
          _ < q ^ i := Nat.pow_lt_pow_right (by omega) (by omega)
      exact_mod_cast (by omega : q + 1 < q ^ i + 1)
    nlinarith [hsum_id]
  -- Lift `S` to `ℕ`: `S.toNat` is odd, `> 1`, and divides `2^a`, contradiction!
  have hS_pos : 0 ≤ S := by omega
  set m : ℕ := S.toNat
  have hm_cast : (m : ℤ) = S := Int.toNat_of_nonneg hS_pos
  have hm_gt1 : 1 < m := by omega
  have hm_odd : Odd m := by
    rcases hS_odd with ⟨r, hr⟩
    refine ⟨r.toNat, ?_⟩
    omega
  have hm_dvd : m ∣ 2 ^ a := by
    have hmul : (q + 1) * m = 2 ^ a := by
      have hZ : ((q + 1 : ℕ) : ℤ) * (m : ℤ) = ((2 ^ a : ℕ) : ℤ) := by
        push_cast [hm_cast]
        rw [hsum_id]
        exact_mod_cast h2a_eq.symm
      exact_mod_cast hZ
    exact ⟨q + 1, by linarith⟩
  have hcop : Nat.Coprime m (2 ^ a) := (Nat.coprime_two_right.mpr hm_odd).pow_right a
  have hm1 : m = 1 := Nat.eq_one_of_dvd_one (hcop.dvd_of_dvd_mul_left (by simpa using hm_dvd))
  omega

/-! ## 2. `3d`-substitution exclusion and uniqueness (§§1, 3, 6, 8 of `codex_635_log.md`) -/

/-- If `y ∈ S` satisfies `4 * d ∣ y` and `3 * d ∣ y` with `t ≤ d`, then at the lower
substitution slot `z = y - 3 * d` (assuming `4 * d ≤ y`), neither `z - d = y - 4 * d`
nor `z + d = y - 2 * d` can belong to `S`. -/
lemma subst_sub_excludes_ordinary {t N y d : ℕ} {S : Finset ℕ}
    (hS : IsValidSet t N S) (hy : y ∈ S) (hd_pos : 0 < d) (ht : t ≤ d)
    (h4d : 4 * d ∣ y) :
    (y - 3 * d) + d ∉ S ∧ (y - 3 * d) - d ∉ S := by
  have hy_pos : 0 < y := (mem_Icc.mp (hS.1 hy)).1
  have h4d_le : 4 * d ≤ y := Nat.le_of_dvd hy_pos h4d
  have h2d : 2 * d ∣ y := (show 2 * d ∣ 4 * d from ⟨2, by ring⟩).trans h4d
  constructor
  · intro hmem
    have heq : (y - 3 * d) + d = y - 2 * d := by omega
    rw [heq] at hmem
    exact (isValidSet_iff_indep.mp hS).2 y hy (y - 2 * d) hmem
      (adj_of_sub_step (by omega) (by omega) (by omega) h2d)
  · intro hmem
    have heq : (y - 3 * d) - d = y - 4 * d := by omega
    rw [heq] at hmem
    have h4d_lt : 4 * d < y := by
      have h1 := (mem_Icc.mp (hS.1 hmem)).1
      omega
    exact (isValidSet_iff_indep.mp hS).2 y hy (y - 4 * d) hmem
      (adj_of_sub_step (by omega) h4d_lt (by omega) h4d)

/-- Symmetric exclusion for the upper substitution slot `z = y + 3 * d`:
neither `z - d = y + 2 * d` nor `z + d = y + 4 * d` can belong to `S`. -/
lemma subst_add_excludes_ordinary {t N y d : ℕ} {S : Finset ℕ}
    (hS : IsValidSet t N S) (hy : y ∈ S) (hd_pos : 0 < d) (ht : t ≤ d)
    (h4d : 4 * d ∣ y) :
    (y + 3 * d) - d ∉ S ∧ (y + 3 * d) + d ∉ S := by
  have h2d : 2 * d ∣ y := (show 2 * d ∣ 4 * d from ⟨2, by ring⟩).trans h4d
  constructor
  · intro hmem
    have heq : (y + 3 * d) - d = y + 2 * d := by omega
    rw [heq] at hmem
    exact (isValidSet_iff_indep.mp hS).2 y hy (y + 2 * d) hmem
      (adj_of_add_step (by omega) (by omega) h2d)
  · intro hmem
    have heq : (y + 3 * d) + d = y + 4 * d := by omega
    rw [heq] at hmem
    exact (isValidSet_iff_indep.mp hS).2 y hy (y + 4 * d) hmem
      (adj_of_add_step (by omega) (by omega) h4d)

/-- **Uniqueness of `3d`-substitutions**: Two distinct integers `y₁, y₂` both divisible by `4 * d`
(`d > 0`) cannot both satisfy `z = y_i ± 3 * d` for the same `(z, d)`, since their difference
would be `6 * d`, which is not divisible by `4 * d`. -/
lemma subst_3d_unique {z d y₁ y₂ : ℕ} (hd : 0 < d)
    (h1 : 4 * d ∣ y₁) (h2 : 4 * d ∣ y₂)
    (hz1 : z + 3 * d = y₁ ∨ y₁ + 3 * d = z)
    (hz2 : z + 3 * d = y₂ ∨ y₂ + 3 * d = z) :
    y₁ = y₂ := by
  rcases hz1 with h1' | h1' <;> rcases hz2 with h2' | h2'
  · omega
  · have hdiff : y₁ - y₂ = 6 * d := by omega
    have hdvd : 4 * d ∣ 6 * d := by
      rw [← hdiff]; exact Nat.dvd_sub h1 h2
    rcases hdvd with ⟨k, hk⟩
    have : 6 = 4 * k := Nat.eq_of_mul_eq_mul_right hd (by linarith)
    omega
  · have hdiff : y₂ - y₁ = 6 * d := by omega
    have hdvd : 4 * d ∣ 6 * d := by
      rw [← hdiff]; exact Nat.dvd_sub h2 h1
    rcases hdvd with ⟨k, hk⟩
    have : 6 = 4 * k := Nat.eq_of_mul_eq_mul_right hd (by linarith)
    omega
  · omega

/-! ## 3. Exact von Mangoldt / prime-power sum identities (§§1–2 of `codex_635_log.md`) -/

/-- `f(u) = log u - log gcd(u, lcmBelow t)`. -/
noncomputable def fVal (t u : ℕ) : ℝ :=
  Real.log (u : ℝ) - Real.log (Nat.gcd u (lcmBelow t) : ℝ)

/-- `J(z) = log min(N, 4 * z)`. -/
noncomputable def JVal (N z : ℕ) : ℝ :=
  Real.log (min (N : ℝ) (4 * (z : ℝ)))

/-- `L(y) = log (6 * y)`. -/
noncomputable def LVal (y : ℕ) : ℝ :=
  Real.log (6 * (y : ℝ))

/-- Prime-power divisors `d ≥ t` of `u`. -/
def primePowDivisorsGe (t u : ℕ) : Finset ℕ :=
  u.divisors.filter (fun d ↦ t ≤ d)

/-- `p^j ∣ lcmBelow t` iff `p^j < t` (for prime `p` and `j ≥ 1`, `t ≥ 2`). -/
lemma prime_pow_dvd_lcmBelow_iff {t p j : ℕ} (hp : Nat.Prime p) (hj : 1 ≤ j) :
    p ^ j ∣ lcmBelow t ↔ p ^ j < t := by
  constructor
  · intro hdvd
    by_contra hge
    have hlt : ∀ m ∈ Ico 1 t, ¬ (p ^ j ∣ m) := by
      intro m hm hpm
      have hm_pos : 0 < m := (mem_Ico.mp hm).1
      have hm_lt : m < t := (mem_Ico.mp hm).2
      have := Nat.le_of_dvd hm_pos hpm
      omega
    -- If `p^j` divides `lcm (Ico 1 t)`, it must divide some element of `Ico 1 t`.
    have hprimepow : IsPrimePow (p ^ j) := hp.isPrimePow.pow (by omega)
    have hnot : ∀ S : Finset ℕ, (∀ m ∈ S, ¬ (p ^ j ∣ m)) → ¬ (p ^ j ∣ S.lcm id) := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro _ h1
        simp only [Finset.lcm_empty] at h1
        have hp2 := hp.two_le
        have : 2 ≤ p ^ j := calc
          2 ≤ p := hp2
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ j := Nat.pow_le_pow_right (by omega) hj
        have := Nat.le_of_dvd (by norm_num) h1
        omega
      | @insert a s has ih =>
        intro hall hd
        rw [Finset.lcm_insert] at hd
        have ha : ¬ (p ^ j ∣ a) := hall a (mem_insert_self a s)
        have hs : ¬ (p ^ j ∣ s.lcm id) := ih (fun m hm ↦ hall m (mem_insert_of_mem hm))
        -- For a prime power `p^j`, `p^j ∣ lcm a b` implies `p^j ∣ a ∨ p^j ∣ b`.
        have hpa : ¬ (p ^ j ∣ a) := ha
        have hpb : ¬ (p ^ j ∣ s.lcm id) := hs
        have hor : p ^ j ∣ a ∨ p ^ j ∣ s.lcm id := by
          by_cases ha0 : a = 0
          · left; rw [ha0]; exact dvd_zero _
          by_cases hb0 : s.lcm id = 0
          · right; rw [hb0]; exact dvd_zero _
          have hfac := (hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero ha0 hb0)).mp hd
          rw [Nat.factorization_lcm ha0 hb0, Finsupp.sup_apply] at hfac
          rcases le_max_iff.mp hfac with h1 | h2
          · left; exact (hp.pow_dvd_iff_le_factorization ha0).mpr h1
          · right; exact (hp.pow_dvd_iff_le_factorization hb0).mpr h2
        exact hor.elim hpa hpb
    exact hnot (Ico 1 t) hlt hdvd
  · intro hlt
    have hpos : 1 ≤ p ^ j := Nat.one_le_pow j p hp.pos
    exact Finset.dvd_lcm (mem_Ico.mpr ⟨hpos, hlt⟩)

/-- **Exact prime-power sum identity (`codex_635_log.md` §1)**:
For every `u ≥ 1` and `t ≥ 1`,
`∑ d ∈ u.divisors.filter (t ≤ ·), Λ(d) = log u - log gcd(u, lcmBelow t) = fVal t u`. -/
theorem sum_vonMangoldt_ge_eq_fVal {t u : ℕ} (hu : 0 < u) :
    ∑ d ∈ u.divisors.filter (fun d ↦ t ≤ d), Λ d = fVal t u := by
  have hgcd_pos : 0 < Nat.gcd u (lcmBelow t) := Nat.gcd_pos_of_pos_left _ hu
  -- Split `u.divisors` into `{d | d < t}` and `{d | t ≤ d}`.
  have hpart : ∑ d ∈ u.divisors.filter (fun d ↦ t ≤ d), Λ d +
      ∑ d ∈ u.divisors.filter (fun d ↦ ¬ (t ≤ d)), Λ d = ∑ d ∈ u.divisors, Λ d :=
    Finset.sum_filter_add_sum_filter_not u.divisors (fun d ↦ t ≤ d) Λ
  have hfull : ∑ d ∈ u.divisors, Λ d = Real.log (u : ℝ) :=
    ArithmeticFunction.vonMangoldt_sum
  have hgcd_sum : ∑ d ∈ (Nat.gcd u (lcmBelow t)).divisors, Λ d =
      Real.log (Nat.gcd u (lcmBelow t) : ℝ) :=
    ArithmeticFunction.vonMangoldt_sum
  -- The `< t` divisors of `u` with `Λ d ≠ 0` are EXACTLY the divisors of `gcd(u, lcmBelow t)`
  -- with `Λ d ≠ 0`!
  have hbelow_eq :
      ∑ d ∈ u.divisors.filter (fun d ↦ ¬ (t ≤ d)), Λ d =
      ∑ d ∈ (Nat.gcd u (lcmBelow t)).divisors, Λ d := by
    refine Finset.sum_bij_ne_zero (fun d _ _ ↦ d) ?_ ?_ ?_ ?_
    · intro d hd hne
      simp only [mem_filter, Nat.mem_divisors] at hd
      have hpp : IsPrimePow d := by
        by_contra hnot
        exact hne (ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnot)
      obtain ⟨p, j, hp, hj, rfl⟩ := hpp
      have hlt : p ^ j < t := by omega
      have hd_T : p ^ j ∣ lcmBelow t := (prime_pow_dvd_lcmBelow_iff hp.nat_prime hj).mpr hlt
      exact Nat.mem_divisors.mpr ⟨Nat.dvd_gcd hd.1.1 hd_T, hgcd_pos.ne'⟩
    · intro d₁ _ _ d₂ _ _ h; exact h
    · intro d hd hne
      have hpp : IsPrimePow d := by
        by_contra hnot
        exact hne (ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnot)
      obtain ⟨p, j, hp, hj, rfl⟩ := hpp
      have hd_dvd := (Nat.mem_divisors.mp hd).1
      have hd_u : p ^ j ∣ u := hd_dvd.trans (Nat.gcd_dvd_left _ _)
      have hd_T : p ^ j ∣ lcmBelow t := hd_dvd.trans (Nat.gcd_dvd_right _ _)
      have hlt : p ^ j < t := (prime_pow_dvd_lcmBelow_iff hp.nat_prime hj).mp hd_T
      refine ⟨p ^ j, ?_, hne, rfl⟩
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd_u, hu.ne'⟩, by omega⟩
    · intro d _ _; rfl
  unfold fVal
  linarith

/-- **Exact allowed-step sum at a reserved slot `z_0 = (A - 1) * u` (`codex_635_log.md` §2 eq. (1))**:
For `A ≥ 2`, `u ≥ 1`, forbidding all steps `d ∣ lcmBelow t * (A - 1)` at `z_0 = (A - 1) * u`
leaves remaining `Λ`-sum equal to `fVal t u`! -/
theorem sum_vonMangoldt_allowed_at_reservation {t A u : ℕ} (hA : 2 ≤ A) (hu : 0 < u) :
    ∑ d ∈ ((A - 1) * u).divisors.filter (fun d ↦ t ≤ d ∧ ¬ (d ∣ lcmBelow t * (A - 1))), Λ d =
      fVal t u := by
  set M := A - 1
  have hM_pos : 0 < M := by omega
  have hMu_pos : 0 < M * u := Nat.mul_pos hM_pos hu
  set G := Nat.gcd (M * u) (lcmBelow t * M)
  have hG_eq : G = M * Nat.gcd u (lcmBelow t) := by
    simp only [G]
    rw [mul_comm (lcmBelow t) M, Nat.gcd_mul_left]
  have hG_pos : 0 < G := by
    rw [hG_eq]; exact Nat.mul_pos hM_pos (Nat.gcd_pos_of_pos_left _ hu)
  -- Key observation: for every prime power `d ∣ M * u`,
  -- `(t ≤ d ∧ ¬ (d ∣ lcmBelow t * M))` ↔ `¬ (d ∣ G)`!
  have hfilter_eq :
      ∑ d ∈ (M * u).divisors.filter (fun d ↦ t ≤ d ∧ ¬ (d ∣ lcmBelow t * M)), Λ d =
      ∑ d ∈ (M * u).divisors.filter (fun d ↦ ¬ (d ∣ G)), Λ d := by
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext d
    simp only [mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd_Mu, hne0⟩, _, hndvd⟩
      refine ⟨⟨hd_Mu, hne0⟩, fun hdG ↦ hndvd (hdG.trans (Nat.gcd_dvd_right _ _))⟩
    · rintro ⟨⟨hd_Mu, hne0⟩, hndvdG⟩
      refine ⟨⟨hd_Mu, hne0⟩, ?_, fun hdTM ↦ hndvdG (Nat.dvd_gcd hd_Mu hdTM)⟩
      -- If `d < t` and `d ∣ M * u`, can `d` fail to divide `lcmBelow t * M`?
      -- Wait: `d` might not be a prime power! Ah: if `d = 0` impossible; if `1 ≤ d < t`,
      -- `d ∣ lcmBelow t`, hence `d ∣ lcmBelow t * M`, contradicting `¬ (d ∣ G)`!
      by_contra hlt
      have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_Mu hMu_pos
      have hd_T : d ∣ lcmBelow t := Finset.dvd_lcm (mem_Ico.mpr ⟨hd_pos, by omega⟩)
      exact hndvdG (Nat.dvd_gcd hd_Mu (hd_T.trans (dvd_mul_right _ _)))
  rw [hfilter_eq]
  -- Now `∑_{d ∣ Mu, ¬ d ∣ G} Λ d = ∑_{d ∣ Mu} Λ d - ∑_{d ∣ G} Λ d = log(Mu) - log(G)`.
  have hpart : ∑ d ∈ (M * u).divisors.filter (fun d ↦ ¬ (d ∣ G)), Λ d +
      ∑ d ∈ (M * u).divisors.filter (fun d ↦ d ∣ G), Λ d = ∑ d ∈ (M * u).divisors, Λ d := by
    rw [add_comm]
    exact Finset.sum_filter_add_sum_filter_not (M * u).divisors (fun d ↦ d ∣ G) Λ
  have hsub_eq : (M * u).divisors.filter (fun d ↦ d ∣ G) = G.divisors := by
    ext d
    simp only [mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨_, hdG⟩; exact ⟨hdG, hG_pos.ne'⟩
    · rintro ⟨hdG, _⟩; exact ⟨⟨hdG.trans (Nat.gcd_dvd_left _ _), hMu_pos.ne'⟩, hdG⟩
  rw [hsub_eq] at hpart
  have h1 : ∑ d ∈ (M * u).divisors, Λ d = Real.log ((M * u : ℕ) : ℝ) :=
    ArithmeticFunction.vonMangoldt_sum
  have h2 : ∑ d ∈ G.divisors, Λ d = Real.log (G : ℝ) :=
    ArithmeticFunction.vonMangoldt_sum
  have hM_R : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
  have hu_R : (u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hu.ne'
  have hgcd_R : (Nat.gcd u (lcmBelow t) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.gcd_pos_of_pos_left _ hu).ne'
  have hlog1 : Real.log ((M * u : ℕ) : ℝ) = Real.log (M : ℝ) + Real.log (u : ℝ) := by
    push_cast; exact Real.log_mul hM_R hu_R
  have hlogG : Real.log (G : ℝ) = Real.log (M : ℝ) + Real.log (Nat.gcd u (lcmBelow t) : ℝ) := by
    rw [hG_eq]; push_cast; exact Real.log_mul hM_R hgcd_R
  rw [h1, h2, hlog1, hlogG] at hpart
  unfold fVal
  linarith

end Erdos635
