import Erdos635.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Erdős Problem #635 — Binary Windows Lemma (`codex_635_once.md` §3, eq. (6))

Completely elementary, measure-theory-free Lean 4 proof of the binary windows summation bound:
given a finite set `V ⊆ ℕ` with dyadic moduli `D v = 2^(k v) ≤ 2^Kmax` satisfying the nesting
congruence `min (D v₁) (D v₂) ∣ |v₁ - v₂|` for `v₁ ≠ v₂`, and any real center `β` and constant
`c₀ ≥ 0`, writing `U v = 1 + |v - β|`, we have:
```
  ∑ v ∈ V, max 0 (log (D v / U v) + c₀)
    ≤ Kmax * log 2 + (c₀ + log 2) * (Kmax + 1) * (⌈2 * exp c₀⌉ + 1).
```
ZERO `sorry`, standard axioms only.
-/

namespace Erdos635

open Finset Real

/-! ## 1. Elementary finite sum of pairwise disjoint open intervals inside `[A, B]` -/

/-- Elementary measure-free lemma: if a finite collection of pairs `(a i, b i)` indexed by
`i ∈ S` satisfies `A ≤ a i < b i ≤ B` and pairwise disjointness of `(a i, b i)`, then
`∑ i ∈ S, (b i - a i) ≤ B - A`. -/
lemma sum_disjoint_Ioo_le {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (a b : ι → ℝ) {A B : ℝ} (hAB : A ≤ B)
    (hlo : ∀ i ∈ S, A ≤ a i)
    (hlt : ∀ i ∈ S, a i < b i)
    (hhi : ∀ i ∈ S, b i ≤ B)
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → b i ≤ a j ∨ b j ≤ a i) :
    ∑ i ∈ S, (b i - a i) ≤ B - A := by
  induction S using Finset.strongInduction generalizing A with
  | H S ih =>
    by_cases hne : S.Nonempty
    · -- Pick `m ∈ S` minimizing `a m`!
      obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image S a hne
      set S' := S.erase m
      have hss : S' ⊂ S := Finset.erase_ssubset hm
      -- For every `j ∈ S'`, since `a m ≤ a j` and `j ≠ m`, disjointness gives `b m ≤ a j`!
      have hbm_le : ∀ j ∈ S', b m ≤ a j := by
        intro j hj
        have hjS : j ∈ S := Finset.mem_of_mem_erase hj
        have hjm : m ≠ j := (Finset.ne_of_mem_erase hj).symm
        rcases hdisj m hm j hjS hjm with h1 | h2
        · exact h1
        · have ham : a m ≤ a j := hmin j hjS
          have hltj : a j < b j := hlt j hjS
          linarith
      have hrec : ∑ i ∈ S', (b i - a i) ≤ B - b m :=
        ih S' hss (hhi m hm) hbm_le
          (fun j hj ↦ hlt j (Finset.mem_of_mem_erase hj))
          (fun j hj ↦ hhi j (Finset.mem_of_mem_erase hj))
          (fun i hi j hj hij ↦ hdisj i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj) hij)
      have hsplit : ∑ i ∈ S, (b i - a i) = (b m - a m) + ∑ i ∈ S', (b i - a i) :=
        (Finset.add_sum_erase S (fun i ↦ b i - a i) hm).symm
      have hamA : A ≤ a m := hlo m hm
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp only [Finset.sum_empty]
      linarith

/-! ## 2. Cardinality bound at a single dyadic level `k` -/

/-- If `W ⊆ ℕ` is a finite set where every `v ∈ W` satisfies `|v - β| < R` and any two distinct
`v₁, v₂ ∈ W` satisfy `D ∣ |v₁ - v₂|` (`D ≥ 1`), then `W.card ≤ ⌈2 * R / D⌉₊ + 1`. -/
lemma card_level_le {W : Finset ℕ} {D : ℕ} {β R : ℝ}
    (hD : 0 < D)
    (hwin : ∀ v ∈ W, |(v : ℝ) - β| < R)
    (hcong : ∀ v₁ ∈ W, ∀ v₂ ∈ W, v₁ ≠ v₂ → D ∣ Int.natAbs ((v₁ : ℤ) - (v₂ : ℤ))) :
    W.card ≤ Nat.ceil (2 * R / (D : ℝ)) + 1 := by
  by_cases hne : W.Nonempty
  · set vmin := W.min' hne
    have hvmin_mem : vmin ∈ W := Finset.min'_mem W hne
    have hDR : (0 : ℝ) < D := Nat.cast_pos.mpr hD
    set M := Nat.ceil (2 * R / (D : ℝ)) + 1
    -- Map `v ↦ (v - vmin) / D` injectively into `range M`!
    have hmaps : ∀ v ∈ W, (v - vmin) / D ∈ range M := by
      intro v hv
      have hge : vmin ≤ v := Finset.min'_le W v hv
      have h1 := hwin v hv
      have h2 := hwin vmin hvmin_mem
      have hdiffR : ((v - vmin : ℕ) : ℝ) < 2 * R := by
        rw [Nat.cast_sub hge]
        have habs : (v : ℝ) - (vmin : ℝ) ≤ |(v : ℝ) - β| + |(vmin : ℝ) - β| := by
          have : (v : ℝ) - (vmin : ℝ) = ((v : ℝ) - β) - ((vmin : ℝ) - β) := by ring
          calc (v : ℝ) - (vmin : ℝ) ≤ |(v : ℝ) - (vmin : ℝ)| := le_abs_self _
            _ = |((v : ℝ) - β) - ((vmin : ℝ) - β)| := by rw [this]
            _ ≤ |(v : ℝ) - β| + |(vmin : ℝ) - β| := abs_sub _ _
        linarith
      have hqR : (((v - vmin) / D : ℕ) : ℝ) ≤ ((v - vmin : ℕ) : ℝ) / (D : ℝ) := by
        rw [le_div_iff₀ hDR]
        exact_mod_cast Nat.div_mul_le_self (v - vmin) D
      have hqlt : (((v - vmin) / D : ℕ) : ℝ) < 2 * R / (D : ℝ) :=
        lt_of_le_of_lt hqR (div_lt_div_of_pos_right hdiffR hDR)
      have hq_le_ceil : (v - vmin) / D ≤ Nat.ceil (2 * R / (D : ℝ)) := by
        exact_mod_cast (hqlt.le.trans (Nat.le_ceil _))
      rw [mem_range]; omega
    have hinj : Set.InjOn (fun v : ℕ ↦ (v - vmin) / D) W := by
      intro v₁ hv₁ v₂ hv₂ heq
      dsimp only at heq
      have hge1 : vmin ≤ v₁ := Finset.min'_le W v₁ hv₁
      have hge2 : vmin ≤ v₂ := Finset.min'_le W v₂ hv₂
      have hd1 : D ∣ v₁ - vmin := by
        by_cases h : v₁ = vmin
        · simp [h]
        · have hc := hcong v₁ hv₁ vmin hvmin_mem h
          have habs : Int.natAbs ((v₁ : ℤ) - (vmin : ℤ)) = v₁ - vmin := by omega
          rwa [habs] at hc
      have hd2 : D ∣ v₂ - vmin := by
        by_cases h : v₂ = vmin
        · simp [h]
        · have hc := hcong v₂ hv₂ vmin hvmin_mem h
          have habs : Int.natAbs ((v₂ : ℤ) - (vmin : ℤ)) = v₂ - vmin := by omega
          rwa [habs] at hc
      have hmul : v₁ - vmin = v₂ - vmin := by
        calc v₁ - vmin = D * ((v₁ - vmin) / D) := (Nat.mul_div_cancel' hd1).symm
          _ = D * ((v₂ - vmin) / D) := by rw [heq]
          _ = v₂ - vmin := Nat.mul_div_cancel' hd2
      omega
    calc
      W.card = (W.image (fun v : ℕ ↦ (v - vmin) / D)).card := (card_image_of_injOn hinj).symm
      _ ≤ (range M).card := card_le_card (image_subset_iff.mpr hmaps)
      _ = M := card_range M
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, card_empty]
    exact Nat.zero_le _

/-! ## 3. Main Binary Windows Summation Theorem (`codex_635_once.md` §3 eq. (6)) -/

/-- **Binary Windows Lemma (`codex_635_once.md` §3, eq. (6))**:
Let `V ⊆ ℕ` be finite, `k : ℕ → ℕ` assign dyadic exponents `k v ≤ Kmax` with `D v = 2^(k v)`,
and suppose for all `v₁ ≠ v₂ ∈ V`, `min (D v₁) (D v₂) ∣ |v₁ - v₂|`.
Then for every real center `β` and every constant `c₀ ≥ 0`, writing `U v = 1 + |v - β|`:
```
  ∑ v ∈ V, max 0 (log (D v / U v) + c₀)
    ≤ Kmax * log 2 + (c₀ + log 2) * (Kmax + 1) * (⌈2 * exp c₀⌉₊ + 1).
```
In particular this is `O_{c₀}(Kmax + 1)` with an explicit constant! -/
theorem binary_windows_sum_bound
    (V : Finset ℕ) (k : ℕ → ℕ) (Kmax : ℕ) (β c₀ : ℝ) (hc₀ : 0 ≤ c₀)
    (hk_le : ∀ v ∈ V, k v ≤ Kmax)
    (hnest : ∀ v₁ ∈ V, ∀ v₂ ∈ V, v₁ ≠ v₂ →
      min (2 ^ k v₁) (2 ^ k v₂) ∣ Int.natAbs ((v₁ : ℤ) - (v₂ : ℤ))) :
    ∑ v ∈ V, max 0 (Real.log (((2 ^ k v : ℕ) : ℝ) / (1 + |(v : ℝ) - β|)) + c₀) ≤
      (Kmax : ℝ) * Real.log 2 +
      (c₀ + Real.log 2) * ((Kmax : ℝ) + 1) * ((Nat.ceil (2 * Real.exp c₀) : ℝ) + 1) := by
  -- Helper shorthand
  let U : ℕ → ℝ := fun v ↦ 1 + |(v : ℝ) - β|
  let D : ℕ → ℕ := fun v ↦ 2 ^ k v
  have hU_ge1 : ∀ v, 1 ≤ U v := fun v ↦ by simp only [U]; linarith [abs_nonneg ((v : ℝ) - β)]
  have hU_pos : ∀ v, 0 < U v := fun v ↦ by linarith [hU_ge1 v]
  have hD_pos : ∀ v, (0 : ℝ) < (D v : ℝ) := fun v ↦ by
    simp only [D]; exact_mod_cast pow_pos (by norm_num : 0 < 2) (k v)
  -- Restrict to strictly positive terms `Vpos`.
  set Vpos := V.filter (fun v ↦ 0 < Real.log ((D v : ℝ) / U v) + c₀)
  have hsum_Vpos :
      ∑ v ∈ V, max 0 (Real.log ((D v : ℝ) / U v) + c₀) =
      ∑ v ∈ Vpos, (Real.log ((D v : ℝ) / U v) + c₀) := by
    rw [← Finset.sum_filter_add_sum_filter_not V (fun v ↦ 0 < Real.log ((D v : ℝ) / U v) + c₀)]
    have hzero : ∑ v ∈ V.filter (fun v ↦ ¬ (0 < Real.log ((D v : ℝ) / U v) + c₀)),
        max 0 (Real.log ((D v : ℝ) / U v) + c₀) = 0 := by
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      have hle : Real.log ((D v : ℝ) / U v) + c₀ ≤ 0 := not_lt.mp (mem_filter.mp hv).2
      exact max_eq_left hle
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    exact max_eq_right (le_of_lt (mem_filter.mp hv).2)
  rw [hsum_Vpos]
  -- Step 1: Bound `Vpos.card ≤ (Kmax + 1) * (⌈2 * exp c₀⌉₊ + 1)`.
  have hVpos_card : Vpos.card ≤ (Kmax + 1) * (Nat.ceil (2 * Real.exp c₀) + 1) := by
    -- Partition `Vpos` by `k v ∈ range (Kmax + 1)`.
    have hpart : Vpos.card = ∑ j ∈ range (Kmax + 1), (Vpos.filter (fun v ↦ k v = j)).card := by
      have hmaps : ∀ v ∈ Vpos, k v ∈ range (Kmax + 1) := fun v hv ↦
        mem_range.mpr (Nat.lt_succ_of_le (hk_le v (mem_filter.mp hv).1))
      exact Finset.card_eq_sum_card_fiberwise hmaps
    rw [hpart]
    calc
      ∑ j ∈ range (Kmax + 1), (Vpos.filter (fun v ↦ k v = j)).card
          ≤ ∑ _j ∈ range (Kmax + 1), (Nat.ceil (2 * Real.exp c₀) + 1) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            set W := Vpos.filter (fun v ↦ k v = j)
            have hD2 : 0 < 2 ^ j := pow_pos (by norm_num) j
            have hwin : ∀ v ∈ W, |(v : ℝ) - β| < Real.exp c₀ * ((2 ^ j : ℕ) : ℝ) := by
              intro v hv
              have hvpos := (mem_filter.mp hv).1
              have hkj : k v = j := (mem_filter.mp hv).2
              have hlt0 : 0 < Real.log ((D v : ℝ) / U v) + c₀ := (mem_filter.mp hvpos).2
              have hlog_lt : Real.log (U v) < Real.log (Real.exp c₀ * (D v : ℝ)) := by
                rw [Real.log_div (hD_pos v).ne' (hU_pos v).ne'] at hlt0
                rw [Real.log_mul (Real.exp_pos c₀).ne' (hD_pos v).ne', Real.log_exp]
                linarith
              have hU_lt : U v < Real.exp c₀ * (D v : ℝ) :=
                (Real.log_lt_log_iff (hU_pos v) (by positivity)).mp hlog_lt
              have hDj : (D v : ℝ) = ((2 ^ j : ℕ) : ℝ) := by simp only [D, hkj]
              rw [hDj] at hU_lt
              simp only [U] at hU_lt
              linarith
            have hcong : ∀ v₁ ∈ W, ∀ v₂ ∈ W, v₁ ≠ v₂ →
                2 ^ j ∣ Int.natAbs ((v₁ : ℤ) - (v₂ : ℤ)) := by
              intro v₁ hv₁ v₂ hv₂ hne
              have hk1 : k v₁ = j := (mem_filter.mp hv₁).2
              have hk2 : k v₂ = j := (mem_filter.mp hv₂).2
              have h := hnest v₁ (mem_filter.mp (mem_filter.mp hv₁).1).1
                              v₂ (mem_filter.mp (mem_filter.mp hv₂).1).1 hne
              simpa [hk1, hk2] using h
            have hc := card_level_le (W := W) (D := 2 ^ j) (β := β)
              (R := Real.exp c₀ * ((2 ^ j : ℕ) : ℝ)) hD2 hwin hcong
            have hsimp : 2 * (Real.exp c₀ * ((2 ^ j : ℕ) : ℝ)) / ((2 ^ j : ℕ) : ℝ) =
                2 * Real.exp c₀ := by
              have hne : ((2 ^ j : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hD2.ne'
              field_simp
            rwa [hsimp] at hc
      _ = (Kmax + 1) * (Nat.ceil (2 * Real.exp c₀) + 1) := by
            simp [Finset.sum_const, Finset.card_range]
  -- Step 2: Split `Vpos` into intervals `log(2 U v) < log(D v)` (nonempty) and empty ones!
  set Vint := Vpos.filter (fun v ↦ Real.log (2 * U v) < Real.log (D v : ℝ))
  have hint_sum :
      ∑ v ∈ Vint, (Real.log (D v : ℝ) - Real.log (2 * U v)) ≤ (Kmax : ℝ) * Real.log 2 := by
    have hKnonneg : 0 ≤ (Kmax : ℝ) * Real.log 2 := by
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
    have hsum := sum_disjoint_Ioo_le Vint (fun v ↦ Real.log (2 * U v)) (fun v ↦ Real.log (D v : ℝ))
      (A := 0) (B := (Kmax : ℝ) * Real.log 2) hKnonneg
      (fun v _ ↦ Real.log_nonneg (by linarith [hU_ge1 v]))
      (fun v hv ↦ (mem_filter.mp hv).2)
      (fun v hv ↦ by
        have hvV : v ∈ V := (mem_filter.mp (mem_filter.mp hv).1).1
        have hle : (D v : ℝ) ≤ (2 : ℝ) ^ Kmax := by
          have : D v ≤ 2 ^ Kmax := Nat.pow_le_pow_right (by norm_num) (hk_le v hvV)
          exact_mod_cast this
        calc Real.log (D v : ℝ) ≤ Real.log ((2 : ℝ) ^ Kmax) := Real.log_le_log (hD_pos v) hle
          _ = (Kmax : ℝ) * Real.log 2 := Real.log_pow 2 Kmax)
      (fun v₁ hv₁ v₂ hv₂ hne ↦ by
        -- If neither `log(D v₁) ≤ log(2 U v₂)` nor `log(D v₂) ≤ log(2 U v₁)`, then
        -- `2 * max (U v₁) (U v₂) < min (D v₁) (D v₂)`, contradicting `hnest`!
        by_contra hnot
        push Not at hnot
        have h1 : 2 * U v₂ < (D v₁ : ℝ) :=
          (Real.log_lt_log_iff (by linarith [hU_pos v₂]) (hD_pos v₁)).mp hnot.1
        have h2 : 2 * U v₁ < (D v₂ : ℝ) :=
          (Real.log_lt_log_iff (by linarith [hU_pos v₁]) (hD_pos v₂)).mp hnot.2
        have h1' : 2 * U v₁ < (D v₁ : ℝ) :=
          (Real.log_lt_log_iff (by linarith [hU_pos v₁]) (hD_pos v₁)).mp (mem_filter.mp hv₁).2
        have h2' : 2 * U v₂ < (D v₂ : ℝ) :=
          (Real.log_lt_log_iff (by linarith [hU_pos v₂]) (hD_pos v₂)).mp (mem_filter.mp hv₂).2
        have hdiff_lt : (Int.natAbs ((v₁ : ℤ) - (v₂ : ℤ)) : ℝ) < (min (D v₁) (D v₂) : ℕ) := by
          have habs : (Int.natAbs ((v₁ : ℤ) - (v₂ : ℤ)) : ℝ) = |(v₁ : ℝ) - (v₂ : ℝ)| := by
            rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
            push_cast; rfl
          rw [habs]
          have htri : |(v₁ : ℝ) - (v₂ : ℝ)| < U v₁ + U v₂ := by
            have : (v₁ : ℝ) - (v₂ : ℝ) = ((v₁ : ℝ) - β) - ((v₂ : ℝ) - β) := by ring
            calc |(v₁ : ℝ) - (v₂ : ℝ)| = |((v₁ : ℝ) - β) - ((v₂ : ℝ) - β)| := by rw [this]
              _ ≤ |(v₁ : ℝ) - β| + |(v₂ : ℝ) - β| := abs_sub _ _
              _ < U v₁ + U v₂ := by simp only [U]; linarith
          have hminR : ((min (D v₁) (D v₂) : ℕ) : ℝ) = min (D v₁ : ℝ) (D v₂ : ℝ) := by
            push_cast; rfl
          rw [hminR]
          refine lt_of_lt_of_le htri (le_min ?_ ?_) <;> linarith
        have hdiff_ltN : Int.natAbs ((v₁ : ℤ) - (v₂ : ℤ)) < min (D v₁) (D v₂) := by
          exact_mod_cast hdiff_lt
        have hdiff_pos : 0 < Int.natAbs ((v₁ : ℤ) - (v₂ : ℤ)) := by omega
        have hdvd := hnest v₁ (mem_filter.mp (mem_filter.mp hv₁).1).1
                           v₂ (mem_filter.mp (mem_filter.mp hv₂).1).1 hne
        have hle := Nat.le_of_dvd hdiff_pos hdvd
        simp only [D] at hdiff_ltN
        omega)
    linarith
  -- Step 3: For each `v ∈ Vpos`, `log(D v / U v) + c₀ ≤ max 0 (log(D v) - log(2 U v)) + (c₀ + log 2)`.
  have hpointwise : ∀ v ∈ Vpos,
      Real.log ((D v : ℝ) / U v) + c₀ ≤
        max 0 (Real.log (D v : ℝ) - Real.log (2 * U v)) + (c₀ + Real.log 2) := by
    intro v _
    have hlog_eq : Real.log ((D v : ℝ) / U v) =
        (Real.log (D v : ℝ) - Real.log (2 * U v)) + Real.log 2 := by
      rw [Real.log_div (hD_pos v).ne' (hU_pos v).ne', Real.log_mul (by norm_num) (hU_pos v).ne']
      ring
    rw [hlog_eq]
    linarith [le_max_right 0 (Real.log (D v : ℝ) - Real.log (2 * U v))]
  have hmax_sum :
      ∑ v ∈ Vpos, max 0 (Real.log (D v : ℝ) - Real.log (2 * U v)) =
      ∑ v ∈ Vint, (Real.log (D v : ℝ) - Real.log (2 * U v)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Vpos (fun v ↦ Real.log (2 * U v) < Real.log (D v : ℝ))]
    have hzero : ∑ v ∈ Vpos.filter (fun v ↦ ¬ (Real.log (2 * U v) < Real.log (D v : ℝ))),
        max 0 (Real.log (D v : ℝ) - Real.log (2 * U v)) = 0 := by
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      have hle : Real.log (D v : ℝ) ≤ Real.log (2 * U v) := not_lt.mp (mem_filter.mp hv).2
      exact max_eq_left (by linarith)
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    exact max_eq_right (by linarith [(mem_filter.mp hv).2])
  have hfinal :
      ∑ v ∈ Vpos, (Real.log ((D v : ℝ) / U v) + c₀) ≤
      (Kmax : ℝ) * Real.log 2 + (c₀ + Real.log 2) * (Vpos.card : ℝ) := by
    calc
      ∑ v ∈ Vpos, (Real.log ((D v : ℝ) / U v) + c₀)
          ≤ ∑ v ∈ Vpos, (max 0 (Real.log (D v : ℝ) - Real.log (2 * U v)) + (c₀ + Real.log 2)) :=
            Finset.sum_le_sum hpointwise
      _ = (∑ v ∈ Vpos, max 0 (Real.log (D v : ℝ) - Real.log (2 * U v))) +
          (Vpos.card : ℝ) * (c₀ + Real.log 2) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ = (∑ v ∈ Vint, (Real.log (D v : ℝ) - Real.log (2 * U v))) +
          (c₀ + Real.log 2) * (Vpos.card : ℝ) := by rw [hmax_sum]; ring
      _ ≤ (Kmax : ℝ) * Real.log 2 + (c₀ + Real.log 2) * (Vpos.card : ℝ) := by linarith
  have hcardR : (Vpos.card : ℝ) ≤ ((Kmax : ℝ) + 1) * ((Nat.ceil (2 * Real.exp c₀) : ℝ) + 1) := by
    exact_mod_cast hVpos_card
  have hc0log2 : 0 ≤ c₀ + Real.log 2 := by
    linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  nlinarith

end Erdos635
