import Erdos635.Windows

/-!
# Binary windows for Erdős problem 635

Separate the cost of each contributing index into the length of a logarithmic
interval and a fixed cost. The intervals are disjoint, and the number of
contributing indices per dyadic scale is bounded uniformly in the center.
-/

namespace Erdos635

open Finset

/-- Points separated by at least δ consume δ units of length each. -/
private lemma win_separated_card (s : Finset ℕ) (f : ℕ → ℝ) (a b δ : ℝ)
    (hab : a ≤ b) (hδ : 0 < δ)
    (hf : ∀ i ∈ s, a ≤ f i ∧ f i ≤ b)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ ≤ |f i - f j|) :
    (s.card : ℝ) * δ ≤ b - a + δ := by
  have h := sum_disjoint_Ioo_le s f (fun i => f i + δ) (A := a) (B := b + δ)
    (by linarith) (fun i hi => (hf i hi).1) (fun _ _ => lt_add_of_pos_right _ hδ)
    (fun i hi => add_le_add_left (hf i hi).2 δ) (by
      intro i hi j hj hij
      rcases le_abs.mp (hsep i hi j hj hij) with h | h
      · right; linarith
      · left; linarith)
  simp only [add_sub_cancel_left, sum_const, nsmul_eq_mul] at h
  linarith

/-- Distinct indices are separated by the smaller of the two moduli. -/
private lemma win_gap {i j d e : ℕ} (hij : i ≠ j)
    (hd : min d e ∣ Int.natAbs ((i : ℤ) - (j : ℤ))) :
    min (d : ℝ) (e : ℝ) ≤ |(i : ℝ) - (j : ℝ)| := by
  have h := Nat.le_of_dvd (Int.natAbs_sub_pos_iff.mpr (by exact_mod_cast hij)) hd
  have hc := (Nat.cast_le (α := ℝ)).mpr h
  rwa [Nat.cast_min, Nat.cast_natAbs, Int.cast_abs, Int.cast_sub, Int.cast_natCast,
    Int.cast_natCast] at hc

/-- The different scales have logarithms at least log 2 apart. -/
private lemma win_log_card (t : Finset ℕ) {M : ℝ} (hM : 2 ≤ M)
    (ht : ∀ d ∈ t, ∃ k : ℕ, d = 2 ^ k ∧ (d : ℝ) ≤ M) :
    (t.card : ℝ) ≤ (2 / Real.log 2) * Real.log M := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hM
  have h := win_separated_card t (fun d => Real.log d) 0 (Real.log M) (Real.log 2)
    (h₂.le.trans hl) h₂ (by
      intro d hd
      obtain ⟨k, rfl, hk⟩ := ht d hd
      have hk' : (1 : ℝ) ≤ ↑((2 : ℕ) ^ k) := by
        push_cast
        exact one_le_pow₀ (by norm_num)
      exact ⟨Real.log_nonneg hk', Real.log_le_log (zero_lt_one.trans_le hk') hk⟩) (by
      intro d hd e he hne
      obtain ⟨k, rfl, _⟩ := ht d hd
      obtain ⟨m, rfl, _⟩ := ht e he
      have hkm : k ≠ m := fun h => hne (by rw [h])
      push_cast
      rw [Real.log_pow, Real.log_pow, le_abs]
      rcases lt_or_gt_of_ne hkm with hp | hp
      · have hk : (k : ℝ) + 1 ≤ m := by exact_mod_cast hp
        right
        linarith [mul_le_mul_of_nonneg_right hk h₂.le]
      · have hm : (m : ℝ) + 1 ≤ k := by exact_mod_cast hp
        left
        linarith [mul_le_mul_of_nonneg_right hm h₂.le])
  rw [div_mul_eq_mul_div, le_div_iff₀ h₂]
  linarith

/-- Count the indices inside the contributing region, one modulus at a time. -/
private lemma win_active_card (s : Finset ℕ) (D : ℕ → ℕ) (β c₀ M : ℝ) (hM : 2 ≤ M)
    (hpow : ∀ i ∈ s, ∃ k : ℕ, D i = 2 ^ k ∧ (D i : ℝ) ≤ M)
    (hnest : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      min (D i) (D j) ∣ Int.natAbs ((i : ℤ) - (j : ℤ)))
    (hnear : ∀ i ∈ s, |(i : ℝ) - β| ≤ Real.exp c₀ * D i) :
    (s.card : ℝ) ≤ (2 * Real.exp c₀ + 1) * ((2 / Real.log 2) * Real.log M) := by
  have ht : ∀ d ∈ s.image D, ∃ k : ℕ, d = 2 ^ k ∧ (d : ℝ) ≤ M := by
    intro d hd
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hd
    exact hpow i hi
  have hfiber : ∀ d ∈ s.image D, ((s.filter (fun i => D i = d)).card : ℝ) ≤
      2 * Real.exp c₀ + 1 := by
    intro d hd
    have hdpos : 0 < (d : ℝ) := by
      obtain ⟨k, rfl, _⟩ := ht d hd
      positivity
    have h := win_separated_card (s.filter (fun i => D i = d)) Nat.cast
      (β - Real.exp c₀ * d) (β + Real.exp c₀ * d) d
      (by linarith [mul_pos (Real.exp_pos c₀) hdpos]) hdpos (by
        intro i hi
        obtain ⟨hi, hdi⟩ := mem_filter.mp hi
        have h := hnear i hi
        rw [hdi, abs_sub_le_iff] at h
        constructor <;> linarith) (by
        intro i hi j hj hij
        obtain ⟨hi, hdi⟩ := mem_filter.mp hi
        obtain ⟨hj, hdj⟩ := mem_filter.mp hj
        have h := win_gap hij (hnest i hi j hj hij)
        simpa only [hdi, hdj, min_self] using h)
    apply (mul_le_mul_iff_left₀ hdpos).mp
    linarith
  calc
    (s.card : ℝ) = ∑ d ∈ s.image D, ((s.filter (fun i => D i = d)).card : ℝ) := by
      have h : Set.MapsTo D (s : Set ℕ) (s.image D : Set ℕ) :=
        fun _ hi => mem_image_of_mem D hi
      exact_mod_cast card_eq_sum_card_fiberwise h
    _ ≤ ∑ _ ∈ s.image D, (2 * Real.exp c₀ + 1) := sum_le_sum hfiber
    _ = (2 * Real.exp c₀ + 1) * (s.image D).card := by
      rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (win_log_card _ hM ht) (by positivity)

private lemma win_positive_sum (s : Finset ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ s, max 0 (f i) = ∑ i ∈ s with 0 < f i, f i := by
  rw [sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : 0 < f i
  · rw [if_pos h, max_eq_right h.le]
  · rw [if_neg h, max_eq_left (not_lt.mp h)]

/-- The nonempty intervals (log (2U), log D) fit disjointly in [0, log M]. -/
private lemma win_lengths (s : Finset ℕ) (D : ℕ → ℕ) (β M : ℝ) (hM : 2 ≤ M)
    (hD : ∀ i ∈ s, 0 < (D i : ℝ) ∧ (D i : ℝ) ≤ M)
    (hnest : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      min (D i) (D j) ∣ Int.natAbs ((i : ℤ) - (j : ℤ))) :
    ∑ i ∈ s, max 0 (Real.log (D i) - Real.log (2 * (1 + |(i : ℝ) - β|))) ≤
      Real.log M := by
  let U (i : ℕ) : ℝ := 1 + |(i : ℝ) - β|
  let T := s.filter (fun i => 0 < Real.log (D i) - Real.log (2 * U i))
  have sub : T ⊆ s := filter_subset _ _
  have small : ∀ i ∈ T, 2 * U i < (D i : ℝ) := by
    intro i hi
    apply (Real.log_lt_log_iff (by unfold U; positivity) (hD i (sub hi)).1).mp
    exact sub_pos.mp (mem_filter.mp hi).2
  rw [win_positive_sum]
  have h := sum_disjoint_Ioo_le T (fun i => Real.log (2 * U i)) (fun i => Real.log (D i))
    (A := 0) (B := Real.log M) (Real.log_nonneg (by linarith))
    (fun i _ => Real.log_nonneg (by unfold U; linarith [abs_nonneg ((i : ℝ) - β)]))
    (fun _ hi => sub_pos.mp (mem_filter.mp hi).2)
    (fun i hi => Real.log_le_log (hD i (sub hi)).1 (hD i (sub hi)).2) (by
      intro i hi j hj hij
      have htri : |(i : ℝ) - j| ≤ U i + U j := by
        have h := abs_sub_le (i : ℝ) β (j : ℝ)
        rw [abs_sub_comm β] at h
        unfold U
        linarith
      have hgap := (win_gap hij (hnest i (sub hi) j (sub hj) hij)).trans htri
      rcases min_le_iff.mp hgap with h | h
      · left
        exact Real.log_le_log (hD i (sub hi)).1 (by linarith [small i hi])
      · right
        exact Real.log_le_log (hD j (sub hj)).1 (by linarith [small j hj]))
  rw [sub_zero] at h
  exact h

/-- Explicit coefficient for binary windows, independent of the center and the moduli. -/
noncomputable def C_win (c₀ : ℝ) : ℝ :=
  1 + (max c₀ 0 + Real.log 2) * (2 * Real.exp c₀ + 1) * (2 / Real.log 2)

theorem C_win_nonneg (c₀ : ℝ) : 0 ≤ C_win c₀ := by
  have hc : 0 ≤ max c₀ 0 := le_max_right _ _
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold C_win
  positivity

/-- Binary windows, equation (6) of §3 in `paper/codex_635_once.md`, for a real
upper bound on D and an arbitrary real shift c₀. -/
theorem binary_windows_sum_bound_real
    (V : Finset ℕ) (D : ℕ → ℕ) (β c₀ Dmax : ℝ) (hDmax : 2 ≤ Dmax)
    (hpow : ∀ v ∈ V, ∃ k : ℕ, D v = 2 ^ k ∧ (D v : ℝ) ≤ Dmax)
    (hnest : ∀ v₁ ∈ V, ∀ v₂ ∈ V, v₁ ≠ v₂ →
      min (D v₁) (D v₂) ∣ Int.natAbs ((v₁ : ℤ) - (v₂ : ℤ))) :
    ∑ v ∈ V, max 0 (Real.log ((D v : ℝ) / (1 + |(v : ℝ) - β|)) + c₀) ≤
      C_win c₀ * Real.log Dmax := by
  let U (v : ℕ) : ℝ := 1 + |(v : ℝ) - β|
  let f (v : ℕ) := Real.log ((D v : ℝ) / U v) + c₀
  let S := V.filter (fun v => 0 < f v)
  have sub : S ⊆ V := filter_subset _ _
  have hu : ∀ v, 0 < U v := by intro v; unfold U; positivity
  have hd : ∀ v ∈ S, 0 < (D v : ℝ) ∧ (D v : ℝ) ≤ Dmax := by
    intro v hv
    obtain ⟨k, hk, hle⟩ := hpow v (sub hv)
    exact ⟨by rw [hk]; positivity, hle⟩
  have hs : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      min (D i) (D j) ∣ Int.natAbs ((i : ℤ) - (j : ℤ)) :=
    fun i hi j hj => hnest i (sub hi) j (sub hj)
  have hnear : ∀ v ∈ S, |(v : ℝ) - β| ≤ Real.exp c₀ * D v := by
    intro v hv
    have h : 0 < f v := (mem_filter.mp hv).2
    have hdv := (hd v hv).1
    unfold f at h
    rw [Real.log_div hdv.ne' (hu v).ne'] at h
    have hu' : U v < Real.exp c₀ * D v := by
      apply (Real.log_lt_log_iff (hu v) (mul_pos (Real.exp_pos c₀) hdv)).mp
      rw [Real.log_mul (Real.exp_pos c₀).ne' hdv.ne', Real.log_exp]
      linarith
    unfold U at hu'
    linarith
  have hc := win_active_card S D β c₀ Dmax hDmax (fun v hv => hpow v (sub hv)) hs hnear
  have hl := win_lengths S D β Dmax hDmax hd hs
  have hcost : 0 ≤ max c₀ 0 + Real.log 2 :=
    add_nonneg (le_max_right _ _) (Real.log_nonneg (by norm_num))
  calc
    _ = ∑ v ∈ S, f v := win_positive_sum V f
    _ ≤ ∑ v ∈ S, (max 0 (Real.log (D v) - Real.log (2 * U v)) +
          (max c₀ 0 + Real.log 2)) := by
      refine sum_le_sum fun v hv => ?_
      unfold f
      rw [Real.log_div (hd v hv).1.ne' (hu v).ne',
        Real.log_mul (by norm_num) (hu v).ne']
      linarith [le_max_left c₀ 0,
        le_max_right 0 (Real.log (D v) - (Real.log 2 + Real.log (U v)))]
    _ ≤ Real.log Dmax + ((2 * Real.exp c₀ + 1) * ((2 / Real.log 2) * Real.log Dmax)) *
          (max c₀ 0 + Real.log 2) := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul]
      exact add_le_add hl (mul_le_mul_of_nonneg_right hc hcost)
    _ = _ := by unfold C_win; ring

#print axioms C_win_nonneg
#print axioms binary_windows_sum_bound_real

end Erdos635
