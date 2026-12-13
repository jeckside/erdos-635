import Erdos635.CodexE1Local

/-! E1 credit for one marker coefficient. The cofactor split is at √M, so that
the estimate does not need a lower bound for M in terms of N. -/

namespace Erdos635.E1

open Finset Real

variable {ι : Type*} {N M : ℕ} {σ : Bool}

/-- The sum over all primes at one prescribed level per prime.
The two applications will use the top level of M and the extra level. -/
private lemma one_level (s : Finset ι) (Y P J : ι → ℕ) (L : ℕ → ℕ)
    (hM : 2 ≤ M) (hMN : M ≤ N)
    (hu : E1Unique s Y P J (fun _ => σ))
    (hc : ∀ i ∈ s, E1Step N (Y i) (P i) (J i) ∧ E1At M (Y i) (P i) (J i) σ)
    (hl : ∀ i ∈ s, J i = L (P i)) :
    ∑ i ∈ s, log (P i : ℝ) ≤ 5 * log N := by
  let R := s.image P
  let F := fun p => ∑ i ∈ s with P i = p, log (P i : ℝ)
  have hN : 0 < N := by omega
  have hMp : 0 < M := by omega
  have hZ : 0 ≤ log (N : ℝ) := log_nonneg (by exact_mod_cast hN)
  have hpr : ∀ p ∈ R, p.Prime ∧ p ∣ M := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
    exact ⟨(hc i hi).1.hp, (hc i hi).2.1⟩
  have hfp : ∀ p ∈ R, F p ≤ log N ∧
      ((p ^ M.factorization p)^2 ≤ M →
        F p ≤ 2 * ((Nat.log M N : ℝ) + 1) * log p) := by
    intro p hp
    let W := s.filter (fun i => P i = p)
    have hwp : ∀ i ∈ W, P i = p := fun _ h => (mem_filter.mp h).2
    have hws : W ⊆ s := filter_subset _ _
    have hwj : ∀ i ∈ W, J i = L p := by
      intro i hi
      rw [hl i (hws hi), hwp i hi]
    have hi : Set.InjOn Y W := by
      intro i hi k hk he
      exact hu i (hws hi) k (hws hk) he ((hwp i hi).trans (hwp k hk).symm)
        ((hwj i hi).trans (hwj k hk).symm) rfl
    have hw := fixed_card (N := N) (j := L p) (σ := σ) W Y hM (hpr p hp).1 hi (by
      intro i hi
      rw [← hwj i hi, ← hwp i hi]
      exact hc i (hws hi))
    have he : F p = W.card * log (p : ℝ) := by
      calc
        F p = ∑ _i ∈ W, log (p : ℝ) :=
          sum_congr rfl fun i hi => by rw [hwp i hi]
        _ = _ := by simp
    rw [he]
    have hpp := (hpr p hp).1.pos
    have hp0 : 0 ≤ log (p : ℝ) := log_nonneg (by exact_mod_cast hpp)
    exact ⟨(mul_le_mul_of_nonneg_right (by exact_mod_cast hw.1) hp0).trans (log_budget hN hpp),
      fun h => mul_le_mul_of_nonneg_right (by exact_mod_cast hw.2 h) hp0⟩
  let A := R.filter (fun p => M < (p ^ M.factorization p)^2)
  let B := R.filter (fun p => ¬ M < (p ^ M.factorization p)^2)
  have ha : A.card ≤ 1 := by
    have h := card_large_prime_pow_divisors_lt (S_p := A)
      hMp (Nat.succ_pos _) (Nat.lt_succ_sqrt' M)
      (fun p hp => (hpr p (mem_filter.mp hp).1).1) (by
        intro p hp
        exact Nat.sqrt_lt.mpr (by rw [← pow_two]; exact (mem_filter.mp hp).2))
    omega
  have hA : ∑ p ∈ A, F p ≤ log N := by
    calc
      _ ≤ A.card • log (N : ℝ) :=
        sum_le_card_nsmul _ _ _ fun p hp => (hfp p (mem_filter.mp hp).1).1
      _ ≤ log N := by
        rw [nsmul_eq_mul]
        exact mul_le_of_le_one_left hZ (by exact_mod_cast ha)
  have hlogB : ∑ p ∈ B, log (p : ℝ) ≤ log M := by
    exact sum_distinct B id (fun _ => 1) hMp
      (fun p hp => (hpr p (mem_filter.mp hp).1).1) (fun _ _ => Nat.zero_lt_one)
      (fun p hp => by simpa using (hpr p (mem_filter.mp hp).1).2)
      (fun _ _ _ _ he _ => he)
  have hB : ∑ p ∈ B, F p ≤ 4 * log N := by
    calc
      _ ≤ ∑ p ∈ B, 2 * ((Nat.log M N : ℝ) + 1) * log p :=
        sum_le_sum fun p hp =>
          (hfp p (mem_filter.mp hp).1).2 (le_of_not_gt (mem_filter.mp hp).2)
      _ = 2 * ((Nat.log M N : ℝ) + 1) * ∑ p ∈ B, log p := (mul_sum _ _ _).symm
      _ ≤ 2 * ((Nat.log M N : ℝ) + 1) * log M :=
        mul_le_mul_of_nonneg_left hlogB (by positivity)
      _ ≤ 4 * log N := by
        have hMN' : log (M : ℝ) ≤ log N := log_le_log (by positivity) (by exact_mod_cast hMN)
        linarith [log_budget hN hMp]
  calc
    _ = ∑ p ∈ R, F p := (sum_fiberwise_of_maps_to
      (g := P) (t := R) (fun i hi => mem_image_of_mem P hi)
      (fun i => log (P i : ℝ))).symm
    _ = ∑ p ∈ A, F p + ∑ p ∈ B, F p := (sum_filter_add_sum_filter_not _ _ _).symm
    _ ≤ 5 * log N := by linarith

/-- At one fixed signed coefficient M and one sender sign, the total charge
before division by log N is at most 11 log N. -/
lemma sum_at (s : Finset ι) (Y P J : ι → ℕ) (hM : 2 ≤ M) (hMN : M ≤ N)
    (hu : E1Unique s Y P J (fun _ => σ))
    (hc : ∀ i ∈ s, E1Step N (Y i) (P i) (J i) ∧ E1At M (Y i) (P i) (J i) σ) :
    ∑ i ∈ s, log (P i : ℝ) ≤ 11 * log N := by
  let F := fun i => log (P i : ℝ)
  let L := fun i => M.factorization (P i)
  let A := s.filter (fun i => J i < L i)
  let B := s.filter (fun i => ¬ J i < L i)
  let C := B.filter (fun i => J i = L i)
  let D := B.filter (fun i => ¬ J i = L i)
  have has : A ⊆ s := filter_subset _ _
  have hbs : B ⊆ s := filter_subset _ _
  have hcs : C ⊆ s := (filter_subset _ _).trans hbs
  have hds : D ⊆ s := (filter_subset _ _).trans hbs
  have ha : ∑ i ∈ A, F i ≤ log N := by
    have hM0 : 0 < M := by omega
    refine le_trans (sum_distinct A P J hM0
      (fun i hi => (hc i (has hi)).1.hp) (fun i hi => (hc i (has hi)).1.hj) ?_ ?_)
      (log_le_log (by positivity) (by exact_mod_cast hMN))
    · intro i hi
      exact (pow_dvd_pow _ (show J i ≤ L i from (mem_filter.mp hi).2.le)).trans
        (Nat.ordProj_dvd _ _)
    · intro i hi k hk hp hj
      obtain ⟨hx, hxm⟩ := hc i (has hi)
      obtain ⟨hz, hzm⟩ := hc k (has hk)
      apply hu i (has hi) k (has hk) _ hp hj rfl
      have hh := low_level_last hz hzm (mem_filter.mp hk).2
      have hd := step_dvd hz
      rw [← hp, ← hj] at hh hd
      exact eq_of_dvd_and_near_top hx.hyN.le hz.hyN.le
        (low_level_last hx hxm (mem_filter.mp hi).2) hh (step_dvd hx) hd
  have hc' : ∑ i ∈ C, F i ≤ 5 * log N :=
    one_level C Y P J (fun p => M.factorization p) hM hMN (unique_sub hu hcs)
      (fun i hi => hc i (hcs hi)) (fun _ hi => (mem_filter.mp hi).2)
  have hd : ∑ i ∈ D, F i ≤ 5 * log N := by
    apply one_level D Y P J (fun p => M.factorization p + 1) hM hMN (unique_sub hu hds)
      (fun i hi => hc i (hds hi))
    intro i hi
    have hl := (mem_filter.mp (mem_filter.mp hi).1).2
    have hn := (mem_filter.mp hi).2
    have hle : J i ≤ L i + 1 := (hc i (hds hi)).2.2.1
    change J i = L i + 1
    omega
  have hs : ∑ i ∈ s, F i = ∑ i ∈ A, F i + ∑ i ∈ B, F i :=
    (sum_filter_add_sum_filter_not _ _ _).symm
  have hb : ∑ i ∈ B, F i = ∑ i ∈ C, F i + ∑ i ∈ D, F i :=
    (sum_filter_add_sum_filter_not _ _ _).symm
  change ∑ i ∈ s, F i ≤ _
  linarith

#print axioms sum_at

end Erdos635.E1
