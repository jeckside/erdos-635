import Erdos635.SlotCapacity

/-! Assemble the lower bounds for the exceptional prime, its two-sided
levels and the coprime cofactor over a common interval of steps. -/

namespace Erdos635.E1

open Finset Real
open scoped ArithmeticFunction

private lemma fVal_on_Icc {t N u : ℕ} (hu : 0 < u) (hn : u ≤ N) :
    fVal t u = ∑ d ∈ Icc 1 N, if d ∣ u ∧ t ≤ d then Λ d else 0 := by
  have he : (Icc 1 N).filter (fun d => d ∣ u ∧ t ≤ d) =
      u.divisors.filter (fun d => t ≤ d) := by
    ext d
    simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    exact ⟨fun h => ⟨⟨h.2.1, hu.ne'⟩, h.2.2⟩, fun h =>
      ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hu, (Nat.le_of_dvd hu h.1.1).trans hn⟩, h.1.1, h.2⟩⟩
  rw [← sum_filter, he, sum_vonMangoldt_ge_eq_fVal hu]

/-- The levels dividing l are paid twice. A prime power dividing b
cannot also divide h, by coprimality. -/
theorem combine {t N b h l : ℕ} (f : ℕ → ℝ) (hf : ∀ d, 0 ≤ f d)
    (hb : 0 < b) (hh : 0 < h) (hl : l ∣ b) (hl0 : 0 < l)
    (hn : b*h ≤ N) (hc : Nat.Coprime b h)
    (fb : ∀ d, d ∣ b → t ≤ d → IsPrimePow d → Λ d ≤ f d)
    (fl : ∀ d, d ∣ l → t ≤ d → IsPrimePow d → 2 * Λ d ≤ f d)
    (fh : ∀ d, d ∣ h → t ≤ d → IsPrimePow d → Λ d / 2 ≤ f d) :
    fVal t b + fVal t l + (fVal t h)/2 ≤ ∑ d ∈ Icc 1 N, f d := by
  have hbn := (Nat.le_of_dvd (Nat.mul_pos hb hh) (dvd_mul_right b h)).trans hn
  have hhn := (Nat.le_of_dvd (Nat.mul_pos hb hh) (dvd_mul_left h b)).trans hn
  have hln := (Nat.le_of_dvd hb hl).trans hbn
  rw [fVal_on_Icc hb hbn, fVal_on_Icc hl0 hln, fVal_on_Icc hh hhn,
    div_eq_mul_inv, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun d _ => ?_
  by_cases hp : IsPrimePow d
  · by_cases ht : t ≤ d
    · by_cases hd : d ∣ b
      · have hnot : ¬ d ∣ h := fun hdh =>
          hp.ne_one (Nat.eq_one_of_dvd_one ((show Nat.gcd b h = 1 from hc) ▸ Nat.dvd_gcd hd hdh))
        by_cases hdl : d ∣ l
        · simpa [ht, hd, hdl, hnot, two_mul] using fl d hdl ht hp
        · simpa [ht, hd, hdl, hnot] using fb d hd ht hp
      · have hnl : ¬ d ∣ l := fun h => hd (h.trans hl)
        by_cases hdh : d ∣ h
        · simpa [ht, hd, hnl, hdh, div_eq_mul_inv] using fh d hdh ht hp
        · simpa [ht, hd, hnl, hdh] using hf d
    · simpa [ht] using hf d
  · simpa [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hp] using hf d

/-- When the reservation is omitted, the only possible correction to the
two-sided payment is the last level at base 3. -/
theorem combine_omit {t N b : ℕ} (f : ℕ → ℝ) (hf : ∀ d, 0 ≤ f d)
    (hb : 0 < b) (hn : b ≤ N)
    (fb : ∀ d, d ∣ b → t ≤ d → IsPrimePow d → 2 * Λ d ≤ f d + (if d = b then Real.log 3 else 0)) :
    2 * fVal t b - Real.log 3 ≤ ∑ d ∈ Icc 1 N, f d := by
  have he : (∑ d ∈ Icc 1 N, if d = b then log 3 else 0) = log 3 := by
    simp [show b ∈ Icc 1 N from mem_Icc.mpr ⟨hb, hn⟩]
  rw [sub_le_iff_le_add, ← he, ← sum_add_distrib, fVal_on_Icc hb hn, mul_sum]
  refine sum_le_sum fun d _ => ?_
  have hnn : 0 ≤ f d + (if d = b then log 3 else 0) :=
    add_nonneg (hf d) (ite_nonneg (log_nonneg (by norm_num)) le_rfl)
  by_cases hd : d ∣ b ∧ t ≤ d
  · rw [if_pos hd]
    by_cases hp : IsPrimePow d
    · exact fb d hd.1 hd.2 hp
    · simpa only [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hp, mul_zero] using hnn
  · rw [if_neg hd, mul_zero]
    exact hnn

#print axioms combine
#print axioms combine_omit

end Erdos635.E1
