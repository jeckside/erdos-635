import Codex635Maximum
import Erdos635

/- Statement audit, separate from the 54 proof modules.
The last two estimates reuse Erdos635's proved assignment and lower construction.
We expose both constants in the final statement, and test the extremum against
an independently phrased graph on consecutive multiples without divisibility. -/

namespace Audit635

open Erdos635 Finset

def Free (t : ℝ) (N : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ Icc 1 N ∧
  ∀ d k : ℕ, t ≤ (d : ℝ) → 1 ≤ k → k*d ∈ A → (k+1)*d ∉ A

theorem free_iff (t : ℝ) (ht : 1 ≤ t) (N : ℕ) (A : Finset ℕ) :
    Free t N A ↔ IsValidSet ⌈t⌉₊ N A := by
  constructor
  · rintro ⟨sub, h⟩
    refine ⟨sub, ?_⟩
    intro a ha b hb hab hdiff hd
    have ha1 := (mem_Icc.mp (sub ha)).1
    have da : b-a ∣ a := by
      have hh := Nat.dvd_sub hd (dvd_refl (b-a))
      rwa [show b-(b-a) = a by omega] at hh
    obtain ⟨k, hk⟩ := da
    have ha' : k*(b-a) = a := by rw [Nat.mul_comm, ← hk]
    have hb' : (k+1)*(b-a) = b := by rw [Nat.succ_mul, ha']; omega
    have hk1 : 1 ≤ k := by
      by_contra! hzero
      rw [show k = 0 by omega, zero_mul] at ha'
      omega
    exact h (b-a) k (Nat.ceil_le.mp hdiff) hk1 (ha'.symm ▸ ha) (hb'.symm ▸ hb)
  · rintro ⟨sub, h⟩
    refine ⟨sub, ?_⟩
    intro d k hd _ ha hb
    have hpos : 1 ≤ d := by exact_mod_cast ht.trans hd
    have step : (k+1)*d - k*d = d := by rw [Nat.succ_mul]; omega
    have lt : k*d < (k+1)*d := by rw [Nat.succ_mul]; omega
    apply h _ ha _ hb lt
    · rw [step]; exact Nat.ceil_le.mpr hd
    · rw [step]; exact dvd_mul_left d (k+1)

theorem true_maximum (t : ℝ) (ht : 1 ≤ t) (N : ℕ) :
    (∃ A, Free t N A ∧ A.card = Codex635.M t N) ∧
    ∀ B, Free t N B → B.card ≤ Codex635.M t N := by
  have equ (B : Finset ℕ) := (free_iff t ht N B).trans (Codex635.admissible_iff ht N B).symm
  obtain ⟨A,hA,hcard⟩ := Codex635.attained t N
  exact ⟨⟨A,(equ A).mpr hA,hcard⟩, fun B hB => Codex635.card_le ((equ B).mp hB)⟩

theorem explicit_upper {t N : ℕ} (ht : 2 ≤ t) (hN : 2 ≤ N)
    (A : Finset ℕ) (hA : IsValidSet t N A) :
    (A.card : ℝ) ≤ (((N+1)/2 : ℕ) : ℝ) + C_main t * Real.log (N : ℝ) := by
  have logpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
  by_cases hn : N₀_val t ≤ N
  · let S := A.filter Even
    have hs : IsEvenIndep t N S :=
      ⟨isValidSet_subset (filter_subset _ _) hA, fun x hx => (mem_filter.mp hx).2⟩
    apply le_trans (card_le_of_weight_assignment hA (totalWeight t N S) _
      (fun x hx z hz hne => totalWeight_supp ht hn hs hx hz hne)
      (fun z hz => totalWeight_cap ht hn hs hz)
      (totalWeight_shortfall_le ht hn hs))
    exact add_le_add_right (mul_le_mul_of_nonneg_right (le_max_left _ _) logpos.le) _
  · have size : (A.card : ℝ) ≤ (N₀_val t : ℝ) := by
      have h := card_le_card hA.1
      simp at h
      exact_mod_cast (show A.card ≤ N₀_val t by omega)
    have hc : (N₀_val t : ℝ) / Real.log 2 ≤ C_main t :=
      (le_max_right _ _).trans (le_max_right _ _)
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hh := (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mp hc
    have hmul := mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) h2) (C_main_pos t).le
    linarith [Nat.cast_nonneg (α := ℝ) ((N+1)/2)]

theorem explicit_bounds (t : ℝ) (ht : 1 < t) :
    0 < C_main ⌈t⌉₊ ∧ ∀ N : ℕ, 2 ≤ N →
      (1 / (4 * Real.log 2)) * Real.log N ≤
        (Codex635.M t N : ℝ) - (((N+1)/2 : ℕ) : ℝ) ∧
      (Codex635.M t N : ℝ) - (((N+1)/2 : ℕ) : ℝ) ≤ C_main ⌈t⌉₊ * Real.log N := by
  have ht2 : 2 ≤ ⌈t⌉₊ := by
    by_contra! h
    have hl := Nat.ceil_le.mp (show ⌈t⌉₊ ≤ 1 by omega)
    norm_num at hl
    exact ht.not_ge hl
  refine ⟨C_main_pos _, fun N hN => ?_⟩
  obtain ⟨⟨A,hA,card⟩,bound⟩ := true_maximum t ht.le N
  constructor
  · have h := bound (erdosLowerSet N) ((free_iff t ht.le N _).mpr
      (isValidSet_erdosLowerSet ht2 (by omega)))
    rw [card_erdosLowerSet] at h
    have hcast : ((((N+1)/2 + (Nat.log 2 N + 1)/2 : ℕ)) : ℝ) ≤ Codex635.M t N := by exact_mod_cast h
    rw [Nat.cast_add] at hcast
    have hn' : 1 ≤ Nat.log 2 N := by
      have hh := Nat.log_mono_right (b := 2) hN
      rw [show Nat.log 2 2 = 1 by decide] at hh
      exact hh
    have hn'' : (Nat.log 2 N + 1 : ℕ) ≤ 4*((Nat.log 2 N + 1)/2) := by omega
    have hlog : Real.log N < ((Nat.log 2 N + 1 : ℕ) : ℝ) * Real.log 2 := by
      have hh : (N : ℝ) < (2:ℝ) ^ (Nat.log 2 N + 1) := by
        exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
      have hh' := Real.log_lt_log (by positivity) hh
      rwa [Real.log_pow] at hh'
    have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
    have hs : ((Nat.log 2 N + 1 : ℕ) : ℝ) ≤ 4 * (((Nat.log 2 N + 1)/2 : ℕ) : ℝ) := by
      exact_mod_cast hn''
    apply le_trans (b := (((Nat.log 2 N + 1)/2 : ℕ) : ℝ))
    · rw [one_div, inv_mul_eq_div, div_le_iff₀ (by positivity)]
      linarith [mul_le_mul_of_nonneg_right hs h2.le]
    · linarith
  · rw [← card]
    linarith [explicit_upper ht2 hN A ((free_iff t ht.le N A).mp hA)]

#print axioms free_iff
#print axioms true_maximum
#print axioms explicit_bounds

end Audit635
