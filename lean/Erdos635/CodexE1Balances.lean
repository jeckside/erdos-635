import Erdos635.SlotCapacity

/-! Numerical balances for E1 senders after the exceptional sign credits. -/

namespace Erdos635.E1

open Real

variable {N y A w b h p l t : ℕ}

private lemma f_lower {n : ℕ} (ht : 2 ≤ t) (hn : 0 < n) :
    log (n : ℝ) - log (T_val t : ℝ) ≤ fVal t n := by
  have hg := Nat.gcd_pos_of_pos_left (lcmBelow t) hn
  have hd : Nat.gcd n (lcmBelow t) ≤ T_val t :=
    Nat.le_of_dvd (T_val_pos ht) (Nat.gcd_dvd_right _ _)
  exact sub_le_sub_left (log_le_log (by positivity) (by exact_mod_cast hd)) _

/-- The factor T exp(a + b₀ + 20) in the definition of H absorbs the
losses in fVal and the full reservation correction simultaneously. -/
private lemma log_H_lower (ht : 2 ≤ t) :
    3 * log (T_val t : ℝ) + a_val t / 2 + b₀_val t + 11 ≤ log (H_val t : ℝ) := by
  have ht0 := T_val_pos ht
  have ht' : 0 ≤ log (T_val t : ℝ) := log_nonneg (by exact_mod_cast ht0)
  have hb : 3 * log (T_val t : ℝ) ≤ b₀_val t := by
    unfold b₀_val
    rw [log_mul (by norm_num) (by positivity)]
    linarith [log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  have ha : 80 * b₀_val t ≤ a_val t := by
    have hk : 0 ≤ log (K_val t : ℝ) := log_nonneg (by exact_mod_cast K_val_ge_seven t)
    unfold a_val
    linarith [b_val_nonneg ht, log_nonneg (by norm_num : (1 : ℝ) ≤ 12)]
  have hH : (T_val t : ℝ) * exp (a_val t + b₀_val t + 20) ≤ H_val t := by
    unfold H_val
    rw [Nat.cast_add]
    refine le_trans ?_ (le_add_of_nonneg_right (Nat.cast_nonneg _))
    exact ((le_max_left _ _).trans (le_max_right _ _)).trans (Nat.le_ceil _)
  have hlog := log_le_log (by positivity) hH
  rw [log_mul (by positivity) (by positivity), log_exp] at hlog
  linarith

private lemma log_P_eq (hN : N₀_val t ≤ N) :
    log (P_val t N) = log (N : ℝ) / 2 + log (H_val t : ℝ) := by
  have hh := H_val_ge_ten t
  have hn := (N₀_ge_million t).trans hN
  unfold P_val
  rw [log_mul (by positivity) (by positivity), log_sqrt (Nat.cast_nonneg _), add_comm]

/-- With the reservation omitted both directions are used except for a
possible final power of three. -/
theorem omit_balance (ht : 2 ≤ t) (hN : N₀_val t ≤ N) (hb : P_val t N < (b : ℝ)) :
    log (N : ℝ) ≤ 2 * fVal t b - log 3 := by
  have hP := P_val_pos hN
  have hb0 := Nat.cast_pos.mp (hP.trans hb)
  have hT : 0 ≤ log (T_val t : ℝ) := log_nonneg (by exact_mod_cast T_val_pos ht)
  linarith [log_le_log hP hb.le, log_P_eq hN, f_lower ht hb0, log_H_lower ht,
    a_val_pos ht, b₀_val_nonneg ht, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]

private lemma factor_logs (hN : N₀_val t ≤ N) (hy0 : 0 < y) (hyN : y ≤ N) (hA : 2 ≤ A)
    (hy : y = A*w) (hw : w = b*h) (hb : P_val t N < (b : ℝ)) :
    0 < b ∧ 0 < h ∧ 0 < w ∧
    log (w : ℝ) = log b + log h ∧
    log (y : ℝ) = log A + log w ∧
    log (h : ℝ) ≤ log N - log A - log (P_val t N) := by
  have hw0 : 0 < w := by by_contra! h; rw [show w = 0 by omega, mul_zero] at hy; omega
  have hh0 : 0 < h := by by_contra! he; rw [show h = 0 by omega, mul_zero] at hw; omega
  have hP := P_val_pos hN
  have hb0 := Nat.cast_pos.mp (hP.trans hb)
  have hW : log (w : ℝ) = log b + log h := by
    rw [hw, Nat.cast_mul, log_mul (by positivity) (by positivity)]
  have hY : log (y : ℝ) = log A + log w := by
    rw [hy, Nat.cast_mul, log_mul (by positivity) (by positivity)]
  have hyn : log (y : ℝ) ≤ log N := log_le_log (by positivity) (by exact_mod_cast hyN)
  exact ⟨hb0, hh0, hw0, hW, hY, by linarith [log_le_log hP hb.le]⟩

/-- A retained reservation without a positive-loss marker. -/
theorem reserve_balance (ht : 2 ≤ t) (hN : N₀_val t ≤ N)
    (hy0 : 0 < y) (hyN : y ≤ N) (hA : 2 ≤ A) (hy : y = A*w) (hw : w = b*h)
    (hb : P_val t N < (b : ℝ)) (hl : 1 ≤ l) (hl2 : P_val t N ≤ (l : ℝ)^2) :
    log (N : ℝ) ≤ (fVal t b + fVal t l + (fVal t h)/2) +
      (log N - log w - log A/2 - (a_val t/2 + b₀_val t + 10)) := by
  obtain ⟨hb0, hh0, _, hW, _, hh⟩ := factor_logs hN hy0 hyN hA hy hw hb
  have hL := log_le_log (P_val_pos hN) hl2
  rw [log_pow, Nat.cast_ofNat] at hL
  have hT : 0 ≤ log (T_val t : ℝ) := log_nonneg (by exact_mod_cast T_val_pos ht)
  linarith [log_P_eq hN, log_H_lower ht, f_lower ht hb0, f_lower ht hl, f_lower ht hh0]

/-- For a shifted reservation and p^14 ≤ N the usual signs suffice
even when the entire special reservation payment is discarded. -/
theorem shift_balance (ht : 2 ≤ t) (hN : N₀_val t ≤ N)
    (hy0 : 0 < y) (hyN : y ≤ N) (hA : 2 ≤ A) (hy : y = A*w) (hw : w = b*h)
    (hb : P_val t N < (b : ℝ)) (hby : N-y < b) (hl : 1 ≤ l)
    (hlp : P_val t N ≤ (l : ℝ)*p) (hp : 2 ≤ p) (ha : A^3 < N) (hsmall : p^14 ≤ N) :
    log (N : ℝ) ≤ fVal t b + fVal t l + (fVal t h)/2 := by
  obtain ⟨hb0, hh0, hw0, hW, hY, hh⟩ := factor_logs hN hy0 hyN hA hy hw hb
  have hL := log_le_log (P_val_pos hN) hlp
  rw [log_mul (by positivity) (by positivity)] at hL
  have hn : N ≤ 2*y := by
    have hbw : b ≤ w := Nat.le_of_dvd hw0 ⟨h, hw⟩
    have hwy : w ≤ y := Nat.le_of_dvd hy0 ⟨A, by rw [hy, mul_comm]⟩
    omega
  have hN0 : 0 < N := by omega
  have hln := log_le_log (by positivity : 0 < (N : ℝ))
    (show (N : ℝ) ≤ 2 * y by exact_mod_cast hn)
  rw [log_mul (by norm_num) (by positivity)] at hln
  have hla : log (A : ℝ) ≤ log N / 3 := by
    have ha' : (A : ℝ)^3 ≤ N := by exact_mod_cast ha.le
    have h := log_le_log (by positivity) ha'
    rw [log_pow, Nat.cast_ofNat] at h
    linarith
  have hlp' : log (p : ℝ) ≤ log N / 14 := by
    have hp' : (p : ℝ)^14 ≤ N := by exact_mod_cast hsmall
    have h := log_le_log (by positivity) hp'
    rw [log_pow, Nat.cast_ofNat] at h
    linarith
  have hmargin := e1_q_gt1_release_margin (logw := log w) hla hlp'
    (log_P_eq hN) hh (by linarith)
  have hZ : 0 ≤ log (N : ℝ) := log_nonneg (by exact_mod_cast hN0)
  have hT : 0 ≤ log (T_val t : ℝ) := log_nonneg (by exact_mod_cast T_val_pos ht)
  linarith [log_H_lower ht, a_val_pos ht, b₀_val_nonneg ht, f_lower ht hb0,
    f_lower ht hl, f_lower ht hh0, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

#print axioms omit_balance
#print axioms reserve_balance
#print axioms shift_balance

end Erdos635.E1
