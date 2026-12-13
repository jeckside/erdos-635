import Erdos635.CodexCollision
import Erdos635.CodexCollisionSum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.NormNum

/-! Logarithmic inequalities for a single collision and its prime label. -/

namespace Erdos635.Collision
open Real Finset

variable {N V : ℕ}

noncomputable def Hit.gamma (x : Hit N V) : ℝ :=
  (x.b : ℝ) * log 2 + log (x.q : ℝ) - log (x.v : ℝ)

def Hit.Pays (x : Hit N V) (c w : ℝ) : Prop :=
  0 ≤ w ∧ w * log (2 * (2 : ℝ)^x.b * x.v) ≤ c + x.gamma

theorem log2_half : (1 : ℝ)/2 ≤ log 2 := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2⁻¹ by norm_num)
  rw [Real.log_inv] at h
  linarith

theorem log2_one : log (2 : ℝ) ≤ 1 := by
  linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]

theorem Hit.hb_le (x : Hit N V) : x.b ≤ Nat.log 2 N :=
  x.hab.trans (Nat.le_log_of_pow_le (by decide) x.haN)

theorem Hit.gamma_upper (x : Hit N V) :
    x.gamma + log (x.m : ℝ) ≤ 2 + log (x.q : ℝ) := by
  have hm : 0 < (x.m : ℝ) := by exact_mod_cast x.hmpos
  have hv : 0 < (x.v : ℝ) := by exact_mod_cast x.hvpos
  have he : (2 : ℝ) ^ x.b * x.m ≤ 4 * x.v := by
    exact_mod_cast marker_size x.hb x.hab x.hK x.hL x.hne x.heq
  have ht := log_le_log (by positivity) he
  rw [log_mul (by positivity) hm.ne', log_pow, log_mul (by norm_num) hv.ne',
      show (4 : ℝ) = 2^2 by norm_num, log_pow] at ht
  norm_num at ht
  unfold Hit.gamma
  linarith [log2_one]

theorem Hit.hlogpos (x : Hit N V) :
    (x.b : ℝ)/2 ≤ log (2 * (2 : ℝ)^x.b * x.v) := by
  have hv : (1 : ℝ) ≤ x.v := by exact_mod_cast x.hvpos
  rw [log_mul (by positivity) (by linarith : (x.v : ℝ) ≠ 0),
      log_mul (by norm_num) (by positivity), log_pow]
  linarith [log_nonneg hv, log2_half, mul_le_mul_of_nonneg_left log2_half
    (Nat.cast_nonneg (α := ℝ) x.b)]


theorem n_log_le (hN : 0 < N) : (Nat.log 2 N : ℝ) ≤ 2 * log (N : ℝ) := by
  have he : (2 : ℝ) ^ Nat.log 2 N ≤ N := by exact_mod_cast Nat.pow_log_le_self 2 hN.ne'
  have ht := log_le_log (by positivity) he
  rw [log_pow] at ht
  linarith [mul_le_mul_of_nonneg_left log2_half (Nat.cast_nonneg (α := ℝ) (Nat.log 2 N))]

theorem Hit.large_q_log (x : Hit N V) (hp : x.q ≠ 1) :
    (Nat.log 2 N : ℝ) ≤ 4 * log (2 * (2 : ℝ)^x.b * x.v) := by
  have he := (x.hq.resolve_left hp).2.2.1
  have hv := x.hvpos
  have hn : 0 < N := lt_of_lt_of_le (by positivity) x.haN
  have hw : (N : ℝ) ≤ 3 * ((2 : ℝ)^x.b * x.v) := by exact_mod_cast he
  have hv' : (1 : ℝ) ≤ (2 : ℝ)^x.b * x.v := by
    exact_mod_cast (show 1 ≤ 2^x.b * x.v by exact Nat.succ_le_of_lt (by positivity))
  have hs : (N : ℝ) ≤ (2 * (2 : ℝ)^x.b * x.v)^2 := by
    rw [mul_assoc]
    nlinarith
  have ht := log_le_log (by positivity) hs
  rw [log_pow] at ht
  norm_num at ht
  linarith [n_log_le hn]

theorem Hit.large_q_cost (x : Hit N V) {c w : ℝ} (hw : x.Pays c w) (hp : x.q ≠ 1) :
    w * (Nat.log 2 N : ℝ) ≤ 4 * (c + x.gamma) := by
  linarith [hw.2, mul_le_mul_of_nonneg_left (x.large_q_log hp) hw.1]

theorem Hit.small_q_cost (x : Hit N V) {c w : ℝ} (hw : x.Pays c w) (hp : x.q = 1) :
    w * x.b ≤ 2 * (c + 2) := by
  have h := x.gamma_upper
  rw [hp, Nat.cast_one, log_one] at h
  have hm := log_nonneg (show (1 : ℝ) ≤ x.m by exact_mod_cast x.hmpos)
  linarith [hw.2, mul_le_mul_of_nonneg_left x.hlogpos hw.1]

theorem Hit.small_q_exponents (x : Hit N V) (hp : x.q = 1) :
    x.a ≤ (V + 4) * x.b := by
  have hK := marker_pos (x.hb.trans_le x.hab) x.hK
  have hL := marker_pos x.hb x.hL
  have hK2 : 2^x.a ≤ 2 * x.K := by
    have := x.hK
    unfold MarkerCoeff at this
    omega
  have hL2 : x.L ≤ 2 * 2^x.b := by
    have := x.hL
    have hpw : 0 < (2 : ℕ)^x.b := by positivity
    unfold MarkerCoeff at this
    omega
  have hv := x.hactive
  rw [hp, mul_one] at hv
  have hg := Nat.le_of_dvd hL (Nat.gcd_dvd_right x.K x.L)
  have he : 2^x.a ≤ 2^(2 + V + x.b + x.b) := by
    calc
      _ ≤ 2 * x.K := hK2
      _ ≤ 2 * (x.K * x.m) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ x.hmpos)
      _ = 2 * (Nat.gcd x.K x.L * x.v) := by rw [x.heq]
      _ ≤ 2 * ((2 * 2^x.b) * (V * 2^x.b)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (hg.trans hL2) hv)
      _ ≤ 2 * ((2 * 2^x.b) * (2^V * 2^x.b)) := by
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
          (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := V)).le))
      _ = _ := by simp only [pow_add]; ring
  have hx := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp he
  have h1 := Nat.le_mul_of_pos_right V x.hb
  have h2 := x.hb
  rw [Nat.add_mul]
  omega

theorem Hit.pay_bounded (x : Hit N V) {c w : ℝ} (hw : x.Pays c w)
    (hp : x.q ≠ 1) (hm : x.q ≤ x.m) : w * (Nat.log 2 N : ℝ) ≤ 4 * (c + 2) := by
  have hm' : (x.q : ℝ) ≤ x.m := by exact_mod_cast hm
  have hqp : (0 : ℝ) < x.q := by exact_mod_cast x.hqpos
  linarith [x.large_q_cost hw hp, x.gamma_upper, log_le_log hqp hm']

theorem Hit.pay_prime (x : Hit N V) {c w : ℝ} (hc : 0 ≤ c) (hw : x.Pays c w)
    (hp : x.q ≠ 1) : w * (Nat.log 2 N : ℝ) ≤ (8*c+20) * log (x.q : ℝ) := by
  have h2 : (2 : ℝ) ≤ x.q := by exact_mod_cast (x.hq.resolve_left hp).1.two_le
  have hlog := log2_half.trans (log_le_log (by norm_num) h2)
  have hm := log_nonneg (show (1 : ℝ) ≤ x.m by exact_mod_cast x.hmpos)
  nlinarith [x.large_q_cost hw hp, x.gamma_upper]

theorem Hit.pay_smaller (x : Hit N V) {c w : ℝ} (hc : 0 ≤ c) (hw : x.Pays c w)
    (hp : x.q ≠ 1) {b' : ℕ} (hb : x.b ≤ b')
    (hs : x.q * 2^b' ≤ 48 * 2^(Nat.gcd x.a x.b) * x.v) :
    w * (Nat.log 2 N : ℝ) ≤ (4*c+196) * (Nat.gcd x.a x.b : ℝ) := by
  have hq : (0 : ℝ) < x.q := by exact_mod_cast x.hqpos
  have hv : (0 : ℝ) < x.v := by exact_mod_cast x.hvpos
  have hg : (1 : ℝ) ≤ Nat.gcd x.a x.b := by exact_mod_cast Nat.gcd_pos_of_pos_right x.a x.hb
  have hh : (x.q : ℝ) * 2^x.b ≤ 48 * (2 : ℝ)^Nat.gcd x.a x.b * x.v := by
    exact_mod_cast (Nat.mul_le_mul_left x.q (Nat.pow_le_pow_right (by decide : 0 < 2) hb)).trans hs
  have hl := log_le_log (by positivity) hh
  rw [log_mul hq.ne' (by positivity), log_pow, log_mul (by positivity) hv.ne',
      log_mul (by norm_num) (by positivity), log_pow] at hl
  have hu := x.large_q_cost hw hp
  unfold Hit.gamma at hu
  nlinarith [log_le_sub_one_of_pos (show (0 : ℝ) < 48 by norm_num), log2_one]


/-- The smaller exponent lies within a constant times log q of the midpoint. -/
theorem Hit.place (x : Hit N V) (hp : x.q ≠ 1) :
    |(x.b : ℝ) - log (N : ℝ) / (2 * log 2)| ≤
      (2 * (V : ℝ) + 10) * log (x.q : ℝ) := by
  have hn : 0 < N := lt_of_lt_of_le (by positivity) x.haN
  have h2 : (2 : ℝ) ≤ x.q := by exact_mod_cast (x.hq.resolve_left hp).1.two_le
  have hq : 0 < (x.q : ℝ) := by linarith
  have hlog := log2_half.trans (log_le_log (by norm_num) h2)
  have hc : 0 < 2 * log 2 := by linarith [log2_half]
  have hv : 0 < (x.v : ℝ) := by exact_mod_cast x.hvpos
  have hY : (N : ℝ) ≤ 3 * ((2 : ℝ)^x.b * x.v) := by
    exact_mod_cast (x.hq.resolve_left hp).2.2.1
  have hY' : (2 : ℝ)^x.b * x.v ≤ N := by exact_mod_cast x.hvN
  have hv' : (x.v : ℝ) ≤ V * (2 : ℝ)^x.b * x.q := by exact_mod_cast x.hactive
  have hV : 0 < (V : ℝ) := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg h (show 0 ≤ (2 : ℝ)^x.b by positivity)) hq.le
    linarith
  have h1 := log_le_log (by positivity) hY
  have h3 := log_le_log (by positivity) hY'
  have h4 := log_le_log hv hv'
  rw [log_mul (by norm_num) (by positivity), log_mul (by positivity) hv.ne', log_pow] at h1
  rw [log_mul (by positivity) hv.ne', log_pow] at h3
  rw [log_mul (by positivity) hq.ne', log_mul hV.ne' (by positivity), log_pow] at h4
  have he := x.gamma_upper
  unfold Hit.gamma at he
  have hm := log_nonneg (show (1 : ℝ) ≤ x.m by exact_mod_cast x.hmpos)
  have h5 : 2 + V + log (x.q : ℝ) ≤
      (2 * (V : ℝ) + 10) * log (x.q : ℝ) := by nlinarith
  have h6 : (2 * (V : ℝ) + 10) * log (x.q : ℝ) ≤
      (2 * (V : ℝ) + 10) * log (x.q : ℝ) * (2 * log 2) :=
    le_mul_of_one_le_right (by have := hq; have hq0 : 0 ≤ log (x.q : ℝ) := by linarith
                               positivity) (by linarith [log2_half])
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le] -- isolate the quotient
    rw [div_le_iff₀ hc]
    linarith [log_le_sub_one_of_pos hV, log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)]
  · rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hc]
    linarith

theorem Hit.prime_budget {ι : Type*} (s : Finset ι) (f : ι → Hit N V)
    (hp : ∀ i ∈ s, (f i).q ≠ 1) (hm : ∀ i ∈ s, (f i).m < (f i).q) (a : ℕ) :
    (∑ p ∈ (s.filter (fun i => (f i).a = a)).image (fun i => (f i).q), log (p : ℝ))
      ≤ 2 * (Nat.log 2 N : ℝ) := by
  let t := (s.filter (fun i => (f i).a = a)).image (fun i => (f i).q)
  change (∑ p ∈ t, log (p : ℝ)) ≤ _
  rcases t.eq_empty_or_nonempty with ht | ht
  · rw [ht, sum_empty]; positivity
  obtain ⟨p, hp'⟩ := ht
  obtain ⟨i, hi, _⟩ := mem_image.mp hp'
  obtain ⟨_, hai⟩ := mem_filter.mp hi
  have hapos : 0 < a := hai ▸ (f i).hb.trans_le (f i).hab
  have haN : a ≤ Nat.log 2 N := hai ▸ Nat.le_log_of_pow_le (by decide : 1 < 2) (f i).haN
  let K := ((2 : ℕ)^a - 1) * (2^a + 1)
  have hK : 0 < K := by
    have : 1 < (2 : ℕ)^a := Nat.one_lt_pow hapos.ne' (by decide)
    exact Nat.mul_pos (Nat.sub_pos_of_lt this) (by positivity)
  have htK : t ⊆ K.primeFactors := by
    intro r hr
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hr
    obtain ⟨hj', he⟩ := mem_filter.mp hj
    have h := (f j).hq.resolve_left (hp j hj')
    have hd := marker_base h.1 h.2.1 (hm j hj') (f j).hmpos (f j).heq
    refine Nat.mem_primeFactors.mpr ⟨h.1, hd.trans ?_, hK.ne'⟩
    unfold K
    rw [← he]
    rcases (f j).hK with h1 | h1
    · apply dvd_mul_of_dvd_left
      rw [← h1, Nat.add_sub_cancel]
    · apply dvd_mul_of_dvd_right
      exact dvd_of_eq h1
  have hprod : (∏ r ∈ t, r) ∣ K :=
    (prod_dvd_prod_of_subset _ _ (fun r : ℕ => r) htK).trans K.prod_primeFactors_dvd
  have hne : ∀ r ∈ t, 0 < (r : ℝ) := by
    intro r hr
    exact_mod_cast (Nat.mem_primeFactors.mp (htK hr)).1.pos
  have hl : (∏ r ∈ t, (r : ℝ)) ≤ (2 : ℝ)^(a+a) := by
    have h1 : K ≤ 2^(a+a) := by
      unfold K
      rw [pow_add]
      have h2 := Nat.one_lt_pow hapos.ne' (by decide : 1 < 2)
      have h3 := Nat.sub_add_cancel h2.le
      nlinarith
    rw [← Nat.cast_prod (fun r : ℕ => r)]
    exact_mod_cast (Nat.le_of_dvd hK hprod).trans h1
  have h := log_le_log (prod_pos hne) hl
  rw [log_prod (fun r hr => (hne r hr).ne'), log_pow, Nat.cast_add] at h
  have hn' : (a : ℝ) ≤ Nat.log 2 N := by exact_mod_cast haN
  linarith [mul_le_mul_of_nonneg_left log2_one (Nat.cast_nonneg (α := ℝ) a)]

#print axioms log2_half
#print axioms log2_one
#print axioms Hit.hb_le
#print axioms Hit.gamma_upper
#print axioms Hit.hlogpos
#print axioms n_log_le
#print axioms Hit.large_q_log
#print axioms Hit.large_q_cost
#print axioms Hit.small_q_cost
#print axioms Hit.small_q_exponents
#print axioms Hit.pay_bounded
#print axioms Hit.pay_prime
#print axioms Hit.pay_smaller
#print axioms Hit.place
#print axioms Hit.prime_budget

end Erdos635.Collision
