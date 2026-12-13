import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Arithmetic of intersecting dyadic markers in Erdős problem 635.
The exponents a and b are the binary logarithms of the two dyadic coefficients.
-/

namespace Erdos635.Collision

def MarkerCoeff (a K : ℕ) : Prop := K + 1 = 2^a ∨ K = 2^a + 1

private def IsSign {g : ℕ} (x : ZMod g) : Prop := x = 1 ∨ x = -1

private lemma sign_pow {g : ℕ} {x : ZMod g} (hx : IsSign x) (n : ℕ) :
    IsSign (x ^ n) := by
  induction n with
  | zero => exact Or.inl (pow_zero _)
  | succ n ih =>
    rw [pow_succ]
    rcases ih with h | h <;> rw [h] <;> rcases hx with h' | h' <;>
      rw [h'] <;> simp [IsSign]

private lemma sign_of_mul {g : ℕ} {x y : ZMod g} (hx : IsSign x)
    (hxy : IsSign (x * y)) : IsSign y := by
  rcases hx with h | h
  · rwa [h, one_mul] at hxy
  · rw [h, neg_one_mul] at hxy
    rcases hxy with e | e
    · exact Or.inr (neg_eq_iff_eq_neg.mp e)
    · exact Or.inl (neg_inj.mp e)

private lemma sign_gcd {g : ℕ} (x : ZMod g) (a b : ℕ)
    (ha : IsSign (x ^ a)) (hb : IsSign (x ^ b)) :
    IsSign (x ^ Nat.gcd a b) := by
  by_cases h : a = 0
  · simpa [h] using hb
  · have ha' : 0 < a := Nat.pos_of_ne_zero h
    have hm : b % a < a := Nat.mod_lt _ ha'
    have hmul : IsSign ((x ^ a) ^ (b / a) * x ^ (b % a)) := by
      rw [← pow_mul, ← pow_add, Nat.add_comm, Nat.mod_add_div]
      exact hb
    rw [Nat.gcd_rec]
    exact sign_gcd x (b % a) a (sign_of_mul (sign_pow ha _) hmul) ha
termination_by a

private lemma isSign_of_dvd {a K g : ℕ} (h : MarkerCoeff a K) (hd : g ∣ K) :
    IsSign ((2 : ZMod g) ^ a) := by
  have hz : (K : ZMod g) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  rcases h with h | h
  · left
    have he := congrArg (fun n : ℕ => (n : ZMod g)) h
    simpa [hz] using he.symm
  · right
    apply eq_neg_of_add_eq_zero_left
    have he := congrArg (fun n : ℕ => (n : ZMod g)) h
    simpa [hz] using he.symm

private lemma sign_bound {a g : ℕ} (ha : 0 < a) (hs : IsSign ((2 : ZMod g) ^ a)) :
    g ≤ 2^a + 1 := by
  have hp : 1 < (2 : ℕ)^a := Nat.one_lt_pow ha.ne' (by decide)
  rcases hs with hs | hs
  · have hd : g ∣ 2^a - 1 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [Nat.cast_sub hp.le, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, hs, sub_self]
    exact le_trans (Nat.le_of_dvd (by omega) hd) (by omega)
  · have hd : g ∣ 2^a + 1 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, hs, neg_add_cancel]
    exact Nat.le_of_dvd (by omega) hd

/-- A common factor sees both powers of two as signs. -/
theorem marker_gcd_le {a b K L : ℕ} (ha : 0 < a)
    (hK : MarkerCoeff a K) (hL : MarkerCoeff b L) :
    Nat.gcd K L ≤ 2 ^ Nat.gcd a b + 1 := by
  apply sign_bound (Nat.gcd_pos_of_pos_left _ ha)
  exact sign_gcd _ _ _ (isSign_of_dvd hK (Nat.gcd_dvd_left _ _))
    (isSign_of_dvd hL (Nat.gcd_dvd_right _ _))

/-- The gap of the exponents supplies a second bound, uniform in the signs. -/
theorem marker_gcd_gap {a b K L : ℕ} (hab : b < a)
    (hK : MarkerCoeff a K) (hL : MarkerCoeff b L) :
    Nat.gcd K L ≤ 2 ^ (a - b) + 1 := by
  apply sign_bound (Nat.sub_pos_of_lt hab)
  apply sign_of_mul (isSign_of_dvd hL (Nat.gcd_dvd_right K L))
  rw [← pow_add, Nat.add_sub_of_le hab.le]
  exact isSign_of_dvd hK (Nat.gcd_dvd_left K L)


/-- If the exponents agree, distinct coefficients differ by two. -/
theorem marker_gcd_gap_le {a b K L : ℕ} (hab : b ≤ a)
    (hK : MarkerCoeff a K) (hL : MarkerCoeff b L) (hne : a ≠ b ∨ K ≠ L) :
    Nat.gcd K L ≤ 2 ^ (a - b) + 1 := by
  rcases hab.eq_or_lt with he | hl
  · subst b
    have hKL : K ≠ L := hne.resolve_left (not_not.mpr rfl)
    rw [Nat.sub_self, pow_zero]
    have hd : Nat.gcd K L ∣ 2 := by
      rcases lt_or_gt_of_ne hKL with h | h
      · have : L - K = 2 := by
          unfold MarkerCoeff at *
          omega
        rw [← this]
        exact Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
      · have : K - L = 2 := by
          unfold MarkerCoeff at *
          omega
        rw [← this]
        exact Nat.dvd_sub (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    exact Nat.le_of_dvd (by decide) hd
  · exact marker_gcd_gap hl hK hL

theorem marker_pos {a K : ℕ} (ha : 0 < a) (hK : MarkerCoeff a K) : 0 < K := by
  have hp : 1 < (2 : ℕ)^a := Nat.one_lt_pow ha.ne' (by decide)
  unfold MarkerCoeff at hK
  omega

/-- All common slots are odd multiples of the least common multiple. -/
theorem marker_factor {K L u v : ℕ} (hk : 0 < K)
    (hv : Odd v) (he : K * u = L * v) :
    ∃ m : ℕ, Odd m ∧ Nat.gcd K L * v = K * m ∧ Nat.gcd K L * u = L * m := by
  let g := Nat.gcd K L
  have hg : 0 < g := Nat.gcd_pos_of_pos_left L hk
  have hk' : g * (K / g) = K := Nat.mul_div_cancel' (Nat.gcd_dvd_left K L)
  have he' : K / g * u = L / g * v := by
    have hl' : g * (L / g) = L := Nat.mul_div_cancel' (Nat.gcd_dvd_right K L)
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [← mul_assoc, ← mul_assoc, hk', hl', he]
  have hdiv : K / g ∣ v :=
    (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left
      (show K / g ∣ L / g * v from ⟨u, he'.symm⟩)
  obtain ⟨m, hm⟩ := hdiv
  have oddm : Odd m := hv.of_dvd_nat ⟨K / g, by rw [hm, mul_comm]⟩
  have hv' : g * v = K * m := by rw [hm, ← mul_assoc, hk']
  refine ⟨m, oddm, hv', ?_⟩
  change g * u = L * m
  apply Nat.eq_of_mul_eq_mul_left hk
  calc
    K * (g * u) = g * (K * u) := mul_left_comm _ _ _
    _ = L * (K * m) := by rw [he, mul_left_comm g, hv']
    _ = K * (L * m) := mul_left_comm _ _ _

/-- A lower bound for the odd part on the smaller-coefficient side. -/
theorem marker_size {a b K L m v : ℕ} (hb : 0 < b) (hab : b ≤ a)
    (hK : MarkerCoeff a K) (hL : MarkerCoeff b L) (hne : a ≠ b ∨ K ≠ L)
    (hv : Nat.gcd K L * v = K * m) : 2^b * m ≤ 4 * v := by
  have hpos := marker_pos (hb.trans_le hab) hK
  have h1 := marker_gcd_gap_le hab hK hL hne
  have hpow : 0 < (2 : ℕ) ^ (a-b) := by positivity
  have hg : Nat.gcd K L * 2^b ≤ 4 * K := by
    calc
      _ ≤ (2 * 2^(a-b)) * 2^b := Nat.mul_le_mul_right _ (by omega)
      _ = 2 * 2^a := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hab]
      _ ≤ 4 * K := by unfold MarkerCoeff at hK; omega
  apply Nat.le_of_mul_le_mul_left _ hpos
  calc
    K * (2^b * m) = (K * m) * 2^b := by rw [mul_comm (2^b), mul_assoc]
    _ = (Nat.gcd K L * 2^b) * v := by rw [← hv, mul_right_comm]
    _ ≤ (4 * K) * v := Nat.mul_le_mul_right _ hg
    _ = K * (4 * v) := by rw [mul_comm 4 K, mul_assoc]

/-- Large losses arise only from a prime already in the larger coefficient. -/
theorem marker_base {K L m v q : ℕ} (hq : Nat.Prime q) (hqv : q ∣ v)
    (hsmall : m < q) (hm : 0 < m) (hv : Nat.gcd K L * v = K * m) : q ∣ K := by
  have h : q ∣ K * m := by rw [← hv]; exact dvd_mul_of_dvd_right hqv _
  exact (hq.dvd_mul.mp h).resolve_right (fun hd => (Nat.le_of_dvd hm hd).not_gt hsmall)


/-- Odd factors on either side prevent equality after a nontrivial binary shift. -/
theorem marker_cross_ne {m m' g g' b b' : ℕ} (hm : Odd m) (hg' : Odd g') (hb : b < b') :
    2^b * (m * g') ≠ 2^b' * (m' * g) := by
  intro heq
  have hp : 0 < (2 : ℕ) ^ b := by positivity
  have hh : m * g' = 2^(b'-b) * (m' * g) := by
    apply Nat.eq_of_mul_eq_mul_left hp
    rw [← mul_assoc (2^b) (2^(b'-b)), ← pow_add, Nat.add_sub_of_le hb.le, heq]
  have ho : Odd (m * g') := hm.mul hg'
  rw [hh] at ho
  have hd : 2 ∣ 2^(b'-b) * (m' * g) :=
    dvd_mul_of_dvd_left (dvd_pow_self _ (Nat.sub_pos_of_lt hb).ne') _
  have : Odd (2 : ℕ) := ho.of_dvd_nat hd
  rw [Nat.odd_iff] at this
  contradiction

/-- Cross-multiplication of the two interval estimates. -/
theorem marker_cross_bound {X Y q : ℕ} (hne : X ≠ Y)
    (h₁ : q * X ≤ q * Y + 6 * X) (h₂ : q * Y ≤ q * X + 6 * X) :
    q ≤ 6 * X := by
  rcases lt_or_gt_of_ne hne with h | h
  · have := Nat.mul_le_mul_left q (show X + 1 ≤ Y from h)
    rw [mul_add, mul_one] at this
    omega
  · have := Nat.mul_le_mul_left q (show Y + 1 ≤ X from h)
    rw [mul_add, mul_one] at this
    omega

/-- Multiply the estimates of relative proximity by a common positive ratio. -/
private theorem rescale {x y X Y r s q : ℕ}
    (hs : 0 < s) (hx : s * X = r * x) (hy : s * Y = r * y)
    (h : q * y ≤ q * x + 6 * x) : q * Y ≤ q * X + 6 * X := by
  apply Nat.le_of_mul_le_mul_left _ hs
  rw [mul_add, mul_left_comm s q, mul_left_comm s q, mul_left_comm s 6, hx, hy,
    mul_left_comm q r, mul_left_comm q r, mul_left_comm 6 r, ← mul_add]
  exact Nat.mul_le_mul_left _ h

/-- Integer analogue of the first comparison in (6) of the collision note. -/
theorem marker_cross {K m m' g g' v v' b b' q : ℕ}
    (hk : 0 < K) (hm : Odd m) (hg' : Odd g') (hb : b < b')
    (hv : g * v = K * m) (hv' : g' * v' = K * m')
    (h₁ : q * (2^b * v) ≤ q * (2^b' * v') + 6 * (2^b * v))
    (h₂ : q * (2^b' * v') ≤ q * (2^b * v) + 6 * (2^b * v)) :
    q ≤ 6 * (m * g') := by
  let X := m * g'
  let Y := 2^(b'-b) * (m' * g)
  have he : 2^b * Y = 2^b' * (m' * g) := by
    unfold Y
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hb.le]
  have hne : X ≠ Y := by
    intro h
    exact marker_cross_ne (m' := m') (g := g) hm hg' hb (by rw [← he, ← h])
  let s := K * 2^b
  have hs : 0 < s := by unfold s; positivity
  have hx : s * X = (g * g') * (2^b * v) := by
    unfold X s
    calc
      _ = K * m * (2^b * g') := by ac_rfl
      _ = _ := by rw [← hv]; ac_rfl
  have hy : s * Y = (g * g') * (2^b' * v') := by
    unfold s
    rw [mul_assoc, he]
    calc
      _ = K * m' * (2^b' * g) := by ac_rfl
      _ = _ := by rw [← hv']; ac_rfl
  apply marker_cross_bound hne
  · apply Nat.le_of_mul_le_mul_left _ hs
    rw [mul_add, mul_left_comm s q, mul_left_comm s q, mul_left_comm s 6, hx, hy,
      mul_left_comm q (g*g'), mul_left_comm q (g*g'), mul_left_comm 6 (g*g'), ← mul_add]
    exact Nat.mul_le_mul_left _ h₁
  · exact rescale hs hx hy h₂

/-- The gap of the indices controls the available margin of the first contact. -/
theorem marker_spacing {a b b' K L L' q m v : ℕ} (ha : b' ≤ a)
    (hb : 0 < b') (hK : MarkerCoeff a K) (hL : MarkerCoeff b L)
    (hL' : MarkerCoeff b' L') (hne : a ≠ b' ∨ K ≠ L')
    (hv : Nat.gcd K L * v = K * m)
    (hc : q ≤ 6 * (m * Nat.gcd K L')) :
    q * 2^b' ≤ 48 * 2^(Nat.gcd a b) * v := by
  have hp : 0 < a := hb.trans_le ha
  have hg := marker_gcd_le hp hK hL
  have hg' := marker_gcd_gap_le ha hK hL' hne
  have hpow : 0 < (2 : ℕ) ^ (a - b') := by positivity
  have hpow' : 0 < (2 : ℕ) ^ (Nat.gcd a b) := by positivity
  have hKp := marker_pos hp hK
  have h1 : Nat.gcd K L' * 2^b' ≤ 4 * K := by
    calc
      _ ≤ (2 * 2^(a-b')) * 2^b' := Nat.mul_le_mul_right _ (by omega)
      _ = 2 * 2^a := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel ha]
      _ ≤ 4 * K := by unfold MarkerCoeff at hK; omega
  calc
    _ ≤ 6 * (m * Nat.gcd K L') * 2^b' := Nat.mul_le_mul_right _ hc
    _ = 6 * m * (Nat.gcd K L' * 2^b') := by ac_rfl
    _ ≤ 6 * m * (4 * K) := Nat.mul_le_mul_left _ h1
    _ = 24 * (K * m) := by ring
    _ = 24 * Nat.gcd K L * v := by rw [← hv, mul_assoc]
    _ ≤ 48 * 2^(Nat.gcd a b) * v := Nat.mul_le_mul_right _ (by omega)


/-- Data of one collision. V controls how large the odd part can be when
the removed supplement is positive. We store the factor m of the common slot. -/
structure Hit (N V : ℕ) where
  a : ℕ
  b : ℕ
  K : ℕ
  L : ℕ
  v : ℕ
  m : ℕ
  q : ℕ
  hb : 0 < b
  hab : b ≤ a
  haN : 2^a ≤ N
  hK : MarkerCoeff a K
  hL : MarkerCoeff b L
  hne : a ≠ b ∨ K ≠ L
  hv : Odd v
  hm : Odd m
  heq : Nat.gcd K L * v = K * m
  hvN : 2^b * v ≤ N
  hactive : v ≤ V * 2^b * q
  hq : q = 1 ∨ (q.Prime ∧ q ∣ v ∧ N ≤ 3 * (2^b * v) ∧ q * (N - 2^b * v) ≤ 2*N)

/-- For each retained and removed pair of signed coefficients, v determines
the two original owners and the common slot, and hence the entry. -/
def UniqueHits {ι : Type*} {N V : ℕ} (s : Finset ι) (f : ι → Hit N V) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, (f i).a = (f j).a → (f i).b = (f j).b →
    (f i).K = (f j).K → (f i).L = (f j).L → (f i).v = (f j).v → i = j

theorem Hit.hvpos {N V : ℕ} (x : Hit N V) : 0 < x.v := by
  obtain ⟨k, hk⟩ := x.hv
  omega

theorem Hit.hmpos {N V : ℕ} (x : Hit N V) : 0 < x.m := by
  obtain ⟨k, hk⟩ := x.hm
  omega

theorem Hit.hqpos {N V : ℕ} (x : Hit N V) : 0 < x.q :=
  x.hq.elim (fun h => h.symm ▸ Nat.zero_lt_one) (fun h => h.1.pos)

theorem Hit.hm_le {N V : ℕ} (x : Hit N V) : x.m ≤ 4 * V * x.q := by
  have h := marker_size x.hb x.hab x.hK x.hL x.hne x.heq
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (2 : ℕ)^x.b by positivity)
  calc
    _ ≤ 4 * x.v := h
    _ ≤ 4 * (V * 2^x.b * x.q) := Nat.mul_le_mul_left _ x.hactive
    _ = _ := by ac_rfl

#print axioms marker_gcd_le
#print axioms marker_gcd_gap
#print axioms marker_gcd_gap_le
#print axioms marker_pos
#print axioms marker_factor
#print axioms marker_size
#print axioms marker_base
#print axioms marker_cross_ne
#print axioms marker_cross_bound
#print axioms marker_cross
#print axioms marker_spacing
#print axioms Hit.hvpos
#print axioms Hit.hmpos
#print axioms Hit.hqpos
#print axioms Hit.hm_le

end Erdos635.Collision
