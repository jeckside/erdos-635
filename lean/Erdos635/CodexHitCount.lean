import Erdos635.CodexCollision
import Mathlib.Data.Fintype.Prod

/-! Uniform multiplicity bounds for collisions of dyadic markers. -/

namespace Erdos635.Collision

open Finset

variable {N V : ℕ}

private lemma marker_odd {a K : ℕ} (ha : 0 < a) (hK : MarkerCoeff a K) : Odd K := by
  have h : ¬ Odd ((2 : ℕ)^a) := by
    rw [Nat.odd_pow_iff ha.ne', Nat.odd_iff]
    decide
  rcases hK with hK | hK
  · rw [← hK, Nat.odd_add_one] at h
    exact not_not.mp h
  · rw [hK, Nat.odd_add_one]
    exact h

private lemma hit_gap (x : Hit N V) (hp : x.q ≠ 1) :
    x.q * N ≤ x.q * (2^x.b * x.v) + 2*N ∧ 2*N ≤ 6 * (2^x.b * x.v) := by
  obtain ⟨_, _, hN, hq⟩ := x.hq.resolve_left hp
  rw [Nat.mul_sub_left_distrib] at hq
  omega

/-- Two hits in the same prime interval force a bound on the larger exponent. -/
theorem hit_spacing (x y : Hit N V) (ha : x.a = y.a) (hK : x.K = y.K)
    (hq : x.q = y.q) (hp : x.q ≠ 1) (hb : x.b < y.b) :
    x.q * 2^y.b ≤ 48 * 2^(Nat.gcd x.a x.b) * x.v := by
  obtain ⟨hx, hN⟩ := hit_gap x hp
  have hy := (hit_gap y (hq ▸ hp)).1
  rw [← hq] at hy
  have hx' := Nat.mul_le_mul_left x.q x.hvN
  have hy' := Nat.mul_le_mul_left x.q y.hvN
  have hkp := marker_pos (x.hb.trans_le x.hab) x.hK
  have hg : Odd (Nat.gcd x.K y.L) :=
    (marker_odd (x.hb.trans_le x.hab) x.hK).of_dvd_nat (Nat.gcd_dvd_left _ _)
  have he := y.heq
  rw [← hK] at he
  refine marker_spacing (ha.symm ▸ y.hab) y.hb x.hK x.hL y.hL ?_ x.heq ?_
  · rw [ha, hK]
    exact y.hne
  · exact marker_cross hkp x.hm hg hb x.heq he (by omega) (by omega)

/-- For fixed signed coefficients all hits with q > 1 have m within 24V
of the same upper endpoint. The case q = 1 already gives m ≤ 4V. -/
private lemma hit_m_le (x y : Hit N V) (hb : x.b = y.b)
    (hK : x.K = y.K) (hL : x.L = y.L) (hone : x.q = 1 ↔ y.q = 1) :
    x.m ≤ y.m + 24 * V := by
  by_cases hp : y.q = 1
  · have hm := x.hm_le
    rw [hone.mpr hp] at hm
    omega
  obtain ⟨hy, hN⟩ := hit_gap y hp
  have hx := Nat.mul_le_mul_left y.q x.hvN
  have hxy : y.q * (2^x.b * x.v) ≤ y.q * (2^y.b * y.v) + 6 * (2^y.b * y.v) := by
    omega
  let D := 2^y.b * y.K
  let G := Nat.gcd y.K y.L
  have he : G * (2^x.b * x.v) = D * x.m := by
    unfold G D
    rw [← hK, ← hL, ← hb, mul_left_comm, x.heq, mul_assoc]
  have he' : G * (2^y.b * y.v) = D * y.m := by
    unfold G D
    rw [mul_left_comm, y.heq, mul_assoc]
  have hkp := marker_pos (y.hb.trans_le y.hab) y.hK
  have hD : 0 < D := by unfold D; positivity
  have hm : y.q * x.m ≤ y.q * y.m + 6 * y.m := by
    apply Nat.le_of_mul_le_mul_left _ hD
    rw [mul_add, mul_left_comm D y.q, mul_left_comm D y.q, mul_left_comm D 6, ← he, ← he',
      mul_left_comm y.q G, mul_left_comm y.q G, mul_left_comm 6 G, ← mul_add]
    exact Nat.mul_le_mul_left _ hxy
  apply Nat.le_of_mul_le_mul_left _ y.hqpos
  rw [mul_add]
  exact hm.trans (Nat.add_le_add_left (by
    calc
      6 * y.m ≤ 6 * (4 * V * y.q) := Nat.mul_le_mul_left _ y.hm_le
      _ = y.q * (24 * V) := by ring) _)

/-- Within a fixed exponent gcd, divide the spacing by that gcd. -/
private lemma hit_b_le (x y : Hit N V) (ha : x.a = y.a) (hK : x.K = y.K)
    (hq : x.q = y.q) (hp : x.q ≠ 1) {g : ℕ}
    (hx : Nat.gcd x.a x.b = g) (hy : Nat.gcd y.a y.b = g) :
    y.b / g ≤ x.b / g + (48 * V + 1) := by
  by_cases hb : x.b < y.b
  · have hg : 0 < g := hx ▸ Nat.gcd_pos_of_pos_right _ x.hb
    have h := hit_spacing x y ha hK hq hp hb
    rw [hx] at h
    have hu : 2^y.b ≤ 2^(x.b + g) * (48 * V) := by
      apply Nat.le_of_mul_le_mul_left _ x.hqpos
      calc
        _ ≤ 48 * 2^g * x.v := h
        _ ≤ 48 * 2^g * (V * 2^x.b * x.q) := Nat.mul_le_mul_left _ x.hactive
        _ = _ := by rw [pow_add]; ac_rfl
    have hgap : y.b ≤ x.b + g + 48 * V := by
      by_contra! hgt
      have hi := Nat.pow_le_pow_right (show (0 : ℕ) < 2 by decide) hgt.le
      rw [pow_add (2 : ℕ) (x.b + g)] at hi
      exact Nat.lt_two_pow_self.not_ge (Nat.le_of_mul_le_mul_left (hi.trans hu) (by positivity))
    apply Nat.le_of_mul_le_mul_right _ hg
    rw [add_mul, Nat.div_mul_cancel (hy ▸ Nat.gcd_dvd_right _ _),
      Nat.div_mul_cancel (hx ▸ Nat.gcd_dvd_right _ _), add_mul, one_mul]
    have hmul := Nat.mul_le_mul_left (48 * V) (show 1 ≤ g from hg)
    omega
  · exact (Nat.div_le_div_right (le_of_not_gt hb)).trans (Nat.le_add_right _ _)

private lemma eq_of_close_mod {k x y : ℕ} (he : x ≡ y [MOD k+1])
    (hx : x ≤ y + k) (hy : y ≤ x + k) : x = y := by
  rcases lt_trichotomy x y with h | h | h
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) he.dvd'
    omega
  · exact h
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) he.symm.dvd'
    omega

private lemma marker_eq {a a' K K' : ℕ} (ha : a = a')
    (hK : MarkerCoeff a K) (hK' : MarkerCoeff a' K')
    (he : K + 1 = 2^a ↔ K' + 1 = 2^a') : K = K' := by
  subst a'
  unfold MarkerCoeff at *
  omega

/-- Two signs, a flag for q = 1, and two bounded residues. -/
def hitBound (V : ℕ) : ℕ := 8 * (24 * V + 1) * (48 * V + 2)

private abbrev HitCode (V : ℕ) :=
  Bool × Bool × Bool × Fin (24 * V + 1) × Fin (48 * V + 2)

private def hitCode (x : Hit N V) : HitCode V :=
  (decide (x.K + 1 = 2^x.a), decide (x.L + 1 = 2^x.b), decide (x.q = 1),
    ⟨x.m % (24 * V + 1), Nat.mod_lt _ (by omega)⟩,
    ⟨(x.b / Nat.gcd x.a x.b) % (48 * V + 2), Nat.mod_lt _ (by omega)⟩)

private lemma hit_code_eq (x y : Hit N V) (ha : x.a = y.a)
    (hgroup : x.b = y.b ∨
      (Nat.gcd x.a x.b = Nat.gcd y.a y.b ∧ x.q = y.q ∧ x.q ≠ 1))
    (h : hitCode x = hitCode y) :
    x.b = y.b ∧ x.K = y.K ∧ x.L = y.L ∧ x.v = y.v := by
  simp only [hitCode, Prod.mk.injEq, decide_eq_decide, Fin.mk.injEq] at h
  obtain ⟨hk, hl, hone, hm, hb⟩ := h
  have hK := marker_eq ha x.hK y.hK hk
  have hb' : x.b = y.b := by
    rcases hgroup with he | ⟨hg, hq, hp⟩
    · exact he
    · rw [← hg] at hb
      have hd : x.b / Nat.gcd x.a x.b = y.b / Nat.gcd x.a x.b :=
        eq_of_close_mod (k := 48 * V + 1) hb
          (hit_b_le y x ha.symm hK.symm hq.symm (hq ▸ hp) hg.symm rfl)
          (hit_b_le x y ha hK hq hp rfl hg.symm)
      have hd' := congrArg (· * Nat.gcd x.a x.b) hd
      rw [Nat.div_mul_cancel (Nat.gcd_dvd_right _ _),
        Nat.div_mul_cancel (hg.symm ▸ Nat.gcd_dvd_right y.a y.b)] at hd'
      exact hd'
  have hL := marker_eq hb' x.hL y.hL hl
  have hm' : x.m = y.m := eq_of_close_mod (k := 24 * V) hm
    (hit_m_le x y hb' hK hL hone) (hit_m_le y x hb'.symm hK.symm hL.symm hone.symm)
  refine ⟨hb', hK, hL, ?_⟩
  have hkp := marker_pos (x.hb.trans_le x.hab) x.hK
  apply Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left x.L hkp)
  rw [x.heq, hK, hL, hm', y.heq]

private lemma count_group {ι : Type*} (s t : Finset ι) (f : ι → Hit N V)
    (hu : UniqueHits s f) (ht : t ⊆ s)
    (hgroup : ∀ i ∈ t, ∀ j ∈ t, (f i).a = (f j).a ∧
      ((f i).b = (f j).b ∨ (Nat.gcd (f i).a (f i).b = Nat.gcd (f j).a (f j).b ∧
        (f i).q = (f j).q ∧ (f i).q ≠ 1))) :
    t.card ≤ hitBound V := by
  calc
    t.card ≤ (univ : Finset (HitCode V)).card := by
      apply card_le_card_of_injOn (fun i => hitCode (f i)) (fun _ _ => mem_univ _)
      intro i hi j hj he
      obtain ⟨ha, hp⟩ := hgroup i hi j hj
      obtain ⟨hb, hK, hL, hv⟩ := hit_code_eq (f i) (f j) ha hp he
      exact hu i (ht hi) j (ht hj) ha hb hK hL hv
    _ = hitBound V := by simp [HitCode, hitBound]; ring

/-- Uniform multiplicity at fixed exponents, across all q and both signs. -/
theorem count_hits_ab {ι : Type*} {N V : ℕ} (s : Finset ι) (f : ι → Hit N V)
    (hu : UniqueHits s f) (a b : ℕ) :
    (s.filter (fun i => (f i).a = a ∧ (f i).b = b)).card ≤ hitBound V := by
  apply count_group s _ f hu (filter_subset _ _)
  intro i hi j hj
  obtain ⟨_, hai, hbi⟩ := mem_filter.mp hi
  obtain ⟨_, haj, hbj⟩ := mem_filter.mp hj
  exact ⟨hai.trans haj.symm, Or.inl (hbi.trans hbj.symm)⟩

/-- For fixed a, exponent gcd and nontrivial prime, the spacing also
bounds the multiplicity across all smaller exponents. -/
theorem count_hits_agq {ι : Type*} {N V : ℕ} (s : Finset ι) (f : ι → Hit N V)
    (hu : UniqueHits s f) (a g q : ℕ) (hp : q ≠ 1) :
    (s.filter (fun i => (f i).a = a ∧ Nat.gcd (f i).a (f i).b = g ∧
      (f i).q = q)).card ≤ hitBound V := by
  apply count_group s _ f hu (filter_subset _ _)
  intro i hi j hj
  obtain ⟨_, hai, hgi, hqi⟩ := mem_filter.mp hi
  obtain ⟨_, haj, hgj, hqj⟩ := mem_filter.mp hj
  exact ⟨hai.trans haj.symm, Or.inr
    ⟨hgi.trans hgj.symm, hqi.trans hqj.symm, hqi.symm ▸ hp⟩⟩

#print axioms count_hits_ab
#print axioms hit_spacing
#print axioms count_hits_agq

end Erdos635.Collision
