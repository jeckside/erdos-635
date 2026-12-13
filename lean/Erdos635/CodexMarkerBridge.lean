import Erdos635.Codex635Collisions
import Erdos635.Basic

/-! From actual discarded dyadic markers to the abstract collision estimate. -/

namespace Erdos635.Collision
open Real Finset

/-- An owner and one of its two markers, with all coordinates positive. -/
def AtSlot (N x z : ℕ) : Prop :=
  0 < x ∧ x ≤ N ∧ Even x ∧ (z + oddPart x = x ∨ z = x + oddPart x)

/-- A large loss in the band of its witnessing power of two. -/
def LossLabel (N x q : ℕ) : Prop :=
  q = 1 ∨ (q.Prime ∧ q ∣ oddPart x ∧ ∃ A : ℕ, q ≤ A ∧ (x : ℝ) ∈ intervalI N A)

variable {N V x z q : ℕ}

theorem AtSlot.coefficient (h : AtSlot N x z) :
    0 < x.factorization 2 ∧
    ∃ L, MarkerCoeff (x.factorization 2) L ∧ L * oddPart x = z := by
  obtain ⟨hx, _, he, hz⟩ := h
  have hd : 0 < x.factorization 2 := by
    by_contra! h
    have hu := odd_oddPart hx.ne'
    have ho := twoPart_mul_oddPart x
    have ha : x.factorization 2 = 0 := by omega
    rw [twoPart, ha, pow_zero, one_mul] at ho
    rw [ho] at hu
    exact (Nat.not_even_iff_odd.mpr hu) he
  refine ⟨hd, ?_⟩
  have hv := twoPart_mul_oddPart x
  rcases hz with h | h
  · have hp := twoPart_pos x
    refine ⟨twoPart x - 1, Or.inl (Nat.sub_add_cancel hp), ?_⟩
    rw [Nat.sub_mul, hv, one_mul]
    omega
  · refine ⟨twoPart x + 1, Or.inr rfl, ?_⟩
    rw [Nat.add_mul, hv, one_mul, h]

theorem LossLabel.band (h : LossLabel N x q) (hx : x ≤ N) :
    q = 1 ∨ (q.Prime ∧ q ∣ oddPart x ∧ N ≤ 3 * x ∧ q * (N-x) ≤ 2*N) := by
  rcases h with h | ⟨hp, hd, A, ha, hl, _⟩
  · exact Or.inl h
  right
  refine ⟨hp, hd, ?_, ?_⟩
  · have hA : (2 : ℝ) ≤ A := by exact_mod_cast hp.two_le.trans ha
    have h1 : (1:ℝ)/3 ≤ ((A:ℝ)-1)/(A+1) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    have hn := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) N)
    have hN : (N:ℝ) ≤ 3 * x := by linarith
    exact_mod_cast hN
  · have hl' : ((A : ℝ) - 1) * N < x * ((A : ℝ)+1) := by
      rw [div_mul_eq_mul_div] at hl
      exact (div_lt_iff₀ (by positivity)).mp hl
    have hx' : (x : ℝ) ≤ N := by exact_mod_cast hx
    have ha' : (q : ℝ) ≤ A := by exact_mod_cast ha
    have hN : (q : ℝ) * ((N : ℝ)-x) ≤ 2*N := by
      linarith [mul_le_mul_of_nonneg_right ha' (sub_nonneg.mpr hx')]
    rw [← Nat.cast_sub hx] at hN
    exact_mod_cast hN

theorem make_hit {y : ℕ} (h : AtSlot N x z) (h' : AtSlot N y z)
    (hne : x ≠ y) (hle : twoPart x ≤ twoPart y) (hq : LossLabel N x q)
    (hv : oddPart x ≤ V * twoPart x * q) :
    ∃ r : Hit N V, r.q = q ∧ r.v = oddPart x ∧
      2^r.b * r.v = x ∧ r.L * r.v = z := by
  obtain ⟨hb, L, hL, hz⟩ := h.coefficient
  obtain ⟨ha, K, hK, hz'⟩ := h'.coefficient
  have hab : x.factorization 2 ≤ y.factorization 2 :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle
  have hKp := marker_pos ha hK
  have hv' := odd_oddPart h.1.ne'
  have hprod := hz'.trans hz.symm
  obtain ⟨m, hm, he, _⟩ := marker_factor hKp hv' hprod
  have hd : y.factorization 2 ≠ x.factorization 2 ∨ K ≠ L := by
    by_contra! hbad
    have heq : oddPart y = oddPart x := by
      apply Nat.eq_of_mul_eq_mul_left hKp
      rw [hbad.2] at hprod ⊢
      exact hprod
    have htw : twoPart y = twoPart x := by unfold twoPart; rw [hbad.1]
    apply hne
    calc
      x = twoPart x * oddPart x := (twoPart_mul_oddPart x).symm
      _ = twoPart y * oddPart y := by rw [heq, htw]
      _ = y := twoPart_mul_oddPart y
  have hq' := hq.band h.2.1
  have hax : 2^(y.factorization 2) ≤ N :=
    (Nat.le_of_dvd h'.1 (twoPart_dvd y)).trans h'.2.1
  have heX : 2^(x.factorization 2) * oddPart x = x := twoPart_mul_oddPart x
  let r : Hit N V := {
    a := y.factorization 2, b := x.factorization 2, K := K, L := L,
    v := oddPart x, m := m, q := q, hb := hb, hab := hab, haN := hax,
    hK := hK, hL := hL, hne := hd, hv := hv', hm := hm, heq := he,
    hvN := heX.le.trans h.2.1, hactive := hv, hq := by rw [heX]; exact hq' }
  exact ⟨r, rfl, rfl, heX, hz⟩


/-- The positive part is implicit for a marker whose weight is nonnegative. -/
def SupplementBound (x q : ℕ) (b₀ w : ℝ) : Prop :=
  0 ≤ w ∧ w ≤ 1/2 - (log (oddPart x : ℝ) - log (q : ℝ) / 2 - b₀) / log (6 * (x : ℝ))

theorem SupplementBound.numerator {b₀ w : ℝ} (hw : SupplementBound x q b₀ w)
    (hx : 0 < x) :
    2 * w * log (6 * (x : ℝ)) ≤
      log (6 * (x : ℝ)) - 2 * log (oddPart x : ℝ) + log (q : ℝ) + 2 * b₀ := by
  have hx' : (1:ℝ) ≤ x := by exact_mod_cast hx
  have hp := Real.log_pos (show 1 < 6*(x:ℝ) by linarith)
  have he := (div_le_iff₀ hp).mp (le_sub_comm.mp hw.2)
  linarith

theorem SupplementBound.active {b₀ w : ℝ} (hw : SupplementBound x q b₀ w)
    (hx : 0 < x) (hq : 0 < q) (hV : 6 * exp (2 * b₀) ≤ (V : ℝ)) :
    oddPart x ≤ V * twoPart x * q := by
  have hx' : (1:ℝ) ≤ x := by exact_mod_cast hx
  have hv : 0 < (oddPart x : ℝ) := by
    obtain ⟨k, hk⟩ := odd_oddPart hx.ne'
    exact_mod_cast (show 0 < oddPart x by omega)
  have hD : 0 < (twoPart x : ℝ) := by exact_mod_cast twoPart_pos x
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hv' : 0 < (V : ℝ) := lt_of_lt_of_le (by positivity) hV
  have hlog := log_le_log (by positivity) hV
  rw [log_mul (by norm_num) (by positivity), log_exp] at hlog
  have he := hw.numerator hx
  have hm : (twoPart x : ℝ) * (oddPart x : ℝ) = x := by
    exact_mod_cast twoPart_mul_oddPart x
  have hlog' := log_nonneg (show 1 ≤ 6*(x:ℝ) by linarith)
  have hn := mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) hw.1) hlog'
  rw [← hm, log_mul (by norm_num) (by positivity), log_mul hD.ne' hv.ne'] at he hn
  have h : (oddPart x : ℝ) ≤ (V : ℝ) * twoPart x * q := by
    apply (Real.log_le_log_iff hv (by positivity)).mp
    rw [log_mul (by positivity) hq'.ne', log_mul hv'.ne' hD.ne']
    linarith
  exact_mod_cast h

theorem SupplementBound.pays {b₀ w : ℝ} (hw : SupplementBound x q b₀ w)
    (hx : 0 < x) (r : Hit N V) (hrq : r.q = q) (hrv : r.v = oddPart x)
    (hrx : 2^r.b * r.v = x) : r.Pays (log 6 + 2*b₀) w := by
  have hx' : (1:ℝ) ≤ x := by exact_mod_cast hx
  have hrx' : (2 : ℝ)^r.b * r.v = x := by exact_mod_cast hrx
  have hv : (0 : ℝ) < r.v := by exact_mod_cast r.hvpos
  have ht := log_le_log (show 0 < 2*(x:ℝ) by linarith) (show 2*(x:ℝ) ≤ 6*x by linarith)
  have hl := log_nonneg (show 1 ≤ 6*(x:ℝ) by linarith)
  have hn := hw.numerator hx
  have hb : log (6 * (x : ℝ)) = log 6 + ((r.b : ℝ) * log 2 + log (r.v : ℝ)) := by
    rw [← hrx', log_mul (by norm_num) (by positivity),
        log_mul (by positivity) hv.ne', log_pow]
  rw [← hrv, ← hrq, hb] at hn
  have he := mul_le_mul_of_nonneg_left (show log (2*(x:ℝ)) ≤ 2*log (6*(x:ℝ)) by linarith) hw.1
  rw [hb] at he
  refine ⟨hw.1, ?_⟩
  rw [mul_assoc (2:ℝ), hrx']
  unfold Hit.gamma
  linarith

/-- An application-ready bound for the actual discarded (owner, slot) pairs.
At each such pair it suffices to exhibit any other owner at the same slot
whose dyadic part is at least as large. -/
theorem removed_marker_sum (s : Finset (ℕ × ℕ)) (w : ℕ → ℝ) (q : ℕ → ℕ)
    (b₀ : ℝ) (hN : 2 ≤ N) (hb₀ : 0 ≤ b₀) (hV : 6 * exp (2 * b₀) ≤ (V : ℝ))
    (hown : ∀ i ∈ s, AtSlot N i.1 i.2)
    (hret : ∀ i ∈ s, ∃ y, AtSlot N y i.2 ∧ i.1 ≠ y ∧ twoPart i.1 ≤ twoPart y)
    (hq : ∀ i ∈ s, LossLabel N i.1 (q i.1))
    (hw : ∀ i ∈ s, SupplementBound i.1 (q i.1) b₀ (w i.1)) :
    (∑ i ∈ s, w i.1) ≤ C_hit (log 6 + 2*b₀) V * log (N : ℝ) := by
  have hr : ∀ i : ↥s, ∃ r : Hit N V, r.q = q i.val.1 ∧ r.v = oddPart i.val.1 ∧
      2^r.b * r.v = i.val.1 ∧ r.L * r.v = i.val.2 := by
    intro i
    obtain ⟨y, hy, hne, hle⟩ := hret i.val i.property
    have hl := hq i.val i.property
    have hp : 0 < q i.val.1 := by
      rcases hl with h | h
      · omega
      · exact h.1.pos
    exact make_hit (hown i.val i.property) hy hne hle hl
      ((hw i.val i.property).active (hown i.val i.property).1 hp hV)
  choose f hf using hr
  have hu : UniqueHits s.attach f := by
    intro i _ j _ _ hbi _ hli hvi
    obtain ⟨_, _, hi₁, hi₂⟩ := hf i
    obtain ⟨_, _, hj₁, hj₂⟩ := hf j
    apply Subtype.ext
    apply Prod.ext
    · rw [← hi₁, ← hj₁, hbi, hvi]
    · rw [← hi₂, ← hj₂, hli, hvi]
  have hc : 0 ≤ log 6 + 2*b₀ := add_nonneg (log_nonneg (by norm_num)) (by positivity)
  have he := collision_sum_bound s.attach f (fun i => w i.val.1) _ hN hc hu (by
    intro i _
    obtain ⟨hiq, hiv, hi₁, _⟩ := hf i
    exact (hw i.val i.property).pays (hown i.val i.property).1 (f i) hiq hiv hi₁)
  simpa only [Finset.sum_attach s (fun i => w i.1)] using he

#print axioms AtSlot.coefficient
#print axioms LossLabel.band
#print axioms make_hit
#print axioms SupplementBound.numerator
#print axioms SupplementBound.active
#print axioms SupplementBound.pays
#print axioms removed_marker_sum

end Erdos635.Collision
