import Mathlib.Analysis.Complex.Basic
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A common dyadic layer for signed pairings

Filter by a joint energy threshold before selecting a layer of the real
pairing. The same set controls the score, phase, both magnitudes and
cardinality. Neither coordinate sequence needs its own dyadic grid.

Copyright (c) 2026 ZanyDReam, Apache-2.0. OpenAI Codex assisted.
-/

namespace GoldbachCircleToolkit.DyadicPairing

open Finset ComplexConjugate

variable {ι : Type*}

/-- A single dyadic grid for the positive real part. -/
theorem cover {x ε : ℝ} {J : ℕ} (h : ε < x) (hu : x ≤ ε * 2^J) :
    ∃ j ∈ range J, ε * 2^j < x ∧ x ≤ 2 * (ε * 2^j) := by
  induction J with
  | zero => simp at hu; exact (h.not_ge hu).elim
  | succ J ih =>
    by_cases ht : x ≤ ε * 2^J
    · obtain ⟨j,hj,hx⟩ := ih ht
      exact ⟨j, mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hj)), hx⟩
    · refine ⟨J, mem_range.mpr (Nat.lt_succ_self _), lt_of_not_ge ht, ?_⟩
      rw [pow_succ] at hu
      linarith

/-- One interval carries more than the requested mass. -/
theorem bucket (s : Finset ι) (p : ι → ℝ) {ε m : ℝ} {J : ℕ}
    (hc : ∀ i ∈ s, ε < p i ∧ p i ≤ ε * 2^J)
    (hs : J * m < ∑ i ∈ s, p i) :
    ∃ j ∈ range J, ∃ t ⊆ s, m < ∑ i ∈ t, p i ∧
      ∀ i ∈ t, ε * 2^j < p i ∧ p i ≤ 2 * (ε * 2^j) := by
  classical
  have hh : ∀ i, ∃ j : ℕ, i ∈ s →
      j ∈ range J ∧ ε * 2^j < p i ∧ p i ≤ 2 * (ε * 2^j) := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨j,hj⟩ := cover (hc i hi).1 (hc i hi).2
      exact ⟨j, fun _ => hj⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose f hf using hh
  obtain ⟨j,hj,hm⟩ := exists_lt_sum_fiber_of_maps_to_of_nsmul_lt_sum
    (s := s) (t := range J) (f := f) (w := p) (b := m)
    (fun i hi => (hf i hi).1) (by simpa [nsmul_eq_mul] using hs)
  refine ⟨j,hj,_,filter_subset _ _,hm,?_⟩
  intro i hi
  obtain ⟨his,he⟩ := mem_filter.mp hi
  rw [← he]
  exact (hf i his).2

/-- Charge small or poorly aligned scores against a single energy budget. -/
theorem trim (s : Finset ι) (p a c : ι → ℝ) {ε τ m A B : ℝ} {J : ℕ}
    (hε : 0 ≤ ε) (hτ : 0 ≤ τ)
    (ha : ∑ i ∈ s, a i ^ 2 ≤ A) (hc : ∑ i ∈ s, c i ^ 2 ≤ B)
    (hs : s.card * ε + τ * (A+B) + J * m < ∑ i ∈ s, p i) :
    J * m < ∑ i ∈ s with ε + τ * (a i ^ 2 + c i ^ 2) < p i, p i := by
  let d := fun i => ε + τ * (a i ^ 2 + c i ^ 2)
  have hd : ∑ i ∈ s, d i ≤ s.card * ε + τ * (A+B) := by
    simp only [d, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add ha hc) hτ)
  have ht : ∑ i ∈ s, p i ≤ ∑ i ∈ s, (d i + if d i < p i then p i else 0) := by
    refine sum_le_sum fun i _ => ?_
    split
    · exact le_add_of_nonneg_left (by unfold d; positivity)
    · simpa using (show ¬d i < p i by assumption)
  rw [sum_add_distrib] at ht
  rw [sum_filter]
  change J * m < ∑ i ∈ s, if d i < p i then p i else 0
  linarith

/-- A surviving score forces both magnitudes and a normalized angle bound. -/
theorem compare {a c p τ : ℝ} (ht : 0 < τ) (hp : τ * (a^2 + c^2) < p)
    (hu : p ≤ a*c) :
    τ * p < a^2 ∧ τ * p < c^2 ∧ 2 * τ * (a*c) < p := by
  have hpos : 0 < p := lt_of_le_of_lt (by positivity) hp
  have hq : p^2 ≤ (a*c)^2 := pow_le_pow_left₀ hpos.le hu 2
  have aux (x y : ℝ) (h : τ * (x^2 + y^2) < p) (hq' : p^2 ≤ (x*y)^2) :
      τ * p < x^2 := by
    have hx : 0 < x^2 := by
      by_contra! hn
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg y)]
    apply lt_of_mul_lt_mul_right _ hpos.le
    have hy : τ * y^2 < p := by nlinarith [mul_nonneg ht.le (sq_nonneg x)]
    nlinarith [mul_le_mul_of_nonneg_left hq' ht.le, mul_lt_mul_of_pos_right hy hx]
  exact ⟨aux a c hp hq, aux c a (by rwa [add_comm]) (by rwa [mul_comm c]),
    lt_of_le_of_lt (by
      rw [show 2 * τ * (a*c) = τ * (2*(a*c)) by ring]
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (a-c)]) ht.le) hp⟩

/-- Turn a pointwise lower bound into a cardinality limit via an ℓ¹ cap. -/
theorem card_upper (t : Finset ι) (c : ι → ℝ) {d V : ℝ} (ht : t.Nonempty)
    (hc : ∀ i ∈ t, 0 ≤ c i)
    (hl : ∀ i ∈ t, d < 2 * t.card * c i ^ 2)
    (hv : ∑ i ∈ t, c i ≤ V) : t.card * d < 2 * V^2 := by
  obtain ⟨i,hi,hmin⟩ := exists_min_image t c ht
  have h : (t.card : ℝ) * c i ≤ V := by
    simpa only [nsmul_eq_mul] using (card_nsmul_le_sum t c (c i) hmin).trans hv
  have hsq := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (hc i hi)) h 2
  have hn : (0 : ℝ) < t.card := by exact_mod_cast card_pos.mpr ht
  nlinarith only [hsq, mul_lt_mul_of_pos_left (hl i hi) hn]

/-- The mass and both amplitudes are controlled at each selected index,
with a single factor J spent in the input. A,B are energies, U,V are
the sup norm and the l1 norm of the second input (or upper bounds). -/
theorem select (s : Finset ι) (p a c : ι → ℝ) {ε τ m A B U V : ℝ} {J : ℕ}
    (hε : 0 ≤ ε) (hτ : 0 < τ) (hm : 0 < m) (hcap : A+B ≤ 2*(ε * 2^J))
    (hp : ∀ i ∈ s, p i ≤ a i * c i)
    (ha : ∑ i ∈ s, a i ^ 2 ≤ A) (hc : ∑ i ∈ s, c i ^ 2 ≤ B)
    (hu : ∀ i ∈ s, 0 ≤ c i ∧ c i ≤ U) (hv : ∑ i ∈ s, c i ≤ V)
    (hs : s.card * ε + τ * (A+B) + J * m < ∑ i ∈ s, p i) :
    ∃ j ∈ range J, ∃ t ⊆ s, t.Nonempty ∧ t.card ≤ s.card ∧
      m < ∑ i ∈ t, p i ∧ τ*m < 2*t.card*U^2 ∧ (t.card : ℝ)*(τ*m) < 2*V^2 ∧
      ∀ i ∈ t, ε * 2^j < p i ∧ p i ≤ 2 * (ε * 2^j) ∧
        2 * τ * (a i * c i) < p i ∧ m < 2*t.card*p i ∧
        τ*m < 2*t.card*a i^2 ∧ τ*m < 2*t.card*c i^2 ∧
        τ*t.card*a i^2 < A+B ∧ τ*t.card*c i^2 < A+B := by
  let g := s.filter fun i => ε + τ * (a i ^ 2 + c i ^ 2) < p i
  have hg : g ⊆ s := filter_subset _ _
  have hh : ∀ i ∈ g, ε < p i ∧ p i ≤ ε * 2^J := by
    intro i hi
    have h := (mem_filter.mp hi).2
    have hai := (single_le_sum (f := fun k => a k ^ 2)
      (fun k _ => sq_nonneg _) (hg hi)).trans ha
    have hci := (single_le_sum (f := fun k => c k ^ 2)
      (fun k _ => sq_nonneg _) (hg hi)).trans hc
    exact ⟨lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) h,
      by nlinarith [hp i (hg hi), sq_nonneg (a i - c i)]⟩
  obtain ⟨j,hj,t,ht,hw,hd⟩ := bucket g p hh (trim s p a c hε hτ.le ha hc hs)
  have hts : t ⊆ s := Subset.trans ht hg
  have hn : t.Nonempty := by
    by_contra! he
    simp [he] at hw
    exact hm.not_ge hw.le
  have hr : (0 : ℝ) < t.card := by exact_mod_cast card_pos.mpr hn
  have hsum : 2 * (∑ k ∈ t, p k) ≤ A+B := by
    have hta := (sum_le_sum_of_subset_of_nonneg (f := fun k => a k ^ 2)
      hts (fun k _ _ => sq_nonneg _)).trans ha
    have htc := (sum_le_sum_of_subset_of_nonneg (f := fun k => c k ^ 2)
      hts (fun k _ _ => sq_nonneg _)).trans hc
    rw [mul_sum]
    refine le_trans ?_ (add_le_add hta htc)
    rw [← sum_add_distrib]
    exact sum_le_sum fun k hk => by nlinarith only [hp k (hts hk), sq_nonneg (a k - c k)]
  have point : ∀ i ∈ t, 2 * τ * (a i * c i) < p i ∧ m < 2*t.card*p i ∧
        τ*m < 2*t.card*a i^2 ∧ τ*m < 2*t.card*c i^2 ∧
        τ*t.card*a i^2 < A+B ∧ τ*t.card*c i^2 < A+B := by
    intro i hi
    have hgood : τ * (a i ^ 2 + c i ^ 2) < p i :=
      lt_of_le_of_lt (le_add_of_nonneg_left hε) (mem_filter.mp (ht hi)).2
    obtain ⟨hla,hlc,hphase⟩ := compare hτ hgood (hp i (hts hi))
    have hlow : m < 2*t.card*p i := by
      have h := sum_le_card_nsmul t p (2*p i) (fun k hk => by
        linarith only [(hd k hk).2, (hd i hi).1])
      rw [nsmul_eq_mul] at h
      linarith only [hw,h]
    have htop : (t.card : ℝ) * p i ≤ A+B := by
      have h := card_nsmul_le_sum t (fun k => 2*p k) (p i) (fun k hk => by
        linarith only [(hd i hi).2, (hd k hk).1])
      rw [nsmul_eq_mul, ← mul_sum] at h
      exact h.trans hsum
    have htop' := mul_lt_mul_of_pos_left hgood hr
    have hlow' := mul_lt_mul_of_pos_left hlow hτ
    exact ⟨hphase, hlow,
      by linarith only [hlow', mul_lt_mul_of_pos_left hla hr],
      by linarith only [hlow', mul_lt_mul_of_pos_left hlc hr],
      by linarith only [htop, htop', mul_nonneg (mul_pos hτ hr).le (sq_nonneg (c i))],
      by linarith only [htop, htop', mul_nonneg (mul_pos hτ hr).le (sq_nonneg (a i))]⟩
  have hcl : ∀ i ∈ t, τ*m < 2*t.card*c i^2 := fun i hi => (point i hi).2.2.2.1
  obtain ⟨i,hi⟩ := hn
  have hui := hu i (hts hi)
  refine ⟨j,hj,t,hts,⟨i,hi⟩,card_le_card hts,hw,(hcl i hi).trans_le ?_,
    card_upper t c ⟨i,hi⟩ (fun k hk => (hu k (hts hk)).1) hcl ?_,?_⟩
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hui.1 hui.2 2) (by positivity)
  · exact (sum_le_sum_of_subset_of_nonneg hts (fun k hk _ => (hu k hk).1)).trans hv
  · exact fun k hk => ⟨(hd k hk).1,(hd k hk).2,point k hk⟩

noncomputable def pairing (a c : ℂ) : ℝ := (conj a * c).re

/-- Apply directly to Fourier coefficients. A signed sum suffices. -/
theorem select_complex (s : Finset ι) (a c : ι → ℂ) {ε τ m A B U V : ℝ} {J : ℕ}
    (hε : 0 ≤ ε) (hτ : 0 < τ) (hm : 0 < m) (hcap : A+B ≤ 2*(ε * 2^J))
    (ha : ∑ i ∈ s, ‖a i‖ ^ 2 ≤ A) (hc : ∑ i ∈ s, ‖c i‖ ^ 2 ≤ B)
    (hu : ∀ i ∈ s, ‖c i‖ ≤ U) (hv : ∑ i ∈ s, ‖c i‖ ≤ V)
    (hs : s.card * ε + τ * (A+B) + J * m < ∑ i ∈ s, pairing (a i) (c i)) :
    ∃ j ∈ range J, ∃ t ⊆ s, t.Nonempty ∧ t.card ≤ s.card ∧
      m < ∑ i ∈ t, pairing (a i) (c i) ∧
      τ*m < 2*t.card*U^2 ∧ (t.card : ℝ)*(τ*m) < 2*V^2 ∧
      ∀ i ∈ t, ε * 2^j < pairing (a i) (c i) ∧ pairing (a i) (c i) ≤ 2 * (ε * 2^j) ∧
        2 * τ * (‖a i‖ * ‖c i‖) < pairing (a i) (c i) ∧ m < 2*t.card*pairing (a i) (c i) ∧
        τ*m < 2*t.card*‖a i‖^2 ∧ τ*m < 2*t.card*‖c i‖^2 ∧
        τ*t.card*‖a i‖^2 < A+B ∧ τ*t.card*‖c i‖^2 < A+B := by
  refine select s (fun i => pairing (a i) (c i)) (fun i => ‖a i‖) (fun i => ‖c i‖)
    hε hτ hm hcap ?_ ha hc (fun i hi => ⟨norm_nonneg _,hu i hi⟩) hv hs
  intro i _
  simpa only [pairing, norm_mul, Complex.norm_conj] using Complex.re_le_norm (conj (a i) * c i)

end GoldbachCircleToolkit.DyadicPairing
