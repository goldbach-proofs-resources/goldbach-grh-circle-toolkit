/-
Copyright (c) 2026 YueNing0327. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from the contributor's own finite quadratic-offset estimates.

Use collision_cap for spaced centres and real_window_bound for perturbed
quadratic samples. These are upper bounds on ordered pairs, not existence tests.
-/
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counting near-collisions of quadratic offsets

A sample is a finite set of natural pairs (m,d) with M < m ≤ 2M and d ≤ H.
All counts are ordered and include the diagonal unless stated otherwise.

* `fixed_gap_card`: at a nonzero signed difference of squares, d + e
  identifies (d,e) and divides the absolute difference.
* `collision_cap`: for values C(m) + d² with M-spaced real centres, take
  the better of a divisor bound and a bound from bins of width M.
* `moving_norm_bound`: apply this to 2m² + u(m) + a ± d² + v(m,d).
  The error of each sample enlarges the window on both sides.
* `real_window_bound`: when H⁴ ≤ M³, give a bound linear in the
  enlarged window, rounding V + 2D just once.
* `unequal_norm_scale`: for unperturbed samples, discard all equal-value
  pairs, including those coming from distinct points.
-/

namespace GoldbachCircleToolkit.QuadraticOffsetCollision
open Finset

/-- Signed difference, so both orders of the offsets are included. -/
def gap (d e : ℕ) : ℤ := (d : ℤ)^2 - (e : ℤ)^2

theorem gap_factor (d e : ℕ) :
    gap d e = ((d : ℤ) - e) * ((d : ℤ) + e) := by
  rw [gap, sq_sub_sq, mul_comm]

theorem gap_ne_zero {d e : ℕ} (hne : d ≠ e) : gap d e ≠ 0 := by
  rw [gap_factor]
  exact mul_ne_zero (by omega) (by omega)

theorem sum_mem_divisors {d e : ℕ} {h : ℤ} (heq : gap d e = h) (hh : h ≠ 0) :
    d + e ∈ h.natAbs.divisors := by
  apply Nat.mem_divisors.mpr
  refine ⟨?_, by omega⟩
  rw [← heq, gap_factor, Int.natAbs_mul, ← Nat.cast_add, Int.natAbs_natCast]
  exact dvd_mul_left _ _

theorem gap_sum_injective {d e a b : ℕ}
    (hg : gap d e = gap a b) (hs : d + e = a + b) : d = a ∧ e = b := by
  by_cases hz : d + e = 0
  · omega
  rw [gap_factor, gap_factor, ← Nat.cast_add, ← Nat.cast_add, ← hs] at hg
  have hdiff := mul_right_cancel₀ (show ((d + e : ℕ) : ℤ) ≠ 0 by omega) hg
  omega

/-- For fixed nonzero signed difference the sum is an injective divisor code. -/
theorem fixed_gap_card (S : Finset (ℕ × ℕ)) (h : ℤ) (hh : h ≠ 0) :
    (S.filter (fun p => gap p.1 p.2 = h)).card ≤ h.natAbs.divisors.card := by
  apply card_le_card_of_injOn (fun p => p.1 + p.2)
  · intro p hp
    exact sum_mem_divisors (mem_filter.mp hp).2 hh
  · intro p hp q hq heq
    have H := gap_sum_injective ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) heq
    exact Prod.ext H.1 H.2

abbrev Point := ℕ × ℕ
abbrev Pair := Point × Point

/-- Maximum divisor count up to H². This equals `maxDivisor (H^2)` in
`Gap2DCubicCountingKit` and `HyperbolicMajorArcBourgainKit` since zero has no divisors. -/
def tauMax (H : ℕ) : ℕ := (range (H^2 + 1)).sup (fun n => n.divisors.card)

theorem gap_divisors_le {d e H : ℕ} (hd : d ≤ H) (he : e ≤ H) :
    (gap d e).natAbs.divisors.card ≤ tauMax H := by
  have hx : (d : ℤ)^2 ≤ (↑(H^2 : ℕ) : ℤ) := by
    exact_mod_cast Nat.pow_le_pow_left hd 2
  have hy : (e : ℤ)^2 ≤ (↑(H^2 : ℕ) : ℤ) := by
    exact_mod_cast Nat.pow_le_pow_left he 2
  have hx0 := sq_nonneg (d : ℤ)
  have hy0 := sq_nonneg (e : ℤ)
  have hm : (gap d e).natAbs ∈ range (H^2+1) := by
    rw [mem_range]
    unfold gap
    omega
  exact Finset.le_sup (f := fun n : ℕ => n.divisors.card) hm

noncomputable section

def val (C : ℕ → ℝ) (p : Point) : ℝ := C p.1 + (p.2 : ℝ)^2

/-- Ordered pairs within the closed window, including the diagonal. -/
def collisions (S : Finset Point) (F : Point → ℝ) (V : ℕ) : Finset Pair :=
  (S ×ˢ S).filter (fun t => |F t.1 - F t.2| ≤ (V : ℝ))

/-- Store the first centre index, the index shift and the floored value difference. -/
def code (C : ℕ → ℝ) (p : Pair) : ℕ × ℤ × ℤ :=
  (p.1.1, (p.2.1 : ℤ) - p.1.1, ⌊val C p.1 - val C p.2⌋)

theorem code_gap (C : ℕ → ℝ) (p : Pair) :
    (code C p).2.2 = ⌊C p.1.1 - C p.2.1⌋ + gap p.1.2 p.2.2 := by
  change ⌊val C p.1 - val C p.2⌋ = _
  rw [← Int.floor_add_intCast]
  congr 1
  unfold val gap
  push_cast
  ring

theorem fiber_bound (C : ℕ → ℝ) (H : ℕ) (T : Finset Pair)
    (hT : ∀ p ∈ T, p.1.2 ≤ H ∧ p.2.2 ≤ H ∧ p.1.2 ≠ p.2.2)
    (b : ℕ × ℤ × ℤ) :
    (T.filter (fun p => code C p = b)).card ≤ tauMax H := by
  let U := T.filter (fun p => code C p = b)
  change U.card ≤ _
  by_cases h : U.Nonempty
  · obtain ⟨a, ha⟩ := h
    have hi (p : Pair) (hp : p ∈ U) :
        p.1.1 = a.1.1 ∧ p.2.1 = a.2.1 ∧ gap p.1.2 p.2.2 = gap a.1.2 a.2.2 := by
      have hc : code C p = code C a :=
        (mem_filter.mp hp).2.trans (mem_filter.mp ha).2.symm
      have h1 : p.1.1 = a.1.1 := congrArg (fun z : ℕ × ℤ × ℤ => z.1) hc
      have h2 : (p.2.1 : ℤ) - p.1.1 = (a.2.1 : ℤ) - a.1.1 :=
        congrArg (fun z => z.2.1) hc
      have h3 : p.2.1 = a.2.1 := by omega
      have h4 : (code C p).2.2 = (code C a).2.2 := congrArg (fun z => z.2.2) hc
      rw [code_gap, code_gap, h1, h3] at h4
      exact ⟨h1, h3, add_left_cancel h4⟩
    obtain ⟨hd, he, hn⟩ := hT a (mem_filter.mp ha).1
    apply le_trans _ (gap_divisors_le hd he)
    apply card_le_card_of_injOn (fun p : Pair => p.1.2 + p.2.2)
    · intro p hp
      exact sum_mem_divisors (hi p hp).2.2 (gap_ne_zero hn)
    · intro p hp q hq heq
      obtain ⟨hp1, hp2, hpg⟩ := hi p hp
      obtain ⟨hq1, hq2, hqg⟩ := hi q hq
      obtain ⟨hd1, hd2⟩ := gap_sum_injective (hpg.trans hqg.symm) heq
      exact Prod.ext (Prod.ext (hp1.trans hq1.symm) hd1) (Prod.ext (hp2.trans hq2.symm) hd2)
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

/-- Sample box: the centre index runs over (M,2M] and the offset over [0,H]. -/
def Inside (S : Finset Point) (M H : ℕ) : Prop :=
  ∀ p ∈ S, M < p.1 ∧ p.1 ≤ 2*M ∧ p.2 ≤ H

/-- Distance between centres dominates M times the index distance above M. -/
def Spaced (C : ℕ → ℝ) (M : ℕ) : Prop :=
  ∀ m n : ℕ, M < m → M < n →
    (M : ℝ) * |(n : ℝ) - m| ≤ |C m - C n|

def radius (r : ℕ) := Icc (-(r : ℤ)) (r : ℤ)

-- For the public interval count, see `E4IntegralCollision.card_Icc_neg`.
private theorem card_radius (r : ℕ) : (radius r).card = 2*r+1 := by
  rw [radius, Int.card_Icc]
  omega

theorem floor_mem_radius {x : ℝ} {r : ℕ} (hx : |x| ≤ (r : ℝ)) :
    ⌊x⌋ ∈ radius r := by
  rw [radius, mem_Icc]
  obtain ⟨h1,h2⟩ := abs_le.mp hx
  constructor
  · rw [← Int.floor_intCast (R := ℝ) (-(r : ℤ))]
    apply Int.floor_mono
    simpa using h1
  · simpa using Int.floor_mono h2

theorem center_covered {C : ℕ → ℝ} {M m n r : ℕ} (hC : Spaced C M)
    (hm : M < m) (hn : M < n)
    (h : |C m - C n| < (M : ℝ) * ((r : ℝ) + 1)) :
    (n : ℤ) - m ∈ radius r := by
  have h1 := lt_of_le_of_lt (hC m n hm hn) h
  have h2 : |(n : ℝ) - m| < (r : ℝ) + 1 :=
    lt_of_mul_lt_mul_left h1 (Nat.cast_nonneg M)
  have h3 : |(n : ℤ) - m| < (r : ℤ) + 1 := by exact_mod_cast h2
  rw [radius, mem_Icc]
  obtain ⟨h4,h5⟩ := abs_lt.mp h3
  omega

theorem off_bound {S : Finset Point} {C : ℕ → ℝ} {M H V R : ℕ}
    (hS : Inside S M H) (hC : Spaced C M) (hr : V + H^2 < M*(R+1)) :
    ((collisions S (val C) V).filter (fun p => p.1.2 ≠ p.2.2)).card ≤
      tauMax H * (M * ((2*R+1)*(2*V+1))) := by
  let T := (collisions S (val C) V).filter (fun p => p.1.2 ≠ p.2.2)
  let U := Ioc M (2*M) ×ˢ (radius R ×ˢ radius V)
  have hT (p : Pair) (hp : p ∈ T) :
      (M < p.1.1 ∧ p.1.1 ≤ 2*M ∧ p.1.2 ≤ H) ∧
      (M < p.2.1 ∧ p.2.1 ≤ 2*M ∧ p.2.2 ≤ H) ∧
      |val C p.1 - val C p.2| ≤ (V : ℝ) ∧ p.1.2 ≠ p.2.2 := by
    obtain ⟨ha,hb⟩ := mem_filter.mp hp
    obtain ⟨hc,hd⟩ := mem_filter.mp ha
    obtain ⟨he,hf⟩ := mem_product.mp hc
    exact ⟨hS p.1 he, hS p.2 hf, hd, hb⟩
  have hm (p : Pair) (hp : p ∈ T) : code C p ∈ U := by
    obtain ⟨⟨h1,h2,h3⟩,⟨h4,_,h5⟩,h6,_⟩ := hT p hp
    refine mem_product.mpr ⟨mem_Ioc.mpr ⟨h1,h2⟩,
      mem_product.mpr ⟨center_covered hC h1 h4 ?_, floor_mem_radius h6⟩⟩
    have hr' : (V : ℝ) + (H : ℝ)^2 < (M : ℝ)*((R : ℝ)+1) := by exact_mod_cast hr
    have hd : (p.1.2 : ℝ)^2 ≤ (H : ℝ)^2 := by exact_mod_cast Nat.pow_le_pow_left h3 2
    have he : (p.2.2 : ℝ)^2 ≤ (H : ℝ)^2 := by exact_mod_cast Nat.pow_le_pow_left h5 2
    unfold val at h6
    obtain ⟨hl,hu⟩ := abs_le.mp h6
    rw [abs_lt]
    constructor <;> linarith [sq_nonneg (p.1.2 : ℝ), sq_nonneg (p.2.2 : ℝ)]
  have hc : U.card = M * ((2*R+1)*(2*V+1)) := by
    simp only [U, card_product, Nat.card_Ioc, card_radius, show 2*M-M = M by omega]
  rw [← hc]
  apply card_le_mul_card_image_of_maps_to hm
  intro b _
  apply fiber_bound
  intro p hp
  have h := hT p hp
  exact ⟨h.1.2.2,h.2.1.2.2,h.2.2.2⟩

theorem same_offset_bound {S : Finset Point} {C : ℕ → ℝ} {M H V R : ℕ}
    (hS : Inside S M H) (hC : Spaced C M) (hr : V < M*(R+1)) :
    ((collisions S (val C) V).filter (fun p => ¬ p.1.2 ≠ p.2.2)).card ≤
      S.card * (2*R+1) := by
  rw [← card_radius, ← card_product]
  apply card_le_card_of_injOn (fun p : Pair => (p.1, (p.2.1 : ℤ) - p.1.1))
  · intro p hp
    obtain ⟨hp1,hp2⟩ := mem_filter.mp hp
    obtain ⟨ht,hv⟩ := mem_filter.mp hp1
    obtain ⟨ha,hb⟩ := mem_product.mp ht
    have heq : p.1.2 = p.2.2 := not_not.mp hp2
    refine mem_product.mpr ⟨ha,center_covered hC (hS _ ha).1 (hS _ hb).1 ?_⟩
    have hr' : (V : ℝ) < (M : ℝ)*((R : ℝ)+1) := by exact_mod_cast hr
    unfold val at hv
    rw [heq, add_sub_add_right_eq_sub] at hv
    exact lt_of_le_of_lt hv hr'
  · intro p hp q hq heq
    obtain ⟨h1,h2⟩ := Prod.mk.inj heq
    have hp' : p.1.2 = p.2.2 := not_not.mp (mem_filter.mp hp).2
    have hq' : q.1.2 = q.2.2 := not_not.mp (mem_filter.mp hq).2
    have h3 : p.2.1 = q.2.1 := by rw [h1] at h2; omega
    exact Prod.ext h1 (Prod.ext h3 (by rw [← hp', ← hq', h1]))

/-- Explicit bound for every finite sample, including the true diagonal. -/
def budget (B M H V : ℕ) : ℕ :=
  B * (2*(V/M)+1) +
  tauMax H * (M * ((2*((V+H^2)/M)+1)*(2*V+1)))

theorem collision_bound {S : Finset Point} {C : ℕ → ℝ} {M H : ℕ}
    (hM : 0 < M) (hS : Inside S M H) (hC : Spaced C M) (V : ℕ) :
    (collisions S (val C) V).card ≤ budget S.card M H V := by
  rw [← card_filter_add_card_filter_not (fun p : Pair => p.1.2 ≠ p.2.2), add_comm]
  exact Nat.add_le_add (same_offset_bound hS hC (Nat.lt_mul_div_succ V hM))
    (off_bound hS hC (Nat.lt_mul_div_succ (V+H^2) hM))

def center (u : ℕ → ℝ) (a : ℝ) (m : ℕ) : ℝ := 2*(m : ℝ)^2 + u m + a

private theorem center_lower {M m n : ℕ} {u : ℕ → ℝ} (hu : ∀ i, |u i| ≤ (M : ℝ))
    (a : ℝ) (hm : M < m) (h : m ≤ n) :
    (M : ℝ) * |(n : ℝ) - m| ≤ |center u a m - center u a n| := by
  rcases h.eq_or_lt with h | h
  · subst n
    simp
  have hmn : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
  have hMm : (M : ℝ) < m := by exact_mod_cast hm
  rw [abs_of_nonneg (show (0:ℝ) ≤ n-m by linarith)]
  apply le_trans _ (neg_le_abs _)
  unfold center
  have h0 := (abs_le.mp (hu n)).1
  have h1 := (abs_le.mp (hu m)).2
  have h2 := mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ n-m by linarith) (Nat.cast_nonneg (α := ℝ) M)
  have h3 := mul_le_mul_of_nonneg_right (show (2:ℝ)*M ≤ n+m by linarith)
      (show (0:ℝ) ≤ n-m by linarith)
  nlinarith [Nat.cast_nonneg (α := ℝ) M]

theorem spaced_centers {M : ℕ} {u : ℕ → ℝ} (hu : ∀ i, |u i| ≤ (M : ℝ))
    (a : ℝ) : Spaced (center u a) M := by
  intro m n hm hn
  rcases le_total m n with h | h
  · exact center_lower hu a hm h
  · rw [abs_sub_comm, abs_sub_comm (center u a m)]
    exact center_lower hu a hn h

theorem spaced_neg {C : ℕ → ℝ} {M : ℕ} (h : Spaced C M) :
    Spaced (fun n => -C n) M := by
  intro m n hm hn
  dsimp
  rw [neg_sub_neg, abs_sub_comm (C n)]
  exact h m n hm hn

/-- Group very long windows by a bin of width M. -/
theorem broad_bound {S : Finset Point} {C : ℕ → ℝ} {M H : ℕ}
    (hM : 0 < M) (hS : Inside S M H) (hC : Spaced C M) (V : ℕ) :
    (collisions S (val C) V).card ≤
      S.card * ((H+1)*(2*(V/M+1)+1)) := by
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  let z (t : Pair) := (val C t.1 - val C t.2) / (M : ℝ)
  let U := S ×ˢ (range (H+1) ×ˢ radius (V/M+1))
  have hu : U.card = S.card * ((H+1)*(2*(V/M+1)+1)) := by
    simp only [U, card_product, card_range, card_radius]
  rw [← hu]
  apply card_le_card_of_injOn (fun t : Pair => (t.1, t.2.2, ⌊z t⌋))
  · intro t ht
    obtain ⟨ht,hv⟩ := mem_filter.mp ht
    obtain ⟨ha,hb⟩ := mem_product.mp ht
    refine mem_product.mpr ⟨ha,mem_product.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le (hS _ hb).2.2),floor_mem_radius ?_⟩⟩
    have hc : (V : ℝ) < (M : ℝ)*(↑(V/M+1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_mul_div_succ V hM
    unfold z
    rw [abs_div, abs_of_pos hM', div_le_iff₀ hM', mul_comm]
    exact hv.trans hc.le
  · intro p hp q hq heq
    obtain ⟨h1,he⟩ := Prod.mk.inj heq
    obtain ⟨h2,hz⟩ := Prod.mk.inj he
    have hf1 := Int.floor_le (z p)
    have hf2 := Int.lt_floor_add_one (z p)
    rw [hz] at hf1 hf2
    have hdiff : |z p - z q| < 1 := by
      rw [abs_lt]
      constructor <;> linarith [Int.floor_le (z q), Int.lt_floor_add_one (z q)]
    have hp' := hS _ (mem_product.mp (mem_filter.mp hp).1).2
    have hq' := hS _ (mem_product.mp (mem_filter.mp hq).1).2
    have hid : z p - z q = (C q.2.1 - C p.2.1)/(M : ℝ) := by
      unfold z val
      rw [h1,h2,← sub_div]
      ring
    rw [hid, abs_div, abs_of_pos hM', div_lt_iff₀ hM', one_mul] at hdiff
    have ht := center_covered (r := 0) hC hq'.1 hp'.1 (by simpa using hdiff)
    rw [radius, mem_Icc] at ht
    exact Prod.ext h1 (Prod.ext (by omega) h2)

/-- One finite bound handles both the narrow and the broad ranges. -/
def cap (B M H V : ℕ) :=
  min (budget B M H V) (B * ((H+1)*(2*(V/M+1)+1)))

theorem collision_cap {S : Finset Point} {C : ℕ → ℝ} {M H : ℕ}
    (hM : 0 < M) (hS : Inside S M H) (hC : Spaced C M) (V : ℕ) :
    (collisions S (val C) V).card ≤ cap S.card M H V :=
  le_min (collision_bound hM hS hC V) (broad_bound hM hS hC V)

/-- A different real displacement is allowed at every sample. -/
theorem enlarge_window {S : Finset Point} {F v : Point → ℝ} {D : ℕ}
    (hv : ∀ p ∈ S, |v p| ≤ (D : ℝ)) (V : ℕ) :
    collisions S (fun p => F p + v p) V ⊆ collisions S F (V+2*D) := by
  intro p hp
  obtain ⟨hm,hw⟩ := mem_filter.mp hp
  obtain ⟨h1,h2⟩ := mem_product.mp hm
  refine mem_filter.mpr ⟨hm,?_⟩
  have hx := abs_le.mp (hv _ h1)
  have hy := abs_le.mp (hv _ h2)
  have hz := abs_le.mp hw
  dsimp at hz
  rw [abs_le]
  push_cast
  constructor <;> linarith

/-- Both signs and bounded real perturbations, without a restriction on H. -/
theorem moving_norm_bound {S : Finset Point} {M H D : ℕ}
    (hM : 0 < M) (hS : Inside S M H)
    {u : ℕ → ℝ} (hu : ∀ m, |u m| ≤ (M : ℝ))
    {v : Point → ℝ} (hv : ∀ p ∈ S, |v p| ≤ (D : ℝ))
    (a σ : ℝ) (hs : σ = 1 ∨ σ = -1) (V : ℕ) :
    (collisions S (fun p => 2*(p.1 : ℝ)^2 + u p.1 + a + σ*(p.2 : ℝ)^2 + v p)
      V).card ≤ cap S.card M H (V+2*D) := by
  apply le_trans (card_le_card (enlarge_window
    (F := fun p => center u a p.1 + σ*(p.2 : ℝ)^2) hv V))
  rcases hs with rfl | rfl
  · simp only [one_mul]
    exact collision_cap hM hS (spaced_centers hu a) _
  · let C (m : ℕ) := -center u a m
    have heq : collisions S (fun p => center u a p.1 + -1*(p.2 : ℝ)^2) (V+2*D) =
        collisions S (val C) (V+2*D) := by
      ext p
      unfold collisions
      rw [mem_filter, mem_filter]
      dsimp only [val,C]
      rw [abs_sub_comm (center u a p.1.1 + -1*(p.1.2 : ℝ)^2)]
      have hi : center u a p.2.1 + -1*(p.2.2 : ℝ)^2 - (center u a p.1.1 + -1*(p.1.2 : ℝ)^2) =
          -center u a p.1.1 + (p.1.2 : ℝ)^2 - (-center u a p.2.1 + (p.2.2 : ℝ)^2) := by ring
      rw [hi]
    rw [heq]
    exact collision_cap hM hS (spaced_neg (spaced_centers hu a)) _

/-- Unperturbed quadratic samples for arbitrary offset length H. -/
theorem short_norm_bound {S : Finset Point} {M H : ℕ}
    (hM : 0 < M) (hS : Inside S M H)
    (σ : ℝ) (hs : σ = 1 ∨ σ = -1) (V : ℕ) :
    (collisions S (fun p => 2*(p.1 : ℝ)^2 + σ*(p.2 : ℝ)^2) V).card ≤
      cap S.card M H V := by
  simpa using moving_norm_bound hM hS (u := fun _ => 0) (by simp)
    (v := fun _ => 0) (D := 0) (by simp) 0 σ hs V

theorem sample_size {S : Finset Point} {M H : ℕ} (hS : Inside S M H) :
    S.card ≤ M*(H+1) := by
  have h : S ⊆ (Ioc M (2*M) ×ˢ range (H+1)) := by
    intro p hp
    obtain ⟨h₁,h₂,h₃⟩ := hS p hp
    exact mem_product.mpr ⟨mem_Ioc.mpr ⟨h₁,h₂⟩, mem_range.mpr (Nat.lt_succ_of_le h₃)⟩
  simpa only [card_product, Nat.card_Ioc, card_range, show 2*M-M = M by omega] using card_le_card h

theorem cap_linear {B M H : ℕ} (hM : 0 < M) (hB : B ≤ M*(H+1)) (V : ℕ) :
    cap B M H V ≤ B + 10 * (tauMax H + 1) * (M + H^2) * (V+1) := by
  rcases lt_or_ge V M with h | h
  · apply le_trans (min_le_left _ _)
    unfold budget
    rw [Nat.div_eq_of_lt h, mul_zero, zero_add, mul_one]
    apply Nat.add_le_add_left
    have hc : M * (2*((V+H^2)/M)+1) ≤ 3*(M+H^2) := by
      have hq := Nat.mul_div_le (V+H^2) M
      nlinarith
    calc
      _ = tauMax H * (M * (2*((V+H^2)/M)+1)) * (2*V+1) := by ring
      _ ≤ (tauMax H + 1) * (3*(M+H^2)) * (2*(V+1)) :=
        Nat.mul_le_mul (Nat.mul_le_mul (by omega) hc) (by omega)
      _ = 6 * (tauMax H+1) * (M+H^2) * (V+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
  · apply le_trans (min_le_right _ _)
    have hc : M * (2*(V/M+1)+1) ≤ 5*(V+1) := by
      have hq := Nat.mul_div_le V M
      nlinarith
    have hh : (H+1)^2 ≤ 2*(M+H^2) := by nlinarith [sq_nonneg ((H : ℤ)-1)]
    calc
      _ ≤ (M*(H+1)) * ((H+1)*(2*(V/M+1)+1)) := Nat.mul_le_mul_right _ hB
      _ = (H+1)^2 * (M * (2*(V/M+1)+1)) := by ring
      _ ≤ (2*(M+H^2)) * (5*(V+1)) := Nat.mul_le_mul hh hc
      _ = 10 * 1 * (M+H^2) * (V+1) := by ring
      _ ≤ 10 * (tauMax H+1) * (M+H^2) * (V+1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
      _ ≤ _ := Nat.le_add_left _ _

/-- H^4 ≤ M^3 is the integer formulation of the offset length restriction. -/
theorem cap_scale {S : Finset Point} {M H : ℕ}
    (hM : 0 < M) (hS : Inside S M H) (hH : H^4 ≤ M^3) (V : ℕ) :
    cap S.card M H V ≤ S.card + 20 * (tauMax H + 1) * (M^3).sqrt * (V+1) := by
  have hm : M ≤ (M^3).sqrt := by
    apply Nat.le_sqrt'.mpr
    calc
      _ = M^2 * 1 := by ring
      _ ≤ M^2 * M := Nat.mul_le_mul_left _ hM
      _ = _ := by ring
  have hh : H^2 ≤ (M^3).sqrt := Nat.le_sqrt'.mpr (by rw [← pow_mul]; exact hH)
  apply le_trans (cap_linear hM (sample_size hS) V)
  apply Nat.add_le_add_left
  calc
    _ ≤ 10 * (tauMax H+1) * (2*(M^3).sqrt) * (V+1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    _ = _ := by ring

/-- The perturbed collision estimate on the M^(3/2) scale, with explicit constants. -/
theorem moving_norm_scale {S : Finset Point} {M H D : ℕ}
    (hM : 0 < M) (hS : Inside S M H) (hH : H^4 ≤ M^3)
    {u : ℕ → ℝ} (hu : ∀ m, |u m| ≤ (M : ℝ))
    {v : Point → ℝ} (hv : ∀ p ∈ S, |v p| ≤ (D : ℝ))
    (a σ : ℝ) (hs : σ = 1 ∨ σ = -1) (V : ℕ) :
    (collisions S (fun p => 2*(p.1 : ℝ)^2 + u p.1 + a + σ*(p.2 : ℝ)^2 + v p)
      V).card ≤ S.card + 20 * (tauMax H+1) * (M^3).sqrt * (V+2*D+1) :=
  (moving_norm_bound hM hS hu hv a σ hs V).trans (cap_scale hM hS hH _)

/-- Every point contributes to the equal-value diagonal, even if values repeat. -/
theorem equal_value_diagonal (S : Finset Point) (F : Point → ℝ) (V : ℕ) :
    S.card ≤ ((collisions S F V).filter (fun p => F p.1 = F p.2)).card := by
  apply card_le_card_of_injOn (fun p : Point => (p,p))
  · intro p hp
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hp,hp⟩, by simp⟩,rfl⟩
  · intro p _ q _ h
    exact (Prod.mk.inj h).1

def normValue (σ : ℝ) (p : Point) : ℝ := 2*(p.1 : ℝ)^2 + σ*(p.2 : ℝ)^2

theorem short_norm_scale {S : Finset Point} {M H : ℕ}
    (hM : 0 < M) (hS : Inside S M H) (hH : H^4 ≤ M^3)
    (σ : ℝ) (hs : σ = 1 ∨ σ = -1) (V : ℕ) :
    (collisions S (normValue σ) V).card ≤
      S.card + 20 * (tauMax H+1) * (M^3).sqrt * (V+1) :=
  (short_norm_bound hM hS σ hs V).trans (cap_scale hM hS hH V)

/-- Count only pairs with distinct values, even when the window width is zero. -/
theorem unequal_norm_scale {S : Finset Point} {M H : ℕ}
    (hM : 0 < M) (hS : Inside S M H) (hH : H^4 ≤ M^3)
    (σ : ℝ) (hs : σ = 1 ∨ σ = -1) (V : ℕ) :
    ((collisions S (normValue σ) V).filter
      (fun p => normValue σ p.1 ≠ normValue σ p.2)).card ≤
      40 * (tauMax H+1) * (M^3).sqrt * V := by
  by_cases hv : V = 0
  · subst V
    apply le_trans (le_of_eq (Finset.card_eq_zero.mpr ?_)) (Nat.zero_le _)
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hp,hne⟩ := mem_filter.mp hp
    have h := (mem_filter.mp hp).2
    exact hne (by simpa [abs_nonpos_iff, sub_eq_zero] using h)
  · have hsum := card_filter_add_card_filter_not
      (s := collisions S (normValue σ) V) (fun p => normValue σ p.1 = normValue σ p.2)
    have hdiag := equal_value_diagonal S (normValue σ) V
    have hfull := short_norm_scale hM hS hH σ hs V
    have haux : 20 * (tauMax H+1) * (M^3).sqrt * (V+1) ≤
        40 * (tauMax H+1) * (M^3).sqrt * V := by
      calc
        _ ≤ 20 * (tauMax H+1) * (M^3).sqrt * (2*V) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    change ((collisions S (normValue σ) V).filter
      (fun p => ¬normValue σ p.1 = normValue σ p.2)).card ≤ _
    omega

/-- Real window and real displacement radius, rounded only after combining them. -/
theorem real_window_bound {S : Finset Point} {M H : ℕ} {D : ℝ}
    (hM : 0 < M) (hS : Inside S M H) (hH : H^4 ≤ M^3)
    {u : ℕ → ℝ} (hu : ∀ m, |u m| ≤ (M : ℝ))
    {v : Point → ℝ} (hv : ∀ p ∈ S, |v p| ≤ D)
    (a σ : ℝ) (hs : σ = 1 ∨ σ = -1) (V : ℝ) :
    let F : Point → ℝ := fun p => 2*(p.1 : ℝ)^2 + u p.1 + a + σ*(p.2 : ℝ)^2
    ((S ×ˢ S).filter (fun t => |(F t.1 + v t.1) - (F t.2 + v t.2)| ≤ V)).card ≤
      S.card + 20 * (tauMax H+1) * (M^3).sqrt * (⌈V+2*D⌉₊+1) := by
  intro F
  have hcap : (collisions S F ⌈V+2*D⌉₊).card ≤
      S.card + 20 * (tauMax H+1) * (M^3).sqrt * (⌈V+2*D⌉₊+1) := by
    simpa [F] using moving_norm_scale hM hS hH hu
      (v := fun _ => 0) (D := 0) (by simp) a σ hs ⌈V+2*D⌉₊
  apply le_trans _ hcap
  apply card_le_card
  intro p hp
  obtain ⟨hm,hw⟩ := mem_filter.mp hp
  obtain ⟨h1,h2⟩ := mem_product.mp hm
  refine mem_filter.mpr ⟨hm, le_trans ?_ (Nat.le_ceil (V+2*D))⟩
  rw [abs_le]
  have hx := abs_le.mp (hv _ h1)
  have hy := abs_le.mp (hv _ h2)
  have hz := abs_le.mp hw
  constructor <;> linarith

end

end GoldbachCircleToolkit.QuadraticOffsetCollision
