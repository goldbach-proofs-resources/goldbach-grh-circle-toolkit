import Mathlib
import GoldbachCircleToolkit.CubicLayerDivisorKit

/-!
# Additive fibres of an integral cubic in two variables

For an integral cubic `P` with nonzero leading coefficient and every `ε > 0` there
is a constant `K`, depending only on `P` and `ε`, such that for all `M ≥ 2` and
every target `W` the number of pairs `(x, y)` in `[1, M]^2` with `P x + P y = W` is
at most `K * M ^ ε`.  This is the polynomial-counting input consumed by the circle
method for a binary additive problem with a cubic weight.

The argument is the classical depressed-cubic substitution (Mahler's device for
binary forms, applied here in one variable).  With

  `u = 3 a x + b`, `λ = 9 a c - 3 b^2`, `μ = 2 b^3 - 9 a b c + 27 a^2 d`

one has the exact identity `27 a^2 * P x = u^3 + λ u + μ`, hence `P x + P y = W`
is equivalent to `(u + v) (u^2 - u v + v^2 + λ) = D` with `D = 27 a^2 W - 2 μ`.

* If `D` is nonzero then `s = u + v` is a signed divisor of `D`, so there are at
  most `2 τ |D|` choices of `s`; for a fixed `s` the pair `(u, v)` is a root pair
  of the quadratic `T^2 - s T + u v`, which leaves at most two ordered pairs.
  The count is therefore at most `4 τ |D|`, and `|D| ≤ K_P M^3` once the fibre is
  nonempty, so the divisor bound `τ n ≤ C n ^ (ε / 3)` gives `M ^ ε`.
* If `D` is zero then `u + v = 0` or `u^2 - u v + v^2 + λ = 0`.  The first forces
  `3 a (x + y) = -2 b`, so `x` and `y` are bounded by `2 |b|`; the second gives
  `u^2 + v^2 ≤ -2 λ ≤ 2 |λ|` because `u^2 - u v + v^2 ≥ (u^2 + v^2) / 2`, so both
  coordinates are bounded by `2 |λ| + 1`.  Both alternatives are independent of
  `M` and `W`.

## Main results

* `cubic_pair_sum_fiber_le` — the `K * M ^ ε` bound announced above;
* `card_le_four_mul_divisors` — the exact form `4 τ |D|` of the nonzero-`D` count;
* `count_zero` — the `M`-independent bound for the degenerate fibre `D = 0`.

## Provenance

The depressed-cubic substitution and the divisor split go back to Mahler's theorem
for binary forms; the elementary shape used here (the exact identity for `27 a^2 P`
and the two quadratic alternatives at `D = 0`) is standard.  The formalisation below
was derived in this session from scratch against `Mathlib`.  The only results taken
from this project are the sub-polynomial divisor bound `divisor_card_rpow` and the
elementary cubic utilities `eval_cubic`, `eval_natAbs_le`, `coefSum` and
`coeff_three_ne_zero`, all from `GoldbachCircleToolkit.CubicLayerDivisorKit`.

## Why this is not part of `CubicLayerDivisorKit`

`CubicLayerDivisorKit` counts fibres *on the layers* of a cubic curve: it fixes
`x + y + z = S` and `P x + P y + P z = t` for **three** coordinates and splits by the
single divisibility `3 a (x + y) + 2 b ∣ G(0)`, where the layer constant `G(0)`
depends only on `(S, t)`.  Here only **two** coordinates occur, and the role of the
layer constant is played by the target `D = 27 a^2 W - 2 μ`, which moves with `W`;
the conclusion is a count *uniform in* `W` rather than a count on a fixed layer.  The
two engines therefore have different counting objects (one quadratic per divisor of
`D` here, a comparison of two squares per layer there) and different degeneracies, so
this module is kept separate and is reusable without the layer machine.
-/

/-!
## Relation to `CubicLayerDivisorKit`

That kit bounds the *three-variable* layer fibre, which fixes both `x₁ + x₂` and the value
of `P`.  This module instead fixes only the value of the two-variable sum `P x + P y`, so
there is no `x₁ + x₂` invariant to exploit: the divisor argument runs through the
depressed-cubic factorisation `27 a² P x = u³ + λ u + μ` with `u = 3 a x + b`, then
`(u + v) (u² − u v + v² + λ) = 27 a² W − 2 μ`, instead of a root bound in the second
coordinate.  The divisor sub-power bound itself is reused from that kit.

Source: the depressed-cubic normal form is classical; the fibre count and the two
degenerate branches are worked out for this module.  Contributed via the `goldbach.tech`
research desk.  Apache-2.0, prepared using DeepSeek.
-/
namespace GoldbachCircleToolkit.CubicPairSumFiber

open Polynomial
open GoldbachCircleToolkit.CubicLayerDivisor
open GoldbachCircleToolkit.CubicLayerDivisor.J3CDW

/-! ## 1. The depressed cubic and its two-variable factorisation -/

/-- `λ = 9 a c - 3 b^2`, the linear coefficient of the depressed cubic. -/
def depressedLam (P : ℤ[X]) : ℤ := 9 * P.coeff 3 * P.coeff 1 - 3 * P.coeff 2 ^ 2

/-- `μ = 2 b^3 - 9 a b c + 27 a^2 d`, the constant coefficient of the depressed
cubic. -/
def depressedMu (P : ℤ[X]) : ℤ :=
  2 * P.coeff 2 ^ 3 - 9 * P.coeff 3 * P.coeff 2 * P.coeff 1 + 27 * P.coeff 3 ^ 2 * P.coeff 0

/-- The Mahler shift `u = 3 a x + b`. -/
def cubicShift (P : ℤ[X]) (x : ℤ) : ℤ := 3 * P.coeff 3 * x + P.coeff 2

/-- The binary quadratic form `u^2 - u v + v^2 + λ` that survives the substitution. -/
def cubicQuad (lam u v : ℤ) : ℤ := u ^ 2 - u * v + v ^ 2 + lam

/-- The depressed-cubic identity: `27 a^2 P x = u^3 + λ u + μ` at `u = 3 a x + b`. -/
theorem cubicShift_eval (P : ℤ[X]) (hP : P.natDegree = 3) (x : ℤ) :
    27 * P.coeff 3 ^ 2 * P.eval x
      = cubicShift P x ^ 3 + depressedLam P * cubicShift P x + depressedMu P := by
  rw [eval_cubic hP x]
  simp only [cubicShift, depressedLam, depressedMu]
  ring

/-- Sum of two cubes, with the linear correction term kept visible. -/
theorem sum_cubes_factor (lam u v : ℤ) :
    (u + v) * cubicQuad lam u v - lam * (u + v) = u ^ 3 + v ^ 3 := by
  simp only [cubicQuad]
  ring

/-- The two-variable factorisation of the fibre equation: `P x + P y = W` holds iff
the shifted coordinates satisfy the single product equation with right-hand side
`D = 27 a^2 W - 2 μ`. -/
theorem cubic_pair_iff (P : ℤ[X]) (hP : P.natDegree = 3) (x y W : ℤ) :
    (P.eval x + P.eval y = W) ↔
      (cubicShift P x + cubicShift P y)
          * cubicQuad (depressedLam P) (cubicShift P x) (cubicShift P y)
        = 27 * P.coeff 3 ^ 2 * W - 2 * depressedMu P := by
  have hx := cubicShift_eval P hP x
  have hy := cubicShift_eval P hP y
  have hfac : cubicShift P x ^ 3 + cubicShift P y ^ 3
      = (cubicShift P x + cubicShift P y)
          * cubicQuad (depressedLam P) (cubicShift P x) (cubicShift P y)
        - depressedLam P * (cubicShift P x + cubicShift P y) :=
    (sum_cubes_factor (depressedLam P) (cubicShift P x) (cubicShift P y)).symm
  constructor
  · intro h
    have h1 : 27 * P.coeff 3 ^ 2 * W
        = cubicShift P x ^ 3 + cubicShift P y ^ 3
          + depressedLam P * (cubicShift P x + cubicShift P y) + 2 * depressedMu P := by
      linear_combination hx + hy - 27 * P.coeff 3 ^ 2 * h
    rw [hfac] at h1
    linarith
  · intro h
    have h1 : 27 * P.coeff 3 ^ 2 * (P.eval x + P.eval y)
        = cubicShift P x ^ 3 + cubicShift P y ^ 3
          + depressedLam P * (cubicShift P x + cubicShift P y) + 2 * depressedMu P := by
      linear_combination hx + hy
    rw [hfac] at h1
    have h2 : 27 * P.coeff 3 ^ 2 * (P.eval x + P.eval y) = 27 * P.coeff 3 ^ 2 * W := by
      linarith
    have h3 : P.coeff 3 ^ 2 ≠ 0 := pow_ne_zero 2 (coeff_three_ne_zero P hP)
    have hne : (27 : ℤ) * P.coeff 3 ^ 2 ≠ 0 := mul_ne_zero (by norm_num) h3
    exact mul_left_cancel₀ hne h2

/-- The Mahler shift is injective for a nonzero leading coefficient. -/
theorem cubicShift_injective (P : ℤ[X]) (ha : P.coeff 3 ≠ 0) {x y : ℤ}
    (h : cubicShift P x = cubicShift P y) : x = y := by
  have h3a : (3 : ℤ) * P.coeff 3 ≠ 0 := mul_ne_zero (by norm_num) ha
  have h' : (3 : ℤ) * P.coeff 3 * x = (3 : ℤ) * P.coeff 3 * y := by
    simp only [cubicShift] at h
    linarith
  exact mul_left_cancel₀ h3a h'

/-! ## 2. Counting with nonzero right-hand side

The `s = u + v` coordinate is a signed divisor of `D`, and a fixed `s` leaves at most
two ordered pairs.  The two steps are proved separately so that they are reusable,
and so that the divisor step is the only place where `Nat.divisors` appears. -/

/-- The set of all `k : ℤ` with `k ∣ n` or `k ∣ -n`, i.e. the signed divisors of `n`. -/
def signedDivisors (n : ℕ) : Finset ℤ :=
  (n.divisors.image (fun k : ℕ => (k : ℤ))) ∪ (n.divisors.image (fun k : ℕ => -(k : ℤ)))

/-- There are at most `2 τ n` signed divisors. -/
theorem signedDivisors_card_le (n : ℕ) : (signedDivisors n).card ≤ 2 * n.divisors.card := by
  have h1 : (n.divisors.image (fun k : ℕ => (k : ℤ))).card ≤ n.divisors.card :=
    Finset.card_image_le
  have h2 : (n.divisors.image (fun k : ℕ => -(k : ℤ))).card ≤ n.divisors.card :=
    Finset.card_image_le
  have h3 : (signedDivisors n).card
      ≤ (n.divisors.image (fun k : ℕ => (k : ℤ))).card
        + (n.divisors.image (fun k : ℕ => -(k : ℤ))).card := by
    unfold signedDivisors
    exact Finset.card_union_le _ _
  omega

/-- Every signed divisor of a nonzero `D` belongs to `signedDivisors D.natAbs`. -/
theorem mem_signedDivisors {k D : ℤ} (hD : D ≠ 0) (hdvd : k ∣ D) :
    k ∈ signedDivisors D.natAbs := by
  obtain ⟨l, hl⟩ := hdvd
  have hdiv : k.natAbs ∣ D.natAbs := ⟨l.natAbs, by rw [hl, Int.natAbs_mul]⟩
  have hmem : k.natAbs ∈ D.natAbs.divisors :=
    Nat.mem_divisors.mpr ⟨hdiv, Int.natAbs_ne_zero.mpr hD⟩
  by_cases hk0 : 0 ≤ k
  · have hk' : k = ((k.natAbs : ℕ) : ℤ) := (Int.natAbs_of_nonneg hk0).symm
    rw [hk']
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k.natAbs, hmem, rfl⟩)
  · have hk' : k = -(((k.natAbs : ℕ) : ℤ)) := by
      have hpos : 0 ≤ -k := by omega
      have h1 : ((((-k).natAbs : ℕ)) : ℤ) = -k := Int.natAbs_of_nonneg hpos
      have h2 : (-k).natAbs = k.natAbs := Int.natAbs_neg k
      rw [h2] at h1
      linarith
    rw [hk']
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k.natAbs, hmem, rfl⟩)

/-- A finite set of integers in which any two distinct elements sum to `s` has at
most two elements: it is contained in `{u, s - u}` for any one of its elements. -/
theorem card_le_two_of_pair_sum (s : ℤ) (G : Finset ℤ)
    (h : ∀ x ∈ G, ∀ y ∈ G, x ≠ y → x + y = s) : G.card ≤ 2 := by
  classical
  rcases Finset.eq_empty_or_nonempty G with hG | ⟨u, hu⟩
  · rw [hG]
    simp
  · have hsub : G ⊆ ({u, s - u} : Finset ℤ) := by
      intro x hx
      by_cases hxu : x = u
      · rw [hxu]
        simp
      · have hxs : x = s - u := by
          have hh := h x hx u hu hxu
          omega
        rw [hxs]
        simp
    have hcard : ({u, s - u} : Finset ℤ).card ≤ 2 := by
      calc ({u, s - u} : Finset ℤ).card ≤ ({s - u} : Finset ℤ).card + 1 :=
            Finset.card_insert_le _ _
        _ = 2 := by simp
    exact (Finset.card_le_card hsub).trans hcard

/-- A fibre with a fixed nonzero shift sum `s` has at most two elements: the first
coordinate is a root of the quadratic `3 T^2 - 3 s T + (s^2 + λ) - D / s`, and two
distinct roots of it must sum to `s`. -/
theorem sum_fiber_le_two (U : Finset (ℤ × ℤ)) (lam s D : ℤ) (hs : s ≠ 0)
    (hsum : ∀ p ∈ U, p.1 + p.2 = s)
    (hval : ∀ p ∈ U, (p.1 + p.2) * cubicQuad lam p.1 p.2 = D) :
    U.card ≤ 2 := by
  classical
  have hinj : Set.InjOn (Prod.fst : ℤ × ℤ → ℤ) ↑U := by
    intro p hp q hq hpq
    have hp2 : Prod.fst p + p.2 = s := hsum p hp
    have hq2 : Prod.fst q + q.2 = s := hsum q hq
    have key : p.2 = q.2 := by omega
    exact Prod.ext hpq key
  have hcard : U.card = (U.image (Prod.fst : ℤ × ℤ → ℤ)).card :=
    (Finset.card_image_of_injOn hinj).symm
  rw [hcard]
  refine card_le_two_of_pair_sum s (U.image (Prod.fst : ℤ × ℤ → ℤ)) ?_
  intro x hx y hy hxy
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
  have hp1 : p.1 + p.2 = s := hsum p hp
  have hq1 : q.1 + q.2 = s := hsum q hq
  have hDp : s * cubicQuad lam p.1 p.2 = D := by
    rw [← hp1]
    exact hval p hp
  have hDq : s * cubicQuad lam q.1 q.2 = D := by
    rw [← hq1]
    exact hval q hq
  have hp2 : p.2 = s - p.1 := by omega
  have hq2 : q.2 = s - q.1 := by omega
  have hfac : cubicQuad lam p.1 p.2 - cubicQuad lam q.1 q.2
      = 3 * (p.1 - q.1) * (p.1 + q.1 - s) := by
    simp only [cubicQuad]
    rw [hp2, hq2]
    ring
  have hzero : s * (cubicQuad lam p.1 p.2 - cubicQuad lam q.1 q.2) = 0 := by
    rw [mul_sub, hDp, hDq, sub_self]
  rw [hfac] at hzero
  have hne : 3 * (p.1 - q.1) ≠ 0 := by
    have hsub : p.1 - q.1 ≠ 0 := sub_ne_zero.mpr hxy
    exact mul_ne_zero (by norm_num) hsub
  have hz1 : 3 * (p.1 - q.1) * (p.1 + q.1 - s) = 0 := (mul_eq_zero.mp hzero).resolve_left hs
  have hlast : p.1 + q.1 - s = 0 := (mul_eq_zero.mp hz1).resolve_left hne
  linarith

/-- A fibre whose shifted coordinates satisfy `(u + v) * (u^2 - u v + v^2 + λ) = D`
with `D ≠ 0` has at most `4 τ |D|` elements. -/
theorem card_le_four_mul_divisors (lam D : ℤ) (hD : D ≠ 0) (U : Finset (ℤ × ℤ))
    (hU : ∀ p ∈ U, (p.1 + p.2) * cubicQuad lam p.1 p.2 = D) :
    U.card ≤ 4 * D.natAbs.divisors.card := by
  classical
  have hfib : ∀ s : ℤ, (U.filter (fun p => p.1 + p.2 = s)).card ≤ 2 := by
    intro s
    by_cases hs : s = 0
    · have hne : ¬ (U.filter (fun p : ℤ × ℤ => p.1 + p.2 = s)).Nonempty := by
        intro hne
        obtain ⟨p, hp⟩ := hne
        rw [Finset.mem_filter] at hp
        have h1 := hU p hp.1
        rw [hp.2, hs, zero_mul] at h1
        exact hD h1.symm
      rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp
    · exact sum_fiber_le_two _ lam s D hs
        (fun p hp => (Finset.mem_filter.mp hp).2)
        (fun p hp => hU p (Finset.mem_filter.mp hp).1)
  have himage : U.image (fun p : ℤ × ℤ => p.1 + p.2) ⊆ signedDivisors D.natAbs := by
    intro s hs
    obtain ⟨p, hp, hps⟩ := Finset.mem_image.mp hs
    have h1 := hU p hp
    have hdvd : p.1 + p.2 ∣ D := ⟨cubicQuad lam p.1 p.2, h1.symm⟩
    rw [← hps]
    exact mem_signedDivisors hD hdvd
  have hcard := Finset.card_eq_sum_card_fiberwise (f := fun p : ℤ × ℤ => p.1 + p.2)
    (s := U) (t := U.image (fun p : ℤ × ℤ => p.1 + p.2))
    (fun p hp => Finset.mem_image_of_mem _ hp)
  rw [hcard]
  calc ∑ s ∈ U.image (fun p : ℤ × ℤ => p.1 + p.2),
        (U.filter (fun p => p.1 + p.2 = s)).card
      ≤ ∑ _s ∈ U.image (fun p : ℤ × ℤ => p.1 + p.2), 2 :=
        Finset.sum_le_sum (fun s _ => hfib s)
    _ = 2 * (U.image (fun p : ℤ × ℤ => p.1 + p.2)).card := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ 2 * (2 * D.natAbs.divisors.card) :=
        Nat.mul_le_mul_left 2
          ((Finset.card_le_card himage).trans (signedDivisors_card_le D.natAbs))
    _ = 4 * D.natAbs.divisors.card := by ring

/-! ## 4. The growth bound `|D| ≤ K_P M^3` and the two small arithmetic transfers -/

/-- The integer square of `n.natAbs` is `n ^ 2`. -/
theorem natAbs_sq_cast (n : ℤ) : (((n.natAbs : ℕ) : ℤ)) ^ 2 = n ^ 2 := by
  rw [show (((n.natAbs : ℕ)) : ℤ) = |n| from (Int.abs_eq_natAbs n).symm, sq_abs]

/-- Square transfer from `ℤ` to `ℕ`. -/
theorem nat_sq_le_of_int {n C : ℕ} (h : ((n : ℤ)) ^ 2 ≤ (C : ℤ)) : n ^ 2 ≤ C := by
  have h2 : ((n ^ 2 : ℕ) : ℤ) = ((n : ℤ)) ^ 2 := by
    push_cast
    ring
  rw [← h2] at h
  exact_mod_cast h

/-- From `n ^ 2 ≤ 2 L` one gets the crude but `L`-linear bound `n ≤ 2 L + 1`. -/
theorem nat_le_two_mul_succ (n L : ℕ) (h : n ^ 2 ≤ 2 * L) : n ≤ 2 * L + 1 := by
  have h1 : n ≤ n ^ 2 + 1 := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · omega
    · have h2 : n * 1 ≤ n * n := Nat.mul_le_mul_left n hpos
      calc n = n * 1 := (Nat.mul_one n).symm
        _ ≤ n * n := h2
        _ = n ^ 2 := by ring
        _ ≤ n ^ 2 + 1 := Nat.le_add_right _ _
  exact h1.trans (Nat.add_le_add_right h 1)

/-- `-|u| ≤ u` for integers, written in `natAbs` form. -/
theorem neg_natAbs_le (u : ℤ) : -(((u.natAbs : ℕ)) : ℤ) ≤ u := by
  have h := Int.le_natAbs (a := -u)
  rw [Int.natAbs_neg] at h
  linarith

/-- `u ↦ (u + K).toNat` is injective on the integers with `|u| ≤ K`. -/
theorem toNat_add_injOn {K : ℕ} {u v : ℤ} (hu : u.natAbs ≤ K) (hv : v.natAbs ≤ K)
    (h : (u + (K : ℤ)).toNat = (v + (K : ℤ)).toNat) : u = v := by
  have hu' : ((u.natAbs : ℕ) : ℤ) ≤ (K : ℤ) := by exact_mod_cast hu
  have hv' : ((v.natAbs : ℕ) : ℤ) ≤ (K : ℤ) := by exact_mod_cast hv
  have h1 : 0 ≤ u + (K : ℤ) := by
    have := neg_natAbs_le u
    linarith
  have h2 : 0 ≤ v + (K : ℤ) := by
    have := neg_natAbs_le v
    linarith
  have e1 : ((u + (K : ℤ)).toNat : ℤ) = u + (K : ℤ) := Int.toNat_of_nonneg h1
  have e2 : ((v + (K : ℤ)).toNat : ℤ) = v + (K : ℤ) := Int.toNat_of_nonneg h2
  have e3 : ((u + (K : ℤ)).toNat : ℤ) = ((v + (K : ℤ)).toNat : ℤ) := by
    exact_mod_cast h
  linarith

/-- The class number `(u + K).toNat` of `u` with `|u| ≤ K` lies below `2 K + 1`. -/
theorem toNat_add_lt {K : ℕ} {u : ℤ} (hu : u.natAbs ≤ K) :
    (u + (K : ℤ)).toNat < 2 * K + 1 := by
  have hu' : ((u.natAbs : ℕ) : ℤ) ≤ (K : ℤ) := by exact_mod_cast hu
  have h3 : u ≤ (((u.natAbs : ℕ)) : ℤ) := Int.le_natAbs
  have hlt : u + (K : ℤ) ≤ ((2 * K : ℕ) : ℤ) := by
    push_cast
    linarith
  have h4 : (u + (K : ℤ)).toNat ≤ 2 * K := by
    have h5 := Int.toNat_le_toNat hlt
    rwa [Int.toNat_natCast] at h5
  omega

/-- Value bound: `|P x + P y| ≤ 2 * coefSum P * M^3` for `x, y` in `[1, M]`. -/
theorem sum_eval_natAbs_le (P : ℤ[X]) (hP : P.natDegree = 3) {M : ℕ} (hM : 1 ≤ M)
    {x y : ℕ} (hx : x ≤ M) (hy : y ≤ M) :
    (P.eval (x : ℤ) + P.eval (y : ℤ)).natAbs ≤ 2 * coefSum P * M ^ 3 := by
  have h1 : (P.eval (x : ℤ) + P.eval (y : ℤ)).natAbs
      ≤ (P.eval (x : ℤ)).natAbs + (P.eval (y : ℤ)).natAbs := Int.natAbs_add_le _ _
  have h2 := eval_natAbs_le hP hM hx
  have h3 := eval_natAbs_le hP hM hy
  have h4 : 2 * coefSum P * M ^ 3 = coefSum P * M ^ 3 + coefSum P * M ^ 3 := by ring
  omega

/-- The `M^3`-scale constant `K_P` of the growth bound `|D| ≤ K_P M^3`. -/
def valueConstant (P : ℤ[X]) : ℕ :=
  27 * (P.coeff 3).natAbs ^ 2 * (2 * coefSum P) + 2 * (depressedMu P).natAbs + 1

/-- Growth of the right-hand side: a nonempty fibre forces `|D| ≤ K_P M^3`. -/
theorem D_natAbs_le (P : ℤ[X]) {M : ℕ} (hM : 1 ≤ M) {W : ℤ}
    (hW : W.natAbs ≤ 2 * coefSum P * M ^ 3) :
    (27 * P.coeff 3 ^ 2 * W - 2 * depressedMu P).natAbs ≤ valueConstant P * M ^ 3 := by
  have hsplit : (27 * P.coeff 3 ^ 2 * W).natAbs = 27 * (P.coeff 3).natAbs ^ 2 * W.natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow]
    norm_num
  have hmu : (2 * depressedMu P).natAbs = 2 * (depressedMu P).natAbs := by
    rw [Int.natAbs_mul]
    norm_num
  have htri : (27 * P.coeff 3 ^ 2 * W - 2 * depressedMu P).natAbs
      ≤ 27 * (P.coeff 3).natAbs ^ 2 * W.natAbs + 2 * (depressedMu P).natAbs := by
    refine (Int.natAbs_sub_le _ _).trans ?_
    rw [hsplit, hmu]
  have hM3 : 1 ≤ M ^ 3 := by
    calc 1 = (1 : ℕ) ^ 3 := by norm_num
      _ ≤ M ^ 3 := Nat.pow_le_pow_left hM 3
  have hterm1 : 27 * (P.coeff 3).natAbs ^ 2 * W.natAbs
      ≤ 27 * (P.coeff 3).natAbs ^ 2 * (2 * coefSum P) * M ^ 3 := by
    refine (Nat.mul_le_mul_left (27 * (P.coeff 3).natAbs ^ 2) hW).trans (le_of_eq ?_)
    ring
  have hterm2 : 2 * (depressedMu P).natAbs ≤ 2 * (depressedMu P).natAbs * M ^ 3 := by
    calc 2 * (depressedMu P).natAbs = 2 * (depressedMu P).natAbs * 1 := (Nat.mul_one _).symm
      _ ≤ 2 * (depressedMu P).natAbs * M ^ 3 := Nat.mul_le_mul_left _ hM3
  have htotal : 27 * (P.coeff 3).natAbs ^ 2 * W.natAbs + 2 * (depressedMu P).natAbs
      ≤ valueConstant P * M ^ 3 := by
    have hsum := Nat.add_le_add hterm1 hterm2
    have hregroup : 27 * (P.coeff 3).natAbs ^ 2 * (2 * coefSum P) * M ^ 3
          + 2 * (depressedMu P).natAbs * M ^ 3
        = (27 * (P.coeff 3).natAbs ^ 2 * (2 * coefSum P)
            + 2 * (depressedMu P).natAbs) * M ^ 3 := by
      ring
    rw [hregroup] at hsum
    refine hsum.trans (Nat.mul_le_mul_right (M ^ 3) ?_)
    unfold valueConstant
    exact Nat.le_add_right _ _
  exact htri.trans htotal

/-! ## 5. The degenerate case `D = 0` -/

/-- If `u^2 - u v + v^2 + λ = 0`, then `u^2 + v^2 ≤ -2 λ ≤ 2 |λ|`, so both `u` and
`v` are bounded in absolute value by `2 |λ| + 1`. -/
theorem natAbs_le_of_quad_zero {lam u v : ℤ} (h : cubicQuad lam u v = 0) :
    u.natAbs ≤ 2 * lam.natAbs + 1 ∧ v.natAbs ≤ 2 * lam.natAbs + 1 := by
  have hq : u ^ 2 - u * v + v ^ 2 = -lam := by
    simp only [cubicQuad] at h
    linarith
  have hkey : u ^ 2 + v ^ 2 ≤ 2 * (u ^ 2 - u * v + v ^ 2) := by
    nlinarith [sq_nonneg (u - v)]
  have hle : u ^ 2 + v ^ 2 ≤ -2 * lam := by
    rw [hq] at hkey
    linarith
  have hle' : u ^ 2 + v ^ 2 ≤ 2 * ((lam.natAbs : ℕ) : ℤ) := by
    have h1 : -lam ≤ ((((-lam).natAbs : ℕ)) : ℤ) := Int.le_natAbs
    rw [Int.natAbs_neg] at h1
    linarith
  have hu : u ^ 2 ≤ 2 * ((lam.natAbs : ℕ) : ℤ) := by
    have h0 : (0 : ℤ) ≤ v ^ 2 := sq_nonneg v
    linarith
  have hv : v ^ 2 ≤ 2 * ((lam.natAbs : ℕ) : ℤ) := by
    have h0 : (0 : ℤ) ≤ u ^ 2 := sq_nonneg u
    linarith
  have hbound : ∀ w : ℤ, w ^ 2 ≤ 2 * ((lam.natAbs : ℕ) : ℤ) → w.natAbs ≤ 2 * lam.natAbs + 1 := by
    intro w hw
    refine nat_le_two_mul_succ w.natAbs lam.natAbs (nat_sq_le_of_int ?_)
    have h1 : ((w.natAbs : ℤ)) ^ 2 = w ^ 2 := natAbs_sq_cast w
    rw [h1]
    exact hw
  exact ⟨hbound u hu, hbound v hv⟩

/-- The `W`-independent bound for the degenerate fibre `D = 0`. -/
def zeroConstant (P : ℤ[X]) : ℕ :=
  (2 * (P.coeff 2).natAbs + 1) ^ 2 + (4 * (depressedLam P).natAbs + 3) ^ 2

/-- The degenerate fibre `D = 0`: if the shifted coordinates of every element satisfy
`(u + v) * (u^2 - u v + v^2 + λ) = 0`, then the fibre has at most `zeroConstant P`
elements, independently of `M` and `W`. -/
theorem count_zero (P : ℤ[X]) (hP : P.natDegree = 3) {M : ℕ}
    (Fib : Finset (↥(Finset.Icc 1 M) × ↥(Finset.Icc 1 M)))
    (hzero : ∀ p ∈ Fib,
      (cubicShift P ((p.1 : ℕ) : ℤ) + cubicShift P ((p.2 : ℕ) : ℤ))
        * cubicQuad (depressedLam P) (cubicShift P ((p.1 : ℕ) : ℤ))
            (cubicShift P ((p.2 : ℕ) : ℤ)) = 0) :
    Fib.card ≤ zeroConstant P := by
  classical
  have ha : P.coeff 3 ≠ 0 := coeff_three_ne_zero P hP
  set U1 : Finset (↥(Finset.Icc 1 M) × ↥(Finset.Icc 1 M)) :=
    Fib.filter (fun p => cubicShift P ((p.1 : ℕ) : ℤ) + cubicShift P ((p.2 : ℕ) : ℤ) = 0)
    with hU1
  set U2 : Finset (↥(Finset.Icc 1 M) × ↥(Finset.Icc 1 M)) :=
    Fib.filter (fun p =>
      cubicQuad (depressedLam P) (cubicShift P ((p.1 : ℕ) : ℤ))
        (cubicShift P ((p.2 : ℕ) : ℤ)) = 0) with hU2
  have hcover : Fib ⊆ U1 ∪ U2 := by
    intro p hp
    have h := hzero p hp
    rcases mul_eq_zero.mp h with h1 | h2
    · exact Finset.mem_union_left _ (by
        rw [hU1]
        exact Finset.mem_filter.mpr ⟨hp, h1⟩)
    · exact Finset.mem_union_right _ (by
        rw [hU2]
        exact Finset.mem_filter.mpr ⟨hp, h2⟩)
  have hU1le : U1.card ≤ (2 * (P.coeff 2).natAbs + 1) ^ 2 := by
    have hmem : Set.MapsTo
        (fun p : ↥(Finset.Icc 1 M) × ↥(Finset.Icc 1 M) => ((p.1 : ℕ), (p.2 : ℕ)))
        ↑U1 ↑(Finset.range (2 * (P.coeff 2).natAbs + 1)
          ×ˢ Finset.range (2 * (P.coeff 2).natAbs + 1)) := by
      intro p hp
      have hz : cubicShift P ((p.1 : ℕ) : ℤ) + cubicShift P ((p.2 : ℕ) : ℤ) = 0 :=
        (Finset.mem_filter.mp hp).2
      have he : (3 * P.coeff 3) * (((p.1 : ℕ) : ℤ) + ((p.2 : ℕ) : ℤ))
          = -(2 * P.coeff 2) := by
        simp only [cubicShift] at hz
        linarith
      have hnat : 3 * (P.coeff 3).natAbs * ((p.1 : ℕ) + (p.2 : ℕ))
          = 2 * (P.coeff 2).natAbs := by
        have h := congrArg Int.natAbs he
        rw [Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_mul] at h
        have hS : (((p.1 : ℕ) : ℤ) + ((p.2 : ℕ) : ℤ)).natAbs = (p.1 : ℕ) + (p.2 : ℕ) := by
          rw [show ((p.1 : ℕ) : ℤ) + ((p.2 : ℕ) : ℤ)
              = ((((p.1 : ℕ) + (p.2 : ℕ)) : ℕ) : ℤ) by push_cast; ring]
          exact Int.natAbs_natCast _
        rw [hS] at h
        simpa using h
      have ha1 : 1 ≤ (P.coeff 3).natAbs := Int.natAbs_pos.mpr ha
      have hpos : 0 < 3 * (P.coeff 3).natAbs := by omega
      have hle : (p.1 : ℕ) + (p.2 : ℕ) ≤ 2 * (P.coeff 2).natAbs := by
        have h2 := Nat.le_mul_of_pos_left ((p.1 : ℕ) + (p.2 : ℕ)) hpos
        omega
      refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr ?_⟩
      · show (p.1 : ℕ) < 2 * (P.coeff 2).natAbs + 1
        omega
      · show (p.2 : ℕ) < 2 * (P.coeff 2).natAbs + 1
        omega
    have hinj : Set.InjOn
        (fun p : ↥(Finset.Icc 1 M) × ↥(Finset.Icc 1 M) => ((p.1 : ℕ), (p.2 : ℕ))) ↑U1 := by
      intro p hp q hq hpq
      have h1 : (p.1 : ℕ) = (q.1 : ℕ) := congrArg Prod.fst hpq
      have h2 : (p.2 : ℕ) = (q.2 : ℕ) := congrArg Prod.snd hpq
      exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
    have h := Finset.card_le_card_of_injOn
      (fun p : ↥(Finset.Icc 1 M) × ↥(Finset.Icc 1 M) => ((p.1 : ℕ), (p.2 : ℕ))) hmem hinj
    rw [Finset.card_product, Finset.card_range] at h
    calc U1.card ≤ (2 * (P.coeff 2).natAbs + 1) * (2 * (P.coeff 2).natAbs + 1) := h
      _ = (2 * (P.coeff 2).natAbs + 1) ^ 2 := by ring
  have hU2le : U2.card ≤ (4 * (depressedLam P).natAbs + 3) ^ 2 := by
    set K : ℕ := 2 * (depressedLam P).natAbs + 1 with hK
    have hbound : ∀ p ∈ U2,
        (cubicShift P ((p.1 : ℕ) : ℤ)).natAbs ≤ K
          ∧ (cubicShift P ((p.2 : ℕ) : ℤ)).natAbs ≤ K := by
      intro p hp
      have hz : cubicQuad (depressedLam P) (cubicShift P ((p.1 : ℕ) : ℤ))
          (cubicShift P ((p.2 : ℕ) : ℤ)) = 0 := (Finset.mem_filter.mp hp).2
      obtain ⟨h1, h2⟩ := natAbs_le_of_quad_zero hz
      rw [hK]
      exact ⟨h1, h2⟩
    have hmem : Set.MapsTo
        (fun p : ↥(Finset.Icc 1 M) × ↥(Finset.Icc 1 M) =>
          ((cubicShift P ((p.1 : ℕ) : ℤ) + (K : ℤ)).toNat,
            (cubicShift P ((p.2 : ℕ) : ℤ) + (K : ℤ)).toNat))
        ↑U2 ↑(Finset.range (2 * K + 1) ×ˢ Finset.range (2 * K + 1)) := by
      intro p hp
      obtain ⟨h1, h2⟩ := hbound p hp
      exact Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (toNat_add_lt h1), Finset.mem_range.mpr (toNat_add_lt h2)⟩
    have hinj : Set.InjOn
        (fun p : ↥(Finset.Icc 1 M) × ↥(Finset.Icc 1 M) =>
          ((cubicShift P ((p.1 : ℕ) : ℤ) + (K : ℤ)).toNat,
            (cubicShift P ((p.2 : ℕ) : ℤ) + (K : ℤ)).toNat)) ↑U2 := by
      intro p hp q hq hpq
      obtain ⟨hp1, hp2⟩ := hbound p hp
      obtain ⟨hq1, hq2⟩ := hbound q hq
      have v1 : cubicShift P ((p.1 : ℕ) : ℤ) = cubicShift P ((q.1 : ℕ) : ℤ) :=
        toNat_add_injOn hp1 hq1 (congrArg Prod.fst hpq)
      have v2 : cubicShift P ((p.2 : ℕ) : ℤ) = cubicShift P ((q.2 : ℕ) : ℤ) :=
        toNat_add_injOn hp2 hq2 (congrArg Prod.snd hpq)
      have e1 : (p.1 : ℕ) = (q.1 : ℕ) := by
        have := cubicShift_injective P ha v1
        exact_mod_cast this
      have e2 : (p.2 : ℕ) = (q.2 : ℕ) := by
        have := cubicShift_injective P ha v2
        exact_mod_cast this
      exact Prod.ext (Subtype.ext e1) (Subtype.ext e2)
    have h := Finset.card_le_card_of_injOn
      (fun p : ↥(Finset.Icc 1 M) × ↥(Finset.Icc 1 M) =>
        ((cubicShift P ((p.1 : ℕ) : ℤ) + (K : ℤ)).toNat,
          (cubicShift P ((p.2 : ℕ) : ℤ) + (K : ℤ)).toNat)) hmem hinj
    rw [Finset.card_product, Finset.card_range] at h
    calc U2.card ≤ (2 * K + 1) * (2 * K + 1) := h
      _ = (4 * (depressedLam P).natAbs + 3) ^ 2 := by
          rw [hK]
          ring
  calc Fib.card ≤ (U1 ∪ U2).card := Finset.card_le_card hcover
    _ ≤ U1.card + U2.card := Finset.card_union_le _ _
    _ ≤ (2 * (P.coeff 2).natAbs + 1) ^ 2 + (4 * (depressedLam P).natAbs + 3) ^ 2 :=
        Nat.add_le_add hU1le hU2le
    _ = zeroConstant P := by simp only [zeroConstant]

/-! ## 6. The uniform `M ^ ε` bound -/

/-- **Main theorem.**  For an integral cubic with nonzero leading coefficient and any
`ε > 0` there is `K > 0` such that every additive fibre `P x + P y = W` inside
`[1, M]^2`, `M ≥ 2`, has at most `K * M ^ ε` elements. -/
theorem cubic_pair_sum_fiber_le (P : ℤ[X]) (hP : P.natDegree = 3) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (M : ℕ), 2 ≤ M → ∀ W : ℤ,
      (((Finset.univ : Finset (↥(Finset.Icc 1 M) × ↥(Finset.Icc 1 M)))).filter
        (fun p => P.eval ((p.1 : ℕ) : ℤ) + P.eval ((p.2 : ℕ) : ℤ) = W)).card
        ≤ K * (M : ℝ) ^ ε := by
  classical
  obtain ⟨C, hC, hCb⟩ := divisor_card_rpow (ε / 3) (by positivity)
  refine ⟨max (4 * C * (valueConstant P : ℝ) ^ (ε / 3)) (max ((zeroConstant P : ℝ)) 1),
    ?_, ?_⟩
  · have h1 : (1 : ℝ) ≤ max ((zeroConstant P : ℝ)) 1 :=
      le_max_right ((zeroConstant P : ℝ)) 1
    exact lt_of_lt_of_le zero_lt_one
      (h1.trans (le_max_right (4 * C * (valueConstant P : ℝ) ^ (ε / 3))
        (max ((zeroConstant P : ℝ)) 1)))
  intro M hM W
  have hM1 : 1 ≤ M := by omega
  have hMr : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hpow : (1 : ℝ) ≤ (M : ℝ) ^ ε := Real.one_le_rpow hMr hε.le
  let Fib : Finset (↥(Finset.Icc 1 M) × ↥(Finset.Icc 1 M)) :=
    (Finset.univ : Finset (↥(Finset.Icc 1 M) × ↥(Finset.Icc 1 M))).filter
      (fun p => P.eval ((p.1 : ℕ) : ℤ) + P.eval ((p.2 : ℕ) : ℤ) = W)
  change (Fib.card : ℝ)
    ≤ max (4 * C * (valueConstant P : ℝ) ^ (ε / 3)) (max ((zeroConstant P : ℝ)) 1)
      * (M : ℝ) ^ ε
  set D : ℤ := 27 * P.coeff 3 ^ 2 * W - 2 * depressedMu P with hDdef
  have hkey : ∀ p ∈ Fib,
      (cubicShift P ((p.1 : ℕ) : ℤ) + cubicShift P ((p.2 : ℕ) : ℤ))
        * cubicQuad (depressedLam P) (cubicShift P ((p.1 : ℕ) : ℤ))
            (cubicShift P ((p.2 : ℕ) : ℤ)) = D := by
    intro p hp
    have hp' : P.eval ((p.1 : ℕ) : ℤ) + P.eval ((p.2 : ℕ) : ℤ) = W :=
      (Finset.mem_filter.mp hp).2
    have h1 := (cubic_pair_iff P hP ((p.1 : ℕ) : ℤ) ((p.2 : ℕ) : ℤ) W).mp hp'
    rw [hDdef]
    exact h1
  by_cases hD0 : D = 0
  · rw [hD0] at hkey
    have hz := count_zero P hP Fib hkey
    have hz' : (Fib.card : ℝ) ≤ (zeroConstant P : ℝ) := by exact_mod_cast hz
    have hZle : (zeroConstant P : ℝ) ≤ max ((zeroConstant P : ℝ)) 1 :=
      le_max_left ((zeroConstant P : ℝ)) 1
    have hZK : (zeroConstant P : ℝ)
        ≤ max (4 * C * (valueConstant P : ℝ) ^ (ε / 3)) (max ((zeroConstant P : ℝ)) 1) :=
      hZle.trans (le_max_right (4 * C * (valueConstant P : ℝ) ^ (ε / 3))
        (max ((zeroConstant P : ℝ)) 1))
    have hK0 : (0 : ℝ)
        ≤ max (4 * C * (valueConstant P : ℝ) ^ (ε / 3)) (max ((zeroConstant P : ℝ)) 1) :=
      le_trans (Nat.cast_nonneg (zeroConstant P)) hZK
    calc (Fib.card : ℝ) ≤ (zeroConstant P : ℝ) := hz'
      _ ≤ max (4 * C * (valueConstant P : ℝ) ^ (ε / 3)) (max ((zeroConstant P : ℝ)) 1)
            * (M : ℝ) ^ ε := by nlinarith
  · have hDne : D ≠ 0 := hD0
    have hA : (0 : ℝ) ≤ 4 * C * (valueConstant P : ℝ) ^ (ε / 3) := by positivity
    have hAe : (0 : ℝ) ≤ (M : ℝ) ^ ε := Real.rpow_nonneg (le_of_lt hMpos) ε
    have hAle : 4 * C * (valueConstant P : ℝ) ^ (ε / 3)
        ≤ max (4 * C * (valueConstant P : ℝ) ^ (ε / 3)) (max ((zeroConstant P : ℝ)) 1) :=
      le_max_left _ _
    by_cases hne : Fib.Nonempty
    · obtain ⟨p0, hp0⟩ := hne
      have hp0' : P.eval ((p0.1 : ℕ) : ℤ) + P.eval ((p0.2 : ℕ) : ℤ) = W :=
        (Finset.mem_filter.mp hp0).2
      have hx0 : (p0.1 : ℕ) ≤ M := (Finset.mem_Icc.mp p0.1.2).2
      have hy0 : (p0.2 : ℕ) ≤ M := (Finset.mem_Icc.mp p0.2.2).2
      have hWb : W.natAbs ≤ 2 * coefSum P * M ^ 3 := by
        rw [← hp0']
        exact sum_eval_natAbs_le P hP hM1 hx0 hy0
      have hDb : D.natAbs ≤ valueConstant P * M ^ 3 := by
        rw [hDdef]
        exact D_natAbs_le P hM1 hWb
      have hDnat : (1 : ℕ) ≤ D.natAbs := by
        have h1 : 0 < D.natAbs := Int.natAbs_pos.mpr hDne
        omega
      have hdiv : ((D.natAbs.divisors.card : ℕ) : ℝ) ≤ C * ((D.natAbs : ℝ)) ^ (ε / 3) :=
        hCb D.natAbs hDnat
      have hDbR : (D.natAbs : ℝ) ≤ (valueConstant P : ℝ) * (M : ℝ) ^ 3 := by
        calc (D.natAbs : ℝ) ≤ ((valueConstant P * M ^ 3 : ℕ) : ℝ) := by exact_mod_cast hDb
          _ = (valueConstant P : ℝ) * (M : ℝ) ^ 3 := by push_cast; ring
      have hstep1 : ((D.natAbs : ℝ)) ^ (ε / 3)
          ≤ ((valueConstant P : ℝ) * (M : ℝ) ^ 3) ^ (ε / 3) :=
        Real.rpow_le_rpow (by positivity) hDbR (by positivity)
      have hmul : ((valueConstant P : ℝ) * (M : ℝ) ^ 3) ^ (ε / 3)
          = (valueConstant P : ℝ) ^ (ε / 3) * ((M : ℝ) ^ 3) ^ (ε / 3) :=
        Real.mul_rpow (by positivity) (by positivity)
      have hM3 : ((M : ℝ) ^ 3) ^ (ε / 3) = (M : ℝ) ^ ε := by
        have hnn : (0 : ℝ) ≤ (M : ℝ) := le_of_lt hMpos
        have h1 : (M : ℝ) ^ 3 = (M : ℝ) ^ (3 : ℝ) := (Real.rpow_natCast (M : ℝ) 3).symm
        rw [h1, ← Real.rpow_mul hnn]
        congr 1
        ring
      have hpow' : ((D.natAbs : ℝ)) ^ (ε / 3)
          ≤ (valueConstant P : ℝ) ^ (ε / 3) * (M : ℝ) ^ ε := by
        rw [hmul, hM3] at hstep1
        exact hstep1
      have hcount : Fib.card ≤ 4 * D.natAbs.divisors.card := by
        let FibZ : Finset (ℤ × ℤ) :=
          Fib.image (fun p : ↥(Finset.Icc 1 M) × ↥(Finset.Icc 1 M) =>
            (((p.1 : ℕ) : ℤ), ((p.2 : ℕ) : ℤ)))
        let U : Finset (ℤ × ℤ) :=
          FibZ.image (fun q : ℤ × ℤ => (cubicShift P q.1, cubicShift P q.2))
        have hcardZ : FibZ.card = Fib.card := by
          have hinj : Set.InjOn
              (fun p : ↥(Finset.Icc 1 M) × ↥(Finset.Icc 1 M) =>
                (((p.1 : ℕ) : ℤ), ((p.2 : ℕ) : ℤ))) ↑Fib := by
            intro p hp q hq hpq
            have h1 : ((p.1 : ℕ) : ℤ) = ((q.1 : ℕ) : ℤ) := congrArg Prod.fst hpq
            have h2 : ((p.2 : ℕ) : ℤ) = ((q.2 : ℕ) : ℤ) := congrArg Prod.snd hpq
            exact Prod.ext (Subtype.ext (by exact_mod_cast h1))
              (Subtype.ext (by exact_mod_cast h2))
          exact Finset.card_image_of_injOn hinj
        have hcardU : U.card = FibZ.card := by
          have hinj : Set.InjOn (fun q : ℤ × ℤ => (cubicShift P q.1, cubicShift P q.2)) ↑FibZ := by
            intro q hq r hr hqr
            have h1 : cubicShift P q.1 = cubicShift P r.1 := congrArg Prod.fst hqr
            have h2 : cubicShift P q.2 = cubicShift P r.2 := congrArg Prod.snd hqr
            exact Prod.ext (cubicShift_injective P (coeff_three_ne_zero P hP) h1)
              (cubicShift_injective P (coeff_three_ne_zero P hP) h2)
          exact Finset.card_image_of_injOn hinj
        have hU : ∀ p ∈ U,
            (p.1 + p.2) * cubicQuad (depressedLam P) p.1 p.2 = D := by
          intro p hp
          obtain ⟨q, hq, hqp⟩ := Finset.mem_image.mp hp
          obtain ⟨r, hr, hrq⟩ := Finset.mem_image.mp hq
          have h1 : p.1 = cubicShift P q.1 := (congrArg Prod.fst hqp).symm
          have h2 : p.2 = cubicShift P q.2 := (congrArg Prod.snd hqp).symm
          have h3 : q.1 = ((r.1 : ℕ) : ℤ) := (congrArg Prod.fst hrq).symm
          have h4 : q.2 = ((r.2 : ℕ) : ℤ) := (congrArg Prod.snd hrq).symm
          rw [h1, h2, h3, h4]
          exact hkey r hr
        have hres := card_le_four_mul_divisors (depressedLam P) D hDne U hU
        calc Fib.card = U.card := by rw [hcardU, hcardZ]
          _ ≤ 4 * D.natAbs.divisors.card := hres
      calc (Fib.card : ℝ) ≤ ((4 * D.natAbs.divisors.card : ℕ) : ℝ) := by exact_mod_cast hcount
        _ = 4 * ((D.natAbs.divisors.card : ℕ) : ℝ) := by push_cast; ring
        _ ≤ 4 * (C * ((valueConstant P : ℝ) ^ (ε / 3) * (M : ℝ) ^ ε)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 4)
            exact hdiv.trans (mul_le_mul_of_nonneg_left hpow' hC.le)
        _ = 4 * C * (valueConstant P : ℝ) ^ (ε / 3) * (M : ℝ) ^ ε := by ring
        _ ≤ max (4 * C * (valueConstant P : ℝ) ^ (ε / 3)) (max ((zeroConstant P : ℝ)) 1)
              * (M : ℝ) ^ ε := mul_le_mul_of_nonneg_right hAle hAe
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp only [Finset.card_empty, Nat.cast_zero]
      refine mul_nonneg ?_ hAe
      exact le_trans (by norm_num : (0 : ℝ) ≤ 1)
        ((le_max_right ((zeroConstant P : ℝ)) 1).trans
          (le_max_right (4 * C * (valueConstant P : ℝ) ^ (ε / 3))
            (max ((zeroConstant P : ℝ)) 1)))

end GoldbachCircleToolkit.CubicPairSumFiber
