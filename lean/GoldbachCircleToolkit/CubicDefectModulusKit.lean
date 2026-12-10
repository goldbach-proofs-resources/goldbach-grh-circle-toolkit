/-
Copyright (c) 2026 ElixirTradingSystem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

The cubic defect modulus: equal sums of three cubes force the linear defect into `6 ℤ`,
and `6` is the largest modulus that does this for every triple.

Contents
--------
* `six_dvd_cube_sub_self`    : `6 ∣ x ^ 3 - x` for every integer `x`;
* `dvd_cube_sub_self_iff`    : `(∀ x : ℤ, q ∣ x ^ 3 - x) ↔ q ∣ 6`, the maximality of `6`,
  proved by a single evaluation at `x = 2`;
* `dvd_defect_of_dvd_six`    : equal sums of three cubes imply
  `q ∣ (a + b + c) - (x + y + z)` for every `q ∣ 6`;
* `six_dvd_defect`           : the case `q = 6` of the previous line;
* `defect_six_attained`      : the defect `-6` is attained,
  `1 ^ 3 + 2 ^ 3 + 10 ^ 3 = 4 ^ 3 + 6 ^ 3 + 9 ^ 3 = 1009` and
  `(1 + 2 + 10) - (4 + 6 + 9) = -6`;
* `eq_cubes_defect_mem_six`  : the existential form
  `∃ k : ℤ, (a + b + c) - (x + y + z) = 6 * k`;
* `no_six_multiple_in_band`  : a half-open band `[H, 2H)` with `1 ≤ H` and `2 * H ≤ 6`
  contains no multiple of `6`.

How the three layers fit together
---------------------------------
1. `six_dvd_cube_sub_self` is the pointwise congruence `x ^ 3 ≡ x (mod 6)`.  The proof
   casts to `ZMod 6`, where the assertion is a finite check of the six residue classes, and
   transports the result back to `ℤ` with `ZMod.intCast_zmod_eq_zero_iff_dvd`.
2. `dvd_cube_sub_self_iff` says `6` is *maximal*: if `q` divides every `x ^ 3 - x`, then
   `q ∣ 2 ^ 3 - 2 = 6`.  The forward direction is the single evaluation `x = 2`; the reverse
   direction is layer 1 plus transitivity of divisibility.
3. Summing layer 1 over the six coordinates of an equal-cube-sum pair gives the defect
   theorem, and `defect_six_attained` shows that the defect `6` really occurs, so the
   modulus in the defect theorem cannot be enlarged.

This module states the *general* proposition.  `PowerSumCollisionBarrierKit` uses
`6 ∣ defect` only inside its particular one-parameter family: its `cub_lin_int` and
`cubic_large_defect_set` mention the defect `6 * t` of the triples `(4t, 6t, 9t)` versus
`(t, 2t, 10t)`, and no statement there covers arbitrary triples or the universal modulus.
`QuarticSquareMod12Kit` proves the quartic companion congruence `z ^ 4 ≡ z ^ 2 [ZMOD 12]`
with the same `ZMod` reduction, but it does not state that `12` is maximal; the maximality
layer (the evaluation at `x = 2`) is what this kit adds, and the quartic analogue of
`dvd_cube_sub_self_iff` is not in the repository.  `PolynomialSquareCongruenceKit` is a
different regime: it controls sums modulo `q ^ 2` under an invertible-derivative hypothesis,
whereas the modulus `6` here is forced by equal sums alone, with no coprimality hypothesis.

Provenance: written from scratch by the contributor handle `ElixirTradingSystem` as a
pure-Mathlib companion to the cubic collision counting of the Goldbach circle method.  No
upstream source is copied.  The congruence `6 ∣ x ^ 3 - x` is classical: its `3` half is a
literal instance of Mathlib's `Int.prime_dvd_pow_self` (`3 ∣ x ^ 3 - x`) and its `2` half is
parity, while the `ZMod 6` route below proves both halves at once.  The maximality
statement, the three-term defect theorem, the sharpness witness and the empty-band lemma are
proved here.

公理审计：仅 [propext, Classical.choice, Quot.sound]；打印命令与逐条结果见
`docs/attribution.d/CubicDefectModulusKit.md`。
-/

import Mathlib

/- ============================================================
   Section 1:  the pointwise congruence `6 ∣ x ^ 3 - x`
   ============================================================ -/

namespace GoldbachCircleToolkit.CubicDefectModulus

/-- **Every integer satisfies `x ^ 3 ≡ x` modulo `6`.**

The congruence is checked on the residue classes: after casting `x` to `ZMod 6` the claim
`y ^ 3 = y` is a finite statement over six elements, which `decide` verifies, and
`ZMod.intCast_zmod_eq_zero_iff_dvd` turns `((x ^ 3 - x : ℤ) : ZMod 6) = 0` back into the
divisibility `6 ∣ x ^ 3 - x`.  No case distinction on `x` is written out by hand. -/
theorem six_dvd_cube_sub_self (x : ℤ) : (6 : ℤ) ∣ x ^ 3 - x := by
  have hpow : ∀ y : ZMod 6, y ^ 3 = y := by decide
  have hzero : ((x ^ 3 - x : ℤ) : ZMod 6) = 0 := by
    have hxy := hpow (x : ZMod 6)
    push_cast
    rw [hxy]
    ring
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (x ^ 3 - x) 6).mp hzero

/- ============================================================
   Section 2:  maximality — no modulus larger than `6` works
   ============================================================ -/

/-- **`6` is the largest modulus dividing every `x ^ 3 - x`.**

The substance is the forward implication, and it is one evaluation.  If `q` divides
`x ^ 3 - x` for *every* integer `x`, then it divides it at `x = 2`, where the expression
equals `2 ^ 3 - 2 = 6`; hence `q ∣ 6`.  So the moduli that divide every `x ^ 3 - x` are
exactly the divisors of `6`, namely `±1, ±2, ±3, ±6`, and no larger modulus is available.
The reverse implication is layer 1 combined with transitivity of divisibility.

This is the step that names the kit: the *universal* modulus is `6`, not merely *some*
modulus.  `defect_six_attained` below records the matching sharpness witness. -/
theorem dvd_cube_sub_self_iff (q : ℤ) : (∀ x : ℤ, q ∣ x ^ 3 - x) ↔ q ∣ 6 := by
  constructor
  · intro h
    -- The whole point of the kit: evaluate the universal hypothesis at `x = 2`, where
    -- `2 ^ 3 - 2 = 6` is exactly the modulus we want to bound.
    have h2 : q ∣ (2 : ℤ) ^ 3 - 2 := h 2
    norm_num at h2
    exact h2
  · intro hq x
    exact dvd_trans hq (six_dvd_cube_sub_self x)

/- ============================================================
   Section 3:  the defect theorem for a modulus `q ∣ 6`
   ============================================================ -/

/-- **Equal sums of three cubes force the linear defect into `q ℤ`, for every `q ∣ 6`.**

Writing `D = (a ^ 3 + b ^ 3 + c ^ 3) - (x ^ 3 + y ^ 3 + z ^ 3)` and
`E = ((a ^ 3 - a) + (b ^ 3 - b) + (c ^ 3 - c))
      - ((x ^ 3 - x) + (y ^ 3 - y) + (z ^ 3 - z))`, the identity
`(a + b + c) - (x + y + z) = D - E` holds by `ring`, so the defect is a difference of two
multiples of `q`: `D` vanishes because the cube sums agree, and `E` is a combination of the
six pointwise divisibilities `q ∣ t ^ 3 - t` supplied by layer 1.

The general modulus is proved first and `q = 6` is the corollary `six_dvd_defect`; the
argument never uses `q = 6` itself, only `q ∣ 6`. -/
theorem dvd_defect_of_dvd_six (q : ℤ) (hq : q ∣ 6) {a b c x y z : ℤ}
    (h : a ^ 3 + b ^ 3 + c ^ 3 = x ^ 3 + y ^ 3 + z ^ 3) :
    q ∣ (a + b + c) - (x + y + z) := by
  have hpt : ∀ t : ℤ, q ∣ t ^ 3 - t := fun t => dvd_trans hq (six_dvd_cube_sub_self t)
  have hleft : q ∣ (a ^ 3 - a) + (b ^ 3 - b) + (c ^ 3 - c) :=
    dvd_add (dvd_add (hpt a) (hpt b)) (hpt c)
  have hright : q ∣ (x ^ 3 - x) + (y ^ 3 - y) + (z ^ 3 - z) :=
    dvd_add (dvd_add (hpt x) (hpt y)) (hpt z)
  have hdiff : q ∣ ((a ^ 3 - a) + (b ^ 3 - b) + (c ^ 3 - c))
      - ((x ^ 3 - x) + (y ^ 3 - y) + (z ^ 3 - z)) :=
    dvd_sub hleft hright
  have hzero : q ∣ (a ^ 3 + b ^ 3 + c ^ 3) - (x ^ 3 + y ^ 3 + z ^ 3) := by
    rw [h, sub_self]
    exact dvd_zero q
  have hkey : (a + b + c) - (x + y + z)
      = ((a ^ 3 + b ^ 3 + c ^ 3) - (x ^ 3 + y ^ 3 + z ^ 3))
        - (((a ^ 3 - a) + (b ^ 3 - b) + (c ^ 3 - c))
          - ((x ^ 3 - x) + (y ^ 3 - y) + (z ^ 3 - z))) := by
    ring
  rw [hkey]
  exact dvd_sub hzero hdiff

/-- **The defect theorem at modulus `6`.**  If two triples of integers have the same sum of
cubes, then their index sums differ by a multiple of `6`.  This is the case `q = 6` of
`dvd_defect_of_dvd_six`, stated separately because `6` is the modulus used by the cubic
collision counts, and because `6` is maximal by `dvd_cube_sub_self_iff`. -/
theorem six_dvd_defect {a b c x y z : ℤ}
    (h : a ^ 3 + b ^ 3 + c ^ 3 = x ^ 3 + y ^ 3 + z ^ 3) :
    (6 : ℤ) ∣ (a + b + c) - (x + y + z) :=
  dvd_defect_of_dvd_six 6 (dvd_refl 6) h

/- ============================================================
   Section 4:  sharpness — the defect `6` is actually attained
   ============================================================ -/

/-- **The defect `-6` is attained**, so `six_dvd_defect` cannot be improved to a larger
modulus.

Both triples have cube sum `1009`: `1 + 8 + 1000` for `(1, 2, 10)` and `64 + 216 + 729` for
`(4, 6, 9)`.  Their index sums are `13` and `19`, so the defect is `13 - 19 = -6`, a nonzero
multiple of `6`.  Together with `dvd_cube_sub_self_iff` this shows that the set of admissible
defects is exactly `6 ℤ`, neither smaller nor larger. -/
theorem defect_six_attained :
    (1 : ℤ) ^ 3 + 2 ^ 3 + 10 ^ 3 = 4 ^ 3 + 6 ^ 3 + 9 ^ 3 ∧
    (1 + 2 + 10 : ℤ) - (4 + 6 + 9) = -6 := by
  decide

/- ============================================================
   Section 5:  practical forms
   ============================================================ -/

/-- **Existential form of the defect theorem.**  Every equal-cube-sum pair has a defect of
the form `6 * k` for some integer `k`; this is the form a counting argument consumes, since
the witness `k` can be bounded, summed over, or used as an index.

Use case: if a collision count restricts the defect to a set `S` of integers and `S` meets
`6 ℤ` only at `0`, then every counted collision has defect exactly `0`, i.e. equal index
sums.  `no_six_multiple_in_band` supplies such an `S` for the small bands below. -/
theorem eq_cubes_defect_mem_six (a b c x y z : ℤ)
    (h : a ^ 3 + b ^ 3 + c ^ 3 = x ^ 3 + y ^ 3 + z ^ 3) :
    ∃ k : ℤ, (a + b + c) - (x + y + z) = 6 * k := by
  obtain ⟨k, hk⟩ := six_dvd_defect h
  exact ⟨k, hk⟩

/-- **Empty defect bands.**  If `1 ≤ H` and `2 * H ≤ 6`, then the half-open band `[H, 2H)`
contains no multiple of `6`: the band is contained in the open interval `(0, 6)`, while a
nonzero multiple `6 * k` has absolute value at least `6`.

Concretely, for a support size `M` with `1 ≤ M ≤ 81` the number `H = M ^ (1 / 4)` satisfies
`1 ≤ H` and `2 * H ≤ 6` (as `81 ^ (1 / 4) = 3`), so `[M ^ (1 / 4), 2 * M ^ (1 / 4))` is
such a band.  A collision count whose defect set was restricted to that band therefore has
no admissible defect at all. -/
theorem no_six_multiple_in_band (H k : ℤ) (hH : 1 ≤ H) (h2H : 2 * H ≤ 6)
    (hlo : H ≤ 6 * k) (hhi : 6 * k < 2 * H) : False := by
  omega

end GoldbachCircleToolkit.CubicDefectModulus
