import Mathlib

/-!
# Explicit power-sum collision families and their defect barrier

## Contents

Two explicit one-parameter families of triples of natural numbers, plus a count of the
values taken by a second additive functional on them.

For `t : ℕ` the **cubic family** is

* `cubA t = (4 t, 6 t, 9 t)`,   `cubB t = (t, 2 t, 10 t)`,

and the **quartic family** is

* `quarticA t = (2 t, 4 t, 7 t)`,   `quarticB t = (3 t, 6 t, 6 t)`.

Both are fully explicit and can be recomputed by hand.  The equalities at the centre are

* `cub_eq_cube_int`     : `(4 t)^3 + (6 t)^3 + (9 t)^3 = t^3 + (2 t)^3 + (10 t)^3`, both sides `1009 t^3`;
* `quartic_eq_four_int` : `(2 t)^4 + (4 t)^4 + (7 t)^4 = (3 t)^4 + (6 t)^4 + (6 t)^4`, both sides `2673 t^4`,

while the second functional differs by a non-zero amount:

* `cub_lin_int`    : `(4 t + 6 t + 9 t) - (t + 2 t + 10 t) = 6 t`, so the index-sum defect is `6 t`;
* `quartic_sq_int` : `(2 t)^2 + (4 t)^2 + (7 t)^2 = ((3 t)^2 + (6 t)^2 + (6 t)^2) - 12 t^2`, so the
  square-sum defect of `quarticA t` minus that of `quarticB t` is `- 12 t^2` (the sign is only a
  consequence of the order of the two triples in the statement).

Every entry stays inside `[1, M]` as soon as `10 t ≤ M` (cubic) resp. `7 t ≤ M` (quartic)
(`cubA_mem`, `cubB_mem`, `quarticA_mem`, `quarticB_mem`), and for `1 ≤ t` no entry of the first
triple equals an entry of the second (`cub_disj`, `quartic_disj`, both stated as
`∀ i j, z.1 i ≠ z.2 j`).  For the cubic family the coefficients `4, 6, 9, 1, 2, 10` are pairwise
distinct, so there all six entries are pairwise distinct; for the quartic family
`quarticB t = (3 t, 6 t, 6 t)` repeats `6 t` inside one triple, so there only the cross version
is asserted.

## The quantitative barrier

`cubic_defect_set` and `quartic_defect_set` state that the set of defect values realised by
admissible pairs over `Icc 1 M` (equal power sum, no shared entry) has at least `M / 10` resp.
`M / 7` distinct elements:

* `cubic_defect_set M`   : there is `S : Finset ℤ` with `S.card = M / 10` such that every `h ∈ S`
  is `wlin z.1 - wlin z.2` for some pair `z` over `Icc 1 M` with equal cube sums and no shared entry;
* `quartic_defect_set M` : the same with `S.card = M / 7` and equal fourth power sums, the defect
  being `wpow 2 z.1 - wpow 2 z.2`.

So the defect set is *linear* in the support size: `Θ M` distinct values.  For the cubic family
that is a positive proportion of the whole possible range (`|defect| ≤ 3 M`); for the quartic
family the possible range is `|defect| ≤ 3 M ^ 2`, but the attained set is still `Θ M`, that is,
still a full factor `M` of distinct parameters.  What this rules out is a route of the shape

  fix the defect, apply a per-defect counting bound, then sum those bounds over the defect set,

because such a route carries a factor `M / 10` resp. `M / 7` from the parameter count.  With a
per-defect bound of the shape `C * M ^ eps * |A| ^ 3` the resulting total is
`Θ (M ^ (1 + eps) * |A| ^ 3)`, whereas the collision thresholds ask for `M ^ (1/4 + eps) * |A| ^ 3`
in the cubic case and `M ^ (1/8 + eps) * |A| ^ 3` in the quartic case; the defect sum is larger
than the target by a factor `M ^ (3/4)` resp. `M ^ (7/8)`.  A saving of that size has to come from
decay *inside* a single defect fibre, not from how many admissible defects there are, and not from
shrinking the admissible defect set.

`cubic_large_defect_set` and `quartic_large_defect_set` sharpen this for small `M`: for
`M < 1296 = 6 ^ 4` every cubic defect `6 t` of the family already exceeds `M ^ (1/4)`, and for
`M < 429981696 = 12 ^ 8` every quartic defect already exceeds `M ^ (1/8)`.  Those are exactly the
two thresholds `M ^ (1/4)` resp. `M ^ (1/8)` that a defect-restricted collision count imposes, so
at least in that small range the restriction on the size of the defect removes none of the
`M / 10` resp. `M / 7` parameters.  No claim is made for larger `M`; the theorems carry the small
range as an explicit hypothesis.

## Direction of the result

This is a **lower bound** construction, not an upper bound.  It exhibits many admissible defect
parameters, hence lower bounds on the size of the defect set.  It proves no counting upper bound,
and says nothing about the number of admissible pairs at one *fixed* defect - that is the fibre the
barrier points at.

## Provenance

Taken from the verification workspace of the Goldbach circle method twin collision tasks
(`work-goldbach/gas/p4/Proof.lean`, namespace `TripleDefect`, sections 4-7).  Only the part that
needs nothing beyond Mathlib is kept: the platform slicing engine and the reductions to the total
energy lived in project modules and are dropped, so this module imports Mathlib alone.

## Main results

* `rpow_inv_lt_of_pow_lt`, `lt_rpow_quarter`, `lt_rpow_eighth`
* `cub_eq_cube_int`, `cub_lin_int`, `cub_disj`, `cubA_mem`, `cubB_mem`, `cub_defect_abs`,
  `cubic_defect_card`, `cubic_pair_good`, `cubic_defect_set`, `cubic_large_defect_set`
* `quartic_eq_four_int`, `quartic_sq_int`, `quartic_disj`, `quarticA_mem`, `quarticB_mem`,
  `quartic_defect_abs`, `quartic_defect_card`, `quartic_pair_good`, `quartic_defect_set`,
  `quartic_large_defect_set`
-/

namespace GoldbachCircleToolkit.PowerSumCollisionBarrier

open Finset

/-- The `k`-th power weight of a triple over `A`. -/
abbrev wpow (A : Finset ℕ) (k : ℕ) (x : Fin 3 → ↥A) : ℤ := ∑ i, ((x i : ℕ) : ℤ) ^ k

/-- The linear (index sum) functional. -/
abbrev wlin (A : Finset ℕ) (x : Fin 3 → ↥A) : ℤ := ∑ i, ((x i : ℕ) : ℤ)

/-! ## 1.  Root extraction, used to certify the large defect property. -/

/-- `y ^ n > x` certifies `x ^ (1 / n) < y` for nonnegative `x`, `y`. -/
theorem rpow_inv_lt_of_pow_lt {x y : ℝ} {n : ℕ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hn : 0 < n)
    (h : x < y ^ n) : x ^ ((1 : ℝ) / (n : ℝ)) < y := by
  have h1 : x ^ ((1 : ℝ) / (n : ℝ)) < (y ^ n) ^ ((1 : ℝ) / (n : ℝ)) :=
    Real.rpow_lt_rpow hx h (by positivity)
  have h2 : (y ^ n) ^ ((1 : ℝ) / (n : ℝ)) = y := by
    rw [← Real.rpow_natCast y n, ← Real.rpow_mul hy]
    have hn0 : ((n : ℝ)) ≠ 0 := by exact_mod_cast hn.ne'
    have hn1 : ((n : ℝ)) * ((1 : ℝ) / (n : ℝ)) = 1 := by
      field_simp
    rw [hn1, Real.rpow_one]
  rwa [h2] at h1

/-- Fourth root version. -/
theorem lt_rpow_quarter {M y : ℕ} (h : M < y ^ 4) :
    (M : ℝ) ^ ((1 : ℝ) / 4) < (y : ℝ) :=
  rpow_inv_lt_of_pow_lt (by positivity) (by positivity) (by norm_num) (by exact_mod_cast h)

/-- Eighth root version. -/
theorem lt_rpow_eighth {M y : ℕ} (h : M < y ^ 8) :
    (M : ℝ) ^ ((1 : ℝ) / 8) < (y : ℝ) :=
  rpow_inv_lt_of_pow_lt (by positivity) (by positivity) (by norm_num) (by exact_mod_cast h)

/-! ## 2.  The cubic family: one primitive identity, `M / 10` defects. -/

/-- First triple of the cubic family. -/
abbrev cubA (t : ℕ) : Fin 3 → ℕ := ![4 * t, 6 * t, 9 * t]

/-- Second triple of the cubic family. -/
abbrev cubB (t : ℕ) : Fin 3 → ℕ := ![t, 2 * t, 10 * t]

theorem cub_eq_cube_int (t : ℕ) :
    (∑ i, ((cubA t i : ℕ) : ℤ) ^ 3) = ∑ i, ((cubB t i : ℕ) : ℤ) ^ 3 := by
  simp [cubA, cubB, Fin.sum_univ_three]
  ring

theorem cub_lin_int (t : ℕ) :
    (∑ i, ((cubA t i : ℕ) : ℤ)) = (∑ i, ((cubB t i : ℕ) : ℤ)) + 6 * (t : ℤ) := by
  simp [cubA, cubB, Fin.sum_univ_three]
  ring

theorem cub_disj (t : ℕ) (ht : 1 ≤ t) (i j : Fin 3) : cubA t i ≠ cubB t j := by
  fin_cases i <;> fin_cases j <;> simp [cubA, cubB] <;> omega

theorem cubA_le (t : ℕ) (i : Fin 3) : cubA t i ≤ 9 * t := by
  fin_cases i <;> simp [cubA] <;> omega

theorem cubB_le (t : ℕ) (i : Fin 3) : cubB t i ≤ 10 * t := by
  fin_cases i <;> simp [cubB] <;> omega

theorem cubA_ge (t : ℕ) (ht : 1 ≤ t) (i : Fin 3) : 1 ≤ cubA t i := by
  fin_cases i <;> simp [cubA] <;> omega

theorem cubB_ge (t : ℕ) (ht : 1 ≤ t) (i : Fin 3) : 1 ≤ cubB t i := by
  fin_cases i <;> simp [cubB] <;> omega

theorem cubA_mem {M t : ℕ} (ht1 : 1 ≤ t) (ht : 10 * t ≤ M) (i : Fin 3) :
    cubA t i ∈ Finset.Icc 1 M :=
  Finset.mem_Icc.mpr ⟨cubA_ge t ht1 i, le_trans (cubA_le t i) (by omega)⟩

theorem cubB_mem {M t : ℕ} (ht1 : 1 ≤ t) (ht : 10 * t ≤ M) (i : Fin 3) :
    cubB t i ∈ Finset.Icc 1 M :=
  Finset.mem_Icc.mpr ⟨cubB_ge t ht1 i, le_trans (cubB_le t i) (by omega)⟩

/-- The defect `6 t` of the cubic family, as a natural number. -/
theorem cub_defect_abs (t : ℕ) : (((6 : ℤ) * (t : ℤ)).natAbs : ℝ) = ((6 * t : ℕ) : ℝ) := by
  have h0 : (6 : ℤ) * (t : ℤ) = ((6 * t : ℕ) : ℤ) := by push_cast; ring
  rw [h0, Int.natAbs_natCast]

/-- The defect set of the cubic family has `M / 10` elements. -/
theorem cubic_defect_card (M : ℕ) :
    ((Finset.Icc 1 (M / 10)).image (fun t : ℕ => (6 : ℤ) * (t : ℤ))).card = M / 10 := by
  have hinj : Set.InjOn (fun t : ℕ => (6 : ℤ) * (t : ℤ)) ↑(Finset.Icc 1 (M / 10)) := by
    intro a _ b _ hab
    have h1 : (a : ℤ) = (b : ℤ) := by
      simp only at hab
      omega
    exact_mod_cast h1
  rw [Finset.card_image_iff.mpr hinj, Nat.card_Icc]
  omega

/-- Each member of the cubic family is an admissible pair with defect `6 t`. -/
theorem cubic_pair_good (M : ℕ) {t : ℕ} (ht : t ∈ Finset.Icc 1 (M / 10)) :
    ∃ z : (Fin 3 → ↥(Finset.Icc 1 M)) × (Fin 3 → ↥(Finset.Icc 1 M)),
      wpow (Finset.Icc 1 M) 3 z.1 = wpow (Finset.Icc 1 M) 3 z.2 ∧
      (∀ i j, z.1 i ≠ z.2 j) ∧
      (6 : ℤ) * (t : ℤ) = wlin (Finset.Icc 1 M) z.1 - wlin (Finset.Icc 1 M) z.2 := by
  have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
  have ht2 : t ≤ M / 10 := (Finset.mem_Icc.mp ht).2
  have h10 : 10 * t ≤ M := by
    have h := (Nat.le_div_iff_mul_le (by norm_num : 0 < 10)).mp ht2
    omega
  refine ⟨(fun i => ⟨cubA t i, cubA_mem ht1 h10 i⟩, fun i => ⟨cubB t i, cubB_mem ht1 h10 i⟩),
    ?_, ?_, ?_⟩
  · have h := cub_eq_cube_int t
    simpa only [wpow] using h
  · intro i j hc
    exact cub_disj t ht1 i j (congrArg Subtype.val hc)
  · show (6 : ℤ) * (t : ℤ) = (∑ i, ((cubA t i : ℕ) : ℤ)) - (∑ i, ((cubB t i : ℕ) : ℤ))
    linarith [cub_lin_int t]

/-- **The cubic defect set is linearly large.**  There are `M / 10` distinct integers,
each the index-sum defect of an admissible pair over `Icc 1 M` with equal cube sums and
no shared entry. -/
theorem cubic_defect_set (M : ℕ) (_hM : 10 ≤ M) :
    ∃ S : Finset ℤ, S.card = M / 10 ∧ ∀ h ∈ S,
      ∃ z : (Fin 3 → ↥(Finset.Icc 1 M)) × (Fin 3 → ↥(Finset.Icc 1 M)),
        wpow (Finset.Icc 1 M) 3 z.1 = wpow (Finset.Icc 1 M) 3 z.2 ∧
        (∀ i j, z.1 i ≠ z.2 j) ∧
        h = wlin (Finset.Icc 1 M) z.1 - wlin (Finset.Icc 1 M) z.2 := by
  refine ⟨(Finset.Icc 1 (M / 10)).image (fun t : ℕ => (6 : ℤ) * (t : ℤ)),
    cubic_defect_card M, ?_⟩
  intro h hh
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hh
  exact cubic_pair_good M ht

/-! ## 3.  The quartic family: `M / 7` defects, from `2 4 7` against `3 6 6`. -/

/-- First triple of the quartic family. -/
abbrev quarticA (t : ℕ) : Fin 3 → ℕ := ![2 * t, 4 * t, 7 * t]

/-- Second triple of the quartic family. -/
abbrev quarticB (t : ℕ) : Fin 3 → ℕ := ![3 * t, 6 * t, 6 * t]

theorem quartic_eq_four_int (t : ℕ) :
    (∑ i, ((quarticA t i : ℕ) : ℤ) ^ 4) = ∑ i, ((quarticB t i : ℕ) : ℤ) ^ 4 := by
  simp [quarticA, quarticB, Fin.sum_univ_three]
  ring

theorem quartic_sq_int (t : ℕ) :
    (∑ i, ((quarticB t i : ℕ) : ℤ) ^ 2)
      = (∑ i, ((quarticA t i : ℕ) : ℤ) ^ 2) + 12 * (t : ℤ) ^ 2 := by
  simp [quarticA, quarticB, Fin.sum_univ_three]
  ring

theorem quartic_disj (t : ℕ) (ht : 1 ≤ t) (i j : Fin 3) : quarticA t i ≠ quarticB t j := by
  fin_cases i <;> fin_cases j <;> simp [quarticA, quarticB] <;> omega

theorem quarticA_le (t : ℕ) (i : Fin 3) : quarticA t i ≤ 7 * t := by
  fin_cases i <;> simp [quarticA] <;> omega

theorem quarticB_le (t : ℕ) (i : Fin 3) : quarticB t i ≤ 7 * t := by
  fin_cases i <;> simp [quarticB] <;> omega

theorem quarticA_ge (t : ℕ) (ht : 1 ≤ t) (i : Fin 3) : 1 ≤ quarticA t i := by
  fin_cases i <;> simp [quarticA] <;> omega

theorem quarticB_ge (t : ℕ) (ht : 1 ≤ t) (i : Fin 3) : 1 ≤ quarticB t i := by
  fin_cases i <;> simp [quarticB] <;> omega

theorem quarticA_mem {M t : ℕ} (ht1 : 1 ≤ t) (ht : 7 * t ≤ M) (i : Fin 3) :
    quarticA t i ∈ Finset.Icc 1 M :=
  Finset.mem_Icc.mpr ⟨quarticA_ge t ht1 i, le_trans (quarticA_le t i) (by omega)⟩

theorem quarticB_mem {M t : ℕ} (ht1 : 1 ≤ t) (ht : 7 * t ≤ M) (i : Fin 3) :
    quarticB t i ∈ Finset.Icc 1 M :=
  Finset.mem_Icc.mpr ⟨quarticB_ge t ht1 i, le_trans (quarticB_le t i) (by omega)⟩

/-- The square sum defect `12 t ^ 2` of the quartic family, as a natural number. -/
theorem quartic_defect_abs (t : ℕ) :
    (((-12 : ℤ) * (t : ℤ) ^ 2).natAbs : ℝ) = ((12 * t ^ 2 : ℕ) : ℝ) := by
  have h0 : (-12 : ℤ) * (t : ℤ) ^ 2 = -(((12 * t ^ 2 : ℕ)) : ℤ) := by push_cast; ring
  rw [h0, Int.natAbs_neg, Int.natAbs_natCast]

/-- The defect set of the quartic family has `M / 7` elements. -/
theorem quartic_defect_card (M : ℕ) :
    ((Finset.Icc 1 (M / 7)).image (fun t : ℕ => (-12 : ℤ) * (t : ℤ) ^ 2)).card = M / 7 := by
  have hinj : Set.InjOn (fun t : ℕ => (-12 : ℤ) * (t : ℤ) ^ 2) ↑(Finset.Icc 1 (M / 7)) := by
    intro a ha b hb hab
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
    have hsq : (a : ℤ) ^ 2 = (b : ℤ) ^ 2 := by
      simp only at hab
      linarith
    have hpos : (0 : ℤ) < (a : ℤ) + (b : ℤ) := by
      have h1 : (1 : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha1
      have h2 : (1 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb1
      linarith
    have h1 : (a : ℤ) = (b : ℤ) := by nlinarith [hsq, hpos]
    exact_mod_cast h1
  rw [Finset.card_image_iff.mpr hinj, Nat.card_Icc]
  omega

/-- Each member of the quartic family is an admissible pair with defect `- 12 t ^ 2`. -/
theorem quartic_pair_good (M : ℕ) {t : ℕ} (ht : t ∈ Finset.Icc 1 (M / 7)) :
    ∃ z : (Fin 3 → ↥(Finset.Icc 1 M)) × (Fin 3 → ↥(Finset.Icc 1 M)),
      wpow (Finset.Icc 1 M) 4 z.1 = wpow (Finset.Icc 1 M) 4 z.2 ∧
      (∀ i j, z.1 i ≠ z.2 j) ∧
      (-12 : ℤ) * (t : ℤ) ^ 2
        = wpow (Finset.Icc 1 M) 2 z.1 - wpow (Finset.Icc 1 M) 2 z.2 := by
  have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
  have ht2 : t ≤ M / 7 := (Finset.mem_Icc.mp ht).2
  have h7 : 7 * t ≤ M := by
    have h := (Nat.le_div_iff_mul_le (by norm_num : 0 < 7)).mp ht2
    omega
  refine ⟨(fun i => ⟨quarticA t i, quarticA_mem ht1 h7 i⟩,
    fun i => ⟨quarticB t i, quarticB_mem ht1 h7 i⟩), ?_, ?_, ?_⟩
  · have h := quartic_eq_four_int t
    simpa only [wpow] using h
  · intro i j hc
    exact quartic_disj t ht1 i j (congrArg Subtype.val hc)
  · show (-12 : ℤ) * (t : ℤ) ^ 2
      = (∑ i, ((quarticA t i : ℕ) : ℤ) ^ 2) - (∑ i, ((quarticB t i : ℕ) : ℤ) ^ 2)
    linarith [quartic_sq_int t]

/-- **The quartic defect set is linearly large.**  There are `M / 7` distinct integers,
each the square-sum defect of an admissible pair over `Icc 1 M` with equal fourth power
sums and no shared entry. -/
theorem quartic_defect_set (M : ℕ) (_hM : 7 ≤ M) :
    ∃ S : Finset ℤ, S.card = M / 7 ∧ ∀ h ∈ S,
      ∃ z : (Fin 3 → ↥(Finset.Icc 1 M)) × (Fin 3 → ↥(Finset.Icc 1 M)),
        wpow (Finset.Icc 1 M) 4 z.1 = wpow (Finset.Icc 1 M) 4 z.2 ∧
        (∀ i j, z.1 i ≠ z.2 j) ∧
        h = wpow (Finset.Icc 1 M) 2 z.1 - wpow (Finset.Icc 1 M) 2 z.2 := by
  refine ⟨(Finset.Icc 1 (M / 7)).image (fun t : ℕ => (-12 : ℤ) * (t : ℤ) ^ 2),
    quartic_defect_card M, ?_⟩
  intro h hh
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hh
  exact quartic_pair_good M ht

/-! ## 4.  The families also realise *large* defects, so the small-defect side condition
`|defect| > M ^ (1/8)`, resp. `> M ^ (1/4)`, does not shrink the defect set in that range. -/

/-- **Cubic: `M / 10` large defects.**  For `M < 1296` every defect `6 t` of the family
already exceeds `M ^ (1/4)`, since `(6 t) ^ 4 >= 6 ^ 4 = 1296 > M`. -/
theorem cubic_large_defect_set (M : ℕ) (_hM : 10 ≤ M) (hM2 : M < 1296) :
    ∃ S : Finset ℤ, S.card = M / 10 ∧ ∀ h ∈ S,
      (M : ℝ) ^ ((1 : ℝ) / 4) < (h.natAbs : ℝ) ∧
      ∃ z : (Fin 3 → ↥(Finset.Icc 1 M)) × (Fin 3 → ↥(Finset.Icc 1 M)),
        wpow (Finset.Icc 1 M) 3 z.1 = wpow (Finset.Icc 1 M) 3 z.2 ∧
        (∀ i j, z.1 i ≠ z.2 j) ∧
        h = wlin (Finset.Icc 1 M) z.1 - wlin (Finset.Icc 1 M) z.2 := by
  refine ⟨(Finset.Icc 1 (M / 10)).image (fun t : ℕ => (6 : ℤ) * (t : ℤ)),
    cubic_defect_card M, ?_⟩
  intro h hh
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hh
  have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
  refine ⟨?_, cubic_pair_good M ht⟩
  rw [cub_defect_abs t]
  refine lt_rpow_quarter (lt_of_lt_of_le hM2 ?_)
  have h6 : (1296 : ℕ) = 6 ^ 4 := by norm_num
  rw [h6]
  exact Nat.pow_le_pow_left (Nat.le_mul_of_pos_right 6 (by omega)) 4

/-- **Quartic: `M / 7` large defects.**  For `M < 12 ^ 8` every defect of the family
already exceeds `M ^ (1/8)`, since `(12 t ^ 2) ^ 8 >= 12 ^ 8 > M`. -/
theorem quartic_large_defect_set (M : ℕ) (_hM : 7 ≤ M) (hM2 : M < 429981696) :
    ∃ S : Finset ℤ, S.card = M / 7 ∧ ∀ h ∈ S,
      (M : ℝ) ^ ((1 : ℝ) / 8) < (h.natAbs : ℝ) ∧
      ∃ z : (Fin 3 → ↥(Finset.Icc 1 M)) × (Fin 3 → ↥(Finset.Icc 1 M)),
        wpow (Finset.Icc 1 M) 4 z.1 = wpow (Finset.Icc 1 M) 4 z.2 ∧
        (∀ i j, z.1 i ≠ z.2 j) ∧
        h = wpow (Finset.Icc 1 M) 2 z.1 - wpow (Finset.Icc 1 M) 2 z.2 := by
  refine ⟨(Finset.Icc 1 (M / 7)).image (fun t : ℕ => (-12 : ℤ) * (t : ℤ) ^ 2),
    quartic_defect_card M, ?_⟩
  intro h hh
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hh
  have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
  refine ⟨?_, quartic_pair_good M ht⟩
  rw [quartic_defect_abs t]
  refine lt_rpow_eighth (lt_of_lt_of_le hM2 ?_)
  have ht2 : (1 : ℕ) ≤ t ^ 2 := by
    calc (1 : ℕ) = 1 ^ 2 := by norm_num
      _ ≤ t ^ 2 := Nat.pow_le_pow_left ht1 2
  have h3 : (12 : ℕ) ≤ 12 * t ^ 2 := Nat.le_mul_of_pos_right 12 (by omega)
  have h4 : (12 : ℕ) ^ 4 ≤ (12 * t ^ 2) ^ 4 := Nat.pow_le_pow_left h3 4
  have h5 : (429981696 : ℕ) = 12 ^ 8 := by norm_num
  rw [h5]
  calc (12 : ℕ) ^ 8 = ((12 : ℕ) ^ 4) ^ 2 := by ring
    _ ≤ ((12 * t ^ 2) ^ 4) ^ 2 := Nat.pow_le_pow_left h4 2
    _ = (12 * t ^ 2) ^ 8 := by ring

end GoldbachCircleToolkit.PowerSumCollisionBarrier
