import Mathlib
/-!
# Window defect aggregation

This module isolates the purely combinatorial core of the *short-window
rigidity* arguments used in the circle-method analysis of the equation
`p1 + p2 + p3 = N`: a uniform bound for the count of pairs at a fixed defect of
an additive functional, combined with a rigidity statement for a second
functional, controls the total number of collisions.

Nothing here mentions polynomials, `Fin 3`, or `Finset Nat`.  The two
functionals are abstract integer-valued functions `F G : α -> ℤ` on an arbitrary
type `α`, and the only datum is a finite set `s` of ordered pairs of `α`.  The
reason for this level of generality is that the arguments below never use the
structure of the ambient objects.  They only

* split a pair set by the exact value of the integer defect `G z.1 - G z.2`,
* count the `2 * H + 1` integer defects of absolute value at most `H`,
* convert a multiplied rigidity bound into a bound by the *floor* of a quotient.

Any situation of the shape *each fixed defective slice is small, plus a window
rigidity forces the defect into a short interval* therefore instantiates this
kit directly; see `window_count_bound_of_linear_rigidity` for the prototype.

## Main results

* `window_defect_bound` -- aggregation: if every exact-defect slice has at most
  `B` elements, then all slices with `|defect| <= H` together have at most
  `(2 * H + 1) * B` elements.
* `window_count_bound_of_linear_rigidity` -- window rigidity: if the collision
  defect becomes small after multiplication by `N`, namely
  `N * |defect| <= 8 * L ^ 2`, then the number of collisions is controlled by
  the division-free estimate `N * card <= (N + 16 * L ^ 2) * B`.
* `window_count_bound_of_mul_rigidity` -- the same statement with an arbitrary
  rigidity constant `K` in place of `8`: `N * card <= (N + 2 * K * L ^ 2) * B`.
* `window_count_bound_of_single_slice` -- the degenerate case in which rigidity
  pins the defect to a single value `h₀`, so no window factor survives.
* `window_count_bound_of_two_slice` -- two conserved quantities: if the pairs
  that collide in `F` and agree on a second invariant `G₂` always have
  `G₁`-defect `h₀`, they still sit in one slice.

## Provenance

The mathematical pattern -- uniform defect slicing composed with short-window
rigidity -- comes from the short-window analysis of the Goldbach circle method
(the study of `p1 + p2 + p3 = N`).  This file is the platform-independent
extraction of that pattern: it imports only `Mathlib` and keeps every numerical
hypothesis explicit and visible, so that the statements can be reused as a
general combinatorial tool instead of depending on any project-local lemma.

## Implementation notes

The layer count in `window_defect_bound` is `Int.card_Icc`, applied to the
interval `[-H, H]`, which has exactly `2 * H + 1` elements.  The rigidity step
converts the multiplied bound into a bound by the *floor* of `K * L ^ 2 / N`
(`Nat.floor_le`, deliberately not a ceiling: a ceiling would overshoot by one
and destroy the constant `N + 2 * K * L ^ 2`).  The final estimate is arranged
multiplicatively (left-hand side `N * card`) so that no division has to be
eliminated anywhere.

The four theorems inside `section Aggregation` -- `window_defect_bound`,
`windowPairs_eq_biUnion`, `window_count_bound_of_mul_rigidity` and
`window_count_bound_of_linear_rigidity` -- need decidable equality on `α`, and
only because they form a `Finset.biUnion` over the defects; every other statement
is stated for a bare `α`.  The pair sets below are `Finset.filter`s whose
predicate is decidable from the order and equality on `ℤ` alone.

The constant `8` in `window_count_bound_of_linear_rigidity` is not arbitrary: it
is the short-window rigidity constant, coming from the estimate
`|N * (sum x - sum y)| <= 8 * L ^ 2` for two triples in `[N, N + L]` whose cubic
values agree, as formalized in `ShortWindowCollisionRigidityKit`.  The generic
`K` version `window_count_bound_of_mul_rigidity` exists so that a caller with a
different rigidity constant can still feed it in; `K = 8` is the specialization
that the cubic window produces.
-/

namespace GoldbachCircleToolkit.WindowDefectAggregation

open Finset

variable {α : Type*}

/-! ## Pair sets -/

/-- The pairs of `s` whose two coordinates carry the same value of `F`.  These
are the *collisions* of the functional `F` inside `s`. -/
def collidePairs (s : Finset (α × α)) (F : α → ℤ) : Finset (α × α) :=
  s.filter (fun z => F z.1 = F z.2)

/-- The pairs of `s` whose `F` values agree and whose `G`-defect is exactly `h`.
These are the *fixed-defect slices*; `h` ranges over the integers. -/
def defectPairs (s : Finset (α × α)) (F G : α → ℤ) (h : ℤ) : Finset (α × α) :=
  s.filter (fun z => F z.1 = F z.2 ∧ G z.1 - G z.2 = h)

/-- The pairs of `s` whose `F` values agree and whose `G`-defect has absolute
value at most `H`.  This is the *window* of width `2 * H + 1` around defect
zero. -/
def windowPairs (s : Finset (α × α)) (F G : α → ℤ) (H : ℕ) : Finset (α × α) :=
  s.filter (fun z => F z.1 = F z.2 ∧ |G z.1 - G z.2| ≤ (H : ℤ))

/-- The pairs of `s` that collide in `F` and agree on a second functional `G₂`.
This is the pair set of a *two-invariant* collision. -/
def collidePairsWith (s : Finset (α × α)) (F G₂ : α → ℤ) : Finset (α × α) :=
  s.filter (fun z => F z.1 = F z.2 ∧ G₂ z.1 = G₂ z.2)

/-! ## Elementary inclusions -/

theorem windowPairs_subset (s : Finset (α × α)) (F G : α → ℤ) (H : ℕ) :
    windowPairs s F G H ⊆ s :=
  filter_subset _ _

theorem collidePairs_subset (s : Finset (α × α)) (F : α → ℤ) :
    collidePairs s F ⊆ s :=
  filter_subset _ _

theorem collidePairsWith_subset (s : Finset (α × α)) (F G₂ : α → ℤ) :
    collidePairsWith s F G₂ ⊆ collidePairs s F := by
  intro z hz
  have hz' : z ∈ s ∧ F z.1 = F z.2 ∧ G₂ z.1 = G₂ z.2 := by
    simpa only [collidePairsWith, mem_filter] using hz
  exact mem_filter.mpr ⟨hz'.1, hz'.2.1⟩

/-- The window of radius `H` consists of collisions: the `F`-equality is part of
both definitions. -/
theorem windowPairs_subset_collidePairs (s : Finset (α × α)) (F G : α → ℤ) (H : ℕ) :
    windowPairs s F G H ⊆ collidePairs s F := by
  intro z hz
  have hz' : z ∈ s ∧ F z.1 = F z.2 ∧ |G z.1 - G z.2| ≤ (H : ℤ) := by
    simpa only [windowPairs, mem_filter] using hz
  exact mem_filter.mpr ⟨hz'.1, hz'.2.1⟩

/-- The window is monotone in its radius. -/
theorem windowPairs_mono {s : Finset (α × α)} {F G : α → ℤ} {H₁ H₂ : ℕ} (h : H₁ ≤ H₂) :
    windowPairs s F G H₁ ⊆ windowPairs s F G H₂ := by
  intro z hz
  have hz' : z ∈ s ∧ F z.1 = F z.2 ∧ |G z.1 - G z.2| ≤ (H₁ : ℤ) := by
    simpa only [windowPairs, mem_filter] using hz
  have hcast : (H₁ : ℤ) ≤ (H₂ : ℤ) := by exact_mod_cast h
  exact mem_filter.mpr ⟨hz'.1, hz'.2.1, le_trans hz'.2.2 hcast⟩

/-! ## Numeric core: from a multiplied bound to a floor bound -/

/-- If the defect is small after multiplication by `N`, then it is at most the
*floor* of `K * L ^ 2 / N`.  A ceiling would give one extra layer and would
break the numerical constant of `window_count_bound_of_mul_rigidity`. -/
theorem abs_le_floor_of_mul_abs_le {N L : ℕ} (K : ℕ) (hN : 1 ≤ N) {d : ℤ}
    (h : (N : ℤ) * |d| ≤ (K : ℤ) * (L : ℤ) ^ 2) :
    |d| ≤ ((Nat.floor ((K : ℝ) * (L : ℝ) ^ 2 / (N : ℝ)) : ℕ) : ℤ) := by
  have hmul : (N : ℤ) * ((d.natAbs : ℕ) : ℤ) ≤ (K : ℤ) * (L : ℤ) ^ 2 := by
    rwa [← Int.natCast_natAbs d] at h
  have hNr : (0 : ℝ) < (N : ℝ) := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hreal : ((d.natAbs : ℕ) : ℝ) ≤ (K : ℝ) * (L : ℝ) ^ 2 / (N : ℝ) := by
    rw [le_div_iff₀ hNr]
    have hc : (((N : ℤ) * ((d.natAbs : ℕ) : ℤ) : ℤ) : ℝ) ≤ (((K : ℤ) * (L : ℤ) ^ 2 : ℤ) : ℝ) :=
      Int.cast_le.mpr hmul
    have e1 : (((N : ℤ) * ((d.natAbs : ℕ) : ℤ) : ℤ) : ℝ) = (N : ℝ) * ((d.natAbs : ℕ) : ℝ) := by
      simp only [Int.cast_mul, Int.cast_natCast]
    have e2 : ((((K : ℤ) * (L : ℤ) ^ 2 : ℤ)) : ℝ) = (K : ℝ) * (L : ℝ) ^ 2 := by
      push_cast
      ring
    rw [e1, e2] at hc
    linarith only [hc]
  have hfloor : d.natAbs ≤ Nat.floor ((K : ℝ) * (L : ℝ) ^ 2 / (N : ℝ)) := Nat.le_floor hreal
  rw [← Int.natCast_natAbs d]
  exact_mod_cast hfloor

/-- The number `2 * floor (K * L ^ 2 / N) + 1` of admissible layers, multiplied
by `N`, is at most `N + 2 * K * L ^ 2`.  This is the step that keeps the final
estimate free of division. -/
theorem window_factor_floor (N L K : ℕ) (hN : 1 ≤ N) :
    (N : ℝ) * (2 * ((Nat.floor ((K : ℝ) * (L : ℝ) ^ 2 / (N : ℝ)) : ℕ) : ℝ) + 1)
      ≤ (N : ℝ) + 2 * (K : ℝ) * (L : ℝ) ^ 2 := by
  have hNr : (0 : ℝ) < (N : ℝ) := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hfl : ((Nat.floor ((K : ℝ) * (L : ℝ) ^ 2 / (N : ℝ)) : ℕ) : ℝ)
      ≤ (K : ℝ) * (L : ℝ) ^ 2 / (N : ℝ) :=
    Nat.floor_le (div_nonneg (by positivity) (le_of_lt hNr))
  have hkey : 2 * ((Nat.floor ((K : ℝ) * (L : ℝ) ^ 2 / (N : ℝ)) : ℕ) : ℝ) + 1
      ≤ 1 + 2 * (K : ℝ) * (L : ℝ) ^ 2 / (N : ℝ) := by
    have e : 2 * ((K : ℝ) * (L : ℝ) ^ 2 / (N : ℝ)) = 2 * (K : ℝ) * (L : ℝ) ^ 2 / (N : ℝ) := by
      ring
    linarith only [hfl, e]
  have hNz : (N : ℝ) ≠ 0 := ne_of_gt hNr
  calc (N : ℝ) * (2 * ((Nat.floor ((K : ℝ) * (L : ℝ) ^ 2 / (N : ℝ)) : ℕ) : ℝ) + 1)
      ≤ (N : ℝ) * (1 + 2 * (K : ℝ) * (L : ℝ) ^ 2 / (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hkey (le_of_lt hNr)
    _ = (N : ℝ) + 2 * (K : ℝ) * (L : ℝ) ^ 2 := by
        field_simp

/-! ## Theorem A: aggregation over the defect slices -/

section Aggregation

variable [DecidableEq α]

/-- **Aggregation (defect counting).**

If every fixed-`G`-defect slice of `s` at `F`-collisions contains at most `B`
pairs, then the pairs whose defect has absolute value at most `H` number at most
`(2 * H + 1) * B`: the window is the union of its `2 * H + 1` slices, one for
each admissible integer defect. -/
theorem window_defect_bound (s : Finset (α × α)) (F G : α → ℤ) (B : ℝ) (H : ℕ)
    (hB : ∀ h : ℤ,
      ((s.filter (fun z => F z.1 = F z.2 ∧ G z.1 - G z.2 = h)).card : ℝ) ≤ B) :
    ((windowPairs s F G H).card : ℝ) ≤ (2 * (H : ℝ) + 1) * B := by
  classical
  set S : Finset ℤ := Finset.Icc (-(H : ℤ)) (H : ℤ) with hS
  have hBnn : (0 : ℝ) ≤ B := (Nat.cast_nonneg _).trans (hB 0)
  have hsub : windowPairs s F G H ⊆
      S.biUnion (fun h => s.filter (fun z => F z.1 = F z.2 ∧ G z.1 - G z.2 = h)) := by
    intro z hz
    have hz' : z ∈ s ∧ F z.1 = F z.2 ∧ |G z.1 - G z.2| ≤ (H : ℤ) := by
      simpa only [windowPairs, mem_filter] using hz
    exact mem_biUnion.mpr
      ⟨G z.1 - G z.2, by rw [hS]; exact mem_Icc.mpr (abs_le.mp hz'.2.2),
       mem_filter.mpr ⟨hz'.1, hz'.2.1, rfl⟩⟩
  have hstep1 : ((windowPairs s F G H).card : ℝ)
      ≤ ∑ h ∈ S, ((s.filter (fun z => F z.1 = F z.2 ∧ G z.1 - G z.2 = h)).card : ℝ) := by
    have hnu : ((S.biUnion
          (fun h => s.filter (fun z => F z.1 = F z.2 ∧ G z.1 - G z.2 = h))).card : ℝ)
        ≤ ∑ h ∈ S, ((s.filter (fun z => F z.1 = F z.2 ∧ G z.1 - G z.2 = h)).card : ℝ) := by
      have hb := card_biUnion_le (s := S)
        (t := fun h => s.filter (fun z => F z.1 = F z.2 ∧ G z.1 - G z.2 = h))
      exact_mod_cast hb
    have hcard : ((windowPairs s F G H).card : ℝ)
        ≤ ((S.biUnion
            (fun h => s.filter (fun z => F z.1 = F z.2 ∧ G z.1 - G z.2 = h))).card : ℝ) := by
      exact_mod_cast card_le_card hsub
    exact hcard.trans hnu
  have hstep2 : ∑ h ∈ S, ((s.filter (fun z => F z.1 = F z.2 ∧ G z.1 - G z.2 = h)).card : ℝ)
      ≤ ∑ h ∈ S, B :=
    sum_le_sum (fun h _ => hB h)
  have hstep3 : ∑ h ∈ S, B = (S.card : ℝ) * B := by
    rw [sum_const, nsmul_eq_mul]
  have hScard : S.card ≤ 2 * H + 1 := by
    rw [hS, Int.card_Icc]
    have he : ((H : ℤ) + 1 - (-(H : ℤ))) = ((2 * H + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [he]
    simp
  calc ((windowPairs s F G H).card : ℝ)
      ≤ ∑ h ∈ S, ((s.filter (fun z => F z.1 = F z.2 ∧ G z.1 - G z.2 = h)).card : ℝ) := hstep1
    _ ≤ ∑ h ∈ S, B := hstep2
    _ = (S.card : ℝ) * B := hstep3
    _ ≤ (2 * (H : ℝ) + 1) * B := by
        refine mul_le_mul_of_nonneg_right ?_ hBnn
        exact_mod_cast hScard

/-- The window is *exactly* the union of its exact-defect slices, indexed by the
admissible defects `[-H, H]`.  This is the structural statement behind
`window_defect_bound`. -/
theorem windowPairs_eq_biUnion (s : Finset (α × α)) (F G : α → ℤ) (H : ℕ) :
    windowPairs s F G H
      = (Finset.Icc (-(H : ℤ)) (H : ℤ)).biUnion (fun h => defectPairs s F G h) := by
  classical
  ext z
  constructor
  · intro hz
    have hz' : z ∈ s ∧ F z.1 = F z.2 ∧ |G z.1 - G z.2| ≤ (H : ℤ) := by
      simpa only [windowPairs, mem_filter] using hz
    exact mem_biUnion.mpr
      ⟨G z.1 - G z.2, mem_Icc.mpr (abs_le.mp hz'.2.2),
       mem_filter.mpr ⟨hz'.1, hz'.2.1, rfl⟩⟩
  · intro hz
    obtain ⟨h, hh, hzh⟩ := mem_biUnion.mp hz
    have hzh' : z ∈ s ∧ F z.1 = F z.2 ∧ G z.1 - G z.2 = h := by
      simpa only [defectPairs, mem_filter] using hzh
    have hmem : -(H : ℤ) ≤ G z.1 - G z.2 ∧ G z.1 - G z.2 ≤ (H : ℤ) := by
      rw [hzh'.2.2]
      exact mem_Icc.mp hh
    exact mem_filter.mpr ⟨hzh'.1, hzh'.2.1, abs_le.mpr hmem⟩

/-! ## Theorem B: linear rigidity implies a collision count bound -/

/-- **Window rigidity with a general constant.**

Assume every collision of `F` inside `s` has its `G`-defect squeezed into the
interval of radius `K * L ^ 2 / N` after multiplication by `N > 0`, and that each
fixed-defect slice is bounded by `B`.  Then the collisions are bounded by the
window estimate `N * card <= (N + 2 * K * L ^ 2) * B`.

The rigidity hypothesis is reduced to a *floor* bound for the defect, and the
layer count `2 * floor (K * L ^ 2 / N) + 1` is paid for by `1 + 2 * K * L ^ 2 / N`
after clearing the denominator; this is why the conclusion is recorded in the
multiplication shape, which needs no division. -/
theorem window_count_bound_of_mul_rigidity
    (s : Finset (α × α)) (F G : α → ℤ) (B : ℝ)
    (N : ℕ) (hN : 1 ≤ N) (K : ℕ) (L : ℕ)
    (hB : ∀ h : ℤ,
      ((s.filter (fun z => F z.1 = F z.2 ∧ G z.1 - G z.2 = h)).card : ℝ) ≤ B)
    (hrigid : ∀ z ∈ collidePairs s F, |(N : ℤ) * (G z.1 - G z.2)| ≤ (K : ℤ) * (L : ℤ) ^ 2) :
    (N : ℝ) * ((collidePairs s F).card : ℝ)
      ≤ ((N : ℝ) + 2 * (K : ℝ) * (L : ℝ) ^ 2) * B := by
  classical
  set Hd : ℕ := Nat.floor ((K : ℝ) * (L : ℝ) ^ 2 / (N : ℝ)) with hHd
  have hBnn : (0 : ℝ) ≤ B := (Nat.cast_nonneg _).trans (hB 0)
  have hNr : (0 : ℝ) < (N : ℝ) := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hN0 : (0 : ℤ) ≤ (N : ℤ) := by
    have h1 : (1 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN
    linarith
  have hsub : collidePairs s F ⊆ windowPairs s F G Hd := by
    intro z hz
    have hz' : z ∈ s ∧ F z.1 = F z.2 := by
      simpa only [collidePairs, mem_filter] using hz
    have hr := hrigid z hz
    have hprod : (N : ℤ) * |G z.1 - G z.2| ≤ (K : ℤ) * (L : ℤ) ^ 2 := by
      rw [abs_mul, abs_of_nonneg hN0] at hr
      exact hr
    have hb := abs_le_floor_of_mul_abs_le (N := N) (L := L) K hN hprod
    exact mem_filter.mpr ⟨hz'.1, hz'.2, by simpa only [hHd] using hb⟩
  have hcard : ((collidePairs s F).card : ℝ) ≤ ((windowPairs s F G Hd).card : ℝ) := by
    exact_mod_cast card_le_card hsub
  have hwin := window_defect_bound s F G B Hd hB
  have hfin : ((collidePairs s F).card : ℝ) ≤ (2 * (Hd : ℝ) + 1) * B := hcard.trans hwin
  have hkey : (N : ℝ) * (2 * (Hd : ℝ) + 1) ≤ (N : ℝ) + 2 * (K : ℝ) * (L : ℝ) ^ 2 := by
    rw [hHd]
    exact window_factor_floor N L K hN
  calc (N : ℝ) * ((collidePairs s F).card : ℝ)
      ≤ (N : ℝ) * ((2 * (Hd : ℝ) + 1) * B) := mul_le_mul_of_nonneg_left hfin (le_of_lt hNr)
    _ = ((N : ℝ) * (2 * (Hd : ℝ) + 1)) * B := by ring
    _ ≤ ((N : ℝ) + 2 * (K : ℝ) * (L : ℝ) ^ 2) * B :=
        mul_le_mul_of_nonneg_right hkey hBnn

/-- **Window rigidity (short-window form).**

If the collisions of `F` inside `s` satisfy `N * |G z.1 - G z.2| <= 8 * L ^ 2`
-- the shape in which a short window `[N, N + L]` pins down the defect of a
cubic weight -- and each fixed-defect slice is bounded by `B`, then the
collisions are bounded by

`N * card <= (N + 16 * L ^ 2) * B`,

which is the division-free form of `card <= (1 + 16 * L ^ 2 / N) * B`. -/
theorem window_count_bound_of_linear_rigidity
    (s : Finset (α × α)) (F G : α → ℤ) (B : ℝ)
    (N : ℕ) (hN : 1 ≤ N) (L : ℕ)
    (hB : ∀ h : ℤ,
      ((s.filter (fun z => F z.1 = F z.2 ∧ G z.1 - G z.2 = h)).card : ℝ) ≤ B)
    (hrigid : ∀ z ∈ collidePairs s F, |(N : ℤ) * (G z.1 - G z.2)| ≤ 8 * (L : ℤ) ^ 2) :
    (N : ℝ) * ((collidePairs s F).card : ℝ)
      ≤ ((N : ℝ) + 16 * (L : ℝ) ^ 2) * B := by
  have hgen := window_count_bound_of_mul_rigidity s F G B N hN 8 L hB
    (by
      intro z hz
      simpa using hrigid z hz)
  have e : (N : ℝ) + 2 * ((8 : ℕ) : ℝ) * (L : ℝ) ^ 2 = (N : ℝ) + 16 * (L : ℝ) ^ 2 := by
    push_cast
    ring
  rwa [e] at hgen

end Aggregation

/-! ## Theorem C: a single slice -/

/-- **A single exact defect.**

If every collision of `F` inside `s` has the *same* `G`-defect `h₀`, then the
collisions are contained in the single slice at `h₀` and inherit its budget `B`
without any window factor. -/
theorem window_count_bound_of_single_slice
    (s : Finset (α × α)) (F G : α → ℤ) (B : ℝ) (h₀ : ℤ)
    (hB : ((s.filter (fun z => F z.1 = F z.2 ∧ G z.1 - G z.2 = h₀)).card : ℝ) ≤ B)
    (hsingle : ∀ z ∈ collidePairs s F, G z.1 - G z.2 = h₀) :
    ((collidePairs s F).card : ℝ) ≤ B := by
  classical
  have hsub : collidePairs s F ⊆ s.filter (fun z => F z.1 = F z.2 ∧ G z.1 - G z.2 = h₀) := by
    intro z hz
    have hz' : z ∈ s ∧ F z.1 = F z.2 := by
      simpa only [collidePairs, mem_filter] using hz
    exact mem_filter.mpr ⟨hz'.1, hz'.2, hsingle z hz⟩
  have hcard : ((collidePairs s F).card : ℝ)
      ≤ ((s.filter (fun z => F z.1 = F z.2 ∧ G z.1 - G z.2 = h₀)).card : ℝ) := by
    exact_mod_cast card_le_card hsub
  exact hcard.trans hB

/-- **A single exact defect, in vanished form.**  The case `h₀ = 0` of
`window_count_bound_of_single_slice`: if no collision moves `G` at all, the
collisions inherit the budget of the diagonal slice. -/
theorem window_count_bound_of_equal
    (s : Finset (α × α)) (F G : α → ℤ) (B : ℝ)
    (hB : ((s.filter (fun z => F z.1 = F z.2 ∧ G z.1 = G z.2)).card : ℝ) ≤ B)
    (hsingle : ∀ z ∈ collidePairs s F, G z.1 = G z.2) :
    ((collidePairs s F).card : ℝ) ≤ B := by
  classical
  have hsub : collidePairs s F ⊆ s.filter (fun z => F z.1 = F z.2 ∧ G z.1 = G z.2) := by
    intro z hz
    have hz' : z ∈ s ∧ F z.1 = F z.2 := by
      simpa only [collidePairs, mem_filter] using hz
    exact mem_filter.mpr ⟨hz'.1, hz'.2, hsingle z hz⟩
  have hcard : ((collidePairs s F).card : ℝ)
      ≤ ((s.filter (fun z => F z.1 = F z.2 ∧ G z.1 = G z.2)).card : ℝ) := by
    exact_mod_cast card_le_card hsub
  exact hcard.trans hB

/-! ## Theorem D: composing two rigidity statements -/

/-- **Two conserved quantities still land in one slice.**

Suppose the pairs that collide in `F` *and* agree on a second invariant `G₂` are
known -- by a second rigidity argument -- to have a constant `G₁`-defect `h₀`.
Then this two-invariant collision set is contained in the single `G₁`-slice at
`h₀`, so it inherits that slice's budget `B` with no window factor. -/
theorem window_count_bound_of_two_slice
    (s : Finset (α × α)) (F G₁ G₂ : α → ℤ) (B : ℝ) (h₀ : ℤ)
    (hB : ((s.filter (fun z => F z.1 = F z.2 ∧ G₁ z.1 - G₁ z.2 = h₀)).card : ℝ) ≤ B)
    (hboth : ∀ z ∈ s, F z.1 = F z.2 → G₂ z.1 = G₂ z.2 → G₁ z.1 - G₁ z.2 = h₀) :
    ((collidePairsWith s F G₂).card : ℝ) ≤ B := by
  classical
  have hsub : collidePairsWith s F G₂ ⊆
      s.filter (fun z => F z.1 = F z.2 ∧ G₁ z.1 - G₁ z.2 = h₀) := by
    intro z hz
    have hz' : z ∈ s ∧ F z.1 = F z.2 ∧ G₂ z.1 = G₂ z.2 := by
      simpa only [collidePairsWith, mem_filter] using hz
    exact mem_filter.mpr ⟨hz'.1, hz'.2.1, hboth z hz'.1 hz'.2.1 hz'.2.2⟩
  have hcard : ((collidePairsWith s F G₂).card : ℝ)
      ≤ ((s.filter (fun z => F z.1 = F z.2 ∧ G₁ z.1 - G₁ z.2 = h₀)).card : ℝ) := by
    exact_mod_cast card_le_card hsub
  exact hcard.trans hB

end GoldbachCircleToolkit.WindowDefectAggregation
