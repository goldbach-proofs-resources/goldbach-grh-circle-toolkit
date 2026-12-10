import Mathlib

/-!
# Assembling DI Proposition 3, estimate (1.27)

`DIProposition3OscillatoryKit` formalises the printed pages 256--257 route to
(1.27) for `c ≦ N^{1−ε}` and states the final estimate as the unproved `Prop`
`proposition3Estimate127`.  `DIProposition3RangeKit` proves the complementary
range `N^{1−ε} ≤ c < N` from (1.26).  The frozen statement of (1.27) itself is
**not** proved in the upstream tree: no `_holds` theorem for
`proposition3Estimate127` exists there.

This module is the assembly.  It does **not** prove (1.27) either; it supplies
one of the steps that the upstream route leaves open, namely the one that the
docstring of `DIProposition3OscillatoryKit.diShiftedRowSum_le` records as not
formalised there.

## What this file contains

`DIProposition3OscillatoryKit.diShiftedRowSum_le` bounds, for a fixed shift `r`,

`∑_{m ∈ s} ‖b m‖ · ‖b (m + r)‖ ≤ (∑_{m ∈ s} ‖b m‖² + ∑_{m ∈ s} ‖b (m + r)‖²) / 2`,

and its docstring records that reaching the module's intermediate
`∑_{m₁ ≠ m₂} ‖b m₁‖ · ‖b m₂‖ · gcd(m₁ − m₂, c) / |m₁ − m₂| ≪ N^ε ‖b_N‖₂²`
still needs one further step: after summing over `r`, the shifted energy
`∑_{m ∈ s} ‖b (m + r)‖²` has to be replaced by the energy of a single block.

The intermediate is stated with `‖b_N‖₂² = ∑_{n ∈ dyadicIndices N} ‖b n‖²`, the
energy over `dyadicIndices N = {n : N < n ≤ 2N}` alone.  The upstream docstring
phrases the missing step with a fixed index set `s` and an unsubscripted `‖b‖₂²`
on the right.  With a fixed `s`, the hypothesis that compares the shifted energy
with a single ambient energy is `s + r ⊆ T`, and requiring it for all `r ∈ R`
forces `T` to contain the enlarged block `⋃_{r ∈ R} (s + r)`, whose energy is
not `‖b_N‖₂²`.  This file therefore corrects the upstream phrasing: the form
that actually yields `‖b_N‖₂²` restricts, for each shift `r`, to the indices
`m ∈ s` with `m + r ∈ s`, so that both the restricted set and its translate lie
in `s` and `T = s` is admissible.

The alternative route to the same end is to keep `s` fixed and add a support
hypothesis `∀ n ∉ s, b n = 0`.  This file does not take that route: the family
form below needs no support hypothesis and loses no term of the row-sum
intermediate.

`shifted_energy_row_sum_le` and `shifted_product_row_sum_le` are therefore
stated for a family `S : ℕ → Finset ℕ` of index sets, and
`shifted_product_row_sum_le_of_subset` is the instance with
`S r = {m ∈ s | m + r ∈ s}` and `T = s`.
`shifted_product_row_sum_le_of_weight_sum` then replaces the weight sum
`∑_{r ∈ R} w r` by any upper bound for it, which is the form the intermediate
consumes.

All four are pure finite-sum inequalities: no large-sieve, spectral or
arithmetic input is hidden in a definition, and none of them mentions `c`, `N`,
`θ` or the cusp parameters.

## What this file does not contain

Nothing here bounds `∑_r w r`, nothing here uses the arithmetic of
`gcd(m₁ − m₂, c)`, and nothing here assembles `proposition3Estimate127`.
-/

public section

open scoped BigOperators

open Classical

namespace GoldbachCircleToolkit

namespace DIProposition3Assembly

/-! ## 1. The shifted-block energy step -/

/-- For every shift `r ∈ R`, the energy of the shifted block `S r + r` is at
most the energy of the ambient block `T`, provided `S r + r ⊆ T`.  Summing
against a nonnegative weight therefore replaces the shifted energies by a
single ambient energy:

`∑_{r ∈ R} w r · ∑_{m ∈ S r} ‖b (m + r)‖² ≤ (∑_{r ∈ R} w r) · ∑_{n ∈ T} ‖b n‖²`. -/
theorem shifted_energy_row_sum_le (S : ℕ → Finset ℕ) (R T : Finset ℕ)
    (b : ℕ → ℂ) (w : ℕ → ℝ)
    (hw : ∀ r, 0 ≤ w r)
    (hT : ∀ r ∈ R, ∀ m ∈ S r, m + r ∈ T) :
    ∑ r ∈ R, w r * (∑ m ∈ S r, ‖b (m + r)‖ ^ 2) ≤
      (∑ r ∈ R, w r) * (∑ n ∈ T, ‖b n‖ ^ 2) := by
  have hinner : ∀ r ∈ R, ∑ m ∈ S r, ‖b (m + r)‖ ^ 2 ≤ ∑ n ∈ T, ‖b n‖ ^ 2 := by
    intro r hr
    have hinj : Set.InjOn (fun m : ℕ => m + r) ↑(S r) := by
      intro x _ y _ h
      exact Nat.add_right_cancel h
    have himg : ∑ n ∈ (S r).image (fun m : ℕ => m + r), ‖b n‖ ^ 2 =
        ∑ m ∈ S r, ‖b (m + r)‖ ^ 2 := Finset.sum_image hinj
    rw [← himg]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro n hn
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
      exact hT r hr m hm
    · intro n _ _
      exact sq_nonneg _
  calc ∑ r ∈ R, w r * (∑ m ∈ S r, ‖b (m + r)‖ ^ 2)
      ≤ ∑ r ∈ R, w r * (∑ n ∈ T, ‖b n‖ ^ 2) := by
        refine Finset.sum_le_sum fun r hr => ?_
        exact mul_le_mul_of_nonneg_left (hinner r hr) (hw r)
    _ = (∑ r ∈ R, w r) * (∑ n ∈ T, ‖b n‖ ^ 2) := by
        rw [← Finset.sum_mul]

/-- The per-shift bound `‖b m‖ · ‖b (m + r)‖ ≤ (‖b m‖² + ‖b (m + r)‖²) / 2`
combined with `shifted_energy_row_sum_le`, in the form the row-sum intermediate
of printed page 257 consumes:

`∑_{r ∈ R} w r · ∑_{m ∈ S r} ‖b m‖ · ‖b (m + r)‖ ≤ (∑_{r ∈ R} w r) · ∑_{n ∈ T} ‖b n‖²`.

The ambient block `T` must contain `S r` and `S r + r` for every `r ∈ R`. -/
theorem shifted_product_row_sum_le (S : ℕ → Finset ℕ) (R T : Finset ℕ)
    (b : ℕ → ℂ) (w : ℕ → ℝ)
    (hw : ∀ r, 0 ≤ w r)
    (hsT : ∀ r ∈ R, ∀ m ∈ S r, m ∈ T)
    (hT : ∀ r ∈ R, ∀ m ∈ S r, m + r ∈ T) :
    ∑ r ∈ R, w r * (∑ m ∈ S r, ‖b m‖ * ‖b (m + r)‖) ≤
      (∑ r ∈ R, w r) * (∑ n ∈ T, ‖b n‖ ^ 2) := by
  have hE : ∀ r ∈ R, ∑ m ∈ S r, ‖b m‖ ^ 2 ≤ ∑ n ∈ T, ‖b n‖ ^ 2 := by
    intro r hr
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro m hm
      exact hsT r hr m hm
    · intro n _ _
      exact sq_nonneg _
  have hinner : ∀ r ∈ R, ∑ m ∈ S r, ‖b m‖ * ‖b (m + r)‖ ≤ ∑ n ∈ T, ‖b n‖ ^ 2 := by
    intro r hr
    have hpt : ∀ m ∈ S r, ‖b m‖ * ‖b (m + r)‖ ≤
        (‖b m‖ ^ 2 + ‖b (m + r)‖ ^ 2) / 2 := by
      intro m _
      have hsq : 0 ≤ (‖b m‖ - ‖b (m + r)‖) ^ 2 := sq_nonneg _
      nlinarith
    have hsum : ∑ m ∈ S r, ‖b m‖ * ‖b (m + r)‖ ≤
        ((∑ m ∈ S r, ‖b m‖ ^ 2) + (∑ m ∈ S r, ‖b (m + r)‖ ^ 2)) / 2 := by
      calc ∑ m ∈ S r, ‖b m‖ * ‖b (m + r)‖
          ≤ ∑ m ∈ S r, (‖b m‖ ^ 2 + ‖b (m + r)‖ ^ 2) / 2 := Finset.sum_le_sum hpt
        _ = ((∑ m ∈ S r, ‖b m‖ ^ 2) + (∑ m ∈ S r, ‖b (m + r)‖ ^ 2)) / 2 := by
            rw [← Finset.sum_div, Finset.sum_add_distrib]
    have hshift : ∑ m ∈ S r, ‖b (m + r)‖ ^ 2 ≤ ∑ n ∈ T, ‖b n‖ ^ 2 := by
      have hinj : Set.InjOn (fun m : ℕ => m + r) ↑(S r) := by
        intro x _ y _ h
        exact Nat.add_right_cancel h
      have himg : ∑ n ∈ (S r).image (fun m : ℕ => m + r), ‖b n‖ ^ 2 =
          ∑ m ∈ S r, ‖b (m + r)‖ ^ 2 := Finset.sum_image hinj
      rw [← himg]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro n hn
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
        exact hT r hr m hm
      · intro n _ _
        exact sq_nonneg _
    linarith [hE r hr, hsum, hshift]
  calc ∑ r ∈ R, w r * (∑ m ∈ S r, ‖b m‖ * ‖b (m + r)‖)
      ≤ ∑ r ∈ R, w r * (∑ n ∈ T, ‖b n‖ ^ 2) := by
        refine Finset.sum_le_sum fun r hr => ?_
        exact mul_le_mul_of_nonneg_left (hinner r hr) (hw r)
    _ = (∑ r ∈ R, w r) * (∑ n ∈ T, ‖b n‖ ^ 2) := by
        rw [← Finset.sum_mul]

/-- The instance used by the row-sum intermediate: for each shift `r`, restrict
to the indices `m ∈ s` with `m + r ∈ s`.  Both the restricted set and its
translate then lie in `s`, so the ambient energy is the energy of `s` itself:

`∑_{r ∈ R} w r · ∑_{m ∈ s, m + r ∈ s} ‖b m‖ · ‖b (m + r)‖ ≤ (∑_{r ∈ R} w r) · ∑_{n ∈ s} ‖b n‖²`.

With `s = DIHybridLargeSieve.dyadicIndices N` the right-hand energy is
`DIProposition3.proposition3CoefficientEnergy N b`. -/
theorem shifted_product_row_sum_le_of_subset (s R : Finset ℕ) (b : ℕ → ℂ)
    (w : ℕ → ℝ) (hw : ∀ r, 0 ≤ w r) :
    ∑ r ∈ R, w r *
        (∑ m ∈ s.filter (fun m => m + r ∈ s), ‖b m‖ * ‖b (m + r)‖) ≤
      (∑ r ∈ R, w r) * (∑ n ∈ s, ‖b n‖ ^ 2) := by
  refine shifted_product_row_sum_le
    (fun r => s.filter (fun m => m + r ∈ s)) R s b w hw ?_ ?_
  · intro r _ m hm
    exact (Finset.mem_filter.mp hm).1
  · intro r _ m hm
    exact (Finset.mem_filter.mp hm).2

/-- `shifted_product_row_sum_le_of_subset` with the weight sum replaced by any
upper bound `W` for it:

`∑_{r ∈ R} w r · ∑_{m ∈ s, m + r ∈ s} ‖b m‖ · ‖b (m + r)‖ ≤ W · ∑_{n ∈ s} ‖b n‖²`.

This is the form the row-sum intermediate consumes: the caller supplies the
bound on `∑_r w r`.  For `w r = gcd(r, c) / r` that bound is upstream
`DIProposition3OscillatoryKit.gcd_harmonic_row_sum_le` combined with
`ArithmeticDivisorConstantsKit.divisor_card_le_rpow`; this file duplicates
neither of them, and no nonnegativity hypothesis on `W` is needed because
`∑_r w r ≤ W` and `0 ≤ ∑_r w r` already give it. -/
theorem shifted_product_row_sum_le_of_weight_sum (s R : Finset ℕ) (b : ℕ → ℂ)
    (w : ℕ → ℝ) (hw : ∀ r, 0 ≤ w r) {W : ℝ}
    (hW : ∑ r ∈ R, w r ≤ W) :
    ∑ r ∈ R, w r *
        (∑ m ∈ s.filter (fun m => m + r ∈ s), ‖b m‖ * ‖b (m + r)‖) ≤
      W * (∑ n ∈ s, ‖b n‖ ^ 2) := by
  have hE : 0 ≤ ∑ n ∈ s, ‖b n‖ ^ 2 := Finset.sum_nonneg fun n _ => sq_nonneg _
  exact (shifted_product_row_sum_le_of_subset s R b w hw).trans
    (mul_le_mul_of_nonneg_right hW hE)

end DIProposition3Assembly

end GoldbachCircleToolkit
