/-
Discrete summation by parts on an arbitrary interval of naturals, the inequalities it gives
for a real weight, and a block estimate.

Three identities write the sum of `bseq k * f k` over an interval in terms of the sums of
`bseq` over the initial segments of that interval: `abel_discrete_Ioc_from` on `Ioc a b` with
the segments `Ioc a k`, `abel_discrete_Icc` on `Icc a b` with the segments `Icc a k`, and
`abel_discrete_by_parts` with any sequence `S` whose differences are the coefficients, which
covers both and allows any ring of scalars and any module of coefficients.  For a real weight
there are two norm bounds by the sums over the initial segments: Abel's inequality
`abel_bound_Icc` and its remainder form `abel_bound_Icc_remainder` for a nonincreasing
weight, and `abel_variation_bound_Ioc` for any weight, in terms of its total change, with the
form `abel_variation_bound_Ioc_smul` for a sequence in a real normed space.
`sum_int_Ico_le_blocks` aggregates an estimate on blocks of fixed length over any number of
consecutive blocks.

Main theorems: abel_discrete_by_parts, abel_discrete_Ioc_from, abel_discrete_Icc,
abel_bound_Icc_remainder, abel_bound_Icc, abel_variation_bound_Ioc,
abel_variation_bound_Ioc_smul and sum_int_Ico_le_blocks.

Adapted from the goldbach-proofs repository (CGAndGameEngineLearner), commit
1e0dc60e5bc64dbdfb38f1774c72b0ea4f41ada8, Apache-2.0.  The statements and proofs of
abel_discrete_by_parts, abel_discrete_Ioc_from and abel_discrete_Icc are taken from
lean/Conjectures/EmberEdisonNumberTheory/HalfIntegerPerron/AnalyticNumberTheory/AnalyticTools/Summation/Abel.lean,
lines 25 to 85 (namespace AnalyticNumberTheory.AnalyticTools.Summation), whose header says,
verbatim:

SPDX-License-Identifier: Apache-2.0
Copyright lixiang90 and contributors.
Upstream repository AnalyticNumberTheory (lixiang90).
Source AnalyticNumberTheory.AnalyticTools.Summation.Abel (ee0c5f6412e1e6b564f60fda355415ff90173ee3).
Adapted for Goldbach Proofs.

The statements and proofs of abel_bound_Icc_remainder and abel_bound_Icc are taken from
lean/Conjectures/Goldbach/KcTargetLem109AllCharactersV2.lean, lines 60 to 105 (namespace
KcLem109V2, as abel_aux and abel_bound), whose header says, verbatim:

Adapted from the public accepted proof of KcTargetLem25SmallCharacters by
@socralee, Goldbach CI commit 96bc6bf4ea1ea395a6c5d1894aef5dd088c2cfb1,
CI-Job job_1ad85d463f996eee7dead83a. The unchanged finite Abel and Rankin-tail
arguments are retained with attribution. This extension permits q <= N log^A0 N,
by replacing the polynomial budget 3+C0 with 4+C0 and choosing smaller epsilon.
Public source: https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/96bc6bf4ea1ea395a6c5d1894aef5dd088c2cfb1/lean/Conjectures/Goldbach/KcTargetLem25SmallCharacters.lean

The statement of abel_variation_bound_Ioc is taken from
lean/Conjectures/EmberEdisonNumberTheory/FrontierDs4ModelGap/Goldbach/DoubleSieve4GapAuxModel.lean,
line 57 (lemma abel_bound), whose header says, verbatim:

SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/tree/v0.2.0
Adapted for Goldbach Proofs.

Its proof is upstream's, with the identity read from abel_discrete_Ioc_from instead of the
abel_identity of that file.  The statement of sum_int_Ico_le_blocks is taken from
lean/Conjectures/Goldbach/BulkDensityOne.lean, line 7290; its proof is new and uses the
adjacent-interval union lemma of Mathlib instead of the sum_int_Ico_add of that file.
abel_variation_bound_Ioc_smul, the form for a sequence in a real normed space, is new.  Only
these four files were read.
-/
import Mathlib

open Finset

namespace GoldbachCircleToolkit.AbelSummation

/-- Discrete summation by parts in its most flexible form: the coefficients `c` are read
through any sequence `S` whose differences they are, so the sums `S k` may start anywhere and
carry any constant.  On `Ioc a b`, the sum of `f k • c k` equals `f b • S b`, minus
`f a • S a`, minus the sum of the forward differences of `f` against `S`.

`Finset.sum_Ioc_by_parts` of Mathlib is the case `S k = ∑ i ∈ range (k + 1), c i`, whose sums
start at `0`.  `abel_discrete_Ioc_from` below is the case
`S k = ∑ i ∈ Ioc a k, bseq i` for `k ≥ a`, written with the product. -/
theorem abel_discrete_by_parts {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (c S : ℕ → M) (f : ℕ → R) (hS : ∀ k, S (k + 1) - S k = c (k + 1))
    {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ioc a b, f k • c k =
      f b • S b - f a • S a - ∑ k ∈ Finset.Ico a b, (f (k + 1) - f k) • S k := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ioc_succ_top hab, ih, Finset.sum_Ico_succ_top hab, ← hS b, smul_sub, sub_smul]
    abel

/-- Discrete summation by parts on `Ioc a b` with the sums of `bseq` taken over the initial
segments `Ioc a k` of the interval itself.  The upper end point carries the whole sum
`∑ i ∈ Ioc a b, bseq i`; the lower end point drops out because the segment `Ioc a a` is empty.
Upstream also states this identity as `abel_identity`, with the interval `Ioc lo (lo + d)`.

Related results on main: `MontgomeryPairCorrelation.abel_summation_Icc` and
`ZetaZeroDensityFoundation.abel_summation_Icc` are the real-valued case of
`abel_discrete_Icc` below on `Icc 1 N`; neither covers a left end point other than `1`, and
neither has the segments start at the left end point. -/
theorem abel_discrete_Ioc_from {R : Type*} [CommRing R] (bseq f : ℕ → R) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ioc a b, bseq k * f k =
      (∑ i ∈ Finset.Ioc a b, bseq i) * f b -
        ∑ k ∈ Finset.Ico a b, (∑ i ∈ Finset.Ioc a k, bseq i) * (f (k + 1) - f k) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ioc_succ_top hab, ih, Finset.sum_Ico_succ_top hab, Finset.sum_Ioc_succ_top hab]
    ring

/-- Discrete summation by parts on `Icc a b` with the sums of `bseq` taken over `Icc a k`.

Related results on main: `MontgomeryPairCorrelation.abel_summation_Icc` (in
`MontgomeryCoreKit`) is this identity for real sequences with `a = 1`, the two factors in the
other order and the outer sum over `Icc 1 (N - 1)`, which is `Ico 1 N`;
`ZetaZeroDensityFoundation.abel_summation_Icc` (in `HardyLittlewoodPairCorrelationKit`) is the
same with the sign of the last sum reversed.  This version allows any commutative ring and any
left end point, so a proof over the complex numbers with a shifted interval can use it
directly. -/
theorem abel_discrete_Icc {R : Type*} [CommRing R] (bseq f : ℕ → R) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Icc a b, bseq k * f k =
      (∑ i ∈ Finset.Icc a b, bseq i) * f b -
        ∑ k ∈ Finset.Ico a b, (∑ i ∈ Finset.Icc a k, bseq i) * (f (k + 1) - f k) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_succ_of_le hab), ih,
      Finset.sum_Ico_succ_top hab, Finset.sum_Icc_succ_top (Nat.le_succ_of_le hab)]
    ring

/-- The identity of `abel_discrete_Ioc_from` with the scalar action in place of the product,
so that the coefficients may live in a module. -/
private theorem Ioc_smul_by_parts {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (c : ℕ → M) (f : ℕ → R) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ioc a b, f k • c k =
      f b • (∑ i ∈ Finset.Ioc a b, c i) -
        ∑ k ∈ Finset.Ico a b, (f (k + 1) - f k) • (∑ i ∈ Finset.Ioc a k, c i) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ioc_succ_top hab, ih, Finset.sum_Ioc_succ_top hab, Finset.sum_Ico_succ_top hab,
      smul_add, sub_smul]
    abel

/-- Abel's inequality with the remainder kept: for a real weight that is nonincreasing from
`a` on, when `B` bounds the norms of the sums over `Icc a i` with `i ≤ j`, the weighted sum
over `Icc a j` differs from `(f j) • ∑ c` by at most `B * (f a - f j)` in norm.

Related result on main: `GoldbachCircleToolkit.OneSidedAbel.weighted_le_with_remainder` is a
real-valued one-sided form of this bound on `Ioc m n`, with the final sum kept in the
remainder; this one is a norm bound for complex coefficients. -/
theorem abel_bound_Icc_remainder (c : ℕ → ℂ) (f : ℕ → ℝ) (a : ℕ) (B : ℝ)
    (hanti : ∀ n, a ≤ n → f (n + 1) ≤ f n) :
    ∀ j, a ≤ j → (∀ i, a ≤ i → i ≤ j → ‖∑ n ∈ Finset.Icc a i, c n‖ ≤ B) →
      ‖∑ n ∈ Finset.Icc a j, c n * (f n : ℂ) - (f j : ℂ) * ∑ n ∈ Finset.Icc a j, c n‖
        ≤ B * (f a - f j) := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    intro _
    simp only [Finset.Icc_self, Finset.sum_singleton, sub_self, mul_comm, norm_zero, mul_zero]
    exact le_rfl
  | succ j hj ih =>
    intro hB
    have ih' := ih (fun i hi hij => hB i hi (by omega))
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
    have hRj := hB j hj (by omega)
    have hfj := hanti j hj
    have key : (∑ n ∈ Finset.Icc a j, c n * (f n : ℂ) + c (j + 1) * (f (j + 1) : ℂ))
        - (f (j + 1) : ℂ) * (∑ n ∈ Finset.Icc a j, c n + c (j + 1))
        = (∑ n ∈ Finset.Icc a j, c n * (f n : ℂ) - (f j : ℂ) * ∑ n ∈ Finset.Icc a j, c n)
          + ((f j - f (j + 1) : ℝ) : ℂ) * ∑ n ∈ Finset.Icc a j, c n := by
      push_cast; ring
    rw [key]
    calc _ ≤ ‖∑ n ∈ Finset.Icc a j, c n * (f n : ℂ) - (f j : ℂ) * ∑ n ∈ Finset.Icc a j, c n‖
            + ‖((f j - f (j + 1) : ℝ) : ℂ) * ∑ n ∈ Finset.Icc a j, c n‖ := norm_add_le _ _
      _ ≤ B * (f a - f j) + (f j - f (j + 1)) * B := by
        gcongr
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
        exact mul_le_mul_of_nonneg_left hRj (by linarith)
      _ = B * (f a - f (j + 1)) := by ring

/-- Abel's inequality: for a real weight that is nonnegative and nonincreasing from `a` on,
with `f a ≤ 1`, the norm of the weighted sum over `Icc a b` is at most `B`, when `B` bounds
the norms of all the sums over `Icc a i` with `i ≤ b`.

Related results on main: `TwistedGRH.abel_antitone` (Tier 2, not imported here) is the same
inequality on `range n` with the bound `w 0 * B`;
`GoldbachCircleToolkit.OneSidedAbel.prefix_iff_weighted` is the real-valued one-sided form on
`Ioc m n`.  This version is for complex coefficients on `Icc a b`, so a proof over the complex
numbers with a shifted interval can use it directly. -/
theorem abel_bound_Icc (c : ℕ → ℂ) (f : ℕ → ℝ) (a b : ℕ) (B : ℝ) (hB0 : 0 ≤ B)
    (hf0 : ∀ n, a ≤ n → 0 ≤ f n) (hf1 : f a ≤ 1) (hanti : ∀ n, a ≤ n → f (n + 1) ≤ f n)
    (hB : ∀ i, a ≤ i → i ≤ b → ‖∑ n ∈ Finset.Icc a i, c n‖ ≤ B) :
    ‖∑ n ∈ Finset.Icc a b, c n * (f n : ℂ)‖ ≤ B := by
  rcases lt_or_ge b a with hba | hab
  · rw [Finset.Icc_eq_empty (by omega)]; simpa using hB0
  have h1 := abel_bound_Icc_remainder c f a B hanti b hab hB
  have h2 := hB b hab le_rfl
  have hfb := hf0 b hab
  calc ‖∑ n ∈ Finset.Icc a b, c n * (f n : ℂ)‖
      = ‖(∑ n ∈ Finset.Icc a b, c n * (f n : ℂ) - (f b : ℂ) * ∑ n ∈ Finset.Icc a b, c n)
          + (f b : ℂ) * ∑ n ∈ Finset.Icc a b, c n‖ := by ring_nf
    _ ≤ B * (f a - f b) + f b * B := by
        refine (norm_add_le _ _).trans (add_le_add h1 ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hfb]
        exact mul_le_mul_of_nonneg_left h2 hfb
    _ = B * f a := by ring
    _ ≤ B * 1 := mul_le_mul_of_nonneg_left hf1 hB0
    _ = B := mul_one B

/-- The norm bound that `abel_discrete_Ioc_from` gives for a complex sequence weighted by an
arbitrary real one: if every sum `∑ k ∈ Ioc lo y` with `y ≤ hi` has norm at most `B`, the
weighted sum over `Ioc lo hi` has norm at most `B` times `|f hi|` plus the total change of `f`
on the interval.  The bounds are on the sums that start at `lo`, not at `0`.

Related results on main: `GoldbachCircleToolkit.VaughanWeightedBound.weighted_sum_norm_le_partial_sum_bound`
is the same kind of bound for the sums `∑ j ∈ range k` that start at `0`, with a complex
weight, on `range (n + 1)`; it does not cover an interval `Ioc lo hi` whose sums are
controlled from `lo` only.  For a nonincreasing weight the total change here telescopes to
`f lo - f hi` and the bound reads `B * f lo`, the bound `abel_bound_Icc` above gives over
`Icc a b`; this one assumes no monotonicity. -/
theorem abel_variation_bound_Ioc (a : ℕ → ℂ) (f : ℕ → ℝ) {lo hi : ℕ} (hlo : lo ≤ hi) {B : ℝ}
    (hB : ∀ y, lo ≤ y → y ≤ hi → ‖∑ k ∈ Finset.Ioc lo y, a k‖ ≤ B) :
    ‖∑ k ∈ Finset.Ioc lo hi, a k * (f k : ℂ)‖ ≤
      B * (|f hi| + ∑ k ∈ Finset.Ico lo hi, |f (k + 1) - f k|) := by
  have h : ∑ k ∈ Finset.Ioc lo hi, a k * (f k : ℂ) =
      (∑ i ∈ Finset.Ioc lo hi, a i) * (f hi : ℂ) -
        ∑ k ∈ Finset.Ico lo hi, (∑ i ∈ Finset.Ioc lo k, a i) * ((f (k + 1) : ℂ) - (f k : ℂ)) :=
    abel_discrete_Ioc_from a (fun k => (f k : ℂ)) hlo
  rw [h]
  refine (norm_sub_le _ _).trans ?_
  rw [mul_add, Finset.mul_sum]
  refine add_le_add ?_ ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_))
  · calc ‖(∑ i ∈ Finset.Ioc lo hi, a i) * (f hi : ℂ)‖
        = ‖∑ i ∈ Finset.Ioc lo hi, a i‖ * |f hi| := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ B * |f hi| := mul_le_mul_of_nonneg_right (hB _ hlo le_rfl) (abs_nonneg _)
  · obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hk
    calc ‖(∑ i ∈ Finset.Ioc lo k, a i) * ((f (k + 1) : ℂ) - (f k : ℂ))‖
        = ‖∑ i ∈ Finset.Ioc lo k, a i‖ * |f (k + 1) - f k| := by
          rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ B * |f (k + 1) - f k| := mul_le_mul_of_nonneg_right (hB k h1 h2.le) (abs_nonneg _)

/-- The same bound for a sequence `a` in a real normed space, with the weight acting by
scalar multiplication; `abel_variation_bound_Ioc` is the case of the complex numbers, up to
the order of the two factors.  This form is new. -/
theorem abel_variation_bound_Ioc_smul {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℕ → E) (f : ℕ → ℝ) {lo hi : ℕ} (hlo : lo ≤ hi) {B : ℝ}
    (hB : ∀ y, lo ≤ y → y ≤ hi → ‖∑ k ∈ Finset.Ioc lo y, a k‖ ≤ B) :
    ‖∑ k ∈ Finset.Ioc lo hi, f k • a k‖ ≤
      B * (|f hi| + ∑ k ∈ Finset.Ico lo hi, |f (k + 1) - f k|) := by
  have h := Ioc_smul_by_parts a f hlo
  rw [h]
  refine (norm_sub_le _ _).trans ?_
  rw [mul_add, Finset.mul_sum]
  refine add_le_add ?_ ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_))
  · calc ‖f hi • (∑ i ∈ Finset.Ioc lo hi, a i)‖ = |f hi| * ‖∑ i ∈ Finset.Ioc lo hi, a i‖ := by
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ |f hi| * B := mul_le_mul_of_nonneg_left (hB _ hlo le_rfl) (abs_nonneg _)
      _ = B * |f hi| := mul_comm _ _
  · obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hk
    calc ‖(f (k + 1) - f k) • (∑ i ∈ Finset.Ioc lo k, a i)‖
        = |f (k + 1) - f k| * ‖∑ i ∈ Finset.Ioc lo k, a i‖ := by
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ |f (k + 1) - f k| * B := mul_le_mul_of_nonneg_left (hB k h1 h2.le) (abs_nonneg _)
      _ = B * |f (k + 1) - f k| := mul_comm _ _

/-- An estimate on every block of `B` consecutive integers gives an estimate on every union of
`k` consecutive blocks: if each sum over `Ico L (L + B)` is at most `C`, the sum over
`Ico L (L + k * B)` is at most `(k : ℝ) * C`.  The bound is additive, so no cancellation is
used and `L` may be negative.  Upstream proves it from its own `sum_int_Ico_add`, which is
`Finset.Ico_union_Ico_eq_Ico` followed by `Finset.sum_union` in Mathlib and is not restated
here. -/
theorem sum_int_Ico_le_blocks (f : ℤ → ℝ) (B : ℕ) (hB : 0 < B) (C : ℝ)
    (hblock : ∀ L : ℤ, ∑ n ∈ Finset.Ico L (L + B), f n ≤ C) (L : ℤ) (k : ℕ) :
    ∑ n ∈ Finset.Ico L (L + (k : ℤ) * B), f n ≤ (k : ℝ) * C := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hBz : (0 : ℤ) < B := by exact_mod_cast hB
    have hleft : L ≤ L + (k : ℤ) * B := le_add_of_nonneg_right (by positivity)
    have hright : L + (k : ℤ) * B ≤ L + (k : ℤ) * B + B := by omega
    have hend : L + ((k + 1 : ℕ) : ℤ) * B = L + (k : ℤ) * B + B := by
      push_cast
      ring
    have hdisj : Disjoint (Finset.Ico L (L + (k : ℤ) * B))
        (Finset.Ico (L + (k : ℤ) * B) (L + (k : ℤ) * B + B)) := by
      apply Finset.disjoint_left.mpr
      intro n hn hn'
      have h := Finset.mem_Ico.mp hn
      have h' := Finset.mem_Ico.mp hn'
      omega
    have hunion : Finset.Ico L (L + (k : ℤ) * B) ∪
        Finset.Ico (L + (k : ℤ) * B) (L + (k : ℤ) * B + B) =
        Finset.Ico L (L + ((k + 1 : ℕ) : ℤ) * B) := by
      rw [hend]
      exact Finset.Ico_union_Ico_eq_Ico hleft hright
    rw [← hunion, Finset.sum_union hdisj]
    calc _ ≤ (k : ℝ) * C + C := add_le_add ih (hblock (L + (k : ℤ) * B))
      _ = ((k + 1 : ℕ) : ℝ) * C := by push_cast; ring

end GoldbachCircleToolkit.AbelSummation
