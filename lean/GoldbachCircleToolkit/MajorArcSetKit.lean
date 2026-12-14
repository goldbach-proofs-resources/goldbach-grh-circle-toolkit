/-
Module `GoldbachCircleToolkit.MajorArcSet` (kit `MajorArcSetKit`).

Two sets of major arcs of the real line, both finite unions of closed intervals:

* `arcs Q δ`: the points of `[0, 1]` within `δ` of a reduced fraction `j / q` with
  `1 ≤ q ≤ Q` and `-q ≤ j ≤ 2q`.  It is measurable (`measurableSet_arcs`), it lies in
  `[0, 1]` (`arcs_subset_Icc`) and its Lebesgue measure is at most
  `Q * (3 * Q + 1) * (2 * δ)` (`volume_arcs_le`).  The statement that upstream uses, with
  the set bound by `let`, is `major_arc_measurable_and_vol`; the three parts are also stated
  for the set written out in full, so that they can be rewritten with directly.
* `blockArcs Q n`: the points within `Q / (q * n)` of a reduced fraction `a / q` with
  `1 ≤ q ≤ Q` and `a ≤ q`.  It is measurable (`measurableSet_blockArcs`, and upstream's
  `measurable_block_arcs` for the set written out in full) and its measure is at most
  `Q * (Q + 1) * (2 * Q / n)` (`volume_blockArcs_le_of_le`), without any disjointness.

The building blocks are general: a finite union of closed balls is measurable and has at
most the sum of the diameters as measure; a countable union of closed balls indexed by the
pairs satisfying a predicate is measurable.

Attribution.  Two statements and their proofs are taken from the upstream repository
`CGAndGameEngineLearner/goldbach-proofs` at commit `1e0dc60e` (Apache-2.0), from files
outside `Cuts/`:

* `major_arc_measurable_and_vol` is `major_arc_measurable_and_vol` of
  `lean/Conjectures/Goldbach/ChowlaMinorArcDeterminantForm.lean` (line 1594, a private lemma
  of the namespace `GoldbachChowlaMinorSplit`) and of
  `lean/Conjectures/Goldbach/KcShiftCor82ManyShiftsIntervals/P014.lean` (line 757).  The first
  file carries no copyright or licence notice of its own.  The second carries this notice at
  its top, verbatim:

    Original component Conjectures.Goldbach.KcTargetThm26BilinearV2.Minor.Red.Common.
    Source SHA256 392d038986ed2500e83d96143df0d7da2cd8098baf2261c0a034f664dae9f339; Git blob 94a177c16e990b134f5ef66eb60378a807025cd8.
    Original notices remain below; full upstream license accompanies provenance.

  and this one above the block it was forked into, verbatim:

    Mark-independent helpers for the reduction of Proposition 3.4 (owner MN).
    Forked verbatim (only `private` removed and the namespace renamed) from
    Conjectures.Goldbach.ChowlaMinorArcDeterminantForm (origin/main 94ecfa98c), sections 2 to 4:
    elementary real and divisor bounds, Chebyshev-Mertens bounds on prime intervals,
    Fourier orthogonality and the minor-arc identity, coprime excision counts, and
    the spectral Hoelder inequality with the fiber box count.

* `measurable_block_arcs` is `measurable_block_arcs` of
  `lean/Conjectures/Goldbach/BulkDensityOne.lean` (line 9316, namespace `GoldbachEstermann`).
  That file carries no notice naming this lemma and no copyright line.  Its header
  comment says, verbatim:

    # Major-arc estimates for the prime logarithmic sum

    The general finite estimates below are from DFQDZZ, goldbach-proofs PR #316,
    revision e4ab24712555ae8c2c926adf19d368a9fb392c35 (Apache-2.0).

    The analytic material in the namespaces OAI.LargePrimeGaps is selected and adapted
    from OpenAI's openai/math, lean/OAI/NumberTheory/PrimeGaps, at revision
    f5702854040e97fa7675c21ba37a9608f5f92dd3, licensed under Apache 2.0 (see LICENSE).
    It is specialized to the declarations required for the small-modulus estimate and
    ported from toolchain 4.34.1 to the version locked by this repository.

  and the comment above the block-geometry definitions that precede the lemma says, verbatim:

    The arc separation and clipping arguments follow DFQDZZ's goldbach-proofs PR 316
    and wzhxzkk's PR 153, licensed under Apache-2.0. Here the denominator cutoff,
    the integrated function, and the centered model are independent parameters.

  Neither names this lemma: the first speaks of the namespaces `OAI.LargePrimeGaps`, the
  second of arc separation and clipping.  Both are reproduced because they are the notices
  the file carries.

Everything else here (the named sets, the statements written out in full, the measure bound
for `blockArcs`, the general closed-ball lemmas) is new; see `docs/attribution.d/MajorArcSetKit.md`.
-/
import Mathlib

open MeasureTheory
open scoped BigOperators

namespace GoldbachCircleToolkit.MajorArcSet

/-! ### Closed balls and their unions -/

/-- A finite union of closed balls of the real line is measurable. -/
theorem measurableSet_biUnion_closedBall {ι : Type*} (s : Finset ι) (c : ι → ℝ) (r : ι → ℝ) :
    MeasurableSet (⋃ i ∈ s, Metric.closedBall (c i) (r i)) :=
  Finset.measurableSet_biUnion s fun _ _ => measurableSet_closedBall

/-- The measure of a finite union of closed balls is at most the sum of their diameters. -/
theorem measure_biUnion_closedBall_le {ι : Type*} (s : Finset ι) (c : ι → ℝ) (r : ι → ℝ) :
    volume (⋃ i ∈ s, Metric.closedBall (c i) (r i)) ≤ ∑ i ∈ s, ENNReal.ofReal (2 * r i) := by
  refine (measure_biUnion_finset_le s _).trans (Finset.sum_le_sum fun _ _ => ?_)
  exact le_of_eq (Real.volume_closedBall _ _)

/-- The closed ball of radius `r` about `x`, written through its defining inequality. -/
theorem closedBall_eq_setOf {x r : ℝ} : Metric.closedBall x r = {t : ℝ | |t - x| ≤ r} := by
  ext t
  simp only [Metric.mem_closedBall, Set.mem_ofPred_eq, Real.dist_eq]

/-- A closed ball guarded by a proposition: the ball if the proposition holds, else empty. -/
theorem measurableSet_pred_closedBall {p : Prop} {x r : ℝ} :
    MeasurableSet {t : ℝ | p ∧ |t - x| ≤ r} := by
  by_cases h : p
  · rw [show {t : ℝ | p ∧ |t - x| ≤ r} = Metric.closedBall x r by
      ext t; simp only [Set.mem_ofPred_eq, Metric.mem_closedBall, Real.dist_eq, h, true_and]]
    exact measurableSet_closedBall
  · rw [show {t : ℝ | p ∧ |t - x| ≤ r} = (∅ : Set ℝ) by
      ext t; simp only [Set.mem_ofPred_eq, h, false_and, Set.mem_empty_iff_false]]
    exact MeasurableSet.empty

/-- The union of the closed balls about `c i j` of radii `r i j` over the pairs `i, j` that
satisfy `p i j` is measurable: a countable union of closed balls. -/
theorem measurableSet_exists_closedBall {ι κ : Type*} [Countable ι] [Countable κ]
    (c : ι → κ → ℝ) (r : ι → κ → ℝ) (p : ι → κ → Prop) :
    MeasurableSet {t : ℝ | ∃ i j, p i j ∧ |t - c i j| ≤ r i j} := by
  simp only [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j => measurableSet_pred_closedBall

/-- The arcs of arbitrary radii `ρ q` about the reduced fractions `a / q` with `1 ≤ q ≤ Q`
and `a ≤ q` form a measurable set.  `GoldbachCircleToolkit.not_exists_reduced_arc_near_zero`
(of `GoldbachCircleToolkit.ReducedRationalArcGap`) uses the same arc predicate for a different
kind of statement, namely that an interval meets none of the arcs. -/
theorem measurableSet_coprimeArcs (Q : ℕ) (ρ : ℕ → ℝ) :
    MeasurableSet {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ Nat.Coprime a q ∧
      |t - (a : ℝ) / (q : ℝ)| ≤ ρ q} := by
  simpa only [and_assoc] using
    measurableSet_exists_closedBall (ι := ℕ) (κ := ℕ) (fun q a => (a : ℝ) / (q : ℝ))
      (fun q _ => ρ q) (fun q a => 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ Nat.Coprime a q)

/-- The block arcs of level `Q` at scale `n`: radius `Q / (q n)` about each reduced fraction
`a / q` with `1 ≤ q ≤ Q` and `a ≤ q`.  This is `MajorArcGRH.deskArcs n Q` of
`TwistedPrimeSumGRH.MajorArcDesk`, a module of the conditional tier on which this module does not
depend; `MajorArcGRH.deskArcs_eq` there is `blockArcs_eq_biUnion` below up to the order of the
arguments. -/
def blockArcs (Q n : ℕ) : Set ℝ :=
  {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ Nat.Coprime a q ∧
    |t - (a : ℝ) / (q : ℝ)| ≤ (Q : ℝ) / ((q : ℝ) * (n : ℝ))}

/-- Upstream statement: the block arcs of level `Q` at scale `n` are measurable.  The proof is
upstream's.  `MajorArcGRH.measurableSet_deskArcs` (of `TwistedPrimeSumGRH.MajorArcDesk`) proves
the measurability of the same set in the conditional tier; this pure-Mathlib statement does not
depend on it. -/
theorem measurable_block_arcs (Q n : ℕ) :
    MeasurableSet {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ Nat.Coprime a q ∧
      |t - (a : ℝ) / (q : ℝ)| ≤ (Q : ℝ) / ((q : ℝ) * (n : ℝ))} := by
  simp only [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro q
  apply MeasurableSet.iUnion
  intro a
  by_cases h : 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ Nat.Coprime a q
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := h
    have hmeas : MeasurableSet {t : ℝ | |t - (a : ℝ) / (q : ℝ)| ≤ (Q : ℝ) / (q * n)} :=
      measurableSet_le (show Continuous (fun t : ℝ => |t - (a : ℝ) / (q : ℝ)|) by fun_prop).measurable
        measurable_const
    convert hmeas using 1
    ext t
    exact ⟨fun h => h.2.2.2.2, fun h => ⟨h₁, h₂, h₃, h₄, h⟩⟩
  · convert MeasurableSet.empty (α := ℝ) using 1
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨h₁, h₂, h₃, h₄, _⟩
    exact h ⟨h₁, h₂, h₃, h₄⟩

/-- The block arcs are measurable: the upstream statement for the named set. -/
theorem measurableSet_blockArcs (Q n : ℕ) : MeasurableSet (blockArcs Q n) :=
  measurable_block_arcs Q n

/-- Membership of the block arcs, written out.  It is the defining property of the set, so it
is kept private: stated in public, the repository's duplicate check credits it to whatever
theorem it is paired with. -/
private theorem mem_blockArcs_iff {Q n : ℕ} {t : ℝ} :
    t ∈ blockArcs Q n ↔ ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ Nat.Coprime a q ∧
      |t - (a : ℝ) / (q : ℝ)| ≤ (Q : ℝ) / ((q : ℝ) * (n : ℝ)) :=
  Iff.rfl

/-- The block arcs as a finite union of closed intervals. -/
theorem blockArcs_eq_biUnion (Q n : ℕ) :
    blockArcs Q n = ⋃ q ∈ (Finset.Icc 1 Q : Set ℕ),
      ⋃ a ∈ (Finset.range (q + 1)).filter (fun a => Nat.Coprime a q),
        Set.Icc ((a : ℝ) / (q : ℝ) - (Q : ℝ) / ((q : ℝ) * (n : ℝ)))
          ((a : ℝ) / (q : ℝ) + (Q : ℝ) / ((q : ℝ) * (n : ℝ))) := by
  ext t
  rw [mem_blockArcs_iff]
  simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_Icc, Set.mem_Icc,
    Finset.mem_range, Finset.mem_filter, abs_sub_le_iff]
  constructor
  · rintro ⟨q, a, h₁, h₂, h₃, h₄, hl, hr⟩
    exact ⟨q, ⟨h₁, h₂⟩, a, ⟨by omega, h₄⟩, by linarith, by linarith⟩
  · rintro ⟨q, ⟨h₁, h₂⟩, a, ⟨_, h₄⟩, hl, hr⟩
    exact ⟨q, a, h₁, h₂, by omega, h₄, by linarith, by linarith⟩

/-- The measure of the block arcs is at most the sum of the lengths of the arcs.  No
disjointness is used. -/
theorem volume_blockArcs_le (Q n : ℕ) :
    volume (blockArcs Q n) ≤ ∑ q ∈ Finset.Icc 1 Q,
      ∑ _a ∈ (Finset.range (q + 1)).filter (fun a => Nat.Coprime a q),
        ENNReal.ofReal (2 * ((Q : ℝ) / ((q : ℝ) * (n : ℝ)))) := by
  rw [blockArcs_eq_biUnion]
  refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
  refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [Real.volume_Icc,
    show ((a : ℝ) / (q : ℝ) + (Q : ℝ) / ((q : ℝ) * (n : ℝ))) -
        ((a : ℝ) / (q : ℝ) - (Q : ℝ) / ((q : ℝ) * (n : ℝ))) =
      2 * ((Q : ℝ) / ((q : ℝ) * (n : ℝ))) by ring]

/-- A cruder bound for the block arcs: at most `q + 1 ≤ Q + 1` numerators for each of the `Q`
denominators, and every arc is at most `2 * Q / n` long.  For `n = 0` every radius is `0`, so
both sides are `0`. -/
theorem volume_blockArcs_le_of_le (Q n : ℕ) :
    volume (blockArcs Q n) ≤ ENNReal.ofReal ((Q : ℝ) * ((Q : ℝ) + 1) * (2 * (Q : ℝ) / (n : ℝ))) := by
  have hQ : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine (volume_blockArcs_le Q n).trans ?_
  calc
    ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.range (q + 1)).filter (fun a => Nat.Coprime a q),
          ENNReal.ofReal (2 * ((Q : ℝ) / ((q : ℝ) * (n : ℝ))))
        ≤ ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ Finset.range (q + 1),
            ENNReal.ofReal (2 * ((Q : ℝ) / ((q : ℝ) * (n : ℝ)))) := by
          refine Finset.sum_le_sum fun q _ => ?_
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => (by simp : 0 ≤ ENNReal.ofReal (2 * ((Q : ℝ) / ((q : ℝ) * (n : ℝ))))))
    _ = ∑ q ∈ Finset.Icc 1 Q, ((q + 1 : ℕ) : ENNReal) *
          ENNReal.ofReal (2 * ((Q : ℝ) / ((q : ℝ) * (n : ℝ)))) := by
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ∑ q ∈ Finset.Icc 1 Q, ((Q + 1 : ℕ) : ENNReal) * ENNReal.ofReal (2 * ((Q : ℝ) / (n : ℝ))) := by
          refine Finset.sum_le_sum fun q hq => ?_
          have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (Finset.mem_Icc.mp hq).1
          have hqQ : q ≤ Q := (Finset.mem_Icc.mp hq).2
          have hle : ((q + 1 : ℕ) : ENNReal) ≤ ((Q + 1 : ℕ) : ENNReal) := by
            exact_mod_cast (show q + 1 ≤ Q + 1 by omega)
          have hdiv : (Q : ℝ) / ((q : ℝ) * (n : ℝ)) ≤ (Q : ℝ) / (n : ℝ) :=
            by
              rw [mul_comm (q : ℝ) (n : ℝ), ← div_div]
              exact div_le_self (div_nonneg hQ hnn) hq1
          exact mul_le_mul hle (ENNReal.ofReal_le_ofReal (by linarith))
            (by simp) (Nat.cast_nonneg _)
    _ = ENNReal.ofReal ((Q : ℝ) * ((Q : ℝ) + 1) * (2 * (Q : ℝ) / (n : ℝ))) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, show Q + 1 - 1 = Q by omega,
            ← ENNReal.ofReal_natCast (Q + 1), ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ← ENNReal.ofReal_natCast Q, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1
          push_cast
          ring

/-! ### The major arcs of level `Q` and half-width `δ` -/

/-- The major arcs of level `Q` and half-width `δ`: the points of `[0, 1]` within `δ` of a
reduced fraction `j / q` with `1 ≤ q ≤ Q` and `-q ≤ j ≤ 2q`. -/
def arcs (Q : ℕ) (δ : ℝ) : Set ℝ :=
  {θ : ℝ | 0 ≤ θ ∧ θ ≤ 1 ∧
    ∃ q ∈ Finset.Icc 1 Q, ∃ j ∈ Finset.Icc (-(q : ℤ)) (2 * (q : ℤ)),
      Int.gcd j q = 1 ∧ |θ - (j : ℝ) / (q : ℝ)| ≤ δ}

/-- Membership of the major arcs, written out.  It is the defining property of the set, so it
is kept private: stated in public, the repository's duplicate check credits it to whatever
theorem it is paired with. -/
private theorem mem_arcs_iff {Q : ℕ} {δ : ℝ} {θ : ℝ} :
    θ ∈ arcs Q δ ↔ 0 ≤ θ ∧ θ ≤ 1 ∧
      ∃ q ∈ Finset.Icc 1 Q, ∃ j ∈ Finset.Icc (-(q : ℤ)) (2 * (q : ℤ)),
        Int.gcd j q = 1 ∧ |θ - (j : ℝ) / (q : ℝ)| ≤ δ :=
  Iff.rfl

/-- The major arcs lie in `[0, 1]`. -/
theorem arcs_subset_Icc (Q : ℕ) (δ : ℝ) : arcs Q δ ⊆ Set.Icc (0 : ℝ) 1 := by
  intro θ hθ
  rw [mem_arcs_iff] at hθ
  exact ⟨hθ.1, hθ.2.1⟩

/-- For a negative half-width the major arcs are empty. -/
theorem arcs_eq_empty_of_lt_zero {Q : ℕ} {δ : ℝ} (hδ : δ < 0) : arcs Q δ = ∅ := by
  ext θ
  rw [mem_arcs_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨-, -, q, -, j, -, -, hle⟩
  have : (0 : ℝ) ≤ |θ - (j : ℝ) / (q : ℝ)| := abs_nonneg _
  linarith

/-- The reduced numerators of denominator `q`: the integers `j` with `-q ≤ j ≤ 2q` and
`gcd j q = 1`. -/
noncomputable def reducedNumerators (q : ℕ) : Finset ℤ :=
  (Finset.Icc (-(q : ℤ)) (2 * (q : ℤ))).filter (fun j => Int.gcd j q = 1)

/-- One arc: the closed interval of half-width `δ` about `j / q`. -/
noncomputable def arcInterval (q : ℕ) (δ : ℝ) (j : ℤ) : Set ℝ :=
  Set.Icc ((j : ℝ) / (q : ℝ) - δ) ((j : ℝ) / (q : ℝ) + δ)

/-- The major arcs are `[0, 1]` intersected with the union of the arcs about the reduced
numerators. -/
theorem arcs_eq_inter_biUnion (Q : ℕ) (δ : ℝ) :
    arcs Q δ = Set.Icc (0 : ℝ) 1 ∩
      ⋃ q ∈ (Finset.Icc 1 Q : Set ℕ), ⋃ j ∈ (reducedNumerators q : Set ℤ), arcInterval q δ j := by
  ext θ
  simp only [mem_arcs_iff, Set.mem_inter_iff, Set.mem_Icc, Set.mem_iUnion, Finset.mem_coe,
    reducedNumerators, Finset.mem_filter, arcInterval, abs_sub_le_iff]
  constructor
  · rintro ⟨h0, h1, q, hq, j, hj, hgcd, hle1, hle2⟩
    exact ⟨⟨h0, h1⟩, q, hq, j, ⟨hj, hgcd⟩, by linarith, by linarith⟩
  · rintro ⟨⟨h0, h1⟩, q, hq, j, ⟨hj, hgcd⟩, hle1, hle2⟩
    exact ⟨h0, h1, q, hq, j, hj, hgcd, by linarith, by linarith⟩

/-- The major arcs are measurable.  Unlike `MajorArcGRH.deskArcs` of `TwistedPrimeSumGRH.MajorArcDesk`,
the numerators here may be negative or larger than the denominator, and the set is cut to `[0, 1]`. -/
theorem measurableSet_arcs (Q : ℕ) (δ : ℝ) : MeasurableSet (arcs Q δ) := by
  rw [arcs_eq_inter_biUnion]
  refine measurableSet_Icc.inter ?_
  exact MeasurableSet.biUnion (Finset.countable_toSet (Finset.Icc 1 Q)) fun q _ =>
    MeasurableSet.biUnion (Finset.countable_toSet (reducedNumerators q)) fun _ _ => measurableSet_Icc

/-- The interval `[-q, 2q]` has `3 * q + 1` integers, so that is a bound for the number of
reduced numerators of `q`.  No coprimality is used beyond the filtering. -/
theorem card_reducedNumerators_le (q : ℕ) : (reducedNumerators q).card ≤ 3 * q + 1 := by
  calc
    (reducedNumerators q).card ≤ (Finset.Icc (-(q : ℤ)) (2 * (q : ℤ))).card :=
      Finset.card_filter_le _ _
    _ = (2 * (q : ℤ) + 1 - -(q : ℤ)).toNat := Int.card_Icc _ _
    _ = 3 * q + 1 := by omega

/-- Every arc has length `2 * δ`; for a negative `δ` the interval is empty and the right side
is `0` as well. -/
theorem volume_arcInterval (q : ℕ) (δ : ℝ) (j : ℤ) :
    volume (arcInterval q δ j) = ENNReal.ofReal (2 * δ) := by
  rw [show arcInterval q δ j = Set.Icc ((j : ℝ) / (q : ℝ) - δ) ((j : ℝ) / (q : ℝ) + δ) from rfl,
    Real.volume_Icc]
  congr 1
  ring

/-- The measure of the major arcs is at most the sum of the lengths of the arcs, one length
per denominator and reduced numerator. -/
theorem volume_arcs_le_sum (Q : ℕ) (δ : ℝ) :
    volume (arcs Q δ) ≤ ∑ q ∈ Finset.Icc 1 Q,
      ∑ _j ∈ reducedNumerators q, ENNReal.ofReal (2 * δ) := by
  rw [arcs_eq_inter_biUnion]
  refine (measure_mono Set.inter_subset_right).trans ?_
  refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
  refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  exact le_of_eq (volume_arcInterval q δ j)

/-- The measure of the major arcs of level `Q` and half-width `δ ≥ 0` is at most
`Q * (3 * Q + 1) * (2 * δ)`: `Q` denominators, each with at most `3 * Q + 1` reduced
numerators, each arc of length `2 * δ`. -/
theorem volume_arcs_le (Q : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    volume (arcs Q δ) ≤ ENNReal.ofReal ((Q : ℝ) * (3 * (Q : ℝ) + 1) * (2 * δ)) := by
  refine (volume_arcs_le_sum Q δ).trans ?_
  calc
    ∑ q ∈ Finset.Icc 1 Q, ∑ j ∈ reducedNumerators q, ENNReal.ofReal (2 * δ)
        ≤ ∑ _q ∈ Finset.Icc 1 Q, ENNReal.ofReal ((3 * (Q : ℝ) + 1) * (2 * δ)) := by
          refine Finset.sum_le_sum fun q hq => ?_
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by linarith))
          have hqQ : q ≤ Q := (Finset.mem_Icc.mp hq).2
          exact_mod_cast (card_reducedNumerators_le q).trans (by omega)
    _ = ENNReal.ofReal ((Q : ℝ) * (3 * (Q : ℝ) + 1) * (2 * δ)) := by
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, show Q + 1 - 1 = Q by omega,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1
      ring

/-- Upstream statement: the major arcs are measurable, lie in `[0, 1]`, and have measure at
most `Q * (3 * Q + 1) * (2 * δ)`.  The set is bound by `let`, exactly as upstream states it. -/
theorem major_arc_measurable_and_vol (Q : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) :
    let M_arc : Set ℝ :=
      {θ : ℝ | 0 ≤ θ ∧ θ ≤ 1 ∧
        ∃ q ∈ Finset.Icc 1 Q, ∃ j ∈ Finset.Icc (-(q : ℤ)) (2 * (q : ℤ)),
          Int.gcd j q = 1 ∧ |θ - (j : ℝ) / (q : ℝ)| ≤ δ}
    MeasurableSet M_arc ∧
      M_arc ⊆ Set.Icc (0 : ℝ) 1 ∧
      MeasureTheory.volume M_arc ≤ ENNReal.ofReal ((Q : ℝ) * (3 * (Q : ℝ) + 1) * (2 * δ)) := by
  intro M_arc
  exact ⟨measurableSet_arcs Q δ, arcs_subset_Icc Q δ, volume_arcs_le Q hδ⟩

/-! ### The same three facts for the set written out in full -/

/-- The major arcs, written out in full, are measurable. -/
theorem measurableSet_arcs_setOf (Q : ℕ) (δ : ℝ) :
    MeasurableSet {θ : ℝ | 0 ≤ θ ∧ θ ≤ 1 ∧
      ∃ q ∈ Finset.Icc 1 Q, ∃ j ∈ Finset.Icc (-(q : ℤ)) (2 * (q : ℤ)),
        Int.gcd j q = 1 ∧ |θ - (j : ℝ) / (q : ℝ)| ≤ δ} :=
  measurableSet_arcs Q δ

/-- The major arcs, written out in full, lie in `[0, 1]`. -/
theorem arcs_setOf_subset_Icc (Q : ℕ) (δ : ℝ) :
    {θ : ℝ | 0 ≤ θ ∧ θ ≤ 1 ∧
      ∃ q ∈ Finset.Icc 1 Q, ∃ j ∈ Finset.Icc (-(q : ℤ)) (2 * (q : ℤ)),
        Int.gcd j q = 1 ∧ |θ - (j : ℝ) / (q : ℝ)| ≤ δ} ⊆ Set.Icc (0 : ℝ) 1 :=
  arcs_subset_Icc Q δ

/-- The major arcs, written out in full, have measure at most `Q * (3 * Q + 1) * (2 * δ)`. -/
theorem volume_arcs_setOf_le (Q : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    volume {θ : ℝ | 0 ≤ θ ∧ θ ≤ 1 ∧
      ∃ q ∈ Finset.Icc 1 Q, ∃ j ∈ Finset.Icc (-(q : ℤ)) (2 * (q : ℤ)),
        Int.gcd j q = 1 ∧ |θ - (j : ℝ) / (q : ℝ)| ≤ δ} ≤
      ENNReal.ofReal ((Q : ℝ) * (3 * (Q : ℝ) + 1) * (2 * δ)) :=
  volume_arcs_le Q hδ

end GoldbachCircleToolkit.MajorArcSet
