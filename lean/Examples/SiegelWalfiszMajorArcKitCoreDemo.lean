import GoldbachCircleToolkit.SiegelWalfiszMajorArcKitCore

/-!
# Worked examples for `GoldbachCircleToolkit.SiegelWalfiszMajorArcKitCore`

Concrete finite instantiations of the major/minor partition, the quadratic
replacement bound, the reduced-residue Ramanujan identities, the singular
factor split, the unconditional Siegel-Walfisz transfer, and the L2 energy
comparison. The file ends with `#print axioms` for every public theorem of the
module.
-/

noncomputable section

open scoped BigOperators
open Finset

namespace GoldbachCircleToolkitExamples.SiegelWalfiszMajorArcKitCoreDemo

open GoldbachCircleToolkit.SiegelWalfiszMajorArc

/-- Exact major/minor partition on the frequency set `{0, 1, 2, 3}` with major
set `{0, 1}` and arbitrary functions `S`, `M`, `G`. -/
theorem demo_major_minor_exact_partition (S M G : ℕ → ℂ) :
    (∑ t ∈ Finset.range 4, S t * G t) =
      (∑ t ∈ majorSet (Finset.range 4) (fun t => t < 2), M t * G t)
        + (∑ t ∈ majorSet (Finset.range 4) (fun t => t < 2),
            majorArcLocalDiff S M t * G t)
        + (∑ t ∈ minorSet (Finset.range 4) (fun t => t < 2), S t * G t) :=
  major_minor_exact_partition S M G (Finset.range 4) (fun t => t < 2)

/-- The quadratic replacement bound at zero local error (`S = M`) on the major
set `{0, 1}` of `{0, 1, 2, 3}`. -/
theorem demo_major_minor_triangle_bound (M G : ℕ → ℂ) :
    ‖(∑ t ∈ Finset.range 4, M t ^ 2 * G t) -
        (∑ t ∈ majorSet (Finset.range 4) (fun t => t < 2), M t ^ 2 * G t)‖
      ≤ 1 * (∑ t ∈ majorSet (Finset.range 4) (fun t => t < 2),
            (‖M t‖ + ‖M t‖) * ‖G t‖)
        + ∑ t ∈ minorSet (Finset.range 4) (fun t => t < 2), ‖M t‖ ^ 2 * ‖G t‖ := by
  refine major_minor_triangle_bound M M G (Finset.range 4) (fun t => t < 2) 1 ?_
  intro t _
  simp [majorArcLocalDiff]

/-- Orthogonality of the reduced-residue additive characters at `q = 6`,
`m = 5`, `n = 1`: the inner product of the two characters equals `c_6(4)`. -/
theorem demo_ramanujan_orthogonality_six :
    (∑ b ∈ (Finset.range 6).filter (fun b => Nat.Coprime b 6),
        arcPhase ((5 : ℝ) * (b : ℝ) / (6 : ℝ)) *
          arcPhase (-((1 : ℝ) * (b : ℝ) / (6 : ℝ))))
      = GoldbachCircleToolkit.CoprimeRamanujan.ramanujanSum 6 (5 - 1) :=
  (ramanujan_sum_orthogonality_mod_q 6 (by norm_num) 5 1).1

/-- Real-valuedness and the totient bound for the Ramanujan sum at `q = 6`. -/
theorem demo_ramanujan_reality_and_bound_six :
    (GoldbachCircleToolkit.CoprimeRamanujan.ramanujanSum 6 1).im = 0 ∧
      ‖GoldbachCircleToolkit.CoprimeRamanujan.ramanujanSum 6 1‖ ≤
        (Nat.totient 6 : ℝ) := by
  have h := ramanujan_sum_orthogonality_mod_q 6 (by norm_num) 1 1
  exact ⟨h.2.2.2.1, h.2.2.2.2⟩

/-- Singular factor split at `q = 6`, `a = 5` (a unit modulo `6`). -/
theorem demo_singular_factor_split (X : ℕ) (β : ℝ) :
    (∑ r ∈ (Finset.range 6).filter (fun r => Nat.Coprime r 6),
        arcPhase ((5 : ℝ) * (r : ℝ) / (6 : ℝ)) * archimedeanSum X β) /
        (Nat.totient 6 : ℂ)
      = majorArcLocalModel 6 X β :=
  major_arc_singular_factor_split 6 (by norm_num) 5 (by norm_num) X β

private def demoWeight : ℕ → ℂ := fun _ => 1

/-- The Siegel-Walfisz transfer at `q = 1`, `X = 1`, zero error and zero
tail: the actual exponential sum and the local model both equal `1` at `β = 0`,
so the transfer inequality is tight. -/
theorem demo_siegel_walfisz_transfer :
    ‖expSum demoWeight 1 ((0 : ℝ) / (1 : ℝ) + 0) - majorArcLocalModel 1 1 0‖ ≤ 0 := by
  have h := siegel_walfisz_ap_to_exp_sum_transfer demoWeight 1 1 (by norm_num) 0
    (by norm_num) 0 0 0 (by norm_num) (by norm_num) ?_ ?_
  · simpa using h
  · intro n hn r hr _
    have hr0 : r = 0 := by omega
    subst hr0
    interval_cases n
    · simp [apCount]
    · simp [apCount, Nat.mod_one, demoWeight]
  · intro n _
    simp

/-- L2 energy comparison on `{0, 1, 2, 3}` with major set `{0, 1}` and local
error at most `1`. -/
theorem demo_l2_energy_comparison (S M : ℕ → ℂ)
    (hS : ∀ t ∈ majorSet (Finset.range 4) (fun t => t < 2),
      ‖majorArcLocalDiff S M t‖ ≤ 1) :
    arcEnergy S (Finset.range 4) ≤ arcEnergy S (minorSet (Finset.range 4) (fun t => t < 2))
      + 2 * arcEnergy M (majorSet (Finset.range 4) (fun t => t < 2))
      + 2 * ((majorSet (Finset.range 4) (fun t => t < 2)).card : ℝ) * 1 ^ 2 :=
  major_arc_l2_energy_comparison S M (Finset.range 4) (fun t => t < 2) 1 hS

/-- Reverse L2 energy comparison on the same finite frequency set. -/
theorem demo_l2_energy_comparison_reverse (S M : ℕ → ℂ)
    (hS : ∀ t ∈ majorSet (Finset.range 4) (fun t => t < 2),
      ‖majorArcLocalDiff S M t‖ ≤ 1) :
    arcEnergy M (majorSet (Finset.range 4) (fun t => t < 2)) ≤
      2 * arcEnergy S (majorSet (Finset.range 4) (fun t => t < 2))
        + 2 * ((majorSet (Finset.range 4) (fun t => t < 2)).card : ℝ) * 1 ^ 2 :=
  major_arc_l2_energy_comparison_reverse S M (Finset.range 4) (fun t => t < 2) 1 hS

end GoldbachCircleToolkitExamples.SiegelWalfiszMajorArcKitCoreDemo

#print axioms GoldbachCircleToolkit.SiegelWalfiszMajorArc.major_minor_exact_partition
#print axioms GoldbachCircleToolkit.SiegelWalfiszMajorArc.major_minor_triangle_bound
#print axioms GoldbachCircleToolkit.SiegelWalfiszMajorArc.ramanujan_sum_orthogonality_mod_q
#print axioms GoldbachCircleToolkit.SiegelWalfiszMajorArc.major_arc_singular_factor_split
#print axioms GoldbachCircleToolkit.SiegelWalfiszMajorArc.siegel_walfisz_ap_to_exp_sum_transfer
#print axioms GoldbachCircleToolkit.SiegelWalfiszMajorArc.major_arc_l2_energy_comparison
#print axioms GoldbachCircleToolkit.SiegelWalfiszMajorArc.major_arc_l2_energy_comparison_reverse
