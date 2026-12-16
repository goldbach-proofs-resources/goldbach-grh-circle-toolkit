import GoldbachCircleToolkit.TrilinearBilinearDispersionKitCore

/-!
# Worked examples for `GoldbachCircleToolkit.TrilinearBilinearDispersionKitCore`

Concrete finite instances on `Fin 2`:

* `onesVec` and `onesKernel` are the constant weights `1` and the constant kernel `1`;
  the triple sum evaluates to `8`, so both the trilinear dispersion bound and the
  fourth-power bound are sharp on this data (`64 = 2 * 32` and `4096 = 4 * 2 * 2 * 256`).
* The two regrouping identities, the trilinear dispersion bound, the iterated
  fourth-power bound, and the diagonal/off-diagonal split are instantiated on this data.
* `hyperbolicProductKernel` is instantiated on `X = Y = Z = {1, 2}`, `F n = n`, `N = 4`;
  the truncated triple sum is `19`.
-/

noncomputable section

open scoped BigOperators

namespace GoldbachCircleToolkitExamples.TrilinearBilinearDispersionKitCoreDemo

open GoldbachCircleToolkit.TrilinearDispersion

/-- The constant vector `1` on `Fin 2`. -/
def onesVec : Fin 2 → ℂ := fun _ => 1

/-- The constant kernel `1` on `Fin 2 × Fin 2 × Fin 2`. -/
def onesKernel : Fin 2 → Fin 2 → Fin 2 → ℂ := fun _ _ _ => 1

/-- The triple sum of the constant data is `8`. -/
theorem demo_triple_sum_value :
    (∑ x : Fin 2, ∑ y : Fin 2, ∑ z : Fin 2,
        onesVec x * onesVec y * onesVec z * onesKernel x y z) = 8 := by
  simp only [onesVec, onesKernel, mul_one, Fin.sum_univ_two]
  norm_num

/-- The first regrouping identity on the constant `Fin 2` data. -/
theorem demo_regroup_first :
    (∑ x : Fin 2, ∑ y : Fin 2, ∑ z : Fin 2,
        onesVec x * onesVec y * onesVec z * onesKernel x y z) =
      ∑ x : Fin 2, onesVec x *
        ∑ p ∈ (Finset.univ : Finset (Fin 2)) ×ˢ (Finset.univ : Finset (Fin 2)),
          (onesVec p.1 * onesVec p.2) * onesKernel x p.1 p.2 := by
  simpa using trilinear_sum_regroup_first (Finset.univ : Finset (Fin 2))
    (Finset.univ : Finset (Fin 2)) (Finset.univ : Finset (Fin 2))
    onesVec onesVec onesVec onesKernel

/-- The second regrouping identity on the constant `Fin 2` data. -/
theorem demo_regroup_pair :
    (∑ x : Fin 2, ∑ y : Fin 2, ∑ z : Fin 2,
        onesVec x * onesVec y * onesVec z * onesKernel x y z) =
      ∑ p ∈ (Finset.univ : Finset (Fin 2)) ×ˢ (Finset.univ : Finset (Fin 2)),
        (onesVec p.1 * onesVec p.2) *
          ∑ z : Fin 2, onesVec z * onesKernel p.1 p.2 z := by
  simpa using trilinear_sum_regroup_pair (Finset.univ : Finset (Fin 2))
    (Finset.univ : Finset (Fin 2)) (Finset.univ : Finset (Fin 2))
    onesVec onesVec onesVec onesKernel

/-- The trilinear dispersion bound on the constant `Fin 2` data. -/
theorem demo_dispersion :
    ‖∑ x : Fin 2, onesVec x * ∑ y : Fin 2, ∑ z : Fin 2,
        onesVec y * onesVec z * onesKernel x y z‖ ^ 2 ≤
      (∑ x : Fin 2, ‖onesVec x‖ ^ 2) *
        (∑ y1 : Fin 2, ∑ y2 : Fin 2, ∑ z1 : Fin 2, ∑ z2 : Fin 2,
          onesVec y1 * star (onesVec y2) * onesVec z1 * star (onesVec z2) *
            ∑ x : Fin 2, onesKernel x y1 z1 * star (onesKernel x y2 z2)).re := by
  simpa using trilinear_dispersion_bound (Finset.univ : Finset (Fin 2))
    (Finset.univ : Finset (Fin 2)) (Finset.univ : Finset (Fin 2))
    onesVec onesVec onesVec onesKernel

/-- The right-hand side of the dispersion bound is exactly `64` on the constant data. -/
theorem demo_dispersion_rhs_value :
    (∑ x : Fin 2, ‖onesVec x‖ ^ 2) *
      (∑ y1 : Fin 2, ∑ y2 : Fin 2, ∑ z1 : Fin 2, ∑ z2 : Fin 2,
        onesVec y1 * star (onesVec y2) * onesVec z1 * star (onesVec z2) *
          ∑ x : Fin 2, onesKernel x y1 z1 * star (onesKernel x y2 z2)).re = 64 := by
  simp only [onesVec, onesKernel, one_mul, mul_one, norm_one, one_pow,
    Fin.sum_univ_two]
  norm_num

/-- The iterated fourth-power bound on the constant `Fin 2` data. -/
theorem demo_fourth_pow :
    ‖∑ x : Fin 2, onesVec x * ∑ y : Fin 2, ∑ z : Fin 2,
        onesVec y * onesVec z * onesKernel x y z‖ ^ 4 ≤
      (∑ x : Fin 2, ‖onesVec x‖ ^ 2) ^ 2 *
        (∑ y : Fin 2, ‖onesVec y‖ ^ 2) * (∑ z : Fin 2, ‖onesVec z‖ ^ 2) *
        (∑ y2 : Fin 2, ∑ z2 : Fin 2, ∑ y3 : Fin 2, ∑ z3 : Fin 2,
          star (onesVec y2) * onesVec y3 * star (onesVec z2) * onesVec z3 *
            ∑ y1 : Fin 2, ∑ z1 : Fin 2,
              trilinearCorrelation (Finset.univ : Finset (Fin 2)) onesKernel y1 z1 y2 z2 *
                star (trilinearCorrelation (Finset.univ : Finset (Fin 2)) onesKernel
                  y1 z1 y3 z3)).re := by
  simpa using iterated_bilinear_dispersion_fourth_pow (Finset.univ : Finset (Fin 2))
    (Finset.univ : Finset (Fin 2)) (Finset.univ : Finset (Fin 2))
    onesVec onesVec onesVec onesKernel

/-- The diagonal/off-diagonal split of the fourth-power bound on the constant data. -/
theorem demo_diag_offdiag_split :
    ‖∑ x : Fin 2, onesVec x * ∑ y : Fin 2, ∑ z : Fin 2,
        onesVec y * onesVec z * onesKernel x y z‖ ^ 4 ≤
      (∑ x : Fin 2, ‖onesVec x‖ ^ 2) ^ 2 *
        (∑ y : Fin 2, ‖onesVec y‖ ^ 2) * (∑ z : Fin 2, ‖onesVec z‖ ^ 2) *
        ((∑ y2 : Fin 2, ∑ z2 : Fin 2, ‖onesVec y2‖ ^ 2 * ‖onesVec z2‖ ^ 2 *
            ∑ y1 : Fin 2, ∑ z1 : Fin 2,
              ‖trilinearCorrelation (Finset.univ : Finset (Fin 2)) onesKernel
                y1 z1 y2 z2‖ ^ 2) +
          ∑ y2 : Fin 2, ∑ z2 : Fin 2, ∑ y3 : Fin 2, ∑ z3 : Fin 2,
            if (y2, z2) = (y3, z3) then (0 : ℝ) else
              (star (onesVec y2) * onesVec y3 * star (onesVec z2) * onesVec z3 *
                ∑ y1 : Fin 2, ∑ z1 : Fin 2,
                  trilinearCorrelation (Finset.univ : Finset (Fin 2)) onesKernel
                      y1 z1 y2 z2 *
                    star (trilinearCorrelation (Finset.univ : Finset (Fin 2)) onesKernel
                      y1 z1 y3 z3)).re) := by
  simpa using trilinear_dispersion_diag_offdiag_split (Finset.univ : Finset (Fin 2))
    (Finset.univ : Finset (Fin 2)) (Finset.univ : Finset (Fin 2))
    onesVec onesVec onesVec onesKernel

/-- The hyperbolic product kernel on `{1, 2}` with `F n = n` and `N = 4` has triple sum
`19`: the eight products `1, 2, 2, 4, 2, 4, 4, 8` contribute `1 + 2 + 2 + 4 + 2 + 4 + 4 + 0`. -/
theorem demo_hyperbolic_sum_value :
    (∑ x ∈ ({1, 2} : Finset ℕ), ∑ y ∈ ({1, 2} : Finset ℕ), ∑ z ∈ ({1, 2} : Finset ℕ),
        (1 : ℂ) * 1 * 1 * hyperbolicProductKernel 4 (fun n : ℕ => (n : ℂ)) x y z) = 19 := by
  simp [hyperbolicProductKernel, Finset.sum_insert, Finset.sum_singleton]
  norm_num

/-- The hyperbolic dispersion bound on `X = Y = Z = {1, 2}`, `F n = n`, `N = 4`. -/
theorem demo_hyperbolic_dispersion :
    ‖∑ x ∈ ({1, 2} : Finset ℕ), (1 : ℂ) * ∑ y ∈ ({1, 2} : Finset ℕ),
        ∑ z ∈ ({1, 2} : Finset ℕ),
          (1 : ℂ) * 1 * hyperbolicProductKernel 4 (fun n : ℕ => (n : ℂ)) x y z‖ ^ 2 ≤
      (∑ _x ∈ ({1, 2} : Finset ℕ), ‖(1 : ℂ)‖ ^ 2) *
        (∑ y1 ∈ ({1, 2} : Finset ℕ), ∑ y2 ∈ ({1, 2} : Finset ℕ),
          ∑ z1 ∈ ({1, 2} : Finset ℕ), ∑ z2 ∈ ({1, 2} : Finset ℕ),
            (1 : ℂ) * star (1 : ℂ) * (1 : ℂ) * star (1 : ℂ) *
              ∑ x ∈ ({1, 2} : Finset ℕ),
                hyperbolicProductKernel 4 (fun n : ℕ => (n : ℂ)) x y1 z1 *
                  star (hyperbolicProductKernel 4 (fun n : ℕ => (n : ℂ)) x y2 z2)).re := by
  simpa using trilinear_hyperbolic_dispersion_bound
    ({1, 2} : Finset ℕ) ({1, 2} : Finset ℕ) ({1, 2} : Finset ℕ)
    (fun _ => (1 : ℂ)) (fun _ => (1 : ℂ)) (fun _ => (1 : ℂ))
    (fun n : ℕ => (n : ℂ)) 4

end GoldbachCircleToolkitExamples.TrilinearBilinearDispersionKitCoreDemo

#print axioms GoldbachCircleToolkit.TrilinearDispersion.trilinear_sum_regroup_first
#print axioms GoldbachCircleToolkit.TrilinearDispersion.trilinear_sum_regroup_pair
#print axioms GoldbachCircleToolkit.TrilinearDispersion.trilinear_dispersion_bound
#print axioms GoldbachCircleToolkit.TrilinearDispersion.iterated_bilinear_dispersion_fourth_pow
#print axioms GoldbachCircleToolkit.TrilinearDispersion.trilinear_dispersion_diag_offdiag_split
#print axioms GoldbachCircleToolkit.TrilinearDispersion.trilinear_hyperbolic_dispersion_bound
