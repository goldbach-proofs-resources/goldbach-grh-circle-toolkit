import Mathlib

/-!
# Conjugation symmetry of `DirichletCharacter.LFunction`

For a Dirichlet character `χ` with real values, the `L`-function satisfies
`χ.LFunction (conj s) = conj (χ.LFunction s)` for **every** `s : ℂ`. Since `χ ≠ 1` makes
`χ.LFunction` differentiable on all of `ℂ` (`DirichletCharacter.differentiable_LFunction`), the
proof is the same identity-principle argument that Mathlib uses for `riemannZeta_conj`: check the
relation termwise on `1 < re s`, where `χ.LFunction` agrees with the naive Dirichlet series, and
propagate it analytically over the connected set `ℂ` (no point has to be removed, because there is
no pole).

The reality hypothesis is not removable: for a non-real character the termwise identity reads
`conj (χ n) = χ n`, which fails, and the conclusion is refuted (for the quartic character mod `5`
at `s = 2` the two sides differ). It is precisely the hypothesis needed by
`im_LFunction_ofReal_eq_zero`, which concludes that a real character takes real values at every
real argument -- including the strip `0 < x < 1`, where the naive `LSeries` is junk.

## Main declarations

* `LFunction_conj`: `χ.LFunction (conj s) = conj (χ.LFunction s)` for real `χ ≠ 1`.
* `im_LFunction_ofReal_eq_zero`: `(χ.LFunction (x : ℂ)).im = 0` for every real `x`.
* `LFunction_conj_apply`: the `simp`-friendly orientation `conj (χ.LFunction s) = χ.LFunction (conj s)`.

Independently authored by @Dr-HeartBeat; Apache-2.0; Mathlib only.
-/

noncomputable section

open scoped ComplexConjugate

namespace GoldbachCircleToolkit.LFunctionConj

variable {q : ℕ} [NeZero q]

/-- **Conjugation symmetry of `DirichletCharacter.LFunction`** for a real non-principal Dirichlet
character: `χ.LFunction (conj s) = conj (χ.LFunction s)` for every `s : ℂ`.

The reality hypothesis `∀ a, (χ a).im = 0` is essential; without it the termwise identity
`conj (χ n) = χ n` on `1 < re s` is false. Nontriviality supplies differentiability on all of `ℂ`,
so unlike `riemannZeta_conj` no point has to be excluded. -/
theorem LFunction_conj (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hχ_real : ∀ a, (χ a).im = 0) (s : ℂ) :
    χ.LFunction (conj s) = conj (χ.LFunction s) := by
  have hg_an : AnalyticOnNhd ℂ (fun z => conj (χ.LFunction (conj z))) Set.univ :=
    DifferentiableOn.analyticOnNhd
      (fun z _ => (differentiableAt_conj_conj_iff.mpr
        (DirichletCharacter.differentiable_LFunction hχ (conj z))).differentiableWithinAt)
      isOpen_univ
  have hf_an : AnalyticOnNhd ℂ (χ.LFunction) Set.univ :=
    DifferentiableOn.analyticOnNhd
      (fun z _ => (DirichletCharacter.differentiable_LFunction hχ z).differentiableWithinAt)
      isOpen_univ
  have hgz : Set.EqOn (fun z => conj (χ.LFunction (conj z))) (χ.LFunction)
      {z : ℂ | 1 < z.re} := fun z hz => by
    change conj (χ.LFunction (conj z)) = χ.LFunction z
    have hzc : 1 < (conj z).re := by rwa [Complex.conj_re]
    rw [χ.LFunction_eq_LSeries hzc, χ.LFunction_eq_LSeries hz]
    simp only [LSeries]
    rw [Complex.conj_tsum]
    exact tsum_congr fun n => by
      rcases eq_or_ne n 0 with rfl | hn
      · simp only [LSeries.term_zero, map_zero]
      · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, map_div₀,
          ← Complex.conj_cpow (x := (n : ℂ)) (n := z)
            (by rw [Complex.natCast_arg]; positivity),
          Complex.conj_natCast, Complex.conj_eq_iff_im.mpr (hχ_real (n : ZMod q))]
  have heq := hg_an.eqOn_of_preconnected_of_eventuallyEq hf_an isPreconnected_univ
    (Set.mem_univ 2)
    (Filter.eventuallyEq_of_mem
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (by norm_num : (1 : ℝ) < 2)) hgz)
  simpa using congrArg (starRingEnd ℂ) (heq (Set.mem_univ s))

/-- **A real character takes real values at real arguments.** For real `χ ≠ 1` and every real
`x`, the `L`-function `χ.LFunction x` is real: `(χ.LFunction (x : ℂ)).im = 0`.

This holds on the whole real line, in particular on the strip `0 < x < 1` where the naive
`LSeries` is the junk value `0`; the statement is about the analytically continued `LFunction`. -/
theorem im_LFunction_ofReal_eq_zero (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hχ_real : ∀ a, (χ a).im = 0) (x : ℝ) : (χ.LFunction (x : ℂ)).im = 0 := by
  have h := LFunction_conj χ hχ hχ_real (x : ℂ)
  rw [Complex.conj_ofReal] at h
  exact Complex.conj_eq_iff_im.mp h.symm

/-- The `simp`-friendly orientation of `LFunction_conj`: the conjugate of `χ.LFunction s` is
`χ.LFunction (conj s)`. -/
@[simp]
theorem LFunction_conj_apply (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hχ_real : ∀ a, (χ a).im = 0) (s : ℂ) :
    conj (χ.LFunction s) = χ.LFunction (conj s) :=
  (LFunction_conj χ hχ hχ_real s).symm

end GoldbachCircleToolkit.LFunctionConj
