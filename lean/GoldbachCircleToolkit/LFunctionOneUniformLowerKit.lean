import Mathlib

/-!
# A uniform positive lower bound for `‖χ.LFunction 1‖` over all moduli `q ≤ N`

Mathlib proves that the `L`-function of a non-principal Dirichlet character does not vanish at
`s = 1` (`DirichletCharacter.LFunction_apply_one_ne_zero`,
`Mathlib/NumberTheory/LSeries/Nonvanishing.lean:412`). Since `DirichletCharacter ℂ q` is a finite
type (`DirichletCharacter.fintype`,
`Mathlib/NumberTheory/DirichletCharacter/Orthogonality.lean:29`), the norms `‖χ.LFunction 1‖` taken
over the non-principal characters mod `q` attain a positive minimum. Hence every modulus `q` admits
a positive constant `c` with `c ≤ ‖χ.LFunction 1‖` for all non-principal `χ` mod `q`.

This module then takes a finite minimum of these per-modulus constants over `q ≤ N`, which yields a
**single** positive constant that works for every modulus `q ≤ N` and every non-principal character
mod `q` simultaneously. This is a cross-modulus statement: it is not the pointwise non-vanishing of
Mathlib, but a quantitative bound that is uniform in the modulus.

## Main declarations

* `exists_pos_le_norm_LFunction_one`: for a fixed modulus `q` there is `c > 0` with
  `c ≤ ‖χ.LFunction 1‖` for every non-principal `χ` mod `q`.
* `exists_uniform_lower_bound`: for every `N` there is `c > 0` with `c ≤ ‖χ.LFunction 1‖` for every
  `q ≤ N` and every non-principal character `χ` mod `q`.

Independently authored by @Dr-HeartBeat; Apache-2.0; Mathlib only.
-/

noncomputable section

namespace GoldbachCircleToolkit.LFunctionOneUniformLower

/-- **Fixed modulus.** For every modulus `q` there is a positive constant `c` such that
`c ≤ ‖χ.LFunction 1‖` for every non-principal Dirichlet character `χ` mod `q`.

The proof takes the minimum of `‖χ.LFunction 1‖` over the finite set of non-principal characters;
each of these values is positive because `L(χ, 1) ≠ 0` for `χ ≠ 1`. -/
theorem exists_pos_le_norm_LFunction_one (q : ℕ) [NeZero q] :
    ∃ c : ℝ, 0 < c ∧ ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → c ≤ ‖χ.LFunction 1‖ := by
  classical
  by_cases hne : (Finset.univ.filter fun χ : DirichletCharacter ℂ q => χ ≠ 1).Nonempty
  · obtain ⟨χ₀, hχ₀, hmin⟩ :=
      Finset.exists_min_image _ (fun χ : DirichletCharacter ℂ q => ‖χ.LFunction 1‖) hne
    refine ⟨‖χ₀.LFunction 1‖, ?_, ?_⟩
    · exact norm_pos_iff.mpr
        (DirichletCharacter.LFunction_apply_one_ne_zero (Finset.mem_filter.mp hχ₀).2)
    · intro χ hχ
      exact hmin χ (Finset.mem_filter.mpr ⟨Finset.mem_univ χ, hχ⟩)
  · refine ⟨1, one_pos, fun χ hχ => ?_⟩
    exact absurd ⟨χ, Finset.mem_filter.mpr ⟨Finset.mem_univ χ, hχ⟩⟩ hne

/-- A positive constant that works at the single modulus `q`, extracted from
`exists_pos_le_norm_LFunction_one`. The value at `q = 0` is set to `1`, so that the function is
total; this junk value is never used, because `DirichletCharacter.LFunction` is only meaningful for
a modulus with a `NeZero` instance. -/
private noncomputable def modulusConst (q : ℕ) : ℝ :=
  if h : q = 0 then 1 else
    haveI : NeZero q := ⟨h⟩
    Classical.choose (exists_pos_le_norm_LFunction_one q)

/-- The extracted constant is positive at every index. -/
private theorem modulusConst_pos (q : ℕ) : 0 < modulusConst q := by
  rcases eq_or_ne q 0 with hq | hq
  · subst hq
    unfold modulusConst
    rw [dite_eq_left rfl]
    exact one_pos
  · unfold modulusConst
    rw [dite_eq_right hq]
    exact (Classical.choose_spec (@exists_pos_le_norm_LFunction_one q ⟨hq⟩)).1

/-- The extracted constant bounds every non-principal character at its own modulus. -/
private theorem modulusConst_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    modulusConst q ≤ ‖χ.LFunction 1‖ := by
  have hq : q ≠ 0 := NeZero.ne q
  unfold modulusConst
  rw [dite_eq_right hq]
  exact (Classical.choose_spec (@exists_pos_le_norm_LFunction_one q ⟨hq⟩)).2 χ hχ

/-- **Uniform lower bound across all moduli up to `N`.** For every `N` there is a single positive
constant `c` such that `c ≤ ‖χ.LFunction 1‖` for every modulus `q ≤ N` and every non-principal
Dirichlet character `χ` mod `q`.

The constant is the minimum of `modulusConst` over the finitely many indices `q - 1` with `q ≤ N`,
which is nonempty as soon as `N ≠ 0`; for `N = 0` there is no modulus `q` with `[NeZero q]` and
`q ≤ 0`, so any positive constant works. -/
theorem exists_uniform_lower_bound (N : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      q ≤ N → χ ≠ 1 → c ≤ ‖χ.LFunction 1‖ := by
  classical
  rcases eq_or_ne N 0 with rfl | hN
  · refine ⟨1, one_pos, fun q _inst χ hq _hχ => ?_⟩
    exact absurd (Nat.le_zero.mp hq) (NeZero.ne q)
  · have hNpos : 0 < N := Nat.pos_of_ne_zero hN
    let F : Finset ℝ := (Finset.range N).image fun k => modulusConst (k + 1)
    have hFne : F.Nonempty :=
      ⟨modulusConst (0 + 1), Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hNpos, rfl⟩⟩
    refine ⟨F.min' hFne, ?_, ?_⟩
    · obtain ⟨k, _hk, hke⟩ := Finset.mem_image.mp (Finset.min'_mem F hFne)
      rw [← hke]
      exact modulusConst_pos (k + 1)
    · intro q _inst χ hqN hχ
      have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
      have hk : q - 1 < N := by omega
      have hqeq : q - 1 + 1 = q := Nat.sub_add_cancel hq1
      have hmem : modulusConst q ∈ F := by
        refine Finset.mem_image.mpr ⟨q - 1, Finset.mem_range.mpr hk, ?_⟩
        rw [hqeq]
      calc F.min' hFne ≤ modulusConst q := Finset.min'_le F _ hmem
        _ ≤ ‖χ.LFunction 1‖ := modulusConst_le χ hχ

end GoldbachCircleToolkit.LFunctionOneUniformLower
