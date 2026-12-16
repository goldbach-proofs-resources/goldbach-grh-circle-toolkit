import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Large-Sieve Duality, Schur Test, Halász–Montgomery Large Values, and Bilinear Dispersion

This module collects the finite-dimensional linear-algebraic engines behind the
large sieve, the Schur test, the Halász–Montgomery large-values inequality, and
the bilinear dispersion method. Everything is stated over finite sums, with
complex scalars, and proved from scratch with pure Mathlib imports only. No
analytic conjecture, auxiliary assumption, or background hypothesis is assumed.

## Main declarations

* **Finite `L²` duality principle** (`duality_principle_l2`):
  for a matrix `C : ι → κ → ℂ` and `Δ ≥ 0`, the operator `a ↦ C a` is bounded by
  `√Δ` on finite `L²` spaces if and only if its conjugate transpose
  `b ↦ (∑ i, star (C i j) * b i)` is.
* **Schur test** (`schur_test_l2`): if every row absolute sum of `C` is at most `R`
  and every column absolute sum is at most `S`, then
  `∑ i, ‖∑ j, C i j * a j‖ ^ 2 ≤ R * S * ∑ j, ‖a j‖ ^ 2`.
* **Halász–Montgomery large values** (`halasz_montgomery_large_values`): with the
  Gram entries `gramEntry C i₁ i₂ = ∑ j, C i₁ j * star (C i₂ j)` and the large-value
  index set `largeValueSet C a V = {i : V ≤ ‖∑ j, C i j * a j‖}`,
  `V ^ 2 * |R| ^ 2 ≤ (∑ j, ‖a j‖ ^ 2) * ∑ i₁ ∈ R, ∑ i₂ ∈ R, ‖gramEntry C i₁ i₂‖`.
  The diagonal/off-diagonal separation (`halasz_montgomery_offdiag_split`) and the
  explicit scalar corollaries `halasz_montgomery_row_max` and
  `halasz_montgomery_diag_offdiag` bound the Gram sum by a maximum row sum or by
  diagonal and off-diagonal maximum bounds.
* **Bilinear dispersion** (`bilinear_dispersion_bound`): Cauchy–Schwarz in the
  `m`-variable followed by expansion in the `n`-variable gives
  `‖∑ m ∈ M, a m * ∑ n ∈ N, b n * K m n‖ ^ 2 ≤ (∑ m ∈ M, ‖a m‖ ^ 2) *
  (∑ n₁ ∈ N, ∑ n₂ ∈ N, b n₁ * star (b n₂) * ∑ m ∈ M, K m n₁ * star (K m n₂)).re`;
  the identity `bilinear_dispersion_energy_eq` shows the complex double sum is
  the real row energy `∑ m ∈ M, ‖∑ n ∈ N, b n * K m n‖ ^ 2`.

All results are proved with standard axioms only (`propext`, `Classical.choice`,
`Quot.sound`). The module is intended for reuse in analytic number theory:
large-sieve estimates, Type I/II bilinear bounds, and dispersion arguments.

Independently authored for `goldbach-grh-circle-toolkit`; Apache-2.0; Mathlib only.
-/

noncomputable section

open scoped BigOperators

namespace GoldbachCircleToolkit.LargeSieveDispersion

open Finset

/-! ### Private algebraic and Cauchy–Schwarz helpers -/

private lemma mul_star_eq_ofReal_norm_sq (z : ℂ) :
    z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma norm_sq_eq_re_mul_star (z : ℂ) : ‖z‖ ^ 2 = (z * star z).re := by
  rw [mul_star_eq_ofReal_norm_sq, Complex.ofReal_re]

/-- Cauchy–Schwarz for a finite sum of products of complex numbers. -/
private lemma norm_sum_mul_sq_le {κ : Type*} (s : Finset κ) (a b : κ → ℂ) :
    ‖∑ j ∈ s, a j * b j‖ ^ 2 ≤
      (∑ j ∈ s, ‖a j‖ ^ 2) * (∑ j ∈ s, ‖b j‖ ^ 2) := by
  have htri : ‖∑ j ∈ s, a j * b j‖ ≤ ∑ j ∈ s, ‖a j‖ * ‖b j‖ := by
    refine le_trans (norm_sum_le _ _) ?_
    exact Finset.sum_le_sum (fun j _ => by rw [norm_mul])
  have hsq : ‖∑ j ∈ s, a j * b j‖ ^ 2 ≤ (∑ j ∈ s, ‖a j‖ * ‖b j‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun j => ‖a j‖) (fun j => ‖b j‖)
  exact le_trans hsq hcs

/-! ### 1. Finite `L²` duality principle -/

/-- Core duality step: a bound on the adjoint operator implies a bound on the operator.
The complex weights `b` on the adjoint side are normalized so that the pairing
`∑ i, S i * star (b i)` evaluates to the square root of the energy of `S = M a`. -/
private lemma l2_bound_of_adjoint_bound {A B : Type*} [Fintype A] [Fintype B]
    (M : A → B → ℂ) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (h : ∀ b : A → ℂ,
      ∑ j : B, ‖∑ i : A, star (M i j) * b i‖ ^ 2 ≤ Δ * ∑ i : A, ‖b i‖ ^ 2) :
    ∀ a : B → ℂ,
      ∑ i : A, ‖∑ j : B, M i j * a j‖ ^ 2 ≤ Δ * ∑ j : B, ‖a j‖ ^ 2 := by
  intro a
  let S : A → ℂ := fun i => ∑ j : B, M i j * a j
  let A2 : ℝ := ∑ i : A, ‖S i‖ ^ 2
  have hA2_eq : A2 = ∑ i : A, ‖S i‖ ^ 2 := rfl
  have hA2_nonneg : 0 ≤ A2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  by_cases hzero : A2 = 0
  · rw [← hA2_eq, hzero]
    exact mul_nonneg hΔ (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  · have hA2_pos : 0 < A2 := lt_of_le_of_ne hA2_nonneg (Ne.symm hzero)
    set s : ℝ := Real.sqrt A2 with hs_def
    have hs_pos : 0 < s := by
      rw [hs_def]
      exact Real.sqrt_pos.mpr hA2_pos
    have hs_sq : s ^ 2 = A2 := by
      rw [hs_def]
      exact Real.sq_sqrt hA2_nonneg
    let b : A → ℂ := fun i => (s : ℂ)⁻¹ * S i
    let d : B → ℂ := fun j => ∑ i : A, star (M i j) * b i
    have hb_sum : ∑ i : A, ‖b i‖ ^ 2 = 1 := by
      calc
        ∑ i : A, ‖b i‖ ^ 2 = ∑ i : A, (s ^ 2)⁻¹ * ‖S i‖ ^ 2 := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          dsimp only [b]
          rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hs_pos.le,
            mul_pow, inv_pow]
        _ = (s ^ 2)⁻¹ * A2 := by
          rw [← Finset.mul_sum, ← hA2_eq]
        _ = 1 := by
          rw [hs_sq]
          exact inv_mul_cancel₀ hzero
    have hLHS : ‖∑ i : A, S i * star (b i)‖ = s := by
      have hval : ∑ i : A, S i * star (b i) = (s : ℂ) := by
        calc
          ∑ i : A, S i * star (b i)
              = ∑ i : A, ((‖S i‖ ^ 2 : ℝ) : ℂ) * (s : ℂ)⁻¹ := by
                refine Finset.sum_congr rfl (fun i _ => ?_)
                dsimp only [b]
                rw [star_mul, star_inv₀]
                rw [show star (s : ℂ) = (s : ℂ) by
                  rw [Complex.star_def, Complex.conj_ofReal]]
                rw [← mul_assoc, mul_star_eq_ofReal_norm_sq]
          _ = ((∑ i : A, ‖S i‖ ^ 2 : ℝ) : ℂ) * (s : ℂ)⁻¹ := by
                rw [← Finset.sum_mul, Complex.ofReal_sum]
          _ = ((s ^ 2 : ℝ) : ℂ) * (s : ℂ)⁻¹ := by
                rw [← hA2_eq, hs_sq]
          _ = (s : ℂ) := by
                have hsC : (s : ℂ) ≠ 0 := by
                  exact_mod_cast hs_pos.ne'
                rw [Complex.ofReal_pow, sq, mul_assoc, mul_inv_cancel₀ hsC, mul_one]
      rw [hval, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
    have hpair : ∑ i : A, S i * star (b i) = ∑ j : B, a j * star (d j) := by
      calc
        ∑ i : A, S i * star (b i)
            = ∑ i : A, ∑ j : B, (M i j * a j) * star (b i) := by
              refine Finset.sum_congr rfl (fun i _ => ?_)
              dsimp only [S]
              rw [Finset.sum_mul]
        _ = ∑ j : B, ∑ i : A, (M i j * a j) * star (b i) := Finset.sum_comm
        _ = ∑ j : B, a j * star (d j) := by
              refine Finset.sum_congr rfl (fun j _ => ?_)
              dsimp only [d, b]
              rw [star_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl (fun i _ => ?_)
              simp only [star_mul, star_star]
              ring
    have hcs : ‖∑ j : B, a j * star (d j)‖ ^ 2 ≤
        (∑ j : B, ‖a j‖ ^ 2) * (∑ j : B, ‖d j‖ ^ 2) := by
      have h0 := norm_sum_mul_sq_le (Finset.univ : Finset B) a (fun j => star (d j))
      simpa [norm_star] using h0
    have hd_bound : ∑ j : B, ‖d j‖ ^ 2 ≤ Δ * 1 := by
      have h1 := h b
      simpa [d, hb_sum] using h1
    have hs_sq_le : s ^ 2 ≤ (∑ j : B, ‖a j‖ ^ 2) * Δ := by
      have hnorm : ‖∑ j : B, a j * star (d j)‖ = s := by
        rw [← hpair, hLHS]
      calc
        s ^ 2 = ‖∑ j : B, a j * star (d j)‖ ^ 2 := by rw [hnorm]
        _ ≤ (∑ j : B, ‖a j‖ ^ 2) * (∑ j : B, ‖d j‖ ^ 2) := hcs
        _ ≤ (∑ j : B, ‖a j‖ ^ 2) * (Δ * 1) := by
              refine mul_le_mul_of_nonneg_left hd_bound ?_
              exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
        _ = (∑ j : B, ‖a j‖ ^ 2) * Δ := by ring
    calc
      ∑ i : A, ‖S i‖ ^ 2 = A2 := hA2_eq.symm
      _ = s ^ 2 := hs_sq.symm
      _ ≤ (∑ j : B, ‖a j‖ ^ 2) * Δ := hs_sq_le
      _ = Δ * ∑ j : B, ‖a j‖ ^ 2 := by ring

/-- **Finite `L²` duality principle.** For a finite matrix `C : ι → κ → ℂ` and `Δ ≥ 0`,
the row-side bound `∑ i, ‖∑ j, C i j * a j‖ ^ 2 ≤ Δ * ∑ j, ‖a j‖ ^ 2` for every `a`
is equivalent to the conjugate-transpose bound
`∑ j, ‖∑ i, star (C i j) * b i‖ ^ 2 ≤ Δ * ∑ i, ‖b i‖ ^ 2` for every `b`. -/
theorem duality_principle_l2 {ι κ : Type*} [Fintype ι] [Fintype κ]
    (C : ι → κ → ℂ) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    (∀ a : κ → ℂ, ∑ i : ι, ‖∑ j : κ, C i j * a j‖ ^ 2 ≤ Δ * ∑ j : κ, ‖a j‖ ^ 2) ↔
      (∀ b : ι → ℂ,
        ∑ j : κ, ‖∑ i : ι, star (C i j) * b i‖ ^ 2 ≤ Δ * ∑ i : ι, ‖b i‖ ^ 2) := by
  constructor
  · intro h b
    have hM : ∀ x : κ → ℂ,
        ∑ i : ι, ‖∑ j : κ, star ((fun (j : κ) (i : ι) => star (C i j)) j i) * x j‖ ^ 2 ≤
          Δ * ∑ j : κ, ‖x j‖ ^ 2 := by
      intro x
      simpa [star_star] using h x
    exact l2_bound_of_adjoint_bound (A := κ) (B := ι)
      (fun (j : κ) (i : ι) => star (C i j)) hΔ hM b
  · intro h a
    exact l2_bound_of_adjoint_bound C hΔ h a

/-! ### 2. Schur test -/

/-- **Schur test for finite `L²` operators.** If every row of `C` has absolute sum at
most `R` and every column has absolute sum at most `S`, then the weighted Cauchy–Schwarz
inequality gives `∑ i, ‖∑ j, C i j * a j‖ ^ 2 ≤ R * S * ∑ j, ‖a j‖ ^ 2`. -/
theorem schur_test_l2 {ι κ : Type*} [Fintype ι] [Fintype κ]
    (C : ι → κ → ℂ) (a : κ → ℂ) {R S : ℝ} (hR : 0 ≤ R)
    (hrow : ∀ i : ι, ∑ j : κ, ‖C i j‖ ≤ R)
    (hcol : ∀ j : κ, ∑ i : ι, ‖C i j‖ ≤ S) :
    ∑ i : ι, ‖∑ j : κ, C i j * a j‖ ^ 2 ≤ R * S * ∑ j : κ, ‖a j‖ ^ 2 := by
  have hterm : ∀ i : ι,
      ‖∑ j : κ, C i j * a j‖ ^ 2 ≤ R * ∑ j : κ, ‖C i j‖ * ‖a j‖ ^ 2 := by
    intro i
    have htri : ‖∑ j : κ, C i j * a j‖ ≤ ∑ j : κ, ‖C i j‖ * ‖a j‖ := by
      refine le_trans (norm_sum_le _ _) ?_
      exact Finset.sum_le_sum (fun j _ => by rw [norm_mul])
    have hsq : ‖∑ j : κ, C i j * a j‖ ^ 2 ≤ (∑ j : κ, ‖C i j‖ * ‖a j‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hcs : (∑ j : κ, ‖C i j‖ * ‖a j‖) ^ 2 ≤
        (∑ j : κ, ‖C i j‖) * (∑ j : κ, ‖C i j‖ * ‖a j‖ ^ 2) := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset κ)
        (fun j => Real.sqrt ‖C i j‖) (fun j => Real.sqrt ‖C i j‖ * ‖a j‖)
      have hleft : ∑ j : κ, Real.sqrt ‖C i j‖ * (Real.sqrt ‖C i j‖ * ‖a j‖) =
          ∑ j : κ, ‖C i j‖ * ‖a j‖ := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [← mul_assoc, Real.mul_self_sqrt (norm_nonneg _)]
      have hright1 : ∑ j : κ, (Real.sqrt ‖C i j‖) ^ 2 = ∑ j : κ, ‖C i j‖ := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [Real.sq_sqrt (norm_nonneg _)]
      have hright2 : ∑ j : κ, (Real.sqrt ‖C i j‖ * ‖a j‖) ^ 2 =
          ∑ j : κ, ‖C i j‖ * ‖a j‖ ^ 2 := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
      simpa [hleft, hright1, hright2] using h
    calc
      ‖∑ j : κ, C i j * a j‖ ^ 2 ≤ (∑ j : κ, ‖C i j‖ * ‖a j‖) ^ 2 := hsq
      _ ≤ (∑ j : κ, ‖C i j‖) * (∑ j : κ, ‖C i j‖ * ‖a j‖ ^ 2) := hcs
      _ ≤ R * (∑ j : κ, ‖C i j‖ * ‖a j‖ ^ 2) := by
            refine mul_le_mul_of_nonneg_right (hrow i) ?_
            exact Finset.sum_nonneg (fun _ _ => mul_nonneg (norm_nonneg _) (sq_nonneg _))
  calc
    ∑ i : ι, ‖∑ j : κ, C i j * a j‖ ^ 2
        ≤ ∑ i : ι, R * ∑ j : κ, ‖C i j‖ * ‖a j‖ ^ 2 :=
          Finset.sum_le_sum (fun i _ => hterm i)
    _ = R * ∑ i : ι, ∑ j : κ, ‖C i j‖ * ‖a j‖ ^ 2 := by rw [Finset.mul_sum]
    _ = R * ∑ j : κ, (∑ i : ι, ‖C i j‖) * ‖a j‖ ^ 2 := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [Finset.sum_mul]
    _ ≤ R * ∑ j : κ, S * ‖a j‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ hR
          refine Finset.sum_le_sum (fun j _ => ?_)
          exact mul_le_mul_of_nonneg_right (hcol j) (sq_nonneg _)
    _ = R * (S * ∑ j : κ, ‖a j‖ ^ 2) := by
          congr 1
          rw [Finset.mul_sum]
    _ = R * S * ∑ j : κ, ‖a j‖ ^ 2 := by ring

/-! ### 3. Halász–Montgomery large values -/

/-- Gram entry of the row vectors of `C`:
`gramEntry C i₁ i₂ = ∑ j, C i₁ j * star (C i₂ j)`. -/
def gramEntry {ι κ : Type*} [Fintype κ] (C : ι → κ → ℂ) (i1 i2 : ι) : ℂ :=
  ∑ j : κ, C i1 j * star (C i2 j)

/-- Large-value index set `{i : V ≤ ‖∑ j, C i j * a j‖}`. -/
def largeValueSet {ι κ : Type*} [Fintype ι] [Fintype κ]
    (C : ι → κ → ℂ) (a : κ → ℂ) (V : ℝ) : Finset ι := by
  classical
  exact Finset.univ.filter (fun i => V ≤ ‖∑ j : κ, C i j * a j‖)

theorem gramEntry_apply {ι κ : Type*} [Fintype κ] (C : ι → κ → ℂ) (i1 i2 : ι) :
    gramEntry C i1 i2 = ∑ j : κ, C i1 j * star (C i2 j) := rfl

theorem mem_largeValueSet {ι κ : Type*} [Fintype ι] [Fintype κ]
    (C : ι → κ → ℂ) (a : κ → ℂ) (V : ℝ) (i : ι) :
    i ∈ largeValueSet C a V ↔ V ≤ ‖∑ j : κ, C i j * a j‖ := by
  classical
  simp [largeValueSet]

/-- **Halász–Montgomery large-values inequality.** With `G i₁ i₂ = gramEntry C i₁ i₂`
and `R = largeValueSet C a V`, every `i ∈ R` satisfies `V ≤ ‖(C a) i‖`, and the dual
weights `c i = star ((C a) i) / ‖(C a) i‖` give
`V ^ 2 * |R| ^ 2 ≤ (∑ j, ‖a j‖ ^ 2) * ∑ i₁ ∈ R, ∑ i₂ ∈ R, ‖G i₁ i₂‖`.

The statement is the finite-dimensional unweighted form of the Halász–Montgomery
large-values inequality; compare the weighted version in
`LargeValuesRankinSieve.halasz_montgomery_large_values`, which uses a separate coefficient
family and hypotheses on an arbitrary index set. -/
theorem halasz_montgomery_large_values {ι κ : Type*} [Fintype ι] [Fintype κ]
    (C : ι → κ → ℂ) (a : κ → ℂ) {V : ℝ} (hV : 0 ≤ V) :
    V ^ 2 * ((largeValueSet C a V).card : ℝ) ^ 2 ≤
      (∑ j : κ, ‖a j‖ ^ 2) *
        ∑ i1 ∈ largeValueSet C a V, ∑ i2 ∈ largeValueSet C a V,
          ‖gramEntry C i1 i2‖ := by
  classical
  let R : Finset ι := largeValueSet C a V
  let S : ι → ℂ := fun i => ∑ j : κ, C i j * a j
  let c : ι → ℂ := fun i => if S i = 0 then 0 else star (S i) / (‖S i‖ : ℂ)
  have hmem : ∀ i, i ∈ R ↔ V ≤ ‖S i‖ := by
    intro i
    dsimp only [R, S]
    exact mem_largeValueSet C a V i
  have hc_mul : ∀ i, c i * S i = (‖S i‖ : ℂ) := by
    intro i
    dsimp only [c]
    by_cases h0 : S i = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      have hnorm0 : (‖S i‖ : ℂ) ≠ 0 := by
        exact_mod_cast norm_ne_zero_iff.mpr h0
      have hmul : star (S i) * S i = ((‖S i‖ : ℂ) * (‖S i‖ : ℂ)) := by
        rw [mul_comm, mul_star_eq_ofReal_norm_sq]
        push_cast
        ring
      calc
        star (S i) / (‖S i‖ : ℂ) * S i = (star (S i) * S i) / (‖S i‖ : ℂ) := by
          rw [div_mul_eq_mul_div]
        _ = ((‖S i‖ : ℂ) * (‖S i‖ : ℂ)) / (‖S i‖ : ℂ) := by rw [hmul]
        _ = (‖S i‖ : ℂ) := mul_div_cancel_right₀ _ hnorm0
  have hc_norm : ∀ i, ‖c i‖ ≤ 1 := by
    intro i
    dsimp only [c]
    by_cases h0 : S i = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      rw [norm_div, Complex.star_def, Complex.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _)]
      have hpos : 0 < ‖S i‖ := norm_pos_iff.mpr h0
      rw [div_self hpos.ne']
  have hlhs_eq : ‖∑ i ∈ R, c i * S i‖ = ∑ i ∈ R, ‖S i‖ := by
    have hsum : ∑ i ∈ R, c i * S i = ((∑ i ∈ R, ‖S i‖ : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      exact Finset.sum_congr rfl (fun i _ => hc_mul i)
    rw [hsum, Complex.norm_real,
      Real.norm_of_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _))]
  have hlhs_lb : (R.card : ℝ) * V ≤ ‖∑ i ∈ R, c i * S i‖ := by
    rw [hlhs_eq]
    calc
      (R.card : ℝ) * V = ∑ _i ∈ R, V := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ R, ‖S i‖ := Finset.sum_le_sum (fun i hi => (hmem i).mp hi)
  have hsq_lb : V ^ 2 * (R.card : ℝ) ^ 2 ≤ ‖∑ i ∈ R, c i * S i‖ ^ 2 := by
    have hprod_nonneg : 0 ≤ (R.card : ℝ) * V := mul_nonneg (Nat.cast_nonneg _) hV
    have hpow := pow_le_pow_left₀ hprod_nonneg hlhs_lb 2
    calc
      V ^ 2 * (R.card : ℝ) ^ 2 = ((R.card : ℝ) * V) ^ 2 := by ring
      _ ≤ ‖∑ i ∈ R, c i * S i‖ ^ 2 := hpow
  let e : κ → ℂ := fun j => ∑ i ∈ R, c i * C i j
  have hswap : ∑ i ∈ R, c i * S i = ∑ j : κ, a j * e j := by
    calc
      ∑ i ∈ R, c i * S i
          = ∑ i ∈ R, ∑ j : κ, c i * (C i j * a j) := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            dsimp only [S]
            rw [Finset.mul_sum]
      _ = ∑ j : κ, ∑ i ∈ R, c i * (C i j * a j) := Finset.sum_comm
      _ = ∑ j : κ, a j * e j := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            dsimp only [e]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            ring
  have hexpand : ∑ j : κ, ‖e j‖ ^ 2 =
      (∑ i1 ∈ R, ∑ i2 ∈ R, c i1 * star (c i2) * gramEntry C i1 i2).re := by
    have h1 : ∑ j : κ, ‖e j‖ ^ 2 = (∑ j : κ, e j * star (e j)).re := by
      rw [Complex.re_sum]
      exact Finset.sum_congr rfl (fun j _ => norm_sq_eq_re_mul_star (e j))
    rw [h1]
    congr 1
    calc
      ∑ j : κ, e j * star (e j)
          = ∑ j : κ, ∑ i1 ∈ R, ∑ i2 ∈ R,
              (c i1 * star (c i2)) * (C i1 j * star (C i2 j)) := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            dsimp only [e]
            rw [star_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl (fun i1 _ => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun i2 _ => ?_)
            rw [star_mul]
            ring
      _ = ∑ i1 ∈ R, ∑ i2 ∈ R, ∑ j : κ,
              (c i1 * star (c i2)) * (C i1 j * star (C i2 j)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun i1 _ => ?_)
            rw [Finset.sum_comm]
      _ = ∑ i1 ∈ R, ∑ i2 ∈ R, c i1 * star (c i2) * gramEntry C i1 i2 := by
            refine Finset.sum_congr rfl (fun i1 _ => ?_)
            refine Finset.sum_congr rfl (fun i2 _ => ?_)
            dsimp only [gramEntry]
            rw [Finset.mul_sum]
  have hgram : ∑ j : κ, ‖e j‖ ^ 2 ≤
      ∑ i1 ∈ R, ∑ i2 ∈ R, ‖gramEntry C i1 i2‖ := by
    rw [hexpand]
    refine le_trans (Complex.re_le_norm _) ?_
    refine le_trans (norm_sum_le _ _) ?_
    refine Finset.sum_le_sum (fun i1 _ => ?_)
    refine le_trans (norm_sum_le _ _) ?_
    refine Finset.sum_le_sum (fun i2 _ => ?_)
    calc
      ‖c i1 * star (c i2) * gramEntry C i1 i2‖
          = ‖c i1‖ * ‖c i2‖ * ‖gramEntry C i1 i2‖ := by
            rw [norm_mul, norm_mul, norm_star]
      _ ≤ 1 * 1 * ‖gramEntry C i1 i2‖ := by
            have hprod : ‖c i1‖ * ‖c i2‖ ≤ 1 * 1 :=
              mul_le_mul (hc_norm i1) (hc_norm i2) (norm_nonneg _) zero_le_one
            exact mul_le_mul_of_nonneg_right hprod (norm_nonneg _)
      _ = ‖gramEntry C i1 i2‖ := by rw [one_mul, one_mul]
  have hdual : ‖∑ i ∈ R, c i * S i‖ ^ 2 ≤
      (∑ j : κ, ‖a j‖ ^ 2) * (∑ j : κ, ‖e j‖ ^ 2) := by
    rw [hswap]
    exact norm_sum_mul_sq_le (Finset.univ : Finset κ) a e
  have hfinal : ‖∑ i ∈ R, c i * S i‖ ^ 2 ≤
      (∑ j : κ, ‖a j‖ ^ 2) * ∑ i1 ∈ R, ∑ i2 ∈ R, ‖gramEntry C i1 i2‖ :=
    le_trans hdual (mul_le_mul_of_nonneg_left hgram
      (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
  have hgoal := le_trans hsq_lb hfinal
  simpa [R] using hgoal

/-- Diagonal/off-diagonal separation of the Halász–Montgomery Gram sum. The diagonal
`gramEntry C i i` has norm `∑ j, ‖C i j‖ ^ 2`; the off-diagonal part is summed over
`i₂ ∈ (largeValueSet C a V).erase i₁`. -/
theorem halasz_montgomery_offdiag_split {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (C : ι → κ → ℂ) (a : κ → ℂ) {V : ℝ} (hV : 0 ≤ V) :
    V ^ 2 * ((largeValueSet C a V).card : ℝ) ^ 2 ≤
      (∑ j : κ, ‖a j‖ ^ 2) *
        ((∑ i1 ∈ largeValueSet C a V, ∑ j : κ, ‖C i1 j‖ ^ 2) +
          ∑ i1 ∈ largeValueSet C a V, ∑ i2 ∈ (largeValueSet C a V).erase i1,
            ‖gramEntry C i1 i2‖) := by
  classical
  let R : Finset ι := largeValueSet C a V
  have hbase : V ^ 2 * (R.card : ℝ) ^ 2 ≤
      (∑ j : κ, ‖a j‖ ^ 2) * ∑ i1 ∈ R, ∑ i2 ∈ R, ‖gramEntry C i1 i2‖ := by
    simpa [R] using halasz_montgomery_large_values C a hV
  have hdiag_norm : ∀ i1, ‖gramEntry C i1 i1‖ = ∑ j : κ, ‖C i1 j‖ ^ 2 := by
    intro i1
    have hsum : gramEntry C i1 i1 = ((∑ j : κ, ‖C i1 j‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hsum, Complex.norm_real,
      Real.norm_of_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  have hsplit : ∑ i1 ∈ R, ∑ i2 ∈ R, ‖gramEntry C i1 i2‖ =
      (∑ i1 ∈ R, ∑ j : κ, ‖C i1 j‖ ^ 2) +
        ∑ i1 ∈ R, ∑ i2 ∈ R.erase i1, ‖gramEntry C i1 i2‖ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i1 hi1 => ?_)
    rw [← Finset.add_sum_erase R (fun i2 => ‖gramEntry C i1 i2‖) hi1]
    rw [hdiag_norm i1]
  rw [hsplit] at hbase
  simpa [R] using hbase

/-- Scalar corollary: if every Gram row over `R = largeValueSet C a V` has total absolute
sum at most `M`, then `V ^ 2 * |R| ^ 2 ≤ (∑ j, ‖a j‖ ^ 2) * (|R| * M)`. -/
theorem halasz_montgomery_row_max {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (C : ι → κ → ℂ) (a : κ → ℂ) {V M : ℝ} (hV : 0 ≤ V)
    (hrow : ∀ i1 ∈ largeValueSet C a V,
      ∑ i2 ∈ largeValueSet C a V, ‖gramEntry C i1 i2‖ ≤ M) :
    V ^ 2 * ((largeValueSet C a V).card : ℝ) ^ 2 ≤
      (∑ j : κ, ‖a j‖ ^ 2) * (((largeValueSet C a V).card : ℝ) * M) := by
  have hbase := halasz_montgomery_large_values C a hV
  have hgram : ∑ i1 ∈ largeValueSet C a V,
      ∑ i2 ∈ largeValueSet C a V, ‖gramEntry C i1 i2‖ ≤
        ((largeValueSet C a V).card : ℝ) * M := by
    calc
      ∑ i1 ∈ largeValueSet C a V, ∑ i2 ∈ largeValueSet C a V, ‖gramEntry C i1 i2‖
          ≤ ∑ _i1 ∈ largeValueSet C a V, M := Finset.sum_le_sum hrow
      _ = ((largeValueSet C a V).card : ℝ) * M := by
            rw [Finset.sum_const, nsmul_eq_mul]
  exact le_trans hbase (mul_le_mul_of_nonneg_left hgram
    (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))

/-- Scalar corollary separating diagonal and off-diagonal maximum row sums: if
`∑ j, ‖C i j‖ ^ 2 ≤ D` on `R = largeValueSet C a V`, and `‖gramEntry C i₁ i₂‖ ≤ δ`
for distinct `i₁, i₂ ∈ R`, then
`V ^ 2 * |R| ^ 2 ≤ (∑ j, ‖a j‖ ^ 2) * (|R| * D + |R| * (|R| - 1) * δ)`. -/
theorem halasz_montgomery_diag_offdiag {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (C : ι → κ → ℂ) (a : κ → ℂ) {V D δ : ℝ} (hV : 0 ≤ V)
    (hdiag : ∀ i ∈ largeValueSet C a V, ∑ j : κ, ‖C i j‖ ^ 2 ≤ D)
    (hoff : ∀ i1 ∈ largeValueSet C a V, ∀ i2 ∈ largeValueSet C a V, i1 ≠ i2 →
      ‖gramEntry C i1 i2‖ ≤ δ) :
    V ^ 2 * ((largeValueSet C a V).card : ℝ) ^ 2 ≤
      (∑ j : κ, ‖a j‖ ^ 2) *
        (((largeValueSet C a V).card : ℝ) * D +
          ((largeValueSet C a V).card : ℝ) * (((largeValueSet C a V).card : ℝ) - 1) * δ) := by
  classical
  let R : Finset ι := largeValueSet C a V
  have hbase : V ^ 2 * (R.card : ℝ) ^ 2 ≤
      (∑ j : κ, ‖a j‖ ^ 2) *
        ((∑ i1 ∈ R, ∑ j : κ, ‖C i1 j‖ ^ 2) +
          ∑ i1 ∈ R, ∑ i2 ∈ R.erase i1, ‖gramEntry C i1 i2‖) := by
    simpa [R] using halasz_montgomery_offdiag_split C a hV
  have hdiag_sum : ∑ i1 ∈ R, ∑ j : κ, ‖C i1 j‖ ^ 2 ≤ (R.card : ℝ) * D := by
    calc
      ∑ i1 ∈ R, ∑ j : κ, ‖C i1 j‖ ^ 2 ≤ ∑ _i1 ∈ R, D := by
        refine Finset.sum_le_sum (fun i1 hi1 => ?_)
        exact hdiag i1 hi1
      _ = (R.card : ℝ) * D := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : ∀ i1 ∈ R, ((R.erase i1).card : ℝ) = (R.card : ℝ) - 1 := by
    intro i1 hi1
    have hpos : 1 ≤ R.card := Finset.card_pos.mpr ⟨i1, hi1⟩
    rw [Finset.card_erase_of_mem hi1, Nat.cast_sub hpos, Nat.cast_one]
  have hoff_sum : ∑ i1 ∈ R, ∑ i2 ∈ R.erase i1, ‖gramEntry C i1 i2‖ ≤
      (R.card : ℝ) * ((R.card : ℝ) - 1) * δ := by
    have h1 : ∑ i1 ∈ R, ∑ i2 ∈ R.erase i1, ‖gramEntry C i1 i2‖ ≤
        ∑ i1 ∈ R, (((R.erase i1).card : ℝ) * δ) := by
      refine Finset.sum_le_sum (fun i1 hi1 => ?_)
      calc
        ∑ i2 ∈ R.erase i1, ‖gramEntry C i1 i2‖ ≤ ∑ _i2 ∈ R.erase i1, δ := by
          refine Finset.sum_le_sum (fun i2 hi2 => ?_)
          exact hoff i1 hi1 i2 (Finset.mem_of_mem_erase hi2)
            (Finset.ne_of_mem_erase hi2).symm
        _ = ((R.erase i1).card : ℝ) * δ := by rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ i1 ∈ R, (((R.erase i1).card : ℝ) * δ) =
        (R.card : ℝ) * ((R.card : ℝ) - 1) * δ := by
      calc
        ∑ i1 ∈ R, (((R.erase i1).card : ℝ) * δ)
            = ∑ _i1 ∈ R, ((R.card : ℝ) - 1) * δ := by
              refine Finset.sum_congr rfl (fun i1 hi1 => ?_)
              rw [hcard i1 hi1]
        _ = (R.card : ℝ) * (((R.card : ℝ) - 1) * δ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ = (R.card : ℝ) * ((R.card : ℝ) - 1) * δ := by ring
    exact le_trans h1 (le_of_eq h2)
  have htotal : (∑ i1 ∈ R, ∑ j : κ, ‖C i1 j‖ ^ 2) +
      ∑ i1 ∈ R, ∑ i2 ∈ R.erase i1, ‖gramEntry C i1 i2‖ ≤
        (R.card : ℝ) * D + (R.card : ℝ) * ((R.card : ℝ) - 1) * δ := add_le_add hdiag_sum hoff_sum
  have hA_nonneg : 0 ≤ ∑ j : κ, ‖a j‖ ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hfin := mul_le_mul_of_nonneg_left htotal hA_nonneg
  have hgoal := le_trans hbase hfin
  simpa [R] using hgoal

/-! ### 4. Bilinear dispersion bound -/

/-- The complex double sum in `bilinear_dispersion_bound` is exactly the real row energy
of the bilinear form: `∑ n₁ ∈ N, ∑ n₂ ∈ N, b n₁ * star (b n₂) *
∑ m ∈ M, K m n₁ * star (K m n₂) = (∑ m ∈ M, ‖∑ n ∈ N, b n * K m n‖ ^ 2 : ℝ)`. -/
theorem bilinear_dispersion_energy_eq {μ ν : Type*} (M : Finset μ) (N : Finset ν)
    (b : ν → ℂ) (K : μ → ν → ℂ) :
    (∑ n1 ∈ N, ∑ n2 ∈ N,
        b n1 * star (b n2) * ∑ m ∈ M, K m n1 * star (K m n2)) =
      ((∑ m ∈ M, ‖∑ n ∈ N, b n * K m n‖ ^ 2 : ℝ) : ℂ) := by
  let B : μ → ℂ := fun m => ∑ n ∈ N, b n * K m n
  have hR : ((∑ m ∈ M, ‖B m‖ ^ 2 : ℝ) : ℂ) = ∑ m ∈ M, B m * star (B m) := by
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl (fun m _ => (mul_star_eq_ofReal_norm_sq (B m)).symm)
  change (∑ n1 ∈ N, ∑ n2 ∈ N,
      b n1 * star (b n2) * ∑ m ∈ M, K m n1 * star (K m n2)) =
    ((∑ m ∈ M, ‖B m‖ ^ 2 : ℝ) : ℂ)
  rw [hR]
  calc
    (∑ n1 ∈ N, ∑ n2 ∈ N,
        b n1 * star (b n2) * ∑ m ∈ M, K m n1 * star (K m n2))
        = ∑ n1 ∈ N, ∑ n2 ∈ N, ∑ m ∈ M,
            (b n1 * star (b n2)) * (K m n1 * star (K m n2)) := by
          refine Finset.sum_congr rfl (fun n1 _ => ?_)
          refine Finset.sum_congr rfl (fun n2 _ => ?_)
          rw [Finset.mul_sum]
    _ = ∑ m ∈ M, ∑ n1 ∈ N, ∑ n2 ∈ N,
            (b n1 * star (b n2)) * (K m n1 * star (K m n2)) := by
          calc
            ∑ n1 ∈ N, ∑ n2 ∈ N, ∑ m ∈ M,
                (b n1 * star (b n2)) * (K m n1 * star (K m n2))
                = ∑ n1 ∈ N, ∑ m ∈ M, ∑ n2 ∈ N,
                    (b n1 * star (b n2)) * (K m n1 * star (K m n2)) := by
                  refine Finset.sum_congr rfl (fun n1 _ => ?_)
                  rw [Finset.sum_comm]
            _ = ∑ m ∈ M, ∑ n1 ∈ N, ∑ n2 ∈ N,
                    (b n1 * star (b n2)) * (K m n1 * star (K m n2)) :=
                  Finset.sum_comm
    _ = ∑ m ∈ M, B m * star (B m) := by
          refine Finset.sum_congr rfl (fun m _ => ?_)
          dsimp only [B]
          rw [star_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun n1 _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun n2 _ => ?_)
          rw [star_mul]
          ring

/-- **Bilinear dispersion bound.** For finite sets `M, N`, weights `a : μ → ℂ`,
`b : ν → ℂ`, and a kernel `K : μ → ν → ℂ`, Cauchy–Schwarz in `m` followed by
expansion of the row energy in `n` gives
`‖∑ m ∈ M, a m * ∑ n ∈ N, b n * K m n‖ ^ 2 ≤ (∑ m ∈ M, ‖a m‖ ^ 2) *
(∑ n₁ ∈ N, ∑ n₂ ∈ N, b n₁ * star (b n₂) * ∑ m ∈ M, K m n₁ * star (K m n₂)).re`.
The real part is the natural codomain: by `bilinear_dispersion_energy_eq` the complex
double sum equals `(∑ m ∈ M, ‖∑ n ∈ N, b n * K m n‖ ^ 2 : ℝ)` inside `ℂ`. -/
theorem bilinear_dispersion_bound {μ ν : Type*} (M : Finset μ) (N : Finset ν)
    (a : μ → ℂ) (b : ν → ℂ) (K : μ → ν → ℂ) :
    ‖∑ m ∈ M, a m * ∑ n ∈ N, b n * K m n‖ ^ 2 ≤
      (∑ m ∈ M, ‖a m‖ ^ 2) *
        (∑ n1 ∈ N, ∑ n2 ∈ N,
          b n1 * star (b n2) * ∑ m ∈ M, K m n1 * star (K m n2)).re := by
  have hre : (∑ n1 ∈ N, ∑ n2 ∈ N,
      b n1 * star (b n2) * ∑ m ∈ M, K m n1 * star (K m n2)).re =
      ∑ m ∈ M, ‖∑ n ∈ N, b n * K m n‖ ^ 2 := by
    have h := congrArg Complex.re (bilinear_dispersion_energy_eq M N b K)
    rw [Complex.ofReal_re] at h
    exact h
  rw [hre]
  exact norm_sum_mul_sq_le M a (fun m => ∑ n ∈ N, b n * K m n)

end GoldbachCircleToolkit.LargeSieveDispersion
