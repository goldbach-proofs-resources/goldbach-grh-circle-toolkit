import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Erase
import Mathlib.Tactic
import GoldbachCircleToolkit.LargeSieveDispersionKitCore

/-!
# Trilinear Type III sums, iterated bilinear dispersion, and the hyperbolic product kernel

This module supplies the finite-sum trilinear machinery that complements the bilinear
dispersion engine of `GoldbachCircleToolkit.LargeSieveDispersionKitCore`:

* **Type III regrouping** (`trilinear_sum_regroup_first`, `trilinear_sum_regroup_pair`):
  the exact finite identities rewriting a triple sum with weights `a x * b y * c z` and
  kernel `K x y z` as a bilinear sum against the product index `Y × Z`, or as a bilinear
  sum after grouping the first two variables into `X × Y`.
* **Trilinear dispersion** (`trilinear_dispersion_bound`): applying
  `LargeSieveDispersion.bilinear_dispersion_bound` with the grouped product index gives
  the squared bound
  `‖∑ x, a x * ∑ y, ∑ z, b y * c z * K x y z‖ ^ 2 ≤ (∑ x, ‖a x‖ ^ 2) *
  (∑ y1 y2 z1 z2, b y1 * star (b y2) * c z1 * star (c z2) *
  ∑ x, K x y1 z1 * star (K x y2 z2)).re`.
* **Iterated dispersion to the fourth power** (`iterated_bilinear_dispersion_fourth_pow`,
  `trilinear_dispersion_diag_offdiag_split`): a second Cauchy–Schwarz step in the
  product index bounds the square of the row energy by
  `(∑ y, ‖b y‖ ^ 2) * (∑ z, ‖c z‖ ^ 2)` times the quadruple correlation kernel
  `∑ y1 z1, trilinearCorrelation X K y1 z1 y2 z2 * star (trilinearCorrelation X K y1 z1 y3 z3)`.
  The split form writes the kernel sum as its diagonal part (with the squared
  correlations `‖trilinearCorrelation X K y1 z1 y2 z2‖ ^ 2`) plus the off-diagonal
  part over `(y2, z2) ≠ (y3, z3)`.
* **Hyperbolic product kernel** (`hyperbolicProductKernel`,
  `trilinear_hyperbolic_dispersion_bound`): the specialization
  `K x y z = [x * y * z ≤ N] * F (x * y * z)`, the shape of the triple terms in the
  Heath-Brown `K = 3` decomposition.

Everything is stated over finite sets with complex weights and is proved from Mathlib
only; the first application of Cauchy–Schwarz is delegated to the imported bilinear
dispersion core. The statements are exact finite identities and unconditional upper
bounds: no analytic hypothesis is assumed and no asymptotic notation is used.

Independently authored for `goldbach-grh-circle-toolkit`; Apache-2.0; Mathlib only.
-/

noncomputable section

open scoped BigOperators

namespace GoldbachCircleToolkit.TrilinearDispersion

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

/-- The row-correlation kernel of a trilinear kernel `K`:
`trilinearCorrelation X K y₁ z₁ y₂ z₂ = ∑ x ∈ X, K x y₁ z₁ * star (K x y₂ z₂)`. -/
def trilinearCorrelation {α β γ : Type*} (X : Finset α) (K : α → β → γ → ℂ)
    (y1 : β) (z1 : γ) (y2 : β) (z2 : γ) : ℂ :=
  ∑ x ∈ X, K x y1 z1 * star (K x y2 z2)

/-- The hyperbolic product-support kernel `K(x, y, z) = [x * y * z ≤ N] * F (x * y * z)`
on `ℕ`, intended to be restricted to finite sets `X, Y, Z`. -/
def hyperbolicProductKernel (N : ℕ) (F : ℕ → ℂ) (x y z : ℕ) : ℂ :=
  if x * y * z ≤ N then F (x * y * z) else 0

/-! ### 1. Type III regrouping identities -/

/-- **Type III regrouping, first slice `(α, β × γ)`.** A triple sum is rewritten as a
bilinear sum in `x` against the product index `(y, z)`, whose combined weight is
`b y * c z`. -/
theorem trilinear_sum_regroup_first {α β γ : Type*} (X : Finset α) (Y : Finset β)
    (Z : Finset γ) (a : α → ℂ) (b : β → ℂ) (c : γ → ℂ) (K : α → β → γ → ℂ) :
    (∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, a x * b y * c z * K x y z) =
      ∑ x ∈ X, a x *
        ∑ p ∈ Y ×ˢ Z, (b p.1 * c p.2) * K x p.1 p.2 := by
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.mul_sum, Finset.sum_product]
  refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun z _ => ?_))
  ring

/-- **Type III regrouping, second slice `(α × β, γ)`.** A triple sum is rewritten as a
bilinear sum against the first two variables grouped into `(x, y)` and the remaining
variable `z`. -/
theorem trilinear_sum_regroup_pair {α β γ : Type*} (X : Finset α) (Y : Finset β)
    (Z : Finset γ) (a : α → ℂ) (b : β → ℂ) (c : γ → ℂ) (K : α → β → γ → ℂ) :
    (∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, a x * b y * c z * K x y z) =
      ∑ p ∈ X ×ˢ Y, (a p.1 * b p.2) * ∑ z ∈ Z, c z * K p.1 p.2 z := by
  calc
    (∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, a x * b y * c z * K x y z)
        = ∑ x ∈ X, ∑ y ∈ Y, (a x * b y) * ∑ z ∈ Z, c z * K x y z := by
          refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun z _ => ?_)
          ring
    _ = ∑ p ∈ X ×ˢ Y, (a p.1 * b p.2) * ∑ z ∈ Z, c z * K p.1 p.2 z := by
          rw [Finset.sum_product]

/-! ### 2. Trilinear dispersion bound -/

/-- Reindexing the product-index dispersion double sum into the four sums over
`y₁, y₂, z₁, z₂`. -/
private lemma packed_dispersion_sum_eq {α β γ : Type*} (X : Finset α) (Y : Finset β)
    (Z : Finset γ) (b : β → ℂ) (c : γ → ℂ) (K : α → β → γ → ℂ) :
    (∑ p1 ∈ Y ×ˢ Z, ∑ p2 ∈ Y ×ˢ Z,
        (b p1.1 * c p1.2) * star (b p2.1 * c p2.2) *
          ∑ x ∈ X, K x p1.1 p1.2 * star (K x p2.1 p2.2)) =
      ∑ y1 ∈ Y, ∑ y2 ∈ Y, ∑ z1 ∈ Z, ∑ z2 ∈ Z,
        b y1 * star (b y2) * c z1 * star (c z2) *
          ∑ x ∈ X, K x y1 z1 * star (K x y2 z2) := by
  calc
    (∑ p1 ∈ Y ×ˢ Z, ∑ p2 ∈ Y ×ˢ Z,
        (b p1.1 * c p1.2) * star (b p2.1 * c p2.2) *
          ∑ x ∈ X, K x p1.1 p1.2 * star (K x p2.1 p2.2))
        = ∑ y1 ∈ Y, ∑ z1 ∈ Z, ∑ y2 ∈ Y, ∑ z2 ∈ Z,
            (b y1 * c z1) * star (b y2 * c z2) *
              ∑ x ∈ X, K x y1 z1 * star (K x y2 z2) := by
          simp only [Finset.sum_product]
    _ = ∑ y1 ∈ Y, ∑ y2 ∈ Y, ∑ z1 ∈ Z, ∑ z2 ∈ Z,
            (b y1 * c z1) * star (b y2 * c z2) *
              ∑ x ∈ X, K x y1 z1 * star (K x y2 z2) := by
          refine Finset.sum_congr rfl (fun y1 _ => ?_)
          exact Finset.sum_comm
    _ = ∑ y1 ∈ Y, ∑ y2 ∈ Y, ∑ z1 ∈ Z, ∑ z2 ∈ Z,
            b y1 * star (b y2) * c z1 * star (c z2) *
              ∑ x ∈ X, K x y1 z1 * star (K x y2 z2) := by
          refine Finset.sum_congr rfl (fun y1 _ =>
            Finset.sum_congr rfl (fun y2 _ =>
              Finset.sum_congr rfl (fun z1 _ =>
                Finset.sum_congr rfl (fun z2 _ => ?_))))
          rw [star_mul]
          ring

/-- **Trilinear dispersion bound.** Cauchy–Schwarz in `x` followed by expansion of the
row energy in the grouped index `(y, z)` gives
`‖∑ x, a x * ∑ y, ∑ z, b y * c z * K x y z‖ ^ 2 ≤ (∑ x, ‖a x‖ ^ 2) *
(∑ y₁ y₂ z₁ z₂, b y₁ * star (b y₂) * c z₁ * star (c z₂) *
∑ x, K x y₁ z₁ * star (K x y₂ z₂)).re`.
The proof is the bilinear dispersion bound of
`GoldbachCircleToolkit.LargeSieveDispersionKitCore` applied to the product index
`Y × Z` with combined weight `(y, z) ↦ b y * c z`. -/
theorem trilinear_dispersion_bound {α β γ : Type*} (X : Finset α) (Y : Finset β)
    (Z : Finset γ) (a : α → ℂ) (b : β → ℂ) (c : γ → ℂ) (K : α → β → γ → ℂ) :
    ‖∑ x ∈ X, a x * ∑ y ∈ Y, ∑ z ∈ Z, b y * c z * K x y z‖ ^ 2 ≤
      (∑ x ∈ X, ‖a x‖ ^ 2) *
        (∑ y1 ∈ Y, ∑ y2 ∈ Y, ∑ z1 ∈ Z, ∑ z2 ∈ Z,
          b y1 * star (b y2) * c z1 * star (c z2) *
            ∑ x ∈ X, K x y1 z1 * star (K x y2 z2)).re := by
  have h := LargeSieveDispersion.bilinear_dispersion_bound X (Y ×ˢ Z) a
    (fun p : β × γ => b p.1 * c p.2) (fun x p => K x p.1 p.2)
  have hL : (∑ x ∈ X, a x * ∑ p ∈ Y ×ˢ Z, (b p.1 * c p.2) * K x p.1 p.2) =
      ∑ x ∈ X, a x * ∑ y ∈ Y, ∑ z ∈ Z, b y * c z * K x y z := by
    refine Finset.sum_congr rfl (fun x _ => ?_)
    congr 1
    simp only [Finset.sum_product]
  rw [hL, packed_dispersion_sum_eq X Y Z b c K] at h
  exact h

/-! ### 3. Iterated dispersion and the fourth-power energy bound -/

/-- Second Cauchy–Schwarz step: the square of the row energy of a packed bilinear form is
bounded by the `w`-energy times the real part of the quadruple correlation kernel. -/
private lemma energy_sq_le_packed {α δ : Type*} (X : Finset α) (P : Finset δ)
    (w : δ → ℂ) (K' : α → δ → ℂ) :
    (∑ x ∈ X, ‖∑ p ∈ P, w p * K' x p‖ ^ 2) ^ 2 ≤
      (∑ p ∈ P, ‖w p‖ ^ 2) *
        (∑ p2 ∈ P, ∑ p3 ∈ P, star (w p2) * w p3 *
          ∑ p1 ∈ P, (∑ x ∈ X, K' x p1 * star (K' x p2)) *
            star (∑ x ∈ X, K' x p1 * star (K' x p3))).re := by
  let D : δ → ℂ := fun p1 => ∑ p2 ∈ P, star (w p2) *
    ∑ x ∈ X, K' x p1 * star (K' x p2)
  have hcomplex : (∑ p1 ∈ P, w p1 * D p1) =
      ((∑ x ∈ X, ‖∑ p ∈ P, w p * K' x p‖ ^ 2 : ℝ) : ℂ) := by
    rw [← LargeSieveDispersion.bilinear_dispersion_energy_eq X P w K']
    refine Finset.sum_congr rfl (fun p1 _ => ?_)
    dsimp only [D]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun p2 _ => ?_)
    ring
  have hQ : ∑ p1 ∈ P, ‖D p1‖ ^ 2 =
      (∑ p2 ∈ P, ∑ p3 ∈ P, star (w p2) * w p3 *
        ∑ p1 ∈ P, (∑ x ∈ X, K' x p1 * star (K' x p2)) *
          star (∑ x ∈ X, K' x p1 * star (K' x p3))).re := by
    have h1 : ∑ p1 ∈ P, ‖D p1‖ ^ 2 = (∑ p1 ∈ P, D p1 * star (D p1)).re := by
      rw [Complex.re_sum]
      exact Finset.sum_congr rfl (fun p1 _ => norm_sq_eq_re_mul_star (D p1))
    have h2 : (∑ p1 ∈ P, D p1 * star (D p1)) =
        ∑ p2 ∈ P, ∑ p3 ∈ P, star (w p2) * w p3 *
          ∑ p1 ∈ P, (∑ x ∈ X, K' x p1 * star (K' x p2)) *
            star (∑ x ∈ X, K' x p1 * star (K' x p3)) := by
      let G : δ → δ → δ → ℂ := fun p1 p2 p3 =>
        star (w p2) * w p3 * (∑ x ∈ X, K' x p1 * star (K' x p2)) *
          star (∑ x ∈ X, K' x p1 * star (K' x p3))
      have hG : (∑ p1 ∈ P, D p1 * star (D p1)) =
          ∑ p1 ∈ P, ∑ p2 ∈ P, ∑ p3 ∈ P, G p1 p2 p3 := by
        refine Finset.sum_congr rfl (fun p1 _ => ?_)
        dsimp only [D, G]
        have hstarD : star (∑ p2 ∈ P, star (w p2) *
              ∑ x ∈ X, K' x p1 * star (K' x p2)) =
            ∑ p3 ∈ P, star (∑ x ∈ X, K' x p1 * star (K' x p3)) * w p3 := by
          rw [star_sum]
          refine Finset.sum_congr rfl (fun p3 _ => ?_)
          rw [star_mul, star_star]
        calc
          (∑ p2 ∈ P, star (w p2) * ∑ x ∈ X, K' x p1 * star (K' x p2)) *
              star (∑ p2 ∈ P, star (w p2) * ∑ x ∈ X, K' x p1 * star (K' x p2))
              = (∑ p2 ∈ P, star (w p2) * ∑ x ∈ X, K' x p1 * star (K' x p2)) *
                  (∑ p3 ∈ P, star (∑ x ∈ X, K' x p1 * star (K' x p3)) * w p3) := by
                rw [hstarD]
          _ = ∑ p2 ∈ P, ∑ p3 ∈ P, star (w p2) * w p3 *
                (∑ x ∈ X, K' x p1 * star (K' x p2)) *
                  star (∑ x ∈ X, K' x p1 * star (K' x p3)) := by
                rw [Finset.sum_mul_sum]
                refine Finset.sum_congr rfl (fun p2 _ =>
                  Finset.sum_congr rfl (fun p3 _ => ?_))
                ring
      rw [hG]
      calc
        (∑ p1 ∈ P, ∑ p2 ∈ P, ∑ p3 ∈ P, G p1 p2 p3)
            = ∑ p2 ∈ P, ∑ p1 ∈ P, ∑ p3 ∈ P, G p1 p2 p3 := Finset.sum_comm
        _ = ∑ p2 ∈ P, ∑ p3 ∈ P, ∑ p1 ∈ P, G p1 p2 p3 := by
              refine Finset.sum_congr rfl (fun p2 _ => Finset.sum_comm)
        _ = ∑ p2 ∈ P, ∑ p3 ∈ P, star (w p2) * w p3 *
              ∑ p1 ∈ P, (∑ x ∈ X, K' x p1 * star (K' x p2)) *
                star (∑ x ∈ X, K' x p1 * star (K' x p3)) := by
              refine Finset.sum_congr rfl (fun p2 _ =>
                Finset.sum_congr rfl (fun p3 _ => ?_))
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun p1 _ => ?_)
              dsimp only [G]
              ring
    rw [h1, h2]
  have hE_nonneg : 0 ≤ ∑ x ∈ X, ‖∑ p ∈ P, w p * K' x p‖ ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  calc
    (∑ x ∈ X, ‖∑ p ∈ P, w p * K' x p‖ ^ 2) ^ 2
        = ‖∑ p1 ∈ P, w p1 * D p1‖ ^ 2 := by
          rw [hcomplex, Complex.norm_real, Real.norm_of_nonneg hE_nonneg]
    _ ≤ (∑ p1 ∈ P, ‖w p1‖ ^ 2) * (∑ p1 ∈ P, ‖D p1‖ ^ 2) :=
          norm_sum_mul_sq_le P w D
    _ = (∑ p1 ∈ P, ‖w p1‖ ^ 2) *
          (∑ p2 ∈ P, ∑ p3 ∈ P, star (w p2) * w p3 *
            ∑ p1 ∈ P, (∑ x ∈ X, K' x p1 * star (K' x p2)) *
              star (∑ x ∈ X, K' x p1 * star (K' x p3))).re := by
          rw [hQ]

/-- Packed fourth-power bound obtained by combining the bilinear dispersion bound with
the second Cauchy–Schwarz step `energy_sq_le_packed`. -/
private lemma fourth_pow_packed {α δ : Type*} (X : Finset α) (P : Finset δ)
    (a : α → ℂ) (w : δ → ℂ) (K' : α → δ → ℂ) :
    ‖∑ x ∈ X, a x * ∑ p ∈ P, w p * K' x p‖ ^ 4 ≤
      (∑ x ∈ X, ‖a x‖ ^ 2) ^ 2 * (∑ p ∈ P, ‖w p‖ ^ 2) *
        (∑ p2 ∈ P, ∑ p3 ∈ P, star (w p2) * w p3 *
          ∑ p1 ∈ P, (∑ x ∈ X, K' x p1 * star (K' x p2)) *
            star (∑ x ∈ X, K' x p1 * star (K' x p3))).re := by
  have h1 : ‖∑ x ∈ X, a x * ∑ p ∈ P, w p * K' x p‖ ^ 2 ≤
      (∑ x ∈ X, ‖a x‖ ^ 2) * (∑ x ∈ X, ‖∑ p ∈ P, w p * K' x p‖ ^ 2) := by
    have h := LargeSieveDispersion.bilinear_dispersion_bound X P a w K'
    have hEnergy : (∑ p1 ∈ P, ∑ p2 ∈ P, w p1 * star (w p2) *
        ∑ x ∈ X, K' x p1 * star (K' x p2)).re =
        ∑ x ∈ X, ‖∑ p ∈ P, w p * K' x p‖ ^ 2 := by
      have hh := congrArg Complex.re
        (LargeSieveDispersion.bilinear_dispersion_energy_eq X P w K')
      simpa only [Complex.ofReal_re] using hh
    rwa [hEnergy] at h
  have h2 := energy_sq_le_packed X P w K'
  calc
    ‖∑ x ∈ X, a x * ∑ p ∈ P, w p * K' x p‖ ^ 4
        = (‖∑ x ∈ X, a x * ∑ p ∈ P, w p * K' x p‖ ^ 2) ^ 2 := by ring
    _ ≤ ((∑ x ∈ X, ‖a x‖ ^ 2) *
          (∑ x ∈ X, ‖∑ p ∈ P, w p * K' x p‖ ^ 2)) ^ 2 := by
          exact pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ = (∑ x ∈ X, ‖a x‖ ^ 2) ^ 2 *
          (∑ x ∈ X, ‖∑ p ∈ P, w p * K' x p‖ ^ 2) ^ 2 := by ring
    _ ≤ (∑ x ∈ X, ‖a x‖ ^ 2) ^ 2 *
          ((∑ p ∈ P, ‖w p‖ ^ 2) *
            (∑ p2 ∈ P, ∑ p3 ∈ P, star (w p2) * w p3 *
              ∑ p1 ∈ P, (∑ x ∈ X, K' x p1 * star (K' x p2)) *
                star (∑ x ∈ X, K' x p1 * star (K' x p3))).re) := by
          exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = (∑ x ∈ X, ‖a x‖ ^ 2) ^ 2 * (∑ p ∈ P, ‖w p‖ ^ 2) *
          (∑ p2 ∈ P, ∑ p3 ∈ P, star (w p2) * w p3 *
            ∑ p1 ∈ P, (∑ x ∈ X, K' x p1 * star (K' x p2)) *
              star (∑ x ∈ X, K' x p1 * star (K' x p3))).re := by ring

/-- **Iterated bilinear dispersion, fourth-power form.** Combining
`trilinear_dispersion_bound` with a second Cauchy–Schwarz step in the product variable
gives
`‖∑ x, ∑ y, ∑ z, a x * b y * c z * K x y z‖ ^ 4 ≤
(∑ x, ‖a x‖ ^ 2) ^ 2 * (∑ y, ‖b y‖ ^ 2) * (∑ z, ‖c z‖ ^ 2) *
(∑ y₂ y₃ z₂ z₃, star (b y₂) * b y₃ * star (c z₂) * c z₃ *
∑ y₁ z₁, trilinearCorrelation X K y₁ z₁ y₂ z₂ *
star (trilinearCorrelation X K y₁ z₁ y₃ z₃)).re`.
The quadruple correlation kernel is the product of the two row correlations
`trilinearCorrelation X K y₁ z₁ y₂ z₂` and `trilinearCorrelation X K y₁ z₁ y₃ z₃`,
summed over the shared pair `(y₁, z₁)`. -/
theorem iterated_bilinear_dispersion_fourth_pow {α β γ : Type*}
    (X : Finset α) (Y : Finset β) (Z : Finset γ)
    (a : α → ℂ) (b : β → ℂ) (c : γ → ℂ) (K : α → β → γ → ℂ) :
    ‖∑ x ∈ X, a x * ∑ y ∈ Y, ∑ z ∈ Z, b y * c z * K x y z‖ ^ 4 ≤
      (∑ x ∈ X, ‖a x‖ ^ 2) ^ 2 * (∑ y ∈ Y, ‖b y‖ ^ 2) * (∑ z ∈ Z, ‖c z‖ ^ 2) *
        (∑ y2 ∈ Y, ∑ z2 ∈ Z, ∑ y3 ∈ Y, ∑ z3 ∈ Z,
          star (b y2) * b y3 * star (c z2) * c z3 *
            ∑ y1 ∈ Y, ∑ z1 ∈ Z,
              trilinearCorrelation X K y1 z1 y2 z2 *
                star (trilinearCorrelation X K y1 z1 y3 z3)).re := by
  have h := fourth_pow_packed X (Y ×ˢ Z) a
    (fun p : β × γ => b p.1 * c p.2) (fun x p => K x p.1 p.2)
  have hT : (∑ x ∈ X, a x * ∑ p ∈ Y ×ˢ Z, (b p.1 * c p.2) * K x p.1 p.2) =
      ∑ x ∈ X, a x * ∑ y ∈ Y, ∑ z ∈ Z, b y * c z * K x y z := by
    refine Finset.sum_congr rfl (fun x _ => ?_)
    congr 1
    simp only [Finset.sum_product]
  have hB : (∑ p ∈ Y ×ˢ Z, ‖b p.1 * c p.2‖ ^ 2) =
      (∑ y ∈ Y, ‖b y‖ ^ 2) * (∑ z ∈ Z, ‖c z‖ ^ 2) := by
    rw [Finset.sum_product]
    symm
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun z _ => ?_))
    dsimp only
    rw [norm_mul, mul_pow]
  have hQ : (∑ p2 ∈ Y ×ˢ Z, ∑ p3 ∈ Y ×ˢ Z,
        star (b p2.1 * c p2.2) * (b p3.1 * c p3.2) *
          ∑ p1 ∈ Y ×ˢ Z, (∑ x ∈ X, K x p1.1 p1.2 * star (K x p2.1 p2.2)) *
            star (∑ x ∈ X, K x p1.1 p1.2 * star (K x p3.1 p3.2))).re =
      (∑ y2 ∈ Y, ∑ z2 ∈ Z, ∑ y3 ∈ Y, ∑ z3 ∈ Z,
        star (b y2) * b y3 * star (c z2) * c z3 *
          ∑ y1 ∈ Y, ∑ z1 ∈ Z,
            trilinearCorrelation X K y1 z1 y2 z2 *
              star (trilinearCorrelation X K y1 z1 y3 z3)).re := by
    congr 1
    simp only [Finset.sum_product, trilinearCorrelation]
    refine Finset.sum_congr rfl (fun y2 _ => Finset.sum_congr rfl (fun z2 _ =>
      Finset.sum_congr rfl (fun y3 _ => Finset.sum_congr rfl (fun z3 _ => ?_))))
    rw [star_mul]
    ring
  simp only [hT, hB, hQ] at h
  simpa only [mul_assoc] using h

/-! ### 4. Hyperbolic product kernel specialization -/

/-- **Hyperbolic product-support dispersion bound.** Specializing the trilinear kernel to
`K x y z = [x * y * z ≤ N] * F (x * y * z)` gives the dispersion bound for the hyperbolic
region `{(x, y, z) ∈ X × Y × Z : x * y * z ≤ N}`, the finite triple-term shape needed
for the `K = 3` Heath-Brown decomposition. -/
theorem trilinear_hyperbolic_dispersion_bound (X Y Z : Finset ℕ) (a b c : ℕ → ℂ)
    (F : ℕ → ℂ) (N : ℕ) :
    ‖∑ x ∈ X, a x * ∑ y ∈ Y, ∑ z ∈ Z,
        b y * c z * hyperbolicProductKernel N F x y z‖ ^ 2 ≤
      (∑ x ∈ X, ‖a x‖ ^ 2) *
        (∑ y1 ∈ Y, ∑ y2 ∈ Y, ∑ z1 ∈ Z, ∑ z2 ∈ Z,
          b y1 * star (b y2) * c z1 * star (c z2) *
            ∑ x ∈ X, hyperbolicProductKernel N F x y1 z1 *
              star (hyperbolicProductKernel N F x y2 z2)).re :=
  trilinear_dispersion_bound X Y Z a b c (hyperbolicProductKernel N F)

/-! ### Private split conversion helpers -/

/-- A finite sum with an `if p₂ = p₃ then 0 else G p₃` weight equals the same sum over
`P.erase p₂`. -/
private lemma sum_ite_eq_erase {δ : Type*} [DecidableEq δ] (P : Finset δ) (p2 : δ)
    (G : δ → ℂ) :
    (∑ p3 ∈ P, if p2 = p3 then (0 : ℂ) else G p3) = ∑ p3 ∈ P.erase p2, G p3 := by
  by_cases hp2 : p2 ∈ P
  · rw [← Finset.add_sum_erase P (fun p3 => if p2 = p3 then (0 : ℂ) else G p3) hp2]
    rw [ite_eq_left rfl, zero_add]
    refine Finset.sum_congr rfl (fun p3 hp3 => ?_)
    rw [ite_eq_right]
    intro h
    exact Finset.ne_of_mem_erase hp3 h.symm
  · rw [Finset.erase_eq_self.mpr hp2]
    refine Finset.sum_congr rfl (fun p3 hp3 => ?_)
    rw [ite_eq_right]
    intro h
    exact hp2 (h.symm ▸ hp3)

/-- The off-diagonal erased sum of real parts equals the `if p₂ = p₃` version. -/
private lemma sum_erase_re_eq_ite_sum {δ : Type*} [DecidableEq δ] (P : Finset δ)
    (F : δ → δ → ℂ) :
    (∑ p2 ∈ P, ∑ p3 ∈ P.erase p2, (F p2 p3).re) =
      ∑ p2 ∈ P, ∑ p3 ∈ P, if p2 = p3 then (0 : ℝ) else (F p2 p3).re := by
  refine Finset.sum_congr rfl (fun p2 _ => ?_)
  have h1 := congrArg Complex.re (sum_ite_eq_erase P p2 (fun p3 => F p2 p3))
  rw [Complex.re_sum, Complex.re_sum] at h1
  rw [← h1]
  refine Finset.sum_congr rfl (fun p3 _ => ?_)
  by_cases h : p2 = p3 <;> simp [h]

/-- The diagonal part of the packed dispersion double sum. -/
private lemma quadruple_diag_offdiag_re {α δ : Type*} (X : Finset α) (P : Finset δ)
    [DecidableEq δ] (w : δ → ℂ) (K' : α → δ → ℂ) :
    (∑ p2 ∈ P, ∑ p3 ∈ P, star (w p2) * w p3 *
        ∑ p1 ∈ P, (∑ x ∈ X, K' x p1 * star (K' x p2)) *
          star (∑ x ∈ X, K' x p1 * star (K' x p3))).re =
      (∑ p2 ∈ P, ‖w p2‖ ^ 2 *
          ∑ p1 ∈ P, ‖∑ x ∈ X, K' x p1 * star (K' x p2)‖ ^ 2) +
        ∑ p2 ∈ P, ∑ p3 ∈ P.erase p2,
          (star (w p2) * w p3 *
            ∑ p1 ∈ P, (∑ x ∈ X, K' x p1 * star (K' x p2)) *
              star (∑ x ∈ X, K' x p1 * star (K' x p3))).re := by
  classical
  let C : δ → δ → ℂ := fun p1 p2 => ∑ x ∈ X, K' x p1 * star (K' x p2)
  let F : δ → δ → ℂ := fun p2 p3 => star (w p2) * w p3 * ∑ p1 ∈ P, C p1 p2 * star (C p1 p3)
  have hsplit : (∑ p2 ∈ P, ∑ p3 ∈ P, F p2 p3) =
      ∑ p2 ∈ P, F p2 p2 + ∑ p2 ∈ P, ∑ p3 ∈ P.erase p2, F p2 p3 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun p2 hp2 => ?_)
    exact (Finset.add_sum_erase P (fun p3 => F p2 p3) hp2).symm
  have hdiag : ∑ p2 ∈ P, F p2 p2 =
      ((∑ p2 ∈ P, ‖w p2‖ ^ 2 * ∑ p1 ∈ P, ‖C p1 p2‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl (fun p2 _ => ?_)
    have h1 : star (w p2) * w p2 = ((‖w p2‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, mul_star_eq_ofReal_norm_sq]
    have h2 : ∑ p1 ∈ P, C p1 p2 * star (C p1 p2) =
        ((∑ p1 ∈ P, ‖C p1 p2‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      exact Finset.sum_congr rfl (fun p1 _ => mul_star_eq_ofReal_norm_sq (C p1 p2))
    dsimp only [F]
    rw [h1, h2, ← Complex.ofReal_mul]
  have key : (∑ p2 ∈ P, ∑ p3 ∈ P, F p2 p3).re =
      (∑ p2 ∈ P, ‖w p2‖ ^ 2 * ∑ p1 ∈ P, ‖C p1 p2‖ ^ 2) +
        ∑ p2 ∈ P, ∑ p3 ∈ P.erase p2, (F p2 p3).re := by
    calc
      (∑ p2 ∈ P, ∑ p3 ∈ P, F p2 p3).re
          = (∑ p2 ∈ P, F p2 p2).re +
              (∑ p2 ∈ P, ∑ p3 ∈ P.erase p2, F p2 p3).re := by
            rw [hsplit, Complex.add_re]
      _ = (∑ p2 ∈ P, ‖w p2‖ ^ 2 * ∑ p1 ∈ P, ‖C p1 p2‖ ^ 2) +
            ∑ p2 ∈ P, ∑ p3 ∈ P.erase p2, (F p2 p3).re := by
            rw [hdiag, Complex.ofReal_re]
            simp only [Complex.re_sum]
  dsimp only [F, C] at key
  exact key

/-- Diagonal part of the packed kernel, written in the `(y₂, z₂, y₁, z₁)` coordinates. -/
private lemma diag_packed_eq {α β γ : Type*} (X : Finset α) (Y : Finset β) (Z : Finset γ)
    (b : β → ℂ) (c : γ → ℂ) (K : α → β → γ → ℂ) :
    (∑ p2 ∈ Y ×ˢ Z, ‖b p2.1 * c p2.2‖ ^ 2 *
        ∑ p1 ∈ Y ×ˢ Z, ‖∑ x ∈ X, K x p1.1 p1.2 * star (K x p2.1 p2.2)‖ ^ 2) =
      ∑ y2 ∈ Y, ∑ z2 ∈ Z, ‖b y2‖ ^ 2 * ‖c z2‖ ^ 2 *
        ∑ y1 ∈ Y, ∑ z1 ∈ Z,
          ‖trilinearCorrelation X K y1 z1 y2 z2‖ ^ 2 := by
  simp only [Finset.sum_product, trilinearCorrelation]
  refine Finset.sum_congr rfl (fun y2 _ => Finset.sum_congr rfl (fun z2 _ => ?_))
  rw [norm_mul, mul_pow]

/-- Off-diagonal part of the packed kernel in the `(y, z)` coordinates, with the
diagonal removed by an explicit `if`. -/
private lemma offdiag_yz_eq_ite_packed {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (X : Finset α) (Y : Finset β) (Z : Finset γ) (b : β → ℂ) (c : γ → ℂ)
    (K : α → β → γ → ℂ) :
    (∑ y2 ∈ Y, ∑ z2 ∈ Z, ∑ y3 ∈ Y, ∑ z3 ∈ Z,
      if (y2, z2) = (y3, z3) then (0 : ℝ) else
        (star (b y2) * b y3 * star (c z2) * c z3 *
          ∑ y1 ∈ Y, ∑ z1 ∈ Z,
            trilinearCorrelation X K y1 z1 y2 z2 *
              star (trilinearCorrelation X K y1 z1 y3 z3)).re) =
    ∑ p2 ∈ Y ×ˢ Z, ∑ p3 ∈ Y ×ˢ Z,
      if p2 = p3 then (0 : ℝ) else
        (star (b p2.1 * c p2.2) * (b p3.1 * c p3.2) *
          ∑ p1 ∈ Y ×ˢ Z,
            (∑ x ∈ X, K x p1.1 p1.2 * star (K x p2.1 p2.2)) *
              star (∑ x ∈ X, K x p1.1 p1.2 * star (K x p3.1 p3.2))).re := by
  simp only [Finset.sum_product, trilinearCorrelation]
  refine Finset.sum_congr rfl (fun y2 _ => Finset.sum_congr rfl (fun z2 _ =>
    Finset.sum_congr rfl (fun y3 _ => Finset.sum_congr rfl (fun z3 _ => ?_))))
  by_cases h : (y2, z2) = (y3, z3)
  · simp [h]
  · simp only [ite_eq_right h]
    congr 1
    rw [star_mul]
    ring

/-- **Diagonal/off-diagonal split of the fourth-power bound.** The quadruple correlation
kernel is split into the diagonal `(y₂, z₂) = (y₃, z₃)`, where the kernel becomes the
squared row correlation `‖trilinearCorrelation X K y₁ z₁ y₂ z₂‖ ^ 2`, and the
off-diagonal part over `(y₂, z₂) ≠ (y₃, z₃)`. -/
theorem trilinear_dispersion_diag_offdiag_split {α β γ : Type*}
    [DecidableEq β] [DecidableEq γ]
    (X : Finset α) (Y : Finset β) (Z : Finset γ)
    (a : α → ℂ) (b : β → ℂ) (c : γ → ℂ) (K : α → β → γ → ℂ) :
    ‖∑ x ∈ X, a x * ∑ y ∈ Y, ∑ z ∈ Z, b y * c z * K x y z‖ ^ 4 ≤
      (∑ x ∈ X, ‖a x‖ ^ 2) ^ 2 * (∑ y ∈ Y, ‖b y‖ ^ 2) * (∑ z ∈ Z, ‖c z‖ ^ 2) *
        ((∑ y2 ∈ Y, ∑ z2 ∈ Z, ‖b y2‖ ^ 2 * ‖c z2‖ ^ 2 *
            ∑ y1 ∈ Y, ∑ z1 ∈ Z, ‖trilinearCorrelation X K y1 z1 y2 z2‖ ^ 2) +
          ∑ y2 ∈ Y, ∑ z2 ∈ Z, ∑ y3 ∈ Y, ∑ z3 ∈ Z,
            if (y2, z2) = (y3, z3) then (0 : ℝ) else
              (star (b y2) * b y3 * star (c z2) * c z3 *
                ∑ y1 ∈ Y, ∑ z1 ∈ Z,
                  trilinearCorrelation X K y1 z1 y2 z2 *
                    star (trilinearCorrelation X K y1 z1 y3 z3)).re) := by
  have h := fourth_pow_packed X (Y ×ˢ Z) a
    (fun p : β × γ => b p.1 * c p.2) (fun x p => K x p.1 p.2)
  have hT : (∑ x ∈ X, a x * ∑ p ∈ Y ×ˢ Z, (b p.1 * c p.2) * K x p.1 p.2) =
      ∑ x ∈ X, a x * ∑ y ∈ Y, ∑ z ∈ Z, b y * c z * K x y z := by
    refine Finset.sum_congr rfl (fun x _ => ?_)
    congr 1
    simp only [Finset.sum_product]
  have hB : (∑ p ∈ Y ×ˢ Z, ‖b p.1 * c p.2‖ ^ 2) =
      (∑ y ∈ Y, ‖b y‖ ^ 2) * (∑ z ∈ Z, ‖c z‖ ^ 2) := by
    rw [Finset.sum_product]
    symm
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun z _ => ?_))
    dsimp only
    rw [norm_mul, mul_pow]
  have hdiagOff := quadruple_diag_offdiag_re X (Y ×ˢ Z)
    (fun p : β × γ => b p.1 * c p.2) (fun x p => K x p.1 p.2)
  have hdiag := diag_packed_eq X Y Z b c K
  have hoff := offdiag_yz_eq_ite_packed X Y Z b c K
  have herase := sum_erase_re_eq_ite_sum (Y ×ˢ Z)
    (fun p2 p3 => star ((fun p : β × γ => b p.1 * c p.2) p2) *
      (fun p : β × γ => b p.1 * c p.2) p3 *
        ∑ p1 ∈ Y ×ˢ Z,
          (∑ x ∈ X, (fun x p => K x p.1 p.2) x p1 *
              star ((fun x p => K x p.1 p.2) x p2)) *
            star (∑ x ∈ X, (fun x p => K x p.1 p.2) x p1 *
              star ((fun x p => K x p.1 p.2) x p3)))
  have hoffErase : (∑ p2 ∈ Y ×ˢ Z, ∑ p3 ∈ (Y ×ˢ Z).erase p2,
        (star ((fun p : β × γ => b p.1 * c p.2) p2) *
          (fun p : β × γ => b p.1 * c p.2) p3 *
            ∑ p1 ∈ Y ×ˢ Z,
              (∑ x ∈ X, (fun x p => K x p.1 p.2) x p1 *
                  star ((fun x p => K x p.1 p.2) x p2)) *
                star (∑ x ∈ X, (fun x p => K x p.1 p.2) x p1 *
                  star ((fun x p => K x p.1 p.2) x p3))).re) =
      ∑ y2 ∈ Y, ∑ z2 ∈ Z, ∑ y3 ∈ Y, ∑ z3 ∈ Z,
        if (y2, z2) = (y3, z3) then (0 : ℝ) else
          (star (b y2) * b y3 * star (c z2) * c z3 *
            ∑ y1 ∈ Y, ∑ z1 ∈ Z,
              trilinearCorrelation X K y1 z1 y2 z2 *
                star (trilinearCorrelation X K y1 z1 y3 z3)).re := by
    exact herase.trans hoff.symm
  simp only [hT, hB, hdiagOff, hdiag, hoffErase] at h
  simpa only [mul_assoc] using h

end GoldbachCircleToolkit.TrilinearDispersion
