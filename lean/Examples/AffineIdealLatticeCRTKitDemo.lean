/-
Copyright (c) 2026 dhw1225. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GoldbachCircleToolkit.AffineIdealLatticeCRTKit

/-!
# Worked examples for `AffineIdealLatticeCRTKit`

End-to-end demonstrations of exact period-cube averaging (`ideal_crt_cube_sum`) and
box averaging (`ideal_crt_basis_box_avg`) in an arbitrary commutative ring `R` with
coprime ideals `𝔐, 𝔟 : Ideal R` and arbitrary finite-rank `ℤ`-basis `e : Module.Basis ι ℤ 𝔐`.
-/

namespace GoldbachCircleToolkitExamples

open Finset Module
open scoped Classical BigOperators
open GoldbachCircleToolkit.AffineIdealLatticeCRT

/-- For any coprime ideals `𝔐, 𝔟` in a commutative ring `R` with `m • R ⊆ 𝔟` and any
    rank-`d` `ℤ`-basis `e : Basis (Fin d) ℤ 𝔐`, the induced homomorphism `(Fin d → ZMod m) →+ R ⧸ 𝔟`
    is surjective and averages identically on every `m^d` period cube. -/
theorem affineIdealLatticeCRTCubeDemo {R : Type*} [CommRing R] {d : ℕ}
    {𝔐 𝔟 : Ideal R} [Fintype (R ⧸ 𝔟)] {m : ℕ} (hm : 0 < m)
    (hcop : IsCoprime 𝔐 𝔟) (hm𝔟 : ∀ x : R, (m : R) * x ∈ 𝔟)
    (e : Basis (Fin d) ℤ 𝔐) (x : R) (l : Fin d → ℤ) (Φ : (R ⧸ 𝔟) → ℂ) :
    Function.Surjective (crtHom hm hm𝔟 e) ∧
    ((Fintype.card (R ⧸ 𝔟) : ℂ) *
      ∑ c ∈ boxPi l (fun _ => m), Φ (Ideal.Quotient.mk 𝔟 (x + ∑ i : Fin d, c i • (e i : R)))) =
    ((m ^ d : ℕ) : ℂ) * ∑ r : R ⧸ 𝔟, Φ r := by
  refine ⟨crtHom_surjective hm hcop hm𝔟 e, ?_⟩
  simpa only [Fintype.card_fin] using ideal_crt_cube_sum hm hcop hm𝔟 e x l Φ

/-- Averaging a 1-bounded function `Φ : (R ⧸ 𝔟) → ℂ` over a `d`-dimensional side-`L` box
    in `𝔐`-basis coordinates deviates from `𝔼_{R ⧸ 𝔟} Φ` by at most `2 * d * m / L`. -/
theorem affineIdealLatticeCRTBoxDemo {R : Type*} [CommRing R] {d L m : ℕ}
    (hm : 0 < m) (hL : 0 < L) {𝔐 𝔟 : Ideal R} [Fintype (R ⧸ 𝔟)] [Nonempty (R ⧸ 𝔟)]
    (hcop : IsCoprime 𝔐 𝔟) (hm𝔟 : ∀ x : R, (m : R) * x ∈ 𝔟)
    (e : Basis (Fin d) ℤ 𝔐) (x : R) (l : Fin d → ℤ) (Φ : (R ⧸ 𝔟) → ℂ)
    (hΦ : ∀ r, ‖Φ r‖ ≤ 1) :
    ‖(∑ c ∈ boxPi l (fun _ => L), Φ (Ideal.Quotient.mk 𝔟 (x + ∑ i : Fin d, c i • (e i : R)))) /
        ((boxPi l (fun _ => L)).card : ℂ) -
      (∑ r : R ⧸ 𝔟, Φ r) / (Fintype.card (R ⧸ 𝔟) : ℂ)‖ ≤
      2 * ((d : ℝ) * ((m : ℝ) / (L : ℝ))) := by
  have h := ideal_crt_basis_box_avg hm hcop hm𝔟 e x l (fun _ => L) (fun _ => hL) Φ
    zero_le_one hΦ
  simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] using h

end GoldbachCircleToolkitExamples
