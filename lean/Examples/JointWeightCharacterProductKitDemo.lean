import GoldbachCircleToolkit.JointWeightCharacterProductKit

/-! Joint selectors, character-dependent amplitudes, and the cost of a fixed character. -/
open Finset
open scoped Classical
namespace GoldbachCircleToolkit.JointWeightCharacterProductDemo
open JointWeightCharacterProduct

/-- A selector that really couples the two coordinates. -/
noncomputable def diagonalWeight (u x : ℤ) : ℂ := if u = x then 1 else 0

theorem diagonalWeight_not_separated :
    ¬∃ f g : ℤ → ℂ, ∀ u ∈ ({1,2} : Finset ℤ), ∀ x ∈ ({1,2} : Finset ℤ),
      diagonalWeight u x = f x*g u := by
  rintro ⟨f,g,h⟩
  have h11 : f 1*g 1 = 1 := by simpa [diagonalWeight] using (h 1 (by simp) 1 (by simp)).symm
  have h12 : f 2*g 1 = 0 := by simpa [diagonalWeight] using (h 1 (by simp) 2 (by simp)).symm
  have h21 : f 1*g 2 = 0 := by simpa [diagonalWeight] using (h 2 (by simp) 1 (by simp)).symm
  have h22 : f 2*g 2 = 1 := by simpa [diagonalWeight] using (h 2 (by simp) 2 (by simp)).symm
  have hc : (f 1*g 1)*(f 2*g 2) = (f 2*g 1)*(f 1*g 2) := by ring
  rw [h11,h12,h21,h22] at hc
  norm_num at hc

example (q : ℕ) (χ : DirichletCharacter ℂ q) :
    ‖jointSum q χ {1,2} {1,2} diagonalWeight‖^2 ≤
      (((({1,2} : Finset ℤ) ×ˢ {1,2}).image (fun p => p.1*p.2)).card : ℝ)*
        fiberEnergy (({1,2} : Finset ℤ) ×ˢ {1,2}) (fun p => p.1*p.2)
          (fun p => diagonalWeight p.1 p.2) :=
  joint_pointwise_le q χ {1,2} {1,2} diagonalWeight

example (q : ℕ) (C : Finset (DirichletCharacter ℂ q)) (X U : Finset ℤ)
    (W : DirichletCharacter ℂ q → ℤ → ℤ → ℂ)
    (P : DirichletCharacter ℂ q → ℤ → ℤ → Prop)
    (ρ : DirichletCharacter ℂ q → ℝ) (hρ : ∀ χ ∈ C, 0 ≤ ρ χ) :
    (∑ χ ∈ C, ρ χ*‖jointSum q χ X U (fun u x => if P χ u x then W χ u x else 0)‖^2) ≤
      (((U ×ˢ X).image (fun p => p.1*p.2)).card : ℝ)*
        ∑ χ ∈ C, ρ χ*fiberEnergy (U ×ˢ X) (fun p => p.1*p.2)
          (fun p => if P χ p.1 p.2 then W χ p.1 p.2 else 0) := by
  simpa only [jointSum,Int.cast_mul] using
    coupled_character_family_le q C (U ×ˢ X) (fun p => p.1*p.2)
      (fun χ p => if P χ p.1 p.2 then W χ p.1 p.2 else 0) ρ hρ

example (q : ℕ) (C : Finset (DirichletCharacter ℂ q)) (X U : Finset ℤ)
    (W : DirichletCharacter ℂ q → ℤ → ℤ → ℂ)
    (P : DirichletCharacter ℂ q → ℤ → ℤ → Prop)
    (ρ : DirichletCharacter ℂ q → ℝ) (hρ : ∀ χ ∈ C, 0 ≤ ρ χ) :
    let S := fun χ => (U ×ˢ X).filter (fun p => P χ p.1 p.2)
    (∑ χ ∈ C, ρ χ*‖∑ p ∈ S χ, W χ p.1 p.2*χ ((p.1*p.2 : ℤ) : ZMod q)‖^2) ≤
      ∑ χ ∈ C, ρ χ*(((S χ).image (fun p => p.1*p.2)).card : ℝ)*
        fiberEnergy (S χ) (fun p => p.1*p.2) (fun p => W χ p.1 p.2) :=
  coupled_character_domains_le q C
    (fun χ => (U ×ˢ X).filter (fun p => P χ p.1 p.2))
    (fun _χ p => p.1*p.2) (fun χ p => W χ p.1 p.2) ρ hρ

/-- Even a principal character on two distinct products defeats a cost-free pointwise bound. -/
theorem fixed_character_exceeds_exact_energy :
    fiberEnergy ({1,2} : Finset ℤ) id (fun _ => (1 : ℂ)) <
      ‖∑ n ∈ ({1,2} : Finset ℤ), (1 : ℂ)*(1 : DirichletCharacter ℂ 3) (n : ZMod 3)‖^2 := by
  have h2 : IsUnit (2 : ZMod 3) := isUnit_iff_ne_zero.mpr (by decide)
  norm_num [fiberEnergy,Finset.sum_pair,Finset.filter_insert,Finset.filter_singleton,
    MulChar.one_apply h2]

end GoldbachCircleToolkit.JointWeightCharacterProductDemo
