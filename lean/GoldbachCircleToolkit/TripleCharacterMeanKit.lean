/-
Copyright (c) 2026 AstrumNya. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

triple_mean_square bounds the centered multiplicative triple convolution over all unit translates.
Original contribution by AstrumNya.
-/
import Mathlib
import GoldbachCircleToolkit.FiberGaussCircleKit

open Finset

noncomputable section

namespace GoldbachCircleToolkit.TripleCharacterMeanKit

variable {q : ℕ} [NeZero q]

abbrev UnitsAt (q : ℕ) := (ZMod q)ˣ
abbrev CharactersAt (q : ℕ) := DirichletCharacter ℂ q

def coefficient (f : UnitsAt q → ℂ) (χ : CharactersAt q) : ℂ :=
  ∑ u : UnitsAt q, f u * χ ((u⁻¹ : UnitsAt q) : ZMod q)

def moment (a : UnitsAt q → ℂ) (χ : CharactersAt q) : ℂ :=
  ∑ u : UnitsAt q, a u * χ (u : ZMod q)

private theorem unit_orthogonality (u v : UnitsAt q) :
    (∑ χ : CharactersAt q, χ ((u⁻¹ : UnitsAt q) : ZMod q) * χ (v : ZMod q)) =
      if u = v then (q.totient : ℂ) else 0 := by
  simpa only [dirichletChar_star_eq_inv] using sum_dirichletChar_star_mul u v

private theorem inversion (f : UnitsAt q → ℂ) (u : UnitsAt q) :
    (∑ χ : CharactersAt q, coefficient f χ * χ (u : ZMod q)) =
      (q.totient : ℂ) * f u := by
  classical
  calc
    _ = ∑ v : UnitsAt q, f v *
        ∑ χ : CharactersAt q, χ ((v⁻¹ : UnitsAt q) : ZMod q) * χ (u : ZMod q) := by
      simp only [coefficient, Finset.sum_mul, mul_assoc, Finset.mul_sum]
      exact Finset.sum_comm
    _ = (q.totient : ℂ) * f u := by
      simp_rw [unit_orthogonality, mul_ite, mul_zero, Finset.sum_ite_eq', mem_univ, ite_true]
      exact mul_comm _ _

private theorem parseval (f : UnitsAt q → ℂ) :
    (∑ χ : CharactersAt q, ‖coefficient f χ‖ ^ 2) =
      (q.totient : ℝ) * ∑ u : UnitsAt q, ‖f u‖ ^ 2 := by
  simpa only [coefficient, dirichletChar_star_eq_inv, mul_comm (f _)] using
    dirichletChar_plancherel (univ : Finset (UnitsAt q)) f

/-- Separate three multiplicative inputs by character inversion. -/
theorem triple_projection (f a b c : UnitsAt q → ℂ) :
    (∑ χ : CharactersAt q, coefficient f χ * (moment a χ * (moment b χ * moment c χ))) =
      (q.totient : ℂ) * ∑ u : UnitsAt q, ∑ v : UnitsAt q, ∑ w : UnitsAt q,
        a u * b v * c w * f (u * v * w) := by
  calc
    _ = ∑ χ : CharactersAt q, ∑ w : UnitsAt q, ∑ v : UnitsAt q, ∑ u : UnitsAt q,
        a u * b v * c w * (coefficient f χ * χ ((u * v * w : UnitsAt q) : ZMod q)) := by
      simp only [moment, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro χ _
      apply Finset.sum_congr rfl
      intro w _
      apply Finset.sum_congr rfl
      intro v _
      apply Finset.sum_congr rfl
      intro u _
      simp only [Units.val_mul, map_mul]
      ring
    _ = ∑ χ : CharactersAt q, ∑ u : UnitsAt q, ∑ v : UnitsAt q, ∑ w : UnitsAt q,
        a u * b v * c w * (coefficient f χ * χ ((u * v * w : UnitsAt q) : ZMod q)) := by
      apply Finset.sum_congr rfl
      intro χ _
      let z (u v w : UnitsAt q) :=
        a u * b v * c w * (coefficient f χ * χ ((u * v * w : UnitsAt q) : ZMod q))
      change (∑ w, ∑ v, ∑ u, z u v w) = ∑ u, ∑ v, ∑ w, z u v w
      calc
        _ = ∑ v, ∑ w, ∑ u, z u v w := Finset.sum_comm
        _ = ∑ v, ∑ u, ∑ w, z u v w := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    _ = ∑ u : UnitsAt q, ∑ v : UnitsAt q, ∑ w : UnitsAt q,
        a u * b v * c w * (∑ χ : CharactersAt q, coefficient f χ *
          χ ((u * v * w : UnitsAt q) : ZMod q)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = _ := by
      simp only [inversion, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      apply Finset.sum_congr rfl
      intro w _
      ring

/-- Mean square for a bounded test function with a bounded nonprincipal multiplier. -/
theorem averaged_nonprincipal_bound (f : UnitsAt q → ℂ) (hf : ∀ u, ‖f u‖ ≤ 1)
    (M : CharactersAt q → ℂ) (E : ℝ) (hM : ∀ χ, χ ≠ 1 → ‖M χ‖ ≤ E) :
    (∑ u : UnitsAt q, ‖(∑ χ : CharactersAt q,
      (if χ = 1 then 0 else coefficient f χ * M χ) * χ (u : ZMod q)) / (q.totient : ℂ)‖ ^ 2) ≤
        (q.totient : ℝ) * E ^ 2 := by
  classical
  let G : CharactersAt q → ℂ := fun χ => if χ = 1 then 0 else coefficient f χ * M χ
  have ht : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hG : (∑ χ : CharactersAt q, ‖G χ‖ ^ 2) ≤
      E ^ 2 * ((q.totient : ℝ) * q.totient) := by
    calc
      _ ≤ ∑ χ : CharactersAt q, E ^ 2 * ‖coefficient f χ‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro χ _
        by_cases hχ : χ = 1
        · simp only [G, hχ, ite_true, norm_zero, zero_pow (by decide : 2 ≠ 0)]
          exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
        · simp only [G, hχ, ite_false, norm_mul, mul_pow]
          rw [mul_comm]
          gcongr
          exact hM χ hχ
      _ ≤ _ := by
        simp only [← Finset.mul_sum, parseval]
        gcongr
        calc
          (∑ u : UnitsAt q, ‖f u‖ ^ 2) ≤ ∑ _ : UnitsAt q, (1 : ℝ) := by
            exact Finset.sum_le_sum fun u _ => by nlinarith [norm_nonneg (f u), hf u]
          _ = q.totient := by simp [ZMod.card_units_eq_totient]
  change (∑ u : UnitsAt q, ‖(∑ χ : CharactersAt q, G χ * χ (u : ZMod q)) /
    (q.totient : ℂ)‖ ^ 2) ≤ _
  simp only [norm_div, Complex.norm_natCast, div_pow, ← Finset.sum_div]
  have hnorm (u : UnitsAt q) :
      ‖∑ χ : CharactersAt q, G χ * χ (u : ZMod q)‖ =
        ‖∑ χ : CharactersAt q, star (χ (u : ZMod q)) * star (G χ)‖ := by
    rw [← norm_star (∑ χ : CharactersAt q, G χ * χ (u : ZMod q))]
    simp only [star_sum, star_mul]
  have energy := dirichletChar_dual_plancherel (fun χ : CharactersAt q => star (G χ))
  simp only [norm_star] at energy
  simp_rw [hnorm]
  rw [energy]
  rw [div_le_iff₀ (pow_pos ht _)]
  calc
    _ ≤ (q.totient : ℝ) * (E ^ 2 * ((q.totient : ℝ) * q.totient)) := by gcongr
    _ = _ := by ring

private theorem coefficient_translate (f : UnitsAt q → ℂ) (a : UnitsAt q) (χ : CharactersAt q) :
    coefficient (fun u => f (a * u)) χ = χ (a : ZMod q) * coefficient f χ := by
  simp only [coefficient, Finset.mul_sum]
  refine Fintype.sum_bijective (fun u : UnitsAt q => a * u) (Group.mulLeft_bijective a) _ _ ?_
  intro u
  have hunit : a * (a * u)⁻¹ = u⁻¹ := by
    rw [mul_comm a u]
    simp [mul_inv_rev, ← mul_assoc]
  have hχ : χ (a : ZMod q) * χ (((a * u)⁻¹ : UnitsAt q) : ZMod q) =
      χ ((u⁻¹ : UnitsAt q) : ZMod q) := by
    rw [← map_mul, ← Units.val_mul, hunit]
  rw [← mul_left_comm (f (a * u)) (χ (a : ZMod q)), hχ]

def triplePhase (f a b c : UnitsAt q → ℂ) (r : UnitsAt q) : ℂ :=
  ∑ u : UnitsAt q, ∑ v : UnitsAt q, ∑ w : UnitsAt q,
    a u * b v * c w * f (r * (u * v * w))

/-- Sum of squared deviations from the principal term over all unit translates. -/
theorem triple_mean_square (f a b c : UnitsAt q → ℂ) (hf : ∀ u, ‖f u‖ ≤ 1)
    (A B C : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ χ, χ ≠ 1 → ‖moment a χ‖ ≤ A)
    (hb : ∀ χ, χ ≠ 1 → ‖moment b χ‖ ≤ B)
    (hc : ∀ χ, χ ≠ 1 → ‖moment c χ‖ ≤ C) :
    (∑ r : UnitsAt q, ‖triplePhase f a b c r -
      (coefficient f 1 * (moment a 1 * (moment b 1 * moment c 1))) / (q.totient : ℂ)‖ ^ 2) ≤
      (q.totient : ℝ) * (A * (B * C)) ^ 2 := by
  classical
  let M (χ : CharactersAt q) := moment a χ * (moment b χ * moment c χ)
  have hM (χ : CharactersAt q) (hχ : χ ≠ 1) : ‖M χ‖ ≤ A * (B * C) := by
    simp only [M, norm_mul]
    exact mul_le_mul (ha χ hχ)
      (mul_le_mul (hb χ hχ) (hc χ hχ) (norm_nonneg _) hB) (by positivity) hA
  have hφ : (q.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  have hpoint (r : UnitsAt q) :
      triplePhase f a b c r - coefficient f 1 * M 1 / (q.totient : ℂ) =
      (∑ χ : CharactersAt q, (if χ = 1 then 0 else coefficient f χ * M χ) *
        χ (r : ZMod q)) / (q.totient : ℂ) := by
    have hproj : triplePhase f a b c r =
        (∑ χ : CharactersAt q, coefficient f χ * M χ * χ (r : ZMod q)) / (q.totient : ℂ) := by
      apply (eq_div_iff hφ).2
      have h := triple_projection (fun u => f (r * u)) a b c
      rw [mul_comm (triplePhase f a b c r)]
      calc
        _ = ∑ χ : CharactersAt q, (χ (r : ZMod q) * coefficient f χ) * M χ := by
          simpa only [triplePhase, coefficient_translate, M] using h.symm
        _ = _ := by
          apply Finset.sum_congr rfl
          intro χ _
          ring
    rw [hproj, ← sub_div]
    congr 1
    let g (χ : CharactersAt q) := coefficient f χ * M χ * χ (r : ZMod q)
    have hs : (∑ χ ∈ (univ : Finset (CharactersAt q)).erase 1, g χ) + g 1 =
        ∑ χ : CharactersAt q, g χ := Finset.sum_erase_add _ _ (mem_univ 1)
    change (∑ χ : CharactersAt q, g χ) - coefficient f 1 * M 1 = _
    rw [← hs]
    have hone : g 1 = coefficient f 1 * M 1 := by
      simp only [g, MulChar.one_apply r.isUnit, mul_one]
    rw [hone, add_sub_cancel_right]
    have he : (univ : Finset (CharactersAt q)).erase 1 =
        (univ : Finset (CharactersAt q)).filter (fun χ => χ ≠ 1) := by
      ext χ
      simp
    rw [he, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro χ _
    by_cases hχ : χ = 1 <;> simp only [hχ, ne_eq, not_true_eq_false, not_false_eq_true,
      ite_true, ite_false, zero_mul, g]
  change (∑ r : UnitsAt q, ‖triplePhase f a b c r -
    coefficient f 1 * M 1 / (q.totient : ℂ)‖ ^ 2) ≤ _
  simp_rw [hpoint]
  exact averaged_nonprincipal_bound f hf M _ hM

end GoldbachCircleToolkit.TripleCharacterMeanKit
