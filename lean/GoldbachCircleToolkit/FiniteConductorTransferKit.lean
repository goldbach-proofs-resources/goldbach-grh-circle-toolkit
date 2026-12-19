import Mathlib

/-!
# Finite weighted sums under induction of Dirichlet characters

An induced character agrees with its primitive character at units. The exact
correction to a finite weighted sum is supported on integers that cease to
be units at the larger modulus. The weights are arbitrary complex numbers.

Contributed by lmhy006 under Apache-2.0. This proof uses Mathlib's
Dirichlet character API and finite-sum inequalities.
-/

namespace GoldbachCircleToolkit.FiniteConductorTransfer

open Finset

/-- The integers of the support that are units at the conductor and nonunits at the level. -/
noncomputable def lostUnits {q : ℕ} (χ : DirichletCharacter ℂ q) (S : Finset ℕ) : Finset ℕ :=
  S.filter (fun n => ¬ n.Coprime q ∧ n.Coprime χ.conductor)

/-- A finite character sum with arbitrary complex weights. -/
noncomputable def weightedSum {q : ℕ} (χ : DirichletCharacter ℂ q) (S : Finset ℕ) (w : ℕ → ℂ) : ℂ :=
  ∑ n ∈ S, w n*χ (n:ZMod q)

/-- Exact signed correction when passing from a primitive character to its lift. -/
theorem weightedSum_sub_primitive {q : ℕ} (χ : DirichletCharacter ℂ q) (S : Finset ℕ) (w : ℕ → ℂ) :
    weightedSum χ S w-weightedSum χ.primitiveCharacter S w =
      -∑ n ∈ lostUnits χ S, w n*χ.primitiveCharacter (n:ZMod χ.conductor) := by
  classical
  unfold weightedSum lostUnits
  rw [← sum_sub_distrib,sum_filter,← sum_neg_distrib]
  apply sum_congr rfl
  intro n _
  by_cases hc : n.Coprime q
  · have he : χ.primitiveCharacter (n:ZMod χ.conductor)=χ (n:ZMod q) := by
      simpa only [Int.cast_natCast] using χ.primitiveCharacter_apply_of_isCoprime hc.isCoprime
    simp [he,hc]
  · have hz : χ (n:ZMod q)=0 := MulChar.map_nonunit _ (fun hu => hc ((ZMod.isUnit_iff_coprime ..).mp hu))
    by_cases hd : n.Coprime χ.conductor
    · simp [hc,hd,hz]
    · have hz' : χ.primitiveCharacter (n:ZMod χ.conductor)=0 :=
        MulChar.map_nonunit _ (fun hu => hd ((ZMod.isUnit_iff_coprime ..).mp hu))
      simp [hc,hd,hz,hz']

/-- Only the absolute weight of the lost units contributes to the error. -/
theorem norm_sub_primitive_le {q : ℕ} (χ : DirichletCharacter ℂ q) (S : Finset ℕ) (w : ℕ → ℂ) :
    ‖weightedSum χ S w-weightedSum χ.primitiveCharacter S w‖ ≤ ∑ n ∈ lostUnits χ S, ‖w n‖ := by
  rw [weightedSum_sub_primitive,norm_neg]
  refine (norm_sum_le ..).trans (sum_le_sum ?_)
  intro n _
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (χ.primitiveCharacter.norm_le_one _)

/-- A primitive comparison for two arbitrary weighted supports transfers to the
ambient character with one explicit loss for each support. -/
theorem norm_sub_le_primitive_and_losses {q : ℕ} (χ : DirichletCharacter ℂ q)
    (S T : Finset ℕ) (u v : ℕ → ℂ) :
    ‖weightedSum χ S u-weightedSum χ T v‖ ≤
      ‖weightedSum χ.primitiveCharacter S u-weightedSum χ.primitiveCharacter T v‖+
      (∑ n ∈ lostUnits χ S, ‖u n‖)+(∑ n ∈ lostUnits χ T, ‖v n‖) := by
  let a := weightedSum χ S u
  let b := weightedSum χ.primitiveCharacter S u
  let c := weightedSum χ.primitiveCharacter T v
  let d := weightedSum χ T v
  have hs : ‖a-b‖ ≤ ∑ n ∈ lostUnits χ S, ‖u n‖ := norm_sub_primitive_le χ S u
  have ht : ‖c-d‖ ≤ ∑ n ∈ lostUnits χ T, ‖v n‖ := by
    rw [norm_sub_rev]
    exact norm_sub_primitive_le χ T v
  change ‖a-d‖ ≤ ‖b-c‖+_+_
  calc
    _ = ‖((a-b)+(b-c))+(c-d)‖ := by rw [sub_add_sub_cancel,sub_add_sub_cancel]
    _ ≤ (‖a-b‖+‖b-c‖)+‖c-d‖ := (norm_add_le ..).trans (add_le_add (norm_add_le ..) le_rfl)
    _ ≤ _ := by linarith only [hs,ht]

end GoldbachCircleToolkit.FiniteConductorTransfer
