/-
Copyright (c) 2026 Li Gonglin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Li Gonglin
-/
import Mathlib

/-!
# Pairing a natural-valued sum along an involution

For a weight invariant under an involution, double the contribution at the
lower-ranked endpoint and omit the higher-ranked endpoint. Equal ranks retain
the original contribution at both endpoints; fixed points contribute once.
The rank need not be injective.

`sum_pairedTerm` proves that this transformation preserves the sum. The proof
cancels a factor of two in `ℕ`, so callers can apply any subsequent reduction,
including reduction modulo an even number, without dividing in that quotient.

`sum_group_pairedTerm` specializes the construction to `a ↦ a⁻¹ * c` in a finite
commutative group, for a symmetric binary weight such as `f a * f b`.
-/

namespace GoldbachCircleToolkit.InvolutionPairing

open Finset

variable {α : Type*}

/-- Double the lower-ranked endpoint, omit the higher-ranked endpoint, and
retain the original weight on rank ties. -/
def pairedTerm (τ : α → α) (rank : α → ℕ) (f : α → ℕ) (a : α) : ℕ :=
  if rank a < rank (τ a) then 2 * f a
  else if rank (τ a) < rank a then 0
  else f a

/-- The two transformed endpoint weights add to twice the original weight. -/
theorem pairedTerm_add_partner (τ : α → α) (hτ : Function.Involutive τ)
    (rank : α → ℕ) (f : α → ℕ) (hf : ∀ a, f (τ a) = f a) (a : α) :
    pairedTerm τ rank f a + pairedTerm τ rank f (τ a) = 2 * f a := by
  dsimp only [pairedTerm]
  rw [hτ, hf]
  by_cases hlt : rank a < rank (τ a)
  · have hnot : ¬rank (τ a) < rank a := by omega
    simp only [hlt, hnot, ite_true, ite_false, Nat.add_zero]
  · by_cases hgt : rank (τ a) < rank a
    · simp only [hlt, hgt, ite_true, ite_false, Nat.zero_add]
    · simp only [hlt, hgt, ite_false]
      omega

/-- Pairing preserves the full sum, with no injectivity assumption on `rank`. -/
theorem sum_pairedTerm [Fintype α] (τ : α → α) (hτ : Function.Involutive τ)
    (rank : α → ℕ) (f : α → ℕ) (hf : ∀ a, f (τ a) = f a) :
    (∑ a : α, pairedTerm τ rank f a) = ∑ a : α, f a := by
  have hperm : (∑ a : α, pairedTerm τ rank f (τ a)) =
      ∑ a : α, pairedTerm τ rank f a :=
    hτ.bijective.sum_comp (pairedTerm τ rank f)
  have htotal : (∑ a : α, pairedTerm τ rank f a) +
      (∑ a : α, pairedTerm τ rank f (τ a)) = 2 * (∑ a : α, f a) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => pairedTerm_add_partner τ hτ rank f hf a
  rw [hperm] at htotal
  omega

/-- Pair a symmetric group-convolution summand using `a ↦ a⁻¹ * c`. -/
theorem sum_group_pairedTerm {G : Type*} [CommGroup G] [Fintype G]
    (rank : G → ℕ) (weight : G → G → ℕ)
    (hsymm : ∀ a b, weight a b = weight b a) (c : G) :
    (∑ a : G, pairedTerm (fun b => b⁻¹ * c) rank
      (fun b => weight b (b⁻¹ * c)) a) = ∑ a : G, weight a (a⁻¹ * c) := by
  have hinvol : Function.Involutive (fun a : G => a⁻¹ * c) := by
    intro a
    simp [mul_comm]
  apply sum_pairedTerm _ hinvol
  intro a
  have hback : (a⁻¹ * c)⁻¹ * c = a := hinvol a
  rw [hback]
  exact hsymm _ _

end GoldbachCircleToolkit.InvolutionPairing
