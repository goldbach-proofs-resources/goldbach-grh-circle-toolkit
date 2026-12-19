/-
Copyright (c) 2026 21dora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Worked drop-in example for `GoldbachCircleToolkit.JacobsonSurjLiftKit`.

In the `B = A` case the kernel of `algebraMap A A` is `⊥`, which always lies in the
Jacobson radical of `A`. The lifting theorem then says that every `A`-linear surjection
`(Fin r → A) → A ⊗ₜ[A] M`, with `M` a finitely generated `A`-module, comes from a
surjection `(Fin r → A) → M`.
-/
import GoldbachCircleToolkit.JacobsonSurjLiftKit

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit.JacobsonSurjLift

theorem jacobsonSurjLiftDemo {A : Type} [CommRing A] {M : Type}
    [AddCommGroup M] [Module A M] [Module.Finite A M]
    (r : ℕ) (uB : (Fin r → A) →ₗ[A] TensorProduct A A M)
    (huB : Function.Surjective uB) :
    ∃ u : (Fin r → A) →ₗ[A] M, Function.Surjective u := by
  have hsurj : Function.Surjective (algebraMap A A) := fun x => ⟨x, rfl⟩
  have hJ : RingHom.ker (algebraMap A A) ≤ Ideal.jacobson (⊥ : Ideal A) := by
    intro x hx
    have hx0 : x = 0 := by simpa using (RingHom.mem_ker.mp hx)
    rw [hx0]
    exact Submodule.zero_mem _
  obtain ⟨u, hu, _⟩ := exists_surjective_lift (A := A) (B := A)
    (hsurj := hsurj) (hJ := hJ) (M := M) r uB huB
  exact ⟨u, hu⟩

end GoldbachCircleToolkitExamples
