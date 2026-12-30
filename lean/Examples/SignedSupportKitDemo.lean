import GoldbachCircleToolkit.SignedSupportKit

/-!
# Two forced equal supports on seven positive odd integers

Every five of these integers have distinct subset sums.
For any such five, each omitted number has a signed expansion on them,
but both expansions must use all five entries.
-/

namespace GoldbachCircleToolkit.Examples

open Finset SignedSupportKit

/-- An explicit failure of injective support assignment for every choice of five points. -/
theorem signedSupportKitDemo :
    let A : Finset ℤ := {7, 11, 29, 35, 43, 45, 55}
    ∀ T ∈ A.powersetCard 5, AddDissociated (T : Set ℤ) ∧
      (A \ T).card = 2 ∧
      (∀ x ∈ A \ T, ∀ U ⊆ T, Supports x U ↔ U = T) ∧
      ∀ f : ℤ → Finset ℤ, (∀ x ∈ A \ T, f x ⊆ T ∧ Supports x (f x)) →
        ¬Set.InjOn f (↑(A \ T) : Set ℤ) := by
  intro A
  have hsize : A.card = 7 := by subst A; decide +kernel
  have h₅ : ∀ V ∈ A.powersetCard 5,
      (V.powerset.image fun P => P.sum id).card = 32 := by
    subst A
    decide +kernel
  have h₆ : ∀ V ∈ A.powersetCard 6,
      (V.powerset.image fun P => P.sum id).card < 64 := by
    subst A
    decide +kernel
  have h₀ : ∀ V ∈ A.powersetCard 5, AddDissociated (V : Set ℤ) := by
    intro V hv
    rw [dissociated_iff_count, (mem_powersetCard.mp hv).2]
    exact h₅ V hv
  have h₁ : ∀ V ∈ A.powersetCard (5+1), ¬AddDissociated (V : Set ℤ) := by
    intro V hv
    rw [dissociated_iff_count, (mem_powersetCard.mp hv).2]
    exact (h₆ V hv).ne
  intro T ht
  obtain ⟨hs, hc⟩ := mem_powersetCard.mp ht
  refine ⟨h₀ T ht, ?_, fun _ hx => forced h₀ h₁ ht hx, no_injection h₀ h₁ (by omega) ht⟩
  rw [card_sdiff_of_subset hs, hc, hsize]

end GoldbachCircleToolkit.Examples
