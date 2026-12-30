/- Worked example for NilpotenceBoundKit by ZanyDReam with OpenAI Codex. Apache-2.0. -/
import GoldbachCircleToolkit.NilpotenceBoundKit

/-! Applications to coupled power relations and to specializations over the integers. -/

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit.NilpotenceBound
open scoped TensorProduct

/-- Arbitrary coefficients are allowed in the coupled recurrence. -/
theorem vanishingOfPowerRecurrenceDemo {A ι : Type*} [CommRing A] [Fintype ι]
    (x : ι → A) (hx : ∀ i, IsNilpotent (x i)) (c : ι → ι → A) (n : ℕ)
    (h : ∀ i, x i ^ n = ∑ j, c i j * x j ^ (n + 1)) :
    ∀ i, x i ^ n = 0 := by
  have hj (i : ι) : x i ∈ Ring.jacobson A := by
    rw [← Ideal.jacobson_bot]
    obtain ⟨d, hd⟩ := hx i
    exact Ideal.radical_le_jacobson ⟨d, Ideal.mem_bot.mpr hd⟩
  apply pow_eq_zero_of_stable hj
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩
  change x i ^ n ∈ powerIdeal x (n + 1)
  rw [h]
  exact sum_mem fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)

/-- For an algebra presented over the integers, a single exponent works
in every characteristic that passes the fiber-dimension test. -/
theorem uniformOverIntegersDemo {A ι : Type} [CommRing A] [Finite ι] (x : ι → A)
    (hx : Algebra.adjoin ℤ (Set.range x) = ⊤) :
    ∃ N : ℕ, ∀ (k : Type) [Field k],
      (∃ d, Module.finrank k (k ⊗[ℤ] (A ⧸ powerIdeal x d)) < d) →
      ∀ (B : Type) [CommRing B] [Algebra k B] (f : A →+* B),
        (∀ i, IsNilpotent (f (x i))) → ∀ i, f (x i) ^ N = 0 := by
  obtain ⟨N, hN⟩ := exists_uniform_exponent ℤ x hx
  refine ⟨N, ?_⟩
  intro k _ hd B _ _ f hf
  apply hN k hd B f.toIntAlgHom
  intro i
  obtain ⟨d, h⟩ := hf i
  rw [← Ideal.jacobson_bot]
  exact Ideal.radical_le_jacobson ⟨d, Ideal.mem_bot.mpr h⟩

end GoldbachCircleToolkitExamples
