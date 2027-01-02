import GoldbachCircleToolkit.PolynomialEnergyKit

/-!
# Units and ramification in the Eisenstein integers

This file uses the toolkit's sixth-root convention for the coordinate basis.
-/

namespace GoldbachCircleToolkit.EisensteinUnitsKit

open EisensteinInt Finset

/-- The six possible coordinate pairs of a unit in the Eisenstein integers. -/
def unitGroupFinset : Finset EisensteinInt :=
  {⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩, ⟨-1, 1⟩, ⟨0, -1⟩, ⟨1, -1⟩}

/-- The finite set of elements of norm one is exactly the six explicit units. -/
theorem normSet_one_eq_unitGroupFinset : normSet 1 = unitGroupFinset := by
  ext z
  rw [mem_normSet (by decide)]
  constructor
  · intro hN
    have hZ : z.re ^ 2 + z.re * z.im + z.im ^ 2 = 1 := by
      have h := normN_cast z
      rw [hN] at h
      exact h.symm
    have him : -1 ≤ z.im ∧ z.im ≤ 1 := by
      have : (2 * z.re + z.im) ^ 2 + 3 * z.im ^ 2 = 4 := by linarith
      constructor <;> nlinarith [sq_nonneg (2 * z.re + z.im)]
    have hre : -1 ≤ z.re ∧ z.re ≤ 1 := by
      have : (2 * z.im + z.re) ^ 2 + 3 * z.re ^ 2 = 4 := by linarith
      constructor <;> nlinarith [sq_nonneg (2 * z.im + z.re)]
    simp only [unitGroupFinset, mem_insert, mem_singleton]
    rcases z with ⟨a, b⟩
    dsimp only at hZ him hre
    have hb : b = -1 ∨ b = 0 ∨ b = 1 := by omega
    have ha : a = -1 ∨ a = 0 ∨ a = 1 := by omega
    rcases hb with rfl | rfl | rfl <;> rcases ha with rfl | rfl | rfl <;> simp_all
  · simp only [unitGroupFinset, mem_insert, mem_singleton]
    rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> decide

/-- Explicit unit membership in the fixed coordinate basis. -/
theorem mem_unitGroupFinset_iff (z : EisensteinInt) : z ∈ unitGroupFinset ↔ IsUnit z := by
  rw [← normSet_one_eq_unitGroupFinset, isUnit_iff_normN_eq_one, mem_normSet (by decide)]

/-- The norm-one fiber has cardinality six. -/
theorem normSet_one_card_eq_six : (normSet 1).card = 6 := by
  rw [normSet_one_eq_unitGroupFinset]
  decide

/-- An Eisenstein integer with prime natural norm is prime. -/
theorem prime_of_normN_prime {z : EisensteinInt} {p : ℕ} (hp : Nat.Prime p)
    (hz : z.normN = p) : Prime z := by
  apply UniqueFactorizationMonoid.irreducible_iff_prime.mp
  rw [irreducible_iff]
  refine ⟨fun hu => ?_, fun a b hab => ?_⟩
  · rw [isUnit_iff_normN_eq_one, hz] at hu
    exact hp.ne_one hu
  · have hmul : a.normN * b.normN = p := by
      rw [← normN_mul, ← hab, hz]
    rcases (Nat.dvd_prime hp).mp ⟨b.normN, hmul.symm⟩ with ha1 | hap
    · exact Or.inl ((isUnit_iff_normN_eq_one a).mpr ha1)
    · rw [hap] at hmul
      exact Or.inr ((isUnit_iff_normN_eq_one b).mpr
        (Nat.eq_of_mul_eq_mul_left hp.pos (hmul.trans (mul_one p).symm)))

/-- The prime of norm three, whose square equals three times a unit. -/
theorem prime_three_ramifies :
    Prime (⟨1, 1⟩ : EisensteinInt) ∧
      ∃ u : EisensteinInt, IsUnit u ∧ (⟨1, 1⟩ : EisensteinInt) ^ 2 = 3 * u := by
  refine ⟨prime_of_normN_prime (by decide : Nat.Prime 3) (by decide),
    ⟨⟨0, 1⟩, (mem_unitGroupFinset_iff _).mp (by decide), ?_⟩⟩
  decide

end GoldbachCircleToolkit.EisensteinUnitsKit
