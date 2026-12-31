import GoldbachCircleToolkit.PrimeSupportDensityKit

/-! A divisor-counting application with a restricted set of primes. -/

namespace GoldbachCircleToolkit.PrimeSupportDensity

open Finset Real

/-- Count a subset of divisors of a given integer. The prime-count hypothesis
only concerns that integer's prime factors. The harmonic factor uses all its
positive divisors, independently of the chosen subset and cutoff. -/
theorem restrictedDivisorCountDemo {N X : ℕ} (hX : 1 < X) {A : ℝ} (ha : 0 ≤ A)
    (hp : ∀ (y : ℕ) (q : Finset ℕ), (∀ p ∈ q, p ∈ N.primeFactors ∧ p ≤ y) →
      (q.card : ℝ) * log y ^ 3 ≤ A * y)
    (s : Finset ℕ) (hs : ∀ n ∈ s, n ∈ N.divisors ∧ n ≤ X) :
    (s.card : ℝ) ≤
      (11 + 1248 * A * (∑ d ∈ N.divisors, 1 / (d : ℝ)) ^ 2) * X / log X ^ 3 := by
  have hl : 0 < log X := log_pos (by exact_mod_cast hX)
  have hsub : s.biUnion Nat.divisors ⊆ N.divisors := by
    intro d hd
    obtain ⟨n, hn, hdn⟩ := mem_biUnion.mp hd
    obtain ⟨hdv, hN⟩ := Nat.mem_divisors.mp (hs n hn).1
    exact Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hdn).trans hdv, hN⟩
  apply (le_div_iff₀ (by positivity : 0 < log X ^ 3)).mpr
  apply le_trans (card_mul_log_cube_le_of_prime_count (P := ↑N.primeFactors) ha hp hX.le s ?_)
  · gcongr
  · intro n hn
    obtain ⟨h, hle⟩ := hs n hn
    have hmem := Nat.mem_divisors.mp h
    exact ⟨Nat.pos_of_mem_divisors h, hle, fun _ hp => Nat.primeFactors_mono hmem.1 hmem.2 hp⟩

end GoldbachCircleToolkit.PrimeSupportDensity
