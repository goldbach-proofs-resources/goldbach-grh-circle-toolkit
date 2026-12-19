import GoldbachCircleToolkit.ReflectedCorrelationKitCore

/-!
# Worked examples for `GoldbachCircleToolkit.ReflectedCorrelationKitCore`

Concrete instantiations of the reflection symmetry, even/odd and modulo-six
decompositions, exact gcd-slice and Möbius expansions, and discrete Abel
summation with its explicit error bound.
-/

noncomputable section

open Finset
open GoldbachCircleToolkit.ReflectedCorrelation

namespace GoldbachCircleToolkitExamples.ReflectedCorrelationKitCoreDemo

/-- Reflection symmetry at `N = 10` for the sequences `k ↦ k` and `k ↦ k²`. -/
theorem demo_reflectedSum_comm :
    reflectedSum 10 (fun k => (k : ℝ)) (fun k => (k : ℝ) ^ 2) =
      reflectedSum 10 (fun k => (k : ℝ) ^ 2) (fun k => (k : ℝ)) :=
  reflectedSum_comm 10 _ _

/-- The even/odd splitting of the reflected sum at `N = 8`. -/
theorem demo_even_odd_split :
    reflectedSum 8 (fun k => (k : ℝ)) (fun k => (k : ℝ)) =
      (∑ k ∈ evenPart 8, (k : ℝ) * ((8 - k : ℕ) : ℝ)) +
        ∑ k ∈ oddPart 8, (k : ℝ) * ((8 - k : ℕ) : ℝ) :=
  reflectedSum_even_odd_split 8 _ _

/-- On the even part at `N = 8`, swapping the two factors is compatible with the
reflection `k ↦ 8 - k`. -/
theorem demo_evenPart_comm :
    (∑ k ∈ evenPart 8, (k : ℝ) * (((8 - k : ℕ) : ℝ) ^ 2)) =
      ∑ k ∈ evenPart 8, ((k : ℝ) ^ 2) * ((8 - k : ℕ) : ℝ) :=
  reflectedSum_evenPart_comm (N := 8) (by decide)
    (fun k => (k : ℝ)) (fun k => (k : ℝ) ^ 2)

/-- On the odd part at `N = 8`, swapping the two factors is compatible with the
reflection `k ↦ 8 - k`. -/
theorem demo_oddPart_comm :
    (∑ k ∈ oddPart 8, (k : ℝ) * (((8 - k : ℕ) : ℝ) ^ 2)) =
      ∑ k ∈ oddPart 8, ((k : ℝ) ^ 2) * ((8 - k : ℕ) : ℝ) :=
  reflectedSum_oddPart_comm (N := 8) (by decide)
    (fun k => (k : ℝ)) (fun k => (k : ℝ) ^ 2)

/-- Partition of the reflected sum at `N = 12` into the six residue classes
modulo six. -/
theorem demo_partition_mod_six :
    reflectedSum 12 (fun k => (k : ℝ)) (fun _ => 1) =
      ∑ r ∈ Finset.range 6,
        ∑ k ∈ residueClass 12 r, (k : ℝ) * 1 :=
  reflectedSum_partition_mod_six 12 _ _

/-- Reflection pairs the residue class `1` with the residue class `5` modulo six
at `N = 12`. -/
theorem demo_residueClass_reflect :
    (∑ k ∈ residueClass 12 1, (k : ℝ) * (((12 - k : ℕ) : ℝ) ^ 2)) =
      ∑ k ∈ residueClass 12 ((12 + 6 - 1) % 6),
        (((12 - k : ℕ) : ℝ) * ((k : ℝ) ^ 2)) :=
  reflectedSum_residueClass_reflect (N := 12) (r := 1) (by decide)
    (fun k => (k : ℝ)) (fun k => (k : ℝ) ^ 2)

/-- For `N = 12 ≡ 0` modulo six, the class-`1` block reflects to the class-`5`
block. -/
theorem demo_mod_six_pairing :
    (∑ k ∈ residueClass 12 1, (k : ℝ) * (((12 - k : ℕ) : ℝ) ^ 2)) =
      ∑ k ∈ residueClass 12 5, (((12 - k : ℕ) : ℝ) * ((k : ℝ) ^ 2)) :=
  reflectedSum_mod_six_pairing (N := 12) (by decide) (r := 1) (by decide)
    (fun k => (k : ℝ)) (fun k => (k : ℝ) ^ 2)

/-- The exact gcd-slice partition at `N = 12` for the sequences `k ↦ k`. -/
theorem demo_gcd_slice_identity :
    (∑ k ∈ (Finset.Ioo 0 12 : Finset ℕ), (k : ℝ) * ((12 - k : ℕ) : ℝ)) =
      ∑ d ∈ Nat.divisors 12, ∑ m ∈ coprimeIndex (12 / d),
        ((d * m : ℕ) : ℝ) * ((d * (12 / d - m) : ℕ) : ℝ) := by
  simpa using reflected_gcd_slice_identity (N := 12) (by decide)
    (fun k => (k : ℝ)) (fun k => (k : ℝ))

/-- The Möbius expansion of the coprime reflected sum at `N = 12` for `k ↦ k`. -/
theorem demo_coprime_mobius_expansion :
    (∑ k ∈ (Finset.Ioo 0 12 : Finset ℕ), (k : ℝ) * ((12 - k : ℕ) : ℝ)) =
      ∑ d ∈ Nat.divisors 12, ∑ m ∈ (Finset.Ioo 0 (12 / d) : Finset ℕ),
        (∑ r ∈ (Nat.divisors m).filter (fun r => r ∣ 12 / d),
            (ArithmeticFunction.moebius r : ℝ)) *
          (((d * m : ℕ) : ℝ) * ((d * (12 / d - m) : ℕ) : ℝ)) := by
  simpa using reflected_coprime_mobius_expansion (N := 12) (by decide)
    (fun k => (k : ℝ)) (fun k => (k : ℝ))

/-- A coprime instance of the Möbius indicator: `5` is coprime to `12`, and the
divisor sum is `1`. -/
theorem demo_coprime_indicator_five :
    (∑ r ∈ (Nat.divisors 5).filter (fun r => r ∣ 12),
        (ArithmeticFunction.moebius r : ℝ)) = 1 := by
  rw [← coprime_indicator_eq_sum_moebius 5 12 (by decide)]
  have h : Nat.Coprime 5 12 := by decide
  simp [h]

/-- A non-coprime instance of the Möbius indicator: `gcd(6, 12) = 6`, and the
divisor sum is `0`. -/
theorem demo_coprime_indicator_six :
    (∑ r ∈ (Nat.divisors 6).filter (fun r => r ∣ 12),
        (ArithmeticFunction.moebius r : ℝ)) = 0 := by
  rw [← coprime_indicator_eq_sum_moebius 6 12 (by decide)]
  have h : ¬ Nat.Coprime 6 12 := by decide
  simp [h]

/-- Discrete summation by parts with logarithmic weight at `M = 4` for the
sequence `a(k) = k`. -/
theorem demo_abel_unweight :
    (∑ k ∈ (Finset.Icc 1 4 : Finset ℕ), Real.log k * (k : ℝ)) =
      Real.log 4 * prefixSum (fun k => (k : ℝ)) 4 -
        ∑ k ∈ (Finset.Icc 1 3 : Finset ℕ), prefixSum (fun k => (k : ℝ)) k *
          (Real.log (k + 1) - Real.log k) := by
  simpa using abel_summation_reflected_unweight (M := 4) (by decide)
    (fun k => (k : ℝ))

/-- The explicit Abel error bound at `M = 4`, for the indicator sequence of `1`
whose prefix sums all equal one. -/
theorem demo_abel_bound :
    |(∑ k ∈ (Finset.Icc 1 4 : Finset ℕ), Real.log k * (if k = 1 then (1 : ℝ) else 0)) -
        Real.log 4 * prefixSum (fun k => if k = 1 then (1 : ℝ) else 0) 4| ≤
      (1 : ℝ) * Real.log 4 := by
  refine abel_summation_reflected_unweight_bound (M := 4) (by decide)
    (fun k => if k = 1 then (1 : ℝ) else 0) (B := 1) ?_
  intro t ht1 _ht4
  have hP : prefixSum (fun k => if k = 1 then (1 : ℝ) else 0) t = 1 := by
    unfold prefixSum
    rw [Finset.sum_eq_single 1]
    · simp
    · intro b _ hb1
      simp [hb1]
    · intro h1
      exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, ht1⟩) h1
  rw [hP]
  simp

#print axioms GoldbachCircleToolkit.ReflectedCorrelation.sum_reflect_comm
#print axioms GoldbachCircleToolkit.ReflectedCorrelation.reflectedSum_comm
#print axioms GoldbachCircleToolkit.ReflectedCorrelation.mem_evenPart
#print axioms GoldbachCircleToolkit.ReflectedCorrelation.mem_oddPart
#print axioms GoldbachCircleToolkit.ReflectedCorrelation.evenPart_reflect_mem
#print axioms GoldbachCircleToolkit.ReflectedCorrelation.oddPart_reflect_mem
#print axioms GoldbachCircleToolkit.ReflectedCorrelation.reflectedSum_even_odd_split
#print axioms GoldbachCircleToolkit.ReflectedCorrelation.reflectedSum_evenPart_comm
#print axioms GoldbachCircleToolkit.ReflectedCorrelation.reflectedSum_oddPart_comm
#print axioms GoldbachCircleToolkit.ReflectedCorrelation.mem_residueClass
#print axioms GoldbachCircleToolkit.ReflectedCorrelation.reflectedSum_partition_mod_six
#print axioms GoldbachCircleToolkit.ReflectedCorrelation.reflectedSum_partition_mod
#print axioms GoldbachCircleToolkit.ReflectedCorrelation.residueClass_reflect_mem
#print axioms GoldbachCircleToolkit.ReflectedCorrelation.reflectedSum_residueClass_reflect
#print axioms GoldbachCircleToolkit.ReflectedCorrelation.reflectedSum_mod_six_pairing
#print axioms GoldbachCircleToolkit.ReflectedCorrelation.coprimeIndex_sum_eq_gcdSlice
#print axioms GoldbachCircleToolkit.ReflectedCorrelation.reflected_gcd_slice_identity
#print axioms GoldbachCircleToolkit.ReflectedCorrelation.divisors_filter_dvd_eq_gcd
#print axioms GoldbachCircleToolkit.ReflectedCorrelation.sum_moebius_divisors_eq_ite
#print axioms GoldbachCircleToolkit.ReflectedCorrelation.coprime_indicator_eq_sum_moebius_int
#print axioms GoldbachCircleToolkit.ReflectedCorrelation.coprime_indicator_eq_sum_moebius
#print axioms GoldbachCircleToolkit.ReflectedCorrelation.reflectedSum_eq_coprime_indicator
#print axioms GoldbachCircleToolkit.ReflectedCorrelation.reflected_coprime_mobius_expansion
#print axioms GoldbachCircleToolkit.ReflectedCorrelation.abel_summation_aux
#print axioms GoldbachCircleToolkit.ReflectedCorrelation.abel_summation_reflected_unweight
#print axioms GoldbachCircleToolkit.ReflectedCorrelation.abel_summation_reflected_unweight_bound

end GoldbachCircleToolkitExamples.ReflectedCorrelationKitCoreDemo
