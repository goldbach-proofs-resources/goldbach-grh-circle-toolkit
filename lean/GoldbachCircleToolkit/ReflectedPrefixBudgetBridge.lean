import Mathlib

/-!
# Reflected prefix budget bridge, and an exclusion measured against the singular series

A general tool for reflected prime samples.

Let `P` be the primes below `N` and let the sample be the reflected complement `N - p`,
read through an arithmetic function such as the Mobius function.  If every residue-class
prefix of the sample is controlled by half of a budget, then every window of the sample
is controlled by the budget itself, because a window is the difference of two prefixes.

The budget is a parameter, so the same lemma serves any scale: the prime count over a
logarithmic denominator, or the prime-layer mass scale `sigma(N) N / log^2 N` used when a
statement is measured against the number of prime representations of `N`.  Nothing here
is specific to one conjecture.

The second half of this file states the singular series and the mass scale, and derives
the corresponding corollary of the bridge lemma.  It is included because a statement that
measures the blue sum against a prime count over a logarithmic denominator has content
that depends on the arithmetic of the even integer carrying the miss: the degraded
prime layer at a genuine miss carries the mass of the prime representations of that
integer, and the singular series controls it.  Measuring against the mass scale instead
removes that dependence.
-/

namespace GoldbachCircleToolkit.ReflectedPrefixBudgetBridge

open Finset Filter ArithmeticFunction

/-- The singular series of an integer, in the form the route's own statements use:
`2 C_2` times the product of `(p-1)/(p-2)` over the odd prime divisors of `N`. -/
noncomputable def singularSeries (N : ℕ) : ℝ :=
  (2 : ℝ) *
    (∏' p : ℕ, if p.Prime ∧ 2 < p then (1 : ℝ) - 1 / ((p : ℝ) - 1) ^ 2 else 1) *
    (∏ p ∈ ((Finset.Icc 3 N).filter (fun p : ℕ => p.Prime ∧ p ∣ N)),
      ((p : ℝ) - 1) / ((p : ℝ) - 2))

/-- The budget measured against the prime-layer mass scale.  The number of prime
representations of `N` has size `sigma(N) N / log^2 N`, and the model of a genuine miss
turns the prime-complement layer of the reflected sample into composite complements, so
that layer carries exactly that mass. -/
noncomputable def massBudget (c : ℝ) (N : ℕ) : ℝ :=
  c * singularSeries N * (N : ℝ) / Real.log (N : ℝ) ^ 2

/-- The pass condition of the route, unchanged except for the budget: the sample is the
same interval window, the same modulus, the same residue class, the same square layer and
the same damping, and only the value of `E` differs. -/
def passMass (X : ℕ) (w : ℕ → ℝ) (mu : Bool) (E : ℝ) : Prop :=
  ∀ l u : ℕ, l ≤ u → u ≤ X → ∀ q d : ℕ, 0 < q → 0 < d →
    (q : ℝ) ≤ Real.log ((X : ℝ) + 2) → (d : ℝ) ≤ Real.log ((X : ℝ) + 2) →
    ∀ r : ℕ, r < q → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      let value := fun n : ℕ => X - n
      let S := (Finset.Ioc l u).filter
        (fun n => n.Prime ∧ n < X ∧ n % q = r ∧ d^2 ∣ value n)
      |∑ n ∈ S, w n * (let m := value n / d^2
        if mu then (ArithmeticFunction.moebius m : ℝ) * t ^ ArithmeticFunction.cardFactors m
        else (-t) ^ ArithmeticFunction.cardFactors m)| ≤ E

/-- The exclusion measured against the mass scale: a genuine miss must break the blue
test when the test is calibrated to the prime-layer mass of the same even integer. -/
def massExclusion (c : ℝ) : Prop :=
  ∀ N : ℕ, 4 ≤ N → Even N →
    (∀ p : ℕ, p < N → p.Prime → ¬(N-p).Prime) →
    ¬ (∀ b : Bool, passMass N (fun _ => 1) b (massBudget c N))

/-- The Mobius channel of the blue test never leaves the budget.  A reflected-prefix
bound that controls every residue-class prefix by half the budget also controls every
window, because a window is the difference of two prefixes.  So a violation of Red 2 can
only come from the Liouville channel. -/
theorem mu_channel_inside_budget_general
    (bud : ℕ → ℝ)
    (hBpos : ∀ N : ℕ, 0 ≤ bud N)
    (hpref : ∀ N : ℕ, 4 ≤ N → Even N →
      ∀ y q r : ℕ, y ≤ N → 0 < q → (q : ℝ) ≤ Real.log ((N : ℝ)+2) → r < q →
        |∑ p ∈ (Finset.range N).filter Nat.Prime |>.filter
              (fun p => p ≤ y ∧ Nat.mod p q = r), (ArithmeticFunction.moebius (N - p) : ℝ)|
          ≤ bud N / 2) :
∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
          ∀ (l u q r : ℕ), l ≤ u → u ≤ N → 0 < q → (q : ℝ) ≤ Real.log ((N : ℝ) + 2) → r < q →
            |∑ p ∈ ((Finset.range N).filter Nat.Prime).filter
                  (fun p => l ≤ p ∧ p ≤ u ∧ Nat.mod p q = r),
                (ArithmeticFunction.moebius (N - p) : ℝ)| ≤ bud N) := by
  refine ⟨4, by norm_num, ?_⟩
  intro N hN heN l u q r hl hu hq hlog hr
  set P : Finset ℕ := (Finset.range N).filter Nat.Prime
  set A : Finset ℕ := P.filter (fun p => p ≤ u ∧ Nat.mod p q = r)
  set B : Finset ℕ := P.filter (fun p => p < l ∧ Nat.mod p q = r)
  set W : Finset ℕ := P.filter (fun p => l ≤ p ∧ p ≤ u ∧ Nat.mod p q = r)
  have hAu : |∑ p ∈ A, (ArithmeticFunction.moebius (N - p) : ℝ)| ≤
      bud N / 2 := by
    have h := hpref N hN heN u q r (by omega) hq hlog hr
    simpa [A, P] using h
  have hBs : |∑ p ∈ B, (ArithmeticFunction.moebius (N - p) : ℝ)| ≤
      bud N / 2 := by
    by_cases hl0 : l = 0
    · have hB0 : B = ∅ := by
        ext p
        simp [B, hl0]
      rw [hB0]
      simp only [Finset.sum_empty, abs_zero]
      exact div_nonneg (hBpos N) (by norm_num)
    · have hbeq : B = P.filter (fun p => p ≤ l - 1 ∧ Nat.mod p q = r) := by
        ext p
        constructor
        · intro hp
          have hpB := Finset.mem_filter.mp hp
          have hpP : p ∈ P := hpB.1
          have hrest : p < l ∧ Nat.mod p q = r := hpB.2
          exact Finset.mem_filter.mpr ⟨hpP, (show p ≤ l - 1 by omega), hrest.2⟩
        · intro hp
          have hpF := Finset.mem_filter.mp hp
          have hpP : p ∈ P := hpF.1
          have hrest : p ≤ l - 1 ∧ Nat.mod p q = r := hpF.2
          exact Finset.mem_filter.mpr ⟨hpP, (show p < l by omega), hrest.2⟩
      have h := hpref N hN heN (l - 1) q r (by omega) hq hlog hr
      rw [← hbeq] at h
      simpa [P] using h
  have hsplit : (∑ p ∈ W, (ArithmeticFunction.moebius (N - p) : ℝ)) =
      (∑ p ∈ A, (ArithmeticFunction.moebius (N - p) : ℝ)) -
        (∑ p ∈ B, (ArithmeticFunction.moebius (N - p) : ℝ)) := by
    have hAB : A.filter (fun p => l ≤ p) = W := by
      rw [Finset.ext_iff]
      intro p
      constructor
      · intro hp
        have hpF := Finset.mem_filter.mp hp
        have hpA := Finset.mem_filter.mp hpF.1
        have hpP : p ∈ P := hpA.1
        have hpu : p ≤ u ∧ Nat.mod p q = r := hpA.2
        exact Finset.mem_filter.mpr ⟨hpP, hpF.2, hpu.1, hpu.2⟩
      · intro hp
        have hpW := Finset.mem_filter.mp hp
        have hpP : p ∈ P := hpW.1
        have hrest : l ≤ p ∧ p ≤ u ∧ Nat.mod p q = r := hpW.2
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨hpP, hrest.2.1, hrest.2.2⟩, hrest.1⟩
    have hAB' : A.filter (fun p => ¬ (l ≤ p)) = B := by
      rw [Finset.ext_iff]
      intro p
      constructor
      · intro hp
        have hpF := Finset.mem_filter.mp hp
        have hpA := Finset.mem_filter.mp hpF.1
        have hpP : p ∈ P := hpA.1
        have hmod : Nat.mod p q = r := hpA.2.2
        exact Finset.mem_filter.mpr ⟨hpP, (show p < l by omega), hmod⟩
      · intro hp
        have hpB := Finset.mem_filter.mp hp
        have hpP : p ∈ P := hpB.1
        have hrest : p < l ∧ Nat.mod p q = r := hpB.2
        have hpu : p ≤ u ∧ Nat.mod p q = r := ⟨(show p ≤ u by omega), hrest.2⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨hpP, hpu⟩, (show ¬ (l ≤ p) by omega)⟩
    have hsum := Finset.sum_filter_add_sum_filter_not A (fun p : ℕ => l ≤ p)
      (fun p => (ArithmeticFunction.moebius (N - p) : ℝ))
    rw [hAB, hAB'] at hsum
    linarith
  rw [hsplit]
  calc
    |(∑ p ∈ A, (ArithmeticFunction.moebius (N - p) : ℝ)) -
        (∑ p ∈ B, (ArithmeticFunction.moebius (N - p) : ℝ))| ≤
        |∑ p ∈ A, (ArithmeticFunction.moebius (N - p) : ℝ)| +
          |∑ p ∈ B, (ArithmeticFunction.moebius (N - p) : ℝ)| := by
      calc
        |(∑ p ∈ A, (ArithmeticFunction.moebius (N - p) : ℝ)) -
            (∑ p ∈ B, (ArithmeticFunction.moebius (N - p) : ℝ))| =
            |(∑ p ∈ A, (ArithmeticFunction.moebius (N - p) : ℝ)) +
              -(∑ p ∈ B, (ArithmeticFunction.moebius (N - p) : ℝ))| := by rw [sub_eq_add_neg]
        _ ≤ |(∑ p ∈ A, (ArithmeticFunction.moebius (N - p) : ℝ))| +
              |-(∑ p ∈ B, (ArithmeticFunction.moebius (N - p) : ℝ))| := abs_add_le _ _
        _ = |(∑ p ∈ A, (ArithmeticFunction.moebius (N - p) : ℝ))| +
              |(∑ p ∈ B, (ArithmeticFunction.moebius (N - p) : ℝ))| := by rw [abs_neg]
    _ ≤ bud N / 2 + bud N / 2 := add_le_add hAu hBs
    _ = bud N := by linarith

/-- The same bridge lemma, applied to the mass scale: if the reflected prefix bound is
available with the prime-layer mass budget of the same even integer, then the Mobius
channel of every window, modulus and residue class stays inside that budget.  The
non-negativity of the budget is taken as a hypothesis; it follows from the positivity of
the singular series, which is a fact about that product rather than about this bridge. -/
theorem mu_channel_inside_mass_budget
    (c : ℝ)
    (hBpos : ∀ N : ℕ, 0 ≤ massBudget c N)
    (hpref : ∀ N : ℕ, 4 ≤ N → Even N →
      ∀ y q r : ℕ, y ≤ N → 0 < q → (q : ℝ) ≤ Real.log ((N : ℝ)+2) → r < q →
        |∑ p ∈ (Finset.range N).filter Nat.Prime |>.filter
              (fun p => p ≤ y ∧ Nat.mod p q = r), (ArithmeticFunction.moebius (N - p) : ℝ)|
          ≤ massBudget c N / 2) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
      ∀ (l u q r : ℕ), l ≤ u → u ≤ N → 0 < q → (q : ℝ) ≤ Real.log ((N : ℝ) + 2) → r < q →
        |∑ p ∈ ((Finset.range N).filter Nat.Prime).filter
              (fun p => l ≤ p ∧ p ≤ u ∧ Nat.mod p q = r),
            (ArithmeticFunction.moebius (N - p) : ℝ)| ≤ massBudget c N := by
  exact mu_channel_inside_budget_general (massBudget c) hBpos hpref

end GoldbachCircleToolkit.ReflectedPrefixBudgetBridge
