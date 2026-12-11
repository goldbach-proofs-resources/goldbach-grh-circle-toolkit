import GoldbachCircleToolkit.DIProposition3Kit

/-!
# The printed Cauchy--Schwarz step for DI Proposition 3, estimate (1.27)

Deshouillers--Iwaniec, *Kloosterman sums and Fourier coefficients of cusp forms*,
Invent. Math. **70** (1982), 219--288.

Printed p. 256, after the Mellin-transform estimate for `B_a(θ,c,N)`, reads:

  Now we proceed to prove (1.27) for `c ≦ N^{1−ε}`, the remaining range
  `N^{1−ε} < c ≦ N` being covered by (1.26).  By the Cauchy-Schwarz inequality
  we get

  `|B_a(θ,c,N)|² ≦ ‖b_N‖₂² Σ_n η(n/N) |Σ_m b_m S_aa(m,n;c) e((2√(mn)/c)θ)|²`.

This module formalises that line for the repository form
`DIProposition3.proposition3B`, which is the printed `B_a(θ,c,N)` with the
kernel `S_aa` left as the abstract parameter `S` of `proposition3B` and with
`c` a real number.  That identification is the printed p. 255 definition of
`B_a(θ,c,N)` itself, as recorded in the docstring of
`DIProposition3Oscillatory.proposition3Estimate127`.  The printed kernel is to
be read as `DICuspKloosterman.cuspKloostermanSum P P.paperSelector`, exactly as
in that declaration; the instantiation is not repeated here.

## What is printed and what is this module's own reading

* The Cauchy--Schwarz inequality itself is printed, and
  `proposition3B_norm_sq_le_row_energy` is its unweighted form: the square of
  the modulus of `proposition3B` is at most the coefficient energy times the
  sum over the dyadic block of the squared moduli of the inner `m`-sums.
* Printed p. 256 defines the cutoff by `η(x) = 1` for `x ∈ (1,2]` and
  `η(x) = 0` for `x ∉ (1/2,3)`, and the printed line weights the `n`-sum by
  `η(n/N)`.  Since `η(n/N) = 1` on the dyadic block `N < n ≦ 2N`, the printed
  line follows from the unweighted form together with `0 ≤ η`.
  **The hypothesis `0 ≤ η` is not printed.**  It is this module's own
  hypothesis, and it is necessary: a smooth cutoff equal to `1` on `(1,2]` and
  vanishing outside `(1/2,3)` is otherwise unconstrained on `(1/2,1] ∪ (2,3)`,
  and a negative value there makes this module's statement false — with `b`
  supported at one index `m₀` of the block and `S ≡ 1`, the right-hand side of
  the weighted form becomes `‖b m₀‖⁴ · Σ_{n ∈ T} η(n/N)`, which is negative for
  a sufficiently negative value.
* The printed `Σ_n` carries no range.  With the printed support condition it
  runs over the integers `N/2 < n < 3N`, the endpoint `n = 3N` carrying weight
  `0`.  This module states the weighted form for an arbitrary finite index set
  `T` containing `dyadicIndices N`, and
  `proposition3B_norm_sq_le_cutoff_row_energy_Icc` is the instance
  `T = {n : 0 ≤ n ≤ ⌊3N⌋}`, which contains the printed range.  Reading the
  printed `Σ_n` as a finite sum is therefore this module's reading, not printed
  text.

## What this file does not contain

Nothing here proves `proposition3Estimate127`.  The printed continuation of the
same display expands the squared inner sums through the `(α,δ)` decomposition
(2.14)--(2.16) of the cusp Kloosterman sum, and that step is not formalised
here.  The printed p. 257 line `|S_aa(0,m₁−m₂;c)| ≦ (m₁−m₂,c)` is not used
here either, and neither is any estimate for the kernel `S`.

## Declarations

| Lean declaration | paper |
| :--- | :--- |
| `proposition3B_norm_sq_le_row_energy` | the printed Cauchy--Schwarz inequality without the cutoff weights |
| `proposition3B_norm_sq_le_cutoff_row_energy` | the printed line, for a finite index set `T ⊇ dyadicIndices N` |
| `proposition3B_norm_sq_le_cutoff_row_energy_Icc` | the printed line with `T = {n : 0 ≤ n ≤ ⌊3N⌋}` |
-/

public section

open scoped BigOperators

namespace GoldbachCircleToolkit

namespace DIProposition3CauchySchwarz

/-- The printed Cauchy--Schwarz step of p. 256 without the cutoff weights: the
square of the modulus of `proposition3B` is at most the coefficient energy
`‖b_N‖₂²` times the sum over the dyadic block of the squared moduli of the
inner `m`-sums.

The inner sum is the printed `Σ_m b_m S_aa(m,n;c) e((2√(mn)/c)θ)`, with the
phase `e(x) = exp(2πi x)` supplied by `diOscillatoryPhase`.  No hypothesis on
`N`, on the kernel `S` or on the phase is needed. -/
theorem proposition3B_norm_sq_le_row_energy
    (N θ c : ℝ) (b : ℕ → ℂ) (S : ℕ → ℕ → ℂ) :
    ‖DIProposition3.proposition3B N θ c b S‖ ^ 2 ≤
      DIProposition3.proposition3CoefficientEnergy N b *
        ∑ n ∈ DIHybridLargeSieve.dyadicIndices N,
          ‖∑ m ∈ DIHybridLargeSieve.dyadicIndices N,
            b m * S m n * DIProposition3.diOscillatoryPhase θ c m n‖ ^ 2 := by
  classical
  let s := DIHybridLargeSieve.dyadicIndices N
  let X : ℕ → ℂ := fun n =>
    ∑ m ∈ s, b m * S m n * DIProposition3.diOscillatoryPhase θ c m n
  have hB : DIProposition3.proposition3B N θ c b S =
      ∑ n ∈ s, star (b n) * X n := by
    rw [DIProposition3.proposition3B_eq_double_sum, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro n _
    have hX : star (b n) * X n =
        ∑ m ∈ s, star (b n) *
          (b m * S m n * DIProposition3.diOscillatoryPhase θ c m n) := by
      dsimp only [X]
      rw [Finset.mul_sum]
    rw [hX]
    apply Finset.sum_congr rfl
    intro m _
    ring
  have hnorm : ‖DIProposition3.proposition3B N θ c b S‖ ≤
      ∑ n ∈ s, ‖b n‖ * ‖X n‖ := by
    rw [hB]
    calc ‖∑ n ∈ s, star (b n) * X n‖
        ≤ ∑ n ∈ s, ‖star (b n) * X n‖ := norm_sum_le _ _
      _ = ∑ n ∈ s, ‖b n‖ * ‖X n‖ := by
          apply Finset.sum_congr rfl
          intro n _
          rw [norm_mul, norm_star]
  have hcs : ∑ n ∈ s, ‖b n‖ * ‖X n‖ ≤
      Real.sqrt (∑ n ∈ s, ‖b n‖ ^ 2) * Real.sqrt (∑ n ∈ s, ‖X n‖ ^ 2) :=
    Real.sum_mul_le_sqrt_mul_sqrt s (fun n => ‖b n‖) (fun n => ‖X n‖)
  have hsq : ‖DIProposition3.proposition3B N θ c b S‖ ^ 2 ≤
      (Real.sqrt (∑ n ∈ s, ‖b n‖ ^ 2) *
        Real.sqrt (∑ n ∈ s, ‖X n‖ ^ 2)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hnorm.trans hcs) 2
  have hrhs : (Real.sqrt (∑ n ∈ s, ‖b n‖ ^ 2) *
        Real.sqrt (∑ n ∈ s, ‖X n‖ ^ 2)) ^ 2 =
      (∑ n ∈ s, ‖b n‖ ^ 2) * (∑ n ∈ s, ‖X n‖ ^ 2) := by
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  rw [hrhs] at hsq
  rw [DIProposition3.proposition3CoefficientEnergy_eq_sum]
  dsimp only [s, X] at hsq
  exact hsq

/-- The printed line of p. 256, with the cutoff weights: for a finite index set
`T` containing the dyadic block, and for a cutoff `η` that is nonnegative and
equal to `1` on `(1,2]`, the square of the modulus of `proposition3B` is at
most the coefficient energy times
`Σ_{n ∈ T} η(n/N) |Σ_m b_m S_aa(m,n;c) e((2√(mn)/c)θ)|²`.

The hypothesis `0 ≤ η` is **not printed**; see the module docstring.  The
proof uses `hη1` only at `x = n/N` with `n` in the dyadic block, and `hη0` only
for `n ∈ T` outside the dyadic block; both are stated in their global form for
readability.  The instance `T = {n : 0 ≤ n ≤ ⌊3N⌋}` is
`proposition3B_norm_sq_le_cutoff_row_energy_Icc`. -/
theorem proposition3B_norm_sq_le_cutoff_row_energy
    (N θ c : ℝ) (hN : 0 < N) (b : ℕ → ℂ) (S : ℕ → ℕ → ℂ) (η : ℝ → ℝ)
    (hη0 : ∀ x, 0 ≤ η x)
    (hη1 : ∀ x, 1 < x → x ≤ 2 → η x = 1)
    (T : Finset ℕ)
    (hT : DIHybridLargeSieve.dyadicIndices N ⊆ T) :
    ‖DIProposition3.proposition3B N θ c b S‖ ^ 2 ≤
      DIProposition3.proposition3CoefficientEnergy N b *
        ∑ n ∈ T, η ((n : ℝ) / N) *
          ‖∑ m ∈ DIHybridLargeSieve.dyadicIndices N,
            b m * S m n * DIProposition3.diOscillatoryPhase θ c m n‖ ^ 2 := by
  classical
  let s := DIHybridLargeSieve.dyadicIndices N
  let X : ℕ → ℂ := fun n =>
    ∑ m ∈ s, b m * S m n * DIProposition3.diOscillatoryPhase θ c m n
  have hrow : ∑ n ∈ s, ‖X n‖ ^ 2 ≤ ∑ n ∈ T, η ((n : ℝ) / N) * ‖X n‖ ^ 2 := by
    have hcongr : ∑ n ∈ s, ‖X n‖ ^ 2 =
        ∑ n ∈ s, η ((n : ℝ) / N) * ‖X n‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro n hn
      have hnd : N < (n : ℝ) ∧ (n : ℝ) ≤ 2 * N := (Finset.mem_filter.mp hn).2
      have h1 : 1 < (n : ℝ) / N := (one_lt_div hN).mpr hnd.1
      have h2 : (n : ℝ) / N ≤ 2 := (div_le_iff₀ hN).mpr hnd.2
      rw [hη1 _ h1 h2, one_mul]
    rw [hcongr]
    exact Finset.sum_le_sum_of_subset_of_nonneg hT
      (fun n _ _ => mul_nonneg (hη0 _) (sq_nonneg _))
  have h := proposition3B_norm_sq_le_row_energy N θ c b S
  have hE : 0 ≤ DIProposition3.proposition3CoefficientEnergy N b := by
    rw [DIProposition3.proposition3CoefficientEnergy_eq_sum]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hmul := mul_le_mul_of_nonneg_left hrow hE
  dsimp only [s, X] at hmul
  exact h.trans hmul

/-- The printed line of p. 256 with the finite index set
`T = {n : 0 ≤ n ≤ ⌊3N⌋}`.  With the printed support condition `η(x) = 0` for
`x ∉ (1/2,3)` this finite sum is exactly the printed `Σ_n`: the terms with
`n > 3N` vanish, and so do the terms with `n ≤ N/2`, in particular all negative
`n`.  The support condition itself is not needed for the inequality. -/
theorem proposition3B_norm_sq_le_cutoff_row_energy_Icc
    (N θ c : ℝ) (hN : 0 < N) (b : ℕ → ℂ) (S : ℕ → ℕ → ℂ) (η : ℝ → ℝ)
    (hη0 : ∀ x, 0 ≤ η x)
    (hη1 : ∀ x, 1 < x → x ≤ 2 → η x = 1) :
    ‖DIProposition3.proposition3B N θ c b S‖ ^ 2 ≤
      DIProposition3.proposition3CoefficientEnergy N b *
        ∑ n ∈ Finset.Icc 0 (Nat.floor (3 * N)), η ((n : ℝ) / N) *
          ‖∑ m ∈ DIHybridLargeSieve.dyadicIndices N,
            b m * S m n * DIProposition3.diOscillatoryPhase θ c m n‖ ^ 2 := by
  classical
  apply proposition3B_norm_sq_le_cutoff_row_energy N θ c hN b S η hη0 hη1
    (Finset.Icc 0 (Nat.floor (3 * N)))
  intro n hn
  have hnd : N < (n : ℝ) ∧ (n : ℝ) ≤ 2 * N := (Finset.mem_filter.mp hn).2
  have hle : (n : ℝ) ≤ 3 * N := by linarith [hnd.2]
  exact Finset.mem_Icc.mpr ⟨Nat.zero_le n, Nat.le_floor hle⟩

end DIProposition3CauchySchwarz

end GoldbachCircleToolkit
