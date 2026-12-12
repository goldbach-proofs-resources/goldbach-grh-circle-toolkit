import GoldbachCircleToolkit.DIZeroFrequencyKit

set_option maxHeartbeats 1000000

/-!
# A machine-checked refutation of the printed zero-frequency line

Printed p.257 of Deshouillers--Iwaniec, in the case `u = A`, states

  `|Σ_{δ₁} e((m₁−m₂)δ₁/c)| = |S_aa(0, m₁−m₂; c)| ≦ (m₁−m₂, c)`.

On that page `≦` is a coefficient-one inequality.  The same page writes
`|B|/2√t ≦ (√2−1)θc⁻¹ ≦ 2(√2−1)c⁻¹` with explicit constants, and it uses `≪` for the
estimates that carry an implied constant, for instance
`f̂(A) = ∫η(t/N)e(B√t)dt ≪ |B|⁻¹N^{1/2}`.  The zero-frequency line is therefore a
coefficient-one claim, and this module proves that it is false.

The witness is the cusp `a = 1/7` of `Γ₀(49)`: `q = 49`, `w = 7`, `u = 1`, and `γ = 7`.
Printed (2.12) is applied to the matrix `M = (1 0; 49 1) ∈ Γ₀(49)` with `u = 1`, `w = 7`
and `q = 49`; it gives `α = a u + b w = 1`, `β = b = 0`,
`γ = ((c/w) u − a) u + d u − b w = ((49/7)·1 − 1)·1 + 1·1 − 0·7 = 7` and
`δ = d u − b w = 1`.  Those values satisfy `αδ − βγw = u²` and printed (2.6)--(2.11):
`(δ,w) = 1`, `(δ−γ, γuq/w) = (−6, 49) = 1 = u`, `(δ−γ)δ = −6 ≡ 1 (mod 7)`,
`α + γ = 8 ≡ 0 (mod 1)`, `(α+γ)(δ−γ) = −48 ≡ 1 (mod 49)` and `αδ = 1 ≡ 1 (mod 49)`.
All of that is a reading of printed p.241 and is not formalised here.  The Kloosterman
modulus is `c_K = γq/(w,q/w) = 49`, which the printed line writes as `c` (the letter that
(2.12) uses for the lower-left matrix entry).  The admissible set of (2.15) is the
fourteen classes `δ ≡ ±1 (mod 7)` below `49`, and at `n = 7`

  `Σ_{δ} e(7δ/49) = 7 (e(1/7) + e(−1/7)) = 14 cos(2π/7)`,

while `(n,c_K) = (7,49) = 7`.  The module proves `7 < ‖cuspKloostermanSum P A 0 7‖` for
every selector `A`, so no choice of the (2.16) residues repairs the printed line.

`DIZeroFrequency.norm_cuspKloostermanSum_zero_le` proves the corrected estimate
`‖cuspKloostermanSum P A 0 n‖ ≤ 2 ^ P.gcdWQ.primeFactors.card * (n.gcd P.modulusC)`.  At
this witness `P.gcdWQ = 7`, so the corrected bound reads `14`, and it does hold.

The identification of `cuspKloostermanSum P A 0 n` with the printed `S_aa(0,n;c)` is
(2.14) at `m = 0` together with `DIZeroFrequency.norm_cuspKloostermanSum_zero`, which
removes the unit prefactor.  That identification is a reading of the printed page and is
not formalised here.  What this module refutes is the coefficient-one bound for the
formal sum of `DICuspKloostermanKit` at one explicit instance.  Only the necessary range
condition `P.gcdWQ ∣ P.γ`, which is `c_K ≡ 0 (mod q)`, is formalised; the remaining
printed range conditions hold at this witness as read from the printed pages and are not
formalised here.  In particular printed p.256 proves (1.27) for `c ≦ N^{1−ε}` and sums
over `N < m, n ≦ 2N`, so any integer `N` with `49 ≦ N^{1−ε}` (which forces `N ≥ 49`)
works together with `m₁ = N + 8` and `m₂ = N + 1`, which lie in `(N, 2N]` and give
`m₁ − m₂ = 7`.  The module does not prove that the factor `2 ^ P.gcdWQ.primeFactors.card`
is optimal, and it does not formalise the unboundedness of the ratio over all cusps.
-/

public section

open scoped BigOperators

namespace GoldbachCircleToolkit
namespace DIZeroFrequencyPrintRefute

open DICuspKloosterman DIZeroFrequency

/-- The cusp parameters of the counterexample: the cusp `a = 1/7` of `Γ₀(49)`, with
`γ = 7`.  The matrix `(1 0; 49 1)` lies in `Γ₀(49)` and (2.12) applied to it with
`u = 1`, `w = 7`, `q = 49` gives exactly this `γ`. -/
def witnessParams : CuspParameters where
  q := 49
  w := 7
  u := 1
  γ := 7
  hq := by decide
  hw := by decide
  hwq := by decide
  hu := by decide
  huw := by decide
  hγ := by decide

theorem witnessParams_qOverW : witnessParams.qOverW = 7 := by decide

theorem witnessParams_gcdWQ : witnessParams.gcdWQ = 7 := by decide

theorem witnessParams_modulusOne : witnessParams.modulusOne = 49 := by decide

theorem witnessParams_modulusC : witnessParams.modulusC = 49 := by decide

/-- The witness satisfies the range condition that `c = γq/(w,q/w) ≡ 0 (mod q)` imposes on
a cusp of `Γ₀(q)`, namely `gcd(w, q/w) ∣ γ`; here `7 ∣ 7`. -/
theorem witnessParams_gcdWQ_dvd_gamma : witnessParams.gcdWQ ∣ witnessParams.γ := by decide

/-- The fourteen classes `δ ≡ ±1 (mod 7)` below `49`. -/
def witnessDeltaSet : Finset ℕ :=
  {1, 8, 15, 22, 29, 36, 43, 6, 13, 20, 27, 34, 41, 48}

theorem witnessDeltaSet_card : witnessDeltaSet.card = 14 := by decide

theorem witnessDeltaSet_mod : ∀ δ ∈ witnessDeltaSet, δ % 7 = 1 ∨ δ % 7 = 6 := by decide

theorem witnessDeltaSet_subset_range : witnessDeltaSet ⊆ Finset.range 49 := by decide

/-- The admissible delta classes of the witness are exactly the fourteen classes
`δ ≡ ±1 (mod 7)` below `49`. -/
theorem witnessParams_deltaSet : witnessParams.deltaSet = witnessDeltaSet := by
  ext δ
  unfold CuspParameters.deltaSet
  simp only [Finset.mem_filter, Finset.mem_range, witnessParams_modulusC]
  by_cases hδ : δ < 49
  · interval_cases δ <;> simp only [CuspParameters.deltaAdmissible] <;> decide
  · constructor
    · intro h
      exact absurd h.1 hδ
    · intro hmem
      exact absurd (Finset.mem_range.mp (witnessDeltaSet_subset_range hmem)) hδ

/-- The real part of the additive character `phase`. -/
theorem phase_re (x : ℝ) : (phase x).re = Real.cos (2 * Real.pi * x) := by
  unfold phase
  exact Complex.exp_ofReal_mul_I_re (2 * Real.pi * x)

/-- A class `δ ≡ ±1 (mod 7)` has `cos(2πδ/7) = cos(2π/7)`. -/
theorem cos_two_pi_mul_div_seven_of_mod {δ : ℕ} (h : δ % 7 = 1 ∨ δ % 7 = 6) :
    Real.cos (2 * Real.pi * ((δ : ℝ) / 7)) = Real.cos (2 * Real.pi / 7) := by
  have hsplit : (2 * Real.pi) * ((δ : ℝ) / 7)
      = (2 * Real.pi) * (((δ % 7 : ℕ) : ℝ) / 7)
        + ((δ / 7 : ℕ) : ℝ) * (2 * Real.pi) := by
    have hmod : (δ : ℝ) = ((δ % 7 : ℕ) : ℝ) + 7 * ((δ / 7 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mod_add_div δ 7).symm
    calc (2 * Real.pi) * ((δ : ℝ) / 7)
        = (2 * Real.pi) * ((((δ % 7 : ℕ) : ℝ) + 7 * ((δ / 7 : ℕ) : ℝ)) / 7) := by
            rw [← hmod]
      _ = (2 * Real.pi) * (((δ % 7 : ℕ) : ℝ) / 7)
            + ((δ / 7 : ℕ) : ℝ) * (2 * Real.pi) := by ring
  rw [hsplit, Real.cos_add_nat_mul_two_pi]
  rcases h with h1 | h6
  · rw [h1]
    push_cast
    have h1' : (2 * Real.pi) * (1 / 7 : ℝ) = 2 * Real.pi / 7 := by ring
    rw [h1']
  · rw [h6]
    push_cast
    have h6' : (2 * Real.pi) * (6 / 7 : ℝ) = 2 * Real.pi - 2 * Real.pi / 7 := by ring
    rw [h6', Real.cos_two_pi_sub]

/-- The real part of the zero-frequency sum at the witness. -/
theorem witnessParams_sum_re :
    (∑ δ ∈ witnessParams.deltaSet, phase ((7 : ℝ) * (δ : ℝ) / (49 : ℝ))).re
      = 14 * Real.cos (2 * Real.pi / 7) := by
  have hterm : ∀ δ ∈ witnessDeltaSet,
      (phase ((7 : ℝ) * (δ : ℝ) / (49 : ℝ))).re = Real.cos (2 * Real.pi / 7) := by
    intro δ hδ
    rw [phase_re]
    have harg : (2 * Real.pi) * (((7 : ℝ) * (δ : ℝ)) / (49 : ℝ))
        = 2 * Real.pi * ((δ : ℝ) / 7) := by ring
    rw [harg]
    exact cos_two_pi_mul_div_seven_of_mod (witnessDeltaSet_mod δ hδ)
  rw [witnessParams_deltaSet, Complex.re_sum]
  have hsum : (∑ δ ∈ witnessDeltaSet, (phase ((7 : ℝ) * (δ : ℝ) / (49 : ℝ))).re)
      = ∑ _ ∈ witnessDeltaSet, Real.cos (2 * Real.pi / 7) :=
    Finset.sum_congr rfl hterm
  rw [hsum]
  simp [Finset.sum_const, witnessDeltaSet_card]

/-- `7 < 14 cos(2π/7)`. -/
theorem seven_lt_fourteen_cos : (7 : ℝ) < 14 * Real.cos (2 * Real.pi / 7) := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hlt : (2 * Real.pi / 7 : ℝ) < Real.pi / 3 := by
    have h27 : (2 : ℝ) / 7 < 1 / 3 := by norm_num
    calc (2 * Real.pi / 7 : ℝ) = Real.pi * (2 / 7) := by ring
      _ < Real.pi * (1 / 3) := mul_lt_mul_of_pos_left h27 hpi
      _ = Real.pi / 3 := by ring
  have hx : (2 * Real.pi / 7 : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi := by
    refine ⟨?_, ?_⟩
    · calc (0 : ℝ) = Real.pi * 0 := by ring
        _ ≤ Real.pi * (2 / 7) := mul_le_mul_of_nonneg_left (by norm_num) (le_of_lt hpi)
        _ = 2 * Real.pi / 7 := by ring
    · calc (2 * Real.pi / 7 : ℝ) = Real.pi * (2 / 7) := by ring
        _ ≤ Real.pi * 1 := mul_le_mul_of_nonneg_left (by norm_num) (le_of_lt hpi)
        _ = Real.pi := mul_one _
  have hy : (Real.pi / 3 : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi := by
    refine ⟨?_, ?_⟩
    · calc (0 : ℝ) = Real.pi * 0 := by ring
        _ ≤ Real.pi * (1 / 3) := mul_le_mul_of_nonneg_left (by norm_num) (le_of_lt hpi)
        _ = Real.pi / 3 := by ring
    · calc (Real.pi / 3 : ℝ) = Real.pi * (1 / 3) := by ring
        _ ≤ Real.pi * 1 := mul_le_mul_of_nonneg_left (by norm_num) (le_of_lt hpi)
        _ = Real.pi := mul_one _
  have hc : Real.cos (Real.pi / 3) < Real.cos (2 * Real.pi / 7) :=
    Real.strictAntiOn_cos hx hy hlt
  rw [Real.cos_pi_div_three] at hc
  linarith

/-- The zero-frequency sum at the witness has norm above `7`. -/
theorem seven_lt_norm_witness_sum :
    (7 : ℝ) < ‖∑ δ ∈ witnessParams.deltaSet, phase ((7 : ℝ) * (δ : ℝ) / (49 : ℝ))‖ := by
  let S := ∑ δ ∈ witnessParams.deltaSet, phase ((7 : ℝ) * (δ : ℝ) / (49 : ℝ))
  have hre : S.re = 14 * Real.cos (2 * Real.pi / 7) := witnessParams_sum_re
  have hpos : (0 : ℝ) < S.re := by
    rw [hre]
    linarith [seven_lt_fourteen_cos]
  calc (7 : ℝ) < S.re := by rw [hre]; exact seven_lt_fourteen_cos
    _ = |S.re| := (abs_of_pos hpos).symm
    _ ≤ ‖S‖ := Complex.abs_re_le_norm S

/-- The printed coefficient-one bound fails at the witness, for every selector.  The
first rewrite is `DIZeroFrequency.norm_cuspKloostermanSum_zero`, which removes the unit
prefactor of (2.14) at `m = 0`. -/
theorem seven_lt_norm_cuspKloostermanSum_witness (A : AlphaSelector witnessParams) :
    (7 : ℝ) < ‖cuspKloostermanSum witnessParams A 0 7‖ := by
  rw [norm_cuspKloostermanSum_zero, witnessParams_modulusC]
  exact seven_lt_norm_witness_sum

/-- The printed coefficient-one zero-frequency line of p.257 fails at an explicit instance:
there are cusp parameters satisfying the formalised necessary range condition
`P.gcdWQ ∣ P.γ` and a frequency `n` for which the norm of the zero-frequency kernel
exceeds `gcd(n, P.modulusC)`.  The witness also satisfies the remaining printed range
conditions as read from the printed pages; those are not formalised here. -/
theorem exists_printed_zero_frequency_bound_false :
    ∃ (P : CuspParameters), P.gcdWQ ∣ P.γ ∧
      ∃ (A : AlphaSelector P) (n : ℕ),
        ((n.gcd P.modulusC : ℕ) : ℝ) < ‖cuspKloostermanSum P A 0 n‖ := by
  refine ⟨witnessParams, witnessParams_gcdWQ_dvd_gamma,
    CuspParameters.paperSelector witnessParams, 7, ?_⟩
  have hgcd : (7 : ℕ).gcd witnessParams.modulusC = 7 := by decide
  rw [hgcd]
  simp only [Nat.cast_ofNat]
  exact seven_lt_norm_cuspKloostermanSum_witness _

/-- The coefficient-one reading of the printed line is false in its unrestricted universal
form: this negates `‖cuspKloostermanSum P A 0 n‖ ≤ gcd(n, P.modulusC)` for all `P`, `A`
and `n`, with no range hypothesis on `P`.  The witness `witnessParams` satisfies the
printed range conditions as read from the printed pages; only `P.gcdWQ ∣ P.γ` is
formalised.  This is not the corrected estimate
`DIZeroFrequency.norm_cuspKloostermanSum_zero_le`. -/
theorem not_forall_norm_cuspKloostermanSum_zero_le_gcd :
    ¬ ∀ (P : CuspParameters) (A : AlphaSelector P) (n : ℕ),
        ‖cuspKloostermanSum P A 0 n‖ ≤ ((n.gcd P.modulusC : ℕ) : ℝ) := by
  intro h
  obtain ⟨P, _, A, n, hlt⟩ := exists_printed_zero_frequency_bound_false
  exact not_lt_of_ge (h P A n) hlt

end DIZeroFrequencyPrintRefute
end GoldbachCircleToolkit
