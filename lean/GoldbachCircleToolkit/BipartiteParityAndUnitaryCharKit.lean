/- Copyright (c) 2026 Asaiuta. Released under Apache-2.0. -/
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Matrix.Mul
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic

/-!
# Bipartite Prime-Multiplication Parity, Unitary Character Matrices, and Tradeoff Bounds

Five self-contained finite spectral, harmonic, and linear-inequality theorems:

1. **Prime-Multiplication Bipartite Walk `Ω`-Conservation & Selberg Parity Eigenvector**:
   For any prime-multiplication bipartite graph `(L, R)` with edges `n = p * b` (`p ∈ P` prime,
   `b ∈ R` positive), every function `u(n) = φ(Ω(n))` of the prime-factor multiplicity `Ω(n)` is
   an exact eigenvector of `A D_R⁻¹ Aᵀ` (`A D_R⁻¹ Aᵀ u = D_L u`). In particular, the Selberg
   parity weight `u(n) = 1 - (-1)^Ω(n)` is an exact fixed point of the normalized two-step walk
   `D_L⁻¹ A D_R⁻¹ Aᵀ` on every non-isolated vertex.
2. **Isolated-Leaf Exact Eigenvector of `Aᵀ A`**:
   For any `0`/`1` biadjacency matrix `A : Matrix L R ℝ`, if every left neighbor of `b₀ ∈ R`
   has no other right neighbor, then `e_{b₀}` is an exact eigenvector of `Aᵀ A` with eigenvalue
   `∑ n, A n b₀`.
3. **Unitary Character Transfer Matrix on Finite Abelian Groups**:
   For any finite abelian group `G` and unimodular phase `ψ : G → ℂ`, the symmetric character
   transfer matrix `U(χ₁, χ₂) = |G|⁻¹ ∑_{g ∈ G} ψ(g) χ₁(g) χ₂(g)` satisfies `U U^* = I` and
   preserves the `ℓ²` norm exactly (`‖U v‖₂² = ‖v‖₂²`).
4. **Four-Factor Sieve-Range Inaccessibility**:
   For `1/8 ≤ b < w₁ ≤ w₂ ≤ w₃` with `w₁ + w₂ + w₃ + w₄ = 1` and `θ ≤ 5/8`, the half-level
   exponent `w₁ + w₂ + w₃ + w₄ / 2` strictly exceeds `5/8` and the residual sieve ratio
   `(θ - (w₁ + w₂ + w₃)) / w₃` is strictly below `2`.
5. **Measure–Error Scaling Tradeoff**:
   If `N * L^C * √μ ≤ ε * (N / L²)` (`N, L, ε > 0`, `μ ≥ 0`), then `μ ≤ ε² / L^(2C + 4)`
   (and for `L ≥ 1`, `C ≥ 0`, `μ ≤ ε² / L⁴`).

Pure Mathlib (`Lean 4.36.0`), zero `sorry`, standard axioms only.
-/

noncomputable section

namespace GoldbachCircleToolkit.BipartiteParityAndUnitaryChar

open Finset Matrix
open scoped BigOperators ComplexConjugate

/-! ### Part 1: Prime-Multiplication Bipartite Walk `Ω`-Conservation & Selberg Parity -/

/-- Prime-multiplication biadjacency indicator `A(n, b) = 1` iff `∃ p ∈ P, n = p * b`. -/
def primeAdj (P : Finset ℕ) (n b : ℕ) : ℝ :=
  by classical exact if ∃ p ∈ P, n = p * b then 1 else 0

/-- Left degree `degL(n) = ∑_{b ∈ R} A(n, b)`. -/
def degL (P R : Finset ℕ) (n : ℕ) : ℝ :=
  ∑ b ∈ R, primeAdj P n b

/-- Right degree `degR(b) = ∑_{n ∈ L} A(n, b)`. -/
def degR (P L : Finset ℕ) (b : ℕ) : ℝ :=
  ∑ n ∈ L, primeAdj P n b

private lemma primeAdj_nonneg (P : Finset ℕ) (n b : ℕ) : 0 ≤ primeAdj P n b := by
  classical
  unfold primeAdj
  split_ifs <;> norm_num

private lemma degR_pos_of_adj {P L : Finset ℕ} {n b : ℕ}
    (hn : n ∈ L) (hadj : primeAdj P n b ≠ 0) : 0 < degR P L b := by
  have h1 : primeAdj P n b = 1 := by
    classical
    unfold primeAdj at hadj ⊢
    split_ifs at hadj ⊢ with h
    · rfl
    · exact absurd rfl hadj
  have hle : primeAdj P n b ≤ ∑ n' ∈ L, primeAdj P n' b :=
    Finset.single_le_sum (fun n' _ => primeAdj_nonneg P n' b) hn
  rw [degR]
  linarith

private lemma cardFactors_eq_of_primeAdj {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {n n' b : ℕ} (hb : 0 < b) (h1 : primeAdj P n b ≠ 0) (h2 : primeAdj P n' b ≠ 0) :
    ArithmeticFunction.cardFactors n = ArithmeticFunction.cardFactors n' := by
  classical
  unfold primeAdj at h1 h2
  have hex1 : ∃ p ∈ P, n = p * b := by
    by_contra h
    exact h1 (by simp [h])
  have hex2 : ∃ p ∈ P, n' = p * b := by
    by_contra h
    exact h2 (by simp [h])
  rcases hex1 with ⟨p, hpP, rfl⟩
  rcases hex2 with ⟨p', hp'P, rfl⟩
  have hp := hP p hpP
  have hp' := hP p' hp'P
  rw [ArithmeticFunction.cardFactors_mul hp.ne_zero hb.ne',
    ArithmeticFunction.cardFactors_mul hp'.ne_zero hb.ne',
    ArithmeticFunction.cardFactors_apply_prime hp,
    ArithmeticFunction.cardFactors_apply_prime hp']

/-- **Exact `Ω`-Conservation Eigenvector**:
For any finite set `L` of vertices, finite set `P` of primes, finite set `R` of positive
integers, and any function `φ : ℕ → ℝ`, the vector `u(n) = φ(Ω(n))` satisfies
`∑_{b ∈ R} A(n, b) * ((∑_{n' ∈ L} A(n', b) * u(n')) / degR(b)) = degL(n) * u(n)`
for every `n ∈ L`. -/
theorem omega_conservation_eigenvector
    (L P R : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (hR : ∀ b ∈ R, 0 < b)
    (φ : ℕ → ℝ) (n : ℕ) (hn : n ∈ L) :
    let u : ℕ → ℝ := fun m => φ (ArithmeticFunction.cardFactors m)
    ∑ b ∈ R, primeAdj P n b * ((∑ n' ∈ L, primeAdj P n' b * u n') / degR P L b) =
      degL P R n * u n := by
  intro u
  rw [degL, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b hb => ?_
  by_cases hadj : primeAdj P n b = 0
  · simp [hadj]
  · have hsum : ∑ n' ∈ L, primeAdj P n' b * u n' = degR P L b * u n := by
      rw [degR, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n' _ => ?_
      by_cases hadj' : primeAdj P n' b = 0
      · simp [hadj']
      · have hΩ := cardFactors_eq_of_primeAdj hP (hR b hb) hadj hadj'
        simp [u, hΩ]
    have hdeg_ne : degR P L b ≠ 0 := (degR_pos_of_adj hn hadj).ne'
    rw [hsum, mul_div_cancel_left₀ _ hdeg_ne]

/-- **Selberg Parity Exact Eigenvector**:
The parity weight `u(n) = 1 - (-1)^Ω(n)` satisfies `A D_R⁻¹ Aᵀ u = D_L u` on every
prime-multiplication bipartite graph. -/
theorem selberg_parity_exact_eigenvector
    (L P R : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (hR : ∀ b ∈ R, 0 < b)
    (n : ℕ) (hn : n ∈ L) :
    let u : ℕ → ℝ := fun m => 1 - (-1 : ℝ) ^ (ArithmeticFunction.cardFactors m)
    ∑ b ∈ R, primeAdj P n b * ((∑ n' ∈ L, primeAdj P n' b * u n') / degR P L b) =
      degL P R n * u n :=
  omega_conservation_eigenvector L P R hP hR (fun k => 1 - (-1 : ℝ) ^ k) n hn

/-- Normalized two-step walk fixed-point form of `selberg_parity_exact_eigenvector` at any
non-isolated vertex `n ∈ L`. -/
theorem selberg_parity_normalized_walk_fixed_point
    (L P R : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (hR : ∀ b ∈ R, 0 < b)
    (n : ℕ) (hn : n ∈ L) (hdeg : degL P R n ≠ 0) :
    let u : ℕ → ℝ := fun m => 1 - (-1 : ℝ) ^ (ArithmeticFunction.cardFactors m)
    (degL P R n)⁻¹ *
        ∑ b ∈ R, primeAdj P n b * ((∑ n' ∈ L, primeAdj P n' b * u n') / degR P L b) =
      u n := by
  intro u
  rw [selberg_parity_exact_eigenvector L P R hP hR n hn, inv_mul_cancel_left₀ hdeg]

/-! ### Part 2: Isolated-Leaf Exact Eigenvector of `Aᵀ A` -/

/-- **Isolated-Leaf Exact Eigenvector of `Aᵀ A`**:
For any `0`/`1` biadjacency matrix `A : Matrix L R ℝ`, if every left neighbor `n` of `b₀ ∈ R`
is adjacent to no other `b ≠ b₀`, then `e_{b₀}` is an exact eigenvector of `Aᵀ * A` with
eigenvalue `∑ n, A n b₀` and zero off-diagonal mixing. -/
theorem isolated_leaf_eigenvector_transpose_mul
    {L R : Type*} [Fintype L] [Fintype R] [DecidableEq R]
    (A : Matrix L R ℝ)
    (h01 : ∀ n b, A n b = 0 ∨ A n b = 1)
    (b₀ : R)
    (hleaf : ∀ n, A n b₀ = 1 → ∀ b, b ≠ b₀ → A n b = 0) :
    (Aᵀ * A).mulVec (Pi.single b₀ (1 : ℝ)) =
      (∑ n : L, A n b₀) • Pi.single b₀ (1 : ℝ) := by
  ext b
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
    Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  calc
    ∑ b' : R, (∑ n : L, A n b * A n b') * (if b' = b₀ then (1 : ℝ) else 0)
        = ∑ n : L, A n b * A n b₀ := by simp
    _ = (∑ n : L, A n b₀) * (if b = b₀ then (1 : ℝ) else 0) := by
      by_cases hb : b = b₀
      · subst hb
        simp only [ite_true, mul_one]
        refine Finset.sum_congr rfl fun n _ => ?_
        rcases h01 n b with h | h <;> simp [h]
      · simp only [hb, ite_false, mul_zero]
        refine Finset.sum_eq_zero fun n _ => ?_
        rcases h01 n b₀ with h | h
        · simp [h]
        · rw [hleaf n h b hb, zero_mul]

/-! ### Part 3: Unitary Character Transfer Matrix on Finite Abelian Groups -/

/-- Symmetric character transfer matrix `U(χ₁, χ₂) = |G|⁻¹ ∑_{g ∈ G} ψ(g) χ₁(g) χ₂(g)`
associated with a phase `ψ : G → ℂ` on a finite abelian group `G`. -/
def charTransferMatrix {G : Type*} [AddCommGroup G] [Fintype G]
    (ψ : G → ℂ) (χ₁ χ₂ : AddChar G ℂ) : ℂ :=
  ((Fintype.card G : ℂ)⁻¹) * ∑ g : G, ψ g * χ₁ g * χ₂ g

private lemma charTransferMatrix_symm {G : Type*} [AddCommGroup G] [Fintype G]
    (ψ : G → ℂ) (χ₁ χ₂ : AddChar G ℂ) :
    charTransferMatrix ψ χ₁ χ₂ = charTransferMatrix ψ χ₂ χ₁ := by
  unfold charTransferMatrix
  congr 1
  refine Finset.sum_congr rfl fun g _ => by ring

private lemma mul_star_eq_one_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    z * star z = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
  norm_num

private lemma addChar_sum_orthogonality {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq (AddChar G ℂ)] (χ₁ χ₁' : AddChar G ℂ) :
    ((Fintype.card G : ℂ)⁻¹) * ∑ g : G, χ₁ g * star (χ₁' g) =
      if χ₁ = χ₁' then 1 else 0 := by
  have h := AddChar.wInner_cWeight_eq_boole (G := G) (R := ℂ) χ₁' χ₁
  rw [RCLike.wInner_cWeight_eq_expect, Fintype.expect_eq_sum_div_card] at h
  simp only [RCLike.inner_apply, div_eq_inv_mul] at h
  by_cases hEq : χ₁ = χ₁'
  · subst hEq
    simpa [Complex.star_def] using h
  · have hEq' : χ₁' ≠ χ₁ := Ne.symm hEq
    simpa [Complex.star_def, hEq, hEq'] using h

/-- **Character Transfer Matrix Unitarity**:
For any finite abelian group `G` and any unimodular phase `ψ : G → ℂ` (`∀ g, ‖ψ g‖ = 1`),
`U(χ₁, χ₂) = |G|⁻¹ ∑_{g ∈ G} ψ(g) χ₁(g) χ₂(g)` satisfies
`∑_{χ₂} U(χ₁, χ₂) * conj(U(χ₁', χ₂)) = δ_{χ₁, χ₁'}`. -/
theorem charTransferMatrix_unitary
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [DecidableEq (AddChar G ℂ)]
    (ψ : G → ℂ) (hψ : ∀ g : G, ‖ψ g‖ = 1) (χ₁ χ₁' : AddChar G ℂ) :
    ∑ χ₂ : AddChar G ℂ,
        charTransferMatrix ψ χ₁ χ₂ * star (charTransferMatrix ψ χ₁' χ₂) =
      if χ₁ = χ₁' then 1 else 0 := by
  have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold charTransferMatrix
  have hstar_card : star ((Fintype.card G : ℂ)⁻¹) = (Fintype.card G : ℂ)⁻¹ := by
    simp
  calc
    ∑ χ₂ : AddChar G ℂ,
        ((Fintype.card G : ℂ)⁻¹ * ∑ g₁ : G, ψ g₁ * χ₁ g₁ * χ₂ g₁) *
          star ((Fintype.card G : ℂ)⁻¹ * ∑ g₂ : G, ψ g₂ * χ₁' g₂ * χ₂ g₂)
      = ((Fintype.card G : ℂ)⁻¹ * (Fintype.card G : ℂ)⁻¹) *
          ∑ χ₂ : AddChar G ℂ, ∑ g₁ : G, ∑ g₂ : G,
            (ψ g₁ * star (ψ g₂)) * (χ₁ g₁ * star (χ₁' g₂)) * (χ₂ g₁ * star (χ₂ g₂)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun χ₂ _ => ?_
        rw [star_mul', hstar_card, star_sum]
        simp_rw [star_mul']
        calc
          (Fintype.card G : ℂ)⁻¹ * (∑ g₁ : G, ψ g₁ * χ₁ g₁ * χ₂ g₁) *
              ((Fintype.card G : ℂ)⁻¹ *
                ∑ g₂ : G, star (ψ g₂) * star (χ₁' g₂) * star (χ₂ g₂))
            = ((Fintype.card G : ℂ)⁻¹ * (Fintype.card G : ℂ)⁻¹) *
                ((∑ g₁ : G, ψ g₁ * χ₁ g₁ * χ₂ g₁) *
                  (∑ g₂ : G, star (ψ g₂) * star (χ₁' g₂) * star (χ₂ g₂))) := by ring
          _ = ((Fintype.card G : ℂ)⁻¹ * (Fintype.card G : ℂ)⁻¹) *
                ∑ g₁ : G, ∑ g₂ : G,
                  (ψ g₁ * χ₁ g₁ * χ₂ g₁) * (star (ψ g₂) * star (χ₁' g₂) * star (χ₂ g₂)) := by
                rw [Finset.sum_mul_sum]
          _ = ((Fintype.card G : ℂ)⁻¹ * (Fintype.card G : ℂ)⁻¹) *
                ∑ g₁ : G, ∑ g₂ : G,
                  (ψ g₁ * star (ψ g₂)) * (χ₁ g₁ * star (χ₁' g₂)) * (χ₂ g₁ * star (χ₂ g₂)) := by
                congr 1
                refine Finset.sum_congr rfl fun g₁ _ => ?_
                refine Finset.sum_congr rfl fun g₂ _ => ?_
                ring
    _ = ((Fintype.card G : ℂ)⁻¹ * (Fintype.card G : ℂ)⁻¹) *
          ∑ g₁ : G, ∑ g₂ : G,
            (ψ g₁ * star (ψ g₂)) * (χ₁ g₁ * star (χ₁' g₂)) *
              (∑ χ₂ : AddChar G ℂ, χ₂ (g₁ - g₂)) := by
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun g₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun g₂ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun χ₂ _ => ?_
        have hsub : χ₂ (g₁ - g₂) = χ₂ g₁ * star (χ₂ g₂) := by
          rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv,
            AddChar.inv_apply_eq_conj, Complex.star_def]
        rw [hsub]
    _ = ((Fintype.card G : ℂ)⁻¹ * (Fintype.card G : ℂ)⁻¹) *
          ∑ g₁ : G, (ψ g₁ * star (ψ g₁)) * (χ₁ g₁ * star (χ₁' g₁)) * (Fintype.card G : ℂ) := by
        congr 1
        refine Finset.sum_congr rfl fun g₁ _ => ?_
        have hsum_g₂ :
            ∑ g₂ : G,
              (ψ g₁ * star (ψ g₂)) * (χ₁ g₁ * star (χ₁' g₂)) *
                (∑ χ₂ : AddChar G ℂ, χ₂ (g₁ - g₂)) =
            (ψ g₁ * star (ψ g₁)) * (χ₁ g₁ * star (χ₁' g₁)) * (Fintype.card G : ℂ) := by
          trans ∑ g₂ : G,
            if g₂ = g₁ then
              (ψ g₁ * star (ψ g₂)) * (χ₁ g₁ * star (χ₁' g₂)) * (Fintype.card G : ℂ)
            else 0
          · refine Finset.sum_congr rfl fun g₂ _ => ?_
            rw [AddChar.sum_apply_eq_ite]
            by_cases hEq : g₂ = g₁
            · subst hEq; simp
            · have hne : g₁ - g₂ ≠ 0 := sub_ne_zero.mpr (Ne.symm hEq)
              simp [hEq, hne]
          · simp
        exact hsum_g₂
    _ = ((Fintype.card G : ℂ)⁻¹) * ∑ g₁ : G, χ₁ g₁ * star (χ₁' g₁) := by
        have hfactor :
            ∑ g₁ : G, (ψ g₁ * star (ψ g₁)) * (χ₁ g₁ * star (χ₁' g₁)) * (Fintype.card G : ℂ) =
              (Fintype.card G : ℂ) * ∑ g₁ : G, χ₁ g₁ * star (χ₁' g₁) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun g₁ _ => ?_
          rw [mul_star_eq_one_of_norm_eq_one (hψ g₁), one_mul, mul_comm]
        rw [hfactor]
        field_simp [hcard]
    _ = if χ₁ = χ₁' then 1 else 0 := addChar_sum_orthogonality χ₁ χ₁'

/-- **Exact `ℓ²` Isometry of `charTransferMatrix`**:
For any unimodular phase `ψ : G → ℂ` and any vector `v : AddChar G ℂ → ℂ`,
`∑_{χ₁} ‖∑_{χ₂} U(χ₁, χ₂) v(χ₂)‖² = ∑_{χ₂} ‖v(χ₂)‖²`. -/
theorem charTransferMatrix_preserves_l2_norm
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [DecidableEq (AddChar G ℂ)]
    (ψ : G → ℂ) (hψ : ∀ g : G, ‖ψ g‖ = 1) (v : AddChar G ℂ → ℂ) :
    ∑ χ₁ : AddChar G ℂ, ‖∑ χ₂ : AddChar G ℂ, charTransferMatrix ψ χ₁ χ₂ * v χ₂‖ ^ 2 =
      ∑ χ₂ : AddChar G ℂ, ‖v χ₂‖ ^ 2 := by
  apply Complex.ofReal_injective
  have hnorm : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = z * star z := fun z => by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  push_cast
  simp_rw [hnorm]
  calc
    ∑ χ₁ : AddChar G ℂ,
        (∑ χ₂ : AddChar G ℂ, charTransferMatrix ψ χ₁ χ₂ * v χ₂) *
          star (∑ χ₂' : AddChar G ℂ, charTransferMatrix ψ χ₁ χ₂' * v χ₂')
      = ∑ χ₁ : AddChar G ℂ, ∑ χ₂ : AddChar G ℂ, ∑ χ₂' : AddChar G ℂ,
          (v χ₂ * star (v χ₂')) *
            (charTransferMatrix ψ χ₂ χ₁ * star (charTransferMatrix ψ χ₂' χ₁)) := by
        refine Finset.sum_congr rfl fun χ₁ _ => ?_
        rw [star_sum, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun χ₂ _ => ?_
        refine Finset.sum_congr rfl fun χ₂' _ => ?_
        rw [star_mul', charTransferMatrix_symm ψ χ₁ χ₂, charTransferMatrix_symm ψ χ₁ χ₂']
        ring
    _ = ∑ χ₂ : AddChar G ℂ, ∑ χ₂' : AddChar G ℂ,
          (v χ₂ * star (v χ₂')) *
            (∑ χ₁ : AddChar G ℂ,
              charTransferMatrix ψ χ₂ χ₁ * star (charTransferMatrix ψ χ₂' χ₁)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun χ₂ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun χ₂' _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ χ₂ : AddChar G ℂ, ∑ χ₂' : AddChar G ℂ,
          if χ₂' = χ₂ then v χ₂ * star (v χ₂') else 0 := by
        refine Finset.sum_congr rfl fun χ₂ _ => ?_
        refine Finset.sum_congr rfl fun χ₂' _ => ?_
        rw [charTransferMatrix_unitary ψ hψ χ₂ χ₂']
        by_cases hEq : χ₂' = χ₂
        · subst hEq; simp
        · have hne : χ₂ ≠ χ₂' := Ne.symm hEq
          simp [hEq, hne]
    _ = ∑ χ₂ : AddChar G ℂ, v χ₂ * star (v χ₂) := by
        refine Finset.sum_congr rfl fun χ₂ _ => by simp

/-! ### Part 4: Four-Factor Sieve-Range Inaccessibility -/

/-- **Four-Factor Sieve-Range Inaccessibility**:
For any cutoff `b ≥ 1 / 8`, distribution level `θ ≤ 5 / 8`, and four real exponents
`b < w₁ ≤ w₂ ≤ w₃` with `w₁ + w₂ + w₃ + w₄ = 1`:
1. The half-level exponent `w₁ + w₂ + w₃ + w₄ / 2` strictly exceeds `5 / 8`.
2. The residual linear-sieve parameter `(θ - (w₁ + w₂ + w₃)) / w₃` is strictly less than `2`. -/
theorem four_factor_sieve_inaccessibility
    {b θ w₁ w₂ w₃ w₄ : ℝ}
    (hb : (1 : ℝ) / 8 ≤ b) (hθ : θ ≤ (5 : ℝ) / 8)
    (hw1 : b < w₁) (hw2 : w₁ ≤ w₂) (hw3 : w₂ ≤ w₃)
    (hsum : w₁ + w₂ + w₃ + w₄ = 1) :
    (5 : ℝ) / 8 < w₁ + w₂ + w₃ + w₄ / 2 ∧
      (θ - (w₁ + w₂ + w₃)) / w₃ < 2 := by
  have hw3_pos : 0 < w₃ := by linarith
  constructor
  · linarith
  · rw [div_lt_iff₀ hw3_pos]
    linarith

/-! ### Part 5: Measure–Error Scaling Tradeoff -/

/-- **Measure–Error Scaling Tradeoff**:
If `N * L^C * √μ ≤ ε * (N / L²)` with `N, L, ε > 0` and `μ ≥ 0`, then
`μ ≤ ε² / L^(2 * C + 4)`. -/
theorem measure_error_tradeoff
    {N L C μ ε : ℝ}
    (hN : 0 < N) (hL : 0 < L) (hμ : 0 ≤ μ) (_hε : 0 < ε)
    (hbound : N * L ^ C * Real.sqrt μ ≤ ε * (N / L ^ (2 : ℕ))) :
    μ ≤ ε ^ (2 : ℕ) / L ^ (2 * C + 4) := by
  have hLC_pos : 0 < L ^ C := Real.rpow_pos_of_pos hL C
  have hstep1 : L ^ C * Real.sqrt μ ≤ ε / L ^ (2 : ℕ) := by
    have h1 : N * (L ^ C * Real.sqrt μ) ≤ N * (ε / L ^ (2 : ℕ)) := by
      have hlhs : N * (L ^ C * Real.sqrt μ) = N * L ^ C * Real.sqrt μ := by ring
      have hrhs : N * (ε / L ^ (2 : ℕ)) = ε * (N / L ^ (2 : ℕ)) := by ring
      linarith
    exact le_of_mul_le_mul_left h1 hN
  have hstep2 : Real.sqrt μ ≤ ε / (L ^ (C + 2)) := by
    have hprod : L ^ (2 : ℕ) * L ^ C = L ^ (C + 2) := by
      rw [← Real.rpow_natCast L 2, ← Real.rpow_add hL]
      congr 1
      norm_num
      ring
    rw [← hprod, ← div_div]
    rw [le_div_iff₀ hLC_pos]
    simpa [mul_comm] using hstep1
  have hsq : (Real.sqrt μ) ^ (2 : ℕ) ≤ (ε / L ^ (C + 2)) ^ (2 : ℕ) := by
    exact pow_le_pow_left₀ (Real.sqrt_nonneg μ) hstep2 2
  have hden : (L ^ (C + 2)) ^ (2 : ℕ) = L ^ (2 * C + 4) := by
    rw [← Real.rpow_natCast (L ^ (C + 2)) 2, ← Real.rpow_mul hL.le]
    congr 1
    norm_num
    ring
  rw [Real.sq_sqrt hμ, div_pow, hden] at hsq
  exact hsq

/-- **Universal `L⁻⁴` Measure Collapse (`C ≥ 0`, `L ≥ 1`)**:
Under the tradeoff bound `N * L^C * √μ ≤ ε * (N / L²)` with `L ≥ 1` and `C ≥ 0`,
necessarily `μ ≤ ε² / L⁴`. -/
theorem measure_error_tradeoff_l4
    {N L C μ ε : ℝ}
    (hN : 0 < N) (hL1 : 1 ≤ L) (hC : 0 ≤ C) (hμ : 0 ≤ μ) (hε : 0 < ε)
    (hbound : N * L ^ C * Real.sqrt μ ≤ ε * (N / L ^ (2 : ℕ))) :
    μ ≤ ε ^ (2 : ℕ) / L ^ (4 : ℕ) := by
  have hL : 0 < L := by linarith
  have h1 := measure_error_tradeoff hN hL hμ hε hbound
  have hexp : (4 : ℝ) ≤ 2 * C + 4 := by linarith
  have hpow : L ^ (4 : ℕ) ≤ L ^ (2 * C + 4) := by
    rw [← Real.rpow_natCast L 4]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by simpa using hexp)
  have hL4_pos : 0 < L ^ (4 : ℕ) := pow_pos hL 4
  exact h1.trans (div_le_div_of_nonneg_left (sq_nonneg ε) hL4_pos hpow)

end GoldbachCircleToolkit.BipartiteParityAndUnitaryChar
