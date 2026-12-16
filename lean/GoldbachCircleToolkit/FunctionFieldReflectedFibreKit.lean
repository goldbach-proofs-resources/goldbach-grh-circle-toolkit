/- Copyright (c) 2026 Asaiuta. Released under Apache-2.0. -/
import GoldbachCircleToolkit.RoughPermutationMobiusKit
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pi
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-!
# Function-Field Reflected Least-Factor Fibres, Trace-Fixed Hyperplane Bijection, and Pointwise Zero-Loss Transfer

Pure-Mathlib algebraic infrastructure for the function-field rough-Möbius least-factor strip
problem over `Polynomial K` (for any field `K`, and finite cardinality over `[Fintype K]`):

1. `IsRoughPoly d B` and `IsLeastFactorFibre N S P`: roughness (`minDeg B > d`) and least-factor
   fibre membership `N - P = S * B` with `P` monic irreducible of degree `deg N - 1`, `B` monic
   squarefree rough.
2. `leastFactorFibre_unique_factor`: fibres for distinct monic irreducibles `S₁ ≠ S₂` (even of
   different degrees) are pairwise disjoint.
3. `not_leastFactorFibre_of_dvd`: if `S ∣ N` with `1 ≤ deg S < deg N - 1`, the fibre `F_S(N)`
   is empty.
4. `reflectedQuotientEquiv` and `traceFixedHyperplaneEquivVec`: exact bijections between the
   reflected congruence fibre `{P : Polynomial K // P.Monic ∧ P.natDegree = n - 1 ∧ S ∣ (N - P)}`,
   the trace-fixed quotient hyperplane
   `{B : Polynomial K // B.Monic ∧ B.natDegree = n - d ∧ B.coeff (n - d - 1) = N.coeff (n - 1) - S.coeff (d - 1) - 1}`,
   and `Fin (n - d - 1) → K`, yielding `card_reflected_fibre_domain` (`|K| ^ (n - d - 1)`).
5. `positivePartStripLoss_eq_zero_of_chebotarev_bound` and
   `positivePartStripLoss_eq_zero_of_dickman_chebotarev`: conditional pointwise vanishing
   `L_D(N) = 0` from uniform per-fibre square-root Chebotarev error bounds combined with the
   strict negative drift of `RoughPermutationMobiusKit`.

Pure Mathlib (`Lean 4.36.0`), zero `sorry`, standard axioms only.
-/

open Finset BigOperators Polynomial
open GoldbachCircleToolkit.RoughPermutationMobius

noncomputable section

namespace GoldbachCircleToolkit.FunctionFieldReflectedFibre

section AlgebraicFibres

variable {K : Type*} [Field K]

/-- A polynomial `B : Polynomial K` is `d`-rough if every irreducible factor of `B` has
degree strictly greater than `d`. -/
def IsRoughPoly (d : ℕ) (B : Polynomial K) : Prop :=
  ∀ q : Polynomial K, Irreducible q → q ∣ B → d < q.natDegree

/-- `P` belongs to the reflected rough least-factor fibre `F_S(N)` when `P` is monic
irreducible of degree `N.natDegree - 1` and `N - P = S * B` with `B` monic, squarefree,
and `S.natDegree`-rough. -/
def IsLeastFactorFibre (N S P : Polynomial K) : Prop :=
  P.Monic ∧ P.natDegree = N.natDegree - 1 ∧ Irreducible P ∧
    ∃ B : Polynomial K, B.Monic ∧ Squarefree B ∧ IsRoughPoly S.natDegree B ∧ N - P = S * B

/-- **Disjointness of reflected least-factor fibres.**
If `S₁` and `S₂` are monic irreducibles and `P` belongs to both `F_{S₁}(N)` and `F_{S₂}(N)`,
then `S₁ = S₂`. -/
theorem leastFactorFibre_unique_factor {N S₁ S₂ P : Polynomial K}
    (hS₁m : S₁.Monic) (hS₁i : Irreducible S₁)
    (hS₂m : S₂.Monic) (hS₂i : Irreducible S₂)
    (h₁ : IsLeastFactorFibre N S₁ P) (h₂ : IsLeastFactorFibre N S₂ P) :
    S₁ = S₂ := by
  obtain ⟨_, _, _, B₁, _, _, hrough₁, heq₁⟩ := h₁
  obtain ⟨_, _, _, B₂, _, _, hrough₂, heq₂⟩ := h₂
  have hprod : S₁ * B₁ = S₂ * B₂ := heq₁.symm.trans heq₂
  have hS₁_dvd : S₁ ∣ S₂ * B₂ := ⟨B₁, hprod.symm⟩
  have hS₂_dvd : S₂ ∣ S₁ * B₁ := ⟨B₂, hprod⟩
  have hS₁p : Prime S₁ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hS₁i
  have hS₂p : Prime S₂ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hS₂i
  rcases hS₁p.dvd_or_dvd hS₁_dvd with h12 | h1B
  · exact Polynomial.eq_of_monic_of_associated hS₁m hS₂m (hS₁i.associated_of_dvd hS₂i h12)
  · rcases hS₂p.dvd_or_dvd hS₂_dvd with h21 | h2B
    · exact (Polynomial.eq_of_monic_of_associated hS₂m hS₁m (hS₂i.associated_of_dvd hS₁i h21)).symm
    · have hlt1 := hrough₂ S₁ hS₁i h1B
      have hlt2 := hrough₁ S₂ hS₂i h2B
      omega

/-- **Vanishing on fibres dividing `N`.**
If `S` is irreducible with `S.natDegree < N.natDegree - 1` and `S ∣ N`, then `F_S(N)` is
empty: no polynomial `P` satisfies `IsLeastFactorFibre N S P`. -/
theorem not_leastFactorFibre_of_dvd {N S P : Polynomial K}
    (hSi : Irreducible S) (hSlt : S.natDegree < N.natDegree - 1)
    (hdvd : S ∣ N) :
    ¬ IsLeastFactorFibre N S P := by
  rintro ⟨_, hPdeg, hPi, B, _, _, _, heq⟩
  have hS_dvd_NP : S ∣ N - P := ⟨B, heq⟩
  have hS_dvd_P : S ∣ P := by
    have h : S ∣ N - (N - P) := dvd_sub hdvd hS_dvd_NP
    simpa using h
  obtain ⟨c, hc⟩ := hS_dvd_P
  have hcUnit : IsUnit c := (hPi.isUnit_or_isUnit hc).resolve_left hSi.not_isUnit
  obtain ⟨r, hr, rfl⟩ := Polynomial.isUnit_iff.mp hcUnit
  have hdeg : P.natDegree = S.natDegree := by
    rw [hc, Polynomial.natDegree_mul_C hr.ne_zero]
  omega

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial K) (j : ℕ) :
    (∑ i ∈ s, f i).coeff j = ∑ i ∈ s, (f i).coeff j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

/-! ### Trace-fixed hyperplane parametrization -/

private lemma coeff_mul_top_sub_one {S B : Polynomial K} {d k : ℕ}
    (hSm : S.Monic) (hSd : S.natDegree = d)
    (hBm : B.Monic) (hBk : B.natDegree = k)
    (hd : 1 ≤ d) (hk : 1 ≤ k) :
    (S * B).coeff (d + k - 1) = S.coeff (d - 1) + B.coeff (k - 1) := by
  rw [Polynomial.coeff_mul]
  have hpair : ∀ x ∈ Finset.antidiagonal (d + k - 1),
      x ≠ (d, k - 1) → x ≠ (d - 1, k) → S.coeff x.1 * B.coeff x.2 = 0 := by
    intro x hx hne1 hne2
    have hsum : x.1 + x.2 = d + k - 1 := Finset.mem_antidiagonal.mp hx
    by_cases hx1 : d < x.1
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := S) (by omega), zero_mul]
    · by_cases hx2 : k < x.2
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := B) (by omega), mul_zero]
      · exfalso
        have : x = (d, k - 1) ∨ x = (d - 1, k) := by
          rcases x with ⟨a, b⟩
          simp only [Prod.mk.injEq]
          omega
        rcases this with rfl | rfl <;> contradiction
  have hmem1 : (d, k - 1) ∈ Finset.antidiagonal (d + k - 1) :=
    Finset.mem_antidiagonal.mpr (by omega)
  have hmem2 : (d - 1, k) ∈ Finset.antidiagonal (d + k - 1) :=
    Finset.mem_antidiagonal.mpr (by omega)
  have hne : (d, k - 1) ≠ (d - 1, k) := by
    intro h
    have := congrArg Prod.fst h
    omega
  have hsub : ({(d, k - 1), (d - 1, k)} : Finset (ℕ × ℕ)) ⊆ Finset.antidiagonal (d + k - 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_pair hne]
    have hSd_c : S.coeff d = 1 := hSd ▸ hSm.coeff_natDegree
    have hBk_c : B.coeff k = 1 := hBk ▸ hBm.coeff_natDegree
    rw [hSd_c, hBk_c, one_mul, mul_one, add_comm]
  · intro x hx hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact hpair x hx hnot.1 hnot.2

/-- If `B` lies in the trace-fixed quotient hyperplane of `(N, S)`, then `N - S * B` is monic
of degree `n - 1` and satisfies `S ∣ N - (N - S * B)`. -/
theorem reflectedPoly_spec_of_traceFixed {N S B : Polynomial K} {n d : ℕ}
    (hNm : N.Monic) (hNd : N.natDegree = n)
    (hSm : S.Monic) (hSd : S.natDegree = d)
    (hd : 1 ≤ d) (hdn : d + 1 ≤ n)
    (hBm : B.Monic) (hBd : B.natDegree = n - d)
    (hBtr : B.coeff (n - d - 1) = N.coeff (n - 1) - S.coeff (d - 1) - 1) :
    (N - S * B).Monic ∧ (N - S * B).natDegree = n - 1 ∧ S ∣ (N - (N - S * B)) := by
  have hk : 1 ≤ n - d := by omega
  have hSBm : (S * B).Monic := hSm.mul hBm
  have hSBd : (S * B).natDegree = n := by
    rw [hSm.natDegree_mul hBm, hSd, hBd]; omega
  have hcn : (N - S * B).coeff n = 0 := by
    have hNc : N.coeff n = 1 := hNd ▸ hNm.coeff_natDegree
    have hSBc : (S * B).coeff n = 1 := hSBd ▸ hSBm.coeff_natDegree
    rw [Polynomial.coeff_sub, hNc, hSBc, sub_self]
  have hc_top : (N - S * B).coeff (n - 1) = 1 := by
    rw [Polynomial.coeff_sub]
    have hmul := coeff_mul_top_sub_one hSm hSd hBm hBd hd hk
    have hdk : d + (n - d) - 1 = n - 1 := by omega
    rw [hdk] at hmul
    rw [hmul, hBtr]
    ring
  have hle : (N - S * B).natDegree ≤ n - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rcases Nat.eq_or_lt_of_le (show n ≤ m by omega) with rfl | hgt
    · exact hcn
    · rw [Polynomial.coeff_sub,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), sub_zero]
  have hge : n - 1 ≤ (N - S * B).natDegree := by
    by_contra hlt
    push Not at hlt
    have := Polynomial.coeff_eq_zero_of_natDegree_lt hlt
    rw [hc_top] at this
    exact one_ne_zero this
  have hdeg : (N - S * B).natDegree = n - 1 := le_antisymm hle hge
  refine ⟨?_, hdeg, ⟨B, by ring⟩⟩
  show (N - S * B).leadingCoeff = 1
  rw [Polynomial.leadingCoeff, hdeg, hc_top]

/-- Conversely, if `P` is monic of degree `n - 1` and `N - P = S * B`, then `B` is monic of
degree `n - d` and satisfies the exact trace-fixing equation. -/
theorem traceFixed_of_reflectedPoly_spec {N S P B : Polynomial K} {n d : ℕ}
    (hNm : N.Monic) (hNd : N.natDegree = n)
    (hSm : S.Monic) (hSd : S.natDegree = d)
    (hd : 1 ≤ d) (hdn : d + 1 ≤ n)
    (hPm : P.Monic) (hPd : P.natDegree = n - 1)
    (heq : N - P = S * B) :
    B.Monic ∧ B.natDegree = n - d ∧
      B.coeff (n - d - 1) = N.coeff (n - 1) - S.coeff (d - 1) - 1 := by
  have hNP_m : (N - P).Monic := by
    have hlt : P.natDegree < N.natDegree := by omega
    exact hNm.sub_of_left (Polynomial.degree_lt_degree hlt)
  have hNP_d : (N - P).natDegree = n := by
    have hlt : P.natDegree < N.natDegree := by omega
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, hNd]
  have hBne : B ≠ 0 := by
    intro hB0
    rw [hB0, mul_zero] at heq
    have : (N - P).natDegree = 0 := by rw [heq]; simp
    omega
  have hBm : B.Monic := by
    have hlc : (S * B).leadingCoeff = 1 := by rw [← heq]; exact hNP_m.leadingCoeff
    rw [Polynomial.leadingCoeff_mul, hSm.leadingCoeff, one_mul] at hlc
    exact hlc
  have hBd : B.natDegree = n - d := by
    have hdeg := hSm.natDegree_mul hBm
    rw [← heq, hNP_d, hSd] at hdeg
    omega
  have hk : 1 ≤ n - d := by omega
  have hmul := coeff_mul_top_sub_one hSm hSd hBm hBd hd hk
  have hdk : d + (n - d) - 1 = n - 1 := by omega
  have hPc : P.coeff (n - 1) = 1 := hPd ▸ hPm.coeff_natDegree
  rw [hdk, ← heq, Polynomial.coeff_sub, hPc] at hmul
  refine ⟨hBm, hBd, ?_⟩
  linear_combination -hmul

/-- **Exact bijection between the trace-fixed quotient hyperplane and the reflected congruence
fibre `{P : Polynomial K // P.Monic ∧ P.natDegree = n - 1 ∧ S ∣ (N - P)}`.** -/
def reflectedQuotientEquiv {N S : Polynomial K} {n d : ℕ}
    (hNm : N.Monic) (hNd : N.natDegree = n)
    (hSm : S.Monic) (hSd : S.natDegree = d)
    (hd : 1 ≤ d) (hdn : d + 1 ≤ n) :
    { B : Polynomial K // B.Monic ∧ B.natDegree = n - d ∧
        B.coeff (n - d - 1) = N.coeff (n - 1) - S.coeff (d - 1) - 1 } ≃
      { P : Polynomial K // P.Monic ∧ P.natDegree = n - 1 ∧ S ∣ (N - P) } where
  toFun B :=
    ⟨N - S * B.1, reflectedPoly_spec_of_traceFixed hNm hNd hSm hSd hd hdn B.2.1 B.2.2.1 B.2.2.2⟩
  invFun P :=
    let B := Classical.choose P.2.2.2
    let hB := Classical.choose_spec P.2.2.2
    ⟨B, traceFixed_of_reflectedPoly_spec hNm hNd hSm hSd hd hdn P.2.1 P.2.2.1 hB⟩
  left_inv B := by
    ext : 1
    dsimp
    have hspec := Classical.choose_spec
      (reflectedPoly_spec_of_traceFixed hNm hNd hSm hSd hd hdn B.2.1 B.2.2.1 B.2.2.2).2.2
    have heq : S * Classical.choose
        (reflectedPoly_spec_of_traceFixed hNm hNd hSm hSd hd hdn B.2.1 B.2.2.1 B.2.2.2).2.2 =
        S * B.1 := by
      have : N - (N - S * B.1) = S * B.1 := by ring
      exact hspec.symm.trans this
    exact mul_left_cancel₀ hSm.ne_zero heq
  right_inv P := by
    ext : 1
    dsimp
    have hspec := Classical.choose_spec P.2.2.2
    rw [← hspec]
    ring

/-- **Affine-space parametrization of the trace-fixed polynomial hyperplane.**
For any `k ≥ 1` and `c₀ : K`, monic polynomials `B` of degree `k` with `[T^{k - 1}] B = c₀`
are in bijection with `Fin (k - 1) → K`. -/
def traceFixedHyperplaneEquivVec (k : ℕ) (hk : 1 ≤ k) (c₀ : K) :
    { B : Polynomial K // B.Monic ∧ B.natDegree = k ∧ B.coeff (k - 1) = c₀ } ≃
      (Fin (k - 1) → K) where
  toFun B i := B.1.coeff i.1
  invFun a :=
    let p : Polynomial K :=
      Polynomial.X ^ k + Polynomial.C c₀ * Polynomial.X ^ (k - 1) +
        ∑ i : Fin (k - 1), Polynomial.C (a i) * Polynomial.X ^ (i : ℕ)
    have hcoeff : ∀ j : ℕ, p.coeff j =
        if j = k then 1
        else if j = k - 1 then c₀
        else if hj : j < k - 1 then a ⟨j, hj⟩
        else 0 := by
      intro j
      simp only [p, Polynomial.coeff_add, Polynomial.coeff_X_pow, coeff_finset_sum,
        Polynomial.coeff_C_mul_X_pow]
      have hsum :
          (∑ i : Fin (k - 1), if j = (i : ℕ) then a i else 0) =
            if hj : j < k - 1 then a ⟨j, hj⟩ else 0 := by
        by_cases hj : j < k - 1
        · rw [dite_eq_left hj, Finset.sum_eq_single ⟨j, hj⟩]
          · simp
          · intro i _ hne
            have hne' : j ≠ (i : ℕ) := fun h => hne (Fin.ext h.symm)
            simp [hne']
          · intro h; exact (h (Finset.mem_univ _)).elim
        · rw [dite_eq_right hj]
          refine Finset.sum_eq_zero fun i _ => ?_
          have hne' : j ≠ (i : ℕ) := by omega
          simp [hne']
      rw [hsum]
      by_cases hjk : j = k
      · subst j
        have h1 : k ≠ k - 1 := by omega
        have h2 : ¬ k < k - 1 := by omega
        simp [h1, h2]
      · by_cases hjk1 : j = k - 1
        · subst j
          have h1 : k - 1 ≠ k := by omega
          simp [h1]
        · simp [hjk, hjk1]
    have hdeg : p.natDegree = k := by
      refine le_antisymm ?_ ?_
      · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro j hj
        rw [hcoeff j]
        have h1 : j ≠ k := by omega
        have h2 : j ≠ k - 1 := by omega
        have h3 : ¬ j < k - 1 := by omega
        simp [h1, h2, h3]
      · by_contra hlt
        push Not at hlt
        have h0 := Polynomial.coeff_eq_zero_of_natDegree_lt hlt
        rw [hcoeff k] at h0
        simp at h0
    have hmonic : p.Monic := by
      show p.leadingCoeff = 1
      rw [Polynomial.leadingCoeff, hdeg, hcoeff k]
      simp
    have htr : p.coeff (k - 1) = c₀ := by
      rw [hcoeff (k - 1)]
      have h1 : k - 1 ≠ k := by omega
      simp [h1]
    ⟨p, hmonic, hdeg, htr⟩
  left_inv B := by
    ext j
    dsimp
    simp only [Polynomial.coeff_X_pow, coeff_finset_sum,
      Polynomial.coeff_C_mul_X_pow]
    have hsum :
        (∑ i : Fin (k - 1), if j = (i : ℕ) then B.1.coeff i.1 else 0) =
          if j < k - 1 then B.1.coeff j else 0 := by
      by_cases hj : j < k - 1
      · rw [ite_eq_left hj, Finset.sum_eq_single ⟨j, hj⟩]
        · simp
        · intro i _ hne
          have hne' : j ≠ (i : ℕ) := fun h => hne (Fin.ext h.symm)
          simp [hne']
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [ite_eq_right hj]
        refine Finset.sum_eq_zero fun i _ => ?_
        have hne' : j ≠ (i : ℕ) := by omega
        simp [hne']
    rw [hsum]
    by_cases hjk : j = k
    · subst j
      have h1 : k ≠ k - 1 := by omega
      have h2 : ¬ k < k - 1 := by omega
      simp only [↓reduceIte, h1, h2, add_zero]
      exact (B.2.2.1 ▸ B.2.1.coeff_natDegree).symm
    · by_cases hjk1 : j = k - 1
      · subst j
        have h1 : k - 1 ≠ k := by omega
        have h2 : ¬ k - 1 < k - 1 := by omega
        simp only [h1, ↓reduceIte, h2, zero_add, add_zero]
        exact B.2.2.2.symm
      · by_cases hjlt : j < k - 1
        · simp [hjk, hjk1, hjlt]
        · have hgt : B.1.natDegree < j := by rw [B.2.2.1]; omega
          simp [hjk, hjk1, hjlt, Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
  right_inv a := by
    funext i
    dsimp
    simp only [Polynomial.coeff_X_pow, coeff_finset_sum,
      Polynomial.coeff_C_mul_X_pow]
    have h1 : (i : ℕ) ≠ k := by omega
    have h2 : (i : ℕ) ≠ k - 1 := by omega
    rw [ite_eq_right h1, ite_eq_right h2, zero_add, zero_add, Finset.sum_eq_single i]
    · simp
    · intro j _ hne
      have hne' : (i : ℕ) ≠ (j : ℕ) := fun h => hne (Fin.ext h.symm)
      simp [hne']
    · intro h; exact (h (Finset.mem_univ _)).elim

/-- **Exact cardinality of the reflected congruence fibre over a finite field `K`.**
For `N` monic of degree `n` and `S` monic of degree `d` (`1 ≤ d`, `d + 1 ≤ n`), there are
exactly `|K| ^ (n - d - 1)` monic degree-`(n - 1)` polynomials `P` with `S ∣ N - P`. -/
theorem card_reflected_fibre_domain [Fintype K] {N S : Polynomial K} {n d : ℕ}
    (hNm : N.Monic) (hNd : N.natDegree = n)
    (hSm : S.Monic) (hSd : S.natDegree = d)
    (hd : 1 ≤ d) (hdn : d + 1 ≤ n) :
    Nat.card { P : Polynomial K // P.Monic ∧ P.natDegree = n - 1 ∧ S ∣ (N - P) } =
      (Fintype.card K) ^ (n - d - 1) := by
  have e₁ := reflectedQuotientEquiv hNm hNd hSm hSd hd hdn
  have e₂ := traceFixedHyperplaneEquivVec (n - d) (by omega)
    (N.coeff (n - 1) - S.coeff (d - 1) - 1)
  rw [← Nat.card_congr e₁, Nat.card_congr e₂, Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_fin]

/-! ### Conditional pointwise vanishing of the positive-part strip loss -/

/-- **Pointwise vanishing of the positive-part strip loss from per-fibre square-root bounds.**
If every fibre `S ∣ N` has `fibreSum S = 0`, and every fibre `¬ S ∣ N` has negative drift
`-drift d * q ^ (n - d - 1)` plus square-root error `≤ C * q ^ (n - d - 1 - 1/2)` with
`C ^ 2 ≤ (drift d) ^ 2 * q`, then `∑ d ∈ D, ∑ S ∈ P_irred d, max 0 (fibreSum S) = 0`. -/
theorem positivePartStripLoss_eq_zero_of_chebotarev_bound
    (D : Finset ℕ) (P_irred : ℕ → Finset (Polynomial K))
    (N : Polynomial K) (fibreSum : Polynomial K → ℝ)
    (drift : ℕ → ℝ) (q n : ℕ) (C : ℝ)
    (hq : (1 : ℝ) ≤ (q : ℝ))
    (hdvd_zero : ∀ d ∈ D, ∀ S ∈ P_irred d, S ∣ N → fibreSum S = 0)
    (hcheb : ∀ d ∈ D, ∀ S ∈ P_irred d, ¬ S ∣ N →
      |fibreSum S - (-(drift d) * (q : ℝ) ^ (n - d - 1))| ≤
        C * (q : ℝ) ^ ((n - d - 1 : ℕ) : ℝ) / Real.sqrt (q : ℝ))
    (hlarge : ∀ d ∈ D, C ≤ drift d * Real.sqrt (q : ℝ)) :
    (∑ d ∈ D, ∑ S ∈ P_irred d, max (0 : ℝ) (fibreSum S)) = 0 := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by linarith
  have hsqpos : (0 : ℝ) < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr hqpos
  refine Finset.sum_eq_zero fun d hd => Finset.sum_eq_zero fun S hS => ?_
  by_cases hSN : S ∣ N
  · rw [hdvd_zero d hd S hS hSN, max_self]
  · have hbound := (abs_le.mp (hcheb d hd S hS hSN)).2
    have hpow : (q : ℝ) ^ ((n - d - 1 : ℕ) : ℝ) = (q : ℝ) ^ (n - d - 1) :=
      Real.rpow_natCast (q : ℝ) (n - d - 1)
    rw [hpow] at hbound
    have hCdiv : C / Real.sqrt (q : ℝ) ≤ drift d := (div_le_iff₀ hsqpos).mpr (hlarge d hd)
    have hpow_nn : 0 ≤ (q : ℝ) ^ (n - d - 1) := by positivity
    have hle0 : fibreSum S ≤ 0 := by
      have h1 : C * (q : ℝ) ^ (n - d - 1) / Real.sqrt (q : ℝ) ≤ drift d * (q : ℝ) ^ (n - d - 1) := by
        rw [mul_div_right_comm]
        exact mul_le_mul_of_nonneg_right hCdiv hpow_nn
      linarith
    exact max_eq_left hle0

/-- **Instantiation with the exact discrete Dickman per-fibre drift.**
For any strip `D` in the half-degree range (`1 ≤ d` and `2 * d + 1 ≤ n`), plugging in the
strictly positive drift `e_{n - 2d - 1}(d) / ((n - 1) * (n - d))` from
`RoughPermutationMobiusKit` yields pointwise vanishing `L_D(N) = 0` once
`C ≤ (e_{n - 2d - 1}(d) / ((n - 1) * (n - d))) * √q` for all `d ∈ D`. -/
theorem positivePartStripLoss_eq_zero_of_dickman_chebotarev
    (D : Finset ℕ) (P_irred : ℕ → Finset (Polynomial K))
    (N : Polynomial K) (fibreSum : Polynomial K → ℝ)
    (q n : ℕ) (C : ℝ)
    (hq : (1 : ℝ) ≤ (q : ℝ))
    (hD : ∀ d ∈ D, 1 ≤ d ∧ 2 * d + 1 ≤ n)
    (hdvd_zero : ∀ d ∈ D, ∀ S ∈ P_irred d, S ∣ N → fibreSum S = 0)
    (hcheb : ∀ d ∈ D, ∀ S ∈ P_irred d, ¬ S ∣ N →
      |fibreSum S - (roughMobiusDensity d (n - d) / ((n - 1 : ℕ) : ℝ)) * (q : ℝ) ^ (n - d - 1)| ≤
        C * (q : ℝ) ^ ((n - d - 1 : ℕ) : ℝ) / Real.sqrt (q : ℝ))
    (hlarge : ∀ d ∈ D,
      C ≤ (discreteDickman d (n - 2 * d - 1) /
        (((n - 1 : ℕ) : ℝ) * ((n - d : ℕ) : ℝ))) * Real.sqrt (q : ℝ)) :
    (∑ d ∈ D, ∑ S ∈ P_irred d, max (0 : ℝ) (fibreSum S)) = 0 := by
  let drift : ℕ → ℝ := fun d =>
    discreteDickman d (n - 2 * d - 1) / (((n - 1 : ℕ) : ℝ) * ((n - d : ℕ) : ℝ))
  refine positivePartStripLoss_eq_zero_of_chebotarev_bound D P_irred N fibreSum drift q n C
    hq hdvd_zero ?_ hlarge
  intro d hd S hS hSN
  obtain ⟨hd1, h2d⟩ := hD d hd
  have hrough := roughMobiusDensity_eq_neg_discreteDickman_div d (n - d) hd1 (by omega)
  have hidx : n - d - d - 1 = n - 2 * d - 1 := by omega
  rw [hidx] at hrough
  have hident :
      roughMobiusDensity d (n - d) / ((n - 1 : ℕ) : ℝ) = -(drift d) := by
    dsimp [drift]
    rw [hrough, neg_div, neg_div, div_div, mul_comm ((n - d : ℕ) : ℝ)]
  have h := hcheb d hd S hS hSN
  rwa [hident] at h

end AlgebraicFibres

end GoldbachCircleToolkit.FunctionFieldReflectedFibre
