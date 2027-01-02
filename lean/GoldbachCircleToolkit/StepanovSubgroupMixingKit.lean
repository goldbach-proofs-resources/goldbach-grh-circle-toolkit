import GoldbachCircleToolkit.OddModulusDoublingMixingKit
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Combinatorics.Additive.Energy
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Coprime.Basic

/-!
# Stepanov-Wronskian Subgroup Mixing and Prime-Density-1 Doubling Spectral Gap

This module proves, unconditionally from pure Mathlib and `OddModulusDoublingMixingKit`:

1. **Polynomial Wronskian nonvanishing in characteristic `p`** (`wronskian_ne_zero_of_linearIndependent`):
   any linearly independent family of polynomials over `ZMod p` of degree `< p` has nonzero
   ordinary Wronskian determinant.
2. **Heath-Brown-Konyagin / Stepanov auxiliary polynomial nonvanishing** (`hbkPoly_ne_zero`):
   linear combinations of `X ^ (a + b * r) * (1 - X) ^ (c * r)` (`a < A`, `b + c < M`) are
   nonzero whenever `4 <= M`, `M ^ 3 <= r`, `A = r / M`, and `r ^ 4 < p ^ 3`.
3. **Stepanov / Garcia-Voloch subgroup shift intersection bound** (`stepanov_subgroup_shift_bound`):
   for every prime `p`, multiplicative subgroup `H <= (ZMod p)ˣ` with `r = |H|` satisfying
   `r ^ 4 < p ^ 3`, and every nonzero shift `t : ZMod p`,
   `|{x in H : x - t in H}| ^ 3 <= 216 * r ^ 2` (i.e. `<= 6 * r ^ (2 / 3)`).
4. **Additive energy and sumset growth** (`subgroup_additiveEnergy_le`, `subgroup_sumset_growth`):
   `addEnergy H <= r ^ 2 + 6 * r ^ (8 / 3) <= 7 * r ^ (8 / 3)` and `|H + H| >= r ^ (4 / 3) / 7`.
5. **Unified sub-square-root subgroup exponential sum bound** (`subgroup_dft_fourth_moment_stepanov`):
   for EVERY prime `p`, EVERY subgroup `H <= (ZMod p)ˣ` (no upper restriction on `|H|`), and
   EVERY nonzero frequency `ξ : ZMod p`,
   `(|zmodDFT H ξ| / |H|) ^ 4 <= 7 * p / |H| ^ (7 / 3)`,
   breaking the `sqrt p` Gauss-Parseval barrier down to `|H| > p ^ (3 / 7)`.
6. **Unconditional prime-density-1 polynomial doubling spectral gap**
   (`small_order_primes_density_zero_bound`, `almost_all_primes_doubling_spectral_gap`):
   for every `X >= 16`, every prime `p in [3, X]` outside at most `2 * X ^ (9 / 10)` exceptions
   satisfies `ord_p(2) > p ^ (9 / 20)` and has uniform doubling spectral bound
   `|dyadicMultiplier (ord_p 2) ξ| <= 2 * p ^ (-1 / 80)` and polynomial shift-arc contraction
   for every doubling-invariant set `S : Finset (ZMod p)`.
-/

noncomputable section

open scoped BigOperators Pointwise
open Finset Polynomial Matrix
open GoldbachCircleToolkit.OddModulusDoublingMixing

namespace GoldbachCircleToolkit.StepanovSubgroupMixing

/-! ### Section 1: Polynomial Wronskian and Characteristic-p Nonvanishing -/

/-- Ordinary polynomial Wronskian determinant of `f : Fin n -> K[X]`. -/
def wronskian {K : Type*} [CommRing K] {n : ℕ} (f : Fin n → K[X]) : K[X] :=
  (Matrix.of fun (j i : Fin n) => (derivative^[j.val] (f i))).det

private lemma iterate_derivative_C_mul {K : Type*} [CommRing K] (k : ℕ) (c : K) (P : K[X]) :
    derivative^[k] (C c * P) = C c * derivative^[k] P := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, derivative_C_mul, Function.iterate_succ_apply']

private lemma iterate_derivative_sum {K : Type*} [CommRing K] {ι : Type*} (k : ℕ)
    (s : Finset ι) (g : ι → K[X]) :
    derivative^[k] (∑ i ∈ s, g i) = ∑ i ∈ s, derivative^[k] (g i) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    simp only [Function.iterate_succ_apply']

private lemma iterate_derivative_add {K : Type*} [CommRing K] (k : ℕ) (P Q : K[X]) :
    derivative^[k] (P + Q) = derivative^[k] P + derivative^[k] Q := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, derivative_add, Function.iterate_succ_apply',
      Function.iterate_succ_apply']

/-- Right column linear combination scales the Wronskian by `C (det A)`. -/
theorem wronskian_mul_matrix {K : Type*} [CommRing K] {n : ℕ}
    (f : Fin n → K[X]) (A : Matrix (Fin n) (Fin n) K) :
    wronskian (fun j => ∑ i, C (A i j) * f i) = C A.det * wronskian f := by
  unfold wronskian
  have hmat :
      Matrix.of (fun (k j : Fin n) => derivative^[k.val] (∑ i, C (A i j) * f i)) =
      (Matrix.of fun (k i : Fin n) => derivative^[k.val] (f i)) * A.map C := by
    apply Matrix.ext
    intro k j
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.map_apply]
    have hs : derivative^[k.val] (∑ i : Fin n, C (A i j) * f i) =
        ∑ i : Fin n, derivative^[k.val] (C (A i j) * f i) :=
      iterate_derivative_sum k.val Finset.univ (fun i => C (A i j) * f i)
    rw [hs]
    simp_rw [iterate_derivative_C_mul]
    exact Finset.sum_congr rfl fun i _ => mul_comm (C (A i j)) (derivative^[k.val] (f i))
  have hdet : (A.map C).det = C A.det := (RingHom.map_det C A).symm
  rw [hmat, Matrix.det_mul, hdet, mul_comm]

private lemma det_neg_one_col_matrix {K : Type*} [CommRing K] {n : ℕ} (j₀ : Fin n) :
    (Matrix.of fun (i j : Fin n) =>
      if j = j₀ then (-1 : K) else if i = j then 1 else 0).det = -1 := by
  let B : Matrix (Fin n) (Fin n) K :=
    Matrix.of fun i j => if j = j₀ then (-1 : K) else if i = j then 1 else 0
  have hn : 0 < n := Fin.pos j₀
  let z : Fin n := ⟨0, hn⟩
  let e : Fin n ≃ Fin n := Equiv.swap z j₀
  have hre : B.det = (B.submatrix e e).det := (Matrix.det_reindex_self e B).symm
  rw [hre]
  have hlow : (B.submatrix e e).IsLowerTriangular := by
    intro i j hij
    simp only [Matrix.submatrix_apply, B, Matrix.of_apply]
    have hij_lt : i < j := hij
    have hj0 : e j ≠ j₀ := by
      intro heq
      have hje : j = z := by
        apply e.injective
        simpa [e] using heq
      have : j.val = 0 := congrArg Fin.val hje
      have : i.val < j.val := hij_lt
      omega
    have hij_ne : e i ≠ e j := fun h => (ne_of_lt hij_lt) (e.injective h)
    rw [ite_eq_right (fun h => False.elim (hj0 h)), ite_eq_right (fun h => False.elim (hij_ne h))]
  rw [Matrix.det_of_isLowerTriangular _ hlow]
  have hprod : ∏ i : Fin n, (B.submatrix e e) i i = (B.submatrix e e) z z := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i => (B.submatrix e e) i i) (Finset.mem_univ z)]
    have hrest : ∏ i ∈ Finset.univ.erase z, (B.submatrix e e) i i = 1 := by
      apply Finset.prod_eq_one
      intro i hi
      have hiz : i ≠ z := (Finset.mem_erase.mp hi).1
      have hene : e i ≠ j₀ := by
        intro heq
        apply hiz
        apply e.injective
        simpa [e] using heq
      simp [B, hene]
    rw [hrest, mul_one]
  rw [hprod]
  simp [B, e]

/-- If `∑ i, f i = 0`, omitting any single index yields the same Wronskian up to sign. -/
theorem wronskian_sum_zero_swap {K : Type*} [CommRing K] {n : ℕ}
    {f : Fin (n + 1) → K[X]} (hsum : ∑ i : Fin (n + 1), f i = 0) (a b : Fin (n + 1)) :
    ∃ ε : K, (ε = 1 ∨ ε = -1) ∧
      wronskian (f ∘ b.succAbove) = C ε * wronskian (f ∘ a.succAbove) := by
  by_cases hab : a = b
  · subst hab
    exact ⟨1, Or.inl rfl, by simp⟩
  have hb_mem : ∃ j₀ : Fin n, a.succAbove j₀ = b := by
    rcases Fin.exists_succAbove_eq (Ne.symm hab) with ⟨j₀, hj₀⟩
    exact ⟨j₀, hj₀⟩
  rcases hb_mem with ⟨j₀, hj₀⟩
  let g : Fin n → K[X] := fun j => if j = j₀ then f a else f (a.succAbove j)
  have hg_eq : ∀ j : Fin n, g j = ∑ i : Fin n,
      C (if j = j₀ then (-1 : K) else if i = j then 1 else 0) * f (a.succAbove i) := by
    intro j
    by_cases hj : j = j₀
    · subst hj
      simp only [g, ↓reduceIte, map_neg, map_one, neg_mul, one_mul, Finset.sum_neg_distrib]
      have hsplit : f a + ∑ i : Fin n, f (a.succAbove i) = 0 := by
        rw [← Fin.sum_univ_succAbove f a]
        exact hsum
      exact eq_neg_of_add_eq_zero_left hsplit
    · simp only [g, hj, ↓reduceIte]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        simp [hij]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ j))
  have hwg : wronskian g = C (-1 : K) * wronskian (f ∘ a.succAbove) := by
    have hfun : g = fun j => ∑ i : Fin n,
        C (if j = j₀ then (-1 : K) else if i = j then 1 else 0) * (f ∘ a.succAbove) i :=
      funext hg_eq
    rw [hfun]
    have hmul := wronskian_mul_matrix (f ∘ a.succAbove)
      (Matrix.of fun i j => if j = j₀ then (-1 : K) else if i = j then 1 else 0)
    rw [det_neg_one_col_matrix j₀] at hmul
    exact hmul
  -- Now relate `f ∘ b.succAbove` to `g` by a permutation of `Fin n`.
  have hbij : ∀ k : Fin n, ∃! j : Fin n,
      (if j = j₀ then a else a.succAbove j) = b.succAbove k := by
    intro k
    have hne_b : b.succAbove k ≠ b := Fin.succAbove_ne b k
    by_cases hka : b.succAbove k = a
    · refine ⟨j₀, by simp [hka], ?_⟩
      intro j hj
      by_cases hjj : j = j₀
      · exact hjj
      · simp only [hjj, ↓reduceIte] at hj
        exact False.elim ((Fin.succAbove_ne a j) (hj.trans hka))
    · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hka
      have hjj : j ≠ j₀ := by
        intro heq
        subst heq
        exact hne_b (hj.symm.trans hj₀)
      refine ⟨j, by simp [hjj, hj], ?_⟩
      intro j' hj'
      by_cases hj'0 : j' = j₀
      · simp only [hj'0, ↓reduceIte] at hj'
        exact False.elim (hka hj'.symm)
      · simp only [hj'0, ↓reduceIte] at hj'
        exact Fin.succAbove_right_injective (hj'.trans hj.symm)
  let σfun : Fin n → Fin n := fun k => (hbij k).choose
  have hσspec : ∀ k : Fin n, (if σfun k = j₀ then a else a.succAbove (σfun k)) = b.succAbove k :=
    fun k => (hbij k).choose_spec.1
  have hσinj : Function.Injective σfun := by
    intro k₁ k₂ h
    have h1 := hσspec k₁
    have h2 := hσspec k₂
    rw [h] at h1
    exact Fin.succAbove_right_injective (h1.symm.trans h2)
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective σfun (Finite.injective_iff_bijective.mp hσinj)
  have hfb : f ∘ b.succAbove = fun k => g (σ k) := by
    ext k
    simp only [Function.comp_apply, g, σ, Equiv.ofBijective_apply]
    have hsp := hσspec k
    split_ifs at hsp ⊢ <;> rw [hsp]
  have hperm : wronskian (fun k => g (σ k)) = C (Equiv.Perm.sign σ : K) * wronskian g := by
    let P : Matrix (Fin n) (Fin n) K := Matrix.of fun i k => if i = σ k then 1 else 0
    have hgσ : (fun k => g (σ k)) = fun k => ∑ i : Fin n, C (P i k) * g i := by
      ext k
      simp only [P, Matrix.of_apply]
      rw [Finset.sum_eq_single (σ k)]
      · simp
      · intro i _ hi
        simp [hi]
      · intro hm
        exact False.elim (hm (Finset.mem_univ _))
    rw [hgσ, wronskian_mul_matrix]
    have hPdet : P.det = (Equiv.Perm.sign σ : K) := by
      have hPeq : P = (σ.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) K)ᵀ := by
        ext i k
        simp [P, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm]
      rw [hPeq, Matrix.det_transpose, Matrix.det_permutation]
    rw [hPdet]
  rw [hfb, hperm, hwg, ← mul_assoc, ← map_mul]
  refine ⟨(Equiv.Perm.sign σ : K) * (-1 : K), ?_, rfl⟩
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · right
    rw [hs]
    simp
  · left
    rw [hs]
    simp

/-- Reduce a linearly independent polynomial family by unimodular column ops to distinct degrees. -/
theorem exists_inj_natDegree_basis {K : Type*} [Field K] {n p : ℕ}
    (f : Fin n → K[X]) (hli : LinearIndependent K f) (hdeg : ∀ i, (f i).natDegree < p) :
    ∃ (A : Matrix (Fin n) (Fin n) K) (g : Fin n → K[X]),
      A.det ≠ 0 ∧
      (∀ j, g j = ∑ i, C (A i j) * f i) ∧
      (∀ j, g j ≠ 0) ∧
      (∀ j, (g j).natDegree < p) ∧
      Function.Injective (fun j => (g j).natDegree) := by
  suffices h : ∀ D : ℕ, ∀ f : Fin n → K[X],
      LinearIndependent K f → (∀ i, (f i).natDegree < p) →
      ∑ i : Fin n, (f i).natDegree ≤ D →
      ∃ (A : Matrix (Fin n) (Fin n) K) (g : Fin n → K[X]),
        A.det ≠ 0 ∧
        (∀ j, g j = ∑ i, C (A i j) * f i) ∧
        (∀ j, g j ≠ 0) ∧
        (∀ j, (g j).natDegree < p) ∧
        Function.Injective (fun j => (g j).natDegree) by
    exact h (∑ i : Fin n, (f i).natDegree) f hli hdeg le_rfl
  intro D
  induction D using Nat.strong_induction_on with
  | ind D ih =>
    intro f hli hdeg hsum
    have hne : ∀ i, f i ≠ 0 := fun i => hli.ne_zero i
    by_cases hinj : Function.Injective (fun i => (f i).natDegree)
    · refine ⟨1, f, by simp, ?_, hne, hdeg, hinj⟩
      intro j
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        simp [Matrix.one_apply_ne hij]
      · intro hm
        exact False.elim (hm (Finset.mem_univ j))
    · have hex : ∃ i j : Fin n, i ≠ j ∧ (f i).natDegree = (f j).natDegree := by
        by_contra hno
        push Not at hno
        apply hinj
        intro i j hij
        by_contra hne_ij
        exact hno i j hne_ij hij
      rcases hex with ⟨i₀, j₀, hij, hdegeq⟩
      let c : K := -((f i₀).leadingCoeff / (f j₀).leadingCoeff)
      let f' : Fin n → K[X] := fun k => if k = i₀ then f i₀ + C c * f j₀ else f k
      let E : Matrix (Fin n) (Fin n) K :=
        Matrix.of fun r s => (if r = s then (1 : K) else 0) + (if r = j₀ ∧ s = i₀ then c else 0)
      have hEdet : E.det = 1 := by
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · have hlow : E.IsLowerTriangular := by
            intro r s hrs
            have hrs_lt : r < s := hrs
            simp only [E, Matrix.of_apply]
            have h1 : r ≠ s := ne_of_lt hrs_lt
            have h2 : ¬ (r = j₀ ∧ s = i₀) := by
              rintro ⟨rfl, rfl⟩
              exact not_lt.mpr hlt.le hrs_lt
            simp [h1, h2]
          rw [Matrix.det_of_isLowerTriangular _ hlow]
          apply Finset.prod_eq_one
          intro r _
          simp only [E, Matrix.of_apply, ↓reduceIte]
          have : ¬ (r = j₀ ∧ r = i₀) := by rintro ⟨rfl, he⟩; exact hij he.symm
          simp [this]
        · have hup : E.IsUpperTriangular := by
            intro r s hrs
            have hrs_gt : s < r := hrs
            simp only [E, Matrix.of_apply]
            have h1 : r ≠ s := ne_of_gt hrs_gt
            have h2 : ¬ (r = j₀ ∧ s = i₀) := by
              rintro ⟨rfl, rfl⟩
              exact not_lt.mpr hgt.le hrs_gt
            simp [h1, h2]
          rw [Matrix.det_of_isUpperTriangular hup]
          apply Finset.prod_eq_one
          intro r _
          simp only [E, Matrix.of_apply, ↓reduceIte]
          have : ¬ (r = j₀ ∧ r = i₀) := by rintro ⟨rfl, he⟩; exact hij he.symm
          simp [this]
      have hf'_eq : ∀ k : Fin n, f' k = ∑ r : Fin n, C (E r k) * f r := by
        intro k
        by_cases hk : k = i₀
        · rw [hk]
          have hpair : ∑ r : Fin n, C (E r i₀) * f r =
              C (E i₀ i₀) * f i₀ + C (E j₀ i₀) * f j₀ := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
            rw [← Finset.add_sum_erase (Finset.univ.erase i₀) _
              (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j₀⟩)]
            have hzero : ∑ r ∈ (Finset.univ.erase i₀).erase j₀, C (E r i₀) * f r = 0 := by
              apply Finset.sum_eq_zero
              intro r hr
              have hrj : r ≠ j₀ := (Finset.mem_erase.mp hr).1
              have hri : r ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
              simp [E, hri, hrj]
            rw [hzero, add_zero]
          rw [hpair]
          simp [f', E, hij, Ne.symm hij]
        · rw [Finset.sum_eq_single k]
          · simp [f', E, hk]
          · intro r _ hrk
            simp [E, hrk, hk]
          · intro hm
            exact False.elim (hm (Finset.mem_univ k))
      have hf'_li : LinearIndependent K f' := by
        rw [Fintype.linearIndependent_iff] at hli ⊢
        intro g hg
        have hg' : ∑ r : Fin n, (∑ k : Fin n, E r k * g k) • f r = 0 := by
          have hstep : ∑ k : Fin n, g k • f' k =
              ∑ r : Fin n, (∑ k : Fin n, E r k * g k) • f r := by
            simp_rw [hf'_eq, Finset.smul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.sum_smul]
            refine Finset.sum_congr rfl fun k _ => ?_
            simp only [Polynomial.smul_eq_C_mul, map_mul]
            ring
          rw [← hstep]
          exact hg
        have hzero : ∀ r : Fin n, ∑ k : Fin n, E r k * g k = 0 := hli _ hg'
        have hmulvec : E.mulVec g = 0 := funext hzero
        have hunit : IsUnit E.det := by rw [hEdet]; exact isUnit_one
        have hinv : g = 0 := by
          have h1 := congrArg (E⁻¹.mulVec) hmulvec
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul E hunit, Matrix.one_mulVec,
            Matrix.mulVec_zero] at h1
          exact h1
        intro k
        exact congrFun hinv k
      have hf'_i0_ne : f' i₀ ≠ 0 := hf'_li.ne_zero i₀
      have hdeg_lt : (f' i₀).natDegree < (f i₀).natDegree := by
        have hdj_pos : 0 < (f i₀).natDegree := by
          by_contra h0
          have hd0 : (f i₀).natDegree = 0 := by omega
          have hd0' : (f j₀).natDegree = 0 := hdegeq.symm.trans hd0
          have hfi : f i₀ = C ((f i₀).leadingCoeff) := by
            rw [Polynomial.leadingCoeff, hd0]
            exact Polynomial.eq_C_of_natDegree_eq_zero hd0
          have hfj : f j₀ = C ((f j₀).leadingCoeff) := by
            rw [Polynomial.leadingCoeff, hd0']
            exact Polynomial.eq_C_of_natDegree_eq_zero hd0'
          have hlcj : (f j₀).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (hne j₀)
          have hzero : f' i₀ = 0 := by
            simp only [f', ↓reduceIte]
            rw [hfi, hfj, ← map_mul, ← map_add]
            have : (f i₀).leadingCoeff + c * (f j₀).leadingCoeff = 0 := by
              dsimp [c]
              field_simp [hlcj]
              ring
            rw [this, map_zero]
          exact hf'_i0_ne hzero
        have hle : (f' i₀).natDegree ≤ (f i₀).natDegree := by
          simp only [f', ↓reduceIte]
          refine (Polynomial.natDegree_add_le _ _).trans (max_le le_rfl ?_)
          exact (Polynomial.natDegree_C_mul_le _ _).trans hdegeq.ge
        have hne_deg : (f' i₀).natDegree ≠ (f i₀).natDegree := by
          intro heq
          have hcoeff : (f' i₀).coeff (f i₀).natDegree = 0 := by
            simp only [f', ↓reduceIte, Polynomial.coeff_add, Polynomial.coeff_C_mul]
            rw [show (f j₀).coeff (f i₀).natDegree = (f j₀).leadingCoeff by
              rw [hdegeq, Polynomial.leadingCoeff]]
            rw [show (f i₀).coeff (f i₀).natDegree = (f i₀).leadingCoeff from rfl]
            have hlcj : (f j₀).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (hne j₀)
            dsimp [c]
            field_simp [hlcj]
            ring
          have hlc_ne : (f' i₀).coeff (f' i₀).natDegree ≠ 0 :=
            Polynomial.leadingCoeff_ne_zero.mpr hf'_i0_ne
          rw [heq] at hlc_ne
          exact hlc_ne hcoeff
        omega
      have hdeg' : ∀ k, (f' k).natDegree < p := by
        intro k
        by_cases hk : k = i₀
        · rw [hk]; exact lt_trans hdeg_lt (hdeg i₀)
        · simp only [f', hk, ↓reduceIte]; exact hdeg k
      have hsum_lt : ∑ k : Fin n, (f' k).natDegree < ∑ k : Fin n, (f k).natDegree := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
          ← Finset.add_sum_erase Finset.univ (fun k => (f k).natDegree) (Finset.mem_univ i₀)]
        have heq_rest : ∑ k ∈ Finset.univ.erase i₀, (f' k).natDegree =
            ∑ k ∈ Finset.univ.erase i₀, (f k).natDegree := by
          refine Finset.sum_congr rfl fun k hk => ?_
          simp only [f', (Finset.mem_erase.mp hk).1, ↓reduceIte]
        rw [heq_rest]
        omega
      obtain ⟨A', g, hA'det, hg_eq, hg_ne, hg_deg, hg_inj⟩ :=
        ih (∑ k : Fin n, (f' k).natDegree) (lt_of_lt_of_le hsum_lt hsum) f' hf'_li hdeg' le_rfl
      refine ⟨E * A', g, ?_, ?_, hg_ne, hg_deg, hg_inj⟩
      · rw [Matrix.det_mul, hEdet, one_mul]
        exact hA'det
      · intro j
        rw [hg_eq j]
        simp_rw [hf'_eq, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring

/-- Monic falling-factorial polynomial `∏_{k < j} (X - k)`. -/
def fallingPoly (K : Type*) [CommRing K] (j : ℕ) : K[X] :=
  ∏ k ∈ Finset.range j, (X - C (k : K))

private lemma fallingPoly_monic (K : Type*) [CommRing K] (j : ℕ) :
    (fallingPoly K j).Monic :=
  Polynomial.monic_prod_of_monic _ _ (fun k _ => Polynomial.monic_X_sub_C (k : K))

private lemma natDegree_fallingPoly (K : Type*) [CommRing K] [Nontrivial K] (j : ℕ) :
    (fallingPoly K j).natDegree = j := by
  unfold fallingPoly
  have h := Polynomial.natDegree_prod_of_monic (Finset.range j) (fun k : ℕ => X - C (k : K))
    (fun k _ => Polynomial.monic_X_sub_C (k : K))
  simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul,
    mul_one] at h
  exact h

private lemma eval_fallingPoly_natCast {K : Type*} [CommRing K] (j m : ℕ) :
    (fallingPoly K j).eval (m : K) = ((m.descFactorial j : ℕ) : K) := by
  induction j with
  | zero => simp [fallingPoly]
  | succ j ih =>
    unfold fallingPoly at ih ⊢
    rw [Finset.prod_range_succ, Polynomial.eval_mul, ih, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, Nat.descFactorial_succ, Nat.cast_mul]
    by_cases hmj : j ≤ m
    · rw [Nat.cast_sub hmj, mul_comm]
    · have hlt : m < j := Nat.lt_of_not_ge hmj
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt, Nat.cast_zero, zero_mul, mul_zero]

/-- Determinant of the falling-factorial matrix equals the Vandermonde determinant. -/
theorem descFactorial_det_eq_vandermonde {K : Type*} [CommRing K] [Nontrivial K] {n : ℕ}
    (d : Fin n → ℕ) :
    (Matrix.of fun (j i : Fin n) => ((d i).descFactorial j.val : K)).det =
      ∏ i : Fin n, ∏ k ∈ Finset.Ioi i, ((d k : K) - (d i : K)) := by
  let L : Matrix (Fin n) (Fin n) K :=
    Matrix.of fun j k => (fallingPoly K j.val).coeff k.val
  let V : Matrix (Fin n) (Fin n) K := Matrix.vandermonde fun i => (d i : K)
  have hprod : Matrix.of (fun (j i : Fin n) => ((d i).descFactorial j.val : K)) = L * Vᵀ := by
    ext j i
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.vandermonde_apply,
      L, V]
    rw [← eval_fallingPoly_natCast j.val (d i), Polynomial.eval_eq_sum_range' (n := n)]
    · rw [← Fin.sum_univ_eq_sum_range]
    · rw [natDegree_fallingPoly]
      exact j.isLt
  have hlow : L.IsLowerTriangular := by
    intro j k hjk
    simp only [L, Matrix.of_apply]
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    rw [natDegree_fallingPoly]
    exact hjk
  have hLdet : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular _ hlow]
    apply Finset.prod_eq_one
    intro j _
    simp only [L, Matrix.of_apply]
    have hdeg := natDegree_fallingPoly K j.val
    conv_lhs => arg 2; rw [← hdeg]
    exact (fallingPoly_monic K j.val).leadingCoeff
  rw [hprod, Matrix.det_mul, hLdet, one_mul, Matrix.det_transpose, Matrix.det_vandermonde]

private lemma coeff_mul_top_of_natDegree_le {K : Type*} [CommSemiring K]
    {P Q : K[X]} {a b : ℕ} (hP : P.natDegree ≤ a) (hQ : Q.natDegree ≤ b) :
    (P * Q).coeff (a + b) = P.coeff a * Q.coeff b := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun x y => P.coeff x * Q.coeff y) (a + b)]
  rw [Finset.sum_eq_single a]
  · simp
  · intro x hx hxa
    have hle : x ≤ a + b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
    by_cases hgt : a < x
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP hgt), zero_mul]
    · have hyb : b < a + b - x := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ hyb), mul_zero]
  · intro hm
    exact False.elim (hm (Finset.mem_range.mpr (by omega)))

private lemma coeff_prod_top_of_natDegree_le {K : Type*} [CommSemiring K] {ι : Type*}
    (s : Finset ι) (P : ι → K[X]) (m : ι → ℕ) (hdeg : ∀ i ∈ s, (P i).natDegree ≤ m i) :
    (∏ i ∈ s, P i).coeff (∑ i ∈ s, m i) = ∏ i ∈ s, (P i).coeff (m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
    have h1 : (P a).natDegree ≤ m a := hdeg a (Finset.mem_insert_self a s)
    have h2 : (∏ i ∈ s, P i).natDegree ≤ ∑ i ∈ s, m i := by
      refine (Polynomial.natDegree_prod_le s P).trans ?_
      exact Finset.sum_le_sum fun i hi => hdeg i (Finset.mem_insert_of_mem hi)
    rw [coeff_mul_top_of_natDegree_le h1 h2,
      ih (fun i hi => hdeg i (Finset.mem_insert_of_mem hi))]

private lemma iterate_derivative_eq_zero_of_natDegree_lt {K : Type*} [CommRing K]
    {P : K[X]} {k : ℕ} (hk : P.natDegree < k) : derivative^[k] P = 0 := by
  ext m
  rw [Polynomial.coeff_iterate_derivative, Polynomial.coeff_zero]
  have hlt : P.natDegree < m + k := lt_of_lt_of_le hk (Nat.le_add_left k m)
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, smul_zero]

private lemma natDegree_iterate_derivative_le {K : Type*} [CommRing K]
    (P : K[X]) (k : ℕ) : (derivative^[k] P).natDegree ≤ P.natDegree - k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (Polynomial.natDegree_derivative_le _).trans (by omega)

private lemma sum_fin_val_le_of_inj {n : ℕ} (d : Fin n → ℕ) (hinj : Function.Injective d) :
    ∑ j : Fin n, j.val ≤ ∑ i : Fin n, d i := by
  let S : Finset ℕ := Finset.univ.image d
  have hcard : S.card = n := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hsum_eq : ∑ i : Fin n, d i = ∑ x ∈ S, x := by
    rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
  have hsum_fin : ∑ j : Fin n, j.val = ∑ x ∈ Finset.range n, x :=
    Fin.sum_univ_eq_sum_range (fun x : ℕ => x) n
  rw [hsum_eq, hsum_fin]
  have haux : ∀ k : ℕ, ∀ T : Finset ℕ, T.card = k → ∑ x ∈ Finset.range k, x ≤ ∑ x ∈ T, x := by
    intro k
    induction k with
    | zero => intro T _; simp
    | succ k ih =>
      intro T hT
      have hne : T.Nonempty := Finset.card_pos.mp (by omega)
      let M := T.max' hne
      have hM_mem : M ∈ T := Finset.max'_mem T hne
      have hcard_er : (T.erase M).card = k := by
        rw [Finset.card_erase_of_mem hM_mem, hT]; omega
      have hM_ge : k ≤ M := by
        have hsub : T ⊆ Finset.range (M + 1) := by
          intro x hx
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' T x hx))
        have hc := Finset.card_le_card hsub
        rw [Finset.card_range, hT] at hc
        omega
      rw [Finset.sum_range_succ, ← Finset.add_sum_erase T _ hM_mem, add_comm M]
      exact Nat.add_le_add (ih (T.erase M) hcard_er) hM_ge
  exact haux n S hcard

/-- A family of nonzero polynomials of distinct degrees `< p` over `ZMod p` has nonzero Wronskian. -/
theorem wronskian_ne_zero_of_inj_natDegree {p n : ℕ} [Fact p.Prime]
    (g : Fin n → (ZMod p)[X]) (hne : ∀ i, g i ≠ 0) (hdeg : ∀ i, (g i).natDegree < p)
    (hinj : Function.Injective (fun i => (g i).natDegree)) :
    wronskian g ≠ 0 := by
  let d : Fin n → ℕ := fun i => (g i).natDegree
  have hge : ∑ j : Fin n, j.val ≤ ∑ i : Fin n, d i := sum_fin_val_le_of_inj d hinj
  let N : ℕ := (∑ i : Fin n, d i) - ∑ j : Fin n, j.val
  suffices hcoeff : (wronskian g).coeff N ≠ 0 by
    intro hz
    rw [hz, Polynomial.coeff_zero] at hcoeff
    exact hcoeff rfl
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      (∏ i : Fin n, derivative^[(σ i).val] (g i)).coeff N =
        (∏ i : Fin n, (g i).leadingCoeff) *
          ∏ i : Fin n, ((d i).descFactorial (σ i).val : ZMod p) := by
    intro σ
    by_cases hall : ∀ i : Fin n, (σ i).val ≤ d i
    · have hsum_sub : ∑ i : Fin n, (d i - (σ i).val) = N := by
        have hadd : (∑ i : Fin n, (d i - (σ i).val)) + ∑ i : Fin n, (σ i).val =
            ∑ i : Fin n, d i := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hall i)
        have hperm : ∑ i : Fin n, (σ i).val = ∑ j : Fin n, j.val :=
          Equiv.sum_comp σ Fin.val
        omega
      rw [← hsum_sub, coeff_prod_top_of_natDegree_le Finset.univ
        (fun i => derivative^[(σ i).val] (g i)) (fun i => d i - (σ i).val)
        (fun i _ => natDegree_iterate_derivative_le (g i) (σ i).val)]
      have hfactor : ∀ i : Fin n,
          (derivative^[(σ i).val] (g i)).coeff (d i - (σ i).val) =
            (g i).leadingCoeff * ((d i).descFactorial (σ i).val : ZMod p) := by
        intro i
        rw [Polynomial.coeff_iterate_derivative, Nat.sub_add_cancel (hall i), nsmul_eq_mul,
          mul_comm]
        rfl
      simp_rw [hfactor, Finset.prod_mul_distrib]
    · push Not at hall
      rcases hall with ⟨i₀, hi₀⟩
      have hzero_l : ∏ i : Fin n, derivative^[(σ i).val] (g i) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ i₀)
        exact iterate_derivative_eq_zero_of_natDegree_lt hi₀
      have hzero_r : ∏ i : Fin n, ((d i).descFactorial (σ i).val : ZMod p) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ i₀)
        rw [Nat.descFactorial_eq_zero_iff_lt.mpr hi₀, Nat.cast_zero]
      rw [hzero_l, Polynomial.coeff_zero, hzero_r, mul_zero]
  have hWcoeff : (wronskian g).coeff N =
      (∏ i : Fin n, (g i).leadingCoeff) *
        (Matrix.of fun (j i : Fin n) => ((d i).descFactorial j.val : ZMod p)).det := by
    unfold wronskian
    rw [Matrix.det_apply, ← Polynomial.lcoeff_apply, map_sum]
    simp only [Matrix.of_apply, Polynomial.lcoeff_apply, Units.smul_def, zsmul_eq_mul,
      ← Polynomial.C_eq_intCast, Polynomial.coeff_C_mul]
    simp_rw [hterm]
    rw [Matrix.det_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Units.smul_def, zsmul_eq_mul, Matrix.of_apply]
    ring
  rw [hWcoeff, descFactorial_det_eq_vandermonde]
  apply mul_ne_zero
  · apply Finset.prod_ne_zero_iff.mpr
    intro i _
    exact Polynomial.leadingCoeff_ne_zero.mpr (hne i)
  · apply Finset.prod_ne_zero_iff.mpr
    intro i _
    apply Finset.prod_ne_zero_iff.mpr
    intro k hk
    have hik : i ≠ k := ne_of_lt (Finset.mem_Ioi.mp hk)
    apply sub_ne_zero.mpr
    intro heq
    have hval : ((d k : ZMod p)).val = ((d i : ZMod p)).val := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (hdeg k), ZMod.val_natCast_of_lt (hdeg i)] at hval
    exact hik (hinj hval.symm)

/-- Main Wronskian nonvanishing theorem in `(ZMod p)[X]` for degrees `< p`. -/
theorem wronskian_ne_zero_of_linearIndependent {p n : ℕ} [Fact p.Prime]
    (f : Fin n → (ZMod p)[X]) (hli : LinearIndependent (ZMod p) f)
    (hdeg : ∀ i, (f i).natDegree < p) :
    wronskian f ≠ 0 := by
  obtain ⟨A, g, hAdet, hg_eq, hg_ne, hg_deg, hg_inj⟩ :=
    exists_inj_natDegree_basis f hli hdeg
  have hwg : wronskian g ≠ 0 := wronskian_ne_zero_of_inj_natDegree g hg_ne hg_deg hg_inj
  have hrel : wronskian g = C A.det * wronskian f := by
    have hfun : g = fun j => ∑ i, C (A i j) * f i := funext hg_eq
    rw [hfun]
    exact wronskian_mul_matrix f A
  intro hzf
  rw [hzf, mul_zero] at hrel
  exact hwg hrel

/-- Repeated differentiation drops multiplicity of a factor `q` by at most `j`. -/
theorem pow_dvd_iterate_derivative {K : Type*} [CommRing K]
    (q P : K[X]) (m j : ℕ) (hdvd : q ^ m ∣ P) :
    q ^ (m - j) ∣ derivative^[j] P := by
  induction j generalizing m P with
  | zero => simpa using hdvd
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have h1 : q ^ (m - j) ∣ derivative^[j] P := ih P m hdvd
    rcases h1 with ⟨Q, hQ⟩
    rw [hQ, derivative_mul, derivative_pow]
    cases hm : m - j with
    | zero =>
      have : m - (j + 1) = 0 := by omega
      rw [this, pow_zero]
      exact one_dvd _
    | succ t =>
      have hsub : m - (j + 1) = t := by omega
      rw [hsub]
      refine dvd_add ?_ ?_
      · rw [Nat.succ_sub_one, mul_assoc, mul_comm (C _), mul_assoc]
        exact dvd_mul_right _ _
      · rw [pow_succ, mul_assoc]
        exact dvd_mul_right _ _

private lemma sum_sub_ge_sub_sum {n : ℕ} (a b : Fin n → ℕ) :
    (∑ i : Fin n, a i) - (∑ i : Fin n, b i) ≤ ∑ i : Fin n, (a i - b i) := by
  suffices h : ∀ s : Finset (Fin n),
      (∑ i ∈ s, a i) - (∑ i ∈ s, b i) ≤ ∑ i ∈ s, (a i - b i) from h Finset.univ
  intro s
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, Finset.sum_insert hx]
    omega

private lemma sum_fin_val_eq_tri (n : ℕ) :
    ∑ j : Fin n, j.val = n * (n - 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun x : ℕ => x) n]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    cases n with
    | zero => simp
    | succ m =>
      have h1 : (m + 1) * m / 2 + (m + 1) = ((m + 1) * m + 2 * (m + 1)) / 2 := by
        rw [Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
      have h2 : (m + 1) * m + 2 * (m + 1) = (m + 2) * (m + 1) := by ring
      change (m + 1) * m / 2 + (m + 1) = (m + 2) * (m + 1) / 2
      rw [h1, h2]

/-- Common divisibility of columns transfers to the Wronskian minus `n*(n-1)/2`. -/
theorem pow_dvd_wronskian {K : Type*} [CommRing K] {n : ℕ}
    (q : K[X]) (f : Fin n → K[X]) (m : Fin n → ℕ)
    (hdvd : ∀ i, q ^ (m i) ∣ f i) :
    q ^ ((∑ i : Fin n, m i) - n * (n - 1) / 2) ∣ wronskian f := by
  unfold wronskian
  rw [Matrix.det_apply]
  apply Finset.dvd_sum
  intro σ _
  rw [Units.smul_def, zsmul_eq_mul]
  apply dvd_mul_of_dvd_right
  have hterm : q ^ (∑ i : Fin n, (m i - (σ i).val)) ∣
      ∏ i : Fin n, derivative^[(σ i).val] (f i) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_dvd_prod_of_dvd _ _ (fun i _ =>
      pow_dvd_iterate_derivative q (f i) (m i) (σ i).val (hdvd i))
  refine dvd_trans (pow_dvd_pow q ?_) hterm
  rw [← sum_fin_val_eq_tri n]
  have hperm : ∑ i : Fin n, (σ i).val = ∑ j : Fin n, j.val := Equiv.sum_comp σ Fin.val
  rw [← hperm]
  exact sum_sub_ge_sub_sum m (fun i => (σ i).val)

/-- Degree upper bound on the Wronskian from column degree bounds. -/
theorem natDegree_wronskian_le {K : Type*} [CommRing K] {n : ℕ}
    (f : Fin n → K[X]) (d : Fin n → ℕ)
    (hdeg : ∀ i, (f i).natDegree ≤ d i) :
    (wronskian f).natDegree ≤ (∑ i : Fin n, d i) - n * (n - 1) / 2 := by
  unfold wronskian
  rw [Matrix.det_apply]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, ?_⟩
  intro σ _
  change (Equiv.Perm.sign σ • ∏ i : Fin n, derivative^[(σ i).val] (f i)).natDegree ≤ _
  rw [Units.smul_def, zsmul_eq_mul, ← Polynomial.C_eq_intCast]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  by_cases hall : ∀ i : Fin n, (σ i).val ≤ d i
  · refine (Polynomial.natDegree_prod_le _ _).trans ?_
    have hsum : ∑ i : Fin n, (derivative^[(σ i).val] (f i)).natDegree ≤
        ∑ i : Fin n, (d i - (σ i).val) :=
      Finset.sum_le_sum fun i _ =>
        (natDegree_iterate_derivative_le (f i) (σ i).val).trans (Nat.sub_le_sub_right (hdeg _) _)
    have hEq : ∑ i : Fin n, (d i - (σ i).val) = (∑ i : Fin n, d i) - n * (n - 1) / 2 := by
      have hadd : (∑ i : Fin n, (d i - (σ i).val)) + ∑ i : Fin n, (σ i).val =
          ∑ i : Fin n, d i := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hall i)
      have hperm : ∑ i : Fin n, (σ i).val = ∑ j : Fin n, j.val := Equiv.sum_comp σ Fin.val
      rw [hperm, sum_fin_val_eq_tri n] at hadd
      omega
    exact hsum.trans_eq hEq
  · push Not at hall
    rcases hall with ⟨i₀, hi₀⟩
    have hzero : ∏ i : Fin n, derivative^[(σ i).val] (f i) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i₀)
      exact iterate_derivative_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg i₀) hi₀)
    simp [hzero]

/-! ### Section 2: Heath-Brown-Konyagin Auxiliary Polynomial and Nonvanishing -/

/-- Triangular index set `{(b, c) : b + c < M}`. -/
def triSet (M : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range M ×ˢ Finset.range M).filter (fun bc => bc.1 + bc.2 < M)

lemma mem_triSet {M : ℕ} {bc : ℕ × ℕ} : bc ∈ triSet M ↔ bc.1 + bc.2 < M := by
  simp only [triSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

theorem two_mul_card_triSet (M : ℕ) : 2 * (triSet M).card = M * (M + 1) := by
  induction M with
  | zero => simp [triSet]
  | succ M ih =>
    have hsplit : triSet (M + 1) =
        triSet M ∪ (Finset.range (M + 1)).image (fun b => (b, M - b)) := by
      ext ⟨b, c⟩
      simp only [Finset.mem_union, mem_triSet, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
      constructor
      · intro h
        by_cases hlt : b + c < M
        · exact Or.inl hlt
        · right
          refine ⟨b, by omega, rfl, by omega⟩
      · rintro (h | ⟨b', hb', rfl, rfl⟩) <;> omega
    have hdisj : Disjoint (triSet M) ((Finset.range (M + 1)).image (fun b => (b, M - b))) := by
      rw [Finset.disjoint_left]
      intro ⟨b, c⟩ h1 h2
      rw [mem_triSet] at h1
      rcases Finset.mem_image.mp h2 with ⟨b', hb', heq⟩
      rw [Finset.mem_range] at hb'
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      omega
    have hinj : Set.InjOn (fun b => (b, M - b)) (Finset.range (M + 1)) := by
      intro x _ y _ h
      exact (Prod.mk.inj h).1
    rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj,
      Finset.card_range]
    linarith

/-- The HBK / Stepanov auxiliary polynomial `∑ λ_{a,b,c} X^(a + b*r) (1 - X)^(c*r)`. -/
def hbkPoly {p : ℕ} (r A M : ℕ) (lam : Fin A × {x // x ∈ triSet M} → ZMod p) : (ZMod p)[X] :=
  ∑ idx : Fin A × {x // x ∈ triSet M},
    C (lam idx) * X ^ (idx.1.val + idx.2.val.1 * r) * (1 - X) ^ (idx.2.val.2 * r)

theorem natDegree_hbkPoly_le {p : ℕ} (r A M : ℕ) (hA : 1 ≤ A) (hM : 1 ≤ M)
    (lam : Fin A × {x // x ∈ triSet M} → ZMod p) :
    (hbkPoly r A M lam).natDegree ≤ (A - 1) + (M - 1) * r := by
  unfold hbkPoly
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, ?_⟩
  rintro ⟨a, ⟨⟨b, c⟩, hbc⟩⟩ _
  have hbc' : b + c < M := mem_triSet.mp hbc
  have h1 : (C (lam (a, ⟨(b, c), hbc⟩)) * X ^ (a.val + b * r)).natDegree ≤ a.val + b * r :=
    (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le _)
  have h2 : ((1 - X : (ZMod p)[X]) ^ (c * r)).natDegree ≤ c * r := by
    refine (Polynomial.natDegree_pow_le).trans ?_
    have h1x : (1 - X : (ZMod p)[X]).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · simp
      · exact Polynomial.natDegree_X_le
    simpa using Nat.mul_le_mul_left (c * r) h1x
  refine (Polynomial.natDegree_mul_le).trans (Nat.add_le_add h1 h2 |>.trans ?_)
  have hbc_le : b + c ≤ M - 1 := by omega
  have ha_le : a.val ≤ A - 1 := by omega
  calc
    a.val + b * r + c * r = a.val + (b + c) * r := by ring
    _ ≤ (A - 1) + (M - 1) * r := Nat.add_le_add ha_le (Nat.mul_le_mul_right r hbc_le)

private lemma isCoprime_X_one_sub_X (K : Type*) [CommRing K] :
    IsCoprime (X : K[X]) (1 - X) :=
  ⟨1, 1, by ring⟩

private lemma hbk_arith_contradiction {M r A m n : ℕ}
    (hM4 : 4 ≤ M) (hM3 : M ^ 3 ≤ r) (hA : A = r / M)
    (hm1 : 1 ≤ m) (hmM : m + 1 ≤ M) (hn : 2 * n ≤ m * (m + 3))
    (hineq : m * r ≤ n * (A - 1) + n * (n - 1) / 2) : False := by
  have hMpos : 0 < M := by omega
  have hAM : A * M ≤ r := by rw [hA]; exact Nat.div_mul_le_self r M
  have hA1 : n * (A - 1) ≤ n * A := Nat.mul_le_mul_left n (Nat.sub_le A 1)
  have h8 : 8 * M * (m * r) ≤ 8 * M * (n * A) + 4 * M * (n * n) := by
    have h2 : 2 * (n * (n - 1) / 2) ≤ n * n :=
      (Nat.mul_div_le _ 2).trans (Nat.mul_le_mul_left n (Nat.sub_le n 1))
    have hmul : 8 * M * (m * r) ≤ 8 * M * (n * (A - 1)) + 8 * M * (n * (n - 1) / 2) := by
      rw [← mul_add]
      exact Nat.mul_le_mul_left (8 * M) hineq
    have hmul1 : 8 * M * (n * (A - 1)) ≤ 8 * M * (n * A) := Nat.mul_le_mul_left (8 * M) hA1
    have hmul2 : 8 * M * (n * (n - 1) / 2) ≤ 4 * M * (n * n) := by
      calc
        8 * M * (n * (n - 1) / 2) = 4 * M * (2 * (n * (n - 1) / 2)) := by ring
        _ ≤ 4 * M * (n * n) := Nat.mul_le_mul_left (4 * M) h2
    linarith
  have ht1 : 8 * M * (n * A) ≤ 4 * (M + 2) * (m * r) := by
    have hm3 : m + 3 ≤ M + 2 := by omega
    calc
      8 * M * (n * A) = 4 * (2 * n) * (A * M) := by ring
      _ ≤ 4 * (m * (m + 3)) * r :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 4 hn) hAM
      _ ≤ 4 * (m * (M + 2)) * r :=
        Nat.mul_le_mul_right r (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left m hm3))
      _ = 4 * (M + 2) * (m * r) := by ring
  have ht2 : 4 * M * (n * n) ≤ (M + 3) * (m * r) := by
    have hnn : 4 * (n * n) ≤ m * m * ((m + 3) * (m + 3)) := by
      have hsq := Nat.mul_le_mul hn hn
      linarith
    have hbound : M * (m * ((m + 3) * (m + 3))) ≤ (M + 3) * M ^ 3 := by
      have hm_le : m ≤ M - 1 := by omega
      have hm3_le : m + 3 ≤ M + 2 := by omega
      have hstep : m * ((m + 3) * (m + 3)) ≤ (M - 1) * ((M + 2) * (M + 2)) :=
        Nat.mul_le_mul hm_le (Nat.mul_le_mul hm3_le hm3_le)
      have hpoly : (M - 1) * ((M + 2) * (M + 2)) ≤ (M + 3) * (M * M) := by
        have hM1 : M = (M - 1) + 1 := by omega
        zify [show 1 ≤ M by omega]
        nlinarith
      calc
        M * (m * ((m + 3) * (m + 3)))
            ≤ M * ((M - 1) * ((M + 2) * (M + 2))) := Nat.mul_le_mul_left M hstep
        _ ≤ M * ((M + 3) * (M * M)) := Nat.mul_le_mul_left M hpoly
        _ = (M + 3) * M ^ 3 := by ring
    calc
      4 * M * (n * n) = M * (4 * (n * n)) := by ring
      _ ≤ M * (m * m * ((m + 3) * (m + 3))) := Nat.mul_le_mul_left M hnn
      _ = m * (M * (m * ((m + 3) * (m + 3)))) := by ring
      _ ≤ m * ((M + 3) * M ^ 3) := Nat.mul_le_mul_left m hbound
      _ ≤ m * ((M + 3) * r) := Nat.mul_le_mul_left m (Nat.mul_le_mul_left (M + 3) hM3)
      _ = (M + 3) * (m * r) := by ring
  have hsum : 8 * M * (m * r) ≤ (5 * M + 11) * (m * r) := by
    have : 4 * (M + 2) * (m * r) + (M + 3) * (m * r) = (5 * M + 11) * (m * r) := by ring
    omega
  have hmr_pos : 0 < m * r := by
    have hr_pos : 0 < r := lt_of_lt_of_le (by positivity : 0 < M ^ 3) hM3
    exact Nat.mul_pos hm1 hr_pos
  have hlt : (5 * M + 11) * (m * r) < 8 * M * (m * r) :=
    Nat.mul_lt_mul_of_pos_right (by omega) hmr_pos
  omega

/-- Nonvanishing of the HBK auxiliary polynomial under `4 <= M`, `M^3 <= r`, `A = r / M`, `r^4 < p^3`. -/
theorem hbkPoly_ne_zero {p r A M : ℕ} [Fact p.Prime]
    (hM4 : 4 ≤ M) (hM3 : M ^ 3 ≤ r) (hA : A = r / M) (hrp : r ^ 4 < p ^ 3)
    (lam : Fin A × {x // x ∈ triSet M} → ZMod p) (hlam : lam ≠ 0) :
    hbkPoly r A M lam ≠ 0 := by
  have hMpos : 0 < M := by omega
  have hrpos : 0 < r := lt_of_lt_of_le (by positivity : 0 < M ^ 3) hM3
  have hApos : 1 ≤ A := by
    rw [hA]
    exact Nat.div_pos (le_trans (Nat.le_self_pow (by decide : 3 ≠ 0) M) hM3) hMpos
  have hdeg_lt_p : (A - 1) + (M - 1) * r < p := by
    have hAM : A * M ≤ r := by rw [hA]; exact Nat.div_mul_le_self r M
    have hA_le : A ≤ r := le_trans (Nat.le_mul_of_pos_right A hMpos) hAM
    have hMr : (A - 1) + (M - 1) * r < M * r := by
      have : (M - 1) * r + r = M * r := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ M)]
      omega
    have hMr3 : (M * r) ^ 3 ≤ r ^ 4 := by
      calc
        (M * r) ^ 3 = M ^ 3 * r ^ 3 := mul_pow M r 3
        _ ≤ r * r ^ 3 := Nat.mul_le_mul_right _ hM3
        _ = r ^ 4 := by ring
    have hMr_lt : M * r < p := by
      by_contra hge
      push Not at hge
      have hp3 : p ^ 3 ≤ (M * r) ^ 3 := Nat.pow_le_pow_left hge 3
      omega
    omega
  -- Rewrite hbkPoly by grouping `a : Fin A` into polynomials `P bc` of degree `< A`.
  let P : ℕ × ℕ → (ZMod p)[X] := fun bc =>
    if h : bc ∈ triSet M then
      ∑ a : Fin A, C (lam (a, ⟨bc, h⟩)) * X ^ a.val
    else 0
  have hP_deg : ∀ bc, (P bc).natDegree ≤ A - 1 := by
    intro bc
    dsimp [P]
    split_ifs with h
    · refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun a _ => ?_⟩
      exact (Polynomial.natDegree_C_mul_le _ _).trans
        ((Polynomial.natDegree_X_pow_le _).trans (by omega))
    · simp
  have hP_nz : ∃ bc ∈ triSet M, P bc ≠ 0 := by
    have hex : ∃ idx, lam idx ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hlam (funext hall)
    rcases hex with ⟨⟨a₀, ⟨bc₀, hbc₀⟩⟩, hnz⟩
    refine ⟨bc₀, hbc₀, ?_⟩
    intro hz
    have hc : (P bc₀).coeff a₀.val = lam (a₀, ⟨bc₀, hbc₀⟩) := by
      simp only [P, hbc₀, ↓reduceDIte]
      rw [← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single a₀]
      · simp
      · intro a _ ha
        exact ite_eq_right (fun h => False.elim (ha (Fin.ext h.symm)))
      · intro hm
        exact False.elim (hm (Finset.mem_univ a₀))
    rw [hz, Polynomial.coeff_zero] at hc
    exact hnz hc.symm
  have hbk_eq : hbkPoly r A M lam =
      ∑ bc ∈ triSet M, P bc * X ^ (bc.1 * r) * (1 - X) ^ (bc.2 * r) := by
    unfold hbkPoly
    rw [Fintype.sum_prod_type_right]
    rw [← Finset.sum_coe_sort (triSet M)]
    refine Finset.sum_congr rfl fun bc _ => ?_
    simp only [P, bc.2, ↓reduceDIte, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [pow_add]
    ring
  intro hzero
  rw [hbk_eq] at hzero
  -- Define valid nontrivial relations supported on subsets `U ⊆ triSet M`.
  let Rel (U : Finset (ℕ × ℕ)) : Prop :=
    U.Nonempty ∧ U ⊆ triSet M ∧
    ∃ Q : ℕ × ℕ → (ZMod p)[X],
      (∀ u ∈ U, Q u ≠ 0 ∧ (Q u).natDegree ≤ A - 1) ∧
      ∑ u ∈ U, Q u * X ^ (u.1 * r) * (1 - X) ^ (u.2 * r) = 0
  have hRel_init : ∃ U, Rel U := by
    let U₀ := (triSet M).filter (fun bc => P bc ≠ 0)
    have hne₀ : U₀.Nonempty := by
      rcases hP_nz with ⟨bc, hbc, hnz⟩
      exact ⟨bc, Finset.mem_filter.mpr ⟨hbc, hnz⟩⟩
    refine ⟨U₀, hne₀, Finset.filter_subset _ _, P, ?_, ?_⟩
    · intro u hu
      exact ⟨(Finset.mem_filter.mp hu).2, hP_deg u⟩
    · rw [← hzero]
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro bc hbc hnot
      have hP0 : P bc = 0 := by
        by_contra hne
        exact hnot (Finset.mem_filter.mpr ⟨hbc, hne⟩)
      simp [hP0]
  -- Pick a relation with minimum cardinality `U.card`.
  have hex_k : ∃ k, ∃ U, Rel U ∧ U.card = k := by
    rcases hRel_init with ⟨U₀, h⟩
    exact ⟨U₀.card, U₀, h, rfl⟩
  classical
  let kmin := Nat.find hex_k
  obtain ⟨U, ⟨hUne, hUsub, Q, hQspec, hQsum⟩, hUcard⟩ := Nat.find_spec hex_k
  have hUmin : ∀ V, Rel V → U.card ≤ V.card := by
    intro V hV
    rw [hUcard]
    exact Nat.find_min' hex_k ⟨V, hV, rfl⟩
  -- Factor out minimal `b` and `c` exponents.
  let bmin : ℕ := U.inf' hUne Prod.fst
  let cmin : ℕ := U.inf' hUne Prod.snd
  have hbmin_le : ∀ u ∈ U, bmin ≤ u.1 := fun u hu => Finset.inf'_le Prod.fst hu
  have hcmin_le : ∀ u ∈ U, cmin ≤ u.2 := fun u hu => Finset.inf'_le Prod.snd hu
  obtain ⟨u_b0, hu_b0, hb0_eq⟩ := Finset.exists_mem_eq_inf' hUne Prod.fst
  obtain ⟨u_c0, hu_c0, hc0_eq⟩ := Finset.exists_mem_eq_inf' hUne Prod.snd
  let gterm : ℕ × ℕ → (ZMod p)[X] := fun u =>
    Q u * X ^ ((u.1 - bmin) * r) * (1 - X) ^ ((u.2 - cmin) * r)
  have hgsum : ∑ u ∈ U, gterm u = 0 := by
    have hfac : X ^ (bmin * r) * (1 - X) ^ (cmin * r) * ∑ u ∈ U, gterm u = 0 := by
      rw [Finset.mul_sum]
      rw [← hQsum]
      refine Finset.sum_congr rfl fun u hu => ?_
      dsimp [gterm]
      have hb : bmin * r + (u.1 - bmin) * r = u.1 * r := by
        rw [← Nat.add_mul, Nat.add_sub_of_le (hbmin_le u hu)]
      have hc : cmin * r + (u.2 - cmin) * r = u.2 * r := by
        rw [← Nat.add_mul, Nat.add_sub_of_le (hcmin_le u hu)]
      calc
        X ^ (bmin * r) * (1 - X) ^ (cmin * r) *
            (Q u * X ^ ((u.1 - bmin) * r) * (1 - X) ^ ((u.2 - cmin) * r))
            = Q u * (X ^ (bmin * r) * X ^ ((u.1 - bmin) * r)) *
                ((1 - X) ^ (cmin * r) * (1 - X) ^ ((u.2 - cmin) * r)) := by ring
        _ = Q u * X ^ (u.1 * r) * (1 - X) ^ (u.2 * r) := by rw [← pow_add, ← pow_add, hb, hc]
    have h1x_ne : (1 - X : (ZMod p)[X]) ≠ 0 := by
      intro h
      have h0 := congrArg (fun q : (ZMod p)[X] => q.coeff 0) h
      simp at h0
    have hfac_ne : (X ^ (bmin * r) * (1 - X : (ZMod p)[X]) ^ (cmin * r)) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) (pow_ne_zero _ h1x_ne)
    exact (mul_eq_zero.mp hfac).resolve_left hfac_ne
  -- Show `2 ≤ U.card`.
  have hU2 : 2 ≤ U.card := by
    by_contra hlt2
    have h1 : U.card = 1 := by
      have := Finset.card_pos.mpr hUne
      omega
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1
    rw [hu, Finset.sum_singleton] at hgsum
    have hQu := (hQspec u (by rw [hu]; exact Finset.mem_singleton_self u)).1
    have h1x_ne : (1 - X : (ZMod p)[X]) ≠ 0 := by
      intro h; have h0 := congrArg (fun q : (ZMod p)[X] => q.coeff 0) h; simp at h0
    have hne : gterm u ≠ 0 :=
      mul_ne_zero (mul_ne_zero hQu (pow_ne_zero _ Polynomial.X_ne_zero))
        (pow_ne_zero _ h1x_ne)
    exact hne hgsum
  -- Let `n = U.card - 1 >= 1` and pick an enumeration `e : Fin (n + 1) ≃ U`.
  let n : ℕ := U.card - 1
  have hn1 : 1 ≤ n := by omega
  have hcard_n : U.card = n + 1 := by omega
  let e : Fin (n + 1) ≃ {u // u ∈ U} := (Fintype.equivFinOfCardEq (by simp [hcard_n])).symm
  let f : Fin (n + 1) → (ZMod p)[X] := fun i => gterm (e i).val
  have hfsum : ∑ i : Fin (n + 1), f i = 0 := by
    change ∑ i : Fin (n + 1), gterm (e i).val = 0
    rw [Equiv.sum_comp e (fun u : {u // u ∈ U} => gterm u.val)]
    rw [Finset.sum_coe_sort U gterm]
    exact hgsum
  -- Degrees of `f i`.
  have hfdeg : ∀ i : Fin (n + 1),
      (f i).natDegree ≤ (A - 1) + ((e i).val.1 - bmin + ((e i).val.2 - cmin)) * r := by
    intro i
    dsimp [f, gterm]
    have h1 : (Q (e i).val * X ^ (((e i).val.1 - bmin) * r)).natDegree ≤
        (A - 1) + ((e i).val.1 - bmin) * r :=
      (Polynomial.natDegree_mul_le).trans
        (Nat.add_le_add (hQspec _ (e i).2).2 (Polynomial.natDegree_X_pow_le _))
    have h2 : ((1 - X : (ZMod p)[X]) ^ (((e i).val.2 - cmin) * r)).natDegree ≤
        ((e i).val.2 - cmin) * r := by
      refine (Polynomial.natDegree_pow_le).trans ?_
      have h1x : (1 - X : (ZMod p)[X]).natDegree ≤ 1 :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
      simpa using Nat.mul_le_mul_left (((e i).val.2 - cmin) * r) h1x
    refine (Polynomial.natDegree_mul_le).trans (Nat.add_le_add h1 h2 |>.trans ?_)
    rw [add_assoc, ← Nat.add_mul]
  have hfdeg_lt_p : ∀ i : Fin (n + 1), (f i).natDegree < p := by
    intro i
    have hbc : (e i).val.1 + (e i).val.2 < M := mem_triSet.mp (hUsub (e i).2)
    have hle : (e i).val.1 - bmin + ((e i).val.2 - cmin) ≤ M - 1 := by omega
    exact lt_of_le_of_lt ((hfdeg i).trans (Nat.add_le_add_left (Nat.mul_le_mul_right r hle) _))
      hdeg_lt_p
  -- By minimality of `U`, omitting any index `a : Fin (n + 1)` gives a linearly independent family.
  have hli_omit : ∀ a : Fin (n + 1), LinearIndependent (ZMod p) (f ∘ a.succAbove) := by
    intro a
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne_c
    push Not at hne_c
    rcases hne_c with ⟨j₀, hj₀⟩
    let V : Finset (ℕ × ℕ) :=
      (Finset.univ.filter fun j : Fin n => c j ≠ 0).image (fun j => (e (a.succAbove j)).val)
    have hVne : V.Nonempty := ⟨(e (a.succAbove j₀)).val,
      Finset.mem_image.mpr ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩, rfl⟩⟩
    have hVsub_U : V ⊆ U.erase (e a).val := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
      refine Finset.mem_erase.mpr ⟨?_, (e _).2⟩
      intro heq
      have : a.succAbove j = a := e.injective (Subtype.ext heq)
      exact Fin.succAbove_ne a j this
    have hVcard_lt : V.card < U.card :=
      lt_of_le_of_lt (Finset.card_le_card hVsub_U) (Finset.card_erase_lt_of_mem (e a).2)
    have hRelV : Rel V := by
      refine ⟨hVne, hVsub_U.trans ((Finset.erase_subset _ _).trans hUsub), ?_⟩
      let Q' : ℕ × ℕ → (ZMod p)[X] := fun u =>
        if h : ∃ j : Fin n, (e (a.succAbove j)).val = u then C (c h.choose) * Q u else 0
      refine ⟨Q', ?_, ?_⟩
      · intro u hu
        rcases Finset.mem_image.mp hu with ⟨j, hj, rfl⟩
        have hcj : c j ≠ 0 := (Finset.mem_filter.mp hj).2
        have hex : ∃ j' : Fin n, (e (a.succAbove j')).val = (e (a.succAbove j)).val := ⟨j, rfl⟩
        have hch : hex.choose = j :=
          Fin.succAbove_right_injective (e.injective (Subtype.ext hex.choose_spec))
        simp only [Q', hex, ↓reduceDIte, hch]
        refine ⟨mul_ne_zero (Polynomial.C_ne_zero.mpr hcj) (hQspec _ (e _).2).1, ?_⟩
        exact (Polynomial.natDegree_C_mul_le _ _).trans (hQspec _ (e _).2).2
      · have hsum_g : ∑ j : Fin n, C (c j) * f (a.succAbove j) = 0 := by
          simpa [Polynomial.smul_eq_C_mul] using hc
        have hmul_back :
            X ^ (bmin * r) * (1 - X) ^ (cmin * r) *
              ∑ j : Fin n, C (c j) * f (a.succAbove j) = 0 := by
          rw [hsum_g, mul_zero]
        rw [Finset.mul_sum] at hmul_back
        have hVsum : ∑ u ∈ V, Q' u * X ^ (u.1 * r) * (1 - X) ^ (u.2 * r) =
            ∑ j : Fin n, X ^ (bmin * r) * (1 - X) ^ (cmin * r) *
              (C (c j) * f (a.succAbove j)) := by
          have hinj_j : Set.InjOn (fun j : Fin n => (e (a.succAbove j)).val)
              (Finset.univ.filter fun j : Fin n => c j ≠ 0) := by
            intro j₁ _ j₂ _ heq
            exact Fin.succAbove_right_injective (e.injective (Subtype.ext heq))
          rw [Finset.sum_image hinj_j]
          symm
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n => c j ≠ 0)]
          have hzero_not : ∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬ c j ≠ 0),
              X ^ (bmin * r) * (1 - X) ^ (cmin * r) * (C (c j) * f (a.succAbove j)) = 0 := by
            apply Finset.sum_eq_zero
            intro j hj
            have hcj0 : c j = 0 := not_not.mp (Finset.mem_filter.mp hj).2
            simp [hcj0]
          rw [hzero_not, add_zero]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hex : ∃ j' : Fin n, (e (a.succAbove j')).val = (e (a.succAbove j)).val := ⟨j, rfl⟩
          have hch : hex.choose = j :=
            Fin.succAbove_right_injective (e.injective (Subtype.ext hex.choose_spec))
          simp only [Q', hex, ↓reduceDIte, hch, f, gterm]
          have hu := (e (a.succAbove j)).2
          have hb : bmin * r + ((e (a.succAbove j)).val.1 - bmin) * r =
              (e (a.succAbove j)).val.1 * r := by
            rw [← Nat.add_mul, Nat.add_sub_of_le (hbmin_le _ hu)]
          have hc' : cmin * r + ((e (a.succAbove j)).val.2 - cmin) * r =
              (e (a.succAbove j)).val.2 * r := by
            rw [← Nat.add_mul, Nat.add_sub_of_le (hcmin_le _ hu)]
          calc
            X ^ (bmin * r) * (1 - X) ^ (cmin * r) *
                (C (c j) * (Q (e (a.succAbove j)).val *
                  X ^ (((e (a.succAbove j)).val.1 - bmin) * r) *
                  (1 - X) ^ (((e (a.succAbove j)).val.2 - cmin) * r)))
                = C (c j) * Q (e (a.succAbove j)).val *
                    (X ^ (bmin * r) * X ^ (((e (a.succAbove j)).val.1 - bmin) * r)) *
                    ((1 - X) ^ (cmin * r) * (1 - X) ^ (((e (a.succAbove j)).val.2 - cmin) * r)) := by
                  ring
            _ = C (c j) * Q (e (a.succAbove j)).val *
                  X ^ ((e (a.succAbove j)).val.1 * r) *
                  (1 - X) ^ ((e (a.succAbove j)).val.2 * r) := by
                rw [← pow_add, ← pow_add, hb, hc']
        rw [hVsum]
        exact hmul_back
    exact not_lt.mpr (hUmin V hRelV) hVcard_lt
  -- Now compare `v_0(W) + v_1(W) ≤ deg(W)` using the three optimal omitted indices.
  let b' : Fin (n + 1) → ℕ := fun i => (e i).val.1 - bmin
  let c' : Fin (n + 1) → ℕ := fun i => (e i).val.2 - cmin
  let i_b0 : Fin (n + 1) := e.symm ⟨u_b0, hu_b0⟩
  let i_c0 : Fin (n + 1) := e.symm ⟨u_c0, hu_c0⟩
  have hib0 : b' i_b0 = 0 := by
    dsimp only [b', i_b0, bmin]
    simp only [Equiv.apply_symm_apply]
    rw [hb0_eq]
    exact Nat.sub_self _
  have hic0 : c' i_c0 = 0 := by
    dsimp only [c', i_c0, cmin]
    simp only [Equiv.apply_symm_apply]
    rw [hc0_eq]
    exact Nat.sub_self _
  -- Pick `i_max` maximizing `b' i + c' i`.
  obtain ⟨i_max, _, himax⟩ :=
    Finset.exists_max_image Finset.univ (fun i : Fin (n + 1) => b' i + c' i) Finset.univ_nonempty
  let m : ℕ := b' i_max + c' i_max
  have hm1 : 1 ≤ m := by
    by_contra hm0
    have hm_zero : m = 0 := by omega
    have hall0 : ∀ i : Fin (n + 1), (e i).val = (bmin, cmin) := by
      intro i
      have hle := himax i (Finset.mem_univ i)
      have hb0 : (e i).val.1 - bmin = 0 := by dsimp [b', c', m] at hle hm_zero; omega
      have hc0 : (e i).val.2 - cmin = 0 := by dsimp [b', c', m] at hle hm_zero; omega
      have hb1 := hbmin_le _ (e i).2
      have hc1 := hcmin_le _ (e i).2
      exact Prod.ext (by omega) (by omega)
    have h01 : (0 : Fin (n + 1)) ≠ ⟨1, by omega⟩ := by
      intro h
      have hv := congrArg Fin.val h
      simp at hv
    exact h01 (e.injective (Subtype.ext ((hall0 0).trans (hall0 ⟨1, by omega⟩).symm)))
  have hmM : m + 1 ≤ M := by
    have hbc : (e i_max).val.1 + (e i_max).val.2 < M := mem_triSet.mp (hUsub (e i_max).2)
    dsimp [m, b', c']
    omega
  have hn_bound : 2 * n ≤ m * (m + 3) := by
    have hsub_tri : (Finset.univ : Finset (Fin (n + 1))).image (fun i => (b' i, c' i)) ⊆
        triSet (m + 1) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      rw [mem_triSet]
      have := himax i (Finset.mem_univ i)
      dsimp [m] at this ⊢
      omega
    have hinj_bc : Function.Injective (fun i : Fin (n + 1) => (b' i, c' i)) := by
      intro i j hij
      rcases Prod.mk.inj hij with ⟨h1, h2⟩
      have hb1 := hbmin_le _ (e i).2
      have hb2 := hbmin_le _ (e j).2
      have hc1 := hcmin_le _ (e i).2
      have hc2 := hcmin_le _ (e j).2
      apply e.injective
      apply Subtype.ext
      apply Prod.ext <;> dsimp [b', c'] at h1 h2 <;> omega
    have hcard_le := Finset.card_le_card hsub_tri
    rw [Finset.card_image_of_injective _ hinj_bc, Finset.card_fin] at hcard_le
    have htri := two_mul_card_triSet (m + 1)
    have h2card : 2 * (n + 1) ≤ 2 * (triSet (m + 1)).card := Nat.mul_le_mul_left 2 hcard_le
    have h2n : 2 * (n + 1) ≤ (m + 1) * (m + 2) := h2card.trans_eq htri
    have : (m + 1) * (m + 2) = m * (m + 3) + 2 := by ring
    omega
  -- Evaluate `W = wronskian (f ∘ i_max.succAbove)`.
  let W : (ZMod p)[X] := wronskian (f ∘ i_max.succAbove)
  have hWne : W ≠ 0 :=
    wronskian_ne_zero_of_linearIndependent (f ∘ i_max.succAbove) (hli_omit i_max)
      (fun j => hfdeg_lt_p (i_max.succAbove j))
  -- Upper bound on `W.natDegree`.
  have hWdeg : W.natDegree ≤
      n * (A - 1) + ((∑ i : Fin (n + 1), (b' i + c' i)) - m) * r - n * (n - 1) / 2 := by
    have hd := natDegree_wronskian_le (f ∘ i_max.succAbove)
      (fun j => (A - 1) + (b' (i_max.succAbove j) + c' (i_max.succAbove j)) * r)
      (fun j => hfdeg (i_max.succAbove j))
    refine hd.trans (Nat.sub_le_sub_right ?_ _)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul,
      ← Finset.sum_mul]
    have hsum_er : ∑ j : Fin n, (b' (i_max.succAbove j) + c' (i_max.succAbove j)) =
        (∑ i : Fin (n + 1), (b' i + c' i)) - m := by
      have htot := Fin.sum_univ_succAbove (fun i => b' i + c' i) i_max
      dsimp [m]
      omega
    rw [hsum_er]
  -- Lower bound on `X` multiplicity of `W` using `i_b0`.
  have hX_dvd : X ^ ((∑ i : Fin (n + 1), b' i) * r - n * (n - 1) / 2) ∣ W := by
    obtain ⟨ε, hε, hswap⟩ := wronskian_sum_zero_swap hfsum i_b0 i_max
    have h1 : X ^ ((∑ j : Fin n, b' (i_b0.succAbove j) * r) - n * (n - 1) / 2) ∣
        wronskian (f ∘ i_b0.succAbove) := by
      apply pow_dvd_wronskian X (f ∘ i_b0.succAbove) (fun j => b' (i_b0.succAbove j) * r)
      intro j
      dsimp [f, gterm, b']
      refine ⟨Q (e (i_b0.succAbove j)).val * (1 - X) ^ (((e (i_b0.succAbove j)).val.2 - cmin) * r),
        by ring⟩
    have hsum_b : ∑ j : Fin n, b' (i_b0.succAbove j) * r = (∑ i : Fin (n + 1), b' i) * r := by
      rw [← Finset.sum_mul]
      have htot := Fin.sum_univ_succAbove b' i_b0
      rw [hib0, zero_add] at htot
      rw [htot]
    rw [hsum_b] at h1
    change _ ∣ wronskian (f ∘ i_max.succAbove)
    rw [hswap]
    exact dvd_mul_of_dvd_right h1 _
  -- Lower bound on `(1 - X)` multiplicity of `W` using `i_c0`.
  have h1X_dvd : (1 - X) ^ ((∑ i : Fin (n + 1), c' i) * r - n * (n - 1) / 2) ∣ W := by
    obtain ⟨ε, hε, hswap⟩ := wronskian_sum_zero_swap hfsum i_c0 i_max
    have h1 : (1 - X) ^ ((∑ j : Fin n, c' (i_c0.succAbove j) * r) - n * (n - 1) / 2) ∣
        wronskian (f ∘ i_c0.succAbove) := by
      apply pow_dvd_wronskian (1 - X) (f ∘ i_c0.succAbove) (fun j => c' (i_c0.succAbove j) * r)
      intro j
      dsimp [f, gterm, c']
      exact dvd_mul_left _ _
    have hsum_c : ∑ j : Fin n, c' (i_c0.succAbove j) * r = (∑ i : Fin (n + 1), c' i) * r := by
      rw [← Finset.sum_mul]
      have htot := Fin.sum_univ_succAbove c' i_c0
      rw [hic0, zero_add] at htot
      rw [htot]
    rw [hsum_c] at h1
    change _ ∣ wronskian (f ∘ i_max.succAbove)
    rw [hswap]
    exact dvd_mul_of_dvd_right h1 _
  -- Combine coprime divisors `X^E0 * (1 - X)^E1 ∣ W`.
  let E0 := (∑ i : Fin (n + 1), b' i) * r - n * (n - 1) / 2
  let E1 := (∑ i : Fin (n + 1), c' i) * r - n * (n - 1) / 2
  have hcop : IsCoprime (X ^ E0 : (ZMod p)[X]) ((1 - X) ^ E1) :=
    (isCoprime_X_one_sub_X (ZMod p)).pow
  have hprod_dvd : X ^ E0 * (1 - X) ^ E1 ∣ W := hcop.mul_dvd hX_dvd h1X_dvd
  have hdeg_prod : (X ^ E0 * (1 - X) ^ E1 : (ZMod p)[X]).natDegree = E0 + E1 := by
    have h1x_deg : (1 - X : (ZMod p)[X]).natDegree = 1 := by
      have h1x_eq : (1 - X : (ZMod p)[X]) = -(X - C 1) := by rw [map_one]; ring
      rw [h1x_eq, Polynomial.natDegree_neg, Polynomial.natDegree_X_sub_C]
    have hpow_ne : ((1 - X : (ZMod p)[X]) ^ E1) ≠ 0 := by
      apply pow_ne_zero
      intro h; have := congrArg (fun q : (ZMod p)[X] => q.coeff 0) h; simp at this
    rw [Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hpow_ne,
      Polynomial.natDegree_X_pow, Polynomial.natDegree_pow, h1x_deg, mul_one]
  have hle_deg : E0 + E1 ≤ W.natDegree := by
    rw [← hdeg_prod]
    exact Polynomial.natDegree_le_of_dvd hprod_dvd hWne
  -- Deduce `m * r ≤ n * (A - 1) + n * (n - 1) / 2` and contradict `hbk_arith_contradiction`.
  have hSb_add_Sc : ∑ i : Fin (n + 1), (b' i + c' i) =
      (∑ i : Fin (n + 1), b' i) + ∑ i : Fin (n + 1), c' i := Finset.sum_add_distrib
  have hm_le_sum : m ≤ ∑ i : Fin (n + 1), (b' i + c' i) :=
    Finset.single_le_sum (f := fun i : Fin (n + 1) => b' i + c' i)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i_max)
  have hineq : m * r ≤ n * (A - 1) + n * (n - 1) / 2 := by
    have hle1 : E0 + E1 ≤
        n * (A - 1) + ((∑ i : Fin (n + 1), (b' i + c' i)) - m) * r - n * (n - 1) / 2 :=
      hle_deg.trans hWdeg
    dsimp [E0, E1] at hle1
    have hsub : ((∑ i : Fin (n + 1), (b' i + c' i)) - m) * r =
        (∑ i : Fin (n + 1), b' i) * r + (∑ i : Fin (n + 1), c' i) * r - m * r := by
      rw [hSb_add_Sc, Nat.sub_mul, Nat.add_mul]
    rw [hsub] at hle1
    have hm_r_le : m * r ≤ (∑ i : Fin (n + 1), b' i) * r + (∑ i : Fin (n + 1), c' i) * r := by
      rw [← Nat.add_mul, ← hSb_add_Sc]
      exact Nat.mul_le_mul_right r hm_le_sum
    have hz_le_y : n * (n - 1) / 2 ≤ n * (A - 1) := by
      have hM2_le_A : M ^ 2 ≤ A := by
        rw [hA]
        refine (Nat.le_div_iff_mul_le (by omega : 0 < M)).mpr ?_
        calc
          M ^ 2 * M = M ^ 3 := by ring
          _ ≤ r := hM3
      have hn_le_A1 : n ≤ A - 1 := by
        have h2n_le : 2 * n ≤ (M - 1) * (M + 2) :=
          hn_bound.trans (Nat.mul_le_mul (by omega) (by omega))
        have hsq : (M - 1) * (M + 2) ≤ 2 * (M ^ 2 - 1) := by
          have h1 : (M - 1) * (M + 2) + 2 = M ^ 2 + M := by
            cases M with
            | zero => omega
            | succ k => simp only [Nat.add_sub_cancel]; ring
          have h2 : M ≤ M ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) M
          have h3 : 1 ≤ M ^ 2 := by nlinarith
          omega
        omega
      calc
        n * (n - 1) / 2 ≤ n * (n - 1) := Nat.div_le_self _ 2
        _ ≤ n * (A - 1) := Nat.mul_le_mul_left n (by omega)
    omega
  exact hbk_arith_contradiction hM4 hM3 hA hm1 hmM hn_bound hineq

/-! ### Section 3: Vanishing Linear System and Subgroup Shift Intersection Bound -/

private lemma coeff_X_add_C_pow {K : Type*} [CommRing K] (N j : ℕ) (y : K) :
    ((X + C y) ^ N).coeff j = (N.choose j : K) * y ^ (N - j) := by
  rw [add_pow, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply]
  by_cases hj : j ≤ N
  · rw [Finset.sum_eq_single j]
    · have hre : (X : K[X]) ^ j * C y ^ (N - j) * ((N.choose j : ℕ) : K[X]) =
          C ((N.choose j : K) * y ^ (N - j)) * X ^ j := by
        rw [map_mul, map_pow, map_natCast]; ring
      rw [hre, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
    · intro k _ hkj
      have hre : (X : K[X]) ^ k * C y ^ (N - k) * ((N.choose k : ℕ) : K[X]) =
          C (y ^ (N - k) * (N.choose k : K)) * X ^ k := by
        rw [map_mul, map_pow, map_natCast]; ring
      rw [hre, Polynomial.coeff_C_mul_X_pow, ite_eq_right (fun h => False.elim ((Ne.symm hkj) h))]
    · intro hm
      exact False.elim (hm (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
  · have hlt : N < j := Nat.lt_of_not_ge hj
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul]
    apply Finset.sum_eq_zero
    intro k hk
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hre : (X : K[X]) ^ k * C y ^ (N - k) * ((N.choose k : ℕ) : K[X]) =
        C (y ^ (N - k) * (N.choose k : K)) * X ^ k := by
      rw [map_mul, map_pow, map_natCast]; ring
    rw [hre, Polynomial.coeff_C_mul_X_pow, ite_eq_right (fun h => by omega)]

private lemma coeff_C_sub_X_pow {K : Type*} [CommRing K] (N j : ℕ) (z : K) :
    ((C z - X) ^ N).coeff j = ((-1 : K) ^ j) * (N.choose j : K) * z ^ (N - j) := by
  have hsub : (C z - X : K[X]) = (-X) + C z := by ring
  rw [hsub, add_pow, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply]
  by_cases hj : j ≤ N
  · rw [Finset.sum_eq_single j]
    · have hre : (-X : K[X]) ^ j * C z ^ (N - j) * ((N.choose j : ℕ) : K[X]) =
          C (((-1 : K) ^ j) * (N.choose j : K) * z ^ (N - j)) * X ^ j := by
        rw [neg_eq_neg_one_mul, mul_pow, map_mul, map_mul, map_pow, map_pow, map_neg,
          map_one, map_natCast]
        ring
      rw [hre, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
    · intro k _ hkj
      have hre : (-X : K[X]) ^ k * C z ^ (N - k) * ((N.choose k : ℕ) : K[X]) =
          C (((-1 : K) ^ k) * (N.choose k : K) * z ^ (N - k)) * X ^ k := by
        rw [neg_eq_neg_one_mul, mul_pow, map_mul, map_mul, map_pow, map_pow, map_neg,
          map_one, map_natCast]
        ring
      rw [hre, Polynomial.coeff_C_mul_X_pow, ite_eq_right (fun h => False.elim ((Ne.symm hkj) h))]
    · intro hm
      exact False.elim (hm (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
  · have hlt : N < j := Nat.lt_of_not_ge hj
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero, zero_mul]
    apply Finset.sum_eq_zero
    intro k hk
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hre : (-X : K[X]) ^ k * C z ^ (N - k) * ((N.choose k : ℕ) : K[X]) =
        C (((-1 : K) ^ k) * (N.choose k : K) * z ^ (N - k)) * X ^ k := by
      rw [neg_eq_neg_one_mul, mul_pow, map_mul, map_mul, map_pow, map_pow, map_neg,
        map_one, map_natCast]
      ring
    rw [hre, Polynomial.coeff_C_mul_X_pow, ite_eq_right (fun h => by omega)]

/-- Basis polynomial capturing `y^k (1 - y)^k` times the `k`-th Taylor coefficient at `y`. -/
def hbkShiftTerm {p : ℕ} (r : ℕ) (c₀ c₁ : ZMod p) (k a b c : ℕ) : (ZMod p)[X] :=
  C (c₀ ^ b * c₁ ^ c) *
    ∑ i ∈ Finset.range (k + 1),
      C (((-1 : ZMod p) ^ (k - i)) * (((a + b * r).choose i : ℕ) : ZMod p) *
        (((c * r).choose (k - i) : ℕ) : ZMod p)) *
        X ^ (a + k - i) * (1 - X) ^ i

private lemma natDegree_hbkShiftTerm_le {p : ℕ} (r : ℕ) (c₀ c₁ : ZMod p) (k a b c : ℕ) :
    (hbkShiftTerm r c₀ c₁ k a b c).natDegree ≤ a + k := by
  unfold hbkShiftTerm
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, ?_⟩
  intro i hi
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h1 : (C (((-1 : ZMod p) ^ (k - i)) * (((a + b * r).choose i : ℕ) : ZMod p) *
      (((c * r).choose (k - i) : ℕ) : ZMod p)) * X ^ (a + k - i)).natDegree ≤ a + k - i :=
    (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le _)
  have h2 : ((1 - X : (ZMod p)[X]) ^ i).natDegree ≤ i := by
    refine (Polynomial.natDegree_pow_le).trans ?_
    have h1x : (1 - X : (ZMod p)[X]).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
    simpa using Nat.mul_le_mul_left i h1x
  refine (Polynomial.natDegree_mul_le).trans ((Nat.add_le_add h1 h2).trans ?_)
  omega

private lemma eval_finset_sum {K : Type*} [CommRing K] {ι : Type*}
    (s : Finset ι) (f : ι → K[X]) (y : K) :
    (∑ i ∈ s, f i).eval y = ∑ i ∈ s, (f i).eval y := by
  rw [← Polynomial.coe_evalRingHom, map_sum]

private lemma eval_hbkShiftTerm {p : ℕ} (r : ℕ) (c₀ c₁ y : ZMod p)
    (hy0 : y ^ r = c₀) (hy1 : (1 - y) ^ r = c₁) (k a b c : ℕ) :
    (hbkShiftTerm r c₀ c₁ k a b c).eval y =
      y ^ k * (1 - y) ^ k *
        ((X ^ (a + b * r) * (1 - X : (ZMod p)[X]) ^ (c * r)).comp (X + C y)).coeff k := by
  have hcomp : (X ^ (a + b * r) * (1 - X : (ZMod p)[X]) ^ (c * r)).comp (X + C y) =
      (X + C y) ^ (a + b * r) * (C (1 - y) - X) ^ (c * r) := by
    rw [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.sub_comp, Polynomial.one_comp, Polynomial.X_comp, map_sub, map_one]
    congr 2
    ring
  have hanti := Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (((X : (ZMod p)[X]) + C y) ^ (a + b * r)).coeff i *
      ((C (1 - y) - (X : (ZMod p)[X])) ^ (c * r)).coeff j) k
  rw [hcomp, Polynomial.coeff_mul, hanti, Finset.mul_sum]
  unfold hbkShiftTerm
  rw [Polynomial.eval_mul, Polynomial.eval_C, eval_finset_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [coeff_X_add_C_pow, coeff_C_sub_X_pow]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_sub, Polynomial.eval_one]
  by_cases h1 : i ≤ a + b * r
  · by_cases h2 : k - i ≤ c * r
    · have hyb : y ^ k * y ^ (a + b * r - i) = c₀ ^ b * y ^ (a + k - i) := by
        rw [← pow_add, ← hy0, ← pow_mul, ← pow_add]
        congr 1
        rw [mul_comm r b]
        omega
      have hyc : (1 - y) ^ k * (1 - y) ^ (c * r - (k - i)) = c₁ ^ c * (1 - y) ^ i := by
        rw [← pow_add, ← hy1, ← pow_mul, ← pow_add]
        congr 1
        rw [mul_comm r c]
        omega
      calc
        c₀ ^ b * c₁ ^ c *
            (((-1 : ZMod p) ^ (k - i) * ↑((a + b * r).choose i) * ↑((c * r).choose (k - i))) *
              y ^ (a + k - i) * (1 - y) ^ i)
            = ((-1 : ZMod p) ^ (k - i) * ↑((a + b * r).choose i) * ↑((c * r).choose (k - i))) *
                (c₀ ^ b * y ^ (a + k - i)) * (c₁ ^ c * (1 - y) ^ i) := by ring
        _ = ((-1 : ZMod p) ^ (k - i) * ↑((a + b * r).choose i) * ↑((c * r).choose (k - i))) *
              (y ^ k * y ^ (a + b * r - i)) *
              ((1 - y) ^ k * (1 - y) ^ (c * r - (k - i))) := by rw [hyb, hyc]
        _ = y ^ k * (1 - y) ^ k *
              (↑((a + b * r).choose i) * y ^ (a + b * r - i) *
                ((-1 : ZMod p) ^ (k - i) * ↑((c * r).choose (k - i)) *
                  (1 - y) ^ (c * r - (k - i)))) := by
              ring
    · have hch2 : (c * r).choose (k - i) = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h2)
      simp [hch2]
  · have hch1 : (a + b * r).choose i = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h1)
    simp [hch1]

/-- Stepanov root-counting bound for `{y ∈ ZMod p : y^r = c₀ ∧ (1 - y)^r = c₁}` (`r^4 < p^3`). -/
theorem stepanov_root_intersection_bound {p r : ℕ} [Fact p.Prime]
    (hr : 1 ≤ r) (hrp : r ^ 4 < p ^ 3)
    {c₀ c₁ : ZMod p} (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0)
    (S : Finset (ZMod p)) (hS : ∀ y ∈ S, y ^ r = c₀ ∧ (1 - y) ^ r = c₁) :
    S.card ^ 3 ≤ 216 * r ^ 2 := by
  by_cases hr64 : r < 64
  · have hcard : S.card ≤ r := by
      have hne : (X ^ r - C c₀ : (ZMod p)[X]) ≠ 0 := by
        intro h
        have hlc := congrArg (fun q : (ZMod p)[X] => q.coeff r) h
        have hc0 : (C c₀ : (ZMod p)[X]).coeff r = 0 := by
          rw [Polynomial.coeff_C, ite_eq_right (fun h => by omega)]
        simp [hc0] at hlc
      have hdvd : ∀ y ∈ S, (X - C y) ∣ (X ^ r - C c₀ : (ZMod p)[X]) := by
        intro y hy
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_C, (hS y hy).1, sub_self]
      have hcop : (S : Set (ZMod p)).Pairwise (fun a b => IsCoprime (X - C a) (X - C b)) := by
        intro a _ b _ hab
        exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hab))
      have hprod := Finset.prod_dvd_of_coprime hcop hdvd
      have hle := Polynomial.natDegree_le_of_dvd hprod hne
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun a _ => Polynomial.monic_X_sub_C a)] at hle
      simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one] at hle
      have hdeg : (X ^ r - C c₀ : (ZMod p)[X]).natDegree ≤ r :=
        (Polynomial.natDegree_sub_le _ _).trans
          (max_le (Polynomial.natDegree_X_pow_le r) (by simp))
      exact hle.trans hdeg
    calc
      S.card ^ 3 ≤ r ^ 3 := Nat.pow_le_pow_left hcard 3
      _ = r * r ^ 2 := by ring
      _ ≤ 216 * r ^ 2 := Nat.mul_le_mul_right _ (by omega)
  -- Main case: `64 ≤ r`. Choose `M = floor(r^(1/3))` via maximal cube `M^3 ≤ r`.
  have hr64' : 64 ≤ r := by omega
  have hexM : ∃ M : ℕ, 4 ≤ M ∧ M ^ 3 ≤ r ∧ r < (M + 1) ^ 3 := by
    let T := (Finset.range (r + 1)).filter (fun m => m ^ 3 ≤ r)
    have h4mem : 4 ∈ T := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
    let M := T.max' ⟨4, h4mem⟩
    have hMmem : M ∈ T := Finset.max'_mem T ⟨4, h4mem⟩
    have hM4 : 4 ≤ M := Finset.le_max' T 4 h4mem
    have hM3 : M ^ 3 ≤ r := (Finset.mem_filter.mp hMmem).2
    have hM1 : r < (M + 1) ^ 3 := by
      by_contra hle
      push Not at hle
      have hlt_r : M + 1 < r + 1 := by
        have h1 : M + 1 ≤ (M + 1) ^ 3 := Nat.le_self_pow (by decide : 3 ≠ 0) (M + 1)
        omega
      have hmem1 : M + 1 ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt_r, hle⟩
      have := Finset.le_max' T (M + 1) hmem1
      omega
    exact ⟨M, hM4, hM3, hM1⟩
  rcases hexM with ⟨M, hM4, hM3, hM1⟩
  let A : ℕ := r / M
  let D : ℕ := M ^ 2 / 4
  have hMpos : 0 < M := by omega
  have hA_ge_M2 : M ^ 2 ≤ A := by
    rw [show A = r / M from rfl]
    refine (Nat.le_div_iff_mul_le hMpos).mpr ?_
    calc
      M ^ 2 * M = M ^ 3 := by ring
      _ ≤ r := hM3
  have hA1 : 1 ≤ A := by
    have : 1 ≤ M ^ 2 := by nlinarith
    omega
  have hD_pos : 0 < D := by
    have : 16 ≤ M ^ 2 := by nlinarith
    dsimp [D]
    omega
  -- Construct the linear system `T : V ->ₗ[ZMod p] W` forcing `R_k(lam) = 0` for `k < D`.
  let V := Fin A × {x // x ∈ triSet M} → ZMod p
  let W := (k : Fin D) × Fin (A + k.val) → ZMod p
  let T : V →ₗ[ZMod p] W :=
    { toFun := fun lam ⟨k, j⟩ =>
        (∑ idx : Fin A × {x // x ∈ triSet M},
          C (lam idx) * hbkShiftTerm r c₀ c₁ k.val idx.1.val idx.2.val.1 idx.2.val.2).coeff j.val
      map_add' := fun lam₁ lam₂ => by
        ext ⟨k, j⟩
        change (∑ idx, C (lam₁ idx + lam₂ idx) * _).coeff j.val =
          (∑ idx, C (lam₁ idx) * _).coeff j.val + (∑ idx, C (lam₂ idx) * _).coeff j.val
        simp_rw [map_add, add_mul, Finset.sum_add_distrib, Polynomial.coeff_add]
      map_smul' := fun c lam => by
        ext ⟨k, j⟩
        change (∑ idx, C (c * lam idx) * _).coeff j.val =
          c * (∑ idx, C (lam idx) * _).coeff j.val
        simp_rw [map_mul, mul_assoc, ← Finset.mul_sum, Polynomial.coeff_C_mul] }
  -- Compare `finrank W < finrank V`.
  have hdim_V : Module.finrank (ZMod p) V = A * (triSet M).card := by
    rw [Module.finrank_pi_fintype]
    simp [Module.finrank_self, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
  have hdim_W : Module.finrank (ZMod p) W = ∑ k : Fin D, (A + k.val) := by
    rw [Module.finrank_pi_fintype]
    simp [Module.finrank_self, Fintype.card_sigma]
  have hdim_lt : Module.finrank (ZMod p) W < Module.finrank (ZMod p) V := by
    rw [hdim_V, hdim_W, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul,
      sum_fin_val_eq_tri D]
    have htri := two_mul_card_triSet M
    have h4D : 4 * D ≤ M ^ 2 := Nat.mul_div_le (M ^ 2) 4
    have hD_le_A : 4 * D ≤ A := h4D.trans hA_ge_M2
    have h2 : 2 * (D * (D - 1) / 2) ≤ D * D :=
      (Nat.mul_div_le _ 2).trans (Nat.mul_le_mul_left D (Nat.sub_le D 1))
    have hDD : 4 * (D * D) ≤ D * A := by
      calc
        4 * (D * D) = D * (4 * D) := by ring
        _ ≤ D * A := Nat.mul_le_mul_left D hD_le_A
    have hDA : 4 * (D * A) ≤ M ^ 2 * A := by
      calc
        4 * (D * A) = (4 * D) * A := by ring
        _ ≤ M ^ 2 * A := Nat.mul_le_mul_right A h4D
    have hRHS : 8 * (A * (triSet M).card) = 4 * A * (M * (M + 1)) := by
      calc
        8 * (A * (triSet M).card) = 4 * A * (2 * (triSet M).card) := by ring
        _ = 4 * A * (M * (M + 1)) := by rw [htri]
    have hLHS : 8 * (D * A + D * (D - 1) / 2) ≤ 9 * (D * A) := by omega
    have hcmp : 9 * (D * A) < 4 * A * (M * (M + 1)) := by
      have : 4 * (9 * (D * A)) ≤ 9 * (M ^ 2 * A) := by linarith
      have : 9 * (M ^ 2 * A) < 4 * (4 * A * (M * (M + 1))) := by nlinarith
      omega
    omega
  -- Obtain a nonzero kernel vector `lam`.
  have hker : LinearMap.ker T ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective T := LinearMap.ker_eq_bot.mp hbot
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    omega
  rcases Submodule.exists_mem_ne_zero_of_ne_bot hker with ⟨lam, hlam_ker, hlam_ne⟩
  have hTlam : T lam = 0 := LinearMap.mem_ker.mp hlam_ker
  -- Prove `(X - C y)^D ∣ hbkPoly r A M lam` for every `y ∈ S`.
  have hvanish : ∀ y ∈ S, (X - C y) ^ D ∣ hbkPoly r A M lam := by
    intro y hy
    rw [Polynomial.X_sub_C_pow_dvd_iff, Polynomial.X_pow_dvd_iff]
    intro k hk
    have hy0 : y ≠ 0 := by
      intro h0
      have hpow : y ^ r = 0 := by rw [h0, zero_pow (by omega : r ≠ 0)]
      exact hc₀ ((hS y hy).1.symm.trans hpow)
    have hy1 : 1 - y ≠ 0 := by
      intro h0
      have hpow : (1 - y) ^ r = 0 := by rw [h0, zero_pow (by omega : r ≠ 0)]
      exact hc₁ ((hS y hy).2.symm.trans hpow)
    let Rk : (ZMod p)[X] :=
      ∑ idx : Fin A × {x // x ∈ triSet M},
        C (lam idx) * hbkShiftTerm r c₀ c₁ k idx.1.val idx.2.val.1 idx.2.val.2
    have hRk_zero : Rk = 0 := by
      ext m
      rw [Polynomial.coeff_zero]
      by_cases hm : m < A + k
      · exact congrFun hTlam ⟨⟨k, hk⟩, ⟨m, hm⟩⟩
      · apply Polynomial.coeff_eq_zero_of_natDegree_lt
        have hle_m : A + k ≤ m := Nat.le_of_not_lt hm
        refine lt_of_le_of_lt ?_ (lt_of_lt_of_le (by omega : A - 1 + k < A + k) hle_m)
        refine (Polynomial.natDegree_sum_le _ _).trans ?_
        rw [Finset.fold_max_le]
        refine ⟨Nat.zero_le _, ?_⟩
        rintro ⟨a, ⟨⟨b, c⟩, hbc⟩⟩ _
        refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
        exact (natDegree_hbkShiftTerm_le r c₀ c₁ k a.val b c).trans (by omega)
    have hident : y ^ k * (1 - y) ^ k * ((hbkPoly r A M lam).comp (X + C y)).coeff k =
        Rk.eval y := by
      have hsum_comp : ∀ (s : Finset (Fin A × {x // x ∈ triSet M}))
          (g : Fin A × {x // x ∈ triSet M} → (ZMod p)[X]),
          (∑ idx ∈ s, g idx).comp (X + C y) = ∑ idx ∈ s, (g idx).comp (X + C y) := by
        intro s g
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert x s hx ih => rw [Finset.sum_insert hx, Polynomial.add_comp, ih, Finset.sum_insert hx]
      dsimp [hbkPoly, Rk]
      rw [hsum_comp, ← Polynomial.lcoeff_apply, map_sum, Finset.mul_sum, eval_finset_sum]
      refine Finset.sum_congr rfl fun idx _ => ?_
      simp only [Polynomial.lcoeff_apply]
      rw [mul_assoc (C (lam idx)), Polynomial.mul_comp, Polynomial.C_comp, Polynomial.coeff_C_mul,
        Polynomial.eval_mul, Polynomial.eval_C,
        eval_hbkShiftTerm r c₀ c₁ y (hS y hy).1 (hS y hy).2 k idx.1.val idx.2.val.1 idx.2.val.2]
      ring
    rw [hRk_zero, Polynomial.eval_zero] at hident
    exact (mul_eq_zero.mp hident).resolve_left (mul_ne_zero (pow_ne_zero k hy0) (pow_ne_zero k hy1))
  -- Apply root multiplicity degree count and `hbkPoly_ne_zero`.
  have hPhi_ne : hbkPoly r A M lam ≠ 0 := hbkPoly_ne_zero hM4 hM3 rfl hrp lam hlam_ne
  have hcop : (S : Set (ZMod p)).Pairwise
      (fun a b => IsCoprime ((X - C a) ^ D) ((X - C b) ^ D)) := by
    intro a _ b _ hab
    exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hab))).pow
  have hprod_dvd : (∏ y ∈ S, (X - C y) ^ D) ∣ hbkPoly r A M lam :=
    Finset.prod_dvd_of_coprime hcop hvanish
  have hDS : D * S.card ≤ (hbkPoly r A M lam).natDegree := by
    have hle := Polynomial.natDegree_le_of_dvd hprod_dvd hPhi_ne
    rw [Polynomial.natDegree_prod_of_monic S (fun y => (X - C y) ^ D)
      (fun y _ => (Polynomial.monic_X_sub_C y).pow D)] at hle
    simpa [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_comm] using hle
  have hdeg_le : (hbkPoly r A M lam).natDegree ≤ M * r := by
    have h1 := natDegree_hbkPoly_le r A M hA1 (by omega) lam
    have hAM : A * M ≤ r := Nat.div_mul_le_self r M
    have hA_le : A ≤ r := le_trans (Nat.le_mul_of_pos_right A hMpos) hAM
    have hMr : (M - 1) * r + r = M * r := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ M)]
    omega
  have hDS_le : D * S.card ≤ M * r := hDS.trans hdeg_le
  -- Deduce `S.card^3 ≤ 216 * r^2`.
  by_cases hM5 : M = 4
  · subst hM5
    have hD4 : D = 4 := by decide
    rw [hD4] at hDS_le
    have hSr : S.card ≤ r := by omega
    have hr125 : r < 125 := by simpa using hM1
    calc
      S.card ^ 3 ≤ r ^ 3 := Nat.pow_le_pow_left hSr 3
      _ = r * r ^ 2 := by ring
      _ ≤ 216 * r ^ 2 := Nat.mul_le_mul_right _ (by omega)
  · have hM5' : 5 ≤ M := by omega
    have h4D : M ^ 2 - 3 ≤ 4 * D := by
      dsimp [D]
      omega
    have hS4 : (M ^ 2 - 3) * S.card ≤ 4 * M * r := by
      calc
        (M ^ 2 - 3) * S.card ≤ (4 * D) * S.card := Nat.mul_le_mul_right _ h4D
        _ = 4 * (D * S.card) := by ring
        _ ≤ 4 * (M * r) := Nat.mul_le_mul_left 4 hDS_le
        _ = 4 * M * r := by ring
    have hcub : (M ^ 2 - 3) ^ 3 * S.card ^ 3 ≤ 64 * M ^ 3 * r ^ 3 := by
      calc
        (M ^ 2 - 3) ^ 3 * S.card ^ 3 = ((M ^ 2 - 3) * S.card) ^ 3 := (mul_pow _ _ 3).symm
        _ ≤ (4 * M * r) ^ 3 := Nat.pow_le_pow_left hS4 3
        _ = 64 * M ^ 3 * r ^ 3 := by ring
    have hpoly : 64 * M ^ 3 * (M + 1) ^ 3 ≤ 216 * (M ^ 2 - 3) ^ 3 := by
      let t : ℕ := M - 5
      have hMt : M = t + 5 := by omega
      have hMsq : M ^ 2 - 3 = t ^ 2 + 10 * t + 22 := by
        rw [hMt]
        have h1 : (t + 5) ^ 2 = (t ^ 2 + 10 * t + 22) + 3 := by ring
        rw [h1, Nat.add_sub_cancel]
      rw [hMsq, hMt, show t + 5 + 1 = t + 6 by omega]
      have hid : 216 * (t ^ 2 + 10 * t + 22) ^ 3 =
          64 * (t + 5) ^ 3 * (t + 6) ^ 3 +
            (152 * t ^ 6 + 4368 * t ^ 5 + 50064 * t ^ 4 + 289216 * t ^ 3 +
              869472 * t ^ 2 + 1235520 * t + 571968) := by ring
      rw [hid]
      exact Nat.le_add_right _ _
    have hpos_m : 0 < (M ^ 2 - 3) ^ 3 := by
      have hM2 : 25 ≤ M ^ 2 := by nlinarith
      have hsub : 0 < M ^ 2 - 3 := by omega
      positivity
    apply Nat.le_of_mul_le_mul_left _ hpos_m
    calc
      (M ^ 2 - 3) ^ 3 * S.card ^ 3 ≤ 64 * M ^ 3 * r ^ 3 := hcub
      _ = 64 * M ^ 3 * r * r ^ 2 := by ring
      _ ≤ 64 * M ^ 3 * (M + 1) ^ 3 * r ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hM1.le)
      _ ≤ 216 * (M ^ 2 - 3) ^ 3 * r ^ 2 := Nat.mul_le_mul_right _ hpoly
      _ = (M ^ 2 - 3) ^ 3 * (216 * r ^ 2) := by ring

/-- Underlying finset of elements of `ZMod p` belonging to a multiplicative subgroup `H`. -/
def subgroupFinset {p : ℕ} [NeZero p] (H : Subgroup (ZMod p)ˣ)
    [DecidablePred fun x : ZMod p => ∃ u : H, (u.1 : ZMod p) = x] :
    Finset (ZMod p) :=
  Finset.univ.filter fun x : ZMod p => ∃ u : H, (u.1 : ZMod p) = x

lemma mem_subgroupFinset {p : ℕ} [NeZero p] (H : Subgroup (ZMod p)ˣ)
    [DecidablePred fun x : ZMod p => ∃ u : H, (u.1 : ZMod p) = x] {x : ZMod p} :
    x ∈ subgroupFinset H ↔ ∃ u : H, (u.1 : ZMod p) = x := by
  simp [subgroupFinset]

lemma card_subgroupFinset {p : ℕ} [NeZero p] (H : Subgroup (ZMod p)ˣ)
    [DecidablePred fun x : ZMod p => ∃ u : H, (u.1 : ZMod p) = x] :
    (subgroupFinset H).card = Nat.card H := by
  classical
  have hinj : Function.Injective (fun u : H => (u.1 : ZMod p)) := fun u v h =>
    Subtype.ext (Units.ext h)
  have himg : (Finset.univ : Finset H).image (fun u : H => (u.1 : ZMod p)) = subgroupFinset H := by
    ext x
    simp [subgroupFinset]
  rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Nat.card_eq_fintype_card]

lemma pow_card_eq_one_of_mem_subgroupFinset {p : ℕ} [NeZero p] (H : Subgroup (ZMod p)ˣ)
    [DecidablePred fun x : ZMod p => ∃ u : H, (u.1 : ZMod p) = x]
    {x : ZMod p} (hx : x ∈ subgroupFinset H) :
    x ^ Nat.card H = 1 := by
  classical
  obtain ⟨u, rfl⟩ := (mem_subgroupFinset H).mp hx
  have hu : u ^ Nat.card H = 1 := by
    rw [Nat.card_eq_fintype_card]
    exact pow_card_eq_one (x := u)
  have hval := congrArg (fun v : H => (v.1 : ZMod p)) hu
  simpa only [Subgroup.coe_pow, Units.val_pow_eq_pow_val, OneMemClass.coe_one, Units.val_one] using hval

/-- Stepanov / Garcia-Voloch shift intersection bound for multiplicative subgroups of `(ZMod p)ˣ`. -/
theorem stepanov_subgroup_shift_bound {p : ℕ} [Fact p.Prime]
    (H : Subgroup (ZMod p)ˣ)
    [DecidablePred fun x : ZMod p => ∃ u : H, (u.1 : ZMod p) = x]
    (hrp : (Nat.card H) ^ 4 < p ^ 3) {t : ZMod p} (ht : t ≠ 0) :
    ((subgroupFinset H).filter (fun x => x - t ∈ subgroupFinset H)).card ^ 3 ≤
      216 * (Nat.card H) ^ 2 := by
  let r := Nat.card H
  have hr : 1 ≤ r := Nat.card_pos
  let S₀ := (subgroupFinset H).filter (fun x => x - t ∈ subgroupFinset H)
  let f : ZMod p → ZMod p := fun x => x * t⁻¹
  have hf_inj : Function.Injective f := fun x y hxy => mul_right_cancel₀ (inv_ne_zero ht) hxy
  let S := S₀.image f
  have hcard : S.card = S₀.card := Finset.card_image_of_injective S₀ hf_inj
  rw [← hcard]
  refine stepanov_root_intersection_bound (r := r) hr hrp
    (c₀ := (t⁻¹) ^ r) (c₁ := (-t⁻¹) ^ r)
    (pow_ne_zero r (inv_ne_zero ht)) (pow_ne_zero r (neg_ne_zero.mpr (inv_ne_zero ht))) S ?_
  intro y hy
  rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
  have hx1 : x ∈ subgroupFinset H := (Finset.mem_filter.mp hx).1
  have hx2 : x - t ∈ subgroupFinset H := (Finset.mem_filter.mp hx).2
  constructor
  · dsimp [f]
    rw [mul_pow, pow_card_eq_one_of_mem_subgroupFinset H hx1, one_mul]
  · have h1m : 1 - f x = (x - t) * (-t⁻¹) := by
      dsimp [f]
      have htt : t * t⁻¹ = 1 := mul_inv_cancel₀ ht
      linear_combination -htt
    rw [h1m, mul_pow, pow_card_eq_one_of_mem_subgroupFinset H hx2, one_mul]

/-- Real-valued form: `|{x ∈ H : x - t ∈ H}| ≤ 6 * |H|^(2/3)` for `|H|^4 < p^3`. -/
theorem stepanov_subgroup_shift_bound_real {p : ℕ} [Fact p.Prime]
    (H : Subgroup (ZMod p)ˣ)
    [DecidablePred fun x : ZMod p => ∃ u : H, (u.1 : ZMod p) = x]
    (hrp : (Nat.card H) ^ 4 < p ^ 3) {t : ZMod p} (ht : t ≠ 0) :
    (((subgroupFinset H).filter (fun x => x - t ∈ subgroupFinset H)).card : ℝ) ≤
      6 * (Nat.card H : ℝ) ^ ((2 : ℝ) / 3) := by
  have hnat := stepanov_subgroup_shift_bound H hrp ht
  have hreal : ((((subgroupFinset H).filter (fun x => x - t ∈ subgroupFinset H)).card : ℝ)) ^ 3 ≤
      (6 * (Nat.card H : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 := by
    have hr0 : (0 : ℝ) ≤ (Nat.card H : ℝ) := Nat.cast_nonneg _
    rw [mul_pow, ← Real.rpow_natCast ((Nat.card H : ℝ) ^ ((2 : ℝ) / 3)) 3, ← Real.rpow_mul hr0]
    norm_num
    exact_mod_cast hnat
  exact le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity) hreal

/-! ### Section 4: Additive Energy, Sumset Growth, and Sub-Square-Root Exponential Sum Bound -/

private lemma addEnergy_eq_sum_diffCount_sq {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) :
    A.addEnergy A = ∑ d : G, (A.filter (fun x => x - d ∈ A)).card ^ 2 := by
  classical
  have hdiff : ∀ d : G, (A.filter (fun x => x - d ∈ A)).card =
      ((A ×ˢ A).filter (fun p => p.1 - p.2 = d)).card := by
    intro d
    symm
    apply Finset.card_bij' (fun p _ => p.1) (fun x _ => (x, x - d))
    · rintro ⟨x, y⟩ h
      simp only [Finset.mem_filter, Finset.mem_product] at h ⊢
      rw [← h.2, sub_sub_cancel]
      exact h.1
    · intro x hx
      obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx1, hx2⟩, sub_sub_cancel x d⟩
    · rintro ⟨x, y⟩ h
      have he : x - y = d := (Finset.mem_filter.mp h).2
      exact Prod.ext rfl (by rw [← he, sub_sub_cancel])
    · exact fun _ _ => rfl
  have hsum : ∀ s : G, (A.filter (fun x => s - x ∈ A)).card =
      ((A ×ˢ A).filter (fun p => p.1 + p.2 = s)).card := by
    intro s
    symm
    apply Finset.card_bij' (fun p _ => p.1) (fun x _ => (x, s - x))
    · rintro ⟨x, y⟩ h
      simp only [Finset.mem_filter, Finset.mem_product] at h ⊢
      rw [← h.2, add_sub_cancel_left]
      exact h.1
    · intro x hx
      obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx1, hx2⟩, add_sub_cancel _ _⟩
    · rintro ⟨x, y⟩ h
      have he : x + y = s := (Finset.mem_filter.mp h).2
      exact Prod.ext rfl (by rw [← he, add_sub_cancel_left])
    · exact fun _ _ => rfl
  have hpair : ∀ (f : G × G → G) (g : G → ℕ),
      (∀ b, ((A ×ˢ A).filter (fun p => f p = b)).card = g b) →
      ∑ b : G, g b ^ 2 = ∑ x ∈ A, ∑ y ∈ A, g (f (x, y)) := by
    intro f g hg
    rw [← Finset.sum_product' A A (fun x y => g (f (x, y)))]
    rw [← Finset.sum_fiberwise (A ×ˢ A) f (fun p => g (f p))]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hconst : ∑ p ∈ (A ×ˢ A).filter (fun p => f p = b), g (f p) =
        ∑ _p ∈ (A ×ˢ A).filter (fun p => f p = b), g b :=
      Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
    rw [hconst, Finset.sum_const, smul_eq_mul, hg, sq]
  rw [Finset.addEnergy_eq_sum_sq]
  simp_rw [← hsum]
  rw [hpair (fun p => p.1 + p.2) _ (fun s => (hsum s).symm),
    hpair (fun p => p.1 - p.2) _ (fun d => (hdiff d).symm)]
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [show a + y - b = a - (b - y) by abel]

private lemma sum_diffCount {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) :
    ∑ d : G, (A.filter (fun x => x - d ∈ A)).card = A.card ^ 2 := by
  have hdiff : ∀ d : G, (A.filter (fun x => x - d ∈ A)).card =
      ((A ×ˢ A).filter (fun p => p.1 - p.2 = d)).card := by
    intro d
    symm
    apply Finset.card_bij' (fun p _ => p.1) (fun x _ => (x, x - d))
    · rintro ⟨x, y⟩ h
      simp only [Finset.mem_filter, Finset.mem_product] at h ⊢
      rw [← h.2, sub_sub_cancel]; exact h.1
    · intro x hx
      obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx1, hx2⟩, sub_sub_cancel x d⟩
    · rintro ⟨x, y⟩ h
      have he : x - y = d := (Finset.mem_filter.mp h).2
      exact Prod.ext rfl (by rw [← he, sub_sub_cancel])
    · exact fun _ _ => rfl
  simp_rw [hdiff]
  rw [Finset.sum_card_fiberwise_eq_card_filter, Finset.filter_true_of_mem (fun _ _ => Finset.mem_univ _),
    Finset.card_product, sq]

/-- Additive energy bound `E_2(H) <= r^2 + 6 * r^(8/3) <= 7 * r^(8/3)` for `r^4 < p^3`. -/
theorem subgroup_additiveEnergy_le {p : ℕ} [Fact p.Prime]
    (H : Subgroup (ZMod p)ˣ)
    [DecidablePred fun x : ZMod p => ∃ u : H, (u.1 : ZMod p) = x]
    (hrp : (Nat.card H) ^ 4 < p ^ 3) :
    ((subgroupFinset H).addEnergy (subgroupFinset H) : ℝ) ≤
      7 * (Nat.card H : ℝ) ^ ((8 : ℝ) / 3) := by
  let A := subgroupFinset H
  let r := Nat.card H
  have hAcard : A.card = r := card_subgroupFinset H
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Nat.card_pos (α := H))
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := by positivity
  rw [addEnergy_eq_sum_diffCount_sq A, Nat.cast_sum,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p))]
  have h0 : ((A.filter (fun x => x - 0 ∈ A)).card ^ 2 : ℝ) = (r : ℝ) ^ 2 := by
    simp [A, hAcard]
  have hrest : ∑ d ∈ Finset.univ.erase (0 : ZMod p),
      (((A.filter (fun x => x - d ∈ A)).card : ℕ) : ℝ) ^ 2 ≤
      6 * (r : ℝ) ^ ((2 : ℝ) / 3) * (r : ℝ) ^ 2 := by
    have hstep : ∑ d ∈ Finset.univ.erase (0 : ZMod p),
        (((A.filter (fun x => x - d ∈ A)).card : ℕ) : ℝ) ^ 2 ≤
        ∑ d ∈ Finset.univ.erase (0 : ZMod p),
          (6 * (r : ℝ) ^ ((2 : ℝ) / 3)) * ((A.filter (fun x => x - d ∈ A)).card : ℝ) := by
      refine Finset.sum_le_sum fun d hd => ?_
      have hd0 : d ≠ 0 := (Finset.mem_erase.mp hd).1
      rw [sq]
      exact mul_le_mul_of_nonneg_right (stepanov_subgroup_shift_bound_real H hrp hd0) (Nat.cast_nonneg _)
    refine hstep.trans ?_
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have htot : ∑ d ∈ Finset.univ.erase (0 : ZMod p),
        ((A.filter (fun x => x - d ∈ A)).card : ℝ) ≤ ∑ d : ZMod p,
        ((A.filter (fun x => x - d ∈ A)).card : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)
    refine htot.trans ?_
    rw [← Nat.cast_sum, sum_diffCount A, hAcard]
    simp
  have hr2_le : (r : ℝ) ^ 2 ≤ (r : ℝ) ^ ((8 : ℝ) / 3) := by
    rw [← Real.rpow_natCast (r : ℝ) 2]
    exact Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)
  have h83 : (r : ℝ) ^ ((2 : ℝ) / 3) * (r : ℝ) ^ 2 = (r : ℝ) ^ ((8 : ℝ) / 3) := by
    rw [← Real.rpow_natCast (r : ℝ) 2, ← Real.rpow_add (by positivity : (0 : ℝ) < r)]
    norm_num
  have h0' : (((A.filter (fun x => x - 0 ∈ A)).card ^ 2 : ℕ) : ℝ) = (r : ℝ) ^ 2 := by
    simpa [Nat.cast_pow] using h0
  rw [h0']
  have hrest' : ∑ d ∈ Finset.univ.erase (0 : ZMod p),
      (((A.filter (fun x => x - d ∈ A)).card ^ 2 : ℕ) : ℝ) ≤
      6 * (r : ℝ) ^ ((8 : ℝ) / 3) := by
    simpa only [Nat.cast_pow, mul_assoc, h83] using hrest
  linarith

/-- Sumset growth `|H + H| >= |H|^(4/3) / 7` for `|H|^4 < p^3`. -/
theorem subgroup_sumset_growth {p : ℕ} [Fact p.Prime]
    (H : Subgroup (ZMod p)ˣ)
    [DecidablePred fun x : ZMod p => ∃ u : H, (u.1 : ZMod p) = x]
    (hrp : (Nat.card H) ^ 4 < p ^ 3) :
    (Nat.card H : ℝ) ^ ((4 : ℝ) / 3) / 7 ≤ ((subgroupFinset H + subgroupFinset H).card : ℝ) := by
  let A := subgroupFinset H
  let r := Nat.card H
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (Nat.card_pos (α := H))
  have hcs : ((r : ℝ) ^ 4) ≤ ((A + A).card : ℝ) * ((A.addEnergy A : ℕ) : ℝ) := by
    have hnat := Finset.le_card_add_mul_addEnergy A A
    rw [card_subgroupFinset H] at hnat
    have hreal : ((r ^ 2 * r ^ 2 : ℕ) : ℝ) ≤ (((A + A).card * A.addEnergy A : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hreal
    linarith
  have hE := subgroup_additiveEnergy_le H hrp
  have hbound : (r : ℝ) ^ 4 ≤ ((A + A).card : ℝ) * (7 * (r : ℝ) ^ ((8 : ℝ) / 3)) :=
    hcs.trans (mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg _))
  have h4 : (r : ℝ) ^ 4 = (r : ℝ) ^ ((4 : ℝ) / 3) * (r : ℝ) ^ ((8 : ℝ) / 3) := by
    rw [← Real.rpow_add hr_pos]
    norm_num
  have hpos : (0 : ℝ) < 7 * (r : ℝ) ^ ((8 : ℝ) / 3) := by positivity
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 7)]
  nlinarith [hbound, h4, show (0 : ℝ) < (r : ℝ) ^ ((8 : ℝ) / 3) by positivity]

/-- Fourth moment of the DFT on `ZMod M` equals `M * addEnergy A`. -/
theorem zmod_dft_fourth_moment {M : ℕ} [NeZero M] (A : Finset (ZMod M)) :
    ∑ ξ : ZMod M, ‖zmodDFT A ξ‖ ^ 4 = (M : ℝ) * (A.addEnergy A : ℝ) := by
  have hsq : ∀ ξ : ZMod M, ‖zmodDFT A ξ‖ ^ 4 =
      ((zmodDFT A ξ * star (zmodDFT A ξ)) * (zmodDFT A ξ * star (zmodDFT A ξ))).re := by
    intro ξ
    have h1 : (zmodDFT A ξ * star (zmodDFT A ξ)) = ((‖zmodDFT A ξ‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [h1]
    norm_cast
    ring
  simp_rw [hsq, ← Complex.re_sum]
  have hpair : ∀ ξ : ZMod M, zmodDFT A ξ * star (zmodDFT A ξ) =
      ∑ p ∈ A ×ˢ A, zmodChar M ((p.1 - p.2) * ξ) := by
    intro ξ
    unfold zmodDFT
    rw [star_sum, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Complex.star_def, ← zmodChar_neg, ← zmodChar_add]
    congr 1
    ring
  have hexpand : ∑ ξ : ZMod M,
      (zmodDFT A ξ * star (zmodDFT A ξ)) * (zmodDFT A ξ * star (zmodDFT A ξ)) =
      ∑ p ∈ (A ×ˢ A) ×ˢ (A ×ˢ A),
        ∑ ξ : ZMod M, zmodChar M (((p.1.1 + p.2.1) - (p.1.2 + p.2.2)) * ξ) := by
    have hterm : ∀ ξ : ZMod M,
        (zmodDFT A ξ * star (zmodDFT A ξ)) * (zmodDFT A ξ * star (zmodDFT A ξ)) =
        ∑ p ∈ (A ×ˢ A) ×ˢ (A ×ˢ A),
          zmodChar M (((p.1.1 + p.2.1) - (p.1.2 + p.2.2)) * ξ) := by
      intro ξ
      rw [hpair ξ, Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← zmodChar_add]
      congr 1
      ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
  rw [hexpand]
  have horth : ∑ p ∈ (A ×ˢ A) ×ˢ (A ×ˢ A),
      ∑ ξ : ZMod M, zmodChar M (((p.1.1 + p.2.1) - (p.1.2 + p.2.2)) * ξ) =
      ((M : ℂ) * (A.addEnergy A : ℂ)) := by
    have hinner : ∀ p : (ZMod M × ZMod M) × (ZMod M × ZMod M),
        ∑ ξ : ZMod M, zmodChar M (((p.1.1 + p.2.1) - (p.1.2 + p.2.2)) * ξ) =
        if p.1.1 + p.2.1 = p.1.2 + p.2.2 then (M : ℂ) else 0 := by
      intro p
      have hsub : (p.1.1 + p.2.1) - (p.1.2 + p.2.2) = 0 ↔ p.1.1 + p.2.1 = p.1.2 + p.2.2 :=
        sub_eq_zero
      simpa only [mul_comm _ (_ : ZMod M), hsub] using
        zmodChar_sum_orthogonality (M := M) ((p.1.1 + p.2.1) - (p.1.2 + p.2.2))
    simp_rw [hinner, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    rw [mul_comm]
    rfl
  rw [horth]
  simp

private lemma zmodDFT_subgroup_scale {p : ℕ} [NeZero p] (H : Subgroup (ZMod p)ˣ)
    [DecidablePred fun x : ZMod p => ∃ u : H, (u.1 : ZMod p) = x]
    (u : H) (ξ : ZMod p) :
    zmodDFT (subgroupFinset H) ((u.1 : ZMod p) * ξ) = zmodDFT (subgroupFinset H) ξ := by
  unfold zmodDFT
  apply Finset.sum_bij (fun x _ => x * (u.1 : ZMod p))
  · intro x hx
    obtain ⟨v, rfl⟩ := (mem_subgroupFinset H).mp hx
    exact (mem_subgroupFinset H).mpr ⟨v * u, rfl⟩
  · intro x _ y _ hxy
    have hmul := congrArg (fun z => z * ((u.1⁻¹ : (ZMod p)ˣ) : ZMod p)) hxy
    simpa only [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one] using hmul
  · intro y hy
    obtain ⟨v, rfl⟩ := (mem_subgroupFinset H).mp hy
    refine ⟨((v * u⁻¹).1 : ZMod p), (mem_subgroupFinset H).mpr ⟨v * u⁻¹, rfl⟩, ?_⟩
    rw [Subgroup.coe_mul, Units.val_mul, mul_assoc, ← Units.val_mul]
    simp
  · intro x _
    congr 1
    ring

/-- Gauss-Parseval bound `‖zmodDFT H ξ‖^2 ≤ p` for any subgroup `H ≤ (ZMod p)ˣ` and `ξ ≠ 0`. -/
theorem subgroup_dft_gauss_parseval {p : ℕ} [Fact p.Prime]
    (H : Subgroup (ZMod p)ˣ)
    [DecidablePred fun x : ZMod p => ∃ u : H, (u.1 : ZMod p) = x]
    {ξ : ZMod p} (hξ : ξ ≠ 0) :
    ‖zmodDFT (subgroupFinset H) ξ‖ ^ 2 ≤ (p : ℝ) := by
  classical
  let A := subgroupFinset H
  let r := Nat.card H
  have hAcard : A.card = r := card_subgroupFinset H
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (Nat.card_pos (α := H))
  let Cset : Finset (ZMod p) := (Finset.univ : Finset H).image (fun u : H => (u.1 : ZMod p) * ξ)
  have hCsub : Cset ⊆ Finset.univ.erase (0 : ZMod p) := by
    intro η hη
    rcases Finset.mem_image.mp hη with ⟨u, _, rfl⟩
    exact Finset.mem_erase.mpr ⟨mul_ne_zero u.1.ne_zero hξ, Finset.mem_univ _⟩
  have hCcard : Cset.card = r := by
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    · intro u v huv
      exact Subtype.ext (Units.ext (mul_right_cancel₀ hξ huv))
  have hconst : ∀ η ∈ Cset, ‖zmodDFT A η‖ ^ 2 = ‖zmodDFT A ξ‖ ^ 2 := by
    intro η hη
    rcases Finset.mem_image.mp hη with ⟨u, _, rfl⟩
    rw [zmodDFT_subgroup_scale H u ξ]
  have hsum_le : (r : ℝ) * ‖zmodDFT A ξ‖ ^ 2 ≤ (p : ℝ) * (r : ℝ) := by
    have hparseval := zmod_parseval_erase_zero A
    have hle1 : (r : ℝ) * ‖zmodDFT A ξ‖ ^ 2 ≤ ∑ η ∈ Finset.univ.erase (0 : ZMod p), ‖zmodDFT A η‖ ^ 2 := by
      calc
        (r : ℝ) * ‖zmodDFT A ξ‖ ^ 2 = ∑ η ∈ Cset, ‖zmodDFT A η‖ ^ 2 := by
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, hCcard, nsmul_eq_mul]
        _ ≤ ∑ η ∈ Finset.univ.erase (0 : ZMod p), ‖zmodDFT A η‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hCsub (fun _ _ _ => sq_nonneg _)
    rw [hparseval, hAcard] at hle1
    nlinarith [sq_nonneg (r : ℝ)]
  exact le_of_mul_le_mul_right (by linarith) hr_pos

/-- Unified sub-square-root exponential sum bound for ALL subgroups `H ≤ (ZMod p)ˣ` and `ξ ≠ 0`:
    `(‖zmodDFT H ξ‖ / |H|)^4 ≤ 7 * p / |H|^(7/3)`. -/
theorem subgroup_dft_fourth_moment_stepanov {p : ℕ} [Fact p.Prime]
    (H : Subgroup (ZMod p)ˣ)
    [DecidablePred fun x : ZMod p => ∃ u : H, (u.1 : ZMod p) = x]
    {ξ : ZMod p} (hξ : ξ ≠ 0) :
    (‖zmodDFT (subgroupFinset H) ξ‖ / (Nat.card H : ℝ)) ^ 4 ≤
      7 * (p : ℝ) / (Nat.card H : ℝ) ^ ((7 : ℝ) / 3) := by
  classical
  let A := subgroupFinset H
  let r := Nat.card H
  have hAcard : A.card = r := card_subgroupFinset H
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (Nat.card_pos (α := H))
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  by_cases hrp : r ^ 4 < p ^ 3
  · -- Stepanov fourth-moment regime: `r^4 < p^3`.
    let Cset : Finset (ZMod p) := (Finset.univ : Finset H).image (fun u : H => (u.1 : ZMod p) * ξ)
    have hCsub : Cset ⊆ Finset.univ.erase (0 : ZMod p) := by
      intro η hη
      rcases Finset.mem_image.mp hη with ⟨u, _, rfl⟩
      exact Finset.mem_erase.mpr ⟨mul_ne_zero u.1.ne_zero hξ, Finset.mem_univ _⟩
    have hCcard : Cset.card = r := by
      rw [Finset.card_image_of_injective]
      · rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
      · intro u v huv
        exact Subtype.ext (Units.ext (mul_right_cancel₀ hξ huv))
    have hconst : ∀ η ∈ Cset, ‖zmodDFT A η‖ ^ 4 = ‖zmodDFT A ξ‖ ^ 4 := by
      intro η hη
      rcases Finset.mem_image.mp hη with ⟨u, _, rfl⟩
      rw [zmodDFT_subgroup_scale H u ξ]
    have h4 : (r : ℝ) * ‖zmodDFT A ξ‖ ^ 4 ≤ (p : ℝ) * (7 * (r : ℝ) ^ ((8 : ℝ) / 3)) := by
      calc
        (r : ℝ) * ‖zmodDFT A ξ‖ ^ 4 = ∑ η ∈ Cset, ‖zmodDFT A η‖ ^ 4 := by
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, hCcard, nsmul_eq_mul]
        _ ≤ ∑ η : ZMod p, ‖zmodDFT A η‖ ^ 4 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
        _ = (p : ℝ) * (A.addEnergy A : ℝ) := zmod_dft_fourth_moment A
        _ ≤ (p : ℝ) * (7 * (r : ℝ) ^ ((8 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_left (subgroup_additiveEnergy_le H hrp) hp_pos.le
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have hpow : (r : ℝ) ^ ((8 : ℝ) / 3) * (r : ℝ) ^ ((7 : ℝ) / 3) = (r : ℝ) * (r : ℝ) ^ 4 := by
      rw [← Real.rpow_add hr_pos]
      have h5 : ((8 : ℝ) / 3 + (7 : ℝ) / 3) = (5 : ℕ) := by norm_num
      rw [h5, Real.rpow_natCast]
      ring
    have hmul := mul_le_mul_of_nonneg_right h4 (by positivity : (0 : ℝ) ≤ (r : ℝ) ^ ((7 : ℝ) / 3))
    have hstep : (r : ℝ) * (‖zmodDFT A ξ‖ ^ 4 * (r : ℝ) ^ ((7 : ℝ) / 3)) ≤
        (r : ℝ) * (7 * (p : ℝ) * (r : ℝ) ^ 4) := by
      calc
        (r : ℝ) * (‖zmodDFT A ξ‖ ^ 4 * (r : ℝ) ^ ((7 : ℝ) / 3))
            = (r : ℝ) * ‖zmodDFT A ξ‖ ^ 4 * (r : ℝ) ^ ((7 : ℝ) / 3) := by ring
        _ ≤ (p : ℝ) * (7 * (r : ℝ) ^ ((8 : ℝ) / 3)) * (r : ℝ) ^ ((7 : ℝ) / 3) := hmul
        _ = 7 * (p : ℝ) * ((r : ℝ) ^ ((8 : ℝ) / 3) * (r : ℝ) ^ ((7 : ℝ) / 3)) := by ring
        _ = 7 * (p : ℝ) * ((r : ℝ) * (r : ℝ) ^ 4) := by rw [hpow]
        _ = (r : ℝ) * (7 * (p : ℝ) * (r : ℝ) ^ 4) := by ring
    exact le_of_mul_le_mul_left hstep hr_pos
  · -- Large-subgroup regime: `p^3 ≤ r^4`, handled directly by Gauss-Parseval.
    have hp3_le : (p : ℝ) ^ 3 ≤ (r : ℝ) ^ 4 := by exact_mod_cast (not_lt.mp hrp)
    have hgp := subgroup_dft_gauss_parseval H hξ
    have h4 : ‖zmodDFT A ξ‖ ^ 4 ≤ (p : ℝ) ^ 2 := by
      have hsq := mul_le_mul hgp hgp (sq_nonneg _) hp_pos.le
      linarith [show ‖zmodDFT A ξ‖ ^ 4 = (‖zmodDFT A ξ‖ ^ 2) * (‖zmodDFT A ξ‖ ^ 2) by ring,
        show (p : ℝ) ^ 2 = (p : ℝ) * (p : ℝ) by ring]
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have hpr : (p : ℝ) ≤ (r : ℝ) ^ ((4 : ℝ) / 3) := by
      have h3 : (p : ℝ) ^ 3 ≤ ((r : ℝ) ^ ((4 : ℝ) / 3)) ^ 3 := by
        rw [← Real.rpow_natCast ((r : ℝ) ^ ((4 : ℝ) / 3)) 3, ← Real.rpow_mul hr_pos.le]
        norm_num
        exact hp3_le
      exact le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity) h3
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Nat.card_pos (α := H))
    have h43_le_53 : (r : ℝ) ^ ((4 : ℝ) / 3) ≤ (r : ℝ) ^ ((5 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)
    have hp_le_r53 : (p : ℝ) ≤ (r : ℝ) ^ ((5 : ℝ) / 3) := hpr.trans h43_le_53
    have hmul : (p : ℝ) * (r : ℝ) ^ ((7 : ℝ) / 3) ≤ (r : ℝ) ^ 4 := by
      calc
        (p : ℝ) * (r : ℝ) ^ ((7 : ℝ) / 3)
            ≤ (r : ℝ) ^ ((5 : ℝ) / 3) * (r : ℝ) ^ ((7 : ℝ) / 3) :=
              mul_le_mul_of_nonneg_right hp_le_r53 (by positivity)
        _ = (r : ℝ) ^ 4 := by
          rw [← Real.rpow_add hr_pos]
          have h4' : ((5 : ℝ) / 3 + (7 : ℝ) / 3) = (4 : ℕ) := by norm_num
          rw [h4', Real.rpow_natCast]
    calc
      ‖zmodDFT A ξ‖ ^ 4 * (r : ℝ) ^ ((7 : ℝ) / 3)
          ≤ (p : ℝ) ^ 2 * (r : ℝ) ^ ((7 : ℝ) / 3) :=
            mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = (p : ℝ) * ((p : ℝ) * (r : ℝ) ^ ((7 : ℝ) / 3)) := by ring
      _ ≤ (p : ℝ) * (r : ℝ) ^ 4 := mul_le_mul_of_nonneg_left hmul hp_pos.le
      _ ≤ 7 * (p : ℝ) * (r : ℝ) ^ 4 := by nlinarith [pow_pos hr_pos 4]

/-- The subgroup generated by `2` in `(ZMod p)ˣ` for an odd prime `p`. -/
def twoSubgroup (p : ℕ) (hp : Odd p) : Subgroup (ZMod p)ˣ :=
  Subgroup.zpowers (ZMod.unitOfCoprime 2 (Nat.coprime_two_left.mpr hp))

private lemma orderOf_two_unit_eq (p : ℕ) (hp : Odd p) :
    orderOf (ZMod.unitOfCoprime 2 (Nat.coprime_two_left.mpr hp)) = orderOf (2 : ZMod p) := by
  let u : (ZMod p)ˣ := ZMod.unitOfCoprime 2 (Nat.coprime_two_left.mpr hp)
  have hu : (u : ZMod p) = (2 : ZMod p) := ZMod.coe_unitOfCoprime 2 _
  rw [← hu]
  exact (orderOf_units (y := u)).symm

private lemma natCard_twoSubgroup (p : ℕ) (hp : Odd p) :
    Nat.card (twoSubgroup p hp) = orderOf (2 : ZMod p) := by
  unfold twoSubgroup
  rw [Nat.card_zpowers, orderOf_two_unit_eq p hp]

private lemma subgroupFinset_twoSubgroup_eq_range_image (p : ℕ) [NeZero p] (hp : Odd p)
    [DecidablePred fun x : ZMod p => ∃ u : twoSubgroup p hp, (u.1 : ZMod p) = x] :
    subgroupFinset (twoSubgroup p hp) =
      (Finset.range (orderOf (2 : ZMod p))).image (fun j : ℕ => (2 : ZMod p) ^ (j + 1)) := by
  let u : (ZMod p)ˣ := ZMod.unitOfCoprime 2 (Nat.coprime_two_left.mpr hp)
  have hu : (u : ZMod p) = (2 : ZMod p) := ZMod.coe_unitOfCoprime 2 _
  have hr_pos : 0 < orderOf (2 : ZMod p) := by
    have hcop : Nat.Coprime 2 p := Nat.coprime_two_left.mpr hp
    exact orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr
      ⟨p.totient, Nat.totient_pos.mpr (NeZero.pos p), by
        have h2 : ((2 ^ p.totient : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) :=
          (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.ModEq.pow_totient hcop)
        simpa using h2⟩)
  ext x
  rw [mem_subgroupFinset, Finset.mem_image]
  constructor
  · rintro ⟨⟨v, hv⟩, rfl⟩
    rcases Subgroup.mem_zpowers_iff.mp hv with ⟨k, hk⟩
    have hord : orderOf u = orderOf (2 : ZMod p) := orderOf_two_unit_eq p hp
    have hord_pos : (0 : ℤ) < (orderOf u : ℤ) := by rw [hord]; exact_mod_cast hr_pos
    let k' : ℤ := k - 1
    let j : ℕ := (Int.emod k' (orderOf u : ℤ)).toNat
    have hm0 : 0 ≤ Int.emod k' (orderOf u : ℤ) := Int.emod_nonneg k' (ne_of_gt hord_pos)
    have hj_cast : (j : ℤ) = Int.emod k' (orderOf u : ℤ) := Int.toNat_of_nonneg hm0
    have hj_lt : j < orderOf (2 : ZMod p) := by
      have hm := Int.emod_lt_of_pos k' hord_pos
      have hj_z : (j : ℤ) < (orderOf u : ℤ) := hj_cast.symm ▸ hm
      rw [← hord]
      exact_mod_cast hj_z
    have hpow_u : u ^ k = u ^ (j + 1) := by
      have hdiv : k = (orderOf u : ℤ) * (k' / (orderOf u : ℤ)) + ((j + 1 : ℕ) : ℤ) := by
        have h1 : (orderOf u : ℤ) * (k' / (orderOf u : ℤ)) + Int.emod k' (orderOf u : ℤ) = k' :=
          Int.mul_ediv_add_emod k' (orderOf u : ℤ)
        push_cast
        linarith [h1, hj_cast, show k' = k - 1 from rfl]
      rw [hdiv, _root_.zpow_add, _root_.zpow_mul, zpow_natCast, pow_orderOf_eq_one, _root_.one_zpow,
        one_mul, zpow_natCast]
    refine ⟨j, Finset.mem_range.mpr hj_lt, ?_⟩
    have hval : (v : ZMod p) = (2 : ZMod p) ^ (j + 1) := by
      rw [← hk, hpow_u, Units.val_pow_eq_pow_val, hu]
    exact hval.symm
  · rintro ⟨j, _, rfl⟩
    refine ⟨⟨u ^ (j + 1), Subgroup.pow_mem _ (Subgroup.mem_zpowers u) (j + 1)⟩, ?_⟩
    change ((u ^ (j + 1) : (ZMod p)ˣ) : ZMod p) = (2 : ZMod p) ^ (j + 1)
    rw [Units.val_pow_eq_pow_val, hu]

/-- Sub-square-root bound on the dyadic multiplier at `L = ord_p(2)` for any odd prime `p`. -/
theorem odd_prime_dyadicMultiplier_stepanov {p : ℕ} [Fact p.Prime] (hp : Odd p)
    {ξ : ZMod p} (hξ : ξ ≠ 0) :
    |dyadicMultiplier (orderOf (2 : ZMod p)) ξ| ≤
      (7 * (p : ℝ) / (orderOf (2 : ZMod p) : ℝ) ^ ((7 : ℝ) / 3)) ^ ((1 : ℝ) / 4) := by
  classical
  let r := orderOf (2 : ZMod p)
  have hr_pos : 0 < r := by
    dsimp only [r]
    rw [← natCard_twoSubgroup p hp]
    exact Nat.card_pos
  have hr_posR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
  have hGeq : GoldbachCircleToolkit.DyadicExpSumOrbitCounting.dyadicExpSum r
      ((ξ.val : ℝ) / (p : ℝ)) = zmodDFT (subgroupFinset (twoSubgroup p hp)) ξ := by
    rw [subgroupFinset_twoSubgroup_eq_range_image p hp]
    unfold GoldbachCircleToolkit.DyadicExpSumOrbitCounting.dyadicExpSum zmodDFT
    have hinj : Set.InjOn (fun j : ℕ => (2 : ZMod p) ^ (j + 1)) (Finset.range r) := by
      intro i hi j hj hij
      have hpow : (2 : ZMod p) ^ i * (2 : ZMod p) = (2 : ZMod p) ^ j * (2 : ZMod p) := by
        simpa [pow_succ] using hij
      have hij' : (2 : ZMod p) ^ i = (2 : ZMod p) ^ j := by
        have h1 := congrArg (fun z => z * ((ZMod.unitOfCoprime 2 (Nat.coprime_two_left.mpr hp))⁻¹ : (ZMod p)ˣ).val) hpow
        have h2u : (2 : ZMod p) * ((ZMod.unitOfCoprime 2 (Nat.coprime_two_left.mpr hp))⁻¹ : (ZMod p)ˣ).val = 1 := by
          simpa [ZMod.coe_unitOfCoprime] using Units.mul_inv (ZMod.unitOfCoprime 2 (Nat.coprime_two_left.mpr hp))
        simpa only [mul_assoc, h2u, mul_one] using h1
      exact pow_injOn_Iio_orderOf (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij'
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hmul : (2 : ZMod p) ^ (j + 1) * ξ = ((2 ^ (j + 1) * ξ.val : ℕ) : ZMod p) := by
      push_cast
      rw [ZMod.natCast_zmod_val]
    rw [hmul, zmodChar_natCast]
    congr 1
    push_cast
    ring
  have habs_le : |dyadicMultiplier r ξ| ≤
      ‖zmodDFT (subgroupFinset (twoSubgroup p hp)) ξ‖ / (r : ℝ) := by
    unfold dyadicMultiplier
    rw [abs_div, abs_of_pos hr_posR, hGeq]
    exact div_le_div_of_nonneg_right (Complex.abs_re_le_norm _) hr_posR.le
  have h4 : (‖zmodDFT (subgroupFinset (twoSubgroup p hp)) ξ‖ / (r : ℝ)) ^ 4 ≤
      7 * (p : ℝ) / (r : ℝ) ^ ((7 : ℝ) / 3) := by
    have h := subgroup_dft_fourth_moment_stepanov (twoSubgroup p hp) hξ
    rwa [natCard_twoSubgroup p hp] at h
  have h14 : ‖zmodDFT (subgroupFinset (twoSubgroup p hp)) ξ‖ / (r : ℝ) ≤
      (7 * (p : ℝ) / (r : ℝ) ^ ((7 : ℝ) / 3)) ^ ((1 : ℝ) / 4) := by
    have hpow4 : (‖zmodDFT (subgroupFinset (twoSubgroup p hp)) ξ‖ / (r : ℝ)) ^ 4 ≤
        ((7 * (p : ℝ) / (r : ℝ) ^ ((7 : ℝ) / 3)) ^ ((1 : ℝ) / 4)) ^ 4 := by
      rw [← Real.rpow_natCast ((7 * (p : ℝ) / (r : ℝ) ^ ((7 : ℝ) / 3)) ^ ((1 : ℝ) / 4)) 4,
        ← Real.rpow_mul (by positivity)]
      norm_num
      exact h4
    exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity) hpow4
  exact habs_le.trans h14

/-- Doubling-invariant shift-arc mixing bound on `ZMod p` from the Stepanov fourth moment. -/
theorem odd_prime_doubling_mixing_stepanov {p : ℕ} [Fact p.Prime] (hp : Odd p)
    {S : Finset (ZMod p)} (hS : doublingInvariant S) :
    ((shiftArc (1 : ZMod p) S).card : ℝ) ≤
      (S.card : ℝ) * ((S.card : ℝ) / (p : ℝ) +
        (1 - (S.card : ℝ) / (p : ℝ)) *
          (7 * (p : ℝ) / (orderOf (2 : ZMod p) : ℝ) ^ ((7 : ℝ) / 3)) ^ ((1 : ℝ) / 4)) := by
  let r := orderOf (2 : ZMod p)
  have hr_pos : 0 < r := by
    dsimp only [r]
    rw [← natCard_twoSubgroup p hp]
    exact Nat.card_pos
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  let Λ : ℝ := (7 * (p : ℝ) / (r : ℝ) ^ ((7 : ℝ) / 3)) ^ ((1 : ℝ) / 4)
  have hid := doubling_invariant_dyadic_fourier_identity hp hr_pos hS
  have hsum_le : ∑ ξ ∈ Finset.univ.erase (0 : ZMod p),
      ‖zmodDFT S ξ‖ ^ 2 * dyadicMultiplier r ξ ≤
      Λ * ∑ ξ ∈ Finset.univ.erase (0 : ZMod p), ‖zmodDFT S ξ‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ξ hξ => ?_
    have hξ0 : ξ ≠ 0 := (Finset.mem_erase.mp hξ).1
    have hlam : dyadicMultiplier r ξ ≤ Λ :=
      (le_abs_self _).trans (odd_prime_dyadicMultiplier_stepanov hp hξ0)
    rw [mul_comm Λ]
    exact mul_le_mul_of_nonneg_left hlam (sq_nonneg _)
  have hparseval := zmod_parseval_erase_zero S
  rw [hparseval] at hsum_le
  have hfact : (S.card : ℝ) * ((p : ℝ) - (S.card : ℝ)) =
      (p : ℝ) * (S.card : ℝ) - (S.card : ℝ) ^ 2 := by ring
  have hM : (p : ℝ) * ((shiftArc (1 : ZMod p) S).card : ℝ) ≤
      (S.card : ℝ) ^ 2 + Λ * ((S.card : ℝ) * ((p : ℝ) - (S.card : ℝ))) := by
    rw [hfact]
    linarith [hid, hsum_le]
  have hdiv := div_le_div_of_nonneg_right hM hp_pos.le
  rw [mul_div_cancel_left₀ _ hp_pos.ne'] at hdiv
  refine hdiv.trans (le_of_eq ?_)
  dsimp only [Λ, r]
  field_simp [hp_pos.ne']

/-! ### Section 5: Unconditional Prime-Density-1 Polynomial Doubling Spectral Gap -/

/-- Distinct odd primes with `ord_p(2) ≤ Y` all divide `∏_{d=1}^Y (2^d - 1)`. -/
theorem small_order_primes_prod_dvd {Y : ℕ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ Odd p ∧ orderOf (2 : ZMod p) ≤ Y) :
    (∏ p ∈ S, p) ∣ ∏ d ∈ Finset.Icc 1 Y, (2 ^ d - 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hpS ih =>
    rw [Finset.prod_insert hpS]
    have hp := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime ∧ Odd q ∧ orderOf (2 : ZMod q) ≤ Y :=
      fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ S, q) := by
      apply Nat.Coprime.prod_right
      intro q hq
      exact (Nat.coprime_primes hp.1 (hS' q hq).1).mpr (fun heq => hpS (heq ▸ hq))
    have hp_dvd : p ∣ ∏ d ∈ Finset.Icc 1 Y, (2 ^ d - 1) := by
      obtain ⟨hp_prime, hp_odd, hp_ord⟩ := hp
      let _ : Fact p.Prime := ⟨hp_prime⟩
      have hr_pos : 0 < orderOf (2 : ZMod p) := by
        rw [← natCard_twoSubgroup p hp_odd]
        exact Nat.card_pos
      have hd_mem : orderOf (2 : ZMod p) ∈ Finset.Icc 1 Y :=
        Finset.mem_Icc.mpr ⟨hr_pos, hp_ord⟩
      have hp_dvd_one : p ∣ 2 ^ orderOf (2 : ZMod p) - 1 := by
        have hpow : (2 : ZMod p) ^ orderOf (2 : ZMod p) = 1 := pow_orderOf_eq_one _
        have hmod : 2 ^ orderOf (2 : ZMod p) ≡ 1 [MOD p] := by
          rw [← ZMod.natCast_eq_natCast_iff]
          simp [hpow]
        exact (Nat.modEq_iff_dvd' (Nat.one_le_two_pow)).mp hmod.symm
      exact dvd_trans hp_dvd_one (Finset.dvd_prod_of_mem (fun d => 2 ^ d - 1) hd_mem)
    exact hcop.mul_dvd_of_dvd_of_dvd hp_dvd (ih hS')

/-- Elementary cardinality bound for primes `p ∈ [L, X]` with `ord_p(2) ≤ Y`. -/
theorem small_order_primes_card_le {L X Y : ℕ} (hL : 2 ≤ L) :
    Nat.log 2 L * ((Finset.Icc L X).filter
      (fun p => p.Prime ∧ Odd p ∧ orderOf (2 : ZMod p) ≤ Y)).card ≤ Y * (Y + 1) / 2 := by
  let S := (Finset.Icc L X).filter (fun p => p.Prime ∧ Odd p ∧ orderOf (2 : ZMod p) ≤ Y)
  have hprod_dvd : (∏ p ∈ S, p) ∣ ∏ d ∈ Finset.Icc 1 Y, (2 ^ d - 1) :=
    small_order_primes_prod_dvd fun p hp => (Finset.mem_filter.mp hp).2
  have hprod_pos : 0 < ∏ d ∈ Finset.Icc 1 Y, (2 ^ d - 1) := by
    apply Finset.prod_pos
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have h2 : 2 ≤ 2 ^ d := Nat.le_self_pow (by omega) 2
    omega
  have hprod_le : ∏ p ∈ S, p ≤ ∏ d ∈ Finset.Icc 1 Y, (2 ^ d - 1) :=
    Nat.le_of_dvd hprod_pos hprod_dvd
  have hrhs : ∏ d ∈ Finset.Icc 1 Y, (2 ^ d - 1) ≤ 2 ^ (Y * (Y + 1) / 2) := by
    have h1 : ∏ d ∈ Finset.Icc 1 Y, (2 ^ d - 1) ≤ ∏ d ∈ Finset.Icc 1 Y, 2 ^ d :=
      Finset.prod_le_prod (fun d _ => Nat.sub_le _ 1)
    refine h1.trans ?_
    rw [Finset.prod_pow_eq_pow_sum]
    have hsum_all : ∀ n : ℕ, ∑ d ∈ Finset.Icc 1 n, d = n * (n + 1) / 2 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), ih]
        have h1 : n * (n + 1) / 2 + (n + 1) = (n * (n + 1) + 2 * (n + 1)) / 2 := by
          rw [Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
        have h2 : n * (n + 1) + 2 * (n + 1) = (n + 1) * (n + 2) := by ring
        change (n + 1) + n * (n + 1) / 2 = (n + 1) * (n + 2) / 2
        rw [add_comm, h1, h2]
    rw [hsum_all Y]
  have hlhs : 2 ^ (Nat.log 2 L * S.card) ≤ ∏ p ∈ S, p := by
    have hlogL : 2 ^ Nat.log 2 L ≤ L := Nat.pow_log_le_self 2 (by omega)
    calc
      2 ^ (Nat.log 2 L * S.card) = (2 ^ Nat.log 2 L) ^ S.card := pow_mul 2 _ _
      _ ≤ L ^ S.card := Nat.pow_le_pow_left hlogL S.card
      _ = ∏ _p ∈ S, L := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ S, p := Finset.prod_le_prod fun p hp =>
          (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
  have hpow : 2 ^ (Nat.log 2 L * S.card) ≤ 2 ^ (Y * (Y + 1) / 2) :=
    hlhs.trans (hprod_le.trans hrhs)
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow

/-- Unconditional density-zero exceptional prime set bound:
    at most `2 * X^(9/10)` primes `p ∈ [3, X]` have `ord_p(2) ≤ p^(9/20)`. -/
theorem small_order_primes_density_zero_bound {X : ℕ} (hX : 16 ≤ X) :
    (((Finset.Icc 3 X).filter (fun p =>
      p.Prime ∧ (orderOf (2 : ZMod p) : ℝ) ≤ (p : ℝ) ^ ((9 : ℝ) / 20))).card : ℝ) ≤
      2 * (X : ℝ) ^ ((9 : ℝ) / 10) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  let L : ℕ := Nat.floor ((X : ℝ) ^ ((9 : ℝ) / 10))
  let Y : ℕ := Nat.floor ((X : ℝ) ^ ((9 : ℝ) / 20))
  have hL_ge_2 : 2 ≤ L := by
    dsimp [L]
    apply Nat.le_floor
    have h16 : (16 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    have h2 : (2 : ℝ) ^ (10 : ℕ) ≤ (16 : ℝ) ^ (9 : ℕ) := by norm_num
    have hpow : (2 : ℝ) ^ (10 : ℕ) ≤ ((X : ℝ) ^ ((9 : ℝ) / 10)) ^ (10 : ℕ) := by
      rw [← Real.rpow_natCast ((X : ℝ) ^ ((9 : ℝ) / 10)) 10, ← Real.rpow_mul hXpos.le]
      have h9 : ((9 : ℝ) / 10) * (10 : ℕ) = (9 : ℕ) := by norm_num
      rw [h9, Real.rpow_natCast]
      exact h2.trans (pow_le_pow_left₀ (by norm_num) h16 9)
    exact le_of_pow_le_pow_left₀ (by decide : 10 ≠ 0) (by positivity) hpow
  have hL_le : (L : ℝ) ≤ (X : ℝ) ^ ((9 : ℝ) / 10) := Nat.floor_le (by positivity)
  have hY_le : (Y : ℝ) ≤ (X : ℝ) ^ ((9 : ℝ) / 20) := Nat.floor_le (by positivity)
  let Bad := (Finset.Icc 3 X).filter (fun p =>
    p.Prime ∧ (orderOf (2 : ZMod p) : ℝ) ≤ (p : ℝ) ^ ((9 : ℝ) / 20))
  let Small := Bad.filter (fun p => p ≤ L)
  let Large := (Finset.Icc (L + 1) X).filter (fun p => p.Prime ∧ Odd p ∧ orderOf (2 : ZMod p) ≤ Y)
  have hsub : Bad ⊆ Small ∪ Large := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp_icc, hp_prime, hp_ord⟩
    have hp3 : 3 ≤ p := (Finset.mem_Icc.mp hp_icc).1
    have hpX : p ≤ X := (Finset.mem_Icc.mp hp_icc).2
    by_cases hpL : p ≤ L
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hpL⟩)
    · apply Finset.mem_union_right
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hpX⟩, hp_prime, ?_, ?_⟩
      · exact hp_prime.odd_of_ne_two (by omega)
      · apply Nat.le_floor
        refine hp_ord.trans ?_
        exact Real.rpow_le_rpow (Nat.cast_nonneg p) (by exact_mod_cast hpX) (by norm_num)
  have hSmall_card : Small.card ≤ L := by
    have hsub_L : Small ⊆ Finset.Icc 1 L := by
      intro p hp
      have hp1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
      have hp2 := (Finset.mem_filter.mp hp).2
      exact Finset.mem_Icc.mpr ⟨by omega, hp2⟩
    exact (Finset.card_le_card hsub_L).trans (by simp)
  have hLarge_card : Large.card ≤ Y ^ 2 := by
    have hcard := small_order_primes_card_le (L := L + 1) (X := X) (Y := Y) (by omega)
    have hlog1 : 1 ≤ Nat.log 2 (L + 1) := by
      have h2 := Nat.log_mono_right (b := 2) (show 2 ≤ L + 1 by omega)
      have h21 : Nat.log 2 2 = 1 := by decide
      omega
    have htri : Y * (Y + 1) / 2 ≤ Y ^ 2 := by
      cases Y with
      | zero => simp
      | succ m =>
        have hm : (m + 1) * (m + 2) ≤ 2 * (m + 1) ^ 2 := by nlinarith
        exact (Nat.div_le_div_right hm).trans_eq (Nat.mul_div_cancel_left _ (by decide : 0 < 2))
    have hle1 : Large.card ≤ Nat.log 2 (L + 1) * Large.card :=
      Nat.le_mul_of_pos_left Large.card hlog1
    exact hle1.trans (hcard.trans htri)
  have hBad_card : (Bad.card : ℝ) ≤ (L : ℝ) + (Y : ℝ) ^ 2 := by
    have hnat : Bad.card ≤ L + Y ^ 2 :=
      (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add hSmall_card hLarge_card))
    exact_mod_cast hnat
  have hY2 : (Y : ℝ) ^ 2 ≤ (X : ℝ) ^ ((9 : ℝ) / 10) := by
    calc
      (Y : ℝ) ^ 2 ≤ ((X : ℝ) ^ ((9 : ℝ) / 20)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg Y) hY_le 2
      _ = (X : ℝ) ^ ((9 : ℝ) / 10) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]
        norm_num
  linarith

/-- For every odd prime `p` with `ord_p(2) > p^(9/20)`, the doubling spectral multiplier
    is uniformly bounded by `2 * p^(-1/80)` and every doubling-invariant set mixes polynomially. -/
theorem almost_all_primes_doubling_spectral_gap {p : ℕ} [Fact p.Prime] (hp : Odd p)
    (hord : (p : ℝ) ^ ((9 : ℝ) / 20) < (orderOf (2 : ZMod p) : ℝ)) :
    (∀ ξ : ZMod p, ξ ≠ 0 →
      |dyadicMultiplier (orderOf (2 : ZMod p)) ξ| ≤ 2 * (p : ℝ) ^ (-(1 : ℝ) / 80)) ∧
    (∀ S : Finset (ZMod p), doublingInvariant S →
      ((shiftArc (1 : ZMod p) S).card : ℝ) ≤
        (S.card : ℝ) * ((S.card : ℝ) / (p : ℝ) +
          (1 - (S.card : ℝ) / (p : ℝ)) * (2 * (p : ℝ) ^ (-(1 : ℝ) / 80)))) := by
  let r := orderOf (2 : ZMod p)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hr_pos : (0 : ℝ) < (r : ℝ) := by
    have : 0 < r := by dsimp only [r]; rw [← natCard_twoSubgroup p hp]; exact Nat.card_pos
    exact_mod_cast this
  have hLambda_le : (7 * (p : ℝ) / (r : ℝ) ^ ((7 : ℝ) / 3)) ^ ((1 : ℝ) / 4) ≤
      2 * (p : ℝ) ^ (-(1 : ℝ) / 80) := by
    have hr73 : (p : ℝ) ^ ((21 : ℝ) / 20) ≤ (r : ℝ) ^ ((7 : ℝ) / 3) := by
      have h1 : ((p : ℝ) ^ ((9 : ℝ) / 20)) ^ ((7 : ℝ) / 3) ≤ (r : ℝ) ^ ((7 : ℝ) / 3) :=
        Real.rpow_le_rpow (by positivity) hord.le (by norm_num)
      rw [← Real.rpow_mul hp_pos.le] at h1
      have hexp : ((9 : ℝ) / 20) * ((7 : ℝ) / 3) = (21 : ℝ) / 20 := by norm_num
      rwa [hexp] at h1
    have hdiv_le : 7 * (p : ℝ) / (r : ℝ) ^ ((7 : ℝ) / 3) ≤ 16 * (p : ℝ) ^ (-(1 : ℝ) / 20) := by
      have hstep : 7 * (p : ℝ) / (r : ℝ) ^ ((7 : ℝ) / 3) ≤
          7 * (p : ℝ) / (p : ℝ) ^ ((21 : ℝ) / 20) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hr73
      refine hstep.trans ?_
      have hpeq : (p : ℝ) / (p : ℝ) ^ ((21 : ℝ) / 20) = (p : ℝ) ^ (-(1 : ℝ) / 20) := by
        conv_lhs => lhs; rw [← Real.rpow_one (p : ℝ)]
        rw [← Real.rpow_sub hp_pos]
        norm_num
      rw [mul_div_assoc, hpeq]
      nlinarith [Real.rpow_pos_of_pos hp_pos (-(1 : ℝ) / 20)]
    have hpow4 : ((7 * (p : ℝ) / (r : ℝ) ^ ((7 : ℝ) / 3)) ^ ((1 : ℝ) / 4)) ^ 4 ≤
        (2 * (p : ℝ) ^ (-(1 : ℝ) / 80)) ^ 4 := by
      rw [← Real.rpow_natCast ((7 * (p : ℝ) / (r : ℝ) ^ ((7 : ℝ) / 3)) ^ ((1 : ℝ) / 4)) 4,
        ← Real.rpow_mul (by positivity),
        show ((1 : ℝ) / 4) * (4 : ℕ) = 1 by norm_num, Real.rpow_one,
        mul_pow, ← Real.rpow_natCast ((p : ℝ) ^ (-(1 : ℝ) / 80)) 4,
        ← Real.rpow_mul hp_pos.le,
        show (-(1 : ℝ) / 80) * (4 : ℕ) = -(1 : ℝ) / 20 by norm_num]
      have h24 : (2 : ℝ) ^ 4 = 16 := by norm_num
      rw [h24]
      exact hdiv_le
    exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity) hpow4
  constructor
  · intro ξ hξ
    exact (odd_prime_dyadicMultiplier_stepanov hp hξ).trans hLambda_le
  · intro S hS
    refine (odd_prime_doubling_mixing_stepanov hp hS).trans ?_
    have hScard_le : (S.card : ℝ) ≤ (p : ℝ) := by
      have h := Finset.card_le_card (Finset.subset_univ S)
      rw [Finset.card_univ, ZMod.card] at h
      exact_mod_cast h
    have h1sub : 0 ≤ 1 - (S.card : ℝ) / (p : ℝ) := by
      rw [sub_nonneg, div_le_one hp_pos]
      exact hScard_le
    exact mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hLambda_le h1sub)) (Nat.cast_nonneg _)

end GoldbachCircleToolkit.StepanovSubgroupMixing
