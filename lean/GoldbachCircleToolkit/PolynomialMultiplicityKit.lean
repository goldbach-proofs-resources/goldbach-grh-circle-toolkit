/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import GoldbachCircleToolkit.MultiplicityProjectionKit

/-!
Weighted multiplicities of general polynomials over arbitrary fields.
PolyHits.weightedMoment_le and weightedTail_le handle dependent samples.
For equality on translated grid monomials see PolyHits.gridPolyMoment_eq.
See docs/attribution.d/PolynomialMultiplicityKit.md for sources and scope.
-/

namespace GoldbachCircleToolkit
/-! Univariate tools for multivariate multiplicity projections. -/

noncomputable section
open Polynomial
open scoped Classical

namespace PolyHits
variable {K : Type*} [Field K]

/-- The first surviving Taylor coefficient at a root, including multiplicity zero. -/
theorem taylor_root_ne (p : K[X]) (hp : p ≠ 0) (a : K) :
    (taylor a p).coeff (p.rootMultiplicity a) ≠ 0 := by
  obtain ⟨q, h, hq⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp a
  conv_lhs => arg 1; rw [h]
  rw [taylor_mul, taylor_pow, taylor_X_sub_C, coeff_X_pow_mul', ite_eq_left le_rfl,
    Nat.sub_self, taylor_coeff_zero]
  exact fun he => hq (dvd_iff_isRoot.mpr he)

/-- Enumerate roots with multiplicity, padding missing roots with `none`. -/
theorem root_slots (p : K[X]) (d : ℕ) (hd : p.natDegree ≤ d) :
    ∃ g : Fin d → Option K, ∀ a : K,
      p.rootMultiplicity a = (Finset.univ.filter fun r => g r = some a).card := by
  let _ : BEq (Option K) := instBEqOfDecidableEq
  let v : List.Vector (Option K) d :=
    ⟨p.roots.toList.map some ++ List.replicate (d - p.roots.card) none,
      by simpa using Nat.add_sub_of_le (p.card_roots'.trans hd)⟩
  refine ⟨v.get, fun a => ?_⟩
  rw [← List.Vector.count_toList, ← count_roots]
  dsimp only [v]
  rw [List.Vector.toList_mk, List.count_append,
    List.count_map_of_injective _ some (Option.some_injective K), List.count_replicate,
    ← Multiset.coe_count]
  simp

variable {n : ℕ}
abbrev Poly (K : Type*) [Field K] (n : ℕ) := MvPolynomial (Fin n) K

/-- Project the coefficients of a univariate polynomial by a linear functional. -/
def project (f : Poly K n →ₗ[K] K) (p : (Poly K n)[X]) : K[X] :=
  AddMonoidAlgebra.ofCoeff (p.coeff.mapRange f (map_zero f))

@[simp] theorem coeff_project (f : Poly K n →ₗ[K] K) (p : (Poly K n)[X]) (j : ℕ) :
    (project f p).coeff j = f (p.coeff j) := rfl

theorem project_natDegree (f : Poly K n →ₗ[K] K) (p : (Poly K n)[X])
    (h : f p.leadingCoeff ≠ 0) : (project f p).natDegree = p.natDegree := by
  refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.mpr ?_) h
  intro j hj
  rw [coeff_project, coeff_eq_zero_of_natDegree_lt hj, map_zero]

theorem project_taylor (f : Poly K n →ₗ[K] K) (p : (Poly K n)[X]) (a : K) :
    project f (taylor (MvPolynomial.C a) p) = taylor a (project f p) := by
  have add (u v : (Poly K n)[X]) : project f (u + v) = project f u + project f v := by
    ext j
    simp
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, add, hp, hq, add, map_add]
  | monomial j c =>
    have hm : project f (monomial j c) = monomial j (f c) := by
      ext i
      simp only [coeff_project, coeff_monomial, Finsupp.single_apply]
      split <;> simp
    have hm' : (X + C (MvPolynomial.C a) : (Poly K n)[X]) ^ j =
        ((X + C a) ^ j).map MvPolynomial.C := by simp
    rw [hm, taylor_monomial, taylor_monomial, hm']
    ext i
    rw [coeff_project, coeff_C_mul, coeff_map, coeff_C_mul, mul_comm c,
      ← MvPolynomial.smul_eq_C_mul, map_smul, smul_eq_mul, mul_comm]

end PolyHits
end
end GoldbachCircleToolkit

namespace GoldbachCircleToolkit
/-! Orders of vanishing for ordinary multivariate polynomials in arbitrary characteristic. -/

noncomputable section
open scoped Classical
open MvPolynomial

namespace PolyHits
variable {K : Type*} [Field K] {n : ℕ}

/-- Substitution `X i ↦ X i + x i` simultaneously in all variables. -/
def shift (x : Fin n → K) : Poly K n →ₐ[K] Poly K n :=
  aeval fun i => X i + C (x i)

@[simp] theorem shift_C (x : Fin n → K) (a : K) : shift x (C a) = C a := by
  exact aeval_C _ _

@[simp] theorem shift_X (x : Fin n → K) (i : Fin n) :
    shift x (X i) = X i + C (x i) := aeval_X _ _

theorem shift_ne {P : Poly K n} (hP : P ≠ 0) (x : Fin n → K) : shift x P ≠ 0 := by
  have inv : (shift (-x)).comp (shift x) = AlgHom.id K (Poly K n) := by
    ext i
    simp
  intro h
  apply hP
  change AlgHom.id K (Poly K n) P = 0
  rw [← inv, AlgHom.comp_apply, h, map_zero]

/-- First variable change and suffix change commute under the canonical splitting. -/
theorem split_shift (P : Poly K (n + 1)) (x : Fin (n + 1) → K) :
    finSuccEquiv K n (shift x P) =
      Polynomial.taylor (C (x 0))
        ((finSuccEquiv K n P).map (shift (Fin.tail x)).toRingHom) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [finSuccEquiv_apply]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, Polynomial.map_add, map_add]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, map_mul, Polynomial.map_mul, Polynomial.taylor_mul]
    apply congrArg (HMul.hMul _)
    cases i using Fin.cases with
    | zero =>
      rw [shift_X, map_add, finSuccEquiv_X_zero, Polynomial.map_X, Polynomial.taylor_X]
      simp [finSuccEquiv_apply]
    | succ i =>
      rw [shift_X, map_add, finSuccEquiv_X_succ, Polynomial.map_C, Polynomial.taylor_C]
      simp [finSuccEquiv_apply, Fin.tail]

/-- Least total degree of a nonzero coefficient in `P(x + X)`.
The convention on the zero polynomial is zero. -/
def mult (P : Poly K n) (x : Fin n → K) : ℕ :=
  if h : ∃ t : ℕ, ∃ m : Fin n →₀ ℕ, (∑ i, m i) = t ∧ (shift x P).coeff m ≠ 0
  then Nat.find h else 0

theorem mult_le (P : Poly K n) (x : Fin n → K) (m : Fin n →₀ ℕ)
    (hm : (shift x P).coeff m ≠ 0) : mult P x ≤ ∑ i, m i := by
  unfold mult
  split
  · exact Nat.find_min' _ ⟨m, rfl, hm⟩
  · exact Nat.zero_le _

theorem mult_attained (P : Poly K n) (hP : P ≠ 0) (x : Fin n → K) :
    ∃ m : Fin n →₀ ℕ, (∑ i, m i) = mult P x ∧ (shift x P).coeff m ≠ 0 := by
  obtain ⟨m, hm⟩ := MvPolynomial.exists_coeff_ne_zero (shift_ne hP x)
  have h : ∃ t : ℕ, ∃ m : Fin n →₀ ℕ, (∑ i, m i) = t ∧ (shift x P).coeff m ≠ 0 :=
    ⟨_, m, rfl, hm⟩
  rw [mult, dite_eq_left h]
  exact Nat.find_spec h

/-- Lexicographic leading exponent, with variable 0 most significant. -/
def degrees : {n : ℕ} → Poly K n → Fin n → ℕ
  | 0, _ => Fin.elim0
  | n+1, P => Fin.cons (finSuccEquiv K n P).natDegree
      (degrees (finSuccEquiv K n P).leadingCoeff)

end PolyHits
end
end GoldbachCircleToolkit

namespace GoldbachCircleToolkit
/-! Suffix predictors for multiplicities of arbitrary nonzero multivariate polynomials. -/

noncomputable section
open scoped Classical
open MvPolynomial

namespace PolyHits
variable {K : Type*} [Field K] {n : ℕ}

/-- Extract the coefficient at suffix exponent `m`, leaving variable 0 free. -/
def slice (P : Poly K (n + 1)) (y : Fin n → K) (m : Fin n →₀ ℕ) : Polynomial K :=
  project (lcoeff K m) ((finSuccEquiv K n P).map (shift y).toRingHom)

theorem slice_coeff (P : Poly K (n + 1)) (x : Fin (n + 1) → K)
    (m : Fin n →₀ ℕ) (j : ℕ) :
    (shift x P).coeff (m.cons j) =
      (Polynomial.taylor (x 0) (slice P (Fin.tail x) m)).coeff j := by
  rw [← finSuccEquiv_coeff_coeff, split_shift, slice, ← project_taylor, coeff_project]
  rfl

theorem slice_top (P : Poly K (n + 1)) (y : Fin n → K) (m : Fin n →₀ ℕ)
    (h : (shift y (finSuccEquiv K n P).leadingCoeff).coeff m ≠ 0) :
    slice P y m ≠ 0 ∧ (slice P y m).natDegree = (finSuccEquiv K n P).natDegree := by
  have ht : (slice P y m).coeff (finSuccEquiv K n P).natDegree ≠ 0 := by
    rw [slice, coeff_project, Polynomial.coeff_map]
    exact h
  refine ⟨fun he => ht (by rw [he, Polynomial.coeff_zero]),
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr ?_) ht⟩
  intro j hj
  rw [slice, coeff_project, Polynomial.coeff_map, Polynomial.coeff_eq_zero_of_natDegree_lt hj,
    map_zero, map_zero]

/-- With a suffix fixed, a single list covers every possible first coordinate. -/
theorem head_slots (P : Poly K (n + 1)) (hP : P ≠ 0) (y : Fin n → K) :
    ∃ g : Fin (finSuccEquiv K n P).natDegree → Option K,
    ∀ x : Fin (n + 1) → K, Fin.tail x = y →
    mult P x ≤ (Finset.univ.filter fun r => g r = some (x 0)).card +
      mult (finSuccEquiv K n P).leadingCoeff y := by
  have hQ : (finSuccEquiv K n P).leadingCoeff ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr ((map_ne_zero_iff _ (finSuccEquiv K n).injective).mpr hP)
  obtain ⟨m, hdeg, hm⟩ := mult_attained _ hQ y
  obtain ⟨hL, htop⟩ := slice_top P y m hm
  obtain ⟨g, hg⟩ := root_slots _ _ htop.le
  refine ⟨g, fun x hx => ?_⟩
  let j := (slice P y m).rootMultiplicity (x 0)
  have hc : (shift x P).coeff (m.cons j) ≠ 0 := by
    rw [slice_coeff, hx]
    exact taylor_root_ne _ hL _
  refine (mult_le P x _ hc).trans ?_
  rw [Fin.sum_univ_succ, Finsupp.cons_zero]
  simp only [Finsupp.cons_succ, hdeg, ← hg]
  exact le_rfl

/-- A single family of suffix-dependent guesses, with one slot per unit of
lexicographic leading exponent, covers the full order at every point. -/
theorem exists_predictor (P : Poly K n) (hP : P ≠ 0) :
    ∃ g : (i : Fin n) → Fin (degrees P i) → (Fin n → K) → Option K,
      (∀ i r x y, (∀ j, i < j → x j = y j) → g i r x = g i r y) ∧
      ∀ x, mult P x ≤ ∑ i, (Finset.univ.filter fun r => g i r x = some (x i)).card := by
  induction n with
  | zero =>
    refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun x => ?_⟩
    obtain ⟨m, hm, _⟩ := mult_attained P hP x
    rw [← hm]
    simp
  | succ n ih =>
    let Q := (finSuccEquiv K n P).leadingCoeff
    have hQ : Q ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr ((map_ne_zero_iff _ (finSuccEquiv K n).injective).mpr hP)
    obtain ⟨u, hu, bu⟩ := ih Q hQ
    choose v bv using head_slots P hP
    let g : (i : Fin (n+1)) → Fin (degrees P i) → (Fin (n+1) → K) → Option K :=
      Fin.cases (motive := fun i => Fin (degrees P i) → (Fin (n+1) → K) → Option K)
        (fun r x => v (Fin.tail x) r) (fun i r x => u i r (Fin.tail x))
    refine ⟨g, ?_, fun x => ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero =>
        intro r x y he
        have htail : Fin.tail x = Fin.tail y :=
          funext fun j => he j.succ (Fin.succ_pos _)
        change v (Fin.tail x) r = v (Fin.tail y) r
        rw [htail]
      | succ i =>
        intro r x y he
        exact hu i r _ _ fun j hj => he j.succ (Fin.succ_lt_succ_iff.mpr hj)
    · rw [Fin.sum_univ_succ]
      exact (bv (Fin.tail x) x rfl).trans (Nat.add_le_add_left (bu (Fin.tail x)) _)

end PolyHits
end
end GoldbachCircleToolkit

namespace GoldbachCircleToolkit
/-!
# Binomial moments of repeated triangular predictions

Labels above coordinate i may repeat the same prediction. A common set of
successful labels still permits deleting its entire support. Grouping label
subsets by the numbers taken from each coordinate gives the exact product
of binomial coefficients in the weighted projection bound.
-/

namespace Replica
open Finset GoldbachCircleToolkit.MultiplicityProjection
open scoped Classical
noncomputable section

variable {n : ℕ} {d : Fin n → ℕ}

abbrev Label (d : Fin n → ℕ) := Σ i, Fin (d i)

/-- Multiplicity profiles with bounded entries and total size k. -/
def profiles (d : Fin n → ℕ) (k : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun i => range (d i + 1)).filter fun h => ∑ i, h i = k

def support (h : Fin n → ℕ) : Finset (Fin n) := univ.filter fun i => 0 < h i

private def blocks (T : Finset (Label d)) (i : Fin n) : Finset (Fin (d i)) :=
  univ.filter fun r => (⟨i, r⟩ : Label d) ∈ T

private def shape (T : Finset (Label d)) (i : Fin n) : ℕ := (blocks T i).card

private theorem pack_blocks (T : Finset (Label d)) : univ.sigma (blocks T) = T := by
  ext p
  simp [blocks]

private theorem blocks_pack (B : (i : Fin n) → Finset (Fin (d i))) :
    blocks (univ.sigma B) = B := by
  funext i
  ext r
  simp [blocks]

private theorem sum_shape (T : Finset (Label d)) : ∑ i, shape T i = T.card := by
  unfold shape
  rw [← card_sigma, pack_blocks]

private theorem support_shape (T : Finset (Label d)) :
    support (shape T) = T.image Sigma.fst := by
  ext i
  simp only [support, mem_filter, mem_univ, true_and, shape, card_pos, Finset.Nonempty,
    blocks, mem_image]
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨⟨i,r⟩, hr, rfl⟩
  · rintro ⟨⟨j,r⟩, hr, rfl⟩
    exact ⟨r, hr⟩

private theorem count_shape (d : Fin n → ℕ) (h : Fin n → ℕ) (k : ℕ)
    (hk : ∑ i, h i = k) :
    (((univ : Finset (Label d)).powersetCard k).filter fun T => shape T = h).card =
      ∏ i, (d i).choose (h i) := by
  let choices := Fintype.piFinset fun i => (univ : Finset (Fin (d i))).powersetCard (h i)
  have hc (B : (i : Fin n) → Finset (Fin (d i))) :
      B ∈ choices ↔ ∀ i, (B i).card = h i := by
    simp [choices, Fintype.mem_piFinset, mem_powersetCard]
  have he : ((univ : Finset (Label d)).powersetCard k).filter (fun T => shape T = h) =
      choices.image (fun B => univ.sigma B) := by
    ext T
    constructor
    · intro hT
      exact mem_image.mpr ⟨blocks T, (hc _).mpr (congrFun (mem_filter.mp hT).2), pack_blocks T⟩
    · intro hT
      obtain ⟨B,hB,rfl⟩ := mem_image.mp hT
      have eq : shape (univ.sigma B) = h := by
        funext i
        rw [shape, blocks_pack]
        exact (hc B).mp hB i
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, eq⟩
      rw [← sum_shape, eq, hk]
  rw [he, card_image_of_injective _ (show Function.Injective
    (fun B : (i : Fin n) → Finset (Fin (d i)) => univ.sigma B) from
      Function.LeftInverse.injective (g := blocks) blocks_pack)]
  simp [choices, Fintype.card_piFinset, card_powersetCard]

/-- Regroup k-subsets by profile, retaining one copy of every touched coordinate. -/
theorem sum_grouped (d : Fin n → ℕ) (k : ℕ) (F : Finset (Fin n) → ℝ) :
    ∑ T ∈ (univ : Finset (Label d)).powersetCard k, F (T.image Sigma.fst) =
      ∑ h ∈ profiles d k, (∏ i, (d i).choose (h i) : ℕ) * F (support h) := by
  have hm : ∀ T ∈ (univ : Finset (Label d)).powersetCard k, shape T ∈ profiles d k := by
    intro T hT
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_, (sum_shape T).trans
      (mem_powersetCard.mp hT).2⟩
    intro i
    exact mem_range.mpr (Nat.lt_succ_of_le (by simpa [shape] using card_le_univ (blocks T i)))
  simp_rw [← support_shape]
  rw [← sum_fiberwise_of_maps_to' hm (fun h => F (support h))]
  refine sum_congr rfl fun h hh => ?_
  rw [sum_const, nsmul_eq_mul, count_shape d h k (mem_filter.mp hh).2]

end
end Replica
end GoldbachCircleToolkit

namespace GoldbachCircleToolkit
/-! # Weighted projection moments for triangular predictions with repetitions -/

namespace Replica
open Finset GoldbachCircleToolkit.MultiplicityProjection
open scoped Classical
noncomputable section

variable {n : ℕ} {K : Type*} {d : Fin n → ℕ}
variable (g : (i : Fin n) → Fin (d i) → (Fin n → K) → Option K)

def successes (x : Fin n → K) : Finset (Label d) :=
  univ.sigma fun i => univ.filter fun r => g i r x = some (x i)

variable (hg : ∀ i r x y, (∀ j, i < j → x j = y j) → g i r x = g i r y)

include hg in
/-- At the largest differing index, both points must satisfy the very same prediction. -/
theorem decode {x y : Fin n → K} {T : Finset (Label d)}
    (hx : T ⊆ successes g x) (hy : T ⊆ successes g y)
    (H : ∀ i ∉ T.image Sigma.fst, x i = y i) : x = y := by
  by_contra hne
  let D := univ.filter fun i => x i ≠ y i
  have hd : D.Nonempty := by
    by_contra h
    exact hne (funext fun i => Classical.byContradiction fun hi => h ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩)
  let i := D.max' hd
  have hi : x i ≠ y i := (mem_filter.mp (D.max'_mem hd)).2
  have ht : i ∈ T.image Sigma.fst := Classical.byContradiction fun h => hi (H i h)
  obtain ⟨p, hp, he⟩ := mem_image.mp ht
  have hxy : g p.1 p.2 x = g p.1 p.2 y := by
    apply hg
    intro j hj
    rw [he] at hj
    by_contra h
    exact (not_le_of_gt hj) (D.le_max' j (mem_filter.mpr ⟨mem_univ j, h⟩))
  have hpX : g p.1 p.2 x = some (x p.1) := (mem_filter.mp (mem_sigma.mp (hx hp)).2).2
  have hpY : g p.1 p.2 y = some (y p.1) := (mem_filter.mp (mem_sigma.mp (hy hp)).2).2
  rw [hpX, hpY, he] at hxy
  exact hi (Option.some.inj hxy)

variable (X : Finset (Fin n → K)) (w : (Fin n → K) → ℝ) (ν : (Fin n → K) → ℕ)
    (hw : ∀ x ∈ X, 0 ≤ w x)
    (hν : ∀ x ∈ X, ν x ≤ ∑ i, (univ.filter fun r => g i r x = some (x i)).card)

include hg hw hν

/-- The label-subset form, allowing more than one chosen label per coordinate. -/
theorem labelMoment_le (k : ℕ) :
    ∑ x ∈ X, w x * ((ν x).choose k : ℝ) ≤
      ∑ T ∈ (univ : Finset (Label d)).powersetCard k, projectionMass X w (T.image Sigma.fst) := by
  calc
    _ ≤ ∑ x ∈ X, w x * ((successes g x).card.choose k : ℝ) := by
      refine sum_le_sum fun x hx => mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (Nat.choose_le_choose k ?_)) (hw x hx)
      rw [successes, card_sigma]
      exact hν x hx
    _ = ∑ x ∈ X, ∑ T ∈ (univ : Finset (Label d)).powersetCard k,
        if T ⊆ successes g x then w x else 0 := by
      refine sum_congr rfl fun x _ => ?_
      have he : ((univ : Finset (Label d)).powersetCard k).filter
          (fun T => T ⊆ successes g x) = (successes g x).powersetCard k := by
        ext T
        simp [mem_powersetCard, and_comm]
      rw [← sum_filter, he, sum_const, card_powersetCard, nsmul_eq_mul, mul_comm]
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun T _ => ?_
      rw [← sum_filter]
      refine sum_le_projectionMass X _ w _ hw (filter_subset _ _) ?_
      intro x hx y hy hxy
      exact decode g hg (mem_filter.mp hx).2 (mem_filter.mp hy).2
        (fun i hi => congrFun hxy ⟨i,hi⟩)

/-- The profile form, with a product of binomial coefficients for repeated labels. -/
theorem moment_le (k : ℕ) :
    ∑ x ∈ X, w x * ((ν x).choose k : ℝ) ≤
      ∑ h ∈ profiles d k, (∏ i, (d i).choose (h i) : ℕ) * projectionMass X w (support h) :=
  (labelMoment_le g hg X w ν hw hν k).trans_eq (sum_grouped d k (projectionMass X w))

end
end Replica
end GoldbachCircleToolkit

namespace GoldbachCircleToolkit
/-! # Weighted projection bounds for multivariate polynomial multiplicities

See the accompanying attribution note on weighted projections. In arbitrary
characteristic, a nonzero polynomial supplies the triangular predictions.
The sample may be correlated, and weights need only be nonnegative on it.
-/

namespace PolyHits
open Finset GoldbachCircleToolkit.MultiplicityProjection
open scoped Classical

variable {K : Type*} [Field K] {n : ℕ}
variable (P : MvPolynomial (Fin n) K) (hP : P ≠ 0)
    (X : Finset (Fin n → K)) (w : (Fin n → K) → ℝ)
    (hw : ∀ x ∈ X, 0 ≤ w x)

include hP hw

/-- Weighted binomial moments for the translated order of P. -/
theorem weightedMoment_le (k : ℕ) :
    ∑ x ∈ X, w x * ((mult P x).choose k : ℝ) ≤
      ∑ h ∈ Replica.profiles (degrees P) k,
        (∏ i, (degrees P i).choose (h i) : ℕ) * projectionMass X w (Replica.support h) := by
  obtain ⟨g,hg,hν⟩ := exists_predictor P hP
  exact Replica.moment_le g hg X w (mult P) hw (fun x _ => hν x) k

/-- Every choice of k ≤ r bounds the weighted mass of the order ≥ r locus. -/
theorem weightedTail_le (k r : ℕ) (hkr : k ≤ r) :
    ∑ x ∈ X with r ≤ mult P x, w x ≤
      (∑ h ∈ Replica.profiles (degrees P) k,
        (∏ i, (degrees P i).choose (h i) : ℕ) * projectionMass X w (Replica.support h)) /
      (r.choose k : ℝ) := by
  apply (le_div_iff₀ (show (0 : ℝ) < r.choose k by exact_mod_cast Nat.choose_pos hkr)).mpr
  rw [sum_mul]
  refine le_trans ?_ (weightedMoment_le P hP X w hw k)
  calc
    _ ≤ ∑ x ∈ X with r ≤ mult P x, w x * ((mult P x).choose k : ℝ) :=
      sum_le_sum fun x hx => mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (Nat.choose_le_choose k (mem_filter.mp hx).2)) (hw x (mem_filter.mp hx).1)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x hx _ =>
      mul_nonneg (hw x hx) (Nat.cast_nonneg _)

end PolyHits
end GoldbachCircleToolkit

namespace GoldbachCircleToolkit
/-!
# Sharpness of multiplicity projections on a grid

The polynomial is a translated monomial over an arbitrary field.
Copyright (c) 2026 ZanyDReam, Apache-2.0. OpenAI Codex assisted.
-/

noncomputable section
open scoped Classical
open MvPolynomial

namespace PolyHits

variable {K : Type*} [Field K] {n : ℕ}

/-- A grid monomial with prescribed centers and arbitrary exponents. -/
def gridPoly (d : Fin n → ℕ) (a : Fin n → K) : Poly K n :=
  ∏ i, (X i - C (a i)) ^ d i

theorem split_gridPoly (d : Fin (n+1) → ℕ) (a : Fin (n+1) → K) :
    finSuccEquiv K n (gridPoly d a) =
      (Polynomial.X - Polynomial.C (C (a 0))) ^ d 0 *
        Polynomial.C (gridPoly (Fin.tail d) (Fin.tail a)) := by
  have hc (z : K) : finSuccEquiv K n (C z) = Polynomial.C (C z) := by
    simp [finSuccEquiv_apply]
  unfold gridPoly
  rw [Fin.prod_univ_succ, map_mul, map_pow, map_sub, finSuccEquiv_X_zero, hc, map_prod, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [map_pow, map_sub, finSuccEquiv_X_succ, hc, Fin.tail]

private theorem gridPoly_lc (d : Fin (n+1) → ℕ) (a : Fin (n+1) → K) :
    (finSuccEquiv K n (gridPoly d a)).leadingCoeff = gridPoly (Fin.tail d) (Fin.tail a) := by
  rw [split_gridPoly, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_pow,
    Polynomial.leadingCoeff_X_sub_C, one_pow, one_mul, Polynomial.leadingCoeff_C]

theorem gridPoly_ne (d : Fin n → ℕ) (a : Fin n → K) : gridPoly d a ≠ 0 := by
  induction n with
  | zero => simp [gridPoly]
  | succ n ih =>
    intro hz
    apply ih (Fin.tail d) (Fin.tail a)
    rw [← gridPoly_lc, hz, map_zero, Polynomial.leadingCoeff_zero]

theorem degrees_gridPoly (d : Fin n → ℕ) (a : Fin n → K) : degrees (gridPoly d a) = d := by
  induction n with
  | zero => exact funext fun i => Fin.elim0 i
  | succ n ih =>
    rw [degrees, gridPoly_lc, ih, split_gridPoly, Polynomial.natDegree_mul_C (gridPoly_ne _ _),
      Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    exact Fin.cons_self_tail d

/-- A monomial times a polynomial with nonzero constant coefficient has
least total degree exactly the sum of the monomial's exponents. -/
theorem mult_of_shift_factor {P Q : Poly K n} {x : Fin n → K} {m : Fin n →₀ ℕ}
    (h : shift x P = monomial m 1 * Q) (hQ : constantCoeff Q ≠ 0) :
    mult P x = ∑ i, m i := by
  have hm : (shift x P).coeff m ≠ 0 := by
    rw [h, coeff_monomial_mul', ite_eq_left le_rfl, tsub_self, one_mul]
    exact hQ
  have hP : P ≠ 0 := by
    intro hz
    exact hm (by rw [hz, map_zero]; rfl)
  refine le_antisymm (mult_le P x m hm) ?_
  obtain ⟨u,hu,hne⟩ := mult_attained P hP x
  rw [h,coeff_monomial_mul'] at hne
  have hle : m ≤ u := by
    by_contra he
    exact hne (ite_eq_right he)
  exact (Finset.sum_le_sum (fun i _ => hle i)).trans_eq hu

theorem mult_gridPoly (d : Fin n → ℕ) (a x : Fin n → K) :
    mult (gridPoly d a) x = ∑ i, if x i = a i then d i else 0 := by
  let m : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm
    (fun i => if x i = a i then d i else 0)
  let q : Fin n → Poly K n := fun i => if x i = a i then 1
    else (X i + C (x i) - C (a i)) ^ d i
  change mult (gridPoly d a) x = ∑ i, m i
  refine mult_of_shift_factor (Q := ∏ i, q i) ?_ ?_
  · rw [gridPoly, map_prod, monomial_eq, map_one, one_mul,
      Finsupp.prod_fintype _ _ (fun i => pow_zero _), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : x i = a i <;> simp [m,q,hi]
  · rw [map_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    by_cases hi : x i = a i
    · simp [q,hi]
    · simpa [q,hi] using pow_ne_zero (d i) (sub_ne_zero.mpr hi)

end PolyHits
end
end GoldbachCircleToolkit

namespace GoldbachCircleToolkit
/-! Exact weighted projection moments for unit weights and repeated fixed guesses. -/

namespace Replica
open Finset GoldbachCircleToolkit.MultiplicityProjection
open scoped Classical
noncomputable section

variable {K : Type*} {n : ℕ}

/-- All labels above i predict the same prescribed value a i. -/
def fixedGuesses (d : Fin n → ℕ) (a : Fin n → K) :
    (i : Fin n) → Fin (d i) → (Fin n → K) → Option K := fun i _ _ => some (a i)

theorem fixed_card (d : Fin n → ℕ) (a x : Fin n → K) :
    (successes (fixedGuesses d a) x).card = ∑ i, if x i = a i then d i else 0 := by
  rw [successes, card_sigma]
  refine sum_congr rfl fun i _ => ?_
  by_cases hx : x i = a i
  · simp [fixedGuesses, hx]
  · simp [fixedGuesses, hx, Ne.symm hx]

/-- Each projected point has exactly one lift satisfying every specified label,
provided the sample is closed under resetting the specified coordinates. -/
theorem fixed_projection_eq (d : Fin n → ℕ) (a : Fin n → K) (X : Finset (Fin n → K))
    (T : Finset (Label d))
    (hX : ∀ x ∈ X, (fun i => if i ∈ T.image Sigma.fst then a i else x i) ∈ X) :
    ∑ x ∈ X with T ⊆ successes (fixedGuesses d a) x, (1 : ℝ) =
      projectionMass X (fun _ => 1) (T.image Sigma.fst) := by
  let I := T.image Sigma.fst
  let Y := X.filter fun x => T ⊆ successes (fixedGuesses d a) x
  have hinj : Set.InjOn (outside I) (Y : Set (Fin n → K)) := by
    intro x hx y hy hxy
    exact decode (fixedGuesses d a) (fun _ _ _ _ _ => rfl) (T := T)
      (mem_filter.mp hx).2 (mem_filter.mp hy).2 fun i hi => congrFun hxy ⟨i,hi⟩
  have he : Y.image (outside I) = X.image (outside I) := by
    refine Subset.antisymm (image_mono _ (filter_subset _ _)) ?_
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    let z := fun i => if i ∈ I then a i else x i
    refine mem_image.mpr ⟨z, mem_filter.mpr ⟨hX x hx, ?_⟩, ?_⟩
    · intro p hp
      have hi : p.1 ∈ I := mem_image_of_mem _ hp
      simp [successes, fixedGuesses, z, hi]
    · funext j
      simp [outside, z, j.property]
  have hc : Y.card = (X.image (outside I)).card := by rw [← he, card_image_of_injOn hinj]
  rw [projectionMass_one, sum_const, nsmul_eq_mul, mul_one]
  exact congrArg Nat.cast hc

/-- Exact equality for every k on samples closed under arbitrary resets to a. -/
theorem resetMoment_eq (d : Fin n → ℕ) (a : Fin n → K) (X : Finset (Fin n → K))
    (hX : ∀ I : Finset (Fin n), ∀ x ∈ X, (fun i => if i ∈ I then a i else x i) ∈ X)
    (k : ℕ) :
    ∑ x ∈ X, (1 : ℝ) * ((∑ i, if x i = a i then d i else 0).choose k : ℝ) =
      ∑ h ∈ profiles d k, (∏ i, (d i).choose (h i) : ℕ) *
        projectionMass X (fun _ => 1) (support h) := by
  rw [← sum_grouped d k (projectionMass X (fun _ => 1))]
  calc
    _ = ∑ x ∈ X, ∑ T ∈ (univ : Finset (Label d)).powersetCard k,
        if T ⊆ successes (fixedGuesses d a) x then (1 : ℝ) else 0 := by
      refine sum_congr rfl fun x _ => ?_
      let H := successes (fixedGuesses d a) x
      have he : ((univ : Finset (Label d)).powersetCard k).filter
          (fun T => T ⊆ H) = H.powersetCard k := by
        ext T
        simp [mem_powersetCard, and_comm]
      conv_rhs => rw [← sum_filter, he, sum_const, card_powersetCard, nsmul_eq_mul, mul_comm]
      unfold H
      rw [fixed_card]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun T _ => ?_
      rw [← sum_filter]
      exact fixed_projection_eq d a X T (hX _)

/-- Product grids containing the center attain the full profile formula
simultaneously for every binomial order, even with repeated coordinates. -/
theorem gridMoment_eq (d : Fin n → ℕ) (a : Fin n → K) (S : Fin n → Finset K)
    (ha : ∀ i, a i ∈ S i) (k : ℕ) :
    ∑ x ∈ Fintype.piFinset S, (1 : ℝ) * ((∑ i, if x i = a i then d i else 0).choose k : ℝ) =
      ∑ h ∈ profiles d k, (∏ i, (d i).choose (h i) : ℕ) *
        projectionMass (Fintype.piFinset S) (fun _ => 1) (support h) := by
  refine resetMoment_eq d a _ ?_ k
  intro I x hx
  refine Fintype.mem_piFinset.mpr fun i => ?_
  split
  · exact ha i
  · exact Fintype.mem_piFinset.mp hx i

end
end Replica
end GoldbachCircleToolkit

namespace GoldbachCircleToolkit
/-! Equality in the weighted moment bound for translated grid monomials,
with unit sample weights. The tail conversion need not be sharp. -/

open scoped Classical
open Finset GoldbachCircleToolkit.MultiplicityProjection

namespace PolyHits

variable {K : Type*} [Field K] {n : ℕ}

/-- Any sample closed under resetting coordinates to the center works.
Both sides use the actual polynomial data of the general moment bound. -/
theorem resetPolyMoment_eq (d : Fin n → ℕ) (a : Fin n → K) (X : Finset (Fin n → K))
    (hX : ∀ I : Finset (Fin n), ∀ x ∈ X, (fun i => if i ∈ I then a i else x i) ∈ X)
    (k : ℕ) :
    ∑ x ∈ X, (1 : ℝ) * ((mult (gridPoly d a) x).choose k : ℝ) =
      ∑ h ∈ Replica.profiles (degrees (gridPoly d a)) k,
        (∏ i, (degrees (gridPoly d a) i).choose (h i) : ℕ) *
          projectionMass X (fun _ => 1) (Replica.support h) := by
  simp only [degrees_gridPoly, mult_gridPoly]
  exact Replica.resetMoment_eq d a X hX k

/-- Every grid containing the center gives equality at every moment order. -/
theorem gridPolyMoment_eq (d : Fin n → ℕ) (a : Fin n → K) (S : Fin n → Finset K)
    (ha : ∀ i, a i ∈ S i) (k : ℕ) :
    ∑ x ∈ Fintype.piFinset S, (1 : ℝ) * ((mult (gridPoly d a) x).choose k : ℝ) =
      ∑ h ∈ Replica.profiles (degrees (gridPoly d a)) k,
        (∏ i, (degrees (gridPoly d a) i).choose (h i) : ℕ) *
          projectionMass (Fintype.piFinset S) (fun _ => 1) (Replica.support h) := by
  simp only [degrees_gridPoly, mult_gridPoly]
  exact Replica.gridMoment_eq d a S ha k

end PolyHits
end GoldbachCircleToolkit
