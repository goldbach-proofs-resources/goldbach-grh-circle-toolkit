import Mathlib

/-!
# Prime-field points on a separated quartic

If the affine equation `P(y) = Q(x)` is geometrically irreducible,
with `P` of degree four and `1 ≤ deg Q ≤ 4`, the number of
solutions differs from `p` by at most `52 * Real.sqrt p`.
The proof applies Stepanov's method to both fixed and nonfixed points
in the geometric fibers over prime-field abscissae.

Proof by allezgavin with Codex (GPT-6.3-Astra).
Adapted from the author's published Stepanov.lean
in CGandGameEngineLearner/goldbach-proofs at 35dbe338deefc276261e6f6744487fa454e152b1.
SPDX-License-Identifier: Apache-2.0
This version changes the parameter choice, error analysis and public interface.
See the attribution note for details.
-/

section JetInterpolation

/- Elementary derivative interpolation for the Stepanov method. -/
noncomputable section
namespace GoldbachCircleToolkit.QuarticStepanov

open Finset

variable {K R : Type*} [Field K] [CommRing R] [Algebra K R]
variable (D : Derivation K R R) (e : R →ₐ[K] K)

def jet (n : ℕ) : R →ₗ[K] R := D.toLinearMap ^ n

@[simp] lemma jet_zero (a : R) : jet D 0 a = a := by simp [jet]

lemma jet_succ (n : ℕ) (a : R) : jet D (n+1) a = jet D n (D a) := by
  rw [jet, pow_succ]
  rfl

lemma jet_succ' (n : ℕ) (a : R) : jet D (n+1) a = D (jet D n a) := by
  rw [jet, pow_succ']
  rfl

lemma jet_mul_const (n : ℕ) (a b : R) (hb : D b = 0) :
    jet D n (a*b) = jet D n a * b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [jet_succ', ih, D.leibniz, hb, jet_succ']
    simp [mul_comm]

lemma jet_mul_vanish {n : ℕ} {a : R} (ha : ∀ i ≤ n, e (jet D i a) = 0) (b : R) :
    e (jet D n (a*b)) = 0 := by
  induction n generalizing a b with
  | zero => simpa using congrArg (fun v => v * e b) (ha 0 le_rfl)
  | succ n ih =>
    rw [jet_succ, D.leibniz, smul_eq_mul, smul_eq_mul, mul_comm b,
      map_add, map_add, ih (fun i hi => ha i (by omega)), ih, add_zero]
    intro i hi
    rw [← jet_succ]
    exact ha _ (by omega)

lemma jet_pow_low {x : R} (hx : e x = 0) (b : R) {n m : ℕ} (h : n < m) :
    e (jet D n (x^m * b)) = 0 := by
  induction n generalizing m b with
  | zero =>
    rw [jet_zero, map_mul, map_pow, hx, zero_pow (by omega : m ≠ 0), zero_mul]
  | succ n ih =>
    rw [jet_succ, D.leibniz, D.leibniz_pow, smul_eq_mul, smul_eq_mul, nsmul_eq_mul,
        smul_eq_mul, show b * (↑m * (x ^ (m-1) * D x)) = x^(m-1) * (m * b * D x) by ring,
        map_add, map_add, ih _ (by omega), ih _ (by omega), add_zero]

lemma jet_pow_diag {x : R} (hx : e x = 0) (b : R) (n : ℕ) :
    e (jet D n (x^n * b)) = (n.factorial:K) * e (D x)^n * e b := by
  induction n generalizing b with
  | zero => simp
  | succ n ih =>
    rw [jet_succ, D.leibniz, D.leibniz_pow, smul_eq_mul, smul_eq_mul, nsmul_eq_mul,
        smul_eq_mul, Nat.add_sub_cancel,
        show b * (↑(n+1 : ℕ) * (x^n * D x)) = x^n * (↑(n+1 : ℕ) * b * D x) by ring,
        map_add, map_add, jet_pow_low D e hx _ (Nat.lt_succ_self n), ih]
    simp only [map_mul, map_natCast, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    ring

lemma jet_pow_diag_ne {p : ℕ} [CharP K p] [Fact p.Prime] {x : R}
    (hx : e x = 0) (hd : e (D x) ≠ 0) {b : R} (hb : e b ≠ 0) {n : ℕ} (hn : n < p) :
    e (jet D n (x^n * b)) ≠ 0 := by
  rw [jet_pow_diag D e hx]
  have hp : p.Prime := Fact.out
  have hf : (n.factorial : K) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff K p, hp.dvd_factorial]
    exact not_le.mpr hn
  exact mul_ne_zero (mul_ne_zero hf (pow_ne_zero _ hd)) hb

lemma jet_li {ι κ : Type*} [Fintype ι] [Fintype κ] {m : ℕ}
    (ev : ι → R →ₐ[K] K) (u : ι → Fin m → R) (w : κ → R)
    (hw : LinearIndependent K w)
    (hz : ∀ i (j : Fin m) k, ev i (jet D j.val (w k)) = 0)
    (hoff : ∀ i i' : ι, i ≠ i' → ∀ j k : Fin m, ev i (jet D j.val (u i' k)) = 0)
    (hlo : ∀ i (j k : Fin m), j < k → ev i (jet D j.val (u i k)) = 0)
    (hd : ∀ i (j : Fin m), ev i (jet D j.val (u i j)) ≠ 0) :
    LinearIndependent K (Sum.elim (Function.uncurry u) w) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at hc
  simp only [Sum.elim_inl, Sum.elim_inr, Function.uncurry_apply_pair] at hc
  have hzero (i : ι) (j : Fin m) : c (.inl (i,j)) = 0 := by
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      let L := (ev i).toLinearMap.comp (jet D j.val)
      have h := congrArg L hc
      simp only [map_add, map_sum, map_smul, map_zero, L, LinearMap.comp_apply,
        AlgHom.toLinearMap_apply, hz, mul_zero, sum_const_zero, add_zero, smul_eq_mul] at h
      rw [sum_eq_single i] at h
      · rw [sum_eq_single j] at h
        · exact (mul_eq_zero.mp h).resolve_right (hd i j)
        · intro k _ hne
          rcases lt_or_gt_of_ne hne with hlt|hgt
          · rw [ih k hlt, zero_mul]
          · rw [hlo i j k hgt, mul_zero]
        · simp
      · intro k _ hne
        exact sum_eq_zero fun j' _ => by rw [hoff i k hne.symm j j', mul_zero]
      · simp
  simp only [hzero, zero_smul, sum_const_zero, zero_add] at hc
  rintro (⟨i,j⟩|k)
  · exact hzero i j
  · exact Fintype.linearIndependent_iff.mp hw _ hc k

end GoldbachCircleToolkit.QuarticStepanov
end

end JetInterpolation

section DegreeFiltration

/- The total-degree filtration and its rectangular spanning sets. -/
noncomputable section
namespace GoldbachCircleToolkit.QuarticStepanov

open Finset Polynomial Module

variable (K : Type*) {R : Type*} [Field K] [CommRing R] [Algebra K R]

def filt (x y : R) (n : ℕ) : Submodule K R :=
  Submodule.span K {v | ∃ i j : ℕ, i+j ≤ n ∧ v = x^i * y^j}

abbrev Grid (n : ℕ) := Fin n × Fin 4

def monoXY (x y : R) {n : ℕ} (u : Grid n) : R := x^u.1.val * y^u.2.val

variable {K} {x y a b : R} {n m i j : ℕ}

lemma filt_xy (h : i+j ≤ n) : x^i * y^j ∈ filt K x y n :=
  Submodule.subset_span ⟨i,j,h,rfl⟩

lemma filt_x (h : i ≤ n) : x^i ∈ filt K x y n := by
  simpa using (filt_xy (x := x) (y := y) (K := K) (j := 0) h)

lemma filt_y (h : j ≤ n) : y^j ∈ filt K x y n := by
  simpa using (filt_xy (x := x) (y := y) (K := K) (i := 0) (j := j)
    (n := n) (by omega))

lemma filt_one : (1:R) ∈ filt K x y n := by
  simpa using (filt_x (x := x) (y := y) (K := K) (Nat.zero_le n))

lemma filt_scalar (c : K) : algebraMap K R c ∈ filt K x y n := by
  simpa [Algebra.smul_def] using (filt K x y n).smul_mem c filt_one

lemma filt_mono (h : m ≤ n) : filt K x y m ≤ filt K x y n := by
  apply Submodule.span_mono
  rintro v ⟨i,j,hi,hv⟩
  exact ⟨i,j,hi.trans h,hv⟩

lemma filt_ind {T : R → Prop} (ha : a ∈ filt K x y n)
    (hmon : ∀ i j : ℕ, i+j ≤ n → T (x^i * y^j))
    (hz : T 0) (hadd : ∀ a b, T a → T b → T (a+b))
    (hsmul : ∀ (c : K) a, T a → T (c • a)) : T a := by
  induction ha using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i,j,hij,rfl⟩ := hv
    exact hmon i j hij
  | zero => exact hz
  | add a b _ _ ha hb => exact hadd a b ha hb
  | smul c a _ ha => exact hsmul c a ha

lemma filt_mul (ha : a ∈ filt K x y n) (hb : b ∈ filt K x y m) :
    a*b ∈ filt K x y (n+m) := by
  let U := filt K x y (n+m)
  refine filt_ind (T := fun z => z*b ∈ U) ha ?_ (by simp)
    (fun a b h k => by rw [add_mul]; exact U.add_mem h k)
    (fun c a h => by rw [smul_mul_assoc]; exact U.smul_mem c h)
  intro i j hij
  refine filt_ind (T := fun z => x^i * y^j * z ∈ U) hb ?_ (by simp)
    (fun a b h k => by rw [mul_add]; exact U.add_mem h k)
    (fun c a h => by rw [mul_smul_comm]; exact U.smul_mem c h)
  intro k l hkl
  rw [mul_mul_mul_comm, ← pow_add, ← pow_add]
  exact filt_xy (n := n+m) (by omega)

lemma filt_pow (ha : a ∈ filt K x y n) (m : ℕ) : a^m ∈ filt K x y (n*m) := by
  induction m with
  | zero => rw [pow_zero]; exact filt_one
  | succ m ih => rw [pow_succ, Nat.mul_succ]; exact filt_mul ih ha

lemma filt_prod {ι : Type*} (s : Finset ι) (f : ι → R) (hf : ∀ i ∈ s, f i ∈ filt K x y n) :
    ∏ i ∈ s, f i ∈ filt K x y (n*s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty]; exact filt_one
  | @insert i s hi ih =>
    rw [prod_insert hi, card_insert_of_notMem hi, Nat.mul_succ, mul_comm (f i)]
    exact filt_mul (ih fun j hj => hf j (mem_insert_of_mem hj)) (hf i (mem_insert_self ..))

lemma filt_grid (u : Grid n) : monoXY x y u ∈ filt K x y (n+3) :=
  filt_xy (by have := u.1.isLt; have := u.2.isLt; omega)

lemma filt_jet (D : Derivation K R R) (hx : D x ∈ filt K x y 3)
    (hy : D y ∈ filt K x y 3) (ha : a ∈ filt K x y n) :
    D a ∈ filt K x y (n+2) := by
  let U := filt K x y (n+2)
  refine filt_ind (T := fun z => D z ∈ U) ha ?_ (by simp)
    (fun a b h k => by rw [map_add]; exact U.add_mem h k)
    (fun c a h => by rw [D.map_smul]; exact U.smul_mem c h)
  intro i j hij
  rw [D.leibniz, smul_eq_mul, smul_eq_mul]
  apply U.add_mem
  · cases j with
    | zero => simp
    | succ j =>
      rw [D.leibniz_pow, Nat.add_sub_cancel, smul_eq_mul, mul_smul_comm, ← mul_assoc]
      exact U.smul_of_tower_mem _ (filt_mono (show i+j+3 ≤ n+2 by omega)
        (filt_mul (filt_xy le_rfl) hy))
  · cases i with
    | zero => simp
    | succ i =>
      rw [D.leibniz_pow, Nat.add_sub_cancel, smul_eq_mul, mul_smul_comm, ← mul_assoc,
          mul_comm (y^j)]
      exact U.smul_of_tower_mem _ (filt_mono (show i+j+3 ≤ n+2 by omega)
        (filt_mul (filt_xy le_rfl) hx))

lemma filt_iter (D : Derivation K R R) (hx : D x ∈ filt K x y 3)
    (hy : D y ∈ filt K x y 3) (ha : a ∈ filt K x y n) (i : ℕ) :
    jet D i a ∈ filt K x y (n+2*i) := by
  induction i with
  | zero => simpa
  | succ i ih =>
    rw [jet_succ', Nat.mul_succ, ← add_assoc]
    exact filt_jet D hx hy ih

end GoldbachCircleToolkit.QuarticStepanov
end

end DegreeFiltration

section PolynomialGrid

noncomputable section
namespace GoldbachCircleToolkit.QuarticStepanov
open Finset Polynomial Module

/-- A monic quartic on the left and a nonconstant polynomial of degree at most four on the right. -/
structure Forms (K : Type*) [Field K] where
  P : K[X]
  Q : K[X]
  monic : P.Monic
  deg : P.natDegree = 4
  pos : 1 ≤ Q.natDegree
  le : Q.natDegree ≤ 4

variable {K R : Type*} [Field K] [CommRing R] [Algebra K R]
variable (f : Forms K) {x y : R}

def Forms.On (x y : R) : Prop := aeval y f.P = aeval x f.Q

lemma Forms.on_map {S : Type*} [CommRing S] [Algebra K S]
    (h : f.On x y) (g : R →ₐ[K] S) : f.On (g x) (g y) := by
  unfold Forms.On at *
  simpa only [aeval_algHom_apply] using congrArg g h

lemma Forms.pow_eq (h : f.On x y) :
    y^4 = (∑ i ∈ range 5, f.Q.coeff i • x^i) -
      ∑ i ∈ range 4, f.P.coeff i • y^i := by
  have hp : f.P.coeff 4 = 1 := f.deg ▸ f.monic.coeff_natDegree
  unfold Forms.On at h
  rw [aeval_eq_sum_range, f.deg, sum_range_succ, hp, one_smul,
      aeval_eq_sum_range' (Nat.lt_succ_of_le f.le)] at h
  exact eq_sub_of_add_eq' h

def rect (K : Type*) [Field K] [Algebra K R] (x y : R) (n : ℕ) : Submodule K R :=
  Submodule.span K (Set.range (monoXY x y (n := n)))

lemma reduceGrid (h : f.On x y) {n : ℕ} (i j : ℕ) (hij : i+j < n) :
    x^i * y^j ∈ rect K x y n := by
  induction j using Nat.strong_induction_on generalizing i with
  | ind j ih =>
    by_cases hj : j < 4
    · exact Submodule.subset_span ⟨(⟨i,by omega⟩, ⟨j,hj⟩),rfl⟩
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hj)
    rw [pow_add, mul_comm (y^4), ← mul_assoc, f.pow_eq h, mul_sub, mul_sum, mul_sum]
    apply Submodule.sub_mem
    · apply Submodule.sum_mem
      intro k hk
      have hk' := mem_range.mp hk
      rw [mul_smul_comm, mul_right_comm, ← pow_add]
      exact Submodule.smul_mem _ _ (ih l (by omega) (i+k) (by omega))
    · apply Submodule.sum_mem
      intro k hk
      have hk' := mem_range.mp hk
      rw [mul_smul_comm, mul_assoc, ← pow_add]
      exact Submodule.smul_mem _ _ (ih (l+k) (by omega) i (by omega))

lemma filt_le_rect (h : f.On x y) {m n : ℕ} (hm : m < n) :
    filt K x y m ≤ rect K x y n := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,j,hij,rfl⟩
  exact reduceGrid f h i j (by omega)

lemma span_size {ι κ : Type*} [Fintype ι] [Fintype κ]
    {u : ι → R} (hu : LinearIndependent K u)
    (w : κ → R) (huw : ∀ i, u i ∈ Submodule.span K (Set.range w)) :
    Fintype.card ι ≤ Fintype.card κ := by
  have h : Submodule.span K (Set.range u) ≤ Submodule.span K (Set.range w) :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr huw)
  have := Module.Finite.span_of_finite K (Set.finite_range w)
  rw [← finrank_span_eq_card hu]
  exact (Submodule.finrank_mono h).trans (finrank_range_le_card w)

lemma grid_size (h : f.On x y) {ι : Type*} [Fintype ι] {u : ι → R}
    (hu : LinearIndependent K u) {n : ℕ} (hw : ∀ i, u i ∈ filt K x y n) :
    Fintype.card ι ≤ (n+1)*4 := by
  simpa [Grid] using span_size hu (monoXY x y (n := n+1))
    (fun i => filt_le_rect f h (Nat.lt_succ_self n) (hw i))

end GoldbachCircleToolkit.QuarticStepanov
end

end PolynomialGrid

section TangentDerivation

/- Tangent differentiation on the coordinate ring of P(y) = Q(x). -/
noncomputable section
namespace GoldbachCircleToolkit.QuarticStepanov.Forms

open Polynomial Polynomial.Bivariate AdjoinRoot

variable {K : Type*} [Field K] (f : Forms K)

/-- The polynomial in Y over K[X] defining the separated curve. -/
def eqn : Polynomial K[X] := f.P.map C - C f.Q

abbrev Coord := AdjoinRoot f.eqn

def xx : f.Coord := AdjoinRoot.mk f.eqn (C X)

def yy : f.Coord := AdjoinRoot.mk f.eqn X

private def raw (g : Polynomial K[X]) : Polynomial K[X] :=
  (derivative f.P).map C * swap (derivative (swap g)) + C (derivative f.Q) * derivative g

private lemma raw_mul (a b : Polynomial K[X]) :
    f.raw (a*b) = a*f.raw b + b*f.raw a := by
  simp only [raw, map_mul, derivative_mul, map_add, swap_swap_apply]
  ring

private lemma raw_add (a b : Polynomial K[X]) :
    f.raw (a+b) = f.raw a + f.raw b := by
  simp only [raw, map_add]
  ring

private lemma raw_eqn : f.raw f.eqn = 0 := by
  simp only [raw, eqn, map_sub, swap_map_C, swap_C, derivative_C, derivative_map,
    map_zero]
  ring

private lemma raw_respects {a b : Polynomial K[X]} (h : AdjoinRoot.mk f.eqn a = AdjoinRoot.mk f.eqn b) :
    AdjoinRoot.mk f.eqn (f.raw a) = AdjoinRoot.mk f.eqn (f.raw b) := by
  rw [mk_eq_mk] at h ⊢
  obtain ⟨c,hc⟩ := h
  have he : f.raw (a-b) = f.raw a - f.raw b := by
    simp only [raw, map_sub]
    ring
  rw [← he, hc, raw_mul, raw_eqn, mul_zero, add_zero]
  exact dvd_mul_right _ _

private def tangentFn (a : f.Coord) : f.Coord :=
  AdjoinRoot.mk f.eqn (f.raw (mk_surjective a).choose)

private lemma tangentFn_mk (a : Polynomial K[X]) :
    f.tangentFn (AdjoinRoot.mk f.eqn a) = AdjoinRoot.mk f.eqn (f.raw a) :=
  f.raw_respects (mk_surjective _).choose_spec

private lemma tangentFn_mul (a b : f.Coord) :
    f.tangentFn (a*b) = a*f.tangentFn b + b*f.tangentFn a := by
  obtain ⟨a,rfl⟩ := mk_surjective a
  obtain ⟨b,rfl⟩ := mk_surjective b
  rw [← map_mul, tangentFn_mk, tangentFn_mk, tangentFn_mk, raw_mul, map_add, map_mul, map_mul]

def tangent : Derivation K f.Coord f.Coord := by
  refine Derivation.mk' { toFun := f.tangentFn, map_add' := ?_, map_smul' := ?_ }
    (fun a b => f.tangentFn_mul a b)
  · intro a b
    obtain ⟨a,rfl⟩ := mk_surjective a
    obtain ⟨b,rfl⟩ := mk_surjective b
    rw [← map_add, tangentFn_mk, tangentFn_mk, tangentFn_mk, raw_add, map_add]
  · intro c a
    change f.tangentFn (c • a) = c • f.tangentFn a
    have hzero : f.tangentFn (algebraMap K f.Coord c) = 0 := by
      change f.tangentFn (AdjoinRoot.mk f.eqn (C (C c))) = 0
      rw [tangentFn_mk]
      simp [raw, swap_C_C]
    rw [Algebra.smul_def, tangentFn_mul, hzero, mul_zero, add_zero, Algebra.smul_def]

private lemma tangent_mk (a : Polynomial K[X]) :
    f.tangent (AdjoinRoot.mk f.eqn a) = AdjoinRoot.mk f.eqn (f.raw a) :=
  f.tangentFn_mk a

lemma eval_yy (g : K[X]) : aeval f.yy g = AdjoinRoot.mk f.eqn (g.map C) :=
  AdjoinRoot.aeval_eq_of_algebra f.eqn g

lemma eval_xx (g : K[X]) : aeval f.xx g = AdjoinRoot.mk f.eqn (C g) := by
  induction g using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add, ha, hb, map_add, map_add]
  | monomial i c =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, aeval_C, map_pow, aeval_X,
      map_mul, map_pow, map_mul, map_pow]
    rfl

lemma on_xy : f.On f.xx f.yy := by
  rw [On, eval_yy, eval_xx, ← sub_eq_zero, ← map_sub]
  exact mk_self (f := f.eqn)

lemma tangent_xx : f.tangent f.xx = aeval f.yy (derivative f.P) := by
  rw [eval_yy, xx, tangent_mk]
  simp [raw, swap_X]

lemma tangent_yy : f.tangent f.yy = aeval f.xx (derivative f.Q) := by
  rw [eval_xx, yy, tangent_mk]
  simp [raw, swap_Y]

end GoldbachCircleToolkit.QuarticStepanov.Forms
end

end TangentDerivation

section CoordinateAlgebra

noncomputable section
namespace GoldbachCircleToolkit.QuarticStepanov.Forms
open Polynomial AdjoinRoot Finset

variable {K : Type*} [Field K] (f : Forms K)

lemma eqn_deg : f.eqn.natDegree = 4 := by
  unfold eqn
  rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_map, f.deg]
  rw [natDegree_C, natDegree_map, f.deg]
  decide

lemma eqn_monic : f.eqn.Monic := by
  apply (f.monic.map C).sub_of_left
  apply degree_lt_degree
  rw [natDegree_C, natDegree_map, f.deg]
  decide

lemma powers_y : LinearIndependent K[X] (fun i : Fin 4 => f.yy ^ i.val) := by
  let b := powerBasis' f.eqn_monic
  have hd : b.dim = 4 := f.eqn_deg
  let g : Fin 4 → Fin b.dim := Fin.cast hd.symm
  have hg : Function.Injective g := by
    intro i j hij
    exact Fin.ext (congrArg (Fin.val : Fin b.dim → ℕ) hij)
  have h := b.basis.linearIndependent.comp g hg
  simp only [Function.comp_def, b.basis_eq_pow] at h
  exact h

lemma grid_li (n : ℕ) : LinearIndependent K (monoXY f.xx f.yy (n := n)) := by
  have hx : LinearIndependent K (fun i : Fin n => (X:K[X])^i.val) := by
    simpa [coe_basisMonomials, Function.comp_def, monomial_one_right_eq_X_pow] using
      (basisMonomials K).linearIndependent.comp (Fin.val : Fin n → ℕ) Fin.val_injective
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let g (j : Fin 4) := ∑ i : Fin n, c (i,j) • (X : K[X])^i.val
  have hg : ∑ j : Fin 4, g j • f.yy^j.val = 0 := by
    rw [Fintype.sum_prod_type, sum_comm] at hc
    refine Eq.trans ?_ hc
    apply sum_congr rfl
    intro j _
    unfold g
    rw [sum_smul]
    apply sum_congr rfl
    intro i _
    rw [smul_assoc, Algebra.smul_def (X^i.val : K[X]), map_pow]
    rfl
  rintro ⟨i,j⟩
  exact Fintype.linearIndependent_iff.mp hx (fun k => c (k,j))
    (Fintype.linearIndependent_iff.mp f.powers_y g hg j) i

lemma tangent_x_deg : f.tangent f.xx ∈ filt K f.xx f.yy 3 := by
  have h := natDegree_derivative_le f.P
  rw [f.deg] at h
  rw [tangent_xx, aeval_eq_sum_range' (n := 4) (by omega)]
  exact Submodule.sum_mem _ fun i hi =>
    Submodule.smul_mem _ _ (filt_y (Nat.le_of_lt_succ (mem_range.mp hi)))

lemma tangent_y_deg : f.tangent f.yy ∈ filt K f.xx f.yy 3 := by
  have h := natDegree_derivative_le f.Q
  have := f.le
  rw [tangent_yy, aeval_eq_sum_range' (n := 4) (by omega)]
  exact Submodule.sum_mem _ fun i hi =>
    Submodule.smul_mem _ _ (filt_x (Nat.le_of_lt_succ (mem_range.mp hi)))

def atPt (s t : K) (h : f.P.eval t = f.Q.eval s) : f.Coord →ₐ[K] K := by
  refine liftAlgHom f.eqn (aeval s) t ?_
  rw [eqn, eval₂_sub, eval₂_map, eval₂_C]
  have he : (aeval s).toRingHom.comp C = RingHom.id K := by
    ext c
    simp
  change eval₂ ((aeval s).toRingHom.comp C) t f.P - aeval s f.Q = 0
  rw [he]
  exact sub_eq_zero.mpr h

@[simp] lemma atPt_x {s t : K} (h : f.P.eval t = f.Q.eval s) :
    f.atPt s t h f.xx = s := by
  change f.atPt s t h (of f.eqn X) = s
  rw [atPt, liftAlgHom_of, aeval_X]

@[simp] lemma atPt_y {s t : K} (h : f.P.eval t = f.Q.eval s) :
    f.atPt s t h f.yy = t := by
  change f.atPt s t h (root f.eqn) = t
  rw [atPt, liftAlgHom_root]

@[simp] lemma atPt_dx {s t : K} (h : f.P.eval t = f.Q.eval s) :
    f.atPt s t h (f.tangent f.xx) = (derivative f.P).eval t := by
  rw [tangent_xx, ← aeval_algHom_apply, atPt_y]
  rfl

end GoldbachCircleToolkit.QuarticStepanov.Forms
end

end CoordinateAlgebra

section VanishingBound

noncomputable section
namespace GoldbachCircleToolkit.QuarticStepanov
open Finset

variable {K R ι : Type*} [Field K] [CommRing R] [Algebra K R] [Fintype ι]
variable (ev : ι → R →ₐ[K] K) (x y : R)

private lemma separator (hinj : Function.Injective fun i => (ev i x, ev i y)) (i : ι) :
    ∃ a ∈ filt K x y (Fintype.card ι), ev i a ≠ 0 ∧ ∀ j, j ≠ i → ev j a = 0 := by
  classical
  let l (j : ι) := if i = j then (1:R) else
    if ev i x = ev j x then y - algebraMap K R (ev j y) else x - algebraMap K R (ev j x)
  refine ⟨∏ j, l j, ?_, ?_, ?_⟩
  · have hl (j : ι) (_ : j ∈ univ) : l j ∈ filt K x y 1 := by
      have hx : x ∈ filt K x y 1 := by simpa using filt_x (x := x) (y := y) (K := K) (le_refl 1)
      have hy : y ∈ filt K x y 1 := by simpa using filt_y (x := x) (y := y) (K := K) (le_refl 1)
      dsimp [l]
      split
      · exact filt_one
      split
      · exact Submodule.sub_mem _ hy (filt_scalar _)
      · exact Submodule.sub_mem _ hx (filt_scalar _)
    simpa using filt_prod univ l hl
  · rw [map_prod]
    apply prod_ne_zero_iff.mpr
    intro j _
    dsimp [l]
    split
    · simp
    next hij =>
      split
      next hx =>
        rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply, sub_eq_zero]
        exact fun hy => hij (hinj (Prod.ext hx hy))
      next hx => simpa [sub_eq_zero] using hx
  · intro j hji
    rw [map_prod]
    apply prod_eq_zero (mem_univ j)
    dsimp [l]
    rw [ite_eq_right hji.symm]
    split <;> simp

private lemma mul_indep {κ : Type*} [Fintype κ] [IsDomain R] {a : R}
    (ha : a ≠ 0) {w : κ → R} (hw : LinearIndependent K w) :
    LinearIndependent K (fun k => a * w k) := by
  rw [Fintype.linearIndependent_iff] at hw ⊢
  intro g hg
  simp only [← mul_smul_comm, ← mul_sum] at hg
  exact hw _ ((mul_eq_zero.mp hg).resolve_left ha)

/-- Elementary intersection bound with multiplicities, allowing a bounded
    additive loss from enclosing the total-degree triangle in a rectangle. -/
theorem jet_bound [IsDomain R] {p : ℕ} [Fact p.Prime] [CharP K p]
    (f : Forms K) (hon : f.On x y)
    (hli : ∀ n : ℕ, LinearIndependent K (monoXY x y (n := n)))
    (D : Derivation K R R) (hinj : Function.Injective fun i => (ev i x, ev i y))
    (hreg : ∀ i, ev i (D x) ≠ 0)
    {H m : ℕ} (hm : m ≤ p) {a : R} (ha : a ≠ 0) (hdeg : a ∈ filt K x y H)
    (hjet : ∀ i j, j < m → ev i (jet D j a) = 0) :
    Fintype.card ι * m ≤ 4*(H+4) := by
  classical
  choose r hr hne hvan using separator ev x y hinj
  let n := m + Fintype.card ι * m
  let l (i : ι) := x - algebraMap K R (ev i x)
  let u (i : ι) (j : Fin m) := (l i)^j.val * (r i)^m
  let w (k : Grid n) := a * monoXY x y k
  have hl (i : ι) : ev i (l i) = 0 := by simp [l]
  have hli' : LinearIndependent K (Sum.elim (Function.uncurry u) w) := by
    refine jet_li D ev u w (mul_indep ha (hli n)) ?_ ?_ ?_ ?_
    · intro i j k
      exact jet_mul_vanish D (ev i) (fun t ht => hjet i t (lt_of_le_of_lt ht j.isLt)) _
    · intro i i' hii j k
      unfold u
      rw [mul_comm]
      exact jet_pow_low D (ev i) (hvan i' i hii) _ j.isLt
    · intro i j k hjk
      exact jet_pow_low D (ev i) (hl i) _ hjk
    · intro i j
      refine jet_pow_diag_ne D (ev i) (p := p) (hl i) ?_ ?_ (j.isLt.trans_le hm)
      · simpa [l, D.map_algebraMap] using hreg i
      · rw [map_pow]
        exact pow_ne_zero _ (hne i)
  have hmem : ∀ v, Sum.elim (Function.uncurry u) w v ∈ filt K x y (H+(n+3)) := by
    rintro (⟨i,j⟩ | k)
    · have hlm : l i ∈ filt K x y 1 := by
        apply Submodule.sub_mem _ _ (filt_scalar _)
        simpa using filt_x (x := x) (y := y) (K := K) (le_refl 1)
      exact filt_mono (show 1*j.val + Fintype.card ι * m ≤ H+(n+3) by unfold n; omega)
        (filt_mul (filt_pow hlm j.val) (filt_pow (hr i) m))
    · exact filt_mul hdeg (filt_grid k)
  have h := grid_size f hon hli' hmem
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Grid] at h
  omega

end GoldbachCircleToolkit.QuarticStepanov
end

end VanishingBound

section FrobeniusIndependence

/- Independence of the products A B^p, by high order interpolation at one
regular point followed by order-one interpolation on a large finite set. -/
noncomputable section
namespace GoldbachCircleToolkit.QuarticStepanov
open Finset

variable {K R : Type*} [Field K] [CommRing R] [Algebra K R]

structure Frame (f : Forms K) (R : Type*) [CommRing R] [Algebra K R] where
  x : R
  y : R
  D : Derivation K R R
  onCurve : f.On x y
  dx : D x ∈ filt K x y 3
  dy : D y ∈ filt K x y 3
  grid : ∀ n : ℕ, LinearIndependent K (monoXY x y (n := n))
  many : ∀ n : ℕ, ∃ ev : Fin n → R →ₐ[K] K,
    Function.Injective (fun i => (ev i x, ev i y)) ∧ ∀ i, ev i (D x) ≠ 0

variable {f : Forms K} (r : Frame f R)
variable [IsDomain R] {p : ℕ} [Fact p.Prime] [CharP K p]

private lemma coeff_vanish {a b : ℕ} (ha : 4*(a+7) < p)
    (e : R →ₐ[K] K) (he : e (r.D r.x) ≠ 0)
    (c : Grid a × Grid b → K)
    (hc : ∑ t, c t • (monoXY r.x r.y t.1 * monoXY r.x r.y t.2 ^ p) = 0)
    (i : Grid a) :
    ∑ j : Grid b, c (i,j) * e (monoXY r.x r.y j)^p = 0 := by
  let g := fun i : Grid a => ∑ j : Grid b, c (i,j) * e (monoXY r.x r.y j)^p
  let w := ∑ i : Grid a, g i • monoXY r.x r.y i
  have hw : w ∈ filt K r.x r.y (a+3) :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (filt_grid i)
  have hpow (t : R) : r.D (t^p) = 0 := by
    have : CharP R p := (Algebra.charP_iff K R p).mp ‹CharP K p›
    rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero R p, zero_mul]
  have hwz : w = 0 := by
    by_contra hwne
    have hj (u : Unit) (s : ℕ) (_ : s < p) : e (jet r.D s w) = 0 := by
      have h := congrArg (fun z => e (jet r.D s z)) hc
      rw [Fintype.sum_prod_type] at h
      simp only [map_sum, map_smul, jet_mul_const _ _ _ _ (hpow _), map_zero,
        map_mul, map_pow, smul_eq_mul] at h
      simp only [w, g, map_sum, map_smul, smul_eq_mul, sum_mul]
      simpa only [mul_assoc, mul_comm, mul_left_comm] using h
    have h := jet_bound (fun _ : Unit => e) r.x r.y f r.onCurve r.grid r.D
      (fun _ _ _ => Subsingleton.elim _ _) (fun _ => he) (le_refl p) hwne hw hj
    simp only [Fintype.card_unit, one_mul] at h
    omega
  exact Fintype.linearIndependent_iff.mp (r.grid a) g hwz i

lemma products_li [IsAlgClosed K] {a b : ℕ} (ha : 4*(a+7) < p) :
    LinearIndependent K (fun t : Grid a × Grid b =>
      monoXY r.x r.y t.1 * monoXY r.x r.y t.2 ^ p) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rintro ⟨i,j⟩
  have hp : p.Prime := Fact.out
  choose d hd using fun k : Grid b => IsAlgClosed.exists_pow_nat_eq (c (i,k)) hp.pos
  let w := ∑ k : Grid b, d k • monoXY r.x r.y k
  have hw : w ∈ filt K r.x r.y (b+3) :=
    Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (filt_grid k)
  have hwz : w = 0 := by
    by_contra hwne
    obtain ⟨ev,hinj,hreg⟩ := r.many (4*(b+7)+1)
    have hj (t) (s : ℕ) (hs : s < 1) : ev t (jet r.D s w) = 0 := by
      rw [show s = 0 by omega, jet_zero]
      apply (frobenius K p).injective
      simp only [w, map_sum, map_smul, smul_eq_mul, map_mul, map_zero,
        frobenius_def, hd]
      exact coeff_vanish r ha (ev t) (hreg t) c hc i
    have h := jet_bound ev r.x r.y f r.onCurve r.grid r.D hinj hreg hp.one_le hwne hw hj
    rw [Fintype.card_fin] at h
    omega
  rw [← hd j, Fintype.linearIndependent_iff.mp (r.grid b) d hwz j, zero_pow hp.ne_zero]

end GoldbachCircleToolkit.QuarticStepanov
end

end FrobeniusIndependence

section GeometricFibers

noncomputable section
namespace GoldbachCircleToolkit.QuarticStepanov.Forms
open Polynomial Finset
open scoped Classical

variable {K : Type*} [Field K] (f : Forms K)

def fiber (s : K) : Finset K := (f.P - C (f.Q.eval s)).roots.toFinset

def bad : Finset K := (derivative f.P).roots.toFinset.biUnion fun t =>
  (f.Q - C (f.P.eval t)).roots.toFinset

lemma fiber_mem {s t : K} : t ∈ f.fiber s ↔ f.P.eval t = f.Q.eval s := by
  have h0 : f.P - C (f.Q.eval s) ≠ 0 := by
    exact ne_zero_of_natDegree_gt (by rw [natDegree_sub_C, f.deg]; exact (by decide : 0 < 4))
  simp only [fiber, Multiset.mem_toFinset, mem_roots h0, IsRoot, eval_sub, eval_C, sub_eq_zero]

lemma fiber_le (s : K) : (f.fiber s).card ≤ 4 := by
  refine (Multiset.toFinset_card_le _).trans ((card_roots' _).trans ?_)
  rw [natDegree_sub_C, f.deg]

lemma bad_card : f.bad.card ≤ 12 := by
  have ht : (derivative f.P).roots.toFinset.card ≤ 3 := by
    refine (Multiset.toFinset_card_le _).trans ((card_roots' _).trans ?_)
    exact (natDegree_derivative_le f.P).trans (by rw [f.deg])
  unfold bad
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _t ∈ (derivative f.P).roots.toFinset, 4 := by
      refine sum_le_sum fun t _ => (Multiset.toFinset_card_le _).trans ((card_roots' _).trans ?_)
      rw [natDegree_sub_C]
      exact f.le
    _ ≤ _ := by rw [sum_const, smul_eq_mul]; omega

variable {p : ℕ} [CharP K p]

lemma regular (hp : 4 < p) {s t : K} (hs : s ∉ f.bad) (ht : f.P.eval t = f.Q.eval s) :
    (derivative f.P).eval t ≠ 0 := by
  have h0 : f.Q - C (f.P.eval t) ≠ 0 :=
    ne_zero_of_natDegree_gt (by rw [natDegree_sub_C]; exact f.pos)
  have hd : derivative f.P ≠ 0 := by
    intro h
    have he := congrArg (fun a : K[X] => a.coeff 3) h
    have hc : f.P.coeff 4 = 1 := f.deg ▸ f.monic.coeff_natDegree
    have h4 : (↑(4:ℕ) : K) ≠ 0 :=
      mt (CharP.cast_eq_zero_iff K p 4).mp (Nat.not_dvd_of_pos_of_lt (by decide) hp)
    rw [coeff_derivative, hc, one_mul, coeff_zero] at he
    rw [← Nat.cast_succ] at he
    exact h4 he
  intro h
  apply hs
  exact mem_biUnion.mpr ⟨t, Multiset.mem_toFinset.mpr ((mem_roots hd).mpr h),
    Multiset.mem_toFinset.mpr ((mem_roots h0).mpr (by
      rw [IsRoot, eval_sub, eval_C, ht, sub_self]))⟩

variable [IsAlgClosed K]

lemma fiber_card (hp : 4 < p) {s : K} (hs : s ∉ f.bad) : (f.fiber s).card = 4 := by
  have hsep : (f.P - C (f.Q.eval s)).Separable := by
    apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K _ _).mpr
    intro t
    apply or_iff_not_imp_left.mpr
    rw [not_not]
    change eval t (f.P - C (f.Q.eval s)) = 0 →
      eval t (derivative (f.P - C (f.Q.eval s))) ≠ 0
    rw [eval_sub, eval_C, sub_eq_zero, map_sub, derivative_C, sub_zero]
    exact f.regular hp hs
  rw [fiber, Multiset.toFinset_card_of_nodup (nodup_roots hsep),
    ← (IsAlgClosed.splits _).natDegree_eq_card_roots, natDegree_sub_C, f.deg]

def frame (hp : 4 < p) : Frame f f.Coord where
  x := f.xx
  y := f.yy
  D := f.tangent
  onCurve := f.on_xy
  dx := f.tangent_x_deg
  dy := f.tangent_y_deg
  grid := f.grid_li
  many := by
    intro n
    let S := Set.univ \ (f.bad : Set K)
    have hS : S.Infinite := Set.infinite_univ.sdiff f.bad.finite_toSet
    let emb := Set.Infinite.natEmbedding S hS
    let s (i : Fin n) : K := (emb i.val).val
    have hs (i : Fin n) : s i ∉ f.bad := (emb i.val).property.2
    have ht (i : Fin n) : (f.fiber (s i)).Nonempty :=
      card_pos.mp (by rw [f.fiber_card hp (hs i)]; decide)
    choose t ht using ht
    let he (i : Fin n) := f.fiber_mem.mp (ht i)
    refine ⟨fun i => f.atPt (s i) (t i) (he i), ?_, ?_⟩
    · intro i j hij
      have hx : s i = s j := by simpa using congrArg Prod.fst hij
      exact Fin.ext (emb.injective (Subtype.ext hx))
    · intro i
      rw [atPt_dx]
      exact f.regular hp (hs i) (he i)

end GoldbachCircleToolkit.QuarticStepanov.Forms
end

end GeometricFibers

section MixedConditions

/- Only one power of the conjugate coordinate needs reduction on the
   nonfixed fibers. The relations hold pointwise on the chosen set. -/
noncomputable section
namespace GoldbachCircleToolkit.QuarticStepanov

open Finset Polynomial

variable {K R : Type*} [Field K] [CommRing R] [Algebra K R]

def mixVec (x y z : R) {n h : ℕ} (t : Grid n × Fin h) : R :=
  monoXY x y t.1 * z^t.2.val

def mixed (K : Type*) [Field K] [Algebra K R] (x y z : R) (n h : ℕ) : Submodule K R :=
  Submodule.span K (Set.range (mixVec x y z (n := n) (h := h)))

def Fits (K : Type*) [Field K] [Algebra K R] (x y z : R) (h : ℕ) : Prop :=
  ∀ {n : ℕ} {u : R}, u ∈ filt K x y n → ∀ j : Fin 4, u * z^j.val ∈ mixed K x y z (n+4) h

variable (f : Forms K) {x y z : R}

lemma mixed_basic (hon : f.On x y) {n h m k : ℕ} {u : R}
    (hu : u ∈ filt K x y m) (hm : m < n) (hk : k < h) :
    u * z^k ∈ mixed K x y z n h := by
  have hw := filt_le_rect f hon hm hu
  clear hu
  induction hw using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨t,rfl⟩ := ha
    exact Submodule.subset_span ⟨(t,⟨k,hk⟩),rfl⟩
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ha

lemma fits_fixed (hon : f.On x y) : Fits K x y y 1 := by
  intro n u hu j
  have h := mixed_basic (z := y) f hon (filt_mul hu (filt_y (le_refl j.val)))
    (show n + j.val < n+4 by omega) (Nat.lt_succ_self 0)
  simpa only [pow_zero, mul_one] using h

private lemma off_cubic {s t : K} (he : f.P.eval s = f.P.eval t) (hne : s ≠ t) :
    t^3 = -((s^3 + f.P.coeff 3 * s^2 + f.P.coeff 2 * s + f.P.coeff 1) +
      (s^2 + f.P.coeff 3 * s + f.P.coeff 2) * t + (s + f.P.coeff 3) * t^2) := by
  have hp : f.P.coeff 4 = 1 := f.deg ▸ f.monic.coeff_natDegree
  rw [eval_eq_sum_range, eval_eq_sum_range,
    f.deg] at he
  simp only [sum_range_succ, sum_range_zero, hp] at he
  apply eq_neg_of_add_eq_zero_left
  refine (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr hne)
  linear_combination he

variable {ι : Type*}

lemma fits_nonfixed {x y z : ι → K}
    (hon : f.On x y) (he : ∀ i, f.P.eval (y i) = f.P.eval (z i)) (hne : ∀ i, y i ≠ z i) :
    Fits K x y z 3 := by
  intro n u hu j
  by_cases hj : j.val < 3
  · exact mixed_basic f hon hu (by omega) hj
  rw [show j.val = 3 by omega]
  let A := y^3 + f.P.coeff 3 • y^2 + f.P.coeff 2 • y^1 + f.P.coeff 1 • (1 : ι → K)
  let B := y^2 + f.P.coeff 3 • y^1 + f.P.coeff 2 • (1 : ι → K)
  let C₀ := y^1 + f.P.coeff 3 • (1 : ι → K)
  let U := filt K x y 3
  have hA : A ∈ U := U.add_mem (U.add_mem (U.add_mem (filt_y le_rfl)
    (U.smul_mem _ (filt_y (by decide)))) (U.smul_mem _ (filt_y (by decide))))
    (U.smul_mem _ filt_one)
  have hB : B ∈ U := U.add_mem (U.add_mem (filt_y (by decide))
    (U.smul_mem _ (filt_y (by decide)))) (U.smul_mem _ filt_one)
  have hC : C₀ ∈ U := U.add_mem (filt_y (by decide)) (U.smul_mem _ filt_one)
  have hz : z^3 = -(A + B * z + C₀ * z^2) := by
    ext i
    simpa [A, B, C₀] using off_cubic f (he i) (hne i)
  rw [hz, mul_neg, mul_add, mul_add, ← mul_assoc, ← mul_assoc]
  have h0 := mixed_basic (z := z) f hon (filt_mul hu hA) (Nat.lt_succ_self (n+3))
    (show 0 < 3 by decide)
  rw [pow_zero, mul_one] at h0
  apply Submodule.neg_mem
  apply Submodule.add_mem
  · apply Submodule.add_mem _ h0
    simpa only [pow_one] using mixed_basic (z := z) f hon (filt_mul hu hB)
      (Nat.lt_succ_self (n+3)) (show 1 < 3 by decide)
  · exact mixed_basic f hon (filt_mul hu hC) (Nat.lt_succ_self (n+3)) (show 2 < 3 by decide)

end GoldbachCircleToolkit.QuarticStepanov
end

end MixedConditions

section DimensionEstimate

/- Auxiliary polynomials by contraposition. If there are too many points,
   the evaluation vectors of the products must be independent, but lie in a
   space whose dimension is smaller than their number. -/
noncomputable section
namespace GoldbachCircleToolkit.QuarticStepanov

open Module Finset

variable {K R ι : Type*} [Field K] [CommRing R] [Algebra K R]

lemma eval_filt {S : Type*} [CommRing S] [Algebra K S]
    (g : R →ₐ[K] S) {x y a : R} {n : ℕ} (ha : a ∈ filt K x y n) :
    g a ∈ filt K (g x) (g y) n := by
  let U := filt K (g x) (g y) n
  refine filt_ind (T := fun z => g z ∈ U) ha ?_ (by simp)
    (fun a b h k => by rw [map_add]; exact U.add_mem h k)
    (fun c a h => by rw [map_smul]; exact U.smul_mem c h)
  intro i j hij
  rw [map_mul, map_pow, map_pow]
  exact filt_xy hij

private lemma span_matrix_bound {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {u : α → β → R} (v : γ → R) (hli : LinearIndependent K u)
    (hv : ∀ i j, u i j ∈ Submodule.span K (Set.range v)) :
    Fintype.card α ≤ Fintype.card β * Fintype.card γ := by
  classical
  let U := Submodule.span K (Set.range v)
  have : Module.Finite K U := Module.Finite.span_of_finite K (Set.finite_range v)
  let w : α → β → U := fun i j => ⟨u i j, hv i j⟩
  let L : (β → U) →ₗ[K] (β → R) :=
    LinearMap.pi fun j => U.subtype.comp (LinearMap.proj j)
  have hi : LinearIndependent K w := LinearIndependent.of_comp L hli
  refine hi.fintype_card_le_finrank.trans ?_
  rw [Module.finrank_pi_fintype, sum_const, card_univ, smul_eq_mul]
  exact Nat.mul_le_mul_left _ (finrank_range_le_card v)

variable {f : Forms K} (r : Frame f R) {p : ℕ} [Fact p.Prime] [CharP K p]
  {a b h m : ℕ}

omit [Fact p.Prime] [CharP K p] in
private lemma prod_mem (t : Grid a × Grid b) :
    monoXY r.x r.y t.1 * monoXY r.x r.y t.2 ^ p ∈
      filt K r.x r.y (a+3+(b+3)*p) :=
  filt_mul (filt_grid _) (filt_pow (filt_grid _) _)

variable [IsDomain R]

omit [Fact p.Prime] in
lemma constraints (E : R →ₐ[K] (ι → K)) (hX : E r.x ^ p = E r.x)
    (hfit : Fits K (E r.x) (E r.y) (E r.y ^ p) h)
    (t : Grid a × Grid b) (s : Fin m) :
    E (jet r.D s.val (monoXY r.x r.y t.1 * monoXY r.x r.y t.2 ^ p)) ∈
      mixed K (E r.x) (E r.y) (E r.y ^ p) (a+3+2*m+b+4) h := by
  have hpow (z : R) : r.D (z^p) = 0 := by
    have : CharP R p := (Algebra.charP_iff K R p).mp ‹CharP K p›
    rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero R p, zero_mul]
  rw [jet_mul_const _ _ _ _ (hpow _), map_mul, map_pow]
  have he : E (monoXY r.x r.y t.2)^p = (E r.x)^t.2.1.val * (E r.y ^ p)^t.2.2.val := by
    rw [monoXY, map_mul, map_pow, map_pow, mul_pow, pow_right_comm,
      pow_right_comm (E r.y), hX]
  rw [he, ← mul_assoc]
  apply hfit
  exact filt_mul
    (filt_mono (show a+3+2*s.val ≤ a+3+2*m by omega)
      (eval_filt E (filt_iter r.D r.dx r.dy (filt_grid _) s.val)))
    (filt_x (by omega))

variable [Fintype ι] [IsAlgClosed K]

theorem step_bound (ev : ι → R →ₐ[K] K)
    (hinj : Function.Injective fun i => (ev i r.x, ev i r.y))
    (hreg : ∀ i, ev i (r.D r.x) ≠ 0)
    (hX : ∀ i, ev i r.x ^ p = ev i r.x)
    (hfit : Fits K (fun i => ev i r.x) (fun i => ev i r.y) ((fun i => ev i r.y) ^ p) h)
    (ha : 4*(a+7) < p) (hm : m ≤ p)
    (hsize : m * ((a+3+2*m+b+4)*4*h) < (a*4)*(b*4)) :
    Fintype.card ι * m ≤ 4*((a+3+(b+3)*p)+4) := by
  classical
  let E : R →ₐ[K] (ι → K) := AlgHom.pi ev
  let w := fun t : Grid a × Grid b => monoXY r.x r.y t.1 * monoXY r.x r.y t.2 ^ p
  let u := fun t (s : Fin m) => E (jet r.D s.val (w t))
  by_contra ht
  have hi : LinearIndependent K u := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    apply Fintype.linearIndependent_iff.mp (products_li r ha)
    by_contra hw
    refine ht (jet_bound ev r.x r.y f r.onCurve r.grid r.D hinj hreg hm hw
      (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (prod_mem r i)) ?_)
    intro i s hs
    let L : (Fin m → ι → K) →ₗ[K] K :=
      (LinearMap.proj i : (ι → K) →ₗ[K] K).comp
        (LinearMap.proj (⟨s,hs⟩ : Fin m) : (Fin m → ι → K) →ₗ[K] (ι → K))
    have hz := congrArg L hc
    simp only [map_sum, map_smul, map_zero, L, LinearMap.comp_apply, LinearMap.proj_apply,
      u, E, w, AlgHom.pi_apply] at hz
    simpa only [map_sum, map_smul] using hz
  have hcard := span_matrix_bound (mixVec (E r.x) (E r.y) (E r.y ^ p)
    (n := a+3+2*m+b+4) (h := h)) hi
      (fun t s => constraints r E (funext hX) hfit t s)
  simp only [Grid, Fintype.card_prod, Fintype.card_fin] at hcard
  exact (not_le.mpr hsize) hcard

end GoldbachCircleToolkit.QuarticStepanov
end

end DimensionEstimate

section PointSets

noncomputable section
namespace GoldbachCircleToolkit.QuarticStepanov.Forms

open Finset Polynomial
open scoped Classical

variable {K : Type*} [Field K] (f : Forms K)

def points (S : Finset K) : Finset (K × K) :=
  S.biUnion fun s => (f.fiber s).image (Prod.mk s)

lemma mem_points {S : Finset K} {u : K × K} :
    u ∈ f.points S ↔ u.1 ∈ S ∧ f.P.eval u.2 = f.Q.eval u.1 := by
  rcases u with ⟨s,t⟩
  simp [points, fiber_mem]

lemma pts_le (S : Finset K) : (f.points S).card ≤ S.card * 4 := by
  unfold points
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _s ∈ S, 4 := sum_le_sum fun s _ => card_image_le.trans (f.fiber_le s)
    _ = _ := by rw [sum_const, smul_eq_mul]

def fixedPts (S : Finset K) (p : ℕ) : Finset (K × K) :=
  (f.points S).filter fun u => u.2^p = u.2

def otherPts (S : Finset K) (p : ℕ) : Finset (K × K) :=
  (f.points S).filter fun u => ¬u.2^p = u.2

lemma fixed_loss (S : Finset K) (p : ℕ) :
    (f.fixedPts (S \ f.bad) p).card ≤ (f.fixedPts S p).card ∧
    (f.fixedPts S p).card ≤ (f.fixedPts (S \ f.bad) p).card + 48 := by
  have h1 : f.fixedPts (S \ f.bad) p ⊆ f.fixedPts S p := by
    intro u hu
    simp only [fixedPts, mem_filter, mem_points, mem_sdiff] at hu ⊢
    exact ⟨⟨hu.1.1.1,hu.1.2⟩,hu.2⟩
  have h2 : f.fixedPts S p ⊆ f.fixedPts (S \ f.bad) p ∪ f.points f.bad := by
    intro u hu
    simp only [fixedPts, mem_filter, mem_points, mem_sdiff, mem_union] at hu ⊢
    by_cases h : u.1 ∈ f.bad
    · exact Or.inr ⟨h,hu.1.2⟩
    · exact Or.inl ⟨⟨⟨hu.1.1,h⟩,hu.1.2⟩,hu.2⟩
  exact ⟨card_le_card h1, (card_le_card h2).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left ((f.pts_le f.bad).trans (Nat.mul_le_mul_right 4 f.bad_card)) _))⟩

variable [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p]

omit [Fact p.Prime] in
lemma good_total (hp : 4 < p) (S : Finset K) :
    (f.fixedPts (S \ f.bad) p).card + (f.otherPts (S \ f.bad) p).card =
      (S \ f.bad).card * 4 := by
  rw [fixedPts, otherPts, card_filter_add_card_filter_not, points, card_biUnion]
  · rw [← smul_eq_mul, ← sum_const]
    apply sum_congr rfl
    intro s hs
    rw [card_image_of_injective _ (fun t u h => congrArg Prod.snd h)]
    exact f.fiber_card hp (mem_sdiff.mp hs).2
  · intro s _ t _ hne
    apply disjoint_left.mpr
    intro u hu hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    obtain ⟨j,_,h⟩ := mem_image.mp hv
    exact hne (congrArg Prod.fst h.symm)

theorem section_step (hp : 4 < p) (hirr : Irreducible f.eqn)
    (T : Finset (K × K)) (ht : ∀ u ∈ T, f.P.eval u.2 = f.Q.eval u.1)
    (hgood : ∀ u ∈ T, u.1 ∉ f.bad) (hx : ∀ u ∈ T, u.1^p = u.1)
    {a b m h : ℕ}
    (hfit : Fits K (fun i : T => i.val.1) (fun i : T => i.val.2)
      ((fun i : T => i.val.2)^p) h)
    (ha : 4*(a+7) < p) (hm : m ≤ p)
    (hsize : m * ((a+3+2*m+b+4)*4*h) < (a*4)*(b*4)) :
    T.card * m ≤ 4*((a+3+(b+3)*p)+4) := by
  have : IsDomain f.Coord := AdjoinRoot.isDomain_of_prime hirr.prime
  let ev := fun i : T => f.atPt i.val.1 i.val.2 (ht _ i.property)
  rw [← Fintype.card_coe]
  refine step_bound (f.frame hp) ev ?_ ?_ ?_ ?_ ha hm hsize
  · change Function.Injective fun i => (ev i f.xx, ev i f.yy)
    simp [ev]
  · intro i
    change ev i (f.tangent f.xx) ≠ _
    simp only [ev, atPt_dx]
    exact f.regular hp (hgood _ i.property) (ht _ i.property)
  · intro i
    change ev i f.xx ^ p = ev i f.xx
    simpa [ev] using hx i.val i.property
  · change Fits K (fun i => ev i f.xx) (fun i => ev i f.yy) ((fun i => ev i f.yy)^p) h
    simp only [ev, atPt_x, atPt_y]
    exact @hfit

end GoldbachCircleToolkit.QuarticStepanov.Forms
end

end PointSets

section Parameters

/- The three nonfixed roots require three conditions at each derivative
order. Use multiplicities 8k and 4k for the fixed and nonfixed points
respectively. The offsets in the Frobenius blocks make both dimension
inequalities strict with the same choice of a. -/
namespace GoldbachCircleToolkit.QuarticStepanov

structure Params (p : ℕ) where
  a : ℕ
  k : ℕ
  pos : 2 ≤ k
  small : (20*k+11)^2 ≤ 9*p
  large : 9*p < (20*k+31)^2
  ha : 4*(a+7) < p
  hm : 8*k ≤ p
  gap1 : 8*k * ((a+3+2*(8*k)+(2*k+4)+4)*4*1) < (a*4)*((2*k+4)*4)
  gap3 : 4*k * ((a+3+2*(4*k)+(3*k+3)+4)*4*3) < (a*4)*((3*k+3)*4)

def parameters (p : ℕ) (hp : 289 ≤ p) : Params p := by
  let k := (Nat.sqrt (9*p) - 11) / 20
  have hs : 51 ≤ Nat.sqrt (9*p) := Nat.le_sqrt'.mpr (by omega)
  have hk : 2 ≤ k := by omega
  have hl : (20*k+11)^2 ≤ 9*p :=
    (Nat.pow_le_pow_left (show 20*k+11 ≤ Nat.sqrt (9*p) by omega) 2).trans (Nat.sqrt_le' _)
  have hu : 9*p < (20*k+31)^2 :=
    (Nat.lt_succ_sqrt' _).trans_le (Nat.pow_le_pow_left (by omega) 2)
  refine ⟨11*k^2+10*k+1,k,hk,hl,hu,?_,?_,?_,?_⟩
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith

end GoldbachCircleToolkit.QuarticStepanov

end Parameters

section FixedPoints

noncomputable section
namespace GoldbachCircleToolkit.QuarticStepanov.Forms
open Finset Polynomial
open scoped Classical

variable {K : Type*} [Field K] (f : Forms K)

private lemma on_pts {T : Finset (K × K)}
    (ht : ∀ u ∈ T, f.P.eval u.2 = f.Q.eval u.1) :
    f.On (fun i : T => i.val.1) (fun i : T => i.val.2) := by
  unfold On
  funext i
  let L := Pi.evalAlgHom K (fun _ : T => K) i
  change L (aeval (fun i : T => i.val.2) f.P) = L (aeval (fun i : T => i.val.1) f.Q)
  rw [← aeval_algHom_apply, ← aeval_algHom_apply]
  exact ht i.val i.property

variable [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p]

lemma fixed_bound (hp : 4 < p) (hirr : Irreducible f.eqn) (S : Finset K)
    (hs : ∀ s ∈ S, s^p = s) (w : Params p) :
    (f.fixedPts (S \ f.bad) p).card * (8*w.k) ≤ p*(8*w.k) + 29*p := by
  let T := f.fixedPts (S \ f.bad) p
  have hg (u) (hu : u ∈ T) : (u.1 ∈ S ∧ u.1 ∉ f.bad) ∧ f.P.eval u.2 = f.Q.eval u.1 := by
    simpa only [mem_points, mem_sdiff] using (mem_filter.mp hu).1
  have ht (u) (hu : u ∈ T) := (hg u hu).2
  have hy : (fun i : T => i.val.2)^p = fun i : T => i.val.2 := by
    funext i
    exact (mem_filter.mp i.property).2
  have hfit : Fits K (fun i : T => i.val.1) (fun i : T => i.val.2)
      ((fun i : T => i.val.2)^p) 1 := by
    rw [hy]
    exact fits_fixed f (f.on_pts ht)
  have h := f.section_step hp hirr T ht (fun u hu => (hg u hu).1.2)
    (fun u hu => hs _ (hg u hu).1.1) hfit w.ha w.hm w.gap1
  apply h.trans
  nlinarith only [w.ha]

lemma other_bound (hp : 4 < p) (hirr : Irreducible f.eqn) (S : Finset K)
    (hs : ∀ s ∈ S, s^p = s) (w : Params p)
    (hF : ∀ s ∈ S, ∀ t, f.P.eval t = f.Q.eval s → f.P.eval (t^p) = f.Q.eval s) :
    (f.otherPts (S \ f.bad) p).card * (4*w.k) ≤ 3*p*(4*w.k) + 25*p := by
  let T := f.otherPts (S \ f.bad) p
  have hg (u) (hu : u ∈ T) : (u.1 ∈ S ∧ u.1 ∉ f.bad) ∧ f.P.eval u.2 = f.Q.eval u.1 := by
    simpa only [mem_points, mem_sdiff] using (mem_filter.mp hu).1
  have ht (u) (hu : u ∈ T) := (hg u hu).2
  have hfit : Fits K (fun i : T => i.val.1) (fun i : T => i.val.2)
      ((fun i : T => i.val.2)^p) 3 := by
    refine fits_nonfixed f (f.on_pts ht) ?_ ?_
    · intro i
      exact (ht i.val i.property).trans
        (hF _ (hg i.val i.property).1.1 _ (ht i.val i.property)).symm
    · intro i
      exact Ne.symm (mem_filter.mp i.property).2
  have hm : 4*w.k ≤ p := (Nat.mul_le_mul_right w.k (show 4 ≤ 8 by decide)).trans w.hm
  have h := f.section_step hp hirr T ht (fun u hu => (hg u hu).1.2)
    (fun u hu => hs _ (hg u hu).1.1) hfit w.ha hm w.gap3
  apply h.trans
  nlinarith only [w.ha]

theorem fixed_estimate (hp : 4 < p) (hirr : Irreducible f.eqn) (S : Finset K)
    (hc : S.card = p) (hs : ∀ s ∈ S, s^p = s) (w : Params p)
    (hF : ∀ s ∈ S, ∀ t, f.P.eval t = f.Q.eval s → f.P.eval (t^p) = f.Q.eval s) :
    (f.fixedPts S p).card * (8*w.k) ≤ (p+48)*(8*w.k) + 29*p ∧
      p * (4*w.k) ≤ ((f.fixedPts S p).card+48)*(4*w.k) + 25*p := by
  have h1 := f.fixed_bound hp hirr S hs w
  have h3 := f.other_bound hp hirr S hs w hF
  have hh := f.good_total hp S
  have hb := f.fixed_loss S p
  have hc' := card_sdiff_add_card_inter S f.bad
  have hd := (card_le_card (inter_subset_right (s₁ := S) (s₂ := f.bad))).trans f.bad_card
  constructor
  · have hl : (f.fixedPts S p).card ≤ (f.fixedPts (S \ f.bad) p).card + 48 := by omega
    nlinarith only [h1, Nat.mul_le_mul_right (8*w.k) hl]
  · have hl : 4*p ≤ (f.fixedPts S p).card + (f.otherPts (S \ f.bad) p).card + 48 := by omega
    nlinarith only [h3, Nat.mul_le_mul_right (4*w.k) hl]

end GoldbachCircleToolkit.QuarticStepanov.Forms
end

end FixedPoints

section PrimeField

/- Identify Frobenius-fixed points with the original prime-field count. -/
noncomputable section
namespace GoldbachCircleToolkit.QuarticStepanov
open Finset Polynomial
open scoped Classical

variable (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]

def ground : Finset K := univ.image (algebraMap (ZMod p) K)

lemma ground_card : (ground K p).card = p := by
  rw [ground, card_image_of_injective _ (algebraMap (ZMod p) K).injective,
      card_univ, ZMod.card]

lemma ground_pow (t : K) (ht : t ∈ ground K p) : t^p = t := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp ht
  rw [← map_pow, ZMod.pow_card]

lemma ground_iff {t : K} : t ∈ ground K p ↔ t^p = t := by
  let g : K[X] := X^p - X
  have hp : p.Prime := Fact.out
  have hd : g.natDegree = p := natDegree_X_pow_sub_X hp.one_lt
  have hg : g ≠ 0 := ne_zero_of_natDegree_gt (hd.symm ▸ hp.pos)
  have hm (s : K) : s ∈ g.roots.toFinset ↔ s^p = s := by
    rw [Multiset.mem_toFinset, mem_roots hg, IsRoot]
    simp [g, sub_eq_zero]
  have he : ground K p = g.roots.toFinset := by
    apply eq_of_subset_of_card_le (fun s hs => (hm s).mpr (ground_pow K p s hs))
    rw [ground_card]
    exact (Multiset.toFinset_card_le _).trans ((card_roots' g).trans hd.le)
  rw [he, hm]

variable {p}

def Forms.extend (f : Forms (ZMod p)) : Forms K where
  P := f.P.map (algebraMap (ZMod p) K)
  Q := f.Q.map (algebraMap (ZMod p) K)
  monic := f.monic.map _
  deg := by rw [natDegree_map, f.deg]
  pos := by rw [natDegree_map]; exact f.pos
  le := by rw [natDegree_map]; exact f.le

/-- Number of affine solutions over the prime field, ordered as pairs (x, y). -/
def Forms.count (f : Forms (ZMod p)) : ℕ :=
  ((univ : Finset (ZMod p × ZMod p)).filter fun u => f.P.eval u.2 = f.Q.eval u.1).card

lemma Forms.fixed_card (f : Forms (ZMod p)) :
    ((f.extend K).fixedPts (ground K p) p).card = f.count := by
  let g := algebraMap (ZMod p) K
  let L (u : ZMod p × ZMod p) := (g u.1, g u.2)
  have hL : Function.Injective L := by
    intro u v h
    exact Prod.ext (g.injective (congrArg Prod.fst h)) (g.injective (congrArg Prod.snd h))
  unfold count
  rw [← card_image_of_injective _ hL]
  apply congrArg Finset.card
  ext u
  rw [fixedPts, mem_filter, mem_points, ← ground_iff K p, mem_image]
  constructor
  · rintro ⟨⟨hx,he⟩,hy⟩
    obtain ⟨x,_,hx⟩ := mem_image.mp hx
    obtain ⟨y,_,hy⟩ := mem_image.mp hy
    refine ⟨(x,y),mem_filter.mpr ⟨mem_univ _,?_⟩, Prod.ext hx hy⟩
    change eval u.2 (f.P.map g) = eval u.1 (f.Q.map g) at he
    rw [← hx, ← hy, eval_map_apply, eval_map_apply] at he
    exact g.injective he
  · rintro ⟨v,hv,rfl⟩
    refine ⟨⟨mem_image.mpr ⟨v.1,mem_univ _,rfl⟩,?_⟩,mem_image.mpr ⟨v.2,mem_univ _,rfl⟩⟩
    change eval (g v.2) (f.P.map g) = eval (g v.1) (f.Q.map g)
    rw [eval_map_apply, eval_map_apply, (mem_filter.mp hv).2]

variable [CharP K p]

lemma lift_frob (P : (ZMod p)[X]) (t : K) :
    let g := algebraMap (ZMod p) K
    eval (t^p) (P.map g) = (eval t (P.map g))^p := by
  intro g
  have he : (frobenius K p).comp g = g := by
    ext x
    exact ground_pow K p (g x) (mem_image.mpr ⟨x,mem_univ _,rfl⟩)
  have h := eval_map_apply (p := P.map g) (frobenius K p) t
  rw [Polynomial.map_map, he] at h
  exact h

lemma Forms.frob_on (f : Forms (ZMod p)) (s : K) (hs : s ∈ ground K p) (t : K)
    (he : (f.extend K).P.eval t = (f.extend K).Q.eval s) :
    (f.extend K).P.eval (t^p) = (f.extend K).Q.eval s := by
  have hP : (f.extend K).P.eval (t^p) = ((f.extend K).P.eval t)^p :=
    lift_frob K f.P t
  have hQ : (f.extend K).Q.eval (s^p) = ((f.extend K).Q.eval s)^p :=
    lift_frob K f.Q s
  rw [hP, he, ← hQ, ground_pow K p s hs]

end GoldbachCircleToolkit.QuarticStepanov
end

end PrimeField

section PointCount

/- A two-sided Stepanov bound for the separated quartic equation.
   The nonfixed points over prime-field abscissae are estimated using
   the cubic divided difference. All arguments use Mathlib. -/
namespace GoldbachCircleToolkit.QuarticStepanov

open Finset Polynomial

/-- Explicit two-sided estimate for monic separated quartics with geometrically
irreducible equation. No smoothness assumption is needed. -/
theorem count_estimate {p : ℕ} [Fact p.Prime] (f : Forms (ZMod p))
    (hirr : Irreducible (f.extend (AlgebraicClosure (ZMod p))).eqn) :
    |(f.count : ℝ) - p| ≤ 52 * Real.sqrt p := by
  classical
  let K := AlgebraicClosure (ZMod p)
  have hs := Real.sqrt_nonneg (p:ℝ)
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) p)
  have hn := Nat.cast_nonneg (α := ℝ) f.count
  by_cases hp : 289 ≤ p
  · let w := parameters p hp
    have h := (f.extend K).fixed_estimate (p := p) (by omega) hirr (ground K p)
      (ground_card K p) (ground_pow K p) w (f.frob_on K)
    rw [f.fixed_card K] at h
    have hk : (2:ℝ) ≤ w.k := by exact_mod_cast w.pos
    have hk' : 0 < (w.k:ℝ) := by linarith
    have hlow : 20*(w.k:ℝ)+11 ≤ 3*Real.sqrt p := by
      have h' : (20*(w.k:ℝ)+11)^2 ≤ 9*p := by exact_mod_cast w.small
      nlinarith
    have hhigh : 3*Real.sqrt p ≤ 20*(w.k:ℝ)+31 := by
      have h' : 9*(p:ℝ) < (20*(w.k:ℝ)+31)^2 := by exact_mod_cast w.large
      nlinarith
    apply abs_le.mpr
    constructor
    · by_cases h7 : 7 ≤ w.k
      · have h7r : (7:ℝ) ≤ w.k := by exact_mod_cast h7
        have hl : (p:ℝ)*(4*w.k) ≤ (f.count+48:ℝ)*(4*w.k) + 25*p := by exact_mod_cast h.2
        have hsq := mul_le_mul_of_nonneg_right
          (show 25*Real.sqrt p ≤ 51*(4*(w.k:ℝ)) by linarith) hs
        have hl' := mul_le_mul_of_nonneg_right (show (48:ℝ) ≤ Real.sqrt p by linarith)
          (show 0 ≤ 4*(w.k:ℝ) by positivity)
        apply le_of_mul_le_mul_right _ (show 0 < 4*(w.k:ℝ) by positivity)
        nlinarith only [hl, hsq, hs2, hl']
      · have h6 : (w.k:ℝ) ≤ 6 := by exact_mod_cast (show w.k ≤ 6 by omega)
        have hl := mul_le_mul_of_nonneg_right (show Real.sqrt p ≤ 52 by linarith) hs
        nlinarith only [hl, hs2, hn]
    · have hu : (f.count:ℝ)*(8*w.k) ≤ (p+48:ℝ)*(8*w.k) + 29*p := by exact_mod_cast h.1
      have hsq := mul_le_mul_of_nonneg_right
        (show 29*Real.sqrt p ≤ 49*(8*(w.k:ℝ)) by linarith) hs
      have hu' := mul_le_mul_of_nonneg_right (show (48:ℝ) ≤ 3*Real.sqrt p by linarith)
        (show 0 ≤ 8*(w.k:ℝ) by positivity)
      apply le_of_mul_le_mul_right _ (show 0 < 8*(w.k:ℝ) by positivity)
      nlinarith only [hu, hsq, hs2, hu']
  · have hc : f.count ≤ p * 4 := by
      rw [← f.fixed_card K]
      exact (card_filter_le _ _).trans (((f.extend K).pts_le _).trans
        (by rw [ground_card]))
    have hc' : (f.count:ℝ) ≤ p * 4 := by exact_mod_cast hc
    have hp' : (p:ℝ) < 289 := by exact_mod_cast (lt_of_not_ge hp)
    have hb : 3 * Real.sqrt p ≤ 52 := by nlinarith
    have hl := mul_le_mul_of_nonneg_right hb hs
    apply abs_le.mpr
    constructor <;> nlinarith only [hl, hc', hs2, hn, hs]

/-- The same estimate in terms of the defining polynomials and an explicit
filtered set of pairs, so it applies directly to a counting problem. -/
theorem estimate {p : ℕ} [Fact p.Prime] (P Q : Polynomial (ZMod p))
    (hP : P.Monic) (hdeg : P.natDegree = 4) (hpos : 1 ≤ Q.natDegree)
    (hle : Q.natDegree ≤ 4)
    (hirr : Irreducible
      ((P.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))).map Polynomial.C -
        Polynomial.C (Q.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))))) :
    |(((Finset.univ : Finset (ZMod p × ZMod p)).filter
      fun u => P.eval u.2 = Q.eval u.1).card : ℝ) - p| ≤ 52 * Real.sqrt p :=
  count_estimate ⟨P,Q,hP,hdeg,hpos,hle⟩ hirr

/-- Apply the same bound without a monicity assumption. Simultaneous rescaling
preserves both the equation and its absolute irreducibility. -/
theorem estimate_of_degree {p : ℕ} [Fact p.Prime] (P Q : Polynomial (ZMod p))
    (hdeg : P.natDegree = 4) (hpos : 1 ≤ Q.natDegree) (hle : Q.natDegree ≤ 4)
    (hirr : Irreducible
      ((P.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))).map Polynomial.C -
        Polynomial.C (Q.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))))) :
    |(((Finset.univ : Finset (ZMod p × ZMod p)).filter
      fun u => P.eval u.2 = Q.eval u.1).card : ℝ) - p| ≤ 52 * Real.sqrt p := by
  classical
  have hn : P ≠ 0 := by intro h; simp [h] at hdeg
  let d := P.leadingCoeff⁻¹
  have hu : d ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hn)
  have he := estimate (P * C d) (Q * C d) (monic_mul_leadingCoeff_inv hn)
    (by rwa [natDegree_mul_C hu]) (by rwa [natDegree_mul_C hu])
    (by rwa [natDegree_mul_C hu])
  have hi : Irreducible
      (((P * C d).map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))).map Polynomial.C -
       Polynomial.C ((Q * C d).map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))))) := by
    simp only [Polynomial.map_mul, Polynomial.map_C, map_mul, ← sub_mul]
    let φ := algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
    have hunit := (((isUnit_iff_ne_zero.mpr hu).map φ).map
      (C : AlgebraicClosure (ZMod p) →+* (AlgebraicClosure (ZMod p))[X])).map
      (C : (AlgebraicClosure (ZMod p))[X] →+* (AlgebraicClosure (ZMod p))[X][X])
    exact (irreducible_mul_isUnit hunit).mpr hirr
  simpa only [eval_mul, eval_C, mul_left_inj' hu] using he hi

end GoldbachCircleToolkit.QuarticStepanov

end PointCount
