/-
Identify the two commuting spans of tensor powers and place permutations in characteristic zero.
Main results include TensorCentralizer.density, TensorCentralizer.schur, TensorCentralizer.double, TensorCentralizer.sw.
Original formalization by ZanyDReam with OpenAI Codex. Apache-2.0.
-/
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Matrix.Basis
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Card

namespace GoldbachCircleToolkit

section
namespace TensorCentralizer

/-- Words indexing the standard basis of a tensor power. -/
abbrev W (d m : ℕ) := Fin m → Fin d
variable {K : Type} [Field K] {d f v : ℕ}

noncomputable def powMat (m : ℕ) (g : Matrix (Fin d) (Fin d) K) : Matrix (W d m) (W d m) K :=
  Matrix.of fun x y => ∏ i, g (x i) (y i)

noncomputable def permMat (K : Type) [Field K] (d : ℕ) {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    Matrix (W d m) (W d m) K :=
  Matrix.of fun x y => if x ∘ σ = y then 1 else 0

end TensorCentralizer
end

section
namespace TensorCentralizer
variable {K : Type} [Field K] {d f v : ℕ}

theorem powMat_mul (m : ℕ) (g h : Matrix (Fin d) (Fin d) K) :
    powMat m (g*h) = powMat m g * powMat m h := by
  ext x y
  simp only [powMat, Matrix.of_apply, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.prod_mul_distrib

theorem powMat_one (K : Type) [Field K] (d m : ℕ) :
    powMat m (1 : Matrix (Fin d) (Fin d) K) = 1 := by
  ext x y
  simp only [powMat, Matrix.of_apply, Matrix.one_apply]
  by_cases hx : x = y
  · simp [hx]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    rw [ite_eq_right hx]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

end TensorCentralizer
end

section
namespace TensorCentralizer
open MvPolynomial

/-- Determinant of the generic square matrix. -/
noncomputable def δ (K : Type) [Field K] (d : ℕ) : MvPolynomial (Fin d × Fin d) K :=
  (Matrix.of fun i j : Fin d ↦ (X (i,j) : MvPolynomial _ K)).det

theorem eval_δ {K : Type} [Field K] {d : ℕ} (g : Matrix (Fin d) (Fin d) K) :
    eval (fun z : Fin d × Fin d ↦ g z.1 z.2) (δ K d) = g.det := by
  unfold δ
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp

set_option maxHeartbeats 650000 in
theorem density {K : Type} [Field K] [Infinite K] {d : ℕ}
    (P : MvPolynomial (Fin d × Fin d) K)
    (hp : ∀ g : Matrix (Fin d) (Fin d) K, IsUnit g →
      eval (fun z => g z.1 z.2) P = 0) : P = 0 := by
  have hd : δ K d ≠ 0 := by
    intro h
    have he := eval_δ (1 : Matrix (Fin d) (Fin d) K)
    rw [h,map_zero,Matrix.det_one] at he
    exact zero_ne_one he
  apply (mul_eq_zero.mp (show P * δ K d = 0 from ?_)).resolve_right hd
  apply MvPolynomial.funext
  intro x
  let g := Matrix.of fun i j => x (i,j)
  have h : x = (fun z : Fin d × Fin d => g z.1 z.2) := by rfl
  rw [map_mul, map_zero, h, eval_δ]
  by_cases hg : g.det = 0
  · rw [hg,mul_zero]
  · rw [hp g ((Matrix.isUnit_iff_isUnit_det g).mpr (isUnit_iff_ne_zero.mpr hg)), zero_mul]

end TensorCentralizer
end

section
namespace TensorCentralizer

section MatrixBlocks

variable {K I G : Type} [Field K] [Fintype I] [DecidableEq I]

private theorem expand_col (D : Matrix I I K) (y j : I) :
    D * Matrix.single y j 1 = ∑ z, D z y • Matrix.single z j 1 := by
  ext a b
  rw [Matrix.sum_apply]
  by_cases h : b = j
  · subst b
    simp [Matrix.single_apply]
  · simp [Matrix.mul_single_apply_of_ne, h, Ne.symm h]

private theorem block_comm (r : G → Matrix I I K) (A : Matrix I I K)
    (hc : ∀ B : Matrix I I K, (∀ g, B * r g = r g * B) → A * B = B * A)
    (P : Matrix I I K →ₗ[K] Matrix I I K) (hP : ∀ g X, P (r g * X) = r g * P X) :
    P A = A * P 1 := by
  let B (i j : I) := Matrix.of fun x y => P (Matrix.single y j 1) x i
  have hB (i j x y : I) (D : Matrix I I K) :
      (B i j * D) x y = P (D * Matrix.single y j 1) x i := by
    rw [Matrix.mul_apply, expand_col, map_sum, Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro z _
    rw [map_smul, Matrix.smul_apply, smul_eq_mul, mul_comm]
    rfl
  have hB' (i j x y : I) (D : Matrix I I K) :
      (D * B i j) x y = (D * P (Matrix.single y j 1)) x i := by
    rw [Matrix.mul_apply, Matrix.mul_apply]
    rfl
  have hblock (i j : I) : A * B i j = B i j * A := by
    apply hc
    intro g
    ext x y
    rw [hB, hB', hP]
  have hsingle (j : I) : P (A * Matrix.single j j 1) = A * P (Matrix.single j j 1) := by
    ext x i
    rw [← hB, ← hB', hblock]
  calc
    P A = P (A * (∑ j : I, Matrix.single j j 1)) := by rw [Matrix.sum_single_one, mul_one]
    _ = _ := by rw [Finset.mul_sum, map_sum]; simp_rw [hsingle]; rw [← Finset.mul_sum,
      ← map_sum, Matrix.sum_single_one]

private theorem matrix_double [Group G] [Fintype G] [CharZero K]
    (r : G →* Matrix I I K) (A : Matrix I I K)
    (hc : ∀ B : Matrix I I K, (∀ g, B * r g = r g * B) → A * B = B * A) :
    A ∈ Submodule.span K (Set.range r) := by
  let S := Submodule.span K (Set.range r)
  obtain ⟨T, hT⟩ := S.exists_isCompl
  let P := S.projection T hT
  have hleft (g : G) {X : Matrix I I K} (hX : X ∈ S) : r g * X ∈ S := by
    induction hX using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, rfl⟩ := hx
      rw [← map_mul]
      exact Submodule.subset_span (Set.mem_range_self (g*y))
    | zero => rw [mul_zero]; exact S.zero_mem
    | add x y _ _ hx hy => rw [mul_add]; exact S.add_mem hx hy
    | smul c x _ hx => rw [mul_smul_comm]; exact S.smul_mem _ hx
  let Q : Matrix I I K →ₗ[K] Matrix I I K :=
    { toFun := fun X => ∑ g : G, r g * P (r g⁻¹ * X)
      map_add' := by intros; simp only [mul_add, map_add, Finset.sum_add_distrib]
      map_smul' := by intros; simp only [RingHom.id_apply, mul_smul_comm, map_smul,
        Finset.smul_sum] }
  have hQ (X : Matrix I I K) : Q X = ∑ g : G, r g * P (r g⁻¹ * X) := rfl
  have hmem : Q A ∈ S := by
    rw [hQ]
    exact S.sum_mem fun g _ => hleft g (Submodule.projection_apply_mem hT _)
  have hcomm (a : G) (X : Matrix I I K) : Q (r a * X) = r a * Q X := by
    rw [hQ, hQ, Finset.mul_sum, ← Equiv.sum_comp (Equiv.mulLeft a)
      (fun g => r g * P (r g⁻¹ * (r a * X)))]
    apply Finset.sum_congr rfl
    intro g _
    change r (a*g) * P (r (a*g)⁻¹ * (r a * X)) = _
    rw [← mul_assoc (r (a*g)⁻¹), ← map_mul, mul_inv_rev, mul_assoc g⁻¹, inv_mul_cancel,
      mul_one, map_mul, mul_assoc]
  have h1 : Q 1 = (Fintype.card G : K) • (1 : Matrix I I K) := by
    have hproj (g : G) : P (r g) = r g :=
      Submodule.projection_apply_of_mem_left hT (Submodule.subset_span (Set.mem_range_self g))
    rw [hQ]
    simp only [mul_one, hproj, ← map_mul, mul_inv_cancel, map_one, Finset.sum_const,
      Finset.card_univ, Nat.cast_smul_eq_nsmul]
  rw [block_comm r A hc Q hcomm, h1, mul_smul_comm, mul_one] at hmem
  exact (S.smul_mem_iff (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)).mp hmem

end MatrixBlocks

theorem double {K : Type} [Field K] [CharZero K] {d m : ℕ}
    (A : Matrix (W d m) (W d m) K)
    (hc : ∀ B : Matrix (W d m) (W d m) K,
      (∀ σ : Equiv.Perm (Fin m), B * permMat K d σ = permMat K d σ * B) → A * B = B * A) :
    A ∈ Submodule.span K (Set.range (fun σ : Equiv.Perm (Fin m) => permMat K d σ)) := by
  let r : Equiv.Perm (Fin m) →* Matrix (W d m) (W d m) K :=
    { toFun := permMat K d
      map_one' := by
        ext x y
        simp [permMat, Matrix.one_apply]
      map_mul' := by
        intro σ τ
        ext x y
        rw [Matrix.mul_apply]
        simp only [permMat, Matrix.of_apply, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        rfl }
  exact matrix_double r A hc

end TensorCentralizer
end

section
namespace TensorCentralizer

variable {K : Type} [Field K] {d m : ℕ}

private noncomputable def occ (p : W d m × W d m) : (Fin d × Fin d) →₀ ℕ :=
  ∑ i, Finsupp.single (p.1 i, p.2 i) 1

private theorem occ_eq_card (p : W d m × W d m) (a : Fin d × Fin d) :
    occ p a = Fintype.card {i // (p.1 i, p.2 i) = a} := by
  simp [occ, Finsupp.finsetSum_apply, Finsupp.single_apply, Fintype.card_subtype]

private theorem const_on_occ (A : Matrix (W d m) (W d m) K)
    (hc : ∀ σ : Equiv.Perm (Fin m), A * permMat K d σ = permMat K d σ * A)
    (p q : W d m × W d m) (hpq : occ p = occ q) : A p.1 p.2 = A q.1 q.2 := by
  let x : Fin m → Fin d × Fin d := fun i => (p.1 i, p.2 i)
  let y : Fin m → Fin d × Fin d := fun i => (q.1 i, q.2 i)
  have he (a : Fin d × Fin d) :
      Fintype.card {i // x i = a} = Fintype.card {i // y i = a} := by
    exact (occ_eq_card p a).symm.trans ((congrArg (· a) hpq).trans (occ_eq_card q a))
  let e := fun a => Fintype.equivOfCardEq (he a)
  let σ : Equiv.Perm (Fin m) := Equiv.ofFiberEquiv e
  have hσ (i : Fin m) : y (σ i) = x i := Equiv.ofFiberEquiv_map e i
  have h₁ : q.1 ∘ σ = p.1 := funext fun i => congrArg Prod.fst (hσ i)
  have h₂ : q.2 ∘ σ = p.2 := funext fun i => congrArg Prod.snd (hσ i)
  have hiff (z : W d m) : z ∘ σ = p.2 ↔ z = q.2 := by
    rw [← h₂]
    exact ⟨fun h => funext fun i => by simpa using congrFun h (σ.symm i), by rintro rfl; rfl⟩
  have hh := congrArg (fun M : Matrix (W d m) (W d m) K => M q.1 p.2) (hc σ)
  simpa [Matrix.mul_apply, permMat, hiff, h₁] using hh.symm

private theorem dual_expand (φ : Module.Dual K (Matrix (W d m) (W d m) K))
    (A : Matrix (W d m) (W d m) K) :
    φ A = ∑ p : W d m × W d m, φ (Matrix.single p.1 p.2 1) * A p.1 p.2 := by
  rw [Fintype.sum_prod_type]
  conv_lhs => rw [Matrix.matrix_eq_sum_single A]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm, ← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]

open MvPolynomial in
private theorem schur_core
    (dense : ∀ P : MvPolynomial (Fin d × Fin d) K,
      (∀ g : Matrix (Fin d) (Fin d) K, IsUnit g → eval (fun z => g z.1 z.2) P = 0) → P = 0)
    (A : Matrix (W d m) (W d m) K)
    (hc : ∀ σ : Equiv.Perm (Fin m), A * permMat K d σ = permMat K d σ * A) :
    A ∈ Submodule.span K {B | ∃ g : Matrix (Fin d) (Fin d) K, IsUnit g ∧ B = powMat m g} := by
  classical
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro φ hφ
  let c := fun p : W d m × W d m => φ (Matrix.single p.1 p.2 1)
  let P : MvPolynomial (Fin d × Fin d) K := ∑ p, monomial (occ p) (c p)
  have hp : P = 0 := by
    apply dense
    intro g hg
    have he := (Submodule.mem_dualAnnihilator φ).mp hφ (powMat m g)
      (Submodule.subset_span ⟨g,hg,rfl⟩)
    rw [dual_expand] at he
    rw [← he]
    unfold P
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro p _
    unfold occ
    rw [monomial_sum_index, map_mul, eval_C, map_prod]
    apply congrArg (c p * ·)
    change (∏ i, eval (fun z : Fin d × Fin d => g z.1 z.2) (X (p.1 i,p.2 i))) = _
    simp [powMat]
  have hz (a : (Fin d × Fin d) →₀ ℕ) : (∑ p with occ p = a, c p) = 0 := by
    have h := congrArg (fun f : MvPolynomial (Fin d × Fin d) K => f.coeff a) hp
    simpa [P, coeff_sum, coeff_monomial, Finset.sum_filter] using h
  rw [dual_expand, ← Finset.sum_fiberwise_of_maps_to (fun _ => Finset.mem_image_of_mem occ)]
  apply Finset.sum_eq_zero
  intro a ha
  obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp ha
  calc
    _ = (∑ p with occ p = occ q, c p) * A q.1 q.2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp' => ?_
      rw [const_on_occ A hc p q (Finset.mem_filter.mp hp').2]
    _ = 0 := by rw [hz, zero_mul]

theorem schur {K : Type} [Field K] [CharZero K] {d m : ℕ} (A : Matrix (W d m) (W d m) K)
    (hc : ∀ σ : Equiv.Perm (Fin m), A * permMat K d σ = permMat K d σ * A) :
    A ∈ Submodule.span K {B | ∃ g : Matrix (Fin d) (Fin d) K, IsUnit g ∧ B = powMat m g} :=
  schur_core density A hc

end TensorCentralizer
end

section
namespace TensorCentralizer

private theorem perm_pow_comm {K : Type} [Field K] {d m : ℕ}
    (g : Matrix (Fin d) (Fin d) K) (σ : Equiv.Perm (Fin m)) :
    permMat K d σ * powMat m g = powMat m g * permMat K d σ := by
  ext x y
  let v : W d m := y ∘ σ.symm
  have hv : v ∘ σ = y := funext fun i => by simp [v]
  have hiff (z : W d m) : z ∘ σ = y ↔ z = v := by
    rw [← hv]
    exact ⟨fun h => funext fun i => by simpa using congrFun h (σ.symm i), by rintro rfl; rfl⟩
  have heq : powMat m g (x ∘ σ) (v ∘ σ) = powMat m g x v :=
    Equiv.prod_comp σ (fun i => g (x i) (v i))
  rw [hv] at heq
  simpa only [Matrix.mul_apply, permMat, Matrix.of_apply, hiff, ite_mul, mul_ite, one_mul,
    mul_one, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] using heq

theorem average {K : Type} [Field K] [CharZero K] {d m : ℕ}
    (hs : ∀ A : Matrix (W d m) (W d m) K,
      (∀ σ : Equiv.Perm (Fin m), A * permMat K d σ = permMat K d σ * A) →
      A ∈ Submodule.span K {B | ∃ g : Matrix (Fin d) (Fin d) K, IsUnit g ∧ B = powMat m g}) :
    ∃ P : Matrix (W d m) (W d m) K →ₗ[K] Matrix (W d m) (W d m) K,
      P 1 = 1 ∧
      (∀ (g : Matrix (Fin d) (Fin d) K) B, P (powMat m g * B) = powMat m g * P B) ∧
      (∀ B, P B ∈ Submodule.span K {C | ∃ g : Matrix (Fin d) (Fin d) K,
        IsUnit g ∧ C = powMat m g}) := by
  let G := Equiv.Perm (Fin m)
  let r : G →* Matrix (W d m) (W d m) K :=
    { toFun := permMat K d
      map_one' := by
        ext x y
        simp [permMat, Matrix.one_apply]
      map_mul' := by
        intro σ τ
        ext x y
        rw [Matrix.mul_apply]
        simp only [permMat, Matrix.of_apply, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        rfl }
  let Q : Matrix (W d m) (W d m) K →ₗ[K] Matrix (W d m) (W d m) K :=
    { toFun := fun B => ∑ σ : G, r σ * B * r σ⁻¹
      map_add' := by intros; simp only [mul_add, add_mul, Finset.sum_add_distrib]
      map_smul' := by intros; simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc,
        Finset.smul_sum] }
  have hQ (B) : Q B = ∑ σ : G, r σ * B * r σ⁻¹ := rfl
  refine ⟨(Fintype.card G : K)⁻¹ • Q, ?_, ?_, ?_⟩
  · have hcard : (Fintype.card G : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [LinearMap.smul_apply, hQ]
    simp only [mul_one, ← map_mul, mul_inv_cancel, map_one, Finset.sum_const,
      Finset.card_univ, ← Nat.cast_smul_eq_nsmul K, smul_smul, inv_mul_cancel₀ hcard, one_smul]
  · intro g B
    rw [LinearMap.smul_apply, LinearMap.smul_apply, hQ, hQ, mul_smul_comm, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro σ _
    have h : r σ * powMat m g = powMat m g * r σ := perm_pow_comm g σ
    rw [← mul_assoc, h]
    simp only [mul_assoc]
  · intro B
    apply hs
    intro τ
    change _ * r τ = r τ * _
    rw [LinearMap.smul_apply, smul_mul_assoc, mul_smul_comm, hQ, Finset.sum_mul, Finset.mul_sum]
    congr 1
    rw [← Equiv.sum_comp (Equiv.mulLeft (τ : G)) (fun σ => r σ * B * r σ⁻¹ * r τ)]
    apply Finset.sum_congr rfl
    intro σ _
    change r (τ * σ) * B * r (τ * σ)⁻¹ * r τ = _
    rw [mul_assoc, ← map_mul, mul_inv_rev, mul_assoc σ⁻¹, inv_mul_cancel, mul_one, map_mul]
    simp only [mul_assoc]

end TensorCentralizer
end

section
namespace TensorCentralizer

variable {K : Type} [Field K] [CharZero K] {d f v m : ℕ}

theorem sw (A : Matrix (W d m) (W d m) K)
    (hc : ∀ g : Matrix (Fin d) (Fin d) K, IsUnit g → A * powMat m g = powMat m g * A) :
    A ∈ Submodule.span K (Set.range (fun σ : Equiv.Perm (Fin m) => permMat K d σ)) := by
  apply double
  intro B hB
  have hspan := schur B hB
  clear hB
  induction hspan using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨g,hg,rfl⟩ := hb
    exact hc g hg
  | zero => rw [zero_mul,mul_zero]
  | add a b _ _ ha hb => rw [mul_add,add_mul,ha,hb]
  | smul t a _ ha => rw [mul_smul_comm,smul_mul_assoc,ha]

end TensorCentralizer
end

end GoldbachCircleToolkit
