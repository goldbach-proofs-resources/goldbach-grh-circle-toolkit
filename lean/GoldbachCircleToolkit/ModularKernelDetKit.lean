/-
Copyright (c) 2026 AstrumNya. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

prime_pow_dvd_det_of_modular_kernel turns independent null vectors modulo p into divisibility by p^k.
Adapted from AstrumNya's own proof in CGandGameEngineLearner/goldbach-proofs,
commit 670648e1f008c6d55c99a13b737edf891ec33e65, merged via PR #9179.
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/670648e1f008c6d55c99a13b737edf891ec33e65/lean/Conjectures/Goldbach/KcTargetThm12Existence/Determinant.lean#L10-L77
The original source has no separate file notice. Its Apache-2.0 license is at
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/670648e1f008c6d55c99a13b737edf891ec33e65/LICENSE
Only the modular kernel argument is retained, in a new namespace.
-/
import Mathlib

open scoped BigOperators
open Matrix
namespace GoldbachCircleToolkit.ModularKernelDetKit

private theorem sumExtend_inl {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] {ι : Type*} {v : ι → V} (hv : LinearIndependent K v) (i : ι) :
    Module.Basis.sumExtend hv (Sum.inl i) = v i := by
  classical
  simp [Module.Basis.sumExtend]
  rfl

/-- The determinant gains a factor of p for each independent kernel vector modulo p. -/
theorem prime_pow_dvd_det_of_modular_kernel {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p k : ℕ} [Fact p.Prime] (M : Matrix ι ι ℤ) (v : Fin k → ι → ZMod p)
    (hv : LinearIndependent (ZMod p) v)
    (hzero : ∀ a, (M.map (Int.castRingHom (ZMod p))).mulVec (v a) = 0) :
    (p : ℤ) ^ k ∣ M.det := by
  classical
  let b := Module.Basis.sumExtend hv
  let β := Fin k ⊕ Module.Basis.sumExtendIndex hv
  let e : β ≃ ι := b.indexEquiv (Pi.basisFun (ZMod p) ι)
  let : Finite β := Finite.of_injective e e.injective
  let : Fintype (Module.Basis.sumExtendIndex hv) := Fintype.ofFinite _
  let A : Matrix β β ℤ := M.submatrix e e
  let Z : Matrix β β (ZMod p) := .of fun i j => b j (e i)
  let K : Matrix β β ℤ := .of fun i j => (Z i j).val
  let castInt := Int.castRingHom (ZMod p)
  have hK : K.map castInt = Z := by
    ext i j
    simp [K, castInt]
  have hz : LinearIndependent (ZMod p) Z.col := by
    let f : (ι → ZMod p) ≃ₗ[ZMod p] (β → ZMod p) :=
      LinearEquiv.funCongrLeft (ZMod p) (ZMod p) e
    exact b.linearIndependent.map' f.toLinearMap f.ker
  have hdetK : ¬(p : ℤ) ∣ K.det := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    change castInt K.det ≠ 0
    rw [castInt.map_det]
    change (K.map castInt).det ≠ 0
    rw [hK]
    exact ((Matrix.isUnit_iff_isUnit_det Z).mp
      (Matrix.linearIndependent_col_iff_isUnit.mp hz)).ne_zero
  have hleft (i : β) (a : Fin k) : (p : ℤ) ∣ (A * K) i (Sum.inl a) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    change ((A * K).map castInt) i (Sum.inl a) = 0
    rw [Matrix.map_mul, hK, Matrix.mul_apply]
    have hs : (∑ j : β, (A.map castInt) i j * Z j (.inl a)) =
        ∑ j : ι, castInt (M (e i) j) * b (.inl a) j :=
      e.sum_comp (fun j => castInt (M (e i) j) * b (.inl a) j)
    rw [hs]
    have h := congrFun (hzero a) (e i)
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply] at h
    simpa [A, Z, b, sumExtend_inl] using h
  let C : Matrix β β ℤ := .of fun i j =>
    match j with
    | .inl a => (A * K) i (.inl a) / (p : ℤ)
    | .inr t => (A * K) i (.inr t)
  let s : β → ℤ := Sum.elim (fun _ => (p : ℤ)) (fun _ => 1)
  have hFactor : A * K = .of (fun i j => s j * C i j) := by
    ext i j
    cases j with
    | inl a =>
        change _ = (p : ℤ) * ((A * K) i (.inl a) / (p : ℤ))
        rw [Int.mul_ediv_cancel' (hleft i a)]
    | inr t => simp [C, s]
  have hprod : (∏ i : β, s i) = (p : ℤ) ^ k := by
    simp [β, s, Fintype.prod_sum_type]
  have hd : (p : ℤ) ^ k ∣ A.det * K.det := by
    rw [← Matrix.det_mul, hFactor, Matrix.det_mul_row, hprod]
    exact dvd_mul_right _ _
  rw [Matrix.det_submatrix_equiv_self] at hd
  exact (Nat.prime_iff_prime_int.mp Fact.out).pow_dvd_of_dvd_mul_right k hdetK hd

end GoldbachCircleToolkit.ModularKernelDetKit
