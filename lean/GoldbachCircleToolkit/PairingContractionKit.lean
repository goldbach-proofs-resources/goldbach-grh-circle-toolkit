/-
ZanyDReam with OpenAI Codex. Apache-2.0.
-/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Prod

/-!
# Separating two pairings by contraction

For rectangular matrices `U` and `V`, swapping the middle indices of
`U i j * V l m` gives a second array. A row probe and a column probe recover
both coefficients of a linear combination using just two middle slices.
Only the outer indices must be finite.
-/

namespace GoldbachCircleToolkit.PairingContraction

variable {R I J K : Type*} [CommSemiring R]

section Rectangular

variable [Fintype I] [Fintype K]

private def contract (p : I → R) (q : K → R) (j l : J) :
    (I → J → J → K → R) →ₗ[R] R where
  toFun t := ∑ i, ∑ m, p i * t i j l m * q m
  map_add' t s := by
    simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' c t := by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum,
      mul_assoc, mul_left_comm]

private theorem contract_outer (U : Matrix I J R) (V : Matrix J K R)
    (p : I → R) (q : K → R) (j l : J) :
    (∑ i, ∑ m, p i * (U i j * V l m) * q m) =
      (∑ i, p i * U i j) * (∑ m, V l m * q m) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  simp only [mul_assoc]

/-- Two local responses suffice to recover the ordered coefficients. The
vanishing condition allows either probe to suppress the swapped term, and
also works when two nonzero responses multiply to zero. -/
theorem retraction_of_local_pairings (U : Matrix I J R) (V : Matrix J K R)
    (p : I → R) (q : K → R) (a b : J)
    (hab : (∑ i, p i * U i a) * (∑ m, V b m * q m) = 1)
    (hba : (∑ i, p i * U i b) * (∑ m, V a m * q m) = 0) :
    let f := fun i j l m => U i j * V l m
    let g := fun i j l m => U i l * V j m
    ∃ r : (I → J → J → K → R) →ₗ[R] R × R,
      (∀ t, r t = (∑ i, ∑ m, p i * t i a b m * q m,
                    ∑ i, ∑ m, p i * t i b a m * q m)) ∧
      ∀ x y : R, r (x • f + y • g) = (x, y) := by
  intro f g
  have hf (j l : J) : contract p q j l f =
      (∑ i, p i * U i j) * (∑ m, V l m * q m) := contract_outer U V p q j l
  have hg (j l : J) : contract p q j l g =
      (∑ i, p i * U i l) * (∑ m, V j m * q m) := contract_outer U V p q l j
  refine ⟨(contract p q a b).prod (contract p q b a), fun _ => rfl, ?_⟩
  intro x y
  simp [LinearMap.prod_apply, hf, hg, hab, hba]

end Rectangular

/-- For an invertible square matrix, distinct labels give suitable probes
by taking a row and a column of its inverse. -/
theorem retraction_of_is_unit [Fintype J] [DecidableEq J] [Nontrivial J]
    (B : Matrix J J R) (hB : IsUnit B) :
    let f := fun i j l m => B i j * B l m
    let g := fun i j l m => B i l * B j m
    ∃ r : (J → J → J → J → R) →ₗ[R] R × R, ∀ x y : R,
      r (x • f + y • g) = (x, y) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne J
  obtain ⟨U, rfl⟩ := hB
  have hp (j : J) : (∑ i, U.inv a i * U.val i j) = if a = j then 1 else 0 := by
    simpa only [Matrix.mul_apply, Matrix.one_apply] using
      congrArg (fun M : Matrix J J R => M a j) U.inv_val
  have hq (l : J) : (∑ m, U.val l m * U.inv m b) = if l = b then 1 else 0 := by
    simpa only [Matrix.mul_apply, Matrix.one_apply] using
      congrArg (fun M : Matrix J J R => M l b) U.val_inv
  obtain ⟨r, _, hr⟩ := retraction_of_local_pairings U.val U.val (U.inv a)
    (fun m => U.inv m b) a b (by rw [hp, hq, ite_eq_left rfl, ite_eq_left rfl, one_mul])
    (by rw [hp, ite_eq_right hab, zero_mul])
  exact ⟨r, hr⟩

end GoldbachCircleToolkit.PairingContraction
