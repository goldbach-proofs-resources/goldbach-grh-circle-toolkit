/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import GoldbachCircleToolkit.SumProductMomentKit

namespace GoldbachCircleToolkit.SumProductMoment

open scoped ComplexConjugate

/-- The two coordinates of a parabola give a fourth moment bound over a finite
field where two is invertible. Each input transform is additive in its row label. -/
theorem parabolaDemo {D J K : Type*} [Field D] [Fintype D] [DecidableEq D]
    [Fintype J] [Fintype K] (h2 : (2 : D) ≠ 0)
    (P : D → J → ℂ) (Q : D → K → ℂ) (F : D → ℂ)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hP : ∀ a b, ∑ j, P a j * conj (P b j) = if a = b then (A : ℂ) else 0)
    (hQ : ∀ a b, ∑ j, Q a j * conj (Q b j) = if a = b then (B : ℂ) else 0)
    (p : ∀ a b j, P (a + b) j = P a j * P b j)
    (q : ∀ a b k, Q (a + b) k = Q a k * Q b k) :
    ∑ j : J × K, ‖∑ i, P i j.1 * Q (i ^ 2) j.2 * F i‖ ^ 4 ≤
      A * B * (2 * (∑ i, ‖F i‖ ^ 2) * ∑ i, ‖F i‖ ^ 2) := by
  let x : D → Unit → D := fun a _ => a
  have hx : Function.Injective x := fun _ _ e => congrFun e ()
  let π : D × D → D × D := fun z => (z.1 + z.2, z.1 ^ 2 + z.2 ^ 2)
  let tag : D × D → Unit → D := fun z _ => (z.1 ^ 2 - z.2) / 2
  have ht (a b : D) (l : Unit) : x a l * x b l = tag (π (a,b)) l := by
    change a * b = ((a + b) ^ 2 - (a ^ 2 + b ^ 2)) / 2
    rw [eq_div_iff h2]
    ring
  let U : D × D → J × K → ℂ := fun z j => P z.1 j.1 * Q z.2 j.2
  let V : D → J × K → ℂ := fun i j => P i j.1 * Q (i ^ 2) j.2
  have hV (a b : D) (j : J × K) : U (π (a,b)) j = V a j * V b j := by
    change P (a + b) j.1 * Q (a ^ 2 + b ^ 2) j.2 = _
    rw [p, q]
    exact mul_mul_mul_comm _ _ _ _
  have h := orthogonalBound (E := fun _ : Unit => D) x hx x hx π
    (fun b _ => b.1) tag (fun _ _ _ => rfl) ht U V V F F (mul_nonneg hA hB)
    (product_orthogonal P Q hP hQ) hV
  rw [Fintype.card_unit, pow_one] at h
  refine le_trans (le_of_eq ?_) h
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← pow_add]

end GoldbachCircleToolkit.SumProductMoment
