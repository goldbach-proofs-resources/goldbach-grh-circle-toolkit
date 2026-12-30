/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import GoldbachCircleToolkit.ProductMatrixKit

/-! # Orthogonality of sign tables with reordered columns -/

namespace GoldbachCircleToolkit.ProductMatrix.Demo

/-- The two local rows are the all-ones vector and the alternating sign vector. -/
def bitSigns : Matrix Bool Bool ℤ :=
  Matrix.of fun x y => if x && y then -1 else 1

/-- Arbitrary encodings of bit strings preserve the unnormalized Walsh
orthogonality identity. The index type may be empty. -/
theorem walshGramDemo {ι D : Type*} [Fintype ι] [DecidableEq ι] [Fintype D]
    (e : D ≃ (ι → Bool)) :
    let W := Matrix.of fun (x : ι → Bool) (j : D) =>
      ∏ i, if x i && e j i then (-1 : ℤ) else 1
    W * W.transpose = (2 : ℤ) ^ Fintype.card ι • (1 : Matrix (ι → Bool) (ι → Bool) ℤ) := by
  have h : bitSigns * bitSigns.transpose = (2 : ℤ) • (1 : Matrix Bool Bool ℤ) := by
    ext x y
    cases x <;> cases y <;> simp [Matrix.mul_apply,bitSigns]
  have he := reindexed_gram (A := fun _ => Bool) (B := fun _ => Bool) e
    (fun _ => bitSigns) (fun _ => (2 : ℤ)) (fun _ => h)
  rw [Finset.prod_const,Finset.card_univ] at he
  exact he

end GoldbachCircleToolkit.ProductMatrix.Demo
