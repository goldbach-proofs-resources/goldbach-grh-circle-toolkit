import GoldbachCircleToolkit.FunctionFieldGoldbachReductionKit

/-!
End-to-end demo for `FunctionFieldGoldbachReductionKit`: a concrete instance of the
degree-preserving subtraction (`X ^ 2 - X` over `ZMod 2`), and the reduction of the
function-field Goldbach statement to a counting inequality on candidate sets.
-/

namespace GoldbachCircleToolkitExamples.FunctionFieldGoldbach

open GoldbachCircleToolkit.FunctionFieldGoldbachReduction

/-- Instance check: `X ^ 2 - X` over `ZMod 2` is still monic of degree two. -/
theorem subMonicDemo :
    (Polynomial.X ^ 2 - Polynomial.X : Polynomial (ZMod 2)).Monic ∧
      (Polynomial.X ^ 2 - Polynomial.X : Polynomial (ZMod 2)).natDegree = 2 := by
  have hf : (Polynomial.X ^ 2 : Polynomial (ZMod 2)).Monic := Polynomial.monic_X_pow 2
  have hfd : (Polynomial.X ^ 2 : Polynomial (ZMod 2)).natDegree = 2 := Polynomial.natDegree_X_pow 2
  have had : (Polynomial.X : Polynomial (ZMod 2)).natDegree = 2 - 1 := by
    simp
  exact sub_monic_of_natDegree_pred (by norm_num) hf hfd had

/-- End-to-end demo: the counting bound yields the Goldbach decomposition. -/
theorem countingReductionDemo (K : Type) [Field K]
    (h : ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n → ∀ f : Polynomial K, f.Monic → f.natDegree = n →
      ∃ S T : Finset (Polynomial K),
        (∀ a ∈ S, a.Monic ∧ a.natDegree = n - 1) ∧ T.card < S.card ∧
          (∀ a ∈ S, (¬ Irreducible a ∨ ¬ Irreducible (f - a)) → a ∈ T)) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ f : Polynomial K, f.Monic → f.natDegree = n →
      ∃ a b : Polynomial K,
        a.Monic ∧ a.natDegree = n - 1 ∧ b.Monic ∧ b.natDegree = n ∧
          Irreducible a ∧ Irreducible b ∧ a + b = f :=
  exists_pair_of_counting_bound h

end GoldbachCircleToolkitExamples.FunctionFieldGoldbach
