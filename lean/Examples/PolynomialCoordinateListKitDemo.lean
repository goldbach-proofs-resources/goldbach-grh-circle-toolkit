import GoldbachCircleToolkit.PolynomialCoordinateListKit

/-!
# Avoiding a zero set on a sparse sample

We use only the sizes of the projections. No product structure or uniform
distribution on fibres is needed.
-/

namespace GoldbachCircleToolkit.PolynomialCoordinateListDemo

open Finset MvPolynomial PolynomialCoordinateList

/-- A sample with more than `degree * M` points and at most `M` distinct
projections per direction contains a point off the hypersurface. -/
theorem polynomialCoordinateListDemo {n M : ℕ} (p : MvPolynomial (Fin (n + 1)) ℤ)
    (hp : p ≠ 0) (S : Finset (Fin (n + 1) → ℕ))
    (hs : ∀ i : Fin (n + 1), (S.image fun x => x ∘ i.succAbove).card ≤ M)
    (big : p.totalDegree * M < S.card) :
    ∃ x ∈ S, eval (fun i => (x i : ℤ)) p ≠ 0 := by
  by_contra! all
  let e : ℕ ↪ ℤ := ⟨Nat.cast, Nat.cast_injective⟩
  obtain ⟨m, _, deg, bound⟩ := card_le_sum_projections p hp (fun _ => e) S all
  apply big.not_ge
  calc
    S.card ≤ _ := bound
    _ ≤ ∑ i, m i * M := sum_le_sum fun i _ => Nat.mul_le_mul_left _ (hs i)
    _ ≤ _ := by rw [← sum_mul]; exact Nat.mul_le_mul_right _ deg

/-- For a plane curve, one fixed list of exceptional ordinates suffices.
Outside it, each vertical fibre has a uniformly bounded list of abscissas. -/
theorem planeCurveListsDemo {R : Type*} [CommRing R] [IsDomain R]
    (p : MvPolynomial (Fin 2) R) (hp : p ≠ 0) :
    ∃ E : Finset R, ∃ L : R → Finset R,
      (∀ y, E.card + (L y).card ≤ p.totalDegree) ∧
      ∀ x y : R, eval ![x, y] p = 0 → y ∉ E → x ∈ L y := by
  obtain ⟨m, hm, lists, size, tail, cover⟩ :=
    exists_support_lists p hp (fun _ => Function.Embedding.refl R)
  refine ⟨lists 1 0, fun y => lists 0 ![0, y], fun y => ?_, ?_⟩
  · apply (Nat.add_le_add (size _ _) (size _ _)).trans
    have d := le_totalDegree hm
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two, add_comm] at d
    exact d
  intro x y h hy
  obtain ⟨i, hi⟩ := cover ![x, y] h
  fin_cases i
  · change x ∈ lists 0 ![x, y] at hi
    rw [tail 0 ![x, y] ![0, y] (by
      intro j hj
      have : j = 1 := by omega
      rw [this]
      rfl)] at hi
    exact hi
  · change y ∈ lists 1 ![x, y] at hi
    rw [tail 1 ![x, y] 0 (by intro j hj; omega)] at hi
    exact (hy hi).elim

end GoldbachCircleToolkit.PolynomialCoordinateListDemo
