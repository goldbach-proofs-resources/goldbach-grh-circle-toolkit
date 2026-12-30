import GoldbachCircleToolkit.NormCutoffVaughanKit

open GoldbachCircleToolkit.NormCutoffVaughan

theorem normCutoffVaughanDemo (n U V : ℕ) (pairs : Finset (ℕ × ℕ))
    (hpairs : ∀ p ∈ pairs, p.1*p.2=n)
    (f g : ℕ → ℤ) (h : U*V<n) :
    (∑ p ∈ pairs, short id U f p.1 * short id V g p.2) = 0 :=
  short_convolution_eq_zero id (fun _ _ => rfl) n pairs hpairs U V f g h

#print axioms GoldbachCircleToolkit.NormCutoffVaughan.decomposition
#print axioms GoldbachCircleToolkit.NormCutoffVaughan.short_convolution_eq_zero
#print axioms normCutoffVaughanDemo
