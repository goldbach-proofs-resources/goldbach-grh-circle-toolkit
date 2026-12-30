import Mathlib.RingTheory.Ideal.Norm.AbsNorm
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

/-- The same support estimate applies to integral ideals in a Dedekind domain
with finite quotients, using the multiplicativity of the absolute ideal norm. -/
theorem idealNormCutoffVaughanDemo {S : Type*} [CommRing S] [IsDedekindDomain S]
    [Ring.HasFiniteQuotients S] (a : Ideal S) (U V : ℕ)
    (pairs : Finset (Ideal S × Ideal S))
    (hpairs : ∀ p ∈ pairs, p.1*p.2=a)
    (f g : Ideal S → ℤ) (h : U*V<Ideal.absNorm a) :
    (∑ p ∈ pairs, short Ideal.absNorm U f p.1 * short Ideal.absNorm V g p.2) = 0 :=
  short_convolution_eq_zero Ideal.absNorm (map_mul Ideal.absNorm) a pairs hpairs U V f g h

#print axioms idealNormCutoffVaughanDemo
