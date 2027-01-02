import GoldbachCircleToolkit.HeckePolePrimeKit

/-!
End-to-end demo for `HeckePolePrimeKit`: exercises the unconditional power-series mod-4
reduction `Jacobi.eighth_mod_four` and the odd-exponent-11 prime injectivity obstruction
`Jacobi.square_obstruction`.
-/

namespace GoldbachCircleToolkitExamples.HeckePolePrime

open PowerSeries
open GoldbachCircleToolkit.HeckePoleLong

/-- Unconditional mod-4 congruence between coefficients of `f^8` and `f^2` in `ℤ⟦X⟧`. -/
theorem heckePoleEighthModFourDemo (f : ℤ⟦X⟧) (n : ℕ) :
    coeff (4 * n) (f ^ 8) ≡ coeff n (f ^ 2) [ZMOD 4] :=
  HeckeShadow.Jacobi.eighth_mod_four f n

/-- Odd exponent `11` forces `p = q` whenever `a^2 * q^11 = b^2 * p^11` for nonzero `a, b`. -/
theorem heckePoleSquareObstructionDemo {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ha : a ≠ 0) (hb : b ≠ 0) (h : a ^ 2 * q ^ 11 = b ^ 2 * p ^ 11) : p = q :=
  HeckeShadow.Jacobi.square_obstruction hp hq ha hb h

end GoldbachCircleToolkitExamples.HeckePolePrime
