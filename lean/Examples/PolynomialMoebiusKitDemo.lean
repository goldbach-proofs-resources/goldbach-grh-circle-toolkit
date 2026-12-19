import GoldbachCircleToolkit.PolynomialMoebiusKit

/-!
# End-to-end demo for `PolynomialMoebiusKit`

The kit is used over `ZMod 2`, the smallest field.

* Möbius values and sums are read off from the kit's closed forms without listing polynomials:
  `moeb X = -1`, the coset sum is `-1` away from the zero constant term and `q - 1 = 1` at it,
  the total sum is `-q = -2` in degree one and `0` from degree two on.
* The sums in the kit are stated with classical decidability.  Over a concrete field the goal
* carries a computational instance, and `ite_inst` is the one-line bridge between the two; the
  count of monic cubics with a given constant term shows how it is used.
-/

namespace GoldbachCircleToolkit.PolynomialMoebiusDemo

open Polynomial Finset MonicPolynomialParam PolynomialMoebius
open scoped BigOperators

/-- A monic linear polynomial is irreducible, so `X` has Möbius value `-1`. -/
theorem polynomialMoebiusDemo_X : moeb (X + C (0 : ZMod 2) : (ZMod 2)[X]) = -1 :=
  moeb_linear 0

/-- In degree one every constant term has Möbius sum `-1`, `0` included. -/
theorem polynomialMoebiusDemo_coset_one (a : ZMod 2) : cosetSum (F := ZMod 2) 1 a = -1 :=
  cosetSum_one a

/-- From degree two on, each nonzero constant term has Möbius sum `-1` … -/
theorem polynomialMoebiusDemo_coset : cosetSum (F := ZMod 2) 2 1 = -1 :=
  cosetSum_eq_neg_one 2 (by norm_num) 1 one_ne_zero

/-- … and the zero constant term has `q - 1`. -/
theorem polynomialMoebiusDemo_zero_coset : cosetSum (F := ZMod 2) 2 0 = 1 := by
  rw [cosetSum_zero 2 (by norm_num)]
  norm_num

/-- The total Möbius sum is `-q` in degree one and vanishes from degree two on. -/
theorem polynomialMoebiusDemo_total_one : totalSum (F := ZMod 2) 1 = -2 := by
  rw [totalSum_one]
  norm_num

theorem polynomialMoebiusDemo_total : totalSum (F := ZMod 2) 2 = 0 :=
  totalSum_eq_zero 2 (by norm_num)

/-- The nonzero-constant-term sum is `-(q - 1)` from degree one on. -/
theorem polynomialMoebiusDemo_nonzero : nonZeroSum (F := ZMod 2) 3 = -1 := by
  rw [nonZeroSum_eq 3 (by norm_num)]
  norm_num

/-- Over `ZMod 2`, four of the eight monic cubics have any given constant term.  The sum in the
goal uses the computational decidability instance of `ZMod 2`; `ite_inst` rewrites it to the
classical one that `sum_MD_eval` is stated with. -/
theorem polynomialMoebiusDemo_eval_count (b : ZMod 2) :
    (∑ G ∈ MD (F := ZMod 2) 3, if G.eval 0 = b then (1 : ℤ) else 0) = 4 := by
  have h := sum_MD_eval (F := ZMod 2) 3 b
  norm_num at h
  rw [Finset.sum_congr rfl fun G (_ : G ∈ MD (F := ZMod 2) 3) =>
    ite_inst _ (Classical.propDecidable (G.eval 0 = b)) 1 0]
  exact h

open Classical in
/-- The divisor identity at `p = 1`: only `1` divides `1`, and its Möbius value is `1`.  Over a
general field there is no decidability instance, so this one is stated classically. -/
theorem polynomialMoebiusDemo_divisors_one {F : Type*} [Field F] [Fintype F] :
    (∑ d ∈ MDle (F := F) 0, if d ∣ (1 : F[X]) then moeb d else 0) = 1 := by
  have h := sum_moebius_divisors (F := F) (p := 1) (by simp)
  rw [Polynomial.natDegree_one] at h
  convert h using 2
  rw [ite_eq_left rfl]

end GoldbachCircleToolkit.PolynomialMoebiusDemo
