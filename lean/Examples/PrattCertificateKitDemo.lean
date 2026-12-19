import GoldbachCircleToolkit.PrattCertificateKit

/-!
# End-to-end demo for `PrattCertificateKit`

Two things are shown.

1. A real certificate chain of 13 nodes, checked by kernel reduction, proves that the twelve
   digit number `565523789603` is prime.  Trial division cannot do this: `decide` on
   `Nat.Prime 565523789603` exceeds the default recursion depth, whereas each node here costs
   a handful of modular exponentiations.

2. The checker is not vacuous.  A node for the composite `565523789605` is rejected, and a node
   whose factor list leaves out a genuine prime factor of `p - 1` is rejected as well.
-/

namespace GoldbachCircleToolkit.PrattCertificateDemo

open PrattCertificate

/-- A certificate chain: every node only cites primes certified by earlier nodes. -/
def chain13 : List (ℕ × ℕ × List ℕ) :=
  [ (3, 2, []), (5, 2, []), (7, 3, [3]), (13, 2, [3]), (37, 2, [3]), (41, 6, [5]),
    (73, 5, [3]), (83, 2, [41]), (997, 7, [3, 83]), (1093, 5, [3, 7, 13]),
    (1753, 7, [3, 73]), (7013, 2, [1753]),
    (565523789603, 2, [37, 997, 1093, 7013]) ]

/-- The chain is accepted by kernel reduction. -/
theorem prattDemo_chain_checks : checkNodes 80 [] chain13 = true := by decide

/-- Hence the twelve digit number is prime, with no trial division anywhere. -/
theorem prattDemo_prime : (565523789603 : ℕ).Prime := by
  have h := checkNodes_prime (fuel := 80) prattDemo_chain_checks
  exact h (565523789603, 2, [37, 997, 1093, 7013]) (by decide)

/-- The checker is not vacuous: a composite is rejected.  Here
`565523789605 = 5 * 113104757921`; the witness fails the Fermat condition. -/
theorem prattDemo_rejects_composite :
    checkNode 80 [37, 997, 1093, 7013] (565523789605, 2, [5, 113104757921]) = false := by
  decide

/-- A factor list that omits a genuine prime factor of `p - 1` is rejected: the leftover after
stripping is not `1`, so the Lucas conditions are not enough to conclude. -/
theorem prattDemo_rejects_incomplete_factors :
    checkNode 80 [37, 997, 1093, 7013] (565523789603, 2, [37, 997, 1093]) = false := by
  decide

/-- A witness that does not have order `p - 1` is rejected. -/
theorem prattDemo_rejects_bad_witness :
    checkNode 80 [37, 997, 1093, 7013] (565523789603, 4, [37, 997, 1093, 7013]) = false := by
  decide

end GoldbachCircleToolkit.PrattCertificateDemo
