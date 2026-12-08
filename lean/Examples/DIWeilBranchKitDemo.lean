import GoldbachCircleToolkit.DIWeilBranchKit

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit
open GoldbachCircleToolkit.DICuspKloosterman
open GoldbachCircleToolkit.DIWeilBranch

/-- **Branch 1 of the inventory, at `k = 1` and `p ≤ 7`.**  A prime `p ≤ 7`
dividing `modulusOne = γ·(q/w)` and coprime to the cusp denominator `w` gives the
DI (2.18) majorant for the local cusp sum at every pair of frequencies. -/
theorem localCuspSum_branch1_demo
    (P : CuspParameters) {p : ℕ} [Fact p.Prime] (hp7 : p ≤ 7)
    (hd : p ∣ P.modulusOne) (hw : P.w.Coprime p) (m n : ZMod p) :
    ‖localCuspSum P p m n‖ ≤ cuspWeilMajorantLocal m.val n.val p :=
  norm_localCuspSum_le_cuspWeilMajorantLocal_of_coprime_w_prime P hp7 hd hw m n

/-- **Branch 2 of the inventory, at `k = 1` and `p ≤ 7`.**  A prime `p ≤ 7`
dividing `modulusTwo = γ'·w` and coprime to `modulusOne` gives the same
majorant. -/
theorem localCuspSum_branch2_demo
    (P : CuspParameters) {p : ℕ} [Fact p.Prime] (hp7 : p ≤ 7)
    (hd : p ∣ P.modulusTwo) (hOne : P.modulusOne.Coprime p) (m n : ZMod p) :
    ‖localCuspSum P p m n‖ ≤ cuspWeilMajorantLocal m.val n.val p :=
  norm_localCuspSum_le_cuspWeilMajorantLocal_of_coprime_modulusOne_prime
    P hp7 hd hOne m n

/-- **Branch 3 of the inventory, at every modulus `d`.**  When both frequencies
vanish modulo `d`, the local cusp sum is `φ(d) ≤ d·τ(d)`. -/
theorem localCuspSum_branch3_demo
    (P : CuspParameters) {d : ℕ} [NeZero d] (hd : d ∣ P.modulusOne)
    (hw : P.w.Coprime d) :
    ‖localCuspSum P d 0 0‖ ≤ cuspWeilMajorantLocal 0 0 d :=
  norm_localCuspSum_le_cuspWeilMajorantLocal_of_coprime_w_zero P hd hw

/-- The prime-modulus base case behind branches 1 and 2: for `p ≤ 7` the
elementary Kloosterman 1926 fourth-moment bound already yields the Weil bound
`‖S(m,n;p)‖ ≤ 2√p` at nonzero frequencies. -/
theorem kloostermanSum_weil_demo {p : ℕ} [Fact p.Prime] (hp7 : p ≤ 7)
    {m n : ZMod p} (hm : m ≠ 0) (hn : n ≠ 0) :
    ‖kloostermanSum m n‖ ≤ 2 * Real.sqrt (p : ℝ) :=
  norm_kloostermanSum_le_two_mul_sqrt_of_prime_le_seven hp7 hm hn

/-- The DI (2.18) majorant is symmetric in the two frequencies. -/
theorem cuspWeilMajorantLocal_symm_demo (m n c : ℕ) :
    cuspWeilMajorantLocal m n c = cuspWeilMajorantLocal n m c :=
  cuspWeilMajorantLocal_comm m n c

end GoldbachCircleToolkitExamples
