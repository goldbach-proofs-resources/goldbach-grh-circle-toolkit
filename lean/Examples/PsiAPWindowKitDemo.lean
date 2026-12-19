/-
Copyright (c) 2026 YZ-YZ-1995. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Prime and nonprime moduli can use different transition points. The second
example transfers their combined estimate to every doubled modulus.
-/
import GoldbachCircleToolkit.PsiAPWindowKit

namespace GoldbachCircleToolkit.PsiAPWindow.Examples

/-- Use two independent cutoffs for odd moduli in a prescribed range. -/
theorem oddWindowDemo {M N L U T S : ℕ} {E : ℕ → ℝ}
    (hT : T ∈ Set.Icc L U) (hS : S ∈ Set.Icc L U)
    (pLo : BoundOn {q | (q ∈ Set.Icc M N ∧ Odd q) ∧ q.Prime} (Set.Icc L T) E)
    (pHi : BoundOn {q | (q ∈ Set.Icc M N ∧ Odd q) ∧ q.Prime} (Set.Ioc T U) E)
    (nLo : BoundOn {q | (q ∈ Set.Icc M N ∧ Odd q) ∧ ¬ q.Prime} (Set.Icc L S) E)
    (nHi : BoundOn {q | (q ∈ Set.Icc M N ∧ Odd q) ∧ ¬ q.Prime} (Set.Ioc S U) E) :
    BoundOn {q | q ∈ Set.Icc M N ∧ Odd q} (Set.Icc L U) E :=
  of_partition Nat.Prime hT hS pLo pHi nLo nHi

/-- No extra hypothesis on the representative modulo q is needed when
passing from q to twice q, even when the representative exceeds q. -/
theorem doubledWindowDemo {M N L U : ℕ} {C : ℝ} (hL : 1 ≤ L)
    (h : BoundOn {q | q ∈ Set.Icc M N ∧ Odd q} (Set.Icc L U)
      (fun x => C * Real.sqrt (x : ℝ)))
    {q a x : ℕ} (hq : q ∈ Set.Icc M N) (ho : Odd q)
    (ha : a < 2 * q) (hc : a.Coprime (2 * q)) (hx : x ∈ Set.Icc L U) :
    |psiAP (2 * q) a (x : ℝ) - (x : ℝ) / ((2 * q).totient : ℝ)| ≤
      C * Real.sqrt (x : ℝ) + Real.log (x : ℝ) :=
  h.doubled (fun _ hq' => hq'.2) (fun _ hx' => hL.trans hx'.1)
    (2 * q) ⟨q, ⟨hq, ho⟩, rfl⟩ a ha hc x hx

end GoldbachCircleToolkit.PsiAPWindow.Examples
