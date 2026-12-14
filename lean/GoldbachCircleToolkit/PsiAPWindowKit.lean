/-
Copyright (c) 2026 YZ-YZ-1995. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Combining Chebyshev progression estimates on integer windows.
Use of_partition to join four estimates and BoundOn.doubled to pass to twice
each odd modulus. The lemma boundOn_iff_range gives the integer sum form.

The public four-case reduction by weihuaxuujs (goldbach-proofs, 48886da5cd11)
motivates the interval split. This implementation allows distinct split points
on two arbitrary families of moduli. It uses psiAP and the odd-modulus doubling
bound of DirichletMomentParityReductionKit. All local estimates are hypotheses.
-/
import Mathlib
import GoldbachCircleToolkit.DirichletMomentParityReductionKit

namespace GoldbachCircleToolkit.PsiAPWindow

/-- A uniform error bound on a family of moduli and a set of integer endpoints.
Only canonical reduced representatives need to be checked. -/
def BoundOn (Q I : Set ℕ) (E : ℕ → ℝ) : Prop :=
  ∀ q ∈ Q, ∀ a : ℕ, a < q → a.Coprime q → ∀ x ∈ I,
    |psiAP q a (x : ℝ) - (x : ℝ) / (q.totient : ℝ)| ≤ E x

variable {Q I : Set ℕ} {E : ℕ → ℝ} {L T U : ℕ}

/-- Convert the real endpoint in the toolkit to a sum including the integer x. -/
theorem boundOn_iff_range :
    BoundOn Q I E ↔
      ∀ q ∈ Q, ∀ a : ℕ, a < q → a.Coprime q → ∀ x ∈ I,
        |(∑ n ∈ (Finset.range (x + 1)).filter (fun n => n % q = a % q),
          ArithmeticFunction.vonMangoldt n) - (x : ℝ) / (q.totient : ℝ)| ≤ E x := by
  simp only [BoundOn, psiAP, Nat.floor_natCast]

/-- The shared endpoint is assigned to the lower window. This also handles a
one-point interval and the empty upper window when T equals U. -/
theorem split_iff (hLT : L ≤ T) (hTU : T ≤ U) :
    BoundOn Q (Set.Icc L U) E ↔
      BoundOn Q (Set.Icc L T) E ∧ BoundOn Q (Set.Ioc T U) E := by
  constructor
  · intro h
    constructor
    · intro q hq a ha hc x hx
      exact h q hq a ha hc x ⟨hx.1, hx.2.trans hTU⟩
    · intro q hq a ha hc x hx
      exact h q hq a ha hc x ⟨hLT.trans hx.1.le, hx.2⟩
  · rintro ⟨lo, hi⟩ q hq a ha hc x hx
    rcases le_or_gt x T with h | h
    · exact lo q hq a ha hc x ⟨hx.1, h⟩
    · exact hi q hq a ha hc x ⟨h, hx.2⟩

/-- The two modulus families may have different cutoffs. For example, prime
moduli and their complement can use separately chosen verification grids. -/
theorem of_partition (P : ℕ → Prop) {S : ℕ}
    (hT : T ∈ Set.Icc L U) (hS : S ∈ Set.Icc L U)
    (pLo : BoundOn {q ∈ Q | P q} (Set.Icc L T) E)
    (pHi : BoundOn {q ∈ Q | P q} (Set.Ioc T U) E)
    (nLo : BoundOn {q ∈ Q | ¬ P q} (Set.Icc L S) E)
    (nHi : BoundOn {q ∈ Q | ¬ P q} (Set.Ioc S U) E) :
    BoundOn Q (Set.Icc L U) E := by
  have hp := (split_iff hT.1 hT.2).mpr ⟨pLo, pHi⟩
  have hn := (split_iff hS.1 hS.2).mpr ⟨nLo, nHi⟩
  intro q hq
  by_cases h : P q
  · exact hp q ⟨hq, h⟩
  · exact hn q ⟨hq, h⟩

/-- Extend the estimate to every representative of a reduced class. -/
theorem BoundOn.representative (h : BoundOn Q I E) {q : ℕ}
    (hq : q ∈ Q) (hpos : 0 < q) {a : ℕ} (hc : a.Coprime q)
    {x : ℕ} (hx : x ∈ I) :
    |psiAP q a (x : ℝ) - (x : ℝ) / (q.totient : ℝ)| ≤ E x := by
  have hr : (a % q).Coprime q := by
    rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec, Nat.gcd_comm]
    exact hc
  have hb := h q hq (a % q) (Nat.mod_lt a hpos) hr x hx
  simpa only [psiAP, Nat.mod_mod] using hb

/-- Uniform transfer to twice every odd modulus in the family. Reducing the
representative first is essential for the classes with q ≤ a < 2q. -/
theorem BoundOn.doubled (h : BoundOn Q I E) (ho : ∀ q ∈ Q, Odd q)
    (hI : ∀ x ∈ I, 1 ≤ x) :
    BoundOn ((fun q => 2 * q) '' Q) I (fun x => E x + Real.log (x : ℝ)) := by
  rintro _ ⟨q, hq, rfl⟩ a _ hc x hx
  have hodd := ho q hq
  have hpos : 0 < q := by
    obtain ⟨k, hk⟩ := hodd
    omega
  have hcop : a.Coprime q := Nat.Coprime.of_dvd_right (dvd_mul_left q 2) hc
  exact psiAP_two_mul_error_of_odd (Nat.odd_iff.mp hodd) hc
    (by exact_mod_cast hI x hx) (h.representative hq hpos hcop hx)

end GoldbachCircleToolkit.PsiAPWindow
