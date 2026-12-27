/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import GoldbachCircleToolkit.CouplingReuseKit

namespace GoldbachCircleToolkit.CouplingReuse
open Finset

/-- Large changes across a family of couplings force reuse within a designated class. -/
theorem swapSharedDemo {I J K H : Type*} [Fintype I] [Fintype J]
    (F : Finset H) (Q : Finset K) (p q' : K → I → J → ℝ)
    (A a : K → I → ℝ) (B b : K → J → ℝ)
    (r : K → H → ℝ) (Z : H → ℝ) (low : H → Prop) {M U τ : ℝ}
    (hp : ∀ q ∈ Q, ∀ i j, 0 ≤ p q i j)
    (hq' : ∀ q ∈ Q, ∀ i j, 0 ≤ q' q i j)
    (hrow : ∀ q ∈ Q, ∀ i, ∑ j, p q i j = ∑ j, q' q i j)
    (hcol : ∀ q ∈ Q, ∀ j, ∑ i, p q i j = ∑ i, q' q i j)
    (hb : ∀ q ∈ Q, ∀ i, ∑ j, (p q i j - q' q i j) * b q j = 0)
    (ha : ∀ q ∈ Q, ∀ j, ∑ i, (p q i j - q' q i j) * a q i = 0)
    (hsignal : ∀ q ∈ Q, τ ≤ |∑ i, ∑ j, (p q i j - q' q i j) * A q i * B q j|)
    (hres : ∀ q ∈ Q, ∑ i, ∑ j, p q i j * ((A q i - a q i) ^ 2 + (B q j - b q j) ^ 2)
      ≤ ∑ f ∈ F, r q f * Z f)
    (hZ : ∀ f ∈ F, 0 ≤ Z f) (hM : ∑ f ∈ F, Z f ≤ M) (hU : 0 ≤ U)
    (hhigh : ∀ f ∈ F, ¬low f → ∑ q ∈ Q, r q f ≤ U)
    (hlarge : 2 * U * M < (Q.card : ℝ) * τ) :
    ∃ f ∈ F, low f ∧ 0 < Z f ∧ (Q.card : ℝ) * τ < 2 * M * ∑ q ∈ Q, r q f := by
  refine shared hZ hM hU hhigh ?_ hlarge
  intro q hq
  exact (hsignal q hq).trans ((swap_bound (hp q hq) (hq' q hq)
    (hrow q hq) (hcol q hq) (hb q hq) (ha q hq) (A q) (B q)).trans (hres q hq))

end GoldbachCircleToolkit.CouplingReuse
