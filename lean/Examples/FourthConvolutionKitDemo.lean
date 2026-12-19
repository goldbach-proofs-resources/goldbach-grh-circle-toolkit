import GoldbachCircleToolkit.FourthConvolutionKit

/-!
# Large triple fibres and a signed two-point operator

A common lower bound on the number of representations gives a
cardinality bound for any test set. A second example uses coefficients
of opposite sign to control finite differences on arbitrary domains.
-/

namespace GoldbachCircleToolkit.FourthConvolutionDemo

open Finset FourthConvolution
open scoped Classical

variable {G ι : Type*} [AddCommGroup G]

theorem triple_tail (A : Finset ι) (f : ι → G) (S : Finset G)
    (m : ℝ) (hm : 0 ≤ m)
    (many : ∀ t ∈ S,m ≤ hits (A ×ˢ A ×ˢ A) (fun e => f e.2.1 + f e.2.2 - f e.1) t) :
    S.card * m^4 ≤ energy A f ^ 3 := by
  have h := sum_le_sum (s:=S) fun t ht => pow_le_pow_left₀ hm (many t ht) 4
  rw [sum_const,nsmul_eq_mul] at h
  exact h.trans ((triple_fourth S A f A f A f).trans_eq (by ring))

def step (a : G) (b : Bool) := if b then a else 0

def signs (b : Bool) : ℝ := if b then 1 else -1

theorem signed_difference (a : G) (g : G → ℝ) (T U : Finset G)
    (sub : T ⊆ U) (closed : ∀ t ∈ T,t+a ∈ U) :
    ∑ t ∈ T,(g (t+a) - g t)^4 ≤
      weightedEnergy (univ : Finset Bool) (step a) signs * (∑ x ∈ U,g x ^ 2) ^ 2 := by
  have cover : ∀ b ∈ (univ : Finset Bool),∀ t ∈ T,t+step a b ∈ U := by
    intro b _ t ht
    cases b
    · simpa [step] using sub ht
    · exact closed t ht
  apply le_trans _ (convolution_fourth cover signs g)
  apply sum_le_sum
  intro t _
  simp [convolution,step,signs,sub_eq_add_neg,add_comm]

end GoldbachCircleToolkit.FourthConvolutionDemo
