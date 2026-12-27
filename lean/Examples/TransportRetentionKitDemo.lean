/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import GoldbachCircleToolkit.TransportRetentionKit

namespace GoldbachCircleToolkit.TransportRetention

open Finset

/-- With exact marginals, signal strictly above the deletion cost certifies a
positive real pairing, even when the deleted pairs depend on the edge. -/
theorem positivePairingDemo {I V : Type*} [Fintype I] [Fintype V]
    (p : I → I → ℝ) (z : I → V → ℂ) (w : I → I → V → V → ℝ)
    (t : I → ℝ) {D : ℝ} (hD : 0 ≤ D)
    (hp : ∀ i j, 0 ≤ p i j) (hi : ∀ i, (∑ j, p i j) + (∑ j, p j i) ≤ 1)
    (hw : ∀ i j a b, 0 ≤ w i j a b) (hs : ∀ i j a b, w i j a b = w i j b a)
    (hd : ∀ i j a, ∑ b, w i j a b ≤ D)
    (hdiv : ∀ i, (∑ j, p i j) - (∑ j, p j i) = t i)
    (h : (∑ i, ∑ j, p i j) * (D * (2 * ∑ a, ∑ i, ‖z i a‖ ^ 2)) <
      ‖∑ i, t i • (∑ a, z i a)‖ ^ 2) :
    0 < ∑ i, ∑ j, p i j * kept (w i j) (fun a => z i a - z j a) := by
  have hz (i : I) : ‖∑ a, z i a‖ ≤ ∑ j, ‖∑ a, z j a‖ :=
    single_le_sum (f := fun j => ‖∑ a, z j a‖) (fun j _ => norm_nonneg _) (mem_univ i)
  have hsig := retained_signal p z w t (fun _ => 0) hD
    (norm_nonneg (∑ i, t i • (∑ a, z i a))) hp hi hw hs hd
    (fun i => by simpa using hdiv i) hz (by simp)
  have hm : 0 ≤ ∑ i, ∑ j, p i j := sum_nonneg fun i _ => sum_nonneg fun j _ => hp i j
  by_contra! hn
  exact (not_lt_of_ge (hsig.trans (mul_le_mul_of_nonneg_left
    (add_le_of_nonpos_left hn) hm))) h

end GoldbachCircleToolkit.TransportRetention
