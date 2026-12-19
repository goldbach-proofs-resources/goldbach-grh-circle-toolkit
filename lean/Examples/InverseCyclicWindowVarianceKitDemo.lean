/-
Copyright (c) 2026 Moskaunia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GoldbachCircleToolkit.InverseCyclicWindowVarianceKit

open Finset
open GoldbachCircleToolkit.InverseCyclicWindow

namespace GoldbachCircleToolkitExamples

/-- The cyclic remainder identity: a shifted residue returns the anchor or its lift. -/
theorem cyclicWindowRemainderDemo {n a y : ℕ} (ha : a < n) (hy : y < n) :
    (a + n - y) % n + y = a ∨ (a + n - y) % n + y = a + n :=
  cyc_res ha hy

/-- A single cyclic window of length `H` hits exactly `H` positions. -/
theorem cyclicWindowCardDemo {n a H : ℕ} (ha : a < n) (hh : H ≤ n) :
    ((range n).filter (fun y => (a + n - y) % n < H)).card = H :=
  cyc_one ha hh

/-- Two cyclic windows of length `H` (with `2 * H ≤ n`) overlap in
    `H - min (Nat.dist a b) (n - Nat.dist a b)` positions. -/
theorem cyclicWindowPairDemo {n a b H : ℕ} (ha : a < n) (hb : b < n) (hh : 2 * H ≤ n) :
    ((range n).filter (fun y =>
      (a + n - y) % n < H ∧ (b + n - y) % n < H)).card =
      H - min (Nat.dist a b) (n - Nat.dist a b) :=
  cyc_pair ha hb hh

/-- The exact cyclic-window variance identity and the weighted aggregation bound,
    with arbitrary window families indexed by `Fin r`. -/
theorem inverseCyclicWindowVarianceDemo :
    ∀ n H r : ℕ, 0 < n → 2 * H ≤ n →
    ∀ A : Fin r → Finset ℕ, (∀ i, A i ⊆ Finset.range n) →
    ∀ w M : Fin r → ℝ, (∀ i, 0 < w i) →
    let B := fun (i : Fin r) (y : ℕ) =>
      (((A i).filter fun a => (a + n - y) % n < H).card : ℝ)
    let μ := fun i => (H : ℝ) * (A i).card / n
    let V := fun i => (∑ a ∈ A i, ∑ b ∈ A i,
      ((H - min (Nat.dist a b) (n - Nat.dist a b) : ℕ) : ℝ)) - (n : ℝ) * (μ i) ^ 2
    (∀ i, (∑ y ∈ Finset.range n, (B i y - μ i) ^ 2) = V i) ∧
    (∑ y ∈ Finset.range n, (∑ i, |B i y - M i|) ^ 2) ≤
      (∑ i, w i) * ∑ i, (V i + n * (μ i - M i) ^ 2) / w i :=
  inverseCyclicWindowVariance

end GoldbachCircleToolkitExamples
