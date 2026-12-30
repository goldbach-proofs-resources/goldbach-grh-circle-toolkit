import GoldbachCircleToolkit.PerturbedLargeSieveKit

/-!
# Planar samples with repeated centres

Use the sup metric in the plane. At radius one, a displacement of at
most two and centre spacing three give at most four nearby centre keys.
Each key has at most five representations. Offset images at distance
at least two within one row cost only one, even at equality.

Original example by dhw1225 with OpenAI Codex (GPT-6), Apache-2.0.
-/

open Finset
open GoldbachCircleToolkit.PerturbedLargeSieve
namespace GoldbachCircleToolkit.Examples

/-- All geometric hypotheses concern centres or a single row of offsets.
No separation between offsets belonging to different rows is assumed. -/
theorem perturbedLargeSieveDemo {α β δ κ : Type*} [DecidableEq κ]
    (v : Finset α) (n : Finset β) (d : Finset δ) (key : α × β → κ)
    (center : κ → Fin 2 → ℝ) (point : α × β → δ → Fin 2 → ℝ)
    (F : (Fin 2 → ℝ) → ℂ) (b : β → ℂ) {B : ℝ}
    (hmove : ∀ i ∈ v ×ˢ n, ∀ u ∈ d, dist (point i u) (center (key i)) ≤ 2)
    (hkeys : (↑((v ×ˢ n).image key) : Set κ).Pairwise
      (fun c e => 3 ≤ dist (center c) (center e)))
    (hrep : ∀ c ∈ (v ×ˢ n).image key, ((v ×ˢ n).filter fun i => key i = c).card ≤ 5)
    (hrow : ∀ i ∈ v ×ˢ n, (d : Set δ).Pairwise
      (fun u w => 2 ≤ dist (point i u) (point i w)))
    (hB : ∀ t : Finset (Fin 2 → ℝ),
      (t : Set (Fin 2 → ℝ)).Pairwise (fun x y => 1 ≤ dist x y) →
      ∑ y ∈ t, ‖F y‖ ^ 2 ≤ B) :
    ∑ a ∈ v, ∑ u ∈ d, ‖∑ j ∈ n, b j * F (point (a, j) u)‖ ^ 2 ≤
      (∑ j ∈ n, ‖b j‖ ^ 2) * (20 * B) := by
  have hj (x : Fin 2 → ℝ) :
      (((v ×ˢ n).image key).filter fun c => dist x (center c) < 1 + 2).card ≤ 4 := by
    have h := count_sup_ball _ center (by norm_num : (0 : ℝ) < 3) hkeys (1 + 2) x
    norm_num at h ⊢
    exact h
  have hk (i) (hi : i ∈ v ×ˢ n) (x : Fin 2 → ℝ) :
      (d.filter fun u => dist x (point i u) < 1).card ≤ 1 :=
    count_le_one_of_separated d (point i) (by simpa using hrow i hi) x
  have h := bilinear_perturbed_energy v n d key center point F b
    (by norm_num : (0 : ℝ) < 1) hmove hj hrep hk (fun t _ ht => hB t ht)
  norm_num at h
  exact h

end GoldbachCircleToolkit.Examples
