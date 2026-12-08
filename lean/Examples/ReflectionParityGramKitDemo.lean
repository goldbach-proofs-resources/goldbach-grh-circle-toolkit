/-
Copyright (c) 2026 yxydw98. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GoldbachCircleToolkit.ReflectionParityGramKit

open scoped BigOperators
open GoldbachCircleToolkit.ReflectionParityGram

namespace GoldbachCircleToolkitExamples

/-- End-to-end demo combining the reflection energy barrier, mollified residual identity,
and 3-layer rough parity extraction. -/
theorem reflectionParityGramBarrierDemo (N : ℕ) (w wV wPerp : ℕ → ℝ)
    (hsplit : ∀ n ∈ Finset.Ico 1 N, w n = wV n + wPerp n)
    (horth : stdInner N wV wPerp = 0)
    (hrefl_orth : reflInner N wV wPerp = 0)
    (hcap : l2Sq N w - reflInner N wV wV < l2Sq N wV) :
    0 < reflInner N w w ∧
      reflInner N w w =
        reflInner N wV wV + 2 * reflInner N wV (fun n => w n - wV n) +
        reflInner N (fun n => w n - wV n) (fun n => w n - wV n) :=
  ⟨reflection_positivity_of_energy_capture N w wV wPerp hsplit horth hrefl_orth hcap,
   mollified_residual_identity N w wV⟩

/-- End-to-end demo of the Buchstab k=1 extraction and 3-layer (`z^4 ≥ N`) parity bridge. -/
theorem reflectionParityGramBuchstabDemo (N z : ℕ) (hN : 4 ≤ N) (h4 : N ≤ z ^ 4)
    (hmargin :
      (∑ p ∈ ((Finset.range N).filter Nat.Prime).filter (fun p => 1 < N - p ∧ z < (N - p).minFac),
        (-1 : ℤ) ^ ArithmeticFunction.cardFactors (N - p)) <
      ((((Finset.range N).filter Nat.Prime).filter (fun p => 1 < N - p ∧ z < (N - p).minFac)).card : ℤ) -
      2 * (((((Finset.range N).filter Nat.Prime).filter (fun p => 1 < N - p ∧ z < (N - p).minFac)).filter
        (fun p => ArithmeticFunction.cardFactors (N - p) = 3)).card : ℤ)) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N) ∧
    ((((Finset.range N).filter Nat.Prime).filter (fun p => Nat.sqrt N < N - p ∧ z < (N - p).minFac)).card =
      ((((Finset.range N).filter Nat.Prime).filter (fun p => Nat.sqrt N < N - p ∧ z < (N - p).minFac)).filter
        (fun p => (N - p).Prime)).card +
      ∑ q ∈ (Finset.Icc (z + 1) (Nat.sqrt N)).filter Nat.Prime,
        ((((Finset.range N).filter Nat.Prime).filter (fun p => Nat.sqrt N < N - p ∧ z < (N - p).minFac)).filter
          (fun p => (N - p).minFac = q)).card) :=
  ⟨(rough_three_layer_parity_bridge N z h4).2.2 hmargin,
   (buchstab_k1_goldbach_extraction N z hN).1⟩

/-- End-to-end demo of the post-Cauchy-Schwarz Gram bound and diagonal / off-diagonal split. -/
theorem reflectionParityGramPostCsDemo (N : ℕ)
    (M_box K_box A_set Q_box : Finset ℕ)
    (hA_pos : ∀ a ∈ A_set, 0 < a)
    (hQ_pos : ∀ q ∈ Q_box, 0 < q)
    (hQ_cov : ∀ m ∈ M_box, ∀ n ∈ K_box, ∀ a ∈ A_set,
      m * n < N → a ∣ N - m * n → (N - m * n) / a ∈ Q_box)
    (ν β c : ℕ → ℝ) :
    let Ga : ℕ → ℕ → ℝ := fun a q =>
      ∑ n ∈ K_box, β n * ∑ m ∈ M_box.filter (fun m => m * n + a * q = N), ν m
    (∑ m ∈ M_box, ∑ n ∈ K_box, ν m * β n *
        ∑ a ∈ A_set.filter (fun a => m * n < N ∧ a ∣ N - m * n), c ((N - m * n) / a)) ^ 2 ≤
      (∑ q ∈ Q_box, (c q) ^ 2) *
        ((∑ a ∈ A_set, ∑ q ∈ Q_box, (Ga a q) ^ 2) +
         (∑ a ∈ A_set, ∑ b ∈ A_set.filter (fun b => b ≠ a), ∑ q ∈ Q_box, Ga a q * Ga b q)) := by
  intro Ga
  have hcs := bilinear_multiplier_post_cs_gram_bound N M_box K_box A_set Q_box
    hA_pos hQ_pos hQ_cov ν β c
  have hsplit := post_cs_gram_diag_off_split Q_box A_set Ga
  have hswap : ∀ q ∈ Q_box,
      (∑ n ∈ K_box, β n * ∑ a ∈ A_set, ∑ m ∈ M_box.filter (fun m => m * n + a * q = N), ν m) =
      ∑ a ∈ A_set, Ga a q := by
    intro q _
    calc ∑ n ∈ K_box, β n * ∑ a ∈ A_set, ∑ m ∈ M_box.filter (fun m => m * n + a * q = N), ν m
        = ∑ n ∈ K_box, ∑ a ∈ A_set,
            β n * ∑ m ∈ M_box.filter (fun m => m * n + a * q = N), ν m :=
          Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
      _ = ∑ a ∈ A_set, Ga a q := Finset.sum_comm
  have hsq :
      (∑ q ∈ Q_box, (∑ n ∈ K_box, β n *
        ∑ a ∈ A_set, ∑ m ∈ M_box.filter (fun m => m * n + a * q = N), ν m) ^ 2) =
      ∑ q ∈ Q_box, (∑ a ∈ A_set, Ga a q) ^ 2 :=
    Finset.sum_congr rfl fun q hq => by rw [hswap q hq]
  dsimp only at hcs
  rw [hsq, hsplit] at hcs
  exact hcs

end GoldbachCircleToolkitExamples
