/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import GoldbachCircleToolkit.SubsetExchangeRecoveryKit

/-! Joint recovery for a finite family after diagonalization. -/
namespace GoldbachCircleToolkit.SubsetExchangeRecovery.Examples
open Finset

theorem simultaneousDemo {I K A : Type*} [DecidableEq K]
    (s : Finset I) (b : Finset K) (t : Finset A)
    (e : I → ℝ) (x : I → K → ℝ) (S : A → Finset K) (w : A → ℝ)
    {B θ : ℝ} (he : ∀ i ∈ s, 0 ≤ e i) (hD : 0 < ∑ i ∈ s, e i)
    (hx : ∀ i ∈ s, ∀ k ∈ b, 0 < x i k ∧ x i k ≤ 1)
    (hb : ∑ i ∈ s, (∏ k ∈ b, (x i k)⁻¹) * e i ≤ B)
    (hS : ∀ a ∈ t, S a ⊆ b) (hw : ∀ a ∈ t, 0 ≤ w a)
    (hw1 : ∑ a ∈ t, w a = 1) (ht : 0 ≤ θ)
    (hm : ∀ k ∈ b, ∑ a ∈ t with k ∈ S a, w a ≤ θ) :
    (∑ i ∈ s, e i) * (B / ∑ i ∈ s, e i) ^ (-θ) ≤
      ∑ i ∈ s, e i * (∑ a ∈ t, w a * ∏ k ∈ S a, x i k) ∧
    (∑ k ∈ b, ∑ i ∈ s, e i * (1 - x i k)) ≤
      (∑ i ∈ s, e i) * Real.log (B / ∑ i ∈ s, e i) := by
  refine ⟨?_, LogExchange.product_loss s e he hD b x hx hb⟩
  let τ (i : I) := ∏ k ∈ b, (x i k)⁻¹
  have hτ (i) (hi : i ∈ s) : 0 < τ i :=
    prod_pos fun k hk => inv_pos.mpr (hx i hi k hk).1
  have hcost : ∑ i ∈ s, e i * τ i ≤ B := by
    refine le_trans (sum_le_sum fun i _ => ?_) hb
    exact (mul_comm (e i) (τ i)).le
  refine PowerRecovery.recover_of_exp_le s e τ he hτ rfl hD hcost _ ht ?_
  intro i hi
  unfold τ
  rw [Real.log_prod (fun k hk => (inv_pos.mpr (hx i hi k hk).1).ne')]
  simp only [Real.log_inv, sum_neg_distrib, neg_mul_neg]
  exact SubsetExchange.subset_exchange b t S w (x i) hS hw hw1 (hx i hi) hm

end GoldbachCircleToolkit.SubsetExchangeRecovery.Examples
