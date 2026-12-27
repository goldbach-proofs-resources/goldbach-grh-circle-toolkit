/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import GoldbachCircleToolkit.OperatorProductRepairKit

/-! Spectral compression to three directions and cancellation of the initial boundary term. -/
namespace GoldbachCircleToolkit.OperatorProductRepair.Examples
open Finset

theorem threeDemo {I : Type*} (s : Finset I) (lam e : I → ℝ)
    (hs : ∑ i ∈ s, lam i ^ 2 ≤ (3 : ℝ))
    (hl : ∀ i ∈ s, lam i ≤ 1) (he : ∀ i ∈ s, 0 ≤ e i) :
    (s.filter fun i => (9:ℝ)/10 ≤ lam i).card ≤ 3 ∧
    (∑ i ∈ s with lam i < (9:ℝ)/10, e i) ≤ 10 * ∑ i ∈ s, (1 - lam i) * e i := by
  constructor
  · exact SampleRank.rank s lam 3 (by simpa using hs) (by norm_num) (by norm_num)
  · have ht := SampleRank.outside s lam e ((9:ℝ)/10) hl he
    linarith

theorem centered_jumpDemo (g E : ℕ → ℂ) (n : ℕ)
    (h : ∑ j ∈ range (n + 1), g j = 0) :
    (∑ j ∈ range (n + 1), g j * E j) =
      ∑ j ∈ range n, PrimeTelescoping.tail g n (j+1) * (E (j+1) - E j) := by
  have hz : PrimeTelescoping.tail g n 0 = 0 := by
    have he : Ico 0 (n + 1) = range (n + 1) := by ext x; simp
    simpa only [PrimeTelescoping.tail, he] using h
  rw [PrimeTelescoping.sum_by_tails, hz, zero_mul, zero_add]

/-- A sum can use a different annihilating operator for every term.
Check the error of each approximate contraction only on the whole sum. -/
theorem productErrorDemo {I A E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Q R : I → E →ₗ[ℂ] E) (l : List I) (s : Finset A) (w : A → ℂ) (x : A → E)
    (δ : I → ℝ) (hQ : ∀ i y, ‖Q i y‖ ≤ ‖y‖) (hR : ∀ i y, ‖R i y‖ ≤ ‖y‖)
    (hQR : ∀ i j, Function.Commute (Q i) (R j))
    (hRR : ∀ i j, Function.Commute (R i) (R j))
    (hx : ∀ a ∈ s, ∃ i ∈ l, R i (x a) = 0)
    (hδ : ∀ i ∈ l, ‖Q i (∑ a ∈ s, w a • x a) - R i (∑ a ∈ s, w a • x a)‖ ≤ δ i) :
    ‖Telescoping.chain Q l (∑ a ∈ s, w a • x a)‖ ≤ (l.map δ).sum := by
  have hchain (z : E) (m : List I) : Telescoping.chain R m z = FewDefects.chain R m z := by
    induction m with
    | nil => rfl
    | cons i m ih =>
      change R i (Telescoping.chain R m z) = _
      rw [ih, FewDefects.chain, LinearMap.comp_apply]
  have hz := FewDefects.linear R l s w x (fun i _ j _ => hRR i j) hx
  rw [← hchain] at hz
  simpa only [one_pow, one_mul] using Telescoping.annihilated Q R l _ δ (le_refl (1 : ℝ))
    (by simpa only [one_mul] using hQ) (by simpa only [one_mul] using hR) hQR hRR hδ hz

end GoldbachCircleToolkit.OperatorProductRepair.Examples
