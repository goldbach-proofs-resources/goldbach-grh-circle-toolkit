/-
Adapted from Geo.lean by @allezgavin at CGandGameEngineLearner/goldbach-proofs
commit 3a1f66270f028db4390d82f0a9c4fd6b3b027c93.
This version treats arbitrary finite families with point-dependent support.
It tracks two independent tail coefficients, with different scaling for each,
and allows arbitrary summable geometric profiles.

Copyright 2026 allezgavin

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import Mathlib

/-!
# Tail estimates for weighted sums over varying index sets

The input is a counting estimate of the form `A/t² + B/√t` on each active
slice. Choose a positive scale `b i` and a nonnegative allocation `a i`.
When the weight is at most `a i * (b i)²`, the threshold `t / (b i)²`
costs at most `a i * t`. Counting all exceptional slices keeps the two
coefficients separate. Neither independence nor positivity of the summands
is assumed.
-/

noncomputable section
namespace GoldbachCircleToolkit.MixedTailSumKit
open Finset Real
open scoped Classical

variable {α ι : Type*}

/-- The number of samples on which a real-valued signal exceeds a threshold. -/
def above (s : Finset α) (f : α → ℝ) (t : ℝ) : ℝ :=
  ((s.filter fun x => t < f x).card : ℝ)

/-- A weighted sum is large only if at least one active slice exceeds its
allocated threshold. The bound depends on the union of the active sets. -/
theorem weighted_tail [DecidableEq ι] (s : Finset α) (u : α → Finset ι) (f : ι → α → ℝ)
    (A B a b c : ι → ℝ) {W t : ℝ} (ht : 0 < t)
    (hb : ∀ i, 0 < b i)
    (hc : ∀ i, 0 ≤ c i ∧ c i ≤ a i * b i ^ 2)
    (budget : ∀ x ∈ s, ∑ i ∈ u x, a i ≤ W)
    (tail : ∀ i, ∀ y : ℝ, 0 < y →
      above (s.filter fun x => i ∈ u x) (f i) y ≤ A i / y ^ 2 + B i / √y) :
    above s (fun x => ∑ i ∈ u x, c i * f i x) (W * t) ≤
      (∑ i ∈ s.biUnion u, A i * b i ^ 4) / t ^ 2 +
      (∑ i ∈ s.biUnion u, B i * b i) / √t := by
  let E (i : ι) := (s.filter fun x => i ∈ u x).filter fun x => t / b i ^ 2 < f i x
  have cover : s.filter (fun x => W * t < ∑ i ∈ u x, c i * f i x) ⊆
      (s.biUnion u).biUnion E := by
    intro x hx
    obtain ⟨hs, hlarge⟩ := mem_filter.mp hx
    by_contra hout
    apply hlarge.not_ge
    calc
      _ ≤ ∑ i ∈ u x, a i * t := by
        refine sum_le_sum fun i hi => ?_
        have hsmall : f i x ≤ t / b i ^ 2 := le_of_not_gt fun h =>
          hout (mem_biUnion.mpr ⟨i, mem_biUnion.mpr ⟨x, hs, hi⟩,
            mem_filter.mpr ⟨mem_filter.mpr ⟨hs, hi⟩, h⟩⟩)
        have hpos := hb i
        calc
          _ ≤ c i * (t / b i ^ 2) := mul_le_mul_of_nonneg_left hsmall (hc i).1
          _ ≤ a i * b i ^ 2 * (t / b i ^ 2) :=
            mul_le_mul_of_nonneg_right (hc i).2 (by positivity)
          _ = _ := by field_simp
      _ ≤ W * t := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (budget x hs) ht.le
  have cnt := (card_le_card cover).trans card_biUnion_le
  apply le_trans (b := ∑ i ∈ s.biUnion u, ((E i).card : ℝ))
  · unfold above
    exact_mod_cast cnt
  rw [sum_div, sum_div, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hpos := hb i
  refine (tail i (t / b i ^ 2) (by positivity)).trans_eq ?_
  rw [Real.sqrt_div ht.le, Real.sqrt_sq hpos.le, div_pow, div_div_eq_mul_div,
    div_div_eq_mul_div]
  ring

/-- Geometric damping gives a uniform estimate even if there is no
common truncation index. Each of the two coefficient series can be
summed independently. -/
theorem geometric_tail (s : Finset α) (u : α → Finset ℕ) (f : ℕ → α → ℝ)
    (A B : ℕ → ℝ) {q ρ t P Q : ℝ} (ht : 0 < t) (hq : 0 < q) (hq' : q < 1)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ q ^ 3)
    (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i)
    (hP : HasSum (fun i => A i * (q ^ 4) ^ i) P)
    (hQ : HasSum (fun i => B i * q ^ i) Q)
    (tail : ∀ i, ∀ y : ℝ, 0 < y →
      above (s.filter fun x => i ∈ u x) (f i) y ≤ A i / y ^ 2 + B i / √y) :
    above s (fun x => ∑ i ∈ u x, ρ ^ i * f i x) t ≤
      P / ((1 - q) * t) ^ 2 + Q / √((1 - q) * t) := by
  have hx : 0 < 1 - q := sub_pos.mpr hq'
  have budget (x : α) (_ : x ∈ s) : ∑ i ∈ u x, q ^ i ≤ (1 - q)⁻¹ :=
    ((hasSum_geometric_of_lt_one hq.le hq').summable.sum_le_tsum _
      fun _ _ => by positivity).trans_eq (hasSum_geometric_of_lt_one hq.le hq').tsum_eq
  have hc (i : ℕ) : 0 ≤ ρ ^ i ∧ ρ ^ i ≤ q ^ i * (q ^ i) ^ 2 := by
    refine ⟨by positivity, (pow_le_pow_left₀ hρ hρ' i).trans_eq ?_⟩
    rw [← pow_mul, mul_comm 3, pow_mul]
    ring
  have h := weighted_tail s u f A B (fun i => q ^ i) (fun i => q ^ i)
    (fun i => ρ ^ i) (mul_pos hx ht) (fun _ => by positivity) hc budget tail
  rw [← mul_assoc, inv_mul_cancel₀ hx.ne', one_mul] at h
  refine h.trans (add_le_add (div_le_div_of_nonneg_right ?_ (by positivity))
    (div_le_div_of_nonneg_right ?_ (by positivity)))
  · refine le_trans (b := ∑ i ∈ s.biUnion u, A i * (q ^ 4) ^ i) ?_
      ((hP.summable.sum_le_tsum _ fun i _ => mul_nonneg (hA i) (by positivity)).trans_eq hP.tsum_eq)
    exact le_of_eq (sum_congr rfl fun i _ => by rw [← pow_mul, mul_comm i, pow_mul])
  · exact (hQ.summable.sum_le_tsum _ fun i _ => mul_nonneg (hB i) (by positivity)).trans_eq hQ.tsum_eq

/-- Polynomial losses at each level are allowed. This form gives a single
constant independent of the sample set, the supports and the signals. -/
theorem polynomial_tail {q ρ : ℝ} (d : ℕ) (hq : 0 < q) (hq' : q < 1)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ q ^ 3) :
    ∃ K : ℝ, 0 < K ∧ ∀ (s : Finset α) (u : α → Finset ℕ) (f : ℕ → α → ℝ)
      (A B : ℝ), 0 ≤ A → 0 ≤ B →
      (∀ i, ∀ y : ℝ, 0 < y →
        above (s.filter fun x => i ∈ u x) (f i) y ≤
          ((i : ℝ) + 1) ^ d * (A / y ^ 2 + B / √y)) →
      ∀ t : ℝ, 0 < t → above s (fun x => ∑ i ∈ u x, ρ ^ i * f i x) t ≤
        K * (A / t ^ 2 + B / √t) := by
  have poly {z : ℝ} (hz : 0 < z) (hz' : z < 1) :
      Summable (fun i : ℕ => ((i : ℝ) + 1) ^ d * z ^ i) := by
    have h := summable_pow_mul_geometric_of_norm_lt_one d
      (show ‖z‖ < 1 by rwa [Real.norm_eq_abs, abs_of_pos hz])
    have h' := (summable_nat_add_iff 1).mpr h
    refine (h'.div_const z).congr ?_
    intro i
    push_cast
    rw [pow_succ]
    field_simp
  have hx : 0 < 1 - q := sub_pos.mpr hq'
  let M (z : ℝ) := ∑' i : ℕ, ((i : ℝ) + 1) ^ d * z ^ i
  have nonnegM (z : ℝ) (hz : 0 < z) : 0 ≤ M z :=
    tsum_nonneg fun _ => by positivity
  let C := M (q ^ 4) / (1 - q) ^ 2
  let D := M q / √(1 - q)
  have hC : 0 ≤ C := div_nonneg (nonnegM _ (by positivity)) (by positivity)
  have hD : 0 ≤ D := div_nonneg (nonnegM _ hq) (by positivity)
  refine ⟨1 + C + D, by positivity, ?_⟩
  intro s u f A B hA hB tail t ht
  have coeff {z : ℝ} (hz : 0 < z) (hz' : z < 1) (a : ℝ) :
      HasSum (fun i : ℕ => (a * ((i : ℝ) + 1) ^ d) * z ^ i) (a * M z) := by
    simp_rw [mul_assoc]
    exact (poly hz hz').hasSum.mul_left a
  refine (geometric_tail s u f (fun i => A * ((i : ℝ) + 1) ^ d)
    (fun i => B * ((i : ℝ) + 1) ^ d) ht hq hq' hρ hρ'
    (fun _ => by positivity) (fun _ => by positivity)
    (coeff (by positivity) (pow_lt_one₀ hq.le hq' (by decide)) A) (coeff hq hq' B) ?_).trans ?_
  · intro i y hy
    exact (tail i y hy).trans_eq (by ring)
  · change A * M (q ^ 4) / _ + B * M q / _ ≤ _
    rw [Real.sqrt_mul hx.le, mul_pow, mul_add]
    apply add_le_add
    · apply le_trans (b := C * (A / t ^ 2))
      · exact le_of_eq (by unfold C; rw [div_mul_eq_div_div]; ring)
      · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · apply le_trans (b := D * (B / √t))
      · exact le_of_eq (by unfold D; ring)
      · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end GoldbachCircleToolkit.MixedTailSumKit
end
