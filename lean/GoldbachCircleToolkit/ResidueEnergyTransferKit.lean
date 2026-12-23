import Mathlib

/-!
# Energy bounds for a two-sided residue kernel

For coprime positive q and t, combine the row sums of a shifted reciprocal
kernel with a gcd-weighted bound over the entire grid. The weighted estimate
holds for every t, including t larger than q. The summands in energy_le may
take values in any normed additive commutative group.

Adapted by allezgavin with OpenAI Codex from the author's published Defs.lean,
Kernel.lean and Row.lean in CGandGameEngineLearner/goldbach-proofs at
9d4c94c16bc2a1b2fbc3c1570a75d17630c895ba. The logarithmic argument and the
normed-group formulation are new.

Copyright 2026 allezgavin
SPDX-License-Identifier: Apache-2.0
Licensed under the Apache License, Version 2.0 (the ‘License’);
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an ‘AS IS’ BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

noncomputable section
namespace GoldbachCircleToolkit.ResidueEnergyTransferKit
open Finset
open scoped Classical

private theorem step {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (y - x) / y ≤ Real.log y - Real.log x := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at h
  rw [sub_div, div_self hy.ne']
  linarith

/-- Bound a weighted harmonic sum by grouping the points according to a chosen
divisor. Each divisor contributes at most one copy of the same logarithm.
The shift stays in the denominator throughout. -/
theorem divisor_sum_le {α : Type*} (S : Finset α) (D : Finset ℕ) (f d : α → ℕ)
    (N : ℕ) {x : ℝ} (hx : 0 < x) (hf : Set.InjOn f S)
    (hd : ∀ i ∈ S, d i ∈ D)
    (hb : ∀ i ∈ S, 0 < f i ∧ f i ≤ N ∧ d i ∣ f i) :
    (∑ i ∈ S, (d i : ℝ) / (x + f i)) ≤ D.card * Real.log (1 + N / x) := by
  let X (e k : ℕ) := x + (min N (e * k) : ℕ)
  let F (p : ℕ × ℕ) := Real.log (X p.1 (p.2 + 1)) - Real.log (X p.1 p.2)
  let g (i : α) := (d i, f i / d i - 1)
  have he (i) (hi : i ∈ S) : d i * (f i / d i) = f i :=
    Nat.mul_div_cancel' (hb i hi).2.2
  have hp (i) (hi : i ∈ S) : 0 < f i / d i := by
    by_contra! hz
    have e := he i hi
    rw [Nat.eq_zero_of_le_zero hz, mul_zero] at e
    exact (hb i hi).1.ne e
  have hg (i) (hi : i ∈ S) : (g i).1 * ((g i).2 + 1) = f i := by
    simp only [g, Nat.sub_add_cancel (hp i hi), he i hi]
  have inj : Set.InjOn g S := by
    intro i hi j hj hij
    apply hf hi hj
    rw [← hg i hi, ← hg j hj, hij]
  have sub : S.image g ⊆ D ×ˢ range N := by
    intro p h
    obtain ⟨i, hi, rfl⟩ := mem_image.mp h
    have := hp i hi
    have := (Nat.div_le_self (f i) (d i)).trans (hb i hi).2.1
    exact mem_product.mpr ⟨hd i hi, mem_range.mpr (by dsimp [g]; omega)⟩
  have pos (e k) : 0 < X e k := by unfold X; positivity
  calc
    _ ≤ ∑ i ∈ S, F (g i) := by
      refine sum_le_sum fun i hi => ?_
      have hs := step (pos (g i).1 (g i).2) (pos (g i).1 ((g i).2 + 1))
      refine le_trans (le_of_eq ?_) hs
      have h := hg i hi
      rw [Nat.mul_add, Nat.mul_one] at h
      have hl : (g i).1 * (g i).2 ≤ N := by have := (hb i hi).2.1; omega
      simp only [X, hg i hi, min_eq_right (hb i hi).2.1, min_eq_right hl]
      congr 1
      rw [add_sub_add_left_eq_sub, ← Nat.cast_sub (by omega)]
      exact_mod_cast (show d i = f i - (g i).1 * (g i).2 from by
        change (g i).1 = _
        omega)
    _ = ∑ p ∈ S.image g, F p := (sum_image inj).symm
    _ ≤ ∑ p ∈ D ×ˢ range N, F p := by
      refine sum_le_sum_of_subset_of_nonneg sub fun p _ _ => sub_nonneg.mpr ?_
      apply Real.log_le_log (pos _ _)
      unfold X
      gcongr
      omega
    _ ≤ ∑ _e ∈ D, Real.log (1 + N / x) := by
      rw [sum_product]
      refine sum_le_sum fun e _ => ?_
      change (∑ k ∈ range N, (Real.log (X e (k + 1)) - Real.log (X e k))) ≤ _
      rw [sum_range_sub (fun k => Real.log (X e k))]
      have hx0 : X e 0 = x := by simp [X]
      rw [hx0, ← Real.log_div (pos e N).ne' hx.ne']
      apply Real.log_le_log (div_pos (pos _ _) hx)
      unfold X
      rw [add_div, div_self hx.ne']
      exact add_le_add le_rfl (div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (min_le_left _ _)) hx.le)
    _ = _ := by simp


/-- The residue sampled by row a and column h. -/
def residue (q t a h : ℕ) := (a * q + h * t) % (q * t)

/-- Reciprocal weights measured from both ends of the interval. -/
def kernel (q t s : ℕ) : ℝ := ((t : ℝ) + s)⁻¹ + ((t : ℝ) + ((q * t - s : ℕ) : ℝ))⁻¹

/-- The two-sided kernel sampled on the residue grid. -/
def weight (q t a h : ℕ) := kernel q t (residue q t a h)

theorem weight_nonneg (q t a h : ℕ) : 0 ≤ weight q t a h := by
  unfold weight kernel
  positivity

private theorem residue_injOn (q t : ℕ) (hc : t.Coprime q) :
    Set.InjOn (fun i : ℕ × ℕ => residue q t i.1 i.2) ↑(range t ×ˢ Ico 1 q) := by
  rintro ⟨a, h⟩ hi ⟨b, k⟩ hj he
  simp only [mem_coe, mem_product, mem_range, mem_Ico] at hi hj
  have hh : a * q + h * t ≡ b * q + k * t [MOD q * t] := he
  have hx := hh.of_dvd (dvd_mul_left t q)
  have hy := hh.of_dvd (dvd_mul_right q t)
  simp only [Nat.ModEq, Nat.add_mul_mod_self_right] at hx
  rw [Nat.add_comm (a * q), Nat.add_comm (b * q)] at hy
  simp only [Nat.ModEq, Nat.add_mul_mod_self_right] at hy
  exact Prod.ext ((Nat.ModEq.cancel_right_of_coprime hc hx).eq_of_lt_of_lt hi.1 hj.1)
    ((Nat.ModEq.cancel_right_of_coprime hc.symm hy).eq_of_lt_of_lt hi.2.2 hj.2.2)

/-- Gcd-weighted mass, uniform in the second modulus. -/
theorem gcd_mass_le (q t : ℕ) (hq : 2 ≤ q) (ht : 0 < t) (hc : t.Coprime q) :
    (∑ a ∈ range t, ∑ h ∈ Ico 1 q, weight q t a h * (Nat.gcd h q : ℝ)) ≤
    2 * q.divisors.card * Real.log (1 + (q : ℝ)) := by
  let S := range t ×ˢ Ico 1 q
  let f := fun i : ℕ × ℕ => residue q t i.1 i.2
  let d := fun i : ℕ × ℕ => Nat.gcd i.2 q
  have hq0 : 0 < q := by omega
  have hi : Set.InjOn f S := residue_injOn q t hc
  have hd (i) (_ : i ∈ S) : d i ∈ q.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hq0.ne'⟩
  have lt (i) : f i < q * t := Nat.mod_lt _ (Nat.mul_pos hq0 ht)
  have hb (i) (hi' : i ∈ S) : 0 < f i ∧ f i ≤ q * t ∧ d i ∣ f i := by
    have eq : f i ≡ i.2 * t [MOD q] := by
      unfold f residue Nat.ModEq
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_right q t), Nat.add_comm, Nat.add_mul_mod_self_right]
    have he : Nat.gcd (f i) q = d i := eq.gcd_eq.trans (hc.gcd_mul_right_cancel _)
    refine ⟨?_, (lt i).le, he ▸ Nat.gcd_dvd_left (f i) q⟩
    obtain ⟨hp, hl⟩ := mem_Ico.mp (mem_product.mp hi').2
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz] at eq
    have ho : 0 * t ≡ i.2 * t [MOD q] := by simpa using eq
    have := (Nat.ModEq.cancel_right_of_coprime hc.symm ho).eq_of_lt_of_lt hq0 hl
    omega
  have hr : Set.InjOn (fun i => q * t - f i) S := by
    intro i h j k e
    apply hi h k
    change q * t - f i = q * t - f j at e
    have := lt i
    have := lt j
    omega
  have hb' (i) (h : i ∈ S) : 0 < q * t - f i ∧ q * t - f i ≤ q * t ∧ d i ∣ q * t - f i :=
    ⟨Nat.sub_pos_of_lt (lt i), Nat.sub_le _ _,
      Nat.dvd_sub (dvd_mul_of_dvd_left (Nat.gcd_dvd_right i.2 q) t) (hb i h).2.2⟩
  have ht0 : (0 : ℝ) < t := by positivity
  have left := divisor_sum_le S q.divisors f d (q * t) ht0 hi hd hb
  have right := divisor_sum_le S q.divisors _ d (q * t) ht0 hr hd hb'
  have scale : ((q * t : ℕ) : ℝ) / t = q := by rw [Nat.cast_mul, mul_div_cancel_right₀ _ ht0.ne']
  rw [scale] at left right
  rw [← sum_product (f := fun i : ℕ × ℕ => weight q t i.1 i.2 * (Nat.gcd i.2 q : ℝ))]
  simp only [weight, kernel, add_mul, sum_add_distrib, inv_mul_eq_div]
  exact (add_le_add left right).trans_eq (by ring)

private theorem row_half (q t : ℕ) (ht : 0 < t) (s j : ℕ → ℕ)
    (hin : Set.InjOn j ↑(Ico 1 q))
    (hb : ∀ h ∈ Ico 1 q, j h ∈ Icc 1 q ∧ j h * t ≤ t + s h) :
    (∑ h ∈ Ico 1 q, ((t : ℝ) + s h)⁻¹) ≤ (1 + Real.log q) / t := by
  have sub : (Ico 1 q).image j ⊆ Icc 1 q := by
    intro i hi
    obtain ⟨h, hh, rfl⟩ := mem_image.mp hi
    exact (hb h hh).1
  calc
    _ ≤ ∑ h ∈ Ico 1 q, (j h : ℝ)⁻¹ / t := by
      refine sum_le_sum fun h hh => ?_
      have hp : 0 < j h := (mem_Icc.mp (hb h hh).1).1
      have hl : (j h : ℝ) * t ≤ (t : ℝ) + s h := by exact_mod_cast (hb h hh).2
      rw [div_eq_mul_inv, ← mul_inv]
      exact inv_anti₀ (by positivity) hl
    _ = (∑ i ∈ (Ico 1 q).image j, (i : ℝ)⁻¹) / t := by
      rw [sum_image hin, sum_div]
    _ ≤ (∑ i ∈ Icc 1 q, (i : ℝ)⁻¹) / t := by
      exact div_le_div_of_nonneg_right
        (sum_le_sum_of_subset_of_nonneg sub fun i _ _ => by positivity) (by positivity)
    _ ≤ _ := by
      have h := harmonic_le_one_add_log q
      rw [harmonic_eq_sum_Icc, Rat.cast_sum] at h
      simp only [Rat.cast_inv, Rat.cast_natCast] at h
      exact div_le_div_of_nonneg_right h (by positivity)

/-- Every row has small mass, including for moduli with common factors. -/
theorem row_mass_le (q t a : ℕ) (hq : 2 ≤ q) (ht : 0 < t) :
    (∑ h ∈ Ico 1 q, weight q t a h) ≤ 2 * (1 + Real.log q) / t := by
  let r := fun h => residue q t a h / t
  have eq (h) : r h = (a * q / t + h) % q := by
    unfold r residue
    rw [Nat.mul_comm q t, Nat.mod_mul_right_div_self, Nat.add_mul_div_right _ _ ht]
  have lt (h) : r h < q := by
    rw [eq]
    exact Nat.mod_lt _ (by omega)
  have inj : Set.InjOn r ↑(Ico 1 q) := by
    intro h hh k hk he
    rw [eq, eq] at he
    have he' : a * q / t + h ≡ a * q / t + k [MOD q] := he
    exact (Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) he').eq_of_lt_of_lt
      (mem_Ico.mp hh).2 (mem_Ico.mp hk).2
  have h₁ := row_half q t ht (residue q t a) (fun h => r h + 1)
    (fun _ hi _ hj he => inj hi hj (Nat.add_right_cancel he)) (by
      intro h _
      refine ⟨mem_Icc.mpr ⟨Nat.succ_pos _, lt h⟩, ?_⟩
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm, Nat.add_comm]
      exact Nat.add_le_add_left (Nat.mul_div_le _ _) _)
  have h₂ := row_half q t ht (fun h => q * t - residue q t a h) (fun h => q - r h)
    (by
      intro i hi j hj he
      apply inj hi hj
      change q - r i = q - r j at he
      have := lt i
      have := lt j
      omega) (by
      intro h _
      refine ⟨mem_Icc.mpr ⟨Nat.sub_pos_of_lt (lt h), Nat.sub_le _ _⟩, ?_⟩
      have hlt : residue q t a h < t * (r h + 1) := Nat.lt_mul_div_succ _ ht
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm] at hlt
      rw [Nat.sub_mul]
      omega)
  simp only [weight, kernel, sum_add_distrib]
  exact (add_le_add h₁ h₂).trans_eq (by ring)

variable {E : Type*} [NormedAddCommGroup E]

private theorem weighted_sq_le (I : Finset ℕ) (w c : ℕ → ℝ) (z : ℕ → E)
    (hw : ∀ h, 0 ≤ w h) (hz : ∀ h ∈ I, ‖z h‖ ≤ w h * c h) :
    ‖∑ h ∈ I, z h‖ ^ 2 ≤ (∑ h ∈ I, w h) * ∑ h ∈ I, w h * c h ^ 2 := by
  have hs := sum_mul_sq_le_sq_mul_sq I (fun h => Real.sqrt (w h))
    (fun h => Real.sqrt (w h) * c h)
  simp_rw [← mul_assoc, ← sq, mul_pow, Real.sq_sqrt (hw _)] at hs
  exact (pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le I z).trans (sum_le_sum hz)) 2).trans hs

/-- Transfer any pointwise envelope to a bound on the sum of squared row norms.
This form needs no coprimality. -/
theorem energy_le_of_envelope (q t : ℕ) (hq : 2 ≤ q) (ht : 0 < t)
    (z : ℕ → ℕ → E) (c : ℕ → ℕ → ℝ)
    (hz : ∀ a < t, ∀ h ∈ Ico 1 q, ‖z a h‖ ≤ weight q t a h * c a h) :
    (∑ a ∈ range t, ‖∑ h ∈ Ico 1 q, z a h‖ ^ 2) ≤
      2 * (1 + Real.log q) / t * ∑ a ∈ range t, ∑ h ∈ Ico 1 q,
        weight q t a h * c a h ^ 2 := by
  rw [mul_sum]
  refine sum_le_sum fun a ha => ?_
  refine (weighted_sq_le _ _ _ _ (weight_nonneg q t a) (hz a (mem_range.mp ha))).trans ?_
  exact mul_le_mul_of_nonneg_right (row_mass_le q t a hq ht)
    (sum_nonneg fun h _ => mul_nonneg (weight_nonneg q t a h) (sq_nonneg _))

/-- Squared envelopes bounded by a constant times the gcd give logarithmic
loss independent of the number of rows. -/
theorem energy_le (q t : ℕ) (hq : 2 ≤ q) (ht : 0 < t) (hc : t.Coprime q)
    (z : ℕ → ℕ → E) (c : ℕ → ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hz : ∀ a < t, ∀ h ∈ Ico 1 q, ‖z a h‖ ≤ weight q t a h * c a h)
    (hcap : ∀ a < t, ∀ h ∈ Ico 1 q, c a h ^ 2 ≤ C * (Nat.gcd h q : ℝ)) :
    (∑ a ∈ range t, ‖∑ h ∈ Ico 1 q, z a h‖ ^ 2) ≤
      4 * C * q.divisors.card * (1 + Real.log q) * Real.log (1 + (q : ℝ)) / t := by
  have hlog : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  refine (energy_le_of_envelope q t hq ht z c hz).trans ?_
  calc
    _ ≤ 2 * (1 + Real.log q) / t * (C * ∑ a ∈ range t, ∑ h ∈ Ico 1 q,
          weight q t a h * (Nat.gcd h q : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [mul_sum]
      refine sum_le_sum fun a ha => ?_
      rw [mul_sum]
      refine sum_le_sum fun h hh => ?_
      rw [mul_left_comm C]
      exact mul_le_mul_of_nonneg_left (hcap a (mem_range.mp ha) h hh) (weight_nonneg q t a h)
    _ ≤ 2 * (1 + Real.log q) / t * (C * (2 * q.divisors.card * Real.log (1 + (q : ℝ)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (gcd_mass_le q t hq ht hc) hC)
        (by positivity)
    _ = _ := by ring

end GoldbachCircleToolkit.ResidueEnergyTransferKit
end
