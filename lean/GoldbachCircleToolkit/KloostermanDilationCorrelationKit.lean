/-
Copyright (c) 2026 wuyichao71. Released under the Apache 2.0 license.

Dilation correlations of complete Kloosterman sums.

* `sum_kloostermanSum_mul_conj_dilate`: for every modulus `q`, every `n` and every unit `r`,
  `Σ_m S(m,n) · conj S(r m, n) = q · Σ_{y ∈ (ZMod q)ˣ} e(n((r y)⁻¹ - y⁻¹)/q)`.
  At `r = 1` this recovers the exact second moment `kloostermanSum_sq_sum_eq`. After
  `y ↦ y⁻¹` the right side is `q · c_q(n (r⁻¹ - 1))` with `c_q` the Ramanujan sum.
* `sum_units_stdAddChar_mul_inv`: over a prime field a nontrivial additive character sums to `-1`
  over the units (after the substitution `y ↦ y⁻¹`).
* `sum_kloostermanSum_mul_conj_dilate_prime`: for a prime `p`, `n ≠ 0` and `r ≠ 1`,
  `Σ_m S(m,n) · conj S(r m, n) = -p`; distinct dilations are almost orthogonal.

This is the `h = 0` correlation that appears when Cauchy–Schwarz is applied to bilinear forms in
Kloosterman sums `Σ α_m β_n S(a m n, 1)` (the diagonal-shift term of the Pólya–Vinogradov-range
argument). It extends `KloostermanDispersionKit` and uses its `kloostermanSum`, `star_stdAddChar`
and `sum_stdAddChar_mul`.
-/
import Mathlib
import GoldbachCircleToolkit.KloostermanDispersionKit

open Finset

namespace GoldbachCircleToolkit.KloostermanDilationCorrelation

open GoldbachCircleToolkit

/-- Dilation correlation of complete Kloosterman sums, any modulus:
`Σ_m S(m,n) · conj S(r m, n) = q · Σ_{y ∈ (ZMod q)ˣ} e(n((r y)⁻¹ - y⁻¹)/q)`. -/
theorem sum_kloostermanSum_mul_conj_dilate {q : ℕ} [NeZero q] (n : ZMod q) (r : (ZMod q)ˣ) :
    ∑ m : ZMod q, kloostermanSum m n * star (kloostermanSum ((r : ZMod q) * m) n) =
      (q : ℂ) * ∑ y : (ZMod q)ˣ,
        ZMod.stdAddChar (n * ((((r * y)⁻¹ : (ZMod q)ˣ) : ZMod q) - ((y⁻¹ : (ZMod q)ˣ) : ZMod q))) := by
  have hexp : ∀ m : ZMod q, kloostermanSum m n * star (kloostermanSum ((r : ZMod q) * m) n) =
      ∑ x : (ZMod q)ˣ, ∑ y : (ZMod q)ˣ,
        ZMod.stdAddChar (m * ((x : ZMod q) - (r : ZMod q) * (y : ZMod q))) *
          ZMod.stdAddChar (n * (((x⁻¹ : (ZMod q)ˣ) : ZMod q) - ((y⁻¹ : (ZMod q)ˣ) : ZMod q))) := by
    intro m
    unfold kloostermanSum
    rw [star_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [star_stdAddChar, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hx : ∀ x : (ZMod q)ˣ,
      (∑ m : ZMod q, ∑ y : (ZMod q)ˣ,
        ZMod.stdAddChar (m * ((x : ZMod q) - (r : ZMod q) * (y : ZMod q))) *
          ZMod.stdAddChar (n * (((x⁻¹ : (ZMod q)ˣ) : ZMod q) - ((y⁻¹ : (ZMod q)ˣ) : ZMod q)))) =
        (q : ℂ) * ZMod.stdAddChar
          (n * (((x⁻¹ : (ZMod q)ˣ) : ZMod q) - (((r⁻¹ * x)⁻¹ : (ZMod q)ˣ) : ZMod q))) := by
    intro x
    rw [Finset.sum_comm]
    have hinner : ∀ y : (ZMod q)ˣ,
        (∑ m : ZMod q,
          ZMod.stdAddChar (m * ((x : ZMod q) - (r : ZMod q) * (y : ZMod q))) *
            ZMod.stdAddChar (n * (((x⁻¹ : (ZMod q)ˣ) : ZMod q) - ((y⁻¹ : (ZMod q)ˣ) : ZMod q)))) =
          if y = r⁻¹ * x then (q : ℂ) * ZMod.stdAddChar
            (n * (((x⁻¹ : (ZMod q)ˣ) : ZMod q) - ((y⁻¹ : (ZMod q)ˣ) : ZMod q))) else 0 := by
      intro y
      rw [← Finset.sum_mul, sum_stdAddChar_mul]
      by_cases hyx : y = r⁻¹ * x
      · have h0 : (x : ZMod q) - (r : ZMod q) * (y : ZMod q) = 0 := by
          rw [hyx, Units.val_mul, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
            one_mul, sub_self]
        rw [ite_eq_left h0, ite_eq_left hyx]
      · have hsub : (x : ZMod q) - (r : ZMod q) * (y : ZMod q) ≠ 0 := by
          intro h0
          apply hyx
          apply Units.ext
          rw [Units.val_mul, (sub_eq_zero.mp h0), ← mul_assoc, ← Units.val_mul, inv_mul_cancel,
            Units.val_one, one_mul]
        rw [ite_eq_right hsub, ite_eq_right hyx, zero_mul]
    rw [Finset.sum_congr rfl fun y _ => hinner y, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
  rw [Finset.sum_congr rfl fun x _ => hx x, ← Finset.mul_sum]
  refine congrArg (fun z => (q : ℂ) * z) ?_
  refine Finset.sum_bij (fun x _ => r⁻¹ * x) (fun _ _ => Finset.mem_univ _) (by
    intro a _ b _ h; exact mul_left_cancel h) (by
    intro y _; exact ⟨r * y, Finset.mem_univ _, inv_mul_cancel_left r y⟩) ?_
  intro x _
  rw [mul_inv_cancel_left]

/-- Over a field, a nontrivial additive character sums to `-1` over the units. -/
theorem sum_units_stdAddChar_mul_inv {p : ℕ} [Fact p.Prime] (c : ZMod p) (hc : c ≠ 0) :
    ∑ y : (ZMod p)ˣ, ZMod.stdAddChar (c * ((y⁻¹ : (ZMod p)ˣ) : ZMod p)) = -1 := by
  have h1 : ∑ y : (ZMod p)ˣ, ZMod.stdAddChar (c * ((y⁻¹ : (ZMod p)ˣ) : ZMod p))
      = ∑ y : (ZMod p)ˣ, ZMod.stdAddChar (c * (y : ZMod p)) :=
    Fintype.sum_equiv (Equiv.inv _) _ _ (fun _ => rfl)
  have h2 : ∑ y : (ZMod p)ˣ, ZMod.stdAddChar (c * (y : ZMod p))
      = ∑ y ∈ (Finset.univ : Finset (ZMod p)).filter (fun y => y ≠ 0), ZMod.stdAddChar (c * y) := by
    refine Finset.sum_bij (fun y _ => (y : ZMod p)) (fun y _ => by simp [y.ne_zero]) (fun a _ b _ h => Units.ext h)
      (fun y hy => ⟨Units.mk0 y (Finset.mem_filter.mp hy).2, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
  have h3 := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (ZMod p)) (fun y => y ≠ 0)
    (fun y => ZMod.stdAddChar (c * y))
  have h4 : (Finset.univ : Finset (ZMod p)).filter (fun y => ¬ y ≠ 0) = {0} := by ext y; simp
  rw [h4, Finset.sum_singleton, mul_zero, AddChar.map_zero_eq_one, sum_stdAddChar_mul_left,
    ite_eq_right hc] at h3
  rw [h1, h2]
  linear_combination h3

/-- Prime modulus: distinct dilations of Kloosterman sums are almost orthogonal,
`Σ_m S(m,n) · conj S(r m, n) = -q` for `n ≠ 0` and `r ≠ 1`. -/
theorem sum_kloostermanSum_mul_conj_dilate_prime {p : ℕ} [Fact p.Prime] (n : ZMod p) (hn : n ≠ 0)
    (r : (ZMod p)ˣ) (hr : r ≠ 1) :
    ∑ m : ZMod p, kloostermanSum m n * star (kloostermanSum ((r : ZMod p) * m) n) = -(p : ℂ) := by
  rw [sum_kloostermanSum_mul_conj_dilate]
  have hc : n * (((r⁻¹ : (ZMod p)ˣ) : ZMod p) - 1) ≠ 0 := by
    refine mul_ne_zero hn (sub_ne_zero.mpr fun h => hr ?_)
    have : r⁻¹ = 1 := Units.ext (h.trans Units.val_one.symm)
    exact inv_eq_one.mp this
  have hterm : ∀ y : (ZMod p)ˣ,
      ZMod.stdAddChar (n * ((((r * y)⁻¹ : (ZMod p)ˣ) : ZMod p) - ((y⁻¹ : (ZMod p)ˣ) : ZMod p)))
        = ZMod.stdAddChar (n * (((r⁻¹ : (ZMod p)ˣ) : ZMod p) - 1) * ((y⁻¹ : (ZMod p)ˣ) : ZMod p)) := by
    intro y
    congr 1
    rw [mul_inv_rev, Units.val_mul]
    ring
  rw [Finset.sum_congr rfl fun y _ => hterm y, sum_units_stdAddChar_mul_inv _ hc]
  ring

end GoldbachCircleToolkit.KloostermanDilationCorrelation
