/-
Copyright (c) 2026 yxydw98. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GoldbachCircleToolkit.HadicTaperedSlotKit

open scoped BigOperators
open Real
open GoldbachCircleToolkit.HadicTaperedSlot

namespace GoldbachCircleToolkitExamples

/-- End-to-end demo combining the unconditional `k = 1` contraction impossibility
with the exact equal-allocation fixed-`k` ceiling law (`k ≥ 2`). -/
theorem hadicTaperedK1AndEqualCeilingDemo {k : ℕ} (hk : 2 ≤ k)
    {L E₀ c_crt c_D C A R Lam Jp1 lam1 : ℝ} (J1 : ℕ)
    (hL : 0 < L) (hcrt : 0 < c_crt) (hcD : 0 < c_D) (hC : 0 < C)
    (hA : 0 < A) (hR : 0 < R) (hLam : 0 < Lam) (hJp1 : 0 < Jp1)
    (hlam1 : Real.log 2 ≤ lam1)
    (hbudget : A = c_D * Jp1 * Lam)
    (hCRT : 2 * R * A ≤ c_crt * L)
    (hcontr : C * L ^ (2 * E₀) * (2 * R) * Real.exp (A / R) ≤ Jp1 ^ k) :
    (1 < Real.exp (((J1 : ℝ) + 1) * lam1 / (2 * R)) * Real.sqrt (2 * R / ((J1 : ℝ) + 1))) ∧
    Lam ≤
      ((c_crt / 2) ^ (((k : ℝ) - 1) / (2 * (k : ℝ))) /
        (c_D * (2 * C) ^ ((1 : ℝ) / (k : ℝ)))) *
      (((k : ℝ) + 1) / (2 * Real.exp 1)) ^ (((k : ℝ) + 1) / (2 * (k : ℝ))) *
      L ^ (((k : ℝ) - 1 - 4 * E₀) / (2 * (k : ℝ))) :=
  ⟨(k1_contraction_impossibility hR hlam1 J1).2,
   equal_allocation_fixed_k_ceiling hk hL hcrt hcD hC hA hR hLam hJp1 hbudget hCRT hcontr⟩

/-- End-to-end demo combining the exact unequal-band cofactor bijection (`J_k = 0` permitted),
gcd recovery, and weighted AM-GM slot-product optimality. -/
theorem hadicUnequalCofactorAndAmgmDemo {k : ℕ} (hk : 1 ≤ k)
    (S : Fin k → Finset ℕ)
    (hprime : ∀ r : Fin k, ∀ p ∈ S r, Nat.Prime p)
    (hdisj : ∀ r₁ r₂ : Fin k, r₁ ≠ r₂ → Disjoint (S r₁) (S r₂))
    {d a b : ℕ} (hd : 0 < d) (hcop : Nat.Coprime a b)
    (Jp1 lam : Fin k → ℝ) (hJp1 : ∀ r, 0 < Jp1 r) (hlam : ∀ r, 0 < lam r)
    {A : ℝ} (hbudget : (∑ r : Fin k, Jp1 r * lam r) ≤ A) :
    let c : ℕ := ∏ r : Fin k, ∏ p ∈ S r, p
    let B : Finset ℕ := (Fintype.piFinset S).image (fun f => ∏ r : Fin k, f r)
    (B.image (fun x => c / x)).card = ∏ r : Fin k, (S r).card ∧
    Nat.gcd (d * b) (d * a) = d ∧
    (∏ r : Fin k, Jp1 r) * (∏ r : Fin k, lam r) ≤ (A / (k : ℝ)) ^ k :=
  ⟨(unequal_band_cofactor_card S hprime hdisj).2.2,
   (unequal_band_gcd_eq_dummy hd hcop).1,
   weighted_amgm_slot_product_le hk Jp1 lam hJp1 hlam hbudget⟩

/-- End-to-end demo combining the supercritical finite-`k` `√(L log L)` witness (`J_k = 0`),
the boundary-strip `k`-fold exponent boost, the exact exponent gap identity,
and the two-sided cross-allocation raw-coordinate divisibility counterexample. -/
theorem hadicTaperedPhaseDiagramDemo {s k : ℕ} (hk : 2 ≤ k)
    {E₀ c_crt c_lam α C_small L : ℝ}
    (hcrt : 0 < c_crt) (hclam : 0 < c_lam) (hα : 0 < α) (hL : Real.exp 1 ≤ L)
    (hfeas : 1 + 4 * E₀ < (k : ℝ))
    (hdom : C_small * Real.log L *
        (L ^ (2 * E₀) * (2 * (Real.sqrt (c_crt * α * L * Real.log L / 2) / (α * Real.log L))) *
          L ^ α) ^ ((1 : ℝ) / (s : ℝ)) ≤
      (1 / 2) * Real.sqrt (c_crt * α * L * Real.log L / 2)) :
    let A1 : ℝ := Real.sqrt (c_crt * α * L * Real.log L / 2)
    let R1 : ℝ := A1 / (α * Real.log L)
    let S1 : ℝ := L ^ (2 * E₀) * (2 * R1) * L ^ α
    let Lam1 : ℝ := A1 - C_small * Real.log L * S1 ^ ((1 : ℝ) / (s : ℝ))
    let A2 : ℝ := Real.sqrt (c_crt * L / 2)
    let Jt : ℝ := A2 / ((k : ℝ) * c_lam * Real.log L)
    let Jkp1 : ℝ := L ^ (2 * E₀) * (2 * A2) * Real.exp 1 / Jt ^ (k - 1)
    let Lam2 : ℝ := (A2 / (k : ℝ)) / Jkp1
    ((1 / 2) * Real.sqrt (c_crt * α * L * Real.log L / 2) ≤ Lam1) ∧
    (Lam2 = ((c_crt / 2) ^ (((k : ℝ) - 1) / 2) /
              (2 * Real.exp 1 * (k : ℝ) ^ k * c_lam ^ (k - 1))) *
            (L ^ (((k : ℝ) - 1) / 2 - 2 * E₀) / (Real.log L) ^ (k - 1))) ∧
    (((k : ℝ) - 1 - 4 * E₀) / (2 * (k : ℝ)) < ((k : ℝ) - 1) / 2 - 2 * E₀) ∧
    (∃ (p d a_L b_R a_R : ℕ),
      Nat.Prime p ∧ ¬ p ∣ (d * b_R * a_L) ∧
      ((d * ((a_R : ℤ) - (b_R : ℤ)) : ℤ) : ZMod p) ≠ -((d * b_R * a_L : ℕ) : ZMod p)) :=
  ⟨(supercritical_tapered_sqrt_L_log_L_witness (s := s) hcrt hα hL hdom).2.2,
   (boundary_strip_tapered_boost hk hcrt hclam hL).2.2,
   (tapered_vs_equal_exponent_gap hk hfeas).2,
   twosided_cross_allocation_raw_coord_dvd_failure⟩

end GoldbachCircleToolkitExamples
