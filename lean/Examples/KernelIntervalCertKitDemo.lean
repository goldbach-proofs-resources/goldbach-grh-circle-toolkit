import GoldbachCircleToolkit.KernelIntervalCertKit

/-!
# Examples for `KernelIntervalCertKit`

End-to-end pure-kernel demonstrations exercising each component of
`GoldbachCircleToolkit.KernelIntervalCert`:
  1. `binFoldRangeDemo`: depth-8 binary-tree sum of squares over `Finset.range 200`
     verified purely by `decide` without raising `maxRecDepth`.
  2. `midPowWitnessDemo`: factored 25th-power midpoint witness proving
     `1.060718 ≤ 100 ^ (8 / 625)` while keeping kernel exponents at `25 ≤ 256`.
  3. `sinFastBracketDemo`: two-sided pure-kernel bracket for `Real.sin (Real.pi / 6)`
     using `sinFastLo_spec` and `sinFastHi_spec`.
  4. `pow74BracketDemo`: two-sided pure-kernel bracket for `(1 / 4) ^ (7 / 4)` using
     `pow74Lo_spec` and `pow74Fast_spec`.
  5. `certTree1DSinDemo`: 1D precomputed leaf-only certificate tree verifying
     `|Real.sin (Real.pi * x)| ^ (7 / 4) ≤ 1` and a sharper explicit bound on
     `x ∈ [0, 1 / 4]` via `checkCertTree1D_sound` + `intervalSinHiFast` + `pow74Fast`.
  6. `certTree2DBoxDemo`: 2D precomputed rectangle certificate tree verifying
     `|Real.sin (Real.pi * (x * y))| ≤ 0.72` on `[1 / 2, 1] × [0, 1 / 4]` via
     `checkCertTree2D_sound` + `intervalSinHiFast`.
-/

namespace GoldbachCircleToolkit.KernelIntervalCertDemo

open GoldbachCircleToolkit.KernelIntervalCert

/-- Binary-tree sum of `j ^ 2` for `j ∈ Finset.range 200` evaluated in pure kernel `by decide`. -/
theorem binFoldRangeDemo :
    (∑ j ∈ Finset.range 200, j * j) = 2646700 := by
  rw [← binFold_range_eq_sum (fun j => j * j) 200 8 (by decide)]
  decide

/-- Factored midpoint witness proving `10607180 / 10^7 ≤ 100 ^ (8 / 625)` with exponent `25`. -/
theorem midPowWitnessDemo :
    (10607180 : ℝ) / (S : ℝ) ≤ (100 : ℝ) ^ ((8 : ℝ) / ((25 * 25 : ℕ) : ℝ)) :=
  nat_div_le_rpow_of_mid_pow 100 10607180 43651430 S 25 25 8
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Two-sided pure-kernel bracket on `Real.sin (Real.pi * 1 / 6)` via 128-bin PWL tables. -/
theorem sinFastBracketDemo :
    (4999900 : ℝ) / (S : ℝ) ≤ Real.sin (Real.pi * (1 : ℝ) / (6 : ℝ)) ∧
    Real.sin (Real.pi * (1 : ℝ) / (6 : ℝ)) ≤ (5000200 : ℝ) / (S : ℝ) := by
  have hlo_chk : 4999900 ≤ sinFastLo 1 6 := by decide
  have hhi_chk : sinFastHi 1 6 ≤ 5000200 := by decide
  have hS : (0 : ℝ) < (S : ℝ) := by norm_num [S]
  refine ⟨?_, ?_⟩
  · exact le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hlo_chk) (le_of_lt hS))
      (sinFastLo_spec 1 6 (by decide) (by decide))
  · exact le_trans (sinFastHi_spec 1 6 (by decide))
      (div_le_div_of_nonneg_right (by exact_mod_cast hhi_chk) (le_of_lt hS))

/-- Two-sided pure-kernel bracket on `(1 / 4) ^ (7 / 4)` using `pow74Lo` and `pow74Fast`. -/
theorem pow74BracketDemo :
    (883800 : ℝ) / (S : ℝ) ≤ ((2500000 : ℝ) / (S : ℝ)) ^ ((7 / 4 : ℝ)) ∧
    ((2500000 : ℝ) / (S : ℝ)) ^ ((7 / 4 : ℝ)) ≤ (883950 : ℝ) / (S : ℝ) := by
  have hlo_chk : 883800 ≤ pow74Lo 2500000 := by decide
  have hhi_chk : pow74Fast 2500000 ≤ 883950 := by decide
  have hS : (0 : ℝ) < (S : ℝ) := by norm_num [S]
  refine ⟨?_, ?_⟩
  · exact le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hlo_chk) (le_of_lt hS))
      (pow74Lo_spec 2500000)
  · exact le_trans (pow74Fast_spec 2500000 (by decide))
      (div_le_div_of_nonneg_right (by exact_mod_cast hhi_chk) (le_of_lt hS))

/-- Leaf checker for `|Real.sin (Real.pi * x)| ^ (7 / 4) ≤ 56 / 100` on `[l / N, u / N]`. -/
private def leafSinPow74 (_ : Unit) (l u N : ℕ) : Bool :=
  Nat.ble (pow74Fast (intervalSinHiFast l u N)) 5600000

private def tree1DDemo : CertTree1D Unit :=
  .split (.leaf ()) (.split (.leaf ()) (.leaf ()))

private theorem tree1DDemo_ok :
    checkCertTree1D leafSinPow74 tree1DDemo 0 1 4 = true := by
  decide

/-- 1D certificate tree demo: `|Real.sin (Real.pi * x)| ^ (7 / 4) ≤ 56 / 100` for `x ∈ [0, 1 / 4]`. -/
theorem certTree1DSinDemo (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 4) :
    |Real.sin (Real.pi * x)| ^ ((7 / 4 : ℝ)) ≤ (5600000 : ℝ) / (S : ℝ) := by
  have hS : (0 : ℝ) < (S : ℝ) := by norm_num [S]
  refine checkCertTree1D_sound (P := fun t => |Real.sin (Real.pi * t)| ^ ((7 / 4 : ℝ)) ≤ (5600000 : ℝ) / (S : ℝ))
    leafSinPow74 ?_ tree1DDemo 0 1 4 (by decide) tree1DDemo_ok x
    (by simpa using hx0) (by simpa using hx1)
  intro _ l u N hN hchk t htl htu
  have hble : pow74Fast (intervalSinHiFast l u N) ≤ 5600000 := Nat.ble_eq.mp hchk
  have hsin := abs_sin_pi_le_of_intervalSinHiFast l u N hN htl htu
  have hpow := le_trans (Real.rpow_le_rpow (abs_nonneg _) hsin (by norm_num))
    (pow74Fast_spec (intervalSinHiFast l u N) (intervalSinHiFast_le_S l u N))
  exact le_trans hpow (div_le_div_of_nonneg_right (by exact_mod_cast hble) (le_of_lt hS))

/-- Leaf checker for `|Real.sin (Real.pi * (x * y))| ≤ 72 / 100` on `[x1/Qx, x2/Qx] × [y1/Qy, y2/Qy]`. -/
private def leafSinProd (_ : Unit) (x1 x2 Qx y1 y2 Qy : ℕ) : Bool :=
  Nat.ble (intervalSinHiFast (x1 * y1) (x2 * y2) (Qx * Qy)) 7200000

private def tree2DDemo : CertTree2D Unit :=
  .splitX (.leaf ()) (.splitY (.leaf ()) (.leaf ()))

private theorem tree2DDemo_ok :
    checkCertTree2D leafSinProd tree2DDemo 1 2 2 0 1 4 = true := by
  decide

/-- 2D certificate tree demo: `|Real.sin (Real.pi * (x * y))| ≤ 72 / 100` on `[1/2, 1] × [0, 1/4]`. -/
theorem certTree2DBoxDemo (x y : ℝ) (hx0 : 1 / 2 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 4) :
    |Real.sin (Real.pi * (x * y))| ≤ (7200000 : ℝ) / (S : ℝ) := by
  have hS : (0 : ℝ) < (S : ℝ) := by norm_num [S]
  refine checkCertTree2D_sound (P := fun a b => |Real.sin (Real.pi * (a * b))| ≤ (7200000 : ℝ) / (S : ℝ))
    leafSinProd ?_ tree2DDemo 1 2 2 0 1 4 (by decide) (by decide)
    tree2DDemo_ok x y (by simpa using hx0) (by norm_num; exact hx1) (by simpa using hy0) (by simpa using hy1)
  intro _ x1 x2 Qx y1 y2 Qy hQx hQy hchk a b ha1 ha2 hb1 hb2
  have hble : intervalSinHiFast (x1 * y1) (x2 * y2) (Qx * Qy) ≤ 7200000 := Nat.ble_eq.mp hchk
  have hQxR : (0 : ℝ) < (Qx : ℝ) := Nat.cast_pos.mpr hQx
  have hQyR : (0 : ℝ) < (Qy : ℝ) := Nat.cast_pos.mpr hQy
  have ha0 : 0 ≤ a := le_trans (by positivity) ha1
  have hb0 : 0 ≤ b := le_trans (by positivity) hb1
  have hlo : ((x1 * y1 : ℕ) : ℝ) / ((Qx * Qy : ℕ) : ℝ) ≤ a * b := by
    push_cast
    rw [show (x1 : ℝ) * (y1 : ℝ) / ((Qx : ℝ) * (Qy : ℝ)) = ((x1 : ℝ) / (Qx : ℝ)) * ((y1 : ℝ) / (Qy : ℝ)) by
      field_simp [ne_of_gt hQxR, ne_of_gt hQyR]]
    exact mul_le_mul ha1 hb1 (by positivity) ha0
  have hhi : a * b ≤ ((x2 * y2 : ℕ) : ℝ) / ((Qx * Qy : ℕ) : ℝ) := by
    push_cast
    rw [show (x2 : ℝ) * (y2 : ℝ) / ((Qx : ℝ) * (Qy : ℝ)) = ((x2 : ℝ) / (Qx : ℝ)) * ((y2 : ℝ) / (Qy : ℝ)) by
      field_simp [ne_of_gt hQxR, ne_of_gt hQyR]]
    exact mul_le_mul ha2 hb2 hb0 (by positivity)
  have hsin := abs_sin_pi_le_of_intervalSinHiFast (x1 * y1) (x2 * y2) (Qx * Qy) (Nat.mul_pos hQx hQy) hlo hhi
  exact le_trans hsin (div_le_div_of_nonneg_right (by exact_mod_cast hble) (le_of_lt hS))

end GoldbachCircleToolkit.KernelIntervalCertDemo
