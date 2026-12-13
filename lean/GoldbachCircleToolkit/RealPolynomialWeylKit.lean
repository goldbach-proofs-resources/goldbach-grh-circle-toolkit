import GoldbachCircleToolkit.WeylDifferencingHuaKit

/-!
# Weyl's inequality for real polynomials

The interval length, divisor bound and numerical constants are those of
`weyl_minor_arc_clean_bound`. Only the coefficient of degree `k` needs a
rational approximation. All lower coefficients are arbitrary real numbers.
-/

open Finset Polynomial
open scoped Classical

noncomputable section

namespace GoldbachCircleToolkit

/-- The right-hand side of the monic clean Weyl inequality. -/
def weylRealBudget (k L T q : ℕ) : ℝ :=
  let F := k.factorial
  let R := F * L ^ (k - 1)
  (2 : ℝ) ^ (2 ^ (k - 1) : ℕ) * F * (T : ℝ) ^ (k - 2) *
    (L : ℝ) ^ (2 ^ (k - 1) : ℕ) *
    (((k - 1 : ℕ) : ℝ) / L + 2 * (1 + Real.log R) / q +
      56 * Real.log (1 + 2 * (q : ℝ)) / L +
      (2 + 28 * Real.log (1 + 2 * (q : ℝ))) * q / (F * (L : ℝ) ^ k))

private abbrev CoeffCircle := AddCircle (1 : ℝ)

private def torusSum {k : ℕ} (S : Finset ℤ) (a : CoeffCircle) (c : Fin k → CoeffCircle) : ℂ :=
  ∑ x ∈ S, (AddCircle.toCircle (x ^ k • a + ∑ i, x ^ i.val • c i) : ℂ)

private theorem continuous_lower {k : ℕ} (S : Finset ℤ) (a : CoeffCircle) :
    Continuous (fun c : Fin k → CoeffCircle => torusSum S a c) := by
  unfold torusSum
  apply continuous_finsetSum
  intro x _
  apply continuous_subtype_val.comp
  apply AddCircle.continuous_toCircle.comp
  fun_prop

private theorem continuous_top {k : ℕ} (S : Finset ℤ) (c : Fin k → CoeffCircle) :
    Continuous (fun a : ℝ => torusSum S (a : CoeffCircle) c) := by
  unfold torusSum
  apply continuous_finsetSum
  intro x _
  apply continuous_subtype_val.comp
  apply AddCircle.continuous_toCircle.comp
  fun_prop

private def monicWithLower {k : ℕ} (c : Fin k → ℤ) : Polynomial ℤ :=
  X ^ k + ∑ i, C (c i) * X ^ i.val

private theorem degree_monicWithLower {k : ℕ} (c : Fin k → ℤ) :
    (monicWithLower c).natDegree = k ∧ (monicWithLower c).Monic := by
  have h : (∑ i, C (c i) * X ^ i.val : Polynomial ℤ).degree < (X ^ k : Polynomial ℤ).degree := by
    rw [degree_X_pow]
    apply (Polynomial.degree_sum_le _ _).trans_lt
    apply (Finset.sup_lt_iff (WithBot.bot_lt_coe k)).mpr
    intro i _
    exact (degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.mpr i.isLt)
  constructor
  · rw [monicWithLower, natDegree_add_eq_left_of_degree_lt h, natDegree_X_pow]
  · exact (monic_X_pow k).add_of_left h

private theorem torusSum_integer {k : ℕ} (a : ℝ) (c : Fin k → ℤ) (lo hi : ℤ) :
    torusSum (Icc lo hi) (a : CoeffCircle) (fun i => c i • (a : CoeffCircle)) =
      weylSum (monicWithLower c) lo hi a := by
  unfold torusSum weylSum
  apply sum_congr rfl
  intro x _
  have h : x ^ k • (a : CoeffCircle) + ∑ i, x ^ i.val • (c i • (a : CoeffCircle)) =
      (((((monicWithLower c).eval x : ℤ) : ℝ) * a : ℝ) : CoeffCircle) := by
    simp only [monicWithLower, eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C]
    rw [← zsmul_eq_mul, AddCircle.coe_zsmul]
    simp only [add_zsmul, Finset.sum_smul, smul_smul]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [mul_comm]
  rw [h, AddCircle.toCircle_apply_mk, Circle.coe_exp, phase]
  congr 1
  push_cast
  ring

private theorem torus_bound_irrational {k L T q : ℕ} {r lo hi : ℤ} {a : ℝ}
    (hk : 2 ≤ k) (hL : 1 ≤ L) (hlen : (Icc lo hi).card ≤ L)
    (hq : 1 ≤ q) (hcop : r.natAbs.Coprime q) (happrox : |a - (r : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (hT : 1 ≤ T) (hdiv : ∀ m : ℕ, 1 ≤ m → m ≤ L ^ (k - 1) → m.divisors.card ≤ T)
    (ha : Irrational a) (c : Fin k → CoeffCircle) :
    ‖torusSum (Icc lo hi) (a : CoeffCircle) c‖ ^ (2 ^ (k - 1) : ℕ) ≤ weylRealBudget k L T q := by
  have dense : DenseRange (fun t : ℤ => t • (a : CoeffCircle)) :=
    AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa using ha)
  have productDense : DenseRange (fun t : Fin k → ℤ => fun i => t i • (a : CoeffCircle)) :=
    DenseRange.piMap (fun _ => dense)
  have closed : IsClosed {z : Fin k → CoeffCircle |
      ‖torusSum (Icc lo hi) (a : CoeffCircle) z‖ ^ (2 ^ (k - 1) : ℕ) ≤ weylRealBudget k L T q} :=
    isClosed_le ((continuous_lower _ _).norm.pow _) continuous_const
  refine productDense.induction_on c closed ?_
  intro t
  rw [torusSum_integer]
  obtain ⟨hdeg, hmon⟩ := degree_monicWithLower t
  have h := weyl_minor_arc_clean_bound (monicWithLower t) (hdeg.symm ▸ hk) hL hlen hq hcop
    happrox T hT (by simpa [hdeg] using hdiv)
  simpa only [hdeg, hmon.leadingCoeff, Int.natAbs_one, one_mul, weylRealBudget] using h

private theorem torus_bound {k L T q : ℕ} {r lo hi : ℤ} {a : ℝ}
    (hk : 2 ≤ k) (hL : 1 ≤ L) (hlen : (Icc lo hi).card ≤ L)
    (hq : 1 ≤ q) (hcop : r.natAbs.Coprime q) (happrox : |a - (r : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (hT : 1 ≤ T) (hdiv : ∀ m : ℕ, 1 ≤ m → m ≤ L ^ (k - 1) → m.divisors.card ≤ T)
    (c : Fin k → CoeffCircle) :
    ‖torusSum (Icc lo hi) (a : CoeffCircle) c‖ ^ (2 ^ (k - 1) : ℕ) ≤ weylRealBudget k L T q := by
  let u : ℝ := (r : ℝ) / q
  let v : ℝ := 1 / (q : ℝ) ^ 2
  have hq' : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hv : 0 < v := by dsimp [v]; positivity
  let admissible := {b : ℝ | ‖torusSum (Icc lo hi) (b : CoeffCircle) c‖ ^ (2 ^ (k - 1) : ℕ) ≤
    weylRealBudget k L T q}
  have closed : IsClosed admissible :=
    isClosed_le ((continuous_top _ _).norm.pow _) continuous_const
  have inside : Set.Ioo (u - v) (u + v) ∩ {b : ℝ | Irrational b} ⊆ admissible := by
    rintro b ⟨⟨hb₁, hb₂⟩, hb⟩
    apply torus_bound_irrational hk hL hlen hq hcop _ hT hdiv hb
    change |b - u| ≤ v
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have dense := dense_irrational.open_subset_closure_inter (isOpen_Ioo (α := ℝ) (a := u-v) (b := u+v))
  have endpoints := closure_minimal (dense.trans (closure_minimal inside closed)) closed
  rw [closure_Ioo (by linarith : u - v ≠ u + v)] at endpoints
  apply endpoints
  change |a - u| ≤ v at happrox
  obtain ⟨hl, hr⟩ := abs_le.mp happrox
  exact ⟨by linarith, by linarith⟩

private theorem polynomial_torusSum {k : ℕ} (P : Polynomial ℝ) (hdeg : P.natDegree ≤ k) (S : Finset ℤ) :
    ∑ x ∈ S, phase (P.eval (x : ℝ)) =
      torusSum S (P.coeff k : CoeffCircle) (fun i : Fin k => (P.coeff i : CoeffCircle)) := by
  unfold torusSum
  apply sum_congr rfl
  intro x _
  have smul_pow (a : ℝ) (j : ℕ) : ((a * (x : ℝ) ^ j : ℝ) : CoeffCircle) = x ^ j • (a : CoeffCircle) := by
    rw [← AddCircle.coe_zsmul, zsmul_eq_mul, Int.cast_pow, mul_comm]
  have sum_mk : ((∑ i : Fin k, P.coeff i * (x : ℝ) ^ i.val : ℝ) : CoeffCircle) =
      ∑ i : Fin k, ((P.coeff i * (x : ℝ) ^ i.val : ℝ) : CoeffCircle) :=
    map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) _ _
  have h : ((P.eval (x : ℝ) : ℝ) : CoeffCircle) =
      x ^ k • (P.coeff k : CoeffCircle) + ∑ i : Fin k, x ^ i.val • (P.coeff i : CoeffCircle) := by
    rw [Polynomial.eval_eq_sum_range' (n := k+1) (by omega) _, sum_range_succ,
      ← Fin.sum_univ_eq_sum_range, AddCircle.coe_add, sum_mk, smul_pow]
    simp_rw [smul_pow]
    exact add_comm _ _
  rw [← h, AddCircle.toCircle_apply_mk, Circle.coe_exp, phase]
  congr 1
  push_cast
  ring

/-- Weyl's inequality on an integer interval for a polynomial with arbitrary real
coefficients. The approximation of the degree-`k` coefficient may lie at either
endpoint of the closed interval of radius `1 / q²`. -/
theorem weyl_sum_real_polynomial_bound {k L T q : ℕ} {r lo hi : ℤ}
    (P : Polynomial ℝ) (hdeg : P.natDegree ≤ k)
    (hk : 2 ≤ k) (hL : 1 ≤ L) (hlen : (Icc lo hi).card ≤ L)
    (hq : 1 ≤ q) (hcop : r.natAbs.Coprime q) (happrox : |P.coeff k - (r : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (hT : 1 ≤ T) (hdiv : ∀ m : ℕ, 1 ≤ m → m ≤ L ^ (k - 1) → m.divisors.card ≤ T) :
    ‖∑ x ∈ Icc lo hi, phase (P.eval (x : ℝ))‖ ^ (2 ^ (k - 1) : ℕ) ≤ weylRealBudget k L T q := by
  rw [polynomial_torusSum P hdeg]
  exact torus_bound hk hL hlen hq hcop happrox hT hdiv _

end GoldbachCircleToolkit
