import Mathlib

/-!
# Logarithmically weighted inverse-square tails

A finite tail `∑ k ∈ Icc N M, log (x * (k + 2)) / (k + 1) ^ 2` is at most `6 * log (x * (N + 1)) / (N + 1)`:
an expression at its left end point only, so the bound does not grow with `M`.  The summand is
dominated by twice the drop of the discrete antiderivative `t ↦ (log (x * t) + 2) / t`, which
telescopes, and `2 * (y + 2) ≤ 6 * y` once `1 ≤ y = log (x * (N + 1))`, which holds when
`2 ≤ x` and `1 ≤ N`.  A weight that is at most `K` times the logarithm gets the same bound
scaled by `K`.

Theorems at a free scale `x`: `log_tail_summand_nonneg`, `log_tail_step_of_one_le`,
`log_tail_Icc_le_of_two_le`, `weighted_log_tail_Icc_le_of_two_le` and, for an arbitrary finite
set of indices at least `N`, `log_tail_le_of_subset_of_two_le`,
`weighted_log_tail_le_of_subset_of_two_le`.

Theorems at the upstream scale `2 * q` with `1 ≤ q`: `log_tail_step`, `log_tail_Icc_le`,
`weighted_log_tail_Icc_le` (the upstream statements) and the half-open forms `log_tail_Ico_le`,
`weighted_log_tail_Ico_le`, `log_tail_Ioc_le`, `weighted_log_tail_Ioc_le`, which need no
ordering of the end points.

Attribution.  Adapted from the repository goldbach-proofs (CGandGameEngineLearner), commit
`1e0dc60e`, Apache-2.0: file `lean/Conjectures/Goldbach/GrhProgressionError.lean`, lines
2490 to 2588, where `log_tail_step` (there private), `log_tail_Icc_le` and
`weighted_log_tail_Icc_le` carry the statements and proofs adapted here.  That file carries no
licence or author line for these lemmas; the attribution card
`docs/attribution.d/LogWeightedTailKit.md` reproduces the notices of the files that repeat them.

Relation to `GoldbachCircleToolkit.Red2Tools.inv_sq_sum_Icc_le_inv_pred`: that theorem bounds
the unweighted sum `∑ q ∈ Icc a b, 1 / q ^ 2` by `1 / (a - 1)`.  It does not cover the
logarithmically weighted summand of this module, and no statement here is a case of it.
-/

open scoped BigOperators

namespace GoldbachCircleToolkit.LogWeightedTail

/-- `log 4 ≥ 1`: the input that turns the additive constant of the antiderivative into a
multiplicative one. -/
private theorem one_le_log_four : (1 : ℝ) ≤ Real.log 4 := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := calc
    _ = 1 - (2 : ℝ)⁻¹ := by norm_num
    _ ≤ _ := Real.one_sub_inv_le_log_of_pos (by norm_num)
  have hlog4 : Real.log 4 = Real.log 2 + Real.log 2 := by
    convert Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0) using 1
    norm_num
  linarith only [hlog2, hlog4]

/-- The summand of the tail is nonnegative: for `x ≥ 1` and `k ≥ 1` the logarithm is taken at an
argument of at least `3`. -/
theorem log_tail_summand_nonneg {x : ℝ} (hx : 1 ≤ x) (k : ℕ) (hk : 1 ≤ k) :
    0 ≤ Real.log (x * ((k : ℝ) + 2)) / ((k : ℝ) + 1) ^ 2 := by
  have hkr : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  exact div_nonneg (Real.log_nonneg (one_le_mul_of_one_le_of_one_le hx (by linarith)))
    (sq_nonneg _)

/-- One step of the telescoping, at a free scale: for `x ≥ 1` and `j ≥ 1` the summand
`log (x * (j + 1)) / j ^ 2` is at most twice the drop of `t ↦ (log (x * t) + 2) / t` between
`j` and `j + 1`. -/
theorem log_tail_step_of_one_le {x j : ℝ} (hx : 1 ≤ x) (hj : 1 ≤ j) :
    Real.log (x * (j + 1)) / j ^ 2 ≤
      2 * ((Real.log (x * j) + 2) / j - (Real.log (x * (j + 1)) + 2) / (j + 1)) := by
  have hx₀ : 0 < x := by linarith
  have hj₀ : 0 < j := by linarith
  have hNext₀ : 0 < j + 1 := by linarith
  let L := Real.log (x * j)
  let Lnext := Real.log (x * (j + 1))
  have hJump : Lnext - L ≤ 1 / j := by
    have hRatio : (x * (j + 1)) / (x * j) = (j + 1) / j := by
      field_simp [hx₀.ne', hj₀.ne']
    dsimp [L, Lnext]
    rw [← Real.log_div (by positivity) (by positivity), hRatio]
    calc
      _ ≤ (j + 1) / j - 1 := Real.log_le_sub_one_of_pos (div_pos hNext₀ hj₀)
      _ = _ := by field_simp [hj₀.ne']; ring
  have hJumpOne : Lnext - L ≤ 1 := hJump.trans ((div_le_one hj₀).mpr hj)
  have hScaledJump : (Lnext - L) * j ≤ 1 := (le_div_iff₀ hj₀).mp hJump
  have hNumerator : Lnext ≤ (L + 2) * (j + 1) - j * (Lnext + 2) := by
    nlinarith only [hJumpOne, hScaledJump]
  have hDrop : Lnext / (j * (j + 1)) ≤ (L + 2) / j - (Lnext + 2) / (j + 1) := calc
    _ ≤ ((L + 2) * (j + 1) - j * (Lnext + 2)) / (j * (j + 1)) :=
      div_le_div_of_nonneg_right hNumerator (mul_pos hj₀ hNext₀).le
    _ = _ := (div_sub_div (L + 2) (Lnext + 2) hj₀.ne' hNext₀.ne').symm
  have hNextLog : 0 ≤ Lnext := Real.log_nonneg
    (one_le_mul_of_one_le_of_one_le (by linarith only [hx]) (by linarith only [hj]))
  have hDen : j * (j + 1) ≤ 2 * j ^ 2 := calc
    _ ≤ j * (2 * j) := mul_le_mul_of_nonneg_left (by linarith only [hj]) hj₀.le
    _ = _ := by ring
  change Lnext / j ^ 2 ≤ 2 * ((L + 2) / j - (Lnext + 2) / (j + 1))
  calc
    _ = (2 * Lnext) / (2 * j ^ 2) := by field_simp [hj₀.ne']
    _ ≤ (2 * Lnext) / (j * (j + 1)) :=
      div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hNextLog) (mul_pos hj₀ hNext₀) hDen
    _ = 2 * (Lnext / (j * (j + 1))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hDrop (by norm_num)

/-- Tail bound at a free scale: for `2 ≤ x`, `1 ≤ N` and `N ≤ M`, the sum of
`log (x * (k + 2)) / (k + 1) ^ 2` over `k ∈ Icc N M` is at most `6 * log (x * (N + 1)) / (N + 1)`,
whatever `M` is. -/
theorem log_tail_Icc_le_of_two_le {x : ℝ} (hx : 2 ≤ x) (N M : ℕ) (hN : 1 ≤ N) (hNM : N ≤ M) :
    (∑ k ∈ Finset.Icc N M, Real.log (x * ((k : ℝ) + 2)) / ((k : ℝ) + 1) ^ 2) ≤
      6 * Real.log (x * ((N : ℝ) + 1)) / ((N : ℝ) + 1) := by
  let F (k : ℕ) := (Real.log (x * ((k : ℝ) + 1)) + 2) / ((k : ℝ) + 1)
  have hstep (k : ℕ) : Real.log (x * ((k : ℝ) + 2)) / ((k : ℝ) + 1) ^ 2 ≤
      2 * (F k - F (k + 1)) := by
    have hj : (1 : ℝ) ≤ (k : ℝ) + 1 := by
      linarith only [(by positivity : (0 : ℝ) ≤ (k : ℝ))]
    simpa only [F, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using
      log_tail_step_of_one_le (x := x) (j := (k : ℝ) + 1) (by linarith) hj
  have hTel : (∑ k ∈ Finset.Icc N M, (F k - F (k + 1))) = F N - F (M + 1) := by
    simpa only [neg_sub_neg] using Finset.sum_Icc_sub hNM (fun k ↦ -F k)
  have hFend : 0 ≤ F (M + 1) := by
    have hDen : (1 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) + 1 := by
      linarith only [(by positivity : (0 : ℝ) ≤ ((M + 1 : ℕ) : ℝ))]
    have hLog : 0 ≤ Real.log (x * (((M + 1 : ℕ) : ℝ) + 1)) := Real.log_nonneg
      (one_le_mul_of_one_le_of_one_le (by linarith only [hx]) hDen)
    dsimp [F]
    exact div_nonneg (add_nonneg hLog (by norm_num)) (by positivity)
  have hDenN : (2 : ℝ) ≤ (N : ℝ) + 1 := by
    have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith only [hNR]
  have hArgN : (4 : ℝ) ≤ x * ((N : ℝ) + 1) := calc
    _ = 2 * 2 := by norm_num
    _ ≤ _ := mul_le_mul hx hDenN (by norm_num) (by linarith only [hx])
  have hLogN : 1 ≤ Real.log (x * ((N : ℝ) + 1)) :=
    one_le_log_four.trans (Real.log_le_log (by norm_num) hArgN)
  calc
    _ ≤ ∑ k ∈ Finset.Icc N M, 2 * (F k - F (k + 1)) := Finset.sum_le_sum fun k _ ↦ hstep k
    _ = 2 * (F N - F (M + 1)) := by rw [← Finset.mul_sum, hTel]
    _ ≤ 2 * F N := mul_le_mul_of_nonneg_left (sub_le_self _ hFend) (by norm_num)
    _ = (2 * (Real.log (x * ((N : ℝ) + 1)) + 2)) / ((N : ℝ) + 1) := by
      dsimp [F]
      ring
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [hLogN]) (by positivity)

/-- Weighted tail bound at a free scale: for `2 ≤ x` and `0 ≤ K`, if every weight `w k` with
`k ∈ Icc N M` is at most `K * log (x * (k + 2))`, then `∑ k ∈ Icc N M, w k / (k + 1) ^ 2` is at
most `6 * K * log (x * (N + 1)) / (N + 1)`. -/
theorem weighted_log_tail_Icc_le_of_two_le {x K : ℝ} (hx : 2 ≤ x) (hK : 0 ≤ K)
    (N M : ℕ) (hN : 1 ≤ N) (hNM : N ≤ M) (w : ℕ → ℝ)
    (hw : ∀ k ∈ Finset.Icc N M, w k ≤ K * Real.log (x * ((k : ℝ) + 2))) :
    (∑ k ∈ Finset.Icc N M, w k / ((k : ℝ) + 1) ^ 2) ≤
      6 * K * Real.log (x * ((N : ℝ) + 1)) / ((N : ℝ) + 1) := by
  calc
    _ ≤ ∑ k ∈ Finset.Icc N M, (K * Real.log (x * ((k : ℝ) + 2))) / ((k : ℝ) + 1) ^ 2 :=
      Finset.sum_le_sum fun k hk ↦ div_le_div_of_nonneg_right (hw k hk) (sq_nonneg _)
    _ = K * (∑ k ∈ Finset.Icc N M, Real.log (x * ((k : ℝ) + 2)) / ((k : ℝ) + 1) ^ 2) := by
      rw [Finset.mul_sum]
      simp only [mul_div_assoc]
    _ ≤ K * (6 * Real.log (x * ((N : ℝ) + 1)) / ((N : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left (log_tail_Icc_le_of_two_le hx N M hN hNM) hK
    _ = _ := by ring

/-- Tail bound over an arbitrary finite set: for `2 ≤ x` and `1 ≤ N`, if every element of `s` is
at least `N`, the sum of `log (x * (k + 2)) / (k + 1) ^ 2` over `k ∈ s` is at most
`6 * log (x * (N + 1)) / (N + 1)`.  The set `s` may be empty and needs no upper end point.
For the same kind of index set, `GoldbachCircleToolkit.EulerProductSecondOrder.sum_one_div_sq_le_one`
bounds the unweighted sum `∑ n ∈ s, (1 / n) ^ 2` by `1`; it has no logarithmic weight. -/
theorem log_tail_le_of_subset_of_two_le {x : ℝ} (hx : 2 ≤ x) (N : ℕ) (hN : 1 ≤ N)
    (s : Finset ℕ) (hs : ∀ k ∈ s, N ≤ k) :
    (∑ k ∈ s, Real.log (x * ((k : ℝ) + 2)) / ((k : ℝ) + 1) ^ 2) ≤
      6 * Real.log (x * ((N : ℝ) + 1)) / ((N : ℝ) + 1) := by
  have hsub : s ⊆ Finset.Icc N (max (s.sup id) N) := by
    intro k hk
    refine Finset.mem_Icc.mpr ⟨hs k hk, ?_⟩
    exact (Finset.le_sup (f := id) hk).trans (le_max_left _ _)
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun k hk _ => log_tail_summand_nonneg (by linarith) k (hN.trans (Finset.mem_Icc.mp hk).1))).trans
    (log_tail_Icc_le_of_two_le hx N (max (s.sup id) N) hN (le_max_right _ _))

/-- Weighted tail bound over an arbitrary finite set of indices at least `N`: if every weight
`w k` with `k ∈ s` is at most `K * log (x * (k + 2))`, then `∑ k ∈ s, w k / (k + 1) ^ 2` is at
most `6 * K * log (x * (N + 1)) / (N + 1)`. -/
theorem weighted_log_tail_le_of_subset_of_two_le {x K : ℝ} (hx : 2 ≤ x) (hK : 0 ≤ K)
    (N : ℕ) (hN : 1 ≤ N) (s : Finset ℕ) (hs : ∀ k ∈ s, N ≤ k) (w : ℕ → ℝ)
    (hw : ∀ k ∈ s, w k ≤ K * Real.log (x * ((k : ℝ) + 2))) :
    (∑ k ∈ s, w k / ((k : ℝ) + 1) ^ 2) ≤
      6 * K * Real.log (x * ((N : ℝ) + 1)) / ((N : ℝ) + 1) := by
  calc
    _ ≤ ∑ k ∈ s, (K * Real.log (x * ((k : ℝ) + 2))) / ((k : ℝ) + 1) ^ 2 :=
      Finset.sum_le_sum fun k hk ↦ div_le_div_of_nonneg_right (hw k hk) (sq_nonneg _)
    _ = K * ∑ k ∈ s, Real.log (x * ((k : ℝ) + 2)) / ((k : ℝ) + 1) ^ 2 := by
      rw [Finset.mul_sum]
      simp only [mul_div_assoc]
    _ ≤ K * (6 * Real.log (x * ((N : ℝ) + 1)) / ((N : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left (log_tail_le_of_subset_of_two_le hx N hN s hs) hK
    _ = _ := by ring

/-- Upstream statement `log_tail_step`: the one-step bound at the scale `2 * q` with `1 ≤ q`.
Upstream keeps it private; it is public here so that a proof can rewrite with it directly. -/
theorem log_tail_step {q j : ℝ} (hq : 1 ≤ q) (hj : 1 ≤ j) :
    Real.log (2 * q * (j + 1)) / j ^ 2 ≤
      2 * ((Real.log (2 * q * j) + 2) / j - (Real.log (2 * q * (j + 1)) + 2) / (j + 1)) :=
  log_tail_step_of_one_le (x := 2 * q) (by linarith) hj

/-- Upstream statement `log_tail_Icc_le`: for `1 ≤ q`, `1 ≤ N` and `N ≤ M`, the sum of
`log (2 * q * (k + 2)) / (k + 1) ^ 2` over `k ∈ Icc N M` is at most
`6 * log (2 * q * (N + 1)) / (N + 1)`, whatever `M` is.

The unweighted analogue on main is `GoldbachCircleToolkit.Red2Tools.inv_sq_sum_Icc_le_inv_pred`,
which bounds `∑ q ∈ Icc a b, 1 / q ^ 2` by `1 / (a - 1)`.  That theorem carries no logarithmic
weight and does not cover this sum; for the unweighted sum it is sharper than the bound here. -/
theorem log_tail_Icc_le {q : ℝ} (hq : 1 ≤ q) (N M : ℕ) (hN : 1 ≤ N) (hNM : N ≤ M) :
    (∑ k ∈ Finset.Icc N M, Real.log (2 * q * ((k : ℝ) + 2)) / ((k : ℝ) + 1) ^ 2) ≤
      6 * Real.log (2 * q * ((N : ℝ) + 1)) / ((N : ℝ) + 1) :=
  log_tail_Icc_le_of_two_le (x := 2 * q) (by linarith) N M hN hNM

/-- Upstream statement `weighted_log_tail_Icc_le`: if `0 ≤ K` and every weight `w k` with
`k ∈ Icc N M` is at most `K * log (2 * q * (k + 2))`, then `∑ k ∈ Icc N M, w k / (k + 1) ^ 2` is
at most `6 * K * log (2 * q * (N + 1)) / (N + 1)`.  Its unweighted part is `log_tail_Icc_le`, so
the remark there on `GoldbachCircleToolkit.Red2Tools.inv_sq_sum_Icc_le_inv_pred` applies. -/
theorem weighted_log_tail_Icc_le {q K : ℝ} (hq : 1 ≤ q) (hK : 0 ≤ K)
    (N M : ℕ) (hN : 1 ≤ N) (hNM : N ≤ M) (w : ℕ → ℝ)
    (hw : ∀ k ∈ Finset.Icc N M, w k ≤ K * Real.log (2 * q * ((k : ℝ) + 2))) :
    (∑ k ∈ Finset.Icc N M, w k / ((k : ℝ) + 1) ^ 2) ≤
      6 * K * Real.log (2 * q * ((N : ℝ) + 1)) / ((N : ℝ) + 1) :=
  weighted_log_tail_Icc_le_of_two_le (x := 2 * q) (by linarith) hK N M hN hNM w hw

/-- Right-open form of `log_tail_Icc_le`: the same bound for the sum over `Ico N M`.  No ordering
of `N` and `M` is needed, since an empty sum is `0` and the bound is nonnegative. -/
theorem log_tail_Ico_le {q : ℝ} (hq : 1 ≤ q) (N M : ℕ) (hN : 1 ≤ N) :
    (∑ k ∈ Finset.Ico N M, Real.log (2 * q * ((k : ℝ) + 2)) / ((k : ℝ) + 1) ^ 2) ≤
      6 * Real.log (2 * q * ((N : ℝ) + 1)) / ((N : ℝ) + 1) :=
  log_tail_le_of_subset_of_two_le (x := 2 * q) (by linarith) N hN (Finset.Ico N M)
    (fun k hk => (Finset.mem_Ico.mp hk).1)

/-- Weighted right-open form of `weighted_log_tail_Icc_le`, with no ordering of `N` and `M`
needed. -/
theorem weighted_log_tail_Ico_le {q K : ℝ} (hq : 1 ≤ q) (hK : 0 ≤ K) (N M : ℕ) (hN : 1 ≤ N)
    (w : ℕ → ℝ) (hw : ∀ k ∈ Finset.Ico N M, w k ≤ K * Real.log (2 * q * ((k : ℝ) + 2))) :
    (∑ k ∈ Finset.Ico N M, w k / ((k : ℝ) + 1) ^ 2) ≤
      6 * K * Real.log (2 * q * ((N : ℝ) + 1)) / ((N : ℝ) + 1) :=
  weighted_log_tail_le_of_subset_of_two_le (x := 2 * q) (by linarith) hK N hN (Finset.Ico N M)
    (fun k hk => (Finset.mem_Ico.mp hk).1) w hw

/-- Left-open form: `Ioc N M` starts at `N + 1`, so the sum of `log (2 * q * (k + 2)) / (k + 1) ^ 2`
over `k ∈ Ioc N M` is at most `6 * log (2 * q * (N + 2)) / (N + 2)`, whatever `N` and `M` are. -/
theorem log_tail_Ioc_le {q : ℝ} (hq : 1 ≤ q) (N M : ℕ) :
    (∑ k ∈ Finset.Ioc N M, Real.log (2 * q * ((k : ℝ) + 2)) / ((k : ℝ) + 1) ^ 2) ≤
      6 * Real.log (2 * q * ((N : ℝ) + 2)) / ((N : ℝ) + 2) := by
  have h := log_tail_le_of_subset_of_two_le (x := 2 * q) (by linarith) (N + 1) (by omega)
    (Finset.Ioc N M) (fun k hk => (Finset.mem_Ioc.mp hk).1)
  simpa only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using h

/-- Weighted left-open form: if every weight `w k` with `k ∈ Ioc N M` is at most
`K * log (2 * q * (k + 2))`, then `∑ k ∈ Ioc N M, w k / (k + 1) ^ 2` is at most
`6 * K * log (2 * q * (N + 2)) / (N + 2)`, whatever `N` and `M` are. -/
theorem weighted_log_tail_Ioc_le {q K : ℝ} (hq : 1 ≤ q) (hK : 0 ≤ K) (N M : ℕ)
    (w : ℕ → ℝ) (hw : ∀ k ∈ Finset.Ioc N M, w k ≤ K * Real.log (2 * q * ((k : ℝ) + 2))) :
    (∑ k ∈ Finset.Ioc N M, w k / ((k : ℝ) + 1) ^ 2) ≤
      6 * K * Real.log (2 * q * ((N : ℝ) + 2)) / ((N : ℝ) + 2) := by
  have h := weighted_log_tail_le_of_subset_of_two_le (x := 2 * q) (by linarith) hK (N + 1)
    (by omega) (Finset.Ioc N M) (fun k hk => (Finset.mem_Ioc.mp hk).1) w hw
  simpa only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using h

end GoldbachCircleToolkit.LogWeightedTail
