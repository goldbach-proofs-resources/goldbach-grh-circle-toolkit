/-
Copyright (c) 2026 ftxj. Released under Apache-2.0.

For a nonincreasing error w controlled by the drops of a potential v,
(n + 1) w(n) ≤ v(0) - v(n + 1). A common bound on v(0) lets us pick
one truncation depth before taking a limit in another parameter.
-/
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

open Filter
open scoped Topology
namespace GoldbachCircleToolkit.MonotoneErrorKit

variable {w v : ℕ → ℝ}

/-- At depth n, only indices 0,...,n for w and 0,...,n+1 for v are used. -/
theorem finite_bound (n : ℕ)
    (dec : ∀ i < n, w (i+1) ≤ w i)
    (step : ∀ i ≤ n, w i + v (i+1) ≤ v i) :
    ((n:ℝ)+1)*w n + v (n+1) ≤ v 0 := by
  induction n with
  | zero => simpa using step 0 le_rfl
  | succ n ih =>
    have prev := ih (fun i hi => dec i (Nat.lt_succ_of_lt hi))
      (fun i hi => step i (Nat.le_succ_of_le hi))
    have nn : 0 ≤ (n:ℝ)+1 := add_nonneg (Nat.cast_nonneg _) zero_le_one
    have less := mul_le_mul_of_nonneg_left (dec n (Nat.lt_succ_self n)) nn
    rw [Nat.cast_succ]
    linarith [step (n+1) le_rfl]

/-- The nonnegative error w is nonincreasing, and each step spends at least w i from v. -/
structure ErrorBound (w v : ℕ → ℝ) : Prop where
  nonneg : ∀ n, 0 ≤ w n
  potential : ∀ n, 0 ≤ v n
  dec : ∀ i, w (i+1) ≤ w i
  step : ∀ i, w i + v (i+1) ≤ v i

/-- Bound the current error by the initial budget divided by n + 1. -/
theorem error_bound (h : ErrorBound w v) (n : ℕ) :
    ((n:ℝ)+1)*w n ≤ v 0 := by
  have b := finite_bound (w:=w) (v:=v) n (fun i _ => h.dec i) (fun i _ => h.step i)
  linarith [h.potential (n+1)]

/-- One depth works simultaneously for all sequences with a common initial bound. -/
theorem uniform_depth (B : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ m : ℕ, ∀ n ≥ m, ∀ w v : ℕ → ℝ, ErrorBound w v → v 0 ≤ B → w n < ε := by
  obtain ⟨m,hm⟩ := exists_nat_gt (B/ε)
  refine ⟨m,fun n hn w v h cap => ?_⟩
  have lt : B < ((n:ℝ)+1) * ε := by
    apply (div_lt_iff₀ he).mp
    have ge : (m:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have nn : 0 ≤ (n:ℝ)+1 := add_nonneg (Nat.cast_nonneg _) zero_le_one
  exact lt_of_mul_lt_mul_left (by linarith [error_bound h n] :
    ((n:ℝ)+1)*w n < ((n:ℝ)+1)*ε) nn

/-- The error of any fixed sequence converges to zero. -/
theorem tendsto_zero (h : ErrorBound w v) : Tendsto w atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε he
  obtain ⟨m,hm⟩ := uniform_depth (v 0) he
  refine ⟨m,fun n hn => ?_⟩
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (h.nonneg n)]
  exact hm n hn w v h le_rfl

/-- For each fixed depth, N may have a different threshold. The family of
    sequences may itself vary with N. Any smaller error can be absorbed in w. -/
theorem remove_depth (ok : ℕ → Prop) (w v : ℕ → ℕ → ℝ) (B : ℝ)
    (bounds : ∀ N, ok N → ErrorBound (w N) (v N)) (cap : ∀ N, ok N → v N 0 ≤ B)
    (lo val hi : ℕ → ℝ)
    (fixed : ∀ n, ∀ η : ℝ, 0 < η → ∃ A : ℕ, ∀ N ≥ A, ok N →
      lo N - w N n - η ≤ val N ∧ val N ≤ hi N + w N n + η) :
    ∀ ε : ℝ, 0 < ε → ∃ A : ℕ, ∀ N ≥ A, ok N →
      lo N - ε < val N ∧ val N < hi N + ε := by
  intro ε he
  have pos : 0 < ε/2 := by linarith
  obtain ⟨n,hn⟩ := uniform_depth B pos
  obtain ⟨A,hA⟩ := fixed n (ε/2) pos
  refine ⟨A,fun N hN good => ?_⟩
  have small := hn n le_rfl _ _ (bounds N good) (cap N good)
  obtain ⟨l,u⟩ := hA N hN good
  constructor <;> linarith

end GoldbachCircleToolkit.MonotoneErrorKit
