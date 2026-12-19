import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
ScaleTools.powered_envelope, count_zero, shell_limit and uniform_limit.
By yjzxkxdn, from goldbach-proofs Discussion #11438. Apache-2.0. Inspired by the cutoff iteration in
Kai Xu, arXiv:2612.20720v1, Appendix E.2. All analytic inputs are explicit.
-/
set_option autoImplicit false
open Filter Topology
namespace ScaleTools

/-- A count below a geometric envelope vanishes once the budget drops below 1. -/
theorem count_zero {m n : ℕ} {K q : ℝ}
    (upper : (m : ℝ) ≤ K * q^n) (small : K * q^n < 1) : m = 0 := by
  have h : m < 1 := by exact_mod_cast upper.trans_lt small
  omega

/-- Clear fractional exponents before induction. With `d = 4` and `p = 5`,
the left side has degree five and the feedback has degree six. -/
theorem powered_envelope {x : ℕ → ℝ} {A B K q r s : ℝ} {d p stop : ℕ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 0 ≤ K) (hq : 0 ≤ q)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (balance : r * q ^ (p+1) ≤ q ^ (d+1))
    (tail : s ≤ q ^ (d+1)) (budget : A * K ^ (p+1) + B ≤ (K * q) ^ (d+1))
    (init : x 0 ≤ K) (pos : ∀ n < stop, 0 ≤ x n)
    (step : ∀ n < stop, x (n+1) ^ (d+1) ≤ A * r^n * x n ^ (p+1) + B * s^n) :
    x stop ≤ K * q^stop := by
  have go (n : ℕ) (hn : n ≤ stop) : x n ≤ K * q^n := by
    induction n with
    | zero => simpa using init
    | succ n ih =>
      have h : n < stop := hn
      have hp := pow_le_pow_left₀ (pos n h) (ih h.le) (p+1)
      apply le_of_pow_le_pow_left₀ (Nat.succ_ne_zero d) (by positivity)
      calc
        _ ≤ A * r^n * x n ^ (p+1) + B * s^n := step n h
        _ ≤ A * r^n * (K * q^n) ^ (p+1) + B * s^n :=
          add_le_add_left (mul_le_mul_of_nonneg_left hp (by positivity)) _
        _ = A * K ^ (p+1) * (r * q ^ (p+1))^n + B * s^n := by
          rw [mul_pow K, mul_pow r, ← pow_mul, ← pow_mul, Nat.mul_comm n (p+1)]
          ring
        _ ≤ A * K ^ (p+1) * (q^(d+1))^n + B * (q^(d+1))^n := by
          exact add_le_add (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) balance n) (by positivity))
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs tail n) hB)
        _ = (A * K ^ (p+1) + B) * (q^(d+1))^n := by ring
        _ ≤ (K * q)^(d+1) * (q^(d+1))^n := mul_le_mul_of_nonneg_right budget (by positivity)
        _ = (K * q^(n+1))^(d+1) := by
          rw [← pow_mul, Nat.mul_comm (d+1) n, pow_mul, ← mul_pow, pow_succ q n]
          ring
  exact go stop le_rfl

/-- Ordinary recursion. Only steps strictly before `stop` are required. -/
theorem envelope {x : ℕ → ℝ} {A B K q r s : ℝ} {p stop : ℕ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 0 ≤ K) (hq : 0 ≤ q)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (balance : r * q ^ (p+1) ≤ q)
    (tail : s ≤ q) (budget : A * K ^ (p+1) + B ≤ K * q)
    (init : x 0 ≤ K) (pos : ∀ n < stop, 0 ≤ x n)
    (step : ∀ n < stop, x (n+1) ≤ A * r^n * x n ^ (p+1) + B * s^n) :
    x stop ≤ K * q^stop := by
  exact powered_envelope (d := 0) (p := p) hA hB hK hq hr hs
    (by simpa using balance) (by simpa using tail) (by simpa using budget)
    init pos (by simpa using step)

/-- An inner quantity dominated by all outer cutoffs vanishes. -/
theorem inner_zero {b K q : ℝ} (hb : 0 ≤ b) (hq : 0 ≤ q) (hq' : q < 1)
    (bound : ∀ n : ℕ, b ≤ K * q^n) : b = 0 := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').const_mul K
  rw [mul_zero] at h
  exact le_antisymm (ge_of_tendsto h (Eventually.of_forall bound)) hb

/-- Fixed-shell decay plus one summable majorant, uniform in the shell index. -/
theorem shell_limit {ι : Type*} {l : Filter ι} {u : ι → ℕ → ℝ} {g : ℕ → ℝ}
    (major : Summable g) (localZero : ∀ j, Tendsto (fun i => u i j) l (𝓝 0))
    (bound : ∀ᶠ i in l, ∀ j, ‖u i j‖ ≤ g j) :
    Tendsto (fun i => ∑' j, u i j) l (𝓝 0) := by
  simpa using tendsto_tsum_of_dominated_convergence (f := u) (g := fun _ => 0)
    major localZero bound

/-- First fix the tolerance. The auxiliary constant and threshold may depend
on it, while the estimate must hold simultaneously for all windows. -/
theorem uniform_limit {ι W : Type*} {l : Filter ι} {f : ι → W → ℝ}
    {g : ℝ → ι → ℝ} (small : ∀ t > 0, Tendsto (g t) l (𝓝 0))
    (approx : ∀ t > 0, ∃ C : ℝ, ∀ᶠ i in l, ∀ w, |f i w| ≤ t + C * g t i) :
    ∀ ε > 0, ∀ᶠ i in l, ∀ w, |f i w| < ε := by
  intro ε hε
  have ht := half_pos hε
  obtain ⟨C, hc⟩ := approx _ ht
  have h := (small _ ht).const_mul C
  rw [mul_zero] at h
  filter_upwards [hc, h.eventually (gt_mem_nhds ht)] with i hi hsmall
  intro w
  linarith [hi w]

end ScaleTools
