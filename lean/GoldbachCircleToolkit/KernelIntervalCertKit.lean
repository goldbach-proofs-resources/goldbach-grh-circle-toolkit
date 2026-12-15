/-
Copyright (c) 2026 Goldbach Circle Toolkit Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Pure-kernel numerical certification toolkit for Lean 4.36.0 (`by decide` without
`native_decide` or external axioms):
  1. Strict call-by-value combinators (`bindNat`, `bindInt`) and depth-bounded
     binary-tree range reduction (`binFold`, `binFold_eq_sum`) to avoid kernel
     call-by-name blowup and default `maxRecDepth` stack limits.
  2. General convexity/concavity chord envelopes (`le_chord_of_deriv_mono`,
     `chord_le_of_deriv_anti`, `sin_le_chord_add_gap`) and factored midpoint
     power witnesses (`le_rpow_of_mid_pow`, `rpow_le_of_mid_pow`,
     `nat_div_le_rpow_of_mid_pow`) bypassing Lean's exponentiation threshold.
  3. Certified 128-bin balanced-binary-tree piecewise-linear evaluators for
     `sin (pi * p / q)` (`sinFastLo`, `sinFastHi`, `intervalSinHiFast`) backed
     by 11th-degree Taylor bounds.
  4. Certified 128-bin piecewise-linear upper bound (`pow74Fast`, with exact
     dyadic rescaling) and CBV Newton lower bound (`isqrt5`, `pow74Lo`) for
     `x ^ (7 / 4)` on `[0, 1]`.
  5. Generic precomputed 1D and 2D leaf-only certificate trees (`CertTree1D`,
     `CertTree2D`) with parameterized soundness theorems.

Authorship & Prior Art:
  Authored for `goldbach-grh-circle-toolkit` (pure Mathlib, Lean v4.36.0,
  standard axioms only). Prior art for `bindNat`-style strict kernel binding
  and binary-tree lookup tables exists in upstream `goldbach-proofs`
  (see `docs/attribution.d/KernelIntervalCertKit.md`).
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open scoped BigOperators

namespace GoldbachCircleToolkit

namespace KernelIntervalCert

/-! ## Section 1: Kernel-Strict CBV Combinators & Binary-Tree Range Reduction -/

/-- Strict call-by-value `Nat` binder forcing kernel WHNF reduction before passing
`v` into `f`, preventing call-by-name re-evaluation inside `by decide`. -/
def bindNat {α : Type} (v : ℕ) (f : ℕ → α) : α :=
  match v with
  | 0 => f 0
  | n + 1 => f (n + 1)

/-- Reduction equation making `bindNat` transparent in proofs. -/
theorem bindNat_eq {α : Type} (v : ℕ) (f : ℕ → α) : bindNat v f = f v := by
  cases v <;> rfl

/-- Strict call-by-value `Int` binder for signed fixed-point kernel arithmetic. -/
def bindInt {α : Type} (v : ℤ) (f : ℤ → α) : α :=
  match v with
  | Int.ofNat n => f (Int.ofNat n)
  | Int.negSucc n => f (Int.negSucc n)

/-- Reduction equation making `bindInt` transparent in proofs. -/
theorem bindInt_eq {α : Type} (v : ℤ) (f : ℤ → α) : bindInt v f = f v := by
  cases v <;> rfl

/-- Depth-`d` binary-tree fold of `f` over `[lo, lo + 2 ^ d) ∩ [0, b)`.
For `b ≤ 512`, depth `d = 9` stays well below Lean's default `maxRecDepth`. -/
def binFold {α : Type} (op : α → α → α) (unit : α) (f : ℕ → α) (b : ℕ) : ℕ → ℕ → α
  | 0, lo => if Nat.blt lo b then f lo else unit
  | d + 1, lo =>
    if Nat.ble b lo then unit
    else op (binFold op unit f b d lo) (binFold op unit f b d (lo + 2 ^ d))

/-- Equivalence of `binFold` with a `Finset.Ico` sum for any additive commutative monoid. -/
theorem binFold_eq_sum {α : Type} [AddCommMonoid α] (f : ℕ → α) (b : ℕ) :
    ∀ d lo : ℕ, binFold (· + ·) 0 f b d lo = ∑ j ∈ Finset.Ico lo (min b (lo + 2 ^ d)), f j := by
  intro d
  induction d with
  | zero =>
    intro lo
    unfold binFold
    by_cases hlt : lo < b
    · have hblt : Nat.blt lo b = true := Nat.blt_eq.mpr hlt
      have hmin : min b (lo + 1) = lo + 1 := by omega
      simp [hblt, hmin]
    · have hblt : Nat.blt lo b = false := Bool.eq_false_iff.mpr fun h => hlt (Nat.blt_eq.mp h)
      have hemp : Finset.Ico lo (min b (lo + 1)) = ∅ := by
        ext j; simp only [Finset.mem_Ico, Finset.notMem_empty, iff_false]; omega
      simp [hblt, hemp]
  | succ d ih =>
    intro lo
    unfold binFold
    by_cases hle : b ≤ lo
    · have hble : Nat.ble b lo = true := Nat.ble_eq.mpr hle
      have hemp : Finset.Ico lo (min b (lo + 2 ^ (d + 1))) = ∅ := by
        ext j; simp only [Finset.mem_Ico, Finset.notMem_empty, iff_false]; omega
      simp [hble, hemp]
    · have hble : Nat.ble b lo = false := Bool.eq_false_iff.mpr fun h => hle (Nat.ble_eq.mp h)
      simp only [hble, Bool.false_eq_true, ↓reduceIte, ih]
      by_cases hmid : b ≤ lo + 2 ^ d
      · have hmin1 : min b (lo + 2 ^ d) = b := Nat.min_eq_left hmid
        have hmin2 : min b (lo + 2 ^ (d + 1)) = b := by
          apply Nat.min_eq_left
          have : 2 ^ d ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        have hemp : Finset.Ico (lo + 2 ^ d) (min b (lo + 2 ^ d + 2 ^ d)) = ∅ := by
          ext j; simp only [Finset.mem_Ico, Finset.notMem_empty, iff_false]; omega
        rw [hmin1, hmin2, hemp, Finset.sum_empty, add_zero]
      · have hmin1 : min b (lo + 2 ^ d) = lo + 2 ^ d := Nat.min_eq_right (by omega)
        have hpow : lo + 2 ^ d + 2 ^ d = lo + 2 ^ (d + 1) := by rw [pow_succ]; ring
        rw [hmin1, hpow]
        have hle1 : lo ≤ lo + 2 ^ d := Nat.le_add_right _ _
        have hle2 : lo + 2 ^ d ≤ min b (lo + 2 ^ (d + 1)) := by
          apply le_min (by omega)
          have : 2 ^ d ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        rw [← Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive lo (lo + 2 ^ d) _),
          Finset.Ico_union_Ico_eq_Ico hle1 hle2]

/-- Specialization of `binFold_eq_sum` to `Finset.range b` when `b ≤ 2 ^ d`. -/
theorem binFold_range_eq_sum {α : Type} [AddCommMonoid α] (f : ℕ → α) (b d : ℕ)
    (hbd : b ≤ 2 ^ d) :
    binFold (· + ·) 0 f b d 0 = ∑ j ∈ Finset.range b, f j := by
  rw [binFold_eq_sum, zero_add, Nat.min_eq_left hbd, Nat.Ico_zero_eq_range]

/-! ## Section 2: Convexity/Concavity Chord Envelopes & Midpoint Power Witnesses -/

/-- Chord upper bound for a differentiable function with monotone derivative on `[a, b]`. -/
theorem le_chord_of_deriv_mono {f f' : ℝ → ℝ} {a b x : ℝ}
    (hab : a < b) (hax : a ≤ x) (hxb : x ≤ b)
    (hf : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (hmono : MonotoneOn f' (Set.Icc a b)) :
    f x ≤ f a + (f b - f a) * ((x - a) / (b - a)) := by
  by_cases hxa : x = a
  · subst hxa; simp
  · by_cases hxb' : x = b
    · rw [hxb']
      have hne : b - a ≠ 0 := sub_ne_zero.mpr (ne_of_gt hab)
      rw [div_self hne, mul_one]; ring_nf; exact le_rfl
    · have hlt1 : a < x := lt_of_le_of_ne hax (Ne.symm hxa)
      have hlt2 : x < b := lt_of_le_of_ne hxb hxb'
      have hc1 : ContinuousOn f (Set.Icc a x) := fun t ht =>
        (hf t ⟨ht.1, le_trans ht.2 hxb⟩).continuousAt.continuousWithinAt
      have hd1 : ∀ t ∈ Set.Ioo a x, HasDerivAt f (f' t) t := fun t ht =>
        hf t ⟨le_of_lt ht.1, le_of_lt (lt_trans ht.2 hlt2)⟩
      obtain ⟨c₁, hc₁_mem, hc₁_eq⟩ := exists_hasDerivAt_eq_slope f f' hlt1 hc1 hd1
      have hc2 : ContinuousOn f (Set.Icc x b) := fun t ht =>
        (hf t ⟨le_trans hax ht.1, ht.2⟩).continuousAt.continuousWithinAt
      have hd2 : ∀ t ∈ Set.Ioo x b, HasDerivAt f (f' t) t := fun t ht =>
        hf t ⟨le_of_lt (lt_trans hlt1 ht.1), le_of_lt ht.2⟩
      obtain ⟨c₂, hc₂_mem, hc₂_eq⟩ := exists_hasDerivAt_eq_slope f f' hlt2 hc2 hd2
      have hslope : (f x - f a) / (x - a) ≤ (f b - f x) / (b - x) := by
        rw [← hc₁_eq, ← hc₂_eq]
        exact hmono ⟨le_of_lt hc₁_mem.1, le_of_lt (lt_trans hc₁_mem.2 hlt2)⟩
          ⟨le_of_lt (lt_trans hlt1 hc₂_mem.1), le_of_lt hc₂_mem.2⟩
          (le_of_lt (lt_trans hc₁_mem.2 hc₂_mem.1))
      have hxa_pos : 0 < x - a := sub_pos.mpr hlt1
      have hbx_pos : 0 < b - x := sub_pos.mpr hlt2
      have hba_pos : 0 < b - a := sub_pos.mpr hab
      rw [div_le_div_iff₀ hxa_pos hbx_pos] at hslope
      have hmul : (f x - f a) * (b - a) ≤ (f b - f a) * (x - a) := by nlinarith
      have hdiv : f x - f a ≤ (f b - f a) * ((x - a) / (b - a)) := by
        rw [← mul_div_assoc, le_div_iff₀ hba_pos]
        exact hmul
      linarith

/-- Chord lower bound for a differentiable function with antitone derivative on `[a, b]`. -/
theorem chord_le_of_deriv_anti {f f' : ℝ → ℝ} {a b x : ℝ}
    (hab : a < b) (hax : a ≤ x) (hxb : x ≤ b)
    (hf : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (hanti : AntitoneOn f' (Set.Icc a b)) :
    f a + (f b - f a) * ((x - a) / (b - a)) ≤ f x := by
  have h := le_chord_of_deriv_mono (f := fun t => -f t) (f' := fun t => -f' t)
    hab hax hxb (fun t ht => (hf t ht).neg) (fun u hu v hv huv => neg_le_neg (hanti hu hv huv))
  linarith

/-- Sharp upper chord envelope for `Real.sin` on `[a, b] ⊆ [0, pi / 2]` with explicit
concavity remainder `((b - a) ^ 2 / 8) * Real.sin b`. -/
theorem sin_le_chord_add_gap {a b x : ℝ}
    (ha0 : 0 ≤ a) (hab : a < b) (hb : b ≤ Real.pi / 2) (hax : a ≤ x) (hxb : x ≤ b) :
    Real.sin x ≤
      Real.sin a + (Real.sin b - Real.sin a) * ((x - a) / (b - a)) +
        ((b - a) ^ 2 / 8) * Real.sin b := by
  set c : ℝ := Real.sin b / 2
  set g : ℝ → ℝ := fun t => Real.sin t + c * (t - a) * (t - b)
  set g' : ℝ → ℝ := fun t => Real.cos t + c * (2 * t - a - b)
  have hdg : ∀ t, HasDerivAt g (g' t) t := by
    intro t
    have h1 : HasDerivAt (fun s => c * (s - a)) c t := by
      have hd := ((hasDerivAt_id' t).sub (hasDerivAt_const t a)).const_mul c
      exact hd.congr_deriv (by ring)
    have h2 : HasDerivAt (fun s => s - b) 1 t := by
      have hd := (hasDerivAt_id' t).sub (hasDerivAt_const t b)
      exact hd.congr_deriv (by ring)
    have hd := (Real.hasDerivAt_sin t).add (h1.mul h2)
    exact hd.congr_deriv (by dsimp only [g']; ring)
  have hdg' : ∀ t, HasDerivAt g' (-Real.sin t + Real.sin b) t := by
    intro t
    have h1 : HasDerivAt (fun s => c * (2 * s - a - b)) (2 * c) t := by
      have hd := ((((hasDerivAt_id' t).const_mul 2).sub (hasDerivAt_const t a)).sub
        (hasDerivAt_const t b)).const_mul c
      exact hd.congr_deriv (by ring)
    have hd := (Real.hasDerivAt_cos t).add h1
    exact hd.congr_deriv (by dsimp only [c]; ring)
  have hmono : MonotoneOn g' (Set.Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    · exact fun t _ => (hdg' t).continuousAt.continuousWithinAt
    · exact fun t _ => (hdg' t).differentiableAt.differentiableWithinAt
    · intro t ht
      have htI := interior_subset ht
      rw [(hdg' t).deriv]
      have hsin : Real.sin t ≤ Real.sin b := by
        apply Real.sin_le_sin_of_le_of_le_pi_div_two _ hb htI.2
        linarith [Real.pi_pos, htI.1]
      linarith
  have hg_le := le_chord_of_deriv_mono hab hax hxb (fun t _ => hdg t) hmono
  have hga : g a = Real.sin a := by simp [g]
  have hgb : g b = Real.sin b := by simp [g]
  rw [hga, hgb] at hg_le
  have hsinb_nn : 0 ≤ Real.sin b :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have hquad : (x - a) * (b - x) ≤ (b - a) ^ 2 / 4 := by
    nlinarith [sq_nonneg ((x - a) - (b - x))]
  have hrem : c * ((x - a) * (b - x)) ≤ ((b - a) ^ 2 / 8) * Real.sin b := by
    have hc_nn : 0 ≤ c := by dsimp only [c]; positivity
    have hmul := mul_le_mul_of_nonneg_left hquad hc_nn
    dsimp only [c] at hmul ⊢
    linarith
  dsimp only [g] at hg_le
  linarith

/-- Factored midpoint lower-bound witness for `b ^ (p / (k₁ * k₂))`, keeping exponents
at `k₁` and `k₂` instead of `k₁ * k₂` (avoiding Lean's `exponentiation.threshold`). -/
theorem le_rpow_of_mid_pow {a b m : ℝ} {k₁ k₂ p : ℕ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (_hm : 0 ≤ m) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (h1 : a ^ k₁ ≤ m) (h2 : m ^ k₂ ≤ b ^ p) :
    a ≤ b ^ ((p : ℝ) / ((k₁ * k₂ : ℕ) : ℝ)) := by
  have hk₁_ne : k₁ ≠ 0 := Nat.pos_iff_ne_zero.mp hk₁
  have hk₂_ne : k₂ ≠ 0 := Nat.pos_iff_ne_zero.mp hk₂
  have hk_ne : k₁ * k₂ ≠ 0 := mul_ne_zero hk₁_ne hk₂_ne
  apply le_of_pow_le_pow_left₀ hk_ne (Real.rpow_nonneg hb _)
  have hlhs : a ^ (k₁ * k₂) ≤ b ^ p := by
    rw [pow_mul]
    exact le_trans (pow_le_pow_left₀ (pow_nonneg ha k₁) h1 k₂) h2
  have hrhs : (b ^ ((p : ℝ) / ((k₁ * k₂ : ℕ) : ℝ))) ^ (k₁ * k₂) = b ^ p := by
    have hkR : ((k₁ * k₂ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_ne
    rw [← Real.rpow_natCast (b ^ ((p : ℝ) / ((k₁ * k₂ : ℕ) : ℝ))) (k₁ * k₂),
      ← Real.rpow_mul hb, div_mul_cancel₀ _ hkR, Real.rpow_natCast]
  rw [hrhs]
  exact hlhs

/-- Factored midpoint upper-bound witness for `b ^ (p / (k₁ * k₂))`. -/
theorem rpow_le_of_mid_pow {a b m : ℝ} {k₁ k₂ p : ℕ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 0 ≤ m) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (h1 : b ^ p ≤ m ^ k₂) (h2 : m ≤ a ^ k₁) :
    b ^ ((p : ℝ) / ((k₁ * k₂ : ℕ) : ℝ)) ≤ a := by
  have hk₁_ne : k₁ ≠ 0 := Nat.pos_iff_ne_zero.mp hk₁
  have hk₂_ne : k₂ ≠ 0 := Nat.pos_iff_ne_zero.mp hk₂
  have hk_ne : k₁ * k₂ ≠ 0 := mul_ne_zero hk₁_ne hk₂_ne
  apply le_of_pow_le_pow_left₀ hk_ne ha
  have hrhs : b ^ p ≤ a ^ (k₁ * k₂) := by
    rw [pow_mul]
    exact le_trans h1 (pow_le_pow_left₀ hm h2 k₂)
  have hlhs : (b ^ ((p : ℝ) / ((k₁ * k₂ : ℕ) : ℝ))) ^ (k₁ * k₂) = b ^ p := by
    have hkR : ((k₁ * k₂ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_ne
    rw [← Real.rpow_natCast (b ^ ((p : ℝ) / ((k₁ * k₂ : ℕ) : ℝ))) (k₁ * k₂),
      ← Real.rpow_mul hb, div_mul_cancel₀ _ hkR, Real.rpow_natCast]
  rw [hlhs]
  exact hrhs

/-- Fixed-point `Nat` midpoint witness for `(t : ℝ) / scale ≤ (b : ℝ) ^ (p / (k₁ * k₂))`,
directly verifiable by `by decide` on the two integer inequalities `h1` and `h2`. -/
theorem nat_div_le_rpow_of_mid_pow (b t mid scale k₁ k₂ p : ℕ)
    (hS : 0 < scale) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (h1 : t ^ k₁ ≤ mid * scale ^ (k₁ - 1))
    (h2 : mid ^ k₂ ≤ b ^ p * scale ^ k₂) :
    (t : ℝ) / (scale : ℝ) ≤ (b : ℝ) ^ ((p : ℝ) / ((k₁ * k₂ : ℕ) : ℝ)) := by
  have hSR : (0 : ℝ) < (scale : ℝ) := Nat.cast_pos.mpr hS
  refine le_rpow_of_mid_pow (m := (mid : ℝ) / (scale : ℝ))
    (by positivity) (by positivity) (by positivity) hk₁ hk₂ ?_ ?_
  · rw [div_pow, div_le_div_iff₀ (pow_pos hSR k₁) hSR]
    have hR : ((t ^ k₁ : ℕ) : ℝ) ≤ ((mid * scale ^ (k₁ - 1) : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at hR
    have hpow : (scale : ℝ) ^ (k₁ - 1) * (scale : ℝ) = (scale : ℝ) ^ k₁ := by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk₁)
      simp [pow_succ]
    have hmul := mul_le_mul_of_nonneg_right hR (le_of_lt hSR)
    nlinarith
  · rw [div_pow, div_le_iff₀ (pow_pos hSR k₂)]
    have hR : ((mid ^ k₂ : ℕ) : ℝ) ≤ ((b ^ p * scale ^ k₂ : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at hR
    exact hR

/-! ## Section 3: Certified 128-Bin Balanced-Tree `sin (pi * p / q)` Kernel Evaluators -/

/-- Default fixed-point scaling denominator `S = 10 ^ 7`. -/
def S : ℕ := 10000000

/-- Certified lower integer bracket for `S * pi`. -/
def PI_LO : ℕ := 31415926

/-- Certified upper integer bracket for `S * pi`. -/
def PI_HI : ℕ := 31415927

/-- Exact ceiling division on natural numbers (for `b > 0`). -/
def divUp (a b : ℕ) : ℕ := (a + b - 1) / b

private lemma S_pos : (0 : ℝ) < (S : ℝ) := by norm_num [S]

private lemma pi_lo_le : (PI_LO : ℝ) / (S : ℝ) ≤ Real.pi := by
  have h := Real.pi_gt_d20
  norm_num [PI_LO, S] at h ⊢
  linarith

private lemma pi_le_hi : Real.pi ≤ (PI_HI : ℝ) / (S : ℝ) := by
  have h := Real.pi_lt_d20
  norm_num [PI_HI, S] at h ⊢
  linarith

private lemma div_le_real (a b : ℕ) (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr hb)]
  exact_mod_cast Nat.div_mul_le_self a b

private lemma real_le_divUp (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ ((divUp a b : ℕ) : ℝ) := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hb)]
  have h : a ≤ divUp a b * b := by
    unfold divUp
    have h1 := Nat.div_add_mod (a + b - 1) b
    have h2 := Nat.mod_lt (a + b - 1) hb
    rw [Nat.mul_comm] at h1
    omega
  exact_mod_cast h

private lemma mul_div_S_le (a b : ℕ) (x y : ℝ) (ha : 0 ≤ x) (_hb : 0 ≤ y)
    (h1 : (a : ℝ) / (S : ℝ) ≤ x) (h2 : (b : ℝ) / (S : ℝ) ≤ y) :
    (((a * b) / S : ℕ) : ℝ) / (S : ℝ) ≤ x * y := by
  have hS : (0 : ℝ) < (S : ℝ) := S_pos
  have hdiv : (((a * b) / S : ℕ) : ℝ) ≤ (a * b : ℝ) / (S : ℝ) := by
    exact_mod_cast div_le_real (a * b) S (by decide)
  calc (((a * b) / S : ℕ) : ℝ) / (S : ℝ)
      ≤ ((a * b : ℝ) / (S : ℝ)) / (S : ℝ) := div_le_div_of_nonneg_right hdiv (le_of_lt hS)
    _ = ((a : ℝ) / (S : ℝ)) * ((b : ℝ) / (S : ℝ)) := by ring
    _ ≤ x * y := mul_le_mul h1 h2 (by positivity) ha

private lemma le_mul_divUp_S (a b : ℕ) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h1 : x ≤ (a : ℝ) / (S : ℝ)) (h2 : y ≤ (b : ℝ) / (S : ℝ)) :
    x * y ≤ ((divUp (a * b) S : ℕ) : ℝ) / (S : ℝ) := by
  have hS : (0 : ℝ) < (S : ℝ) := S_pos
  have hdiv : (a * b : ℝ) / (S : ℝ) ≤ ((divUp (a * b) S : ℕ) : ℝ) := by
    exact_mod_cast real_le_divUp (a * b) S (by decide)
  calc x * y
      ≤ ((a : ℝ) / (S : ℝ)) * ((b : ℝ) / (S : ℝ)) := mul_le_mul h1 h2 hy (le_trans hx h1)
    _ = ((a * b : ℝ) / (S : ℝ)) / (S : ℝ) := by ring
    _ ≤ ((divUp (a * b) S : ℕ) : ℝ) / (S : ℝ) := div_le_div_of_nonneg_right hdiv (le_of_lt hS)

private lemma nonneg_of_deriv_nonneg_Ici {f f' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x)
    (h0 : 0 ≤ f 0)
    (hderiv : ∀ x, 0 ≤ x → 0 ≤ f' x) :
    ∀ x, 0 ≤ x → 0 ≤ f x := by
  intro x hx
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun y _ => (hf y).continuousAt.continuousWithinAt
    · exact fun y _ => (hf y).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      rw [(hf y).deriv]
      exact hderiv y (le_of_lt hy)
  exact le_trans h0 (hmono (Set.mem_Ici.mpr le_rfl) hx hx)

/-- 11th-degree lower and 9th-degree upper Taylor polynomial brackets for `Real.sin y` (`y ≥ 0`). -/
theorem sin_poly_bounds (y : ℝ) (hy : 0 ≤ y) :
    y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040 + y ^ 9 / 362880 - y ^ 11 / 39916800 ≤ Real.sin y ∧
    Real.sin y ≤ y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040 + y ^ 9 / 362880 := by
  have hd_id : ∀ x : ℝ, HasDerivAt (fun t : ℝ => t) 1 x := fun x => hasDerivAt_id' x
  have hd_sin : ∀ x : ℝ, HasDerivAt (fun t : ℝ => Real.sin t) (Real.cos x) x := Real.hasDerivAt_sin
  have hd_cos : ∀ x : ℝ, HasDerivAt (fun t : ℝ => Real.cos t) (-Real.sin x) x := Real.hasDerivAt_cos
  have h1 : ∀ x, 0 ≤ x → 0 ≤ 1 - Real.cos x := fun x _ => sub_nonneg.mpr (Real.cos_le_one x)
  have h2 : ∀ x, 0 ≤ x → 0 ≤ x - Real.sin x := by
    apply nonneg_of_deriv_nonneg_Ici (f' := fun x => 1 - Real.cos x)
    · intro x; exact (hd_id x).sub (hd_sin x)
    · simp
    · exact h1
  have h3 : ∀ x, 0 ≤ x → 0 ≤ Real.cos x - (1 - x ^ 2 / 2) := by
    apply nonneg_of_deriv_nonneg_Ici (f' := fun x => x - Real.sin x)
    · intro x
      have hd := (hd_cos x).sub ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2))
      exact hd.congr_deriv (by ring)
    · simp
    · exact h2
  have h4 : ∀ x, 0 ≤ x → 0 ≤ Real.sin x - (x - x ^ 3 / 6) := by
    apply nonneg_of_deriv_nonneg_Ici (f' := fun x => Real.cos x - (1 - x ^ 2 / 2))
    · intro x
      have hd := (hd_sin x).sub ((hd_id x).sub ((hasDerivAt_pow 3 x).div_const 6))
      exact hd.congr_deriv (by ring)
    · simp
    · exact h3
  have h5 : ∀ x, 0 ≤ x → 0 ≤ (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x := by
    apply nonneg_of_deriv_nonneg_Ici (f' := fun x => Real.sin x - (x - x ^ 3 / 6))
    · intro x
      have hd := (((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
        ((hasDerivAt_pow 4 x).div_const 24)).sub (hd_cos x)
      exact hd.congr_deriv (by ring)
    · simp
    · exact h4
  have h6 : ∀ x, 0 ≤ x → 0 ≤ (x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x := by
    apply nonneg_of_deriv_nonneg_Ici (f' := fun x => (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x)
    · intro x
      have hd := (((hd_id x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
        ((hasDerivAt_pow 5 x).div_const 120)).sub (hd_sin x)
      exact hd.congr_deriv (by ring)
    · simp
    · exact h5
  have h7 : ∀ x, 0 ≤ x → 0 ≤ Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720) := by
    apply nonneg_of_deriv_nonneg_Ici (f' := fun x => (x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x)
    · intro x
      have hd := (hd_cos x).sub ((((hasDerivAt_const x (1 : ℝ)).sub
        ((hasDerivAt_pow 2 x).div_const 2)).add ((hasDerivAt_pow 4 x).div_const 24)).sub
        ((hasDerivAt_pow 6 x).div_const 720))
      exact hd.congr_deriv (by ring)
    · simp
    · exact h6
  have h8 : ∀ x, 0 ≤ x → 0 ≤ Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040) := by
    apply nonneg_of_deriv_nonneg_Ici (f' := fun x => Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720))
    · intro x
      have hd := (hd_sin x).sub ((((hd_id x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
        ((hasDerivAt_pow 5 x).div_const 120)).sub ((hasDerivAt_pow 7 x).div_const 5040))
      exact hd.congr_deriv (by ring)
    · simp
    · exact h7
  have h9 : ∀ x, 0 ≤ x → 0 ≤ (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320) - Real.cos x := by
    apply nonneg_of_deriv_nonneg_Ici (f' := fun x => Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040))
    · intro x
      have hd := (((((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
        ((hasDerivAt_pow 4 x).div_const 24)).sub ((hasDerivAt_pow 6 x).div_const 720)).add
        ((hasDerivAt_pow 8 x).div_const 40320)).sub (hd_cos x)
      exact hd.congr_deriv (by ring)
    · simp
    · exact h8
  have h10 : ∀ x, 0 ≤ x → 0 ≤ (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880) - Real.sin x := by
    apply nonneg_of_deriv_nonneg_Ici (f' := fun x => (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320) - Real.cos x)
    · intro x
      have hd := (((((hd_id x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
        ((hasDerivAt_pow 5 x).div_const 120)).sub ((hasDerivAt_pow 7 x).div_const 5040)).add
        ((hasDerivAt_pow 9 x).div_const 362880)).sub (hd_sin x)
      exact hd.congr_deriv (by ring)
    · simp
    · exact h9
  have h11 : ∀ x, 0 ≤ x → 0 ≤ Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800) := by
    apply nonneg_of_deriv_nonneg_Ici (f' := fun x => (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880) - Real.sin x)
    · intro x
      have hd := (hd_cos x).sub ((((((hasDerivAt_const x (1 : ℝ)).sub
        ((hasDerivAt_pow 2 x).div_const 2)).add ((hasDerivAt_pow 4 x).div_const 24)).sub
        ((hasDerivAt_pow 6 x).div_const 720)).add ((hasDerivAt_pow 8 x).div_const 40320)).sub
        ((hasDerivAt_pow 10 x).div_const 3628800))
      exact hd.congr_deriv (by ring)
    · simp
    · exact h10
  have h12 : ∀ x, 0 ≤ x → 0 ≤ Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800) := by
    apply nonneg_of_deriv_nonneg_Ici (f' := fun x => Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800))
    · intro x
      have hd := (hd_sin x).sub ((((((hd_id x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
        ((hasDerivAt_pow 5 x).div_const 120)).sub ((hasDerivAt_pow 7 x).div_const 5040)).add
        ((hasDerivAt_pow 9 x).div_const 362880)).sub ((hasDerivAt_pow 11 x).div_const 39916800))
      exact hd.congr_deriv (by ring)
    · simp
    · exact h11
  exact ⟨sub_nonneg.mp (h12 y hy), sub_nonneg.mp (h10 y hy)⟩

private def sinHiTaylor (y : ℕ) : ℕ :=
  if y == 0 then 0
  else if y ≥ 15707964 then S
  else
    bindNat ((y * y) / S) fun y2lo =>
    bindNat (divUp (y * y) S) fun y2hi =>
    bindNat ((y * y2lo) / S) fun y3lo =>
    bindNat (divUp (y * y2hi) S) fun y3hi =>
    bindNat ((y3lo * y2lo) / S) fun y5lo =>
    bindNat (divUp (y3hi * y2hi) S) fun y5hi =>
    bindNat ((y5lo * y2lo) / S) fun y7lo =>
    bindNat (divUp (y5hi * y2hi) S) fun y7hi =>
    bindNat (divUp (y7hi * y2hi) S) fun y9hi =>
    bindNat (y + divUp y5hi 120 + divUp y9hi 362880 - y3lo / 6 - y7lo / 5040) fun val =>
    if val > S then S else val

private def sinLoTaylor (y : ℕ) : ℕ :=
  if y == 0 then 0
  else
    bindNat (if y ≥ 15707964 then 15707963 else y) fun y' =>
    bindNat ((y' * y') / S) fun y2lo =>
    bindNat (divUp (y' * y') S) fun y2hi =>
    bindNat ((y' * y2lo) / S) fun y3lo =>
    bindNat (divUp (y' * y2hi) S) fun y3hi =>
    bindNat ((y3lo * y2lo) / S) fun y5lo =>
    bindNat (divUp (y3hi * y2hi) S) fun y5hi =>
    bindNat ((y5lo * y2lo) / S) fun y7lo =>
    bindNat (divUp (y5hi * y2hi) S) fun y7hi =>
    bindNat ((y7lo * y2lo) / S) fun y9lo =>
    bindNat (divUp (y7hi * y2hi) S) fun y9hi =>
    bindNat (divUp (y9hi * y2hi) S) fun y11hi =>
    bindNat (y' + y5lo / 120 + y9lo / 362880) fun pos =>
    bindNat (divUp y3hi 6 + divUp y7hi 5040 + divUp y11hi 39916800) fun neg =>
    pos - neg

private def sinPiRatHiTaylor (p q : ℕ) : ℕ :=
  if 2 * p ≥ q then S else sinHiTaylor (divUp (PI_HI * p) q)

private def sinPiRatLoTaylor (p q : ℕ) : ℕ :=
  if p == 0 then 0 else if 2 * p ≥ q then sinLoTaylor 15707963 else sinLoTaylor ((PI_LO * p) / q)

private lemma sinHiTaylor_spec (y : ℕ) :
    Real.sin ((y : ℝ) / (S : ℝ)) ≤ (sinHiTaylor y : ℝ) / (S : ℝ) := by
  unfold sinHiTaylor
  by_cases hy0 : y = 0
  · subst hy0; simp
  · simp only [beq_iff_eq, hy0, ↓reduceIte]
    by_cases hbig : y ≥ 15707964
    · simp only [hbig, ↓reduceIte]
      rw [div_self (ne_of_gt S_pos)]
      exact Real.sin_le_one _
    · simp only [hbig, ↓reduceIte, bindNat_eq]
      set x : ℝ := (y : ℝ) / (S : ℝ)
      have hx0 : 0 ≤ x := by positivity
      have hS : (0 : ℝ) < (S : ℝ) := S_pos
      have hpoly := (sin_poly_bounds x hx0).2
      set y2lo := (y * y) / S
      set y2hi := divUp (y * y) S
      set y3lo := (y * y2lo) / S
      set y3hi := divUp (y * y2hi) S
      set y5lo := (y3lo * y2lo) / S
      set y5hi := divUp (y3hi * y2hi) S
      set y7lo := (y5lo * y2lo) / S
      set y7hi := divUp (y5hi * y2hi) S
      set y9hi := divUp (y7hi * y2hi) S
      have h2l : (y2lo : ℝ) / S ≤ x ^ 2 := by simpa [pow_two] using mul_div_S_le y y x x hx0 hx0 le_rfl le_rfl
      have h2h : x ^ 2 ≤ (y2hi : ℝ) / S := by simpa [pow_two] using le_mul_divUp_S y y x x hx0 hx0 le_rfl le_rfl
      have h3l : (y3lo : ℝ) / S ≤ x ^ 3 := by simpa [pow_succ, mul_comm] using mul_div_S_le y y2lo x (x ^ 2) hx0 (by positivity) le_rfl h2l
      have h3h : x ^ 3 ≤ (y3hi : ℝ) / S := by simpa [pow_succ, mul_comm] using le_mul_divUp_S y y2hi x (x ^ 2) hx0 (by positivity) le_rfl h2h
      have h5l : (y5lo : ℝ) / S ≤ x ^ 5 := by
        rw [show x ^ 5 = x ^ 3 * x ^ 2 by ring]
        exact mul_div_S_le y3lo y2lo (x ^ 3) (x ^ 2) (by positivity) (by positivity) h3l h2l
      have h5h : x ^ 5 ≤ (y5hi : ℝ) / S := by
        rw [show x ^ 5 = x ^ 3 * x ^ 2 by ring]
        exact le_mul_divUp_S y3hi y2hi (x ^ 3) (x ^ 2) (by positivity) (by positivity) h3h h2h
      have h7l : (y7lo : ℝ) / S ≤ x ^ 7 := by
        rw [show x ^ 7 = x ^ 5 * x ^ 2 by ring]
        exact mul_div_S_le y5lo y2lo (x ^ 5) (x ^ 2) (by positivity) (by positivity) h5l h2l
      have h7h : x ^ 7 ≤ (y7hi : ℝ) / S := by
        rw [show x ^ 7 = x ^ 5 * x ^ 2 by ring]
        exact le_mul_divUp_S y5hi y2hi (x ^ 5) (x ^ 2) (by positivity) (by positivity) h5h h2h
      have h9h : x ^ 9 ≤ (y9hi : ℝ) / S := by
        rw [show x ^ 9 = x ^ 7 * x ^ 2 by ring]
        exact le_mul_divUp_S y7hi y2hi (x ^ 7) (x ^ 2) (by positivity) (by positivity) h7h h2h
      have ht3 : ((y3lo / 6 : ℕ) : ℝ) / S ≤ x ^ 3 / 6 := by
        have h := div_le_real y3lo 6 (by decide)
        calc ((y3lo / 6 : ℕ) : ℝ) / S ≤ ((y3lo : ℝ) / 6) / S := div_le_div_of_nonneg_right h (le_of_lt hS)
          _ = ((y3lo : ℝ) / S) / 6 := by ring
          _ ≤ x ^ 3 / 6 := by linarith
      have ht5 : x ^ 5 / 120 ≤ ((divUp y5hi 120 : ℕ) : ℝ) / S := by
        have h := real_le_divUp y5hi 120 (by decide)
        calc x ^ 5 / 120 ≤ ((y5hi : ℝ) / S) / 120 := by linarith
          _ = ((y5hi : ℝ) / 120) / S := by ring
          _ ≤ ((divUp y5hi 120 : ℕ) : ℝ) / S := div_le_div_of_nonneg_right h (le_of_lt hS)
      have ht7 : ((y7lo / 5040 : ℕ) : ℝ) / S ≤ x ^ 7 / 5040 := by
        have h := div_le_real y7lo 5040 (by decide)
        calc ((y7lo / 5040 : ℕ) : ℝ) / S ≤ ((y7lo : ℝ) / 5040) / S := div_le_div_of_nonneg_right h (le_of_lt hS)
          _ = ((y7lo : ℝ) / S) / 5040 := by ring
          _ ≤ x ^ 7 / 5040 := by linarith
      have ht9 : x ^ 9 / 362880 ≤ ((divUp y9hi 362880 : ℕ) : ℝ) / S := by
        have h := real_le_divUp y9hi 362880 (by decide)
        calc x ^ 9 / 362880 ≤ ((y9hi : ℝ) / S) / 362880 := by linarith
          _ = ((y9hi : ℝ) / 362880) / S := by ring
          _ ≤ ((divUp y9hi 362880 : ℕ) : ℝ) / S := div_le_div_of_nonneg_right h (le_of_lt hS)
      set val := y + divUp y5hi 120 + divUp y9hi 362880 - y3lo / 6 - y7lo / 5040
      split_ifs with hgt
      · rw [div_self (ne_of_gt hS)]; exact Real.sin_le_one _
      · have hcast : (y : ℝ) + (divUp y5hi 120 : ℝ) + (divUp y9hi 362880 : ℝ) -
            ((y3lo / 6 : ℕ) : ℝ) - ((y7lo / 5040 : ℕ) : ℝ) ≤ (val : ℝ) := by
          have hnat : y + divUp y5hi 120 + divUp y9hi 362880 ≤ val + (y3lo / 6) + (y7lo / 5040) := by omega
          have hreal : (y : ℝ) + (divUp y5hi 120 : ℝ) + (divUp y9hi 362880 : ℝ) ≤
              (val : ℝ) + ((y3lo / 6 : ℕ) : ℝ) + ((y7lo / 5040 : ℕ) : ℝ) := by exact_mod_cast hnat
          linarith
        have hdiv := div_le_div_of_nonneg_right hcast (le_of_lt hS)
        have hrew : ((y : ℝ) + (divUp y5hi 120 : ℝ) + (divUp y9hi 362880 : ℝ) -
            ((y3lo / 6 : ℕ) : ℝ) - ((y7lo / 5040 : ℕ) : ℝ)) / S =
            x + ((divUp y5hi 120 : ℕ) : ℝ) / S + ((divUp y9hi 362880 : ℕ) : ℝ) / S -
            ((y3lo / 6 : ℕ) : ℝ) / S - ((y7lo / 5040 : ℕ) : ℝ) / S := by ring
        linarith

private lemma sinLoTaylor_spec (y : ℕ) (hy : (y : ℝ) / (S : ℝ) ≤ Real.pi / 2) :
    (sinLoTaylor y : ℝ) / (S : ℝ) ≤ Real.sin ((y : ℝ) / (S : ℝ)) := by
  unfold sinLoTaylor
  by_cases hy0 : y = 0
  · subst hy0; simp
  · simp only [beq_iff_eq, hy0, ↓reduceIte, bindNat_eq]
    set y' := if y ≥ 15707964 then 15707963 else y
    have hy'_le : (y' : ℝ) / (S : ℝ) ≤ (y : ℝ) / (S : ℝ) := by
      apply div_le_div_of_nonneg_right _ (le_of_lt S_pos)
      dsimp only [y']; split_ifs with h
      · exact_mod_cast (by omega : 15707963 ≤ y)
      · exact le_rfl
    have hsin_mono : Real.sin ((y' : ℝ) / (S : ℝ)) ≤ Real.sin ((y : ℝ) / (S : ℝ)) := by
      apply Real.sin_le_sin_of_le_of_le_pi_div_two _ hy hy'_le
      have : (0 : ℝ) ≤ (y' : ℝ) / (S : ℝ) := by positivity
      linarith [Real.pi_pos]
    refine le_trans ?_ hsin_mono
    set x : ℝ := (y' : ℝ) / (S : ℝ)
    have hx0 : 0 ≤ x := by positivity
    have hS : (0 : ℝ) < (S : ℝ) := S_pos
    have hpoly := (sin_poly_bounds x hx0).1
    set y2lo := (y' * y') / S
    set y2hi := divUp (y' * y') S
    set y3lo := (y' * y2lo) / S
    set y3hi := divUp (y' * y2hi) S
    set y5lo := (y3lo * y2lo) / S
    set y5hi := divUp (y3hi * y2hi) S
    set y7lo := (y5lo * y2lo) / S
    set y7hi := divUp (y5hi * y2hi) S
    set y9lo := (y7lo * y2lo) / S
    set y9hi := divUp (y7hi * y2hi) S
    set y11hi := divUp (y9hi * y2hi) S
    have h2l : (y2lo : ℝ) / S ≤ x ^ 2 := by simpa [pow_two] using mul_div_S_le y' y' x x hx0 hx0 le_rfl le_rfl
    have h2h : x ^ 2 ≤ (y2hi : ℝ) / S := by simpa [pow_two] using le_mul_divUp_S y' y' x x hx0 hx0 le_rfl le_rfl
    have h3l : (y3lo : ℝ) / S ≤ x ^ 3 := by simpa [pow_succ, mul_comm] using mul_div_S_le y' y2lo x (x ^ 2) hx0 (by positivity) le_rfl h2l
    have h3h : x ^ 3 ≤ (y3hi : ℝ) / S := by simpa [pow_succ, mul_comm] using le_mul_divUp_S y' y2hi x (x ^ 2) hx0 (by positivity) le_rfl h2h
    have h5l : (y5lo : ℝ) / S ≤ x ^ 5 := by
      rw [show x ^ 5 = x ^ 3 * x ^ 2 by ring]
      exact mul_div_S_le y3lo y2lo (x ^ 3) (x ^ 2) (by positivity) (by positivity) h3l h2l
    have h5h : x ^ 5 ≤ (y5hi : ℝ) / S := by
      rw [show x ^ 5 = x ^ 3 * x ^ 2 by ring]
      exact le_mul_divUp_S y3hi y2hi (x ^ 3) (x ^ 2) (by positivity) (by positivity) h3h h2h
    have h7l : (y7lo : ℝ) / S ≤ x ^ 7 := by
      rw [show x ^ 7 = x ^ 5 * x ^ 2 by ring]
      exact mul_div_S_le y5lo y2lo (x ^ 5) (x ^ 2) (by positivity) (by positivity) h5l h2l
    have h7h : x ^ 7 ≤ (y7hi : ℝ) / S := by
      rw [show x ^ 7 = x ^ 5 * x ^ 2 by ring]
      exact le_mul_divUp_S y5hi y2hi (x ^ 5) (x ^ 2) (by positivity) (by positivity) h5h h2h
    have h9l : (y9lo : ℝ) / S ≤ x ^ 9 := by
      rw [show x ^ 9 = x ^ 7 * x ^ 2 by ring]
      exact mul_div_S_le y7lo y2lo (x ^ 7) (x ^ 2) (by positivity) (by positivity) h7l h2l
    have h9h : x ^ 9 ≤ (y9hi : ℝ) / S := by
      rw [show x ^ 9 = x ^ 7 * x ^ 2 by ring]
      exact le_mul_divUp_S y7hi y2hi (x ^ 7) (x ^ 2) (by positivity) (by positivity) h7h h2h
    have h11h : x ^ 11 ≤ (y11hi : ℝ) / S := by
      rw [show x ^ 11 = x ^ 9 * x ^ 2 by ring]
      exact le_mul_divUp_S y9hi y2hi (x ^ 9) (x ^ 2) (by positivity) (by positivity) h9h h2h
    have ht3 : x ^ 3 / 6 ≤ ((divUp y3hi 6 : ℕ) : ℝ) / S := by
      have h := real_le_divUp y3hi 6 (by decide)
      calc x ^ 3 / 6 ≤ ((y3hi : ℝ) / S) / 6 := by linarith
        _ = ((y3hi : ℝ) / 6) / S := by ring
        _ ≤ ((divUp y3hi 6 : ℕ) : ℝ) / S := div_le_div_of_nonneg_right h (le_of_lt hS)
    have ht5 : ((y5lo / 120 : ℕ) : ℝ) / S ≤ x ^ 5 / 120 := by
      have h := div_le_real y5lo 120 (by decide)
      calc ((y5lo / 120 : ℕ) : ℝ) / S ≤ ((y5lo : ℝ) / 120) / S := div_le_div_of_nonneg_right h (le_of_lt hS)
        _ = ((y5lo : ℝ) / S) / 120 := by ring
        _ ≤ x ^ 5 / 120 := by linarith
    have ht7 : x ^ 7 / 5040 ≤ ((divUp y7hi 5040 : ℕ) : ℝ) / S := by
      have h := real_le_divUp y7hi 5040 (by decide)
      calc x ^ 7 / 5040 ≤ ((y7hi : ℝ) / S) / 5040 := by linarith
        _ = ((y7hi : ℝ) / 5040) / S := by ring
        _ ≤ ((divUp y7hi 5040 : ℕ) : ℝ) / S := div_le_div_of_nonneg_right h (le_of_lt hS)
    have ht9 : ((y9lo / 362880 : ℕ) : ℝ) / S ≤ x ^ 9 / 362880 := by
      have h := div_le_real y9lo 362880 (by decide)
      calc ((y9lo / 362880 : ℕ) : ℝ) / S ≤ ((y9lo : ℝ) / 362880) / S := div_le_div_of_nonneg_right h (le_of_lt hS)
        _ = ((y9lo : ℝ) / S) / 362880 := by ring
        _ ≤ x ^ 9 / 362880 := by linarith
    have ht11 : x ^ 11 / 39916800 ≤ ((divUp y11hi 39916800 : ℕ) : ℝ) / S := by
      have h := real_le_divUp y11hi 39916800 (by decide)
      calc x ^ 11 / 39916800 ≤ ((y11hi : ℝ) / S) / 39916800 := by linarith
        _ = ((y11hi : ℝ) / 39916800) / S := by ring
        _ ≤ ((divUp y11hi 39916800 : ℕ) : ℝ) / S := div_le_div_of_nonneg_right h (le_of_lt hS)
    set pos := y' + y5lo / 120 + y9lo / 362880
    set neg := divUp y3hi 6 + divUp y7hi 5040 + divUp y11hi 39916800
    by_cases hpn : pos ≤ neg
    · have : pos - neg = 0 := Nat.sub_eq_zero_of_le hpn
      rw [this]; simp only [Nat.cast_zero, zero_div]
      exact Real.sin_nonneg_of_nonneg_of_le_pi hx0 (by linarith [Real.pi_pos])
    · push Not at hpn
      rw [Nat.cast_sub (le_of_lt hpn)]
      have hrew : ((pos : ℝ) - (neg : ℝ)) / S =
          x + ((y5lo / 120 : ℕ) : ℝ) / S + ((y9lo / 362880 : ℕ) : ℝ) / S -
          ((divUp y3hi 6 : ℕ) : ℝ) / S - ((divUp y7hi 5040 : ℕ) : ℝ) / S -
          ((divUp y11hi 39916800 : ℕ) : ℝ) / S := by
        simp only [pos, neg, Nat.cast_add]; ring
      rw [hrew]; linarith

private lemma sinPiRatHiTaylor_spec (p q : ℕ) (hq : 0 < q) :
    Real.sin (Real.pi * (p : ℝ) / (q : ℝ)) ≤ (sinPiRatHiTaylor p q : ℝ) / (S : ℝ) := by
  unfold sinPiRatHiTaylor
  split_ifs with h
  · rw [div_self (ne_of_gt S_pos)]; exact Real.sin_le_one _
  · push Not at h
    have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    have harg : Real.pi * (p : ℝ) / (q : ℝ) ≤ ((divUp (PI_HI * p) q : ℕ) : ℝ) / (S : ℝ) := by
      have h1 := pi_le_hi
      have h2 := real_le_divUp (PI_HI * p) q hq
      calc Real.pi * (p : ℝ) / (q : ℝ)
          ≤ ((PI_HI : ℝ) / (S : ℝ)) * (p : ℝ) / (q : ℝ) := by
            apply div_le_div_of_nonneg_right _ (le_of_lt hqR)
            exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg p)
        _ = ((PI_HI * p : ℕ) : ℝ) / (q : ℝ) / (S : ℝ) := by push_cast; ring
        _ ≤ ((divUp (PI_HI * p) q : ℕ) : ℝ) / (S : ℝ) :=
            div_le_div_of_nonneg_right h2 (le_of_lt S_pos)
    by_cases hbig : ((divUp (PI_HI * p) q : ℕ) : ℝ) / (S : ℝ) ≤ Real.pi / 2
    · refine le_trans ?_ (sinHiTaylor_spec (divUp (PI_HI * p) q))
      apply Real.sin_le_sin_of_le_of_le_pi_div_two _ hbig harg
      have : (0 : ℝ) ≤ Real.pi * (p : ℝ) / (q : ℝ) := by positivity
      linarith [Real.pi_pos]
    · push Not at hbig
      have hge : divUp (PI_HI * p) q ≥ 15707964 := by
        have hpi := pi_lo_le
        unfold PI_LO S at hpi
        unfold S at hbig
        have : (15707963 : ℝ) < ((divUp (PI_HI * p) q : ℕ) : ℝ) := by linarith
        have : (15707963 : ℕ) < divUp (PI_HI * p) q := by exact_mod_cast this
        omega
      have hval : sinHiTaylor (divUp (PI_HI * p) q) = S := by
        unfold sinHiTaylor
        have hne : divUp (PI_HI * p) q ≠ 0 := by omega
        simp [hne, hge]
      rw [hval, div_self (ne_of_gt S_pos)]
      exact Real.sin_le_one _

private lemma sinPiRatLoTaylor_spec (p q : ℕ) (hq : 0 < q) (hpq : 2 * p ≤ q) :
    (sinPiRatLoTaylor p q : ℝ) / (S : ℝ) ≤ Real.sin (Real.pi * (p : ℝ) / (q : ℝ)) := by
  unfold sinPiRatLoTaylor
  by_cases hp0 : p = 0
  · subst hp0; simp
  · simp only [beq_iff_eq, hp0, ↓reduceIte]
    have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    have hle_half : Real.pi * (p : ℝ) / (q : ℝ) ≤ Real.pi / 2 := by
      have hpqR : 2 * (p : ℝ) ≤ (q : ℝ) := by exact_mod_cast hpq
      rw [div_le_div_iff₀ hqR (by norm_num : (0 : ℝ) < 2)]
      nlinarith [Real.pi_pos]
    split_ifs with h2
    · have heq : 2 * p = q := by omega
      have harg : Real.pi * (p : ℝ) / (q : ℝ) = Real.pi / 2 := by
        have : (q : ℝ) = 2 * (p : ℝ) := by exact_mod_cast heq.symm
        rw [this]; field_simp
      rw [harg]
      refine le_trans (sinLoTaylor_spec 15707963 ?_) (Real.sin_le_sin_of_le_of_le_pi_div_two ?_ le_rfl ?_)
      · have := pi_lo_le; norm_num [PI_LO, S] at this ⊢; linarith
      · norm_num [S]; linarith [Real.pi_pos]
      · have := pi_lo_le; norm_num [PI_LO, S] at this ⊢; linarith
    · have harg : (((PI_LO * p) / q : ℕ) : ℝ) / (S : ℝ) ≤ Real.pi * (p : ℝ) / (q : ℝ) := by
        have h1 := pi_lo_le
        have h2 := div_le_real (PI_LO * p) q hq
        calc (((PI_LO * p) / q : ℕ) : ℝ) / (S : ℝ)
            ≤ ((PI_LO * p : ℕ) : ℝ) / (q : ℝ) / (S : ℝ) :=
              div_le_div_of_nonneg_right h2 (le_of_lt S_pos)
          _ = ((PI_LO : ℝ) / (S : ℝ)) * (p : ℝ) / (q : ℝ) := by push_cast; ring
          _ ≤ Real.pi * (p : ℝ) / (q : ℝ) := by
              apply div_le_div_of_nonneg_right _ (le_of_lt hqR)
              exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg p)
      refine le_trans (sinLoTaylor_spec ((PI_LO * p) / q) (le_trans harg hle_half)) ?_
      apply Real.sin_le_sin_of_le_of_le_pi_div_two _ hle_half harg
      have : (0 : ℝ) ≤ (((PI_LO * p) / q : ℕ) : ℝ) / (S : ℝ) := by positivity
      linarith [Real.pi_pos]

/-- 128-bin balanced binary-tree lower-bound table for `S * sin (pi * i / 256)` (`0 ≤ i ≤ 128`). -/
def sLoTab (i : ℕ) : ℕ :=
  (if Nat.blt i 64 then (if Nat.blt i 32 then (if Nat.blt i 16 then (if Nat.blt i 8 then (if Nat.blt i 4 then (if Nat.blt i 2 then (if Nat.blt i 1 then 0 else 122712) else (if Nat.blt i 3 then 245409 else 368069)) else (if Nat.blt i 6 then (if Nat.blt i 5 then 490673 else 613204) else (if Nat.blt i 7 then 735642 else 857970))) else (if Nat.blt i 12 then (if Nat.blt i 10 then (if Nat.blt i 9 then 980167 else 1102219) else (if Nat.blt i 11 then 1224103 else 1345804)) else (if Nat.blt i 14 then (if Nat.blt i 13 then 1467301 else 1588577) else (if Nat.blt i 15 then 1709615 else 1830395)))) else (if Nat.blt i 24 then (if Nat.blt i 20 then (if Nat.blt i 18 then (if Nat.blt i 17 then 1950900 else 2071109) else (if Nat.blt i 19 then 2191009 else 2310577)) else (if Nat.blt i 22 then (if Nat.blt i 21 then 2429799 else 2548653) else (if Nat.blt i 23 then 2667125 else 2785194))) else (if Nat.blt i 28 then (if Nat.blt i 26 then (if Nat.blt i 25 then 2902844 else 3020056) else (if Nat.blt i 27 then 3136814 else 3253100)) else (if Nat.blt i 30 then (if Nat.blt i 29 then 3368895 else 3484184) else (if Nat.blt i 31 then 3598947 else 3713169))))) else (if Nat.blt i 48 then (if Nat.blt i 40 then (if Nat.blt i 36 then (if Nat.blt i 34 then (if Nat.blt i 33 then 3826832 else 3939917) else (if Nat.blt i 35 then 4052409 else 4164293)) else (if Nat.blt i 38 then (if Nat.blt i 37 then 4275548 else 4386160) else (if Nat.blt i 39 then 4496110 else 4605383))) else (if Nat.blt i 44 then (if Nat.blt i 42 then (if Nat.blt i 41 then 4713965 else 4821834) else (if Nat.blt i 43 then 4928979 else 5035380)) else (if Nat.blt i 46 then (if Nat.blt i 45 then 5141024 else 5245893) else (if Nat.blt i 47 then 5349973 else 5453246)))) else (if Nat.blt i 56 then (if Nat.blt i 52 then (if Nat.blt i 50 then (if Nat.blt i 49 then 5555699 else 5657314) else (if Nat.blt i 51 then 5758079 else 5857975)) else (if Nat.blt i 54 then (if Nat.blt i 53 then 5956989 else 6055107) else (if Nat.blt i 55 then 6152312 else 6248591))) else (if Nat.blt i 60 then (if Nat.blt i 58 then (if Nat.blt i 57 then 6343929 else 6438313) else (if Nat.blt i 59 then 6531725 else 6624155)) else (if Nat.blt i 62 then (if Nat.blt i 61 then 6715586 else 6806007) else (if Nat.blt i 63 then 6895402 else 6983760)))))) else (if Nat.blt i 96 then (if Nat.blt i 80 then (if Nat.blt i 72 then (if Nat.blt i 68 then (if Nat.blt i 66 then (if Nat.blt i 65 then 7071065 else 7157305) else (if Nat.blt i 67 then 7242468 else 7326538)) else (if Nat.blt i 70 then (if Nat.blt i 69 then 7409507 else 7491360) else (if Nat.blt i 71 then 7572086 else 7651668))) else (if Nat.blt i 76 then (if Nat.blt i 74 then (if Nat.blt i 73 then 7730101 else 7807369) else (if Nat.blt i 75 then 7883461 else 7958366)) else (if Nat.blt i 78 then (if Nat.blt i 77 then 8032072 else 8104569) else (if Nat.blt i 79 then 8175844 else 8245889)))) else (if Nat.blt i 88 then (if Nat.blt i 84 then (if Nat.blt i 82 then (if Nat.blt i 81 then 8314692 else 8382245) else (if Nat.blt i 83 then 8448532 else 8513549)) else (if Nat.blt i 86 then (if Nat.blt i 85 then 8577283 else 8639726) else (if Nat.blt i 87 then 8700866 else 8760698))) else (if Nat.blt i 92 then (if Nat.blt i 90 then (if Nat.blt i 89 then 8819210 else 8876393) else (if Nat.blt i 91 then 8932240 else 8986742)) else (if Nat.blt i 94 then (if Nat.blt i 93 then 9039890 else 9091676) else (if Nat.blt i 95 then 9142094 else 9191135))))) else (if Nat.blt i 112 then (if Nat.blt i 104 then (if Nat.blt i 100 then (if Nat.blt i 98 then (if Nat.blt i 97 then 9238793 else 9285059) else (if Nat.blt i 99 then 9329926 else 9373386)) else (if Nat.blt i 102 then (if Nat.blt i 101 then 9415438 else 9456071) else (if Nat.blt i 103 then 9495279 else 9533057))) else (if Nat.blt i 108 then (if Nat.blt i 106 then (if Nat.blt i 105 then 9569401 else 9604301) else (if Nat.blt i 107 then 9637758 else 9669761)) else (if Nat.blt i 110 then (if Nat.blt i 109 then 9700310 else 9729397) else (if Nat.blt i 111 then 9757019 else 9783170)))) else (if Nat.blt i 120 then (if Nat.blt i 116 then (if Nat.blt i 114 then (if Nat.blt i 113 then 9807849 else 9831052) else (if Nat.blt i 115 then 9852772 else 9873011)) else (if Nat.blt i 118 then (if Nat.blt i 117 then 9891761 else 9909023) else (if Nat.blt i 119 then 9924793 else 9939067))) else (if Nat.blt i 124 then (if Nat.blt i 122 then (if Nat.blt i 121 then 9951845 else 9963124) else (if Nat.blt i 123 then 9972902 else 9981177)) else (if Nat.blt i 126 then (if Nat.blt i 125 then 9987952 else 9993222) else (if Nat.blt i 127 then 9996985 else (if Nat.blt i 128 then 9999243 else 9999998))))))))

/-- 128-bin balanced binary-tree upper-bound table for `S * sin (pi * i / 256)` (`0 ≤ i ≤ 128`). -/
def sHiTab (i : ℕ) : ℕ :=
  (if Nat.blt i 64 then (if Nat.blt i 32 then (if Nat.blt i 16 then (if Nat.blt i 8 then (if Nat.blt i 4 then (if Nat.blt i 2 then (if Nat.blt i 1 then 0 else 122718) else (if Nat.blt i 3 then 245415 else 368075)) else (if Nat.blt i 6 then (if Nat.blt i 5 then 490679 else 613210) else (if Nat.blt i 7 then 735648 else 857976))) else (if Nat.blt i 12 then (if Nat.blt i 10 then (if Nat.blt i 9 then 980173 else 1102225) else (if Nat.blt i 11 then 1224109 else 1345810)) else (if Nat.blt i 14 then (if Nat.blt i 13 then 1467307 else 1588584) else (if Nat.blt i 15 then 1709621 else 1830401)))) else (if Nat.blt i 24 then (if Nat.blt i 20 then (if Nat.blt i 18 then (if Nat.blt i 17 then 1950906 else 2071116) else (if Nat.blt i 19 then 2191015 else 2310583)) else (if Nat.blt i 22 then (if Nat.blt i 21 then 2429805 else 2548659) else (if Nat.blt i 23 then 2667131 else 2785200))) else (if Nat.blt i 28 then (if Nat.blt i 26 then (if Nat.blt i 25 then 2902850 else 3020062) else (if Nat.blt i 27 then 3136821 else 3253106)) else (if Nat.blt i 30 then (if Nat.blt i 29 then 3368902 else 3484190) else (if Nat.blt i 31 then 3598953 else 3713175))))) else (if Nat.blt i 48 then (if Nat.blt i 40 then (if Nat.blt i 36 then (if Nat.blt i 34 then (if Nat.blt i 33 then 3826838 else 3939923) else (if Nat.blt i 35 then 4052415 else 4164299)) else (if Nat.blt i 38 then (if Nat.blt i 37 then 4275554 else 4386166) else (if Nat.blt i 39 then 4496116 else 4605390))) else (if Nat.blt i 44 then (if Nat.blt i 42 then (if Nat.blt i 41 then 4713971 else 4821841) else (if Nat.blt i 43 then 4928985 else 5035386)) else (if Nat.blt i 46 then (if Nat.blt i 45 then 5141031 else 5245899) else (if Nat.blt i 47 then 5349979 else 5453252)))) else (if Nat.blt i 56 then (if Nat.blt i 52 then (if Nat.blt i 50 then (if Nat.blt i 49 then 5555705 else 5657320) else (if Nat.blt i 51 then 5758086 else 5857981)) else (if Nat.blt i 54 then (if Nat.blt i 53 then 5956996 else 6055113) else (if Nat.blt i 55 then 6152318 else 6248597))) else (if Nat.blt i 60 then (if Nat.blt i 58 then (if Nat.blt i 57 then 6343935 else 6438319) else (if Nat.blt i 59 then 6531731 else 6624161)) else (if Nat.blt i 62 then (if Nat.blt i 61 then 6715592 else 6806013) else (if Nat.blt i 63 then 6895408 else 6983765)))))) else (if Nat.blt i 96 then (if Nat.blt i 80 then (if Nat.blt i 72 then (if Nat.blt i 68 then (if Nat.blt i 66 then (if Nat.blt i 65 then 7071070 else 7157311) else (if Nat.blt i 67 then 7242474 else 7326545)) else (if Nat.blt i 70 then (if Nat.blt i 69 then 7409513 else 7491367) else (if Nat.blt i 71 then 7572092 else 7651675))) else (if Nat.blt i 76 then (if Nat.blt i 74 then (if Nat.blt i 73 then 7730107 else 7807375) else (if Nat.blt i 75 then 7883467 else 7958371)) else (if Nat.blt i 78 then (if Nat.blt i 77 then 8032079 else 8104575) else (if Nat.blt i 79 then 8175852 else 8245895)))) else (if Nat.blt i 88 then (if Nat.blt i 84 then (if Nat.blt i 82 then (if Nat.blt i 81 then 8314698 else 8382250) else (if Nat.blt i 83 then 8448538 else 8513555)) else (if Nat.blt i 86 then (if Nat.blt i 85 then 8577289 else 8639731) else (if Nat.blt i 87 then 8700873 else 8760703))) else (if Nat.blt i 92 then (if Nat.blt i 90 then (if Nat.blt i 89 then 8819216 else 8876399) else (if Nat.blt i 91 then 8932246 else 8986748)) else (if Nat.blt i 94 then (if Nat.blt i 93 then 9039896 else 9091683) else (if Nat.blt i 95 then 9142100 else 9191142))))) else (if Nat.blt i 112 then (if Nat.blt i 104 then (if Nat.blt i 100 then (if Nat.blt i 98 then (if Nat.blt i 97 then 9238799 else 9285065) else (if Nat.blt i 99 then 9329933 else 9373395)) else (if Nat.blt i 102 then (if Nat.blt i 101 then 9415445 else 9456078) else (if Nat.blt i 103 then 9495287 else 9533065))) else (if Nat.blt i 108 then (if Nat.blt i 106 then (if Nat.blt i 105 then 9569409 else 9604310) else (if Nat.blt i 107 then 9637767 else 9669772)) else (if Nat.blt i 110 then (if Nat.blt i 109 then 9700321 else 9729408) else (if Nat.blt i 111 then 9757031 else 9783182)))) else (if Nat.blt i 120 then (if Nat.blt i 116 then (if Nat.blt i 114 then (if Nat.blt i 113 then 9807863 else 9831066) else (if Nat.blt i 115 then 9852788 else 9873028)) else (if Nat.blt i 118 then (if Nat.blt i 117 then 9891779 else 9909041) else (if Nat.blt i 119 then 9924812 else 9939088))) else (if Nat.blt i 124 then (if Nat.blt i 122 then (if Nat.blt i 121 then 9951867 else 9963148) else (if Nat.blt i 123 then 9972928 else 9981206)) else (if Nat.blt i 126 then (if Nat.blt i 125 then 9987982 else 9993254) else (if Nat.blt i 127 then 9997021 else (if Nat.blt i 128 then 9999282 else 10000000))))))))

private theorem sLoTab_cert :
    (List.range 129).all (fun i => Nat.ble (sLoTab i) (sinPiRatLoTaylor i 256)) = true := by
  decide

private theorem sLoTab_mono_cert :
    (List.range 128).all (fun i => Nat.ble (sLoTab i) (sLoTab (i + 1))) = true := by
  decide

private theorem sHiTab_cert :
    (List.range 129).all (fun i => Nat.ble (sinPiRatHiTaylor i 256) (sHiTab i)) = true := by
  decide

private theorem sHiTab_mono_cert :
    (List.range 128).all (fun i => Nat.ble (sHiTab i) (sHiTab (i + 1))) = true := by
  decide

private lemma sLoTab_le_sin (i : ℕ) (hi : i ≤ 128) :
    (sLoTab i : ℝ) / (S : ℝ) ≤ Real.sin (Real.pi * (i : ℝ) / 256) := by
  have hall := List.all_eq_true.mp sLoTab_cert i (List.mem_range.mpr (by omega))
  have hle : sLoTab i ≤ sinPiRatLoTaylor i 256 := Nat.ble_eq.mp hall
  have h1 : (sLoTab i : ℝ) / (S : ℝ) ≤ (sinPiRatLoTaylor i 256 : ℝ) / (S : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hle) (le_of_lt S_pos)
  exact le_trans h1 (by simpa using sinPiRatLoTaylor_spec i 256 (by decide) (by omega))

private lemma sLoTab_mono (i : ℕ) (hi : i < 128) : sLoTab i ≤ sLoTab (i + 1) :=
  Nat.ble_eq.mp (List.all_eq_true.mp sLoTab_mono_cert i (List.mem_range.mpr hi))

private lemma sin_le_sHiTab (i : ℕ) (hi : i ≤ 128) :
    Real.sin (Real.pi * (i : ℝ) / 256) ≤ (sHiTab i : ℝ) / (S : ℝ) := by
  have hall := List.all_eq_true.mp sHiTab_cert i (List.mem_range.mpr (by omega))
  have hle : sinPiRatHiTaylor i 256 ≤ sHiTab i := Nat.ble_eq.mp hall
  have h1 : (sinPiRatHiTaylor i 256 : ℝ) / (S : ℝ) ≤ (sHiTab i : ℝ) / (S : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hle) (le_of_lt S_pos)
  exact le_trans (by simpa using sinPiRatHiTaylor_spec i 256 (by decide)) h1

private lemma sHiTab_mono (i : ℕ) (hi : i < 128) : sHiTab i ≤ sHiTab (i + 1) :=
  Nat.ble_eq.mp (List.all_eq_true.mp sHiTab_mono_cert i (List.mem_range.mpr hi))

/-- Fast pure-kernel lower bound for `S * sin (pi * p / q)` via 128-bin PWL interpolation. -/
def sinFastLo (p q : ℕ) : ℕ :=
  match p with
  | 0 => 0
  | _ =>
    if Nat.ble q (2 * p) then sLoTab 128
    else
      bindNat ((p * 256) / q) fun i =>
      bindNat (sLoTab i) fun ya =>
      bindNat (sLoTab (i + 1)) fun yb =>
      ya + ((yb - ya) * (p * 256 - i * q)) / q

/-- Fast pure-kernel upper bound for `S * sin (pi * p / q)` via 128-bin PWL interpolation
plus scaled concavity remainder `divUp (189 * yb) S`. -/
def sinFastHi (p q : ℕ) : ℕ :=
  if Nat.ble q (2 * p) then S
  else
    bindNat ((p * 256) / q) fun i =>
    bindNat (sHiTab i) fun ya =>
    bindNat (sHiTab (i + 1)) fun yb =>
    bindNat (ya + ((yb - ya) * (p * 256 - i * q) + q - 1) / q + divUp (189 * yb) S) fun v =>
    if Nat.blt S v then S else v

/-- Soundness of `sinFastLo` on `[0, 1 / 2]`. -/
theorem sinFastLo_spec (p q : ℕ) (hq : 0 < q) (hpq : 2 * p ≤ q) :
    (sinFastLo p q : ℝ) / (S : ℝ) ≤ Real.sin (Real.pi * (p : ℝ) / (q : ℝ)) := by
  cases p with
  | zero => simp [sinFastLo]
  | succ p =>
    unfold sinFastLo
    have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    by_cases hge : q ≤ 2 * (p + 1)
    · have hble : Nat.ble q (2 * (p + 1)) = true := Nat.ble_eq.mpr hge
      simp only [hble, ↓reduceIte]
      have heq : 2 * (p + 1) = q := by omega
      have harg : Real.pi * ((p + 1 : ℕ) : ℝ) / (q : ℝ) = Real.pi * (128 : ℝ) / 256 := by
        have hqeq : (q : ℝ) = 2 * ((p + 1 : ℕ) : ℝ) := by exact_mod_cast heq.symm
        rw [hqeq]; field_simp; ring
      rw [harg]
      exact sLoTab_le_sin 128 le_rfl
    · have hble : Nat.ble q (2 * (p + 1)) = false := Bool.eq_false_iff.mpr fun h => hge (Nat.ble_eq.mp h)
      simp only [hble, Bool.false_eq_true, ↓reduceIte, bindNat_eq]
      set i := ((p + 1) * 256) / q
      have hi_lt : i < 128 := by
        dsimp only [i]
        exact (Nat.div_lt_iff_lt_mul hq).mpr (by omega)
      have hmul_le : i * q ≤ (p + 1) * 256 := by
        dsimp only [i]; rw [Nat.mul_comm]; exact Nat.mul_div_le _ _
      have hlt_mul : (p + 1) * 256 < (i + 1) * q := by
        dsimp only [i]
        have h1 := Nat.lt_div_mul_add (a := (p + 1) * 256) hq
        linarith
      have hya_le : sLoTab i ≤ sLoTab (i + 1) := sLoTab_mono i hi_lt
      set a : ℝ := Real.pi * (i : ℝ) / 256
      set b : ℝ := Real.pi * ((i + 1 : ℕ) : ℝ) / 256
      set x : ℝ := Real.pi * ((p + 1 : ℕ) : ℝ) / (q : ℝ)
      have hab : a < b := by
        dsimp only [a, b]; push_cast
        have : (i : ℝ) < (i : ℝ) + 1 := by linarith
        nlinarith [Real.pi_pos]
      have hax : a ≤ x := by
        dsimp only [a, x]
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 256) hqR]
        have hR : ((i * q : ℕ) : ℝ) ≤ (((p + 1) * 256 : ℕ) : ℝ) := by exact_mod_cast hmul_le
        push_cast at hR ⊢; nlinarith [Real.pi_pos]
      have hxb : x ≤ b := by
        dsimp only [x, b]
        rw [div_le_div_iff₀ hqR (by norm_num : (0 : ℝ) < 256)]
        have hR : (((p + 1) * 256 : ℕ) : ℝ) ≤ (((i + 1) * q : ℕ) : ℝ) := by exact_mod_cast (le_of_lt hlt_mul)
        push_cast at hR ⊢; nlinarith [Real.pi_pos]
      have hanti : AntitoneOn Real.cos (Set.Icc a b) := by
        intro u hu v hv huv
        apply Real.cos_le_cos_of_nonneg_of_le_pi _ _ huv
        · have : 0 ≤ a := by dsimp only [a]; positivity
          linarith [hu.1]
        · have hb_le : b ≤ Real.pi / 2 := by
            dsimp only [b]
            have : ((i + 1 : ℕ) : ℝ) ≤ 128 := by exact_mod_cast (by omega : i + 1 ≤ 128)
            nlinarith [Real.pi_pos]
          linarith [hv.2, Real.pi_pos]
      have hchord := chord_le_of_deriv_anti hab hax hxb (fun t _ => Real.hasDerivAt_cos t |> fun _ => Real.hasDerivAt_sin t) hanti
      have hfrac : (x - a) / (b - a) = (((p + 1) * 256 - i * q : ℕ) : ℝ) / (q : ℝ) := by
        dsimp only [a, b, x]
        rw [Nat.cast_sub hmul_le]
        push_cast
        field_simp [ne_of_gt hqR, ne_of_gt Real.pi_pos]
        ring
      have hdiv_le : ((((sLoTab (i + 1) - sLoTab i) * ((p + 1) * 256 - i * q)) / q : ℕ) : ℝ) ≤
          ((sLoTab (i + 1) : ℝ) - (sLoTab i : ℝ)) * (((p + 1) * 256 - i * q : ℕ) : ℝ) / (q : ℝ) := by
        have h := div_le_real ((sLoTab (i + 1) - sLoTab i) * ((p + 1) * 256 - i * q)) q hq
        rw [Nat.cast_mul, Nat.cast_sub hya_le] at h
        exact h
      have hfrac_nn : 0 ≤ (x - a) / (b - a) := div_nonneg (sub_nonneg.mpr hax) (sub_pos.mpr hab).le
      have hfrac_le1 : (x - a) / (b - a) ≤ 1 := (div_le_one (sub_pos.mpr hab)).mpr (by linarith)
      have ha_bd := sLoTab_le_sin i (by omega)
      have hb_bd := sLoTab_le_sin (i + 1) (by omega)
      have hlin : ((sLoTab i : ℝ) / (S : ℝ)) + ((sLoTab (i + 1) : ℝ) / (S : ℝ) - (sLoTab i : ℝ) / (S : ℝ)) *
            ((x - a) / (b - a)) ≤ Real.sin a + (Real.sin b - Real.sin a) * ((x - a) / (b - a)) := by
        have h1 : (1 - (x - a) / (b - a)) * ((sLoTab i : ℝ) / (S : ℝ)) ≤
            (1 - (x - a) / (b - a)) * Real.sin a :=
          mul_le_mul_of_nonneg_left ha_bd (by linarith)
        have h2 : ((x - a) / (b - a)) * ((sLoTab (i + 1) : ℝ) / (S : ℝ)) ≤
            ((x - a) / (b - a)) * Real.sin b :=
          mul_le_mul_of_nonneg_left hb_bd hfrac_nn
        linarith
      have hstep : ((sLoTab i + ((sLoTab (i + 1) - sLoTab i) * ((p + 1) * 256 - i * q)) / q : ℕ) : ℝ) / (S : ℝ) ≤
          (sLoTab i : ℝ) / (S : ℝ) + ((sLoTab (i + 1) : ℝ) / (S : ℝ) - (sLoTab i : ℝ) / (S : ℝ)) * ((x - a) / (b - a)) := by
        rw [Nat.cast_add, add_div]
        apply add_le_add le_rfl
        rw [hfrac]
        have h1 := div_le_div_of_nonneg_right hdiv_le (le_of_lt S_pos)
        linarith [show ((sLoTab (i + 1) : ℝ) / (S : ℝ) - (sLoTab i : ℝ) / (S : ℝ)) *
            (((p + 1) * 256 - i * q : ℕ) : ℝ) / (q : ℝ) =
            ((sLoTab (i + 1) : ℝ) - (sLoTab i : ℝ)) * (((p + 1) * 256 - i * q : ℕ) : ℝ) / (q : ℝ) / (S : ℝ) by ring,
          show ((sLoTab (i + 1) : ℝ) / (S : ℝ) - (sLoTab i : ℝ) / (S : ℝ)) *
            ((((p + 1) * 256 - i * q : ℕ) : ℝ) / (q : ℝ)) =
            ((sLoTab (i + 1) : ℝ) / (S : ℝ) - (sLoTab i : ℝ) / (S : ℝ)) *
            (((p + 1) * 256 - i * q : ℕ) : ℝ) / (q : ℝ) by ring]
      exact le_trans (le_trans hstep hlin) hchord

/-- Soundness of `sinFastHi` for any `p : ℕ` and `q > 0`. -/
theorem sinFastHi_spec (p q : ℕ) (hq : 0 < q) :
    Real.sin (Real.pi * (p : ℝ) / (q : ℝ)) ≤ (sinFastHi p q : ℝ) / (S : ℝ) := by
  unfold sinFastHi
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  by_cases hge : q ≤ 2 * p
  · have hble : Nat.ble q (2 * p) = true := Nat.ble_eq.mpr hge
    simp only [hble, ↓reduceIte, div_self (ne_of_gt S_pos)]
    exact Real.sin_le_one _
  · have hble : Nat.ble q (2 * p) = false := Bool.eq_false_iff.mpr fun h => hge (Nat.ble_eq.mp h)
    simp only [hble, Bool.false_eq_true, ↓reduceIte, bindNat_eq]
    set i := (p * 256) / q
    set ya := sHiTab i
    set yb := sHiTab (i + 1)
    set v := ya + ((yb - ya) * (p * 256 - i * q) + q - 1) / q + divUp (189 * yb) S
    by_cases hcap : S < v
    · have hblt : Nat.blt S v = true := Nat.blt_eq.mpr hcap
      simp only [hblt, ↓reduceIte, div_self (ne_of_gt S_pos)]
      exact Real.sin_le_one _
    · have hblt : Nat.blt S v = false := Bool.eq_false_iff.mpr fun h => hcap (Nat.blt_eq.mp h)
      simp only [hblt, Bool.false_eq_true, ↓reduceIte]
      have hi_lt : i < 128 := (Nat.div_lt_iff_lt_mul hq).mpr (by omega)
      have hmul_le : i * q ≤ p * 256 := by dsimp only [i]; rw [Nat.mul_comm]; exact Nat.mul_div_le _ _
      have hlt_mul : p * 256 < (i + 1) * q := by
        dsimp only [i]
        have h1 := Nat.lt_div_mul_add (a := p * 256) hq
        linarith
      have hya_le : ya ≤ yb := sHiTab_mono i hi_lt
      set a : ℝ := Real.pi * (i : ℝ) / 256
      set b : ℝ := Real.pi * ((i + 1 : ℕ) : ℝ) / 256
      set x : ℝ := Real.pi * (p : ℝ) / (q : ℝ)
      have ha0 : 0 ≤ a := by dsimp only [a]; positivity
      have hab : a < b := by dsimp only [a, b]; push_cast; nlinarith [Real.pi_pos]
      have hb_le : b ≤ Real.pi / 2 := by
        dsimp only [b]
        have : ((i + 1 : ℕ) : ℝ) ≤ 128 := by exact_mod_cast (by omega : i + 1 ≤ 128)
        nlinarith [Real.pi_pos]
      have hax : a ≤ x := by
        dsimp only [a, x]
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 256) hqR]
        have hR : ((i * q : ℕ) : ℝ) ≤ ((p * 256 : ℕ) : ℝ) := by exact_mod_cast hmul_le
        push_cast at hR; nlinarith [Real.pi_pos]
      have hxb : x ≤ b := by
        dsimp only [x, b]
        rw [div_le_div_iff₀ hqR (by norm_num : (0 : ℝ) < 256)]
        have hR : ((p * 256 : ℕ) : ℝ) ≤ (((i + 1) * q : ℕ) : ℝ) := by exact_mod_cast (le_of_lt hlt_mul)
        push_cast at hR ⊢; nlinarith [Real.pi_pos]
      have hgap := sin_le_chord_add_gap ha0 hab hb_le hax hxb
      have hfrac : (x - a) / (b - a) = ((p * 256 - i * q : ℕ) : ℝ) / (q : ℝ) := by
        dsimp only [a, b, x]
        rw [Nat.cast_sub hmul_le]; push_cast
        field_simp [ne_of_gt hqR, ne_of_gt Real.pi_pos]; ring
      have hfrac_nn : 0 ≤ (x - a) / (b - a) := div_nonneg (sub_nonneg.mpr hax) (sub_pos.mpr hab).le
      have hfrac_le1 : (x - a) / (b - a) ≤ 1 := (div_le_one (sub_pos.mpr hab)).mpr (by linarith)
      have ha_bd := sin_le_sHiTab i (by omega)
      have hb_bd := sin_le_sHiTab (i + 1) (by omega)
      have hlin : Real.sin a + (Real.sin b - Real.sin a) * ((x - a) / (b - a)) ≤
          (ya : ℝ) / (S : ℝ) + ((yb : ℝ) / (S : ℝ) - (ya : ℝ) / (S : ℝ)) * ((x - a) / (b - a)) := by
        have h1 : (1 - (x - a) / (b - a)) * Real.sin a ≤ (1 - (x - a) / (b - a)) * ((ya : ℝ) / (S : ℝ)) :=
          mul_le_mul_of_nonneg_left ha_bd (by linarith)
        have h2 : ((x - a) / (b - a)) * Real.sin b ≤ ((x - a) / (b - a)) * ((yb : ℝ) / (S : ℝ)) :=
          mul_le_mul_of_nonneg_left hb_bd hfrac_nn
        linarith
      have hba_eq : (b - a) ^ 2 / 8 = Real.pi ^ 2 / 524288 := by
        dsimp only [a, b]; push_cast; ring
      have hpi2 : Real.pi ^ 2 / 524288 ≤ (189 : ℝ) / (S : ℝ) := by
        have hpi := pi_le_hi
        norm_num [PI_HI, S] at hpi ⊢
        nlinarith [Real.pi_pos]
      have hrem : ((b - a) ^ 2 / 8) * Real.sin b ≤ (divUp (189 * yb) S : ℝ) / (S : ℝ) := by
        rw [hba_eq]
        have hsinb_nn : 0 ≤ Real.sin b :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
        exact le_mul_divUp_S 189 yb (Real.pi ^ 2 / 524288) (Real.sin b) (by positivity) hsinb_nn hpi2 hb_bd
      have hceil : ((yb : ℝ) / (S : ℝ) - (ya : ℝ) / (S : ℝ)) * ((x - a) / (b - a)) ≤
          ((((yb - ya) * (p * 256 - i * q) + q - 1) / q : ℕ) : ℝ) / (S : ℝ) := by
        rw [hfrac]
        have hdu := real_le_divUp ((yb - ya) * (p * 256 - i * q)) q hq
        unfold divUp at hdu
        rw [Nat.cast_mul, Nat.cast_sub hya_le] at hdu
        have h1 := div_le_div_of_nonneg_right hdu (le_of_lt S_pos)
        linarith [show ((yb : ℝ) / (S : ℝ) - (ya : ℝ) / (S : ℝ)) * (((p * 256 - i * q : ℕ) : ℝ) / (q : ℝ)) =
            ((yb : ℝ) - (ya : ℝ)) * ((p * 256 - i * q : ℕ) : ℝ) / (q : ℝ) / (S : ℝ) by ring]
      have hv_eq : (v : ℝ) / (S : ℝ) = (ya : ℝ) / (S : ℝ) +
          ((((yb - ya) * (p * 256 - i * q) + q - 1) / q : ℕ) : ℝ) / (S : ℝ) +
          (divUp (189 * yb) S : ℝ) / (S : ℝ) := by
        dsimp only [v]; push_cast; ring
      linarith

/-- `sinFastHi` is always bounded above by `S`. -/
theorem sinFastHi_le_S (p q : ℕ) : sinFastHi p q ≤ S := by
  unfold sinFastHi
  by_cases hge : q ≤ 2 * p
  · have hble : Nat.ble q (2 * p) = true := Nat.ble_eq.mpr hge
    simp only [hble, ↓reduceIte]
    exact le_rfl
  · have hble : Nat.ble q (2 * p) = false := Bool.eq_false_iff.mpr fun h => hge (Nat.ble_eq.mp h)
    simp only [hble, Bool.false_eq_true, ↓reduceIte, bindNat_eq]
    set i := (p * 256) / q
    set ya := sHiTab i
    set yb := sHiTab (i + 1)
    set v := ya + ((yb - ya) * (p * 256 - i * q) + q - 1) / q + divUp (189 * yb) S
    by_cases hcap : S < v
    · have hblt : Nat.blt S v = true := Nat.blt_eq.mpr hcap
      simp only [hblt, ↓reduceIte]
      exact le_rfl
    · have hblt : Nat.blt S v = false := Bool.eq_false_iff.mpr fun h => hcap (Nat.blt_eq.mp h)
      simp only [hblt, Bool.false_eq_true, ↓reduceIte]
      omega

/-- Fast pure-kernel interval upper bound for `S * |sin (pi * x)|` on `[lo / D, hi / D]`. -/
def intervalSinHiFast (lo hi D : ℕ) : ℕ :=
  bindNat ((lo + hi) % (2 * D)) fun rem =>
  bindNat ((if Nat.ble rem D then rem else 2 * D - rem) + (hi - lo)) fun arg2 =>
  if Nat.ble D arg2 then S else sinFastHi arg2 (2 * D)

/-- `intervalSinHiFast` is always bounded above by `S`. -/
theorem intervalSinHiFast_le_S (lo hi D : ℕ) : intervalSinHiFast lo hi D ≤ S := by
  unfold intervalSinHiFast
  simp only [bindNat_eq]
  set rem := (lo + hi) % (2 * D)
  set arg2 := (if Nat.ble rem D then rem else 2 * D - rem) + (hi - lo)
  by_cases hbig : D ≤ arg2
  · have hble : Nat.ble D arg2 = true := Nat.ble_eq.mpr hbig
    simp only [hble, ↓reduceIte]
    exact le_rfl
  · have hble : Nat.ble D arg2 = false := Bool.eq_false_iff.mpr fun h => hbig (Nat.ble_eq.mp h)
    simp only [hble, Bool.false_eq_true, ↓reduceIte]
    exact sinFastHi_le_S arg2 (2 * D)

/-- Soundness of `intervalSinHiFast` for any `x ∈ [lo / D, hi / D]`. -/
theorem abs_sin_pi_le_of_intervalSinHiFast {x : ℝ} (lo hi D : ℕ) (hD : 0 < D)
    (hlo : (lo : ℝ) / (D : ℝ) ≤ x) (hhi : x ≤ (hi : ℝ) / (D : ℝ)) :
    |Real.sin (Real.pi * x)| ≤ (intervalSinHiFast lo hi D : ℝ) / (S : ℝ) := by
  unfold intervalSinHiFast
  simp only [bindNat_eq]
  set rem := (lo + hi) % (2 * D)
  set arg2 := (if Nat.ble rem D then rem else 2 * D - rem) + (hi - lo)
  by_cases hbig : D ≤ arg2
  · have hble : Nat.ble D arg2 = true := Nat.ble_eq.mpr hbig
    simp only [hble, ↓reduceIte, div_self (ne_of_gt S_pos)]
    exact Real.abs_sin_le_one _
  · have hble : Nat.ble D arg2 = false := Bool.eq_false_iff.mpr fun h => hbig (Nat.ble_eq.mp h)
    simp only [hble, Bool.false_eq_true, ↓reduceIte]
    have hD2 : 0 < 2 * D := by omega
    have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
    set q := (lo + hi) / (2 * D)
    have hdiv : lo + hi = 2 * D * q + rem := (Nat.div_add_mod (lo + hi) (2 * D)).symm
    have hrem_lt : rem < 2 * D := Nat.mod_lt _ hD2
    set k : ℕ := if rem ≤ D then q else q + 1
    have hble_rem : (if Nat.ble rem D then rem else 2 * D - rem) = if rem ≤ D then rem else 2 * D - rem := by
      by_cases hr : rem ≤ D
      · simp [Nat.ble_eq.mpr hr, hr]
      · simp [Bool.eq_false_iff.mpr fun h => hr (Nat.ble_eq.mp h), hr]
    have hdist : |x - (k : ℝ)| ≤ (arg2 : ℝ) / (2 * (D : ℝ)) := by
      have hmid_dist : |((lo : ℝ) + (hi : ℝ)) / (2 * (D : ℝ)) - (k : ℝ)| =
          ((if rem ≤ D then rem else 2 * D - rem : ℕ) : ℝ) / (2 * (D : ℝ)) := by
        have hdivR : (lo : ℝ) + (hi : ℝ) = 2 * (D : ℝ) * (q : ℝ) + (rem : ℝ) := by exact_mod_cast hdiv
        dsimp only [k]; split_ifs with hle
        · have hsub : ((lo : ℝ) + (hi : ℝ)) / (2 * (D : ℝ)) - (q : ℝ) = (rem : ℝ) / (2 * (D : ℝ)) := by
            rw [hdivR]; field_simp [ne_of_gt hD_pos]; ring
          rw [hsub, abs_of_nonneg (by positivity)]
        · have hsub : ((lo : ℝ) + (hi : ℝ)) / (2 * (D : ℝ)) - ((q + 1 : ℕ) : ℝ) =
              -(((2 * D - rem : ℕ) : ℝ) / (2 * (D : ℝ))) := by
            rw [hdivR, Nat.cast_sub (le_of_lt hrem_lt)]; push_cast; field_simp [ne_of_gt hD_pos]; ring
          rw [hsub, abs_neg, abs_of_nonneg (by positivity)]
      have hrad : |x - ((lo : ℝ) + (hi : ℝ)) / (2 * (D : ℝ))| ≤ ((hi - lo : ℕ) : ℝ) / (2 * (D : ℝ)) := by
        have hle_lo : lo ≤ hi := by
          have : (lo : ℝ) ≤ (hi : ℝ) := by
            have := le_trans hlo hhi
            rwa [div_le_div_iff_of_pos_right hD_pos] at this
          exact_mod_cast this
        rw [Nat.cast_sub hle_lo, abs_le]
        have h1 : (lo : ℝ) / (D : ℝ) = ((lo : ℝ) + (lo : ℝ)) / (2 * (D : ℝ)) := by field_simp [ne_of_gt hD_pos]; ring
        have h2 : (hi : ℝ) / (D : ℝ) = ((hi : ℝ) + (hi : ℝ)) / (2 * (D : ℝ)) := by field_simp [ne_of_gt hD_pos]; ring
        have h3 : ((lo : ℝ) + (hi : ℝ)) / (2 * (D : ℝ)) - ((hi : ℝ) - (lo : ℝ)) / (2 * (D : ℝ)) = (lo : ℝ) / (D : ℝ) := by
          rw [h1]; ring
        have h4 : ((lo : ℝ) + (hi : ℝ)) / (2 * (D : ℝ)) + ((hi : ℝ) - (lo : ℝ)) / (2 * (D : ℝ)) = (hi : ℝ) / (D : ℝ) := by
          rw [h2]; ring
        constructor <;> linarith
      calc |x - (k : ℝ)| = |(x - ((lo : ℝ) + (hi : ℝ)) / (2 * (D : ℝ))) +
              (((lo : ℝ) + (hi : ℝ)) / (2 * (D : ℝ)) - (k : ℝ))| := by ring_nf
        _ ≤ |x - ((lo : ℝ) + (hi : ℝ)) / (2 * (D : ℝ))| +
            |((lo : ℝ) + (hi : ℝ)) / (2 * (D : ℝ)) - (k : ℝ)| := abs_add_le _ _
        _ ≤ ((hi - lo : ℕ) : ℝ) / (2 * (D : ℝ)) +
            ((if rem ≤ D then rem else 2 * D - rem : ℕ) : ℝ) / (2 * (D : ℝ)) := add_le_add hrad (le_of_eq hmid_dist)
        _ = (arg2 : ℝ) / (2 * (D : ℝ)) := by dsimp only [arg2]; rw [hble_rem]; push_cast; ring
    have harg_le : Real.pi * |x - (k : ℝ)| ≤ Real.pi * (arg2 : ℝ) / ((2 * D : ℕ) : ℝ) := by
      push_cast
      have := mul_le_mul_of_nonneg_left hdist (le_of_lt Real.pi_pos)
      linarith [show Real.pi * ((arg2 : ℝ) / (2 * (D : ℝ))) = Real.pi * (arg2 : ℝ) / (2 * (D : ℝ)) by ring]
    have harg2_half : Real.pi * (arg2 : ℝ) / ((2 * D : ℕ) : ℝ) ≤ Real.pi / 2 := by
      push_cast
      have hle : (arg2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : arg2 ≤ D)
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      nlinarith [Real.pi_pos]
    have hpi_abs : Real.pi * |x - (k : ℝ)| ≤ Real.pi / 2 := le_trans harg_le harg2_half
    have hsin_eq : |Real.sin (Real.pi * x)| = Real.sin (Real.pi * |x - (k : ℝ)|) := by
      have hshift : Real.pi * x = Real.pi * (x - (k : ℝ)) + (k : ℤ) * Real.pi := by push_cast; ring
      rw [hshift, Real.sin_add_int_mul_pi, abs_mul]
      have hunit : |(-1 : ℝ) ^ (k : ℤ)| = 1 := by simp
      rw [hunit, one_mul]
      rcases le_or_gt 0 (x - (k : ℝ)) with hpos | hneg
      · rw [abs_of_nonneg hpos] at hpi_abs ⊢
        exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (le_of_lt Real.pi_pos) hpos)
          (by linarith [Real.pi_pos]))
      · rw [abs_of_neg hneg] at hpi_abs ⊢
        rw [show Real.pi * (x - (k : ℝ)) = -(Real.pi * -(x - (k : ℝ))) by ring, Real.sin_neg, abs_neg]
        exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos])
          (by linarith [Real.pi_pos]))
    rw [hsin_eq]
    refine le_trans (Real.sin_le_sin_of_le_of_le_pi_div_two ?_ harg2_half harg_le) (sinFastHi_spec arg2 (2 * D) hD2)
    have : 0 ≤ Real.pi * |x - (k : ℝ)| := by positivity
    linarith [Real.pi_pos]

/-! ## Section 4: Certified Fast Pure-Kernel `x ^ (7 / 4)` Bounds & CBV `isqrt5` -/

/-- 128-bin balanced binary-tree upper-bound table for `S * (i / 128) ^ (7 / 4)` (`0 ≤ i ≤ 128`). -/
def p74Tab (i : ℕ) : ℕ :=
  (if Nat.blt i 64 then (if Nat.blt i 32 then (if Nat.blt i 16 then (if Nat.blt i 8 then (if Nat.blt i 4 then (if Nat.blt i 2 then (if Nat.blt i 1 then 0 else 2053) else (if Nat.blt i 3 then 6906 else 14040)) else (if Nat.blt i 6 then (if Nat.blt i 5 then 23227 else 34323) else (if Nat.blt i 7 then 47223 else 61845))) else (if Nat.blt i 12 then (if Nat.blt i 10 then (if Nat.blt i 9 then 78125 else 96008) else (if Nat.blt i 11 then 115447 else 136402)) else (if Nat.blt i 14 then (if Nat.blt i 13 then 158837 else 182719) else (if Nat.blt i 15 then 208021 else 234716)))) else (if Nat.blt i 24 then (if Nat.blt i 20 then (if Nat.blt i 18 then (if Nat.blt i 17 then 262781 else 292192) else (if Nat.blt i 19 then 322931 else 354978)) else (if Nat.blt i 22 then (if Nat.blt i 21 then 388316 else 422928) else (if Nat.blt i 23 then 458799 else 495914))) else (if Nat.blt i 28 then (if Nat.blt i 26 then (if Nat.blt i 25 then 534260 else 573823) else (if Nat.blt i 27 then 614591 else 656553)) else (if Nat.blt i 30 then (if Nat.blt i 29 then 699696 else 744011) else (if Nat.blt i 31 then 789487 else 836115))))) else (if Nat.blt i 48 then (if Nat.blt i 40 then (if Nat.blt i 36 then (if Nat.blt i 34 then (if Nat.blt i 33 then 883884 else 932786) else (if Nat.blt i 35 then 982813 else 1033955)) else (if Nat.blt i 38 then (if Nat.blt i 37 then 1086206 else 1139556) else (if Nat.blt i 39 then 1193999 else 1249527))) else (if Nat.blt i 44 then (if Nat.blt i 42 then (if Nat.blt i 41 then 1306134 else 1363812) else (if Nat.blt i 43 then 1422555 else 1482356)) else (if Nat.blt i 46 then (if Nat.blt i 45 then 1543209 else 1605109) else (if Nat.blt i 47 then 1668049 else 1732024)))) else (if Nat.blt i 56 then (if Nat.blt i 52 then (if Nat.blt i 50 then (if Nat.blt i 49 then 1797028 else 1863056) else (if Nat.blt i 51 then 1930102 else 1998161)) else (if Nat.blt i 54 then (if Nat.blt i 53 then 2067229 else 2137300) else (if Nat.blt i 55 then 2208369 else 2280433))) else (if Nat.blt i 60 then (if Nat.blt i 58 then (if Nat.blt i 57 then 2353486 else 2427525) else (if Nat.blt i 59 then 2502543 else 2578539)) else (if Nat.blt i 62 then (if Nat.blt i 61 then 2655506 else 2733442) else (if Nat.blt i 63 then 2812342 else 2892202)))))) else (if Nat.blt i 96 then (if Nat.blt i 80 then (if Nat.blt i 72 then (if Nat.blt i 68 then (if Nat.blt i 66 then (if Nat.blt i 65 then 2973018 else 3054787) else (if Nat.blt i 67 then 3137506 else 3221169)) else (if Nat.blt i 70 then (if Nat.blt i 69 then 3305774 else 3391318) else (if Nat.blt i 71 then 3477797 else 3565207))) else (if Nat.blt i 76 then (if Nat.blt i 74 then (if Nat.blt i 73 then 3653545 else 3742809) else (if Nat.blt i 75 then 3832994 else 3924098)) else (if Nat.blt i 78 then (if Nat.blt i 77 then 4016117 else 4109050) else (if Nat.blt i 79 then 4202891 else 4297640)))) else (if Nat.blt i 88 then (if Nat.blt i 84 then (if Nat.blt i 82 then (if Nat.blt i 81 then 4393292 else 4489845) else (if Nat.blt i 83 then 4587297 else 4685644)) else (if Nat.blt i 86 then (if Nat.blt i 85 then 4784883 else 4885013) else (if Nat.blt i 87 then 4986030 else 5087932))) else (if Nat.blt i 92 then (if Nat.blt i 90 then (if Nat.blt i 89 then 5190716 else 5294380) else (if Nat.blt i 91 then 5398921 else 5504337)) else (if Nat.blt i 94 then (if Nat.blt i 93 then 5610626 else 5717784) else (if Nat.blt i 95 then 5825810 else 5934702))))) else (if Nat.blt i 112 then (if Nat.blt i 104 then (if Nat.blt i 100 then (if Nat.blt i 98 then (if Nat.blt i 97 then 6044456 else 6155072) else (if Nat.blt i 99 then 6266546 else 6378876)) else (if Nat.blt i 102 then (if Nat.blt i 101 then 6492061 else 6606098) else (if Nat.blt i 103 then 6720984 else 6836719))) else (if Nat.blt i 108 then (if Nat.blt i 106 then (if Nat.blt i 105 then 6953299 else 7070724) else (if Nat.blt i 107 then 7188989 else 7308095)) else (if Nat.blt i 110 then (if Nat.blt i 109 then 7428039 else 7548818) else (if Nat.blt i 111 then 7670431 else 7792877)))) else (if Nat.blt i 120 then (if Nat.blt i 116 then (if Nat.blt i 114 then (if Nat.blt i 113 then 7916152 else 8040256) else (if Nat.blt i 115 then 8165186 else 8290941)) else (if Nat.blt i 118 then (if Nat.blt i 117 then 8417518 else 8544917) else (if Nat.blt i 119 then 8673135 else 8802170))) else (if Nat.blt i 124 then (if Nat.blt i 122 then (if Nat.blt i 121 then 8932021 else 9062687) else (if Nat.blt i 123 then 9194165 else 9326453)) else (if Nat.blt i 126 then (if Nat.blt i 125 then 9459551 else 9593456) else (if Nat.blt i 127 then 9728167 else (if Nat.blt i 128 then 9863683 else 10000000))))))))

private theorem p74Tab_cert :
    (List.range 129).all (fun i => Nat.ble (i ^ 7 * S ^ 4) (128 ^ 7 * p74Tab i ^ 4)) = true := by
  decide

private theorem p74Tab_mono_cert :
    (List.range 128).all (fun i => Nat.ble (p74Tab i) (p74Tab (i + 1))) = true := by
  decide

private lemma rpow_74_le_p74Tab (i : ℕ) (hi : i ≤ 128) :
    ((i : ℝ) / 128) ^ ((7 / 4 : ℝ)) ≤ (p74Tab i : ℝ) / (S : ℝ) := by
  have hall := List.all_eq_true.mp p74Tab_cert i (List.mem_range.mpr (by omega))
  have hle : i ^ 7 * S ^ 4 ≤ 128 ^ 7 * p74Tab i ^ 4 := Nat.ble_eq.mp hall
  apply le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity)
  rw [← Real.rpow_natCast (((i : ℝ) / 128) ^ ((7 / 4 : ℝ))) 4, ← Real.rpow_mul (by positivity),
    show (7 / 4 : ℝ) * (4 : ℕ) = (7 : ℕ) by norm_num, Real.rpow_natCast, div_pow, div_pow,
    div_le_div_iff₀ (by positivity) (pow_pos S_pos 4)]
  have hR : ((i ^ 7 * S ^ 4 : ℕ) : ℝ) ≤ ((128 ^ 7 * p74Tab i ^ 4 : ℕ) : ℝ) := by exact_mod_cast hle
  push_cast at hR
  linarith

private lemma p74Tab_mono (i : ℕ) (hi : i < 128) : p74Tab i ≤ p74Tab (i + 1) :=
  Nat.ble_eq.mp (List.all_eq_true.mp p74Tab_mono_cert i (List.mem_range.mpr hi))

/-- Piecewise-linear chord evaluator on `[0, S)` with uniform bin width `78125 = S / 128`. -/
def pow74Core (x : ℕ) : ℕ :=
  bindNat (x / 78125) fun i =>
  bindNat (p74Tab i) fun ya =>
  bindNat (p74Tab (i + 1)) fun yb =>
  ya + ((yb - ya) * (x - i * 78125) + 78124) / 78125

/-- Fast pure-kernel upper bound for `S * (x / S) ^ (7 / 4)` on `0 ≤ x ≤ S`, using exact
dyadic rescaling `256 ^ (7 / 4) = 16384` and `16 ^ (7 / 4) = 128` for small inputs. -/
def pow74Fast (x : ℕ) : ℕ :=
  match x with
  | 0 => 0
  | _ =>
    if Nat.ble S x then S
    else if Nat.blt x 39062 then divUp (pow74Core (256 * x)) 16384
    else if Nat.blt x 625000 then divUp (pow74Core (16 * x)) 128
    else pow74Core x

private lemma pow74Core_spec (x : ℕ) (hx : x < S) :
    ((x : ℝ) / (S : ℝ)) ^ ((7 / 4 : ℝ)) ≤ (pow74Core x : ℝ) / (S : ℝ) := by
  unfold pow74Core
  simp only [bindNat_eq]
  set i := x / 78125
  have hi_lt : i < 128 := by
    dsimp only [i]; unfold S at hx; omega
  have hmul_le : i * 78125 ≤ x := by dsimp only [i]; rw [Nat.mul_comm]; exact Nat.mul_div_le _ _
  have hlt_mul : x < (i + 1) * 78125 := by
    dsimp only [i]
    have h1 := Nat.lt_div_mul_add (a := x) (by decide : 0 < 78125)
    linarith
  have hya_le : p74Tab i ≤ p74Tab (i + 1) := p74Tab_mono i hi_lt
  set a : ℝ := (i : ℝ) / 128
  set b : ℝ := ((i + 1 : ℕ) : ℝ) / 128
  set xr : ℝ := (x : ℝ) / (S : ℝ)
  have hab : a < b := by dsimp only [a, b]; push_cast; linarith
  have hax : a ≤ xr := by
    dsimp only [a, xr]; unfold S
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
    have hR : ((i * 78125 : ℕ) : ℝ) ≤ (x : ℝ) := by exact_mod_cast hmul_le
    push_cast at hR ⊢; linarith
  have hxb : xr ≤ b := by
    dsimp only [xr, b]; unfold S
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
    have hR : (x : ℝ) ≤ (((i + 1) * 78125 : ℕ) : ℝ) := by exact_mod_cast (le_of_lt hlt_mul)
    push_cast at hR ⊢; linarith
  have hf : ∀ t ∈ Set.Icc a b,
      HasDerivAt (fun s : ℝ => s ^ ((7 / 4 : ℝ))) ((7 / 4 : ℝ) * t ^ ((7 / 4 : ℝ) - 1)) t :=
    fun t _ => Real.hasDerivAt_rpow_const (Or.inr (by norm_num : (1 : ℝ) ≤ 7 / 4))
  have hmono : MonotoneOn (fun t : ℝ => (7 / 4 : ℝ) * t ^ ((7 / 4 : ℝ) - 1)) (Set.Icc a b) := by
    intro u hu v hv huv
    have hu0 : 0 ≤ u := le_trans (by dsimp only [a]; positivity) hu.1
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu0 huv (by norm_num)) (by norm_num)
  have hchord := le_chord_of_deriv_mono hab hax hxb hf hmono
  have hfrac : (xr - a) / (b - a) = ((x - i * 78125 : ℕ) : ℝ) / 78125 := by
    dsimp only [a, b, xr]; unfold S
    rw [Nat.cast_sub hmul_le]; push_cast; ring
  have hfrac_nn : 0 ≤ (xr - a) / (b - a) := div_nonneg (sub_nonneg.mpr hax) (sub_pos.mpr hab).le
  have hfrac_le1 : (xr - a) / (b - a) ≤ 1 := (div_le_one (sub_pos.mpr hab)).mpr (by linarith)
  have ha_bd := rpow_74_le_p74Tab i (by omega)
  have hb_bd := rpow_74_le_p74Tab (i + 1) (by omega)
  have hlin : a ^ ((7 / 4 : ℝ)) + (b ^ ((7 / 4 : ℝ)) - a ^ ((7 / 4 : ℝ))) * ((xr - a) / (b - a)) ≤
      (p74Tab i : ℝ) / (S : ℝ) + ((p74Tab (i + 1) : ℝ) / (S : ℝ) - (p74Tab i : ℝ) / (S : ℝ)) * ((xr - a) / (b - a)) := by
    have h1 := mul_le_mul_of_nonneg_left ha_bd (by linarith : 0 ≤ 1 - (xr - a) / (b - a))
    have h2 := mul_le_mul_of_nonneg_left hb_bd hfrac_nn
    linarith
  have hceil : ((p74Tab (i + 1) : ℝ) / (S : ℝ) - (p74Tab i : ℝ) / (S : ℝ)) * ((xr - a) / (b - a)) ≤
      ((((p74Tab (i + 1) - p74Tab i) * (x - i * 78125) + 78124) / 78125 : ℕ) : ℝ) / (S : ℝ) := by
    rw [hfrac]
    have hdu := real_le_divUp ((p74Tab (i + 1) - p74Tab i) * (x - i * 78125)) 78125 (by decide)
    unfold divUp at hdu
    have hsub78 : (p74Tab (i + 1) - p74Tab i) * (x - i * 78125) + 78125 - 1 =
        (p74Tab (i + 1) - p74Tab i) * (x - i * 78125) + 78124 := by omega
    rw [hsub78, Nat.cast_mul, Nat.cast_sub hya_le] at hdu
    have h1 := div_le_div_of_nonneg_right hdu (le_of_lt S_pos)
    linarith [show ((p74Tab (i + 1) : ℝ) / (S : ℝ) - (p74Tab i : ℝ) / (S : ℝ)) *
        (((x - i * 78125 : ℕ) : ℝ) / 78125) =
        ((p74Tab (i + 1) : ℝ) - (p74Tab i : ℝ)) * ((x - i * 78125 : ℕ) : ℝ) / 78125 / (S : ℝ) by ring]
  have hrhs_eq : ((p74Tab i + ((p74Tab (i + 1) - p74Tab i) * (x - i * 78125) + 78124) / 78125 : ℕ) : ℝ) / (S : ℝ) =
      (p74Tab i : ℝ) / (S : ℝ) +
      ((((p74Tab (i + 1) - p74Tab i) * (x - i * 78125) + 78124) / 78125 : ℕ) : ℝ) / (S : ℝ) := by
    push_cast; ring
  linarith

/-- Soundness of `pow74Fast` for all `x ≤ S`. -/
theorem pow74Fast_spec (x : ℕ) (hx : x ≤ S) :
    ((x : ℝ) / (S : ℝ)) ^ ((7 / 4 : ℝ)) ≤ (pow74Fast x : ℝ) / (S : ℝ) := by
  cases x with
  | zero => simp [pow74Fast]
  | succ x =>
    unfold pow74Fast
    by_cases hge : S ≤ x + 1
    · have hble : Nat.ble S (x + 1) = true := Nat.ble_eq.mpr hge
      simp only [hble, ↓reduceIte, div_self (ne_of_gt S_pos)]
      have hle1 : ((x + 1 : ℕ) : ℝ) / (S : ℝ) ≤ 1 :=
        (div_le_one S_pos).mpr (by exact_mod_cast hx)
      simpa using Real.rpow_le_rpow (by positivity) hle1 (by norm_num : (0 : ℝ) ≤ 7 / 4)
    · have hble : Nat.ble S (x + 1) = false := Bool.eq_false_iff.mpr fun h => hge (Nat.ble_eq.mp h)
      simp only [hble, Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : x + 1 < 39062
      · have hblt1 : Nat.blt (x + 1) 39062 = true := Nat.blt_eq.mpr h1
        simp only [hblt1, ↓reduceIte]
        have hcore := pow74Core_spec (256 * (x + 1)) (by unfold S; omega)
        have hscale : ((256 * (x + 1) : ℕ) : ℝ) / (S : ℝ) = 256 * (((x + 1 : ℕ) : ℝ) / (S : ℝ)) := by
          push_cast; ring
        have h256 : (256 : ℝ) ^ ((7 / 4 : ℝ)) = 16384 := by
          have h : (256 : ℝ) = (4 : ℝ) ^ (4 : ℕ) := by norm_num
          rw [h, ← Real.rpow_natCast (4 : ℝ) 4, ← Real.rpow_mul (by norm_num)]
          norm_num
        rw [hscale, Real.mul_rpow (by norm_num) (by positivity), h256] at hcore
        have hdiv := real_le_divUp (pow74Core (256 * (x + 1))) 16384 (by decide)
        calc (((x + 1 : ℕ) : ℝ) / (S : ℝ)) ^ ((7 / 4 : ℝ))
            ≤ ((pow74Core (256 * (x + 1)) : ℝ) / (S : ℝ)) / 16384 := by linarith
          _ = ((pow74Core (256 * (x + 1)) : ℝ) / 16384) / (S : ℝ) := by ring
          _ ≤ (divUp (pow74Core (256 * (x + 1))) 16384 : ℝ) / (S : ℝ) :=
              div_le_div_of_nonneg_right hdiv (le_of_lt S_pos)
      · have hblt1 : Nat.blt (x + 1) 39062 = false := Bool.eq_false_iff.mpr fun h => h1 (Nat.blt_eq.mp h)
        simp only [hblt1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : x + 1 < 625000
        · have hblt2 : Nat.blt (x + 1) 625000 = true := Nat.blt_eq.mpr h2
          simp only [hblt2, ↓reduceIte]
          have hcore := pow74Core_spec (16 * (x + 1)) (by unfold S; omega)
          have hscale : ((16 * (x + 1) : ℕ) : ℝ) / (S : ℝ) = 16 * (((x + 1 : ℕ) : ℝ) / (S : ℝ)) := by
            push_cast; ring
          have h16 : (16 : ℝ) ^ ((7 / 4 : ℝ)) = 128 := by
            have h : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
            rw [h, ← Real.rpow_natCast (2 : ℝ) 4, ← Real.rpow_mul (by norm_num)]
            norm_num
          rw [hscale, Real.mul_rpow (by norm_num) (by positivity), h16] at hcore
          have hdiv := real_le_divUp (pow74Core (16 * (x + 1))) 128 (by decide)
          calc (((x + 1 : ℕ) : ℝ) / (S : ℝ)) ^ ((7 / 4 : ℝ))
              ≤ ((pow74Core (16 * (x + 1)) : ℝ) / (S : ℝ)) / 128 := by linarith
            _ = ((pow74Core (16 * (x + 1)) : ℝ) / 128) / (S : ℝ) := by ring
            _ ≤ (divUp (pow74Core (16 * (x + 1))) 128 : ℝ) / (S : ℝ) :=
                div_le_div_of_nonneg_right hdiv (le_of_lt S_pos)
        · have hblt2 : Nat.blt (x + 1) 625000 = false := Bool.eq_false_iff.mpr fun h => h2 (Nat.blt_eq.mp h)
          simp only [hblt2, Bool.false_eq_true, ↓reduceIte]
          exact pow74Core_spec (x + 1) (by omega)

/-- Five-step call-by-value Newton integer square-root approximation. -/
def isqrt5 (n x0 : ℕ) : ℕ :=
  bindNat ((x0 + n / x0) / 2) fun x1 =>
  bindNat ((x1 + n / x1) / 2) fun x2 =>
  bindNat ((x2 + n / x2) / 2) fun x3 =>
  bindNat ((x3 + n / x3) / 2) fun x4 =>
  (x4 + n / x4) / 2

/-- Strict CBV lower bound for `S * (x / S) ^ (7 / 4)` verified unconditionally via square checks. -/
def pow74Lo (x : ℕ) : ℕ :=
  match x with
  | 0 => 0
  | _ =>
    bindNat (if Nat.blt x 500 then 20000 else if Nat.blt x 20000 then 200000
      else if Nat.blt x 500000 then 1500000 else if Nat.blt x 4000000 then 5000000 else 10000000) fun r0 =>
    bindNat (x * S) fun xs =>
    bindNat (isqrt5 xs r0) fun r1 =>
    bindNat (if Nat.ble (r1 * r1) xs then r1
      else if Nat.blt 0 r1 && Nat.ble ((r1 - 1) * (r1 - 1)) xs then r1 - 1 else 0) fun r =>
    bindNat (if Nat.blt r 50000 then 500000 else if Nat.blt r 1000000 then 2000000
      else if Nat.blt r 5000000 then 6000000 else 10000000) fun q0 =>
    bindNat (r * S) fun rs =>
    bindNat (isqrt5 rs q0) fun q1 =>
    bindNat (if Nat.ble (q1 * q1) rs then q1
      else if Nat.blt 0 q1 && Nat.ble ((q1 - 1) * (q1 - 1)) rs then q1 - 1 else 0) fun q =>
    ((x * r) / S) * q / S

/-- Soundness of `pow74Lo` for all `x : ℕ`. -/
theorem pow74Lo_spec (x : ℕ) :
    (pow74Lo x : ℝ) / (S : ℝ) ≤ ((x : ℝ) / (S : ℝ)) ^ ((7 / 4 : ℝ)) := by
  cases x with
  | zero => simp [pow74Lo]
  | succ x =>
    unfold pow74Lo
    simp only [bindNat_eq]
    have hS : (0 : ℝ) < (S : ℝ) := S_pos
    set X : ℝ := ((x + 1 : ℕ) : ℝ) / (S : ℝ)
    have hX0 : 0 ≤ X := by positivity
    set r0 := if Nat.blt (x + 1) 500 then 20000 else if Nat.blt (x + 1) 20000 then 200000
      else if Nat.blt (x + 1) 500000 then 1500000 else if Nat.blt (x + 1) 4000000 then 5000000 else 10000000
    set xs := (x + 1) * S
    set r1 := isqrt5 xs r0
    set r := if Nat.ble (r1 * r1) xs then r1
      else if Nat.blt 0 r1 && Nat.ble ((r1 - 1) * (r1 - 1)) xs then r1 - 1 else 0
    set q0 := if Nat.blt r 50000 then 500000 else if Nat.blt r 1000000 then 2000000
      else if Nat.blt r 5000000 then 6000000 else 10000000
    set rs := r * S
    set q1 := isqrt5 rs q0
    set q := if Nat.ble (q1 * q1) rs then q1
      else if Nat.blt 0 q1 && Nat.ble ((q1 - 1) * (q1 - 1)) rs then q1 - 1 else 0
    have hr_sq : r * r ≤ xs := by
      dsimp only [r]
      split_ifs with h1 h2
      · exact Nat.ble_eq.mp h1
      · exact Nat.ble_eq.mp (Bool.and_eq_true_iff.mp h2).2
      · simp
    have hq_sq : q * q ≤ rs := by
      dsimp only [q]
      split_ifs with h1 h2
      · exact Nat.ble_eq.mp h1
      · exact Nat.ble_eq.mp (Bool.and_eq_true_iff.mp h2).2
      · simp
    have hR : (r : ℝ) / (S : ℝ) ≤ X ^ ((1 / 2 : ℝ)) := by
      have h1 : ((r : ℝ) / (S : ℝ)) ^ 2 ≤ X := by
        have hnat : (r : ℝ) * (r : ℝ) ≤ ((x + 1 : ℕ) : ℝ) * (S : ℝ) := by exact_mod_cast hr_sq
        rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hS) hS]
        nlinarith
      calc (r : ℝ) / (S : ℝ) = (((r : ℝ) / (S : ℝ)) ^ 2) ^ ((1 / 2 : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ X ^ ((1 / 2 : ℝ)) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    have hQ : (q : ℝ) / (S : ℝ) ≤ X ^ ((1 / 4 : ℝ)) := by
      have h1 : ((q : ℝ) / (S : ℝ)) ^ 2 ≤ (r : ℝ) / (S : ℝ) := by
        have hnat : (q : ℝ) * (q : ℝ) ≤ (r : ℝ) * (S : ℝ) := by exact_mod_cast hq_sq
        rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hS) hS]
        nlinarith
      calc (q : ℝ) / (S : ℝ) = (((q : ℝ) / (S : ℝ)) ^ 2) ^ ((1 / 2 : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ (X ^ ((1 / 2 : ℝ))) ^ ((1 / 2 : ℝ)) :=
            Real.rpow_le_rpow (by positivity) (le_trans h1 hR) (by norm_num)
        _ = X ^ ((1 / 4 : ℝ)) := by rw [← Real.rpow_mul hX0]; norm_num
    have hXR : ((((x + 1) * r) / S : ℕ) : ℝ) / (S : ℝ) ≤ X * ((r : ℝ) / (S : ℝ)) :=
      mul_div_S_le (x + 1) r X ((r : ℝ) / (S : ℝ)) hX0 (by positivity) le_rfl le_rfl
    have hXRQ : (((((x + 1) * r) / S * q) / S : ℕ) : ℝ) / (S : ℝ) ≤
        X * ((r : ℝ) / (S : ℝ)) * ((q : ℝ) / (S : ℝ)) :=
      mul_div_S_le (((x + 1) * r) / S) q (X * ((r : ℝ) / (S : ℝ))) ((q : ℝ) / (S : ℝ))
        (by positivity) (by positivity) hXR le_rfl
    have hX_pos : 0 < X := div_pos (Nat.cast_pos.mpr (Nat.succ_pos x)) hS
    have hsplit : X ^ ((7 / 4 : ℝ)) = X * X ^ ((1 / 2 : ℝ)) * X ^ ((1 / 4 : ℝ)) := by
      conv_lhs => rw [show (7 / 4 : ℝ) = (1 + 1 / 2) + 1 / 4 by norm_num]
      rw [Real.rpow_add hX_pos, Real.rpow_add hX_pos, Real.rpow_one]
    rw [hsplit]
    exact le_trans hXRQ (mul_le_mul (mul_le_mul_of_nonneg_left hR hX0) hQ (by positivity) (by positivity))

/-! ## Section 5: Generic 1D & 2D Precomputed Leaf-Only Certificate Trees -/

/-- Precomputed 1D dyadic bisection certificate tree with per-leaf metadata `α`. -/
inductive CertTree1D (α : Type)
  | leaf (tag : α)
  | split (L R : CertTree1D α)

/-- Kernel checker for a 1D certificate tree over `[l / N, u / N]`. -/
def checkCertTree1D {α : Type} (checkLeaf : α → ℕ → ℕ → ℕ → Bool) :
    CertTree1D α → ℕ → ℕ → ℕ → Bool
  | .leaf tag, l, u, N => checkLeaf tag l u N
  | .split L R, l, u, N =>
    bindNat (l + u) fun m =>
    checkCertTree1D checkLeaf L (2 * l) m (2 * N) &&
    checkCertTree1D checkLeaf R m (2 * u) (2 * N)

/-- Generic soundness theorem for `checkCertTree1D`: if every passing leaf proves `P` on its
rational subinterval, then a passing tree proves `P` on the full interval `[l / N, u / N]`. -/
theorem checkCertTree1D_sound {α : Type} {P : ℝ → Prop}
    (checkLeaf : α → ℕ → ℕ → ℕ → Bool)
    (hLeaf : ∀ tag l u N, 0 < N → checkLeaf tag l u N = true →
      ∀ x : ℝ, (l : ℝ) / (N : ℝ) ≤ x → x ≤ (u : ℝ) / (N : ℝ) → P x) :
    ∀ (tr : CertTree1D α) (l u N : ℕ), 0 < N →
      checkCertTree1D checkLeaf tr l u N = true →
      ∀ x : ℝ, (l : ℝ) / (N : ℝ) ≤ x → x ≤ (u : ℝ) / (N : ℝ) → P x := by
  intro tr
  induction tr with
  | leaf tag =>
    intro l u N hN hchk x hl hu
    exact hLeaf tag l u N hN hchk x hl hu
  | split L R ihL ihR =>
    intro l u N hN hchk x hl hu
    unfold checkCertTree1D at hchk
    simp only [bindNat_eq, Bool.and_eq_true] at hchk
    have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hl_eq : ((2 * l : ℕ) : ℝ) / ((2 * N : ℕ) : ℝ) = (l : ℝ) / (N : ℝ) := by
      push_cast; field_simp [ne_of_gt hNR]
    have hu_eq : ((2 * u : ℕ) : ℝ) / ((2 * N : ℕ) : ℝ) = (u : ℝ) / (N : ℝ) := by
      push_cast; field_simp [ne_of_gt hNR]
    rcases le_or_gt x (((l + u : ℕ) : ℝ) / ((2 * N : ℕ) : ℝ)) with hleft | hright
    · exact ihL (2 * l) (l + u) (2 * N) (by omega) hchk.1 x (by rwa [hl_eq]) hleft
    · exact ihR (l + u) (2 * u) (2 * N) (by omega) hchk.2 x (le_of_lt hright) (by rwa [hu_eq])

/-- Precomputed 2D adaptive dyadic rectangle certificate tree with per-leaf metadata `α`. -/
inductive CertTree2D (α : Type)
  | leaf (tag : α)
  | splitX (L R : CertTree2D α)
  | splitY (L R : CertTree2D α)

/-- Kernel checker for a 2D certificate tree over `[x1 / Qx, x2 / Qx] × [y1 / Qy, y2 / Qy]`. -/
def checkCertTree2D {α : Type} (checkLeaf : α → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) :
    CertTree2D α → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | .leaf tag, x1, x2, Qx, y1, y2, Qy => checkLeaf tag x1 x2 Qx y1 y2 Qy
  | .splitX L R, x1, x2, Qx, y1, y2, Qy =>
    bindNat (x1 + x2) fun xm =>
    checkCertTree2D checkLeaf L (2 * x1) xm (2 * Qx) y1 y2 Qy &&
    checkCertTree2D checkLeaf R xm (2 * x2) (2 * Qx) y1 y2 Qy
  | .splitY L R, x1, x2, Qx, y1, y2, Qy =>
    bindNat (y1 + y2) fun ym =>
    checkCertTree2D checkLeaf L x1 x2 Qx (2 * y1) ym (2 * Qy) &&
    checkCertTree2D checkLeaf R x1 x2 Qx ym (2 * y2) (2 * Qy)

/-- Generic soundness theorem for `checkCertTree2D`: if every passing leaf proves `P x y` on its
rational rectangle, then a passing tree proves `P x y` on `[x1 / Qx, x2 / Qx] × [y1 / Qy, y2 / Qy]`. -/
theorem checkCertTree2D_sound {α : Type} {P : ℝ → ℝ → Prop}
    (checkLeaf : α → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
    (hLeaf : ∀ tag x1 x2 Qx y1 y2 Qy, 0 < Qx → 0 < Qy →
      checkLeaf tag x1 x2 Qx y1 y2 Qy = true →
      ∀ x y : ℝ, (x1 : ℝ) / (Qx : ℝ) ≤ x → x ≤ (x2 : ℝ) / (Qx : ℝ) →
        (y1 : ℝ) / (Qy : ℝ) ≤ y → y ≤ (y2 : ℝ) / (Qy : ℝ) → P x y) :
    ∀ (tr : CertTree2D α) (x1 x2 Qx y1 y2 Qy : ℕ), 0 < Qx → 0 < Qy →
      checkCertTree2D checkLeaf tr x1 x2 Qx y1 y2 Qy = true →
      ∀ x y : ℝ, (x1 : ℝ) / (Qx : ℝ) ≤ x → x ≤ (x2 : ℝ) / (Qx : ℝ) →
        (y1 : ℝ) / (Qy : ℝ) ≤ y → y ≤ (y2 : ℝ) / (Qy : ℝ) → P x y := by
  intro tr
  induction tr with
  | leaf tag =>
    intro x1 x2 Qx y1 y2 Qy hQx hQy hchk x y hx1 hx2 hy1 hy2
    exact hLeaf tag x1 x2 Qx y1 y2 Qy hQx hQy hchk x y hx1 hx2 hy1 hy2
  | splitX L R ihL ihR =>
    intro x1 x2 Qx y1 y2 Qy hQx hQy hchk x y hx1 hx2 hy1 hy2
    unfold checkCertTree2D at hchk
    simp only [bindNat_eq, Bool.and_eq_true] at hchk
    have hQxR : (0 : ℝ) < (Qx : ℝ) := Nat.cast_pos.mpr hQx
    have h1 : ((2 * x1 : ℕ) : ℝ) / ((2 * Qx : ℕ) : ℝ) = (x1 : ℝ) / (Qx : ℝ) := by
      push_cast; field_simp [ne_of_gt hQxR]
    have h2 : ((2 * x2 : ℕ) : ℝ) / ((2 * Qx : ℕ) : ℝ) = (x2 : ℝ) / (Qx : ℝ) := by
      push_cast; field_simp [ne_of_gt hQxR]
    rcases le_or_gt x (((x1 + x2 : ℕ) : ℝ) / ((2 * Qx : ℕ) : ℝ)) with hL | hR
    · exact ihL (2 * x1) (x1 + x2) (2 * Qx) y1 y2 Qy (by omega) hQy hchk.1 x y (by rwa [h1]) hL hy1 hy2
    · exact ihR (x1 + x2) (2 * x2) (2 * Qx) y1 y2 Qy (by omega) hQy hchk.2 x y (le_of_lt hR) (by rwa [h2]) hy1 hy2
  | splitY L R ihL ihR =>
    intro x1 x2 Qx y1 y2 Qy hQx hQy hchk x y hx1 hx2 hy1 hy2
    unfold checkCertTree2D at hchk
    simp only [bindNat_eq, Bool.and_eq_true] at hchk
    have hQyR : (0 : ℝ) < (Qy : ℝ) := Nat.cast_pos.mpr hQy
    have h1 : ((2 * y1 : ℕ) : ℝ) / ((2 * Qy : ℕ) : ℝ) = (y1 : ℝ) / (Qy : ℝ) := by
      push_cast; field_simp [ne_of_gt hQyR]
    have h2 : ((2 * y2 : ℕ) : ℝ) / ((2 * Qy : ℕ) : ℝ) = (y2 : ℝ) / (Qy : ℝ) := by
      push_cast; field_simp [ne_of_gt hQyR]
    rcases le_or_gt y (((y1 + y2 : ℕ) : ℝ) / ((2 * Qy : ℕ) : ℝ)) with hL | hR
    · exact ihL x1 x2 Qx (2 * y1) (y1 + y2) (2 * Qy) hQx (by omega) hchk.1 x y hx1 hx2 (by rwa [h1]) hL
    · exact ihR x1 x2 Qx (y1 + y2) (2 * y2) (2 * Qy) hQx (by omega) hchk.2 x y hx1 hx2 (le_of_lt hR) (by rwa [h2])

end KernelIntervalCert

end GoldbachCircleToolkit
