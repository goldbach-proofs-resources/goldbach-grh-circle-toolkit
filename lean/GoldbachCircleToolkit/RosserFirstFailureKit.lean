/-
Copyright (c) 2026 YueNing0327. Released under Apache-2.0.

Finite Rosser lower sieve with a strict cubic cutoff. Adapted from the
contributor's RosserFirstFailure.lean. In the sieve interpretation the list
contains primes in decreasing order; the finite identities need neither
primality nor sorting. No estimate for the distribution of primes is used.

Main results: exact_remainder, lower_le_clean, signed_leaf_transfer.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

namespace GoldbachCircleToolkit.RosserFirstFailure

noncomputable section

/-- Stopped product, last selected divisor and unprocessed suffix. -/
abbrev Leaf := ℕ → ℕ → List ℕ → ℝ

/-- Indicator that none of the entries divides the input. -/
def clean (n : ℕ) : List ℕ → ℝ
  | [] => 1
  | p :: ps => if p ∣ n then 0 else clean n ps

theorem clean_indicator (n : ℕ) (ps : List ℕ) :
    clean n ps = if ∀ p ∈ ps, ¬p ∣ n then 1 else 0 := by
  classical
  induction ps with
  | nil => simp [clean]
  | cons p ps ih =>
    by_cases hp : p ∣ n <;> simp [clean, hp, ih]

theorem clean_nonneg (n : ℕ) (ps : List ℕ) : 0 ≤ clean n ps := by
  rw [clean_indicator]
  split <;> norm_num

/-- Skip the current entry, and also branch on selecting it if it divides
    `n`. The boolean is true for an even number of selected entries.
    When the number already selected is odd, selecting `p` requires `q * p^3 < D`;
    a failure contributes `L (q*p) p ps` instead of descending further.
    A branch reaching the end contributes `w` with its parity sign. -/
def walk (n : ℕ) (D : ℝ) (w : ℝ) (L : Leaf) : List ℕ → ℕ → Bool → ℝ
  | [], _, pos => if pos then w else -w
  | p :: ps, q, pos =>
      walk n D w L ps q pos +
      if p ∣ n then
        if pos = true ∨ (q : ℝ) * (p : ℝ)^3 < D then
          walk n D w L ps (q*p) (!pos)
        else L (q*p) p ps
      else 0

/-- Truncated alternating sum, dropping stopped branches. It may be negative. -/
def lower (n : ℕ) (D : ℝ) (ps : List ℕ) : ℝ :=
  walk n D 1 (fun _ _ _ => 0) ps 1 true

/-- Total of the supplied corrections at first failures, with no terminal terms. -/
def leaves (n : ℕ) (D : ℝ) (ps : List ℕ) (L : Leaf) : ℝ :=
  walk n D 0 L ps 1 true

theorem walk_exact (n : ℕ) (D : ℝ) (w : ℝ) (ps : List ℕ) (q : ℕ) (pos : Bool) :
    walk n D w (fun _ _ rest => w * clean n rest) ps q pos =
      (if pos then w else -w) * clean n ps := by
  induction ps generalizing q pos with
  | nil => simp [walk, clean]
  | cons p ps ih =>
    simp only [walk, ih, clean]
    cases pos <;> by_cases hp : p ∣ n <;> simp [hp]

theorem walk_add (n : ℕ) (D : ℝ) (a b : ℝ) (L K : Leaf)
    (ps : List ℕ) (q : ℕ) (pos : Bool) :
    walk n D (a+b) (fun l y r => L l y r + K l y r) ps q pos =
    walk n D a L ps q pos + walk n D b K ps q pos := by
  induction ps generalizing q pos with
  | nil => cases pos <;> simp [walk, add_comm]
  | cons p ps ih =>
    simp only [walk, ih]
    split_ifs <;> ring

theorem walk_smul (n : ℕ) (D : ℝ) (c a : ℝ) (L : Leaf)
    (ps : List ℕ) (q : ℕ) (pos : Bool) :
    walk n D (c*a) (fun l y r => c * L l y r) ps q pos =
    c * walk n D a L ps q pos := by
  induction ps generalizing q pos with
  | nil => cases pos <;> simp [walk]
  | cons p ps ih =>
    simp only [walk, ih]
    split_ifs <;> ring

theorem walk_mono (n : ℕ) (D : ℝ) (w : ℝ) (L K : Leaf)
    (h : ∀ l y r, L l y r ≤ K l y r) (ps : List ℕ) (q : ℕ) (pos : Bool) :
    walk n D w L ps q pos ≤ walk n D w K ps q pos := by
  induction ps generalizing q pos with
  | nil => simp [walk]
  | cons p ps ih =>
    simp only [walk]
    refine add_le_add (ih q pos) ?_
    split_ifs <;> first | exact ih _ _ | exact h _ _ _ | exact le_rfl

/-- All the omitted first-failure terms have positive sign. -/
theorem exact_remainder (n : ℕ) (D : ℝ) (ps : List ℕ) :
    clean n ps = lower n D ps + leaves n D ps (fun _ _ r => clean n r) := by
  have h := walk_add n D 1 0 (fun _ _ _ => 0) (fun _ _ r => clean n r) ps 1 true
  have e := walk_exact n D 1 ps 1 true
  simp only [add_zero, zero_add] at h
  simp only [one_mul, ite_true] at e
  exact e.symm.trans h

/-- Dropping all stopped branches gives a lower bound for the indicator. -/
theorem lower_le_clean (n : ℕ) (D : ℝ) (ps : List ℕ) :
    lower n D ps ≤ clean n ps := by
  have h := walk_mono n D 1 (fun _ _ _ => 0) (fun _ _ r => 1 * clean n r)
    (fun _ _ r => by simpa using clean_nonneg n r) ps 1 true
  rw [walk_exact] at h
  simpa [lower] using h

/-- Transfer a two-sided price bracket `F ≤ L ≤ Q` to a signed lower estimate
    `U - V` for each suffix indicator. Both parts must be nonnegative;
    set both to zero to ignore a stopped branch. Only the central price
    `L` must be nonnegative, not `F` or the truncated alternating sum. -/
theorem signed_leaf_transfer (n : ℕ) (D : ℝ) (ps : List ℕ) (L F Q : ℝ)
    (U V : Leaf) (hL : 0 ≤ L) (hF : F ≤ L) (hQ : L ≤ Q)
    (hU : ∀ l y r, 0 ≤ U l y r) (hV : ∀ l y r, 0 ≤ V l y r)
    (hgap : ∀ l y r, U l y r - V l y r ≤ clean n r) :
    L * lower n D ps + F * leaves n D ps U - Q * leaves n D ps V ≤
    L * clean n ps := by
  let W : Leaf := fun l y r => F * U l y r + -Q * V l y r
  have hw : ∀ l y r, W l y r ≤ L * clean n r := by
    intro l y r
    dsimp [W]
    have h1 := mul_le_mul_of_nonneg_right hF (hU l y r)
    have h2 := mul_le_mul_of_nonneg_right hQ (hV l y r)
    have h3 := mul_le_mul_of_nonneg_left (hgap l y r) hL
    linarith
  have h := walk_mono n D 0 W (fun _ _ r => L * clean n r) hw ps 1 true
  have s := walk_add n D 0 0 (fun l y r => F * U l y r) (fun l y r => -Q * V l y r) ps 1 true
  have f1 := walk_smul n D F 0 U ps 1 true
  have f2 := walk_smul n D (-Q) 0 V ps 1 true
  have f3 := walk_smul n D L 0 (fun _ _ r => clean n r) ps 1 true
  simp only [zero_add, mul_zero] at s f1 f2 f3
  change walk n D 0 W ps 1 true = _ at s
  rw [s, f1, f2, f3] at h
  rw [exact_remainder n D ps]
  unfold leaves
  linarith

end
end GoldbachCircleToolkit.RosserFirstFailure
