import Mathlib

/-!
# Total degree on products of finite spaces

The lemma `cutoff_tensor` computes a sharp degree cutoff directly from one-block
coefficients. It allows different minimum degrees in different blocks.

For Walsh characters on triples of signs, `majority_cutoff` and
`majority_moments` show that truncating a product of majorities at its first
nonzero degree amplifies the fourth moment by a factor of 21/16 per block.
The input has absolute value one everywhere.

Original implementation by allezgavin with OpenAI Codex. Apache-2.0.
-/

namespace GoldbachCircleToolkit.WalshBlockKit

open Finset

noncomputable section

section Product

variable {ι α β : Type*} [Fintype ι] [Fintype α]

/-- An unnormalized coefficient against an arbitrary real test. -/
def pairing (f h : α → ℝ) : ℝ := ∑ a, f a * h a

/-- A product of one-block functions evaluated on separate variables. -/
def tensor (f : ι → α → ℝ) (x : ι → α) : ℝ := ∏ i, f i (x i)

theorem pairing_tensor [DecidableEq ι] (f g : ι → α → ℝ) :
    pairing (tensor f) (tensor g) = ∏ i, pairing (f i) (g i) := by
  unfold pairing tensor
  simp_rw [← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i a => f i a * g i a)).symm

/-- If the coefficients below each block's minimum vanish, the product
truncated at the sum of the minima keeps exactly the product of the leading
parts. Neither the local tests nor the degrees have to be the same. -/
theorem cutoff_tensor [DecidableEq ι] (f g : ι → α → ℝ)
    (test : ι → β → α → ℝ) (deg : ι → β → ℕ) (low : ι → ℕ)
    (below : ∀ i b, deg i b < low i → pairing (f i) (test i b) = 0)
    (keep : ∀ i b, pairing (g i) (test i b) =
      if deg i b = low i then pairing (f i) (test i b) else 0)
    (s : ι → β) :
    pairing (tensor g) (tensor fun i => test i (s i)) =
      if (∑ i, deg i (s i)) ≤ ∑ i, low i
      then pairing (tensor f) (tensor fun i => test i (s i)) else 0 := by
  rw [pairing_tensor, pairing_tensor]
  by_cases he : ∀ i, deg i (s i) = low i
  · have hsum : ∑ i, deg i (s i) = ∑ i, low i := sum_congr rfl (fun i _ => he i)
    rw [ite_eq_left hsum.le]
    exact prod_congr rfl fun i _ => (keep i (s i)).trans (ite_eq_left (he i))
  push Not at he
  obtain ⟨i, hi⟩ := he
  have hz : pairing (g i) (test i (s i)) = 0 := (keep i _).trans (ite_eq_right hi)
  rw [prod_eq_zero (mem_univ i) hz]
  split
  · next h =>
      by_cases hl : ∃ j, deg j (s j) < low j
      · obtain ⟨j, hj⟩ := hl
        exact (prod_eq_zero (mem_univ j) (below j _ hj)).symm
      push Not at hl
      exact (h.not_gt (sum_lt_sum (fun j _ => hl j)
        ⟨i, mem_univ i, lt_of_le_of_ne (hl i) (Ne.symm hi)⟩)).elim
  · rfl

/-- Uniform raw moment, with the usual total division convention on an empty type. -/
def moment (r : ℕ) (f : α → ℝ) : ℝ := (∑ a, f a ^ r) / Fintype.card α

theorem moment_tensor [DecidableEq ι] (r : ℕ) (f : ι → α → ℝ) :
    moment r (tensor f) = ∏ i, moment r (f i) := by
  unfold moment tensor
  simp_rw [← prod_pow]
  rw [← Fintype.prod_sum (fun i x => f i x ^ r), prod_div_distrib,
    Fintype.card_fun, Nat.cast_pow, prod_const, card_univ]

end Product

/-- A point of the three-bit cube or a mask selecting bits of that point. -/
abbrev Block := Bool × Bool × Bool

def spin (b : Bool) : ℝ := if b then 1 else -1

def level (s : Block) : ℕ := s.1.toNat + s.2.1.toNat + s.2.2.toNat

def character (s x : Block) : ℝ :=
  spin x.1 ^ s.1.toNat * spin x.2.1 ^ s.2.1.toNat * spin x.2.2 ^ s.2.2.toNat

/-- Linear part of majority, with the coefficient of each spin equal to 1/2. -/
def linear (x : Block) : ℝ := (spin x.1 + spin x.2.1 + spin x.2.2) / 2

def majority (x : Block) : ℝ := linear x - spin x.1 * spin x.2.1 * spin x.2.2 / 2

theorem abs_majority (x : Block) : |majority x| = 1 := by
  rcases x with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> norm_num [majority, linear, spin]

theorem majority_below (s : Block) (h : level s < 1) :
    pairing majority (character s) = 0 := by
  rcases s with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> norm_num [level] at h
  norm_num [pairing, character, Fintype.sum_prod_type, Fintype.sum_bool, majority, linear, spin]

theorem linear_pairing (s : Block) :
    pairing linear (character s) =
      if level s = 1 then pairing majority (character s) else 0 := by
  rcases s with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;>
    norm_num [level, pairing, character, Fintype.sum_prod_type, Fintype.sum_bool,
      majority, linear, spin]

theorem linear_fourth : moment 4 linear = 21 / 16 := by
  norm_num [moment, Fintype.sum_prod_type, Fintype.sum_bool, linear, spin, Block]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def walsh (s : ι → Block) : (ι → Block) → ℝ := tensor fun i => character (s i)

theorem majority_coefficients (s : ι → Block) :
    pairing (tensor fun _ => linear) (walsh s) =
      if (∑ i, level (s i)) ≤ Fintype.card ι
      then pairing (tensor fun _ => majority) (walsh s) else 0 := by
  simpa [walsh] using cutoff_tensor (fun _ => majority) (fun _ => linear)
    (fun _ => character) (fun _ => level) (fun _ => 1)
    (fun _ => majority_below) (fun _ => linear_pairing) s

theorem character_sum (x y : Block) :
    ∑ s, character s x * character s y = if x = y then (8 : ℝ) else 0 := by
  rcases x with ⟨a,b,c⟩
  rcases y with ⟨d,e,f⟩
  have hs (u v : Bool) : 1 + spin u * spin v = if u = v then 2 else 0 := by
    cases u <;> cases v <;> norm_num [spin]
  calc
    _ = (1 + spin a * spin d) * (1 + spin b * spin e) * (1 + spin c * spin f) := by
        simp [Fintype.sum_prod_type, character]
        ring
    _ = _ := by
        simp only [hs, Prod.mk.injEq]
        split_ifs <;> norm_num <;> grind

theorem walsh_sum (x y : ι → Block) :
    ∑ s, walsh s x * walsh s y = if x = y then (8 : ℝ) ^ Fintype.card ι else 0 := by
  unfold walsh tensor
  simp_rw [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i s => character s (x i) * character s (y i))]
  simp_rw [character_sum]
  by_cases h : x = y
  · subst y
    simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [ite_eq_right h]
    apply prod_eq_zero (mem_univ i)
    exact ite_eq_right hi

/-- Invert unnormalized Walsh coefficients with counting measure. -/
theorem walsh_inversion (f : (ι → Block) → ℝ) (x : ι → Block) :
    (∑ s, pairing f (walsh s) * walsh s x) / (8 : ℝ) ^ Fintype.card ι = f x := by
  unfold pairing
  simp_rw [sum_mul, mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum, walsh_sum, mul_ite, mul_zero]
  simp

/-- Keep characters involving at most `k` of the individual bits. -/
def cutoff (k : ℕ) (f : (ι → Block) → ℝ) (x : ι → Block) : ℝ :=
  (∑ s, (if (∑ i, level (s i)) ≤ k then pairing f (walsh s) else 0) * walsh s x) /
    (8 : ℝ) ^ Fintype.card ι

theorem majority_cutoff :
    cutoff (Fintype.card ι) (tensor fun _ : ι => majority) =
      tensor fun _ => linear := by
  funext x
  unfold cutoff
  simp_rw [← majority_coefficients]
  exact walsh_inversion _ x

/-- A family of bounded inputs with an exponential fourth moment after truncation. -/
theorem majority_moments (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (∀ x : ι → Block, |tensor (fun _ => majority) x| = 1) ∧
    moment 4 (tensor fun _ : ι => majority) = 1 ∧
    moment 4 (cutoff (Fintype.card ι) (tensor fun _ : ι => majority)) =
      (21 / 16 : ℝ) ^ Fintype.card ι := by
  have hm : moment 4 majority = 1 := by
    norm_num [moment, Fintype.sum_prod_type, Fintype.sum_bool, majority, linear, spin, Block]
  refine ⟨fun x => ?_, ?_, ?_⟩
  · simp [tensor, abs_prod, abs_majority]
  · simp [moment_tensor, hm]
  · simp [majority_cutoff, moment_tensor, linear_fourth, div_pow]

/-- No constant independent of the number of blocks bounds the fourth
moment after a sharp Walsh degree cutoff, even for sign-valued inputs. -/
theorem unbounded_fourth (C : ℝ) :
    ∃ k : ℕ, ∃ f : (Fin k → Block) → ℝ,
      (∀ x, |f x| = 1) ∧ C < moment 4 (cutoff k f) := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt C (show (1 : ℝ) < 21 / 16 by norm_num)
  obtain ⟨hb, _, hm⟩ := majority_moments (Fin k)
  refine ⟨k, _, hb, ?_⟩
  rw [Fintype.card_fin] at hm
  exact hk.trans_eq hm.symm

end

end GoldbachCircleToolkit.WalshBlockKit
