import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

/-!
# Binary quadratic sign sums

The finite difference of a binary quadratic phase is affine. Summing a
translated product therefore leaves just the translations in the radical.
This formulation uses addition in the domain only and permits a constant term.

Original implementation for StaringTheStars with OpenAI Codex (GPT-6).
Mathematical motivation: eta-density, notes/bias/README.md, BZ10–BZ11.
Released under Apache-2.0 as described in the repository LICENSE.
-/

namespace GoldbachCircleToolkit.QuadraticSignSum

open scoped Classical

variable {G : Type*} [AddCommGroup G]

/-- The integer sign of a bit. -/
def bitSign (b : ZMod 2) : ℤ := if b = 0 then 1 else -1

theorem bitSign_add (a b : ZMod 2) : bitSign (a + b) = bitSign a * bitSign b := by
  revert a b
  decide

/-- Subtract the value of the first difference at the origin. -/
def polar (q : G → ZMod 2) (h x : G) : ZMod 2 := q (x + h) - q x - (q h - q 0)

variable [Fintype G]

/-- Directions in which the first difference is constant. -/
noncomputable def radical (q : G → ZMod 2) : Finset G :=
  Finset.univ.filter fun h => ∀ x, polar q h x = 0

/-- The sign sum is the number of zeros minus the number of ones. -/
def bias (q : G → ZMod 2) : ℤ := ∑ x, bitSign (q x)

omit [AddCommGroup G] in
/-- The imbalance between the two fibers as an integer. -/
theorem bias_eq_card_sub_card (q : G → ZMod 2) :
    bias q = ((Finset.univ.filter fun x => q x = 0).card : ℤ) -
      (Finset.univ.filter fun x => q x = 1).card := by
  have he (b : ZMod 2) :
      bitSign b = (if b = 0 then (1 : ℤ) else 0) - (if b = 1 then 1 else 0) := by
    revert b
    decide
  unfold bias
  simp_rw [he]
  rw [Finset.sum_sub_distrib]
  simp

/-- A single translation with a nonzero constant first difference
pairs the two fibers. Quadraticity is unnecessary for this step. -/
theorem bias_eq_zero_of_shift (q : G → ZMod 2) (h : G)
    (hh : h ∈ radical q) (hne : q h ≠ q 0) : bias q = 0 := by
  have hp := (Finset.mem_filter.mp hh).2
  have hshift (x : G) : q (x + h) = q x + (q h - q 0) := by
    have e := sub_eq_zero.mp (show q (x + h) - q x - (q h - q 0) = 0 from hp x)
    exact (sub_eq_iff_eq_add.mp e).trans (add_comm _ _)
  have he : bias q = -bias q := by
    calc
      bias q = ∑ x, bitSign (q (x + h)) :=
        (Equiv.sum_comp (Equiv.addRight h) (fun x => bitSign (q x))).symm
      _ = -bias q := by
        have hs : bitSign (q h - q 0) = -1 := by
          simp [bitSign, sub_ne_zero.mpr hne]
        simp only [hshift, bitSign_add, hs, mul_neg_one, Finset.sum_neg_distrib, bias]
  omega

/-- A nonconstant additive bit has as many zeros as ones. -/
theorem bias_additive (f : G → ZMod 2) (hf : ∀ x y, f (x + y) = f x + f y) :
    bias f = if ∀ x, f x = 0 then (Fintype.card G : ℤ) else 0 := by
  split
  · next h => simp [bias, h, bitSign]
  · next h =>
      obtain ⟨y, hy⟩ := not_forall.mp h
      have hzero : f 0 = 0 := by simpa using (hf 0 0).symm
      apply bias_eq_zero_of_shift f y
      · simp [radical, polar, hf, hzero]
      · rwa [hzero]

/-- The autocorrelation at a shift vanishes outside the radical. -/
theorem correlation (q : G → ZMod 2) (h : G)
    (hq : ∀ x y, polar q h (x + y) = polar q h x + polar q h y) :
    (∑ x, bitSign (q (x + h)) * bitSign (q x)) =
      if h ∈ radical q then bitSign (q h - q 0) * (Fintype.card G : ℤ) else 0 := by
  have hprod (x : G) :
      bitSign (q (x + h)) * bitSign (q x) =
        bitSign (q h - q 0) * bitSign (polar q h x) := by
    have he : q (x + h) = q h - q 0 + polar q h x + q x := by unfold polar; abel
    have hs : ∀ b : ZMod 2, bitSign b * bitSign b = 1 := by decide
    rw [he, bitSign_add, bitSign_add, mul_assoc, hs, mul_one]
  simp_rw [hprod]
  rw [← Finset.mul_sum, ← bias, bias_additive _ hq]
  simp [radical, mul_ite]

/-- Exact square for a binary affine quadratic phase. The source group
may have even order. The condition on the radical is constancy, so the
formula is unchanged when a constant is added to the phase. -/
theorem bias_sq (q : G → ZMod 2)
    (hq : ∀ h x y, polar q h (x + y) = polar q h x + polar q h y) :
    bias q ^ 2 = if ∀ h ∈ radical q, q h = q 0 then
      (Fintype.card G : ℤ) * (radical q).card else 0 := by
  split
  · next he =>
      calc
        bias q ^ 2 = ∑ x, ∑ h, bitSign (q (x + h)) * bitSign (q x) := by
          rw [pow_two]
          unfold bias
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro x _
          rw [← Finset.sum_mul, mul_comm (bitSign (q x))]
          exact congrArg (· * bitSign (q x))
            (Equiv.sum_comp (Equiv.addLeft x) (fun y => bitSign (q y))).symm
        _ = ∑ h ∈ radical q, bitSign (q h - q 0) * (Fintype.card G : ℤ) := by
          rw [Finset.sum_comm]
          simp_rw [fun h => correlation q h (hq h)]
          rw [← Finset.sum_filter]
          simp
        _ = ∑ _h ∈ radical q, (Fintype.card G : ℤ) := by
          exact Finset.sum_congr rfl fun h hh => by simp [he h hh, bitSign]
        _ = _ := by simp [mul_comm]
  · next he =>
      obtain ⟨h, hh⟩ := not_forall.mp he
      obtain ⟨hm, hn⟩ := not_imp.mp hh
      rw [bias_eq_zero_of_shift q h hm hn, zero_pow (by decide : 2 ≠ 0)]

/-- Vanishing is equivalent to a shift interchanging the two fibers. -/
theorem bias_eq_zero_iff (q : G → ZMod 2)
    (hq : ∀ h x y, polar q h (x + y) = polar q h x + polar q h y) :
    bias q = 0 ↔ ∃ h ∈ radical q, q h ≠ q 0 := by
  constructor
  · intro hb
    by_contra hn
    have hc : ∀ h ∈ radical q, q h = q 0 := fun h hh => by
      by_contra hne
      exact hn ⟨h, hh, hne⟩
    have hz : (0 : G) ∈ radical q :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x => by simp [polar]⟩
    have hr : 0 < (radical q).card := Finset.card_pos.mpr ⟨0, hz⟩
    have hp : (0 : ℤ) < (Fintype.card G : ℤ) * (radical q).card := by positivity
    have he := bias_sq q hq
    simp only [ite_eq_left hc, hb, zero_pow (by decide : 2 ≠ 0)] at he
    exact hp.ne he
  · rintro ⟨h, hh, hn⟩
    exact bias_eq_zero_of_shift q h hh hn

end GoldbachCircleToolkit.QuadraticSignSum
