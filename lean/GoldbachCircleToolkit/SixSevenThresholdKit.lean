/-
Copyright (c) 2026 YueNing0327. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from the contributor's own discrete comparison and equilibrium arguments:
https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/11775

For isolated full sites, six_bound rules out a peak of 1/4 without a stride-two
run of seven. The witness in seven_attained rules out weakening the ban to runs of eight.
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Ring.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.CompleteLatticeIntervals
import Mathlib.Order.FixedPoints
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.SplitIfs

/-!
# Peaks of a two-neighbour nonlinear recurrence

A subsolution satisfies (3 - g i) * u i + (u i)² ≤ u (left i) + u (right i).
When the neighbours come from a finite permutation and its inverse,
`subsolution_le_supersolution` bounds a nonnegative subsolution by a strictly
positive supersolution. In `six_bound`, the supersolution comes from the local
pattern of full sites (those labelled 2).

In the other direction, `equilibrium_above` lifts a subsolution in [0,1] to
an equilibrium, for any two neighbour maps and real labels in [0,2]. This
also applies on infinite index sets. The proof of `seven_attained` uses
this lift on a concrete cycle with an integer certificate.
-/

namespace GoldbachCircleToolkit.SixSevenThreshold
namespace Upper

variable {α : Type} (s : Equiv.Perm α) (g : α → ℕ)

/-- A centred row of `n + 1` full sites, spaced two steps apart. -/
private def row : ℕ → α → Prop
  | 0, i => g i = 2
  | n + 1, i => row n (s.symm i) ∧ row n (s i)

private theorem along (n : ℕ) (x : α)
    (h : row s g n ((s : α → α)^[n] x)) :
    ∀ k : ℕ, k ≤ n → g ((s : α → α)^[2*k] x) = 2 := by
  induction n generalizing x with
  | zero =>
    intro k hk
    have : k = 0 := by omega
    subst k
    exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply', row, s.symm_apply_apply] at h
    intro k hk
    cases k with
    | zero => exact ih x h.1 0 (Nat.zero_le _)
    | succ k =>
      rw [Nat.mul_succ, Function.iterate_add_apply]
      apply ih (s (s x)) _ k (Nat.le_of_succ_le_succ hk)
      rw [← Function.iterate_succ_apply, ← Function.iterate_succ_apply,
        Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact h.2

/-- Missing a centred row excludes its two extensions, on either side. -/
private theorem missing {n : ℕ} {i : α} (h : ¬ row s g n i)
    (j : α) (hj : j = s.symm i ∨ j = s i) : ¬ row s g (n + 1) j := by
  rcases hj with rfl | rfl <;> rw [row]
  · rw [s.apply_symm_apply]
    exact fun hp => h hp.2
  · rw [s.symm_apply_apply]
    exact fun hp => h hp.1

open Classical in
private noncomputable def v (i : α) : ℝ :=
  if row s g 0 i then
    if row s g 2 i then
      if row s g 4 i then 999/4000 else 939/4000
    else 763/4000
  else
    if row s g 1 i then
      if row s g 3 i then
        if row s g 5 i then 633/4000 else 615/4000
      else 543/4000
    else 365/4000

private theorem bounds (i : α) : 0 < v s g i ∧ v s g i ≤ 999/4000 := by
  unfold v
  split_ifs <;> norm_num

private theorem gap {j : α} (e : ¬ row s g 0 j) (h : ¬ row s g 1 j) :
    v s g j ≤ 365/4000 := by
  unfold v
  rw [ite_eq_right e, ite_eq_right h]

private theorem full₁ {j : α} (h : ¬ row s g 2 j) : v s g j ≤ 763/4000 := by
  unfold v
  split_ifs <;> norm_num

private theorem zero₂ {j : α} (e : ¬ row s g 0 j) (h : ¬ row s g 3 j) :
    v s g j ≤ 543/4000 := by
  unfold v
  rw [ite_eq_right e]
  split_ifs <;> norm_num

private theorem full₃ {j : α} (h : ¬ row s g 4 j) : v s g j ≤ 939/4000 := by
  unfold v
  split_ifs <;> norm_num

private theorem zero₄ {j : α} (e : ¬ row s g 0 j) (h : ¬ row s g 5 j) :
    v s g j ≤ 615/4000 := by
  unfold v
  rw [ite_eq_right e]
  split_ifs <;> norm_num

private theorem zero₆ {j : α} (e : ¬ row s g 0 j) : v s g j ≤ 633/4000 := by
  unfold v
  rw [ite_eq_right e]
  split_ifs <;> norm_num

/-- At least one neighbour misses the smaller row, and both miss the larger one. -/
private theorem pair {n : ℕ} {i : α} {a b : ℝ} (h : ¬ row s g (n + 1) i)
    (ha : ∀ j, j = s.symm i ∨ j = s i → ¬ row s g n j → v s g j ≤ a)
    (hb : ∀ j, j = s.symm i ∨ j = s i → ¬ row s g (n + 2) j → v s g j ≤ b) :
    v s g (s.symm i) + v s g (s i) ≤ a + b := by
  have hl : s.symm i = s.symm i ∨ s.symm i = s i := Or.inl rfl
  have hr : s i = s.symm i ∨ s i = s i := Or.inr rfl
  have h' := missing s g h
  rw [row] at h
  rcases not_and_or.mp h with l | r
  · exact add_le_add (ha _ hl l) (hb _ hr (h' _ hr))
  · rw [add_comm a b]
    exact add_le_add (hb _ hl (h' _ hl)) (ha _ hr r)

private theorem certificate (hg : ∀ i, g i ≤ 2)
    (hcold : ∀ i, g i = 2 → g (s.symm i) = 0 ∧ g (s i) = 0)
    (hshort : ∀ i, ¬ ∀ k : ℕ, k < 7 → g ((s : α → α)^[2*k] i) = 2)
    (i : α) :
    v s g (s.symm i) + v s g (s i) ≤ (3 - (g i : ℝ)) * v s g i + v s g i ^ 2 := by
  have isolated (hne : g i ≠ 0) (j : α) (hj : j = s.symm i ∨ j = s i) :
      ¬ row s g 0 j := by
    intro h
    have h' := hcold j h
    rcases hj with rfl | rfl
    · exact hne (by simpa using h'.2)
    · exact hne (by simpa using h'.1)
  by_cases h₀ : row s g 0 i
  · have hi : g i = 2 := h₀
    have cold := isolated (by omega)
    by_cases h₂ : row s g 2 i
    · by_cases h₄ : row s g 4 i
      · have h₆ : ¬ row s g 6 i := by
          intro h
          let x := (s.symm : α → α)^[6] i
          have hx : (s : α → α)^[6] x = i := by
            simp [x, Function.iterate_succ_apply]
          exact hshort x fun k hk => along s g 6 x (hx.symm ▸ h) k (by omega)
        apply (pair s g h₆ (fun j hj => zero₄ s g (cold j hj))
          (fun j hj _ => zero₆ s g (cold j hj))).trans
        norm_num [v, h₀, h₂, h₄, hi]
      · apply (pair s g h₄ (fun j hj => zero₂ s g (cold j hj))
          (fun j hj => zero₄ s g (cold j hj))).trans
        norm_num [v, h₀, h₂, h₄, hi]
    · apply (pair s g h₂ (fun j hj => gap s g (cold j hj))
        (fun j hj => zero₂ s g (cold j hj))).trans
      norm_num [v, h₀, h₂, hi]
  · have hi : g i ≠ 2 := h₀
    have miss := missing s g h₀
    by_cases hzero : g i = 0
    · by_cases h₁ : row s g 1 i
      · by_cases h₃ : row s g 3 i
        · by_cases h₅ : row s g 5 i
          · apply (add_le_add (bounds s g (s.symm i)).2 (bounds s g (s i)).2).trans
            norm_num [v, h₀, h₁, h₃, h₅, hzero]
          · apply (pair s g h₅ (fun _ _ => full₃ s g)
              (fun j _ _ => (bounds s g j).2)).trans
            norm_num [v, h₀, h₁, h₃, h₅, hzero]
        · apply (pair s g h₃ (fun _ _ => full₁ s g) (fun _ _ => full₃ s g)).trans
          norm_num [v, h₀, h₁, h₃, hzero]
      · apply (pair s g h₁ (fun j hj h => gap s g h (miss j hj))
          (fun _ _ => full₁ s g)).trans
        norm_num [v, h₀, h₁, hzero]
    · have cold := isolated hzero
      have hone : g i = 1 := by have := hg i; omega
      have h₁ : ¬ row s g 1 i := fun h => cold _ (Or.inl rfl) h.1
      have left := gap s g (cold _ (Or.inl rfl)) (miss _ (Or.inl rfl))
      have right := gap s g (cold _ (Or.inr rfl)) (miss _ (Or.inr rfl))
      apply (add_le_add left right).trans
      norm_num [v, h₀, h₁, hone]

end Upper

/-- Comparison at a point of maximal ratio against a strictly positive supersolution. -/
theorem subsolution_le_supersolution {α : Type} [Fintype α] (s : Equiv.Perm α)
    (g : α → ℕ) (u w : α → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hw : ∀ i, 0 < w i)
    (hsub : ∀ i, (3 - (g i : ℝ)) * u i + u i ^ 2 ≤ u (s.symm i) + u (s i))
    (hsup : ∀ i, w (s.symm i) + w (s i) ≤ (3 - (g i : ℝ)) * w i + w i ^ 2)
    (i : α) : u i ≤ w i := by
  obtain ⟨m, _, hm⟩ := Finset.exists_max_image Finset.univ (fun j => u j / w j)
    ⟨i, Finset.mem_univ _⟩
  let t := u m / w m
  have ht : 0 ≤ t := div_nonneg (hu m) (hw m).le
  have hle (j : α) : u j ≤ t * w j := (div_le_iff₀ (hw j)).mp (hm j (Finset.mem_univ j))
  have heq : u m = t * w m := (div_mul_cancel₀ (u m) (hw m).ne').symm
  have ht1 : t ≤ 1 := by
    by_contra! h
    have h1 := (hsub m).trans (add_le_add (hle (s.symm m)) (hle (s m)))
    rw [heq, ← mul_add] at h1
    have h2 := h1.trans (mul_le_mul_of_nonneg_left (hsup m) ht)
    have h3 := mul_lt_mul_of_pos_right (lt_mul_self h) (sq_pos_of_pos (hw m))
    linarith only [h2, h3]
  exact (hle i).trans (mul_le_of_le_one_left (hw i).le ht1)

/-- With isolated full sites and no seven full sites in succession at stride two,
every nonnegative subsolution stays strictly below one quarter. Iterates are
taken on the permutation itself, so short cycles may wrap around. -/
theorem six_bound {α : Type} [Fintype α] (s : Equiv.Perm α) (g : α → ℕ) (u : α → ℝ)
    (hg : ∀ i, g i ≤ 2) (hu : ∀ i, 0 ≤ u i)
    (hsub : ∀ i, (3 - (g i : ℝ)) * u i + u i ^ 2 ≤ u (s.symm i) + u (s i))
    (hcold : ∀ i, g i = 2 → g (s.symm i) = 0 ∧ g (s i) = 0)
    (hshort : ∀ i, ¬ ∀ k : ℕ, k < 7 → g ((s : α → α)^[2*k] i) = 2) :
    ∀ i, u i ≤ 999 / 4000 := by
  intro i
  have h := subsolution_le_supersolution s g u (Upper.v s g) hu (fun j => (Upper.bounds s g j).1)
    hsub (Upper.certificate s g hg hcold hshort) i
  exact h.trans (Upper.bounds s g i).2


private noncomputable def dampedStep (g l r x : ℝ) : ℝ :=
  (l + r + (2 + g - x) * x) / 5

private theorem step_mono {g l r x L R y : ℝ} (hg : 0 ≤ g)
    (hl : l ≤ L) (hr : r ≤ R) (hx : x ≤ y) (hy : y ≤ 1) :
    dampedStep g l r x ≤ dampedStep g L R y := by
  have h := mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ 2 + g - x - y by linarith)
  unfold dampedStep
  linarith only [hl, hr, h]

private abbrev UnitBox := Set.Icc (0 : ℝ) 1

private theorem step_bounds {g : ℝ} (hg : 0 ≤ g ∧ g ≤ 2) (l r x : UnitBox) :
    dampedStep g l r x ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact le_trans (by simp [dampedStep] : 0 ≤ dampedStep g 0 0 0)
      (step_mono hg.1 l.property.1 r.property.1 x.property.1 x.property.2)
  · exact le_trans (step_mono hg.1 l.property.2 r.property.2 x.property.2 le_rfl)
      (by unfold dampedStep; linarith only [hg.2])

/-- A subsolution in the unit box is dominated by an equilibrium.
The damped update adds one fifth of the right side minus the left side. Its greatest fixed
point exists by Knaster–Tarski, with no finiteness assumption on the graph. -/
theorem equilibrium_above {ι : Type*} (left right : ι → ι) (g w : ι → ℝ)
    (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 2) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    (hsub : ∀ i, (3 - g i) * w i + w i ^ 2 ≤ w (left i) + w (right i)) :
    ∃ u : ι → ℝ, (∀ i, 0 ≤ u i ∧ u i ≤ 1) ∧
      (∀ i, (3 - g i) * u i + u i ^ 2 = u (left i) + u (right i)) ∧
      (∀ i, w i ≤ u i) := by
  let T : (ι → UnitBox) →o (ι → UnitBox) :=
    { toFun := fun u i =>
        ⟨dampedStep (g i) (u (left i)) (u (right i)) (u i),
          step_bounds (hg i) (u (left i)) (u (right i)) (u i)⟩
      monotone' := by
        intro u v h i
        exact step_mono (hg i).1 (h (left i)) (h (right i)) (h i) (v i).property.2 }
  let W : ι → UnitBox := fun i => ⟨w i, hw i⟩
  have hW : W ≤ T W := by
    intro i
    change w i ≤ dampedStep (g i) (w (left i)) (w (right i)) (w i)
    unfold dampedStep
    linarith only [hsub i]
  refine ⟨fun i => (T.gfp i).val, fun i => (T.gfp i).property, ?_, T.le_gfp hW⟩
  intro i
  have heq := congrArg (fun v : ι → UnitBox => (v i).val) T.map_gfp
  change dampedStep (g i) (T.gfp (left i)) (T.gfp (right i)) (T.gfp i) = (T.gfp i).val at heq
  unfold dampedStep at heq
  linarith only [heq]

/-- The field 202020202020200 on the cyclic group of order fifteen. -/
def sevenField (i : Fin 15) : ℕ :=
  if i.val < 13 ∧ i.val % 2 = 0 then 2 else 0

/-- Numerators of the subsolution on the fifteen-cycle, with denominator 1000. -/
def sevenNumerator (i : Fin 15) : ℕ :=
  [187, 133, 230, 151, 246, 157, 250, 157, 246, 151, 230, 133, 187, 89, 89].get i

/-- Clear the denominator and move the field term to the right.
This keeps the whole calculation in natural numbers without subtraction. -/
theorem seven_integer_certificate : ∀ i : Fin 15,
    3000 * sevenNumerator i + sevenNumerator i ^ 2 + 31 ≤
    1000 * (sevenNumerator (i - 1) + sevenNumerator (i + 1) +
      sevenField i * sevenNumerator i) := by decide

/-- The cleared margin of 31 is attained precisely at the two ends of the run. -/
theorem seven_integer_tight : ∀ i : Fin 15,
    3000 * sevenNumerator i + sevenNumerator i ^ 2 + 31 =
    1000 * (sevenNumerator (i - 1) + sevenNumerator (i + 1) +
      sevenField i * sevenNumerator i) ↔ i = 0 ∨ i = 12 := by decide

/-- The witness has isolated full sites and maximal stride-two run length seven. -/
theorem seven_pattern :
    (∀ i, sevenField i = 0 ∨ sevenField i = 2) ∧
    (∀ i, 0 < sevenField i → sevenField (i - 1) = 0 ∧ sevenField (i + 1) = 0) ∧
    (∀ k : Fin 7, sevenField (2 * Fin.ofNat 15 k.val) = 2) ∧
    (∀ i : Fin 15, ∃ k : Fin 8, sevenField (i + 2 * Fin.ofNat 15 k.val) = 0) := by
  decide

/-- A rational subsolution for the witness field. -/
noncomputable def sevenLower (i : Fin 15) : ℝ := (sevenNumerator i : ℝ) / 1000

/-- The certificate has peak exactly one quarter and slack at least 31/10^6. -/
theorem seven_lower_certificate :
    (∀ i, 0 ≤ sevenLower i ∧ sevenLower i ≤ 1 / 4) ∧
    sevenLower 6 = 1 / 4 ∧
    (∀ i, (3 - (sevenField i : ℝ)) * sevenLower i + sevenLower i ^ 2 + 31 / 1000000 ≤
      sevenLower (i - 1) + sevenLower (i + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have hb : ∀ j, sevenNumerator j ≤ 250 := by decide
    have h : (sevenNumerator i : ℝ) ≤ 250 := by exact_mod_cast hb i
    unfold sevenLower
    constructor
    · exact div_nonneg (Nat.cast_nonneg _) (by norm_num)
    · linarith only [h]
  · unfold sevenLower
    rw [show sevenNumerator 6 = 250 by decide]
    norm_num
  · intro i
    have h : (3000 : ℝ) * sevenNumerator i + (sevenNumerator i : ℝ) ^ 2 + 31 ≤
        1000 * ((sevenNumerator (i - 1) : ℝ) + sevenNumerator (i + 1) +
          (sevenField i : ℝ) * sevenNumerator i) := by
      exact_mod_cast seven_integer_certificate i
    unfold sevenLower
    linarith only [h]

/-- A specific field on a cycle of length fifteen has a run of seven full
sites at stride two but no run of eight. Its equilibrium can exceed one quarter.
This is an existence example, not a sufficient condition on arbitrary fields. -/
theorem seven_attained :
    (∀ i, sevenField i = 0 ∨ sevenField i = 2) ∧
    (∀ i, 0 < sevenField i → sevenField (i - 1) = 0 ∧ sevenField (i + 1) = 0) ∧
    (∀ k : Fin 7, sevenField (2 * Fin.ofNat 15 k.val) = 2) ∧
    (∀ i : Fin 15, ∃ k : Fin 8, sevenField (i + 2 * Fin.ofNat 15 k.val) = 0) ∧
    ∃ u : Fin 15 → ℝ, (∀ i, 0 ≤ u i ∧ u i ≤ 1) ∧
      (∀ i, (3 - (sevenField i : ℝ)) * u i + u i ^ 2 = u (i - 1) + u (i + 1)) ∧
      1 / 4 < u 6 := by
  obtain ⟨hf, hn, h₇, h₈⟩ := seven_pattern
  refine ⟨hf, hn, h₇, h₈, ?_⟩
  obtain ⟨hbox, hpeak, hres⟩ := seven_lower_certificate
  have hg : ∀ i, 0 ≤ (sevenField i : ℝ) ∧ (sevenField i : ℝ) ≤ 2 := by
    intro i
    rcases hf i with hi | hi <;> rw [hi] <;> norm_num
  obtain ⟨u, hu, heq, hdom⟩ :=
    equilibrium_above (fun i => i - 1) (fun i => i + 1) (fun i => (sevenField i : ℝ))
      sevenLower hg (fun i => ⟨(hbox i).1, by linarith only [(hbox i).2]⟩)
      (fun i => by linarith only [hres i])
  refine ⟨u, hu, heq, ?_⟩
  rw [← hpeak]
  refine lt_of_le_of_ne (hdom 6) ?_
  intro e
  have h := hres 6
  rw [e, heq 6] at h
  linarith only [h, hdom (6 - 1), hdom (6 + 1)]

end GoldbachCircleToolkit.SixSevenThreshold
