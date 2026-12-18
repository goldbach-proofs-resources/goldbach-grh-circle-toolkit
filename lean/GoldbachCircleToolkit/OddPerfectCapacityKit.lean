/-
Finite-support capacity potential (Fathi Proposition 3.8).

Fix a finite set of targets with capacities `E r` and current registered valuations `A r`
(with `A r ≤ E r`). The capacity potential is `∑ r, (E r - A r)`. Registering a valuation
`m ≥ 1` at a target `r` (without exceeding its capacity) strictly decreases the potential by
exactly `m`; consequently the number of accepted registrations in any finite legal run is at
most the initial potential (`transition_count_le_capacity`). If a transition is allowed to
introduce a new target with fresh capacity, the strict-decrease conclusion can fail
(`capacity_fails_with_new_target`).

Main results: `potential`, `isValid`, `applyStep`, `validRun`; `potential_update_sub`,
`m_le_potential`, `step_register`; `transition_count_le_capacity`,
`capacity_fails_with_new_target`.

Mathematical source: Fathi, "Odd perfect numbers and the red-B capacity potential" (Zenodo
record 21794507), version 16, Proposition 3.8.

Attribution: adapted (not an independent rewrite) from the workspace-local goldbach-proofs
module `Conjectures.OddPerfect.RedBCapacityPotential` (Apache-2.0, see the repository
LICENSE), which is an original Lean formalization of the capacity-potential argument stated
there.  No third-party source is copied wholesale; full attribution lives in
`docs/attribution.d/OddPerfectCapacityKit.md`.
-/
import Mathlib

namespace GoldbachCircleToolkit.OddPerfectCapacityKit

open scoped BigOperators

/-- The capacity potential: the total unused capacity `∑ r, E r - A r`. -/
def potential {ι : Type*} [Fintype ι] (E A : ι → ℕ) : ℕ :=
  (Finset.univ : Finset ι).sum fun r => E r - A r

/-- A legal single registration: positive valuation `m` at target `r` without exceeding its
capacity. -/
def isValid {ι : Type*} [Fintype ι] (E A : ι → ℕ) (s : ι × ℕ) : Prop :=
  0 < s.2 ∧ A s.1 + s.2 ≤ E s.1

/-- Apply one registration: add the valuation to the target. -/
def applyStep {ι : Type*} [DecidableEq ι] (A : ι → ℕ) (s : ι × ℕ) : ι → ℕ :=
  Function.update A s.1 (A s.1 + s.2)

/-- A list of registrations is valid when each is legal against the running state. -/
def validRun {ι : Type*} [Fintype ι] [DecidableEq ι] (E : ι → ℕ) (A₀ : ι → ℕ) :
    List (ι × ℕ) → Prop
  | [] => True
  | s :: rest => isValid E A₀ s ∧ validRun E (applyStep A₀ s) rest

/-- Registering `m` at `r` decreases the potential by exactly `m`. -/
lemma potential_update_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E A : ι → ℕ} {r : ι} {m : ℕ} (hle : A r + m ≤ E r) :
    potential E (Function.update A r (A r + m)) = potential E A - m := by
  dsimp [potential]
  rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ r)
    (fun x => E x - Function.update A r (A r + m) x)]
  rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ r) (fun x => E x - A x)]
  simp only [Function.update_self]
  have hrest : (∑ x ∈ (Finset.univ : Finset ι) \ {r},
      (E x - Function.update A r (A r + m) x)) =
      ∑ x ∈ (Finset.univ : Finset ι) \ {r}, (E x - A x) := by
    apply Finset.sum_congr rfl
    intro x hx
    have hxr : x ≠ r := by simpa using (Finset.mem_sdiff.mp hx).2
    simp [hxr]
  rw [hrest]
  have hsub : E r - (A r + m) = E r - A r - m := by omega
  rw [hsub]
  have hm_le : m ≤ E r - A r := by omega
  omega

/-- The valuation registered at `r` is bounded by the current potential. -/
lemma m_le_potential {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E A : ι → ℕ} {r : ι} {m : ℕ} (hle : A r + m ≤ E r) : m ≤ potential E A := by
  have hEAr : m ≤ E r - A r := by omega
  have hsplit : potential E A =
      (E r - A r) + ∑ x ∈ (Finset.univ : Finset ι) \ {r}, (E x - A x) := by
    dsimp [potential]
    exact Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ r) (fun x => E x - A x)
  rw [hsplit]
  exact le_trans hEAr (Nat.le_add_right (E r - A r)
    (∑ x ∈ (Finset.univ : Finset ι) \ {r}, (E x - A x)))

/-- A single legal registration strictly decreases the potential. -/
lemma step_register {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E A : ι → ℕ} {r : ι} {m : ℕ} (hm : 0 < m) (hle : A r + m ≤ E r) :
    potential E (Function.update A r (A r + m)) < potential E A := by
  rw [potential_update_sub hle]
  have hm_le : m ≤ potential E A := m_le_potential hle
  omega

/-- A finite legal run has length at most the initial potential. -/
theorem transition_count_le_capacity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E A₀ : ι → ℕ) (hA₀ : ∀ r, A₀ r ≤ E r) (steps : List (ι × ℕ))
    (hvalid : validRun E A₀ steps) :
    steps.length ≤ potential E A₀ := by
  induction steps generalizing A₀ with
  | nil => simp
  | cons s rest ih =>
      dsimp [validRun] at hvalid
      rcases hvalid with ⟨hs, hrest⟩
      rcases hs with ⟨hm_pos, hle⟩
      let A₁ : ι → ℕ := applyStep A₀ s
      have hA₁ : ∀ r, A₁ r ≤ E r := by
        intro x
        dsimp [A₁, applyStep]
        by_cases hx : x = s.1
        · subst hx
          simp [Function.update_self]
          exact hle
        · simp [hx]
          exact hA₀ x
      have hrest_le : rest.length ≤ potential E A₁ := ih A₁ hA₁ hrest
      have hpot_sub : potential E A₁ = potential E A₀ - s.2 := by
        dsimp [A₁, applyStep]
        exact potential_update_sub hle
      have hm_le_pot : s.2 ≤ potential E A₀ := by
        have hEAr : s.2 ≤ E s.1 - A₀ s.1 := by omega
        have hsplit : potential E A₀ =
            (E s.1 - A₀ s.1) + ∑ x ∈ (Finset.univ : Finset ι) \ {s.1}, (E x - A₀ x) := by
          dsimp [potential]
          exact Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ s.1)
            (fun x => E x - A₀ x)
        rw [hsplit]
        exact le_trans hEAr (Nat.le_add_right (E s.1 - A₀ s.1)
          (∑ x ∈ (Finset.univ : Finset ι) \ {s.1}, (E x - A₀ x)))
      calc
        (s :: rest).length = rest.length + 1 := by simp
        _ ≤ (potential E A₁) + 1 := Nat.add_le_add_right hrest_le 1
        _ = (potential E A₀ - s.2) + 1 := by rw [hpot_sub]
        _ ≤ potential E A₀ := by omega

/-- The strict-decrease conclusion fails if a transition may introduce a new target with fresh
capacity. Concretely, with two targets `{0, 1}` and capacities `(1, 0)` and no registrations, the
potential is `1`; introducing target `1` with capacity `1` and registering `1` there leaves the
potential equal to `1`, not strictly smaller. -/
theorem capacity_fails_with_new_target :
    potential (fun _ : Fin 2 => 1) (fun i : Fin 2 => if i = 1 then 1 else 0) =
      potential (fun i : Fin 2 => if i = 0 then 1 else 0) (fun _ : Fin 2 => 0) := by
  norm_num [potential, Fin.sum_univ_two]

end GoldbachCircleToolkit.OddPerfectCapacityKit
