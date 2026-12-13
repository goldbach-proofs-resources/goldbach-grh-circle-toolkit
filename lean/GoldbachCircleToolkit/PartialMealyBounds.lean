/-
Copyright (c) 2026 ftxj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Fintype.EquivFin

/-!
# State lower bounds for incompletely specified Mealy machines

A specification may omit a response or require an explicit halt. For a finite
list of input symbols, `compatible` checks for conflicting responses up to a
chosen depth. If two roles share an implementation state, every such check
succeeds. The list may omit symbols, so a successful check need not show that
the roles can be merged.

A family of pairwise separated roles gives a lower bound on the number of
states. At equality, a role compatible with only one family member must share
its state. No finiteness assumption on the entire specification is needed.
-/

namespace GoldbachCircleToolkit.PartialMealyBounds

variable {Q I O S J : Type*}

/-- The outer option records whether the specification gives a requirement.
An inner `none` requires a halt and `some (o, q)` requires an output and successor. -/
abbrev Spec (Q I O : Type*) := Q → I → Option (Option (O × Q))

/-- Every specified response is respected after assigning roles to states.
Unspecified entries impose no condition on the implementation. -/
def Realizes (spec : Spec Q I O) (impl : S → I → Option (O × S)) (place : Q → S) : Prop :=
  ∀ q a response, spec q a = some response →
    impl (place q) a = response.map (fun p => (p.1, place p.2))

variable [DecidableEq O]

/-- Compare immediate observations, delegating successor pairs to `next`. -/
def compareResponses (next : Q → Q → Bool) :
    Option (Option (O × Q)) → Option (Option (O × Q)) → Bool
  | none, _ | _, none => true
  | some none, some none => true
  | some (some (o, x)), some (some (p, y)) => decide (o = p) && next x y
  | _, _ => false

/-- Search for a distinguishing input word of length at most the given depth.
A negative result certifies incompatibility. -/
def compatible (spec : Spec Q I O) (inputs : List I) : ℕ → Q → Q → Bool
  | 0, _, _ => true
  | d + 1, x, y => inputs.all fun a =>
      compareResponses (compatible spec inputs d) (spec x a) (spec y a)

variable {spec : Spec Q I O} {impl : S → I → Option (O × S)} {place : Q → S}
  {inputs : List I} {depth : ℕ} {family : J → Q}

/-- Equality of implementation states survives every finite comparison. -/
theorem compatible_of_equal (real : Realizes spec impl place)
    (inputs : List I) (depth : ℕ) {x y : Q} (eq : place x = place y) :
    compatible spec inputs depth x y = true := by
  induction depth generalizing x y with
  | zero => rfl
  | succ d ih =>
    rw [compatible, List.all_eq_true]
    intro a _
    cases hx : spec x a with
    | none => rfl
    | some u =>
      cases hy : spec y a with
      | none => cases u <;> rfl
      | some v =>
        have same := (real x a u hx).symm.trans ((congrArg (fun s => impl s a) eq).trans
          (real y a v hy))
        cases u with
        | none => cases v <;> simp_all only [Option.map_none, Option.map_some,
            reduceCtorEq, compareResponses]
        | some u =>
          cases v with
          | none => contradiction
          | some v =>
            obtain ⟨out, succEq⟩ := Prod.mk.inj (Option.some.inj same)
            simp only [compareResponses, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨out, ih succEq⟩

/-- The family indexes roles with a conflict for every pair of distinct indices. -/
def Separated (spec : Spec Q I O) (inputs : List I) (depth : ℕ) (family : J → Q) : Prop :=
  ∀ i j, compatible spec inputs depth (family i) (family j) = true → i = j

/-- Separation is a certificate of injectivity in every realization. -/
theorem injective_of_separated (real : Realizes spec impl place)
    (sep : Separated spec inputs depth family) : Function.Injective (place ∘ family) := by
  intro i j eq
  exact sep i j (compatible_of_equal real inputs depth eq)

variable [Fintype J] [Fintype S]

/-- A separated family of roles needs at least as many distinct implementation states. -/
theorem card_le_of_separated (real : Realizes spec impl place)
    (sep : Separated spec inputs depth family) : Fintype.card J ≤ Fintype.card S :=
  Fintype.card_le_of_injective _ (injective_of_separated real sep)

/-- At the lower bound, exclusion of every other family member forces an assignment.
The second comparison may use different inputs and a different depth. -/
theorem forced_at_bound (real : Realizes spec impl place)
    (sep : Separated spec inputs depth family) (tight : Fintype.card J = Fintype.card S)
    {q : Q} {j : J} {tests : List I} {d : ℕ}
    (only : ∀ i, compatible spec tests d q (family i) = true → i = j) :
    place q = place (family j) := by
  have bij := (Fintype.bijective_iff_injective_and_card (place ∘ family)).2
    ⟨injective_of_separated real sep, tight⟩
  obtain ⟨i, hi⟩ := bij.2 (place q)
  have eq := only i (compatible_of_equal real tests d hi.symm)
  subst i
  exact hi.symm

end GoldbachCircleToolkit.PartialMealyBounds
