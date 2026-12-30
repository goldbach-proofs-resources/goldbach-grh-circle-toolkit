/-!
# Certified search with streamed branching hints

Adapted from the goldbach-lab finite search library (FiniteSearch.Core).
The caller supplies a total reader and proves local rules for every hint.
This kernel-reduction interface has no parser, solver or runtime guarantee.
`run_sound` checks a depth-first traversal. Use `split_sound` to prove large
subtrees separately, with independent readers, fuel bounds or direct proofs.
Use `refute_of_root` to connect either proof to the original goal.
A successful run at an arbitrary state alone does not refute that goal.

For a list reader, emit one hint on entering each expanded non-leaf, then
append each child's stream in list order. A leaf consumes nothing. Siblings
share the stream, not the depth budget: each receives the remainder after
its predecessor, but each starts with the same decremented fuel. A failed
child stops the traversal. Failure says nothing about satisfiability.
-/

namespace GoldbachCircleToolkit.CertifiedSearch

universe u v w z

/-- Local obligations for excluding witnesses of type `W` at states of type `S`.
Completeness must hold even for adversarial hints. No finiteness of `W` is needed. -/
structure SearchSpec (W : Type u) (S : Type v) (H : Type w) where
  consistent : W → S → Prop
  leaf : S → Bool
  children : S → H → List S
  complete : ∀ x s h, consistent x s → leaf s = false →
    ∃ t ∈ children s h, consistent x t
  leaf_dead : ∀ x s, consistent x s → leaf s = true → False

variable {W : Type u} {S : Type v} {H : Type w} {R : Type z}

/-- Thread the reader state through every child, stopping on the first failure. -/
noncomputable def visit (f : S → R → Option R) (xs : List S) : R → Option R :=
  List.rec (motive := fun _ => R → Option R) (fun r => some r)
    (fun s _ k r => Option.rec (motive := fun _ => Option R) none k (f s r)) xs

private theorem visited (f : S → R → Option R) (xs : List S) :
    ∀ r u, visit f xs r = some u → ∀ s ∈ xs, ∃ a b, f s a = some b := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    intro r u ok s mem
    change Option.rec (motive := fun _ => Option R) none (visit f ys) (f y r) = some u at ok
    cases hy : f y r with
    | none => rw [hy] at ok; contradiction
    | some v =>
      rw [hy] at ok
      rcases List.mem_cons.mp mem with h | h
      · subst s; exact ⟨r, v, hy⟩
      · exact ih v u ok s h

/-- Fuel bounds depth. Leaves succeed even at zero fuel. A non-leaf reads
one hint and visits all children. The total reader may supply defaults.
Success returns the remaining reader state, without requiring exhaustion. -/
noncomputable def run (P : SearchSpec W S H) (next : R → H × R) : Nat → S → R → Option R :=
  Nat.rec (motive := fun _ => S → R → Option R)
    (fun s r => cond (P.leaf s) (some r) none)
    (fun _ ih s r => cond (P.leaf s) (some r) (visit ih (P.children s (next r).1) (next r).2))

/-- Discharge one split by any collection of child refutations. -/
theorem split_sound (P : SearchSpec W S H) (s : S) (h : H) (live : P.leaf s = false)
    (sub : ∀ t ∈ P.children s h, ∀ x, P.consistent x t → False) :
    ∀ x, P.consistent x s → False := by
  intro x hx
  obtain ⟨t, ht, hc⟩ := P.complete x s h hx live
  exact sub t ht x hc

/-- Successful evaluation excludes every consistent witness.
Failure is inconclusive. No correctness property of the reader is assumed. -/
theorem run_sound (P : SearchSpec W S H) (next : R → H × R) (fuel : Nat) (s : S) (r : R)
    (ok : (run P next fuel s r).isSome = true) : ∀ x, P.consistent x s → False := by
  induction fuel generalizing s r with
  | zero =>
    change (cond (P.leaf s) (some r) (none : Option R)).isSome = true at ok
    cases hl : P.leaf s with
    | true => exact fun x hx => P.leaf_dead x s hx hl
    | false => simp [hl] at ok
  | succ n ih =>
    cases hl : P.leaf s with
    | true => exact fun x hx => P.leaf_dead x s hx hl
    | false =>
      change (cond (P.leaf s) (some r)
        (visit (run P next n) (P.children s (next r).1) (next r).2)).isSome = true at ok
      rw [hl, Bool.cond_false] at ok
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp ok
      apply split_sound P s (next r).1 hl
      intro t ht
      obtain ⟨a, b, hab⟩ := visited _ _ _ _ hu t ht
      exact ih t a (Option.isSome_iff_exists.mpr ⟨b, hab⟩)

/-- Turn a local exclusion into a refutation. Every solution of the original
problem must yield a witness at this particular root. The solution type and
the search witness type may differ. The exclusion may come from `run_sound`,
`split_sound`, or an independent argument. -/
theorem refute_of_root (P : SearchSpec W S H) (s : S) {goal : Prop}
    (root : goal → ∃ x, P.consistent x s)
    (excluded : ∀ x, P.consistent x s → False) : ¬ goal := by
  intro sol
  obtain ⟨x, hx⟩ := root sol
  exact excluded x hx

end GoldbachCircleToolkit.CertifiedSearch
