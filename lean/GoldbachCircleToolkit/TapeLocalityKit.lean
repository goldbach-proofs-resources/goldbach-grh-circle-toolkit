import Mathlib

/-!
# Locality for a bounded-speed tape head

A transition can read and write one cell, then jump by at most `v` positions.
A run from `x` to `y` taking `t` steps can only have touched cells `i` with
`|x - i| + |i - y| ≤ t * v`. The final head position is part of the bound.

`replay` transports the entire run to any tape agreeing on a superset of
these cells. The new tape is preserved outside the set, even when it has
infinite support. `write_cost` and `distinguish_cost` give lower bounds for
a change of symbol and a change in the final control state, respectively.
-/

namespace GoldbachCircleToolkit.TapeLocality

variable {Q Γ : Type*}

/-- A defined transition returns a new control state, a symbol to write and a displacement. -/
abbrev Machine (Q Γ : Type*) := Q → Γ → Option (Q × Γ × ℤ)

/-- A bound on each individual jump, including jumps to the left. -/
def Bounded (M : Machine Q Γ) (v : ℕ) : Prop :=
  ∀ q a r b d, M q a = some (r, b, d) → |d| ≤ (v : ℤ)

/-- Execute exactly the requested number of transitions in absolute coordinates. -/
def run (M : Machine Q Γ) : ℕ → Q → ℤ → (ℤ → Γ) → Option (Q × ℤ × (ℤ → Γ))
  | 0, q, x, f => some (q, x, f)
  | t + 1, q, x, f =>
    (M q (f x)).bind fun (r, b, d) => run M t r (x + d) (Function.update f x b)

variable {M : Machine Q Γ} {v t : ℕ} {q r : Q} {x y : ℤ} {f g : ℤ → Γ}

/-- The distance between the initial and final head positions is at most the time budget. -/
theorem travel (hv : Bounded M v) (h : run M t q x f = some (r, y, g)) :
    |x - y| ≤ (t : ℤ) * v := by
  induction t generalizing q x f with
  | zero =>
    simp only [run, Option.some.injEq, Prod.mk.injEq] at h
    simp [h.2.1]
  | succ t ih =>
    rw [run] at h
    cases hm : M q (f x) with
    | none => rw [hm] at h; cases h
    | some u =>
      obtain ⟨s, b, d⟩ := u
      rw [hm] at h
      have hr := ih (q := s) (x := x + d) (f := Function.update f x b) h
      have hd := hv _ _ _ _ _ hm
      have ht := abs_sub_le x (x + d) y
      rw [show x - (x + d) = -d by omega, abs_neg] at ht
      rw [Nat.cast_succ, add_mul, one_mul]
      omega

/-- Reuse a run on a modified tape. Only the possible read and write region needs to
agree. The result records the final tape both inside and outside that region. -/
theorem replay (hv : Bounded M v) (h : run M t q x f = some (r, y, g))
    (S : ℤ → Prop) [DecidablePred S]
    (cover : ∀ i, |x - i| + |i - y| ≤ (t : ℤ) * v → S i)
    (f' : ℤ → Γ) (agree : ∀ i, S i → f' i = f i) :
    run M t q x f' = some (r, y, fun i => if S i then g i else f' i) := by
  induction t generalizing q x f f' with
  | zero =>
    rw [run] at h ⊢
    cases h
    congr 3
    funext i
    split
    · exact agree i (by assumption)
    · rfl
  | succ t ih =>
    have hx := cover x (by simpa using travel hv h)
    rw [run] at h ⊢
    rw [agree x hx]
    cases hm : M q (f x) with
    | none => rw [hm] at h; cases h
    | some u =>
      obtain ⟨s, b, d⟩ := u
      rw [hm] at h
      have hd := hv _ _ _ _ _ hm
      have hc : ∀ i, |x + d - i| + |i - y| ≤ (t : ℤ) * v → S i := by
        intro i hi
        have ht := abs_sub_le x (x + d) i
        rw [show x - (x + d) = -d by omega, abs_neg] at ht
        apply cover
        rw [Nat.cast_succ, add_mul, one_mul]
        omega
      have ha (i : ℤ) (hi : S i) :
          Function.update f' x b i = Function.update f x b i := by
        by_cases hi' : i = x
        · simp [hi']
        · simp [Function.update_of_ne hi', agree i hi]
      refine (ih (q := s) (x := x + d) (f := Function.update f x b) h hc
        (Function.update f' x b) ha).trans ?_
      congr 3
      funext i
      split
      · rfl
      · exact Function.update_of_ne (by rintro rfl; contradiction) _ _

/-- Altering cell `i` requires enough travel to reach it and finish at `y`. -/
theorem write_cost (hv : Bounded M v) (h : run M t q x f = some (r, y, g))
    {i : ℤ} (changed : g i ≠ f i) : |x - i| + |i - y| ≤ (t : ℤ) * v := by
  by_contra hn
  have hr := replay hv h (fun j => |x - j| + |j - y| ≤ (t : ℤ) * v)
    (fun _ hj => hj) f (fun _ _ => rfl)
  rw [h] at hr
  have he := congrFun (congrArg (fun z : Q × ℤ × (ℤ → Γ) => z.2.2) (Option.some.inj hr)) i
  exact changed (he.trans (ite_eq_right hn))

/-- If changing only cell `i` prevents the same final state and head position,
the original run must have enough time to visit that cell en route. -/
theorem distinguish_cost (hv : Bounded M v) (h : run M t q x f = some (r, y, g))
    {i : ℤ} {f' : ℤ → Γ} (away : ∀ j, j ≠ i → f' j = f j)
    (different : ∀ g', run M t q x f' ≠ some (r, y, g')) :
    |x - i| + |i - y| ≤ (t : ℤ) * v := by
  by_contra hn
  exact different _ (replay hv h (fun j => j ≠ i) (by rintro j hj rfl; exact hn hj) f' away)

end GoldbachCircleToolkit.TapeLocality
