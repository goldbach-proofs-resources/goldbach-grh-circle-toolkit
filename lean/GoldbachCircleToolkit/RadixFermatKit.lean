import Mathlib.FieldTheory.Finite.Basic

/-!
# Mixed radix certificates for failure of Fermat congruences

A list of triples describes a natural number by successive changes
e ↦ e · r^w + d. The radix, width and digit may change at every step.
The residue computation raises a running value to the radix repeatedly
and multiplies by a digit contribution. Keep radices and digits small.
Widths may encode long runs of zero digits.

The main result `not_prime` uses any two exponents congruent modulo n−1.
It shifts both by one, so no coprimality check on the test base is needed.
A negative test result is inconclusive.

Original formalization by allezgavin with OpenAI Codex, Apache-2.0.
Motivation includes the public modular chains of Dev Pratap Singh
and guojx1998, goldbach-proofs 684d9162c6015750ae22a36ae04260e93d5a1931.
-/

namespace GoldbachCircleToolkit.RadixFermatKit

/-- A block lists a radix, a width and a digit, in that order. -/
abbrev Block := ℕ × ℕ × ℕ

/-- Append a block on the right. No normalization conditions are required. -/
def appendBlock (e : ℕ) (s : Block) : ℕ :=
  e * s.1 ^ s.2.1 + s.2.2

/-- Read a sequence of blocks, starting from zero. -/
def value (xs : List Block) : ℕ :=
  xs.foldl appendBlock 0

/-- Iterate the map x ↦ x^r modulo n. -/
def advance (n r w x : ℕ) : ℕ :=
  Nat.repeat (fun a => a ^ r % n) w x

theorem advance_spec (n r w x : ℕ) :
    advance n r w x ≡ x ^ (r ^ w) [MOD n] := by
  unfold advance
  induction w generalizing x with
  | zero => simp [Nat.repeat, Nat.ModEq]
  | succ w ih =>
    rw [Nat.repeat, pow_succ, pow_mul]
    exact (Nat.mod_modEq _ _).trans ((ih x).pow r)

/-- Append a block without forming the full exponent. -/
def update (n b x : ℕ) (s : Block) : ℕ :=
  advance n s.1 s.2.1 x * (b ^ s.2.2 % n) % n

theorem update_spec {n b x e : ℕ} (s : Block) (h : x ≡ b ^ e [MOD n]) :
    update n b x s ≡ b ^ appendBlock e s [MOD n] := by
  unfold update appendBlock
  rw [pow_add, pow_mul]
  refine (Nat.mod_modEq _ _).trans (Nat.ModEq.mul ?_ (Nat.mod_modEq _ _))
  exact (advance_spec _ _ _ _).trans (h.pow _)

theorem fold_spec {n b x e : ℕ} (xs : List Block) (h : x ≡ b ^ e [MOD n]) :
    xs.foldl (update n b) x ≡ b ^ xs.foldl appendBlock e [MOD n] := by
  induction xs generalizing x e with
  | nil => exact h
  | cons s xs ih => exact ih (update_spec s h)

/-- The residue for the exponent represented by the blocks, shifted by one. -/
def shifted (n b : ℕ) (xs : List Block) : ℕ :=
  xs.foldl (update n b) 1 * b % n

theorem shifted_spec (n b : ℕ) (xs : List Block) :
    shifted n b xs = b ^ (value xs + 1) % n := by
  have h : (1 : ℕ) ≡ b ^ 0 [MOD n] := by rw [pow_zero]
  rw [pow_succ]
  exact (fold_spec xs h).mul_right b

/-- The shift makes the period valid even when the base is divisible by p. -/
theorem period {p : ℕ} (hp : Nat.Prime p) (b e : ℕ) :
    b ^ (e + 1) ≡ b ^ (e % (p-1) + 1) [MOD p] := by
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  have h : b ^ p ≡ b [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow]
    exact ZMod.pow_card _
  have cycle (k : ℕ) : b ^ ((p-1)*k+1) ≡ b [MOD p] := by
    induction k with
    | zero => simp [Nat.ModEq]
    | succ k ih =>
      rw [show (p-1)*(k+1)+1 = (p-1)+((p-1)*k+1) by ring, pow_add]
      refine (ih.mul_left (b ^ (p-1))).trans ?_
      rw [← pow_succ, Nat.sub_add_cancel hp.pos]
      exact h
  have eq := Nat.mod_add_div e (p-1)
  conv_lhs => rw [← eq, add_assoc, pow_add]
  rw [pow_succ]
  exact (cycle _).mul_left _

/-- Mismatched shifted residues for congruent exponents rule out primality. -/
def rejects (n b : ℕ) (xs ys : List Block) : Bool :=
  (value xs % (n-1) == value ys % (n-1)) && (shifted n b xs != shifted n b ys)

/-- The evaluator implements the comparison of full powers in both directions. -/
theorem rejects_iff {n b : ℕ} {xs ys : List Block} :
    rejects n b xs ys = true ↔
      value xs ≡ value ys [MOD n-1] ∧
        ¬ b ^ (value xs + 1) ≡ b ^ (value ys + 1) [MOD n] := by
  simp only [rejects, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, shifted_spec, Nat.ModEq, ne_eq]

theorem not_prime {n b : ℕ} {xs ys : List Block} (h : rejects n b xs ys = true) :
    ¬ Nat.Prime n := by
  intro hp
  obtain ⟨eq, ne⟩ := rejects_iff.mp h
  apply ne
  have u := period hp b (value xs)
  rw [show value xs % (n-1) = value ys % (n-1) from eq] at u
  exact u.trans (period hp b (value ys)).symm

end GoldbachCircleToolkit.RadixFermatKit
