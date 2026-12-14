import Mathlib

/-!
# Counting the integers of a residue class that are coprime to a modulus

For a modulus `q`, a period `P` and a target residue `a`, the predicate
`hit q P a n` says that `n` is congruent to `a` modulo `q` and coprime to `P`,
and `apCount q P a n` counts the `i < n` satisfying it.  When `q` divides `P`
the predicate is `P`-periodic (`hit_periodic`), so the counting function is
additive over one period (`apCount_periodic`) and linearises over whole periods
(`apCount_cycles`).  `apCount` is also the cardinality of the filtered finsets
`range n` (`apCount_eq_card_filter_range`) and of the real-endpoint interval
`Icc 1 ⌊t⌋₊` (`apCount_eq_card_Icc`).

This is the concrete predicate `n % q = a ∧ n.Coprime P`; the generic
periodic-predicate counting layer is the one of `ResidueClassCountKit` and is
deliberately neither restated nor imported here.  The module imports `Mathlib`
only.

The declarations `hit`, `apCount`, `hit_periodic`, `apCount_periodic`,
`apCount_cycles` and `apCount_eq_card_Icc` are adapted from the Apache-2.0
platform formalisation; see `docs/attribution.d/CoprimeApCountKit.md`.
-/

namespace GoldbachCircleToolkit.CoprimeApCount

open Finset

/-- `n` lies in the residue class `a` modulo `q` and is coprime to `P`. -/
def hit (q P a n : ℕ) : Prop := n % q = a ∧ n.Coprime P

/-- The number of `i < n` with `i % q = a` and `i.Coprime P`. -/
def apCount (q P a n : ℕ) : ℕ := Nat.count (fun i : ℕ => i % q = a ∧ i.Coprime P) n

/-- The residue class of `P + n` modulo `q` is that of `n` when `q` divides `P`. -/
private lemma hit_mod_eq {q P n : ℕ} (hd : q ∣ P) : (P + n) % q = n % q := by
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, zero_add, Nat.mod_mod]

/-- Adding one period `P` preserves coprimality with `P`. -/
private lemma hit_coprime_iff {P n : ℕ} : (P + n).Coprime P ↔ n.Coprime P := by
  simp

/-- The predicate `hit q P a` is periodic with period `P` when `q` divides `P`. -/
lemma hit_periodic {q P a n : ℕ} (hd : q ∣ P) : hit q P a (P + n) ↔ hit q P a n := by
  unfold hit
  rw [hit_mod_eq hd, hit_coprime_iff]

/-- One full period of `apCount` adds to the count over the shifted interval.  This is
the concrete `n % q = a ∧ n.Coprime P` instance of the generic periodic-predicate
counting of `ResidueClassCountKit` (`count_shift_period_of_periodic`,
`count_mul_of_periodic`), which is neither imported nor restated here. -/
lemma apCount_periodic {q P a n : ℕ} (hd : q ∣ P) :
    apCount q P a (P + n) = apCount q P a P + apCount q P a n := by
  simp only [apCount]
  rw [Nat.count_add]
  have h : (fun k : ℕ => (P + k) % q = a ∧ (P + k).Coprime P) =
      fun k : ℕ => k % q = a ∧ k.Coprime P := by
    funext k
    exact propext (hit_periodic (q := q) (P := P) (a := a) (n := k) hd)
  simp only [h]

/-- Whole periods linearise the count: `k` periods of mass plus a tail.  As above this
is the concrete-predicate instance of the generic `ResidueClassCountKit` linearisation
`count_mul_of_periodic`. -/
lemma apCount_cycles {q P a k r : ℕ} (hd : q ∣ P) :
    apCount q P a (k * P + r) = k * apCount q P a P + apCount q P a r := by
  induction k with
  | zero => simp [apCount]
  | succ k ih =>
      rw [show (k + 1) * P + r = P + (k * P + r) by ring, apCount_periodic hd, ih]
      ring

/-- `apCount` is the cardinality of the filtered finset `range n`. -/
lemma apCount_eq_card_filter_range (q P a n : ℕ) :
    apCount q P a n = ((range n).filter (fun i => i % q = a ∧ i.Coprime P)).card := by
  rw [apCount, Nat.count_eq_card_filter_range]

/-- `apCount` up to the real endpoint `t` is the cardinality of the filtered
interval `Icc 1 ⌊t⌋₊`. -/
lemma apCount_eq_card_Icc {q P a : ℕ} (hP : 1 < P) (t : ℝ) :
    apCount q P a (⌊t⌋₊ + 1) =
      ((Icc 1 ⌊t⌋₊).filter (fun n => n.Coprime P ∧ n % q = a)).card := by
  have eq : (range (⌊t⌋₊ + 1)).filter (fun n => n % q = a ∧ n.Coprime P) =
      (Icc 1 ⌊t⌋₊).filter (fun n => n.Coprime P ∧ n % q = a) := by
    ext n
    simp only [mem_filter, mem_Icc, mem_range]
    by_cases h0 : n = 0
    · subst n; simp [Nat.ne_of_gt hP]
    · constructor
      · rintro ⟨h, r, c⟩; exact ⟨⟨by omega, by omega⟩, c, r⟩
      · rintro ⟨⟨_, h⟩, c, r⟩; exact ⟨by omega, r, c⟩
  rw [apCount_eq_card_filter_range, eq]

end GoldbachCircleToolkit.CoprimeApCount
