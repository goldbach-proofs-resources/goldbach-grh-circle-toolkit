/-
Copyright (c) 2026 PrussianBlueCN. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Certified sums from sparse interval tables

A row carries a natural key and a witness. A computable predicate says which
keys must occur. A decoder checks one witness and returns its additive charge.
The scan walks the half-open interval in lockstep with the table, without
building a dense list of keys.

* `keys_of_scan` identifies the exact ordered support on success.
* `scan_append` joins independent checks at a shared boundary. It needs
  neither a second evaluation of either part nor a bound on the row values.
* `sum_eq_of_scan` and `sum_le_of_scan` transport the computed certificate
  to a mathematical sum using only a local decoder specification.

The empty interval accepts exactly the empty list. A zero charge still
requires a row when its key is active. The checker proves coverage relative
to the supplied predicate, so applications must justify that predicate.

Developed from PrussianBlueCN's work on segmented arithmetic tables.
-/

open Finset

namespace GoldbachCircleToolkit.SparseRangeSum

variable {ρ M : Type*} [AddMonoid M]

/-- Scan `[lo, lo + len)`, consuming exactly one row for each active key.
Failure of any check, or an unconsumed row at the end, returns `none`. -/
def scan (active : ℕ → Bool) (decode : ℕ → ρ → Option M) :
    ℕ → ℕ → List (ℕ × ρ) → Option M
  | _, 0, rows => if rows.isEmpty then some 0 else none
  | lo, len + 1, rows =>
      if active lo then
        match rows with
        | [] => none
        | (key, w) :: rest =>
          if key = lo then
            (decode lo w).bind fun x =>
              (scan active decode (lo + 1) len rest).map (x + ·)
          else none
      else scan active decode (lo + 1) len rows

variable {active : ℕ → Bool} {decode : ℕ → ρ → Option M}
variable {lo len : ℕ} {rows : List (ℕ × ρ)} {total : M}

theorem scan_zero_iff :
    scan active decode lo 0 rows = some total ↔ rows = [] ∧ total = 0 := by
  cases rows <;> simp [scan, eq_comm]

theorem scan_inactive (ha : active lo = false) :
    scan active decode lo (len + 1) rows = scan active decode (lo + 1) len rows := by
  rw [scan.eq_def]
  simp only [ha, Bool.false_eq_true, ite_false]

theorem scan_active_iff (ha : active lo = true) :
    scan active decode lo (len + 1) rows = some total ↔
      ∃ w rest x y, rows = (lo, w) :: rest ∧ decode lo w = some x ∧
        scan active decode (lo + 1) len rest = some y ∧ x + y = total := by
  cases rows with
  | nil => simp [scan, ha]
  | cons head rest =>
    obtain ⟨key, w⟩ := head
    by_cases h : key = lo
    · subst key
      simp [scan, ha, Option.bind_eq_some_iff]
    · simp [scan, ha, h]

/-- Success excludes duplicates, gaps, reordering, inactive keys and out-of-range keys. -/
theorem keys_of_scan (h : scan active decode lo len rows = some total) :
    rows.map Prod.fst = (List.range' lo len).filter active := by
  induction len generalizing lo rows total with
  | zero =>
    obtain ⟨rfl, _⟩ := scan_zero_iff.mp h
    rfl
  | succ len ih =>
    cases ha : active lo with
    | false =>
      rw [scan_inactive ha] at h
      simpa only [List.range'_succ, List.filter_cons_of_neg (by simp [ha] : ¬ active lo = true)]
        using ih h
    | true =>
      obtain ⟨w, rest, x, y, rfl, _, hy, _⟩ := (scan_active_iff ha).mp h
      rw [List.map_cons, List.range'_succ, List.filter_cons_of_pos ha, ih hy]

/-- Combine adjacent certificates in their original order. This works even for a
noncommutative additive monoid. -/
theorem scan_append {n : ℕ} {tail : List (ℕ × ρ)} {other : M}
    (h : scan active decode lo len rows = some total)
    (ht : scan active decode (lo + len) n tail = some other) :
    scan active decode lo (len + n) (rows ++ tail) = some (total + other) := by
  induction len generalizing lo rows total with
  | zero =>
    obtain ⟨rfl, rfl⟩ := scan_zero_iff.mp h
    simpa using ht
  | succ len ih =>
    rw [show lo + (len + 1) = lo + 1 + len by omega] at ht
    rw [Nat.succ_add]
    cases ha : active lo with
    | false =>
      rw [scan_inactive ha] at h ⊢
      exact ih h ht
    | true =>
      obtain ⟨w, rest, x, y, rfl, hx, hy, rfl⟩ := (scan_active_iff ha).mp h
      exact (scan_active_iff ha).mpr ⟨w, rest ++ tail, x, y + other,
        rfl, hx, ih hy ht, (add_assoc _ _ _).symm⟩

section Sums

variable {N : Type*} [AddCommMonoid N]

/-- Lift a local invariant to a whole interval. The relation can track several
quantities at once, including both bounds of an enclosure. -/
theorem sum_rel_of_scan (rel : N → M → Prop) (f : ℕ → N)
    (hz : rel 0 0)
    (hadd : ∀ {a b x y}, rel a x → rel b y → rel (a + b) (x + y))
    (hrow : ∀ i w v, active i = true → decode i w = some v → rel (f i) v)
    (h : scan active decode lo len rows = some total) :
    rel (∑ i ∈ Ico lo (lo + len), if active i then f i else 0) total := by
  induction len generalizing lo rows total with
  | zero =>
    obtain ⟨_, rfl⟩ := scan_zero_iff.mp h
    simpa using hz
  | succ len ih =>
    rw [sum_eq_sum_Ico_succ_bot (by omega : lo < lo + (len + 1)),
      show lo + (len + 1) = lo + 1 + len by omega]
    cases ha : active lo with
    | false =>
      rw [scan_inactive ha] at h
      simpa only [Bool.false_eq_true, ite_false, zero_add] using ih h
    | true =>
      obtain ⟨w, rest, x, y, rfl, hx, hy, rfl⟩ := (scan_active_iff ha).mp h
      rw [ite_eq_left rfl]
      exact hadd (hrow lo w x ha hx) (ih hy)

/-- Evaluate a certified table through an additive projection. For example a
single scan can accumulate a pair of integer totals and expose either coordinate. -/
theorem sum_eq_of_scan (φ : M →+ N) (f : ℕ → N)
    (local_eq : ∀ i w v, active i = true → decode i w = some v → f i = φ v)
    (h : scan active decode lo len rows = some total) :
    (∑ i ∈ Ico lo (lo + len), if active i then f i else 0) = φ total := by
  refine sum_rel_of_scan (fun a x => a = φ x) f (map_zero φ).symm ?_ local_eq h
  intro a b x y ha hb
  rw [map_add, ha, hb]

/-- A one-sided decoder bound also suffices. The target can be real even when
the certificate uses only natural-number arithmetic. -/
theorem sum_le_of_scan [PartialOrder N] [IsOrderedAddMonoid N] (φ : M →+ N) (f : ℕ → N)
    (local_le : ∀ i w v, active i = true → decode i w = some v → f i ≤ φ v)
    (h : scan active decode lo len rows = some total) :
    (∑ i ∈ Ico lo (lo + len), if active i then f i else 0) ≤ φ total := by
  refine sum_rel_of_scan (fun a x => a ≤ φ x) f (by simp) ?_ local_le h
  intro a b x y ha hb
  rw [map_add]
  exact add_le_add ha hb

end Sums

end GoldbachCircleToolkit.SparseRangeSum
