/-
Copyright (c) 2026 nickname-debug-friend. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Finite incidence rectangles: second moment, cover area, split layers, periodic windows

Six elementary finite-combinatorics facts about subset families of `Fin n`:

* `design_second_moment` — the exact second-moment identity of a two-design: for a block
  family `Y` in which every point lies in `d` blocks and every pair of distinct points in
  `l` blocks, `∑_{B ∈ Y} #(A ∩ B) ^ 2 = d * #A + l * #A * (#A - 1)` for every `A`;
* `cover_area_le_sum` — if `k` rectangles `I h ×ˢ J h` cover the whole grid `Fin m × Fin n`,
  then their total area is at least `m * n`;
* `split_area_recurrence` — the binomial split area `F t = C(t, r) * C(n - t, c)`
  satisfies `(s + 1 - r) * (n - s) * F (s + 1) = (s + 1) * (n - s - c) * F s`;
* `split_area_mono_iff` — with the same normalisation, `F s ≤ F (s + 1)` is equivalent to
  `(s + 1) * c ≤ r * (n - s)`;
* `split_layer_family` — the `r`-subsets of a block `S` and the `c`-subsets of its complement
  form a monochromatic rectangle of the stated area, every row disjoint from every column;
* `interval_anchor_constant` — on the cyclic group `Fin (3 * k + 1)`, if all rotated windows
  of one `k`-point interval carry the same weight `c`, then every `k`-element subset carries
  weight `c` as well.

**Adapted.** The six statements and their proofs are adapted from the upstream Apache-2.0
Lean modules `Conjectures/LogRank/{DesignSecondMoment,CoverArea,SplitAreaRecurrence,
SplitAreaGain,SplitLayerFamily,IntervalAnchor}.lean`. Only the namespace and the declaration
names were changed; the proof scripts keep the upstream argument step by step. The upstream
copyright and licence notice, the per-declaration `file:line` references and the list of
changes are recorded in `docs/attribution.d/DesignRectangleKit.md`.
-/
import Mathlib

namespace GoldbachCircleToolkit.DesignRectangle

/-- **Second moment of a two-design.** If every point lies in exactly `d` blocks of the block
family `Y` and every pair of distinct points lies in exactly `l` blocks, then for every
`A : Finset (Fin n)` the blocks satisfy
`∑_{B ∈ Y} #(A ∩ B) ^ 2 = d * #A + l * #A * (#A - 1)`.

Adapted from `Conjectures/LogRank/DesignSecondMoment.lean:3-7`. -/
theorem design_second_moment (n d l : ℕ) (Y : Finset (Finset (Fin n))) (A : Finset (Fin n))
    (hdeg : ∀ i : Fin n, (Y.filter (fun B => i ∈ B)).card = d)
    (hpair : ∀ i j : Fin n, i ≠ j → (Y.filter (fun B => i ∈ B ∧ j ∈ B)).card = l) :
    Finset.sum Y (fun B => (A ∩ B).card ^ 2) = d * A.card + l * A.card * (A.card - 1) := by
  have hcard : ∀ B : Finset (Fin n),
      (A ∩ B).card = ∑ i ∈ A, (if i ∈ B then 1 else 0) := by
    intro B
    rw [← Finset.filter_mem_eq_inter, Finset.card_eq_sum_ones, Finset.sum_filter]
  have hsq : ∀ B : Finset (Fin n),
      (A ∩ B).card ^ 2 = ∑ i ∈ A, ∑ j ∈ A, (if i ∈ B ∧ j ∈ B then 1 else 0) := by
    intro B
    rw [hcard B, pow_two, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases h1 : i ∈ B <;> by_cases h2 : j ∈ B <;> simp [h1, h2]
  have hinner : ∀ i j : Fin n,
      (∑ B ∈ Y, (if i ∈ B ∧ j ∈ B then 1 else 0)) = (if i = j then d else l) := by
    intro i j
    rw [← Finset.card_filter]
    by_cases hij : i = j
    · subst hij
      have hf : (Y.filter (fun B => i ∈ B ∧ i ∈ B)) = (Y.filter (fun B => i ∈ B)) := by
        congr 1
        ext B
        simp
      rw [hf, hdeg i]
      simp
    · have hif : (if i = j then d else l) = l := by simp [hij]
      rw [hif]
      exact hpair i j hij
  have hkey :
      (∑ i ∈ A, ∑ j ∈ A, (if i = j then d else l)) = d * A.card + l * A.card * (A.card - 1) := by
    have hrow : ∀ i ∈ A, (∑ j ∈ A, (if i = j then d else l)) = d + l * (A.card - 1) := by
      intro i hi
      have hsplit : (∑ j ∈ A, (if i = j then d else l))
          = d + ∑ j ∈ A.erase i, (if i = j then d else l) := by
        have h := Finset.sum_erase_add A (fun j => if i = j then d else l) hi
        simp at h
        omega
      rw [hsplit]
      have hoff : (∑ j ∈ A.erase i, (if i = j then d else l)) = ∑ j ∈ A.erase i, l := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mem_erase] at hj
        have hne' : ¬ (i = j) := fun h => hj.1 h.symm
        have hne : (if i = j then d else l) = l := by simp [hne']
        rw [hne]
      rw [hoff, Finset.sum_const, Finset.card_erase_of_mem hi, nsmul_eq_mul]
      simp only [Nat.cast_id]
      rw [Nat.mul_comm (A.card - 1) l]
    rw [Finset.sum_congr rfl hrow]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    simp only [Nat.cast_id]
    rw [Nat.mul_comm A.card d, Nat.mul_left_comm A.card l (A.card - 1),
      Nat.mul_assoc l A.card (A.card - 1)]
  calc Finset.sum Y (fun B => (A ∩ B).card ^ 2)
      = ∑ B ∈ Y, ∑ i ∈ A, ∑ j ∈ A, (if i ∈ B ∧ j ∈ B then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro B _
          exact hsq B
    _ = ∑ i ∈ A, ∑ B ∈ Y, ∑ j ∈ A, (if i ∈ B ∧ j ∈ B then 1 else 0) := Finset.sum_comm
    _ = ∑ i ∈ A, ∑ j ∈ A, ∑ B ∈ Y, (if i ∈ B ∧ j ∈ B then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro i _
          exact Finset.sum_comm
    _ = ∑ i ∈ A, ∑ j ∈ A, (if i = j then d else l) := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          exact hinner i j
    _ = d * A.card + l * A.card * (A.card - 1) := hkey

/-- **Rectangle cover area bound.** If the `k` rectangles `I h ×ˢ J h` cover every cell
`(i, j)` of the grid `Fin m × Fin n`, then the sum of their areas is at least `m * n`.

Adapted from `Conjectures/LogRank/CoverArea.lean:3-4`. -/
theorem cover_area_le_sum (m n k : ℕ) (I : Fin k → Finset (Fin m)) (J : Fin k → Finset (Fin n))
    (hcov : ∀ i j, ∃ h, i ∈ I h ∧ j ∈ J h) :
    m * n ≤ ∑ h, (I h).card * (J h).card := by
  have hcover : (Finset.univ : Finset (Fin m × Fin n)) ⊆
      (Finset.univ : Finset (Fin k)).biUnion (fun h => (I h) ×ˢ (J h)) := by
    intro p hp
    obtain ⟨i, j⟩ := p
    obtain ⟨h, hi, hj⟩ := hcov i j
    exact Finset.mem_biUnion.mpr ⟨h, Finset.mem_univ h, Finset.mem_product.mpr ⟨hi, hj⟩⟩
  have hbound : ∀ s : Finset (Fin k),
      (s.biUnion (fun h => (I h) ×ˢ (J h))).card ≤ ∑ h ∈ s, (I h).card * (J h).card := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      calc ((I a) ×ˢ (J a) ∪ s.biUnion (fun h => (I h) ×ˢ (J h))).card
          ≤ ((I a) ×ˢ (J a)).card + (s.biUnion (fun h => (I h) ×ˢ (J h))).card :=
            Finset.card_union_le _ _
        _ ≤ (I a).card * (J a).card + ∑ h ∈ s, (I h).card * (J h).card := by
            rw [Finset.card_product]
            exact Nat.add_le_add_left ih _
  calc m * n = (Finset.univ : Finset (Fin m × Fin n)).card := by
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    _ ≤ ((Finset.univ : Finset (Fin k)).biUnion (fun h => (I h) ×ˢ (J h))).card :=
        Finset.card_le_card hcover
    _ ≤ ∑ h : Fin k, (I h).card * (J h).card := by
        have h := hbound Finset.univ
        simpa [Finset.card_product] using h

-- `hrs` and `hc` are kept because they belong to the upstream statement (they make both
-- factors of the identity nonzero), although this polynomial identity does not consume them.
set_option linter.unusedVariables false in
/-- **Split area recurrence.** For `r ≤ s < n` and `c ≤ n - (s + 1)`, the binomial split
area `F t = C(t, r) * C(n - t, c)` satisfies
`(s + 1 - r) * (n - s) * F (s + 1) = (s + 1) * (n - s - c) * F s`.

Adapted from `Conjectures/LogRank/SplitAreaRecurrence.lean:3-4`. -/
theorem split_area_recurrence (n r c s : ℕ) (hrs : r ≤ s) (hsn : s < n)
    (hc : c ≤ n - (s + 1)) :
    let F := fun t => Nat.choose t r * Nat.choose (n - t) c
    (s + 1 - r) * (n - s) * F (s + 1) = (s + 1) * (n - s - c) * F s := by
  dsimp only
  have hns1 : n - (s + 1) = n - s - 1 := by omega
  rw [hns1]
  have hns : n - s - 1 + 1 = n - s := by omega
  have h1 : Nat.choose s r * (s + 1) = Nat.choose (s + 1) r * (s + 1 - r) :=
    Nat.choose_mul_succ_eq s r
  have h2 : Nat.choose (n - s - 1) c * (n - s) = Nat.choose (n - s) c * (n - s - c) := by
    have h := Nat.choose_mul_succ_eq (n - s - 1) c
    rwa [hns] at h
  calc
    (s + 1 - r) * (n - s) * (Nat.choose (s + 1) r * Nat.choose (n - s - 1) c)
        = (Nat.choose (s + 1) r * (s + 1 - r)) * (Nat.choose (n - s - 1) c * (n - s)) := by
          ring
    _ = (Nat.choose s r * (s + 1)) * (Nat.choose (n - s) c * (n - s - c)) := by
          rw [← h1, ← h2]
    _ = (s + 1) * (n - s - c) * (Nat.choose s r * Nat.choose (n - s) c) := by
          ring

/-- **Split area monotonicity criterion.** For `r ≤ s < n` and `c ≤ n - (s + 1)`, the split
area `F t = C(t, r) * C(n - t, c)` does not decrease from `s` to `s + 1` exactly when
`(s + 1) * c ≤ r * (n - s)`.

Adapted from `Conjectures/LogRank/SplitAreaGain.lean:5-8`. -/
theorem split_area_mono_iff (n r c s : ℕ) (hrs : r ≤ s) (hsn : s < n)
    (hc : c ≤ n - (s + 1)) :
    let F := fun t => Nat.choose t r * Nat.choose (n - t) c
    (F s ≤ F (s + 1) ↔ (s + 1) * c ≤ r * (n - s)) := by
  intro F
  have habs : ∀ {m k : ℕ}, k ≤ m → (m + 1 - k) * Nat.choose (m + 1) k = (m + 1) * Nat.choose m k := by
    intro m k hkm
    have h1 : Nat.choose m k = Nat.choose m (m - k) := by simp [Nat.choose_symm hkm]
    have hsub : m + 1 - k = m - k + 1 := by omega
    have hkm1 : k ≤ m + 1 := by omega
    have h2 : Nat.choose (m + 1) k = Nat.choose (m + 1) (m - k + 1) := by
      rw [← hsub]
      simp [Nat.choose_symm hkm1]
    rw [h1, h2, hsub, mul_comm, ← Nat.add_one_mul_choose_eq m (m - k)]
  have heq1 : (s + 1 - r) * Nat.choose (s + 1) r = (s + 1) * Nat.choose s r := habs hrs
  have heq2 : (n - s - c) * Nat.choose (n - s) c = (n - s) * Nat.choose (n - (s + 1)) c := by
    have h := habs hc
    have hns : n - (s + 1) + 1 = n - s := by omega
    rw [hns] at h
    exact h
  have hrec : (s + 1 - r) * (n - s) * F (s + 1) = (s + 1) * (n - s - c) * F s := by
    change (s + 1 - r) * (n - s) * (Nat.choose (s + 1) r * Nat.choose (n - (s + 1)) c) =
        (s + 1) * (n - s - c) * (Nat.choose s r * Nat.choose (n - s) c)
    calc (s + 1 - r) * (n - s) * (Nat.choose (s + 1) r * Nat.choose (n - (s + 1)) c)
        = ((s + 1 - r) * Nat.choose (s + 1) r) * ((n - s) * Nat.choose (n - (s + 1)) c) := by ring
      _ = ((s + 1) * Nat.choose s r) * ((n - s - c) * Nat.choose (n - s) c) := by rw [heq1, ← heq2]
      _ = (s + 1) * (n - s - c) * (Nat.choose s r * Nat.choose (n - s) c) := by ring
  set A := (s + 1 - r) * (n - s)
  set B := (s + 1) * (n - s - c)
  have hA_pos : 0 < A := Nat.mul_pos (by omega) (by omega)
  have hFs_pos : 0 < F s :=
    Nat.mul_pos (Nat.choose_pos hrs) (Nat.choose_pos (by omega))
  have hstep1 : F s ≤ F (s + 1) ↔ A ≤ B := by
    constructor
    · intro hle
      have hmul : A * F s ≤ A * F (s + 1) := Nat.mul_le_mul_left A hle
      rw [hrec] at hmul
      by_contra hgt
      have hlt : B * F s < A * F s := Nat.mul_lt_mul_of_pos_right (by omega) hFs_pos
      omega
    · intro hle
      have hmul : A * F s ≤ B * F s := Nat.mul_le_mul_right (F s) hle
      rw [← hrec] at hmul
      by_contra hgt
      have hlt : A * F (s + 1) < A * F s := Nat.mul_lt_mul_of_pos_left (by omega) hA_pos
      omega
  rw [hstep1]
  have hL : A + r * (n - s) = (s + 1) * (n - s) := by
    have h1 : (s + 1 - r) + r = s + 1 := by omega
    calc (s + 1 - r) * (n - s) + r * (n - s) = ((s + 1 - r) + r) * (n - s) := by ring
      _ = (s + 1) * (n - s) := by rw [h1]
  have hR : B + (s + 1) * c = (s + 1) * (n - s) := by
    have h2 : (n - s - c) + c = n - s := by omega
    calc (s + 1) * (n - s - c) + (s + 1) * c = (s + 1) * ((n - s - c) + c) := by ring
      _ = (s + 1) * (n - s) := by rw [h2]
  omega

/-- **Split layer family.** The `r`-element subsets of a block `S` and the `c`-element subsets
of its complement form a monochromatic rectangle: its area is
`C(#S, r) * C(n - #S, c)`, and every row is disjoint from every column.

Adapted from `Conjectures/LogRank/SplitLayerFamily.lean:12-17`. -/
theorem split_layer_family (n r c : ℕ) (S : Finset (Fin n)) :
    let R := S.powersetCard r
    let C := ((Finset.univ : Finset (Fin n)) \ S).powersetCard c
    R.card * C.card = Nat.choose S.card r * Nat.choose (n - S.card) c ∧
      ∀ A ∈ R, ∀ B ∈ C, Disjoint A B := by
  show (S.powersetCard r).card *
        (((Finset.univ : Finset (Fin n)) \ S).powersetCard c).card =
      Nat.choose S.card r * Nat.choose (n - S.card) c ∧
    ∀ A ∈ S.powersetCard r,
      ∀ B ∈ ((Finset.univ : Finset (Fin n)) \ S).powersetCard c, Disjoint A B
  constructor
  · rw [Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_univ_sdiff,
      Fintype.card_fin]
  · intro A hA B hB
    have hAS : A ⊆ S := (Finset.mem_powersetCard.mp hA).1
    have hBS : B ⊆ (Finset.univ : Finset (Fin n)) \ S := (Finset.mem_powersetCard.mp hB).1
    refine Finset.disjoint_left.mpr ?_
    intro x hx hx'
    exact (Finset.mem_sdiff.mp (hBS hx')).2 (hAS hx)

open scoped Fin.NatCast Fin.CommRing

/-- **Periodic window uniqueness.** On the cyclic group `Fin (3 * k + 1)`, let `layer` be the
`k`-element subsets, `I = {i | i.val < k}` the anchored interval and `orbit I` its rotations.
If a weight vector `w` has the same total `c` on every rotation of `I`, then every `B` in the
whole layer has total `c`. Equivalently, the `3 * k + 1` rotated windows determine the window
sums on the entire layer.

Adapted from `Conjectures/LogRank/IntervalAnchor.lean:7-8`. -/
theorem interval_anchor_constant (k : ℕ) (hk : 2 ≤ k) :
    let n := 3 * k + 1
    let layer := (Finset.univ : Finset (Fin n)).powersetCard k
    let shift := fun (S : Finset (Fin n)) (t : Fin n) => S.image (fun i => i + t)
    let orbit := fun (S : Finset (Fin n)) => (Finset.univ : Finset (Fin n)).image (shift S)
    let I := (Finset.univ : Finset (Fin n)).filter (fun i => i.val < k)
    let lin := fun (w : Fin n → ℝ) (B : Finset (Fin n)) => Finset.sum B w
    ∀ (w : Fin n → ℝ) (c : ℝ), (∀ B ∈ orbit I, lin w B = c) → ∀ B ∈ layer, lin w B = c := by
  classical
  let n := 3 * k + 1
  have : NeZero n := ⟨by dsimp [n]; omega⟩
  let I := (Finset.univ : Finset (Fin n)).filter (fun i => i.val < k)
  let window (t : Fin n) := I.image (fun i => i + t)
  dsimp only
  intro w c horbit B hB
  have hsize : B.card = k := (Finset.mem_powersetCard.mp hB).2
  have windowSum (t : Fin n) : (∑ j ∈ Finset.range k, w ((j : Fin n) + t)) = c := by
    have h := horbit (window t) (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩)
    refine Eq.trans ?_ h
    refine Finset.sum_bij (fun j _ => (j : Fin n) + t) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro j hj
      have hlt := Finset.mem_range.mp hj
      have hjn : j < n := by dsimp [n]; omega
      apply Finset.mem_image.mpr
      exact ⟨(j : Fin n), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa only [Fin.val_natCast, Nat.mod_eq_of_lt hjn] using hlt⟩, rfl⟩
    · intro i hi j hj heq
      have hi' := Finset.mem_range.mp hi
      have hj' := Finset.mem_range.mp hj
      have hin : i < n := by dsimp [n]; omega
      have hjn : j < n := by dsimp [n]; omega
      simpa only [Fin.val_natCast, Nat.mod_eq_of_lt hin, Nat.mod_eq_of_lt hjn]
        using congrArg Fin.val (add_right_cancel heq)
    · intro b hb
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hb
      exact ⟨i.val, Finset.mem_range.mpr (Finset.mem_filter.mp hi).2, by simp⟩
  -- Expand a window of length `k + 1` from each end.
  have step (t : Fin n) : w (t + k) = w t := by
    let f (j : ℕ) := w ((j : Fin n) + t)
    have sliding := (Finset.sum_range_succ f k).symm.trans (Finset.sum_range_succ' f k)
    have first : (∑ j ∈ Finset.range k, f j) = c := windowSum t
    have next : (∑ j ∈ Finset.range k, f (j + 1)) = c := by
      simpa only [f, Nat.cast_add, Nat.cast_one, add_assoc, add_comm (1 : Fin n) t]
        using windowSum (t + 1)
    rw [first, next] at sliding
    simpa [f, add_comm] using add_left_cancel sliding
  -- In `Z/(3k+1)`, three steps of size `k` undo one step of size one.
  have wrap : (1 : Fin n) + k + k + k = 0 := by
    have h : 1 + k + k + k = n := by dsimp [n]; omega
    calc
      _ = ((1 + k + k + k : ℕ) : Fin n) := by push_cast; rfl
      _ = 0 := by rw [h]; apply Fin.ext; simp
  have unitStep (t : Fin n) : w (t + 1) = w t := by
    calc
      _ = w (t + 1 + k + k + k) :=
        ((step (t + 1 + k + k)).trans ((step (t + 1 + k)).trans (step (t + 1)))).symm
      _ = w t := by rw [add_assoc t, add_assoc t, add_assoc t, wrap, add_zero]
  have constantNat (j : ℕ) : w (j : Fin n) = w 0 := by
    induction j with
    | zero => simp
    | succ j ih => simpa only [Nat.cast_succ] using (unitStep (j : Fin n)).trans ih
  have constant (i : Fin n) : w i = w 0 := by simpa using constantNat i.val
  simpa only [constant, Finset.sum_const, Finset.card_range, hsize] using windowSum 0

end GoldbachCircleToolkit.DesignRectangle
