/-
Copyright (c) 2026 Tsuihanxx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tsuihanxx
-/
import Mathlib

/-!
# Subset-sum padding and uniqueness of power-of-base subset sums

Two general-purpose tools for subset-sum gadget constructions.

* `sum_digits_injective` and its set form `sum_pow_injective`: for a base `2 ≤ b`, an index
  set `Y : Finset (Fin n)` is uniquely determined by the subset sum `∑ i ∈ Y, b ^ i`. The
  proof is digit-uniqueness for base-`b` expansions, via the Horner step
  `sum_mul_pow_succ` and the division-with-remainder splitting `mul_add_decomp`.
* `exists_padding`: extend a weighted system of `m` disjoint adjacent subset pairs on `k₀`
  weights to any `k ≥ k₀` weights, preserving positivity, subset-sum injectivity,
  injectivity of the pair family, disjointness, strict increase and adjacency.

The padding trick sets `B = 1 + ∑ w`, keeps the old weights on the first `k₀` coordinates and
appends the superincreasing binary weights `B * 2 ^ (i - k₀)`. Every subset sum then splits
uniquely as a low part `< B` plus `B` times a binary subset sum, so old pairs survive
unchanged and any subset meeting a new coordinate already exceeds every old pair sum.

## Provenance

Adapted from the contributor's draft `scratch/p1100/assembled.lean` (namespace `T`) in
the local ProofMesh research workspace, recorded as ProofMesh node
`p1100_borrow14_weight_family`. That draft is a problem-specific weight construction for
Erdős problem #1100; this module extracts only the problem-independent steps
(`lin_decomp`, `sum_digit_shift`, `base_inj`, `finset_pow_inj`, `geom_sum_succ`, `pad`),
renames them to Mathlib conventions, states the padding step for an abstract weighted
family instead of the hard-coded `(7, 4, 14, 16)` block parameters, and adds the packaged
`SubsetSumPairFamily` interface.
-/

namespace GoldbachCircleToolkit.SubsetSumPadding

/-! ### Division with remainder -/

/-- Splitting `B * a + b` with both remainders below `B` is unique. -/
theorem mul_add_decomp {B a b a' b' : ℕ} (hB : 0 < B) (hb : b < B) (hb' : b' < B)
    (h : B * a + b = B * a' + b') : a = a' ∧ b = b' := by
  have hq : ∀ (x y : ℕ), y < B → (B * x + y) / B = x := by
    intro x y hy
    rw [Nat.add_comm, Nat.add_mul_div_left y x hB, Nat.div_eq_of_lt hy, zero_add]
  have ha : a = a' := by
    have hdiv := congrArg (· / B) h
    rw [hq a b hb, hq a' b' hb'] at hdiv
    exact hdiv
  subst ha
  omega

/-! ### Horner steps for base-`b` expansions -/

/-- Horner step: a base-`b` digit expansion peels off its lowest digit. -/
theorem sum_mul_pow_succ {b n : ℕ} (d : Fin (n + 1) → ℕ) :
    (∑ j : Fin (n + 1), d j * b ^ j.val) = b * (∑ j : Fin n, d j.succ * b ^ j.val) + d 0 := by
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
  have hsum : (∑ i : Fin n, d i.succ * (b ^ i.val * b)) =
      ∑ i : Fin n, b * (d i.succ * b ^ i.val) :=
    Finset.sum_congr rfl (fun _ _ => by ring)
  omega

/-- Geometric sum step: `∑_{j < n+1} a * b ^ j = b * ∑_{j < n} a * b ^ j + a`. -/
theorem geom_sum_mul_pow_succ (a b n : ℕ) :
    (∑ j : Fin (n + 1), a * b ^ j.val) = b * (∑ j : Fin n, a * b ^ j.val) + a := by
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
  have hsum : (∑ i : Fin n, a * (b ^ i.val * b)) = ∑ i : Fin n, b * (a * b ^ i.val) :=
    Finset.sum_congr rfl (fun _ _ => by ring)
  omega

/-- Full digits: the maximal base-`b` number with `n` digits is `b ^ n - 1`. -/
theorem geom_sum_pred_mul_pow {b n : ℕ} (hb : 1 ≤ b) :
    (∑ j : Fin n, (b - 1) * b ^ j.val) + 1 = b ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hb1 : (b - 1) + 1 = b := Nat.sub_add_cancel hb
    calc (∑ j : Fin (n + 1), (b - 1) * b ^ j.val) + 1
        = b * (∑ j : Fin n, (b - 1) * b ^ j.val) + ((b - 1) + 1) := by
          rw [geom_sum_mul_pow_succ]; ring
      _ = b * ((∑ j : Fin n, (b - 1) * b ^ j.val) + 1) := by rw [hb1]; ring
      _ = b * b ^ n := by rw [ih]
      _ = b ^ (n + 1) := by rw [pow_succ, Nat.mul_comm]

/-! ### Uniqueness of digit expansions -/

/-- Digit vectors with all digits `< b` are uniquely determined by their base-`b` value. -/
theorem sum_digits_injective {b n : ℕ} (hb : 2 ≤ b) {d e : Fin n → ℕ}
    (hd : ∀ j, d j < b) (he : ∀ j, e j < b)
    (h : ∑ j : Fin n, d j * b ^ j.val = ∑ j : Fin n, e j * b ^ j.val) : d = e := by
  induction n with
  | zero =>
    funext j
    exact Fin.elim0 j
  | succ n ih =>
    rw [sum_mul_pow_succ, sum_mul_pow_succ] at h
    obtain ⟨hS, h0⟩ := mul_add_decomp (by omega : 0 < b) (hd 0) (he 0) h
    have ih' : (fun j : Fin n => d j.succ) = (fun j : Fin n => e j.succ) :=
      ih (d := fun j => d j.succ) (e := fun j => e j.succ)
        (fun j => hd j.succ) (fun j => he j.succ) hS
    funext j
    revert j
    exact Fin.cases h0 (fun i => congrFun ih' i)

/-! ### Subset sums of powers are injective -/

/-- For `2 ≤ b`, the subset sum `Y ↦ ∑ i ∈ Y, b ^ i` on `Finset (Fin n)` is injective. -/
theorem sum_pow_injective {b n : ℕ} (hb : 2 ≤ b) :
    Function.Injective (fun Y : Finset (Fin n) => ∑ i ∈ Y, b ^ i.val) := by
  intro Y Y' h
  dsimp only at h
  have ind : ∀ Z : Finset (Fin n),
      (∑ i ∈ Z, b ^ i.val) = ∑ j : Fin n, (if j ∈ Z then 1 else 0) * b ^ j.val := by
    intro Z
    have h1 : (∑ j : Fin n, (if j ∈ Z then 1 else 0) * b ^ j.val) =
        ∑ j : Fin n, (if j ∈ Z then b ^ j.val else 0) := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      split_ifs <;> simp
    rw [h1, Finset.sum_ite_mem, Finset.univ_inter]
  have hd : ∀ j : Fin n, (if j ∈ Y then 1 else 0) < b := by
    intro j
    split_ifs <;> omega
  have he : ∀ j : Fin n, (if j ∈ Y' then 1 else 0) < b := by
    intro j
    split_ifs <;> omega
  have hbe := sum_digits_injective hb hd he ((ind Y).symm.trans (h.trans (ind Y')))
  refine Finset.ext (fun j => ?_)
  have hj := congrFun hbe j
  by_cases h1 : j ∈ Y <;> by_cases h2 : j ∈ Y'
  · exact ⟨fun _ => h2, fun _ => h1⟩
  · simp [h1, h2] at hj
  · simp [h1, h2] at hj
  · exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩

/-! ### Weighted families of disjoint adjacent subset pairs -/

/-- A positive weight family on `Fin k` together with `m` disjoint subset pairs whose sums
are strictly increasing and adjacent: no subset sum lies strictly between the two halves. -/
structure SubsetSumPairFamily (k m : ℕ) where
  /-- The weights. -/
  w : Fin k → ℕ
  /-- The lower half of each pair. -/
  F : Fin m → Finset (Fin k)
  /-- The upper half of each pair. -/
  G : Fin m → Finset (Fin k)
  /-- All weights are positive. -/
  pos : ∀ i, 0 < w i
  /-- Distinct subsets have distinct sums. -/
  sum_inj : Function.Injective (fun X : Finset (Fin k) => X.sum w)
  /-- The lower halves are pairwise distinct. -/
  F_inj : Function.Injective F
  /-- Within each pair the two halves are disjoint. -/
  disjoint : ∀ i, Disjoint (F i) (G i)
  /-- The lower half is strictly smaller. -/
  lt : ∀ i, (F i).sum w < (G i).sum w
  /-- Adjacency: no subset sum lies strictly between the pair's two sums. -/
  adj : ∀ (i : Fin m) (X : Finset (Fin k)),
    (F i).sum w < X.sum w → (G i).sum w ≤ X.sum w

/-- **Subset-sum padding.** A weighted system on `k₀` coordinates extends to any `k ≥ k₀`
coordinates: keep the old weights, append the superincreasing binary weights
`B * 2 ^ (i - k₀)` with `B = 1 + ∑ w`, and map the old pairs along the inclusion.
All six properties survive, and the sums of the padded pairs are unchanged. -/
theorem exists_padding {k₀ k m : ℕ} (hk : k₀ ≤ k) (S : SubsetSumPairFamily k₀ m) :
    ∃ (w' : Fin k → ℕ) (F' G' : Fin m → Finset (Fin k)),
      (∀ i, 0 < w' i) ∧ Function.Injective (fun X : Finset (Fin k) => X.sum w') ∧
      Function.Injective F' ∧ (∀ i, Disjoint (F' i) (G' i)) ∧
      (∀ i, (F' i).sum w' < (G' i).sum w') ∧
      (∀ (i : Fin m) (X : Finset (Fin k)),
        (F' i).sum w' < X.sum w' → (G' i).sum w' ≤ X.sum w') ∧
      (∀ i, (F' i).sum w' = (S.F i).sum S.w) ∧
      (∀ i, (G' i).sum w' = (S.G i).sum S.w) := by
  let B : ℕ := (∑ i : Fin k₀, S.w i) + 1
  have hB : 0 < B := Nat.succ_pos _
  let w' : Fin k → ℕ :=
    fun i => if h : i.val < k₀ then S.w ⟨i.val, h⟩ else B * 2 ^ (i.val - k₀)
  let e : Fin k₀ ↪ Fin k :=
    ⟨fun i => ⟨i.val, by omega⟩, fun a b h => Fin.ext (by
      have hv := congrArg (fun x : Fin k => x.val) h
      dsimp at hv
      exact hv)⟩
  let e₂ : Fin (k - k₀) ↪ Fin k :=
    ⟨fun j => ⟨j.val + k₀, by omega⟩, fun a b h => Fin.ext (by
      have hv := congrArg (fun x : Fin k => x.val) h
      dsimp at hv
      omega)⟩
  let F' : Fin m → Finset (Fin k) := fun i => (S.F i).map e
  let G' : Fin m → Finset (Fin k) := fun i => (S.G i).map e
  have hwe : ∀ j : Fin k₀, w' (e j) = S.w j := by
    intro j
    change (if h : j.val < k₀ then S.w ⟨j.val, h⟩ else B * 2 ^ (j.val - k₀)) = S.w j
    rw [dite_eq_left j.isLt]
  have hw₂ : ∀ j : Fin (k - k₀), w' (e₂ j) = B * 2 ^ j.val := by
    intro j
    change (if h : j.val + k₀ < k₀ then S.w ⟨j.val + k₀, h⟩ else B * 2 ^ (j.val + k₀ - k₀)) =
      B * 2 ^ j.val
    rw [dite_eq_right (by omega)]
    have hsub : j.val + k₀ - k₀ = j.val := by omega
    rw [hsub]
  have hsumF : ∀ i, (F' i).sum w' = (S.F i).sum S.w := by
    intro i
    dsimp only [F']
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl (fun j _ => hwe j)
  have hsumG : ∀ i, (G' i).sum w' = (S.G i).sum S.w := by
    intro i
    dsimp only [G']
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl (fun j _ => hwe j)
  let loOf : Finset (Fin k) → Finset (Fin k₀) := fun X => Finset.univ.filter (fun j => e j ∈ X)
  let hiOf : Finset (Fin k) → Finset (Fin (k - k₀)) :=
    fun X => Finset.univ.filter (fun j => e₂ j ∈ X)
  have hmem_lo : ∀ (X : Finset (Fin k)) (j : Fin k₀), j ∈ loOf X ↔ e j ∈ X := by
    intro X j
    change j ∈ Finset.univ.filter (fun j : Fin k₀ => e j ∈ X) ↔ e j ∈ X
    rw [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ j, h⟩⟩
  have hmem_hi : ∀ (X : Finset (Fin k)) (j : Fin (k - k₀)), j ∈ hiOf X ↔ e₂ j ∈ X := by
    intro X j
    change j ∈ Finset.univ.filter (fun j : Fin (k - k₀) => e₂ j ∈ X) ↔ e₂ j ∈ X
    rw [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ j, h⟩⟩
  have hfilt_lo : ∀ X : Finset (Fin k),
      X.filter (fun i : Fin k => i.val < k₀) = (loOf X).map e := by
    intro X
    ext x
    rw [Finset.mem_filter, Finset.mem_map]
    constructor
    · rintro ⟨hx, hlt⟩
      exact ⟨⟨x.val, hlt⟩, (hmem_lo X _).mpr hx, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨(hmem_lo X a).mp ha, a.isLt⟩
  have hfilt_hi : ∀ X : Finset (Fin k),
      X.filter (fun i : Fin k => ¬ i.val < k₀) = (hiOf X).map e₂ := by
    intro X
    ext x
    rw [Finset.mem_filter, Finset.mem_map]
    constructor
    · rintro ⟨hx, hlt⟩
      have heq : e₂ ⟨x.val - k₀, by omega⟩ = x := by
        apply Fin.ext
        have hv : (e₂ ⟨x.val - k₀, by omega⟩ : Fin k).val = x.val - k₀ + k₀ := rfl
        omega
      refine ⟨⟨x.val - k₀, by omega⟩, ?_, heq⟩
      rw [hmem_hi, heq]
      exact hx
    · rintro ⟨a, ha, rfl⟩
      refine ⟨(hmem_hi X a).mp ha, ?_⟩
      show ¬ (a.val + k₀ < k₀)
      omega
  have hdecomp : ∀ X : Finset (Fin k),
      X.sum w' = (loOf X).sum S.w + B * (hiOf X).sum (fun j => 2 ^ j.val) := by
    intro X
    rw [← Finset.sum_filter_add_sum_filter_not X (fun i : Fin k => i.val < k₀) w']
    rw [hfilt_lo X, hfilt_hi X, Finset.sum_map, Finset.sum_map]
    simp only [hwe, hw₂]
    rw [← Finset.mul_sum]
  refine ⟨w', F', G', ?_, ?_, ?_, ?_, ?_, ?_, hsumF, hsumG⟩
  · intro i
    change 0 < (if h : i.val < k₀ then S.w ⟨i.val, h⟩ else B * 2 ^ (i.val - k₀))
    split_ifs with h
    · exact S.pos ⟨i.val, h⟩
    · exact Nat.mul_pos hB (Nat.pow_pos (by omega))
  · intro X X' hXX'
    have hEq : (loOf X).sum S.w + B * (hiOf X).sum (fun j => 2 ^ j.val) =
        (loOf X').sum S.w + B * (hiOf X').sum (fun j => 2 ^ j.val) := by
      rw [← hdecomp X, ← hdecomp X']
      exact hXX'
    have hlo_lt : (loOf X).sum S.w < B := by
      have h1 : (loOf X).sum S.w ≤ ∑ i : Fin k₀, S.w i :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      calc (loOf X).sum S.w ≤ ∑ i : Fin k₀, S.w i := h1
        _ < (∑ i : Fin k₀, S.w i) + 1 := Nat.lt_succ_self _
        _ = B := rfl
    have hlo_lt' : (loOf X').sum S.w < B := by
      have h1 : (loOf X').sum S.w ≤ ∑ i : Fin k₀, S.w i :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      calc (loOf X').sum S.w ≤ ∑ i : Fin k₀, S.w i := h1
        _ < (∑ i : Fin k₀, S.w i) + 1 := Nat.lt_succ_self _
        _ = B := rfl
    have hEq' : B * (hiOf X).sum (fun j => 2 ^ j.val) + (loOf X).sum S.w =
        B * (hiOf X').sum (fun j => 2 ^ j.val) + (loOf X').sum S.w :=
      (Nat.add_comm _ _).trans (hEq.trans (Nat.add_comm _ _))
    obtain ⟨hpad, hbase⟩ := mul_add_decomp hB hlo_lt hlo_lt' hEq'
    have hlo_eq : loOf X = loOf X' := S.sum_inj hbase
    have hhi_eq : hiOf X = hiOf X' := sum_pow_injective (b := 2) (by omega) hpad
    have hX : X = (loOf X).map e ∪ (hiOf X).map e₂ := by
      rw [← hfilt_lo X, ← hfilt_hi X, Finset.filter_union_filter_not_eq]
    have hX' : X' = (loOf X').map e ∪ (hiOf X').map e₂ := by
      rw [← hfilt_lo X', ← hfilt_hi X', Finset.filter_union_filter_not_eq]
    rw [hX, hX', hlo_eq, hhi_eq]
  · intro i i' h
    exact S.F_inj (Finset.map_injective e h)
  · intro i
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [F', G', Finset.mem_map] at hx hy
    obtain ⟨a, ha, hax⟩ := hx
    obtain ⟨b, hb, hbx⟩ := hy
    have hab : a = b := e.injective (hax.trans hbx.symm)
    subst hab
    exact Finset.disjoint_left.mp (S.disjoint i) ha hb
  · intro i
    rw [hsumF i, hsumG i]
    exact S.lt i
  · intro i X hX
    by_cases h : ∃ j ∈ X, k₀ ≤ j.val
    · obtain ⟨j, hj, hjk⟩ := h
      have h1 : w' j ≤ X.sum w' := Finset.single_le_sum (fun x _ => Nat.zero_le (w' x)) hj
      have h2 : B ≤ w' j := by
        change B ≤ (if h' : j.val < k₀ then S.w ⟨j.val, h'⟩ else B * 2 ^ (j.val - k₀))
        rw [dite_eq_right (by omega)]
        exact Nat.le_mul_of_pos_right B (Nat.pow_pos (by omega))
      have h3 : (S.G i).sum S.w < B := by
        have h3' : (S.G i).sum S.w ≤ ∑ x : Fin k₀, S.w x :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
        calc (S.G i).sum S.w ≤ ∑ x : Fin k₀, S.w x := h3'
          _ < (∑ x : Fin k₀, S.w x) + 1 := Nat.lt_succ_self _
          _ = B := rfl
      have h5 : (G' i).sum w' = (S.G i).sum S.w := hsumG i
      omega
    · have h' : ∀ j ∈ X, j.val < k₀ := by
        intro j hj
        by_contra hlt
        exact h ⟨j, hj, Nat.le_of_not_lt hlt⟩
      have hXf : X = X.filter (fun i : Fin k => i.val < k₀) := by
        ext x
        simp only [Finset.mem_filter]
        exact ⟨fun hx => ⟨hx, h' x hx⟩, fun hx => hx.1⟩
      have hXsum : X.sum w' = (loOf X).sum S.w := by
        calc X.sum w' = (X.filter (fun i : Fin k => i.val < k₀)).sum w' :=
              congrArg (fun s : Finset (Fin k) => s.sum w') hXf
          _ = ((loOf X).map e).sum w' := by rw [hfilt_lo X]
          _ = (loOf X).sum S.w := by
              rw [Finset.sum_map]
              exact Finset.sum_congr rfl (fun j _ => hwe j)
      have h1 : (S.F i).sum S.w < (loOf X).sum S.w := by
        rw [hsumF i] at hX
        omega
      have h2 := S.adj i (loOf X) h1
      rw [hsumG i, hXsum]
      exact h2

/-- Packaged padding: a weighted family on `k₀` coordinates yields one on any `k ≥ k₀`. -/
theorem nonempty_padding {k₀ k m : ℕ} (hk : k₀ ≤ k) (S : SubsetSumPairFamily k₀ m) :
    Nonempty (SubsetSumPairFamily k m) := by
  obtain ⟨w', F', G', hw', hinj', hF', hdisj, hlt, hadj, -, -⟩ := exists_padding hk S
  exact ⟨⟨w', F', G', hw', hinj', hF', hdisj, hlt, hadj⟩⟩

/-- Padded weighted family, as a `SubsetSumPairFamily` on `k` coordinates. -/
noncomputable def pad {k₀ k m : ℕ} (hk : k₀ ≤ k) (S : SubsetSumPairFamily k₀ m) :
    SubsetSumPairFamily k m :=
  Classical.choice (nonempty_padding hk S)

end GoldbachCircleToolkit.SubsetSumPadding
