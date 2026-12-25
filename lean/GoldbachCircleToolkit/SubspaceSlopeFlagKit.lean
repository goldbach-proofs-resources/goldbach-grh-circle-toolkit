/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Extremal subspaces for weighted linear tests

On any interval of subspaces, maximize the dimension reward at a real slope
minus the weighted sum of image dimensions. The field need not be finite.
Bounded rank profiles give attainment. Nonnegative weights then give extremal
optimizers at each slope and inclusion of every earlier optimizer in every
later optimizer. Only the source needs to be finite-dimensional.

Main entry points: exists_extremes, exists_flags.
See docs/attribution.d/SubspaceSlopeFlagKit.md for scope and provenance.
-/

namespace GoldbachCircleToolkit.SubspaceSlopeFlag

open Module Submodule

variable {K V W ι : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [Fintype ι]

/-- Dimension of the subspace, as a real number. -/
noncomputable def d (X : Submodule K V) : ℝ := finrank K X

/-- Weighted sum of image dimensions of the tests. -/
noncomputable def c (A : ι → V →ₗ[K] W) (w : ι → ℝ) (X : Submodule K V) : ℝ :=
  ∑ i, w i * (finrank K (X.map (A i)) : ℝ)

/-- The map induced on the source and target quotients. -/
def descend (f : V →ₗ[K] W) (X : Submodule K V) : (V ⧸ X) →ₗ[K] (W ⧸ X.map f) :=
  X.mapQ (X.map f) f (le_comap_map _ _)

variable [FiniteDimensional K V]

/-- Dimension is modular. -/
theorem d_modular (X Y : Submodule K V) :
    d (X ⊔ Y) + d (X ⊓ Y) = d X + d Y := by
  unfold d
  exact_mod_cast finrank_sup_add_finrank_inf_eq X Y

/-- Strict inclusion increases dimension. -/
theorem d_strict : StrictMono (d : Submodule K V → ℝ) := by
  intro X Y h
  exact Nat.cast_lt.mpr (finrank_lt_finrank_of_lt h)

/-- Image dimension is submodular for each linear test. -/
theorem image_submodular (f : V →ₗ[K] W) (X Y : Submodule K V) :
    finrank K ((X ⊔ Y : Submodule K V).map f) + finrank K ((X ⊓ Y : Submodule K V).map f) ≤
      finrank K (X.map f) + finrank K (Y.map f) := by
  rw [Submodule.map_sup, ← finrank_sup_add_finrank_inf_eq (X.map f) (Y.map f)]
  exact Nat.add_le_add_left (finrank_mono (map_inf_le f)) _

/-- The rank of the induced test is the difference of image ranks. -/
theorem quotient_rank (f : V →ₗ[K] W) {X Y : Submodule K V} (h : X ≤ Y) :
    finrank K ((Y.map X.mkQ).map (descend f X)) + finrank K (X.map f) =
      finrank K (Y.map f) := by
  have e := ((X.map f).mkQ.comp (Y.map f).subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp, range_subtype, LinearMap.ker_comp, ker_mkQ,
    ← finrank_map_subtype_eq (Y.map f), map_comap_subtype,
    inf_eq_right.mpr (map_mono h)] at e
  rw [← Submodule.map_comp, descend, mapQ_mkQ, Submodule.map_comp]
  exact e

variable (A : ι → V →ₗ[K] W) (w : ι → ℝ)

/-- Nonnegative weights make cost monotone. -/
theorem c_mono (hw : ∀ i, 0 ≤ w i) : Monotone (c A w) := by
  intro X Y h
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (finrank_mono (map_mono h))) (hw i)

/-- Nonnegative combinations of image ranks are submodular. -/
theorem c_submodular (hw : ∀ i, 0 ≤ w i) (X Y : Submodule K V) :
    c A w (X ⊔ Y) + c A w (X ⊓ Y) ≤ c A w X + c A w Y := by
  unfold c
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_add, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hw i)
  exact_mod_cast image_submodular (A i) X Y

/-- On a quotient the cost is the increment from the lower endpoint. -/
theorem quotient_cost {X Y : Submodule K V} (h : X ≤ Y) :
    (∑ i, w i * (finrank K ((Y.map X.mkQ).map (descend (A i) X)) : ℝ)) =
      c A w Y - c A w X := by
  unfold c
  rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_add, ← Nat.cast_add, quotient_rank (A i) h]

/-- Deficit at slope t. Subtracting its value at the lower endpoint
would yield the same maximizers on an interval. -/
noncomputable def deficit (t : ℝ) (X : Submodule K V) : ℝ := t * d X - c A w X

/-- The maximizing subspaces in the closed interval from U to B. -/
def optimizers (U B : Submodule K V) (t : ℝ) : Set (Submodule K V) :=
  {X | X ∈ Set.Icc U B ∧ ∀ Z ∈ Set.Icc U B, deficit A w t Z ≤ deficit A w t X}

/-- Even for signed weights, only finitely many deficits are attained. -/
theorem finite_deficits (t : ℝ) : (Set.range (deficit A w t)).Finite := by
  classical
  let R := Fin (finrank K V + 1)
  let score : R × (ι → R) → ℝ := fun p =>
    t * (p.1.val : ℝ) - ∑ i, w i * ((p.2 i).val : ℝ)
  refine (Set.finite_range score).subset ?_
  rintro _ ⟨X, rfl⟩
  have h (i : ι) : finrank K (X.map (A i)) < finrank K V + 1 :=
    Nat.lt_succ_of_le ((Submodule.finrank_map_le (A i) X).trans X.finrank_le)
  exact ⟨(⟨_, Nat.lt_succ_of_le X.finrank_le⟩, fun i => ⟨_, h i⟩), rfl⟩

variable {A w} {U B X Y : Submodule K V} {t s : ℝ}

/-- Attainment requires no sign condition on the weights. -/
theorem exists_optimizer (A : ι → V →ₗ[K] W) (w : ι → ℝ) (h : U ≤ B) (t : ℝ) :
    (optimizers A w U B t).Nonempty := by
  have hf := (finite_deficits A w t).subset (Set.image_subset_range (deficit A w t) (Set.Icc U B))
  obtain ⟨_, ⟨X, hx, rfl⟩, hm⟩ := Set.exists_max_image _ id hf
    (Set.Nonempty.image _ ⟨U, le_rfl, h⟩)
  exact ⟨X, hx, fun Z hz => hm _ ⟨Z, hz, rfl⟩⟩

/-- Meet and join of maximizers are again maximizers at a fixed slope. -/
theorem closed (hw : ∀ i, 0 ≤ w i) (hx : X ∈ optimizers A w U B t)
    (hy : Y ∈ optimizers A w U B t) :
    X ⊓ Y ∈ optimizers A w U B t ∧ X ⊔ Y ∈ optimizers A w U B t := by
  have hi : X ⊓ Y ∈ Set.Icc U B := ⟨le_inf hx.1.1 hy.1.1, inf_le_left.trans hx.1.2⟩
  have hj : X ⊔ Y ∈ Set.Icc U B := ⟨hx.1.1.trans le_sup_left, sup_le hx.1.2 hy.1.2⟩
  have he := congrArg (fun a : ℝ => t * a) (d_modular X Y)
  have hc := c_submodular A w hw X Y
  have hsum : deficit A w t X + deficit A w t Y ≤
      deficit A w t (X ⊔ Y) + deficit A w t (X ⊓ Y) := by
    unfold deficit
    linarith only [he, hc]
  refine ⟨⟨hi, ?_⟩, ⟨hj, ?_⟩⟩
  · intro Z hz
    linarith only [hsum, hx.2 Z hz, hy.2 _ hj]
  · intro Z hz
    linarith only [hsum, hx.2 _ hi, hy.2 Z hz]

/-- Strictly increasing slopes force inclusion, independently of tie breaking. -/
theorem nested (hw : ∀ i, 0 ≤ w i) (ht : t < s) (hx : X ∈ optimizers A w U B t)
    (hy : Y ∈ optimizers A w U B s) : X ≤ Y := by
  by_contra hn
  have hlt : X ⊓ Y < X := lt_of_le_not_ge inf_le_left fun h => hn (h.trans inf_le_right)
  have hpos := mul_pos (sub_pos.mpr ht) (sub_pos.mpr (d_strict hlt))
  have he := congrArg (fun a : ℝ => s * a) (d_modular X Y)
  have hi := hx.2 (X ⊓ Y) ⟨le_inf hx.1.1 hy.1.1, inf_le_left.trans hx.1.2⟩
  have hj := hy.2 (X ⊔ Y) ⟨hx.1.1.trans le_sup_left, sup_le hx.1.2 hy.1.2⟩
  unfold deficit at hi hj
  linarith only [he, c_submodular A w hw X Y, hi, hj, hpos]

/-- At every slope there is a least and a greatest optimizer. These are
ordered by inclusion, even when optimizers of intermediate rank are incomparable. -/
theorem exists_extremes (A : ι → V →ₗ[K] W) (hw : ∀ i, 0 ≤ w i) (h : U ≤ B) (t : ℝ) :
    ∃ L H, IsLeast (optimizers A w U B t) L ∧ IsGreatest (optimizers A w U B t) H := by
  let S := optimizers A w U B t
  have hf : (d '' S).Finite := by
    refine (Set.finite_range (fun k : Fin (finrank K V + 1) => (k.val : ℝ))).subset ?_
    rintro _ ⟨X, _, rfl⟩
    exact ⟨⟨_, Nat.lt_succ_of_le X.finrank_le⟩, rfl⟩
  have hn := (exists_optimizer A w h t).image d
  obtain ⟨_, ⟨L, hl, rfl⟩, hmin⟩ := Set.exists_min_image _ id hf hn
  obtain ⟨_, ⟨H, hh, rfl⟩, hmax⟩ := Set.exists_max_image _ id hf hn
  refine ⟨L, H, ⟨hl, ?_⟩, ⟨hh, ?_⟩⟩
  · intro Z hz
    by_contra hne
    have hlt : L ⊓ Z < L := lt_of_le_not_ge inf_le_left fun e => hne (e.trans inf_le_right)
    exact (d_strict hlt).not_ge (hmin _ ⟨_, (closed hw hl hz).1, rfl⟩)
  · intro Z hz
    by_contra hne
    have hlt : H < H ⊔ Z := lt_of_le_not_ge le_sup_left fun e => hne (le_sup_right.trans e)
    exact (d_strict hlt).not_ge (hmax _ ⟨_, (closed hw hh hz).2, rfl⟩)

/-- Two simultaneous extremal flags. The upper flag at an earlier slope is
contained in the lower flag at any later slope. Closed slope intervals use
the outward endpoints, so the bounds also hold for ties. -/
theorem exists_flags (A : ι → V →ₗ[K] W) (hw : ∀ i, 0 ≤ w i) (h : U ≤ B) :
    ∃ L H : ℝ → Submodule K V,
      (∀ r, IsLeast (optimizers A w U B r) (L r) ∧ IsGreatest (optimizers A w U B r) (H r)) ∧
      (∀ t s, t < s → H t ≤ L s) ∧
      (∀ t r s, t ≤ r → r ≤ s → ∀ Z ∈ optimizers A w U B r, L t ≤ Z ∧ Z ≤ H s) := by
  obtain ⟨L, hL⟩ := Classical.axiomOfChoice (exists_extremes A hw h)
  obtain ⟨H, he⟩ := Classical.axiomOfChoice hL
  refine ⟨L, H, he, fun t s hts => nested hw hts (he t).2.1 (he s).1.1, ?_⟩
  intro t r s ht hs Z hz
  constructor
  · rcases ht.eq_or_lt with e | e
    · subst t
      exact (he r).1.2 hz
    exact nested hw e (he t).1.1 hz
  · rcases hs.eq_or_lt with e | e
    · subst s
      exact (he r).2.2 hz
    exact nested hw e hz (he s).2.1

end GoldbachCircleToolkit.SubspaceSlopeFlag
