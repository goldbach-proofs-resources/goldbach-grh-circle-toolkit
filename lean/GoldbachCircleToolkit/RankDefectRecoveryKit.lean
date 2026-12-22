/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Recover extremal defect spaces from a tight rank certificate

Measurement.recover_extrema uses column and output adjunctions to identify both
maximizers under inclusion. Measurement.rounded_max certifies just the value.

Main entry points: Measurement.recover_scaled, Measurement.rounded_max.
See docs/attribution.d/RankDefectRecoveryKit.md for scope and provenance.
-/
namespace GoldbachCircleToolkit.RankDefectRecovery

open Module Submodule

variable {K V W : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K V]
    {M : V →ₗ[K] W} {U : Submodule K V} {C : Submodule K W}

/-- Finite rank-nullity on a subspace, allowing different source and target
universes via the lifted form of Mathlib's rank identity. -/
theorem restricted_rank (M : V →ₗ[K] W) (U : Submodule K V) :
    finrank K (U.map M) + finrank K ↥(U ⊓ LinearMap.ker M) = finrank K U := by
  simpa only [← finrank_eq_rank, Cardinal.lift_natCast, ← Nat.cast_add, Nat.cast_inj] using
    M.lift_rank_map_add_rank_inf_ker U

variable [FiniteDimensional K W]

theorem bound (h : U.map M ≤ C) :
    finrank K U ≤ finrank K C + finrank K (LinearMap.ker M) := by
  rw [← restricted_rank M U]
  exact Nat.add_le_add (finrank_mono h) (finrank_mono inf_le_right)

/-- Equality requires saturation of both the image and the kernel. -/
theorem equality_iff (h : U.map M ≤ C) :
    finrank K U = finrank K C + finrank K (LinearMap.ker M) ↔
      LinearMap.ker M ≤ U ∧ U.map M = C := by
  rw [← restricted_rank M U]
  constructor
  · intro he
    have hk : U ⊓ LinearMap.ker M ≤ LinearMap.ker M := inf_le_right
    have hi := finrank_mono h
    have hj := finrank_mono hk
    exact ⟨inf_eq_right.mp (eq_of_le_of_finrank_eq hk (by omega)),
      eq_of_le_of_finrank_eq h (by omega)⟩
  · rintro ⟨hk, hi⟩
    rw [hi, inf_eq_right.mpr hk]

theorem recover (h : U.map M ≤ C)
    (he : finrank K U = finrank K C + finrank K (LinearMap.ker M)) :
    C.comap M = U := by
  obtain ⟨hk, hi⟩ := (equality_iff h).mp he
  rw [← hi, comap_map_eq, sup_eq_left.mpr hk]

/-- Integer rounding permits signed dimension differences. -/
theorem threshold {t Δ h D : ℤ} (ht : 0 ≤ t) (lo : t * Δ ≤ h)
    (hi : h < t * (D + 1)) : Δ ≤ D := by
  by_contra hn
  exact (lo.trans_lt hi).not_ge (mul_le_mul_of_nonneg_left (by omega) ht)

/-! ## Finite recovery by two adjunctions -/

section Iteration

variable {α : Type*} [PartialOrder α]

/-- A bounded strictly increasing integer potential limits monotone iteration. -/
theorem stable_iterate (f : α → α) (hf : Monotone f) (x : α) (hx : x ≤ f x)
    (r : α → ℕ) (hr : StrictMono r) (n : ℕ) (hn : ∀ y, r y ≤ n) :
    f (f^[n] x) ≤ f^[n] x := by
  have inc (i : ℕ) : f^[i] x ≤ f (f^[i] x) := by
    induction i with
    | zero => exact hx
    | succ i ih => rw [Function.iterate_succ_apply']; exact hf ih
  have aux (i : ℕ) : f (f^[i] x) ≤ f^[i] x ∨ i < r (f (f^[i] x)) := by
    induction i with
    | zero =>
      by_cases h : f x ≤ x
      · exact Or.inl h
      · exact Or.inr (Nat.zero_le _ |>.trans_lt (hr (lt_of_le_not_ge hx h)))
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | h
      · exact Or.inl (hf h)
      by_cases e : f (f (f^[i] x)) ≤ f (f^[i] x)
      · exact Or.inl e
      · exact Or.inr (lt_of_le_of_lt (Nat.succ_le_of_lt h)
          (hr (lt_of_le_not_ge (hf (inc i)) e)))
  exact (aux n).resolve_right (Nat.not_lt.mpr (hn _))

end Iteration

variable {E : Type*} [AddCommGroup E] [Module K E]

/-- A linear measurement with domain powers and output spaces indexed by subspaces
of E. The first adjunction says that collecting columns is left adjoint to
forming domain powers. The second describes the largest subspace whose output
fits a prescribed target. No dimension or optimality assumption enters the data. -/
structure Measurement (K E V W : Type*) [DivisionRing K] [AddCommGroup E] [Module K E]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] where
  test : V →ₗ[K] W
  power : Submodule K E → Submodule K V
  output : Submodule K E → Submodule K W
  columns : Submodule K V → Submodule K E
  pull : Submodule K W → Submodule K E
  domain_gc : GaloisConnection columns power
  output_gc : GaloisConnection output pull
  compatible : ∀ X, (power X).map test ≤ output X

namespace Measurement

variable (A : Measurement K E V W)

/-- The signed defect, already multiplied by the amplification factor when
the domain and output dimensions are scaled. -/
noncomputable def defect (X : Submodule K E) : ℤ :=
  (finrank K (A.power X) : ℤ) - finrank K (A.output X)

/-- A rank check on one candidate. -/
def Tight (X : Submodule K E) : Prop :=
  finrank K (A.power X) = finrank K (A.output X) + finrank K A.test.ker

/-- Collect all columns in the preimage of the current output. -/
def forward (X : Submodule K E) := A.columns ((A.output X).comap A.test)

/-- Pull the measured image back along the output adjunction. -/
def backward (X : Submodule K E) := A.pull ((A.power X).map A.test)

section
omit [FiniteDimensional K V] [FiniteDimensional K W]

theorem forward_mono : Monotone A.forward :=
  fun _ _ h => A.domain_gc.monotone_l (comap_mono (A.output_gc.monotone_l h))

theorem backward_mono : Monotone A.backward :=
  fun _ _ h => A.output_gc.monotone_u (map_mono (A.domain_gc.monotone_u h))

variable [FiniteDimensional K E]

/-- Bottom iteration for the ambient dimension many steps. -/
noncomputable def lower := A.forward^[finrank K E] ⊥

/-- Top iteration for the ambient dimension many steps. -/
noncomputable def upper := A.backward^[finrank K E] ⊤

/-- At the bottom endpoint the entire preimage is recovered. -/
theorem lower_preimage : (A.output A.lower).comap A.test = A.power A.lower := by
  refine le_antisymm ((A.domain_gc _ _).mp ?_) (map_le_iff_le_comap.mp (A.compatible _))
  exact stable_iterate A.forward A.forward_mono ⊥ bot_le
    (fun X => finrank K X) (fun _ _ h => finrank_lt_finrank_of_lt h)
    (finrank K E) (fun X => X.finrank_le)

/-- At the top endpoint the image saturates the output. -/
theorem upper_image : (A.power A.upper).map A.test = A.output A.upper := by
  refine le_antisymm (A.compatible _) ((A.output_gc _ _).mpr ?_)
  exact stable_iterate (α := (Submodule K E)ᵒᵈ) A.backward
    (fun _ _ h => A.backward_mono h) ⊥ bot_le
    (fun X => finrank K E - finrank K ↥(OrderDual.ofDual X))
    (by
      intro X Y h
      have hlt := finrank_lt_finrank_of_lt
        (show OrderDual.ofDual Y < OrderDual.ofDual X from h)
      have hle := (OrderDual.ofDual X).finrank_le
      dsimp only
      omega)
    (finrank K E) (fun _ => Nat.sub_le _ _)

end

variable [FiniteDimensional K E]

omit [FiniteDimensional K E] in
/-- Every candidate passing the rank check lies between the computed endpoints. -/
theorem sandwich {S : Submodule K E} (h : A.Tight S) :
    A.lower ≤ S ∧ S ≤ A.upper := by
  have hl : A.forward S ≤ S :=
    (A.domain_gc _ _).mpr (recover (A.compatible S) h).le
  have hu : S ≤ A.backward S :=
    (A.output_gc _ _).mp ((equality_iff (A.compatible S)).mp h).2.ge
  constructor
  · unfold lower
    induction finrank K E with
    | zero => exact bot_le
    | succ i ih => rw [Function.iterate_succ_apply']; exact (A.forward_mono ih).trans hl
  · unfold upper
    induction finrank K E with
    | zero => exact le_top
    | succ i ih => rw [Function.iterate_succ_apply']; exact hu.trans (A.backward_mono ih)

/-- A single successful check forces both endpoints to pass. -/
theorem endpoints_tight {S : Submodule K E} (h : A.Tight S) :
    A.Tight A.lower ∧ A.Tight A.upper := by
  obtain ⟨hl, hu⟩ := A.sandwich h
  obtain ⟨hk, hi⟩ := (equality_iff (A.compatible S)).mp h
  constructor
  · apply (equality_iff (A.compatible _)).mpr
    rw [← A.lower_preimage]
    refine ⟨LinearMap.ker_le_comap _, map_comap_eq_self ?_⟩
    refine (A.output_gc.monotone_l hl).trans ?_
    rw [← hi]
    rintro _ ⟨x, _, rfl⟩
    exact ⟨x, rfl⟩
  · exact (equality_iff (A.compatible _)).mpr
      ⟨hk.trans (A.domain_gc.monotone_u hu), A.upper_image⟩

omit [FiniteDimensional K E] in
/-- Kernel nullity bounds every signed defect. -/
theorem defect_le (X : Submodule K E) : A.defect X ≤ finrank K A.test.ker := by
  unfold defect
  have := bound (A.compatible X)
  omega

omit [FiniteDimensional K V] [FiniteDimensional K W] [FiniteDimensional K E] in
/-- Exact nullity is equivalent to the rank check. -/
theorem tight_iff (X : Submodule K E) :
    A.Tight X ↔ A.defect X = finrank K A.test.ker := by
  unfold Tight defect
  omega

/-- Recover the least and greatest maximizers of the signed defect from any
one rank witness. The witness need not itself be extremal under inclusion. -/
theorem recover_extrema {S : Submodule K E} (h : A.Tight S) :
    IsLeast {X | ∀ Y, A.defect Y ≤ A.defect X} A.lower ∧
    IsGreatest {X | ∀ Y, A.defect Y ≤ A.defect X} A.upper := by
  obtain ⟨hl, hu⟩ := A.endpoints_tight h
  have tight {X} (hx : ∀ Y, A.defect Y ≤ A.defect X) : A.Tight X :=
    (A.tight_iff _).mpr (le_antisymm (A.defect_le _) (((A.tight_iff _).mp h).ge.trans (hx S)))
  exact ⟨⟨fun Y => (A.defect_le Y).trans ((A.tight_iff _).mp hl).ge,
      fun _ hx => (A.sandwich (tight hx)).1⟩,
    ⟨fun Y => (A.defect_le Y).trans ((A.tight_iff _).mp hu).ge,
      fun _ hx => (A.sandwich (tight hx)).2⟩⟩

omit [FiniteDimensional K E] in
/-- Rounding certifies the value for an integer objective. A strict one-unit
gap alone does not certify the endpoints. -/
theorem rounded_max {t : ℤ} (ht : 0 < t) (d : Submodule K E → ℤ)
    (scale : ∀ X, A.defect X = t * d X) (S : Submodule K E)
    (gap : (finrank K A.test.ker : ℤ) < t * (d S + 1)) :
    ∀ X, d X ≤ d S := by
  intro X
  exact threshold ht.le ((scale X).ge.trans (A.defect_le X)) gap

/-- The lower iteration provides a complete acceptance test for this measurement. -/
theorem accepts_iff : A.Tight A.lower ↔ ∃ X, A.Tight X :=
  ⟨fun h => ⟨_, h⟩, fun ⟨_, h⟩ => (A.endpoints_tight h).1⟩

/-- Recover the extremal maximizers of an unscaled integer objective when
the dimension difference realizes its positive multiple. -/
theorem recover_scaled {t : ℤ} (ht : 0 < t) (d : Submodule K E → ℤ)
    (scale : ∀ X, A.defect X = t * d X) (S : Submodule K E)
    (rank : (finrank K A.test.ker : ℤ) = t * d S) :
    IsLeast {X | ∀ Y, d Y ≤ d X} A.lower ∧
    IsGreatest {X | ∀ Y, d Y ≤ d X} A.upper := by
  have h := A.recover_extrema ((A.tight_iff S).mpr ((scale S).trans rank.symm))
  simpa only [scale, mul_le_mul_iff_right₀ ht] using h

end Measurement

end GoldbachCircleToolkit.RankDefectRecovery
