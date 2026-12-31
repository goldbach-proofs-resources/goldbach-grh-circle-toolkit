/-
Construct integer weights cancelling invariant functions for a finite family of commuting involutions.
Main results include AlternatingOrbit.difference_pairing, AlternatingOrbit.exists_weights.
Original formalization by ZanyDReam with OpenAI Codex. Apache-2.0.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Module.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Nodup

/-!
# Integer weights for commuting involutions

Alternating finite differences isolate a value on an orbit and kill functions
invariant under any selected generator. The target may have torsion.
-/

namespace GoldbachCircleToolkit.AlternatingOrbit

variable {X ι : Type*} [Fintype X] {M : Type*} [AddCommGroup M]

/-- A difference on the weights can be transferred to the test function. -/
theorem difference_pairing (σ : X → X) (hσ : Function.Involutive σ)
    (w : X → ℤ) (f : X → M) :
    (∑ y, (w y - w (σ y)) • f y) =
      (∑ y, w y • f y) - ∑ y, w y • f (σ y) := by
  let e : Equiv.Perm X := ⟨σ, σ, hσ, hσ⟩
  have he : (∑ y, w (σ y) • f y) = ∑ y, w y • f (σ y) := by
    rw [← Equiv.sum_comp e (fun y => w (σ y) • f y)]
    exact Finset.sum_congr rfl fun y _ => by
      change w (σ (σ y)) • f (σ y) = _
      rw [hσ]
  simp only [sub_smul, Finset.sum_sub_distrib, he]

/-- A square-free word uses each chosen generator at most once.
The recovery hypothesis only concerns nonempty words.
The annihilation conclusion needs no restriction on the orbit. -/
theorem exists_weights (M : Type*) [AddCommGroup M] (σ : ι → X → X)
    (hi : ∀ i, Function.Involutive (σ i))
    (hc : ∀ i j, i ≠ j → Function.Commute (σ i) (σ j))
    (x : X) (E : Finset ι) :
    ∃ w : X → ℤ, (∀ i ∈ E, ∀ y, w (σ i y) = -w y) ∧
      (∀ f : X → M,
        (∀ l : List ι, l.Nodup → l ≠ [] → (∀ i ∈ l, i ∈ E) → f (l.foldr σ x) = 0) →
        (∑ y, w y • f y) = f x) ∧
      ∀ i ∈ E, ∀ f : X → M, (∀ y, f (σ i y) = f y) → (∑ y, w y • f y) = 0 := by
  classical
  induction E using Finset.induction_on with
  | empty =>
    refine ⟨fun y => if y = x then 1 else 0,by simp,?_,by simp⟩
    intro f _
    simp [ite_smul]
  | @insert i E hin ih =>
    obtain ⟨w,hw,he,hz⟩ := ih
    refine ⟨fun y => w y - w (σ i y),?_,?_,?_⟩
    · intro j hj y
      dsimp only
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [hi,neg_sub]
      have hne : i ≠ j := fun e => hin (e ▸ hj)
      rw [hc i j hne y,hw _ hj,hw _ hj,neg_sub,neg_sub_neg]
    · intro f hf
      have hsub : ∀ l : List ι, (∀ j ∈ l, j ∈ E) → ∀ j ∈ i :: l, j ∈ insert i E := by
        intro l hl j hj
        exact Finset.mem_insert.mpr ((List.mem_cons.mp hj).imp_right (hl j))
      have hbase := he f (fun l hl hn hs =>
        hf l hl hn (fun j hj => Finset.mem_insert_of_mem (hs j hj)))
      have hstep := he (fun y => f (σ i y)) (fun l hl _ hs =>
        hf (i :: l) (List.nodup_cons.mpr ⟨fun h => hin (hs i h),hl⟩)
          (List.cons_ne_nil _ _) (hsub _ hs))
      have hx : f (σ i x) = 0 := hf [i] (by simp) (by simp) (by simp)
      rw [difference_pairing _ (hi i),hbase,hstep,hx,sub_zero]
    · intro j hj f hf
      rw [difference_pairing _ (hi i)]
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simp only [hf,sub_self]
      have hne : i ≠ j := fun e => hin (e ▸ hj)
      have hs := hz j hj (fun y => f (σ i y)) (fun y => by rw [hc i j hne y,hf])
      rw [hz j hj f hf,hs,sub_zero]

end GoldbachCircleToolkit.AlternatingOrbit
