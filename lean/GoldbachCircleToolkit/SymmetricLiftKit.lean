/-
Factor a symmetric array with vanishing two-by-two minors over an injective ring extension.
Main results include SymmetricLift.liftRows, SymmetricLift.exchange.
Original formalization by ZanyDReam with OpenAI Codex. Apache-2.0.
-/
import Mathlib

namespace GoldbachCircleToolkit

namespace SymmetricLift
open scoped IsMulCommutative

private theorem giveRoots {Q σ X : Type} [CommRing Q] [Ring X] [Algebra Q X]
    (W : σ → σ → Q) (hs : ∀ i j, W i j = W j i)
    (Z : σ → X) (hz : ∀ i j, Z i * Z j = algebraMap Q X (W i j))
    (hi : Function.Injective (algebraMap Q X)) :
    ∃ (T : Type) (_ : CommRing T) (e : Q →+* T) (z : σ → T),
      Function.Injective e ∧ ∀ i j, z i * z j = e (W i j) := by
  let S := Algebra.adjoin Q (Set.range Z)
  have hS : IsMulCommutative S := Algebra.isMulCommutative_adjoin Q (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
    change Z i * Z j = Z j * Z i
    rw [hz, hz, hs i j])
  let f (i : σ) : S := ⟨Z i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  refine ⟨S, inferInstance, algebraMap Q S, f, ?_, fun i j => Subtype.ext (hz i j)⟩
  exact fun _ _ e => hi (congrArg Subtype.val e)

/-- A symmetric matrix whose 2 by 2 minors vanish admits a rank-one
    factorization in a faithful commutative ring extension, also over rings
    with zero divisors. The representation acts on scalars and odd vectors. -/
theorem liftRows {Q σ : Type} [CommRing Q] (W : σ → σ → Q)
    (hs : ∀ i j, W i j = W j i)
    (hm : ∀ i j k l, W l j * W i k = W i j * W l k) :
    ∃ (T : Type) (_ : CommRing T) (e : Q →+* T) (z : σ → T),
      Function.Injective e ∧ ∀ i j, z i * z j = e (W i j) := by
  let M := Submodule.span Q (Set.range W)
  let row (i : σ) : M := ⟨W i, Submodule.subset_span ⟨i,rfl⟩⟩
  have rel (v : σ → Q) (hv : v ∈ M) (i j k : σ) : v j * W i k = W i j * v k := by
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l,rfl⟩ := hx
      exact hm i j k l
    | zero => simp
    | add x y _ _ hx hy => simp only [Pi.add_apply, add_mul, mul_add, hx, hy]
    | smul a x _ hx =>
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, hx]
      ring
  let N := Q × M
  let Z (i : σ) : Module.End Q N :=
    { toFun := fun x => (x.2.val i, x.1 • row i)
      map_add' := by intro x y; exact Prod.ext rfl (add_smul x.1 y.1 (row i))
      map_smul' := by intro a x; exact Prod.ext rfl (mul_smul a x.1 (row i)) }
  have hz (i j : σ) : Z i * Z j = algebraMap Q (Module.End Q N) (W i j) := by
    apply LinearMap.ext
    intro x
    change ((x.1 • row j).val i, x.2.val j • row i) = (W i j • x.1, W i j • x.2)
    refine Prod.ext ?_ (Subtype.ext (funext fun k => ?_))
    · change x.1 * W j i = W i j * x.1
      rw [hs j i, mul_comm]
    · exact rel x.2.val x.2.property i j k
  apply giveRoots W hs Z hz
  intro x y he
  have hxy := congrArg (fun T : Module.End Q N => (T (1, 0)).1) he
  change x * 1 = y * 1 at hxy
  simpa using hxy

end SymmetricLift
namespace SymmetricLift

private theorem pair3 (i j : Fin 3) (h : i < j) :
    (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega

set_option maxHeartbeats 1200000 in
theorem exchange {A Q : Type} [CommRing A] [CommRing Q] (ρ : A →+* Q)
    (W : Matrix (Fin 3) (Fin 3) A) (ha : ∀ i j, ρ (W.adjugate i j) = 0) :
    ∀ i j k l, ρ (W i k) * ρ (W j l) = ρ (W i l) * ρ (W j k) := by
  have sub (i j k l : Fin 3) (h : i < j) (g : k < l) :
      ρ (W i k) * ρ (W j l) = ρ (W i l) * ρ (W j k) := by
    rcases pair3 i j h with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;>
      rcases pair3 k l g with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · have h := ha 2 2
      simp [Matrix.adjugate_fin_three] at h
      linear_combination h
    · have h := ha 1 2
      simp [Matrix.adjugate_fin_three] at h
      linear_combination -h
    · have h := ha 0 2
      simp [Matrix.adjugate_fin_three] at h
      linear_combination h
    · have h := ha 2 1
      simp [Matrix.adjugate_fin_three] at h
      linear_combination -h
    · have h := ha 1 1
      simp [Matrix.adjugate_fin_three] at h
      linear_combination h
    · have h := ha 0 1
      simp [Matrix.adjugate_fin_three] at h
      linear_combination -h
    · have h := ha 2 0
      simp [Matrix.adjugate_fin_three] at h
      linear_combination h
    · have h := ha 1 0
      simp [Matrix.adjugate_fin_three] at h
      linear_combination -h
    · have h := ha 0 0
      simp [Matrix.adjugate_fin_three] at h
      linear_combination h
  have row (i j k l : Fin 3) (h : i < j) :
      ρ (W i k) * ρ (W j l) = ρ (W i l) * ρ (W j k) := by
    rcases lt_trichotomy k l with g|rfl|g
    · exact sub i j k l h g
    · rfl
    · exact (sub i j l k h g).symm
  intro i j k l
  rcases lt_trichotomy i j with h|rfl|h
  · exact row i j k l h
  · exact mul_comm _ _
  · rw [mul_comm, row j i l k h, mul_comm]

end SymmetricLift

end GoldbachCircleToolkit
