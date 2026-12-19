import GoldbachCircleToolkit.ProjectionEntropyKit

/-!
# Cardinality bounds from sequential observations

At stage i, an observation uᵢ determines all earlier coordinates of
a tuple v, and the pair (uᵢ, vᵢ) has fibres of size at most Mᵢ.
If uᵢ takes at most Lᵢ values and v takes at most R values, then
the number of points raised to the number of stages is at most
R ∏ᵢ Lᵢ Mᵢ. Neither observation needs to determine the point.

Original Lean formalization by catouse with OpenAI Codex, Apache-2.0.
-/

open Finset

noncomputable section
namespace GoldbachCircleToolkit.ProjectionEntropy

open scoped Classical
open Real (log)

namespace SideInformation

variable {α β γ κ ι : Type*} {X D : Finset α} {S : Finset ι}
    {v : ι → α → β} {u : ι → α → γ} {L M : ι → ℝ} {R Y C : ℝ}

def tuple (v : ι → α → β) (S : Finset ι) (x : α) : S → β := fun i => v i x

theorem same_tuple {x y : α} :
    tuple v S x = tuple v S y ↔ ∀ i ∈ S,v i x=v i y :=
  ⟨fun e i hi => congrFun e ⟨i,hi⟩,fun e => funext fun i => e i i.property⟩

/-- More information can only reduce the entropy increment. -/
theorem diminish {f : α → κ} {g : α → γ} (w : α → β)
    (h : ∀ x ∈ X,∀ y ∈ X,g x=g y → f x=f y) :
    entropy X (join g w) - entropy X g ≤ entropy X (join f w) - entropy X f := by
  have e := submodular X f g w
  have a : entropy X (join f g) = entropy X g := by
    apply ker
    intro x hx y hy
    simp only [join,Prod.mk.injEq]
    exact ⟨And.right,fun t => ⟨h x hx y hy t,t⟩⟩
  have b : entropy X (join f (join g w)) = entropy X (join g w) := by
    apply ker
    intro x hx y hy
    simp only [join,Prod.mk.injEq]
    exact ⟨And.right,fun t => ⟨h x hx y hy t.1,t⟩⟩
  rw [a,b] at e
  linarith only [e]

variable [LinearOrder ι]

/-- At stage i the observation determines the earlier coordinates.
It need not be a function of the tuple. -/
def reveals (X : Finset α) (S : Finset ι) (u : ι → α → γ) (v : ι → α → β) :=
  ∀ i ∈ S,∀ j ∈ S,j < i → ∀ x ∈ X,∀ y ∈ X,u i x=u i y → v j x=v j y

theorem chain (ne : X.Nonempty) (h : reveals X S u v) :
    ∑ i ∈ S,(entropy X (join (u i) (v i))-entropy X (u i)) ≤ entropy X (tuple v S) := by
  induction S using Finset.induction_on_max with
  | empty =>
    have f (x : α) : fibre X (tuple v ∅) (tuple v ∅ x) = X := by
      ext y
      rw [in_fibre,same_tuple]
      simp
    have xp := (Nat.cast_pos.mpr (card_pos.mpr ne) : (0:ℝ) < X.card)
    simp only [sum_empty,entropy,load,mass,f,sum_const,nsmul_eq_mul]
    rw [mul_comm,mul_div_cancel_right₀ _ xp.ne',sub_self]
  | @insert i S hm ih =>
    have hi : i ∉ S := fun t => (hm i t).false
    have red : reveals X S u v :=
      fun l hl j hj => h l (mem_insert_of_mem hl) j (mem_insert_of_mem hj)
    have step := diminish (X:=X) (f:=tuple v S) (g:=u i) (v i) (by
      intro x hx y hy eq
      exact same_tuple.mpr fun j hj => h i (mem_insert_self ..) j (mem_insert_of_mem hj)
        (hm j hj) x hx y hy eq)
    have eq : entropy X (tuple v (insert i S)) = entropy X (join (tuple v S) (v i)) := by
      apply ker
      intro x _ y _
      simp only [same_tuple,forall_mem_insert,join,Prod.mk.injEq,and_comm]
    rw [sum_insert hi,eq]
    linarith only [step,ih red]

theorem log_bound (ne : X.Nonempty) (h : reveals X S u v)
    (size : ((X.image (tuple v S)).card:ℝ) ≤ R)
    (seen : ∀ i ∈ S,((X.image (u i)).card:ℝ) ≤ L i)
    (step : ∀ i ∈ S,∀ x ∈ X,mass X (join (u i) (v i)) x ≤ M i) :
    (S.card:ℝ)*log X.card ≤ log R + ∑ i ∈ S,(log (L i)+log (M i)) := by
  have limit : entropy X (tuple v S) ≤ log R := by
    apply range_bound ne
    convert size using 4
  have a := (chain ne h).trans limit
  have b := sum_le_sum (s:=S) fun i hi =>
    (show log X.card-(log (L i)+log (M i)) ≤
        entropy X (join (u i) (v i))-entropy X (u i) by
      linarith only [lower ne (step i hi),range_bound ne (seen i hi)])
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at b
  exact sub_le_iff_le_add.mp (b.trans a)

/-- Each observation reveals the past. Giving the next coordinate
as well leaves at most M i points with that joint observation. -/
theorem product_bound (ne : X.Nonempty) (h : reveals X S u v)
    (size : ((X.image (tuple v S)).card:ℝ) ≤ R)
    (seen : ∀ i ∈ S,((X.image (u i)).card:ℝ) ≤ L i)
    (step : ∀ i ∈ S,∀ x ∈ X,mass X (join (u i) (v i)) x ≤ M i) :
    (X.card:ℝ)^S.card ≤ R * ∏ i ∈ S,(L i*M i) := by
  have xp := (Nat.cast_pos.mpr (card_pos.mpr ne) : (0:ℝ) < X.card)
  have rp : 0 < R := (Nat.cast_pos.mpr (card_pos.mpr (ne.image _))).trans_le size
  have lp (i) (hi : i ∈ S) : 0 < L i :=
    (Nat.cast_pos.mpr (card_pos.mpr (ne.image _))).trans_le (seen i hi)
  have mp (i) (hi : i ∈ S) : 0 < M i := by
    obtain ⟨x,hx⟩ := ne
    exact (pos _ hx).trans_le (step i hi x hx)
  have pp (i) (hi : i ∈ S) := mul_pos (lp i hi) (mp i hi)
  have pr := prod_pos pp
  apply (Real.log_le_log_iff (by positivity) (mul_pos rp pr)).mp
  rw [Real.log_pow,Real.log_mul rp.ne' pr.ne',Real.log_prod (fun i hi => (pp i hi).ne')]
  apply (log_bound ne h size seen step).trans_eq
  congr 1
  exact sum_congr rfl fun i hi => (Real.log_mul (lp i hi).ne' (mp i hi).ne').symm

/-- The ambient fibres may be certified before a subset is chosen. -/
theorem subset_bound (ss : S.Nonempty) (inc : X ⊆ D) (h : reveals X S u v)
    (size : ((X.image (tuple v S)).card:ℝ) ≤ R) (yp : 0 < Y) (cn : 0 ≤ C)
    (many : ∀ i ∈ S,∀ x ∈ D,Y ≤ mass D (u i) x)
    (step : ∀ i ∈ S,∀ x ∈ X,mass X (join (u i) (v i)) x ≤ C) :
    (Y*X.card)^S.card ≤ R*((D.card:ℝ)*C)^S.card := by
  rcases X.eq_empty_or_nonempty with e|ne
  · have rp := (Nat.cast_nonneg (α:=ℝ) _).trans size
    subst X
    rw [card_empty,Nat.cast_zero,mul_zero,zero_pow (card_pos.mpr ss).ne']
    positivity
  have seen (i) (hi : i ∈ S) : ((X.image (u i)).card:ℝ) ≤ D.card/Y := by
    apply (le_div_iff₀ yp).mpr
    have b := sum_le_sum (s:=D.image (u i)) fun z hz =>
      (show Y ≤ ((fibre D (u i) z).card:ℝ) by
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
        exact many i hi x hx)
    rw [sum_const,nsmul_eq_mul,count] at b
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (image_mono _ inc))) yp.le).trans b
  have a := product_bound (L:=fun _ => D.card/Y) (M:=fun _ => C) ne h size seen step
  rw [prod_const] at a
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_left a (pow_nonneg yp.le S.card)).trans_eq
  rw [mul_left_comm,←mul_pow]
  congr 2
  field_simp

end SideInformation

end GoldbachCircleToolkit.ProjectionEntropy
