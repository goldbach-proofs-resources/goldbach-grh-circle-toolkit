/-
Prove cancellation of a matching-sum Pfaffian under a transposition preserving the matrix.
Main results include PairedPfaffian.pf, PairedPfaffian.canon, PairedPfaffian.term_eq, PairedPfaffian.swap_zero.
Original formalization by ZanyDReam with OpenAI Codex. Apache-2.0.
-/
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.RingTheory.Ideal.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.Order.Preorder.Finite

namespace GoldbachCircleToolkit

section
namespace PairedPfaffian
variable {R : Type} [CommRing R]
abbrev P (r : ℕ) := Equiv.Perm (Fin (2*r))
def a {r : ℕ} (i : Fin r) : Fin (2*r) := ⟨2*i.val, by omega⟩
def b {r : ℕ} (i : Fin r) : Fin (2*r) := ⟨2*i.val+1, by omega⟩
def good {r : ℕ} (σ : P r) : Prop := (∀ i, σ (a i) < σ (b i)) ∧ StrictMono (σ ∘ a)

noncomputable def pf (r : ℕ) (D : Matrix (Fin (2*r)) (Fin (2*r)) R) : R := by
  classical
  exact ∑ σ : P r, if good σ then ((Equiv.Perm.sign σ : ℤ) : R) *
    ∏ i, D (σ (a i)) (σ (b i)) else 0

end PairedPfaffian
end

section
namespace PairedPfaffian

variable {r : ℕ}
def rel (σ τ : P r) : Prop :=
  ∃ (u : Equiv.Perm (Fin r)) (s : Fin r → Bool), ∀ i,
    σ (a i) = (if s i then τ (b (u i)) else τ (a (u i))) ∧
    σ (b i) = (if s i then τ (a (u i)) else τ (b (u i)))

noncomputable def term {R : Type} [CommRing R]
    (D : Matrix (Fin (2*r)) (Fin (2*r)) R) (σ : P r) :=
  ((Equiv.Perm.sign σ : ℤ) : R) * ∏ i, D (σ (a i)) (σ (b i))

end PairedPfaffian
end

section
namespace PairedPfaffian

variable {r : ℕ} {σ τ ρ : P r}

theorem rel_symm (h : rel σ τ) : rel τ σ := by
  obtain ⟨u,s,h⟩ := h
  refine ⟨u.symm, fun i ↦ s (u.symm i), fun i ↦ ?_⟩
  have H := h (u.symm i)
  rw [Equiv.apply_symm_apply] at H
  cases h0 : s (u.symm i) <;> simp [h0] at H ⊢ <;> simp [H]

theorem rel_trans (h : rel σ τ) (k : rel τ ρ) : rel σ ρ := by
  obtain ⟨u,s,h⟩ := h
  obtain ⟨v,t,k⟩ := k
  refine ⟨u.trans v,fun i ↦ Bool.xor (s i) (t (u i)),fun i ↦ ?_⟩
  have H := h i
  have L := k (u i)
  cases hs : s i <;> cases ht : t (u i) <;> simp [hs,ht] at H L ⊢ <;> simp [H,L]

theorem rel_left (p : P r) (h : rel σ τ) : rel (p * σ) (p * τ) := by
  obtain ⟨u,s,h⟩ := h
  refine ⟨u,s,fun i ↦ ?_⟩
  simp only [Equiv.Perm.mul_apply, (h i).1, (h i).2]
  split <;> exact ⟨rfl,rfl⟩

end PairedPfaffian
end

section
namespace PairedPfaffian

theorem cover {r : ℕ} (i : Fin (2*r)) : (∃ j, i = a j) ∨ ∃ j, i = b j := by
  let j : Fin r := ⟨i.val / 2, by omega⟩
  by_cases h : i.val % 2 = 0
  · exact Or.inl ⟨j, Fin.ext (by simp only [a,j]; omega)⟩
  · exact Or.inr ⟨j, Fin.ext (by simp only [b,j]; omega)⟩

private theorem interleave {r : ℕ} (x y : Fin r → Fin (2*r)) :
    ∃ f : Fin (2*r) → Fin (2*r), (∀ i, f (a i) = x i) ∧ ∀ i, f (b i) = y i := by
  let j : Fin (2*r) → Fin r := fun i => ⟨i.val / 2, by omega⟩
  have h₁ (i : Fin r) : j (a i) = i := Fin.ext (by simp only [j,a]; omega)
  have h₂ (i : Fin r) : j (b i) = i := Fin.ext (by simp only [j,b]; omega)
  refine ⟨fun i => if i.val % 2 = 0 then x (j i) else y (j i), ?_, ?_⟩
  · intro i
    simp only [ite_eq_left (show (a i).val % 2 = 0 by simp only [a]; omega), h₁]
  · intro i
    simp only [ite_eq_right (show (b i).val % 2 ≠ 0 by simp only [b]; omega), h₂]

theorem canon {r : ℕ} (σ : P r) : ∃! τ : P r, good τ ∧ rel σ τ := by
  let x := fun i => min (σ (a i)) (σ (b i))
  let y := fun i => max (σ (a i)) (σ (b i))
  have hne (i : Fin r) : σ (a i) ≠ σ (b i) :=
    σ.injective.ne (by intro h; have := congrArg Fin.val h; simp only [a,b] at this; omega)
  let u := Tuple.sort x
  obtain ⟨f,hfa,hfb⟩ := interleave (x ∘ u) (y ∘ u)
  let s := fun i => decide (σ (b i) < σ (a i))
  have hrel (i : Fin r) :
      σ (a i) = (if s i then f (b (u.symm i)) else f (a (u.symm i))) ∧
      σ (b i) = (if s i then f (a (u.symm i)) else f (b (u.symm i))) := by
    rcases lt_or_gt_of_ne (hne i) with h | h
    · simp [s, h.not_gt, hfa, hfb, x, y, min_eq_left h.le, max_eq_right h.le]
    · simp [s, h, hfa, hfb, x, y, min_eq_right h.le, max_eq_left h.le]
  have hsurj : Function.Surjective f := by
    intro z
    obtain ⟨t,rfl⟩ := σ.surjective z
    rcases cover t with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · rw [(hrel i).1]
      split <;> exact ⟨_, rfl⟩
    · rw [(hrel i).2]
      split <;> exact ⟨_, rfl⟩
  let τ : P r := Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj,rfl⟩)
  have ha : τ ∘ a = x ∘ u := funext hfa
  have hb : τ ∘ b = y ∘ u := funext hfb
  refine ⟨τ, ⟨⟨?_,?_⟩,u.symm,s,hrel⟩, ?_⟩
  · intro i
    change f (a i) < f (b i)
    rw [hfa, hfb]
    exact min_lt_max.mpr (hne (u i))
  · apply Monotone.strictMono_of_injective
    · rw [ha]
      exact Tuple.monotone_sort _
    · apply τ.injective.comp
      intro i j h
      have := congrArg Fin.val h
      simp only [a] at this
      omega
  · rintro π ⟨⟨hle,hmono⟩,v,t,he⟩
    have hxy (i : Fin r) : x i = π (a (v i)) ∧ y i = π (b (v i)) := by
      have h := (hle (v i)).le
      simp only [x,y,(he i).1,(he i).2]
      split <;> simp [min_eq_left h, min_eq_right h, max_eq_left h, max_eq_right h]
    have hπa : π ∘ a = x ∘ v.symm := by
      funext i
      simp only [Function.comp_apply, (hxy (v.symm i)).1, Equiv.apply_symm_apply]
    have hπb : π ∘ b = y ∘ v.symm := by
      funext i
      simp only [Function.comp_apply, (hxy (v.symm i)).2, Equiv.apply_symm_apply]
    rw [hπa] at hmono
    have hv : v.symm = u := by
      apply Tuple.eq_sort_iff.mpr
      refine ⟨hmono.monotone, ?_⟩
      intro i j _ hij
      exact le_of_eq (congrArg v.symm (hmono.injective hij))
    rw [hv, ← ha] at hπa
    rw [hv, ← hb] at hπb
    apply Equiv.ext
    intro z
    rcases cover z with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · exact congrFun hπa i
    · exact congrFun hπb i

end PairedPfaffian
end

section
namespace PairedPfaffian

open Equiv Equiv.Perm

private def pairLabel (r : ℕ) : Fin r × Bool ≃ Fin (2*r) where
  toFun x := if x.2 then b x.1 else a x.1
  invFun j := (⟨j.val / 2, by omega⟩, decide (j.val % 2 = 1))
  left_inv := by
    rintro ⟨i, _ | _⟩ <;> simp [a, b, Fin.ext_iff]
    omega
  right_inv := by
    intro j
    apply Fin.ext
    simp only [decide_eq_true_eq]
    split <;> simp only [a,b] <;> omega

private def pairFlip (v : Bool) : Equiv.Perm Bool :=
  if v then Equiv.swap false true else 1

private theorem rel_sign {r : ℕ} (σ τ : P r) (u : Equiv.Perm (Fin r)) (s : Fin r → Bool)
    (h : ∀ i, σ (a i) = (if s i then τ (b (u i)) else τ (a (u i))) ∧
      σ (b i) = (if s i then τ (a (u i)) else τ (b (u i)))) :
    sign σ = sign τ * ∏ i, sign (pairFlip (s i)) := by
  let L : Equiv.Perm (Fin r × Bool) := Equiv.prodCongrLeft (fun _ : Bool => u)
  let F : Equiv.Perm (Fin r × Bool) := Equiv.prodCongrRight (fun i => pairFlip (s i))
  have hsgn : sign (L * F) = sign (τ⁻¹ * σ) := by
    apply sign_eq_sign_of_equiv _ _ (pairLabel r)
    rintro ⟨i,v⟩
    have h₀ := (h i).1
    have h₁ := (h i).2
    cases v <;> cases hs : s i <;> simp [L, F, pairFlip, pairLabel, hs, h₀, h₁]
  have hL : sign L = 1 := by
    rw [show L = Equiv.prodCongrLeft (fun _ : Bool => u) from rfl, sign_prodCongrLeft,
      Finset.prod_const, Finset.card_univ, Fintype.card_bool, Int.units_sq]
  have hF : sign F = ∏ i, sign (pairFlip (s i)) := sign_prodCongrRight _
  rw [Equiv.Perm.sign_mul, hL, one_mul, hF] at hsgn
  rw [hsgn, ← Equiv.Perm.sign_mul, mul_inv_cancel_left]

theorem term_eq {R : Type} [CommRing R] {r : ℕ}
    (D : Matrix (Fin (2*r)) (Fin (2*r)) R) (halt : ∀ i j, D i j = -D j i)
    {σ τ : P r} (h : rel σ τ) : term D σ = term D τ := by
  obtain ⟨u,s,h⟩ := h
  unfold term
  rw [rel_sign σ τ u s h, Units.val_mul, Int.cast_mul, Units.coe_prod, Int.cast_prod,
    mul_assoc, ← Finset.prod_mul_distrib,
    ← Equiv.prod_comp u (fun i => D (τ (a i)) (τ (b i)))]
  apply congrArg (_ * ·)
  apply Finset.prod_congr rfl
  intro i _
  rw [(h i).1, (h i).2]
  cases hs : s i
  · simp [pairFlip]
  · simp [pairFlip, sign_swap (by decide : false ≠ true), ← halt]

end PairedPfaffian
end

section
namespace PairedPfaffian

theorem swap_zero {R : Type} [CommRing R] {r : ℕ} (c : R) (hc : 2*c = 1)
    (hcan : ∀ σ : P r, ∃! τ : P r, good τ ∧ rel σ τ)
    (D : Matrix (Fin (2*r)) (Fin (2*r)) R) (halt : ∀ i j, D i j = -D j i)
    (i j : Fin (2*r)) (hij : i ≠ j)
    (he : ∀ u v, D (Equiv.swap i j u) (Equiv.swap i j v) = D u v) : pf r D = 0 := by
  classical
  let s : P r := Equiv.swap i j
  let T := Finset.univ.filter (good (r := r))
  have hT (σ : P r) : σ ∈ T ↔ good σ := by simp [T]
  let F (σ : P r) := (hcan (s*σ)).exists.choose
  have hF (σ : P r) : good (F σ) ∧ rel (s*σ) (F σ) := (hcan (s*σ)).exists.choose_spec
  have hi (σ : P r) (_ : σ ∈ T) : F σ ∈ T := (hT _).mpr (hF σ).1
  have hf (σ : P r) (h : σ ∈ T) : F (F σ) = σ := by
    have hr := rel_left s (hF σ).2
    have hs : s*s = 1 := by ext x; simp [s]
    rw [← mul_assoc, hs, one_mul] at hr
    exact (hcan _).unique (hF (F σ)) ⟨(hT _).mp h, rel_symm hr⟩
  have hm (σ : P r) : term D (F σ) = - term D σ := by
    rw [← term_eq D halt (hF σ).2]
    simp only [term, s, Equiv.Perm.sign_mul,Equiv.Perm.sign_swap hij, Equiv.Perm.mul_apply, he]
    simp
  have h : pf r D = ∑ σ ∈ T, term D σ := by
    unfold pf T term
    rw [Finset.sum_filter]
  have heq : pf r D = -pf r D := by
    rw [h, ← Finset.sum_neg_distrib]
    exact Finset.sum_bij' (fun σ _ ↦ F σ) (fun σ _ ↦ F σ) hi hi hf hf
      (fun σ _ ↦ by rw [hm,neg_neg])
  have hh := eq_neg_iff_add_eq_zero.mp heq
  rw [← two_mul] at hh
  calc
    pf r D = (2*c) * pf r D := by rw [hc,one_mul]
    _ = c * (2 * pf r D) := by ring
    _ = 0 := by rw [hh,mul_zero]

end PairedPfaffian
end

end GoldbachCircleToolkit
