/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace GoldbachCircleToolkit.SumProductMoment

section Tags
open Finset

variable {F : Type*} [CommRing F] [IsDomain F]

private theorem eq_or_swap {a b c d : F} (hs : a + b = c + d) (hp : a * b = c * d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have hz : (a - c) * (a - d) = 0 := by
    calc
      _ = a * a - a * (c + d) + c * d := by ring
      _ = 0 := by rw [← hs, ← hp]; ring
  rcases mul_eq_zero.mp hz with h | h
  · have ha := sub_eq_zero.mp h
    rw [ha] at hs
    exact Or.inl ⟨ha, add_left_cancel hs⟩
  · have ha := sub_eq_zero.mp h
    rw [ha, add_comm c d] at hs
    exact Or.inr ⟨ha, add_left_cancel hs⟩

variable {ι α : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, CommRing (E i)] [∀ i, IsDomain (E i)]

/-- An injective family of ordered pairs with fixed coordinatewise sums and products
has at most two choices per integral domain, even in characteristic two. -/
theorem card_le_of_tags (T : Finset α) (x y : α → ∀ i, E i)
    (hinj : Set.InjOn (fun z => (x z, y z)) ↑T)
    (s p : ∀ i, E i)
    (hs : ∀ z ∈ T, ∀ i, x z i + y z i = s i)
    (hp : ∀ z ∈ T, ∀ i, x z i * y z i = p i) :
    T.card ≤ 2 ^ Fintype.card ι := by
  classical
  obtain h | ⟨z, hz⟩ := T.eq_empty_or_nonempty
  · simp [h]
  let code : α → ι → Bool := fun w i => decide (x w i = x z i)
  have coord (w) (hw : w ∈ T) (i : ι) :
      (x w i, y w i) = if code w i then (x z i, y z i) else (y z i, x z i) := by
    by_cases h : x w i = x z i
    · have he := (hs w hw i).trans (hs z hz i).symm
      rw [h] at he
      simp [code, h, add_left_cancel he]
    · have he := (eq_or_swap ((hs w hw i).trans (hs z hz i).symm)
        ((hp w hw i).trans (hp z hz i).symm)).resolve_left (fun h' => h h'.1)
      simp [code, h]
      exact he
  have inj : Set.InjOn code ↑T := by
    intro u hu v hv he
    have hpair (i : ι) : (x u i, y u i) = (x v i, y v i) := by
      rw [coord u hu i, coord v hv i, he]
    exact hinj hu hv (Prod.ext (funext fun i => congrArg Prod.fst (hpair i))
      (funext fun i => congrArg Prod.snd (hpair i)))
  simpa only [card_univ, Fintype.card_fun, Fintype.card_bool] using
    card_le_card_of_injOn (t := univ) code (fun _ _ => mem_univ _) inj

end Tags

section Merge
open Finset
variable {α β ι κ : Type*} [DecidableEq β] {M : ℕ}

private theorem energy_on (s : Finset α) (B : Finset β) (π : α → β) (w : α → ℂ)
    (cover : ∀ i ∈ s, π i ∈ B) (hm : ∀ b ∈ B, (s.filter fun i => π i = b).card ≤ M) :
    (∑ b ∈ B, ‖∑ i ∈ s with π i = b, w i‖ ^ 2) ≤ (M : ℝ) * ∑ i ∈ s, ‖w i‖ ^ 2 := by
  rw [← sum_fiberwise_of_maps_to cover (fun i => ‖w i‖ ^ 2), mul_sum]
  refine sum_le_sum fun b hb => ?_
  let u := s.filter fun i => π i = b
  have h : (u.card : ℝ) ≤ M := by exact_mod_cast hm b hb
  have hcs := sum_mul_sq_le_sq_mul_sq u (fun _ => (1 : ℝ)) (fun i => ‖w i‖)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hcs
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le u w) 2).trans
    (hcs.trans
      (mul_le_mul_of_nonneg_right h (sum_nonneg fun _ _ => sq_nonneg _)))

private theorem energy [Fintype α] [Fintype β] (π : α → β) (w : α → ℂ)
    (hm : ∀ b, (univ.filter fun i => π i = b).card ≤ M) :
    (∑ b, ‖∑ i with π i = b, w i‖ ^ 2) ≤ (M : ℝ) * ∑ i, ‖w i‖ ^ 2 :=
  energy_on univ univ π w (fun _ _ => mem_univ _) (fun b _ => hm b)

private theorem product_energy [Fintype ι] [Fintype κ] [Fintype β]
    (π : ι × κ → β) (F : ι → ℂ) (G : κ → ℂ)
    (hm : ∀ b, (univ.filter fun p => π p = b).card ≤ M) :
    (∑ b, ‖∑ p with π p = b, F p.1 * G p.2‖ ^ 2) ≤
      (M : ℝ) * (∑ i, ‖F i‖ ^ 2) * ∑ j, ‖G j‖ ^ 2 := by
  refine (energy π (fun p => F p.1 * G p.2) hm).trans_eq ?_
  simp only [Fintype.sum_prod_type, norm_mul, mul_pow, ← mul_sum, ← sum_mul, mul_assoc]

end Merge

section Expansion
open Finset

variable {α β γ ι κ : Type*} [Fintype α] [Fintype β] [DecidableEq β]
  [Fintype γ] [Fintype ι] [Fintype κ]

private theorem regroup (π : α → β) (u : β → ℂ) (w : α → ℂ) :
    ∑ a, u (π a) * w a = ∑ b, u b * ∑ a ∈ univ.filter (fun i => π i = b), w a := by
  have cover : ∀ a ∈ univ, π a ∈ univ := fun _ _ => mem_univ _
  rw [← sum_fiberwise_of_maps_to cover]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun a ha => by rw [(mem_filter.mp ha).2]

private theorem fiber_bound (π : α → β) (U : β → γ → ℂ) (w : α → ℂ) {C : ℝ}
    (hU : ∀ x : β → ℂ, ∑ j, ‖∑ b, U b j * x b‖ ^ 2 ≤ C * ∑ b, ‖x b‖ ^ 2) :
    ∑ j, ‖∑ a, U (π a) j * w a‖ ^ 2 ≤
      C * ∑ b, ‖∑ a ∈ univ.filter (fun i => π i = b), w a‖ ^ 2 := by
  refine le_trans ?_ (hU (fun b => ∑ a ∈ univ.filter (fun i => π i = b), w a))
  exact le_of_eq (sum_congr rfl fun j _ => by rw [regroup π (fun b => U b j) w])

/-- For two finite systems whose products factor through a common label, retain
the exact merged coefficients in the bound from the label transform. -/
theorem merged_bound (π : ι × κ → β) (U : β → γ → ℂ) (V : ι → γ → ℂ)
    (W : κ → γ → ℂ) (F : ι → ℂ) (G : κ → ℂ) {C : ℝ}
    (hU : ∀ x : β → ℂ, ∑ j, ‖∑ b, U b j * x b‖ ^ 2 ≤ C * ∑ b, ‖x b‖ ^ 2)
    (hV : ∀ a b j, U (π (a, b)) j = V a j * W b j) :
    ∑ j, ‖∑ a, V a j * F a‖ ^ 2 * ‖∑ b, W b j * G b‖ ^ 2 ≤
      C * ∑ b, ‖∑ p ∈ univ.filter (fun i => π i = b), F p.1 * G p.2‖ ^ 2 := by
  refine le_trans ?_ (fiber_bound π U (fun p => F p.1 * G p.2) hU)
  refine le_of_eq (sum_congr rfl fun j _ => ?_)
  rw [← mul_pow, ← norm_mul, Fintype.sum_prod_type, sum_mul]
  congr 2
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [hV]
  exact mul_mul_mul_comm _ _ _ _

end Expansion

section Orthogonality
open Finset
open scoped ComplexConjugate

variable {α β γ δ : Type*} [Fintype α] [DecidableEq α] [Fintype γ]

private theorem sum_norm_sq (U : α → γ → ℂ) {C : ℝ}
    (hU : ∀ a b, ∑ j, U a j * conj (U b j) = if a = b then (C : ℂ) else 0)
    (x : α → ℂ) :
    ∑ j, ‖∑ a, U a j * x a‖ ^ 2 = C * ∑ a, ‖x a‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq,
    ← Complex.mul_conj, map_sum, map_mul]
  simp only [sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  calc
    _ = ∑ b, (∑ j, U a j * conj (U b j)) * (x a * conj (x b)) := by
      refine sum_congr rfl fun b _ => ?_
      rw [sum_mul]
      exact sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _
    _ = _ := by simp [hU, ite_mul]

omit [Fintype α] in
/-- Combine two orthogonal row systems on a Cartesian product of sample spaces. -/
theorem product_orthogonal [DecidableEq β] [Fintype δ]
    (U : α → γ → ℂ) (V : β → δ → ℂ) {C D : ℝ}
    (hU : ∀ a b, ∑ j, U a j * conj (U b j) = if a = b then (C : ℂ) else 0)
    (hV : ∀ a b, ∑ j, V a j * conj (V b j) = if a = b then (D : ℂ) else 0)
    (a b : α × β) :
    ∑ j : γ × δ, (U a.1 j.1 * V a.2 j.2) * conj (U b.1 j.1 * V b.2 j.2) =
      if a = b then ((C * D : ℝ) : ℂ) else 0 := by
  rw [Fintype.sum_prod_type]
  calc
    _ = (∑ j, U a.1 j * conj (U b.1 j)) * (∑ k, V a.2 k * conj (V b.2 k)) := by
      rw [sum_mul]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [map_mul]
      exact mul_mul_mul_comm _ _ _ _
    _ = _ := by
      rw [hU, hV]
      by_cases h : a.1 = b.1 <;> by_cases k : a.2 = b.2 <;> simp [Prod.ext_iff, h, k]

end Orthogonality

open Finset

/-- An upper frame bound for the labels gives a mixed fourth moment estimate
when each label determines coordinatewise sums and products of two injective encodings. -/
theorem sumProductBound {I K J B L : Type*} [Fintype I] [Fintype K] [Fintype J] [Fintype B]
    [DecidableEq B] [Fintype L] {E : L → Type*}
    [∀ l, CommRing (E l)] [∀ l, IsDomain (E l)]
    (x : I → ∀ l, E l) (hx : Function.Injective x)
    (y : K → ∀ l, E l) (hy : Function.Injective y)
    (π : I × K → B) (sumTag prodTag : B → ∀ l, E l)
    (hs : ∀ a b l, x a l + y b l = sumTag (π (a,b)) l)
    (hp : ∀ a b l, x a l * y b l = prodTag (π (a,b)) l)
    (U : B → J → ℂ) (V : I → J → ℂ) (W : K → J → ℂ)
    (F : I → ℂ) (G : K → ℂ)
    {C : ℝ} (hC : 0 ≤ C)
    (hU : ∀ w : B → ℂ, ∑ j, ‖∑ b, U b j * w b‖ ^ 2 ≤ C * ∑ b, ‖w b‖ ^ 2)
    (hV : ∀ a b j, U (π (a,b)) j = V a j * W b j) :
    ∑ j, ‖∑ i, V i j * F i‖ ^ 2 * ‖∑ i, W i j * G i‖ ^ 2 ≤
      C * ((2:ℝ) ^ Fintype.card L * (∑ i, ‖F i‖ ^ 2) * ∑ i, ‖G i‖ ^ 2) := by
  have hm (b : B) : (univ.filter fun p => π p = b).card ≤ 2 ^ Fintype.card L := by
    refine card_le_of_tags _ (fun p => x p.1) (fun p => y p.2) ?_
      (sumTag b) (prodTag b) ?_ ?_
    · intro u _ v _ he
      exact Prod.ext (hx (congrArg Prod.fst he)) (hy (congrArg Prod.snd he))
    · intro p h l
      rw [← (mem_filter.mp h).2]
      exact hs p.1 p.2 l
    · intro p h l
      rw [← (mem_filter.mp h).2]
      exact hp p.1 p.2 l
  refine (merged_bound π U V W F G hU hV).trans ?_
  apply mul_le_mul_of_nonneg_left _ hC
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    product_energy π F G hm

open scoped ComplexConjugate

/-- Counting measure version with orthogonal label rows of common squared norm C. -/
theorem orthogonalBound {I K J B L : Type*} [Fintype I] [Fintype K] [Fintype J] [Fintype B]
    [DecidableEq B] [Fintype L] {E : L → Type*}
    [∀ l, CommRing (E l)] [∀ l, IsDomain (E l)]
    (x : I → ∀ l, E l) (hx : Function.Injective x)
    (y : K → ∀ l, E l) (hy : Function.Injective y)
    (π : I × K → B) (sumTag prodTag : B → ∀ l, E l)
    (hs : ∀ a b l, x a l + y b l = sumTag (π (a,b)) l)
    (hp : ∀ a b l, x a l * y b l = prodTag (π (a,b)) l)
    (U : B → J → ℂ) (V : I → J → ℂ) (W : K → J → ℂ)
    (F : I → ℂ) (G : K → ℂ)
    {C : ℝ} (hC : 0 ≤ C)
    (hU : ∀ a b, ∑ j, U a j * conj (U b j) = if a = b then (C : ℂ) else 0)
    (hV : ∀ a b j, U (π (a,b)) j = V a j * W b j) :
    ∑ j, ‖∑ i, V i j * F i‖ ^ 2 * ‖∑ i, W i j * G i‖ ^ 2 ≤
      C * ((2:ℝ) ^ Fintype.card L * (∑ i, ‖F i‖ ^ 2) * ∑ i, ‖G i‖ ^ 2) :=
  sumProductBound x hx y hy π sumTag prodTag hs hp U V W F G hC
    (fun z => (sum_norm_sq U hU z).le) hV

end GoldbachCircleToolkit.SumProductMoment
