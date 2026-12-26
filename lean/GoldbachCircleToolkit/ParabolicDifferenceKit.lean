/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Exact differences and weighted energy of scaled parabolas, with bounds for repeated labels and correlated pairs.
Use PhaseParabola.weighted_energy for exact counting or PhaseFiber.parabola_sq under a multiplicity bound. -/
namespace GoldbachCircleToolkit.ParabolicDifference

/-! Ordered differences and weighted additive energy of a scaled parabola. -/
namespace PhaseParabola
open Finset

variable {K : Type*} [Field K] {k l a b c d : K}

def point (k l t : K) : K × K := (k * t, l * t ^ 2)

theorem difference (k l a b : K) :
    point k l a - point k l b = (k * (a - b), l * ((a - b) * (a + b))) := by
  apply Prod.ext <;> change _ - _ = _ <;> simp only [point] <;> ring

theorem point_injective (hk : k ≠ 0) (l : K) : Function.Injective (point k l) := by
  intro a b h
  exact mul_left_cancel₀ hk (congrArg Prod.fst h)

/-- The first coordinate recovers the difference. A nonzero difference
allows recovery of the sum from the second coordinate. -/
theorem sidon (hk : k ≠ 0) (hl : l ≠ 0) (h₂ : (2 : K) ≠ 0)
    (hab : a ≠ b) (h : point k l a - point k l b = point k l c - point k l d) :
    a = c ∧ b = d := by
  rw [difference, difference, Prod.mk.injEq] at h
  have hd : a - b = c - d := mul_left_cancel₀ hk h.1
  have hp := mul_left_cancel₀ hl h.2
  rw [← hd] at hp
  have hs := mul_left_cancel₀ (sub_ne_zero.mpr hab) hp
  constructor
  · apply mul_left_cancel₀ h₂
    calc
      2 * a = (a - b) + (a + b) := by ring
      _ = 2 * c := by rw [hd, hs]; ring
  · apply mul_left_cancel₀ h₂
    calc
      2 * b = (a + b) - (a - b) := by ring
      _ = 2 * d := by rw [hd, hs]; ring

/-- A nonzero vertical vector has no preimage under the difference map. -/
theorem vertical_missing (hk : k ≠ 0) {y : K} (hy : y ≠ 0) (l a b : K) :
    point k l a - point k l b ≠ (0, y) := by
  intro h
  rw [difference, Prod.mk.injEq] at h
  have hz := (mul_eq_zero.mp h.1).resolve_left hk
  exact hy (h.2.symm.trans (by rw [hz, zero_mul, mul_zero]))

/-- Every vector with nonzero first coordinate occurs exactly once. -/
theorem existsUnique_difference (hk : k ≠ 0) (hl : l ≠ 0) (h₂ : (2 : K) ≠ 0)
    {x : K} (hx : x ≠ 0) (y : K) :
    ∃! p : K × K, point k l p.1 - point k l p.2 = (x, y) := by
  let u := x / k
  let v := y / (l * u)
  let a := (v + u) / 2
  let b := (v - u) / 2
  have hu : u ≠ 0 := div_ne_zero hx hk
  have hd : a - b = u := by
    unfold a b
    rw [← sub_div, div_eq_iff h₂]
    ring
  have hs : a + b = v := by
    unfold a b
    rw [← add_div, div_eq_iff h₂]
    ring
  have hp : point k l a - point k l b = (x, y) := by
    rw [difference, hd, hs, ← mul_assoc, mul_div_cancel₀ _ hk,
      mul_div_cancel₀ _ (mul_ne_zero hl hu)]
  refine ⟨(a, b), hp, ?_⟩
  intro p h
  obtain ⟨h₁, h₃⟩ := sidon hk hl h₂ (sub_ne_zero.mp (hd.symm ▸ hu)) (hp.trans h.symm)
  exact Prod.ext h₁.symm h₃.symm

variable [DecidableEq K] {R : Type*} [CommRing R] {s : Finset K}

/-- A weighted difference fiber. No positivity or reality of the weights is required. -/
def fiber (k l : K) (s : Finset K) (g f : K → R) (z : K × K) : R :=
  ∑ c ∈ s, ∑ d ∈ s, if point k l c - point k l d = z then g c * f d else 0

theorem fiber_zero (hk : k ≠ 0) (l : K) (s : Finset K) (g f : K → R) :
    fiber k l s g f 0 = ∑ c ∈ s, f c * g c := by
  unfold fiber
  refine sum_congr rfl fun c hc => ?_
  simp only [sub_eq_zero, (point_injective hk l).eq_iff, sum_ite_eq, ite_eq_left hc, mul_comm]

theorem fiber_ne (hk : k ≠ 0) (hl : l ≠ 0) (h₂ : (2 : K) ≠ 0)
    (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) (g f : K → R) :
    fiber k l s g f (point k l a - point k l b) = g a * f b := by
  unfold fiber
  rw [sum_eq_single_of_mem a ha]
  · rw [sum_eq_single_of_mem b hb]
    · exact ite_eq_left rfl
    · intro d _ hd
      exact ite_eq_right fun h => hd (sidon hk hl h₂ hab h.symm).2.symm
  · intro c _ hc
    exact sum_eq_zero fun d _ => ite_eq_right fun h => hc (sidon hk hl h₂ hab h.symm).1.symm

/-- Taking g to be the conjugate of f gives the additive collision sum
appearing in a weighted fourth moment.
For unit weights the number of ordered collisions is twice the squared
cardinality minus the cardinality. -/
theorem weighted_energy (hk : k ≠ 0) (hl : l ≠ 0) (h₂ : (2 : K) ≠ 0)
    (s : Finset K) (f g : K → R) :
    (∑ a ∈ s, ∑ b ∈ s, f a * g b * fiber k l s g f (point k l a - point k l b)) =
      2 * (∑ a ∈ s, f a * g a) ^ 2 - ∑ a ∈ s, (f a * g a) ^ 2 := by
  let w (a : K) := f a * g a
  let T := ∑ a ∈ s, w a
  have hrow (a : K) (ha : a ∈ s) :
      (∑ b ∈ s, f a * g b * fiber k l s g f (point k l a - point k l b)) =
        w a * (2 * T) - w a ^ 2 := by
    calc
      _ = ∑ b ∈ s, (w a * w b + if a = b then w a * T - w a ^ 2 else 0) := by
        refine sum_congr rfl fun b hb => ?_
        by_cases h : a = b
        · subst b
          rw [sub_self, fiber_zero hk, ite_eq_left rfl]
          unfold T w
          ring
        · rw [fiber_ne hk hl h₂ ha hb h, ite_eq_right h, add_zero]
          unfold w
          ring
      _ = _ := by
        rw [sum_add_distrib, sum_ite_eq, ite_eq_left ha, ← mul_sum]
        unfold T
        ring
  rw [sum_congr rfl hrow, sum_sub_distrib, ← sum_mul]
  unfold T w
  ring

end PhaseParabola

/-! Transfer a label second moment through a map of bounded multiplicity. -/
namespace PhaseFiber
open Finset

variable {X Y Z : Type*} [DecidableEq Y] {m : ℕ} {B : ℝ}

theorem fiber_sq (s : Finset X) (t : Finset Y) (f : X → Y) (g : Y → ℝ)
    (cover : ∀ x ∈ s, f x ∈ t)
    (load : ∀ y ∈ t, (s.filter fun x => f x = y).card ≤ m)
    (moment : ∑ y ∈ t, g y ^ 2 ≤ B) :
    (∑ x ∈ s, |g (f x)|) ^ 2 ≤ (s.card : ℝ) * m * B := by
  have h : (∑ x ∈ s, |g (f x)|) ^ 2 ≤ (s.card : ℝ) * ∑ x ∈ s, g (f x) ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun x => |g (f x)|)
  rw [mul_assoc]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left moment (Nat.cast_nonneg _))
  rw [← sum_fiberwise_of_maps_to cover (fun x => g (f x) ^ 2), mul_sum]
  refine sum_le_sum fun y hy => ?_
  calc
    _ = ∑ _x ∈ s.filter (fun x => f x = y), g y ^ 2 :=
      sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (load y hy)) (sq_nonneg _)

/-- Only collisions of labels attained on the selected parameters matter. -/
theorem fiber_comp_sq [DecidableEq Z] (s : Finset X) (t : Finset Y)
    (k : X → Z) (h : Z → Y) (g : Y → ℝ)
    (cover : ∀ x ∈ s, h (k x) ∈ t)
    (inj : Set.InjOn h (k '' (s : Set X)))
    (load : ∀ z ∈ s.image k, (s.filter fun x => k x = z).card ≤ m)
    (moment : ∑ y ∈ t, g y ^ 2 ≤ B) :
    (∑ x ∈ s, |g (h (k x))|) ^ 2 ≤ (s.card : ℝ) * m * B := by
  refine fiber_sq s t (h ∘ k) g cover (fun y _ => ?_) moment
  by_cases hit : ∃ x ∈ s, h (k x) = y
  · obtain ⟨x, hx, rfl⟩ := hit
    refine le_trans (card_le_card ?_) (load (k x) (mem_image_of_mem k hx))
    intro u hu
    obtain ⟨hs, he⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨hs, inj ⟨u, hs, rfl⟩ ⟨x, hx, rfl⟩ he⟩
  · have hempty : (s.filter fun x => (h ∘ k) x = y) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
      exact hit ⟨x, mem_filter.mp hx⟩
    rw [hempty, card_empty]
    exact Nat.zero_le _

open PhaseParabola

/-- Repeated ordered pairs cost only their own multiplicity off the diagonal. -/
theorem parabola_sq {K : Type*} [Field K] [DecidableEq K] {k l : K}
    (hk : k ≠ 0) (hl : l ≠ 0) (h₂ : (2 : K) ≠ 0)
    (s : Finset X) (t : Finset (K × K)) (p : X → K × K) (g : K × K → ℝ)
    (off : ∀ x ∈ s, (p x).1 ≠ (p x).2)
    (cover : ∀ x ∈ s, point k l (p x).1 - point k l (p x).2 ∈ t)
    (load : ∀ z ∈ s.image p, (s.filter fun x => p x = z).card ≤ m)
    (moment : ∑ y ∈ t, g y ^ 2 ≤ B) :
    (∑ x ∈ s, |g (point k l (p x).1 - point k l (p x).2)|) ^ 2 ≤
      (s.card : ℝ) * m * B := by
  refine fiber_comp_sq s t p (fun z => point k l z.1 - point k l z.2) g cover ?_ load moment
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, _, rfl⟩ he
  exact Prod.ext_iff.mpr (sidon hk hl h₂ (off x hx) he)

end PhaseFiber

/-! Count ratios preserving a nonempty finite support, then pull them back to labels. -/
namespace PhaseOrbit
open Finset

variable {G α V : Type*}

/-- Freeness at just one point suffices, even without an action law. -/
theorem card_le_of_eval (R : Finset G) (S : Finset α) (act : G → α → α) (x : α)
    (hmap : ∀ r ∈ R, act r x ∈ S)
    (hinj : Set.InjOn (fun r => act r x) (↑R : Set G)) :
    R.card ≤ S.card :=
  card_le_card_of_injOn (fun r => act r x) hmap hinj

theorem card_preservers (R : Finset G) (S : Finset α) (act : G → α → α)
    (hne : S.Nonempty) (hmap : ∀ r ∈ R, ∀ x ∈ S, act r x ∈ S)
    (hfree : ∀ x ∈ S, Set.InjOn (fun r => act r x) (↑R : Set G)) :
    R.card ≤ S.card := by
  obtain ⟨x, hx⟩ := hne
  exact card_le_of_eval R S act x (fun r hr => hmap r hr x hx) (hfree x hx)

/-- For nonzero roots one can take the group of units. -/
theorem card_mul_preservers [Group G] (R S : Finset G)
    (hne : S.Nonempty) (hmap : ∀ r ∈ R, ∀ x ∈ S, r * x ∈ S) :
    R.card ≤ S.card := by
  refine card_preservers R S (· * ·) hne hmap ?_
  intro x _ a _ b _ hab
  exact mul_right_cancel hab

/-- Multiplicity is needed only on the exceptional ratios. -/
theorem card_hits [DecidableEq G] (D : Finset V) (R : Finset G) (ratio : V → G)
    (M : ℕ) (hf : ∀ r ∈ R, (D.filter fun v => ratio v = r).card ≤ M) :
    (D.filter fun v => ratio v ∈ R).card ≤ M * R.card := by
  rw [← sum_card_fiberwise_eq_card_filter D R ratio]
  refine (sum_le_sum hf).trans ?_
  simp [Nat.mul_comm]

/-- At a fixed denominator, repeated labels contribute at most their multiplicity.
The order of multiplication also works for noncommutative groups. -/
theorem card_ratio_neighbors [Group G] [DecidableEq G] (D : Finset V)
    (R S : Finset G) (label : V → G) (u : G) (M : ℕ)
    (hne : S.Nonempty) (hmap : ∀ r ∈ R, ∀ x ∈ S, r * x ∈ S)
    (hf : ∀ g, (D.filter fun v => label v = g).card ≤ M) :
    (D.filter fun v => label v / u ∈ R).card ≤ M * S.card := by
  refine (card_hits D R (fun v => label v / u) M ?_).trans
    (Nat.mul_le_mul_left M (card_mul_preservers R S hne hmap))
  intro r _
  refine (card_le_card ?_).trans (hf (r * u))
  intro v hv
  obtain ⟨hvD, heq⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨hvD, by rw [← heq, div_mul_cancel]⟩

end PhaseOrbit

/-! Many off-diagonal correlations from a common direction. -/
namespace OrbitReturn
open Finset
variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Common real projections bound the entire signed Gram sum from below. -/
theorem gram_sum_least (x : I → E) (y : E) (ρ : ℝ)
    (hy : ‖y‖ ≤ 1) (hρ : 0 ≤ ρ) (hp : ∀ i, ρ ≤ (inner ℂ y (x i)).re) :
    (Fintype.card I : ℝ) ^ 2 * ρ ^ 2 ≤ ∑ i, ∑ j, (inner ℂ (x i) (x j)).re := by
  have h : (Fintype.card I : ℝ) * ρ ≤ ‖∑ i, x i‖ := by
    calc
      _ = ∑ _i : I, ρ := by rw [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ ∑ i, (inner ℂ y (x i)).re := sum_le_sum fun i _ => hp i
      _ = (inner ℂ y (∑ i, x i)).re := by rw [inner_sum, Complex.re_sum]
      _ ≤ ‖y‖ * ‖∑ i, x i‖ := re_inner_le_norm (𝕜 := ℂ) _ _
      _ ≤ _ := mul_le_of_le_one_left (norm_nonneg _) hy
  rw [← mul_pow]
  refine (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hρ) h 2).trans_eq ?_
  calc
    _ = (inner ℂ (∑ i, x i) (∑ i, x i)).re := by
      rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow]
      rfl
    _ = _ := by rw [sum_inner]; simp only [inner_sum, Complex.re_sum]

open scoped Classical in
/-- Ordered pairs of distinct labels whose real correlation reaches a threshold. -/
noncomputable def returns (x : I → E) (τ : ℝ) : Finset (I × I) :=
  univ.filter fun p => p.1 ≠ p.2 ∧ τ ≤ (inner ℂ (x p.1) (x p.2)).re

/-- A variable threshold and exact diagonal correction. -/
theorem return_bound (x : I → E) (y : E) (ρ τ : ℝ) (hx : ∀ i, ‖x i‖ ≤ 1)
    (hy : ‖y‖ ≤ 1) (hρ : 0 ≤ ρ) (hp : ∀ i, ρ ≤ (inner ℂ y (x i)).re) :
    (Fintype.card I : ℝ) ^ 2 * ρ ^ 2 ≤ (Fintype.card I : ℝ) ^ 2 * τ +
      ((Fintype.card I : ℝ) + (returns x τ).card) * (1 - τ) := by
  classical
  let P (p : I × I) := p.1 ≠ p.2 ∧ τ ≤ (inner ℂ (x p.1) (x p.2)).re
  have hc (i j : I) : (inner ℂ (x i) (x j)).re ≤
      τ + ((if i = j then (1 : ℝ) else 0) + (if P (i,j) then 1 else 0)) * (1 - τ) := by
    have hu : (inner ℂ (x i) (x j)).re ≤ 1 :=
      (re_inner_le_norm (𝕜 := ℂ) _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (hx j)).trans (hx i))
    by_cases h : i = j
    · rw [h] at hu
      simp only [P, h, ne_eq, not_true_eq_false, false_and, ite_true, ite_false]
      linarith
    by_cases h' : τ ≤ (inner ℂ (x i) (x j)).re
    · simp only [P, h, ne_eq, not_false_eq_true, h', and_self, ite_true, ite_false]
      linarith
    · simpa [P, h, h'] using le_of_not_ge h'
  have hcount : (∑ i, ∑ j, if P (i,j) then (1 : ℝ) else 0) = (returns x τ).card := by
    rw [← Fintype.sum_prod_type' (fun i j => if P (i,j) then (1 : ℝ) else 0)]
    exact sum_boole P univ
  refine (gram_sum_least x y ρ hy hρ hp).trans ?_
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => hc i j).trans_eq ?_
  simp only [sum_add_distrib, ← sum_mul, hcount, sum_const, card_univ, nsmul_eq_mul,
    sum_ite_eq, mem_univ, ite_true]
  ring

/-- At half the squared projection, the number of ordered off-diagonal
returns is at least half the total projection budget minus the diagonal. -/
theorem half_return_bound (x : I → E) (y : E) (ρ : ℝ) (hx : ∀ i, ‖x i‖ ≤ 1)
    (hy : ‖y‖ ≤ 1) (hρ : 0 ≤ ρ) (hp : ∀ i, ρ ≤ (inner ℂ y (x i)).re) :
    (Fintype.card I : ℝ) ^ 2 * ρ ^ 2 / 2 ≤
      (Fintype.card I : ℝ) + (returns x (ρ ^ 2 / 2)).card := by
  have hh := return_bound x y ρ (ρ ^ 2 / 2) hx hy hρ hp
  have hn : 0 ≤ (Fintype.card I : ℝ) + (returns x (ρ ^ 2 / 2)).card := add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  linarith only [hh, mul_nonneg hn (sq_nonneg ρ)]

end OrbitReturn

end GoldbachCircleToolkit.ParabolicDifference
