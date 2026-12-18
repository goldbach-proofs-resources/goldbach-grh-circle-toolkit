import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A single subset for testing subadditive quantities

Maximize f(W) / μ(W)^θ over subsets of positive mass. When f is
subadditive and μ superadditive on disjoint unions, every X ⊆ W
satisfies θ f(W) μ(X) ≤ f(X) μ(W) for 0 < θ ≤ 1. Thus a bound
on just one large part of W bounds all subsets of the original set.
The reciprocal integer exponent case gives statements with
natural powers only.

Original Lean formalization by catouse with OpenAI Codex, Apache-2.0.
-/

open Finset

noncomputable section
namespace GoldbachCircleToolkit.SubsetDensity

open scoped Classical

variable {α : Type*} [DecidableEq α] {B W X : Finset α} {f μ : Finset α → ℝ} {θ C : ℝ}

/-- Nonnegative size and mass functions, with zero size on sets of zero mass.
Only disjoint decompositions inside the given finite set matter. -/
structure Data (B : Finset α) (f μ : Finset α → ℝ) : Prop where
  size : ∀ X ⊆ B,0 ≤ f X
  mass : ∀ X ⊆ B,0 ≤ μ X
  null : ∀ X ⊆ B,μ X = 0 → f X = 0
  split : ∀ W ⊆ B,∀ X ⊆ W,f W ≤ f (W \ X) + f X
  join : ∀ W ⊆ B,∀ X ⊆ W,μ (W \ X) + μ X ≤ μ W

/-- A set attaining the largest ratio of size to the chosen power of mass. -/
structure Peak (B W : Finset α) (f μ : Finset α → ℝ) (θ C : ℝ) : Prop where
  sub : W ⊆ B
  pos : 0 < μ W
  nonneg : 0 ≤ C
  tight : f W = C * μ W ^ θ
  upper : ∀ X ⊆ B,f X ≤ C * μ X ^ θ

theorem Data.select (h : Data B f μ) (pos : 0 < μ B) (θ : ℝ) :
    ∃ W C,Peak B W f μ θ C := by
  let family := B.powerset.filter fun X => 0 < μ X
  let ratio (X : Finset α) := f X / μ X ^ θ
  have start : B ∈ family := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),pos⟩
  obtain ⟨W,on,best⟩ := exists_max_image family ratio ⟨B,start⟩
  obtain ⟨sub,p⟩ := mem_filter.mp on
  have inc := mem_powerset.mp sub
  have cn : 0 ≤ ratio W := div_nonneg (h.size _ inc) (Real.rpow_nonneg p.le _)
  refine ⟨W,ratio W,inc,p,cn,(div_mul_cancel₀ _ (Real.rpow_pos_of_pos p θ).ne').symm,?_⟩
  intro X s
  rcases (h.mass X s).eq_or_lt with eq|xp
  · rw [h.null X s eq.symm]
    exact mul_nonneg cn (Real.rpow_nonneg (h.mass X s) _)
  exact (div_le_iff₀ (Real.rpow_pos_of_pos xp θ)).mp
    (best X (mem_filter.mpr ⟨mem_powerset.mpr s,xp⟩))

theorem Peak.cap (p : Peak B W f μ θ C) (h : Data B f μ) (sub : X ⊆ B) :
    f X ≤ f W * (μ X / μ W) ^ θ := by
  apply (p.upper X sub).trans_eq
  rw [p.tight,Real.div_rpow (h.mass X sub) p.pos.le,mul_assoc,
    mul_div_cancel₀ _ (Real.rpow_pos_of_pos p.pos θ).ne']

/-- The exact loss from deleting a subset. -/
theorem Peak.loss (p : Peak B W f μ θ C) (h : Data B f μ) (sub : X ⊆ W) :
    f W * (1 - (μ (W \ X) / μ W) ^ θ) ≤ f X := by
  have b := p.cap h (sdiff_subset.trans p.sub : W \ X ⊆ B)
  have s := h.split W p.sub X sub
  linarith only [s,b]

theorem power_loss {x z w : ℝ} (tp : 0 ≤ θ) (low : θ ≤ 1)
    (wp : 0 < w) (zn : 0 ≤ z) (joint : z + x ≤ w) :
    θ * x ≤ (1 - (z / w) ^ θ) * w := by
  have a := Real.geom_mean_le_arith_mean2_weighted tp (sub_nonneg.mpr low)
    (div_nonneg zn wp.le) zero_le_one (by ring)
  rw [Real.one_rpow,mul_one,mul_one] at a
  have b := mul_le_mul_of_nonneg_right a wp.le
  rw [add_mul,mul_assoc,div_mul_cancel₀ _ wp.ne'] at b
  linarith only [b,mul_le_mul_of_nonneg_left joint tp]

/-- Every subset of the same peak retains a proportion of its size. -/
theorem Peak.share (p : Peak B W f μ θ C) (h : Data B f μ) (tp : 0 ≤ θ)
    (low : θ ≤ 1) (sub : X ⊆ W) : θ * f W * μ X ≤ f X * μ W := by
  have a := power_loss tp low p.pos (h.mass _ (sdiff_subset.trans p.sub))
    (h.join W p.sub X sub)
  have b := mul_le_mul_of_nonneg_left a (h.size W p.sub)
  have c := mul_le_mul_of_nonneg_right (p.loss h sub) p.pos.le
  linarith only [b,c]

theorem compare_powers {x w D : ℝ} (xp : 0 < x) (wp : 0 < w)
    (low : θ ≤ 1) (size : w ≤ D * x) :
    x ^ θ * w ≤ D ^ (1 - θ) * (w ^ θ * x) := by
  have dp : 0 < D := pos_of_mul_pos_left (wp.trans_le size) xp.le
  have e := Real.rpow_le_rpow wp.le size (sub_nonneg.mpr low)
  rw [Real.mul_rpow dp.le xp.le,Real.rpow_sub wp,Real.rpow_sub xp,
    Real.rpow_one,Real.rpow_one,← mul_div_assoc] at e
  have g := (div_le_div_iff₀ (Real.rpow_pos_of_pos wp θ)
    (Real.rpow_pos_of_pos xp θ)).mp e
  linarith only [g]

/-- It suffices to test one substantial subset of a maximizing set. -/
theorem Peak.test {D G : ℝ} (p : Peak B W f μ θ C) (h : Data B f μ)
    (tp : 0 < θ) (low : θ ≤ 1) (sub : X ⊆ W) (xp : 0 < μ X)
    (size : μ W ≤ D * μ X) (gn : 0 ≤ G) (test : f X ≤ G * μ X ^ θ) :
    θ * C ≤ G * D ^ (1 - θ) := by
  have a := p.share h tp.le low sub
  rw [p.tight] at a
  have b := mul_le_mul_of_nonneg_right test p.pos.le
  have c := mul_le_mul_of_nonneg_left (compare_powers xp p.pos low size) gn
  apply le_of_mul_le_mul_right _ (mul_pos (Real.rpow_pos_of_pos p.pos θ) xp)
  linarith only [a,b,c]

theorem Peak.bound {D G : ℝ} (p : Peak B W f μ θ C) (h : Data B f μ)
    (tp : 0 < θ) (low : θ ≤ 1) (sub : X ⊆ W) (xp : 0 < μ X)
    (size : μ W ≤ D * μ X) (gn : 0 ≤ G) (test : f X ≤ G * μ X ^ θ)
    {A : Finset α} (inc : A ⊆ B) :
    θ * f A ≤ G * D ^ (1 - θ) * μ A ^ θ := by
  apply (mul_le_mul_of_nonneg_left (p.upper A inc) tp.le).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (p.test h tp low sub xp size gn test)
    (Real.rpow_nonneg (h.mass A inc) _)

variable {n : ℕ}

theorem density_eq (p : Peak B W f μ (n:ℝ)⁻¹ C) (h : Data B f μ) (hn : 0 < n) :
    f W ^ n = C ^ n * μ W ∧ ∀ X ⊆ B,f X ^ n ≤ C ^ n * μ X := by
  constructor
  · rw [p.tight,mul_pow,Real.rpow_inv_natCast_pow p.pos.le hn.ne']
  intro X sub
  apply (pow_le_pow_left₀ (h.size X sub) (p.upper _ sub) n).trans_eq
  rw [mul_pow,Real.rpow_inv_natCast_pow (h.mass X sub) hn.ne']

/-- When f is an n-th root of a statistic, a high statistic per unit mass
propagates to every subset of one fixed maximizing set. -/
theorem density_share (p : Peak B W f μ (n:ℝ)⁻¹ C) (h : Data B f μ) (hn : 0 < n)
    (inc : X ⊆ W) :
    C ^ n * μ X ^ n ≤ (n:ℝ) ^ n * μ W ^ (n-1) * f X ^ n := by
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have a := p.share h (inv_nonneg.mpr np.le)
    (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hn)) inc
  have l : f W * μ X ≤ (n:ℝ) * μ W * f X := by
    rw [mul_assoc,inv_mul_le_iff₀ np] at a
    linarith only [a]
  have g := pow_le_pow_left₀ (mul_nonneg (h.size _ p.sub) (h.mass _ (inc.trans p.sub))) l n
  rw [mul_pow,(density_eq p h hn).1,mul_pow,mul_pow] at g
  apply le_of_mul_le_mul_right _ p.pos
  have e : μ W ^ n = μ W ^ (n-1) * μ W := by rw [← pow_succ,Nat.sub_add_cancel hn]
  rw [e] at g
  linarith only [g]

theorem density_test {D G : ℝ} (p : Peak B W f μ (n:ℝ)⁻¹ C) (h : Data B f μ)
    (hn : 0 < n) (inc : X ⊆ W) (xp : 0 < μ X) (size : μ W ≤ D * μ X)
    (test : f X ^ n ≤ G * μ X) :
    C ^ n ≤ (n:ℝ) ^ n * D ^ (n-1) * G := by
  have wp := p.pos
  have l := density_share p h hn inc
  have b := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ wp.le size (n-1))
    (pow_nonneg (Nat.cast_nonneg n (α:=ℝ)) n)
  have u := l.trans (mul_le_mul b test (pow_nonneg (h.size _ (inc.trans p.sub)) n)
    (mul_nonneg (by positivity) (pow_nonneg (wp.le.trans size) _)))
  apply le_of_mul_le_mul_right _ (pow_pos xp n)
  apply u.trans_eq
  rw [mul_pow D,show μ X ^ n = μ X ^ (n-1) * μ X by rw [← pow_succ,Nat.sub_add_cancel hn]]
  ring

end GoldbachCircleToolkit.SubsetDensity
