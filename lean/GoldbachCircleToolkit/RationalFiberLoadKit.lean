/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Combine rational spacing and denominator congruences with weighted multigraph load estimates. -/

namespace GoldbachCircleToolkit.RationalFiberLoad

/-! Weighted load estimates for finite bipartite multigraphs. -/
namespace EdgeLoad

open Finset

variable {E B T : Type*}

private theorem row (s : Finset E) (A w z : E → ℝ) (hw : ∀ e ∈ s, 0 < w e) :
    (∑ e ∈ s, A e * z e) ^ 2 ≤ (∑ e ∈ s, w e) * ∑ e ∈ s, A e ^ 2 / w e * z e ^ 2 := by
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun e he => (hw e he).le)
    (fun e he => mul_nonneg (div_nonneg (sq_nonneg _) (hw e he).le) (sq_nonneg _)) ?_
  intro e he
  rw [mul_pow, ← mul_assoc, mul_div_cancel₀ _ (hw e he).ne']

variable [Fintype E] [Fintype B] [Fintype T] [DecidableEq B] [DecidableEq T]

/-- Both coefficients and inputs may be signed. The same envelope controls all
edges arriving at a given right vertex. -/
theorem load_le (ℓ : E → B) (r : E → T) (A w z : E → ℝ) (z₀ : T → ℝ) (L K : ℝ)
    (hw : ∀ e, 0 < w e) (hL : 0 ≤ L)
    (hleft : ∀ b, (∑ e with ℓ e = b, w e) ≤ L)
    (hright : ∀ t, (∑ e with r e = t, A e ^ 2 / w e) ≤ K)
    (hz : ∀ e, z e ^ 2 ≤ z₀ (r e) ^ 2) :
    (∑ b, (∑ e with ℓ e = b, A e * z e) ^ 2) ≤ L * K * ∑ t, z₀ t ^ 2 := by
  have hl : ∀ e ∈ univ, ℓ e ∈ univ := fun _ _ => mem_univ _
  have hr : ∀ e ∈ univ, r e ∈ univ := fun _ _ => mem_univ _
  have ha (e : E) : 0 ≤ A e ^ 2 / w e := div_nonneg (sq_nonneg _) (hw e).le
  calc
    _ ≤ ∑ b, L * ∑ e with ℓ e = b, A e ^ 2 / w e * z e ^ 2 := by
      refine sum_le_sum fun b _ => (row _ A w z (fun e _ => hw e)).trans ?_
      exact mul_le_mul_of_nonneg_right (hleft b)
        (sum_nonneg fun e _ => mul_nonneg (ha e) (sq_nonneg _))
    _ = L * ∑ t, ∑ e with r e = t, A e ^ 2 / w e * z e ^ 2 := by
      rw [← mul_sum, sum_fiberwise_of_maps_to hl, sum_fiberwise_of_maps_to hr]
    _ ≤ L * ∑ t, K * z₀ t ^ 2 := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun t _ => ?_) hL
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (hright t) (sq_nonneg _))
      rw [sum_mul]
      refine sum_le_sum fun e he => mul_le_mul_of_nonneg_left ?_ (ha e)
      simpa only [(mem_filter.mp he).2] using hz e
    _ = _ := by rw [← mul_sum, mul_assoc]

/-- Apply a pair of scalar load bounds to a bipartite multigraph. -/
theorem load (ℓ : E → B) (r : E → T) (A w : E → ℝ) (z₀ : T → ℝ) (L K : ℝ)
    (hw : ∀ e, 0 < w e) (hL : 0 ≤ L)
    (hleft : ∀ b, (∑ e with ℓ e = b, w e) ≤ L)
    (hright : ∀ t, (∑ e with r e = t, A e ^ 2 / w e) ≤ K) :
    (∑ b, (∑ e with ℓ e = b, A e * z₀ (r e)) ^ 2) ≤ L * K * ∑ t, z₀ t ^ 2 :=
  load_le ℓ r A w (fun e => z₀ (r e)) z₀ L K hw hL hleft hright (fun _ => le_rfl)

end EdgeLoad

/-! Positive edge prices obtained from a positive test vector. -/
namespace EdgePrice

open Finset

variable {E B T : Type*} [Fintype E] [DecidableEq B]
  (ℓ : E → B) (r : E → T) (A : E → ℝ) (z : T → ℝ)

noncomputable def y (b : B) : ℝ := ∑ e with ℓ e = b, A e * z (r e)

noncomputable def w (e : E) : ℝ := A e * z (r e) / y ℓ r A z (ℓ e)

theorem y_pos (hA : ∀ e, 0 < A e) (hz : ∀ t, 0 < z t) (e : E) :
    0 < y ℓ r A z (ℓ e) :=
  sum_pos (fun i _ => mul_pos (hA i) (hz (r i))) ⟨e, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩

theorem w_pos (hA : ∀ e, 0 < A e) (hz : ∀ t, 0 < z t) (e : E) :
    0 < w ℓ r A z e :=
  div_pos (mul_pos (hA e) (hz (r e))) (y_pos ℓ r A z hA hz e)

/-- Isolated vertices cost zero. The left load is exactly one on occupied rows
when the coefficients and test vector are positive. -/
theorem left_eq (b : B) :
    (∑ e with ℓ e = b, w ℓ r A z e) = y ℓ r A z b / y ℓ r A z b := by
  calc
    _ = ∑ e with ℓ e = b, (A e * z (r e)) / y ℓ r A z b := by
      refine sum_congr rfl fun e he => ?_
      rw [w, (mem_filter.mp he).2]
    _ = _ := by simp only [div_eq_mul_inv, ← sum_mul, y]

theorem left (b : B) : (∑ e with ℓ e = b, w ℓ r A z e) ≤ 1 := by
  rw [left_eq]
  by_cases h : y ℓ r A z b = 0
  · rw [h, zero_div]
    exact zero_le_one
  rw [div_self h]

variable [DecidableEq T]

theorem right_eq (hA : ∀ e, 0 < A e) (t : T) :
    (∑ e with r e = t, A e ^ 2 / w ℓ r A z e) =
      (∑ e with r e = t, A e * y ℓ r A z (ℓ e)) / z t := by
  conv_rhs => rw [div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun e he => ?_
  rw [w, div_div_eq_mul_div, sq, mul_assoc, (mem_filter.mp he).2,
    mul_div_mul_left _ _ (hA e).ne', div_eq_mul_inv]

theorem right (K : ℝ) (hA : ∀ e, 0 < A e) (hz : ∀ t, 0 < z t)
    (hK : ∀ t, (∑ e with r e = t, A e * y ℓ r A z (ℓ e)) ≤ K * z t) (t : T) :
    (∑ e with r e = t, A e ^ 2 / w ℓ r A z e) ≤ K := by
  rw [right_eq ℓ r A z hA, div_le_iff₀ (hz t)]
  exact hK t

variable [Fintype B] [Fintype T]

theorem bound (K : ℝ) (hA : ∀ e, 0 < A e) (hz : ∀ t, 0 < z t)
    (hK : ∀ t, (∑ e with r e = t, A e * y ℓ r A z (ℓ e)) ≤ K * z t) (X : T → ℝ) :
    (∑ b, (∑ e with ℓ e = b, A e * X (r e)) ^ 2) ≤ K * ∑ t, X t ^ 2 := by
  simpa only [one_mul] using EdgeLoad.load ℓ r A (w ℓ r A z) X 1 K
    (w_pos ℓ r A z hA hz) zero_le_one (left ℓ r A z) (right ℓ r A z K hA hz hK)

/-- When the right inequalities are equalities, the test vector itself attains
the bound. No positivity is needed for this algebraic identity. -/
theorem attained (K : ℝ)
    (hK : ∀ t, (∑ e with r e = t, A e * y ℓ r A z (ℓ e)) = K * z t) :
    (∑ b, (∑ e with ℓ e = b, A e * z (r e)) ^ 2) = K * ∑ t, z t ^ 2 := by
  have hl : ∀ e ∈ univ, ℓ e ∈ univ := fun _ _ => mem_univ _
  have hr : ∀ e ∈ univ, r e ∈ univ := fun _ _ => mem_univ _
  calc
    _ = ∑ e, A e * z (r e) * y ℓ r A z (ℓ e) := by
      rw [← sum_fiberwise_of_maps_to hl]
      refine sum_congr rfl fun b _ => ?_
      rw [sq, sum_mul]
      refine sum_congr rfl fun e he => ?_
      rw [(mem_filter.mp he).2, y]
    _ = _ := by
      rw [← sum_fiberwise_of_maps_to hr, mul_sum]
      refine sum_congr rfl fun t _ => ?_
      rw [sq, ← mul_assoc, ← hK t, sum_mul]
      refine sum_congr rfl fun e he => ?_
      rw [(mem_filter.mp he).2, mul_right_comm]

end EdgePrice

/-! Vector-valued row sums controlled by a scalar edge envelope. -/
namespace VectorEnvelope

open Finset

variable {E B T V : Type*} [Fintype E] [Fintype B] [DecidableEq B]
    [SeminormedAddCommGroup V] (ℓ : E → B) (r : E → T)
    (A : E → ℝ) (X : T → ℝ) (v : E → V)
    (hv : ∀ e, ‖v e‖ ≤ A e * X (r e))

include hv

/-- The edge bound alone gives nonnegativity on occupied entries. -/
theorem compare_rows :
    (∑ b, ‖∑ e with ℓ e = b, v e‖ ^ 2) ≤
      ∑ b, (∑ e with ℓ e = b, A e * X (r e)) ^ 2 := by
  refine sum_le_sum fun b _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  exact (norm_sum_le _ _).trans (sum_le_sum fun e _ => hv e)

variable [Fintype T] [DecidableEq T]

/-- A direct certificate may use any positive edge prices. -/
theorem load (w : E → ℝ) (L K : ℝ) (hw : ∀ e, 0 < w e) (hL : 0 ≤ L)
    (hleft : ∀ b, (∑ e with ℓ e = b, w e) ≤ L)
    (hright : ∀ t, (∑ e with r e = t, A e ^ 2 / w e) ≤ K) :
    (∑ b, ‖∑ e with ℓ e = b, v e‖ ^ 2) ≤ L * K * ∑ t, X t ^ 2 :=
  (compare_rows ℓ r A X v hv).trans (EdgeLoad.load ℓ r A w X L K hw hL hleft hright)

/-- A positive test vector supplies the prices implicitly. -/
theorem bound (z : T → ℝ) (K : ℝ) (hA : ∀ e, 0 < A e) (hz : ∀ t, 0 < z t)
    (hK : ∀ t, (∑ e with r e = t, A e * EdgePrice.y ℓ r A z (ℓ e)) ≤ K * z t) :
    (∑ b, ‖∑ e with ℓ e = b, v e‖ ^ 2) ≤ K * ∑ t, X t ^ 2 :=
  (compare_rows ℓ r A X v hv).trans (EdgePrice.bound ℓ r A z K hA hz hK X)

theorem energy (z : T → ℝ) (K L D : ℝ) (hA : ∀ e, 0 < A e) (hz : ∀ t, 0 < z t)
    (hK : ∀ t, (∑ e with r e = t, A e * EdgePrice.y ℓ r A z (ℓ e)) ≤ K * z t)
    (hK₀ : 0 ≤ K) (hX : ∑ t, X t ^ 2 ≤ L * D) :
    (∑ b, ‖∑ e with ℓ e = b, v e‖ ^ 2) ≤ K * L * D := by
  rw [mul_assoc]
  exact (bound ℓ r A X v hv z K hA hz hK).trans (mul_le_mul_of_nonneg_left hX hK₀)

end VectorEnvelope

/-! Counting normalized numerator slots and summing divisor loads. -/
namespace DivisorLoad
open Finset

variable {I : Type*} (s : Finset I) (g r : I → ℕ)

/-- For label d, the admissible slots are 0 through d - 1. -/
theorem fiber_card (hr : ∀ i ∈ s, r i < g i)
    (hinj : Set.InjOn (fun i => (g i, r i)) ↑s) (d : ℕ) :
    (s.filter (fun i => g i = d)).card ≤ d := by
  conv_rhs => rw [← card_range d]
  refine card_le_card_of_injOn r ?_ ?_
  · intro i hi
    obtain ⟨hi', he⟩ := mem_filter.mp hi
    exact mem_range.mpr (he ▸ hr i hi')
  · intro i hi j hj he
    obtain ⟨hi', ei⟩ := mem_filter.mp hi
    obtain ⟨hj', ej⟩ := mem_filter.mp hj
    exact hinj hi' hj' (Prod.ext (ei.trans ej.symm) he)

theorem reciprocal_load (v : ℕ) (hv : 0 < v) (hg : ∀ i ∈ s, g i ∣ v)
    (hr : ∀ i ∈ s, r i < g i) (hinj : Set.InjOn (fun i => (g i, r i)) ↑s) :
    (∑ i ∈ s, (1 : ℝ) / g i) ≤ v.divisors.card := by
  have cover : ∀ i ∈ s, g i ∈ v.divisors :=
    fun i hi => Nat.mem_divisors.mpr ⟨hg i hi, hv.ne'⟩
  rw [← sum_fiberwise_of_maps_to cover (fun i => (1 : ℝ) / g i)]
  calc
    _ ≤ ∑ _d ∈ v.divisors, (1 : ℝ) := by
      refine sum_le_sum fun d hd => ?_
      have hp : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hd)
      calc
        _ = ∑ _i ∈ s.filter (fun i => g i = d), (1 : ℝ) / d :=
          sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
        _ ≤ 1 := by
          rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one, div_le_iff₀ hp, one_mul]
          exact Nat.cast_le.mpr (fiber_card s g r hr hinj d)
    _ = _ := by simp

/-- Common denominator D after cancelling gcd(v,w). -/
theorem gcd_load (v D : ℕ) (w h : I → ℕ) (hv : 0 < v)
    (hw : ∀ i ∈ s, w i / Nat.gcd v (w i) = D) (hh : ∀ i ∈ s, h i < w i)
    (hinj : Set.InjOn (fun i => (Nat.gcd v (w i), h i / D)) ↑s) :
    (∑ i ∈ s, (1 : ℝ) / Nat.gcd v (w i)) ≤ v.divisors.card := by
  refine reciprocal_load s (fun i => Nat.gcd v (w i)) (fun i => h i / D)
    v hv (fun i _ => Nat.gcd_dvd_left v (w i)) ?_ hinj
  intro i hi
  have he : Nat.gcd v (w i) * D = w i := by
    rw [← hw i hi, Nat.mul_div_cancel' (Nat.gcd_dvd_right v (w i))]
  have hlt := (hh i hi).trans_eq he.symm
  have hp : 0 < D := Nat.pos_of_mul_pos_left (Nat.zero_le _ |>.trans_lt hlt)
  exact (Nat.div_lt_iff_lt_mul hp).mpr hlt

/-- Each positive divisor d of w accounts for at most floor(N / d) terms.
This extends `RamanujanGcdBound.sum_gcd_le_mul_card_divisors` to subsets of [1, N]. -/
theorem sum_gcd_le (t : Finset ℕ) (N w : ℕ) (hw : 0 < w)
    (ht : ∀ v ∈ t, 0 < v ∧ v ≤ N) :
    (∑ v ∈ t, Nat.gcd v w) ≤ N * w.divisors.card := by
  have cover : ∀ v ∈ t, Nat.gcd v w ∈ w.divisors :=
    fun v _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right v w, hw.ne'⟩
  rw [← sum_fiberwise_of_maps_to cover (fun v => Nat.gcd v w)]
  calc
    _ ≤ ∑ _d ∈ w.divisors, N := by
      refine sum_le_sum fun d _ => ?_
      have hc : (t.filter (fun v => Nat.gcd v w = d)).card ≤ N / d := by
        rw [← Nat.card_multiples']
        refine card_le_card fun v hv => ?_
        obtain ⟨hv', e⟩ := mem_filter.mp hv
        obtain ⟨hp, hb⟩ := ht v hv'
        exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hb), hp.ne',
          e ▸ Nat.gcd_dvd_left v w⟩
      calc
        _ = ∑ _v ∈ t.filter (fun v => Nat.gcd v w = d), d :=
          sum_congr rfl fun v hv => (mem_filter.mp hv).2
        _ ≤ N := by
          rw [sum_const, smul_eq_mul]
          exact (Nat.mul_le_mul_right d hc).trans (Nat.div_mul_le_self N d)
    _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]

theorem dyadic_gcd_le (V w : ℕ) (hw : 0 < w) :
    (∑ v ∈ Ico V (2 * V), Nat.gcd v w) ≤ 2 * V * w.divisors.card := by
  refine sum_gcd_le _ _ _ hw fun v hv => ?_
  obtain ⟨ha, hb⟩ := mem_Ico.mp hv
  omega

end DivisorLoad

/-! Recovering numerator slots from multiplication modulo each denominator. -/
namespace Slots

/-- The congruence recovers the remainder. The slot recovers the quotient.
Even v = 0 is allowed in this identity. -/
theorem numerator_eq {v w D a b : ℕ} (hw : 0 < w) (hD : w / Nat.gcd v w = D)
    (hmod : v * a ≡ v * b [MOD w]) (hq : a / D = b / D) : a = b := by
  have hr := hmod.cancel_left_div_gcd hw
  rw [Nat.gcd_comm w v, hD] at hr
  change a % D = b % D at hr
  calc
    a = D * (a / D) + a % D := (Nat.div_add_mod a D).symm
    _ = D * (b / D) + b % D := by rw [hq, hr]
    _ = b := Nat.div_add_mod b D

variable {I : Type*} (s : Finset I) (v D : ℕ) (w h : I → ℕ)

/-- For fixed reduced denominator D, the gcd determines the denominator.
Multiplication residues are required to agree only at equal denominators. -/
theorem slot_injOn (hw : ∀ i ∈ s, 0 < w i)
    (hD : ∀ i ∈ s, w i / Nat.gcd v (w i) = D)
    (hinj : Set.InjOn (fun i => (w i, h i)) ↑s)
    (hmod : ∀ i ∈ s, ∀ j ∈ s, w i = w j → v * h i ≡ v * h j [MOD w i]) :
    Set.InjOn (fun i => (Nat.gcd v (w i), h i / D)) ↑s := by
  have recover : ∀ i ∈ s, Nat.gcd v (w i) * D = w i := by
    intro i hi
    rw [← hD i hi, Nat.mul_div_cancel' (Nat.gcd_dvd_right v (w i))]
  intro i hi j hj he
  have hg : Nat.gcd v (w i) = Nat.gcd v (w j) := congrArg Prod.fst he
  have hq : h i / D = h j / D := congrArg Prod.snd he
  have ew : w i = w j := (recover i hi).symm.trans
    ((congrArg (fun d => d * D) hg).trans (recover j hj))
  exact hinj hi hj (Prod.ext ew (numerator_eq (hw i hi) (hD i hi) (hmod i hi j hj ew) hq))

/-- Arithmetic inputs alone suffice for the reciprocal load bound. -/
theorem gcd_load (hv : 0 < v) (hh : ∀ i ∈ s, h i < w i)
    (hD : ∀ i ∈ s, w i / Nat.gcd v (w i) = D)
    (hinj : Set.InjOn (fun i => (w i, h i)) ↑s)
    (hmod : ∀ i ∈ s, ∀ j ∈ s, w i = w j → v * h i ≡ v * h j [MOD w i]) :
    (∑ i ∈ s, (1 : ℝ) / Nat.gcd v (w i)) ≤ v.divisors.card :=
  DivisorLoad.gcd_load s v D w h hv hD hh
    (slot_injOn s v D w h (fun i hi => (Nat.zero_le _).trans_lt (hh i hi)) hD hinj hmod)

end Slots

/-! Packing distinct rational points in closed real intervals. -/
namespace RationalSpacing

open Finset

/-- Closed intervals allow one additional endpoint at exact spacing. -/
theorem card_le_of_spacing (s : Finset ℝ) {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ)
    (hmem : ∀ x ∈ s, a ≤ x ∧ x ≤ b)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → δ ≤ |x - y|) :
    (s.card : ℝ) ≤ 1 + (b - a) / δ := by
  induction s using Finset.induction_on_min generalizing a with
  | empty =>
    simp only [card_empty, Nat.cast_zero]
    exact add_nonneg zero_le_one (div_nonneg (sub_nonneg.mpr hab) hδ.le)
  | insert x s hmin ih =>
    have hx := hmem x (mem_insert_self x s)
    have hn : x ∉ s := fun h => (hmin x h).false
    rw [card_insert_of_notMem hn, Nat.cast_add, Nat.cast_one]
    have hr : ∀ y ∈ s, x + δ ≤ y ∧ y ≤ b := by
      intro y hy
      have hy' : y ∈ insert x s := mem_insert_of_mem hy
      have h := hsep y hy' x (mem_insert_self x s) (hmin y hy).ne'
      rw [abs_of_pos (sub_pos.mpr (hmin y hy))] at h
      exact ⟨by linarith, (hmem y hy').2⟩
    rcases s.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
    · simp only [card_empty, Nat.cast_zero, zero_add]
      exact le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hab) hδ.le)
    have h := ih ((hr y hy).1.trans (hr y hy).2) hr
      (fun u hu v hv => hsep u (mem_insert_of_mem hu) v (mem_insert_of_mem hv))
    rw [← sub_le_iff_le_add', le_div_iff₀ hδ] at h ⊢
    linarith

/-- No reducedness assumption is needed for distinct real values. -/
theorem rational_spacing {x y D : ℝ} {m d n e : ℤ}
    (hx : x = (m : ℝ) / d) (hy : y = (n : ℝ) / e)
    (hd : 0 < d) (he : 0 < e) (hdD : (d : ℝ) ≤ D) (heD : (e : ℝ) ≤ D)
    (hne : x ≠ y) : 1 / D ^ 2 ≤ |x - y| := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have he' : 0 < (e : ℝ) := by exact_mod_cast he
  have hD := hd'.trans_le hdD
  have hneq : m * e - n * d ≠ 0 := by
    intro h
    apply hne
    rw [hx, hy, div_eq_div_iff hd'.ne' he'.ne']
    exact_mod_cast sub_eq_zero.mp h
  have hi : (1 : ℤ) ≤ |m * e - n * d| := Int.add_one_le_of_lt (abs_pos.mpr hneq)
  have hr : (1 : ℝ) ≤ |(m : ℝ) * e - n * d| := by exact_mod_cast hi
  rw [hx, hy, div_sub_div _ _ hd'.ne' he'.ne', abs_div, abs_of_pos (mul_pos hd' he')]
  rw [mul_comm (n : ℝ) (d : ℝ)] at hr
  exact div_le_div₀ (abs_nonneg _) hr (mul_pos hd' he')
    (by rw [sq]; exact mul_le_mul hdD heD he'.le hD.le)

theorem card_le_of_rational (s : Finset ℝ) {a b D : ℝ} (hab : a ≤ b) (hD : 0 < D)
    (hmem : ∀ x ∈ s, a ≤ x ∧ x ≤ b)
    (hrat : ∀ x ∈ s, ∃ m d : ℤ, x = (m : ℝ) / d ∧ 0 < d ∧ (d : ℝ) ≤ D) :
    (s.card : ℝ) ≤ 1 + (b - a) * D ^ 2 := by
  rw [← div_one (D ^ 2), ← mul_div_assoc, ← div_div_eq_mul_div]
  apply card_le_of_spacing s hab (by positivity) hmem
  intro x hx y hy hne
  obtain ⟨m, d, hmx, hd, hdD⟩ := hrat x hx
  obtain ⟨n, e, hny, he, heD⟩ := hrat y hy
  exact rational_spacing hmx hny hd he hdD heD hne

end RationalSpacing

/-! Counting a fibre of an increasing product perturbed by two bounded errors. -/
namespace ProductDrift

open Finset

variable {ι : Type*} {s : Finset ι} {x c tail t : ι → ℝ} {a V b z : ℝ}

/-- On a common fibre, the product can increase by less than three window lengths. -/
theorem span_lt (ha : 0 < a) {i j : ι}
    (hx : 0 ≤ x i) (hij : x i < x j) (hc : a ≤ c i) (hcij : c i ≤ c j)
    (hi : tail i < 2 * V) (hj : 0 ≤ tail j)
    (hti : b ≤ t i) (htj : t j < b + V)
    (hzi : c i * x i + tail i - t i = z) (hzj : c j * x j + tail j - t j = z) :
    x j - x i < 3 * V / a := by
  rw [lt_div_iff₀ ha]
  have h₁ := mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hij.le)
  have h₂ := mul_le_mul_of_nonneg_right hcij (hx.trans hij.le)
  linarith

/-- Unit separation on distinct labels implies injectivity, so the image counts labels.
The sign assumption on the window length also covers the empty fibre. -/
theorem card_le (ha : 0 < a) (hV : 0 ≤ V)
    (hx : ∀ i ∈ s, 0 ≤ x i) (hc : ∀ i ∈ s, a ≤ c i)
    (hmono : ∀ i ∈ s, ∀ j ∈ s, x i < x j → c i ≤ c j)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 ≤ |x i - x j|)
    (htail : ∀ i ∈ s, 0 ≤ tail i ∧ tail i < 2 * V)
    (ht : ∀ i ∈ s, b ≤ t i ∧ t i < b + V)
    (hz : ∀ i ∈ s, c i * x i + tail i - t i = z) :
    (s.card : ℝ) ≤ 1 + 3 * V / a := by
  have hlen : 0 ≤ 3 * V / a := by positivity
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa only [card_empty, Nat.cast_zero] using add_nonneg zero_le_one hlen
  obtain ⟨i, hi, hmin⟩ := exists_min_image s x hs
  have hmem : ∀ u ∈ s.image x, x i ≤ u ∧ u ≤ x i + 3 * V / a := by
    intro u hu
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hu
    refine ⟨hmin j hj, ?_⟩
    rcases (hmin j hj).eq_or_lt with heq | hlt
    · exact heq.ge.trans (le_add_of_nonneg_right hlen)
    have h := span_lt ha (hx i hi) hlt (hc i hi) (hmono i hi j hj hlt)
      (htail i hi).2 (htail j hj).1 (ht i hi).1 (ht j hj).2 (hz i hi) (hz j hj)
    linarith
  have hspace : ∀ u ∈ s.image x, ∀ v ∈ s.image x, u ≠ v → 1 ≤ |u - v| := by
    intro u hu v hv huv
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hu
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
    exact hsep k hk j hj (fun heq => huv (congrArg x heq))
  have hinj : Set.InjOn x (↑s : Set ι) := by
    intro k hk j hj heq
    by_contra hne
    have h := hsep k hk j hj hne
    rw [heq, sub_self, abs_zero] at h
    exact one_pos.not_ge h
  have h := RationalSpacing.card_le_of_spacing (s.image x)
    (le_add_of_nonneg_right hlen) one_pos hmem hspace
  rwa [card_image_of_injOn hinj, add_sub_cancel_left, div_one] at h

end ProductDrift

/-! Right loads grouped first by a rational point, then by a finite label. -/
namespace GroupedLoad
open Finset

variable {I J : Type*} [DecidableEq J] (s : Finset I) (z : I → ℝ) (j : I → J)

noncomputable def point (x : ℝ) : Finset I := s.filter fun i => z i = x

noncomputable def cell (x : ℝ) (k : J) : Finset I :=
  (point s z x).filter fun i => j i = k

variable {a b W B T : ℝ}

/-- The count of labels is local to each point. No global bound on the label set is needed. -/
theorem sum_le_of_cells (f : I → ℝ) (hab : a ≤ b) (hW : 0 < W) (hB : 0 ≤ B) (hT : 0 ≤ T)
    (hmem : ∀ i ∈ s, a ≤ z i ∧ z i ≤ b)
    (hrat : ∀ i ∈ s, ∃ m d : ℤ, z i = (m : ℝ) / d ∧ 0 < d ∧ (d : ℝ) ≤ W)
    (hcount : ∀ x ∈ s.image z, (((point s z x).image j).card : ℝ) ≤ B)
    (hc : ∀ x ∈ s.image z, ∀ k ∈ (point s z x).image j, (∑ i ∈ cell s z j x k, f i) ≤ T) :
    (∑ i ∈ s, f i) ≤ (1 + (b - a) * W ^ 2) * B * T := by
  have hz : ((s.image z).card : ℝ) ≤ 1 + (b - a) * W ^ 2 := by
    apply RationalSpacing.card_le_of_rational _ hab hW
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      exact hmem i hi
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      exact hrat i hi
  have cover : ∀ i ∈ s, z i ∈ s.image z := fun _ hi => mem_image_of_mem _ hi
  rw [← sum_fiberwise_of_maps_to cover f]
  calc
    _ ≤ ∑ _x ∈ s.image z, B * T := by
      refine sum_le_sum fun x hx => ?_
      change (∑ i ∈ point s z x, f i) ≤ _
      have cover' : ∀ i ∈ point s z x, j i ∈ (point s z x).image j :=
        fun _ hi => mem_image_of_mem _ hi
      rw [← sum_fiberwise_of_maps_to cover' f]
      refine (sum_le_sum (hc x hx)).trans ?_
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hcount x hx) hT
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, mul_assoc _ B T]
      exact mul_le_mul_of_nonneg_right hz (mul_nonneg hB hT)

/-- The reduced denominator and the arithmetic hypotheses are local to a single cell.
The divisor bound is required only for labels that occur. -/
theorem right_load (v : J → ℕ) (w h : I → ℕ)
    (hab : a ≤ b) (hW : 0 < W) (hB : 0 ≤ B) (hT : 0 ≤ T)
    (hmem : ∀ i ∈ s, a ≤ z i ∧ z i ≤ b)
    (hrat : ∀ i ∈ s, ∃ m d : ℤ, z i = (m : ℝ) / d ∧ 0 < d ∧ (d : ℝ) ≤ W)
    (hcount : ∀ x ∈ s.image z, (((point s z x).image j).card : ℝ) ≤ B)
    (hv : ∀ i ∈ s, 0 < v (j i) ∧ (((v (j i)).divisors.card) : ℝ) ≤ T)
    (hh : ∀ i ∈ s, h i < w i)
    (hc : ∀ x ∈ s.image z, ∀ k ∈ (point s z x).image j,
      (∃ D, ∀ i ∈ cell s z j x k, w i / Nat.gcd (v k) (w i) = D) ∧
      Set.InjOn (fun i => (w i, h i)) ↑(cell s z j x k) ∧
      ∀ i ∈ cell s z j x k, ∀ l ∈ cell s z j x k, w i = w l →
        v k * h i ≡ v k * h l [MOD w i]) :
    (∑ i ∈ s, (1 : ℝ) / Nat.gcd (v (j i)) (w i)) ≤ (1 + (b - a) * W ^ 2) * B * T := by
  refine sum_le_of_cells s z j _ hab hW hB hT hmem hrat hcount ?_
  intro x hx k hk
  obtain ⟨⟨D, hD⟩, hinj, hmod⟩ := hc x hx k hk
  obtain ⟨l, hl, rfl⟩ := mem_image.mp hk
  have hv' := hv l (mem_filter.mp hl).1
  have hh' : ∀ i ∈ cell s z j x (j l), h i < w i :=
    fun i hi => hh i (mem_filter.mp (mem_filter.mp hi).1).1
  refine le_trans ?_ ((Slots.gcd_load _ _ D w h hv'.1 hh' hD hinj hmod).trans hv'.2)
  exact le_of_eq (sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2])

end GroupedLoad

/-! Pricing finite covers with a residual averaged over a family of permutations. -/
namespace PermutationCover

variable {X G J : Type*} [Fintype X] [Fintype G] [Fintype J]

/-- A test taking values in [0,1] pays at most half the absolute mass of a
zero-sum signed measure. -/
theorem signed_bound (a r : X → ℝ) (ha : ∑ x, a x = 0)
    (hr : ∀ x, 0 ≤ r x) (hr₁ : ∀ x, r x ≤ 1) :
    ∑ x, a x * r x ≤ (∑ x, |a x|) / 2 := by
  have h : ∀ x, 2 * (a x * r x) ≤ |a x| + a x := by
    intro x
    rcases le_total 0 (a x) with hx | hx
    · rw [abs_of_nonneg hx]
      linarith only [mul_le_mul_of_nonneg_left (hr₁ x) hx]
    rw [abs_of_nonpos hx]
    linarith only [mul_nonpos_of_nonpos_of_nonneg hx (hr x)]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun x _ => h x)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ha] at hs
  linarith only [hs]

theorem perm_bound (σ : Equiv.Perm X) (p r : X → ℝ)
    (hr : ∀ x, 0 ≤ r x) (hr₁ : ∀ x, r x ≤ 1) :
    ∑ x, p x * r x ≤ (∑ x, p x * r (σ x)) + (∑ x, |p (σ x) - p x|) / 2 := by
  have h := signed_bound (fun x => p (σ x) - p x) (fun x => r (σ x))
    (by rw [Finset.sum_sub_distrib, Equiv.sum_comp σ p, sub_self])
    (fun x => hr (σ x)) (fun x => hr₁ (σ x))
  simp only [sub_mul, Finset.sum_sub_distrib] at h
  rw [Equiv.sum_comp σ (fun x => p x * r x)] at h
  linarith only [h]

theorem residual_bound (σ : G → Equiv.Perm X) (w : G → ℝ) (p r : X → ℝ)
    (M β : ℝ) (hw : ∀ g, 0 ≤ w g) (hw₁ : ∑ g, w g = 1)
    (hp : ∀ x, 0 ≤ p x) (hpM : ∑ x, p x ≤ M)
    (hr : ∀ x, 0 ≤ r x) (hr₁ : ∀ x, r x ≤ 1) (hβ : 0 ≤ β)
    (havg : ∀ x, ∑ g, w g * r (σ g x) ≤ β) :
    ∑ x, p x * r x ≤ β * M + (∑ g, w g * ∑ x, |p (σ g x) - p x|) / 2 := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun g _ =>
    mul_le_mul_of_nonneg_left (perm_bound (σ g) p r hr hr₁) (hw g))
  rw [← Finset.sum_mul, hw₁, one_mul] at h
  simp only [mul_add, ← mul_div_assoc, Finset.sum_add_distrib] at h
  refine h.trans (add_le_add ?_ (by simp only [div_eq_mul_inv, Finset.sum_mul, le_refl]))
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ x, p x * ∑ g, w g * r (σ g x) := by
      simp only [Finset.mul_sum, mul_left_comm]
    _ ≤ ∑ x, p x * β := Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (havg x) (hp x)
    _ ≤ β * M := by
      rw [← Finset.sum_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left hpM hβ

/-- The entries of C may have either sign. Only the prices must be nonnegative. -/
theorem price_bound (f r : X → ℝ) (C : J → X → ℝ) (price d : J → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hprice : ∀ j, 0 ≤ price j)
    (hbudget : ∀ j, ∑ x, C j x * f x ≤ d j)
    (hcover : ∀ x, 1 ≤ r x + ∑ j, price j * C j x) :
    ∑ x, f x ≤ (∑ j, price j * d j) + ∑ x, f x * r x := by
  calc
    _ ≤ ∑ x, (r x + ∑ j, price j * C j x) * f x := by
      apply Finset.sum_le_sum
      intro x _
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hcover x) (hf x)
    _ = (∑ j, price j * ∑ x, C j x * f x) + ∑ x, f x * r x := by
      simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [add_comm, Finset.sum_comm]
      simp only [mul_comm]
    _ ≤ _ := add_le_add (Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hbudget j) (hprice j)) le_rfl

/-- Price a family of signed constraints and pay the residual by the averaged half-variation. -/
theorem cover (σ : G → Equiv.Perm X) (w : G → ℝ) (p f r : X → ℝ)
    (C : J → X → ℝ) (price d : J → ℝ) (M β : ℝ)
    (hw : ∀ g, 0 ≤ w g) (hw₁ : ∑ g, w g = 1)
    (hf : ∀ x, 0 ≤ f x) (hfp : ∀ x, f x ≤ p x) (hpM : ∑ x, p x ≤ M)
    (hr : ∀ x, 0 ≤ r x) (hr₁ : ∀ x, r x ≤ 1)
    (hprice : ∀ j, 0 ≤ price j) (hbudget : ∀ j, ∑ x, C j x * f x ≤ d j)
    (hcover : ∀ x, 1 ≤ r x + ∑ j, price j * C j x)
    (hβ : 0 ≤ β) (havg : ∀ x, ∑ g, w g * r (σ g x) ≤ β) :
    ∑ x, f x ≤ (∑ j, price j * d j) + β * M +
      (∑ g, w g * ∑ x, |p (σ g x) - p x|) / 2 := by
  rw [add_assoc]
  refine (price_bound f r C price d hf hprice hbudget hcover).trans (add_le_add le_rfl ?_)
  exact (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hfp x) (hr x)).trans
    (residual_bound σ w p r M β hw hw₁ (fun x => (hf x).trans (hfp x)) hpM hr hr₁ hβ havg)

end PermutationCover

/-! Unique large prime factors and exact transfer of sums over product addresses. -/
namespace ProductAddress
open Finset

/-- With cross coprimality, the leading factors need not be primes. -/
theorem eq_of_coprime {p q v w : ℕ} (hp : 0 < p)
    (hpw : p.Coprime w) (hqv : q.Coprime v) (he : p * v = q * w) :
    p = q ∧ v = w := by
  have h : p = q := Nat.dvd_antisymm
    (hpw.dvd_of_dvd_mul_right (he ▸ dvd_mul_right p v : p ∣ q * w))
    (hqv.dvd_of_dvd_mul_right (he.symm ▸ dvd_mul_right q w : q ∣ p * v))
  subst q
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hp he⟩

/-- A prime exceeding its own positive cofactor is uniquely determined. -/
theorem eq_of_large_prime {p q v w : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hv : 0 < v) (hvp : v < p) (hw : 0 < w) (hwq : w < q)
    (he : p * v = q * w) : p = q ∧ v = w := by
  have h : p = q := by
    rcases le_total p q with h | h
    · have hd : q ∣ p * v := he.symm ▸ dvd_mul_right q w
      exact ((Nat.prime_dvd_prime_iff_eq hq hp).mp
        ((hq.dvd_mul.mp hd).resolve_right (Nat.not_dvd_of_pos_of_lt hv (hvp.trans_le h)))).symm
    · have hd : p ∣ q * w := he ▸ dvd_mul_right p v
      exact (Nat.prime_dvd_prime_iff_eq hp hq).mp
        ((hp.dvd_mul.mp hd).resolve_right (Nat.not_dvd_of_pos_of_lt hw (hwq.trans_le h)))
  subst q
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hp.pos he⟩

theorem mul_injOn (s : Finset (ℕ × ℕ))
    (hs : ∀ x ∈ s, Nat.Prime x.1 ∧ 0 < x.2 ∧ x.2 < x.1) :
    Set.InjOn (fun x : ℕ × ℕ => x.1 * x.2) ↑s := by
  intro x hx y hy he
  obtain ⟨hp, hv, hvp⟩ := hs x hx
  obtain ⟨hq, hw, hwq⟩ := hs y hy
  obtain ⟨h₁, h₂⟩ := eq_of_large_prime hp hq hv hvp hw hwq he
  exact Prod.ext h₁ h₂

variable (P V : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (hV : ∀ v ∈ V, 0 < v) (hlt : ∀ p ∈ P, ∀ v ∈ V, v < p)
include hP hV hlt in
theorem product_injOn : Set.InjOn (fun x : ℕ × ℕ => x.1 * x.2) ↑(P ×ˢ V) := by
  apply mul_injOn
  intro x hx
  obtain ⟨hp, hv⟩ := mem_product.mp hx
  exact ⟨hP _ hp, hV _ hv, hlt _ hp _ hv⟩

include hP hV hlt in
/-- Count distinct products in a rectangle with a unique large prime coordinate. -/
theorem card_products :
    ((P ×ˢ V).image (fun x => x.1 * x.2)).card = P.card * V.card := by
  rw [card_image_of_injOn (product_injOn P V hP hV hlt), card_product]

/-- A zero-preserving observable of the sum at each address can be summed
directly over labels. For energy take the squared norm as the observable. -/
theorem sum_fiber_apply {I A B : Type*} [AddCommMonoid A] [AddCommMonoid B]
    (s : Finset I) (addr : I → ℕ) (hinj : Set.InjOn addr ↑s)
    (t : Finset ℕ) (ht : ∀ i ∈ s, addr i ∈ t) (a : I → A) (F : A → B) (hF : F 0 = 0) :
    (∑ n ∈ t, F (∑ i ∈ s, if addr i = n then a i else 0)) = ∑ i ∈ s, F (a i) := by
  have hsub : s.image addr ⊆ t := by
    intro n hn
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hn
    exact ht i hi
  rw [← sum_subset hsub, sum_image hinj]
  · refine sum_congr rfl fun i hi => ?_
    rw [sum_eq_single_of_mem i hi, ite_eq_left rfl]
    intro j hj hji
    exact ite_eq_right (fun h => hji (hinj hj hi h))
  · intro n _ hn
    rw [sum_eq_zero, hF]
    intro i hi
    exact ite_eq_right (fun h => hn (mem_image.mpr ⟨i, hi, h⟩))

include hP hV hlt in
theorem product_sum_apply {A B : Type*} [AddCommMonoid A] [AddCommMonoid B]
    (t : Finset ℕ) (ht : ∀ p ∈ P, ∀ v ∈ V, p * v ∈ t)
    (a : ℕ → ℕ → A) (F : A → B) (hF : F 0 = 0) :
    (∑ n ∈ t, F (∑ p ∈ P, ∑ v ∈ V, if p * v = n then a p v else 0)) =
      ∑ p ∈ P, ∑ v ∈ V, F (a p v) := by
  have h := sum_fiber_apply _ _ (product_injOn P V hP hV hlt) t
    (fun x hx => ht _ (mem_product.mp hx).1 _ (mem_product.mp hx).2)
    (fun x => a x.1 x.2) F hF
  simpa only [sum_product] using h

end ProductAddress

namespace RationalRows
open Finset GroupedLoad

variable {E B T J H : Type*} [Fintype E] [Fintype B] [Fintype T]
    [DecidableEq B] [DecidableEq T] [DecidableEq J] [SeminormedAddCommGroup H]

/-- A caller can use a different rational interval at each right vertex.
The left load, envelope and arithmetic conditions remain explicit. -/
theorem from_local_fibres (ℓ : E → B) (r : E → T) (j : E → J) (v : J → ℕ)
    (z : E → ℝ) (w h : E → ℕ) (a : T → ℝ) (span W M D L : ℝ)
    (F : E → H) (X : T → ℝ)
    (hF : ∀ e, ‖F e‖ ≤ X (r e)) (hL : 0 ≤ L)
    (hspan : 0 ≤ span) (hW : 0 < W) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hv : ∀ i, 0 < v (j i) ∧ (((v (j i)).divisors.card) : ℝ) ≤ D)
    (hh : ∀ i, h i < w i)
    (hleft : ∀ b, (∑ e with ℓ e = b, (Nat.gcd (v (j e)) (w e) : ℝ)) ≤ L)
    (hmem : ∀ e, a (r e) ≤ z e ∧ z e ≤ a (r e) + span)
    (hrat : ∀ e, ∃ m d : ℤ, z e = (m : ℝ) / d ∧ 0 < d ∧ (d : ℝ) ≤ W)
    (hcount : ∀ t, let s := univ.filter (fun e => r e = t)
                   ∀ x ∈ s.image z, (((point s z x).image j).card : ℝ) ≤ M)
    (hc : ∀ t, let s := univ.filter (fun e => r e = t)
                ∀ x ∈ s.image z, ∀ k ∈ (point s z x).image j,
                 (∃ d, ∀ i ∈ cell s z j x k, w i / Nat.gcd (v k) (w i) = d) ∧
                 Set.InjOn (fun i => (w i, h i)) ↑(cell s z j x k) ∧
                 ∀ i ∈ cell s z j x k, ∀ l ∈ cell s z j x k, w i = w l →
                   v k * h i ≡ v k * h l [MOD w i]) :
    (∑ b, ‖∑ e with ℓ e = b, F e‖ ^ 2) ≤
      L * ((1 + span * W ^ 2) * M * D) * ∑ t, X t ^ 2 := by
  apply VectorEnvelope.load ℓ r (fun _ => 1) X F (by simpa using hF)
    (fun e => (Nat.gcd (v (j e)) (w e) : ℝ)) _ _ _ hL hleft
  · intro t
    have q := right_load (univ.filter (fun e => r e = t)) z j v w h
      (show a t ≤ a t + span from le_add_of_nonneg_right hspan) hW hM hD
      (fun e he => by rw [← (mem_filter.mp he).2]; exact hmem e)
      (fun e _ => hrat e) (hcount t) (fun i _ => hv i) (fun i _ => hh i) (hc t)
    simpa only [add_sub_cancel_left, one_pow] using q
  · intro e
    exact Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_left _ (hv e).1)

end RationalRows

end GoldbachCircleToolkit.RationalFiberLoad
