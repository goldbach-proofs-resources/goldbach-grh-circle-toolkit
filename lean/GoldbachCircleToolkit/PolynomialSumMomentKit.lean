import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Counting equal sums of a polynomial by simultaneous power sums

For pairs of indices with equal scalar values, suppose a difference of labels
determines a second difference. Each feasible first difference then accounts
for at most the number of pairs on which both labels agree. The theorem
`transfer` counts only feasible differences, and `covered` accepts any finite superset.

For tuples, take the scalar to be the sum of values of an integer polynomial.
Once all lower power sum differences have been fixed, the leading coefficient
determines the last difference. The theorem `polynomial` applies to any finite
collection of tuples, including tuples with repeated entries.
-/

open Finset

namespace GoldbachCircleToolkit.PolynomialSumMomentKit

variable {ι α G : Type*}

/-- Ordered pairs from the same finite index set with prescribed equal values. -/
def pairs [DecidableEq α] (I : Finset ι) (a b : ι → α) :=
  (I ×ˢ I).filter fun e => a e.1 = b e.2

def fiber [DecidableEq α] (I : Finset ι) (a : ι → α) (x : α) :=
  I.filter fun i => a i = x

theorem by_value [DecidableEq α] {I : Finset ι} {a : ι → α} (b : ι → α)
    {S : Finset α} (cover : ∀ i ∈ I, a i ∈ S) :
    (pairs I a b).card = ∑ x ∈ S, (fiber I a x).card * (fiber I b x).card := by
  have maps : Set.MapsTo (fun e : ι × ι => a e.1) (pairs I a b) S :=
    fun e he => cover _ (mem_product.mp (mem_filter.mp he).1).1
  rw [card_eq_sum_card_fiberwise maps]
  refine sum_congr rfl fun x _ => ?_
  rw [← card_product]
  congr 1
  ext e
  simp only [pairs, fiber, mem_product, mem_filter]
  exact ⟨fun h => ⟨⟨h.1.1.1, h.2⟩, h.1.1.2, h.1.2.symm.trans h.2⟩,
    fun h => ⟨⟨⟨h.1.1, h.2.1⟩, h.1.2.trans h.2.2.symm⟩, h.1.2⟩⟩

theorem twice_mul (a b : ℕ) : 2 * (a * b) ≤ a * a + b * b := by
  rcases le_total a b with h | h
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
    calc
      _ ≤ 2 * (a*(a + c)) + c * c := Nat.le_add_right _ _
      _ = _ := by ring
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
    calc
      _ ≤ 2 * ((b + c)*b) + c * c := Nat.le_add_right _ _
      _ = _ := by ring

theorem cross [DecidableEq α] (I : Finset ι) (a b : ι → α) :
    2 * (pairs I a b).card ≤ (pairs I a a).card + (pairs I b b).card := by
  let S := I.image a ∪ I.image b
  have ha : ∀ i ∈ I, a i ∈ S :=
    fun i hi => mem_union_left _ (mem_image_of_mem a hi)
  have hb : ∀ i ∈ I, b i ∈ S :=
    fun i hi => mem_union_right _ (mem_image_of_mem b hi)
  rw [by_value b ha, by_value a ha, by_value b hb, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun _ _ => twice_mul _ _

/-- A prescribed difference occurs at most as often as zero. -/
theorem translate [AddCommGroup α] [DecidableEq α] (I : Finset ι)
    (a : ι → α) (v : α) :
    (pairs I a (fun j => v + a j)).card ≤ (pairs I a a).card := by
  have h := cross I a (fun j => v + a j)
  have eq : pairs I (fun j => v + a j) (fun j => v + a j) = pairs I a a := by
    ext e
    simp only [pairs, mem_filter, add_right_inj]
  rw [eq] at h
  omega

def diff [Sub α] (a : ι → α) (e : ι × ι) := a e.1 - a e.2

def joint (g : ι → G) (h : ι → ℤ) (i : ι) := (g i, h i)

variable [AddCommGroup G] [DecidableEq G]

def possible (I : Finset ι) (f : ι → ℤ) (g : ι → G) :=
  (pairs I f f).image (diff g)

/-- Only pairs satisfying the scalar equation must have this uniqueness property. -/
def Determines (I : Finset ι) (f : ι → ℤ) (g : ι → G) (h : ι → ℤ) : Prop :=
  ∀ e ∈ pairs I f f, ∀ e' ∈ pairs I f f,
    diff g e = diff g e' → diff h e = diff h e'

variable {I : Finset ι} {f : ι → ℤ} {g : ι → G} {h : ι → ℤ}

/-- Fix a feasible lower-order difference and translate the joint value. -/
theorem one_difference (hd : Determines I f g h) {v : G} (hv : v ∈ possible I f g) :
    ((pairs I f f).filter fun e => diff g e = v).card ≤
      (pairs I (joint g h) (joint g h)).card := by
  obtain ⟨e, he, rfl⟩ := mem_image.mp hv
  refine le_trans (card_le_card ?_) (translate I (joint g h) (diff g e, diff h e))
  intro z hz
  obtain ⟨hz, eq⟩ := mem_filter.mp hz
  refine mem_filter.mpr ⟨(mem_filter.mp hz).1, ?_⟩
  exact Prod.ext (sub_eq_iff_eq_add.mp eq) (sub_eq_iff_eq_add.mp (hd _ hz _ he eq))

/-- Sum the bound for each difference realized by an equal-value pair. -/
theorem transfer (hd : Determines I f g h) :
    (pairs I f f).card ≤ (possible I f g).card * (pairs I (joint g h) (joint g h)).card := by
  have maps : Set.MapsTo (diff g) (pairs I f f) (possible I f g) :=
    fun _ he => mem_image_of_mem _ he
  rw [card_eq_sum_card_fiberwise maps]
  exact (sum_le_sum (fun v hv => one_difference hd hv)).trans_eq (by
    rw [sum_const, nsmul_eq_mul, Nat.cast_id])

/-- A larger budget set may replace the exact image of the differences. -/
theorem covered (hd : Determines I f g h) (S : Finset G)
    (hs : ∀ e ∈ pairs I f f, diff g e ∈ S) :
    (pairs I f f).card ≤ S.card * (pairs I (joint g h) (joint g h)).card := by
  have sub : possible I f g ⊆ S := by
    intro v hv
    obtain ⟨e, he, rfl⟩ := mem_image.mp hv
    exact hs e he
  exact (transfer hd).trans (Nat.mul_le_mul_right _ (card_le_card sub))

omit [DecidableEq G] in
theorem coefficient (L : G →+ ℤ) {c w : ℤ} (hc : c ≠ 0)
    (model : ∀ i ∈ I, f i = L (g i) + c * h i + w) :
    Determines I f g h := by
  have cancel : ∀ e ∈ pairs I f f, c * diff h e = -L (diff g e) := by
    intro e he
    obtain ⟨mem, eq⟩ := mem_filter.mp he
    obtain ⟨hi, hj⟩ := mem_product.mp mem
    rw [model _ hi, model _ hj] at eq
    rw [diff, diff, mul_sub, map_sub]
    omega
  intro e he e' he' eq
  apply mul_left_cancel₀ hc
  rw [cancel e he, cancel e' he', eq]

/-- A nonzero coefficient allows cancellation even when it is not a unit. -/
theorem linear (L : G →+ ℤ) {c w : ℤ} (hc : c ≠ 0)
    (model : ∀ i ∈ I, f i = L (g i) + c * h i + w) :
    (pairs I f f).card ≤ (possible I f g).card * (pairs I (joint g h) (joint g h)).card :=
  transfer (coefficient L hc model)

section Polynomials

variable {s d : ℕ}

def moment (k : ℕ) (x : Fin s → ℤ) := ∑ j, (x j)^k

def lower (d : ℕ) (x : Fin s → ℤ) (k : Fin d) := moment (k.val + 1) x

def combine (a : Fin d → ℤ) : (Fin d → ℤ) →+ ℤ where
  toFun v := ∑ k, a k * v k
  map_zero' := by simp
  map_add' _ _ := by simp [mul_add, sum_add_distrib]

def poly (a : Fin d → ℤ) (c w t : ℤ) :=
  (∑ k, a k * t^(k.val + 1)) + c * t^(d + 1) + w

def total (a : Fin d → ℤ) (c w : ℤ) (x : Fin s → ℤ) :=
  ∑ j, poly a c w (x j)

theorem expand (a : Fin d → ℤ) (c w : ℤ) (x : Fin s → ℤ) :
    total a c w x = combine a (lower d x) + c * moment (d + 1) x + ∑ _j : Fin s, w := by
  unfold total poly
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_comm]
  change (∑ k, ∑ j, a k * (x j)^(k.val + 1)) + _ + _ =
    (∑ k, a k * ∑ j, (x j)^(k.val + 1)) + _ + _
  simp only [moment, mul_sum]

/-- The full diagonal system of powers 1 through d + 1. -/
def system (I : Finset (Fin s → ℤ)) (d : ℕ) :=
  (I ×ˢ I).filter fun e => ∀ k : Fin (d + 1), moment (k.val + 1) e.1 = moment (k.val + 1) e.2

theorem system_eq (I : Finset (Fin s → ℤ)) (d : ℕ) :
    system I d = pairs I (joint (lower d) (moment (d + 1))) (joint (lower d) (moment (d + 1))) := by
  ext e
  simp only [system, pairs, mem_filter, joint, Prod.mk.injEq]
  apply and_congr_right
  intro _
  constructor
  · intro eq
    exact ⟨funext fun k => eq ⟨k.val, by omega⟩, eq ⟨d, by omega⟩⟩
  · rintro ⟨eq, top⟩ k
    by_cases hk : k.val < d
    · exact congrFun eq ⟨k.val, hk⟩
    rw [show k.val = d by omega]
    exact top

/-- A finite polynomial equation is controlled by the simultaneous moment system. -/
theorem polynomial (I : Finset (Fin s → ℤ)) (a : Fin d → ℤ) (c w : ℤ) (hc : c ≠ 0) :
    (pairs I (total a c w) (total a c w)).card ≤
      (possible I (total a c w) (lower d)).card * (system I d).card := by
  rw [system_eq]
  exact linear (combine a) hc (fun i _ => expand a c w i)

end Polynomials

end GoldbachCircleToolkit.PolynomialSumMomentKit
