/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring

/-! Recover a large prime from signed shifts and sum its logarithmic weight by cofactor. -/
namespace GoldbachCircleToolkit.ShiftedPrimeFiber
open Finset

section



/-- Subtract once for each distinct prime divisor at most d. -/
noncomputable def cut (x d : ℕ) : ℝ :=
  Real.log x - ∑ p ∈ x.primeFactors with p ≤ d, Real.log p

variable {x d e p v : ℕ}

/-- Changing the cutoff isolates one prime interval, including its right endpoint. -/
theorem cut_sub_cut (x : ℕ) (h : d ≤ e) :
    cut x d - cut x e =
      ∑ p ∈ x.primeFactors with d < p ∧ p ≤ e, Real.log p := by
  have hs := sum_filter_add_sum_filter_not (x.primeFactors.filter (· ≤ e))
    (fun p => p ≤ d) (fun p => Real.log (p : ℝ))
  simp only [filter_filter, not_le] at hs
  have h₁ : (fun p => p ≤ e ∧ p ≤ d) = (fun p => p ≤ d) := by
    funext p
    exact propext ⟨And.right, fun hp => ⟨hp.trans h, hp⟩⟩
  have h₂ : (fun p => p ≤ e ∧ d < p) = (fun p => d < p ∧ p ≤ e) := by
    funext p
    exact propext and_comm
  simp only [h₁, h₂] at hs
  unfold cut
  rw [sub_sub_sub_cancel_left, ← hs, add_sub_cancel_left]

/-- For squarefree input the residual is the sum over larger prime divisors. -/
theorem cut_eq_tail (hx : Squarefree x) (d : ℕ) :
    cut x d = ∑ p ∈ x.primeFactors with d < p, Real.log p := by
  have hs := sum_filter_add_sum_filter_not x.primeFactors (fun p => p ≤ d)
    (fun p => Real.log (p : ℝ))
  simp only [not_le] at hs
  rw [← Real.log_prod (s := x.primeFactors) (fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero),
    ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hx] at hs
  unfold cut
  rw [← hs, add_sub_cancel_left]

/-- At most one distinct prime divisor exceeds a cutoff whose square dominates x. -/
theorem tail_card_le_one (h : x ≤ d ^ 2) :
    (x.primeFactors.filter (d < ·)).card ≤ 1 := by
  refine card_le_one.mpr ?_
  intro a ha b hb
  obtain ⟨ha, hda⟩ := mem_filter.mp ha
  obtain ⟨hb, hdb⟩ := mem_filter.mp hb
  obtain ⟨pa, da, hx⟩ := Nat.mem_primeFactors.mp ha
  obtain ⟨pb, db, _⟩ := Nat.mem_primeFactors.mp hb
  by_contra hn
  have hab := Nat.le_of_dvd (Nat.pos_of_ne_zero hx) (Nat.Prime.dvd_mul_of_dvd_ne hn pa pb da db)
  rw [sq] at h
  exact (Nat.mul_lt_mul_of_lt_of_lt hda hdb).not_ge (hab.trans h)

/-- A known prime above the cutoff determines the residual for squarefree x. -/
theorem cut_eq_log (hx : Squarefree x) (h : x ≤ d ^ 2) (hp : p.Prime)
    (hd : d < p) (hv : p ∣ x) : cut x d = Real.log p := by
  have hm : p ∈ x.primeFactors.filter (d < ·) :=
    mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hv, hx.ne_zero⟩, hd⟩
  rw [cut_eq_tail hx, sum_eq_single_of_mem p hm]
  exact fun q hq hne => (hne (card_le_one_iff.mp (tail_card_le_one h) hq hm)).elim

/-- A squarefree cofactor below the cutoff suffices, even for a product larger than its square. -/
theorem cut_mul (hp : p.Prime) (hd : d < p) (hv : v ≤ d) (hs : Squarefree v) :
    cut (p * v) d = Real.log p := by
  have hcop : p.Coprime v := hp.coprime_iff_not_dvd.mpr fun hdv =>
    (hv.trans_lt hd).not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hs.ne_zero) hdv)
  have hx := (Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, hs⟩
  have hm : p ∈ (p * v).primeFactors.filter (d < ·) :=
    mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_right _ _, hx.ne_zero⟩, hd⟩
  rw [cut_eq_tail hx, sum_eq_single_of_mem p hm]
  intro q hq hne
  obtain ⟨hq, hdq⟩ := mem_filter.mp hq
  obtain ⟨pq, hdiv, _⟩ := Nat.mem_primeFactors.mp hq
  rcases pq.dvd_mul.mp hdiv with hqp | hqv
  · exact (hne ((Nat.prime_dvd_prime_iff_eq pq hp).mp hqp)).elim
  · exact (hdq.not_ge ((Nat.le_of_dvd (Nat.pos_of_ne_zero hs.ne_zero) hqv).trans hv)).elim


end

section


/-- Two signed differences for products with cofactors w and v. -/
def Solves (d h : ℤ) (w p p' v : ℕ) : Prop :=
  d = (p' : ℤ) - p ∧ h = (p' : ℤ) * w - p * (v : ℤ)

variable {d h : ℤ} {n w p p' q q' v u : ℕ}

/-- Eliminate the shifted factor from the two equations. -/
theorem signed_identity (a : Solves d h w p p' v) :
    d * w - h = ((v : ℤ) - w) * p := by
  rw [a.1, a.2]
  ring

/-- Distinct cofactors exclude the zero value of the linear form. -/
theorem address_ne_zero (hp : p.Prime) (a : Solves d h w p p' v) (hne : v ≠ w) :
    d * w - h ≠ 0 := by
  rw [signed_identity a]
  exact mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hne)) (by exact_mod_cast hp.ne_zero)

/-- The first factor divides the absolute value of the linear form. -/
theorem address_dvd (a : Solves d h w p p' v) : p ∣ (d * w - h).natAbs := by
  rw [signed_identity a, Int.natAbs_mul, Int.natAbs_natCast]
  exact dvd_mul_left _ _

/-- Different primes in a common fiber force divisibility by their product. -/
theorem collision_dvd (hp : p.Prime) (hq : q.Prime)
    (a : Solves d h w p p' v) (b : Solves d h w q q' u) (hne : p ≠ q) :
    p * q ∣ (d * w - h).natAbs :=
  Nat.Prime.dvd_mul_of_dvd_ne hne hp hq (address_dvd a) (address_dvd b)

/-- In a nonzero fiber with value below the product, all three remaining coordinates agree. -/
theorem unique_of_lt (hp : p.Prime) (hq : q.Prime)
    (a : Solves d h w p p' v) (b : Solves d h w q q' u)
    (hne : v ≠ w) (hlt : (d * w - h).natAbs < p * q) :
    p = q ∧ p' = q' ∧ v = u := by
  have he : p = q := by
    by_contra hn
    exact hlt.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr (address_ne_zero hp a hne))
      (collision_dvd hp hq a b hn))
  subst q
  have h₁ := a.1.symm.trans b.1
  have h₂ := mul_right_cancel₀ (show (p : ℤ) ≠ 0 by exact_mod_cast hp.ne_zero)
    ((signed_identity a).symm.trans (signed_identity b))
  omega

/-- A square-root threshold implies uniqueness in each nonzero fiber. -/
theorem unique_of_sqrt (hp : p.Prime) (hq : q.Prime)
    (a : Solves d h w p p' v) (b : Solves d h w q q' u) (hne : v ≠ w)
    (hb : (d * w - h).natAbs ≤ n) (sp : n.sqrt < p) (sq : n.sqrt < q) :
    p = q ∧ p' = q' ∧ v = u := by
  apply unique_of_lt hp hq a b hne
  exact hb.trans_lt ((Nat.sqrt_lt.mp (lt_min sp sq)).trans_le
    (Nat.mul_le_mul (min_le_left p q) (min_le_right p q)))

/-- Order of coordinates is (w, p, p', v). Projection loses no multiplicity. -/
theorem card_eq_image (S : Finset (ℕ × ℕ × ℕ × ℕ))
    (hs : ∀ x ∈ S, x.2.1.Prime ∧ Solves d h x.1 x.2.1 x.2.2.1 x.2.2.2 ∧
      x.2.2.2 ≠ x.1 ∧ (d * x.1 - h).natAbs ≤ n ∧ n.sqrt < x.2.1) :
    S.card = (S.image Prod.fst).card := by
  refine (Finset.card_image_iff.mpr ?_).symm
  rintro ⟨w, p, p', v⟩ ha ⟨z, q, q', u⟩ hb hz
  change w = z at hz
  subst z
  obtain ⟨hp, a, hne, hbound, sp⟩ := hs _ ha
  obtain ⟨hq, b, _, _, sq⟩ := hs _ hb
  obtain ⟨e₁, e₂, e₃⟩ := unique_of_sqrt hp hq a b hne hbound sp sq
  change p = q at e₁
  change p' = q' at e₂
  change v = u at e₃
  rw [e₁, e₂, e₃]


end

/-- Project a weighted logarithmic sum onto distinct cofactors. Squarefreeness is
needed on the linear form only. The weight may have either sign. -/
theorem sum_log_eq_image {d h : ℤ} {D : ℕ} (S : Finset (ℕ × ℕ × ℕ × ℕ)) (f : ℕ → ℝ)
    (hs : ∀ x ∈ S, x.2.1.Prime ∧ Solves d h x.1 x.2.1 x.2.2.1 x.2.2.2 ∧
      Squarefree (d * x.1 - h).natAbs ∧ (d * x.1 - h).natAbs ≤ D ^ 2 ∧ D < x.2.1) :
    ∑ x ∈ S, f x.1 * Real.log x.2.1 =
      ∑ w ∈ S.image Prod.fst, f w * cut (d * w - h).natAbs D := by
  have hc : S.card = (S.image Prod.fst).card := by
    apply card_eq_image (d := d) (h := h) (n := D ^ 2)
    intro x hx
    obtain ⟨hp, ha, hf, hb, hl⟩ := hs x hx
    refine ⟨hp, ha, ?_, hb, by simpa using hl⟩
    intro he
    apply hf.ne_zero
    rw [signed_identity ha, he, sub_self, zero_mul, Int.natAbs_zero]
  rw [sum_image (card_image_iff.mp hc.symm)]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨hp, ha, hf, hb, hl⟩ := hs x hx
  rw [cut_eq_log hf hb hp hl (address_dvd ha)]

end GoldbachCircleToolkit.ShiftedPrimeFiber
