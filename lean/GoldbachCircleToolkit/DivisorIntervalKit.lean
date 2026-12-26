/-
Copyright (c) 2026 QianYitai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QianYitai

Original Mathlib formalization with GPT-6 in Codex.
-/
import Mathlib

/-!
# Multiplicative weights on translated integer intervals

Each prime p contributes a factor 1 + c(p) when it divides the integer,
and contributes 1 otherwise. The averaged product on (x, y] has a
finite Euler product as its main term. The absolute discrepancy is
bounded by the product of 1 + |c(p)|, independent of x and y.
The exact recursion in step also works for signed coefficients.
-/

namespace GoldbachCircleToolkit.DivisorInterval
open Finset
noncomputable section

def weight (c : ℕ → ℝ) (s : Finset ℕ) (m : ℕ) :=
  ∏ p ∈ s, (1 + if p ∣ m then c p else 0)

def total (c : ℕ → ℝ) (s : Finset ℕ) (x y : ℝ) :=
  ∑ m ∈ Ioc ⌊x⌋₊ ⌊y⌋₊, weight c s m

def mean (c : ℕ → ℝ) (s : Finset ℕ) :=
  ∏ p ∈ s, (1 + c p / p)

def error (c : ℕ → ℝ) (s : Finset ℕ) :=
  ∏ p ∈ s, (1 + |c p|)

variable {p : ℕ} {s : Finset ℕ} {x y : ℝ}

lemma divide_range (hp : 0 < p) (x y : ℝ) :
    (Ioc ⌊x⌋₊ ⌊y⌋₊).filter (fun m => p ∣ m) =
      (Ioc ⌊x/(p:ℝ)⌋₊ ⌊y/(p:ℝ)⌋₊).image (fun m => p*m) := by
  rw [Nat.floor_div_natCast,Nat.floor_div_natCast]
  ext m
  simp only [mem_filter,mem_Ioc,mem_image,Nat.div_lt_iff_lt_mul hp,Nat.le_div_iff_mul_le hp]
  constructor
  · rintro ⟨⟨hx,hy⟩,⟨k,rfl⟩⟩
    exact ⟨k,by simpa only [Nat.mul_comm k] using And.intro hx hy,rfl⟩
  · rintro ⟨k,hk,rfl⟩
    exact ⟨by simpa only [Nat.mul_comm k] using hk, dvd_mul_right _ _⟩

lemma invariant (c : ℕ → ℝ) (hp : p.Prime) (hn : p ∉ s)
    (hs : ∀ l ∈ s, Nat.Prime l) (m : ℕ) :
    weight c s (p*m) = weight c s m := by
  unfold weight
  refine prod_congr rfl (fun l hl => ?_)
  have hne : ¬ l ∣ p := fun h => hn (((Nat.prime_dvd_prime_iff_eq (hs l hl) hp).mp h) ▸ hl)
  simp [(hs l hl).dvd_mul,hne]

theorem step (c : ℕ → ℝ) (hp : p.Prime) (hn : p ∉ s)
    (hs : ∀ l ∈ s, Nat.Prime l) (x y : ℝ) :
    total c (insert p s) x y = total c s x y + c p * total c s (x/p) (y/p) := by
  have h (m : ℕ) : weight c (insert p s) m =
      weight c s m + c p*(if p ∣ m then weight c s m else 0) := by
    unfold weight
    rw [prod_insert hn,add_mul,one_mul]
    split <;> simp
  unfold total
  simp_rw [h]
  rw [sum_add_distrib,← mul_sum,← sum_filter,divide_range hp.pos,
    sum_image (by intro a _ b _ he; exact Nat.eq_of_mul_eq_mul_left hp.pos he)]
  simp_rw [invariant c hp hn hs]

theorem estimate (c : ℕ → ℝ) (hs : ∀ l ∈ s, Nat.Prime l)
    (hx : 0 ≤ x) (hy : x ≤ y) :
    |total c s x y - (y-x) * mean c s| ≤ error c s := by
  induction s using Finset.induction_on generalizing x y with
  | empty =>
    have ht : 0 ≤ y := hx.trans hy
    simp only [total,weight,mean,error,prod_empty,sum_const,nsmul_eq_mul,mul_one,
      Nat.card_Ioc,Nat.cast_sub (Nat.floor_mono hy)]
    rw [abs_le]
    constructor <;> linarith [Nat.floor_le hx,Nat.floor_le ht,Nat.sub_one_lt_floor x,
      Nat.sub_one_lt_floor y]
  | @insert p s hn ih =>
    have hp := hs p (mem_insert_self p s)
    have hpos : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
    have hsub : ∀ l ∈ s, Nat.Prime l := fun l hl => hs l (mem_insert_of_mem hl)
    have ha := ih hsub hx hy
    have hb := ih hsub (div_nonneg hx hpos.le) (div_le_div_of_nonneg_right hy hpos.le)
    rw [step c hp hn hsub,mean,prod_insert hn,error,prod_insert hn]
    change |total c s x y + c p * total c s (x/p) (y/p) -
       (y-x) * ((1+c p/p)*mean c s)| ≤ (1+|c p|)*error c s
    rw [show total c s x y + c p * total c s (x/p) (y/p) -
        (y-x) * ((1+c p/p)*mean c s) =
        (total c s x y - (y-x)*mean c s) +
        c p * (total c s (x/p) (y/p) - (y/p-x/p)*mean c s) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,add_mul,one_mul]
    exact add_le_add ha (mul_le_mul_of_nonneg_left hb (abs_nonneg _))

end
end GoldbachCircleToolkit.DivisorInterval
