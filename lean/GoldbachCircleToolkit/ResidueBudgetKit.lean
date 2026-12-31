/-
Copyright 2026 The GoldbachCircleToolkit Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import Mathlib

/-!
# Residue bounds for additive submonoids of the natural numbers

A bound on representatives modulo a positive member gives an exact test for a
conductor bound. When the modulus is prime, Cauchy–Davenport turns several
finite lists of representatives into a bound for every residue. Each list
may have its own cost limit. The statements use distinct residues and allow
repetitions both within a list and across lists.
-/

open Finset
open scoped Pointwise

namespace GoldbachCircleToolkit.ResidueBudgetKit

variable {S : AddSubmonoid ℕ} {p b n : ℕ}

/-- Residues represented in `S` at cost at most `b`. -/
noncomputable def residues (S : AddSubmonoid ℕ) (p b : ℕ) : Finset (ZMod p) := by
  classical
  exact ((range (b + 1)).filter (· ∈ S)).image Nat.cast

theorem mem_residues {x : ZMod p} :
    x ∈ residues S p b ↔ ∃ m ∈ S, m ≤ b ∧ (m : ZMod p) = x := by
  classical
  simp only [residues, mem_image, mem_filter, mem_range, Nat.lt_succ_iff]
  grind

theorem zero_mem_residues (S : AddSubmonoid ℕ) (p b : ℕ) :
    0 ∈ residues S p b :=
  mem_residues.mpr ⟨0, S.zero_mem, Nat.zero_le _, Nat.cast_zero⟩

/-- One short representative of the target residue suffices. -/
theorem mem_of_residue (hp : p ∈ S) (hn : b < n + p)
    (hr : (n : ZMod p) ∈ residues S p b) : n ∈ S := by
  obtain ⟨m, hm, hmb, hmn⟩ := mem_residues.mp hr
  have hle : m ≤ n := by
    by_contra! h
    have hdiv : p ∣ m - n := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h.le, hmn, sub_self]
    have := Nat.le_of_dvd (show 0 < m - n by omega) hdiv
    omega
  have hd : p ∣ n - m := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hle, hmn, sub_self]
  obtain ⟨q, hq⟩ := hd
  have hx := S.nsmul_mem hp q
  rw [smul_eq_mul, mul_comm, ← hq] at hx
  simpa only [Nat.add_sub_of_le hle] using S.add_mem hm hx

/-- Full residue coverage is equivalent to reaching the final block of `p`
integers through `b` and all subsequent integers, for any positive period. -/
theorem residues_eq_univ_iff [NeZero p] (hp : p ∈ S) :
    residues S p b = univ ↔ p ≤ b + 1 ∧ ∀ n : ℕ, b < n + p → n ∈ S := by
  constructor
  · intro h
    have hc : (residues S p b).card ≤ b + 1 := by
      classical
      unfold residues
      exact card_image_le.trans ((card_filter_le _ _).trans (card_range _).le)
    rw [h, card_univ, ZMod.card] at hc
    exact ⟨hc, fun _ hn => mem_of_residue hp hn (by rw [h]; exact mem_univ _)⟩
  · rintro ⟨hb, h⟩
    apply eq_univ_of_forall
    intro x
    let r := (b : ZMod p) - x
    have hr := ZMod.val_lt r
    refine mem_residues.mpr ⟨b - r.val, h _ (by omega), Nat.sub_le _ _, ?_⟩
    rw [Nat.cast_sub (by omega : r.val ≤ b), ZMod.natCast_zmod_val]
    exact sub_sub_cancel _ _

/-- Costs add under addition of representatives. -/
theorem add_residues_subset (S : AddSubmonoid ℕ) (p a b : ℕ) :
    residues S p a + residues S p b ⊆ residues S p (a + b) := by
  intro z hz
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hz
  obtain ⟨u, hu, hua, rfl⟩ := mem_residues.mp hx
  obtain ⟨v, hv, hvb, rfl⟩ := mem_residues.mp hy
  exact mem_residues.mpr ⟨u + v, S.add_mem hu hv, Nat.add_le_add hua hvb, Nat.cast_add _ _⟩

variable {ι : Type*}

/-- Count the distinct residues reachable with the combined cost. Each
individual list contributes its cardinality minus one, up to saturation. -/
theorem card_residues_sum_ge (S : AddSubmonoid ℕ) (hp : p.Prime)
    (I : Finset ι) (B : ι → ℕ) :
    min p (1 + ∑ i ∈ I, ((residues S p (B i)).card - 1)) ≤
      (residues S p (∑ i ∈ I, B i)).card := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [sum_empty, add_zero]
    exact (min_le_right _ _).trans (card_pos.mpr ⟨_, zero_mem_residues _ _ _⟩)
  | @insert i I hi ih =>
    rw [sum_insert hi, sum_insert hi]
    have hcd := ZMod.cauchy_davenport hp
      (show (residues S p (B i)).Nonempty from ⟨_, zero_mem_residues _ _ _⟩)
      (show (residues S p (∑ i ∈ I, B i)).Nonempty from ⟨_, zero_mem_residues _ _ _⟩)
    refine le_trans ?_ (hcd.trans (card_le_card (add_residues_subset S p _ _)))
    have hpos : 0 < (residues S p (B i)).card :=
      card_pos.mpr ⟨_, zero_mem_residues _ _ _⟩
    omega

/-- Sufficient total residue growth gives a conductor bound for any
submonoid containing the prime `p`. -/
theorem mem_of_residue_counts (hp : p.Prime) (hS : p ∈ S)
    (I : Finset ι) (B : ι → ℕ)
    (hcount : p ≤ 1 + ∑ i ∈ I, ((residues S p (B i)).card - 1))
    (hn : ∑ i ∈ I, B i < n + p) : n ∈ S := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have h := card_residues_sum_ge S hp I B
  rw [min_eq_left hcount] at h
  have hfull : residues S p (∑ i ∈ I, B i) = univ := by
    apply eq_univ_of_card
    rw [ZMod.card]
    exact le_antisymm (by simpa only [ZMod.card] using
      (card_le_univ (residues S p (∑ i ∈ I, B i)))) h
  exact ((residues_eq_univ_iff hS).mp hfull).2 n hn

/-- A finite certificate. Give any sublists of affordable representatives.
Zero is supplied for free and coincident residues count only once. -/
theorem mem_of_lists (hp : p.Prime) (hS : p ∈ S)
    (I : Finset ι) (B : ι → ℕ) (W : ι → Finset ℕ)
    (hw : ∀ i ∈ I, ∀ m ∈ W i, m ∈ S ∧ m ≤ B i)
    (hcount : p ≤ 1 + ∑ i ∈ I,
      ((insert (0 : ZMod p) ((W i).image (fun m : ℕ => (m : ZMod p)))).card - 1))
    (hn : ∑ i ∈ I, B i < n + p) : n ∈ S := by
  refine mem_of_residue_counts hp hS I B (hcount.trans (Nat.add_le_add_left ?_ 1)) hn
  refine sum_le_sum fun i hi => Nat.sub_le_sub_right (card_le_card ?_) _
  intro x hx
  rcases mem_insert.mp hx with rfl | hx
  · exact zero_mem_residues _ _ _
  obtain ⟨m, hm, rfl⟩ := mem_image.mp hx
  exact mem_residues.mpr ⟨m, (hw i hi m hm).1, (hw i hi m hm).2, rfl⟩

/-- A single list may be reused `k` times. -/
theorem mem_of_repeated_list (hp : p.Prime) (hS : p ∈ S) (k b : ℕ)
    (W : Finset ℕ) (hw : ∀ m ∈ W, m ∈ S ∧ m ≤ b)
    (hcount : p ≤ 1 + k * ((insert (0 : ZMod p) (W.image (fun m : ℕ => (m : ZMod p)))).card - 1))
    (hn : k * b < n + p) : n ∈ S := by
  refine mem_of_lists hp hS (range k) (fun _ => b) (fun _ => W) (fun _ _ => hw) ?_ ?_
  · simpa only [sum_const, card_range, smul_eq_mul] using hcount
  · simpa only [sum_const, card_range, smul_eq_mul] using hn

/-- An upper bound on any Frobenius number of a generating set `A`. -/
theorem frobenius_add_le {A : Set ℕ} {f : ℕ} (hf : FrobeniusNumber f A)
    (hp : p.Prime) (hA : p ∈ AddSubmonoid.closure A)
    (I : Finset ι) (B : ι → ℕ) (W : ι → Finset ℕ)
    (hw : ∀ i ∈ I, ∀ m ∈ W i, m ∈ AddSubmonoid.closure A ∧ m ≤ B i)
    (hcount : p ≤ 1 + ∑ i ∈ I,
      ((insert (0 : ZMod p) ((W i).image (fun m : ℕ => (m : ZMod p)))).card - 1)) :
    f + p ≤ ∑ i ∈ I, B i := by
  exact le_of_not_gt fun h =>
    (frobeniusNumber_iff.mp hf).1 (mem_of_lists hp hA I B W hw hcount h)

end GoldbachCircleToolkit.ResidueBudgetKit
