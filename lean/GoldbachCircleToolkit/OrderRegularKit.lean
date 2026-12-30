/-
Copyright 2026 allezgavin

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import Mathlib

/-!
# Dense order-regular Boolean matrices

The definition follows Hollanders, Gerencsér, Delvenne and Jungers,
arXiv:1407.4293, Definition 1. The last successor repeats the last row.
The construction and formalization here are by allezgavin with OpenAI Codex.

* `Attains.le` counts distinct rows.
* `alphabet` produces two displays of each letter using parity of running sums.
  Grouping by the total and the area under the running sums makes the paths
  of distinct letters cross in both directions.
* `gray` traverses words one digit at a time. Alternating the displays along
  the traversal takes care of row pairs at Hamming distance at least three.
  Three bit tests on a distance-three coloring separate each remaining pair.
* `construct` gives explicit finite parameters. With the alphabet fixed, the
  extra columns grow at most cubically in the logarithm of the word length.
* `eventual` gives more than c^n rows for every fixed 1 < c < 2 and all
  sufficiently large widths n.

Only the order-regularity condition on a binary matrix is considered.
-/

namespace GoldbachCircleToolkit.OrderRegularKit

open Finset

/-- Use the last row again when the current row has no successor. -/
def nextRow {m : ℕ} (i : Fin m) : Fin m :=
  if h : i.val+1 < m then ⟨i.val+1,h⟩ else i

/-- A Boolean array is order-regular when every earlier row can be separated
from its own successor, the later row and that row's successor by a column.
For at least two rows, the last pair in particular must be distinct. -/
def Regular {m : ℕ} {C : Type} (M : Fin m → C → Bool) : Prop :=
  ∀ i j : Fin m, i < j → ∃ k,
    M i k ≠ M (nextRow i) k ∧ M (nextRow i) k = M j k ∧ M j k = M (nextRow j) k

/-- Realizable dimensions, in row by column order. -/
def Attains (m n : ℕ) : Prop := ∃ M : Fin m → Fin n → Bool, Regular M

/-- An upper bound by counting all possible rows. -/
theorem Attains.le {m n : ℕ} (h : Attains m n) : m ≤ 2^n := by
  obtain ⟨M,reg⟩ := h
  have ne (i j : Fin m) (lt : i < j) : M i ≠ M j := by
    obtain ⟨k,a,b,_⟩ := reg i j lt
    exact fun he => a ((congrFun he k).trans b.symm)
  have hi : Function.Injective M := by
    intro i j h
    exact le_antisymm (le_of_not_gt fun v => ne j i v h.symm)
      (le_of_not_gt fun v => ne i j v h)
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective M hi

/-- Transport to numbered columns, allowing unused columns. -/
theorem Regular.attains {m n : ℕ} {C : Type} [Fintype C] {M : Fin m → C → Bool}
    (h : Regular M) (le : Fintype.card C ≤ n) : Attains m n := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := C) (β := Fin n) (by simpa)
  refine ⟨fun i => Function.extend e (M i) (fun _ => false), ?_⟩
  intro i j hlt
  obtain ⟨k,hk⟩ := h i j hlt
  exact ⟨e k, by simpa only [e.injective.extend_apply] using hk⟩

private def phase {m : ℕ} (i : Fin m) : Bool := decide (i.val % 2 = 0)

private lemma step_eq {m : ℕ} (i j : Fin m) (h : i < j) :
    (nextRow i).val = i.val + 1 ∧ phase (nextRow i) = !phase i := by
  have hl : i.val + 1 < m := by omega
  by_cases e : i.val % 2 = 0
  · have h' : (i.val+1) % 2 ≠ 0 := by omega
    simp [nextRow, hl, phase, e, h']
  · have h' : (i.val+1) % 2 = 0 := by omega
    simp [nextRow, hl, phase, e, h']

/-! ### Reflected traversal -/

private theorem grayStep {q n : ℕ} (i j : Fin (q * n)) (h : j.val = i.val + 1) :
    (j.divNat = i.divNat ∧ j.modNat.val = i.modNat.val + 1) ∨
    (j.divNat.val = i.divNat.val + 1 ∧ i.modNat.val + 1 = n ∧ j.modNat.val = 0) := by
  have hi : n * i.divNat.val + i.modNat.val = i.val := Nat.div_add_mod i.val n
  rw [← hi, Nat.add_assoc] at h
  by_cases ht : i.modNat.val + 1 < n
  · left
    constructor
    · apply Fin.ext
      change j.val / n = i.divNat.val
      rw [h]
      apply Nat.div_eq_of_lt_le
      · rw [Nat.mul_comm]
        exact Nat.le_add_right _ _
      · rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm i.divNat.val]
        exact Nat.add_lt_add_left ht _
    · change j.val % n = i.modNat.val + 1
      rw [h, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
  · right
    have he : i.modNat.val + 1 = n := by omega
    rw [he, ← Nat.mul_succ] at h
    refine ⟨?_, he, ?_⟩
    · change j.val / n = i.divNat.val + 1
      rw [h, Nat.mul_div_cancel_left _ (by omega : 0 < n)]
    · change j.val % n = 0
      rw [h, Nat.mul_mod_right]

private def grayTail {q n : ℕ} (i : Fin (q * n)) : Fin n :=
  if i.divNat.val % 2 = 0 then i.modNat else i.modNat.rev

/-- Enumerate all words by reversing the order of each odd-numbered block. -/
theorem gray (q d : ℕ) (hq : 0 < q) :
    ∃ f : Fin (q ^ d) → Fin d → Fin q, Function.Injective f ∧
      ∀ i j, (j : Fin (q ^ d)).val = (i : Fin (q ^ d)).val + 1 →
        ∃ k : Fin d, ∀ x, x ≠ k → f i x = f j x := by
  induction d with
  | zero =>
    rw [pow_zero]
    exact ⟨fun _ _ => ⟨0, hq⟩, fun _ _ _ => Subsingleton.elim _ _, fun i j h => by omega⟩
  | succ d ih =>
    obtain ⟨f, hf, hs⟩ := ih
    rw [pow_succ']
    refine ⟨fun i => Fin.cons i.divNat (f (grayTail i)), ?_, ?_⟩
    · intro i j hij
      have hh : i.divNat = j.divNat := by
        simpa only [Fin.cons_zero] using congrFun hij 0
      have ht : grayTail i = grayTail j := by
        apply hf
        funext x
        simpa only [Fin.cons_succ] using congrFun hij x.succ
      have hm : i.modNat = j.modNat := by
        unfold grayTail at ht
        rw [hh] at ht
        split at ht
        · exact ht
        · exact Fin.rev_injective ht
      apply Fin.ext
      calc
        i.val = q ^ d * i.divNat.val + i.modNat.val := (Nat.div_add_mod _ _).symm
        _ = j.val := by rw [hh, hm]; exact Nat.div_add_mod _ _
    · intro i j hij
      rcases grayStep i j hij with ⟨hh, hm⟩ | ⟨hh, hi, hj⟩
      · have htail : ∃ k : Fin d, ∀ x, x ≠ k → f (grayTail i) x = f (grayTail j) x := by
          unfold grayTail
          rw [hh]
          split
          · exact hs _ _ hm
          · obtain ⟨k, hk⟩ := hs j.modNat.rev i.modNat.rev (by
              rw [Fin.val_rev, Fin.val_rev]
              omega)
            exact ⟨k, fun x hx => (hk x hx).symm⟩
        obtain ⟨k, hk⟩ := htail
        refine ⟨k.succ, ?_⟩
        intro x hx
        cases x using Fin.cases with
        | zero => simpa only [Fin.cons_zero] using hh.symm
        | succ x =>
          simp only [Fin.cons_succ]
          exact hk x (fun h => hx (congrArg Fin.succ h))
      · have ht : grayTail i = grayTail j := by
          unfold grayTail
          split_ifs <;> apply Fin.ext <;> (try simp only [Fin.val_rev]) <;> omega
        refine ⟨0, ?_⟩
        intro x hx
        cases x using Fin.cases with
        | zero => exact (hx rfl).elim
        | succ x => simp only [Fin.cons_succ, ht]

/-! ### Equal totals and path areas -/

variable {b : ℕ}

private def height (x : Fin b → Bool) (k : ℕ) : ℕ :=
  ∑ i : Fin b, if i.val < k then (x i).toNat else 0

private lemma height_succ (x : Fin b → Bool) (i : Fin b) :
    height x (i.val + 1) = height x i.val + (x i).toNat := by
  have h : ∀ j : Fin b, (if j.val < i.val + 1 then (x j).toNat else 0) =
      (if j.val < i.val then (x j).toNat else 0) +
      (if j = i then (x i).toNat else 0) := by
    intro j
    by_cases e : j = i
    · subst j
      simp
    · have ne : j.val ≠ i.val := fun w => e (Fin.ext w)
      simp only [ite_eq_right e, add_zero, show j.val < i.val + 1 ↔ j.val < i.val by omega]
  simp only [height, h, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]

private lemma height_le (x : Fin b → Bool) (j : ℕ) : height x j ≤ b := by
  have he : ∀ i : Fin b, (if i.val < j then (x i).toNat else 0) ≤ 1 := by
    intro i
    split
    · cases x i <;> decide
    · decide
  simpa [height] using sum_le_sum (s := univ) (fun i _ => he i)

private def levels (x : Fin b → Bool) : Fin (b+1) × Fin (b*b+1) :=
  (⟨height x b, Nat.lt_succ_of_le (height_le x b)⟩,
   ⟨∑ i : Fin b, height x i.val, Nat.lt_succ_of_le (by
     simpa using sum_le_sum (s := univ) (fun i (_ : i ∈ (univ : Finset (Fin b))) =>
       height_le x i.val))⟩)

private lemma dips {x y : Fin b → Bool} (ne : x ≠ y) (eq : levels x = levels y) :
    ∃ i : Fin b, height x i.val < height y i.val := by
  have he : height x b = height y b := congrArg (fun z => z.1.val) eq
  have hs : (∑ i : Fin b, height x i.val) = ∑ i : Fin b, height y i.val :=
    congrArg (fun z => z.2.val) eq
  by_contra! h
  have hh : ∀ k, k ≤ b → height x k = height y k := by
    intro k hk
    rcases hk.eq_or_lt with rfl | hl
    · exact he
    let i : Fin b := ⟨k, hl⟩
    refine le_antisymm ?_ (h i)
    by_contra! hw
    exact hs.not_gt (sum_lt_sum (fun j _ => h j) ⟨i, mem_univ _, hw⟩)
  apply ne
  funext i
  have hd := hh (i.val+1) i.isLt
  rw [height_succ, height_succ, hh i.val i.isLt.le] at hd
  have he' := Nat.add_left_cancel hd
  cases hx : x i <;> cases hy : y i <;> simp [hx, hy] at he' ⊢

private lemma first_cross {l r : ℕ} (P : ℕ → Prop) (hl : P l) (hr : ¬P r) (le : l ≤ r) :
    ∃ i : ℕ, l ≤ i ∧ i < r ∧ P i ∧ ¬P (i+1) := by
  classical
  induction r, le using Nat.le_induction with
  | base => contradiction
  | succ k hk ih =>
    by_cases h : P k
    · exact ⟨k,hk,lt_add_one _,h,hr⟩
    obtain ⟨i,u,v,w,z⟩ := ih h
    exact ⟨i,u,by omega,w,z⟩

private lemma crossing {x y : Fin b → Bool} (ne : x ≠ y) (eq : levels x = levels y)
    (s : Bool) : ∃ i : Fin b, x i = true ∧ y i = false ∧
      height x i.val + s.toNat = height y i.val := by
  have step (i : Fin b) (h1 : height x i.val + s.toNat ≤ height y i.val)
      (h2 : height y (i.val+1) < height x (i.val+1) + s.toNat) :
      x i = true ∧ y i = false ∧ height x i.val + s.toNat = height y i.val := by
    rw [height_succ, height_succ] at h2
    cases a : x i <;> cases c : y i <;> simp [a,c] at h2 ⊢ <;> omega
  cases s
  · obtain ⟨j,hj⟩ := dips ne.symm eq.symm
    obtain ⟨k,_,lb,u,v⟩ := first_cross (l := 0) (r := j.val)
      (fun k => height x k ≤ height y k) (by simp [height]) (not_le.mpr hj) (Nat.zero_le _)
    exact ⟨⟨k,lb.trans j.isLt⟩, step _ u (not_le.mp v)⟩
  · obtain ⟨j,hj⟩ := dips ne eq
    have he : height x b = height y b := congrArg (fun z => z.1.val) eq
    obtain ⟨k,_,lb,u,v⟩ := first_cross (l := j.val) (r := b)
      (fun k => height x k < height y k) hj he.not_lt j.isLt.le
    exact ⟨⟨k,lb⟩, step _ u (Nat.lt_succ_of_le (not_lt.mp v))⟩

private def display (x : Fin b → Bool) (s : Bool) (i : Fin b) : Bool :=
  decide ((height x i.val + if s then (x i).toNat else 0) % 2 = 1)

/-- Two displays per letter. Each change of phase separates that letter from
any display of another letter, even if the other letter repeats its phase. -/
theorem alphabet (b q : ℕ) (hc : (b + 1) * (b*b + 1) * q ≤ 2^b) :
    ∃ A : Fin q → Bool → Fin b → Bool,
      ∀ x y, x ≠ y → ∀ s t u, ∃ l,
        A x s l ≠ A x (!s) l ∧ A x (!s) l = A y t l ∧ A y t l = A y u l := by
  obtain ⟨z,_,hz⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s := (univ : Finset (Fin b → Bool))) (t := univ) (f := levels) (n := q)
    (fun a _ => mem_univ _) univ_nonempty (by simpa [Fintype.card_fun] using hc)
  let L := (univ : Finset (Fin b → Bool)).filter (fun x => levels x = z)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin q) (β := ↥L) (by rw [Fintype.card_fin, Fintype.card_coe]; exact hz)
  have eq (x : Fin q) : levels (e x).val = z := (mem_filter.mp (e x).property).2
  refine ⟨fun x => display (e x).val, ?_⟩
  intro x y h s t u
  obtain ⟨i,a,c,w⟩ := crossing (x := (e x).val) (y := (e y).val)
    (fun h' => h (e.injective (Subtype.ext h'))) ((eq x).trans (eq y).symm) (!s)
  refine ⟨i, ?_⟩
  cases s <;> simp [display, a, c] at w ⊢ <;> omega

/-! ### Local coloring and separation -/

variable {q d r : ℕ}

private def near (x y : Fin d → Fin q) : Prop :=
  ∃ a b c : Fin d, ∀ i, i ≠ a → i ≠ b → i ≠ c → x i = y i

private lemma near_symm {x y : Fin d → Fin q} (h : near x y) : near y x := by
  obtain ⟨a,b,c,u⟩ := h
  exact ⟨a,b,c,fun i h₁ h₂ h₃ => (u i h₁ h₂ h₃).symm⟩

private lemma color_near (h : (d*q)^3 < 2^r) :
    ∃ color : (Fin d → Fin q) → Fin r → Bool,
      ∀ x y, x ≠ y → near x y → color x ≠ color y := by
  classical
  suffices ∀ S : Finset (Fin d → Fin q), ∃ f : (Fin d → Fin q) → Fin r → Bool,
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → near x y → f x ≠ f y by
    simpa using this univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ _ => false, by simp⟩
  | @insert a T _ ih =>
    obtain ⟨f,hf⟩ := ih
    let E := Fin d × Fin q
    let fill (z : E × E × E) (i : Fin d) :=
      if i = z.1.1 then z.1.2 else if i = z.2.1.1 then z.2.1.2 else
        if i = z.2.2.1 then z.2.2.2 else a i
    have hs : (univ.image (f ∘ fill)).card < (univ : Finset (Fin r → Bool)).card := by
      refine lt_of_le_of_lt card_image_le ?_
      simpa [Fintype.card_fun, E, pow_succ, mul_assoc] using h
    obtain ⟨c,_,hc⟩ := exists_mem_notMem_of_card_lt_card hs
    have away (y) (hy : near a y) : c ≠ f y := by
      obtain ⟨i,j,k,he⟩ := hy
      let z : E × E × E := ((i,y i),(j,y j),(k,y k))
      have e : fill z = y := by
        funext l
        simp only [fill,z]
        split_ifs with hi hj hk
        · rw [hi]
        · rw [hj]
        · rw [hk]
        · exact he l hi hj hk
      intro hy
      exact hc (mem_image.mpr ⟨z,mem_univ _,by simp [e,hy]⟩)
    refine ⟨Function.update f a c, ?_⟩
    intro x hx y hy ne hn
    by_cases hxa : x = a
    · subst x
      rw [Function.update_self, Function.update_of_ne ne.symm]
      exact away y hn
    by_cases hya : y = a
    · subst y
      rw [Function.update_of_ne ne, Function.update_self]
      exact (away x (near_symm hn)).symm
    rw [Function.update_of_ne hxa, Function.update_of_ne hya]
    exact hf x (mem_insert.mp hx |>.resolve_left hxa) y (mem_insert.mp hy |>.resolve_left hya) ne hn

private abbrev Test (r : ℕ) := Fin r × Bool
private abbrev Marker (r : ℕ) := Test r × Test r × Test r

private def matchesBit (w : Fin r → Bool) (t : Test r) : Bool := w t.1 == t.2

private def showMarker (w : Fin r → Bool) (m : Marker r) : Bool :=
  matchesBit w m.1 && matchesBit w m.2.1 && matchesBit w m.2.2

private lemma marker_witness {x y z t : Fin r → Bool} (h : x ≠ y) (k : x ≠ z) (l : x ≠ t) :
    ∃ m : Marker r, showMarker x m = true ∧ showMarker y m = false ∧
      showMarker z m = false ∧ showMarker t m = false := by
  obtain ⟨a,ha⟩ := Function.ne_iff.mp h
  obtain ⟨b,hb⟩ := Function.ne_iff.mp k
  obtain ⟨c,hc⟩ := Function.ne_iff.mp l
  exact ⟨((a,x a),(b,x b),(c,x c)),by simp [showMarker, matchesBit, ha.symm, hb.symm, hc.symm]⟩

/-- Use one alternating display per digit. A transition changes at most one
digit of the word. Pairs for which both changes exhaust the differences
are separated by three tests on a short auxiliary color. -/
theorem construct {b q d r n : ℕ} (hq : 0 < q) (hd : 0 < d)
    (hsize : (b + 1) * (b*b + 1) * q ≤ 2^b)
    (hcolor : (d*q)^3 < 2^r) (hn : d*b + (2*r)^3 ≤ n) :
    Attains (q^d) n := by
  obtain ⟨A,ha⟩ := alphabet b q hsize
  obtain ⟨f,hf,step⟩ := gray q d hq
  obtain ⟨color,hc⟩ := color_near hcolor
  let C := (Fin d × Fin b) ⊕ Marker r
  let M (i : Fin (q^d)) : C → Bool := Sum.elim
    (fun z => A (f i z.1) (phase i) z.2) (showMarker (color (f i)))
  have reg : Regular M := by
    intro i j lt
    have e := step_eq i j lt
    obtain ⟨a,hi⟩ := step i (nextRow i) e.1
    have aux : ∃ c, ∀ x, x ≠ c → f j x = f (nextRow j) x := by
      by_cases h : j.val+1 < q^d
      · exact step _ _ (by simp [nextRow,h])
      · exact ⟨⟨0,hd⟩,fun _ _ => by simp [nextRow,h]⟩
    obtain ⟨c,hj⟩ := aux
    by_cases h : ∃ x, x ≠ a ∧ x ≠ c ∧ f i x ≠ f j x
    · obtain ⟨x,u,v,w⟩ := h
      obtain ⟨l,hl⟩ := ha _ _ w (phase i) (phase j) (phase (nextRow j))
      refine ⟨Sum.inl (x,l), ?_⟩
      simpa only [M,Sum.elim_inl,← hi _ u,← hj _ v,e.2] using hl
    push Not at h
    have h₁ : near (f i) (f (nextRow i)) := ⟨a,a,a,fun x u _ _ => hi x u⟩
    have h₂ : near (f i) (f j) := ⟨a,c,a,fun x u v _ => h x u v⟩
    have h₃ : near (f i) (f (nextRow j)) :=
      ⟨a,c,a,fun x u v _ => (h x u v).trans (hj x v)⟩
    have lt' : i < nextRow j := by
      unfold nextRow
      split
      · exact lt.trans (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j.val))
      · exact lt
    obtain ⟨m,hx,hy,hz,ht⟩ := marker_witness
      (hc _ _ (hf.ne (by omega : i ≠ nextRow i)) h₁)
      (hc _ _ (hf.ne lt.ne) h₂) (hc _ _ (hf.ne lt'.ne) h₃)
    exact ⟨Sum.inr m,by simp [M,hx,hy,hz,ht]⟩
  apply reg.attains
  simpa [C,Marker,Test,show r*2 = 2*r by omega, pow_succ, mul_assoc] using hn

/-! ### Absorbing the overhead -/

private lemma growth (k : ℕ) (C r : ℝ) (hr : 1 < r) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → C * n^k ≤ r^n := by
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt k hr).const_mul C
  rw [mul_zero] at ht
  obtain ⟨N,h⟩ := Filter.eventually_atTop.mp (ht.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨N,fun n hn => ?_⟩
  have a : C * ((n:ℝ)^k/r^n) < 1 := h n hn
  have hpos : 0 < r := by linarith
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul] at a
  exact a.le

private lemma marker_cost (q : ℕ) (hq : 0 < q) :
    ∃ D : ℕ, ∀ d : ℕ, D ≤ d → ∃ r : ℕ, (d*q)^3 < 2^r ∧ (2*r)^3 ≤ d := by
  obtain ⟨R,hR⟩ := growth 9 (2 * (q:ℝ)^3 * 2^9) 2 (by norm_num)
  refine ⟨(2*R)^3+1,fun d hd => ?_⟩
  let r := Nat.log 2 ((d*q)^3) + 1
  refine ⟨r, Nat.lt_pow_succ_log_self (by decide) _, ?_⟩
  rcases le_total r R with hr | hr
  · exact le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hr) 3) (by omega)
  have hp : 0 < d := by omega
  have hu : 2^r ≤ 2 * (d*q)^3 := by
    rw [show r = _ + 1 from rfl, pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by positivity))
  have hb : 2 * q^3 * 2^9 * r^9 ≤ 2^r := by exact_mod_cast hR r hr
  have v : (2 * q^3) * ((2*r)^3)^3 ≤ (2 * q^3) * d^3 := by
    calc
      _ = 2 * q^3 * 2^9 * r^9 := by ring
      _ ≤ 2 * (d*q)^3 := hb.trans hu
      _ = _ := by ring
  exact (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 3 ≠ 0)).mp
    (le_of_mul_le_mul_left v (by positivity))

private lemma choose_size (c : ℝ) (hc : 1 < c) (ht : c < 2) :
    ∃ b q : ℕ, 0 < q ∧ (b+1)*(b*b+1)*q ≤ 2^b ∧ c^(b+2) < q := by
  have hp : 0 < c := by linarith
  obtain ⟨N,hN⟩ := growth 3 (8*c^2) (2/c) ((one_lt_div hp).mpr ht)
  let b := N+1
  let q := ⌊c^(b+2)⌋₊ + 1
  refine ⟨b,q,Nat.succ_pos _,?_,Nat.lt_succ_floor _⟩
  have hb : 1 ≤ (b : ℝ) := by exact_mod_cast Nat.succ_pos N
  have hq : (q:ℝ) ≤ 2*c^(b+2) := by
    have hfloor := Nat.floor_le (a := c^(b+2)) (by positivity)
    have ho := one_le_pow₀ hc.le (n := b+2)
    unfold q
    push_cast
    linarith
  have hu := hN b (by omega)
  rw [div_pow, le_div_iff₀ (by positivity)] at hu
  have H : ((b:ℝ)+1)*(b*b+1)*q ≤ 2^b := by
    calc
      _ ≤ (2*(b:ℝ)) * (2*b^2) * (2*c^(b+2)) := by
        gcongr <;> nlinarith
      _ = 8*c^2 * b^3 * c^b := by ring
      _ ≤ _ := hu
  exact_mod_cast H

/-- The exponential growth rate is two. Every smaller base above one is
exceeded in all sufficiently large widths. -/
theorem eventual (c : ℝ) (hc : 1 < c) (ht : c < 2) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ m : ℕ, c^n < m ∧ Attains m n := by
  obtain ⟨b,q,hq,hs,hb⟩ := choose_size c hc ht
  obtain ⟨D,hD⟩ := marker_cost q hq
  refine ⟨(D+b+1)*(b+1),fun n hn => ?_⟩
  let d := n/(b+1)
  have lo : D+b+1 ≤ d := (Nat.le_div_iff_mul_le (Nat.succ_pos b)).mpr hn
  have hd : 0 < d := by omega
  obtain ⟨r,hr,hm⟩ := hD d (by omega)
  have cap : d*b + (2*r)^3 ≤ n := by
    have v : d*(b+1) ≤ n := (Nat.le_div_iff_mul_le (Nat.succ_pos b)).mp le_rfl
    rw [Nat.mul_add, Nat.mul_one] at v
    omega
  refine ⟨q^d,?_,construct hq hd hs hr cap⟩
  have hn' : n ≤ (b+2)*d := by
    have v : n < (b+1)*(d+1) := Nat.lt_mul_div_succ n (Nat.succ_pos b)
    nlinarith
  calc
    _ ≤ c^((b+2)*d) := pow_le_pow_right₀ hc.le hn'
    _ = (c^(b+2))^d := pow_mul _ _ _
    _ < (q:ℝ)^d := pow_lt_pow_left₀ hb (pow_nonneg (zero_le_one.trans hc.le) _) hd.ne'
    _ = _ := by norm_cast

end GoldbachCircleToolkit.OrderRegularKit
