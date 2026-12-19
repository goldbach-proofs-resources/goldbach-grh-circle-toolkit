import Mathlib

/-!
# Products of a list of subgroups and the iterated subgroup Cauchy-Schwarz inequality

For a finite abelian group `G` and a list `Ys` of subgroups of `G`, `listProd Ys` is the finite
set of the lists `ds` of group elements with `ds[i] ∈ Ys[i]` at every index, and `subgroupCard Y`
is the order of a subgroup `Y`.  This module collects the elementary facts about these objects
and the difference form of the Cauchy-Schwarz inequality along a subgroup, iterated along a
list of subgroups.

* `subgroupCard_pos`, `mem_listProd_of_mem`, `mem_listProd_length`, `mem_listProd_getElem`,
  `sum_listProd_cons`: the order of a subgroup is positive, membership in `listProd` and the
  fibre-wise sum over it.
* `card_listProd_nat`, `card_listProd`, `listProd_weight_mul_card`: the cardinality of
  `listProd Ys` as a product of orders, over the naturals and over the reals, and the
  normalisation `(∏ 1 / |Y|) * |listProd Ys| = 1` of the uniform probability measure.
* `listProd_prefix_prob_le`, `listProd_union_prob_le`: under the uniform measure on `listProd Ys`,
  a bound valid at each coordinate step gives a union bound.
* `weightedSubgroupCS_step`, `iteratedSubgroupCS`, `weightedIteratedSubgroupCS`: the
  Cauchy-Schwarz inequality for the average of a function along a subgroup, iterated over a
  list of subgroups.

Adapted from the `goldbach-proofs` repository of `CGandGameEngineLearner`, files
`lean/Conjectures/Goldbach/F2tPart25bAnfSarnakMu/Part24b1ACauchySchwarzAndCongr.lean` and
`lean/Conjectures/Goldbach/F2tPart25bAnfSarnakMu/Part24b1MultiFibreVdC.lean` at commit
`1e0dc60e`, whose headers say, verbatim:
  Adapted from CappuChira/fq-char2-full-chowla-collapse, work by nap and CappuChira
  (MIT License, Copyright (c) 2026 CappuChira).

The block was adapted there from a repository under the MIT licence.  A further copy of the
same block in that repository, `F2tPart25aShortIntervalMu/C/Part10StickelbergerResultantBridge.lean`,
reproduces the root licence of that repository, which is therefore reproduced here as well:

  MIT License

  Copyright (c) 2026 CappuChira

  Permission is hereby granted, free of charge, to any person obtaining a copy
  of this software and associated documentation files (the ’Software’), to deal
  in the Software without restriction, including without limitation the rights
  to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
  copies of the Software, and to permit persons to whom the Software is
  furnished to do so, subject to the following conditions:

  The above copyright notice and this permission notice shall be included in all
  copies or substantial portions of the Software.

  THE SOFTWARE IS PROVIDED ’AS IS’, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
  IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
  FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
  AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
  LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
  OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
  SOFTWARE.
-/

namespace GoldbachCircleToolkit.SubgroupListProduct

open Finset
open scoped Classical

/-- The order of a subgroup of a finite group, as a natural number. -/
noncomputable def subgroupCard {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (Y : AddSubgroup G) : ℕ :=
  (Finset.univ.filter (· ∈ Y)).card

theorem subgroupCard_pos {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (Y : AddSubgroup G) : 0 < subgroupCard Y :=
  Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, Y.zero_mem⟩⟩

private theorem subgroupCard_eq_fintype_card {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (Y : AddSubgroup G) : subgroupCard Y = Fintype.card Y := by
  unfold subgroupCard; rw [← Fintype.card_subtype]

/-- One multiplicative shift of a real function on an additive group. -/
def deltaOneR {G : Type*} [Add G] (δ : G) (f : G → ℝ) (x : G) : ℝ :=
  f x * f (x + δ)

/-- The iterated multiplicative shifts along a list of group elements. -/
def deltaListR {G : Type*} [Add G] : List G → (G → ℝ) → (G → ℝ)
  | [], f => f
  | δ :: ds, f => deltaListR ds (deltaOneR δ f)

/-- The cartesian product of a list of subgroups: the lists whose `i`-th entry lies in the
`i`-th subgroup. -/
noncomputable def listProd {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] :
    List (AddSubgroup G) → Finset (List G)
  | [] => {[]}
  | Y :: Ys => (Finset.univ.filter (· ∈ Y)).biUnion (fun y => (listProd Ys).image (y :: ·))

/-- The sum over the product of a list of subgroups splits over the first factor.  Upstream
states this for real-valued `F`; the statement here allows any commutative additive monoid. -/
theorem sum_listProd_cons {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {M : Type*} [AddCommMonoid M] (Y : AddSubgroup G) (Ys : List (AddSubgroup G)) (F : List G → M) :
    (∑ δ ∈ listProd (Y :: Ys), F δ) =
      ∑ y ∈ Finset.univ.filter (· ∈ Y), ∑ δ ∈ listProd Ys, F (y :: δ) := by
  conv_lhs => unfold listProd
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [Finset.sum_image (fun a _ b _ h => (List.cons.inj h).2)]
  · intro y₁ _ y₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro l h1 h2
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2
    exact hne (List.cons.inj h2').1.symm

/-- The cardinality of the product of a list of subgroups is the product of the orders. -/
theorem card_listProd_nat {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (Ys : List (AddSubgroup G)) :
    (listProd Ys).card = (Ys.map (fun Y => subgroupCard Y)).prod := by
  induction Ys with
  | nil => simp [listProd]
  | cons Y Ys ih =>
    have h1 : (listProd (Y :: Ys)).card = ∑ _δ ∈ listProd (Y :: Ys), 1 := by simp
    rw [h1, sum_listProd_cons]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, List.map_cons, List.prod_cons]
    rw [← ih]; rfl

theorem card_listProd {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (Ys : List (AddSubgroup G)) :
    ((listProd Ys).card : ℝ) = (Ys.map (fun Y => (subgroupCard Y : ℝ))).prod := by
  rw [card_listProd_nat]
  induction Ys with
  | nil => simp
  | cons Y Ys ih => simp only [List.map_cons, List.prod_cons, Nat.cast_mul, ih]

theorem mem_listProd_length {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {Ys : List (AddSubgroup G)} {ds : List G} (hds : ds ∈ listProd Ys) :
    ds.length = Ys.length := by
  induction Ys generalizing ds with
  | nil => simp [listProd] at hds; simp [hds]
  | cons Y Ys ih =>
    unfold listProd at hds
    obtain ⟨y, _, hmem⟩ := Finset.mem_biUnion.mp hds
    obtain ⟨tail, htail, rfl⟩ := Finset.mem_image.mp hmem
    simp [ih htail]

theorem mem_listProd_getElem {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {Ys : List (AddSubgroup G)} {ds : List G} (hds : ds ∈ listProd Ys)
    (j : ℕ) (hj : j < Ys.length) :
    ds[j]'(by rw [mem_listProd_length hds]; exact hj) ∈ Ys[j] := by
  induction Ys generalizing ds j with
  | nil => simp at hj
  | cons Y Ys ih =>
    unfold listProd at hds
    obtain ⟨y, hy, hmem⟩ := Finset.mem_biUnion.mp hds
    obtain ⟨tail, htail, rfl⟩ := Finset.mem_image.mp hmem
    cases j with
    | zero => exact (Finset.mem_filter.mp hy).2
    | succ j' => exact ih htail j' (by simp at hj; omega)

/-- A list of the right length whose entries lie in their subgroups lies in the product of a
list of subgroups.  Together with `mem_listProd_length` and `mem_listProd_getElem` this
characterises membership. -/
theorem mem_listProd_of_mem {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {Ys : List (AddSubgroup G)} {ds : List G} (hlen : ds.length = Ys.length)
    (hmem : ∀ i (h : i < Ys.length), ds[i]'(by rw [hlen]; exact h) ∈ Ys[i]) :
    ds ∈ listProd Ys := by
  revert hlen hmem
  induction Ys generalizing ds with
  | nil =>
      rintro hlen -
      cases ds with
      | nil => simp [listProd]
      | cons y tail => simp at hlen
  | cons Y Ys ih =>
      rintro hlen hall
      cases ds with
      | nil => simp at hlen
      | cons y tail =>
          have hy : y ∈ Y := hall 0 (by simp)
          have htail : tail ∈ listProd Ys :=
            ih (by simpa using hlen) fun i hi => hall (i + 1) (by simp [hi])
          refine Finset.mem_biUnion.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩, ?_⟩
          exact Finset.mem_image.mpr ⟨tail, htail, rfl⟩

theorem listProd_weight_mul_card {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (Ys : List (AddSubgroup G)) :
    (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod * ((listProd Ys).card : ℝ) = 1 := by
  rw [card_listProd]
  induction Ys with
  | nil => simp
  | cons Z Zs ih =>
    simp only [List.map_cons, List.prod_cons]
    have hZ : (0 : ℝ) < (subgroupCard Z : ℝ) := by exact_mod_cast subgroupCard_pos Z
    calc (1 / (subgroupCard Z : ℝ) * (Zs.map (fun Y => 1 / (subgroupCard Y : ℝ))).prod) *
          ((subgroupCard Z : ℝ) * (Zs.map (fun Y => (subgroupCard Y : ℝ))).prod)
        = (1 / (subgroupCard Z : ℝ) * (subgroupCard Z : ℝ)) *
          ((Zs.map (fun Y => 1 / (subgroupCard Y : ℝ))).prod *
            (Zs.map (fun Y => (subgroupCard Y : ℝ))).prod) := by ring
      _ = 1 := by rw [one_div_mul_cancel hZ.ne', ih, mul_one]

/-- Under the uniform measure on the product of a list of subgroups, the measure of the lists
whose entry at step `j` is bad, given the earlier entries, is at most `p` when at most a
fraction `p` of each fibre is bad. -/
theorem listProd_prefix_prob_le {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (Ys : List (AddSubgroup G)) (j : ℕ) (hj : j < Ys.length)
    (Bad : List G → G → Prop) (p : ℝ)
    (hstep : ∀ pre : List G, pre.length = j →
      (((Finset.univ.filter (· ∈ Ys[j])).filter (fun y => Bad pre y)).card : ℝ) ≤
        p * (subgroupCard (Ys[j]) : ℝ)) :
    (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
      (((listProd Ys).filter (fun ds => ∃ h : j < ds.length, Bad (ds.take j) ds[j])).card : ℝ) ≤ p := by
  have hprod_pos : ∀ Zs : List (AddSubgroup G),
      (Zs.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod * ((listProd Zs).card : ℝ) = 1 :=
    listProd_weight_mul_card
  induction Ys generalizing j Bad with
  | nil => simp at hj
  | cons Y Ys ih =>
    have hYpos : (0 : ℝ) < (subgroupCard Y : ℝ) := by exact_mod_cast subgroupCard_pos Y
    have hcard_as_sum : (((listProd (Y :: Ys)).filter
        (fun ds => ∃ h : j < ds.length, Bad (ds.take j) ds[j])).card : ℝ) =
        ∑ ds ∈ listProd (Y :: Ys),
          if ∃ h : j < ds.length, Bad (ds.take j) ds[j] then (1 : ℝ) else 0 := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hcard_as_sum, sum_listProd_cons]
    simp only [List.map_cons, List.prod_cons]
    cases j with
    | zero =>
      have hrew : ∀ (y : G) (tail : List G),
          (if ∃ h : 0 < (y :: tail).length, Bad ((y :: tail).take 0) (y :: tail)[0] then (1 : ℝ) else 0) =
            if Bad [] y then 1 else 0 := fun y tail => by
        by_cases h : Bad [] y
        · rw [ite_eq_left ⟨Nat.zero_lt_succ _, h⟩, ite_eq_left h]
        · rw [ite_eq_right (fun ⟨_, h'⟩ => h h'), ite_eq_right h]
      simp_rw [hrew, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      rw [mul_comm ((listProd Ys).card : ℝ)]
      have hsum_y : (∑ y ∈ Finset.univ.filter (· ∈ Y), if Bad [] y then (1 : ℝ) else 0) =
          (((Finset.univ.filter (· ∈ Y)).filter (fun y => Bad [] y)).card : ℝ) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hsum_y]
      have hst := hstep [] rfl
      simp only [List.getElem_cons_zero] at hst
      calc (1 / (subgroupCard Y : ℝ) * (Ys.map (fun Z => 1 / (subgroupCard Z : ℝ))).prod) *
            ((((Finset.univ.filter (· ∈ Y)).filter (fun y => Bad [] y)).card : ℝ) *
              ((listProd Ys).card : ℝ))
          = (1 / (subgroupCard Y : ℝ)) *
            (((Finset.univ.filter (· ∈ Y)).filter (fun y => Bad [] y)).card : ℝ) *
            ((Ys.map (fun Z => 1 / (subgroupCard Z : ℝ))).prod * ((listProd Ys).card : ℝ)) := by ring
        _ = (1 / (subgroupCard Y : ℝ)) *
            (((Finset.univ.filter (· ∈ Y)).filter (fun y => Bad [] y)).card : ℝ) := by
            rw [hprod_pos Ys, mul_one]
        _ ≤ (1 / (subgroupCard Y : ℝ)) * (p * (subgroupCard Y : ℝ)) :=
            mul_le_mul_of_nonneg_left hst (by positivity)
        _ = p := by field_simp [hYpos.ne']
    | succ j' =>
      have hj' : j' < Ys.length := by simp at hj; omega
      have hinner : ∀ y ∈ Finset.univ.filter (· ∈ Y),
          (Ys.map (fun Z => (1 : ℝ) / (subgroupCard Z : ℝ))).prod *
            (∑ tail ∈ listProd Ys,
              if ∃ h : j' + 1 < (y :: tail).length, Bad ((y :: tail).take (j' + 1)) (y :: tail)[j' + 1]
              then (1 : ℝ) else 0) ≤ p := by
        intro y _
        have heq : (∑ tail ∈ listProd Ys,
            if ∃ h : j' + 1 < (y :: tail).length, Bad ((y :: tail).take (j' + 1)) (y :: tail)[j' + 1]
            then (1 : ℝ) else 0) =
            (((listProd Ys).filter (fun tail => ∃ h : j' < tail.length,
              Bad (y :: tail.take j') tail[j'])).card : ℝ) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
          congr 2; ext tail; simp
        rw [heq]
        exact ih j' hj' (fun pre z => Bad (y :: pre) z) (fun pre hpre => by
          simpa using hstep (y :: pre) (by simp [hpre]))
      have hcardY : ((Finset.univ.filter (· ∈ Y)).card : ℝ) = (subgroupCard Y : ℝ) := rfl
      calc (1 / (subgroupCard Y : ℝ) * (Ys.map (fun Z => (1 : ℝ) / (subgroupCard Z : ℝ))).prod) *
            ∑ y ∈ Finset.univ.filter (· ∈ Y), ∑ tail ∈ listProd Ys,
              (if ∃ h : j' + 1 < (y :: tail).length, Bad ((y :: tail).take (j' + 1)) (y :: tail)[j' + 1]
              then (1 : ℝ) else 0)
          = (1 / (subgroupCard Y : ℝ)) * ∑ y ∈ Finset.univ.filter (· ∈ Y),
              (Ys.map (fun Z => (1 : ℝ) / (subgroupCard Z : ℝ))).prod *
                ∑ tail ∈ listProd Ys,
                  (if ∃ h : j' + 1 < (y :: tail).length, Bad ((y :: tail).take (j' + 1)) (y :: tail)[j' + 1]
                  then (1 : ℝ) else 0) := by rw [mul_assoc, Finset.mul_sum]
        _ ≤ (1 / (subgroupCard Y : ℝ)) * ∑ _y ∈ Finset.univ.filter (· ∈ Y), p :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hinner) (by positivity)
        _ = (1 / (subgroupCard Y : ℝ)) * ((subgroupCard Y : ℝ) * p) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcardY]
        _ = p := by field_simp [hYpos.ne']

/-- Union bound under the uniform measure on the product of a list of subgroups: a bad event
covered by step events at bounded fractions of the fibres has measure at most the sum of the
fractions. -/
theorem listProd_union_prob_le {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {α : Type*} [DecidableEq α] (Ys : List (AddSubgroup G)) (S : Finset α)
    (FullBad : List G → Prop) (StepBad : α → List G → G → Prop) (bound : α → Fin Ys.length → ℝ)
    (hpt : ∀ ds ∈ listProd Ys, (if FullBad ds then (1 : ℝ) else 0) ≤
      ∑ P ∈ S, ∑ j : Fin Ys.length,
        if ∃ h : j.1 < ds.length, StepBad P (ds.take j.1) ds[j.1] then (1 : ℝ) else 0)
    (hstep : ∀ P ∈ S, ∀ j : Fin Ys.length, ∀ pre : List G, pre.length = j.1 →
      (((Finset.univ.filter (· ∈ Ys[j.1])).filter (fun y => StepBad P pre y)).card : ℝ) ≤
        bound P j * (subgroupCard (Ys[j.1]) : ℝ)) :
    (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
      (∑ ds ∈ listProd Ys, if FullBad ds then (1 : ℝ) else 0) ≤
      ∑ P ∈ S, ∑ j : Fin Ys.length, bound P j := by
  have hprod_nn : 0 ≤ (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod :=
    List.prod_nonneg (fun _ hx => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; positivity)
  have hunion : (∑ ds ∈ listProd Ys, if FullBad ds then (1 : ℝ) else 0) ≤
      ∑ P ∈ S, ∑ j : Fin Ys.length,
        (((listProd Ys).filter (fun ds => ∃ h : j.1 < ds.length, StepBad P (ds.take j.1) ds[j.1])).card : ℝ) := by
    calc _ ≤ ∑ ds ∈ listProd Ys, ∑ P ∈ S, ∑ j : Fin Ys.length,
            if ∃ h : j.1 < ds.length, StepBad P (ds.take j.1) ds[j.1] then (1 : ℝ) else 0 :=
          Finset.sum_le_sum hpt
      _ = ∑ P ∈ S, ∑ j : Fin Ys.length, ∑ ds ∈ listProd Ys,
            if ∃ h : j.1 < ds.length, StepBad P (ds.take j.1) ds[j.1] then (1 : ℝ) else 0 := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = _ := Finset.sum_congr rfl (fun P _ => Finset.sum_congr rfl (fun j _ => by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]))
  calc _ ≤ (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
          ∑ P ∈ S, ∑ j : Fin Ys.length,
            (((listProd Ys).filter (fun ds => ∃ h : j.1 < ds.length, StepBad P (ds.take j.1) ds[j.1])).card : ℝ) :=
        mul_le_mul_of_nonneg_left hunion hprod_nn
    _ = ∑ P ∈ S, ∑ j : Fin Ys.length,
          (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
            (((listProd Ys).filter (fun ds => ∃ h : j.1 < ds.length, StepBad P (ds.take j.1) ds[j.1])).card : ℝ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => Finset.mul_sum _ _ _)
    _ ≤ ∑ P ∈ S, ∑ j : Fin Ys.length, bound P j :=
        Finset.sum_le_sum (fun P hP => Finset.sum_le_sum (fun j _ =>
          listProd_prefix_prob_le Ys j.1 j.2 (StepBad P) (bound P j) (hstep P hP j)))

/-- The power-mean inequality for the powers `2 ^ k`.  This is the case `n + 1 = 2 ^ k` of
`pow_sum_le_card_mul_sum_pow`. -/
private theorem avg_pow_two_pow_le {ι : Type*} (S : Finset ι) (hS : S.Nonempty) (a : ι → ℝ)
    (ha : ∀ i ∈ S, 0 ≤ a i) (k : ℕ) :
    ((∑ i ∈ S, a i) / (S.card : ℝ)) ^ (2 ^ k) ≤ (∑ i ∈ S, a i ^ (2 ^ k)) / (S.card : ℝ) := by
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  have hsucc : 2 ^ k - 1 + 1 = 2 ^ k := Nat.sub_add_cancel (Nat.two_pow_pos k)
  have h := pow_sum_le_card_mul_sum_pow (s := S) (f := a) ha (2 ^ k - 1)
  rw [hsucc] at h
  have hcard : (S.card : ℝ) ^ (2 ^ k) = (S.card : ℝ) ^ (2 ^ k - 1) * (S.card : ℝ) := by
    conv_lhs => rw [← hsucc]
    exact pow_succ _ _
  rw [div_pow, div_le_div_iff₀ (by positivity) hSpos]
  calc (∑ i ∈ S, a i) ^ (2 ^ k) * (S.card : ℝ)
      ≤ ((S.card : ℝ) ^ (2 ^ k - 1) * ∑ i ∈ S, a i ^ (2 ^ k)) * (S.card : ℝ) :=
        mul_le_mul_of_nonneg_right h hSpos.le
    _ = (∑ i ∈ S, a i ^ (2 ^ k)) * (S.card : ℝ) ^ (2 ^ k) := by
        rw [hcard]
        ring

/-- Weighted Cauchy-Schwarz along a subgroup (one step): if `g` is bounded by `1` and invariant
under `Y`, the square of the mean of `g * f` is at most `1 / |Y|` times the sum over `Y` of the
means of the multiplicative shifts `f x * f (x + δ)`. -/
theorem weightedSubgroupCS_step {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (Y : AddSubgroup G) (g f : G → ℝ)
    (hg_abs : ∀ x, |g x| ≤ 1) (hg_inv : ∀ x (y : G), y ∈ Y → g (x + y) = g x) :
    |(∑ x : G, g x * f x) / (Fintype.card G : ℝ)| ^ 2 ≤
      (1 / (subgroupCard Y : ℝ)) *
        ∑ δ ∈ Finset.univ.filter (· ∈ Y),
          |(∑ x : G, deltaOneR δ f x) / (Fintype.card G : ℝ)| := by
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := by
    have : Nonempty G := ⟨0⟩; exact_mod_cast Fintype.card_pos (α := G)
  have hYpos : (0 : ℝ) < (subgroupCard Y : ℝ) := by exact_mod_cast subgroupCard_pos Y
  set S : ℝ := ∑ x : G, g x * f x with hS
  have hshift : ∀ y : Y, S = ∑ x : G, g x * f (x + y.1) := fun y => by
    dsimp only [S]
    refine (Fintype.sum_equiv (Equiv.addRight y.1) _ _ (fun x => ?_)).symm
    change g x * f (x + y.1) = g (x + y.1) * f (x + y.1)
    rw [hg_inv x y.1 y.2]
  have havg : (subgroupCard Y : ℝ) * S = ∑ x : G, g x * ∑ y : Y, f (x + y.1) := by
    calc (subgroupCard Y : ℝ) * S = ∑ _y : Y, S := by rw [subgroupCard_eq_fintype_card]; simp
      _ = ∑ y : Y, ∑ x : G, g x * f (x + y.1) := Finset.sum_congr rfl (fun y _ => hshift y)
      _ = ∑ x : G, ∑ y : Y, g x * f (x + y.1) := Finset.sum_comm
      _ = ∑ x : G, g x * ∑ y : Y, f (x + y.1) :=
          Finset.sum_congr rfl (fun x _ => (Finset.mul_sum _ _ _).symm)
  have hCS : ((subgroupCard Y : ℝ) * S) ^ 2 ≤
      (Fintype.card G : ℝ) * ∑ x : G, (∑ y : Y, f (x + y.1)) ^ 2 := by
    rw [havg]
    have hcs : (∑ x : G, g x * ∑ y : Y, f (x + y.1)) ^ 2 ≤
        (Fintype.card G : ℝ) * ∑ x : G, (g x * ∑ y : Y, f (x + y.1)) ^ 2 := by
      have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset G) (fun _ => (1 : ℝ))
        (fun x => g x * ∑ y : Y, f (x + y.1))
      simpa [Finset.card_univ] using this
    refine hcs.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun x _ => ?_)) hGpos.le)
    rw [mul_pow]
    have hg2 : g x ^ 2 ≤ 1 := by
      have := hg_abs x; rw [← sq_abs]; nlinarith [abs_nonneg (g x)]
    exact (mul_le_mul_of_nonneg_right hg2 (sq_nonneg _)).trans_eq (one_mul _)
  have hexpand : (∑ x : G, (∑ y : Y, f (x + y.1)) ^ 2) =
      (subgroupCard Y : ℝ) * ∑ δ : Y, ∑ x : G, deltaOneR δ.1 f x := by
    have hsq : ∀ x : G, (∑ y : Y, f (x + y.1)) ^ 2 =
        ∑ y₁ : Y, ∑ y₂ : Y, f (x + y₁.1) * f (x + y₂.1) := fun x => by
      rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl (fun _ _ => Finset.mul_sum _ _ _)
    simp_rw [hsq]; rw [Finset.sum_comm]
    have hinner : ∀ y₁ : Y,
        (∑ x : G, ∑ y₂ : Y, f (x + y₁.1) * f (x + y₂.1)) =
          ∑ δ : Y, ∑ x : G, deltaOneR δ.1 f x := fun y₁ => by
      rw [Finset.sum_comm]
      refine Fintype.sum_equiv (Equiv.subRight y₁) _ _ (fun y₂ => ?_)
      refine Fintype.sum_equiv (Equiv.addRight y₁.1) _ _ (fun x => ?_)
      change f (x + y₁.1) * f (x + y₂.1) = f (x + y₁.1) * f (x + y₁.1 + (y₂.1 - y₁.1))
      congr 2; abel
    simp_rw [hinner]; rw [subgroupCard_eq_fintype_card]; simp
  have hY_sum_eq : (∑ δ : Y, |(∑ x : G, deltaOneR δ.1 f x) / (Fintype.card G : ℝ)|) =
      ∑ δ ∈ Finset.univ.filter (· ∈ Y), |(∑ x : G, deltaOneR δ f x) / (Fintype.card G : ℝ)| :=
    (Finset.sum_subtype (Finset.univ.filter (· ∈ Y)) (fun _ => by simp)
      (fun δ => |(∑ x : G, deltaOneR δ f x) / (Fintype.card G : ℝ)|)).symm
  rw [sq_abs, div_pow, ← hY_sum_eq]
  have hcomb : (subgroupCard Y : ℝ) ^ 2 * S ^ 2 ≤
      (Fintype.card G : ℝ) * ((subgroupCard Y : ℝ) *
        ∑ δ : Y, |∑ x : G, deltaOneR δ.1 f x|) := by
    calc (subgroupCard Y : ℝ) ^ 2 * S ^ 2 = ((subgroupCard Y : ℝ) * S) ^ 2 := by ring
      _ ≤ (Fintype.card G : ℝ) * ((subgroupCard Y : ℝ) * ∑ δ : Y, ∑ x : G, deltaOneR δ.1 f x) := by
          rw [← hexpand]; exact hCS
      _ ≤ (Fintype.card G : ℝ) * ((subgroupCard Y : ℝ) * ∑ δ : Y, |∑ x : G, deltaOneR δ.1 f x|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum (fun _ _ => le_abs_self _)) hYpos.le) hGpos.le
  have hdiv : S ^ 2 / (Fintype.card G : ℝ) ^ 2 ≤
      (1 / (subgroupCard Y : ℝ)) *
        ((∑ δ : Y, |∑ x : G, deltaOneR δ.1 f x|) / (Fintype.card G : ℝ)) := by
    rw [one_div, ← div_eq_inv_mul, div_div, div_le_div_iff₀ (pow_pos hGpos 2) (mul_pos hGpos hYpos)]
    nlinarith [hcomb, hYpos, sq_nonneg (Fintype.card G : ℝ)]
  refine hdiv.trans_eq ?_
  congr 1; rw [Finset.sum_div]
  refine Finset.sum_congr rfl (fun δ _ => by rw [abs_div, abs_of_pos hGpos])

/-- Iterated Cauchy-Schwarz along a list of subgroups: the `2 ^ length`-th power of the mean of
`f` is at most the product of the reciprocal orders times the sum over the product of the
subgroups of the means of the iterated multiplicative shifts. -/
theorem iteratedSubgroupCS {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (Ys : List (AddSubgroup G)) (f : G → ℝ) :
    |(∑ x : G, f x) / (Fintype.card G : ℝ)| ^ (2 ^ Ys.length) ≤
      (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
        ∑ δ ∈ listProd Ys, |(∑ x : G, deltaListR δ f x) / (Fintype.card G : ℝ)| := by
  induction Ys generalizing f with
  | nil => simp [listProd, deltaListR]
  | cons Y Ys ih =>
    simp only [List.length_cons, List.map_cons, List.prod_cons]
    have hstep : |(∑ x : G, f x) / (Fintype.card G : ℝ)| ^ 2 ≤
        (1 / (subgroupCard Y : ℝ)) *
          ∑ y ∈ Finset.univ.filter (· ∈ Y),
            |(∑ x : G, deltaOneR y f x) / (Fintype.card G : ℝ)| := by
      simpa using weightedSubgroupCS_step Y (fun _ => 1) f (fun _ => by simp) (fun _ _ _ => rfl)
    set FY : Finset G := Finset.univ.filter (· ∈ Y) with hFY
    have hFY_card : (FY.card : ℝ) = (subgroupCard Y : ℝ) := rfl
    have hFY_ne : FY.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, Y.zero_mem⟩⟩
    have hstep' : |(∑ x : G, f x) / (Fintype.card G : ℝ)| ^ 2 ≤
        (∑ y ∈ FY, |(∑ x : G, deltaOneR y f x) / (Fintype.card G : ℝ)|) / (FY.card : ℝ) := by
      rw [← hFY_card, one_div, inv_mul_eq_div] at hstep; exact hstep
    rw [pow_succ', pow_mul]
    calc (|(∑ x : G, f x) / (Fintype.card G : ℝ)| ^ 2) ^ (2 ^ Ys.length)
        ≤ ((∑ y ∈ FY, |(∑ x : G, deltaOneR y f x) / (Fintype.card G : ℝ)|) /
            (FY.card : ℝ)) ^ (2 ^ Ys.length) :=
          pow_le_pow_left₀ (sq_nonneg _) hstep' _
      _ ≤ (∑ y ∈ FY, |(∑ x : G, deltaOneR y f x) / (Fintype.card G : ℝ)| ^ (2 ^ Ys.length)) /
            (FY.card : ℝ) :=
          avg_pow_two_pow_le FY hFY_ne _ (fun _ _ => abs_nonneg _) Ys.length
      _ ≤ (∑ y ∈ FY, (Ys.map (fun Z => (1 : ℝ) / (subgroupCard Z : ℝ))).prod *
            ∑ δ ∈ listProd Ys, |(∑ x : G, deltaListR δ (deltaOneR y f) x) / (Fintype.card G : ℝ)|) /
            (FY.card : ℝ) := by
          refine div_le_div_of_nonneg_right (Finset.sum_le_sum (fun y _ => ih (deltaOneR y f)))
            (Nat.cast_nonneg _)
      _ = (1 / (subgroupCard Y : ℝ)) * (Ys.map (fun Z => (1 : ℝ) / (subgroupCard Z : ℝ))).prod *
            ∑ δ ∈ listProd (Y :: Ys), |(∑ x : G, deltaListR δ f x) / (Fintype.card G : ℝ)| := by
          rw [← Finset.mul_sum, hFY_card, sum_listProd_cons]; simp only [deltaListR]; ring

/-- Weighted iterated Cauchy-Schwarz along a list of subgroups: the first subgroup carries the
bounded `Y`-invariant weight `g`, the remaining ones are applied as in
`iteratedSubgroupCS`. -/
theorem weightedIteratedSubgroupCS {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (Y₀ : AddSubgroup G) (Ys : List (AddSubgroup G)) (g f : G → ℝ)
    (hg_abs : ∀ x, |g x| ≤ 1) (hg_inv : ∀ x (y : G), y ∈ Y₀ → g (x + y) = g x) :
    |(∑ x : G, g x * f x) / (Fintype.card G : ℝ)| ^ (2 ^ (Ys.length + 1)) ≤
      ((Y₀ :: Ys).map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
        ∑ δ ∈ listProd (Y₀ :: Ys), |(∑ x : G, deltaListR δ f x) / (Fintype.card G : ℝ)| := by
  have hstep := weightedSubgroupCS_step Y₀ g f hg_abs hg_inv
  set FY : Finset G := Finset.univ.filter (· ∈ Y₀) with hFY
  have hFY_card : (FY.card : ℝ) = (subgroupCard Y₀ : ℝ) := rfl
  have hFY_ne : FY.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, Y₀.zero_mem⟩⟩
  have hstep' : |(∑ x : G, g x * f x) / (Fintype.card G : ℝ)| ^ 2 ≤
      (∑ y ∈ FY, |(∑ x : G, deltaOneR y f x) / (Fintype.card G : ℝ)|) / (FY.card : ℝ) := by
    rw [← hFY_card, one_div, inv_mul_eq_div] at hstep; exact hstep
  rw [pow_succ', pow_mul]
  calc (|(∑ x : G, g x * f x) / (Fintype.card G : ℝ)| ^ 2) ^ (2 ^ Ys.length)
      ≤ ((∑ y ∈ FY, |(∑ x : G, deltaOneR y f x) / (Fintype.card G : ℝ)|) /
          (FY.card : ℝ)) ^ (2 ^ Ys.length) := pow_le_pow_left₀ (sq_nonneg _) hstep' _
    _ ≤ (∑ y ∈ FY, |(∑ x : G, deltaOneR y f x) / (Fintype.card G : ℝ)| ^ (2 ^ Ys.length)) /
          (FY.card : ℝ) := avg_pow_two_pow_le FY hFY_ne _ (fun _ _ => abs_nonneg _) Ys.length
    _ ≤ (∑ y ∈ FY, (Ys.map (fun Z => (1 : ℝ) / (subgroupCard Z : ℝ))).prod *
          ∑ δ ∈ listProd Ys, |(∑ x : G, deltaListR δ (deltaOneR y f) x) / (Fintype.card G : ℝ)|) /
          (FY.card : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum (fun y _ => iteratedSubgroupCS Ys (deltaOneR y f)))
          (Nat.cast_nonneg _)
    _ = ((Y₀ :: Ys).map (fun Z => (1 : ℝ) / (subgroupCard Z : ℝ))).prod *
          ∑ δ ∈ listProd (Y₀ :: Ys), |(∑ x : G, deltaListR δ f x) / (Fintype.card G : ℝ)| := by
        rw [← Finset.mul_sum, hFY_card, sum_listProd_cons]; simp only [List.map_cons, List.prod_cons, deltaListR]; ring

end GoldbachCircleToolkit.SubgroupListProduct
