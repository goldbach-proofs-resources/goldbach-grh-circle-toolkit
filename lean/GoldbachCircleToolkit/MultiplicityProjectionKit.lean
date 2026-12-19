import Mathlib

/-!
# Multiaffine vanishing and weighted projections

A finite family of squarefree monomials is represented by its index sets.
The mixed partial on a fixed set of coordinates is required to be nonzero.
Vanishing of the lower partials gives a common decoding rule. On arbitrary
finite samples, each prescribed set of successful coordinates then costs
at most one maximal weight per projection fiber.

See `mixedMoment_le`, `mixedTail_le` and `simultaneous_decode`.
The combinatorial counting result `hitMoment_le` also works without polynomials.

Copyright (c) 2026 ZanyDReam, Apache-2.0. OpenAI Codex assisted.
-/

namespace GoldbachCircleToolkit.MultiplicityProjection

open Finset

variable {ι K : Type*} [DecidableEq ι] [Field K]
variable (S : Finset (Finset ι)) (c : Finset ι → K)

/-- The squarefree mixed partial indexed by E, evaluated at x. -/
def mixed (E : Finset ι) (x : ι → K) : K :=
  ∑ I ∈ S, if E ⊆ I then c I * ∏ j ∈ I \ E, x j else 0

/-- The constant term in coordinate i of the partial with i omitted. -/
def intercept (E : Finset ι) (i : ι) (x : ι → K) : K :=
  mixed S c (E.erase i) (Function.update x i 0)

theorem mixed_congr {E : Finset ι} {x y : ι → K} (h : ∀ j ∉ E, x j = y j) :
    mixed S c E x = mixed S c E y := by
  unfold mixed
  refine sum_congr rfl fun I _ => ?_
  have he : (∏ j ∈ I \ E, x j) = ∏ j ∈ I \ E, y j :=
    prod_congr rfl fun j hj => h j (mem_sdiff.mp hj).2
  rw [he]

theorem intercept_congr {E : Finset ι} (i : ι) {x y : ι → K}
    (h : ∀ j ∉ E, x j = y j) :
    intercept S c E i x = intercept S c E i y := by
  apply mixed_congr
  intro j hj
  by_cases e : j = i
  · simp [e]
  · rw [Function.update_of_ne e, Function.update_of_ne e]
    exact h j (fun hj' => hj (mem_erase.mpr ⟨e, hj'⟩))

theorem mixed_split {E : Finset ι} {i : ι} (hi : i ∈ E) (x : ι → K) :
    mixed S c (E.erase i) x = x i * mixed S c E x + intercept S c E i x := by
  unfold intercept mixed
  rw [Finset.mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun I _ => ?_
  by_cases hI : i ∈ I
  · simp only [erase_subset_iff_of_mem hI]
    by_cases hE : E ⊆ I
    · have hm : i ∈ I \ E.erase i := mem_sdiff.mpr ⟨hI, notMem_erase _ _⟩
      have hz : (∏ j ∈ I \ E.erase i, Function.update x i (0 : K) j) = 0 :=
        prod_eq_zero hm (Function.update_self ..)
      have he : (I \ E.erase i).erase i = I \ E := by
        rw [← sdiff_insert, insert_erase hi]
      simp only [ite_eq_left hE, hz, mul_zero, add_zero]
      rw [← mul_prod_erase _ x hm, he, mul_left_comm]
    · simp [hE]
  · have hE : ¬E ⊆ I := fun h => hI (h hi)
    have hu : (∏ j ∈ I \ E.erase i, Function.update x i (0 : K) j) =
        ∏ j ∈ I \ E.erase i, x j := by
      refine prod_congr rfl fun j hj => Function.update_of_ne ?_ _ _
      exact fun e => hI (e ▸ (mem_sdiff.mp hj).1)
    simp [hu, hE]


/-- A maximal nonzero monomial gives a constant top partial. -/
theorem mixed_maximal {J : Finset ι} (hJ : J ∈ S)
    (hm : ∀ F ∈ S, J ⊂ F → c F = 0) (x : ι → K) :
    mixed S c J x = c J := by
  unfold mixed
  rw [sum_eq_single_of_mem J hJ]
  · simp
  · intro F hF hne
    split
    · next h => rw [hm F hF ⟨h, fun h' => hne (Subset.antisymm h' h)⟩, zero_mul]
    · rfl

/-- Two roots of the same nonconstant affine slice agree. -/
private theorem recover {E : Finset ι} {i : ι} (hi : i ∈ E) {x y : ι → K}
    (h : ∀ j ∉ E, x j = y j) (hne : mixed S c E x ≠ 0)
    (hx : mixed S c (E.erase i) x = 0)
    (hy : mixed S c (E.erase i) y = 0) : x i = y i := by
  rw [mixed_split S c hi] at hx hy
  rw [← mixed_congr S c h, ← intercept_congr S c i h] at hy
  exact mul_right_cancel₀ hne (add_right_cancel (hx.trans hy.symm))

/-- The prefix P has already been differentiated away. On the remaining
coordinates J a single rule works for all inputs simultaneously. -/
private def Good (P J : Finset ι) (H : (ι → K) → Finset ι) : Prop :=
  (∀ x, H x ⊆ J) ∧
  (∀ x, mixed S c (P ∪ J) x ≠ 0 →
    ∃ E ⊆ J, E.card ≤ (H x).card ∧ mixed S c (P ∪ E) x ≠ 0) ∧
  (∀ x y, mixed S c (P ∪ J) x ≠ 0 → mixed S c (P ∪ J) y ≠ 0 →
    (∀ j ∉ P, x j ≠ y j → j ∈ H x ∧ j ∈ H y) → ∀ j ∉ P, x j = y j)

private theorem exists_good (P J : Finset ι) (hd : Disjoint P J) :
    ∃ H, Good S c P J H := by
  classical
  induction J using Finset.induction_on generalizing P with
  | empty =>
    refine ⟨fun _ => ∅, fun _ => Subset.rfl, fun _ hx => ⟨∅, Subset.rfl, le_rfl, hx⟩,
      fun x y _ _ h j hj => ?_⟩
    by_contra he
    exact notMem_empty _ (h j hj he).1
  | @insert i J hi ih =>
    have hip : i ∉ P := fun h => disjoint_left.mp hd h (mem_insert_self ..)
    obtain ⟨H, hs, hw, hu⟩ := ih (insert i P)
      (disjoint_insert_left.mpr ⟨hi, hd.mono_right (subset_insert ..)⟩)
    let hit (x : ι → K) := ∀ F : Finset ι, F ⊆ J → F.card ≤ (H x).card →
      mixed S c (P ∪ F) x = 0
    let G (x : ι → K) := if hit x then insert i (H x) else H x
    have hp : P ∪ insert i J = insert i P ∪ J := by ext; simp
    have sub (x) : H x ⊆ G x := by
      unfold G
      split
      · exact subset_insert ..
      · exact Subset.rfl
    refine ⟨G, ?_, ?_, ?_⟩
    · intro x
      unfold G
      split
      · exact insert_subset_insert i (hs x)
      · exact (hs x).trans (subset_insert ..)
    · intro x hx
      rw [hp] at hx
      by_cases ht : hit x
      · obtain ⟨E, he, hc, hn⟩ := hw x hx
        refine ⟨insert i E, insert_subset_insert i he, ?_, ?_⟩
        · unfold G
          rw [ite_eq_left ht, card_insert_of_notMem (fun h => hi (he h)),
            card_insert_of_notMem (fun h => hi (hs x h))]
          exact Nat.add_le_add_right hc 1
        · rwa [union_insert, ← insert_union]
      · unfold hit at ht
        push Not at ht
        obtain ⟨F, hf, hc, hn⟩ := ht
        exact ⟨F, hf.trans (subset_insert ..), hc.trans (card_le_card (sub x)), hn⟩
    · intro x y hx hy h
      rw [hp] at hx hy
      have away (z) (j) (hj : j ≠ i) (hz : j ∈ G z) : j ∈ H z := by
        unfold G at hz
        split at hz
        · exact (mem_insert.mp hz).resolve_left hj
        · exact hz
      have he := hu x y hx hy (by
        intro j hj hn
        simp only [mem_insert, not_or] at hj
        obtain ⟨a,b⟩ := h j hj.2 hn
        exact ⟨away x j hj.1 a, away y j hj.1 b⟩)
      intro j hj
      by_cases hij : j = i
      · subst j
        by_contra hn
        obtain ⟨a,b⟩ := h i hip hn
        have isHit (z) (hz : i ∈ G z) : hit z := by
          by_contra ht
          unfold G at hz
          rw [ite_eq_right ht] at hz
          exact hi (hs z hz)
        have aux (u v : ι → K) (huv : ∀ t ∉ insert i P, u t = v t)
            (hu' : mixed S c (insert i P ∪ J) u ≠ 0)
            (ha : i ∈ G u) (hb : i ∈ G v) (hle : (H u).card ≤ (H v).card) :
            u i = v i := by
          obtain ⟨E, hE, hc, hE'⟩ := hw u hu'
          have her : (insert i P ∪ E).erase i = P ∪ E := by
            rw [insert_union, erase_insert (by simp [hip, show i ∉ E from fun h => hi (hE h)])]
          apply recover S c (E := insert i P ∪ E) (mem_union_left _ (mem_insert_self ..))
            (fun t ht => huv t (fun h' => ht (mem_union_left _ h'))) hE'
          · rw [her]
            exact isHit u ha E hE hc
          · rw [her]
            exact isHit v hb E hE (hc.trans hle)
        rcases le_total (H x).card (H y).card with hle | hle
        · exact hn (aux x y he hx a b hle)
        · exact hn (aux y x (fun t ht => (he t ht).symm) hy b a hle).symm
      · exact he j (by simp [hij, hj])



/-- A fixed choice of decodable positions, uniform over all input points. -/
noncomputable def hits (J : Finset ι) : (ι → K) → Finset ι :=
  Classical.choose (exists_good S c ∅ J (by simp))

private theorem hits_good (J : Finset ι) : Good S c ∅ J (hits S c J) :=
  Classical.choose_spec (exists_good S c ∅ J (by simp))

theorem hits_subset (J : Finset ι) (x : ι → K) : hits S c J x ⊆ J :=
  (hits_good S c J).1 x

theorem le_card_hits {J : Finset ι} {x : ι → K} {k : ℕ}
    (h : mixed S c J x ≠ 0)
    (van : ∀ F : Finset ι, F ⊆ J → F.card < k → mixed S c F x = 0) :
    k ≤ (hits S c J x).card := by
  obtain ⟨E, he, hc, hn⟩ := (hits_good S c J).2.1 x (by simpa using h)
  rw [empty_union] at hn
  exact (le_of_not_gt (fun ht => hn (van E he ht))).trans hc

/-- Deleting any common subset of the chosen positions preserves injectivity. -/
theorem hits_injective {J I : Finset ι} {x y : ι → K}
    (hx : mixed S c J x ≠ 0) (hy : mixed S c J y ≠ 0)
    (hi : I ⊆ hits S c J x) (hj : I ⊆ hits S c J y)
    (h : ∀ j ∉ I, x j = y j) : x = y := by
  funext j
  refine (hits_good S c J).2.2 x y (by simpa using hx) (by simpa using hy) ?_ j
    (notMem_empty _)
  intro t _ hn
  have ht : t ∈ I := Classical.byContradiction fun he => hn (h t he)
  exact ⟨hi ht, hj ht⟩

/-- A minimal nonzero partial inside J gives a (possibly larger) set
whose coordinates can all be recovered with one common denominator. -/
theorem simultaneous_decode {J : Finset ι} {x : ι → K} {k : ℕ}
    (h : mixed S c J x ≠ 0)
    (van : ∀ F : Finset ι, F ⊆ J → F.card < k → mixed S c F x = 0) :
    ∃ E ⊆ J, k ≤ E.card ∧
      ∀ y : ι → K, (∀ j ∉ E, x j = y j) →
        mixed S c E y ≠ 0 ∧ ∀ i ∈ E, x i = -intercept S c E i y / mixed S c E y := by
  classical
  let T := J.powerset.filter (fun E => mixed S c E x ≠ 0)
  obtain ⟨E, he, hm⟩ := T.exists_min_image Finset.card
    ⟨J, mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, h⟩⟩
  obtain ⟨hs, hn⟩ := mem_filter.mp he
  have hE := mem_powerset.mp hs
  refine ⟨E, hE, le_of_not_gt (fun ht => hn (van E hE ht)), ?_⟩
  intro y hy
  rw [← mixed_congr S c hy]
  refine ⟨hn, fun i hi => ?_⟩
  rw [← intercept_congr S c i hy, eq_div_iff hn]
  apply eq_neg_of_add_eq_zero_left
  rw [← mixed_split S c hi]
  by_contra hv
  exact (card_erase_lt_of_mem hi).not_ge (hm _ (mem_filter.mpr
    ⟨mem_powerset.mpr ((erase_subset i E).trans hE), hv⟩))

end GoldbachCircleToolkit.MultiplicityProjection

namespace GoldbachCircleToolkit.MultiplicityProjection

open Finset

noncomputable section

variable {ι K : Type*} [DecidableEq ι]

/-- Delete the coordinates in `I`. -/
def outside (I : Finset ι) (x : ι → K) : {i // i ∉ I} → K := fun i => x i

variable [DecidableEq K] [Fintype ι]

/-- The largest sample weight above a specified projection, with zero for an empty fiber. -/
def fiberWeight (X : Finset (ι → K)) (w : (ι → K) → ℝ) (I : Finset ι)
    (y : {i // i ∉ I} → K) : ℝ :=
  if h : (X.filter fun x => outside I x = y).Nonempty then
    (X.filter fun x => outside I x = y).sup' h w
  else 0

/-- Sum of fiber maxima over the distinct projections of the sample. -/
def projectionMass (X : Finset (ι → K)) (w : (ι → K) → ℝ) (I : Finset ι) : ℝ :=
  ∑ y ∈ X.image (outside I), fiberWeight X w I y

theorem le_fiberWeight (X : Finset (ι → K)) (w : (ι → K) → ℝ) (I : Finset ι)
    {x : ι → K} (hx : x ∈ X) : w x ≤ fiberWeight X w I (outside I x) := by
  have h : x ∈ X.filter (fun z => outside I z = outside I x) := mem_filter.mpr ⟨hx, rfl⟩
  rw [fiberWeight, dite_eq_left (show (X.filter fun z => outside I z = outside I x).Nonempty
    from ⟨x, h⟩)]
  exact le_sup' w h

theorem projectionMass_one (X : Finset (ι → K)) (I : Finset ι) :
    projectionMass X (fun _ => 1) I = ((X.image (outside I)).card : ℝ) := by
  unfold projectionMass
  trans ∑ _ ∈ X.image (outside I), (1 : ℝ)
  · refine sum_congr rfl ?_
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    have h : (X.filter fun z => outside I z = outside I x).Nonempty :=
      ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩
    rw [fiberWeight, dite_eq_left h, sup'_const]
  · simp

/-- An injectively projected subsample contributes at most one weight per fiber. -/
theorem sum_le_projectionMass (X S : Finset (ι → K)) (w : (ι → K) → ℝ) (I : Finset ι)
    (hw : ∀ x ∈ X, 0 ≤ w x) (hs : S ⊆ X) (hi : Set.InjOn (outside I) (S : Set (ι → K))) :
    ∑ x ∈ S, w x ≤ projectionMass X w I := by
  calc
    _ ≤ ∑ x ∈ S, fiberWeight X w I (outside I x) :=
      sum_le_sum fun _ hx => le_fiberWeight X w I (hs hx)
    _ = ∑ y ∈ S.image (outside I), fiberWeight X w I y := (sum_image hi).symm
    _ ≤ projectionMass X w I := by
      refine sum_le_sum_of_subset_of_nonneg (image_mono (outside I) hs) ?_
      intro y hy _
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      exact (hw x hx).trans (le_fiberWeight X w I hx)

variable (X : Finset (ι → K)) (w : (ι → K) → ℝ) (hits : (ι → K) → Finset ι)
    (J : Finset ι) (k : ℕ) (hw : ∀ x ∈ X, 0 ≤ w x) (hsub : ∀ x ∈ X, hits x ⊆ J)
    (hinj : ∀ I : Finset ι, ∀ x ∈ X, ∀ y ∈ X, I ⊆ hits x → I ⊆ hits y →
      (∀ i, i ∉ I → x i = y i) → x = y)

include hw hsub hinj

/-- Count pairs of a sample point and a prescribed set of `k` successful predictions. -/
theorem hitMoment_le :
    ∑ x ∈ X, w x * ((hits x).card.choose k : ℝ) ≤
      ∑ I ∈ J.powersetCard k, projectionMass X w I := by
  calc
    _ = ∑ x ∈ X, ∑ I ∈ J.powersetCard k, if I ⊆ hits x then w x else 0 := by
      refine sum_congr rfl ?_
      intro x hx
      have he : (J.powersetCard k).filter (fun I => I ⊆ hits x) = (hits x).powersetCard k := by
        ext I
        simp only [mem_filter, mem_powersetCard]
        exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans (hsub x hx), h.2⟩, h.1⟩⟩
      rw [← sum_filter, he, sum_const, card_powersetCard, nsmul_eq_mul, mul_comm]
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun I _ => ?_
      rw [← sum_filter]
      refine sum_le_projectionMass X _ w I hw (filter_subset _ _) ?_
      intro x hx y hy hxy
      obtain ⟨hxX, hxI⟩ := mem_filter.mp hx
      obtain ⟨hyX, hyI⟩ := mem_filter.mp hy
      exact hinj I x hxX y hyX hxI hyI fun i hi => congrFun hxy ⟨i, hi⟩

/-- The same binomial bound holds for any pointwise lower bound on the number of hits. -/
theorem multiplicityMoment_le (ν : (ι → K) → ℕ) (hν : ∀ x ∈ X, ν x ≤ (hits x).card) :
    ∑ x ∈ X, w x * ((ν x).choose k : ℝ) ≤
      ∑ I ∈ J.powersetCard k, projectionMass X w I := by
  refine le_trans (sum_le_sum ?_) (hitMoment_le X w hits J k hw hsub hinj)
  intro x hx
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.choose_le_choose k (hν x hx))) (hw x hx)

/-- Tail bound for arbitrary nonnegative sample weights, including the case `k = 0`. -/
theorem multiplicityTail_le (ν : (ι → K) → ℕ) (hν : ∀ x ∈ X, ν x ≤ (hits x).card)
    (r : ℕ) (hkr : k ≤ r) :
    ∑ x ∈ X with r ≤ ν x, w x ≤
      (∑ I ∈ J.powersetCard k, projectionMass X w I) / (r.choose k : ℝ) := by
  apply (le_div_iff₀ (show (0 : ℝ) < r.choose k by exact_mod_cast Nat.choose_pos hkr)).mpr
  rw [sum_mul]
  refine le_trans ?_ (multiplicityMoment_le X w hits J k hw hsub hinj ν hν)
  calc
    _ ≤ ∑ x ∈ X with r ≤ ν x, w x * ((ν x).choose k : ℝ) :=
      sum_le_sum fun x hx => mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (Nat.choose_le_choose k (mem_filter.mp hx).2)) (hw x (mem_filter.mp hx).1)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x hx _ =>
      mul_nonneg (hw x hx) (Nat.cast_nonneg _)

end

end GoldbachCircleToolkit.MultiplicityProjection

namespace GoldbachCircleToolkit.MultiplicityProjection

open Finset

variable {ι K : Type*} [DecidableEq ι] [Field K] [DecidableEq K] [Fintype ι]
variable (S : Finset (Finset ι)) (c : Finset ι → K) (J : Finset ι)
    (X : Finset (ι → K)) (w : (ι → K) → ℝ) (ν : (ι → K) → ℕ)

/-- Weighted binomial moments on an arbitrary sample. The same top partial
must be nonzero throughout the sample. Only subpartials inside `J` are tested. -/
theorem mixedMoment_le (k : ℕ) (hw : ∀ x ∈ X, 0 ≤ w x)
    (ht : ∀ x ∈ X, mixed S c J x ≠ 0)
    (hv : ∀ x ∈ X, ∀ E ⊆ J, E.card < ν x → mixed S c E x = 0) :
    ∑ x ∈ X, w x * ((ν x).choose k : ℝ) ≤
      ∑ I ∈ J.powersetCard k, projectionMass X w I :=
  multiplicityMoment_le X w (hits S c J) J k hw (fun x _ => hits_subset S c J x)
    (fun _ _ hx _ hy => hits_injective S c (ht _ hx) (ht _ hy))
    ν (fun x hx => le_card_hits S c (ht x hx) (hv x hx))

/-- An inclusion-maximal nonzero support fixes the projection coordinates
before the sample is chosen. `ν` can be any certified lower bound on the order. -/
theorem mixedTail_le (k r : ℕ) (hkr : k ≤ r) (hw : ∀ x ∈ X, 0 ≤ w x)
    (hJ : J ∈ S) (hc : c J ≠ 0) (hm : ∀ F ∈ S, J ⊂ F → c F = 0)
    (hv : ∀ x ∈ X, ∀ E ⊆ J, E.card < ν x → mixed S c E x = 0) :
    ∑ x ∈ X with r ≤ ν x, w x ≤
      (∑ I ∈ J.powersetCard k, projectionMass X w I) / (r.choose k : ℝ) := by
  have ht (x : ι → K) : mixed S c J x ≠ 0 := by
    rw [mixed_maximal S c hJ hm x]
    exact hc
  exact multiplicityTail_le X w (hits S c J) J k hw (fun x _ => hits_subset S c J x)
    (fun _ x _ y _ => hits_injective S c (ht x) (ht y))
    ν (fun x hx => le_card_hits S c (ht x) (hv x hx)) r hkr

end GoldbachCircleToolkit.MultiplicityProjection
