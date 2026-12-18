/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import GoldbachCircleToolkit.MultiplicityProjectionKit

/-!
Conditional atom bounds, exact uniform laws and perturbations of multiaffine polynomials.
Use Suffix.mixed_dominated and Jet.mixed_jet with MultiplicityProjectionKit.
The finite perturbation expansion adapts the author’s earlier spectral_jet proof.
See docs/attribution.d/ProjectionPredictionKit.md for sources and scope.
-/

section
/-!
# Suffix predictions, conditional atoms and the law of multiaffine hits

Companion to MultiplicityProjectionKit (#840). We construct new predictions:
an injective projection by itself need not give a suffix predictor.
Copyright (c) 2026 ZanyDReam, Apache-2.0. OpenAI Codex assisted.
-/

open Finset
namespace GoldbachCircleToolkit.MultiplicityProjection.Suffix

noncomputable section
open scoped Classical

variable {ι K : Type*} [DecidableEq ι] [Field K]

/-- Only coordinates outside the hidden prefix may be inspected. -/
def Visible {α : Type*} (P : Finset ι) (g : (ι → K) → α) : Prop :=
  ∀ x y, (∀ j ∉ P, x j = y j) → g x = g y

/-- The head is guessed from the tail and the external coordinates.
The tail guesses cannot inspect the head. -/
inductive Decoder : Finset ι → List ι → ((ι → K) → ℕ) → Prop
  | nil (P) : Decoder P [] (fun _ => 0)
  | cons {P i l N} (hi : i ∉ P) (g : (ι → K) → K)
      (hg : Visible (insert i P) g) (tail : Decoder (insert i P) l N) :
      Decoder P (i :: l) (fun x => if x i = g x then N x + 1 else N x)

omit [Field K] in
theorem Decoder.visible {P : Finset ι} {l : List ι} {N : (ι → K) → ℕ}
    (d : Decoder P l N) : Visible P N := by
  induction d with
  | nil => exact fun _ _ _ => rfl
  | @cons P i l N hi g hg tail ih =>
    intro x y h
    have h' : ∀ j ∉ insert i P, x j = y j :=
      fun j hj => h j (fun hj' => hj (mem_insert_of_mem hj'))
    simp only [h i hi, hg x y h', ih x y h']

variable (S : Finset (Finset ι)) (c : Finset ι → K)

/-- Keep a nonzero partial as a suffix-visible witness. On a miss the
partial with the head omitted stays nonzero, on a hit differentiate it. -/
private theorem construct (l : List ι) (P : Finset ι)
    (hl : l.Nodup) (hd : ∀ i ∈ l, i ∉ P) :
    ∃ (N : (ι → K) → ℕ) (E : (ι → K) → Finset ι), Decoder P l N ∧ Visible P E ∧
      ∀ x, E x ⊆ l.toFinset ∧ (E x).card = N x ∧
        (mixed S c (P ∪ l.toFinset) x ≠ 0 → mixed S c (P ∪ E x) x ≠ 0) := by
  induction l generalizing P with
  | nil => exact ⟨_, fun _ => ∅, .nil P, fun _ _ _ => rfl, by simp⟩
  | cons i l ih =>
    obtain ⟨hi, hl'⟩ := List.nodup_cons.mp hl
    have hip := hd i (by simp)
    obtain ⟨N,E,d,he,hw⟩ := ih (insert i P) hl' (by
      intro j hj
      simp [hd j (by simp [hj]), show j ≠ i from fun eq => hi (eq ▸ hj)])
    let D := fun x => insert i P ∪ E x
    let g := fun x => -intercept S c (D x) i x / mixed S c (D x) x
    have hg : Visible (insert i P) g := by
      intro x y h
      have ha : ∀ j ∉ D x, x j = y j :=
        fun j hj => h j (fun hj' => hj (mem_union_left _ hj'))
      have heq : D y = D x := by simp [D, he x y h]
      unfold g
      rw [heq, intercept_congr S c i ha, mixed_congr S c ha]
    refine ⟨_, fun x => if x i = g x then insert i (E x) else E x,
      .cons hip g hg d, ?_, ?_⟩
    · intro x y h
      have h' : ∀ j ∉ insert i P, x j = y j :=
        fun j hj => h j (fun hj' => hj (mem_insert_of_mem hj'))
      simp only [h i hip, hg x y h', he x y h']
    intro x
    obtain ⟨hs,hc,hn⟩ := hw x
    have hne : i ∉ E x := fun h => hi (List.mem_toFinset.mp (hs h))
    rw [List.toFinset_cons, union_insert, ← insert_union]
    by_cases hit : x i = g x
    · simp only [ite_eq_left hit, card_insert_of_notMem hne, hc, union_insert, ← insert_union]
      exact ⟨insert_subset_insert i hs, trivial, hn⟩
    simp only [ite_eq_right hit]
    refine ⟨hs.trans (subset_insert ..), hc, fun htop hz => hit ?_⟩
    have heq : (D x).erase i = P ∪ E x := by
      simp [D, insert_union, hip, hne]
    apply (eq_div_iff (hn htop)).mpr
    apply eq_neg_of_add_eq_zero_left
    change x i * mixed S c (D x) x + intercept S c (D x) i x = 0
    rw [← mixed_split S c (show i ∈ D x by simp [D]), heq, hz]

/-- A prescribed order on any nonvanishing support works simultaneously
for all samples and all vanishing certificates. -/
theorem exists_decoder (l : List ι) (hl : l.Nodup) :
    ∃ N : (ι → K) → ℕ, Decoder ∅ l N ∧ ∀ x k, mixed S c l.toFinset x ≠ 0 →
      (∀ F : Finset ι, F ⊆ l.toFinset → F.card < k → mixed S c F x = 0) →
      k ≤ N x := by
  obtain ⟨N,E,d,_,hw⟩ := construct S c l ∅ hl (by simp)
  refine ⟨N,d,fun x k ht hv => ?_⟩
  obtain ⟨hs,hc,hn⟩ := hw x
  simp only [empty_union] at hn
  exact le_of_not_gt (fun h => hn ht (hv _ hs (hc.trans_lt h)))

/-- Average a test function over a single independent Bernoulli trial. -/
def step (p : ℝ) (f : ℕ → ℝ) (n : ℕ) := (1-p)*f n + p*f (n+1)

/-- Test expectation for the independent sum, defined by iterated averaging. -/
def trials (p : ι → ℝ) : List ι → (ℕ → ℝ) → ℝ
  | [], f => f 0
  | i :: l, f => trials p l (step (p i) f)

def mask (P : Finset ι) (x : ι → K) : ι → K := fun j => if j ∈ P then 0 else x j

variable (X : Finset (ι → K)) (w : (ι → K) → ℝ) (p : ι → ℝ)

def fiber (P : Finset ι) (y : ι → K) := X.filter (fun x => mask P x = y)

/-- Conditional atom bounds without division, including zero-mass fibers. -/
def Caps : Finset ι → List ι → Prop
  | _, [] => True
  | P, i :: l =>
    (∀ y a, (∑ x ∈ fiber X (insert i P) y with x i = a, w x) ≤
      p i * ∑ x ∈ fiber X (insert i P) y, w x) ∧ Caps (insert i P) l

private theorem gap {P : Finset ι} {i : ι} {g : (ι → K) → K} {N : (ι → K) → ℕ}
    (hg : Visible (insert i P) g) (hn : Visible (insert i P) N) (f : ℕ → ℝ) :
    (∑ x ∈ X, w x * step (p i) f (N x)) -
      (∑ x ∈ X, w x * f (if x i = g x then N x + 1 else N x)) =
    ∑ y ∈ X.image (mask (insert i P)),
      (p i * (∑ x ∈ fiber X (insert i P) y, w x) -
        (∑ x ∈ fiber X (insert i P) y with x i = g y, w x)) *
        (f (N y + 1) - f (N y)) := by
  have hmap : ∀ x ∈ X, mask (insert i P) x ∈ X.image (mask (insert i P)) :=
    fun _ hx => mem_image_of_mem _ hx
  rw [← sum_sub_distrib, ← sum_fiberwise_of_maps_to hmap]
  refine sum_congr rfl fun y _ => ?_
  conv_rhs => rw [sum_filter, mul_sum, ← sum_sub_distrib, sum_mul]
  refine sum_congr rfl fun x hx => ?_
  have he : ∀ j ∉ insert i P, x j = y j := by
    intro j hj
    simpa [mask, hj] using congrFun (mem_filter.mp hx).2 j
  rw [hg x y he, hn x y he]
  unfold step
  split <;> ring

/-- Arbitrary increasing real tests, with no normalization of the sample
weights. Nonnegative weights are intended, but the algebra only needs Caps. -/
theorem Decoder.dominated {P : Finset ι} {l : List ι} {N : (ι → K) → ℕ}
    (d : Decoder P l N) (hp : ∀ i ∈ l, p i ∈ Set.Icc (0 : ℝ) 1)
    (hc : Caps X w p P l) (f : ℕ → ℝ) (hf : Monotone f) :
    (∑ x ∈ X, w x * f (N x)) ≤ (∑ x ∈ X, w x) * trials p l f := by
  induction d generalizing f with
  | nil => simp [trials,sum_mul]
  | @cons P i l N hi g hg tail ih =>
    rw [Caps] at hc
    rw [trials]
    refine le_trans ?_ (ih (fun j hj => hp j (by simp [hj])) hc.2 (step (p i) f) ?_)
    · apply sub_nonneg.mp
      rw [gap X w p hg tail.visible]
      exact sum_nonneg fun y _ => mul_nonneg (sub_nonneg.mpr (hc.1 y _))
        (sub_nonneg.mpr (hf (Nat.le_succ _)))
    · obtain ⟨h0,h1⟩ := hp i (by simp)
      exact fun _ _ hab => add_le_add (mul_le_mul_of_nonneg_left (hf hab) (sub_nonneg.mpr h1))
        (mul_le_mul_of_nonneg_left (hf (Nat.succ_le_succ hab)) h0)

theorem mixed_dominated (l : List ι) (hl : l.Nodup) (ν : (ι → K) → ℕ)
    (hw : ∀ x ∈ X, 0 ≤ w x) (hp : ∀ i ∈ l, p i ∈ Set.Icc (0 : ℝ) 1)
    (hc : Caps X w p ∅ l) (ht : ∀ x ∈ X, mixed S c l.toFinset x ≠ 0)
    (hv : ∀ x ∈ X, ∀ F : Finset ι, F ⊆ l.toFinset → F.card < ν x → mixed S c F x = 0)
    (f : ℕ → ℝ) (hf : Monotone f) :
    (∑ x ∈ X, w x * f (ν x)) ≤ (∑ x ∈ X, w x) * trials p l f := by
  obtain ⟨N,d,h⟩ := exists_decoder S c l hl
  refine le_trans ?_ (d.dominated X w p hp hc f hf)
  exact sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hf (h x _ (ht x hx) (hv x hx))) (hw x hx)

/-- Mass of exactly k successes among n trials. -/
def bin (q : ℝ) (n k : ℕ) := (n.choose k : ℝ) * q ^ k * (1-q) ^ (n-k)

omit [DecidableEq ι] in
theorem trials_const (l : List ι) (q : ℝ) (f : ℕ → ℝ) :
    trials (fun _ => q) l f = ∑ k ∈ range (l.length + 1), bin q l.length k * f k := by
  induction l generalizing f with
  | nil => simp [trials,bin]
  | cons i l ih =>
    rw [trials, ih, List.length_cons]
    let n := l.length
    let a := fun k => bin q n k * ((1-q)*f k)
    let b := fun k => bin q n k * (q*f (k+1))
    let u := fun k => if k = 0 then 0 else b (k-1)
    have hs : ∀ k ∈ range (n + 1 + 1), bin q (n+1) k * f k = a k + u k := by
      intro k hk
      cases k with
      | zero => simp [a,u,bin,pow_succ]; ring
      | succ k =>
        have hk' := mem_range.mp hk
        by_cases hkn : k = n
        · subst k
          simp [a,u,b,bin,pow_succ]; ring
        have he : n - k = n - (k+1) + 1 := by omega
        simp only [a,u,b,bin,Nat.succ_ne_zero,ite_false,Nat.sub_zero,
          Nat.choose_succ_succ,Nat.cast_add,Nat.succ_sub_succ_eq_sub,he,pow_succ]
        simp only [Nat.succ_eq_add_one]
        ring
    rw [sum_congr rfl hs, sum_add_distrib, sum_range_succ a, sum_range_succ' u]
    have haz : a (n+1) = 0 := by simp [a,bin]
    have huz : u 0 = 0 := by simp [u]
    rw [haz,huz,add_zero,add_zero,← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    simp [step,u,a,b,mul_add,n]

section Uniform
local instance (priority := high) decPi : DecidableEq (ι → K) := fun _ _ => Classical.propDecidable _
variable [Fintype ι] [Fintype K]

private theorem uniform_atom (P : Finset ι) (i : ι) (y : ι → K) (a : K) :
    (Fintype.card K : ℝ)⁻¹ * (∑ _x ∈ fiber univ (insert i P) y, (1 : ℝ)) =
      ∑ x ∈ fiber univ (insert i P) y with x i = a, (1 : ℝ) := by
  let T := fiber univ (insert i P) y
  have shift (x : ι → K) (hx : x ∈ T) (b : K) : Function.update x i b ∈ T := by
    have hy : mask (insert i P) x = y := (mem_filter.mp hx).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [← hy]
    funext j
    by_cases h : j = i
    · simp [h,mask]
    · simp [mask,h]
  have he (b : K) : (∑ x ∈ T with x i = b, (1 : ℝ)) =
      ∑ x ∈ T with x i = a, (1 : ℝ) := by
    refine sum_bij' (fun x _ => Function.update x i a) (fun x _ => Function.update x i b)
      (fun x hx => mem_filter.mpr ⟨shift x (mem_filter.mp hx).1 a, Function.update_self ..⟩)
      (fun x hx => mem_filter.mpr ⟨shift x (mem_filter.mp hx).1 b, Function.update_self ..⟩)
      ?_ ?_ (fun _ _ => rfl)
    · intro x hx
      rw [Function.update_idem, ← (mem_filter.mp hx).2, Function.update_eq_self]
    · intro x hx
      rw [Function.update_idem, ← (mem_filter.mp hx).2, Function.update_eq_self]
  have hmap : ∀ x ∈ T, x i ∈ (univ : Finset K) := fun _ _ => mem_univ _
  have hq : (Fintype.card K : ℝ) ≠ 0 := by positivity
  rw [mul_comm, ← div_eq_mul_inv, div_eq_iff hq, mul_comm _ (Fintype.card K : ℝ), ← sum_fiberwise_of_maps_to hmap, sum_congr rfl (fun b _ => he b),
    sum_const,card_univ,nsmul_eq_mul]

/-- Exact law on the full uniform grid, with no restriction on f. -/
theorem Decoder.uniform {P : Finset ι} {l : List ι} {N : (ι → K) → ℕ}
    (d : Decoder P l N) (f : ℕ → ℝ) :
    (∑ x : ι → K, f (N x)) = (Fintype.card (ι → K) : ℝ) *
      trials (fun _ => (Fintype.card K : ℝ)⁻¹) l f := by
  induction d generalizing f with
  | nil => simp [trials]
  | @cons P i l N hi g hg tail ih =>
    rw [trials, ← ih]
    have h := gap univ (fun _ => 1) (fun _ => (Fintype.card K : ℝ)⁻¹) hg tail.visible f
    have hz := sum_eq_zero (s := univ.image (mask (insert i P) (K := K)))
      (f := fun y =>
        ((Fintype.card K : ℝ)⁻¹ * (∑ _x ∈ fiber univ (insert i P) y, (1 : ℝ)) -
        (∑ x ∈ fiber univ (insert i P) y with x i = g y, (1 : ℝ))) *
        (f (N y + 1) - f (N y)))
      (fun y _ => by rw [uniform_atom P i y (g y), sub_self, zero_mul])
    simpa only [one_mul] using (sub_eq_zero.mp (h.trans hz)).symm

def binTail (q : ℝ) (n r : ℕ) :=
  ∑ k ∈ range (n+1) with r ≤ k, bin q n k

/-- Exact mass at k including k outside the support. -/
theorem Decoder.uniform_mass {P : Finset ι} {l : List ι} {N : (ι → K) → ℕ}
    (d : Decoder P l N) (k : ℕ) :
    ((univ.filter fun x => N x = k).card : ℝ) = (Fintype.card (ι → K) : ℝ) *
      bin (Fintype.card K : ℝ)⁻¹ l.length k := by
  have h := d.uniform (fun j => if j = k then 1 else 0)
  rw [trials_const] at h
  simp only [mul_ite,mul_one,mul_zero,sum_ite_eq',mem_range] at h
  have he : (if k < l.length + 1 then bin (Fintype.card K : ℝ)⁻¹ l.length k else 0)
      = bin (Fintype.card K : ℝ)⁻¹ l.length k := by
    split
    · rfl
    · next hk => simp [bin,Nat.choose_eq_zero_of_lt (show l.length < k by omega)]
  rw [← he]
  simpa [mul_ite, ← sum_filter] using h

theorem Decoder.uniform_tail {P : Finset ι} {l : List ι} {N : (ι → K) → ℕ}
    (d : Decoder P l N) (r : ℕ) :
    ((univ.filter fun x => r ≤ N x).card : ℝ) = (Fintype.card (ι → K) : ℝ) *
      binTail (Fintype.card K : ℝ)⁻¹ l.length r := by
  have h := d.uniform (fun k => if r ≤ k then 1 else 0)
  rw [trials_const] at h
  simpa [binTail, mul_ite, ← sum_filter] using h

/-- The mixed vanishing certificate is bounded by a binomial tail. -/
theorem mixed_uniform_tail (l : List ι) (hl : l.Nodup) (ν : (ι → K) → ℕ)
    (ht : ∀ x, mixed S c l.toFinset x ≠ 0)
    (hv : ∀ x, ∀ F : Finset ι, F ⊆ l.toFinset → F.card < ν x → mixed S c F x = 0)
    (r : ℕ) :
    ((univ.filter fun x => r ≤ ν x).card : ℝ) ≤ (Fintype.card (ι → K) : ℝ) *
      binTail (Fintype.card K : ℝ)⁻¹ l.length r := by
  obtain ⟨N,d,h⟩ := exists_decoder S c l hl
  rw [← d.uniform_tail r]
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.trans (h x _ (ht x) (hv x))⟩

end Uniform

def zeros (J : Finset ι) (x : ι → K) := J.filter fun i => x i = 0

private theorem zero_decoder (P : Finset ι) (l : List ι) (hl : l.Nodup)
    (hd : ∀ i ∈ l, i ∉ P) : Decoder P l (fun x : ι → K => (zeros l.toFinset x).card) := by
  induction l generalizing P with
  | nil => simpa [zeros] using (Decoder.nil (K := K) P)
  | cons i l ih =>
    obtain ⟨hi,hl'⟩ := List.nodup_cons.mp hl
    have d := ih (insert i P) hl' (by
      intro j hj
      simp [hd j (by simp [hj]), show j ≠ i from fun eq => hi (eq ▸ hj)])
    have he : (fun x : ι → K => (zeros (i :: l).toFinset x).card) =
        fun x => if x i = 0 then (zeros l.toFinset x).card + 1 else (zeros l.toFinset x).card := by
      funext x
      by_cases h : x i = 0 <;> simp [zeros, filter_insert, h, hi]
    rw [he]
    exact .cons (hd i (by simp)) (fun _ => 0) (fun _ _ _ => rfl) d

/-- For the monomial on J, the first nonzero partial occurs exactly at
the zero coordinates. -/
theorem product_order (J : Finset ι) (x : ι → K) :
    mixed {J} (fun _ => 1) (zeros J x) x ≠ 0 ∧
    ∀ E : Finset ι, E ⊆ J → E.card < (zeros J x).card →
      mixed {J} (fun _ => 1) E x = 0 := by
  constructor
  · have hs : zeros J x ⊆ J := filter_subset ..
    simp only [mixed,sum_singleton,ite_eq_left hs,one_mul]
    exact prod_ne_zero_iff.mpr fun i hi h =>
      (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,h⟩)
  · intro E he hlt
    obtain ⟨i,hi,hie⟩ := not_subset.mp (show ¬zeros J x ⊆ E from
      fun h => not_lt_of_ge (card_le_card h) hlt)
    obtain ⟨hiJ,hzero⟩ := mem_filter.mp hi
    simp only [mixed,sum_singleton,ite_eq_left he,one_mul]
    exact prod_eq_zero (mem_sdiff.mpr ⟨hiJ,hie⟩) hzero

/-- Equality in the mixed tail estimate for the actual monomial order. -/
theorem product_uniform_tail [Fintype ι] [Fintype K] (J : Finset ι) (r : ℕ) :
    ((univ.filter fun x : ι → K => r ≤ (zeros J x).card).card : ℝ) =
      (Fintype.card (ι → K) : ℝ) * binTail (Fintype.card K : ℝ)⁻¹ J.card r := by
  simpa using (zero_decoder (K := K) ∅ J.toList J.nodup_toList (by simp)).uniform_tail r

end
end GoldbachCircleToolkit.MultiplicityProjection.Suffix
end

section
/-!
# Multiaffine mixed partials and relative perturbations

Companion to MultiplicityProjectionKit (#840), weighted projections, §3.
The finite expansion and tail estimate adapt the author's earlier
`spectral_jet` proof. The bridge uses the squarefree product rule.
No nonvanishing assumption is needed for the forward estimate.

Copyright (c) 2026 ZanyDReam, Apache-2.0. OpenAI Codex assisted.
-/

namespace GoldbachCircleToolkit.MultiplicityProjection.Jet
open Finset

section Algebra
variable {ι K : Type*} [DecidableEq ι] [Field K]

/-- Relative perturbations multiply each mixed coefficient by its base monomial. -/
theorem inclusion_eq_prod_mixed (F : Finset (Finset ι)) (c : Finset ι → K)
    (x : ι → K) (E : Finset ι) :
    (∑ I ∈ F.filter (E ⊆ ·), c I * ∏ i ∈ I, x i) =
      (∏ i ∈ E, x i) * mixed F c E x := by
  unfold mixed
  rw [← sum_filter, mul_sum]
  refine sum_congr rfl fun I hI => ?_
  rw [mul_left_comm, mul_comm (∏ i ∈ E, x i), prod_sdiff (mem_filter.mp hI).2]

/-- A converse for a given support only needs its own coordinates to be nonzero. -/
theorem inclusion_zero_iff (F : Finset (Finset ι)) (c : Finset ι → K)
    (x : ι → K) (E : Finset ι) (hne : ∀ i ∈ E, x i ≠ 0) :
    (∑ I ∈ F.filter (E ⊆ ·), c I * ∏ i ∈ I, x i) = 0 ↔ mixed F c E x = 0 := by
  rw [inclusion_eq_prod_mixed, mul_eq_zero, or_iff_right (prod_ne_zero_iff.mpr hne)]

/-- At (0,1), the polynomial X₁ X₂ has order one although every inclusion
sum vanishes. In particular, the converse fails already below order two. -/
theorem zero_coordinate_counterexample (K : Type*) [Field K] :
    let F : Finset (Finset Bool) := {{false, true}}
    let c : Finset Bool → K := fun _ => 1
    let x : Bool → K := fun i => if i then 1 else 0
    (∀ E : Finset Bool, (∑ I ∈ F.filter (E ⊆ ·), c I * ∏ i ∈ I, x i) = 0) ∧
      mixed F c ∅ x = 0 ∧ mixed F c {false} x = 1 := by
  dsimp only
  refine ⟨fun E => ?_, ?_, ?_⟩
  · simp [sum_filter]
  · simp [mixed]
  · have he : ({false, true} : Finset Bool) \ {false} = {true} := by decide
    simp [mixed, he]

end Algebra

variable {ι : Type*} [DecidableEq ι] {F : Finset (Finset ι)}
  {r : ℕ} {ε : ℝ} {c : Finset ι → ℂ} {x δ : ι → ℂ}

/-- Group by the subset of slots in which the perturbation was selected. -/
theorem regroup (F : Finset (Finset ι)) (w d : Finset ι → ℂ) :
    (∑ I ∈ F, w I * ∑ E ∈ I.powerset, d E) =
      ∑ E ∈ (F.biUnion id).powerset, (∑ I ∈ F.filter (E ⊆ ·), w I) * d E := by
  simp only [sum_mul, sum_filter, ite_mul, zero_mul]
  rw [sum_comm (s := (F.biUnion id).powerset)]
  refine sum_congr rfl fun I hI => ?_
  have h : (F.biUnion id).powerset.filter (· ⊆ I) = I.powerset := by
    have hs : I ⊆ F.biUnion id := fun i hi => mem_biUnion.mpr ⟨I, hI, hi⟩
    ext E
    simp only [mem_filter, mem_powerset]
    exact ⟨And.right, fun he => ⟨he.trans hs, he⟩⟩
  rw [mul_sum, ← sum_filter, h]

/-- Exact remainder after cancellation of every inclusion sum of order below r. -/
theorem jet_remainder
    (hv : ∀ E : Finset ι, E.card < r →
      ∑ I ∈ F.filter (E ⊆ ·), c I * ∏ i ∈ I, x i = 0) (δ : ι → ℂ) :
    (∑ I ∈ F, c I * ∏ i ∈ I, (x i * (1 + δ i))) =
      ∑ I ∈ F, (c I * ∏ i ∈ I, x i) *
        ∑ E ∈ I.powerset, if E.card < r then 0 else ∏ i ∈ E, δ i := by
  simp only [prod_mul_distrib, prod_one_add, ← mul_assoc]
  rw [regroup, regroup]
  refine sum_congr rfl fun E _ => ?_
  by_cases h : E.card < r
  · rw [hv E h, zero_mul, zero_mul]
  · rw [ite_eq_right h]

omit [DecidableEq ι] in
theorem tail_bound (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (hd : ∀ i, ‖δ i‖ ≤ ε)
    (I : Finset ι) (r : ℕ) :
    ‖∑ E ∈ I.powerset, if E.card < r then 0 else ∏ i ∈ E, δ i‖ ≤
      2 ^ I.card * ε ^ r := by
  calc
    _ ≤ ∑ _E ∈ I.powerset, ε ^ r := by
      apply (norm_sum_le _ _).trans
      refine sum_le_sum fun E _ => ?_
      by_cases h : E.card < r
      · rw [ite_eq_left h, norm_zero]
        exact pow_nonneg h0 _
      · rw [ite_eq_right h, norm_prod]
        calc
          _ ≤ ∏ _i ∈ E, ε := prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hd i)
          _ = ε ^ E.card := prod_const _
          _ ≤ ε ^ r := pow_le_pow_of_le_one h0 h1 (le_of_not_gt h)
    _ = _ := by simp [card_powerset]

theorem spectral_jet (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (hd : ∀ i, ‖δ i‖ ≤ ε)
    (hv : ∀ E : Finset ι, E.card < r →
      ∑ I ∈ F.filter (E ⊆ ·), c I * ∏ i ∈ I, x i = 0) :
    ‖∑ I ∈ F, c I * ∏ i ∈ I, (x i * (1 + δ i))‖ ≤
      ε ^ r * ∑ I ∈ F, 2 ^ I.card * ‖c I * ∏ i ∈ I, x i‖ := by
  rw [jet_remainder hv δ, mul_sum]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun I _ => ?_
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left (tail_bound h0 h1 hd I r)
    (norm_nonneg _)).trans_eq (by ac_rfl)

/-- Vanishing in the ordinary mixed jet gives a relative perturbation bound,
including when some coordinates are zero. -/
theorem mixed_jet (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (hd : ∀ i, ‖δ i‖ ≤ ε)
    (hv : ∀ E : Finset ι, E.card < r → mixed F c E x = 0) :
    ‖∑ I ∈ F, c I * ∏ i ∈ I, (x i * (1 + δ i))‖ ≤
      ε ^ r * ∑ I ∈ F, 2 ^ I.card * ‖c I * ∏ i ∈ I, x i‖ := by
  apply spectral_jet h0 h1 hd
  intro E hE
  rw [inclusion_eq_prod_mixed, hv E hE, mul_zero]

end GoldbachCircleToolkit.MultiplicityProjection.Jet
end
