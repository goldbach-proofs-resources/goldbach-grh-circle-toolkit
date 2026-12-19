/-
FiniteMatrixBiasKit
Weighted cut estimates for mixtures of product measures and concentration of
higher column moments via small_bias and moment_lift.
Both results are uniform in the finite index sets.

Original finite-matrix formalization by TBBnozomi, generalized to arbitrary index
types for this module. Apache-2.0. Developed with OpenAI Codex.
-/
import Mathlib

namespace GoldbachCircleToolkit.FiniteMatrixBias

noncomputable section
open Finset Filter
open scoped Classical

variable {ι α : Type}

/-- Ordered tuples in `I`, sampled with replacement. -/
def tuples (I : Finset ι) (r : ℕ) := Fintype.piFinset (fun _ : Fin r => I)

/-- Product weight of an ordered tuple. -/
def tensor (r : ℕ) (a : ι → ℝ) (i : Fin r → ι) := ∏ l, a (i l)

private def biclique (r : ℕ) (D : ι → ι → ℝ) (i j : Fin r → ι) :=
  ∏ l, ∏ k, D (i l) (j k)

/-- Sum of the entries of `D` against the product weight `a ⊗ b` on `I × I`. -/
def edge (I : Finset ι) (a b : ι → ℝ) (D : ι → ι → ℝ) :=
  ∑ i ∈ I, a i * ∑ j ∈ I, b j * D i j

private def moment (I : Finset ι) (r : ℕ) (a b : ι → ℝ) (D : ι → ι → ℝ) :=
  ∑ i ∈ tuples I r, tensor r a i * ∑ j ∈ tuples I r, tensor r b j * biclique r D i j

private lemma tensor_sum (I : Finset ι) (r : ℕ) (a : ι → ℝ) :
    ∑ i ∈ tuples I r, tensor r a i = (∑ i ∈ I, a i) ^ r := by
  simpa only [tuples, tensor, prod_const, card_univ, Fintype.card_fin] using
    (prod_univ_sum (fun _ : Fin r => I) (fun _ j => a j)).symm

private lemma tensor_nn {I : Finset ι} {r : ℕ} {a : ι → ℝ} (ha : ∀ i ∈ I, 0 ≤ a i)
    {i : Fin r → ι} (hi : i ∈ tuples I r) : 0 ≤ tensor r a i :=
  prod_nonneg fun l _ => ha _ (Fintype.mem_piFinset.mp hi l)

/- Resample the endpoints of one edge at a time. All other factors then split into
a bounded function of the first endpoint and one of the second. -/
section Counting
variable {I : Finset ι} {a : ι → ℝ} {r : ℕ}

private lemma row_mem {i : Fin r → ι} (hi : i ∈ tuples I r) (l : Fin r) :
    i l ∈ I := Fintype.mem_piFinset.mp hi l

private lemma resample_mem {i : Fin r → ι} (hi : i ∈ tuples I r) (l : Fin r)
    {x : ι} (hx : x ∈ I) : Function.update i l x ∈ tuples I r := by
  apply Fintype.mem_piFinset.mpr
  intro b
  by_cases h : b = l
  · subst b
    simpa using hx
  · simpa [Function.update_of_ne h] using row_mem hi b

private lemma tensor_mass (hs : ∑ i ∈ I, a i = 1) (r : ℕ) : ∑ i ∈ tuples I r, tensor r a i = 1 := by
  rw [tensor_sum, hs, one_pow]

private lemma tensor_exchange (a : ι → ℝ) (i : Fin r → ι) (l : Fin r) (x : ι) :
    tensor r a i * a x = tensor r a (Function.update i l x) * a (i l) := by
  have h (b : Fin r → ι) : tensor r a b = a (b l) * ∏ t ∈ univ.erase l, a (b t) :=
    (mul_prod_erase univ (fun t => a (b t)) (mem_univ l)).symm
  have he : (∏ t ∈ univ.erase l, a (Function.update i l x t)) =
      ∏ t ∈ univ.erase l, a (i t) := by
    refine prod_congr rfl fun t ht => ?_
    rw [Function.update_of_ne (mem_erase.mp ht).1]
  rw [h, h, Function.update_self, he]
  ring

private lemma resample_raw (a : ι → ℝ) (l : Fin r) (F : (Fin r → ι) → ℝ) :
    (∑ i ∈ tuples I r, tensor r a i * ∑ x ∈ I, a x * F (Function.update i l x)) =
    (∑ i ∈ tuples I r, tensor r a i * F i) * (∑ x ∈ I, a x) := by
  let D := tuples I r ×ˢ I
  let σ (p : (Fin r → ι) × ι) := (Function.update p.1 l p.2, p.1 l)
  have hmem (p : (Fin r → ι) × ι) (hp : p ∈ D) : σ p ∈ D := by
    obtain ⟨hi, hx⟩ := mem_product.mp hp
    exact mem_product.mpr ⟨resample_mem hi l hx, row_mem hi l⟩
  have hinv (p : (Fin r → ι) × ι) (_hp : p ∈ D) : σ (σ p) = p := by
    simp [σ, Function.update_idem]
  have h : (∑ p ∈ D, tensor r a p.1 * (a p.2 * F (Function.update p.1 l p.2))) =
      ∑ p ∈ D, tensor r a p.1 * (a p.2 * F p.1) := by
    refine sum_bij' (fun p _ => σ p) (fun p _ => σ p) hmem hmem hinv hinv (fun p _ => ?_)
    dsimp [σ]
    rw [← mul_assoc, tensor_exchange, mul_assoc]
  unfold D at h
  rw [sum_product, sum_product] at h
  simp only [← mul_sum, ← sum_mul] at h
  rw [h, Finset.sum_mul]
  exact sum_congr rfl fun i _ => by ring

private lemma resample (hs : ∑ i ∈ I, a i = 1) (l : Fin r) (F : (Fin r → ι) → ℝ) :
    (∑ i ∈ tuples I r, tensor r a i * ∑ x ∈ I, a x * F (Function.update i l x)) =
    ∑ i ∈ tuples I r, tensor r a i * F i := by
  rw [resample_raw, hs, mul_one]

private def avg (I : Finset ι) (a : ι → ℝ) (F : (Fin r → ι) → (Fin r → ι) → ℝ) :=
  ∑ i ∈ tuples I r, tensor r a i * ∑ j ∈ tuples I r, tensor r a j * F i j

private lemma avg_const (hs : ∑ i ∈ I, a i = 1) (r : ℕ) (c : ℝ) :
    avg (r := r) I a (fun _ _ => c) = c := by
  simp only [avg, ← sum_mul, tensor_mass hs, one_mul]

private lemma avg_le (ha : ∀ i ∈ I, 0 ≤ a i) (hs : ∑ i ∈ I, a i = 1)
    (F : (Fin r → ι) → (Fin r → ι) → ℝ) {c : ℝ}
    (h : ∀ i ∈ tuples I r, ∀ j ∈ tuples I r, F i j ≤ c) : avg I a F ≤ c := by
  refine le_trans ?_ (avg_const hs r c).le
  refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (tensor_nn ha hi)
  exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (h i hi j hj) (tensor_nn ha hj)

private lemma interchange {ι κ : Type} (S : Finset ι) (T : Finset κ)
    (b : ι → ℝ) (d : κ → ℝ) (F : ι → κ → ℝ) :
    (∑ i ∈ S, b i * ∑ j ∈ T, d j * F i j) =
    ∑ j ∈ T, d j * ∑ i ∈ S, b i * F i j := by
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => mul_left_comm _ _ _

private lemma avg_resample (hs : ∑ i ∈ I, a i = 1) (l k : Fin r)
    (F : (Fin r → ι) → (Fin r → ι) → ℝ) :
    avg I a (fun i j => ∑ x ∈ I, a x * ∑ y ∈ I, a y *
      F (Function.update i l x) (Function.update j k y)) = avg I a F := by
  have he (i : Fin r → ι) :
      (∑ j ∈ tuples I r, tensor r a j * ∑ x ∈ I, a x * ∑ y ∈ I, a y *
        F (Function.update i l x) (Function.update j k y)) =
      ∑ x ∈ I, a x * ∑ j ∈ tuples I r, tensor r a j * F (Function.update i l x) j := by
    rw [interchange (tuples I r) I (tensor r a) a (fun j x => ∑ y ∈ I, a y *
      F (Function.update i l x) (Function.update j k y))]
    refine sum_congr rfl fun x _ => ?_
    rw [resample hs k (F (Function.update i l x))]
  unfold avg
  simp_rw [he]
  exact resample hs l (fun i => ∑ j ∈ tuples I r, tensor r a j * F i j)

private lemma prod_bound {α : Type} {S : Finset α} {f : α → ℝ}
    (h : ∀ x ∈ S, |f x| ≤ 1) : |∏ x ∈ S, f x| ≤ 1 := by
  refine prod_induction f (fun y => |y| ≤ 1) ?_ (by norm_num) h
  intro u v hu hv
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg v) hu).trans hv

private def pattern (κ : ι → ι → ℝ) (E : Finset (Fin r × Fin r))
    (i j : Fin r → ι) := ∏ p ∈ E, κ (i p.1) (j p.2)

variable {κ : ι → ι → ℝ} {u c : ℝ}

private lemma local_bound
    (hκ : ∀ i ∈ I, ∀ j ∈ I, 0 ≤ κ i j ∧ κ i j ≤ 4)
    (hcut : ∀ f g : ι → ℝ, (∀ i ∈ I, |f i| ≤ 1) → (∀ i ∈ I, |g i| ≤ 1) →
      (∑ i ∈ I, a i * ∑ j ∈ I, a j * f i * g j * (κ i j - u)) ≤ c)
    (E : Finset (Fin r × Fin r)) (l k : Fin r) (he : (l, k) ∉ E)
    {i j : Fin r → ι} (hi : i ∈ tuples I r) (hj : j ∈ tuples I r) :
    (∑ x ∈ I, a x * ∑ y ∈ I, a y *
      (pattern κ E (Function.update i l x) (Function.update j k y) * (κ x y - u))) ≤
      4 ^ E.card * c := by
  let b (x : ι) (p : Fin r × Fin r) :=
    if p.2 = k then (1 : ℝ) else κ (Function.update i l x p.1) (j p.2) / 4
  let d (y : ι) (p : Fin r × Fin r) :=
    if p.2 = k then κ (i p.1) y / 4 else (1 : ℝ)
  have hdiv (x : ι) (hx : x ∈ I) (y : ι) (hy : y ∈ I) : |κ x y / 4| ≤ 1 := by
    obtain ⟨h0, h4⟩ := hκ x hx y hy
    rw [abs_of_nonneg (by positivity : 0 ≤ κ x y / 4)]
    linarith only [h4]
  have hb (x : ι) (hx : x ∈ I) : |∏ p ∈ E, b x p| ≤ 1 := by
    refine prod_bound fun p _ => ?_
    unfold b
    split
    · norm_num
    · exact hdiv _ (row_mem (resample_mem hi l hx) _) _ (row_mem hj _)
  have hd (y : ι) (hy : y ∈ I) : |∏ p ∈ E, d y p| ≤ 1 := by
    refine prod_bound fun p _ => ?_
    unfold d
    split
    · exact hdiv _ (row_mem hi _) y hy
    · norm_num
  have hp (x y : ι) :
      pattern κ E (Function.update i l x) (Function.update j k y) =
      4 ^ E.card * (∏ p ∈ E, b x p) * ∏ p ∈ E, d y p := by
    unfold pattern
    rw [← prod_const (s := E), ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun p h => ?_
    by_cases h2 : p.2 = k
    · have h1 : p.1 ≠ l := fun h1 => he ((Prod.ext h1 h2 : p = (l, k)) ▸ h)
      simp only [b, d, h2, ite_true, Function.update_self, Function.update_of_ne h1]
      ring
    · simp only [b, d, h2, ite_false, Function.update_of_ne h2]
      ring
  have hh := hcut (fun x => ∏ p ∈ E, b x p) (fun y => ∏ p ∈ E, d y p) hb hd
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (4 : ℝ) ^ E.card))
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  simp only [mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [hp]
  exact le_of_eq (by ring)

private lemma insert_bound (ha : ∀ i ∈ I, 0 ≤ a i) (hs : ∑ i ∈ I, a i = 1)
    (hκ : ∀ i ∈ I, ∀ j ∈ I, 0 ≤ κ i j ∧ κ i j ≤ 4)
    (hcut : ∀ f g : ι → ℝ, (∀ i ∈ I, |f i| ≤ 1) → (∀ i ∈ I, |g i| ≤ 1) →
      (∑ i ∈ I, a i * ∑ j ∈ I, a j * f i * g j * (κ i j - u)) ≤ c)
    (E : Finset (Fin r × Fin r)) (l k : Fin r) (he : (l, k) ∉ E) :
    avg I a (pattern κ (insert (l, k) E)) ≤ u * avg I a (pattern κ E) + 4 ^ E.card * c := by
  let F (i j : Fin r → ι) := pattern κ E i j * (κ (i l) (j k) - u)
  have heq : avg I a (pattern κ (insert (l, k) E)) - u * avg I a (pattern κ E) =
      avg I a F := by
    unfold avg
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_left_comm u, ← mul_sub, mul_sum, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    unfold F pattern
    rw [prod_insert he]
    dsimp
    ring
  rw [add_comm, ← sub_le_iff_le_add, heq, ← avg_resample hs l k F]
  refine avg_le ha hs _ (fun i hi j hj => ?_)
  simp only [F, Function.update_self]
  exact local_bound hκ hcut E l k he hi hj

private lemma pattern_bound (ha : ∀ i ∈ I, 0 ≤ a i) (hs : ∑ i ∈ I, a i = 1)
    (hκ : ∀ i ∈ I, ∀ j ∈ I, 0 ≤ κ i j ∧ κ i j ≤ 4)
    (hu : 0 ≤ u) (hu' : u ≤ 4) (hc : 0 ≤ c)
    (hcut : ∀ f g : ι → ℝ, (∀ i ∈ I, |f i| ≤ 1) → (∀ i ∈ I, |g i| ≤ 1) →
      (∑ i ∈ I, a i * ∑ j ∈ I, a j * f i * g j * (κ i j - u)) ≤ c)
    (E : Finset (Fin r × Fin r)) :
    avg I a (pattern κ E) ≤ u ^ E.card + (E.card : ℝ) * 4 ^ E.card * c := by
  induction E using Finset.induction_on with
  | empty =>
    have he : pattern κ (∅ : Finset (Fin r × Fin r)) = fun _ _ => 1 := by
      funext i j
      simp [pattern]
    rw [he, avg_const hs]
    simp
  | @insert e E he ih =>
    obtain ⟨l, k⟩ := e
    refine (insert_bound ha hs hκ hcut E l k he).trans ?_
    refine (add_le_add_left (mul_le_mul_of_nonneg_left ih hu) _).trans ?_
    rw [card_insert_of_notMem he, Nat.cast_add, Nat.cast_one, pow_succ, pow_succ]
    have h0 : 0 ≤ (4 : ℝ) ^ E.card * c := by positivity
    linarith only [mul_le_mul_of_nonneg_right hu'
      (by positivity : 0 ≤ (E.card : ℝ) * (4 : ℝ) ^ E.card * c), h0]

private lemma density_le (ha : ∀ i ∈ I, 0 ≤ a i) (hs : ∑ i ∈ I, a i = 1) (r : ℕ)
    (hκ : ∀ i ∈ I, ∀ j ∈ I, 0 ≤ κ i j ∧ κ i j ≤ 4)
    (hu : 0 ≤ u) (hu' : u ≤ 4) (hc : 0 ≤ c)
    (hcut : ∀ f g : ι → ℝ, (∀ i ∈ I, |f i| ≤ 1) → (∀ i ∈ I, |g i| ≤ 1) →
      (∑ i ∈ I, a i * ∑ j ∈ I, a j * f i * g j * (κ i j - u)) ≤ c) :
    moment I r a a κ ≤ u ^ (r * r) + ((r * r : ℕ) : ℝ) * 4 ^ (r * r) * c := by
  have h := pattern_bound ha hs hκ hu hu' hc hcut (univ : Finset (Fin r × Fin r))
  simpa only [moment, avg, biclique, pattern, Fintype.prod_prod_type, card_univ,
    Fintype.card_prod, Fintype.card_fin] using h

end Counting

private lemma pow_row (I : Finset ι) (r : ℕ) (b : ι → ℝ) (D : ι → ι → ℝ) (i : Fin r → ι) :
    ∑ j ∈ tuples I r, tensor r b j * biclique r D i j =
      (∑ j ∈ I, b j * ∏ l, D (i l) j) ^ r := by
  rw [← tensor_sum]
  refine sum_congr rfl fun j _ => ?_
  unfold tensor biclique
  rw [prod_mul_distrib, prod_comm (s := univ) (t := univ) (f := fun l k => D (i l) (j k))]

private lemma power_mean {α : Type} (I : Finset α) (r : ℕ) (w f : α → ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i) (hs : 0 < ∑ i ∈ I, w i) (hf : ∀ i ∈ I, 0 ≤ f i) :
    ((∑ i ∈ I, w i * f i) / (∑ i ∈ I, w i)) ^ r * (∑ i ∈ I, w i) ≤
      ∑ i ∈ I, w i * f i ^ r := by
  have h := (convexOn_pow (𝕜 := ℝ) r).map_centerMass_le (p := f) hw hs hf
  simp only [Finset.centerMass, smul_eq_mul, Function.comp_apply, ← div_eq_inv_mul] at h
  exact (le_div_iff₀ hs).mp h

/- Two applications of Jensen give a lower bound for the complete bipartite moment. -/
private lemma grid_lower {I : Finset ι} (r : ℕ) {a b : ι → ℝ} (ha : ∀ i ∈ I, 0 ≤ a i)
    (hb : ∀ j ∈ I, 0 ≤ b j) {D : ι → ι → ℝ} (hD : ∀ i ∈ I, ∀ j ∈ I, 0 ≤ D i j)
    {v : ℝ} (hv : 0 ≤ v) (ha' : 0 < ∑ i ∈ I, a i) (hb' : 0 < ∑ j ∈ I, b j)
    (h : v * ((∑ i ∈ I, a i) * (∑ j ∈ I, b j)) ≤ edge I a b D) :
    v ^ (r * r) * ((∑ i ∈ I, a i) * (∑ j ∈ I, b j)) ^ r ≤ moment I r a b D := by
  let g (j : ι) := ∑ i ∈ I, a i * D i j
  let z (i : Fin r → ι) := ∑ j ∈ I, b j * ∏ l, D (i l) j
  have hg (j : ι) (hj : j ∈ I) : 0 ≤ g j :=
    sum_nonneg fun i hi => mul_nonneg (ha i hi) (hD i hi j hj)
  have h' : v * (∑ i ∈ I, a i) ≤ (∑ j ∈ I, b j * g j) / (∑ j ∈ I, b j) := by
    rw [le_div_iff₀ hb', mul_assoc]
    refine h.trans_eq ?_
    unfold edge g
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
  have h₁ := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h' r)
    hb'.le).trans (power_mean I r b g hb hb' hg)
  have hz (i : Fin r → ι) (hi : i ∈ tuples I r) : 0 ≤ z i :=
    sum_nonneg fun j hj => mul_nonneg (hb j hj) (prod_nonneg fun l _ =>
      hD _ (Fintype.mem_piFinset.mp hi l) j hj)
  have ht : 0 < ∑ i ∈ tuples I r, tensor r a i := by rw [tensor_sum]; positivity
  have h₂ : v ^ r * (∑ j ∈ I, b j) ≤
      (∑ i ∈ tuples I r, tensor r a i * z i) / (∑ i ∈ tuples I r, tensor r a i) := by
    rw [le_div_iff₀ ht, tensor_sum, mul_right_comm, ← mul_pow]
    refine h₁.trans_eq ?_
    unfold z
    simp only [mul_sum]
    rw [sum_comm (s := tuples I r)]
    refine sum_congr rfl fun j _ => ?_
    unfold g
    rw [← tensor_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    unfold tensor
    rw [prod_mul_distrib]
    ring
  have h₃ := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₂ r)
    ht.le).trans (power_mean _ r _ z (fun _ hi => tensor_nn ha hi) ht hz)
  rw [tensor_sum, mul_pow, ← pow_mul, mul_assoc, mul_comm ((∑ j ∈ I, b j) ^ r), ← mul_pow] at h₃
  exact h₃.trans_eq (sum_congr rfl fun i _ => by rw [pow_row])

/- An exponential in the number of edges eventually pays for the joint cost. -/
private lemma choose_order (k : ℕ) {C t : ℝ} (hc : 0 < C) (ht : 0 < t) :
    ∀ᶠ r : ℕ in atTop, 1 ≤ r ∧
    32 * (C * (r : ℝ) ^ k) ^ r ≤ (1 + t ^ 2) ^ (r * r) * ((t ^ 2) ^ r) ^ 2 := by
  have hv := tendsto_pow_const_div_const_pow_of_one_lt k (show (1 : ℝ) < 1 + t ^ 2 by
    exact lt_add_of_pos_right _ (by positivity))
  filter_upwards [hv.eventually_le_const (show 0 < (t ^ 2) ^ 2 / (32 * C) by positivity),
    eventually_ge_atTop (1 : ℕ)] with r h hr
  have h₁ : 32 * (C * (r : ℝ) ^ k) ≤ (1 + t ^ 2) ^ r * (t ^ 2) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at h
    linarith only [h]
  have h₂ := pow_le_pow_left₀ (by positivity) h₁ r
  rw [mul_pow 32, mul_pow ((1 + t ^ 2) ^ r), ← pow_mul, ← pow_mul, mul_comm 2,
    pow_mul (t ^ 2) r] at h₂
  exact ⟨hr, (mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 32)
    (by omega : r ≠ 0)) (by positivity)).trans h₂⟩

private lemma mixed_rate {C M t : ℝ} {r : ℕ} (hr : 1 ≤ r) (ht : 0 < t)
    (hc : 32 * C ≤ (1 + t ^ 2) ^ (r * r) * ((t ^ 2) ^ r) ^ 2)
    (hb : M ^ 2 ≤ C * (2 * (1 + t ^ 2) ^ (r * r))) :
    4 / ((1 + t ^ 2) ^ (r * r) * (t ^ 2) ^ (r - 1)) * M ≤ t ^ 2 := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_left_comm,
    ← pow_succ', Nat.sub_add_cancel hr]
  refine le_of_sq_le_sq ?_ (by positivity)
  have h := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (1 + t ^ 2) ^ (r * r))
  linarith only [h, hb]

/-- Tuples with no repeated entry. Injectivity is tested on each side separately. -/
def distinct (I : Finset ι) (r : ℕ) := (tuples I r).filter Function.Injective

private def clash {r : ℕ} (l k : Fin r) (i : Fin r → ι) : ℝ :=
  if l ≠ k ∧ i l = i k then 1 else 0

private lemma collide {I : Finset ι} {r : ℕ} {a : ι → ℝ} (ha : ∀ i ∈ I, 0 ≤ a i)
    (ht : 0 < ∑ x ∈ I, a x) {c : ℝ} (hc : 0 ≤ c) (hs : ∀ i ∈ I, a i ≤ c * (∑ x ∈ I, a x))
    (l k : Fin r) :
    ∑ i ∈ tuples I r, tensor r a i * clash l k i ≤ (∑ x ∈ I, a x) ^ r * c := by
  apply le_of_mul_le_mul_right _ ht
  refine le_trans (resample_raw (I := I) a l (clash l k)).symm.le ?_
  rw [← tensor_sum I r, mul_assoc, sum_mul]
  refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (tensor_nn ha hi)
  by_cases h : l = k
  · simp only [h, clash, ne_eq, not_true_eq_false, false_and, ite_false, mul_zero, sum_const_zero]
    exact mul_nonneg hc ht.le
  have hh (x : ι) : a x * clash l k (Function.update i l x) =
      if x = i k then a x else 0 := by
    simp [clash, h, Function.update_of_ne (Ne.symm h)]
  simp_rw [hh]
  rw [sum_ite_eq' I, ite_eq_left (row_mem hi k)]
  exact hs _ (row_mem hi k)

/- Charge the mass of every noninjective tuple to a colliding pair of positions. -/
private lemma duplicate_bound {I : Finset ι} {r : ℕ} {a : ι → ℝ} (ha : ∀ i ∈ I, 0 ≤ a i)
    (ht : 0 < ∑ x ∈ I, a x) {c : ℝ} (hc : 0 ≤ c) (hs : ∀ i ∈ I, a i ≤ c * (∑ x ∈ I, a x)) :
    (∑ i ∈ (tuples I r).filter (fun i => ¬Function.Injective i), tensor r a i) ≤
      (r : ℝ) ^ 2 * ((∑ x ∈ I, a x) ^ r * c) := by
  have hnn (l k : Fin r) (i : Fin r → ι) : 0 ≤ clash l k i := by
    unfold clash
    split <;> norm_num
  have hbad (i : Fin r → ι) (hi : ¬Function.Injective i) :
      1 ≤ ∑ l, ∑ k, clash l k i := by
    unfold Function.Injective at hi
    push Not at hi
    obtain ⟨l, k, he, hne⟩ := hi
    refine le_trans ?_ (single_le_sum (f := fun l => ∑ k, clash l k i)
      (fun l _ => sum_nonneg fun k _ => hnn l k i) (mem_univ l))
    refine le_trans ?_ (single_le_sum (f := fun k => clash l k i)
      (fun k _ => hnn l k i) (mem_univ k))
    simp [clash, hne, he]
  have h := sum_le_sum (s := univ) fun l (_ : l ∈ (univ : Finset (Fin r))) =>
    sum_le_sum (s := univ) fun k _ => collide ha ht hc hs l k
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  rw [sq, mul_assoc]
  refine le_trans ?_ h
  rw [sum_filter]
  simp_rw [sum_comm (s := univ) (t := tuples I r)]
  refine sum_le_sum fun i hi => ?_
  simp only [← mul_sum]
  have ht' := tensor_nn ha hi
  split
  · rename_i hb
    exact le_mul_of_one_le_right ht' (hbad i hb)
  · exact mul_nonneg ht' (sum_nonneg fun l _ => sum_nonneg fun k _ => hnn l k i)

private lemma trim_sum {α : Type} {S : Finset α} (p : α → Prop) [DecidablePred p]
    {w f : α → ℝ} {M : ℝ} (hw : ∀ i ∈ S, 0 ≤ w i) (hf : ∀ i ∈ S, f i ≤ M) :
    (∑ i ∈ S, w i * f i) ≤ (∑ i ∈ S.filter p, w i * f i) +
      (∑ i ∈ S.filter (fun i => ¬p i), w i) * M := by
  refine le_trans (sum_filter_add_sum_filter_not S p (fun i => w i * f i)).symm.le ?_
  rw [sum_mul]
  exact add_le_add le_rfl (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    (hf i (mem_filter.mp hi).1) (hw i (mem_filter.mp hi).1))

private def cleanMoment (I : Finset ι) (r : ℕ) (a b : ι → ℝ) (D : ι → ι → ℝ) :=
  ∑ i ∈ distinct I r, tensor r a i * ∑ j ∈ distinct I r, tensor r b j * biclique r D i j

private lemma distinct_sub (I : Finset ι) (r : ℕ) : distinct I r ⊆ tuples I r := filter_subset _ _

private lemma cleanMoment_nonneg {I : Finset ι} (r : ℕ) {a b : ι → ℝ} (ha : ∀ i ∈ I, 0 ≤ a i)
    (hb : ∀ i ∈ I, 0 ≤ b i) {D : ι → ι → ℝ} (hD : ∀ i ∈ I, ∀ j ∈ I, 0 ≤ D i j) :
    0 ≤ cleanMoment I r a b D :=
  sum_nonneg fun _ hi => mul_nonneg (tensor_nn ha (distinct_sub _ _ hi))
    (sum_nonneg fun _ hj => mul_nonneg (tensor_nn hb (distinct_sub _ _ hj)) (prod_nonneg fun l _ =>
      prod_nonneg fun k _ => hD _ (Fintype.mem_piFinset.mp (distinct_sub _ _ hi) l) _
        (Fintype.mem_piFinset.mp (distinct_sub _ _ hj) k)))

private lemma trim_grid {I : Finset ι} {r : ℕ} {a b : ι → ℝ} (ha : ∀ i ∈ I, 0 ≤ a i)
    (hb : ∀ j ∈ I, 0 ≤ b j) {D : ι → ι → ℝ} (hD : ∀ i ∈ I, ∀ j ∈ I, 0 ≤ D i j ∧ D i j ≤ 2)
    (ha' : 0 < ∑ x ∈ I, a x) (hb' : 0 < ∑ x ∈ I, b x)
    {c : ℝ} (hc : 0 ≤ c) (hca : ∀ i ∈ I, a i ≤ c * (∑ x ∈ I, a x))
    (hcb : ∀ j ∈ I, b j ≤ c * (∑ x ∈ I, b x)) :
    moment I r a b D ≤ cleanMoment I r a b D +
      2 * (r : ℝ) ^ 2 * 2 ^ (r * r) * c * ((∑ i ∈ I, a i) * (∑ j ∈ I, b j)) ^ r := by
  let A := (∑ i ∈ I, a i) ^ r
  let B := (∑ i ∈ I, b i) ^ r
  let M := (2 : ℝ) ^ (r * r)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have ht : ∀ i ∈ tuples I r, ∀ j ∈ tuples I r, biclique r D i j ≤ M := by
    intro i hi j hj
    have h (l k : Fin r) := hD _ (Fintype.mem_piFinset.mp hi l) _ (Fintype.mem_piFinset.mp hj k)
    unfold biclique
    refine le_trans (prod_le_prod₀ (fun l _ => prod_nonneg fun k _ => (h l k).1)
      (fun l _ => prod_le_prod₀ (fun k _ => (h l k).1) (fun k _ => (h l k).2))) ?_
    simp only [prod_const, card_univ, Fintype.card_fin, M, pow_mul, le_refl]
  have hs (i) (hi : i ∈ tuples I r) :
      (∑ j ∈ tuples I r, tensor r b j * biclique r D i j) ≤ B * M :=
    (sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (ht i hi j hj)
      (tensor_nn hb hj)).trans_eq (by rw [← sum_mul, tensor_sum])
  have h₁ := trim_sum Function.Injective (fun i hi => tensor_nn ha hi) hs
  have h₂ (i) (hi : i ∈ distinct I r) :
      (∑ j ∈ tuples I r, tensor r b j * biclique r D i j) ≤
      (∑ j ∈ distinct I r, tensor r b j * biclique r D i j) + ((r : ℝ) ^ 2 * (B * c)) * M :=
    (trim_sum Function.Injective (fun j hj => tensor_nn hb hj)
      (ht i (distinct_sub _ _ hi))).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (duplicate_bound hb hb' hc hcb) hM))
  have h₃ := sum_le_sum (s := distinct I r) fun i hi =>
    mul_le_mul_of_nonneg_left (h₂ i hi) (tensor_nn ha (distinct_sub _ _ hi))
  simp only [mul_add, sum_add_distrib] at h₃
  rw [← sum_mul (s := distinct I r)] at h₃
  have h₄ : (∑ i ∈ distinct I r, tensor r a i) ≤ A :=
    (sum_le_sum_of_subset_of_nonneg (distinct_sub I r) fun _ hi _ => tensor_nn ha hi).trans_eq
      (tensor_sum I r a)
  refine h₁.trans ((add_le_add (h₃.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right h₄ (by positivity)))) (mul_le_mul_of_nonneg_right
    (duplicate_bound ha ha' hc hca) (mul_nonneg hB hM))).trans_eq ?_)
  unfold cleanMoment A B M
  ring

private def light (I : Finset ι) (r : ℕ) (a b : ι → ℝ) (η : ℝ) :=
  ∃ c : ℝ, 0 ≤ c ∧ 4 * (r : ℝ) ^ 2 * 2 ^ (r * r) * c ≤ 1 ∧
    (∀ i ∈ I, a i * (∑ j ∈ I, b j) ≤ c * η) ∧ (∀ j ∈ I, (∑ i ∈ I, a i) * b j ≤ c * η)

/- When the two factors have enough mass, a large edge sum forces a large
injective moment. Small masses are absorbed in the additive error. -/
private lemma row_transfer {I : Finset ι} {r : ℕ} (hr : 1 ≤ r) {a b : ι → ℝ} (ha : ∀ i ∈ I, 0 ≤ a i)
    (hb : ∀ j ∈ I, 0 ≤ b j) {D : ι → ι → ℝ} (hD : ∀ i ∈ I, ∀ j ∈ I, 0 ≤ D i j ∧ D i j ≤ 2)
    {η : ℝ} (he : 0 < η) (hl : light I r a b η) :
    edge I a b D ≤ (1 + η) * ((∑ i ∈ I, a i) * (∑ j ∈ I, b j)) + 2 * η +
      (4 / ((1 + η) ^ (r * r) * η ^ (r - 1))) * cleanMoment I r a b D := by
  let A := ∑ i ∈ I, a i
  let B := ∑ i ∈ I, b i
  have ha₀ : 0 ≤ A := sum_nonneg ha
  have hb₀ : 0 ≤ B := sum_nonneg hb
  have hh : edge I a b D ≤ 2 * (A * B) := by
    unfold edge A B
    rw [sum_mul_sum, mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun j hj => ?_
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (hD i hi j hj).2 (hb j hj)) (ha i hi)).trans_eq (by ring)
  have hm := cleanMoment_nonneg r ha hb (D := D) fun i hi j hj => (hD i hi j hj).1
  have hc : 0 ≤ 4 / ((1 + η) ^ (r * r) * η ^ (r - 1)) := by positivity
  change edge I a b D ≤ (1 + η) * (A * B) + 2 * η + _
  by_cases hs : A * B ≤ η
  · exact (hh.trans (mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 2))).trans
      ((le_add_of_nonneg_left (by positivity : 0 ≤ (1 + η) * (A * B))).trans
        (le_add_of_nonneg_right (mul_nonneg hc hm)))
  by_cases hd : edge I a b D ≤ (1 + η) * (A * B)
  · exact hd.trans ((le_add_of_nonneg_right (by positivity : 0 ≤ 2 * η)).trans
      (le_add_of_nonneg_right (mul_nonneg hc hm)))
  have hab : 0 < A * B := he.trans (lt_of_not_ge hs)
  have ha' := pos_of_mul_pos_left hab hb₀
  have hb' := pos_of_mul_pos_right hab ha₀
  have hfull : (1 + η) ^ (r * r) * (A * B) ^ r ≤ moment I r a b D :=
    grid_lower r ha hb (D := D) (fun i hi j hj => (hD i hi j hj).1)
      (by positivity) ha' hb' (le_of_not_ge hd)
  obtain ⟨c, hc₀, hc', hca, hcb⟩ := hl
  have hcη := mul_le_mul_of_nonneg_left (le_of_not_ge hs) hc₀
  have hcA (i : ι) (hi : i ∈ I) : a i ≤ c * A := by
    apply le_of_mul_le_mul_right _ hb'
    rw [mul_assoc]
    exact (hca i hi).trans hcη
  have hcB (i : ι) (hi : i ∈ I) : b i ≤ c * B := by
    apply le_of_mul_le_mul_left _ ha'
    rw [mul_left_comm]
    exact (hcb i hi).trans hcη
  have ht := hfull.trans (trim_grid ha hb hD ha' hb' hc₀ hcA hcB)
  have hstep := mul_le_mul_of_nonneg_right (hc'.trans
    (one_le_pow₀ (n := r * r) (by linarith only [he] : (1 : ℝ) ≤ 1 + η))) (pow_nonneg hab.le r)
  have hg : (1 + η) ^ (r * r) * (A * B) ^ r ≤ 2 * cleanMoment I r a b D := by
    change (1 + η) ^ (r * r) * (A * B) ^ r ≤ cleanMoment I r a b D +
      2 * (r : ℝ) ^ 2 * 2 ^ (r * r) * c * (A * B) ^ r at ht
    linarith only [ht, hstep]
  refine hh.trans (le_add_of_nonneg_of_le (by positivity) ?_)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have hle : η ^ (r - 1) * (A * B) ≤ (A * B) ^ r :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ he.le (le_of_not_ge hs) _) hab.le).trans_eq
      (by rw [← pow_succ, Nat.sub_add_cancel hr])
  have hhh := (mul_le_mul_of_nonneg_left hle (show 0 ≤ (1 + η) ^ (r * r) by positivity)).trans hg
  linarith only [hhh]

/-- Sum of weighted matrix entries over a mixture of product weights, without normalization. -/
def avgEdge (X : Finset α) (I : Finset ι) (w : α → ℝ) (a b : α → ι → ℝ) (D : ι → ι → ℝ) :=
  ∑ x ∈ X, w x * edge I (a x) (b x) D

/-- Mass of the mixture, equivalently the value of `avgEdge` on the constant matrix `1`. -/
def total (X : Finset α) (I : Finset ι) (w : α → ℝ) (a b : α → ι → ℝ) :=
  ∑ x ∈ X, w x * ((∑ i ∈ I, a x i) * (∑ j ∈ I, b x j))

private def mixed (X : Finset α) (I : Finset ι) (r : ℕ) (w : α → ℝ) (a b : α → ι → ℝ)
    (D : ι → ι → ℝ) :=
  ∑ x ∈ X, w x * cleanMoment I r (a x) (b x) D

private lemma transfer {X : Finset α} {I : Finset ι} {r : ℕ} (hr : 1 ≤ r) {a b : α → ι → ℝ}
    {w : α → ℝ} (hw : ∀ x ∈ X, 0 ≤ w x) (ha : ∀ x ∈ X, ∀ i ∈ I, 0 ≤ a x i)
    (hb : ∀ x ∈ X, ∀ j ∈ I, 0 ≤ b x j) {D : ι → ι → ℝ}
    (hD : ∀ i ∈ I, ∀ j ∈ I, 0 ≤ D i j ∧ D i j ≤ 2) {η : ℝ} (he : 0 < η)
    (hl : ∀ x ∈ X, light I r (a x) (b x) η) :
    avgEdge X I w a b D ≤ (1 + η) * total X I w a b + 2 * η * (∑ x ∈ X, w x) +
      (4 / ((1 + η) ^ (r * r) * η ^ (r - 1))) * mixed X I r w a b D := by
  unfold avgEdge total mixed
  simp only [mul_sum (s := X), ← sum_add_distrib]
  refine sum_le_sum fun x hx => ?_
  exact (mul_le_mul_of_nonneg_left (row_transfer hr (ha x hx) (hb x hx) hD he (hl x hx))
    (hw x hx)).trans_eq (by ring)

/-- Sum over `x` of `w x` times the two tuple weights for the same mixture component. -/
def joint (X : Finset α) (r : ℕ) (w : α → ℝ) (a b : α → ι → ℝ) (i j : Fin r → ι) :=
  ∑ x ∈ X, w x * (tensor r (a x) i * tensor r (b x) j)

/-- Squared joint weights summed over pairs of injective tuples and scaled by `|I|^(2r)`.
The two tuples may have entries in common. -/
def jointCost (X : Finset α) (I : Finset ι) (r : ℕ) (w : α → ℝ) (a b : α → ι → ℝ) :=
  (I.card : ℝ) ^ (2 * r) * ∑ i ∈ distinct I r, ∑ j ∈ distinct I r, joint X r w a b i j ^ 2

private lemma mixed_eq (X : Finset α) (I : Finset ι) (r : ℕ) (w : α → ℝ) (a b : α → ι → ℝ)
    (D : ι → ι → ℝ) :
    mixed X I r w a b D =
    ∑ i ∈ distinct I r, ∑ j ∈ distinct I r, joint X r w a b i j * biclique r D i j := by
  unfold mixed cleanMoment joint
  simp only [mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun x _ => by ring

private def uniform (I : Finset ι) (_i : ι) := (I.card : ℝ)⁻¹

private lemma uniform_nn (I : Finset ι) (i : ι) : 0 ≤ uniform I i := by unfold uniform; positivity

private lemma uniform_mass {I : Finset ι} (hi : I.Nonempty) : ∑ i ∈ I, uniform I i = 1 := by
  have h : 0 < (I.card : ℝ) := by exact_mod_cast card_pos.mpr hi
  rw [show uniform I = fun _ => (I.card : ℝ)⁻¹ by rfl, sum_const, nsmul_eq_mul,
    mul_inv_cancel₀ h.ne']

private lemma uniform_moment (I : Finset ι) (r : ℕ) (D : ι → ι → ℝ) :
    moment I r (uniform I) (uniform I) D =
      ((I.card : ℝ) ^ (2 * r))⁻¹ * ∑ i ∈ tuples I r, ∑ j ∈ tuples I r, biclique r D i j := by
  unfold moment tensor uniform
  simp only [prod_const, card_univ, Fintype.card_fin, mul_sum, ←mul_assoc]
  rw [two_mul, pow_add, mul_inv, inv_pow]

/- Cauchy separates the cost of the mixture from the dense matrix moment. -/
private lemma mixed_square {I : Finset ι} (hI : I.Nonempty) (X : Finset α) (r : ℕ) (w : α → ℝ)
    (a b : α → ι → ℝ) {D K : ι → ι → ℝ}
    (hd : ∀ i ∈ I, ∀ j ∈ I, (D i j) ^ 2 ≤ K i j) :
    mixed X I r w a b D ^ 2 ≤ jointCost X I r w a b *
      moment I r (uniform I) (uniform I) K := by
  have hpos : 0 < (I.card : ℝ) := by exact_mod_cast card_pos.mpr hI
  have hs := sum_mul_sq_le_sq_mul_sq (distinct I r ×ˢ distinct I r)
    (fun x => joint X r w a b x.1 x.2) (fun x => biclique r D x.1 x.2)
  simp only [sum_product] at hs
  rw [mixed_eq, uniform_moment, jointCost, mul_mul_mul_comm,
    mul_inv_cancel₀ (by positivity : (I.card : ℝ) ^ (2 * r) ≠ 0), one_mul]
  refine hs.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hk (i) (hi : i ∈ tuples I r) (j) (hj : j ∈ tuples I r) : 0 ≤ biclique r K i j :=
    prod_nonneg fun l _ => prod_nonneg fun k _ => (sq_nonneg _).trans (hd _
      (Fintype.mem_piFinset.mp hi l) _ (Fintype.mem_piFinset.mp hj k))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (distinct_sub I r)
    (fun i hi _ => sum_nonneg fun j hj => hk i hi j hj))
  refine sum_le_sum fun i hi => le_trans ?_ (sum_le_sum_of_subset_of_nonneg (distinct_sub I r)
    (fun j hj _ => hk i (distinct_sub _ _ hi) j hj))
  refine sum_le_sum fun j hj => ?_
  replace hi := distinct_sub I r hi
  replace hj := distinct_sub I r hj
  unfold biclique
  simp only [← prod_pow]
  refine prod_le_prod₀ (fun _ _ => prod_nonneg fun _ _ => sq_nonneg _) ?_
  intro l _
  exact prod_le_prod₀ (fun _ _ => sq_nonneg _) fun k _ => hd _ (Fintype.mem_piFinset.mp hi l)
    _ (Fintype.mem_piFinset.mp hj k)

/-- Bound the bilinear form on tests valued in `[-1, 1]`, normalized by the area `|I|²`.
Negating either test also bounds the form from below. -/
def smallCut (I : Finset ι) (D : ι → ι → ℝ) (δ : ℝ) :=
  ∀ f g : ι → ℝ, (∀ i ∈ I, |f i| ≤ 1) → (∀ i ∈ I, |g i| ≤ 1) →
    (∑ i ∈ I, ∑ j ∈ I, f i * g j * D i j) ≤ δ * (I.card : ℝ) ^ 2

private lemma cut_raise {I : Finset ι} (hi : I.Nonempty) {D : ι → ι → ℝ}
    (hd : ∀ i ∈ I, ∀ j ∈ I, |D i j| ≤ 1) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    {δ : ℝ} (hδ : 0 ≤ δ) (hs : smallCut I D δ) {r : ℕ}
    (hr : ((r * r : ℕ) : ℝ) * 4 ^ (r * r) * (2 * t * δ) ≤ 1) :
    moment I r (uniform I) (uniform I) (fun i j => 1 + t ^ 2 + 2 * t * D i j) ≤
      2 * (1 + t ^ 2) ^ (r * r) := by
  let K (i j : ι) := 1 + t ^ 2 + 2 * t * D i j
  have hκ : ∀ i ∈ I, ∀ j ∈ I, 0 ≤ K i j ∧ K i j ≤ 4 := by
    intro i hi j hj
    obtain ⟨hl, hu⟩ := abs_le.mp (hd i hi j hj)
    dsimp [K]
    constructor
    · nlinarith only [sq_nonneg (1 - t), mul_le_mul_of_nonneg_left hl ht.le]
    · nlinarith only [ht, ht', mul_le_mul_of_nonneg_left hu ht.le]
  have hh : 1 + t ^ 2 ≤ 4 := by nlinarith
  have hl := density_le (fun i _ => uniform_nn I i) (uniform_mass hi) r hκ
    (by positivity : 0 ≤ 1 + t ^ 2) hh (by positivity : 0 ≤ 2 * t * δ)
  have h : moment I r (uniform I) (uniform I) K ≤
      (1 + t ^ 2) ^ (r * r) + ((r * r : ℕ) : ℝ) * 4 ^ (r * r) * (2 * t * δ) := by
    apply hl
    intro f g hf hg
    have hp : 0 < (I.card : ℝ) := by exact_mod_cast card_pos.mpr hi
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left (hs f g hf hg)
      (by positivity : 0 ≤ 2 * t * ((I.card : ℝ)⁻¹) ^ 2)).trans_eq ?_)
    · simp only [mul_sum]
      refine le_of_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_)
      unfold uniform K
      ring
    · field_simp
  have h1 : 1 ≤ (1 + t ^ 2) ^ (r * r) := one_le_pow₀ (by linarith only [sq_nonneg t])
  exact h.trans (by linarith only [h1, hr])

private lemma expand_edge (X : Finset α) (I : Finset ι) (w : α → ℝ) (a b : α → ι → ℝ)
    (D : ι → ι → ℝ) (t : ℝ) :
    avgEdge X I w a b (fun i j => 1 + t * D i j) =
      total X I w a b + t * avgEdge X I w a b D := by
  unfold avgEdge total edge
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_mul_sum]
  simp only [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/- Test the nonnegative matrix 1 + t D. Its entrywise square is bounded by
1 + t² + 2t D, so a single cut estimate controls the dense moment. -/
private lemma bias_bound {I : Finset ι} {X : Finset α} (hi : I.Nonempty) {a b : α → ι → ℝ}
    {w : α → ℝ} (hw : ∀ x ∈ X, 0 ≤ w x) (ha : ∀ x ∈ X, ∀ i ∈ I, 0 ≤ a x i)
    (hb : ∀ x ∈ X, ∀ j ∈ I, 0 ≤ b x j) {D : ι → ι → ℝ}
    (hd : ∀ i ∈ I, ∀ j ∈ I, |D i j| ≤ 1) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    {δ : ℝ} (hδ : 0 ≤ δ) (hs : smallCut I D δ) {r : ℕ} (hr : 1 ≤ r)
    (hδr : ((r * r : ℕ) : ℝ) * 4 ^ (r * r) * (2 * t * δ) ≤ 1)
    (hl : ∀ x ∈ X, light I r (a x) (b x) (t ^ 2))
    (hc : 32 * jointCost X I r w a b ≤ (1 + t ^ 2) ^ (r * r) * ((t ^ 2) ^ r) ^ 2) :
    avgEdge X I w a b D ≤ t * (total X I w a b + 2 * (∑ x ∈ X, w x) + 1) := by
  have h₁ (i) (h : i ∈ I) (j) (hj : j ∈ I) :
      0 ≤ 1 + t * D i j ∧ 1 + t * D i j ≤ 2 := by
    obtain ⟨h1, h2⟩ := abs_le.mp (hd i h j hj)
    constructor <;> nlinarith only [mul_le_mul_of_nonneg_left h1 ht.le,
      mul_le_mul_of_nonneg_left h2 ht.le, ht']
  have h₂ (i) (h : i ∈ I) (j) (hj : j ∈ I) :
      (1 + t * D i j) ^ 2 ≤ 1 + t ^ 2 + 2 * t * D i j := by
    have h' := pow_le_pow_left₀ (abs_nonneg _) (hd i h j hj) 2
    rw [sq_abs, one_pow] at h'
    linarith only [mul_le_mul_of_nonneg_left h' (sq_nonneg t)]
  have htot := transfer hr hw ha hb h₁ (sq_pos_of_pos ht) hl
  rw [expand_edge] at htot
  have hcost : 0 ≤ jointCost X I r w a b := by unfold jointCost; positivity
  have hle := (mixed_square hi X r w a b h₂).trans
    (mul_le_mul_of_nonneg_left (cut_raise hi hd ht ht' hδ hs hδr) hcost)
  have hh := mixed_rate hr ht hc hle
  apply le_of_mul_le_mul_left _ ht
  linarith only [hh, htot]

private lemma light_of_cap {I : Finset ι} {a b : ι → ℝ} {r : ℕ} (hr : 1 ≤ r)
    {η L : ℝ} (hL : 0 ≤ L) (hi : I.Nonempty)
    (ha : ∀ i ∈ I, 0 ≤ a i ∧ a i ≤ L / I.card)
    (hb : ∀ j ∈ I, 0 ≤ b j ∧ b j ≤ L / I.card)
    (hsize : 4 * (r : ℝ) ^ 2 * 2 ^ (r * r) * L ^ 2 ≤ η * I.card) :
    light I r a b η := by
  have hn : 0 < (I.card : ℝ) := by exact_mod_cast card_pos.mpr hi
  have hp : 0 < 4 * (r : ℝ) ^ 2 * 2 ^ (r * r) := by positivity
  have hbound {w : ι → ℝ} (h : ∀ i ∈ I, 0 ≤ w i ∧ w i ≤ L / I.card) :
      (∑ i ∈ I, w i) ≤ L := by
    refine (sum_le_sum fun i hi => (h i hi).2).trans_eq ?_
    rw [sum_const, nsmul_eq_mul]
    field_simp
  have h : L / I.card * L ≤ (4 * (r : ℝ) ^ 2 * 2 ^ (r * r))⁻¹ * η := by
    rw [div_mul_eq_mul_div, ← div_eq_inv_mul, div_le_div_iff₀ hn hp]
    linarith only [hsize]
  refine ⟨_, inv_nonneg.mpr hp.le, (mul_inv_cancel₀ hp.ne').le, fun i hi =>
    (mul_le_mul (ha i hi).2 (hbound hb) (sum_nonneg fun j hj => (hb j hj).1)
      (by positivity)).trans h, fun j hj => ?_⟩
  rw [mul_comm]
  exact (mul_le_mul (hb j hj).2 (hbound ha)
    (sum_nonneg fun i hi => (ha i hi).1) (by positivity)).trans h

/-- A small cut bound transfers to a mixture of capped product weights.

Fix a tolerance `t ∈ (0, 1]` and a growth bound `(C r^k)^r` for the joint cost.
For each sufficiently large order `r` there is a cut tolerance `δ > 0` independent of
the index sets. Each atom of a factor has mass at most `L / |I|`. The size condition
on `I` controls the error from repeated indices. The conclusion is one-sided and
does not require any of the weights to have unit mass. -/
theorem small_bias {C t : ℝ} (hc : 0 < C) (ht : 0 < t) (ht' : t ≤ 1) (k : ℕ) :
    ∀ᶠ r : ℕ in atTop, ∃ δ : ℝ, 0 < δ ∧
      ∀ {ι α : Type} (I : Finset ι) (X : Finset α), I.Nonempty →
      ∀ (w : α → ℝ) (a b : α → ι → ℝ) (L : ℝ), 0 ≤ L →
      (∀ x ∈ X, 0 ≤ w x) → (∀ x ∈ X, ∀ i ∈ I, 0 ≤ a x i ∧ a x i ≤ L / I.card) →
      (∀ x ∈ X, ∀ j ∈ I, 0 ≤ b x j ∧ b x j ≤ L / I.card) →
      4 * (r : ℝ) ^ 2 * 2 ^ (r * r) * L ^ 2 ≤ t ^ 2 * I.card →
      jointCost X I r w a b ≤ (C * (r : ℝ) ^ k) ^ r →
      ∀ D : ι → ι → ℝ, (∀ i ∈ I, ∀ j ∈ I, |D i j| ≤ 1) → smallCut I D δ →
        avgEdge X I w a b D ≤ t * (total X I w a b + 2 * (∑ x ∈ X, w x) + 1) := by
  filter_upwards [choose_order k hc ht] with r hr
  obtain ⟨hr, hc'⟩ := hr
  let δ := (((r * r : ℕ) : ℝ) * 4 ^ (r * r) * (2 * t))⁻¹
  have hp : 0 < ((r * r : ℕ) : ℝ) * 4 ^ (r * r) * (2 * t) := by positivity
  have hδ := inv_pos.mpr hp
  refine ⟨δ, hδ, ?_⟩
  intro ι α I X hi w a b L hL hw ha hb hsize hcost D hd hs
  exact bias_bound hi hw (fun x hx i hi => (ha x hx i hi).1)
    (fun x hx j hj => (hb x hx j hj).1) hd ht ht' hδ.le hs hr
    (by rw [← mul_assoc]; exact (mul_inv_cancel₀ hp.ne').le)
    (fun x hx => light_of_cap hr hL hi (ha x hx) (hb x hx) hsize)
    ((mul_le_mul_of_nonneg_left hcost (by norm_num : (0 : ℝ) ≤ 32)).trans hc')

/-- Sum of products along rows over an ordered tuple of columns, with row weight `w`.
The empty tuple has value `w * B.card`. -/
def columnMoment (B : Finset α) (w : ℝ) (K : α → ι → ℝ) (k : ℕ) (i : Fin k → ι) :=
  ∑ m ∈ B, w * ∏ l, K m (i l)

/-- Weighted sum of one column. -/
def columnSum (B : Finset α) (w : ℝ) (K : α → ι → ℝ) (i : ι) :=
  ∑ m ∈ B, w * K m i

/-- Weighted inner product of two columns, including the case of equal columns. -/
def columnPair (B : Finset α) (w : ℝ) (K : α → ι → ℝ) (i j : ι) :=
  ∑ m ∈ B, w * (K m i * K m j)

private def overlap (J : Finset ι) (K : α → ι → ℝ) (z : α × α) :=
  (∑ h ∈ J, K z.1 h * K z.2 h) / (J.card : ℝ)

/- Exchange the row pair and the column tuple. Averaging the square over tuples
gives a power of a single row inner product. -/
private lemma gram_eq (B : Finset α) (w : ℝ) (K : α → ι → ℝ) (J : Finset ι) (k : ℕ) :
    (∑ i ∈ tuples J k, (columnMoment B w K k i) ^ 2) / (J.card : ℝ) ^ k =
      ∑ z ∈ B ×ˢ B, w ^ 2 * (overlap J K z) ^ k := by
  have h (i : Fin k → ι) : (columnMoment B w K k i) ^ 2 =
      ∑ z ∈ B ×ˢ B, w ^ 2 * ∏ l, (K z.1 (i l) * K z.2 (i l)) := by
    rw [columnMoment, sq, sum_mul, sum_product]
    refine sum_congr rfl fun m _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [prod_mul_distrib]
    ring
  simp_rw [h]
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun z _ => ?_
  rw [← mul_sum, overlap, div_pow, ← mul_div_assoc]
  exact congrArg (fun a : ℝ => w ^ 2 * a / (J.card : ℝ) ^ k)
    (tensor_sum J k (fun h => K z.1 h * K z.2 h))

private lemma gram_two (B : Finset α) (w : ℝ) (K : α → ι → ℝ) (J : Finset ι) :
    (∑ i ∈ J, ∑ j ∈ J, (columnPair B w K i j) ^ 2) / (J.card : ℝ) ^ 2 =
      ∑ z ∈ B ×ˢ B, w ^ 2 * (overlap J K z) ^ 2 := by
  have h (i j : ι) : (columnPair B w K i j) ^ 2 =
      ∑ z ∈ B ×ˢ B, w ^ 2 * ((K z.1 i * K z.2 i) * (K z.1 j * K z.2 j)) := by
    rw [columnPair, sq, sum_mul, sum_product]
    refine sum_congr rfl fun m _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun n _ => ?_
    ring
  simp_rw [h]
  simp_rw [sum_comm (s := J) (t := B ×ˢ B)]
  rw [sum_div]
  refine sum_congr rfl fun z _ => ?_
  rw [overlap, div_pow, ← mul_div_assoc, sq (∑ h ∈ J, _), sum_mul]
  simp only [mul_sum]

private lemma gram_one (B : Finset α) (w : ℝ) (K : α → ι → ℝ) (J : Finset ι) :
    (∑ i ∈ J, (columnSum B w K i) ^ 2) / (J.card : ℝ) =
      ∑ z ∈ B ×ˢ B, w ^ 2 * overlap J K z := by
  have h (i : ι) : (columnSum B w K i) ^ 2 =
      ∑ z ∈ B ×ˢ B, w ^ 2 * (K z.1 i * K z.2 i) := by
    rw [columnSum, sq, sum_mul, sum_product]
    refine sum_congr rfl fun m _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun n _ => ?_
    ring
  simp_rw [h]
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun z _ => ?_
  rw [← mul_sum, overlap, ← mul_div_assoc]

private lemma first_eq (B : Finset α) (w : ℝ) (K : α → ι → ℝ) (J : Finset ι) (k : ℕ) :
    (∑ i ∈ tuples J k, columnMoment B w K k i) / (J.card : ℝ) ^ k =
      ∑ m ∈ B, w * ((∑ h ∈ J, K m h) / (J.card : ℝ)) ^ k := by
  unfold columnMoment
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun m _ => ?_
  rw [← mul_sum, div_pow, ← mul_div_assoc]
  exact congrArg (fun a : ℝ => w * a / (J.card : ℝ) ^ k) (tensor_sum J k (K m))

private lemma first_power {B : Finset α} {w δ : ℝ} {K : α → ι → ℝ} {J : Finset ι}
    (hh : 0 < J.card) (hw : 0 ≤ w) (hk : ∀ m ∈ B, ∀ h ∈ J, 0 ≤ K m h)
    (h₁ : (J.card : ℝ) * (w * B.card - δ) ≤ ∑ i ∈ J, columnSum B w K i) (k : ℕ) :
    w * B.card - k * δ ≤ (∑ i ∈ tuples J k, columnMoment B w K k i) / (J.card : ℝ) ^ k := by
  rw [first_eq]
  let a (m : α) := (∑ h ∈ J, K m h) / (J.card : ℝ)
  have ha : w * B.card - δ ≤ ∑ m ∈ B, w * a m := by
    simp only [a, ← mul_div_assoc, ← sum_div]
    rw [le_div_iff₀' (by positivity)]
    unfold columnSum at h₁
    rw [sum_comm] at h₁
    simpa only [mul_sum] using h₁
  have hb : (∑ m ∈ B, (w + (k : ℝ) * (w * a m - w))) ≤
      ∑ m ∈ B, w * (a m) ^ k := by
    refine sum_le_sum fun m hm => ?_
    have hp : 0 ≤ a m := div_nonneg (sum_nonneg (hk m hm)) (by positivity)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (one_add_mul_sub_le_pow (show -1 ≤ a m by linarith) k) hw)
    ring
  rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul] at hb
  refine le_trans ?_ hb
  linarith only [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) k)]

private lemma gram_gap {B : Finset α} {w δ : ℝ} {K : α → ι → ℝ} {J : Finset ι}
    (hh : 0 < J.card) (hw : 0 ≤ w)
    (h₁ : (J.card : ℝ) * (w * B.card - δ) ≤ ∑ i ∈ J, columnSum B w K i)
    (h₂ : (∑ i ∈ J, ∑ j ∈ J, (columnPair B w K i j) ^ 2) ≤
       ((w * B.card) ^ 2 + δ) * (J.card : ℝ) ^ 2) :
    (∑ z ∈ B ×ˢ B, w ^ 2 * (overlap J K z - 1) ^ 2) ≤ (1 + 4 * (w * B.card)) * δ := by
  have hlow : (w * B.card) ^ 2 - 2 * (w * B.card) * δ ≤
      ∑ z ∈ B ×ˢ B, w ^ 2 * overlap J K z := by
    rw [← gram_one, le_div_iff₀ (by positivity)]
    have ha : (∑ i ∈ J, (2 * (w * B.card) * columnSum B w K i - (w * B.card) ^ 2)) ≤
        ∑ i ∈ J, (columnSum B w K i) ^ 2 := by
      refine sum_le_sum fun i _ => ?_
      nlinarith only [sq_nonneg (columnSum B w K i - w * B.card)]
    rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at ha
    linarith only [ha, mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 2 * (w * B.card))]
  have hhigh : (∑ z ∈ B ×ˢ B, w ^ 2 * (overlap J K z) ^ 2) ≤ (w * B.card) ^ 2 + δ := by
    rw [← gram_two, div_le_iff₀ (by positivity)]
    exact h₂
  have heq (z : α × α) : w ^ 2 * (overlap J K z - 1) ^ 2 =
      w ^ 2 * (overlap J K z) ^ 2 - 2 * (w ^ 2 * overlap J K z) + w ^ 2 := by ring
  simp_rw [heq]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum _ _ (2 : ℝ), sum_const, nsmul_eq_mul,
    card_product, Nat.cast_mul]
  linarith only [hhigh, hlow]

/- Near one, use the quadratic error. Far from one, use the higher moment. -/
private lemma scalar_power (k : ℕ) {x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) :
    x ^ k ≤ 1 + ((k : ℝ) ^ 2 / t) * (x - 1) ^ 2 + t * x ^ (2 * k) := by
  by_cases hx' : 1 ≤ x
  · have hu : x ^ k - 1 ≤ (k : ℝ) * x ^ k * (x - 1) := by
      induction k with
      | zero => simp
      | succ k ih =>
        have h : x ^ k ≤ x ^ (k + 1) := pow_le_pow_right₀ hx' (Nat.le_succ k)
        rw [Nat.cast_succ]
        linarith only [ih, mul_le_mul_of_nonneg_right h
          (by positivity : 0 ≤ ((k : ℝ) + 1) * (x - 1)), pow_succ x k]
    have hv : (k : ℝ) * x ^ k * (x - 1) ≤ ((k : ℝ) ^ 2 / t) * (x - 1) ^ 2 + t * x ^ (2 * k) := by
      rw [mul_comm 2 k, pow_mul]
      field_simp
      nlinarith only [sq_nonneg ((k : ℝ) * (x - 1) - t * x ^ k),
        mul_nonneg (show 0 ≤ (k : ℝ) * t * x ^ k by positivity) (sub_nonneg.mpr hx')]
    linarith only [hu, hv]
  · exact (pow_le_one₀ hx (le_of_not_ge hx')).trans
      (le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity))

private lemma second_power {B : Finset α} {w t C δ : ℝ} {K : α → ι → ℝ} {J : Finset ι}
    (k : ℕ) (hh : 0 < J.card) (hw : 0 ≤ w) (hk : ∀ m ∈ B, ∀ h ∈ J, 0 ≤ K m h)
    (ht : 0 < t) (hd : 0 < δ) (hm : w * B.card ≤ C)
    (h₁ : (J.card : ℝ) * (w * B.card - δ) ≤ ∑ i ∈ J, columnSum B w K i)
    (h₂ : (∑ i ∈ J, ∑ j ∈ J, (columnPair B w K i j) ^ 2) ≤
       ((w * B.card) ^ 2 + δ) * (J.card : ℝ) ^ 2)
    (hhigher : (∑ i ∈ tuples J (2 * k), (columnMoment B w K (2 * k) i) ^ 2) ≤
      C * (J.card : ℝ) ^ (2 * k)) :
    (∑ i ∈ tuples J k, (columnMoment B w K k i) ^ 2) / (J.card : ℝ) ^ k ≤
      (w * B.card) ^ 2 + ((k : ℝ) ^ 2 / t) * ((1 + 4 * C) * δ) + t * C := by
  have hu : (∑ z ∈ B ×ˢ B, w ^ 2 * (overlap J K z) ^ (2 * k)) ≤ C := by
    rw [← gram_eq, div_le_iff₀ (by positivity)]
    exact hhigher
  have hl : (∑ z ∈ B ×ˢ B, w ^ 2 * (overlap J K z - 1) ^ 2) ≤ (1 + 4 * C) * δ :=
    (gram_gap hh hw h₁ h₂).trans (by gcongr)
  rw [gram_eq]
  calc
    _ ≤ ∑ z ∈ B ×ˢ B, (w ^ 2 + ((k : ℝ) ^ 2 / t) * (w ^ 2 * (overlap J K z - 1) ^ 2) +
          t * (w ^ 2 * (overlap J K z) ^ (2 * k))) := by
      refine sum_le_sum fun z hz => ?_
      obtain ⟨ha, hb⟩ := mem_product.mp hz
      have hx : 0 ≤ overlap J K z :=
        div_nonneg (sum_nonneg fun h h' => mul_nonneg (hk _ ha h h') (hk _ hb h h'))
          (Nat.cast_nonneg _)
      exact (mul_le_mul_of_nonneg_left (scalar_power k hx ht) (sq_nonneg w)).trans_eq (by ring)
    _ ≤ _ := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum _ _ ((k : ℝ) ^ 2 / t), ← mul_sum _ _ t,
        sum_const, nsmul_eq_mul, card_product, Nat.cast_mul]
      exact add_le_add (add_le_add (by right; ring)
        (mul_le_mul_of_nonneg_left hl (by positivity))) (mul_le_mul_of_nonneg_left hu ht.le)

/-- Lift first and second column estimates to mean-square concentration at order `k`.

For a nonnegative matrix with common row weight `w`, write `μ = w * B.card`.
Assume the average column sum is at least `μ - δ` and the mean square of the
column inner products is at most `μ² + δ`. If both `μ` and the mean square at
order `2*k` are bounded by `C`, the mean squared deviation at order `k` from `μ`
is at most `ε`. All tuples allow repeats and `δ` is independent of both dimensions. -/
theorem moment_lift (k : ℕ) {C ε : ℝ} (hc : 0 < C) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {α ι : Type} (B : Finset α) (w : ℝ) (K : α → ι → ℝ) (J : Finset ι),
      0 < J.card → 0 ≤ w → (∀ m ∈ B, ∀ h ∈ J, 0 ≤ K m h) → w * B.card ≤ C →
      (J.card : ℝ) * (w * B.card - δ) ≤ ∑ i ∈ J, columnSum B w K i →
      (∑ i ∈ J, ∑ j ∈ J, (columnPair B w K i j) ^ 2) ≤ ((w * B.card) ^ 2 + δ) * (J.card : ℝ) ^ 2 →
      (∑ i ∈ tuples J (2 * k), (columnMoment B w K (2 * k) i) ^ 2) ≤ C * (J.card : ℝ) ^ (2 * k) →
      (∑ i ∈ tuples J k, (columnMoment B w K k i - w * B.card) ^ 2) ≤ ε * (J.card : ℝ) ^ k := by
  let t := ε / (2 * C)
  have ht : 0 < t := by unfold t; positivity
  let A := 1 + ((k : ℝ) ^ 2 / t) * (1 + 4 * C) + 2 * C * k
  have ha : 0 < A := by unfold A; positivity
  let δ := ε / (2 * A)
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨δ, hd, ?_⟩
  intro α ι B w K J hh hw hk hm h₁ h₂ hhigher
  have hp : 0 < (J.card : ℝ) ^ k := by positivity
  have hfirst := (le_div_iff₀ hp).mp (first_power hh hw hk h₁ k)
  have hsecond := (div_le_iff₀ hp).mp (second_power k hh hw hk ht hd hm h₁ h₂ hhigher)
  have hcoef :
      ((k : ℝ) ^ 2 / t) * ((1 + 4 * C) * δ) + t * C + 2 * (w * B.card) * k * δ ≤ ε := by
    have ht' : t * C = ε / 2 := by unfold t; field_simp
    have hd' : A * δ = ε / 2 := by unfold δ; field_simp
    unfold A at hd'
    linarith only [ht', hd', hd, mul_le_mul_of_nonneg_right hm
      (by positivity : 0 ≤ (k : ℝ) * δ)]
  have heq (z : ℝ) : (z - w * B.card) ^ 2 =
      z ^ 2 - 2 * (w * B.card) * z + (w * B.card) ^ 2 := by ring
  have hcard : ((tuples J k).card : ℝ) = (J.card : ℝ) ^ k := by simp [tuples]
  simp_rw [heq]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum _ _ (2 * (w * B.card)), sum_const,
    nsmul_eq_mul, hcard]
  linarith only [hsecond, mul_le_mul_of_nonneg_right hcoef hp.le,
    mul_le_mul_of_nonneg_left hfirst (by positivity : 0 ≤ 2 * (w * B.card))]

end
end GoldbachCircleToolkit.FiniteMatrixBias
