import Mathlib
import GoldbachCircleToolkit.SynchronizedGramKit
import GoldbachCircleToolkit.WeightedScoreCoverKit

/-!
# Halved Gram weights, partitions, triangle-free supports and coherent lists

This module extends `SynchronizedGramKit`. That kit shows that factors
`1 + gram v` keep the quadratic form nonnegative and increase the mass. Here the
factors are halved, which turns them into weights in `[0, 1]`, and the mass
bounds are applied to arbitrary kernels with nonnegative quadratic form.

* `halfWeight V` is the entrywise product of `(1 + gram v) / 2` over a list `V`.
  With rows of norm at most one it takes values in `[0, 1]`
  (`halfWeight_mem_Icc`). For every kernel `K` with nonnegative form,
  `mass K ≤ 2 ^ V.length * mass (K * halfWeight V)`.
* `mass_le_card_mul_parts`: a partition of unity into `q` pieces keeps at least
  a `1 / q` share of the mass of a kernel with nonnegative form. Special cases
  are `q`-colourings (`mass_le_card_mul_monochromatic`) and cuts
  (`mass_le_two_mul_uncut`).
* `weighted_mantel`: a symmetric triangle-free relation carries at most half of
  `(∑ v) ^ 2` for nonnegative vertex weights `v`. Hence a completely positive
  kernel (a Gram kernel of nonnegative features) keeps at least half of its mass
  off a triangle-free relation (`mass_le_two_mul_off_of_completelyPositive`).
  Halved products of nonnegative features are completely positive
  (`completelyPositive_halfWeight`), and so are halved products of signed tests
  with values in `[-1, 1]` (`completelyPositive_halfWeight_of_bounded_profiles`).
* `cycleWeight_counterexample`: a nonnegative positive semidefinite weight on
  five points, with entries in `[0, 1]`, keeps only `5 / 11` of its mass off the
  5-cycle. Complete positivity cannot be weakened to positive semidefiniteness.
* `sq_entry_le`, `comp_le_of_dominated`, `sq_le_diag_of_sub_rankOne`,
  `sq_sum_le_mass_on` and `triangle_mass` are the finite steps of a
  top-eigenvector localization. The spectral inputs are hypotheses.
* `heavy_points_span` and `exists_exact_sum` give the parity argument for sign
  words in a vector space over `ZMod 2`.
* `coherent_list_card_abs`, `frame_count` and `frame_count_subspace` count
  vectors with a large response to a common probe.

Original formalization by JasperHuwww (ProofMesh member) with Claude. Apache-2.0.
-/

open Finset

namespace GoldbachCircleToolkit.SynchronizedGramWeights

open GoldbachCircleToolkit.SynchronizedGram

variable {I J : Type*} [Fintype I] [Fintype J]

/-! ## Halved Gram weights -/

omit [Fintype I] in
/-- Rows of norm at most one have Gram entries in `[-1, 1]`. -/
theorem abs_gram_le_one (v : I → J → ℝ) (hv : ∀ i, gram v i i ≤ 1) (i j : I) :
    |gram v i j| ≤ 1 := by
  have cs := sum_mul_sq_le_sq_mul_sq (univ : Finset J) (v i) (v j)
  have hi : (∑ x, v i x ^ 2) ≤ 1 := by simpa [gram, sq] using hv i
  have hj : (∑ x, v j x ^ 2) ≤ 1 := by simpa [gram, sq] using hv j
  have h0i : 0 ≤ ∑ x, v i x ^ 2 := sum_nonneg fun x _ => sq_nonneg _
  have h0j : 0 ≤ ∑ x, v j x ^ 2 := sum_nonneg fun x _ => sq_nonneg _
  have : gram v i j ^ 2 ≤ 1 := by
    unfold gram
    nlinarith [mul_le_mul hi hj h0j zero_le_one]
  exact (sq_le_one_iff_abs_le_one _).1 this

/-- The entrywise product of `(1 + gram v) / 2` over a list of feature maps. -/
noncomputable def halfWeight (V : List (I → J → ℝ)) (i j : I) : ℝ :=
  (V.map (fun v => (1 + gram v i j) / 2)).prod

omit [Fintype I] in
theorem halfWeight_eq (V : List (I → J → ℝ)) (i j : I) :
    halfWeight V i j = (V.map (fun v => 1 + gram v i j)).prod / 2 ^ V.length := by
  induction V with
  | nil => simp [halfWeight]
  | cons v vs ih =>
    simp only [halfWeight] at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons,
      List.length_cons, pow_succ]
    field_simp

omit [Fintype I] in
/-- With rows of norm at most one every factor lies in `[0, 1]`. -/
theorem halfWeight_mem_Icc (V : List (I → J → ℝ))
    (hV : ∀ v ∈ V, ∀ i, gram v i i ≤ 1) (i j : I) :
    0 ≤ halfWeight V i j ∧ halfWeight V i j ≤ 1 := by
  induction V with
  | nil => simp [halfWeight]
  | cons v vs ih =>
    have hv := abs_le.1 (abs_gram_le_one v (hV v (by simp)) i j)
    obtain ⟨h0, h1⟩ := ih (fun w hw => hV w (by simp [hw]))
    simp only [halfWeight] at h0 h1 ⊢
    rw [List.map_cons, List.prod_cons]
    have a0 : 0 ≤ (1 + gram v i j) / 2 := by linarith
    have a1 : (1 + gram v i j) / 2 ≤ 1 := by linarith
    exact ⟨mul_nonneg a0 h0, by nlinarith⟩

theorem quadNonneg_smul {K : I → I → ℝ} (h : QuadNonneg K) {c : ℝ} (hc : 0 ≤ c) :
    QuadNonneg (fun i j => c * K i j) := by
  intro a
  have e : ∑ i, ∑ j, a i * a j * (c * K i j) = c * ∑ i, ∑ j, a i * a j * K i j := by
    simp only [mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [e]
  exact mul_nonneg hc (h a)

/-- Multiplying by halved Gram factors keeps the quadratic form nonnegative. -/
theorem quadNonneg_mul_halfWeight {K : I → I → ℝ} (h : QuadNonneg K)
    (V : List (I → J → ℝ)) : QuadNonneg (fun i j => K i j * halfWeight V i j) := by
  have hp := quadNonneg_smul (tilt_list V h).1 (c := 1 / 2 ^ V.length) (by positivity)
  convert hp using 3 with i j
  rw [halfWeight_eq]
  ring

/-- The halved weights lose at most a factor `2 ^ V.length` of mass. -/
theorem mass_le_mul_halfWeight {K : I → I → ℝ} (h : QuadNonneg K)
    (V : List (I → J → ℝ)) :
    mass K ≤ 2 ^ V.length * mass (fun i j => K i j * halfWeight V i j) := by
  have hm := (tilt_list V h).2
  have e : 2 ^ V.length * mass (fun i j => K i j * halfWeight V i j) =
      mass (fun i j => K i j * (V.map (fun v => 1 + gram v i j)).prod) := by
    simp only [mass, mul_sum, halfWeight_eq]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    field_simp
  rw [e]
  exact hm

theorem quadNonneg_halfWeight (V : List (I → J → ℝ)) :
    QuadNonneg (halfWeight V) := by
  simpa using quadNonneg_mul_halfWeight (ones (I := I)) V

/-- Mean at least `2 ^ (-m)` for `m` halved factors. -/
theorem card_sq_le_mass_halfWeight (V : List (I → J → ℝ)) :
    (Fintype.card I : ℝ) ^ 2 ≤ 2 ^ V.length * mass (halfWeight V) := by
  have h := mass_le_mul_halfWeight (ones (I := I)) V
  simpa [mass, sq, nsmul_eq_mul] using h

/-! ## Positive semidefinite kernels -/

theorem quad_two_point [DecidableEq I] (M : I → I → ℝ) (i j : I) (x : ℝ) :
    ∑ k, ∑ l, ((if k = i then x else 0) + (if k = j then 1 else 0)) *
      ((if l = i then x else 0) + (if l = j then 1 else 0)) * M k l =
    M i i * (x * x) + (M i j + M j i) * x + M j j := by
  simp only [add_mul, mul_add, ite_mul, mul_ite, zero_mul, mul_zero, sum_add_distrib,
    sum_ite_eq', mem_univ, ite_true]
  ring

theorem diag_nonneg {M : I → I → ℝ} (h : QuadNonneg M) (i : I) : 0 ≤ M i i := by
  classical
  have := h (fun k => if k = i then 1 else 0)
  simpa [ite_mul, mul_ite] using this

/-- Two-point Cauchy-Schwarz for a symmetric kernel with nonnegative form. -/
theorem sq_entry_le {M : I → I → ℝ} (h : QuadNonneg M) (hs : ∀ i j, M i j = M j i)
    (i j : I) : M i j ^ 2 ≤ M i i * M j j := by
  classical
  have hq : ∀ x : ℝ, 0 ≤ M i i * (x * x) + (M i j + M j i) * x + M j j := fun x => by
    rw [← quad_two_point]
    exact h _
  have hd := discrim_le_zero hq
  rw [discrim, hs j i] at hd
  nlinarith

/-- If `W * W ≤ c • W` as quadratic forms, every completion weight is at most `c`.
The kernel is symmetric with diagonal at most one. -/
theorem comp_le_of_dominated {W : I → I → ℝ} (hs : ∀ i j, W i j = W j i)
    (hd : ∀ i, W i i ≤ 1) {c : ℝ} (hc : 0 ≤ c)
    (hdom : QuadNonneg (fun i j => c * W i j - ∑ k, W i k * W k j)) (i j : I) :
    ∑ k, W i k * W k j ≤ c := by
  have hgram : ∀ i j, ∑ k, W i k * W k j = gram W i j := fun i j =>
    sum_congr rfl fun k _ => by rw [hs k j]
  have hpos : QuadNonneg (gram W) := by
    have := (ones (I := I)).times_gram W
    intro a
    simpa using this a
  have hsym : ∀ i j, gram W i j = gram W j i := fun i j =>
    sum_congr rfl fun _ _ => mul_comm _ _
  have hii : ∀ i, gram W i i ≤ c := fun i => by
    have h1 := diag_nonneg hdom i
    have h2 := hd i
    rw [hgram] at h1
    nlinarith
  have hcs := sq_entry_le hpos hsym i j
  have h0j := diag_nonneg hpos j
  have : gram W i j ^ 2 ≤ c ^ 2 := by
    nlinarith [mul_le_mul (hii i) (hii j) h0j hc]
  rw [hgram]
  exact (abs_le_of_sq_le_sq' this hc).2

/-! ## Partitions of unity and cuts -/

/-- Pigeonhole for nonnegative quadratic forms. If `f c` is a partition of unity
indexed by `C`, the pieces keep at least a `1 / card C` share of the mass. -/
theorem mass_le_card_mul_parts {C : Type*} [Fintype C] {W : I → I → ℝ}
    (h : QuadNonneg W) (f : C → I → ℝ) (hf : ∀ i, ∑ c, f c i = 1) :
    mass W ≤ Fintype.card C * ∑ c, ∑ i, ∑ j, f c i * f c j * W i j := by
  have hsum : 0 ≤ ∑ c, ∑ d, ∑ i, ∑ j, (f c i - f d i) * (f c j - f d j) * W i j :=
    sum_nonneg fun c _ => sum_nonneg fun d _ => h (fun i => f c i - f d i)
  have inner : ∀ i j, ∑ c, ∑ d, (f c i - f d i) * (f c j - f d j) =
      2 * (Fintype.card C * ∑ c, f c i * f c j) - 2 := fun i j => by
    have e : ∀ c d, (f c i - f d i) * (f c j - f d j) =
        f c i * f c j + f d i * f d j - f c i * f d j - f d i * f c j := fun c d => by ring
    simp only [e, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
      ← mul_sum, ← sum_mul, hf]
    ring
  have swap : ∑ c, ∑ d, ∑ i, ∑ j, (f c i - f d i) * (f c j - f d j) * W i j =
      ∑ i, ∑ j, (∑ c, ∑ d, (f c i - f d i) * (f c j - f d j)) * W i j := by
    simp only [sum_mul]
    calc _ = ∑ c, ∑ i, ∑ d, ∑ j, (f c i - f d i) * (f c j - f d j) * W i j :=
          sum_congr rfl fun c _ => sum_comm
      _ = ∑ c, ∑ i, ∑ j, ∑ d, (f c i - f d i) * (f c j - f d j) * W i j :=
          sum_congr rfl fun c _ => sum_congr rfl fun i _ => sum_comm
      _ = ∑ i, ∑ c, ∑ j, ∑ d, (f c i - f d i) * (f c j - f d j) * W i j := sum_comm
      _ = _ := sum_congr rfl fun i _ => sum_comm
  have swap2 : ∑ c, ∑ i, ∑ j, f c i * f c j * W i j =
      ∑ i, ∑ j, (∑ c, f c i * f c j) * W i j := by
    simp only [sum_mul]
    calc _ = ∑ i, ∑ c, ∑ j, f c i * f c j * W i j := sum_comm
      _ = _ := sum_congr rfl fun i _ => sum_comm
  rw [swap] at hsum
  simp only [inner] at hsum
  have e : ∀ i j, (2 * (Fintype.card C * ∑ c, f c i * f c j) - 2) * W i j =
      (2 * Fintype.card C) * ((∑ c, f c i * f c j) * W i j) - 2 * W i j := fun i j => by
    ring
  simp only [e, sum_sub_distrib, ← mul_sum] at hsum
  rw [swap2, mass]
  linarith

/-- A colouring with `card C` colours keeps at least a `1 / card C` share of the
mass of a kernel with nonnegative form on monochromatic pairs. -/
theorem mass_le_card_mul_monochromatic {C : Type*} [Fintype C] [DecidableEq C]
    {W : I → I → ℝ} (h : QuadNonneg W) (χ : I → C) :
    mass W ≤ Fintype.card C * ∑ i, ∑ j, if χ i = χ j then W i j else 0 := by
  have := mass_le_card_mul_parts h (fun c i => if χ i = c then 1 else 0)
    (fun i => by simp)
  refine this.trans_eq ?_
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  by_cases hij : χ i = χ j
  · simp [hij]
  · simp only [hij, ite_false, ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
    refine sum_eq_zero fun c _ => ?_
    split_ifs <;> simp_all

/-- Every cut leaves at least half of the mass uncut. -/
theorem mass_le_two_mul_uncut {W : I → I → ℝ} (h : QuadNonneg W) (σ : I → Bool) :
    mass W ≤ 2 * ∑ i, ∑ j, if σ i = σ j then W i j else 0 := by
  simpa using mass_le_card_mul_monochromatic h σ

/-! ## Rank-one minorants -/

/-- A rank-one minorant `b bᵀ` is bounded by the diagonal. -/
theorem sq_le_diag_of_sub_rankOne {W : I → I → ℝ} {b : I → ℝ}
    (h : QuadNonneg (fun i j => W i j - b i * b j)) (i : I) : b i ^ 2 ≤ W i i := by
  have := diag_nonneg h i
  nlinarith

/-- The mass of `W` on a square `S × S` dominates `(∑ i ∈ S, b i) ^ 2`. -/
theorem sq_sum_le_mass_on [DecidableEq I] {W : I → I → ℝ} {b : I → ℝ}
    (h : QuadNonneg (fun i j => W i j - b i * b j)) (S : Finset I) :
    (∑ i ∈ S, b i) ^ 2 ≤ ∑ i ∈ S, ∑ j ∈ S, W i j := by
  have := h (fun k => if k ∈ S then 1 else 0)
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero] at this
  simp only [sum_ite_mem, univ_inter, sum_ite_irrel, sum_const_zero] at this
  have e : ∑ x ∈ S, ∑ y ∈ S, b x * b y = (∑ i ∈ S, b i) ^ 2 := by
    rw [sq, sum_mul_sum]
  simp only [sum_sub_distrib, e] at this
  linarith

/-! ## Triangle union bound -/

/-- Each weighted triangle either lies in `D` on all three sides or has a side
outside `D`. A completion bound `c` then charges the second kind to the mass
outside `D`. Combine with a lower bound on the triangle sum, such as
`λ ^ 3 * n ^ 3` for the top eigenvalue `λ * n` of a positive semidefinite `W`. -/
theorem triangle_mass {W : I → I → ℝ} (h0 : ∀ i j, 0 ≤ W i j)
    (D : I → I → Prop) [DecidableRel D] {c ε : ℝ}
    (hcomp : ∀ i j, ∑ k, W i k * W k j ≤ c)
    (hD : ∑ i, ∑ j, ∑ k, (if D i j ∧ D j k ∧ D k i then W i j * W j k * W k i else 0)
      ≤ ε) :
    ∑ i, ∑ j, ∑ k, W i j * W j k * W k i ≤
      ε + 3 * (c * ∑ i, ∑ j, if D i j then 0 else W i j) := by
  set T : I → I → I → ℝ := fun i j k => W i j * W j k * W k i with hT
  set X : ℝ := ∑ i, ∑ j, if D i j then 0 else W i j
  have hT0 : ∀ i j k, 0 ≤ T i j k := fun i j k =>
    mul_nonneg (mul_nonneg (h0 _ _) (h0 _ _)) (h0 _ _)
  have point : ∀ i j k, T i j k ≤ (if D i j ∧ D j k ∧ D k i then T i j k else 0) +
      (if D i j then 0 else T i j k) + (if D j k then 0 else T j k i) +
      (if D k i then 0 else T k i j) := fun i j k => by
    have r1 : T j k i = T i j k := by simp only [hT]; ring
    have r2 : T k i j = T i j k := by simp only [hT]; ring
    rw [r1, r2]
    by_cases a : D i j <;> by_cases b : D j k <;> by_cases d : D k i <;>
      simp [a, b, d, hT0 i j k]
  have one : ∑ i, ∑ j, ∑ k, (if D i j then 0 else T i j k) ≤ c * X := by
    have : ∀ i j, ∑ k, (if D i j then 0 else T i j k) ≤
        c * (if D i j then 0 else W i j) := fun i j => by
      by_cases a : D i j
      · simp [a]
      · simp only [a, ite_false, hT]
        have e : ∑ k, W i j * W j k * W k i = W i j * ∑ k, W j k * W k i := by
          rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
        rw [e]
        nlinarith [mul_le_mul_of_nonneg_left (hcomp j i) (h0 i j)]
    calc _ ≤ ∑ i, ∑ j, c * (if D i j then 0 else W i j) :=
          sum_le_sum fun i _ => sum_le_sum fun j _ => this i j
      _ = c * X := by simp only [X, mul_sum]
  have cyc : ∀ G : I → I → I → ℝ, ∑ i, ∑ j, ∑ k, G j k i = ∑ i, ∑ j, ∑ k, G i j k :=
    fun G => by
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_comm
  have cyc1 := cyc (fun i j k => if D i j then 0 else T i j k)
  have cyc2 : ∑ i, ∑ j, ∑ k, (if D k i then 0 else T k i j) =
      ∑ i, ∑ j, ∑ k, (if D i j then 0 else T i j k) :=
    (cyc (fun i j k => if D j k then 0 else T j k i)).trans cyc1
  have hsum : ∑ i, ∑ j, ∑ k, T i j k ≤ _ :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ => point i j k
  simp only [sum_add_distrib] at hsum
  rw [cyc1, cyc2] at hsum
  linarith

/-! ## Completely positive weights and triangle-free supports -/

/-- Weighted Mantel inequality. For nonnegative vertex weights a symmetric
triangle-free relation carries at most half of the squared total weight. -/
theorem weighted_mantel (D : I → I → Prop) [DecidableRel D]
    (hsym : ∀ i j, D i j → D j i) (hfree : ∀ i j k, D i j → D j k → ¬ D k i)
    (v : I → ℝ) (hv : ∀ i, 0 ≤ v i) :
    2 * ∑ i, ∑ j, (if D i j then v i * v j else 0) ≤ (∑ i, v i) ^ 2 := by
  set S := ∑ i, v i with hS
  set d : I → ℝ := fun i => ∑ j, if D i j then v j else 0 with hd
  have hd0 : ∀ i, 0 ≤ d i := fun i => sum_nonneg fun j _ => by
    split_ifs
    · exact hv j
    · exact le_rfl
  have hrow : ∀ i, ∑ j, (if D i j then v i * v j else 0) = v i * d i := fun i => by
    simp only [hd, mul_sum, mul_ite, mul_zero]
  have hQ : ∑ i, ∑ j, (if D i j then v i * v j else 0) = ∑ i, v i * d i :=
    sum_congr rfl fun i _ => hrow i
  rw [hQ]
  set Q := ∑ i, v i * d i with hQdef
  have hQ0 : 0 ≤ Q := sum_nonneg fun i _ => mul_nonneg (hv i) (hd0 i)
  have hedge : ∀ i j, D i j → d i + d j ≤ S := fun i j hij => by
    simp only [hd, hS, ← sum_add_distrib]
    refine sum_le_sum fun k _ => ?_
    by_cases a : D i k <;> by_cases b : D j k
    · exact absurd (hsym i j hij) (hfree i k j a (hsym j k b))
    · simp [a, b]
    · simp [a, b]
    · simp [a, b, hv k]
  have hiff : ∀ i j, D i j ↔ D j i := fun i j => ⟨hsym i j, hsym j i⟩
  -- the two halves of `∑ D(i,j) v_i v_j (d_i + d_j)`
  have h1 : ∑ i, ∑ j, (if D i j then v i * v j * d i else 0) = ∑ i, v i * d i ^ 2 :=
    sum_congr rfl fun i _ => by
      have e : ∀ j, (if D i j then v i * v j * d i else 0) =
          v i * d i * (if D i j then v j else 0) := fun j => by split_ifs <;> ring
      rw [sum_congr rfl fun j _ => e j, ← mul_sum,
        show (∑ j, if D i j then v j else 0) = d i from rfl]
      ring
  have h2 : ∑ i, ∑ j, (if D i j then v i * v j * d j else 0) = ∑ i, v i * d i ^ 2 := by
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    have e : ∀ i, (if D i j then v i * v j * d j else 0) =
        v j * d j * (if D j i then v i else 0) := fun i => by
      by_cases a : D i j
      · simp only [a, (hiff i j).1 a, ite_true]; ring
      · simp only [a, show ¬ D j i from fun h => a ((hiff j i).1 h), ite_false]; ring
    rw [sum_congr rfl fun i _ => e i, ← mul_sum,
      show (∑ i, if D j i then v i else 0) = d j from rfl]
    ring
  have hcharge : 2 * ∑ i, v i * d i ^ 2 ≤ S * Q := by
    have : ∑ i, ∑ j, (if D i j then v i * v j * (d i + d j) else 0) ≤
        ∑ i, ∑ j, (if D i j then v i * v j * S else 0) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => by
        split_ifs with a
        · exact mul_le_mul_of_nonneg_left (hedge i j a) (mul_nonneg (hv i) (hv j))
        · exact le_rfl
    have l : ∑ i, ∑ j, (if D i j then v i * v j * (d i + d j) else 0) =
        ∑ i, ∑ j, (if D i j then v i * v j * d i else 0) +
        ∑ i, ∑ j, (if D i j then v i * v j * d j else 0) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_add_distrib]
      exact sum_congr rfl fun j _ => by split_ifs <;> ring
    have r : ∑ i, ∑ j, (if D i j then v i * v j * S else 0) = S * Q := by
      rw [hQdef, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [← hrow, mul_sum]
      exact sum_congr rfl fun j _ => by split_ifs <;> ring
    rw [l, r, h1, h2] at this
    linarith
  have hcs : Q ^ 2 ≤ S * ∑ i, v i * d i ^ 2 := by
    have := sum_mul_sq_le_sq_mul_sq (univ : Finset I) (fun i => Real.sqrt (v i))
      (fun i => Real.sqrt (v i) * d i)
    have e1 : ∀ i, Real.sqrt (v i) * (Real.sqrt (v i) * d i) = v i * d i := fun i => by
      rw [← mul_assoc, Real.mul_self_sqrt (hv i)]
    have e2 : ∀ i, Real.sqrt (v i) ^ 2 = v i := fun i => Real.sq_sqrt (hv i)
    have e3 : ∀ i, (Real.sqrt (v i) * d i) ^ 2 = v i * d i ^ 2 := fun i => by
      rw [mul_pow, e2]
    simpa only [e1, e2, e3] using this
  have hS0 : 0 ≤ S := sum_nonneg fun i _ => hv i
  by_contra hlt
  push Not at hlt
  have hQpos : 0 < Q := by nlinarith [sq_nonneg S]
  nlinarith [mul_pos hQpos hQpos]

/-- Completely positive kernels: Gram kernels of nonnegative feature vectors. -/
def CompletelyPositive (W : I → I → ℝ) : Prop :=
  ∃ (n : ℕ) (v : I → Fin n → ℝ), (∀ i x, 0 ≤ v i x) ∧ ∀ i j, W i j = gram v i j

omit [Fintype I] in
theorem CompletelyPositive.congr {W W' : I → I → ℝ} (h : CompletelyPositive W)
    (e : ∀ i j, W i j = W' i j) : CompletelyPositive W' := by
  obtain ⟨n, v, hv, hW⟩ := h
  exact ⟨n, v, hv, fun i j => (e i j).symm.trans (hW i j)⟩

theorem CompletelyPositive.quadNonneg {W : I → I → ℝ} (h : CompletelyPositive W) :
    QuadNonneg W := by
  obtain ⟨n, v, -, hW⟩ := h
  intro a
  simpa [hW] using (ones (I := I)).times_gram v a

omit [Fintype I] in
theorem completelyPositive_gram (v : I → J → ℝ) (hv : ∀ i x, 0 ≤ v i x) :
    CompletelyPositive (gram v) := by
  let e := Fintype.equivFin J
  refine ⟨Fintype.card J, fun i z => v i (e.symm z), fun i z => hv i _, fun i j => ?_⟩
  simp only [gram]
  exact (Equiv.sum_comp e.symm (fun x => v i x * v j x)).symm

omit [Fintype I] in
theorem completelyPositive_const {c : ℝ} (hc : 0 ≤ c) :
    CompletelyPositive (fun _ _ : I => c) :=
  ⟨1, fun _ _ => Real.sqrt c, fun _ _ => Real.sqrt_nonneg c, fun i j => by
    simp [gram, Real.mul_self_sqrt hc]⟩

omit [Fintype I] in
theorem CompletelyPositive.add {W W' : I → I → ℝ} (h : CompletelyPositive W)
    (h' : CompletelyPositive W') : CompletelyPositive (fun i j => W i j + W' i j) := by
  obtain ⟨n, v, hv, hW⟩ := h
  obtain ⟨m, u, hu, hW'⟩ := h'
  refine ⟨n + m, fun i => Fin.append (v i) (u i), fun i z => ?_, fun i j => ?_⟩
  · refine Fin.addCases (fun x => ?_) (fun y => ?_) z
    · simpa using hv i x
    · simpa using hu i y
  · simp only [gram, Fin.sum_univ_add, Fin.append_left, Fin.append_right, hW, hW']

omit [Fintype I] in
theorem CompletelyPositive.mul {W W' : I → I → ℝ} (h : CompletelyPositive W)
    (h' : CompletelyPositive W') : CompletelyPositive (fun i j => W i j * W' i j) := by
  obtain ⟨n, v, hv, hW⟩ := h
  obtain ⟨m, u, hu, hW'⟩ := h'
  let e := (finProdFinEquiv : Fin n × Fin m ≃ Fin (n * m))
  refine ⟨n * m, fun i z => v i (e.symm z).1 * u i (e.symm z).2,
    fun i z => mul_nonneg (hv i _) (hu i _), fun i j => ?_⟩
  simp only [gram, hW, hW']
  rw [sum_mul_sum, ← Fintype.sum_prod_type']
  refine Eq.trans ?_ (Equiv.sum_comp e.symm
    (fun p : Fin n × Fin m => v i p.1 * u i p.2 * (v j p.1 * u j p.2))).symm
  exact sum_congr rfl fun p _ => by ring

omit [Fintype I] in
/-- Nonnegative features make every halved product completely positive. -/
theorem completelyPositive_halfWeight (V : List (I → J → ℝ))
    (hV : ∀ v ∈ V, ∀ i x, 0 ≤ v i x) : CompletelyPositive (halfWeight V) := by
  induction V with
  | nil => exact (completelyPositive_const zero_le_one).congr fun i j => by simp [halfWeight]
  | cons v vs ih =>
    have hv : CompletelyPositive (fun i j => (1 + gram v i j) / 2) :=
      (((completelyPositive_const zero_le_one).add
        (completelyPositive_gram v (hV v (by simp)))).mul
        (completelyPositive_const (c := 1 / 2) (by norm_num))).congr
        fun i j => by ring
    refine (hv.mul (ih fun w hw => hV w (by simp [hw]))).congr fun i j => ?_
    simp [halfWeight]

/-- Signed features dominated by a sub-probability profile: `v i x ^ 2 ≤ μ x`
with `μ ≥ 0` and `∑ x, μ x ≤ 1`. For `μ` uniform this means `v = √μ * s` with
tests `s i x ∈ [-1, 1]`, so that `gram v i j` is the average of `s i * s j`. -/
def BoundedProfile (v : I → J → ℝ) : Prop :=
  ∃ μ : J → ℝ, (∀ x, 0 ≤ μ x) ∧ ∑ x, μ x ≤ 1 ∧ ∀ i x, v i x ^ 2 ≤ μ x

omit [Fintype I] in
/-- The halved factor of a bounded signed profile is completely positive. Split
each coordinate into the two nonnegative features `(√μ x ± v i x) / 2`. -/
theorem completelyPositive_half_one_add_gram {v : I → J → ℝ} (hv : BoundedProfile v) :
    CompletelyPositive (fun i j => (1 + gram v i j) / 2) := by
  obtain ⟨μ, hμ0, hμ1, hvμ⟩ := hv
  let φ : I → J × Bool → ℝ := fun i p =>
    (Real.sqrt (μ p.1) + (if p.2 then v i p.1 else -v i p.1)) / 2
  have hφ : ∀ i p, 0 ≤ φ i p := fun i p => by
    have h := abs_le.1 (Real.abs_le_sqrt (hvμ i p.1))
    simp only [φ]
    split_ifs <;> linarith
  have hg : ∀ i j, gram φ i j = (∑ x, μ x + gram v i j) / 2 := fun i j => by
    simp only [gram, φ, Fintype.sum_prod_type, Fintype.sum_bool, ite_true]
    rw [← sum_add_distrib, sum_div]
    refine sum_congr rfl fun x _ => ?_
    simp only [Bool.false_eq_true, ite_false]
    linear_combination (1 / 2 : ℝ) * Real.mul_self_sqrt (hμ0 x)
  have hc : 0 ≤ (1 - ∑ x, μ x) / 2 := by linarith
  exact ((completelyPositive_gram φ hφ).add (completelyPositive_const hc)).congr
    fun i j => by rw [hg]; ring

omit [Fintype I] in
/-- Halved products whose factors each have nonnegative features or a bounded
signed profile are completely positive. -/
theorem completelyPositive_halfWeight_of_bounded_profiles (V : List (I → J → ℝ))
    (hV : ∀ v ∈ V, (∀ i x, 0 ≤ v i x) ∨ BoundedProfile v) :
    CompletelyPositive (halfWeight V) := by
  induction V with
  | nil => exact (completelyPositive_const zero_le_one).congr fun i j => by simp [halfWeight]
  | cons v vs ih =>
    have hv : CompletelyPositive (fun i j => (1 + gram v i j) / 2) := by
      rcases hV v (by simp) with h | h
      · exact (((completelyPositive_const zero_le_one).add
          (completelyPositive_gram v h)).mul
          (completelyPositive_const (c := 1 / 2) (by norm_num))).congr fun i j => by ring
      · exact completelyPositive_half_one_add_gram h
    refine (hv.mul (ih fun w hw => hV w (by simp [hw]))).congr fun i j => ?_
    simp [halfWeight]

/-- A completely positive kernel puts at most half of its mass on a symmetric
triangle-free relation. -/
theorem two_mul_mass_on_le_of_completelyPositive {W : I → I → ℝ}
    (hW : CompletelyPositive W) (D : I → I → Prop) [DecidableRel D]
    (hsym : ∀ i j, D i j → D j i) (hfree : ∀ i j k, D i j → D j k → ¬ D k i) :
    2 * ∑ i, ∑ j, (if D i j then W i j else 0) ≤ mass W := by
  obtain ⟨n, v, hv, hWv⟩ := hW
  have swap : ∀ g : I → I → Fin n → ℝ,
      ∑ i, ∑ j, ∑ x, g i j x = ∑ x, ∑ i, ∑ j, g i j x := fun g =>
    (sum_congr rfl fun i _ => sum_comm).trans sum_comm
  have lhs : ∑ i, ∑ j, (if D i j then W i j else 0) =
      ∑ x, ∑ i, ∑ j, (if D i j then v i x * v j x else 0) := by
    rw [← swap]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [hWv, gram]
    split_ifs <;> simp
  have rhs : mass W = ∑ x, (∑ i, v i x) ^ 2 := by
    simp only [mass, hWv, gram, swap (fun i j x => v i x * v j x), sq, sum_mul_sum]
  rw [lhs, rhs, mul_sum]
  exact sum_le_sum fun x _ => weighted_mantel D hsym hfree (fun i => v i x) (fun i => hv i x)

/-- Equivalent form: the pairs outside a triangle-free relation keep half of the
mass of a completely positive kernel. -/
theorem mass_le_two_mul_off_of_completelyPositive {W : I → I → ℝ}
    (hW : CompletelyPositive W) (D : I → I → Prop) [DecidableRel D]
    (hsym : ∀ i j, D i j → D j i) (hfree : ∀ i j k, D i j → D j k → ¬ D k i) :
    mass W ≤ 2 * ∑ i, ∑ j, (if D i j then 0 else W i j) := by
  have h := two_mul_mass_on_le_of_completelyPositive hW D hsym hfree
  have split : mass W = ∑ i, ∑ j, (if D i j then W i j else 0) +
      ∑ i, ∑ j, (if D i j then 0 else W i j) := by
    rw [mass, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by
      rw [← sum_add_distrib]; exact sum_congr rfl fun j _ => by split_ifs <;> simp
  linarith

/-! ## Parity words over `ZMod 2` -/

/-- If every side of every nonzero parity test has mass at least `η`, the
points of mass at least `η / (2 * card V)` affinely span. The base point `x₀`
is arbitrary; apply it with a heavy base point to get an affine basis. -/
theorem heavy_points_span {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    (μ : V → ℝ) {η : ℝ} (hη : 0 < η)
    (hside : ∀ f : V →ₗ[ZMod 2] ZMod 2, f ≠ 0 → ∀ c, η ≤ ∑ x with f x = c, μ x)
    (x₀ : V) :
    Submodule.span (ZMod 2) {y | ∃ x, η ≤ 2 * Fintype.card V * μ x ∧ y = x - x₀} = ⊤ := by
  classical
  by_contra hne
  obtain ⟨f, hf0, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  have hconst : ∀ x, η ≤ 2 * Fintype.card V * μ x → f x = f x₀ := fun x hx => by
    have : x - x₀ ∈ LinearMap.ker f := hle (Submodule.subset_span ⟨x, hx, rfl⟩)
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at this
    exact this
  have hs := hside f hf0 (f x₀ + 1)
  have hlight : ∀ x ∈ univ.filter (fun x => f x = f x₀ + 1),
      2 * Fintype.card V * μ x ≤ η := fun x hx => by
    by_contra h
    push Not at h
    have := hconst x h.le
    rw [(mem_filter.1 hx).2] at this
    simp at this
  have hcard : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hsum : 2 * Fintype.card V * ∑ x with f x = f x₀ + 1, μ x ≤
      (Fintype.card V : ℝ) * η := by
    rw [mul_sum]
    calc _ ≤ ∑ x with f x = f x₀ + 1, η := sum_le_sum hlight
      _ = ((univ.filter fun x => f x = f x₀ + 1).card : ℝ) * η := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (Fintype.card V : ℝ) * η := by
          refine mul_le_mul_of_nonneg_right ?_ hη.le
          exact_mod_cast card_le_univ _
  nlinarith

/-- Spanning differences give every word as a sum of exactly `card ι` points,
each equal to the base point or to the corresponding spanning point. -/
theorem exists_exact_sum {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {ι : Type*} [Fintype ι] (p₀ : V) (p : ι → V)
    (hspan : Submodule.span (ZMod 2) (Set.range fun j => p j - p₀) = ⊤) (w : V) :
    ∃ s : ι → V, (∀ j, s j = p₀ ∨ s j = p j) ∧ ∑ j, s j = w := by
  have hw : w - Fintype.card ι • p₀ ∈ Submodule.span (ZMod 2) (Set.range fun j => p j - p₀) := by
    rw [hspan]; exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hw
  refine ⟨fun j => p₀ + c j • (p j - p₀), fun j => ?_, ?_⟩
  · rcases (show ∀ t : ZMod 2, t = 0 ∨ t = 1 by decide) (c j) with h | h <;> simp [h]
  · rw [sum_add_distrib, hc, sum_const, card_univ]
    abel

/-! ## Coherent lists and frame counts -/

section Lists

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- With absolute values: at most `(1 - ξ) / (r ^ 2 - ξ)` vectors respond at
level `r`. Each vector is flipped to make its response positive, and then
`WeightedScoreCover.CommonPacking.packing_gap` applies. -/
theorem coherent_list_card_abs {ι : Type*} (s : Finset ι) (a : ι → E) (u : E) {r ξ : ℝ}
    (ha : ∀ k ∈ s, ‖a k‖ ≤ 1) (hu : ‖u‖ ≤ 1) (hr : 0 ≤ r) (hξr : ξ < r ^ 2) (hξ : ξ ≤ 1)
    (hcoh : ∀ k ∈ s, ∀ l ∈ s, k ≠ l → |inner ℝ (a k) (a l)| ≤ ξ)
    (hresp : ∀ k ∈ s, r ≤ |inner ℝ (a k) u|) :
    (s.card : ℝ) ≤ (1 - ξ) / (r ^ 2 - ξ) := by
  rw [le_div_iff₀ (by linarith)]
  rcases s.eq_empty_or_nonempty with h0 | hs
  · simp [h0]; linarith
  set ε : ι → ℝ := fun k => if 0 ≤ inner ℝ (a k) u then 1 else -1
  have hε : ∀ k, |ε k| = 1 := fun k => by simp only [ε]; split_ifs <;> simp
  refine WeightedScoreCover.CommonPacking.packing_gap s u (fun k => ε k • a k) hs hr hu
    (fun k hk => ?_) (fun k hk => ?_) (fun k hk l hl hkl => ?_)
  · rw [norm_smul, Real.norm_eq_abs, hε, one_mul]; exact ha k hk
  · rw [real_inner_comm, real_inner_smul_left]
    simp only [ε]
    split_ifs with h
    · rw [one_mul]; exact (abs_of_nonneg h).symm ▸ hresp k hk
    · push Not at h
      rw [neg_one_mul]; exact (abs_of_neg h) ▸ hresp k hk
  · rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc]
    calc _ ≤ |ε k * ε l * inner ℝ (a k) (a l)| := le_abs_self _
      _ = |inner ℝ (a k) (a l)| := by rw [abs_mul, abs_mul, hε, hε]; ring
      _ ≤ ξ := hcoh k hk l hl hkl

end Lists

/-- Markov count: the members with `θ ≤ g` have total threshold at most the sum. -/
theorem card_mul_le_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ) (hg : ∀ k ∈ s, 0 ≤ g k)
    (θ : ℝ) : ((s.filter fun k => θ ≤ g k).card : ℝ) * θ ≤ ∑ k ∈ s, g k := by
  calc ((s.filter fun k => θ ≤ g k).card : ℝ) * θ = ∑ k ∈ s.filter (fun k => θ ≤ g k), θ := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ k ∈ s.filter (fun k => θ ≤ g k), g k := sum_le_sum fun k hk => (mem_filter.1 hk).2
    _ ≤ ∑ k ∈ s, g k := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun k hk _ => hg k hk

section Frames

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Under a frame bound `L`, at most `L / r ^ 2` vectors respond at level `r`
to a unit probe. -/
theorem frame_count {ι : Type*} (s : Finset ι) (d : ι → E) (u : E) {L r : ℝ}
    (hr : 0 < r) (hframe : ∑ k ∈ s, inner ℝ (d k) u ^ 2 ≤ L) :
    ((s.filter fun k => r ≤ |inner ℝ (d k) u|).card : ℝ) * r ^ 2 ≤ L := by
  have hm := card_mul_le_sum s (fun k => inner ℝ (d k) u ^ 2) (fun k _ => sq_nonneg _) (r ^ 2)
  have hf : s.filter (fun k => r ≤ |inner ℝ (d k) u|) =
      s.filter (fun k => r ^ 2 ≤ inner ℝ (d k) u ^ 2) := by
    refine filter_congr fun k _ => ?_
    rw [← sq_abs (inner ℝ (d k) u)]
    exact (pow_le_pow_iff_left₀ hr.le (abs_nonneg _) two_ne_zero).symm
  rw [hf]
  exact hm.trans hframe

/-- Response to `h` vectors of norm at most one, such as an orthonormal basis of a
rank-`h` subspace, measured by the sum of squared inner products. -/
theorem frame_count_subspace {ι : Type*} (s : Finset ι) (d : ι → E) {h : ℕ}
    (e : Fin h → E) {L r : ℝ} (hL : 0 ≤ L) (he : ∀ t, ‖e t‖ ≤ 1)
    (hframe : ∀ u : E, ∑ k ∈ s, inner ℝ (d k) u ^ 2 ≤ L * ‖u‖ ^ 2) :
    ((s.filter fun k => r ^ 2 ≤ ∑ t, inner ℝ (d k) (e t) ^ 2).card : ℝ) * r ^ 2 ≤ h * L := by
  have hm := card_mul_le_sum s (fun k => ∑ t, inner ℝ (d k) (e t) ^ 2)
    (fun k _ => sum_nonneg fun t _ => sq_nonneg _) (r ^ 2)
  refine hm.trans ?_
  rw [sum_comm]
  calc _ ≤ ∑ t : Fin h, L := sum_le_sum fun t _ => (hframe (e t)).trans <| by
        have := he t
        nlinarith [norm_nonneg (e t), mul_le_mul this this (norm_nonneg _) zero_le_one]
    _ = h * L := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

end Frames

/-! ## Positive semidefinite is not enough -/

/-- Weight `1` on the diagonal and `3 / 5` between neighbours on a 5-cycle. -/
noncomputable def cycleWeight (i j : Fin 5) : ℝ :=
  if i = j then 1 else if j = i + 1 ∨ i = j + 1 then 3 / 5 else 0

/-- Neighbours on the 5-cycle. -/
def cycleEdge (i j : Fin 5) : Prop := j = i + 1 ∨ i = j + 1

instance : DecidableRel cycleEdge := fun i j => by
  unfold cycleEdge; infer_instance

theorem cycleEdge_symm : ∀ i j, cycleEdge i j → cycleEdge j i := by
  unfold cycleEdge; decide

theorem cycleEdge_triangleFree : ∀ i j k, cycleEdge i j → cycleEdge j k → ¬ cycleEdge k i := by
  unfold cycleEdge; decide

theorem cycleWeight_mem_Icc (i j : Fin 5) : 0 ≤ cycleWeight i j ∧ cycleWeight i j ≤ 1 := by
  unfold cycleWeight
  split_ifs <;> norm_num

/-- A rational `L D Lᵀ` decomposition certifies the quadratic form. -/
theorem cycleWeight_quadNonneg : QuadNonneg cycleWeight := by
  intro a
  simp only [Fin.sum_univ_five, cycleWeight]
  norm_num
  nlinarith [sq_nonneg (a 0 + 3 / 5 * a 1 + 3 / 5 * a 4),
    sq_nonneg (a 1 + 15 / 16 * a 2 - 9 / 16 * a 4),
    sq_nonneg (a 2 + 48 / 35 * a 3 + 27 / 35 * a 4),
    sq_nonneg (a 3 + 24 / 31 * a 4), sq_nonneg (a 4)]

theorem cycleWeight_mass : mass cycleWeight = 11 := by
  simp only [mass, Fin.sum_univ_five, cycleWeight]
  norm_num

theorem cycleWeight_off : ∑ i, ∑ j, (if cycleEdge i j then 0 else cycleWeight i j) = 5 := by
  simp only [Fin.sum_univ_five, cycleWeight, cycleEdge]
  norm_num

/-- A nonnegative positive semidefinite weight in `[0, 1]` that keeps less than
half of its mass off a triangle-free relation. Hence it is not completely
positive, and `mass_le_two_mul_off_of_completelyPositive` needs that hypothesis. -/
theorem cycleWeight_counterexample :
    QuadNonneg cycleWeight ∧ (∀ i j, 0 ≤ cycleWeight i j ∧ cycleWeight i j ≤ 1) ∧
      2 * ∑ i, ∑ j, (if cycleEdge i j then 0 else cycleWeight i j) < mass cycleWeight ∧
      ¬ CompletelyPositive cycleWeight := by
  have hlt : 2 * ∑ i, ∑ j, (if cycleEdge i j then 0 else cycleWeight i j) <
      mass cycleWeight := by
    rw [cycleWeight_off, cycleWeight_mass]; norm_num
  refine ⟨cycleWeight_quadNonneg, cycleWeight_mem_Icc, hlt, fun hcp => ?_⟩
  have := mass_le_two_mul_off_of_completelyPositive hcp cycleEdge cycleEdge_symm
    cycleEdge_triangleFree
  linarith

end GoldbachCircleToolkit.SynchronizedGramWeights
