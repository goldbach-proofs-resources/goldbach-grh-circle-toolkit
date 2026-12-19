import Mathlib.Data.Finset.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Combinatorics.Additive.AP.Three.Defs
import Mathlib.Tactic

/-!
# The three-term-AP-free diagonal kernel of the triangle semiperimeter bound

This file isolates the combinatorial core of the three-wire construction in
the Euclidean tensor-geometry argument (arXiv family 379, `ew.tex:120-138`).

Three identity wires of dimension `n` run around a triangle with sites
`a`, `b`, `z`.  The three edge labels are `i`, `j`, `k` in `[n]`, and the
restriction retains the index pairs with `j - i` in `B`, `k - j` in `B` and
`k - i` in `2 * B`, where `B` is a set free of nonconstant three-term
arithmetic progressions.  Then the two successive differences must be equal:
`j - i = k - j`.  Each surviving triple is therefore determined by any one of
its pairs, and the surviving triples form a diagonal of size at least
`floor (n / 3) * |B|`.

Two layers are kept apart:

* `restrictedTriples`, `diagonalTriples` and their cardinality are pure
  combinatorics and are fully proved here, with no price theory at all.
* `semiperimeter_bound` transfers the count through the two price axioms of a
  spectral point (`prices.tex:23-48`): restriction does not increase the
  price, and a diagonal on `S` with `q` labels has price
  `delta S * log_2 q`.  The single hypothesis `hrestrict` is exactly those
  two facts instantiated at the three-wire configuration.  No flatness,
  no CAT(0) hypothesis and no joint convexity is used.

The conclusion is the finite form

  `delta * log_2 (floor (n / 3) * |B|) <= (d a b + d b z + d z a) * log_2 n`,

which specialises to `2 * delta <= d a b + d b z + d z a` as `n` tends to
infinity with `|B| = n^(1 - o(1))`.  The finite constant is strictly larger
than `1 / 2` because `|B| <= n / 3`; `three_delta_le_two_mul_of_sq_ge_cube`
records the clean finite shadow `3 * delta <= 2 * S`.
-/

namespace GoldbachCircleToolkit.A3AP

open Finset

/-- A finite set of naturals is free of nonconstant three-term arithmetic
progressions: if `a + c = 2 * b` with `a`, `b`, `c` in the set, then `a = b`
(and hence also `b = c`).  Constant progressions are allowed. -/
def ThreeAPFree (B : Finset ℕ) : Prop :=
  ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, a + c = 2 * b → a = b

/-- Compatibility with the Mathlib predicate `ThreeAPFree` on `Set`: the
finset version above is the same condition, read through the coercion of a
finset to a set.  Keeping the finset version makes the cardinality arguments
below free of coercions, while this bridge keeps the statement of the kit
interchangeable with the Mathlib notion. -/
theorem threeAPFree_iff_root (B : Finset ℕ) :
    ThreeAPFree B ↔ _root_.ThreeAPFree (B : Set ℕ) := by
  constructor
  · intro h a ha b hb c hc habc
    exact h a ha b hb c hc (by omega)
  · intro h a ha b hb c hc habc
    exact h ha hb hc (by omega)

/-- The surviving index triples: `(i, j, k)` in `[n]^3` with `j = i + u`,
`k = j + v` and `k = i + 2 * w` for some `u`, `v`, `w` in `B`. -/
def restrictedTriples (n : ℕ) (B : Finset ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Icc 1 n) ×ˢ ((Icc 1 n) ×ˢ (Icc 1 n))).filter fun p =>
    (∃ u ∈ B, p.2.1 = p.1 + u) ∧ (∃ v ∈ B, p.2.2 = p.2.1 + v) ∧
      (∃ w ∈ B, p.2.2 = p.1 + 2 * w)

/-- The diagonal triples: a common difference `u` in `B` and a starting
point `i` with `i + 2 * u <= n`. -/
def diagonalTriples (n : ℕ) (B : Finset ℕ) : Finset (ℕ × ℕ × ℕ) :=
  B.biUnion fun u => (Icc 1 (n - 2 * u)).image fun i => (i, i + u, i + 2 * u)

theorem mem_restrictedTriples {n : ℕ} {B : Finset ℕ} {p : ℕ × ℕ × ℕ} :
    p ∈ restrictedTriples n B ↔
      p.1 ∈ Icc 1 n ∧ p.2.1 ∈ Icc 1 n ∧ p.2.2 ∈ Icc 1 n ∧
        (∃ u ∈ B, p.2.1 = p.1 + u) ∧ (∃ v ∈ B, p.2.2 = p.2.1 + v) ∧
          (∃ w ∈ B, p.2.2 = p.1 + 2 * w) := by
  simp [restrictedTriples, Finset.mem_product, and_assoc]

/-- Membership in the diagonal set, written componentwise so that no proof
has to rewrite a product against itself. -/
theorem mem_diagonalTriples {n : ℕ} {B : Finset ℕ} {p : ℕ × ℕ × ℕ} :
    p ∈ diagonalTriples n B ↔
      ∃ u ∈ B, ∃ i ∈ Icc 1 (n - 2 * u),
        p.1 = i ∧ p.2.1 = i + u ∧ p.2.2 = i + 2 * u := by
  rw [diagonalTriples, Finset.mem_biUnion]
  constructor
  · rintro ⟨u, huB, hp⟩
    obtain ⟨i, hi, hf⟩ := Finset.mem_image.mp hp
    exact ⟨u, huB, i, hi, by rw [← hf], by rw [← hf], by rw [← hf]⟩
  · rintro ⟨u, huB, i, hi, h1, h2, h3⟩
    exact ⟨u, huB, Finset.mem_image.mpr
      ⟨i, hi, Prod.ext h1.symm (Prod.ext h2.symm h3.symm)⟩⟩

/-- Every diagonal triple survives the difference restriction. -/
theorem diagonalTriples_subset_restrictedTriples (n : ℕ) (B : Finset ℕ) :
    diagonalTriples n B ⊆ restrictedTriples n B := by
  intro p hp
  obtain ⟨u, huB, i, hi, h1, h2, h3⟩ := mem_diagonalTriples.mp hp
  obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
  have h2u : i + 2 * u ≤ n := by omega
  rw [mem_restrictedTriples]
  refine ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
    ⟨u, huB, by omega⟩, ⟨u, huB, by omega⟩, ⟨u, huB, by omega⟩⟩

/-- Key step: three-term-AP-freeness forces the two successive differences of
a surviving triple to agree, so every survivor is a diagonal triple. -/
theorem restrictedTriples_subset_diagonalTriples (n : ℕ) (B : Finset ℕ)
    (hap : ThreeAPFree B) :
    restrictedTriples n B ⊆ diagonalTriples n B := by
  intro p hp
  obtain ⟨hi, hj, hk, ⟨u, huB, hju⟩, ⟨v, hvB, hkv⟩, ⟨w, hwB, hkw⟩⟩ :=
    mem_restrictedTriples.mp hp
  obtain ⟨_, hk2⟩ := Finset.mem_Icc.mp hk
  have hsum : u + v = 2 * w := by omega
  have huw : u = w := hap u huB w hwB v hvB (by omega)
  have hlin : p.1 + 2 * u = p.2.2 := by
    rw [huw]
    exact hkw.symm
  have hfin : p.1 + 2 * u ≤ n := by omega
  rw [mem_diagonalTriples]
  refine ⟨u, huB, p.1, ?_, rfl, ?_, ?_⟩
  · exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, by omega⟩
  · omega
  · omega

theorem restrictedTriples_eq_diagonalTriples (n : ℕ) (B : Finset ℕ)
    (hap : ThreeAPFree B) :
    restrictedTriples n B = diagonalTriples n B := by
  ext p
  exact ⟨fun hp => restrictedTriples_subset_diagonalTriples n B hap hp,
    fun hp => diagonalTriples_subset_restrictedTriples n B hp⟩

/-- Exact cardinality of the diagonal set: one triple for each difference
`u` in `B` and each of the `n - 2 * u` possible starting points. -/
theorem card_diagonalTriples (n : ℕ) (B : Finset ℕ) :
    (diagonalTriples n B).card = ∑ u ∈ B, (n - 2 * u) := by
  rw [diagonalTriples, Finset.card_biUnion]
  · refine Finset.sum_congr rfl ?_
    intro u _
    have hinj : Function.Injective (fun i : ℕ => (i, i + u, i + 2 * u)) := by
      intro a b hab
      exact congrArg Prod.fst hab
    rw [Finset.card_image_of_injective _ hinj, Nat.card_Icc]
    omega
  · intro x hx y hy hxy
    simp only [Finset.mem_coe, Function.onFun] at hx hy ⊢
    rw [Finset.disjoint_left]
    intro p hp hq
    obtain ⟨a, _, hp⟩ := Finset.mem_image.mp hp
    obtain ⟨b, _, hq⟩ := Finset.mem_image.mp hq
    rw [← hp] at hq
    simp only [Prod.mk.injEq] at hq
    obtain ⟨hba, hbj, _⟩ := hq
    exact hxy (by omega)

/-- The count used in the paper: at least `floor (n / 3) * |B|` survivors. -/
theorem le_card_diagonalTriples (n : ℕ) (B : Finset ℕ)
    (hB : B ⊆ Icc 1 (n / 3)) :
    (n / 3) * B.card ≤ (diagonalTriples n B).card := by
  rw [card_diagonalTriples]
  have h3 : 3 * (n / 3) ≤ n := by
    have h := Nat.div_mul_le_self n 3
    omega
  calc (n / 3) * B.card = ∑ _u ∈ B, (n / 3) := by
        simp [Finset.sum_const, Nat.mul_comm]
    _ ≤ ∑ u ∈ B, (n - 2 * u) := by
        refine Finset.sum_le_sum ?_
        intro u hu
        have hu' : u ≤ n / 3 := (Finset.mem_Icc.mp (hB hu)).2
        omega

theorem card_restrictedTriples (n : ℕ) (B : Finset ℕ)
    (hap : ThreeAPFree B) :
    (restrictedTriples n B).card = ∑ u ∈ B, (n - 2 * u) := by
  rw [restrictedTriples_eq_diagonalTriples n B hap]
  exact card_diagonalTriples n B

theorem le_card_restrictedTriples (n : ℕ) (B : Finset ℕ)
    (hB : B ⊆ Icc 1 (n / 3)) (hap : ThreeAPFree B) :
    (n / 3) * B.card ≤ (restrictedTriples n B).card := by
  have h := le_card_diagonalTriples n B hB
  rw [card_diagonalTriples] at h
  rwa [card_restrictedTriples n B hap]

/-- A survivor is determined by its first two coordinates. -/
theorem determined_by_first_two (n : ℕ) (B : Finset ℕ)
    (hap : ThreeAPFree B) {p q : ℕ × ℕ × ℕ}
    (hp : p ∈ restrictedTriples n B) (hq : q ∈ restrictedTriples n B)
    (h1 : p.1 = q.1) (h2 : p.2.1 = q.2.1) : p = q := by
  rw [restrictedTriples_eq_diagonalTriples n B hap] at hp hq
  obtain ⟨u, _, i, _, hp1, hp2, hp3⟩ := mem_diagonalTriples.mp hp
  obtain ⟨v, _, i', _, hq1, hq2, hq3⟩ := mem_diagonalTriples.mp hq
  have h3 : p.2.2 = q.2.2 := by omega
  exact Prod.ext h1 (Prod.ext h2 h3)

/-- A survivor is determined by its last two coordinates. -/
theorem determined_by_last_two (n : ℕ) (B : Finset ℕ)
    (hap : ThreeAPFree B) {p q : ℕ × ℕ × ℕ}
    (hp : p ∈ restrictedTriples n B) (hq : q ∈ restrictedTriples n B)
    (h2 : p.2.1 = q.2.1) (h3 : p.2.2 = q.2.2) : p = q := by
  rw [restrictedTriples_eq_diagonalTriples n B hap] at hp hq
  obtain ⟨u, _, i, _, hp1, hp2, hp3⟩ := mem_diagonalTriples.mp hp
  obtain ⟨v, _, i', _, hq1, hq2, hq3⟩ := mem_diagonalTriples.mp hq
  have h1 : p.1 = q.1 := by omega
  exact Prod.ext h1 (Prod.ext h2 h3)

/-- A survivor is determined by its first and last coordinates. -/
theorem determined_by_first_and_last (n : ℕ) (B : Finset ℕ)
    (hap : ThreeAPFree B) {p q : ℕ × ℕ × ℕ}
    (hp : p ∈ restrictedTriples n B) (hq : q ∈ restrictedTriples n B)
    (h1 : p.1 = q.1) (h3 : p.2.2 = q.2.2) : p = q := by
  rw [restrictedTriples_eq_diagonalTriples n B hap] at hp hq
  obtain ⟨u, _, i, _, hp1, hp2, hp3⟩ := mem_diagonalTriples.mp hp
  obtain ⟨v, _, i', _, hq1, hq2, hq3⟩ := mem_diagonalTriples.mp hq
  have h2 : p.2.1 = q.2.1 := by omega
  exact Prod.ext h1 (Prod.ext h2 h3)

/-- The price transfer.  `hrestrict` is the restriction-monotonicity axiom of
the spectral point applied to the three wires, together with the normalisation
`H (Delta_S q) = delta S * log_2 q`: the price of the surviving diagonal is at
most `(d a b + d b z + d z a) * log_2 n`.  The count `floor (n / 3) * |B|` then
replaces the diagonal size on the left. -/
theorem semiperimeter_bound' (n : ℕ) (B : Finset ℕ)
    (hB : B ⊆ Icc 1 (n / 3)) (hap : ThreeAPFree B) (hne : B.Nonempty)
    (δ S : ℝ) (hδ : 0 ≤ δ)
    (hrestrict : δ * Real.logb 2 ((restrictedTriples n B).card : ℝ) ≤
      S * Real.logb 2 (n : ℝ)) :
    δ * Real.logb 2 (((n / 3 : ℕ) : ℝ) * (B.card : ℝ)) ≤
      S * Real.logb 2 (n : ℝ) := by
  have hMle : (n / 3) * B.card ≤ (restrictedTriples n B).card :=
    le_card_restrictedTriples n B hB hap
  have hMleR : ((n / 3 : ℕ) : ℝ) * (B.card : ℝ) ≤
      ((restrictedTriples n B).card : ℝ) := by
    rw [← Nat.cast_mul]
    exact_mod_cast hMle
  have hMpos : (0 : ℝ) < ((n / 3 : ℕ) : ℝ) * (B.card : ℝ) := by
    have hcard : 0 < B.card := Finset.card_pos.mpr hne
    obtain ⟨u, hu⟩ := hne
    have hu2 : u ≤ n / 3 := (Finset.mem_Icc.mp (hB hu)).2
    have hu1 : 1 ≤ u := (Finset.mem_Icc.mp (hB hu)).1
    have hq1 : 0 < n / 3 := by omega
    have hmul : (0 : ℝ) < (((n / 3) * B.card : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos hq1 hcard
    rwa [Nat.cast_mul] at hmul
  have hlog : Real.logb 2 (((n / 3 : ℕ) : ℝ) * (B.card : ℝ)) ≤
      Real.logb 2 ((restrictedTriples n B).card : ℝ) := by
    apply Real.logb_le_logb_of_le (b := 2) (by norm_num) hMpos
    exact hMleR
  calc δ * Real.logb 2 (((n / 3 : ℕ) : ℝ) * (B.card : ℝ))
      ≤ δ * Real.logb 2 ((restrictedTriples n B).card : ℝ) :=
        mul_le_mul_of_nonneg_left hlog hδ
    _ ≤ S * Real.logb 2 (n : ℝ) := hrestrict

/-- The semiperimeter bound of the paper, with `S` written as the sum of the
three pairwise distances. -/
theorem semiperimeter_bound (n : ℕ) (B : Finset ℕ)
    (hB : B ⊆ Icc 1 (n / 3)) (hap : ThreeAPFree B) (hne : B.Nonempty)
    (δ dab dbz dza : ℝ) (hδ : 0 ≤ δ)
    (hrestrict : δ * Real.logb 2 ((restrictedTriples n B).card : ℝ) ≤
      (dab + dbz + dza) * Real.logb 2 (n : ℝ)) :
    δ * Real.logb 2 (((n / 3 : ℕ) : ℝ) * (B.card : ℝ)) ≤
      (dab + dbz + dza) * Real.logb 2 (n : ℝ) :=
  semiperimeter_bound' n B hB hap hne δ (dab + dbz + dza) hδ hrestrict

/-- The clean finite shadow of `2 * delta <= per`: if the diagonal is at least
`n^(3/2)` in size, then the semiperimeter bound improves to `3 delta <= 2 S`,
which is within `1 / 3` of the paper's asymptotic constant `1 / 2`. -/
theorem three_delta_le_two_mul_of_sq_ge_cube (n : ℕ) (B : Finset ℕ)
    (hB : B ⊆ Icc 1 (n / 3)) (hap : ThreeAPFree B) (hne : B.Nonempty)
    (δ S : ℝ) (hδ : 0 ≤ δ)
    (hrestrict : δ * Real.logb 2 ((restrictedTriples n B).card : ℝ) ≤
      S * Real.logb 2 (n : ℝ))
    (hcube : (n : ℝ) ^ 3 ≤ (((n / 3 : ℕ) : ℝ) * (B.card : ℝ)) ^ 2) :
    3 * δ ≤ 2 * S := by
  have hmain : δ * Real.logb 2 (((n / 3 : ℕ) : ℝ) * (B.card : ℝ)) ≤
      S * Real.logb 2 (n : ℝ) :=
    semiperimeter_bound' n B hB hap hne δ S hδ hrestrict
  obtain ⟨u, hu⟩ := hne
  have hu2 : u ≤ n / 3 := (Finset.mem_Icc.mp (hB hu)).2
  have hu1 : 1 ≤ u := (Finset.mem_Icc.mp (hB hu)).1
  have hn3 : 3 ≤ n := by
    have h := Nat.div_mul_le_self n 3
    omega
  have hn2 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlog : 3 * Real.log (n : ℝ) ≤
      2 * Real.log (((n / 3 : ℕ) : ℝ) * (B.card : ℝ)) := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < (n : ℝ) ^ 3) hcube
    rw [Real.log_pow, Real.log_pow] at h
    norm_num at h
    linarith
  have hlogb : (3 / 2 : ℝ) * Real.logb 2 (n : ℝ) ≤
      Real.logb 2 (((n / 3 : ℕ) : ℝ) * (B.card : ℝ)) := by
    have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    simp only [Real.logb]
    rw [← mul_div_assoc]
    exact (div_le_div_iff_of_pos_right h2).mpr (by linarith)
  have hL : (0 : ℝ) < Real.logb 2 (n : ℝ) :=
    Real.logb_pos (by norm_num) hn2
  have h2 : δ * ((3 / 2 : ℝ) * Real.logb 2 (n : ℝ)) ≤
      S * Real.logb 2 (n : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left hlogb hδ) hmain
  have h3 : ((3 / 2 : ℝ) * δ) * Real.logb 2 (n : ℝ) ≤
      S * Real.logb 2 (n : ℝ) := by
    calc ((3 / 2 : ℝ) * δ) * Real.logb 2 (n : ℝ)
        = δ * ((3 / 2 : ℝ) * Real.logb 2 (n : ℝ)) := by ring
      _ ≤ S * Real.logb 2 (n : ℝ) := h2
  have h4 : (3 / 2 : ℝ) * δ ≤ S := le_of_mul_le_mul_right h3 hL
  linarith

end GoldbachCircleToolkit.A3AP

#print axioms GoldbachCircleToolkit.A3AP.ThreeAPFree
#print axioms GoldbachCircleToolkit.A3AP.threeAPFree_iff_root
#print axioms GoldbachCircleToolkit.A3AP.restrictedTriples
#print axioms GoldbachCircleToolkit.A3AP.diagonalTriples
#print axioms GoldbachCircleToolkit.A3AP.restrictedTriples_eq_diagonalTriples
#print axioms GoldbachCircleToolkit.A3AP.card_restrictedTriples
#print axioms GoldbachCircleToolkit.A3AP.le_card_restrictedTriples
#print axioms GoldbachCircleToolkit.A3AP.determined_by_first_two
#print axioms GoldbachCircleToolkit.A3AP.determined_by_last_two
#print axioms GoldbachCircleToolkit.A3AP.determined_by_first_and_last
#print axioms GoldbachCircleToolkit.A3AP.semiperimeter_bound'
#print axioms GoldbachCircleToolkit.A3AP.semiperimeter_bound
#print axioms GoldbachCircleToolkit.A3AP.three_delta_le_two_mul_of_sq_ge_cube
