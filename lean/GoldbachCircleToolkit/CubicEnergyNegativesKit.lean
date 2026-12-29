/-
Copyright (c) 2026 tfdbwv565-hash. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Two-term additive-energy slices defeat sub-polynomial bounds for the standard cubics.

The module defines the fully cross-disjoint two-term slice `slice2Off` of an integral
polynomial `P` on a finite window `s` at level `c`, and the energy hypothesis `hEnergy`:
a power bound in the window size valid for every positive exponent. It then proves that
`hEnergy` is false for the shifted cube families and quantitatively refutes exponents
below two:

* the taxicab-line identity `(6s-5)^3 + (3s+2)^3 = (6s-3)^3 + (3s-6)^3 + 126` makes the
  slice of `X^3` at level `126` grow linearly in the window size, so `not_hEnergy_X3`
  fails at exponent one half; the same holds for every constant shift and every translate
  of `X^3`;
* point-symmetric cubics pair up through the centre: for odd `P` the shifted form
  `P(X-m) + a(X-m) + z` has `(m-1)(m-2)` cross-disjoint slice pairs at level zero on the
  window `Icc 1 (2m-1)`, defeating any uniform linear bound along the family.

The concrete cross-disjoint witness for `(X-20)^3` at level zero is `((3,37),(7,33))`:
`(3-20)^3 + (37-20)^3 = (-17)^3 + 17^3 = 0 = (-13)^3 + 13^3 = (7-20)^3 + (33-20)^3`.

Originally drafted for a research task of the upstream Goldbach repository (PR #8113,
closed unmerged); this file is adapted to the toolkit's pure-Mathlib Tier-1 layout.
-/
import Mathlib

open BigOperators Finset Polynomial

namespace GoldbachCircleToolkit.CubicEnergyNegatives

/-- The two-term slice: ordered pairs of ordered pairs with P-sum difference c. -/
def slice2 (P : Polynomial ℤ) (x9 : Finset ℕ) (c : ℤ) :
    Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((x9 ×ˢ x9) ×ˢ (x9 ×ˢ x9)).filter (fun q : (ℕ × ℕ) × (ℕ × ℕ) =>
    P.eval (q.1.1 : ℤ) + P.eval (q.1.2 : ℤ) - P.eval (q.2.1 : ℤ)
      - P.eval (q.2.2 : ℤ) = c)

/-- Two-term slice, fully cross-disjoint: the four coordinates are pairwise distinct. -/
def slice2Off (P : Polynomial ℤ) (x9 : Finset ℕ) (c : ℤ) :
    Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (slice2 P x9 c).filter (fun q : (ℕ × ℕ) × (ℕ × ℕ) =>
    q.1.1 ≠ q.2.1 ∧ q.1.1 ≠ q.2.2 ∧ q.1.2 ≠ q.2.1 ∧ q.1.2 ≠ q.2.2)

/-- Additive-energy hypothesis: a power bound with every positive exponent. -/
def hEnergy (P : Polynomial ℤ) : Prop :=
  ∀ δ : ℝ, (0 : ℝ) < δ →
    ∃ C : ℝ, (0 : ℝ) < C ∧
      ∀ s : Finset ℕ, ∀ c : ℤ,
        ((slice2Off P s c).card : ℝ) ≤ C * (s.card : ℝ) ^ δ


/-! ## 1. Structure theorem: point-symmetric cubics pair-sum to a constant -/

/-- Pointwise oddness follows from the composition identity `P.comp (-X) = -P`
(using `eval_comp` and negation-of-polynomial evaluation). -/
lemma eval_neg_of_odd (P : Polynomial ℤ) (hP : P.comp (-Polynomial.X) = -P) (t : ℤ) :
    P.eval (-t) = -P.eval t := by
  classical
  have h1 : P.eval (-t) = P.eval ((-Polynomial.X).eval t) := by rw [eval_neg, eval_X]
  rw [h1, ← eval_comp, hP, eval_neg]

/-- The symmetric centre form `Q = P(X - m) + z`. -/
noncomputable def shiftPoly (P : Polynomial ℤ) (m z : ℤ) : Polynomial ℤ :=
  P.comp (Polynomial.X - Polynomial.C m) + Polynomial.C z

lemma eval_shiftPoly (P : Polynomial ℤ) (m z u : ℤ) :
    (shiftPoly P m z).eval u = P.eval (u - m) + z := by
  classical
  unfold shiftPoly
  rw [eval_add, eval_comp, eval_sub, eval_X, eval_C, eval_C]

/-- **Pairing identity.** For odd `P`, `Q = P(X-m) + z` satisfies `Q(u) + Q(2m - u) = 2z`. -/
theorem shiftPoly_pair_sum (P : Polynomial ℤ) (hP : P.comp (-Polynomial.X) = -P)
    (m z : ℤ) (u : ℤ) :
    (shiftPoly P m z).eval u + (shiftPoly P m z).eval (2 * m - u) = 2 * z := by
  classical
  rw [eval_shiftPoly, eval_shiftPoly]
  have h : (2 * m - u) - m = -(u - m) := by ring
  rw [h, eval_neg_of_odd P hP]
  ring

/-- **Structure theorem (membership form).** For an odd `P`, any two reflected pairs
`(u, u')`, `(v, v')` with `u + u' = v + v' = 2m` inside a window `s`, with the four
coordinates cross-distinct, give a member of `slice2Off (P(X-m)+z) s 0`. -/
theorem mem_slice2Off_pair_pair {P : Polynomial ℤ} (hP : P.comp (-Polynomial.X) = -P)
    {m z : ℤ} {s : Finset ℕ} {u u' v v' : ℕ}
    (hu : (u : ℤ) + (u' : ℤ) = 2 * m) (hv : (v : ℤ) + (v' : ℤ) = 2 * m)
    (hsu : u ∈ s) (hsu' : u' ∈ s) (hsv : v ∈ s) (hsv' : v' ∈ s)
    (hd1 : u ≠ v) (hd2 : u ≠ v') (hd3 : u' ≠ v) (hd4 : u' ≠ v') :
    (((u, u'), (v, v')) ∈ slice2Off (shiftPoly P m z) s 0) := by
  classical
  have hsum_u : (shiftPoly P m z).eval (u : ℤ) + (shiftPoly P m z).eval (u' : ℤ) = 2 * z := by
    have : (u' : ℤ) = 2 * m - u := by linarith
    rw [this, shiftPoly_pair_sum P hP m z (u : ℤ)]
  have hsum_v : (shiftPoly P m z).eval (v : ℤ) + (shiftPoly P m z).eval (v' : ℤ) = 2 * z := by
    have : (v' : ℤ) = 2 * m - v := by linarith
    rw [this, shiftPoly_pair_sum P hP m z (v : ℤ)]
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hsu, hsu'⟩,
      Finset.mem_product.mpr ⟨hsv, hsv'⟩⟩, ?_⟩, hd1, hd2, hd3, hd4⟩
  have hgoal : (shiftPoly P m z).eval (u : ℤ) + (shiftPoly P m z).eval (u' : ℤ)
      - (shiftPoly P m z).eval (v : ℤ) - (shiftPoly P m z).eval (v' : ℤ) = (0 : ℤ) := by
    linarith
  convert hgoal using 1

/-! ### Oddness of the basic families -/

theorem odd_X3 :
    ((Polynomial.X : Polynomial ℤ) ^ (3 : ℕ)).comp (-Polynomial.X) =
      -((Polynomial.X : Polynomial ℤ) ^ (3 : ℕ)) := by
  classical
  refine Polynomial.funext (fun t => ?_)
  simp only [eval_comp, eval_pow, eval_X, eval_neg]
  ring

theorem odd_X3_add_CX (a : ℤ) :
    ((Polynomial.X : Polynomial ℤ) ^ (3 : ℕ) + Polynomial.C a * Polynomial.X).comp
      (-Polynomial.X) =
      -((Polynomial.X : Polynomial ℤ) ^ (3 : ℕ) + Polynomial.C a * Polynomial.X) := by
  classical
  refine Polynomial.funext (fun t => ?_)
  simp only [eval_comp, eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_neg]
  ring

/-! ## 2. The concrete witness: Q = (X - 20)^3 on Icc 1 39 -/

/-- The witness polynomial `Q = (X - 20)^3`, equal to `shiftPoly (X^3) 20 0`. -/
noncomputable def Q20 : Polynomial ℤ :=
  ((Polynomial.X : Polynomial ℤ) - Polynomial.C (20 : ℤ)) ^ (3 : ℕ)

lemma shiftPoly_X3_20 :
    shiftPoly ((Polynomial.X : Polynomial ℤ) ^ (3 : ℕ)) (20 : ℤ) (0 : ℤ) = Q20 := by
  classical
  unfold shiftPoly Q20
  rw [C_0, add_zero]
  exact (X_pow_comp : ((Polynomial.X : Polynomial ℤ) ^ (3 : ℕ)).comp
    ((Polynomial.X : Polynomial ℤ) - Polynomial.C (20 : ℤ)) =
    ((Polynomial.X : Polynomial ℤ) - Polynomial.C (20 : ℤ)) ^ (3 : ℕ))

/-- **Verified witness.** `((3,37),(7,33)) ∈ slice2Off Q20 (Icc 1 39) 0`: the shifted pairs
sum to `(3-20)^3 + (37-20)^3 = 0 = (7-20)^3 + (33-20)^3`, with four distinct coordinates in
`Icc 1 39`. (Note: the raw-cube claim `3^3 + 37^3 = 7^3 + 33^3` is false; the equality is for the
shifted cubes.) -/
theorem mem_slice2Off_witness :
    (((3, 37), (7, 33)) ∈ slice2Off Q20 (Finset.Icc (1 : ℕ) 39) (0 : ℤ)) := by
  classical
  rw [slice2Off, slice2]
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, and_assoc]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    ?_, by decide, by decide, by decide, by decide⟩
  unfold Q20
  simp only [eval_pow, eval_sub, eval_X, eval_C]
  norm_num

/-! ## 3. Quantitative structure: quadratic slices on symmetric windows -/

private def reflm (m n : ℕ) : ℕ := 2 * m - n

private lemma coe_add_reflm (m n : ℕ) (hmn : n ≤ m - 1) :
    (n : ℤ) + (reflm m n : ℤ) = 2 * (m : ℤ) := by
  classical
  unfold reflm
  have h : n ≤ 2 * m := by omega
  omega

/-- `Icc 1 b = range b |>.image ((·+1))`: the explicit bijection used below. -/
lemma Icc_one_eq_image_range (b : ℕ) :
    Finset.Icc 1 b = (Finset.range b).image (fun i => i + 1) := by
  classical
  ext n
  simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨n - 1, by omega, by omega⟩
  · rintro ⟨i, hi, rfl⟩
    omega

/-- `Icc 1 b` bijects with `range b` via `i + 1`, so its card is `b`. -/
lemma card_Icc_one (b : ℕ) (_hb : 1 ≤ b) : (Finset.Icc 1 b).card = b := by
  classical
  rw [Icc_one_eq_image_range,
    Finset.card_image_of_injective _ (fun _ _ h => Nat.succ_inj.mp h), Finset.card_range]

/-- `(Icc a b).card = b - a + 1` for `a ≤ b`, via the `range`-image bijection. -/
lemma card_Icc_le (a b : ℕ) (hab : a ≤ b) : (Icc a b).card = b - a + 1 := by
  classical
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
  have hI : Finset.Icc a (a + d) = (Finset.range (d + 1)).image (fun i => a + i) := by
    classical
    ext n
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨n - a, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩
      omega
  rw [hI, Finset.card_image_of_injective _ (fun _ _ h => by simpa using h),
    Finset.card_range]
  omega

/-- **Main quantitative theorem.** For every odd `P`, centre `m ≥ 2`, offset `z`: the
cross-distinct two-term slice of `Q = P(X-m)+z` at `0` on the window `Icc 1 (2m-1)` has at
least `(m-1)(m-2)` elements. Since `|Icc 1 (2m-1)| = 2m-1`, any power bound
`(slice2Off Q s c).card ≤ C * |s|^θ` valid on these windows forces `θ ≥ 2 - o(1)`. -/
theorem card_slice2Off_odd_shift (P : Polynomial ℤ) (hP : P.comp (-Polynomial.X) = -P)
    (m : ℕ) (hm : 2 ≤ m) (z : ℤ) :
    (m - 1) * (m - 2) ≤
      (slice2Off (shiftPoly P (m : ℤ) z) (Finset.Icc 1 (2 * m - 1)) (0 : ℤ)).card := by
  classical
  set D := (Icc 1 (m - 1) ×ˢ Icc 1 (m - 1)).filter
    (fun p : ℕ × ℕ => p.1 ≠ p.2) with hD
  have h1m : 1 ≤ m - 1 := by omega
  have hcardD : D.card = (m - 1) * (m - 2) := by
    rw [hD]
    have hsub : (Icc 1 (m - 1)).image (fun n : ℕ => (n, n)) ⊆
        Icc 1 (m - 1) ×ˢ Icc 1 (m - 1) := by
      intro p hp
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_product.mpr ⟨hn, hn⟩
    have hdeq : (Icc 1 (m - 1) ×ˢ Icc 1 (m - 1)).filter
        (fun p : ℕ × ℕ => p.1 ≠ p.2) =
          (Icc 1 (m - 1) ×ˢ Icc 1 (m - 1)) \
            (Icc 1 (m - 1)).image (fun n : ℕ => (n, n)) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_product, Finset.mem_image]
      constructor
      · rintro ⟨⟨h1, h2⟩, hne⟩
        refine ⟨⟨h1, h2⟩, fun h => hne ?_⟩
        obtain ⟨n, hn, heq⟩ := h
        obtain ⟨e1, e2⟩ := Prod.mk.inj heq
        exact e1.symm.trans e2
      · rintro ⟨⟨h1, h2⟩, hnd⟩
        refine ⟨⟨h1, h2⟩, fun heq => hnd ⟨p.1, h1, Prod.ext rfl heq⟩⟩
    rw [hdeq, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_product,
      Finset.card_image_of_injective _ (fun x y h => by
        simp only [Prod.mk.injEq] at h
        exact h.left),
      card_Icc_one (m - 1) h1m]
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    have h9 : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) := by
      rw [Nat.succ_mul, Nat.mul_comm]
    rw [show (k + 2 - 1 = k + 1) from by omega, show (k + 2 - 2 = k) from by omega]
    rw [h9, Nat.add_sub_cancel]
  have hw_mem : ∀ n ∈ Icc 1 (m - 1), reflm m n ∈ Icc 1 (2 * m - 1) := by
    intro n hn
    rw [Finset.mem_Icc] at hn ⊢
    unfold reflm
    omega
  have hw2 : Icc 1 (m - 1) ⊆ Icc 1 (2 * m - 1) := by
    intro n hn
    rw [Finset.mem_Icc] at hn ⊢
    omega
  have hw_eq : ∀ n ∈ Icc 1 (m - 1), (n : ℤ) + (reflm m n : ℤ) = 2 * (m : ℤ) := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    exact coe_add_reflm m n hn.2
  set f : ℕ × ℕ → (ℕ × ℕ) × (ℕ × ℕ) :=
    fun p => ((p.1, reflm m p.1), (p.2, reflm m p.2)) with hf
  have hmem : ∀ p ∈ D, f p ∈
      slice2Off (shiftPoly P (m : ℤ) z) (Icc 1 (2 * m - 1)) (0 : ℤ) := by
    intro p hp
    rw [hD, Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨⟨hn, hk⟩, hne⟩ := hp
    have hb1 : 1 ≤ p.1 ∧ p.1 ≤ m - 1 := Finset.mem_Icc.mp hn
    have hb2 : 1 ≤ p.2 ∧ p.2 ≤ m - 1 := Finset.mem_Icc.mp hk
    have hn' : reflm m p.1 ∈ Icc 1 (2 * m - 1) := hw_mem p.1 hn
    have hk' : reflm m p.2 ∈ Icc 1 (2 * m - 1) := hw_mem p.2 hk
    have heq1 : (p.1 : ℤ) + (reflm m p.1 : ℤ) = 2 * (m : ℤ) := hw_eq p.1 hn
    have heq2 : (p.2 : ℤ) + (reflm m p.2 : ℤ) = 2 * (m : ℤ) := hw_eq p.2 hk
    refine mem_slice2Off_pair_pair hP heq1 heq2 (hw2 hn) hn' (hw2 hk) hk' ?_ ?_ ?_ ?_
    · omega
    · unfold reflm
      omega
    · unfold reflm
      omega
    · unfold reflm
      omega
  have hfinj : Set.InjOn f (↑D : Set (ℕ × ℕ)) := by
    intro p _ q _ he
    obtain ⟨h1, h2⟩ := Prod.ext_iff.mp he
    obtain ⟨h1', _⟩ := Prod.ext_iff.mp h1
    obtain ⟨h2', _⟩ := Prod.ext_iff.mp h2
    exact Prod.ext h1' h2'
  have h1 : D.card ≤ (Finset.image f D).card :=
    (Finset.card_image_of_injOn hfinj).symm.le
  have h2 : (Finset.image f D).card ≤
      (slice2Off (shiftPoly P (m : ℤ) z) (Icc 1 (2 * m - 1)) (0 : ℤ)).card :=
    Finset.card_le_card (Finset.image_subset_iff.mpr hmem)
  exact hcardD ▸ h1.trans h2

/-- The witness makes the slice nonempty. Proved from the quadratic lower bound (at `m = 20`
the slice has `≥ 342` elements, hence `> 0`), NOT by referencing `mem_slice2Off_witness`:
in this pinned snapshot, ANY defeq check of a concrete membership into the
`39^4`-element filtered finset traverses the underlying list and exhausts the recursion depth. -/
theorem slice2Off_Q20_nonempty :
    0 < (slice2Off Q20 (Finset.Icc (1 : ℕ) 39) (0 : ℤ)).card := by
  classical
  have h := card_slice2Off_odd_shift
    ((Polynomial.X : Polynomial ℤ) ^ (3 : ℕ)) odd_X3 (20 : ℕ) (by decide) (0 : ℤ)
  have h20 : shiftPoly ((Polynomial.X : Polynomial ℤ) ^ (3 : ℕ)) ((20 : ℕ) : ℤ) (0 : ℤ) = Q20 :=
    shiftPoly_X3_20
  rw [h20] at h
  norm_num at h
  omega

/-- Same count for the written-out symmetric family `(X-m)^3 + a(X-m) + z`. -/
theorem card_slice2Off_symm_cubic (a : ℤ) (m : ℕ) (z : ℤ) (hm : 2 ≤ m) :
    (m - 1) * (m - 2) ≤
      (slice2Off (((Polynomial.X : Polynomial ℤ) - Polynomial.C (m : ℤ)) ^ (3 : ℕ)
          + Polynomial.C a * ((Polynomial.X : Polynomial ℤ) - Polynomial.C (m : ℤ))
          + Polynomial.C z)
        (Finset.Icc 1 (2 * m - 1)) (0 : ℤ)).card := by
  classical
  have hkey : ((Polynomial.X : Polynomial ℤ) - Polynomial.C (m : ℤ)) ^ (3 : ℕ)
      + Polynomial.C a * ((Polynomial.X : Polynomial ℤ) - Polynomial.C (m : ℤ))
        + Polynomial.C z =
        shiftPoly ((Polynomial.X : Polynomial ℤ) ^ (3 : ℕ) + Polynomial.C a * Polynomial.X)
          (m : ℤ) z := by
    unfold shiftPoly
    rw [add_comp, mul_comp _ _ _, X_comp, C_comp]
    rw [show ((Polynomial.X : Polynomial ℤ) ^ (3 : ℕ)).comp
        ((Polynomial.X : Polynomial ℤ) - Polynomial.C (m : ℤ)) =
        ((Polynomial.X : Polynomial ℤ) - Polynomial.C (m : ℤ)) ^ (3 : ℕ) from X_pow_comp]
  have h := card_slice2Off_odd_shift
    ((Polynomial.X : Polynomial ℤ) ^ (3 : ℕ) + Polynomial.C a * Polynomial.X)
    (odd_X3_add_CX a) m hm z
  rw [← hkey] at h
  exact h

/-- **The linear bound fails uniformly along the symmetric family:** for every real `C > 0`
there is a symmetric cubic `Q_m = (X - m)^3` (`m := 2*⌈C⌉ + 8`) whose natural window
`Icc 1 (2m-1)` violates `card ≤ C * |s|`. -/
theorem exists_linear_violation (C : ℝ) (hC : (0 : ℝ) < C) :
    ∃ (m : ℕ) (s : Finset ℕ), s = Finset.Icc 1 (2 * m - 1) ∧
      (C : ℝ) * (s.card : ℝ) <
        ((slice2Off (shiftPoly ((Polynomial.X : Polynomial ℤ) ^ (3 : ℕ)) (m : ℤ) (0 : ℤ))
          s (0 : ℤ)).card : ℝ) := by
  classical
  set m : ℕ := 2 * Nat.ceil C + 8 with hm
  have hcm : (2 : ℝ) * C ≤ (m : ℝ) - 8 := by
    have h1 : (C : ℝ) ≤ Nat.ceil C := Nat.le_ceil C
    rw [hm]
    push_cast
    linarith
  have hm8 : (8 : ℝ) ≤ m := by
    have : (8 : ℕ) ≤ m := by
      rw [hm]
      omega
    exact_mod_cast this
  have hm2 : (2 : ℕ) ≤ m := by
    have : (8 : ℕ) ≤ m := by
      rw [hm]
      omega
    omega
  use m, Icc 1 (2 * m - 1)
  constructor
  · rfl
  · have h1 : (((m - 1 : ℕ) * (m - 2 : ℕ) : ℕ) : ℝ) = (m : ℝ) * m - 3 * m + 2 := by
      have ha : (((m - 1 : ℕ) : ℝ)) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub (show (1 : ℕ) ≤ m by omega)]
        norm_num
      have hbb : (((m - 2 : ℕ) : ℝ)) = (m : ℝ) - 2 := by
        rw [Nat.cast_sub (show (2 : ℕ) ≤ m by omega)]
        norm_num
      push_cast
      rw [ha, hbb]
      ring
    have h2 : (((2 * m - 1 : ℕ) : ℝ)) = (2 : ℝ) * m - 1 := by
      rw [Nat.cast_sub (show (1 : ℕ) ≤ 2 * m by omega)]
      push_cast
      ring
    have hcard : ((slice2Off (shiftPoly ((Polynomial.X : Polynomial ℤ) ^ (3 : ℕ)) (m : ℤ) (0 : ℤ))
        (Icc 1 (2 * m - 1)) (0 : ℤ)).card : ℝ) ≥ (m : ℝ) * m - 3 * m + 2 := by
      have hc : (((m - 1 : ℕ) * (m - 2 : ℕ) : ℕ) : ℝ) ≤
          ((slice2Off (shiftPoly ((Polynomial.X : Polynomial ℤ) ^ (3 : ℕ)) (m : ℤ) (0 : ℤ))
            (Icc 1 (2 * m - 1)) (0 : ℤ)).card : ℝ) :=
        Nat.cast_le.mpr
          (card_slice2Off_odd_shift ((Polynomial.X : Polynomial ℤ) ^ (3 : ℕ)) odd_X3 m hm2 0)
      rw [h1] at hc
      exact hc
    have hsc : ((Icc 1 (2 * m - 1) : Finset ℕ).card : ℝ) = (2 : ℝ) * m - 1 := by
      rw [card_Icc_one (2 * m - 1) (by omega)]
      exact h2
    rw [hsc]
    nlinarith

/-! ## 4. Transfer fact: constant shifts leave slices exactly invariant -/

/-- Constant shifts leave `slice2` EXACTLY invariant (the four constants cancel). -/
theorem slice2_C_add (P : Polynomial ℤ) (s : Finset ℕ) (c e : ℤ) :
    slice2 (P + Polynomial.C e) s c = slice2 P s c := by
  classical
  refine Finset.ext (fun q => ?_)
  unfold slice2
  simp only [Finset.mem_filter]
  by_cases hq : q ∈ ((s ×ˢ s) ×ˢ (s ×ˢ s))
  · refine and_congr_right (fun _ => ?_)
    have h1 : (P + Polynomial.C e).eval (q.1.1 : ℤ) = P.eval (q.1.1 : ℤ) + e := by
      rw [eval_add, eval_C]
    have h2 : (P + Polynomial.C e).eval (q.1.2 : ℤ) = P.eval (q.1.2 : ℤ) + e := by
      rw [eval_add, eval_C]
    have h3 : (P + Polynomial.C e).eval (q.2.1 : ℤ) = P.eval (q.2.1 : ℤ) + e := by
      rw [eval_add, eval_C]
    have h4 : (P + Polynomial.C e).eval (q.2.2 : ℤ) = P.eval (q.2.2 : ℤ) + e := by
      rw [eval_add, eval_C]
    rw [h1, h2, h3, h4]
    ring_nf
  · exact ⟨fun h => (hq h.1).elim, fun h => (hq h.1).elim⟩

theorem slice2Off_C_add (P : Polynomial ℤ) (s : Finset ℕ) (c e : ℤ) :
    slice2Off (P + Polynomial.C e) s c = slice2Off P s c := by
  classical
  unfold slice2Off
  rw [slice2_C_add]

/-! ## 5. hEnergy fails -/

/-- **The linear taxicab identity** (discovered by exhaustive small-coefficient search,
verified here by `ring`): for all integers `s`,
`(6s-5)^3 + (3s+2)^3 = (6s-3)^3 + (3s-6)^3 + 126`. -/
theorem linear_family_c126 (s : ℤ) :
    (6 * s - 5) ^ (3 : ℕ) + (3 * s + 2) ^ (3 : ℕ) =
      (6 * s - 3) ^ (3 : ℕ) + (3 * s - 6) ^ (3 : ℕ) + 126 := by
  ring

/-- **Linear slice growth for `X^3`**: `(K - 2) ≤ (slice2Off X^3 (Icc 1 (6K)) 126).card`,
i.e. the slice at fixed `c = 126` grows at least LINEARLY in the window size `6K`. -/
theorem slice2Off_X3_family (K : ℕ) (hK : 3 ≤ K) :
    (K - 2) ≤
      (slice2Off ((Polynomial.X : Polynomial ℤ) ^ (3 : ℕ)) (Finset.Icc 1 (6 * K)) (126 : ℤ)).card := by
  classical
  let g : ℕ → (ℕ × ℕ) × (ℕ × ℕ) :=
    fun s => ((6 * s - 5, 3 * s + 2), (6 * s - 3, 3 * s - 6))
  have hg : ∀ s, g s = ((6 * s - 5, 3 * s + 2), (6 * s - 3, 3 * s - 6)) := fun _ => rfl
  have hmem : ∀ s ∈ Finset.Icc 3 K, g s ∈
      slice2Off ((Polynomial.X : Polynomial ℤ) ^ (3 : ℕ)) (Icc 1 (6 * K)) (126 : ℤ) := by
    intro s hs
    rw [Finset.mem_Icc] at hs
    obtain ⟨hs3, hsK⟩ := hs
    rw [hg]
    have heval : ∀ y : ℕ, ((Polynomial.X : Polynomial ℤ) ^ (3 : ℕ)).eval (y : ℤ) =
        (y : ℤ) ^ (3 : ℕ) := by
      intro y
      rw [eval_pow, eval_X]
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩,
        Finset.mem_product.mpr ⟨?_, ?_⟩⟩, ?_⟩, ?_, ?_, ?_, ?_⟩
    · simp only [Finset.mem_Icc]
      omega
    · simp only [Finset.mem_Icc]
      omega
    · simp only [Finset.mem_Icc]
      omega
    · simp only [Finset.mem_Icc]
      omega
    · rw [heval, heval, heval, heval]
      have hc1 : ((6 * s - 5 : ℕ) : ℤ) = 6 * (s : ℤ) - 5 := by
        rw [Nat.cast_sub (show (5 : ℕ) ≤ 6 * s by omega)]
        push_cast
        ring
      have hc2 : ((3 * s + 2 : ℕ) : ℤ) = 3 * (s : ℤ) + 2 := by push_cast; ring
      have hc3 : ((6 * s - 3 : ℕ) : ℤ) = 6 * (s : ℤ) - 3 := by
        rw [Nat.cast_sub (show (3 : ℕ) ≤ 6 * s by omega)]
        push_cast
        ring
      have hc4 : ((3 * s - 6 : ℕ) : ℤ) = 3 * (s : ℤ) - 6 := by
        rw [Nat.cast_sub (show (6 : ℕ) ≤ 3 * s by omega)]
        push_cast
        ring
      rw [hc1, hc2, hc3, hc4]
      have h := linear_family_c126 (s : ℤ)
      linarith
    · simp only [ne_eq]
      omega
    · simp only [ne_eq]
      omega
    · simp only [ne_eq]
      omega
    · simp only [ne_eq]
      omega
  have hinj : Function.Injective g := by
    intro a b hab
    rw [hg, hg] at hab
    simp only [Prod.mk.injEq] at hab
    obtain ⟨h1, _⟩ := hab
    obtain ⟨h2, _⟩ := h1
    omega
  have hcard : (Icc 3 K).card = K - 2 := by
    rw [card_Icc_le 3 K (by omega)]
    omega
  have hle : (Finset.image g (Icc 3 K)) ⊆
      slice2Off ((Polynomial.X : Polynomial ℤ) ^ (3 : ℕ)) (Icc 1 (6 * K)) (126 : ℤ) :=
    Finset.image_subset_iff.mpr hmem
  calc (K - 2) = (Icc 3 K).card := hcard.symm
    _ = (Finset.image g (Icc 3 K)).card :=
        (Finset.card_image_of_injective _ hinj).symm
    _ ≤ _ := Finset.card_le_card hle

/-- **`hEnergy (X^3)` fails**: the exponent `δ := 1/2` is violated
(`(K - 2) ≤ card ≤ C * (6K)^(1/2)` has no solution `C` for large `K`). -/
theorem not_hEnergy_X3 : ¬ hEnergy ((Polynomial.X : Polynomial ℤ) ^ (3 : ℕ)) := by
  classical
  intro hE
  obtain ⟨C, hCpos, hbound⟩ := hE ((1 : ℝ) / 2) (by norm_num)
  obtain ⟨K, hK⟩ := exists_nat_gt (36 * C * C + 8)
  have hK3 : (3 : ℕ) ≤ K := by
    have hlt : (3 : ℝ) < (K : ℝ) := by
      have hpos : (0 : ℝ) ≤ 36 * C * C := by positivity
      linarith
    exact (Nat.cast_lt.mp hlt).le
  have hb := hbound (Icc 1 (6 * K)) 126
  have hcard : (K : ℝ) - 2 ≤
      ((slice2Off ((Polynomial.X : Polynomial ℤ) ^ (3 : ℕ)) (Icc 1 (6 * K)) (126 : ℤ)).card : ℝ) := by
    have h := slice2Off_X3_family K hK3
    have h1 : (((K - 2 : ℕ) : ℝ)) = (K : ℝ) - 2 := by
      rw [Nat.cast_sub (show (2 : ℕ) ≤ K by omega)]
      norm_num
    rw [← h1]
    exact_mod_cast h
  have hsc : ((Icc 1 (6 * K) : Finset ℕ).card : ℝ) = 6 * K := by
    rw [card_Icc_one (6 * K) (by omega)]
    norm_cast
  have hsq : (6 * (K : ℝ)) ^ ((1 : ℝ) / 2) ≤ 3 * Real.sqrt K := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (6 : ℝ))]
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    rw [Real.sqrt_le_left (by positivity : (0 : ℝ) ≤ (3 : ℝ))]
    norm_num
  have hlt : (K : ℝ) - 2 > C * (6 * (K : ℝ)) ^ ((1 : ℝ) / 2) := by
    have hC0 : (0 : ℝ) ≤ C := le_of_lt hCpos
    have hK6 : (6 : ℝ) * C < Real.sqrt K := by
      rw [Real.lt_sqrt (show (0 : ℝ) ≤ 6 * C by positivity)]
      have h36 : (36 : ℝ) * C * C = (6 * C) * (6 * C) := by ring
      nlinarith
    have h2 : (K : ℝ) - 2 ≥ (K : ℝ) / 2 := by
      have hK4 : (4 : ℝ) ≤ K := by
        have : (4 : ℝ) < 36 * C * C + 8 := by nlinarith
        linarith
      linarith
    have hsqK : Real.sqrt K * Real.sqrt K = (K : ℝ) :=
      Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ (K : ℝ))
    have h6 : (0 : ℝ) ≤ 6 * C := by linarith
    have h3 : (K : ℝ) / 2 > 3 * C * Real.sqrt K := by
      nlinarith [Real.sqrt_nonneg K]
    have h4 : C * (6 * (K : ℝ)) ^ ((1 : ℝ) / 2) ≤ 3 * C * Real.sqrt K := by
      calc C * (6 * (K : ℝ)) ^ ((1 : ℝ) / 2) ≤ C * (3 * Real.sqrt K) :=
          mul_le_mul_of_nonneg_left hsq hC0
        _ = 3 * C * Real.sqrt K := by ring
    linarith
  have hcontra : (K : ℝ) - 2 ≤ C * (6 * (K : ℝ)) ^ ((1 : ℝ) / 2) := by
    rw [hsc] at hb
    exact hcard.trans hb
  linarith

/-- `hEnergy (X^3 + C e)` fails for every `e` (constants cancel in slices). -/
theorem not_hEnergy_X3pC (e : ℤ) :
    ¬ hEnergy ((Polynomial.X : Polynomial ℤ) ^ (3 : ℕ) + Polynomial.C e) := by
  classical
  intro hE
  refine not_hEnergy_X3 (fun δ hδ => ?_)
  obtain ⟨C, hC, hbound⟩ := hE δ hδ
  exact ⟨C, hC, fun s c => by
    rw [← slice2Off_C_add]
    exact hbound s c⟩

/-- **Every translate `(X - m)^3 + C z` fails `hEnergy`** (exponent `δ := 1/2`): the linear
family of `X^3` transports by window translation `x ↦ x + m`. -/
theorem not_hEnergy_X3_shift (m : ℕ) (z : ℤ) :
    ¬ hEnergy (((Polynomial.X : Polynomial ℤ) - Polynomial.C (m : ℤ)) ^ (3 : ℕ)
      + Polynomial.C z) := by
  classical
  intro hE
  obtain ⟨C, hCpos, hbound⟩ := hE ((1 : ℝ) / 2) (by norm_num)
  obtain ⟨K, hK⟩ := exists_nat_gt (36 * C * C + 8)
  have hK3 : (3 : ℕ) ≤ K := by
    have hlt : (3 : ℝ) < (K : ℝ) := by
      have hpos : (0 : ℝ) ≤ 36 * C * C := by positivity
      linarith
    exact (Nat.cast_lt.mp hlt).le
  let g : ℕ → (ℕ × ℕ) × (ℕ × ℕ) :=
    fun s => ((6 * s - 5 + m, 3 * s + 2 + m), (6 * s - 3 + m, 3 * s - 6 + m))
  have hg : ∀ s, g s = ((6 * s - 5 + m, 3 * s + 2 + m), (6 * s - 3 + m, 3 * s - 6 + m)) :=
    fun _ => rfl
  let S := Finset.image (fun x => x + m) (Icc 1 (6 * K))
  have hS : S = Finset.image (fun x => x + m) (Icc 1 (6 * K)) := rfl
  have heval : ∀ y : ℕ,
      (((Polynomial.X : Polynomial ℤ) - Polynomial.C (m : ℤ)) ^ (3 : ℕ)
        + Polynomial.C z).eval (y : ℤ) = ((y : ℤ) - m) ^ (3 : ℕ) + z := by
    intro y
    rw [eval_add, eval_pow, eval_sub, eval_X, eval_C, eval_C]
  have hmem : ∀ s ∈ Icc 3 K, g s ∈
      slice2Off (((Polynomial.X : Polynomial ℤ) - Polynomial.C (m : ℤ)) ^ (3 : ℕ)
        + Polynomial.C z) S (126 : ℤ) := by
    intro s hs
    rw [Finset.mem_Icc] at hs
    obtain ⟨hs3, hsK⟩ := hs
    rw [hg, hS]
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · refine Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩,
        Finset.mem_product.mpr ⟨?_, ?_⟩⟩
      · refine Finset.mem_image.mpr ⟨6 * s - 5, Finset.mem_Icc.mpr ⟨by omega, ?_⟩, rfl⟩
        have : 6 * s ≤ 6 * K := Nat.mul_le_mul_left 6 hsK
        omega
      · refine Finset.mem_image.mpr ⟨3 * s + 2, Finset.mem_Icc.mpr ⟨by omega, ?_⟩, rfl⟩
        have : 3 * s ≤ 3 * K := Nat.mul_le_mul_left 3 hsK
        omega
      · refine Finset.mem_image.mpr ⟨6 * s - 3, Finset.mem_Icc.mpr ⟨by omega, ?_⟩, rfl⟩
        have : 6 * s ≤ 6 * K := Nat.mul_le_mul_left 6 hsK
        omega
      · refine Finset.mem_image.mpr ⟨3 * s - 6, Finset.mem_Icc.mpr ⟨by omega, ?_⟩, rfl⟩
        have : 3 * s ≤ 3 * K := Nat.mul_le_mul_left 3 hsK
        omega
    · rw [heval, heval, heval, heval]
      have hc1 : (((6 * s - 5 + m : ℕ) : ℤ)) - (m : ℤ) = 6 * (s : ℤ) - 5 := by
        push_cast
        omega
      have hc2 : (((3 * s + 2 + m : ℕ) : ℤ)) - (m : ℤ) = 3 * (s : ℤ) + 2 := by
        push_cast
        omega
      have hc3 : (((6 * s - 3 + m : ℕ) : ℤ)) - (m : ℤ) = 6 * (s : ℤ) - 3 := by
        push_cast
        omega
      have hc4 : (((3 * s - 6 + m : ℕ) : ℤ)) - (m : ℤ) = 3 * (s : ℤ) - 6 := by
        push_cast
        omega
      rw [hc1, hc2, hc3, hc4]
      have h := linear_family_c126 (s : ℤ)
      linarith
    · simp only [ne_eq]
      omega
    · simp only [ne_eq]
      omega
    · simp only [ne_eq]
      omega
    · simp only [ne_eq]
      omega
  have hinj : Function.Injective g := by
    intro a b hab
    rw [hg, hg] at hab
    simp only [Prod.mk.injEq] at hab
    obtain ⟨h1, _⟩ := hab
    obtain ⟨h2, _⟩ := h1
    omega
  have hcard : (Icc 3 K).card = K - 2 := by
    rw [card_Icc_le 3 K (by omega)]
    omega
  have hsub : Finset.image g (Icc 3 K) ⊆
      slice2Off (((Polynomial.X : Polynomial ℤ) - Polynomial.C (m : ℤ)) ^ (3 : ℕ)
        + Polynomial.C z) S (126 : ℤ) :=
    Finset.image_subset_iff.mpr hmem
  have hlow : (K : ℝ) - 2 ≤
      ((slice2Off (((Polynomial.X : Polynomial ℤ) - Polynomial.C (m : ℤ)) ^ (3 : ℕ)
          + Polynomial.C z) S (126 : ℤ)).card : ℝ) := by
    have h2 : (K - 2 : ℕ) ≤ (slice2Off (((Polynomial.X : Polynomial ℤ)
        - Polynomial.C (m : ℤ)) ^ (3 : ℕ) + Polynomial.C z) S (126 : ℤ)).card := by
      calc (K - 2 : ℕ) = (Icc 3 K).card := hcard.symm
        _ = (Finset.image g (Icc 3 K)).card :=
            (Finset.card_image_of_injective _ hinj).symm
        _ ≤ _ := Finset.card_le_card hsub
    have h1 : (((K - 2 : ℕ) : ℝ)) = (K : ℝ) - 2 := by
      rw [Nat.cast_sub (show (2 : ℕ) ≤ K by omega)]
      norm_num
    rw [← h1]
    exact_mod_cast h2
  have hb := hbound S 126
  have hcw : (Icc 1 (6 * K)).card = 6 * K := by
    rw [card_Icc_one (6 * K) (by omega)]
  have hsc1 : S.card ≤ 6 * K := by
    rw [hS]
    exact (Finset.card_image_le.trans (Nat.le_of_eq hcw))
  have hsq : (6 * (K : ℝ)) ^ ((1 : ℝ) / 2) ≤ 3 * Real.sqrt K := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (6 : ℝ))]
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    rw [Real.sqrt_le_left (by positivity : (0 : ℝ) ≤ (3 : ℝ))]
    norm_num
  have hlt : (K : ℝ) - 2 > C * (6 * (K : ℝ)) ^ ((1 : ℝ) / 2) := by
    have hC0 : (0 : ℝ) ≤ C := le_of_lt hCpos
    have hK6 : (6 : ℝ) * C < Real.sqrt K := by
      rw [Real.lt_sqrt (show (0 : ℝ) ≤ 6 * C by positivity)]
      have h36 : (36 : ℝ) * C * C = (6 * C) * (6 * C) := by ring
      nlinarith
    have h2 : (K : ℝ) - 2 ≥ (K : ℝ) / 2 := by
      have hK4 : (4 : ℝ) ≤ K := by
        have : (4 : ℝ) < 36 * C * C + 8 := by nlinarith
        linarith
      linarith
    have hsqK : Real.sqrt K * Real.sqrt K = (K : ℝ) :=
      Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ (K : ℝ))
    have h6 : (0 : ℝ) ≤ 6 * C := by linarith
    have h3 : (K : ℝ) / 2 > 3 * C * Real.sqrt K := by
      nlinarith [Real.sqrt_nonneg K]
    have h4 : C * (6 * (K : ℝ)) ^ ((1 : ℝ) / 2) ≤ 3 * C * Real.sqrt K := by
      calc C * (6 * (K : ℝ)) ^ ((1 : ℝ) / 2) ≤ C * (3 * Real.sqrt K) :=
          mul_le_mul_of_nonneg_left hsq hC0
        _ = 3 * C * Real.sqrt K := by ring
    linarith
  have hcontra : (K : ℝ) - 2 ≤ C * (6 * (K : ℝ)) ^ ((1 : ℝ) / 2) := by
    have hsc : (S.card : ℝ) ≤ 6 * (K : ℝ) := by
      have hz : (S.card : ℝ) ≤ ((6 * K : ℕ) : ℝ) := by exact_mod_cast hsc1
      rw [Nat.cast_mul] at hz
      exact hz
    have h2r : (S.card : ℝ) ^ ((1 : ℝ) / 2) ≤ (6 * (K : ℝ)) ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow (Nat.cast_nonneg S.card) hsc
        (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2)
    calc (K : ℝ) - 2 ≤ C * (S.card : ℝ) ^ ((1 : ℝ) / 2) := hlow.trans hb
      _ ≤ C * (6 * (K : ℝ)) ^ ((1 : ℝ) / 2) := mul_le_mul_of_nonneg_left h2r (le_of_lt hCpos)
  linarith

/-- **Uniform failure of exponent `1` along the symmetric family**: for every `a : ℤ`, NO constant `C` bounds
`(slice2Off Q_m (Icc 1 (2m-1)) 0).card ≤ C * |Icc 1 (2m-1)|` uniformly in `m`, where
`Q_m(X) = (X-m)^3 + a(X-m) + a`. Combined with `card_slice2Off_odd_shift` (the count is
`(m-1)(m-2) = Θ(|s|^2)`), the best universal exponent along the family satisfies
`θ ≥ 2 - o(1)`. A fixed-`P` violation for `a ≠ 0` at any exponent would need an unbounded
equal 4-term sum family; this regime is left open. -/
theorem not_hEnergy_symm_cubic_uniform (a : ℤ) :
    ∀ (C : ℝ), 0 < C → ∃ (m : ℕ), 2 ≤ m ∧
      C * ((Icc 1 (2 * m - 1) : Finset ℕ).card : ℝ) <
        ((slice2Off (shiftPoly ((Polynomial.X : Polynomial ℤ) ^ (3 : ℕ)
            + Polynomial.C a * Polynomial.X) (m : ℤ) (a : ℤ))
          (Icc 1 (2 * m - 1)) (0 : ℤ)).card : ℝ) := by
  classical
  intro C hC
  obtain ⟨m, hm⟩ := exists_nat_gt (4 * C + 8)
  have hm2 : (2 : ℕ) ≤ m := by
    have hlt : (2 : ℝ) < (m : ℝ) := by
      have hpos : (0 : ℝ) ≤ 4 * C := by positivity
      linarith
    exact (Nat.cast_lt.mp hlt).le
  have hcard : ((m : ℝ) * m - 3 * m + 2) ≤
      ((slice2Off (shiftPoly ((Polynomial.X : Polynomial ℤ) ^ (3 : ℕ)
          + Polynomial.C a * Polynomial.X) (m : ℤ) (a : ℤ))
        (Icc 1 (2 * m - 1)) (0 : ℤ)).card : ℝ) := by
    have h1 : (((m - 1 : ℕ) * (m - 2 : ℕ) : ℕ) : ℝ) = (m : ℝ) * m - 3 * m + 2 := by
      have ha : (((m - 1 : ℕ) : ℝ)) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub (show (1 : ℕ) ≤ m by omega)]
        norm_num
      have hbb : (((m - 2 : ℕ) : ℝ)) = (m : ℝ) - 2 := by
        rw [Nat.cast_sub (show (2 : ℕ) ≤ m by omega)]
        norm_num
      push_cast
      rw [ha, hbb]
      ring
    have h2 : (((m - 1 : ℕ) * (m - 2 : ℕ) : ℕ) : ℝ) ≤
        ((slice2Off (shiftPoly ((Polynomial.X : Polynomial ℤ) ^ (3 : ℕ)
            + Polynomial.C a * Polynomial.X) (m : ℤ) (a : ℤ))
          (Icc 1 (2 * m - 1)) (0 : ℤ)).card : ℝ) := Nat.cast_le.mpr (card_slice2Off_odd_shift
      ((Polynomial.X : Polynomial ℤ) ^ (3 : ℕ) + Polynomial.C a * Polynomial.X)
      (odd_X3_add_CX a) m hm2 a)
    rw [← h1]
    exact h2
  have hm8 : (8 : ℝ) < m := by linarith
  have hq1 : C * (2 * (m : ℝ) - 1) < (m : ℝ) * m / 2 := by nlinarith
  have hq2 : (m : ℝ) * m / 2 ≤ (m : ℝ) * m - 3 * m + 2 := by nlinarith
  use m, hm2
  have hsc : ((Icc 1 (2 * m - 1) : Finset ℕ).card : ℝ) = (2 : ℝ) * (m : ℝ) - 1 := by
    rw [card_Icc_one (2 * m - 1) (by omega)]
    rw [Nat.cast_sub (show (1 : ℕ) ≤ 2 * m by omega)]
    push_cast
    ring
  rw [hsc]
  nlinarith

/-- Corollary: no `C` satisfies the `hEnergy` inequality template at exponent `1` along the
symmetric family `(X-m)^3 + a(X-m) + a`. -/
theorem symm_cubic_not_hEnergy_template (a : ℤ) :
    ¬ ∃ (C : ℝ), 0 < C ∧ ∀ (m : ℕ), (2 ≤ m →
        ((slice2Off (shiftPoly ((Polynomial.X : Polynomial ℤ) ^ (3 : ℕ)
            + Polynomial.C a * Polynomial.X) (m : ℤ) (a : ℤ))
          (Icc 1 (2 * m - 1)) (0 : ℤ)).card : ℝ) ≤
          C * ((Icc 1 (2 * m - 1) : Finset ℕ).card : ℝ)) := by
  classical
  rintro ⟨C, hC, hbound⟩
  obtain ⟨m, hm, hlt⟩ := not_hEnergy_symm_cubic_uniform a C hC
  have h := hbound m hm
  linarith


end GoldbachCircleToolkit.CubicEnergyNegatives
