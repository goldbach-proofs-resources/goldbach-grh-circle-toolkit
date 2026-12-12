/- Copyright (c) 2026 Hao Wu (@thehowiewu). Released under Apache-2.0.

The uniform translated-grid problem comes from @zxcipo753, toolkit issue #524, §1.
We use finite Riesz products on the grid and convexity across blocks.
-/
import GoldbachCircleToolkit.GridMomentTransferKit

open Finset GoldbachCircleToolkit.ContinuousParseval
open scoped ComplexConjugate

namespace GoldbachCircleToolkit.DyadicGridTail

variable {q : ℕ} [NeZero q]

private noncomputable def point (d : ℕ) (β : ℝ) (u : ZMod q) : ℝ :=
  d * ((u.val : ℝ) / q + β)

private lemma grid_char_zero (d : ℕ) (β : ℝ) (m : ℤ) (hm : m ≠ 0)
    (hsize : m.natAbs < q / q.gcd d) :
    ∑ u : ZMod q, eChar (m * point d β u) = 0 := by
  have hx (u : ZMod q) : point d β u = d * β + d * (u.val : ℝ) / q := by
    unfold point
    ring
  simp_rw [hx]
  exact GridMomentTransfer.grid_eChar_sum_zero _ d m hm hsize

private noncomputable def productAt (f : ℕ → ℕ) (w : ℕ → ℂ) (a : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  ∏ j ∈ range N, (a + (w j * eChar (f j * x)).re)

private lemma expand_last (f : ℕ → ℕ) (w : ℕ → ℂ) (a : ℝ) (N : ℕ) (m : ℤ) (x : ℝ) :
    eChar (m * x) * productAt f w a (N + 1) x =
      a * (eChar (m * x) * productAt f w a N x) +
      w N / 2 * (eChar (((m + f N : ℤ) : ℝ) * x) * productAt f w a N x) +
      conj (w N) / 2 * (eChar (((m - f N : ℤ) : ℝ) * x) * productAt f w a N x) := by
  have hreal (z : ℂ) : (z.re : ℂ) = (z + conj z) / 2 := by
    rw [Complex.add_conj]
    push_cast
    ring
  rw [show productAt f w a (N + 1) x = productAt f w a N x *
      (a + (w N * eChar (f N * x)).re) from prod_range_succ _ N]
  rw [Complex.ofReal_mul, Complex.ofReal_add, hreal, map_mul, Int.cast_add, Int.cast_sub,
    Int.cast_natCast, add_mul, sub_mul, eChar_add, ← eChar_mul_conj]
  ring

/-- In the product over the first N frequencies the largest possible displacement is
their sum S. A twist of magnitude greater than S cannot contribute a constant term.
For zero twist, both new side frequencies lie outside the preceding support. -/
private lemma twisted_product (d : ℕ) (β : ℝ) (f : ℕ → ℕ) (w : ℕ → ℂ) (a : ℝ)
    (N : ℕ) (m : ℤ) (hgap : ∀ j < N, ∑ i ∈ range j, f i < f j)
    (hm : m = 0 ∨ ∑ i ∈ range N, f i < m.natAbs)
    (hsize : m.natAbs + ∑ i ∈ range N, f i < q / q.gcd d) :
    (∑ u : ZMod q, eChar (m * point d β u) * productAt f w a N (point d β u)) =
      if m = 0 then (q : ℂ) * (a : ℂ) ^ N else 0 := by
  induction N generalizing m with
  | zero =>
    by_cases h : m = 0
    · simp [h, productAt, eChar_zero, ZMod.card]
    · simpa [productAt, h] using grid_char_zero (q := q) d β m h (by simpa using hsize)
  | succ N ih =>
    have hs := hgap N (Nat.lt_succ_self N)
    have hg : ∀ j < N, ∑ i ∈ range j, f i < f j :=
      fun j hj => hgap j (Nat.lt_succ_of_lt hj)
    rw [sum_range_succ] at hm hsize
    have hplus : m + ↑(f N) ≠ 0 := by omega
    have hminus : m - ↑(f N) ≠ 0 := by omega
    simp_rw [expand_last]
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
      ih m hg (by omega) (by omega),
      ih (m + f N) hg (Or.inr (by omega)) (by omega),
      ih (m - f N) hg (Or.inr (by omega)) (by omega),
      ite_eq_right hplus, ite_eq_right hminus]
    split <;> ring

/-- Exact finite Riesz product average. The frequencies are superincreasing,
and their sum lies below the number of distinct grid points. The factors can
have arbitrary constant part a and arbitrary complex coefficients. -/
theorem grid_riesz_product (d : ℕ) (β : ℝ) (f : ℕ → ℕ) (w : ℕ → ℂ) (a : ℝ)
    (N : ℕ) (hgap : ∀ j < N, ∑ i ∈ range j, f i < f j)
    (hsize : ∑ i ∈ range N, f i < q / q.gcd d) :
    (∑ u : ZMod q, ∏ j ∈ range N,
      (a + (w j * eChar (f j * (d * ((u.val : ℝ) / q + β)))).re)) = q * a ^ N := by
  apply Complex.ofReal_injective
  simpa only [Int.cast_zero, zero_mul, eChar_zero, one_mul, productAt, point,
    ite_true, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.ofReal_pow] using
      twisted_product (q := q) d β f w a N 0 hgap (Or.inl rfl) (by simpa using hsize)

/-- A subgaussian estimate on the finite grid itself, with no quadrature error.
The coefficients need only be bounded by one on the specified support. -/
theorem grid_exp_moment_le (d : ℕ) (β : ℝ) (f : ℕ → ℕ) (w : ℕ → ℂ)
    (t : ℝ) (N : ℕ) (hw : ∀ j < N, ‖w j‖ ≤ 1)
    (hgap : ∀ j < N, ∑ i ∈ range j, f i < f j)
    (hsize : ∑ i ∈ range N, f i < q / q.gcd d) :
    (∑ u : ZMod q, Real.exp ((∑ j ∈ range N,
      w j * eChar (f j * (d * ((u.val : ℝ) / q + β)))).re * t)) ≤
      q * Real.exp (N * (t ^ 2 / 2)) := by
  let v (j : ℕ) := (Real.sinh t : ℂ) * w j
  calc
    _ ≤ ∑ u : ZMod q, ∏ j ∈ range N,
        (Real.cosh t + (v j * eChar (f j * (d * ((u.val : ℝ) / q + β)))).re) := by
      apply sum_le_sum
      intro u _
      rw [Complex.re_sum, sum_mul, Real.exp_sum]
      refine prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) ?_
      intro j hj
      have hbound (x : ℝ) : |(w j * eChar x).re| ≤ 1 :=
        (Complex.abs_re_le_norm _).trans (by
          rw [norm_mul, norm_eChar, mul_one]
          exact hw j (mem_range.mp hj))
      dsimp only [v]
      rw [mul_assoc, Complex.re_ofReal_mul, mul_comm (Real.sinh t)]
      exact Real.exp_mul_le_cosh_add_mul_sinh (hbound _) t
    _ = q * Real.cosh t ^ N := grid_riesz_product d β f v _ N hgap hsize
    _ ≤ _ := by
      rw [Real.exp_nat_mul]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.cosh_pos t).le (Real.cosh_le_exp_half_sq t) N)
        (Nat.cast_nonneg q)

/-- Weighted dyadic sum with N terms, starting at the exponent h. -/
noncomputable def block (w : ℕ → ℂ) (h N : ℕ) (x : ℝ) : ℂ :=
  ∑ j ∈ range N, w j * eChar (2 ^ j * (2 ^ h * x))

private lemma block_add (w : ℕ → ℂ) (h n m : ℕ) (x : ℝ) :
    block w h (n + m) x =
      block w h n x + block (fun j => w (n + j)) (h + n) m x := by
  unfold block
  rw [sum_range_add, add_right_inj]
  refine sum_congr rfl fun j _ => ?_
  rw [show (2 : ℝ) ^ (n + j) * (2 ^ h * x) = 2 ^ j * (2 ^ (h + n) * x) by
    rw [pow_add, pow_add]
    ring]

private lemma two_geom (n : ℕ) : (∑ j ∈ range n, (2 : ℕ) ^ j) + 1 = 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, pow_succ]; omega

variable {L B N : ℕ}

private lemma exp_single_block (w : ℕ → ℂ) (h : ℕ) (t β : ℝ)
    (hw : ∀ j < N, ‖w j‖ ≤ 1) (hsize : 2 ^ N ≤ q / q.gcd (2 ^ h)) :
    (∑ u : ZMod q, Real.exp
      ((block w h N ((u.val : ℝ) / q + β)).re * t - N * (t ^ 2 / 2))) ≤ q := by
  have hg (j : ℕ) (_ : j < N) : ∑ i ∈ range j, (2 : ℕ) ^ i < 2 ^ j := by
    have := two_geom j
    omega
  have hs : ∑ i ∈ range N, (2 : ℕ) ^ i < q / q.gcd (2 ^ h) := by
    have := two_geom N
    omega
  simp_rw [Real.exp_sub]
  rw [← sum_div, div_le_iff₀ (Real.exp_pos _)]
  simpa only [block, Nat.cast_pow, Nat.cast_ofNat] using
    grid_exp_moment_le (q := q) (2 ^ h) β (fun j => 2 ^ j) w t N hw hg hs

/-- Combine one block and B remaining blocks without assuming independence. -/
private lemma exp_average {α : Type*} [Fintype α] {f g : α → ℝ} {C : ℝ} (hB : 0 < B)
    (hf : (∑ i, Real.exp (f i)) ≤ C)
    (hg : (∑ i, Real.exp (g i / B)) ≤ C) :
    (∑ i, Real.exp ((f i + g i) / (B + 1))) ≤ C := by
  let a := 1 / ((B : ℝ) + 1)
  let b := (B : ℝ) / (B + 1)
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have hab : a + b = 1 := by unfold a b; field_simp; ring
  calc
    _ ≤ ∑ i, (a * Real.exp (f i) + b * Real.exp (g i / B)) := by
      apply sum_le_sum
      intro i _
      have e : (f i + g i) / ((B : ℝ) + 1) = a * f i + b * (g i / B) := by
        unfold a b
        have hp : (0 : ℝ) < B := by exact_mod_cast hB
        field_simp
      rw [e]
      exact convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
    _ ≤ a * C + b * C := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left hf ha) (mul_le_mul_of_nonneg_left hg hb)
    _ = C := by rw [← add_mul, hab, one_mul]

/-- Partition into at most B blocks. Center first, then use convexity so a short
last block contributes only its actual length to the exponent. -/
private lemma exp_blocks (w : ℕ → ℂ) (h : ℕ) (t β : ℝ) (hw : ∀ j < N, ‖w j‖ ≤ 1)
    (hB : 0 < B) (hlen : N ≤ B * L) (hgrid : ∀ r : ℕ, 2 ^ L ≤ q / q.gcd (2 ^ r)) :
    (∑ u : ZMod q, Real.exp
      (((block w h N ((u.val : ℝ) / q + β)).re * t - N * (t ^ 2 / 2)) / B)) ≤ q := by
  induction B generalizing w N h with
  | zero => omega
  | succ B ih =>
    rw [Nat.succ_mul] at hlen
    by_cases hz : B = 0
    · subst B
      simp only [Nat.zero_mul, zero_add] at hlen
      simp only [Nat.cast_succ, Nat.cast_zero, zero_add, div_one]
      exact exp_single_block w h t β hw ((Nat.pow_le_pow_right (by decide) hlen).trans (hgrid h))
    let n := min N L
    let m := N - n
    have hn : n ≤ N := min_le_left _ _
    have hnL : n ≤ L := min_le_right _ _
    have hnm : n + m = N := Nat.add_sub_of_le hn
    have hm : m ≤ B * L := by unfold m n; omega
    have hw₁ (j : ℕ) (hj : j < n) := hw j (hj.trans_le hn)
    have hw₂ (j : ℕ) (hj : j < m) := hw (n + j) (by omega)
    have left := exp_single_block w h t β hw₁
      ((Nat.pow_le_pow_right (by decide) hnL).trans (hgrid h))
    have right := ih (fun j => w (n + j)) (h + n) hw₂ (by omega) hm
    have parts (x : ℝ) :
        (block w h N x).re * t - N * (t ^ 2 / 2) =
          ((block w h n x).re * t - n * (t ^ 2 / 2)) +
          ((block (fun j => w (n + j)) (h + n) m x).re * t - m * (t ^ 2 / 2)) := by
      rw [← hnm, block_add, Complex.add_re, Nat.cast_add]
      ring
    simp_rw [parts, Nat.cast_succ]
    exact exp_average (Nat.pos_of_ne_zero hz) left right

private lemma proj_tail (w : ℕ → ℂ) (h : ℕ) (β : ℝ) (hw : ∀ j < N, ‖w j‖ ≤ 1)
    (hN : 0 < N) (hB : 0 < B) (hlen : N ≤ B * L)
    (hgrid : ∀ r : ℕ, 2 ^ L ≤ q / q.gcd (2 ^ r))
    {T : ℝ} (hT : 0 ≤ T) (a : ℂ) (ha : ‖a‖ = 1) :
    ((univ.filter fun u : ZMod q =>
      T ≤ (a * block w h N ((u.val : ℝ) / q + β)).re).card : ℝ) ≤
      q * Real.exp (-(T ^ 2 / (2 * B * N))) := by
  let A := univ.filter fun u : ZMod q => T ≤ (a * block w h N ((u.val : ℝ) / q + β)).re
  let v (j : ℕ) := a * w j
  let t := T / N
  have hv (j : ℕ) (hj : j < N) : ‖v j‖ ≤ 1 := by
    rw [show v j = a * w j from rfl, norm_mul, ha, one_mul]
    exact hw j hj
  have hb (x : ℝ) : block v h N x = a * block w h N x := by
    simp only [block, v, mul_sum, mul_assoc]
  let U (u : ZMod q) := Real.exp
    (((block v h N ((u.val : ℝ) / q + β)).re * t - N * (t ^ 2 / 2)) / B)
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  calc
    _ = ∑ _u ∈ A, Real.exp (T ^ 2 / (2 * B * N)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ u ∈ A, U u := by
      refine sum_le_sum fun u hu => Real.exp_monotone ?_
      have hpos : (0 : ℝ) < N := by exact_mod_cast hN
      have hbp : (0 : ℝ) < B := by exact_mod_cast hB
      have hx : T ≤ (block v h N ((u.val : ℝ) / q + β)).re := by
        rw [hb]; exact (mem_filter.mp hu).2
      rw [show T ^ 2 / (2 * B * N) = (T * t - N * (t ^ 2 / 2)) / B by
        unfold t
        field_simp
        ring]
      have ht : 0 ≤ t := by unfold t; positivity
      exact div_le_div_of_nonneg_right
        (sub_le_sub (mul_le_mul_of_nonneg_right hx ht) le_rfl) hbp.le
    _ ≤ ∑ u, U u := sum_le_sum_of_subset_of_nonneg
      (subset_univ A) fun _ _ _ => (Real.exp_pos _).le
    _ ≤ q := exp_blocks v h t β hv hB hlen hgrid

private lemma four_directions (z : ℂ) {R : ℝ} (hR : 0 ≤ R) (hz : R ≤ ‖z‖) :
    let T := Real.sqrt (R ^ 2 / 2)
    T ≤ (1 * z).re ∨ T ≤ (-1 * z).re ∨ T ≤ (Complex.I * z).re ∨
      T ≤ (-Complex.I * z).re := by
  dsimp only
  simp only [one_mul, neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg]
  by_contra! hn
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hn
  have hx : z.re ^ 2 < R ^ 2 / 2 := by
    rw [← Real.sq_sqrt (show 0 ≤ R ^ 2 / 2 by positivity)]
    nlinarith [mul_pos (sub_pos.mpr h₁) (sub_pos.mpr h₂)]
  have hy : z.im ^ 2 < R ^ 2 / 2 := by
    rw [← Real.sq_sqrt (show 0 ≤ R ^ 2 / 2 by positivity)]
    nlinarith [mul_pos (sub_pos.mpr h₃) (sub_pos.mpr h₄)]
  have hn := pow_le_pow_left₀ hR hz 2
  rw [Complex.sq_norm, Complex.normSq_apply] at hn
  nlinarith

/-- Uniform Gaussian tail on a grid translated by β. Each block of length at
most L must fit in the grid remaining after a power-of-two dilation. Neither
the coefficients nor the starting exponent affect the bound. -/
theorem card_large_block_le (w : ℕ → ℂ) (h : ℕ) (β : ℝ) (hw : ∀ j < N, ‖w j‖ ≤ 1)
    (hN : 0 < N) (hB : 0 < B) (hlen : N ≤ B * L)
    (hgrid : ∀ r : ℕ, 2 ^ L ≤ q / q.gcd (2 ^ r)) {R : ℝ} (hR : 0 ≤ R) :
    ((univ.filter fun u : ZMod q =>
      R ≤ ‖block w h N ((u.val : ℝ) / q + β)‖).card : ℝ) ≤
      4 * q * Real.exp (-(R ^ 2 / (4 * B * N))) := by
  let T := Real.sqrt (R ^ 2 / 2)
  let S := univ.filter fun u : ZMod q => R ≤ ‖block w h N ((u.val : ℝ) / q + β)‖
  let A (a : ℂ) := univ.filter fun u : ZMod q => T ≤ (a * block w h N ((u.val : ℝ) / q + β)).re
  have hsub : S ⊆ (A 1 ∪ A (-1)) ∪ (A Complex.I ∪ A (-Complex.I)) := by
    intro u hu
    simp only [A, mem_union, mem_filter, mem_univ, true_and, or_assoc]
    exact four_directions _ hR (mem_filter.mp hu).2
  have hcu (X Y : Finset (ZMod q)) :
      ((X ∪ Y).card : ℝ) ≤ (X.card : ℝ) + Y.card := by exact_mod_cast card_union_le X Y
  let C := q * Real.exp (-(R ^ 2 / (4 * B * N)))
  have hb (a : ℂ) (ha : ‖a‖ = 1) : ((A a).card : ℝ) ≤ C := by
    have hbound := proj_tail w h β hw hN hB hlen hgrid (Real.sqrt_nonneg (R ^ 2 / 2)) a ha
    rw [Real.sq_sqrt (by positivity), show R ^ 2 / 2 / (2 * B * N) =
        R ^ 2 / (4 * B * N) by ring] at hbound
    exact hbound
  calc
    (S.card : ℝ) ≤ (((A 1 ∪ A (-1)) ∪ (A Complex.I ∪ A (-Complex.I))).card : ℝ) :=
      Nat.cast_le.mpr (card_le_card hsub)
    _ ≤ _ := (hcu _ _).trans <| (add_le_add (hcu _ _) (hcu _ _)).trans <| by
      have h₁ := hb 1 (by simp)
      have h₂ := hb (-1) (by simp)
      have h₃ := hb Complex.I (by simp)
      have h₄ := hb (-Complex.I) (by simp)
      unfold C at *
      linarith

private lemma squarefree_grid (hq : Squarefree q) (hsize : 2 ^ (L + 1) ≤ q) (r : ℕ) :
    2 ^ L ≤ q / q.gcd (2 ^ r) := by
  have hg : q.gcd (2 ^ r) ≤ 2 := Nat.le_of_dvd (by decide)
    ((hq.squarefree_of_dvd (Nat.gcd_dvd_left q (2 ^ r))).isRadical
      r 2 (Nat.gcd_dvd_right q (2 ^ r)))
  apply (Nat.le_div_iff_mul_le (Nat.gcd_pos_of_pos_left _ (NeZero.pos q))).mpr
  rw [pow_succ] at hsize
  exact (Nat.mul_le_mul_left _ hg).trans hsize

/-- Four blocks, including all residues of even squarefree moduli. The threshold
r is relative to the full length N. The decay is uniform in the shift. -/
theorem card_large_squarefree_le (w : ℕ → ℂ) (h : ℕ) (β : ℝ) (hw : ∀ j < N, ‖w j‖ ≤ 1)
    (hN : 0 < N) (hlen : N ≤ 4 * L) (hq : Squarefree q) (hsize : 2 ^ (L + 1) ≤ q)
    {r : ℝ} (hr : 0 ≤ r) :
    ((univ.filter fun u : ZMod q =>
      r * N ≤ ‖block w h N ((u.val : ℝ) / q + β)‖).card : ℝ) ≤
      4 * q * Real.exp (-(r ^ 2 * N / 16)) := by
  have hpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hb := card_large_block_le w h β hw hN (by decide : 0 < 4) hlen
    (squarefree_grid hq hsize) (mul_nonneg hr hpos.le)
  rw [show (r * N) ^ 2 / (4 * ((4 : ℕ) : ℝ) * N) = r ^ 2 * N / 16 by
    norm_num
    field_simp] at hb
  exact hb

/-- Explicit inverse-power estimate for every order k. The grid-size hypothesis
is independent of k, including when k is chosen after fixing the modulus. -/
theorem card_ratio_le_inv_pow (w : ℕ → ℂ) (h : ℕ) (β : ℝ) (hw : ∀ j < N, ‖w j‖ ≤ 1)
    (hN : 0 < N) (hlen : N ≤ 4 * L) (hq : Squarefree q) (hsize : 2 ^ (L + 1) ≤ q)
    {r : ℝ} (hr : 0 < r) (k : ℕ) :
    ((univ.filter fun u : ZMod q =>
      r * N ≤ ‖block w h N ((u.val : ℝ) / q + β)‖).card : ℝ) / q ≤
      4 * k.factorial * (16 / r ^ 2) ^ k / (N : ℝ) ^ k := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hn' : (0 : ℝ) < N := by exact_mod_cast hN
  let y := r ^ 2 * N / 16
  have hy : 0 < y := by unfold y; positivity
  have hk : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hdec : Real.exp (-y) ≤ (k.factorial : ℝ) / y ^ k := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (pow_pos hy _),
      one_mul, mul_comm]
    exact (div_le_iff₀ hk).mp (Real.pow_div_factorial_le_exp y hy.le k)
  rw [div_le_iff₀ hq']
  refine (card_large_squarefree_le w h β hw hN hlen hq hsize hr.le).trans ?_
  refine (mul_le_mul_of_nonneg_left hdec (by positivity : (0 : ℝ) ≤ 4 * q)).trans ?_
  unfold y
  rw [div_pow, mul_pow, div_pow]
  field_simp
  exact le_rfl

open MeasureTheory

/-- Convert uniform occupancy of translates into a restriction bound on a sum of
shifted kernels. The majorizing set E and the kernel are periodic. The actual
integration set V may be any subset of E. The shifts can have multiplicities. -/
theorem integral_shifts_le_of_occupancy {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (K : ℝ → ℝ) (hc : Continuous K) (hp : Function.Periodic K 1) (hn : ∀ t, 0 ≤ K t)
    {V E : Set ℝ} (hVE : V ⊆ E) (hE : MeasurableSet E) (hper : ∀ t, t + 1 ∈ E ↔ t ∈ E)
    {C : ℝ} (hcount : ∀ β, ∑ i ∈ s, E.indicator (fun _ => (1 : ℝ)) (x i + β) ≤ C) :
    (∫ t in Set.Ioc (0 : ℝ) 1 ∩ V, ∑ i ∈ s, K (t - x i)) ≤ C * ∫ t in (0 : ℝ)..1, K t := by
  let f (i : ι) (t : ℝ) := K (t - x i)
  let g (i : ι) := E.indicator (f i)
  let F (i : ι) (t : ℝ) := g i (x i + t)
  have hi (i : ι) (a b : ℝ) : IntervalIntegrable (f i) volume a b :=
    (hc.comp (continuous_id.sub continuous_const)).intervalIntegrable a b
  have hg (i : ι) : Function.Periodic (g i) 1 := by
    intro t
    have hm : f i (t + 1) = f i t := hp.sub_const (x i) t
    by_cases h : t ∈ E
    · exact (Set.indicator_of_mem ((hper t).mpr h) _).trans
        (hm.trans (Set.indicator_of_mem h _).symm)
    · simp only [g, Set.indicator_of_notMem h, Set.indicator_of_notMem (mt (hper t).mp h)]
  have hiF (i : ι) (_ : i ∈ s) : IntervalIntegrable (F i) volume 0 1 := by
    have hgInt : IntervalIntegrable (g i) volume (x i) (x i + 1) :=
      ⟨(hi i _ _).1.indicator hE, (hi i _ _).2.indicator hE⟩
    simpa only [sub_self, add_sub_cancel_left] using hgInt.comp_add_left (x i)
  have hterm (i : ι) : (∫ t in Set.Ioc (0 : ℝ) 1 ∩ V, f i t) ≤
      ∫ t in (0 : ℝ)..1, F i t := by
    calc
      _ ≤ ∫ t in Set.Ioc (0 : ℝ) 1 ∩ E, f i t := by
        apply setIntegral_mono_set ((hi i 0 1).1.mono_set Set.inter_subset_left)
        · exact ae_of_all _ fun _ => hn _
        · exact ae_of_all _ fun _ ht => ⟨ht.1, hVE ht.2⟩
      _ = ∫ t in (0 : ℝ)..1, F i t := by
        unfold F
        rw [intervalIntegral.integral_comp_add_left, add_zero,
          (hg i).intervalIntegral_add_eq _ 0, zero_add, intervalIntegral.integral_of_le zero_le_one]
        exact (setIntegral_indicator hE).symm
  have hs : ∀ i ∈ s, IntegrableOn (f i) (Set.Ioc (0 : ℝ) 1 ∩ V) volume :=
    fun i _ => (hi i 0 1).1.mono_set Set.inter_subset_left
  calc
    _ = ∑ i ∈ s, ∫ t in Set.Ioc (0 : ℝ) 1 ∩ V, f i t := integral_finsetSum s hs
    _ ≤ ∑ i ∈ s, ∫ t in (0 : ℝ)..1, F i t := sum_le_sum fun i _ => hterm i
    _ = ∫ t in (0 : ℝ)..1, ∑ i ∈ s, F i t := (intervalIntegral.integral_finsetSum hiF).symm
    _ ≤ ∫ t in (0 : ℝ)..1, C * K t := by
      have hint : IntervalIntegrable (fun t => ∑ i ∈ s, F i t) volume 0 1 := by
        rw [show (fun t => ∑ i ∈ s, F i t) = ∑ i ∈ s, F i by
          funext t; rw [Finset.sum_apply]]
        exact IntervalIntegrable.sum s hiF
      apply intervalIntegral.integral_mono_on zero_le_one hint ((hc.intervalIntegrable 0 1).const_mul C)
      intro t _
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (hcount t) (hn t))
      rw [sum_mul]
      apply sum_le_sum
      intro i _
      by_cases ht : x i + t ∈ E
      · simp only [F, g, Set.indicator_of_mem ht, f, add_sub_cancel_left, one_mul, le_refl]
      · simp only [F, g, Set.indicator_of_notMem ht, zero_mul, le_refl]
    _ = _ := intervalIntegral.integral_const_mul C K

private lemma block_periodic (w : ℕ → ℂ) (h N : ℕ) : Function.Periodic (block w h N) 1 := by
  intro x
  apply sum_congr rfl
  intro j _
  have he : (2 : ℝ) ^ j * (2 ^ h * (x + 1)) =
      2 ^ j * (2 ^ h * x) + (((2 : ℤ) ^ j * 2 ^ h : ℤ) : ℝ) := by
    push_cast
    ring
  rw [he, eChar_add, eChar_int, mul_one]

/-- Localize the energy of all q translates of a continuous periodic kernel
to any subset of the dyadic exceptional set. No pointwise kernel bound is needed. -/
theorem integral_grid_energy_le (w : ℕ → ℂ) (h : ℕ) (hw : ∀ j < N, ‖w j‖ ≤ 1)
    (hN : 0 < N) (hlen : N ≤ 4 * L) (hq : Squarefree q) (hsize : 2 ^ (L + 1) ≤ q)
    {r : ℝ} (hr : 0 ≤ r) {V : Set ℝ} (hV : ∀ x ∈ V, r * N ≤ ‖block w h N x‖)
    (K : ℝ → ℂ) (hc : Continuous K) (hp : Function.Periodic K 1) :
    (∫ x in Set.Ioc (0 : ℝ) 1 ∩ V, ∑ u : ZMod q, ‖K (x - (u.val : ℝ) / q)‖ ^ 2) ≤
      4 * q * Real.exp (-(r ^ 2 * N / 16)) * ∫ t in (0 : ℝ)..1, ‖K t‖ ^ 2 := by
  let E := {x : ℝ | r * N ≤ ‖block w h N x‖}
  have hE : MeasurableSet E := by
    have hb : Continuous (block w h N) :=
      continuous_finsetSum _ fun _ _ => continuous_const.mul
        (continuous_eChar.comp (continuous_const.mul (continuous_const.mul continuous_id)))
    exact (isClosed_le continuous_const hb.norm).measurableSet
  have hsub : V ⊆ E := fun x hx => hV x hx
  have hper (x : ℝ) : x + 1 ∈ E ↔ x ∈ E := by
    simp only [E, Set.mem_ofPred_eq, block_periodic w h N x]
  refine integral_shifts_le_of_occupancy univ (fun u : ZMod q => (u.val : ℝ) / q)
    (fun t => ‖K t‖ ^ 2) (hc.norm.pow 2) (hp.comp fun z => ‖z‖ ^ 2)
    (fun _ => sq_nonneg _) hsub hE hper ?_
  intro β
  have he (x : ℝ) : E.indicator (fun _ => (1 : ℝ)) x =
      if r * N ≤ ‖block w h N x‖ then 1 else 0 := by
    by_cases hx : r * N ≤ ‖block w h N x‖
    · rw [ite_eq_left hx, Set.indicator_of_mem (show x ∈ E from hx)]
    · rw [ite_eq_right hx, Set.indicator_of_notMem (show x ∉ E from hx)]
  simp_rw [he]
  rw [sum_boole]
  exact card_large_squarefree_le w h β hw hN hlen hq hsize hr

end GoldbachCircleToolkit.DyadicGridTail
