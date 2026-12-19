/- Copyright (c) 2026 the goldbach-grh-circle-toolkit contributors. Released under Apache-2.0. -/
import Mathlib

/-!
# Polynomial growth along rays, homogeneous slices, and sector lattice counting

For a multivariate polynomial `f` over the reals, three families of tools:

* **Growth bounds.** `abs_eval_le` bounds `|eval x f|` by `(sum of |coefficients|) * M ^ d`
  when every coordinate is bounded by `M`, and `abs_eval_sub_top_le` bounds the
  lower-order part `f - f_d` by a constant times `M ^ (d - 1)`.
* **Homogeneous decomposition and rays.** `homogeneousComponent_top_ne_zero` says the top
  homogeneous component of a nonzero polynomial is nonzero; `eval_homogeneous_ray` gives
  `F(x, y) = x ^ d * F(1, y / x)` for a degree-`d` homogeneous `F`; `eval_smul_eq_sum` and
  `eval_eq_sum_pow_mul_slice` expand evaluation along a scaled point over the components.
  `sliceOne` turns a two-variable polynomial into the one-variable polynomial obtained by
  setting the first variable to `1`, with `sliceOne_eval`, `sliceOne_ne_zero` (for
  homogeneous nonzero input) and `sliceOne_roots_finite`.
* **Lattice counting.** `sector`, `rectangle_subset_sector` and `rectangle_card_ge` place a
  rectangle inside the sector `{z | z.2 ≤ α * z.1}` and count it; `exists_value_ge_card_sub_one`
  and `card_le_of_injOn_nat` bound finsets whose image under an injection into the natural
  numbers is confined to a short interval; `two_le_of_quadratic_le_pow` turns a quadratic
  lower bound against a power of a linear function into a lower bound on the exponent.

These are the elementary ingredients of counting arguments on lattice sectors, where a
polynomial is assumed to induce a bijection between a sector and the natural numbers.
-/

namespace GoldbachCircleToolkit.PolynomialSectorGrowth

open MvPolynomial

/-- A monomial from the support of `f` has weight at most the total degree of `f`. -/
theorem weight_le_totalDegree {σ : Type*} (f : MvPolynomial σ ℝ) {s : σ →₀ ℕ}
    (hs : s ∈ f.support) : s.sum (fun _ e => e) ≤ f.totalDegree :=
  Finset.le_sup (f := fun t : σ →₀ ℕ => t.sum fun _ e => e) hs

/-- The absolute value of a product of powers is the product of the powers of the
absolute values. -/
theorem abs_finsupp_prod {σ : Type*} (s : σ →₀ ℕ) (x : σ → ℝ) :
    |s.prod (fun i e => x i ^ e)| = s.prod (fun i e => |x i| ^ e) := by
  unfold Finsupp.prod
  simp only [Finset.abs_prod, abs_pow]

/-- A product of powers bounded coordinatewise by `M` is bounded by `M` to the total
weight. -/
theorem finsupp_prod_le_pow {σ : Type*} (s : σ →₀ ℕ) (x : σ → ℝ) (M : ℝ)
    (hM : ∀ i, |x i| ≤ M) (hM1 : 1 ≤ M) :
    s.prod (fun i e => |x i| ^ e) ≤ M ^ (s.sum fun _ e => e) := by
  classical
  unfold Finsupp.prod Finsupp.sum
  induction s.support using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.sum_insert hat, pow_add]
    have hM0 : 0 ≤ M := by linarith
    have ha : |x a| ^ s a ≤ M ^ s a := pow_le_pow_left₀ (abs_nonneg _) (hM a) _
    have ht0 : 0 ≤ ∏ i ∈ t, |x i| ^ s i :=
      Finset.prod_nonneg (fun i _ => pow_nonneg (abs_nonneg _) _)
    have hMa0 : 0 ≤ M ^ s a := pow_nonneg hM0 _
    exact mul_le_mul ha ih ht0 hMa0

/-- Evaluation of a polynomial is bounded by the sum of the absolute values of its
coefficients times the bound to the total degree. -/
theorem abs_eval_le {σ : Type*} (f : MvPolynomial σ ℝ) (x : σ → ℝ) (M : ℝ)
    (hM : ∀ i, |x i| ≤ M) (hM1 : 1 ≤ M) :
    |eval x f| ≤ (∑ s ∈ f.support, |f.coeff s|) * M ^ f.totalDegree := by
  have hdecomp : eval x f = ∑ s ∈ f.support, f.coeff s * s.prod (fun i e => x i ^ e) := by
    conv_lhs => rw [MvPolynomial.as_sum f]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro s _
    exact MvPolynomial.eval_monomial
  rw [hdecomp]
  calc
    |∑ s ∈ f.support, f.coeff s * s.prod (fun i e => x i ^ e)|
        ≤ ∑ s ∈ f.support, |f.coeff s * s.prod (fun i e => x i ^ e)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ s ∈ f.support, |f.coeff s| * s.prod (fun i e => |x i| ^ e) := by
      apply Finset.sum_congr rfl
      intro s _
      rw [abs_mul, abs_finsupp_prod]
    _ ≤ ∑ s ∈ f.support, |f.coeff s| * M ^ (s.sum fun _ e => e) := by
      apply Finset.sum_le_sum
      intro s _
      exact mul_le_mul_of_nonneg_left (finsupp_prod_le_pow s x M hM hM1) (abs_nonneg _)
    _ ≤ ∑ s ∈ f.support, |f.coeff s| * M ^ f.totalDegree := by
      apply Finset.sum_le_sum
      intro s hs
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hM1 (weight_le_totalDegree f hs)) (abs_nonneg _)
    _ = (∑ s ∈ f.support, |f.coeff s|) * M ^ f.totalDegree := by
      rw [← Finset.sum_mul]

/-! ## Lattice points in the sector -/

/-- The sector of slope `α`. -/
def sector (α : ℝ) : Set (ℕ × ℕ) := {z | (z.2 : ℝ) ≤ α * z.1}

/-- The rectangle `[M, R] × [0, ⌊α M⌋₊]` lies inside the sector of slope `α`. -/
theorem rectangle_subset_sector {α : ℝ} (hα : 0 < α) (M R : ℕ) :
    ∀ z ∈ (Finset.Icc M R ×ˢ Finset.range (Nat.floor (α * (M : ℝ)) + 1)), z ∈ sector α := by
  intro z hz
  obtain ⟨hm, hn⟩ := Finset.mem_product.mp hz
  have hm' : M ≤ z.1 := (Finset.mem_Icc.mp hm).1
  have hn' : z.2 ≤ Nat.floor (α * (M : ℝ)) := by
    have := Finset.mem_range.mp hn
    omega
  have hfloor : (Nat.floor (α * (M : ℝ)) : ℝ) ≤ α * (M : ℝ) :=
    Nat.floor_le (mul_nonneg (le_of_lt hα) (Nat.cast_nonneg M))
  have hm'' : (M : ℝ) ≤ (z.1 : ℝ) := by exact_mod_cast hm'
  show (z.2 : ℝ) ≤ α * z.1
  calc
    (z.2 : ℝ) ≤ (Nat.floor (α * (M : ℝ)) : ℝ) := by exact_mod_cast hn'
    _ ≤ α * (M : ℝ) := hfloor
    _ ≤ α * (z.1 : ℝ) := mul_le_mul_of_nonneg_left hm'' (le_of_lt hα)

/-- The rectangle has at least `α R² / 8` lattice points when `M = R / 2` and `2 ≤ R`. -/
theorem rectangle_card_ge {α : ℝ} (hα : 0 < α) {R : ℕ} (hR : 2 ≤ R) :
    α * (R : ℝ) ^ 2 / 8 ≤
      (((Finset.Icc (R / 2) R ×ˢ
        Finset.range (Nat.floor (α * ((R / 2 : ℕ) : ℝ)) + 1)).card : ℕ) : ℝ) := by
  set M := R / 2
  rw [Finset.card_product, Nat.card_Icc, Finset.card_range]
  have hRcast : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hMhi : (M : ℝ) ≤ (R : ℝ) / 2 := by
    have h : 2 * M ≤ R := by omega
    have h' : (2 : ℝ) * (M : ℝ) ≤ (R : ℝ) := by exact_mod_cast h
    linarith
  have hMlo : (R : ℝ) / 2 - 1 / 2 ≤ (M : ℝ) := by
    have h : R ≤ 2 * M + 1 := by omega
    have h' : (R : ℝ) ≤ 2 * (M : ℝ) + 1 := by exact_mod_cast h
    linarith
  have h1 : (R : ℝ) / 2 ≤ ((R + 1 - M : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : M ≤ R + 1)]
    push_cast
    linarith
  have h2 : α * (M : ℝ) ≤ ((Nat.floor (α * (M : ℝ)) + 1 : ℕ) : ℝ) := by
    have h := Nat.lt_floor_add_one (α * (M : ℝ))
    push_cast
    linarith
  have hR2 : (R : ℝ) ^ 2 / 8 ≤ (R : ℝ) ^ 2 / 4 - (R : ℝ) / 4 := by nlinarith
  calc
    α * (R : ℝ) ^ 2 / 8 = α * ((R : ℝ) ^ 2 / 8) := by ring
    _ ≤ α * ((R : ℝ) ^ 2 / 4 - (R : ℝ) / 4) :=
      mul_le_mul_of_nonneg_left hR2 (le_of_lt hα)
    _ = (R : ℝ) / 2 * (α * ((R : ℝ) / 2 - 1 / 2)) := by ring
    _ ≤ ((R + 1 - M : ℕ) : ℝ) * (α * (M : ℝ)) := by
      have hfac : α * ((R : ℝ) / 2 - 1 / 2) ≤ α * (M : ℝ) :=
        mul_le_mul_of_nonneg_left hMlo (le_of_lt hα)
      have hc0 : 0 ≤ α * ((R : ℝ) / 2 - 1 / 2) :=
        mul_nonneg (le_of_lt hα) (by linarith)
      have hb0 : 0 ≤ ((R + 1 - M : ℕ) : ℝ) := Nat.cast_nonneg _
      exact mul_le_mul h1 hfac hc0 hb0
    _ ≤ ((R + 1 - M : ℕ) : ℝ) * ((Nat.floor (α * (M : ℝ)) + 1 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (((R + 1 - M) * (Nat.floor (α * (M : ℝ)) + 1) : ℕ) : ℝ) := by
      push_cast
      ring

/-! ## Pigeonhole on a finset with natural values -/

/-- If `g` is injective on a finset `A` and takes natural values there, then some point of
`A` is sent to at least `A.card - 1`. -/
theorem exists_value_ge_card_sub_one {α : Type*} (A : Finset α) (g : α → ℝ)
    (hinj : Set.InjOn g (A : Set α)) (hnat : ∀ z ∈ A, ∃ n : ℕ, (n : ℝ) = g z)
    (hA : A.Nonempty) : ∃ z ∈ A, ((A.card : ℝ) - 1) ≤ g z := by
  classical
  let h : α → ℕ := fun z => if hz : z ∈ A then Classical.choose (hnat z hz) else 0
  have hh : ∀ z ∈ A, (h z : ℝ) = g z := fun z hz => by
    simp only [h, hz, ↓reduceDIte]
    exact Classical.choose_spec (hnat z hz)
  have hinj' : Set.InjOn h (A : Set α) := by
    intro z hz z' hz' heq
    apply hinj hz hz'
    rw [← hh z hz, ← hh z' hz', heq]
  set B := A.image h
  have hBcard : B.card = A.card := Finset.card_image_of_injOn hinj'
  have hBne : B.Nonempty := hA.image h
  have hBsub : B ⊆ Finset.range (B.max' hBne + 1) := by
    intro n hn
    rw [Finset.mem_range]
    have hle : n ≤ B.max' hBne := Finset.le_max' B n hn
    omega
  have hBcard_le : B.card ≤ B.max' hBne + 1 := by
    have := Finset.card_le_card hBsub
    rwa [Finset.card_range] at this
  obtain ⟨z, hz, hzmax⟩ := Finset.mem_image.mp (Finset.max'_mem B hBne)
  refine ⟨z, hz, ?_⟩
  have hcard1 : 1 ≤ A.card := Finset.card_pos.mpr hA
  have hnat_le : A.card - 1 ≤ h z := by
    have : B.max' hBne = h z := hzmax.symm
    omega
  have hcast : ((A.card : ℝ) - 1) = ((A.card - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hcard1]
    simp
  rw [hcast, ← hh z hz]
  exact_mod_cast hnat_le

/-! ## A quadratic lower bound forces the exponent to be at least two -/

/-- If `α R² / 8 - 1 ≤ C (1 + k R) ^ d` holds for every `R ≥ 2`, then `2 ≤ d`. -/
theorem two_le_of_quadratic_le_pow {α C k : ℝ} (hα : 0 < α) (hC : 0 < C) (hk : 0 < k)
    {d : ℕ} (h : ∀ R : ℕ, 2 ≤ R → α * (R : ℝ) ^ 2 / 8 - 1 ≤ C * (1 + k * (R : ℝ)) ^ d) :
    2 ≤ d := by
  by_contra hd
  have hd1 : d ≤ 1 := by omega
  set R₀ : ℕ := max (Nat.ceil (16 * (C * k + C + 1) / α) + 2) (Nat.ceil (C + 2))
  have hR₀2 : 2 ≤ R₀ := by
    have : Nat.ceil (16 * (C * k + C + 1) / α) + 2 ≤ R₀ := le_max_left _ _
    omega
  have hspec := h R₀ hR₀2
  have hkR : 0 ≤ k * (R₀ : ℝ) := mul_nonneg (le_of_lt hk) (Nat.cast_nonneg _)
  have hbase : 1 ≤ 1 + k * (R₀ : ℝ) := by linarith
  have hpow : (1 + k * (R₀ : ℝ)) ^ d ≤ 1 + k * (R₀ : ℝ) := by
    calc
      (1 + k * (R₀ : ℝ)) ^ d ≤ (1 + k * (R₀ : ℝ)) ^ 1 :=
        pow_le_pow_right₀ hbase hd1
      _ = 1 + k * (R₀ : ℝ) := pow_one _
  have hR₀ceil : 16 * (C * k + C + 1) / α ≤ (R₀ : ℝ) := by
    have h1 : 16 * (C * k + C + 1) / α ≤ (Nat.ceil (16 * (C * k + C + 1) / α) : ℝ) :=
      Nat.le_ceil _
    have h2 : (Nat.ceil (16 * (C * k + C + 1) / α) : ℝ) + 2 ≤ (R₀ : ℝ) := by
      have : Nat.ceil (16 * (C * k + C + 1) / α) + 2 ≤ R₀ := le_max_left _ _
      exact_mod_cast this
    linarith
  have hR₀C : C + 2 ≤ (R₀ : ℝ) := by
    have : Nat.ceil (C + 2) ≤ R₀ := le_max_right _ _
    have h1 : C + 2 ≤ (Nat.ceil (C + 2) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (C + 2) : ℝ) ≤ (R₀ : ℝ) := by exact_mod_cast this
    linarith
  have hR₀pos : (0 : ℝ) < (R₀ : ℝ) := by
    have : (0 : ℝ) < C + 2 := by linarith
    linarith
  have hαR : 2 * (C * k + C + 1) ≤ α * (R₀ : ℝ) / 8 := by
    have : 16 * (C * k + C + 1) ≤ α * (R₀ : ℝ) := by
      have := mul_le_mul_of_nonneg_right hR₀ceil (le_of_lt hα)
      have hmul : α * (16 * (C * k + C + 1) / α) = 16 * (C * k + C + 1) := by
        field_simp
      linarith
    linarith
  have hquad : α * (R₀ : ℝ) ^ 2 / 8 ≥ 2 * (C * k + C + 1) * (R₀ : ℝ) := by
    have : α * (R₀ : ℝ) ^ 2 / 8 = (α * (R₀ : ℝ) / 8) * (R₀ : ℝ) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hαR (le_of_lt hR₀pos)
  have hcontra : α * (R₀ : ℝ) ^ 2 / 8 - 1 > C * (1 + k * (R₀ : ℝ)) := by
    have h1 : 2 * (C * k + C + 1) * (R₀ : ℝ) - 1 > C * (1 + k * (R₀ : ℝ)) := by
      nlinarith [hR₀C, hR₀pos]
    linarith
  have hpowC : C * (1 + k * (R₀ : ℝ)) ^ d ≤ C * (1 + k * (R₀ : ℝ)) :=
    mul_le_mul_of_nonneg_left hpow (le_of_lt hC)
  linarith [hspec, hpowC, hcontra]

/-! ## The degree is at least two -/

/-- `Finsupp.degree` is the total weight. -/
theorem finsupp_degree_eq_sum {σ : Type*} (s : σ →₀ ℕ) :
    Finsupp.degree s = s.sum (fun _ e => e) := by
  change (∑ i ∈ s.support, s i) = s.sum (fun _ e => e)
  simp [Finsupp.sum]

/-- The top homogeneous component of a nonzero polynomial is nonzero. -/
theorem homogeneousComponent_top_ne_zero {σ : Type*} (f : MvPolynomial σ ℝ) (hf : f ≠ 0) :
    MvPolynomial.homogeneousComponent f.totalDegree f ≠ 0 := by
  have hne : f.support.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hzero : f = 0 := by
      rw [MvPolynomial.as_sum f, h]
      simp
    exact hf hzero
  obtain ⟨s, hs, hsup⟩ := Finset.exists_mem_eq_sup f.support hne
    (fun t : σ →₀ ℕ => t.sum fun _ e => e)
  have hdeg : Finsupp.degree s = f.totalDegree := by
    rw [finsupp_degree_eq_sum]
    unfold MvPolynomial.totalDegree
    exact hsup.symm
  intro h0
  have hcoeff : (MvPolynomial.homogeneousComponent f.totalDegree f).coeff s = 0 := by
    rw [h0]
    simp
  rw [MvPolynomial.coeff_homogeneousComponent, ite_eq_left hdeg] at hcoeff
  exact (MvPolynomial.mem_support_iff.mp hs) hcoeff

/-- A homogeneous polynomial of degree `d` scales along rays by the `d`-th power. -/
theorem eval_homogeneous_ray {d : ℕ} (F : MvPolynomial (Fin 2) ℝ) (hF : F.IsHomogeneous d)
    {x : ℝ} (hx : x ≠ 0) (y : ℝ) :
    MvPolynomial.eval ![(x : ℝ), y] F = x ^ d * MvPolynomial.eval ![1, y / x] F := by
  have hscale := hF.eval_smul x ![1, y / x]
  have hfun : x • (![1, y / x] : Fin 2 → ℝ) = ![(x : ℝ), y] := by
    funext i
    fin_cases i
    · simp
    · simp
      field_simp
  rw [hfun] at hscale
  exact hscale

/-- Along a ray, the top homogeneous component scales by the `d`-th power. -/
theorem eval_top_homogeneous_ray (f : MvPolynomial (Fin 2) ℝ) {x : ℝ} (hx : x ≠ 0) (y : ℝ) :
    MvPolynomial.eval ![(x : ℝ), y] (MvPolynomial.homogeneousComponent f.totalDegree f)
      = x ^ f.totalDegree *
          MvPolynomial.eval ![1, y / x] (MvPolynomial.homogeneousComponent f.totalDegree f) := by
  have hscale := (MvPolynomial.homogeneousComponent_isHomogeneous f.totalDegree f).eval_smul
    x ![1, y / x]
  have hfun : x • (![1, y / x] : Fin 2 → ℝ) = ![(x : ℝ), y] := by
    funext i
    fin_cases i
    · simp
    · simp
      field_simp
  rw [hfun] at hscale
  exact hscale

/-- Evaluating `f` at a scaled point decomposes over its homogeneous components. -/
theorem eval_smul_eq_sum {σ : Type*} (f : MvPolynomial σ ℝ) (t : ℝ) (p : σ → ℝ) :
    MvPolynomial.eval (t • p) f
      = ∑ i ∈ Finset.range (f.totalDegree + 1),
          t ^ i * MvPolynomial.eval p (MvPolynomial.homogeneousComponent i f) := by
  conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent f]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact (MvPolynomial.homogeneousComponent_isHomogeneous i f).eval_smul t p

/-- Scaling the two coordinates of a lattice point. -/
theorem smul_pair (t : ℝ) (m n : ℝ) :
    t • (![m, n] : Fin 2 → ℝ) = ![t * m, t * n] := by
  funext i
  fin_cases i
  · simp
  · simp

/-- If `f` takes nonnegative values on every multiple of a ray, then its top homogeneous
component is nonnegative on that ray. -/
theorem top_homogeneous_nonneg_of_ray {σ : Type*} (f : MvPolynomial σ ℝ) (p : σ → ℝ)
    (hd : 1 ≤ f.totalDegree)
    (hray : ∀ t : ℕ, 1 ≤ t → 0 ≤ MvPolynomial.eval ((t : ℝ) • p) f) :
    0 ≤ MvPolynomial.eval p (MvPolynomial.homogeneousComponent f.totalDegree f) := by
  set d := f.totalDegree
  set v : ℕ → ℝ := fun i => MvPolynomial.eval p (MvPolynomial.homogeneousComponent i f)
  set C : ℝ := ∑ i ∈ Finset.range d, |v i|
  have hC0 : 0 ≤ C := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have hbound : ∀ t : ℕ, 1 ≤ t → 0 ≤ (t : ℝ) * v d + C := by
    intro t ht
    have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    have hspec := hray t ht
    rw [eval_smul_eq_sum] at hspec
    change 0 ≤ ∑ i ∈ Finset.range (d + 1), (t : ℝ) ^ i * v i at hspec
    have hsplit : (∑ i ∈ Finset.range (d + 1), (t : ℝ) ^ i * v i)
        = (t : ℝ) ^ d * v d + ∑ i ∈ Finset.range d, (t : ℝ) ^ i * v i := by
      rw [Finset.sum_range_succ]
      ring
    rw [hsplit] at hspec
    have hlow : |∑ i ∈ Finset.range d, (t : ℝ) ^ i * v i| ≤ C * (t : ℝ) ^ (d - 1) := by
      calc
        |∑ i ∈ Finset.range d, (t : ℝ) ^ i * v i|
            ≤ ∑ i ∈ Finset.range d, |(t : ℝ) ^ i * v i| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i ∈ Finset.range d, (t : ℝ) ^ i * |v i| := by
          apply Finset.sum_congr rfl
          intro i _
          rw [abs_mul, abs_of_nonneg (pow_nonneg (le_of_lt htpos) i)]
        _ ≤ ∑ i ∈ Finset.range d, (t : ℝ) ^ (d - 1) * |v i| := by
          apply Finset.sum_le_sum
          intro i hi
          have hi' : i ≤ d - 1 := by
            have := Finset.mem_range.mp hi
            omega
          exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht1 hi') (abs_nonneg _)
        _ = (t : ℝ) ^ (d - 1) * ∑ i ∈ Finset.range d, |v i| := by
          rw [← Finset.mul_sum]
        _ = C * (t : ℝ) ^ (d - 1) := by ring
    have hlow' : ∑ i ∈ Finset.range d, (t : ℝ) ^ i * v i ≤ C * (t : ℝ) ^ (d - 1) :=
      le_of_abs_le hlow
    have htd : 0 < (t : ℝ) ^ (d - 1) := pow_pos htpos _
    have hmul : 0 ≤ ((t : ℝ) ^ d * v d + ∑ i ∈ Finset.range d, (t : ℝ) ^ i * v i) := hspec
    have hstep : 0 ≤ (t : ℝ) ^ d * v d + C * (t : ℝ) ^ (d - 1) := by linarith
    have hpow : (t : ℝ) ^ d = (t : ℝ) * (t : ℝ) ^ (d - 1) := by
      conv_lhs => rw [show d = 1 + (d - 1) by omega, pow_add, pow_one]
    rw [hpow] at hstep
    have hfac : (t : ℝ) * (t : ℝ) ^ (d - 1) * v d + C * (t : ℝ) ^ (d - 1)
        = (t : ℝ) ^ (d - 1) * ((t : ℝ) * v d + C) := by ring
    rw [hfac] at hstep
    have hfin : 0 ≤ (t : ℝ) * v d + C := by
      by_contra hneg
      push Not at hneg
      have : (t : ℝ) ^ (d - 1) * ((t : ℝ) * v d + C) < 0 :=
        mul_neg_of_pos_of_neg htd hneg
      linarith
    exact hfin
  by_contra hvd
  push Not at hvd
  set t₀ : ℕ := Nat.ceil (C / (-v d)) + 2
  have ht₀ : 1 ≤ t₀ := by omega
  have hb := hbound t₀ ht₀
  have hvneg : v d < 0 := hvd
  have hvpos : 0 < -v d := neg_pos.mpr hvneg
  have hvne : -v d ≠ 0 := ne_of_gt hvpos
  have hceil : C / (-v d) < (t₀ : ℝ) := by
    have h1 : C / (-v d) ≤ (Nat.ceil (C / (-v d)) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (C / (-v d)) : ℝ) + 2 ≤ (t₀ : ℝ) := by
      show (Nat.ceil (C / (-v d)) : ℝ) + 2 ≤ ((Nat.ceil (C / (-v d)) + 2 : ℕ) : ℝ)
      push_cast
      linarith
    linarith
  have hmul : C < (t₀ : ℝ) * (-v d) := by
    have hstep := mul_lt_mul_of_pos_right hceil hvpos
    have hsimp : (-v d) * (C / (-v d)) = C := by
      rw [mul_comm, div_mul_cancel₀ _ hvne]
    linarith
  linarith [hb, hmul]

/-! ## Reduction to one variable -/

/-- The univariate polynomial obtained by setting the first variable to `1`. -/
noncomputable def sliceOne (f : MvPolynomial (Fin 2) ℝ) : Polynomial ℝ :=
  ∑ s ∈ f.support, Polynomial.C (f.coeff s) * Polynomial.X ^ (s 1)

/-- Evaluating the slice agrees with evaluating the original polynomial at `(1, x)`. -/
theorem sliceOne_eval (f : MvPolynomial (Fin 2) ℝ) (x : ℝ) :
    (sliceOne f).eval x = MvPolynomial.eval ![1, x] f := by
  have hev : (sliceOne f).eval x
      = ∑ s ∈ f.support,
          Polynomial.eval x (Polynomial.C (f.coeff s) * Polynomial.X ^ (s 1)) := by
    unfold sliceOne
    change (Polynomial.evalRingHom x) _ = _
    rw [map_sum]
    rfl
  rw [hev]
  conv_rhs => rw [MvPolynomial.as_sum f]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [MvPolynomial.eval_monomial, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
  congr 1
  have hprod : s.prod (fun n e => (![1, x] : Fin 2 → ℝ) n ^ e) = x ^ (s 1) := by
    rw [Finsupp.prod_fintype _ _ (fun n => pow_zero _)]
    rw [Fin.prod_univ_two]
    simp
  exact hprod.symm

/-- Taking coefficients commutes with a finset sum of polynomials. -/
theorem coeff_finset_sum {ι : Type*} (n : ℕ) (s : Finset ι) (p : ι → Polynomial ℝ) :
    (∑ i ∈ s, p i).coeff n = ∑ i ∈ s, (p i).coeff n := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat, Polynomial.coeff_add, ih]

/-- A nonzero homogeneous polynomial in two variables has a nonzero slice at `x = 1`. -/
theorem sliceOne_ne_zero {d : ℕ} (f : MvPolynomial (Fin 2) ℝ) (hf : f ≠ 0)
    (hhom : f.IsHomogeneous d) : sliceOne f ≠ 0 := by
  have hne : f.support.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hzero : f = 0 := by
      rw [MvPolynomial.as_sum f, h]
      simp
    exact hf hzero
  obtain ⟨s₀, hs₀⟩ := hne
  have hdeg : ∀ s ∈ f.support, s 0 + s 1 = d := by
    intro s hs
    have h := hhom (MvPolynomial.mem_support_iff.mp hs)
    rw [Finsupp.weight_apply] at h
    simp only [smul_eq_mul, Pi.one_apply, mul_one] at h
    rw [Finsupp.sum_fintype _ _ (fun i => rfl), Fin.sum_univ_two] at h
    exact h
  have huniq : ∀ s ∈ f.support, s 1 = s₀ 1 → s = s₀ := by
    intro s hs hs1
    have hssum := hdeg s hs
    have hs₀sum := hdeg s₀ hs₀
    apply Finsupp.ext
    intro i
    fin_cases i
    · show s 0 = s₀ 0
      omega
    · exact hs1
  intro hzero
  have hcoeff : (sliceOne f).coeff (s₀ 1) = 0 := by
    rw [hzero]
    simp
  unfold sliceOne at hcoeff
  rw [coeff_finset_sum] at hcoeff
  have hterm : ∀ s ∈ f.support,
      (Polynomial.C (f.coeff s) * Polynomial.X ^ (s 1)).coeff (s₀ 1)
        = if s₀ 1 = s 1 then f.coeff s else 0 := by
    intro s _
    exact Polynomial.coeff_C_mul_X_pow (f.coeff s) (s 1) (s₀ 1)
  rw [Finset.sum_congr rfl hterm] at hcoeff
  rw [Finset.sum_eq_single s₀] at hcoeff
  · simp at hcoeff
    exact (MvPolynomial.mem_support_iff.mp hs₀) hcoeff
  · intro s hs hne'
    have hs1 : s₀ 1 ≠ s 1 := by
      intro heq
      exact hne' (huniq s hs heq.symm)
    simp [hs1]
  · intro hnot
    exact absurd hs₀ hnot

/-- The zeros of the slice of a nonzero homogeneous polynomial form a finite set. -/
theorem sliceOne_roots_finite {d : ℕ} (f : MvPolynomial (Fin 2) ℝ) (hf : f ≠ 0)
    (hhom : f.IsHomogeneous d) :
    {s : ℝ | (sliceOne f).eval s = 0}.Finite := by
  have hne : sliceOne f ≠ 0 := sliceOne_ne_zero f hf hhom
  simpa [Polynomial.IsRoot] using Polynomial.finite_setOfPred_isRoot hne

/-- A homogeneous component has total degree at most its index. -/
theorem totalDegree_homogeneousComponent_le {σ : Type*} (f : MvPolynomial σ ℝ) (i : ℕ) :
    (MvPolynomial.homogeneousComponent i f).totalDegree ≤ i := by
  unfold MvPolynomial.totalDegree
  apply Finset.sup_le
  intro s hs
  have hdeg : Finsupp.degree s = i := by
    have h := MvPolynomial.homogeneousComponent_isHomogeneous i f
      (MvPolynomial.mem_support_iff.mp hs)
    rw [Finsupp.weight_apply] at h
    simp only [smul_eq_mul, Pi.one_apply, mul_one] at h
    rw [finsupp_degree_eq_sum]
    exact h
  rw [finsupp_degree_eq_sum] at hdeg
  exact le_of_eq hdeg

/-- The lower-order part of `f` is bounded by a constant times `M ^ (d - 1)`. -/
theorem abs_eval_sub_top_le {σ : Type*} (f : MvPolynomial σ ℝ) (hd : 1 ≤ f.totalDegree)
    (x : σ → ℝ) (M : ℝ) (hM : ∀ i, |x i| ≤ M) (hM1 : 1 ≤ M) :
    |MvPolynomial.eval x f
        - MvPolynomial.eval x (MvPolynomial.homogeneousComponent f.totalDegree f)|
      ≤ (∑ i ∈ Finset.range f.totalDegree,
          ∑ s ∈ (MvPolynomial.homogeneousComponent i f).support,
            |(MvPolynomial.homogeneousComponent i f).coeff s|) * M ^ (f.totalDegree - 1) := by
  set d := f.totalDegree
  set F : ℕ → MvPolynomial σ ℝ := fun i => MvPolynomial.homogeneousComponent i f
  have hsplit : MvPolynomial.eval x f - MvPolynomial.eval x (F d)
      = ∑ i ∈ Finset.range d, MvPolynomial.eval x (F i) := by
    have hsum : f = ∑ i ∈ Finset.range (d + 1), F i := (MvPolynomial.sum_homogeneousComponent f).symm
    have hev : MvPolynomial.eval x f = ∑ i ∈ Finset.range (d + 1), MvPolynomial.eval x (F i) := by
      conv_lhs => rw [hsum]
      rw [map_sum]
    rw [hev, Finset.sum_range_succ]
    ring
  rw [hsplit]
  calc
    |∑ i ∈ Finset.range d, MvPolynomial.eval x (F i)|
        ≤ ∑ i ∈ Finset.range d, |MvPolynomial.eval x (F i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range d,
          (∑ s ∈ (F i).support, |(F i).coeff s|) * M ^ (d - 1) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i ≤ d - 1 := by
        have := Finset.mem_range.mp hi
        omega
      have hb := abs_eval_le (F i) x M hM hM1
      have hdeg : (F i).totalDegree ≤ d - 1 :=
        le_trans (totalDegree_homogeneousComponent_le f i) hi'
      exact le_trans hb (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hM1 hdeg) (Finset.sum_nonneg (fun s _ => abs_nonneg _)))
    _ = (∑ i ∈ Finset.range d, ∑ s ∈ (F i).support, |(F i).coeff s|) * M ^ (d - 1) := by
      rw [← Finset.sum_mul]

/-- Evaluating `f` at a lattice point expands as `Σ_i m^i · P_i(n / m)` where `P_i` is the
slice of the `i`-th homogeneous component. -/
theorem eval_eq_sum_pow_mul_slice (f : MvPolynomial (Fin 2) ℝ) (m n : ℕ) (hm : 0 < m) :
    MvPolynomial.eval ![(m : ℝ), (n : ℝ)] f
      = ∑ i ∈ Finset.range (f.totalDegree + 1),
          (m : ℝ) ^ i *
            (sliceOne (MvPolynomial.homogeneousComponent i f)).eval ((n : ℝ) / (m : ℝ)) := by
  have hmne : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent f]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [sliceOne_eval]
  exact eval_homogeneous_ray (MvPolynomial.homogeneousComponent i f)
    (MvPolynomial.homogeneousComponent_isHomogeneous i f) hmne (n : ℝ)

/-! ## The finite set of sector points with small value -/

/-- A finset of points sent injectively to natural numbers at most `B` has at most `B + 1`
elements. -/
theorem card_le_of_injOn_nat {α : Type*} (A : Finset α) (g : α → ℝ)
    (hinj : Set.InjOn g (A : Set α)) (hnat : ∀ z ∈ A, ∃ k : ℕ, (k : ℝ) = g z)
    {B : ℕ} (hB : ∀ z ∈ A, g z ≤ (B : ℝ)) : A.card ≤ B + 1 := by
  classical
  let h : α → ℕ := fun z => if hz : z ∈ A then Classical.choose (hnat z hz) else 0
  have hh : ∀ z ∈ A, (h z : ℝ) = g z := fun z hz => by
    simp only [h, hz, ↓reduceDIte]
    exact Classical.choose_spec (hnat z hz)
  have hinj' : Set.InjOn h (A : Set α) := by
    intro z hz z' hz' heq
    apply hinj hz hz'
    rw [← hh z hz, ← hh z' hz', heq]
  set C := A.image h
  have hCcard : C.card = A.card := Finset.card_image_of_injOn hinj'
  have hCsub : C ⊆ Finset.range (B + 1) := by
    intro k hk
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hk
    rw [Finset.mem_range]
    have hkval : (h z : ℝ) = g z := hh z hz
    have hle : h z ≤ B := by
      have : (h z : ℝ) ≤ (B : ℝ) := by rw [hkval]; exact hB z hz
      exact_mod_cast this
    omega
  have hCle : C.card ≤ B + 1 := by
    have := Finset.card_le_card hCsub
    rwa [Finset.card_range] at this
  omega

/-! ## Strips around a root of the leading slice -/

/-- A polynomial is continuous in the `ε`-`δ` sense. -/
theorem exists_delta_of_eval_continuous (Q : Polynomial ℝ) (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, |s - r| < δ → |Q.eval s - Q.eval r| < ε := by
  have hcont : Continuous (fun s : ℝ => Q.eval s) := Q.continuous
  have hmem : {s : ℝ | |Q.eval s - Q.eval r| < ε} ∈ nhds r := by
    have hpre : {s : ℝ | |Q.eval s - Q.eval r| < ε}
        = (fun s : ℝ => Q.eval s) ⁻¹' Metric.ball (Q.eval r) ε := by
      ext s
      simp [Real.dist_eq, Metric.mem_ball]
    rw [hpre]
    exact (Metric.isOpen_ball.preimage hcont).mem_nhds (by simp [hε])
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hmem
  refine ⟨δ, hδ, fun s hs => ?_⟩
  have h := hball hs
  simpa [Real.dist_eq] using h

/-- If the slices above index `j` vanish at `r`, the `j`-th slice is positive there, and
`m` is large enough to dominate the lower slices, then there is a strip around `r` of width
at most `m ^ -(d - j)` on which `Σ_i m^i P_i` is at least `(P_j(r) / 2) m^j`. -/
theorem exists_strip_lower_bound (f : MvPolynomial (Fin 2) ℝ) (r : ℝ) (j : ℕ)
    (hj1 : 1 ≤ j) (hj : j ≤ f.totalDegree)
    (hlead : 0 < (sliceOne (MvPolynomial.homogeneousComponent j f)).eval r)
    (hzero : ∀ i, j < i → i ≤ f.totalDegree →
      (sliceOne (MvPolynomial.homogeneousComponent i f)).eval r = 0)
    (m : ℕ) (hm : 1 ≤ m)
    (hbig : (∑ i ∈ Finset.range j,
        |(sliceOne (MvPolynomial.homogeneousComponent i f)).eval r|) * 4
      ≤ (sliceOne (MvPolynomial.homogeneousComponent j f)).eval r * (m : ℝ)) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / (m : ℝ) ^ (f.totalDegree - j) ∧
      ∀ s : ℝ, |s - r| < δ →
        (sliceOne (MvPolynomial.homogeneousComponent j f)).eval r / 2 * (m : ℝ) ^ j ≤
          ∑ i ∈ Finset.range (f.totalDegree + 1),
            (m : ℝ) ^ i * (sliceOne (MvPolynomial.homogeneousComponent i f)).eval s := by
  set d := f.totalDegree
  set P : ℕ → Polynomial ℝ := fun i => sliceOne (MvPolynomial.homogeneousComponent i f)
  set c : ℝ := (P j).eval r
  have hc : 0 < c := hlead
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  set ε : ℕ → ℝ := fun i => c / (4 * ((d : ℝ) + 1)) * (1 / (m : ℝ)) ^ (i - j)
  have hε : ∀ i, 0 < ε i := by
    intro i
    have h1 : 0 < c / (4 * ((d : ℝ) + 1)) := by positivity
    have h2 : 0 < (1 / (m : ℝ)) ^ (i - j) := by positivity
    exact mul_pos h1 h2
  have hcont : ∀ i : ℕ, ∃ δ : ℝ, 0 < δ ∧
      ∀ s : ℝ, |s - r| < δ → |(P i).eval s - (P i).eval r| < ε i :=
    fun i => exists_delta_of_eval_continuous (P i) r (hε i)
  choose δs hδs_pos hδs using hcont
  set S : Finset ℕ := Finset.range (d + 1)
  have hSne : S.Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  set δmin : ℝ := S.inf' hSne δs
  have hδmin_pos : 0 < δmin := by
    rw [Finset.lt_inf'_iff]
    intro i _
    exact hδs_pos i
  set δ : ℝ := min δmin (1 / (m : ℝ) ^ (d - j))
  have hδ_pos : 0 < δ := lt_min hδmin_pos (by positivity)
  refine ⟨δ, hδ_pos, min_le_right _ _, fun s hs => ?_⟩
  have hs_min : |s - r| < δmin := lt_of_lt_of_le hs (min_le_left _ _)
  have hdev : ∀ i ∈ S, |(P i).eval s - (P i).eval r| < ε i := by
    intro i hi
    have hlt : |s - r| < δs i :=
      lt_of_lt_of_le hs_min (Finset.inf'_le δs hi)
    exact hδs i s hlt
  have hdecomp : (∑ i ∈ S, (m : ℝ) ^ i * (P i).eval s)
      = (∑ i ∈ S, (m : ℝ) ^ i * (P i).eval r)
        + ∑ i ∈ S, (m : ℝ) ^ i * ((P i).eval s - (P i).eval r) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hbase : (∑ i ∈ S, (m : ℝ) ^ i * (P i).eval r)
      ≥ c * (m : ℝ) ^ j - ∑ i ∈ Finset.range j, (m : ℝ) ^ i * |(P i).eval r| := by
    have hjmem : j ∈ S := Finset.mem_range.mpr (by omega)
    have hsplit : (∑ i ∈ S, (m : ℝ) ^ i * (P i).eval r)
        = (m : ℝ) ^ j * (P j).eval r + ∑ i ∈ S.erase j, (m : ℝ) ^ i * (P i).eval r := by
      rw [← Finset.add_sum_erase S _ hjmem]
    have herase : (∑ i ∈ S.erase j, (m : ℝ) ^ i * (P i).eval r)
        = ∑ i ∈ Finset.range j, (m : ℝ) ^ i * (P i).eval r := by
      have hsub : Finset.range j ⊆ S.erase j := by
        intro i hi
        rw [Finset.mem_erase]
        have hi' := Finset.mem_range.mp hi
        exact ⟨by omega, Finset.mem_range.mpr (by omega)⟩
      rw [← Finset.sum_subset hsub]
      intro i hi hni
      have hmemS := Finset.mem_range.mp (Finset.mem_erase.mp hi).2
      have hne : i ≠ j := (Finset.mem_erase.mp hi).1
      have hge : j ≤ i := by
        have hni' : ¬ i < j := fun hlt => hni (Finset.mem_range.mpr hlt)
        omega
      have hij : j < i := lt_of_le_of_ne hge hne.symm
      have hid : i ≤ d := by omega
      rw [hzero i hij hid, mul_zero]
    have hlow : (∑ i ∈ Finset.range j, (m : ℝ) ^ i * (P i).eval r)
        ≥ -∑ i ∈ Finset.range j, (m : ℝ) ^ i * |(P i).eval r| := by
      have hneg : (∑ i ∈ Finset.range j, (m : ℝ) ^ i * (P i).eval r)
          = ∑ i ∈ Finset.range j, -((m : ℝ) ^ i * |(P i).eval r|)
            + ∑ i ∈ Finset.range j, (m : ℝ) ^ i * ((P i).eval r + |(P i).eval r|) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [hneg, Finset.sum_neg_distrib]
      have hnn : 0 ≤ ∑ i ∈ Finset.range j, (m : ℝ) ^ i * ((P i).eval r + |(P i).eval r|) := by
        apply Finset.sum_nonneg
        intro i _
        apply mul_nonneg (pow_nonneg (le_of_lt hmpos) i)
        have hneg := neg_le_abs ((P i).eval r)
        linarith [abs_nonneg ((P i).eval r)]
      linarith
    rw [hsplit, herase]
    have hcj : (m : ℝ) ^ j * (P j).eval r = c * (m : ℝ) ^ j := by ring
    linarith [hcj]
  have hlowbound : (∑ i ∈ Finset.range j, (m : ℝ) ^ i * |(P i).eval r|)
      ≤ ∑ i ∈ Finset.range j, (m : ℝ) ^ (j - 1) * |(P i).eval r| := by
    apply Finset.sum_le_sum
    intro i hi
    have hi' : i ≤ j - 1 := by
      have := Finset.mem_range.mp hi
      omega
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hm1 hi') (abs_nonneg _)
  have hlowsum : (∑ i ∈ Finset.range j, (m : ℝ) ^ (j - 1) * |(P i).eval r|)
      = (m : ℝ) ^ (j - 1) * ∑ i ∈ Finset.range j, |(P i).eval r| := by
    rw [← Finset.mul_sum]
  have hdev_bound : (∑ i ∈ S, (m : ℝ) ^ i * ((P i).eval s - (P i).eval r))
      ≥ -(c * (m : ℝ) ^ j / 4) := by
    have habs : |∑ i ∈ S, (m : ℝ) ^ i * ((P i).eval s - (P i).eval r)|
        ≤ ∑ i ∈ S, (m : ℝ) ^ i * ε i := by
      calc
        |∑ i ∈ S, (m : ℝ) ^ i * ((P i).eval s - (P i).eval r)|
            ≤ ∑ i ∈ S, |(m : ℝ) ^ i * ((P i).eval s - (P i).eval r)| :=
          Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i ∈ S, (m : ℝ) ^ i * |(P i).eval s - (P i).eval r| := by
          apply Finset.sum_congr rfl
          intro i _
          rw [abs_mul, abs_of_nonneg (pow_nonneg (le_of_lt hmpos) i)]
        _ ≤ ∑ i ∈ S, (m : ℝ) ^ i * ε i := by
          apply Finset.sum_le_sum
          intro i hi
          exact mul_le_mul_of_nonneg_left (le_of_lt (hdev i hi)) (pow_nonneg (le_of_lt hmpos) i)
    have hsumε : (∑ i ∈ S, (m : ℝ) ^ i * ε i) ≤ c * (m : ℝ) ^ j / 4 := by
      have hterm : ∀ i ∈ S, (m : ℝ) ^ i * ε i ≤ c * (m : ℝ) ^ j / (4 * ((d : ℝ) + 1)) := by
        intro i _
        simp only [ε]
        have hpow : (m : ℝ) ^ i * (1 / (m : ℝ)) ^ (i - j) ≤ (m : ℝ) ^ j := by
          by_cases hij : j ≤ i
          · have h1 : (1 / (m : ℝ)) ^ (i - j) = ((m : ℝ) ^ (i - j))⁻¹ := by
              rw [one_div, inv_pow]
            have hne : (m : ℝ) ^ (i - j) ≠ 0 := pow_ne_zero _ (ne_of_gt hmpos)
            rw [h1, ← div_eq_mul_inv]
            have h2 : (m : ℝ) ^ i / (m : ℝ) ^ (i - j) = (m : ℝ) ^ (i - (i - j)) := by
              have hne : (m : ℝ) ^ (i - j) ≠ 0 := pow_ne_zero _ (ne_of_gt hmpos)
              have hsplit : (m : ℝ) ^ i = (m : ℝ) ^ (i - j) * (m : ℝ) ^ j := by
                rw [← pow_add, show i - j + j = i by omega]
              rw [hsplit, mul_comm, mul_div_cancel_right₀ _ hne, show i - (i - j) = j by omega]
            rw [h2]
            have hsub : i - (i - j) = j := by omega
            rw [hsub]
          · have hzero : i - j = 0 := by omega
            rw [hzero, pow_zero, mul_one]
            exact pow_le_pow_right₀ hm1 (by omega)
        have hpos : 0 ≤ c / (4 * ((d : ℝ) + 1)) := by positivity
        calc
          (m : ℝ) ^ i * (c / (4 * ((d : ℝ) + 1)) * (1 / (m : ℝ)) ^ (i - j))
              = c / (4 * ((d : ℝ) + 1)) * ((m : ℝ) ^ i * (1 / (m : ℝ)) ^ (i - j)) := by ring
          _ ≤ c / (4 * ((d : ℝ) + 1)) * (m : ℝ) ^ j := mul_le_mul_of_nonneg_left hpow hpos
          _ = c * (m : ℝ) ^ j / (4 * ((d : ℝ) + 1)) := by ring
      have hle1 : (∑ i ∈ S, (m : ℝ) ^ i * ε i)
          ≤ ∑ _i ∈ S, c * (m : ℝ) ^ j / (4 * ((d : ℝ) + 1)) :=
        Finset.sum_le_sum hterm
      rw [Finset.sum_const, Finset.card_range] at hle1
      simp only [nsmul_eq_mul] at hle1
      have hne : (4 * ((d : ℝ) + 1)) ≠ 0 := by positivity
      have hcast : ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 := by push_cast; ring
      rw [hcast] at hle1
      have hsimp : ((d : ℝ) + 1) * (c * (m : ℝ) ^ j / (4 * ((d : ℝ) + 1)))
          = c * (m : ℝ) ^ j / 4 := by field_simp
      linarith
    have hle : -(∑ i ∈ S, (m : ℝ) ^ i * ε i)
        ≤ ∑ i ∈ S, (m : ℝ) ^ i * ((P i).eval s - (P i).eval r) := neg_le_of_abs_le habs
    linarith [hsumε]
  have hmain : (∑ i ∈ S, (m : ℝ) ^ i * (P i).eval s) ≥ c * (m : ℝ) ^ j / 2 := by
    have h1 : (∑ i ∈ S, (m : ℝ) ^ i * (P i).eval s)
        ≥ c * (m : ℝ) ^ j - (∑ i ∈ Finset.range j, (m : ℝ) ^ i * |(P i).eval r|)
          - c * (m : ℝ) ^ j / 4 := by
      rw [hdecomp]
      linarith [hbase, hdev_bound]
    have h2 : (∑ i ∈ Finset.range j, (m : ℝ) ^ i * |(P i).eval r|)
        ≤ c * (m : ℝ) ^ j / 4 := by
      rw [hlowsum] at hlowbound
      have hbig' : (∑ i ∈ Finset.range j, |(P i).eval r|) * 4 ≤ c * (m : ℝ) := hbig
      have h3 : (m : ℝ) ^ (j - 1) * (∑ i ∈ Finset.range j, |(P i).eval r|)
          ≤ (m : ℝ) ^ (j - 1) * (c * (m : ℝ) / 4) := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg (le_of_lt hmpos) _)
        linarith
      have h4 : (m : ℝ) ^ (j - 1) * (c * (m : ℝ) / 4) = c * (m : ℝ) ^ j / 4 := by
        have hjpow : (m : ℝ) ^ j = (m : ℝ) ^ (j - 1) * (m : ℝ) := by
          conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
        rw [hjpow]
        ring
      linarith [hlowbound, h3, h4]
    linarith
  have htarget : c / 2 * (m : ℝ) ^ j = c * (m : ℝ) ^ j / 2 := by ring
  rw [htarget]
  exact hmain

/-! ## The leading-term decomposition with a uniform error bound -/

/-- At a lattice point `(m, n)` of the sector, `eval f` equals `m ^ d * P_d (n / m)` plus an
error bounded by a constant times `((1 + α) m) ^ (d - 1)`, uniformly in `n`. -/
theorem eval_eq_leading_plus_error {α : ℝ} (hα : 0 < α) (f : MvPolynomial (Fin 2) ℝ)
    (hd : 1 ≤ f.totalDegree) (m n : ℕ) (hm : 1 ≤ m) (hn : (n : ℝ) ≤ α * (m : ℝ)) :
    ∃ E : ℝ, MvPolynomial.eval ![(m : ℝ), (n : ℝ)] f
        = (m : ℝ) ^ f.totalDegree
            * (sliceOne (MvPolynomial.homogeneousComponent f.totalDegree f)).eval
                ((n : ℝ) / (m : ℝ)) + E ∧
      |E| ≤ (∑ i ∈ Finset.range f.totalDegree,
          ∑ s ∈ (MvPolynomial.homogeneousComponent i f).support,
            |(MvPolynomial.homogeneousComponent i f).coeff s|)
        * ((1 + α) * (m : ℝ)) ^ (f.totalDegree - 1) := by
  set d := f.totalDegree
  set C : ℝ := ∑ i ∈ Finset.range d,
    ∑ s ∈ (MvPolynomial.homogeneousComponent i f).support,
      |(MvPolynomial.homogeneousComponent i f).coeff s|
  set M : ℝ := (1 + α) * (m : ℝ)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  have hM1 : 1 ≤ M := by
    have : 0 ≤ α * (m : ℝ) := mul_nonneg (le_of_lt hα) (le_of_lt hmpos)
    linarith
  have hMdef : M = (m : ℝ) + α * (m : ℝ) := by
    change (1 + α) * (m : ℝ) = (m : ℝ) + α * (m : ℝ)
    ring
  have ha0 : 0 ≤ α * (m : ℝ) := mul_nonneg (le_of_lt hα) (le_of_lt hmpos)
  have hMb0 : |(![(m : ℝ), (n : ℝ)] : Fin 2 → ℝ) 0| ≤ M := by
    simp only [Matrix.cons_val_zero]
    rw [abs_of_nonneg (Nat.cast_nonneg _), hMdef]
    linarith
  have hMb1 : |(![(m : ℝ), (n : ℝ)] : Fin 2 → ℝ) 1| ≤ M := by
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [abs_of_nonneg (Nat.cast_nonneg _), hMdef]
    linarith
  have hMbound : ∀ i : Fin 2, |(![(m : ℝ), (n : ℝ)] : Fin 2 → ℝ) i| ≤ M := by
    intro i
    fin_cases i
    · exact hMb0
    · exact hMb1
  have herr := abs_eval_sub_top_le f hd ![(m : ℝ), (n : ℝ)] M hMbound hM1
  refine ⟨MvPolynomial.eval ![(m : ℝ), (n : ℝ)] f
      - MvPolynomial.eval ![(m : ℝ), (n : ℝ)]
          (MvPolynomial.homogeneousComponent d f), ?_, ?_⟩
  · have hlead := eval_homogeneous_ray (MvPolynomial.homogeneousComponent d f)
      (MvPolynomial.homogeneousComponent_isHomogeneous d f) (ne_of_gt hmpos) (n : ℝ)
    rw [sliceOne_eval]
    linarith [hlead]
  · simpa [C, M, d] using herr

/-! ## The strip / generic dichotomy -/

/-- Away from the (finitely many) roots of a polynomial that is nonnegative on `[0, α]`,
the polynomial is bounded below by a positive constant, while near each root it is
arbitrarily small. -/
theorem exists_strip_generic (Q : Polynomial ℝ) (hQ : Q ≠ 0) (α : ℝ)
    (hnn : ∀ s ∈ Set.Icc (0 : ℝ) α, 0 ≤ Q.eval s) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ ε' : ℝ, 0 < δ ∧ 0 < ε' ∧
      ∀ s ∈ Set.Icc (0 : ℝ) α,
        (∃ r ∈ Set.Icc (0 : ℝ) α, Q.eval r = 0 ∧ |s - r| < δ) ∨ ε' ≤ Q.eval s := by
  classical
  set R : Set ℝ := {s ∈ Set.Icc (0 : ℝ) α | Q.eval s = 0}
  have hRfin : R.Finite :=
    (Polynomial.finite_setOfPred_isRoot hQ).subset (fun _ hs => hs.2)
  set F : Finset ℝ := hRfin.toFinset
  have hFmem : ∀ r ∈ F, r ∈ R := fun r hr => hRfin.mem_toFinset.mp hr
  have hcont : ∀ r : ℝ, ∃ δ : ℝ, 0 < δ ∧
      ∀ s : ℝ, |s - r| < δ → |Q.eval s - Q.eval r| < ε :=
    fun r => exists_delta_of_eval_continuous Q r hε
  choose δr hδr_pos hδr using hcont
  set δ : ℝ := if hF : F.Nonempty then F.inf' hF δr else 1
  have hδ_pos : 0 < δ := by
    by_cases hF : F.Nonempty
    · simp only [δ, hF, ↓reduceDIte]
      rw [Finset.lt_inf'_iff]
      intro r _
      exact hδr_pos r
    · simp [δ, hF]
  set K : Set ℝ := {s ∈ Set.Icc (0 : ℝ) α | ∀ r ∈ F, δ ≤ |s - r|}
  have hKclosed : IsClosed K := by
    have hKeq : K = Set.Icc (0 : ℝ) α ∩ ⋂ r ∈ F, {s : ℝ | δ ≤ |s - r|} := by
      ext s
      simp [K]
    rw [hKeq]
    refine IsClosed.inter isClosed_Icc ?_
    refine isClosed_biInter (fun r _ => ?_)
    exact isClosed_le continuous_const
      (continuous_abs.comp (continuous_id.sub continuous_const))
  have hKcompact : IsCompact K :=
    IsCompact.of_isClosed_subset isCompact_Icc hKclosed (fun _ hs => hs.1)
  by_cases hKne : K.Nonempty
  · obtain ⟨x₀, hx₀, hmin⟩ := hKcompact.exists_isMinOn hKne Q.continuous.continuousOn
    set ε' : ℝ := Q.eval x₀
    have hε'_pos : 0 < ε' := by
      have hnn0 : 0 ≤ ε' := hnn x₀ hx₀.1
      rcases eq_or_lt_of_le hnn0 with h0 | hpos
      · exfalso
        have hx₀R : x₀ ∈ R := ⟨hx₀.1, h0.symm⟩
        have hx₀F : x₀ ∈ F := hRfin.mem_toFinset.mpr hx₀R
        have hself := hx₀.2 x₀ hx₀F
        rw [sub_self, abs_zero] at hself
        linarith [hδ_pos]
      · exact hpos
    refine ⟨δ, ε', hδ_pos, hε'_pos, fun s hs => ?_⟩
    by_cases hsK : s ∈ K
    · right
      exact hmin hsK
    · left
      by_contra hno
      push Not at hno
      have hsK' : s ∈ K := by
        refine ⟨hs, fun r hr => ?_⟩
        by_contra hlt
        have hrR := hFmem r hr
        exact hlt (hno r hrR.1 hrR.2)
      exact hsK hsK'
  · refine ⟨δ, 1, hδ_pos, zero_lt_one, fun s hs => ?_⟩
    left
    by_contra hno
    push Not at hno
    have hsK : s ∈ K := by
      refine ⟨hs, fun r hr => ?_⟩
      by_contra hlt
      have hrR := hFmem r hr
      exact hlt (hno r hrR.1 hrR.2)
    exact hKne ⟨s, hsK⟩

open MvPolynomial

/-! ### Gap 1: a Lipschitz bound for polynomials on a compact interval -/

/-- If the derivative of a polynomial is bounded by `L` on `[u, v]`, then the polynomial is
`L`-Lipschitz between `u` and `v`. -/
theorem abs_eval_sub_le_of_deriv_bound_on (Q : Polynomial ℝ) (L : ℝ) (u v : ℝ) (huv : u < v)
    (hbound : ∀ x ∈ Set.Icc u v, |Q.derivative.eval x| ≤ L) :
    |Q.eval u - Q.eval v| ≤ L * |u - v| := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun y : ℝ => Q.eval y) (Q.derivative.eval x) x :=
    fun x => Q.hasDerivAt x
  obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope
    (fun y : ℝ => Q.eval y) (fun x : ℝ => Q.derivative.eval x) huv
    Q.continuous.continuousOn (fun x _ => hderiv x)
  have hquot : Q.eval v - Q.eval u = Q.derivative.eval c * (v - u) := by
    have hne' : v - u ≠ 0 := by linarith
    exact (div_eq_iff hne').mp hceq.symm
  have habs1 : |Q.eval u - Q.eval v| = |Q.eval v - Q.eval u| := abs_sub_comm _ _
  have habs2 : |v - u| = v - u := abs_of_nonneg (by linarith)
  have habs3 : |u - v| = v - u := by
    rw [abs_sub_comm u v]
    exact habs2
  rw [habs1, hquot, abs_mul, habs2, habs3]
  have hvpos : 0 ≤ v - u := by linarith
  exact mul_le_mul_of_nonneg_right (hbound c ⟨le_of_lt hc.1, le_of_lt hc.2⟩) hvpos

/-- On a compact interval a polynomial is Lipschitz. -/
theorem exists_lipschitz_on_Icc (Q : Polynomial ℝ) (a b : ℝ) (hab : a ≤ b) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
      |Q.eval s - Q.eval t| ≤ L * |s - t| := by
  have hne : (Set.Icc a b).Nonempty := Set.nonempty_Icc.mpr hab
  have hcont : ContinuousOn (fun x : ℝ => |Q.derivative.eval x|) (Set.Icc a b) :=
    (continuous_abs.comp Q.derivative.continuous).continuousOn
  obtain ⟨x₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hcont
  refine ⟨|Q.derivative.eval x₀|, abs_nonneg _, ?_⟩
  intro s hs t ht
  have sub_Icc : ∀ u v : ℝ, u ∈ Set.Icc a b → v ∈ Set.Icc a b → u < v →
      Set.Icc u v ⊆ Set.Icc a b := by
    intro u v hu hv huv x hx
    exact ⟨le_trans hu.1 hx.1, le_trans hx.2 hv.2⟩
  rcases lt_trichotomy s t with h | rfl | h
  · exact abs_eval_sub_le_of_deriv_bound_on Q |Q.derivative.eval x₀| s t h
      (fun c hc => hmax (sub_Icc s t hs ht h hc))
  · simp
  · rw [abs_sub_comm (Q.eval s) (Q.eval t), abs_sub_comm s t]
    exact abs_eval_sub_le_of_deriv_bound_on Q |Q.derivative.eval x₀| t s h
      (fun c hc => hmax (sub_Icc t s ht hs h hc))

/-! ### Gap 2: counting lattice points in a strip -/

/-- A point whose normalised coordinate lies within `δ` of `r` sits in an explicit interval
of integers. -/
theorem strip_subset_Icc (m : ℕ) (hm : 0 < m) (r δ : ℝ) :
    ∀ n : ℕ, |(n : ℝ) / (m : ℝ) - r| < δ →
      n ∈ Finset.Icc (Nat.ceil ((r - δ) * (m : ℝ))) (Nat.floor ((r + δ) * (m : ℝ))) := by
  intro n hn
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hlo : (r - δ) * (m : ℝ) < (n : ℝ) := by
    have h1 : -δ < (n : ℝ) / (m : ℝ) - r := (abs_lt.mp hn).1
    have h2 : r - δ < (n : ℝ) / (m : ℝ) := by linarith
    have h3 := mul_lt_mul_of_pos_right h2 hmpos
    have hcancel : (n : ℝ) / (m : ℝ) * (m : ℝ) = (n : ℝ) := by field_simp
    linarith
  have hhi : (n : ℝ) < (r + δ) * (m : ℝ) := by
    have h1 : (n : ℝ) / (m : ℝ) - r < δ := (abs_lt.mp hn).2
    have h2 : (n : ℝ) / (m : ℝ) < r + δ := by linarith
    have h3 := mul_lt_mul_of_pos_right h2 hmpos
    have hcancel : (n : ℝ) / (m : ℝ) * (m : ℝ) = (n : ℝ) := by field_simp
    linarith
  exact Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr (le_of_lt hlo), Nat.le_floor (le_of_lt hhi)⟩

/-- A finset whose points all lie in a strip of width `2 δ` around `r` has at most
`2 δ m + 2` elements. -/
theorem card_strip_le (m : ℕ) (hm : 0 < m) (r δ : ℝ) (hδ : 0 < δ) (S : Finset ℕ)
    (hS : ∀ n ∈ S, |(n : ℝ) / (m : ℝ) - r| < δ) :
    (S.card : ℝ) ≤ 2 * δ * (m : ℝ) + 2 := by
  classical
  by_cases hnn : 0 ≤ (r + δ) * (m : ℝ)
  · set lo := Nat.ceil ((r - δ) * (m : ℝ))
    set hi := Nat.floor ((r + δ) * (m : ℝ))
    have hsub : S ⊆ Finset.Icc lo hi := fun n hn => strip_subset_Icc m hm r δ n (hS n hn)
    have hcard : S.card ≤ hi + 1 - lo := by
      have h1 := Finset.card_le_card hsub
      rwa [Nat.card_Icc] at h1
    have hlo_ge : (r - δ) * (m : ℝ) ≤ (lo : ℝ) := Nat.le_ceil _
    have hhi_le : (hi : ℝ) ≤ (r + δ) * (m : ℝ) := Nat.floor_le hnn
    have hlo_expand : (r : ℝ) * (m : ℝ) - δ * (m : ℝ) ≤ (lo : ℝ) := by
      have : (r - δ) * (m : ℝ) = (r : ℝ) * (m : ℝ) - δ * (m : ℝ) := by ring
      linarith
    have hhi_expand : (hi : ℝ) ≤ (r : ℝ) * (m : ℝ) + δ * (m : ℝ) := by
      have : (r + δ) * (m : ℝ) = (r : ℝ) * (m : ℝ) + δ * (m : ℝ) := by ring
      linarith
    by_cases hle : lo ≤ hi + 1
    · have hcast : (S.card : ℝ) ≤ ((hi + 1 - lo : ℕ) : ℝ) := by exact_mod_cast hcard
      rw [Nat.cast_sub hle] at hcast
      push_cast at hcast
      linarith [hlo_expand, hhi_expand, hcast]
    · have hcard0 : S.card = 0 := by omega
      rw [hcard0]
      simp only [Nat.cast_zero]
      have : 0 ≤ δ * (m : ℝ) := mul_nonneg (le_of_lt hδ) (Nat.cast_nonneg m)
      linarith
  · have hneg : (r + δ) * (m : ℝ) < 0 := lt_of_not_ge hnn
    have hSempty : S = ∅ := by
      ext n
      simp only [Finset.notMem_empty, iff_false]
      intro hn
      have hh := strip_subset_Icc m hm r δ n (hS n hn)
      have hhi : n ≤ Nat.floor ((r + δ) * (m : ℝ)) := (Finset.mem_Icc.mp hh).2
      have hfl : Nat.floor ((r + δ) * (m : ℝ)) = 0 :=
        Nat.floor_eq_zero.mpr (by linarith)
      rw [hfl] at hhi
      have hn0 : n = 0 := by omega
      subst hn0
      have habs := hS 0 hn
      simp only [Nat.cast_zero, zero_div, zero_sub, abs_neg] at habs
      have hr : -δ < r := (abs_lt.mp habs).1
      have hpos : 0 < (r + δ) * (m : ℝ) := by
        have h1 : 0 < r + δ := by linarith
        exact mul_pos h1 (by exact_mod_cast hm)
      linarith
    rw [hSempty]
    simp only [Finset.card_empty, Nat.cast_zero]
    have : 0 ≤ δ * (m : ℝ) := mul_nonneg (le_of_lt hδ) (Nat.cast_nonneg m)
    linarith

end GoldbachCircleToolkit.PolynomialSectorGrowth
