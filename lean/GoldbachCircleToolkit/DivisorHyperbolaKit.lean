import Mathlib

/-!
# Divisor sums over the finite multiplicative hyperbola

`hyperbola N` is the set of pairs of positive integers `a, b` with `a * b ≤ N`.  The identities
below pass between four descriptions of a divisor sum truncated at `N`: the antidiagonal fibers
`n.divisorsAntidiagonal` for `1 ≤ n ≤ N`, the hyperbola, the nested sums
`∑ a ≤ N, ∑ b ≤ N / a`, and the truncated Dirichlet convolution.

* `sum_divisor_fibers` and `sum_hyperbola_eq_nested` are the two basic re-indexings;
  `sum_hyperbola_swap` and `finite_hyperbola_comm` swap the two coordinates.
* `sum_divisorsAntidiagonal_hyperbola` and `finite_divisor_hyperbola` compose the basic two
  with Mathlib's antidiagonal identities.
* `sum_convolution_hyperbola`, `sum_convolution_eq_nested`, `sum_real_convolution_hyperbola`
  and `sum_real_convolution_eq_nested` read a weighted truncated convolution as a hyperbola sum.
* `long_hyperbola_eq_filtered_product` cuts the hyperbola down to two half-open windows.
* `sum_divisorsAntidiagonal_le_rectangle` and `harmonic_convolution_le` bound the truncated
  harmonic convolution by the product of the two harmonic sums.
* `sum_hyperbola_fst_le`, `sum_hyperbola_snd_le`, `sum_Icc_convolution_add_rectangle`,
  `sum_Icc_convolution_hyperbola`, `sum_Icc_convolution_hyperbola_ring` and
  `sum_card_divisors_add_sqrt_sq` are the Dirichlet hyperbola method.

Adapted from `CGAndGameEngineLearner/goldbach-proofs` at commit `1e0dc60e` (Apache-2.0), from
`lean/Conjectures/Goldbach/B12SecondaryVaughanMixed.lean` and
`lean/Conjectures/Goldbach/BeaumontCentralGapDensity.lean` (both carry the comment
`Upstream module OAI.NumberTheory.EgyptianFractions.VaughanHyperbola`), from
`lean/Conjectures/Erdos/EpsMrtMajorArc/P001.lean`, and from four further files named in
`docs/attribution.d/DivisorHyperbolaKit.md`.  Which statements and proofs are upstream's and
which are new is recorded there and in the docstrings.
-/

namespace GoldbachCircleToolkit.DivisorHyperbola

open Finset

/-! ### The hyperbola -/

/-- Positive lattice points below the multiplicative hyperbola `a * b ≤ N`. -/
def hyperbola (N : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 N).product (Finset.Icc 1 N)).filter (fun ab => ab.1 * ab.2 ≤ N)

/-- Membership in the hyperbola: both coordinates are positive and the product is at most `N`.
Statement and proof are upstream's (`B12SecondaryVaughanMixed.lean`, line 1890), without the
simplifier tag of the upstream declaration. -/
theorem mem_hyperbola {N a b : ℕ} :
    (a, b) ∈ hyperbola N ↔ 1 ≤ a ∧ 1 ≤ b ∧ a * b ≤ N := by
  change ((a, b) ∈ ((Finset.Icc 1 N).product (Finset.Icc 1 N)).filter
    (fun ab => ab.1 * ab.2 ≤ N)) ↔ _
  rw [Finset.mem_filter]
  have hm : (a, b) ∈ (Finset.Icc 1 N).product (Finset.Icc 1 N) ↔
      a ∈ Finset.Icc 1 N ∧ b ∈ Finset.Icc 1 N := Finset.mem_product
  rw [hm]
  simp only [Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨ha, _⟩, ⟨hb, _⟩⟩, hp⟩
    exact ⟨ha, hb, hp⟩
  · rintro ⟨ha, hb, hp⟩
    have haN : a ≤ N := (Nat.le_mul_of_pos_right a (by omega : 0 < b)).trans hp
    have hbN : b ≤ N := (Nat.le_mul_of_pos_left b (by omega : 0 < a)).trans hp
    exact ⟨⟨⟨ha, haN⟩, ⟨hb, hbN⟩⟩, hp⟩

/-- The zero hyperbola is empty. -/
theorem hyperbola_zero : hyperbola 0 = ∅ := by
  refine Finset.subset_empty.mp ?_
  rintro ⟨a, b⟩ hx
  obtain ⟨h1, h2, h3⟩ := mem_hyperbola.mp hx
  have : 0 < a * b := Nat.mul_pos h1 h2
  omega

/-- The hyperbolas grow with the cutoff. -/
theorem hyperbola_mono {N M : ℕ} (h : N ≤ M) : hyperbola N ⊆ hyperbola M := by
  rintro ⟨a, b⟩ hx
  obtain ⟨h1, h2, h3⟩ := mem_hyperbola.mp hx
  exact mem_hyperbola.mpr ⟨h1, h2, h3.trans h⟩

/-- The hyperbola is symmetric in its two coordinates. -/
theorem sum_hyperbola_swap {A : Type*} [AddCommMonoid A] (N : ℕ) (F : ℕ → ℕ → A) :
    ∑ ab ∈ hyperbola N, F ab.1 ab.2 = ∑ ab ∈ hyperbola N, F ab.2 ab.1 := by
  apply Finset.sum_nbij' (fun ab : ℕ × ℕ => (ab.2, ab.1)) (fun ab : ℕ × ℕ => (ab.2, ab.1))
  · rintro ⟨a, b⟩ hab
    obtain ⟨ha, hb, hp⟩ := mem_hyperbola.mp hab
    exact mem_hyperbola.mpr ⟨hb, ha, by simpa [mul_comm] using hp⟩
  · rintro ⟨a, b⟩ hab
    obtain ⟨ha, hb, hp⟩ := mem_hyperbola.mp hab
    exact mem_hyperbola.mpr ⟨hb, ha, by simpa [mul_comm] using hp⟩
  · intro ab hab
    rfl
  · intro ab hab
    rfl
  · intro ab hab
    rfl

/-! ### The two basic re-indexings -/

/-- The divisor-antidiagonal fibers partition the positive hyperbola exactly.
The summand may also depend on the product index `n`.  Upstream statement and proof
(`B12SecondaryVaughanMixed.lean`, line 1909).  `GoldbachCircleToolkit.sum_Ico_divisorsAntidiagonal_tail`
groups the pairs of each fiber with a lower cutoff on the first coordinate by their second
coordinate; here every pair of every fiber up to `N` is used, and the index set is the
hyperbola. -/
theorem sum_divisor_fibers {A : Type*} [AddCommMonoid A]
    (N : ℕ) (F : ℕ → ℕ → ℕ → A) :
    (∑ n ∈ Finset.Icc 1 N, ∑ ab ∈ n.divisorsAntidiagonal, F n ab.1 ab.2) =
      ∑ ab ∈ hyperbola N, F (ab.1 * ab.2) ab.1 ab.2 := by
  rw [Finset.sum_sigma']
  apply Finset.sum_nbij'
    (fun x : Sigma (fun _n : ℕ => ℕ × ℕ) => x.2)
    (fun ab : ℕ × ℕ => (⟨ab.1 * ab.2, ab⟩ : Sigma (fun _n : ℕ => ℕ × ℕ)))
  · rintro ⟨n, a, b⟩ hx
    obtain ⟨hn, hab⟩ := Finset.mem_sigma.mp hx
    obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
    obtain ⟨hprod, hn0⟩ := Nat.mem_divisorsAntidiagonal.mp hab
    apply mem_hyperbola.mpr
    change a * b = n at hprod
    change n ≠ 0 at hn0
    have hab0 : a * b ≠ 0 := by rw [hprod]; exact hn0
    exact ⟨Nat.pos_of_ne_zero (left_ne_zero_of_mul hab0),
      Nat.pos_of_ne_zero (right_ne_zero_of_mul hab0), by rw [hprod]; exact hnN⟩
  · rintro ⟨a, b⟩ hab
    obtain ⟨ha, hb, hp⟩ := mem_hyperbola.mp hab
    apply Finset.mem_sigma.mpr
    constructor
    · exact Finset.mem_Icc.mpr ⟨Nat.mul_pos ha hb, hp⟩
    · exact Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, Nat.ne_of_gt (Nat.mul_pos ha hb)⟩
  · rintro ⟨n, a, b⟩ hx
    have hprod := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp hx).2).1
    change (⟨a * b, (a, b)⟩ : Sigma (fun _n : ℕ => ℕ × ℕ)) = ⟨n, (a, b)⟩
    rw [hprod]
  · intro ab hab
    rfl
  · rintro ⟨n, a, b⟩ hx
    have hprod := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp hx).2).1
    change F n a b = F (a * b) a b
    rw [hprod]

/-- The hyperbola sum as ordinary nested integer intervals. The inner endpoint
is the natural-number quotient `N / a`; the outer interval excludes zero.
Upstream statement and proof (`B12SecondaryVaughanMixed.lean`, line 1946). -/
theorem sum_hyperbola_eq_nested {A : Type*} [AddCommMonoid A]
    (N : ℕ) (F : ℕ → ℕ → A) :
    (∑ ab ∈ hyperbola N, F ab.1 ab.2) =
      ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N / a), F a b := by
  rw [Finset.sum_sigma']
  apply Finset.sum_nbij'
    (fun ab : ℕ × ℕ => (⟨ab.1, ab.2⟩ : Sigma (fun _a : ℕ => ℕ)))
    (fun x : Sigma (fun _a : ℕ => ℕ) => (x.1, x.2))
  · rintro ⟨a, b⟩ hab
    obtain ⟨ha, hb, hp⟩ := mem_hyperbola.mp hab
    apply Finset.mem_sigma.mpr
    constructor
    · exact Finset.mem_Icc.mpr ⟨ha,
        (Nat.le_mul_of_pos_right a (by omega : 0 < b)).trans hp⟩
    · apply Finset.mem_Icc.mpr
      exact ⟨hb, (Nat.le_div_iff_mul_le (by omega : 0 < a)).mpr (by simpa [mul_comm] using hp)⟩
  · rintro ⟨a, b⟩ hx
    obtain ⟨ha, hb⟩ := Finset.mem_sigma.mp hx
    obtain ⟨ha1, haN⟩ := Finset.mem_Icc.mp ha
    obtain ⟨hb1, hbN⟩ := Finset.mem_Icc.mp hb
    change 1 ≤ a at ha1
    change 1 ≤ b at hb1
    change b ≤ N / a at hbN
    apply mem_hyperbola.mpr
    refine ⟨ha1, hb1, ?_⟩
    have hp := (Nat.le_div_iff_mul_le (by omega : 0 < a)).mp hbN
    simpa [mul_comm] using hp
  · intro ab hab
    rfl
  · intro x hx
    rfl
  · intro ab hab
    rfl

/-- The fiber sum as nested intervals, in one step.  Upstream states this for complex `F`
(`OaiDickmanCharacterDistanceDivergence/PrimeGaps/VaughanIdentity.lean`, line 313) with its
own bijection; the statement here is the same for any commutative additive monoid and the
proof composes `sum_divisor_fibers` with `sum_hyperbola_eq_nested`.  This is an exact identity
between two sums over the same pairs; `GoldbachCircleToolkit.sum_Ico_divisorsAntidiagonal_tail`
is the complementary-divisor re-indexing with a cutoff on the first coordinate. -/
theorem sum_divisorsAntidiagonal_hyperbola {A : Type*} [AddCommMonoid A] (X : ℕ) (F : ℕ → ℕ → A) :
    (∑ n ∈ Finset.Icc 1 X, ∑ p ∈ n.divisorsAntidiagonal, F p.1 p.2) =
      ∑ d ∈ Finset.Icc 1 X, ∑ m ∈ Finset.Icc 1 (X / d), F d m := by
  exact (sum_divisor_fibers X (fun _ a b => F a b)).trans (sum_hyperbola_eq_nested X F)

/-- The divisors of the integers up to the cutoff, as nested intervals.
Upstream statement (`Goldbach/B13BilateralVaughanReduction.lean`, line 6034); the proof here
is `sum_divisorsAntidiagonal_hyperbola` under Mathlib's `Nat.sum_divisorsAntidiagonal`, not
upstream's. -/
theorem finite_divisor_hyperbola {R : Type*} [AddCommMonoid R] (limit : ℕ)
    (term : ℕ → ℕ → R) :
    (∑ m ∈ Finset.Icc 1 limit, ∑ a ∈ m.divisors, term a (m / a)) =
      ∑ a ∈ Finset.Icc 1 limit, ∑ b ∈ Finset.Icc 1 (limit / a), term a b := by
  calc
    (∑ m ∈ Finset.Icc 1 limit, ∑ a ∈ m.divisors, term a (m / a))
        = ∑ m ∈ Finset.Icc 1 limit, ∑ ab ∈ m.divisorsAntidiagonal, term ab.1 ab.2 := by
      apply sum_congr rfl
      intro m _
      simp only [Nat.sum_divisorsAntidiagonal]
    _ = _ := sum_divisorsAntidiagonal_hyperbola limit (fun a b => term a b)

/-- The nested hyperbola sums are symmetric in the two coordinates.
Upstream statement (`TwinPrimes/LiouvilleShiftTwoMoments.lean`, line 4569); the proof here
goes through the hyperbola. -/
theorem finite_hyperbola_comm {R : Type*} [AddCommMonoid R] (n : ℕ) (f : ℕ → ℕ → R) :
    (∑ a ∈ Icc 1 n, ∑ p ∈ Icc 1 (n / a), f a p) =
      (∑ p ∈ Icc 1 n, ∑ a ∈ Icc 1 (n / p), f a p) := by
  calc
    (∑ a ∈ Icc 1 n, ∑ p ∈ Icc 1 (n / a), f a p) = ∑ ab ∈ hyperbola n, f ab.1 ab.2 :=
      (sum_hyperbola_eq_nested n f).symm
    _ = ∑ ab ∈ hyperbola n, f ab.2 ab.1 := sum_hyperbola_swap n f
    _ = ∑ p ∈ Icc 1 n, ∑ a ∈ Icc 1 (n / p), f a p := sum_hyperbola_eq_nested n (fun a b => f b a)

/-! ### Truncated convolutions -/

/-- A weighted truncated Dirichlet convolution as a hyperbola sum, over any semiring.
New; the real-coefficient specialisations below are upstream's. -/
theorem sum_convolution_hyperbola {R : Type*} [Semiring R] (N : ℕ)
    (f g : ArithmeticFunction R) (w : ℕ → R) :
    (∑ n ∈ Finset.Icc 1 N, (f * g) n * w n) =
      ∑ ab ∈ hyperbola N, f ab.1 * g ab.2 * w (ab.1 * ab.2) := by
  simp_rw [ArithmeticFunction.mul_apply, Finset.sum_mul]
  exact sum_divisor_fibers N (fun n a b => f a * g b * w n)

/-- The nested-interval form of `sum_convolution_hyperbola`.  New. -/
theorem sum_convolution_eq_nested {R : Type*} [Semiring R] (N : ℕ)
    (f g : ArithmeticFunction R) (w : ℕ → R) :
    (∑ n ∈ Finset.Icc 1 N, (f * g) n * w n) =
      ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N / a), f a * g b * w (a * b) := by
  rw [sum_convolution_hyperbola N f g w]
  exact sum_hyperbola_eq_nested N (fun a b => f a * g b * w (a * b))

/-- Real arithmetic coefficients with complex weights, the combination used
for the von-Mangoldt exponential sum.  Upstream statement and proof
(`BeaumontCentralGapDensity.lean`, line 5931). -/
theorem sum_real_convolution_hyperbola
    (N : ℕ) (f g : ArithmeticFunction ℝ) (w : ℕ → ℂ) :
    (∑ n ∈ Finset.Icc 1 N, ((f * g) n : ℂ) * w n) =
      ∑ ab ∈ hyperbola N, ((f ab.1 * g ab.2 : ℝ) : ℂ) * w (ab.1 * ab.2) := by
  simp_rw [ArithmeticFunction.mul_apply, Complex.ofReal_sum, Finset.sum_mul]
  exact sum_divisor_fibers N (fun n a b => ((f a * g b : ℝ) : ℂ) * w n)

/-- The traditional nested-interval form of the finite convolution identity.
Upstream statement and proof (`BeaumontCentralGapDensity.lean`, line 5939). -/
theorem sum_real_convolution_eq_nested
    (N : ℕ) (f g : ArithmeticFunction ℝ) (w : ℕ → ℂ) :
    (∑ n ∈ Finset.Icc 1 N, ((f * g) n : ℂ) * w n) =
      ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N / a),
        ((f a * g b : ℝ) : ℂ) * w (a * b) := by
  rw [sum_real_convolution_hyperbola]
  exact sum_hyperbola_eq_nested (A := ℂ) N
    (fun a b => ((f a * g b : ℝ) : ℂ) * w (a * b))

/-- Restricting the hyperbola to two half-open windows is the same as filtering the product of
the windows.  Upstream statement and proof (`BeaumontCentralGapDensity.lean`, line 6511, under
the comment `Upstream module OAI.NumberTheory.EgyptianFractions.VaughanDyadicDecomposition`). -/
theorem long_hyperbola_eq_filtered_product (N U V : ℕ) :
    (hyperbola N).filter (fun d => U < d.1 ∧ V < d.2) =
      (Finset.Ioc U N ×ˢ Finset.Ioc V N).filter (fun d => d.1 * d.2 ≤ N) := by
  ext d
  rcases d with ⟨a, b⟩
  simp only [mem_filter, mem_hyperbola, mem_product, mem_Ioc]
  constructor
  · rintro ⟨⟨ha, hb, hp⟩, hU, hV⟩
    exact ⟨⟨⟨hU, (Nat.le_mul_of_pos_right a hb).trans hp⟩,
      ⟨hV, (Nat.le_mul_of_pos_left b ha).trans hp⟩⟩, hp⟩
  · rintro ⟨⟨⟨hU, ha⟩, ⟨hV, hb⟩⟩, hp⟩
    exact ⟨⟨by omega, by omega, hp⟩, hU, hV⟩

/-! ### The truncated harmonic convolution -/

/-- A nonnegative weight summed over all divisor fibers below `N` is at most its sum over the
whole square.  Upstream states this as a private lemma with the same proof
(`Erdos/EpsMrtMajorArc/P001.lean`, line 59). -/
theorem sum_divisorsAntidiagonal_le_rectangle (N : ℕ)
    (F : ℕ × ℕ → ℝ) (hF : ∀ x, 0 ≤ F x) :
    (∑ n ∈ Icc 1 N, ∑ x ∈ n.divisorsAntidiagonal, F x) ≤
      ∑ x ∈ Icc 1 N ×ˢ Icc 1 N, F x := by
  have hdisj : Set.PairwiseDisjoint (Icc 1 N : Finset ℕ)
      Nat.divisorsAntidiagonal := by
    intro n hn m hm hnm
    apply disjoint_left.mpr
    intro x hxn hxm
    exact hnm ((Nat.mem_divisorsAntidiagonal.mp hxn).1.symm.trans
      (Nat.mem_divisorsAntidiagonal.mp hxm).1)
  rw [← sum_biUnion hdisj]
  apply sum_le_sum_of_subset_of_nonneg
  · intro x hx
    obtain ⟨n, hn, hxn⟩ := mem_biUnion.mp hx
    obtain ⟨hprod, hn0⟩ := Nat.mem_divisorsAntidiagonal.mp hxn
    have ha : 0 < x.1 := by
      by_contra h
      have : x.1 = 0 := by omega
      simp [this] at hprod
      omega
    have hb : 0 < x.2 := by
      by_contra h
      have : x.2 = 0 := by omega
      simp [this] at hprod
      omega
    have haN : x.1 ≤ N := (Nat.le_of_dvd (by omega : 0 < n)
      ⟨x.2, hprod.symm⟩).trans (mem_Icc.mp hn).2
    have hbN : x.2 ≤ N := (Nat.le_of_dvd (by omega : 0 < n)
      ⟨x.1, by simpa [Nat.mul_comm] using hprod.symm⟩).trans (mem_Icc.mp hn).2
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨ha, haN⟩, mem_Icc.mpr ⟨hb, hbN⟩⟩
  · intro x hx hxnot
    exact hF x

/-- The truncated harmonic convolution of two natural-valued arithmetic functions is at most
the product of the two truncated harmonic sums.  Upstream statement and proof
(`Erdos/EpsMrtMajorArc/P001.lean`, line 93).  For `f = g = ArithmeticFunction.zeta` the two
factor sums are the harmonic number `H_N`, which `GoldbachCircleToolkit.harmonic_sum_le_one_add_log`
bounds by `1 + log N`. -/
theorem harmonic_convolution_le (f g : ArithmeticFunction ℕ) (N : ℕ) :
    (∑ n ∈ Icc 1 N, ((f * g) n : ℝ) / n) ≤
      (∑ a ∈ Icc 1 N, (f a : ℝ) / a) *
      (∑ b ∈ Icc 1 N, (g b : ℝ) / b) := by
  calc
    _ = ∑ n ∈ Icc 1 N, ∑ x ∈ n.divisorsAntidiagonal,
        ((f x.1 : ℝ) / x.1) * ((g x.2 : ℝ) / x.2) := by
      apply sum_congr rfl
      intro n hn
      rw [ArithmeticFunction.mul_apply, Nat.cast_sum, sum_div]
      apply sum_congr rfl
      intro x hx
      have hp := (Nat.mem_divisorsAntidiagonal.mp hx).1
      rw [Nat.cast_mul, ← hp, Nat.cast_mul]
      ring
    _ ≤ ∑ x ∈ Icc 1 N ×ˢ Icc 1 N,
        ((f x.1 : ℝ) / x.1) * ((g x.2 : ℝ) / x.2) :=
      sum_divisorsAntidiagonal_le_rectangle N _ (by intro x; positivity)
    _ = _ := by rw [sum_product, sum_mul_sum]

/-! ### The Dirichlet hyperbola method -/

/-- The part of the hyperbola with first coordinate at most `u`, as a nested sum.  New. -/
theorem sum_hyperbola_fst_le {A : Type*} [AddCommMonoid A] (N u : ℕ) (F : ℕ → ℕ → A) :
    ∑ p ∈ (hyperbola N).filter (fun p => p.1 ≤ u), F p.1 p.2 =
      ∑ a ∈ Icc 1 u, ∑ b ∈ Icc 1 (N / a), F a b := by
  have hsigma :
      ∑ a ∈ Icc 1 u, ∑ b ∈ Icc 1 (N / a), F a b =
        ∑ p ∈ (Icc 1 u).sigma (fun d => Icc 1 (N / d)), F p.1 p.2 :=
    Finset.sum_sigma' _ _ _
  rw [hsigma]
  symm
  refine Finset.sum_bij (fun p _ => (p.1, p.2)) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨d, m⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
    have hmul : d * m ≤ N := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hp.1.1).mp hp.2.2
    exact Finset.mem_filter.mpr ⟨mem_hyperbola.mpr ⟨hp.1.1, hp.2.1, hmul⟩, hp.1.2⟩
  · rintro ⟨d₁, m₁⟩ _ ⟨d₂, m₂⟩ _ h
    cases h
    rfl
  · rintro ⟨d, m⟩ hp
    simp only [Finset.mem_filter, mem_hyperbola] at hp
    refine ⟨⟨d, m⟩, ?_, rfl⟩
    simp only [Finset.mem_sigma, Finset.mem_Icc]
    exact ⟨⟨hp.1.1, hp.2⟩,
      ⟨hp.1.2.1, (Nat.le_div_iff_mul_le hp.1.1).mpr (by simpa [mul_comm] using hp.1.2.2)⟩⟩

/-- The part of the hyperbola with second coordinate at most `v`, as a nested sum with the
second coordinate outside.  New. -/
theorem sum_hyperbola_snd_le {A : Type*} [AddCommMonoid A] (N v : ℕ) (F : ℕ → ℕ → A) :
    ∑ p ∈ (hyperbola N).filter (fun p => p.2 ≤ v), F p.1 p.2 =
      ∑ b ∈ Icc 1 v, ∑ a ∈ Icc 1 (N / b), F a b := by
  calc
    ∑ p ∈ (hyperbola N).filter (fun p => p.2 ≤ v), F p.1 p.2
        = ∑ p ∈ (hyperbola N).filter (fun p => p.1 ≤ v), F p.2 p.1 := by
      apply Finset.sum_nbij' (fun p : ℕ × ℕ => (p.2, p.1)) (fun p : ℕ × ℕ => (p.2, p.1))
      · intro p hp
        obtain ⟨hmem, hle⟩ := Finset.mem_filter.mp hp
        obtain ⟨h1, h2, h3⟩ := mem_hyperbola.mp hmem
        exact Finset.mem_filter.mpr ⟨mem_hyperbola.mpr ⟨h2, h1, by simpa [mul_comm] using h3⟩, hle⟩
      · intro p hp
        obtain ⟨hmem, hle⟩ := Finset.mem_filter.mp hp
        obtain ⟨h1, h2, h3⟩ := mem_hyperbola.mp hmem
        exact Finset.mem_filter.mpr ⟨mem_hyperbola.mpr ⟨h2, h1, by simpa [mul_comm] using h3⟩, hle⟩
      · intro p hp
        rfl
      · intro p hp
        rfl
      · intro p hp
        rfl
    _ = ∑ b ∈ Icc 1 v, ∑ a ∈ Icc 1 (N / b), F a b := sum_hyperbola_fst_le N v (fun b a => F a b)

/-- Dirichlet's hyperbola method in additive form: when `u * v ≤ N < (u + 1) * (v + 1)`, the strip
`a ≤ u` and the strip `b ≤ v` cover the hyperbola and meet in the rectangle.  Upstream statement
(`Goldbach/Ingham1926FourthMomentRiemannZeta/DivisorProblemsDirichletHyperbola.lean`, line 129);
the proof here cuts `hyperbola N` into the two strips instead of repeating the bijection. -/
theorem sum_Icc_convolution_add_rectangle {R : Type*} [Semiring R] (f g : ℕ → R)
    {u v N : ℕ} (huv : u * v ≤ N) (hN : N < (u + 1) * (v + 1)) :
    (∑ n ∈ Finset.Icc 1 N, LSeries.convolution f g n) +
        (∑ d ∈ Finset.Icc 1 u, f d) * (∑ m ∈ Finset.Icc 1 v, g m) =
      (∑ d ∈ Finset.Icc 1 u, f d * ∑ m ∈ Finset.Icc 1 (N / d), g m) +
        (∑ m ∈ Finset.Icc 1 v, (∑ d ∈ Finset.Icc 1 (N / m), f d) * g m) := by
  have hconv : (∑ n ∈ Finset.Icc 1 N, LSeries.convolution f g n) =
      ∑ p ∈ hyperbola N, f p.1 * g p.2 := by
    simp_rw [LSeries.convolution_def]
    exact sum_divisor_fibers N (fun _ a b => f a * g b)
  have hAB : ((hyperbola N).filter (fun p => p.1 ≤ u) ∪ (hyperbola N).filter (fun p => p.2 ≤ v)) =
      hyperbola N := by
    ext ⟨d, m⟩
    simp only [mem_union, mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;>
        exact h
    · rintro h
      by_cases hdu : d ≤ u
      · exact Or.inl ⟨h, hdu⟩
      · right
        refine ⟨h, ?_⟩
        by_contra! hmv
        have hd1 : u + 1 ≤ d := Nat.lt_of_not_ge hdu
        have hm1 : v + 1 ≤ m := hmv
        have hmul : (u + 1) * (v + 1) ≤ d * m := Nat.mul_le_mul hd1 hm1
        obtain ⟨_, _, hdm⟩ := mem_hyperbola.mp h
        omega
  have hAinterB : ((hyperbola N).filter (fun p => p.1 ≤ u) ∩ (hyperbola N).filter (fun p => p.2 ≤ v)) =
      Icc 1 u ×ˢ Icc 1 v := by
    ext ⟨d, m⟩
    simp only [mem_inter, mem_filter, mem_product]
    constructor
    · rintro ⟨⟨hmem1, hdu⟩, ⟨hmem2, hmv⟩⟩
      obtain ⟨hd, hm, _⟩ := mem_hyperbola.mp hmem1
      exact ⟨Finset.mem_Icc.mpr ⟨hd, hdu⟩, Finset.mem_Icc.mpr ⟨hm, hmv⟩⟩
    · rintro ⟨hd, hm⟩
      obtain ⟨hd1, hdu⟩ := Finset.mem_Icc.mp hd
      obtain ⟨hm1, hmv⟩ := Finset.mem_Icc.mp hm
      have hdm : d * m ≤ N := (Nat.mul_le_mul hdu hmv).trans huv
      exact ⟨⟨mem_hyperbola.mpr ⟨hd1, hm1, hdm⟩, hdu⟩,
        ⟨mem_hyperbola.mpr ⟨hd1, hm1, hdm⟩, hmv⟩⟩
  have hUI := Finset.sum_union_inter (s₁ := (hyperbola N).filter (fun p => p.1 ≤ u))
    (s₂ := (hyperbola N).filter (fun p => p.2 ≤ v)) (f := fun p : ℕ × ℕ => f p.1 * g p.2)
  rw [hAB, hAinterB, ← hconv] at hUI
  have hsumA : ∑ p ∈ (hyperbola N).filter (fun p => p.1 ≤ u), f p.1 * g p.2 =
      ∑ d ∈ Finset.Icc 1 u, f d * ∑ m ∈ Finset.Icc 1 (N / d), g m := by
    rw [sum_hyperbola_fst_le N u (fun a b => f a * g b)]
    exact Finset.sum_congr rfl fun d _ => (Finset.mul_sum _ _ _).symm
  have hsumB : ∑ p ∈ (hyperbola N).filter (fun p => p.2 ≤ v), f p.1 * g p.2 =
      ∑ m ∈ Finset.Icc 1 v, (∑ d ∈ Finset.Icc 1 (N / m), f d) * g m := by
    rw [sum_hyperbola_snd_le N v (fun a b => f a * g b)]
    exact Finset.sum_congr rfl fun m _ => (Finset.sum_mul _ _ _).symm
  have hsumInter : ∑ p ∈ Icc 1 u ×ˢ Icc 1 v, f p.1 * g p.2 =
      (∑ d ∈ Finset.Icc 1 u, f d) * (∑ m ∈ Finset.Icc 1 v, g m) := by
    rw [Finset.sum_product, Finset.sum_mul_sum]
  simpa only [hsumA, hsumB, hsumInter] using hUI

/-- Dirichlet's hyperbola method over a ring.  Upstream statement and proof
(`DivisorProblemsDirichletHyperbola.lean`, line 228). -/
theorem sum_Icc_convolution_hyperbola_ring {R : Type*} [Ring R] (f g : ℕ → R)
    {u v N : ℕ} (huv : u * v ≤ N) (hN : N < (u + 1) * (v + 1)) :
    ∑ n ∈ Finset.Icc 1 N, LSeries.convolution f g n =
      (∑ d ∈ Finset.Icc 1 u, f d * ∑ m ∈ Finset.Icc 1 (N / d), g m) +
        (∑ m ∈ Finset.Icc 1 v, (∑ d ∈ Finset.Icc 1 (N / m), f d) * g m) -
          (∑ d ∈ Finset.Icc 1 u, f d) * (∑ m ∈ Finset.Icc 1 v, g m) :=
  eq_sub_of_add_eq (sum_Icc_convolution_add_rectangle f g huv hN)

/-- Dirichlet's hyperbola method over a commutative ring.  Upstream statement and proof
(`DivisorProblemsDirichletHyperbola.lean`, line 236). -/
theorem sum_Icc_convolution_hyperbola {R : Type*} [CommRing R] (f g : ℕ → R)
    {u v N : ℕ} (huv : u * v ≤ N) (hN : N < (u + 1) * (v + 1)) :
    ∑ n ∈ Finset.Icc 1 N, LSeries.convolution f g n =
      (∑ d ∈ Finset.Icc 1 u, f d * ∑ m ∈ Finset.Icc 1 (N / d), g m) +
        (∑ m ∈ Finset.Icc 1 v, g m * ∑ d ∈ Finset.Icc 1 (N / m), f d) -
          (∑ d ∈ Finset.Icc 1 u, f d) * (∑ m ∈ Finset.Icc 1 v, g m) := by
  have h := sum_Icc_convolution_hyperbola_ring f g huv hN
  simpa only [mul_comm (g _)] using h

/-- The classical divisor identity: the sum of `d(n)` over `n ≤ N`, plus the square of
`N.sqrt`, is twice `∑_{d ≤ √N} N / d`.
Upstream statement and proof (`DivisorProblemsDirichletHyperbola.lean`, line 320).
`GoldbachCircleToolkit.IntervalMultiplicativeEnergy.sum_card_divisors_eq` is the other form of
the same identity, `∑_{n ≤ N} d(n) = ∑_{d ≤ N} N / d`, which is `sum_divisor_fibers` and
`sum_hyperbola_eq_nested` for the constant weight one. -/
theorem sum_card_divisors_add_sqrt_sq (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, n.divisors.card) + N.sqrt ^ 2 =
      2 * ∑ d ∈ Finset.Icc 1 N.sqrt, N / d := by
  have hconv (n : ℕ) :
      ((LSeries.convolution (fun _ => (1 : ℕ)) (fun _ => (1 : ℕ)))) n = n.divisors.card := by
    rw [LSeries.convolution_def]
    change (∑ _p ∈ n.divisorsAntidiagonal, 1 * 1) = n.divisors.card
    rw [← Nat.map_div_right_divisors]
    simp
  simpa [hconv, two_mul, sq] using
    sum_Icc_convolution_add_rectangle (fun _ => (1 : ℕ)) (fun _ => (1 : ℕ))
      (Nat.sqrt_le N) (Nat.lt_succ_sqrt N)

end GoldbachCircleToolkit.DivisorHyperbola
