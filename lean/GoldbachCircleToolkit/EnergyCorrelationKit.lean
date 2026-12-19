import GoldbachCircleToolkit.CrossSchurKit
import Mathlib

/-!
# Energy--correlation identities and the interval van der Corput inequality

Exact identities and estimates for the energy of a weighted bilinear sum over two finite
index sets, and the van der Corput inequality for a sequence supported on an integer interval.

The expansion of the energy `∑_m ‖∑_n b_n z(m,n)‖²` into the correlations
`∑_{n,k} b_n conj(b_k) ∑_m z(m,n) conj(z(m,k))` is on `main` as
`GoldbachCircleToolkit.LargeSieveDispersion.bilinear_dispersion_energy_eq`; the same identity is a
private lemma here (read the other way round, with `conj` for `star`) and is not published a
second time.

1. `energy_le_correlations`: the energy is at most the correlation double sum with each
   correlation replaced by its norm.
2. `correlation_norm_symm`: the norm of a correlation is symmetric in its two indices.
3. `norm_bilinear_sq_le`: Type-II Cauchy--Schwarz, `‖∑_m a_m ∑_n b_n z(m,n)‖²` is at most
   `∑‖a‖²` times the absolute correlation double sum of item 1.
4. `symmetric_weighted_sum_le`: for a nonnegative symmetric real kernel `K`,
   `∑_{n,k} f_n f_k K(n,k) ≤ ∑_n f_n² ∑_k K(n,k)`; the coefficients need not be nonnegative.
5. `sum_shift_supported`: shifting the index of a sequence supported on `Icc 1 N` by at most `H`
   does not change its sum over `Icc (1 - H) N`.
6. `averaged_columns_correlation_bound`: a common column sum `S`, a diagonal bound `D` and an
   off-diagonal correlation bound `E` give `(T.card)² ‖S‖² ≤ U.card · (T.card · D + T.card ·
   (T.card - 1) · E)`.
7. `interval_correlation_neg`: the correlation of a sequence supported on `Icc 1 N` at `-h` is
   the conjugate of the correlation at `h`.
8. `van_der_corput_interval_exact`, `van_der_corput_interval`,
   `van_der_corput_interval_normalized`: the van der Corput inequality on `Icc 1 N` for a
   sequence of coefficients of norm at most one, in the exact, simplified and normalized form.

The bound `‖∑ f‖² ≤ card · ∑‖f‖²` that the interval proofs use is on main as
`GoldbachCircleToolkit.SignedFoldedLagsKit.SparseRows.sq_norm_sum_le_card_mul_sum_sq_norm`,
over any seminormed additive commutative group; it is not restated here.

Attribution. The energy items (items 1 to 4 and the private energy identity) are adapted from
the repository CGandGameEngineLearner/goldbach-proofs,
commit 1e0dc60e, Apache-2.0, file lean/Conjectures/Goldbach/BeaumontAlternateNormalShift.lean
(and verbatim in lean/Conjectures/Goldbach/BeaumontCentralGapDensity.lean), namespace
OAI.Problem337.VaughanBilinear, which carries the comment: Upstream module
OAI.NumberTheory.EgyptianFractions.VaughanBilinear. Items 5 to 8 are adapted from
lean/Conjectures/EmberEdisonNumberTheory/OaiDickmanCharacterDistanceDivergence/EgyptianFractions/VanDerCorput.lean
of the same repository, namespace OAI.Problem337, whose header reads:
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EgyptianFractions/VanDerCorput.lean
Apache License 2.0.
The file of the energy items opens with: Adapted from the Apache-2.0 proof of BeaumontCentralGapDensity,
and its first section comment says: The general finite estimates below are from DFQDZZ,
goldbach-proofs PR 316, revision e4ab24712555ae8c2c926adf19d368a9fb392c35 (Apache-2.0).
Statements and proofs are those of upstream. Changes: the namespace and this header; `conj` for
`starRingEnd ℂ`; item 4 is deduced from `GoldbachCircleToolkit.CrossSchurKit.cross_nonneg`
(the case of a second weight equal to one) rather than by repeating the symmetrisation; the
energy identity is private, since `main` has it as `bilinear_dispersion_energy_eq`; the
second-moment identity that upstream takes from another module is a private lemma here, deduced
from the energy identity; unused hypothesis names.

Related results in this toolkit. `GoldbachCircleToolkit.LargeSieveDispersion.bilinear_dispersion_bound`
is item 3 with the correlation double sum kept as a real part, before the triangle inequality
of item 1; item 3 follows from it by pushing the real part through the sums and bounding each
term by its norm.
`GoldbachCircleToolkit.LargeValuesRankinSieve.halasz_montgomery_duality_sq`
is item 3 with the roles of the two index sets exchanged (the weights and the correlation
carried by the same index set). `GoldbachCircleToolkit.uncentered_crossModulus_cauchy_schwarz`
is item 3 over index sets of naturals with the correlation double sum kept as a real part.
`GoldbachCircleToolkit.SwappedSquareAndCRT3.swapped_square_factorization` is the energy identity
for a rank-one phase-difference kernel. `GoldbachCircleToolkit.CrossSchurKit.cross_gram` and
`cross_pairing` bound the energy and the pairing under an entrywise bound on the Gram matrix,
where items 1 and 3 keep the correlations themselves. `GoldbachCircleToolkit.CrossSchurKit.cross_nonneg`
is item 4 with a second weight, and `GoldbachCircleToolkit.TwistedFiberShiftsKit.TripleBoxCorrelation.quadratic_le_of_symmetric_row_cap`
is item 4 with one common cap on every row sum instead of the row sums themselves.
-/

open scoped BigOperators ComplexConjugate

namespace GoldbachCircleToolkit.EnergyCorrelation

section Energy

variable {α β : Type*}

/-- The exact correlation expansion of a weighted finite bilinear energy:
`∑_m ‖∑_n b_n z(m,n)‖²` equals `∑_{n,k} b_n conj(b_k) ∑_m z(m,n) conj(z(m,k))`.
No distinctness or unit-modulus assumption on the kernel is needed.
Private: `GoldbachCircleToolkit.LargeSieveDispersion.bilinear_dispersion_energy_eq` is this
identity read the other way round, with `star` for `conj`, so it is not published a second time.
`GoldbachCircleToolkit.SwappedSquareAndCRT3.swapped_square_factorization` is this identity for
a kernel `e (θ j a - θ j' a)` built from a phase, where the correlations factor once more into
squared norms; `GoldbachCircleToolkit.CrossSchurKit.cross_gram` uses this expansion
(there a private lemma) to bound the energy by an entrywise Gram majorant. -/
private theorem energy_identity (s : Finset α) (t : Finset β) (b : β → ℂ) (z : α → β → ℂ) :
    ((∑ m ∈ s, ‖∑ n ∈ t, b n * z m n‖ ^ 2 : ℝ) : ℂ) =
      ∑ n ∈ t, ∑ k ∈ t, b n * conj (b k) * ∑ m ∈ s, z m n * conj (z m k) := by
  classical
  have hpoint (m : α) :
      (‖∑ n ∈ t, b n * z m n‖ ^ 2 : ℂ) =
        ∑ n ∈ t, ∑ k ∈ t, b n * conj (b k) * (z m n * conj (z m k)) := by
    rw [← Complex.mul_conj']
    simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro n _
    apply Finset.sum_congr rfl
    intro k _
    ring
  push_cast
  simp_rw [hpoint]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum]

/-- Bounding a bilinear energy by absolute correlations retains the arithmetic cancellation
in the first variable. -/
theorem energy_le_correlations (s : Finset α) (t : Finset β) (b : β → ℂ) (z : α → β → ℂ) :
    (∑ m ∈ s, ‖∑ n ∈ t, b n * z m n‖ ^ 2) ≤
      ∑ n ∈ t, ∑ k ∈ t, ‖b n‖ * ‖b k‖ * ‖∑ m ∈ s, z m n * conj (z m k)‖ := by
  have h := congrArg Complex.re (energy_identity s t b z)
  simp only [Complex.ofReal_re, Complex.re_sum] at h
  rw [h]
  apply Finset.sum_le_sum
  intro n _
  apply Finset.sum_le_sum
  intro k _
  calc
    _ ≤ ‖b n * conj (b k) * ∑ m ∈ s, z m n * conj (z m k)‖ := Complex.re_le_norm _
    _ = _ := by simp only [norm_mul, Complex.norm_conj]

/-- Reversing a correlation conjugates it, hence preserves its norm. -/
theorem correlation_norm_symm (s : Finset α) (z : α → β → ℂ) (n k : β) :
    ‖∑ m ∈ s, z m n * conj (z m k)‖ = ‖∑ m ∈ s, z m k * conj (z m n)‖ := by
  have hc : (∑ m ∈ s, z m n * conj (z m k)) = conj (∑ m ∈ s, z m k * conj (z m n)) := by
    simp only [map_sum, map_mul, starRingEnd_self_apply]
    apply Finset.sum_congr rfl
    intro m _
    ring
  rw [hc, Complex.norm_conj]

/-- Finite Type-II Cauchy--Schwarz, with the full correlation sum explicit.
This is an unconditional algebraic bound, not a minor-arc hypothesis.
`GoldbachCircleToolkit.LargeSieveDispersion.bilinear_dispersion_bound` is the same inequality
with the correlation double sum kept as a real part; this statement follows from it by pushing
the real part through the sums and bounding each term by its norm, which is the form upstream
uses. `GoldbachCircleToolkit.uncentered_crossModulus_cauchy_schwarz` is that real-part form for
index sets of naturals.
`GoldbachCircleToolkit.LargeValuesRankinSieve.halasz_montgomery_duality_sq` is the same
inequality with the two index sets exchanged: there the weights `c` and the correlation
`∑_n φ(r,n) conj(φ(s,n))` are both carried by `R`, here the weights `b` and the correlation
`∑_m z(m,n) conj(z(m,k))` are both carried by `t`. -/
theorem norm_bilinear_sq_le (s : Finset α) (t : Finset β) (a : α → ℂ) (b : β → ℂ)
    (z : α → β → ℂ) :
    ‖∑ m ∈ s, a m * ∑ n ∈ t, b n * z m n‖ ^ 2 ≤
      (∑ m ∈ s, ‖a m‖ ^ 2) *
        (∑ n ∈ t, ∑ k ∈ t, ‖b n‖ * ‖b k‖ * ‖∑ m ∈ s, z m n * conj (z m k)‖) := by
  calc
    _ ≤ (∑ m ∈ s, ‖a m‖ * ‖∑ n ∈ t, b n * z m n‖) ^ 2 := by
      apply pow_le_pow_left₀ (norm_nonneg _)
      simpa only [norm_mul] using norm_sum_le s (fun m => a m * ∑ n ∈ t, b n * z m n)
    _ ≤ (∑ m ∈ s, ‖a m‖ ^ 2) * ∑ m ∈ s, ‖∑ n ∈ t, b n * z m n‖ ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq s _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (energy_le_correlations s t b z)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- A finite real Schur bound, proved by symmetrizing `2xy ≤ x² + y²`.
The coefficients need not be nonnegative. This is
`GoldbachCircleToolkit.CrossSchurKit.cross_nonneg` with the second weight equal to one.
`GoldbachCircleToolkit.TwistedFiberShiftsKit.TripleBoxCorrelation.quadratic_le_of_symmetric_row_cap`
and `weighted_quadratic_le_of_symmetric_row_cap` bound the same quadratic form by a common cap
on every row sum (times a weight); here each row sum is kept, which is sharper when they differ. -/
theorem symmetric_weighted_sum_le (t : Finset β) (f : β → ℝ) (K : β → β → ℝ)
    (hK : ∀ n ∈ t, ∀ k ∈ t, 0 ≤ K n k) (hsym : ∀ n ∈ t, ∀ k ∈ t, K n k = K k n) :
    (∑ n ∈ t, ∑ k ∈ t, f n * f k * K n k) ≤ ∑ n ∈ t, f n ^ 2 * ∑ k ∈ t, K n k := by
  simpa only [mul_one, one_pow] using
    GoldbachCircleToolkit.CrossSchurKit.cross_nonneg t K hK hsym f (fun _ => 1)

/-- The energy of the columns as a real double sum of the real parts of the correlations. -/
private theorem second_moment_as_correlations (U : Finset α) (T : Finset β) (z : α → β → ℂ) :
    (∑ u ∈ U, ‖∑ t ∈ T, z u t‖ ^ 2) = ∑ t ∈ T, ∑ s ∈ T, (∑ u ∈ U, z u t * conj (z u s)).re := by
  have h := congrArg Complex.re (energy_identity U T (fun _ => 1) z)
  simp only [Complex.ofReal_re, Complex.re_sum, one_mul, map_one] at h
  simpa only [Complex.re_sum] using h

/-- Triangle inequality and Cauchy--Schwarz: the square of a finite sum of vectors is at most
the cardinality times the sum of the squared norms. -/
private theorem norm_sum_sq_le_card_mul_sum_norm_sq (U : Finset α) (f : α → ℂ) :
    ‖∑ u ∈ U, f u‖ ^ 2 ≤ (U.card : ℝ) * ∑ u ∈ U, ‖f u‖ ^ 2 := by
  have hn := norm_sum_le U f
  have hs := Finset.sum_mul_sq_le_sq_mul_sq U (fun _ => (1 : ℝ)) (fun u => ‖f u‖)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hs
  exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans hs

/-- Averaging a common column sum over the columns and bounding the resulting second moment
by the diagonal bound `D` and the off-diagonal correlation bound `E`. -/
theorem averaged_columns_correlation_bound (U : Finset α) (T : Finset β) (z : α → β → ℂ)
    (S : ℂ) (D E : ℝ)
    (hcol : ∀ t ∈ T, ∑ u ∈ U, z u t = S)
    (hdiag : ∀ t ∈ T, ∑ u ∈ U, ‖z u t‖ ^ 2 ≤ D)
    (hcorr : ∀ t ∈ T, ∀ s ∈ T, t ≠ s → ‖∑ u ∈ U, z u t * conj (z u s)‖ ≤ E) :
    (T.card : ℝ) ^ 2 * ‖S‖ ^ 2 ≤
      (U.card : ℝ) * ((T.card : ℝ) * D + (T.card : ℝ) * (T.card - 1 : ℝ) * E) := by
  classical
  have havg : (∑ u ∈ U, ∑ t ∈ T, z u t) = (T.card : ℂ) * S := by
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_congr rfl hcol]
    simp
  have hcs := norm_sum_sq_le_card_mul_sum_norm_sq U (fun u => ∑ t ∈ T, z u t)
  rw [havg, norm_mul, Complex.norm_natCast, mul_pow] at hcs
  apply hcs.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [second_moment_as_correlations]
  have hentry (t : β) (ht : t ∈ T) (s : β) (hs : s ∈ T) :
      (∑ u ∈ U, z u t * conj (z u s)).re ≤ E + if t = s then D - E else 0 := by
    by_cases heq : t = s
    · subst s
      simp only [Complex.re_sum, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq,
        ite_true, add_sub_cancel]
      exact hdiag t ht
    · rw [ite_eq_right heq, add_zero]
      exact (Complex.re_le_norm _).trans (hcorr t ht s hs heq)
  calc
    (∑ t ∈ T, ∑ s ∈ T, (∑ u ∈ U, z u t * conj (z u s)).re) ≤
        ∑ t ∈ T, ∑ s ∈ T, (E + if t = s then D - E else 0) := by
      exact Finset.sum_le_sum (fun t ht => Finset.sum_le_sum (fun s hs => hentry t ht s hs))
    _ = (T.card : ℝ) * D + (T.card : ℝ) * (T.card - 1 : ℝ) * E := by
      have hrow (t : β) (ht : t ∈ T) :
          (∑ s ∈ T, (E + if t = s then D - E else 0)) = (T.card : ℝ) * E + D - E := by
        simp [Finset.sum_add_distrib, ht]
        ring
      simp_rw [Finset.sum_congr rfl hrow]
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring

end Energy

section Interval

/-- Shifting the index of a sequence supported on `Icc 1 N` by `t ∈ [0, H]` does not change
its sum over `Icc (1 - H) N`. -/
theorem sum_shift_supported {M : Type*} [AddCommMonoid M]
    (a : ℤ → M) (N H : ℕ) (t : ℤ) (ht0 : 0 ≤ t) (htH : t ≤ H)
    (hsupport : ∀ n : ℤ, n ∉ Finset.Icc (1 : ℤ) N → a n = 0) :
    (∑ n ∈ Finset.Icc (1 - (H : ℤ)) N, a (n + t)) = ∑ n ∈ Finset.Icc (1 : ℤ) N, a n := by
  classical
  apply Finset.sum_bij_ne_zero (fun n _ _ => n + t)
  · intro n _ hne
    by_contra hout
    exact hne (hsupport (n + t) hout)
  · intro n _ _ m _ _ heq
    omega
  · intro n hn hn0
    refine ⟨n - t, ?_, ?_, by omega⟩
    · simp only [Finset.mem_Icc] at hn ⊢
      omega
    · simpa using hn0
  · intros
    rfl

/-- The correlation of a sequence supported on `Icc 1 N` at `-h` is the conjugate of the
correlation at `h`. -/
theorem interval_correlation_neg (a : ℤ → ℂ) (N : ℕ) (h : ℤ)
    (hsupport : ∀ n : ℤ, n ∉ Finset.Icc (1 : ℤ) N → a n = 0) :
    (∑ n ∈ Finset.Icc (1 : ℤ) N, a (n + -h) * conj (a n)) =
      conj (∑ n ∈ Finset.Icc (1 : ℤ) N, a (n + h) * conj (a n)) := by
  classical
  rw [map_sum]
  apply Finset.sum_bij_ne_zero (fun n _ _ => n - h)
  · intro n _ hn0
    by_contra hout
    have hz := hsupport (n - h) hout
    simp [sub_eq_add_neg] at hz
    simp [hz] at hn0
  · intro n _ _ m _ _ heq
    omega
  · intro n hn hn0
    have hmem : n + h ∈ Finset.Icc (1 : ℤ) N := by
      by_contra hout
      have hz := hsupport (n + h) hout
      simp [hz] at hn0
    refine ⟨n + h, hmem, ?_, by omega⟩
    have hnh : n + h + -h = n := by omega
    rw [hnh]
    apply mul_ne_zero
    · intro hzero
      apply hn0
      rw [map_mul, starRingEnd_self_apply, hzero, mul_zero]
    · intro hzero
      apply hn0
      rw [map_mul, starRingEnd_self_apply, hzero, zero_mul]
  · intro n _ _
    simp [map_mul, sub_eq_add_neg, mul_comm]

/-- An exact geometric cancellation bound for a sequence supported on `Icc 1 N`, in a form
valid even at resonance: with all shifts `0 < |h| < H` having correlation at most `E`, the
square of the sum is at most `(N + H) (N / H + E)`. -/
theorem van_der_corput_interval_exact (a : ℤ → ℂ) (N H : ℕ) (hH : 1 ≤ H) (E : ℝ) (hE : 0 ≤ E)
    (hsupport : ∀ n : ℤ, n ∉ Finset.Icc (1 : ℤ) N → a n = 0)
    (hnorm : ∀ n : ℤ, ‖a n‖ ≤ 1)
    (hcorr : ∀ h : ℤ, -(H : ℤ) < h → h < H → h ≠ 0 →
      ‖∑ n ∈ Finset.Icc (1 : ℤ) N, a (n + h) * conj (a n)‖ ≤ E) :
    ‖∑ n ∈ Finset.Icc (1 : ℤ) N, a n‖ ^ 2 ≤ ((N : ℝ) + H) * ((N : ℝ) / H + E) := by
  classical
  let U := Finset.Icc (1 - (H : ℤ)) (N : ℤ)
  let T := Finset.range H
  let z : ℤ → ℕ → ℂ := fun n t => a (n + t)
  have hcardU : (U.card : ℝ) = (N : ℝ) + H := by
    dsimp [U]
    rw [Int.card_Icc]
    have heq : (N : ℤ) + 1 - (1 - (H : ℤ)) = ((N + H : ℕ) : ℤ) := by omega
    rw [heq]
    norm_cast
  have hcol (t : ℕ) (ht : t ∈ T) : (∑ n ∈ U, z n t) = ∑ n ∈ Finset.Icc (1 : ℤ) N, a n := by
    exact sum_shift_supported a N H t (by omega)
      (by have := Finset.mem_range.mp ht; omega) hsupport
  have hdiag (t : ℕ) (ht : t ∈ T) : (∑ n ∈ U, ‖z n t‖ ^ 2) ≤ (N : ℝ) := by
    have hs : ∀ n : ℤ, n ∉ Finset.Icc (1 : ℤ) N → ‖a n‖ ^ 2 = 0 := by
      intro n hn
      simp [hsupport n hn]
    have heq := sum_shift_supported (fun n => ‖a n‖ ^ 2) N H t
      (by omega) (by have := Finset.mem_range.mp ht; omega) hs
    change (∑ n ∈ U, ‖a (n + t)‖ ^ 2) ≤ (N : ℝ)
    rw [heq]
    calc
      (∑ n ∈ Finset.Icc (1 : ℤ) N, ‖a n‖ ^ 2) ≤ ∑ _n ∈ Finset.Icc (1 : ℤ) N, (1 : ℝ) := by
        exact Finset.sum_le_sum (fun n _ => by
          have := hnorm n
          have := norm_nonneg (a n)
          nlinarith)
      _ = (N : ℝ) := by simp [Int.card_Icc]
  have hcorr' (t : ℕ) (ht : t ∈ T) (s : ℕ) (hs : s ∈ T) (hne : t ≠ s) :
      ‖∑ n ∈ U, z n t * conj (z n s)‖ ≤ E := by
    let b : ℤ → ℂ := fun n => a (n + ((t : ℤ) - s)) * conj (a n)
    have hb : ∀ n : ℤ, n ∉ Finset.Icc (1 : ℤ) N → b n = 0 := by
      intro n hn
      simp [b, hsupport n hn]
    have heq := sum_shift_supported b N H s (by omega)
      (by have := Finset.mem_range.mp hs; omega) hb
    have hz : (∑ n ∈ U, z n t * conj (z n s)) = ∑ n ∈ U, b (n + s) := by
      apply Finset.sum_congr rfl
      intro n _
      have hshift : n + s + ((t : ℤ) - s) = n + t := by omega
      simp only [z, b, hshift]
    rw [hz, heq]
    apply hcorr
    · have := Finset.mem_range.mp ht
      have := Finset.mem_range.mp hs
      omega
    · have := Finset.mem_range.mp ht
      have := Finset.mem_range.mp hs
      omega
    · omega
  have hraw := averaged_columns_correlation_bound U T z (∑ n ∈ Finset.Icc (1 : ℤ) N, a n) N E
    hcol hdiag hcorr'
  have hHR : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  change (T.card : ℝ) ^ 2 * _ ≤ (U.card : ℝ) * _ at hraw
  rw [Finset.card_range, hcardU] at hraw
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hHR)).mp
  have hweak : (H : ℝ) ^ 2 * ‖∑ n ∈ Finset.Icc (1 : ℤ) N, a n‖ ^ 2 ≤
      ((N : ℝ) + H) * ((H : ℝ) * N + (H : ℝ) ^ 2 * E) := by
    apply hraw.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith
  have heq : (((N : ℝ) + H) * ((N : ℝ) / H + E)) * (H : ℝ) ^ 2 =
      ((N : ℝ) + H) * ((H : ℝ) * N + (H : ℝ) ^ 2 * E) := by
    field_simp
  rw [heq]
  simpa only [mul_comm] using hweak

/-- The usual van der Corput inequality on `Icc 1 N`: for coefficients of norm at most one
and `H ≤ N`, `‖∑ a‖² ≤ 2N² / H + 2NE`. -/
theorem van_der_corput_interval (a : ℤ → ℂ) (N H : ℕ) (hH : 1 ≤ H) (hHN : H ≤ N)
    (E : ℝ) (hE : 0 ≤ E)
    (hsupport : ∀ n : ℤ, n ∉ Finset.Icc (1 : ℤ) N → a n = 0)
    (hnorm : ∀ n : ℤ, ‖a n‖ ≤ 1)
    (hcorr : ∀ h : ℤ, 0 < h → h < H → ‖∑ n ∈ Finset.Icc (1 : ℤ) N, a (n + h) * conj (a n)‖ ≤ E) :
    ‖∑ n ∈ Finset.Icc (1 : ℤ) N, a n‖ ^ 2 ≤ 2 * (N : ℝ) ^ 2 / H + 2 * (N : ℝ) * E := by
  have hsym : ∀ h : ℤ, -(H : ℤ) < h → h < H → h ≠ 0 →
      ‖∑ n ∈ Finset.Icc (1 : ℤ) N, a (n + h) * conj (a n)‖ ≤ E := by
    intro h _ hu hn
    by_cases hp : 0 < h
    · exact hcorr h hp hu
    · have hneg : 0 < -h := by omega
      have hnegb : -h < (H : ℤ) := by omega
      have heq := interval_correlation_neg a N (-h) hsupport
      simp only [neg_neg] at heq
      rw [heq, Complex.norm_conj]
      exact hcorr (-h) hneg hnegb
  have hraw := van_der_corput_interval_exact a N H hH E hE hsupport hnorm hsym
  have hHR : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hHNR : (H : ℝ) ≤ N := by exact_mod_cast hHN
  calc
    ‖∑ n ∈ Finset.Icc (1 : ℤ) N, a n‖ ^ 2 ≤ ((N : ℝ) + H) * ((N : ℝ) / H + E) := hraw
    _ ≤ (2 * (N : ℝ)) * ((N : ℝ) / H + E) := by
      apply mul_le_mul_of_nonneg_right (by linarith)
      positivity
    _ = 2 * (N : ℝ) ^ 2 / H + 2 * (N : ℝ) * E := by ring

/-- The normalized form of the van der Corput inequality on `Icc 1 N`:
`‖∑ a‖² / N² ≤ 2 / H + 2E / N`. -/
theorem van_der_corput_interval_normalized (a : ℤ → ℂ) (N H : ℕ) (hH : 1 ≤ H) (hHN : H ≤ N)
    (E : ℝ) (hE : 0 ≤ E)
    (hsupport : ∀ n : ℤ, n ∉ Finset.Icc (1 : ℤ) N → a n = 0)
    (hnorm : ∀ n : ℤ, ‖a n‖ ≤ 1)
    (hcorr : ∀ h : ℤ, 0 < h → h < H → ‖∑ n ∈ Finset.Icc (1 : ℤ) N, a (n + h) * conj (a n)‖ ≤ E) :
    ‖∑ n ∈ Finset.Icc (1 : ℤ) N, a n‖ ^ 2 / (N : ℝ) ^ 2 ≤ 2 / (H : ℝ) + 2 * E / N := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hHR : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  apply (div_le_iff₀ (sq_pos_of_pos hNR)).mpr
  have hraw := van_der_corput_interval a N H hH hHN E hE hsupport hnorm hcorr
  have heq : (2 / (H : ℝ) + 2 * E / N) * (N : ℝ) ^ 2 = 2 * (N : ℝ) ^ 2 / H + 2 * (N : ℝ) * E := by
    field_simp
  rw [heq]
  exact hraw

end Interval

end GoldbachCircleToolkit.EnergyCorrelation
