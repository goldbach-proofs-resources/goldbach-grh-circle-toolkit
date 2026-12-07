import Mathlib

/-!
Copyright (c) 2026 Rongjun-ANU. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Fourier bounds and clusters of negative convolution coefficients

Hold each Rudin-Shapiro sign for a block of length `L`. Its reflected
complement is nonnegative. On a run of offsets of length at least `L / 10`,
the two sequences remain largely aligned with their reflected signs.

For `L = 2^h ≥ 8` and ambient support length `L^2`, the unit-constant
example has squared Fourier norm at most `L^3` on the unit circle.
Its linear convolution is at most `-L^2 / 16` throughout the run.
The sign recursion is the classical construction described by Rudin (1959).
-/

open scoped BigOperators

namespace GoldbachCircleToolkit.FourierConvolutionClustering

/-- Linear convolution of real sequences indexed by natural numbers. -/
noncomputable def linearConvolution (n : ℕ) (u W : ℕ → ℝ) : ℝ :=
  ∑ a ∈ Finset.range (n + 1), u a * W (n - a)

noncomputable def signs : ℕ → (ℕ → ℝ) × (ℕ → ℝ)
  | 0 => (fun _ => 1, fun _ => 1)
  | h + 1 =>
      let p := signs h
      let L := 2 ^ h
      (fun j => if j < L then p.1 j else p.2 (j - L),
        fun j => if j < L then p.1 j else -p.2 (j - L))

theorem signs_one_or_negOne (h j : ℕ) :
    ((signs h).1 j = 1 ∨ (signs h).1 j = -1) ∧
      ((signs h).2 j = 1 ∨ (signs h).2 j = -1) := by
  induction h generalizing j with
  | zero => simp [signs]
  | succ h ih =>
      by_cases hj : j < 2 ^ h
      · simp only [signs, ite_eq_left hj]
        exact ⟨(ih j).1, (ih j).1⟩
      · simp only [signs, ite_eq_right hj]
        rcases (ih (j - 2 ^ h)).2 with hs | hs
        · simp [hs]
        · simp [hs]

noncomputable def polynomial (L : ℕ) (a : ℕ → ℝ) (z : ℂ) : ℂ :=
  ∑ i ∈ Finset.range L, (a i : ℂ) * z ^ i

private theorem polynomial_append (L : ℕ) (a b : ℕ → ℝ) (z : ℂ) :
    polynomial (L + L) (fun j => if j < L then a j else b (j - L)) z =
      polynomial L a z + z ^ L * polynomial L b z := by
  unfold polynomial
  rw [Finset.sum_range_add]
  apply congrArg₂ (· + ·)
  · refine Finset.sum_congr rfl fun i hi => ?_
    simp only [ite_eq_left (Finset.mem_range.mp hi)]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hnot : ¬ L + i < L := by omega
    simp only [ite_eq_right hnot, show L + i - L = i by omega, pow_add]
    ring

private theorem polynomial_neg (L : ℕ) (a : ℕ → ℝ) (z : ℂ) :
    polynomial L (fun j => -a j) z = -polynomial L a z := by
  simp [polynomial]

noncomputable def firstPolynomial (h : ℕ) (z : ℂ) : ℂ :=
  polynomial (2 ^ h) (signs h).1 z

noncomputable def secondPolynomial (h : ℕ) (z : ℂ) : ℂ :=
  polynomial (2 ^ h) (signs h).2 z

private theorem firstPolynomial_succ (h : ℕ) (z : ℂ) :
    firstPolynomial (h + 1) z =
      firstPolynomial h z + z ^ (2 ^ h) * secondPolynomial h z := by
  simp only [firstPolynomial, secondPolynomial, signs, pow_succ]
  rw [show (2 : ℕ) ^ h * 2 = 2 ^ h + 2 ^ h by omega]
  exact polynomial_append _ _ _ _

private theorem secondPolynomial_succ (h : ℕ) (z : ℂ) :
    secondPolynomial (h + 1) z =
      firstPolynomial h z - z ^ (2 ^ h) * secondPolynomial h z := by
  simp only [firstPolynomial, secondPolynomial, signs, pow_succ]
  rw [show (2 : ℕ) ^ h * 2 = 2 ^ h + 2 ^ h by omega]
  simpa only [polynomial_neg, mul_neg, sub_eq_add_neg] using
    polynomial_append (2 ^ h) (signs h).1 (fun j => -(signs h).2 j) z

private theorem normSq_parallelogram (a b : ℂ) :
    Complex.normSq (a + b) + Complex.normSq (a - b) =
      2 * (Complex.normSq a + Complex.normSq b) := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im]
  ring

theorem polynomial_energy (h : ℕ) (z : ℂ) (hz : ‖z‖ = 1) :
    Complex.normSq (firstPolynomial h z) + Complex.normSq (secondPolynomial h z) =
      2 * ((2 ^ h : ℕ) : ℝ) := by
  induction h with
  | zero => norm_num [firstPolynomial, secondPolynomial, signs, polynomial]
  | succ h ih =>
      rw [firstPolynomial_succ, secondPolynomial_succ, normSq_parallelogram]
      have hn : Complex.normSq (z ^ (2 ^ h) * secondPolynomial h z) =
          Complex.normSq (secondPolynomial h z) := by
        simp [Complex.normSq_eq_norm_sq, norm_pow, hz]
      rw [hn, ih, pow_succ]
      push_cast
      ring

theorem firstPolynomial_normSq_le (h : ℕ) (z : ℂ) (hz : ‖z‖ = 1) :
    Complex.normSq (firstPolynomial h z) ≤ 2 * ((2 ^ h : ℕ) : ℝ) := by
  rw [← polynomial_energy h z hz]
  exact le_add_of_nonneg_right (Complex.normSq_nonneg _)

theorem sign_sum_le_half (h : ℕ) (hL : 8 ≤ (2 : ℕ) ^ h) :
    (∑ i ∈ Finset.range (2 ^ h), (signs h).1 i) ≤ ((2 ^ h : ℕ) : ℝ) / 2 := by
  let S := ∑ i ∈ Finset.range (2 ^ h), (signs h).1 i
  let L : ℝ := ((2 ^ h : ℕ) : ℝ)
  have hval : firstPolynomial h 1 = (S : ℂ) := by
    simp [firstPolynomial, polynomial, S, Complex.ofReal_sum]
  have hb := firstPolynomial_normSq_le h (1 : ℂ) (by simp)
  rw [hval, Complex.normSq_ofReal] at hb
  have hL' : 8 ≤ L := by
    change (8 : ℝ) ≤ ((2 ^ h : ℕ) : ℝ)
    exact_mod_cast hL
  change S ≤ L / 2
  by_contra! hlarge
  have hleft : 0 < S - L / 2 := sub_pos.mpr hlarge
  have hright : 0 < S + L / 2 := by linarith
  have hpos : 0 < (S - L / 2) * (S + L / 2) := mul_pos hleft hright
  have hnonneg : 0 ≤ (L - 8) * L := mul_nonneg (by linarith) (by linarith)
  change S * S ≤ 2 * L at hb
  nlinarith only [hpos, hnonneg, hb]

/-- Each sign is held for an entire block of length `L`. -/
noncomputable def repeatedSpectrum (L : ℕ) (a : ℕ → ℝ) (z : ℂ) : ℂ :=
  ∑ j ∈ Finset.range L, ∑ k ∈ Finset.range L, (a j : ℂ) * z ^ (j * L + k)

theorem repeatedSpectrum_factor (L : ℕ) (a : ℕ → ℝ) (z : ℂ) :
    repeatedSpectrum L a z = polynomial L a (z ^ L) * (∑ k ∈ Finset.range L, z ^ k) := by
  unfold repeatedSpectrum polynomial
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pow_add, ← pow_mul, Nat.mul_comm L j]
  ring

/-- At ambient length `L^2`, the squared Fourier norm is at most `2 L^3`. -/
theorem repeatedSpectrum_normSq_le (h : ℕ) (z : ℂ) (hz : ‖z‖ = 1) :
    let L := (2 : ℕ) ^ h
    Complex.normSq (repeatedSpectrum L (signs h).1 z) ≤ 2 * (L : ℝ) ^ 3 := by
  let L := (2 : ℕ) ^ h
  change Complex.normSq (repeatedSpectrum L (signs h).1 z) ≤ 2 * (L : ℝ) ^ 3
  have hp : Complex.normSq (polynomial L (signs h).1 (z ^ L)) ≤ 2 * (L : ℝ) :=
    firstPolynomial_normSq_le h (z ^ L) (by simp [norm_pow, hz])
  have hn : ‖∑ i ∈ Finset.range L, z ^ i‖ ≤ (L : ℝ) := by
    calc
      _ ≤ ∑ i ∈ Finset.range L, ‖z ^ i‖ := norm_sum_le _ _
      _ = _ := by simp [norm_pow, hz]
  have hd : Complex.normSq (∑ i ∈ Finset.range L, z ^ i) ≤ (L : ℝ) ^ 2 := by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) hn 2
  rw [repeatedSpectrum_factor, Complex.normSq_mul]
  calc
    _ ≤ (2 * (L : ℝ)) * (L : ℝ) ^ 2 :=
      mul_le_mul hp hd (Complex.normSq_nonneg _) (by positivity)
    _ = _ := by ring

noncomputable def negativeMark (a : ℝ) : ℝ := if a = -1 then 1 else 0

noncomputable def negativeMass (L : ℕ) (a : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range L, negativeMark (a j)

private theorem sign_sum_eq (L : ℕ) (a : ℕ → ℝ)
    (ha : ∀ j, a j = 1 ∨ a j = -1) :
    (∑ j ∈ Finset.range L, a j) = (L : ℝ) - 2 * negativeMass L a := by
  have h (j : ℕ) : a j = 1 - 2 * negativeMark (a j) := by
    rcases ha j with hj | hj <;> norm_num [negativeMark, hj]
  calc
    _ = ∑ j ∈ Finset.range L, (1 - 2 * negativeMark (a j)) := Finset.sum_congr rfl fun j _ => h j
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp [negativeMass, nsmul_eq_mul]

theorem quarter_le_negativeMass (h : ℕ) (hL : 8 ≤ (2 : ℕ) ^ h) :
    ((2 ^ h : ℕ) : ℝ) / 4 ≤ negativeMass (2 ^ h) (signs h).1 := by
  have hmean := sign_sum_le_half h hL
  rw [sign_sum_eq (2 ^ h) (signs h).1 (fun j => (signs_one_or_negOne h j).1)] at hmean
  linarith only [hmean]

noncomputable def sampleTerm (L s : ℕ) (a : ℕ → ℝ) (j k : ℕ) : ℝ :=
  if s ≤ j * L + k then a j * (1 - a ((j * L + k - s) / L)) / 2 else 0

noncomputable def finiteSample (L s : ℕ) (a : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range L, ∑ k ∈ Finset.range L, sampleTerm L s a j k

theorem quotient_of_offset {L s k : ℕ} (hL : 0 < L) (hsk : s ≤ k) (hk : k < L) (j : ℕ) :
    (j * L + k - s) / L = j := by
  rw [show j * L + k - s = k - s + j * L by omega, Nat.add_mul_div_right _ _ hL,
    Nat.div_eq_of_lt (by omega : k - s < L), zero_add]

private theorem sampleTerm_le_one (L s : ℕ) (a : ℕ → ℝ)
    (ha : ∀ j, a j = 1 ∨ a j = -1) (j k : ℕ) :
    sampleTerm L s a j k ≤ 1 := by
  unfold sampleTerm
  by_cases hs : s ≤ j * L + k
  · rw [ite_eq_left hs]
    rcases ha j with hj | hj <;> rcases ha ((j * L + k - s) / L) with ht | ht <;>
      norm_num [hj, ht]
  · simp [hs]

private theorem sampleTerm_same_block {L s k : ℕ} (a : ℕ → ℝ)
    (ha : ∀ j, a j = 1 ∨ a j = -1)
    (hL : 0 < L) (hsk : s ≤ k) (hk : k < L) (j : ℕ) :
    sampleTerm L s a j k = -negativeMark (a j) := by
  have ht : s ≤ j * L + k := by omega
  rw [sampleTerm, ite_eq_left ht, quotient_of_offset hL hsk hk j]
  rcases ha j with hj | hj <;> norm_num [negativeMark, hj]

private theorem row_bound {L s : ℕ} (a : ℕ → ℝ) (ha : ∀ j, a j = 1 ∨ a j = -1)
    (hL : 0 < L) (hs : s ≤ L) (j : ℕ) :
    (∑ k ∈ Finset.range L, sampleTerm L s a j k) ≤
      (s : ℝ) - ((L - s : ℕ) : ℝ) * negativeMark (a j) := by
  have hsplit :
      (∑ k ∈ Finset.range L, sampleTerm L s a j k) =
        (∑ k ∈ Finset.range s, sampleTerm L s a j k) +
          (∑ k ∈ Finset.range (L - s), sampleTerm L s a j (s + k)) := by
    simpa only [Nat.add_sub_of_le hs] using
      Finset.sum_range_add (sampleTerm L s a j) s (L - s)
  have hfirst : (∑ k ∈ Finset.range s, sampleTerm L s a j k) ≤ (s : ℝ) := by
    calc
      _ ≤ ∑ _k ∈ Finset.range s, (1 : ℝ) :=
        Finset.sum_le_sum fun k _ => sampleTerm_le_one L s a ha j k
      _ = _ := by simp
  have hlast : (∑ k ∈ Finset.range (L - s), sampleTerm L s a j (s + k)) =
      -(((L - s : ℕ) : ℝ) * negativeMark (a j)) := by
    calc
      _ = ∑ _k ∈ Finset.range (L - s), -negativeMark (a j) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk' := Finset.mem_range.mp hk
        exact sampleTerm_same_block a ha hL (by omega) (by omega) j
      _ = _ := by simp [nsmul_eq_mul]
  rw [hsplit, hlast, sub_eq_add_neg]
  exact add_le_add hfirst le_rfl

theorem finiteSample_upper {L s : ℕ} (a : ℕ → ℝ) (ha : ∀ j, a j = 1 ∨ a j = -1)
    (hL : 0 < L) (hs : s ≤ L) :
    finiteSample L s a ≤ (L : ℝ) * s - ((L - s : ℕ) : ℝ) * negativeMass L a := by
  unfold finiteSample
  calc
    _ ≤ ∑ j ∈ Finset.range L, ((s : ℝ) - ((L - s : ℕ) : ℝ) * negativeMark (a j)) :=
      Finset.sum_le_sum fun j _ => row_bound a ha hL hs j
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp [negativeMass, nsmul_eq_mul]

/-- There is a sequence of square-root-width offsets at which the
negative signed correlation has the same order as the ambient length. -/
theorem signs_sample_le_negative_square (h s : ℕ) (hL : 8 ≤ (2 : ℕ) ^ h)
    (hs : 10 * s ≤ (2 : ℕ) ^ h) :
    let L := (2 : ℕ) ^ h
    finiteSample L s (signs h).1 ≤ -((L : ℝ) ^ 2 / 8) := by
  let L := (2 : ℕ) ^ h
  change finiteSample L s (signs h).1 ≤ -((L : ℝ) ^ 2 / 8)
  have hLnat : 8 ≤ L := hL
  have hsNat : 10 * s ≤ L := hs
  have hsL : s ≤ L := by omega
  have hmass : (L : ℝ) / 4 ≤ negativeMass L (signs h).1 := quarter_le_negativeMass h hL
  have hupper := finiteSample_upper (signs h).1
    (fun j => (signs_one_or_negOne h j).1) (show 0 < L by omega) hsL
  rw [Nat.cast_sub hsL] at hupper
  have hrem : 0 ≤ (L : ℝ) - s := sub_nonneg.mpr (by exact_mod_cast hsL)
  have he := hupper.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left hmass hrem) _)
  have hsr : 10 * (s : ℝ) ≤ (L : ℝ) := by exact_mod_cast hsNat
  have hp := mul_nonneg (show 0 ≤ (L : ℝ) by positivity) (sub_nonneg.mpr hsr)
  nlinarith only [he, hp]

noncomputable def repeatedSequence (L : ℕ) (a : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k < L * L then a (k / L) else 0

noncomputable def reflectedComplement (L : ℕ) (a : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k < L * L then (1 - a ((L * L - 1 - k) / L)) / 2 else 0

private theorem blockIndex_lt {L j k : ℕ} (hj : j < L) (hk : k < L) :
    j * L + k < L * L := by
  calc
    _ < j * L + L := Nat.add_lt_add_left hk _
    _ = (j + 1) * L := by ring
    _ ≤ _ := Nat.mul_le_mul_right L (by omega)

private theorem blockIndex_div {L j k : ℕ} (hL : 0 < L) (hk : k < L) :
    (j * L + k) / L = j := by
  simpa only [Nat.sub_zero] using quotient_of_offset hL (Nat.zero_le k) hk j

/-- Reindex the full support by the outer block index and its internal offset. -/
private theorem sum_block_indices {A : Type*} [AddCommMonoid A] {L : ℕ}
    (hL : 0 < L) (f : ℕ → A) :
    (∑ j ∈ Finset.range L, ∑ k ∈ Finset.range L, f (j * L + k)) =
      ∑ n ∈ Finset.range (L * L), f n := by
  let index (p : ℕ × ℕ) : ℕ := p.1 * L + p.2
  calc
    _ = ∑ p ∈ (Finset.range L).product (Finset.range L), f (index p) :=
      (Finset.sum_product _ _ _).symm
    _ = _ := by
      refine Finset.sum_nbij index ?_ ?_ ?_ fun _ _ => rfl
      · intro p hp
        obtain ⟨hj, hk⟩ := Finset.mem_product.mp hp
        exact Finset.mem_range.mpr (blockIndex_lt (Finset.mem_range.mp hj) (Finset.mem_range.mp hk))
      · intro p hp r hr heq
        have hp' := Finset.mem_range.mp (Finset.mem_product.mp hp).2
        have hr' := Finset.mem_range.mp (Finset.mem_product.mp hr).2
        have hfst := congrArg (fun n : ℕ => n / L) heq
        change (p.1 * L + p.2) / L = (r.1 * L + r.2) / L at hfst
        rw [blockIndex_div hL hp', blockIndex_div hL hr'] at hfst
        change p.1 * L + p.2 = r.1 * L + r.2 at heq
        rw [hfst] at heq
        exact Prod.ext hfst (by omega)
      · intro n hn
        have hn' := Finset.mem_range.mp hn
        refine ⟨(n / L, n % L), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
        · exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hL).mpr hn')
        · exact Finset.mem_range.mpr (Nat.mod_lt n hL)
        · change n / L * L + n % L = n
          simpa only [Nat.mul_comm] using Nat.div_add_mod n L

theorem sequences_bounded (L : ℕ) (a : ℕ → ℝ) (ha : ∀ j, a j = 1 ∨ a j = -1) (n : ℕ) :
    |repeatedSequence L a n| ≤ 1 ∧
      0 ≤ reflectedComplement L a n ∧ reflectedComplement L a n ≤ 1 := by
  by_cases hn : n < L * L
  · simp only [repeatedSequence, reflectedComplement, ite_eq_left hn]
    rcases ha (n / L) with h | h <;>
      rcases ha ((L * L - 1 - n) / L) with hr | hr <;> norm_num [h, hr]
  · simp [repeatedSequence, reflectedComplement, hn]

theorem convolution_is_sample {L : ℕ} (hL : 0 < L) (s : ℕ) (a : ℕ → ℝ) :
    linearConvolution (L * L - 1 + s)
      (repeatedSequence L a) (reflectedComplement L a) = finiteSample L s a := by
  let n := L * L - 1 + s
  let term (k : ℕ) : ℝ := repeatedSequence L a k * reflectedComplement L a (n - k)
  change (∑ i ∈ Finset.range (n + 1), term i) = _
  have hN : 0 < L * L := Nat.mul_pos hL hL
  have hlen : L * L ≤ n + 1 := by dsimp [n]; omega
  have htrim : (∑ i ∈ Finset.range (L * L), term i) = ∑ i ∈ Finset.range (n + 1), term i := by
    refine Finset.sum_subset (Finset.range_mono hlen) fun i _ hi => ?_
    have hi' : ¬ i < L * L := fun h => hi (Finset.mem_range.mpr h)
    simp [term, repeatedSequence, hi']
  rw [← htrim, ← sum_block_indices hL]
  unfold finiteSample
  refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun k hk => ?_
  have hindex := blockIndex_lt (Finset.mem_range.mp hj) (Finset.mem_range.mp hk)
  have hindexDiv := blockIndex_div hL (Finset.mem_range.mp hk) (j := j)
  unfold term sampleTerm
  rw [repeatedSequence, ite_eq_left hindex, hindexDiv]
  by_cases hs : s ≤ j * L + k
  · have hsmall : n - (j * L + k) < L * L := by dsimp [n]; omega
    have hreflect : L * L - 1 - (n - (j * L + k)) = j * L + k - s := by dsimp [n]; omega
    rw [reflectedComplement, ite_eq_left hsmall, hreflect, ite_eq_left hs]
    ring
  · have hlarge : ¬ n - (j * L + k) < L * L := by dsimp [n]; omega
    rw [reflectedComplement, ite_eq_right hlarge, ite_eq_right hs, mul_zero]

theorem spectrum_is_repeatedSpectrum {L : ℕ} (hL : 0 < L) (a : ℕ → ℝ) (z : ℂ) :
    polynomial (L * L) (repeatedSequence L a) z = repeatedSpectrum L a z := by
  unfold polynomial repeatedSpectrum
  rw [← sum_block_indices hL]
  refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun k hk => ?_
  rw [repeatedSequence, ite_eq_left (blockIndex_lt (Finset.mem_range.mp hj) (Finset.mem_range.mp hk)),
    blockIndex_div hL (Finset.mem_range.mp hk)]

/-- Small global Fourier energy can coexist with a contiguous run of
large negative convolution coefficients of square-root length. -/
theorem clustering_example (h : ℕ) (hL : 8 ≤ (2 : ℕ) ^ h) :
    let L := (2 : ℕ) ^ h
    ∃ u W : ℕ → ℝ,
      (∀ n, |u n| ≤ 1 ∧ 0 ≤ W n ∧ W n ≤ 1) ∧
      (∀ n ≥ L * L, u n = 0 ∧ W n = 0) ∧
      (∀ z : ℂ, ‖z‖ = 1 → Complex.normSq (polynomial (L * L) u z) ≤ 2 * (L : ℝ) ^ 3) ∧
      (∀ s : ℕ, 10 * s ≤ L →
        linearConvolution (L * L - 1 + s) u W ≤ -((L : ℝ) ^ 2 / 8)) := by
  let L := (2 : ℕ) ^ h
  have hLpos : 0 < L := (by decide : 0 < (8 : ℕ)).trans_le hL
  let a := (signs h).1
  refine ⟨repeatedSequence L a, reflectedComplement L a, ?_, ?_, ?_, ?_⟩
  · exact sequences_bounded L a (fun j => (signs_one_or_negOne h j).1)
  · intro n hn
    have hnot : ¬ n < L * L := Nat.not_lt.mpr hn
    simp [repeatedSequence, reflectedComplement, hnot]
  · intro z hz
    rw [spectrum_is_repeatedSpectrum hLpos]
    exact repeatedSpectrum_normSq_le h z hz
  · intro s hs
    rw [convolution_is_sample hLpos s a]
    exact signs_sample_le_negative_square h s hL hs

private theorem half_polynomial (N : ℕ) (u : ℕ → ℝ) (z : ℂ) :
    polynomial N (fun k => u k / 2) z = ((1 / 2 : ℝ) : ℂ) * polynomial N u z := by
  unfold polynomial
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast
  ring

private theorem half_convolution (n : ℕ) (u W : ℕ → ℝ) :
    linearConvolution n (fun k => u k / 2) W =
      linearConvolution n u W / 2 := by
  unfold linearConvolution
  conv_rhs => rw [div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- The unit-constant global Fourier bound at the three-quarter exponent
still permits a block of negative coefficients of square-root length. -/
theorem clustering_example_unit_constant (h : ℕ) (hL : 8 ≤ (2 : ℕ) ^ h) :
    let L := (2 : ℕ) ^ h
    ∃ u W : ℕ → ℝ,
      (∀ n, |u n| ≤ 1 ∧ 0 ≤ W n ∧ W n ≤ 1) ∧
      (∀ n ≥ L * L, u n = 0 ∧ W n = 0) ∧
      (∀ z : ℂ, ‖z‖ = 1 → Complex.normSq (polynomial (L * L) u z) ≤ (L : ℝ) ^ 3) ∧
      (∀ s : ℕ, 10 * s ≤ L →
        linearConvolution (L * L - 1 + s) u W ≤ -((L : ℝ) ^ 2 / 16)) := by
  obtain ⟨u, W, hb, hs, hF, he⟩ := clustering_example h hL
  let L := (2 : ℕ) ^ h
  refine ⟨fun k => u k / 2, W, ?_, ?_, ?_, ?_⟩
  · intro n
    obtain ⟨hu, hwn, hw⟩ := hb n
    refine ⟨?_, hwn, hw⟩
    rw [abs_div, abs_of_pos (by norm_num : 0 < (2 : ℝ))]
    linarith
  · intro n hn
    obtain ⟨hUn, hWn⟩ := hs n hn
    simp [hUn, hWn]
  · intro z hz
    rw [half_polynomial, Complex.normSq_mul, Complex.normSq_ofReal]
    rw [show (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 by norm_num]
    change (1 / 4 : ℝ) * Complex.normSq (polynomial (L * L) u z) ≤ (L : ℝ) ^ 3
    have hfreq : Complex.normSq (polynomial (L * L) u z) ≤ 2 * (L : ℝ) ^ 3 := hF z hz
    linarith only [hfreq, (by positivity : 0 ≤ (L : ℝ) ^ 3)]
  · intro s hs
    rw [half_convolution]
    linarith only [he s hs]

end GoldbachCircleToolkit.FourierConvolutionClustering
