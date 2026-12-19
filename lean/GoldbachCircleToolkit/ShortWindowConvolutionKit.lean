/-
Copyright (c) 2026 Rongjun-ANU. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

`short_window_convolution_energy_le` bounds localized cyclic convolution
energy from short-cell Fourier estimates. It uses Tsuihanxx's
`FiniteCosetSpectralKit` (toolkit PR #143).
-/
import GoldbachCircleToolkit.FiniteCosetSpectralKit

/-!
Localized energy bounds for finite cyclic convolutions. This module uses
the existing spectral decomposition and energy identity, then controls
the convolution on an output window by Fourier bounds on summand cells.
It also bounds the overlap for equal-width cells.
-/

open scoped BigOperators

namespace GoldbachCircleToolkit.ShortWindowConvolution

open GoldbachCircleToolkit.CyclicSpectralTail

variable {q : ℕ} [NeZero q]

noncomputable def restrictSignal (S : Finset (ZMod q))
    (f : ZMod q → ℂ) (x : ZMod q) : ℂ :=
  if x ∈ S then f x else 0

private noncomputable def energyVector (f : ZMod q → ℂ) :
    PiLp 2 (fun _ : ZMod q => ℂ) := WithLp.toLp 2 f

private theorem energyVector_norm_sq (f : ZMod q → ℂ) :
    ‖energyVector f‖ ^ 2 = ∑ x : ZMod q, Complex.normSq (f x) := by
  simp only [energyVector, PiLp.norm_sq_eq_of_L2, Complex.normSq_eq_norm_sq]

private theorem restricted_norm_sq (S : Finset (ZMod q)) (f : ZMod q → ℂ) :
    ‖energyVector (restrictSignal S f)‖ ^ 2 = ∑ x ∈ S, Complex.normSq (f x) := by
  classical
  rw [energyVector_norm_sq]
  calc
    _ = ∑ x ∈ (Finset.univ : Finset (ZMod q)).filter (· ∈ S), Complex.normSq (f x) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x ∈ S <;> simp [restrictSignal, hx]
    _ = _ := by
      have h : (Finset.univ : Finset (ZMod q)).filter (· ∈ S) = S := by
        ext x
        simp
      rw [h]

private theorem dft_energy (u : ZMod q → ℂ) :
    (∑ t : ZMod q, Complex.normSq (ZMod.dft u t)) =
      (q : ℝ) * ∑ t : ZMod q, Complex.normSq (u t) := by
  have hd (t : ZMod q) : spectralSum Finset.univ u t = ZMod.dft u (-t) := by
    simp [spectralSum, ZMod.dft_apply, smul_eq_mul, mul_comm]
  calc
    _ = ∑ t : ZMod q, Complex.normSq (ZMod.dft u (-t)) := by
      exact Fintype.sum_equiv (Equiv.neg (ZMod q)) _ _ (fun t => by simp)
    _ = _ := by simpa only [hd] using spectral_sum_energy Finset.univ u

/-- The global convolution energy is controlled by the Fourier supremum of
one input and the squared coefficient norm of the other. -/
theorem cyclic_convolution_energy_le (f g : ZMod q → ℂ) {B : ℝ}
    (hB : ∀ t, ‖ZMod.dft f t‖ ≤ B) :
    (∑ n : ZMod q, Complex.normSq (cyclicConvolution f g n)) ≤
      B ^ 2 * ∑ n : ZMod q, Complex.normSq (g n) := by
  let product := fun t : ZMod q => ZMod.dft f t * ZMod.dft g t
  have hfull (n : ZMod q) :
      (q : ℂ) * cyclicConvolution f g n = spectralSum Finset.univ product n := by
    apply sub_eq_zero.mp
    simpa [spectralSum, product] using
      convolution_spectral_split (Finset.univ : Finset (ZMod q)) f g n
  have hscaled :
      (q : ℝ) ^ 2 * (∑ n : ZMod q, Complex.normSq (cyclicConvolution f g n)) =
        (q : ℝ) * ∑ t : ZMod q, Complex.normSq (product t) := by
    calc
      _ = ∑ n : ZMod q, Complex.normSq ((q : ℂ) * cyclicConvolution f g n) := by
        simp [Finset.mul_sum, Complex.normSq_eq_norm_sq, mul_pow]
      _ = _ := by simpa only [hfull] using spectral_sum_energy Finset.univ product
  have hprod : (∑ t : ZMod q, Complex.normSq (product t)) ≤
      B ^ 2 * ∑ t : ZMod q, Complex.normSq (ZMod.dft g t) := by
    simp only [product, Complex.normSq_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_right ?_ (Complex.normSq_nonneg _)
    rw [Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (hB t) 2
  have hbound := hscaled.le.trans (mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg q))
  rw [dft_energy] at hbound
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hq)
  convert hbound using 1
  ring

private theorem local_norm_le_of_sum_convolutions {ι : Type*}
    (R : Finset ι) (S : Finset (ZMod q)) (F : ZMod q → ℂ)
    (f g : ι → ZMod q → ℂ) (B : ι → ℝ)
    (hsum : ∀ n ∈ S, F n = ∑ j ∈ R, cyclicConvolution (f j) (g j) n)
    (hB : ∀ j ∈ R, 0 ≤ B j)
    (hFourier : ∀ j ∈ R, ∀ t, ‖ZMod.dft (f j) t‖ ≤ B j) :
    ‖energyVector (restrictSignal S F)‖ ≤ ∑ j ∈ R, B j * ‖energyVector (g j)‖ := by
  classical
  let row := fun j => energyVector (restrictSignal S (cyclicConvolution (f j) (g j)))
  have hvector : energyVector (restrictSignal S F) = ∑ j ∈ R, row j := by
    ext n
    by_cases hn : n ∈ S
    · simpa [energyVector, row, restrictSignal, hn] using hsum n hn
    · simp [energyVector, row, restrictSignal, hn]
  have hrow : ∀ j ∈ R, ‖row j‖ ≤ B j * ‖energyVector (g j)‖ := by
    intro j hj
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (hB j hj) (norm_nonneg _))).mp
    dsimp only [row]
    rw [restricted_norm_sq, mul_pow, energyVector_norm_sq]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun n _ _ => Complex.normSq_nonneg _)).trans
      (cyclic_convolution_energy_le (f j) (g j) (hFourier j hj))
  rw [hvector]
  exact (norm_sum_le R row).trans (Finset.sum_le_sum hrow)

theorem local_energy_le_of_sum_convolutions {ι : Type*}
    (R : Finset ι) (S : Finset (ZMod q)) (F : ZMod q → ℂ)
    (f g : ι → ZMod q → ℂ) (B : ι → ℝ)
    (hsum : ∀ n ∈ S, F n = ∑ j ∈ R, cyclicConvolution (f j) (g j) n)
    (hB : ∀ j ∈ R, 0 ≤ B j)
    (hFourier : ∀ j ∈ R, ∀ t, ‖ZMod.dft (f j) t‖ ≤ B j) :
    (∑ n ∈ S, Complex.normSq (F n)) ≤
      (∑ j ∈ R, B j ^ 2) * ∑ j ∈ R, ∑ n : ZMod q, Complex.normSq (g j n) := by
  have hnorm := local_norm_le_of_sum_convolutions R S F f g B hsum hB hFourier
  calc
    _ = ‖energyVector (restrictSignal S F)‖ ^ 2 := (restricted_norm_sq S F).symm
    _ ≤ (∑ j ∈ R, B j * ‖energyVector (g j)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ ≤ (∑ j ∈ R, B j ^ 2) * ∑ j ∈ R, ‖energyVector (g j)‖ ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq R B (fun j => ‖energyVector (g j)‖)
    _ = _ := by simp only [energyVector_norm_sq]

def summandDifference (S A : Finset (ZMod q)) : Finset (ZMod q) :=
  Finset.image₂ (· - ·) S A

private theorem convolution_eq_sum_on_window {ι : Type*} [DecidableEq ι]
    (R : Finset ι) (S : Finset (ZMod q)) (A : ι → Finset (ZMod q))
    (f g : ZMod q → ℂ)
    (hpartition : ∀ a, ∑ j ∈ R, restrictSignal (A j) f a = f a) :
    ∀ n ∈ S, cyclicConvolution f g n = ∑ j ∈ R,
      cyclicConvolution (restrictSignal (A j) f) (restrictSignal (summandDifference S (A j)) g) n := by
  classical
  let frow := fun j => restrictSignal (A j) f
  let grow := fun j => restrictSignal (summandDifference S (A j)) g
  change ∀ n ∈ S, cyclicConvolution f g n = ∑ j ∈ R, cyclicConvolution (frow j) (grow j) n
  intro n hn
  unfold cyclicConvolution
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← hpartition a, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases ha : a ∈ A j
  · have hx : n - a ∈ summandDifference S (A j) :=
      Finset.mem_image₂.mpr ⟨n, hn, a, ha, rfl⟩
    simp [frow, grow, restrictSignal, ha, hx]
  · simp [frow, grow, restrictSignal, ha]

/-- Keep the second signal's energy on each reflected cell separately.
A summand cell contributes zero when the second signal vanishes on its reflected cell. -/
theorem local_convolution_energy_le_of_cell_energies {ι : Type*} [DecidableEq ι]
    (R : Finset ι) (S : Finset (ZMod q)) (A : ι → Finset (ZMod q))
    (f g : ZMod q → ℂ) (B : ι → ℝ)
    (hpartition : ∀ a, ∑ j ∈ R, restrictSignal (A j) f a = f a)
    (hB : ∀ j ∈ R, 0 ≤ B j)
    (hFourier : ∀ j ∈ R, ∀ t, ‖ZMod.dft (restrictSignal (A j) f) t‖ ≤ B j) :
    (∑ n ∈ S, Complex.normSq (cyclicConvolution f g n)) ≤
      (∑ j ∈ R, B j * Real.sqrt (∑ x ∈ summandDifference S (A j), Complex.normSq (g x))) ^ 2 := by
  have hnorm := local_norm_le_of_sum_convolutions R S (cyclicConvolution f g)
    (fun j => restrictSignal (A j) f) (fun j => restrictSignal (summandDifference S (A j)) g) B
    (convolution_eq_sum_on_window R S A f g hpartition) hB hFourier
  have henergy := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [restricted_norm_sq] at henergy
  have hrow (j : ι) : ‖energyVector (restrictSignal (summandDifference S (A j)) g)‖ =
      Real.sqrt (∑ x ∈ summandDifference S (A j), Complex.normSq (g x)) := by
    rw [← restricted_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  simpa only [hrow] using henergy

/-- Localize one input to summand blocks and bound the other by their
overlap multiplicity after reflection across the output window. -/
theorem local_convolution_energy_le_of_short_summand_bounds {ι : Type*} [DecidableEq ι]
    (R : Finset ι) (S : Finset (ZMod q)) (A : ι → Finset (ZMod q))
    (f g : ZMod q → ℂ) (B : ι → ℝ) (K : ℕ)
    (hpartition : ∀ a, ∑ j ∈ R, restrictSignal (A j) f a = f a)
    (hmultiplicity : ∀ x, (R.filter (fun j => x ∈ summandDifference S (A j))).card ≤ K)
    (hB : ∀ j ∈ R, 0 ≤ B j)
    (hFourier : ∀ j ∈ R, ∀ t, ‖ZMod.dft (restrictSignal (A j) f) t‖ ≤ B j) :
    (∑ n ∈ S, Complex.normSq (cyclicConvolution f g n)) ≤
      (∑ j ∈ R, B j ^ 2) * ((K : ℝ) * ∑ n : ZMod q, Complex.normSq (g n)) := by
  classical
  let frow := fun j => restrictSignal (A j) f
  let grow := fun j => restrictSignal (summandDifference S (A j)) g
  have hsum : ∀ n ∈ S, cyclicConvolution f g n =
      ∑ j ∈ R, cyclicConvolution (frow j) (grow j) n :=
    convolution_eq_sum_on_window R S A f g hpartition
  have hg : (∑ j ∈ R, ∑ n : ZMod q, Complex.normSq (grow j n)) ≤
      (K : ℝ) * ∑ n : ZMod q, Complex.normSq (g n) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ => ?_
    calc
      _ = ∑ j ∈ R.filter (fun j => n ∈ summandDifference S (A j)), Complex.normSq (g n) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hn : n ∈ summandDifference S (A j) <;> simp [grow, restrictSignal, hn]
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hmultiplicity n)
          (Complex.normSq_nonneg _)
  exact (local_energy_le_of_sum_convolutions R S (cyclicConvolution f g)
    frow grow B hsum hB hFourier).trans
    (mul_le_mul_of_nonneg_left hg (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- Set a cyclic signal to zero beyond the chosen representatives. -/
noncomputable def truncateSignal (L : ℕ) (f : ZMod q → ℂ) (x : ZMod q) : ℂ :=
  if x.val ≤ L then f x else 0

def shortSummandCell (L w j : ℕ) : Finset (ZMod q) :=
  Finset.univ.filter (fun a => a.val ≤ L ∧ a.val / w = j)

theorem short_cells_partition_truncated (L w : ℕ) (f : ZMod q → ℂ) (a : ZMod q) :
    (∑ j ∈ Finset.range (L / w + 1), restrictSignal (shortSummandCell L w j) (truncateSignal L f) a) =
      truncateSignal L f a := by
  by_cases ha : a.val ≤ L
  · have hj : a.val / w ∈ Finset.range (L / w + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right ha))
    rw [Finset.sum_eq_single_of_mem (a.val / w) hj]
    · simp [restrictSignal, shortSummandCell, ha]
    · intro j _ hjne
      simp [restrictSignal, shortSummandCell, ha, Ne.symm hjne]
  · simp [truncateSignal, ha, restrictSignal]

/-- The reflected width-`w` output window meets at most two of the
width-`w` summand cells. The padding excludes modular aliasing. -/
theorem short_cells_reflected_multiplicity_le_two {b w L : ℕ} (hw : 0 < w)
    (hL : b + w ≤ L) (hq : 2 * L < q) (S : Finset ℕ) (hS : S ⊆ Finset.Ico b (b + w))
    (x : ZMod q) :
    ((Finset.range (L / w + 1)).filter fun j =>
      x ∈ summandDifference (S.image (fun n : ℕ => (n : ZMod q))) (shortSummandCell L w j)).card ≤ 2 := by
  classical
  let active := (Finset.range (L / w + 1)).filter fun j =>
    x ∈ summandDifference (S.image (fun n : ℕ => (n : ZMod q))) (shortSummandCell L w j)
  change active.card ≤ 2
  have witness {j : ℕ} (hj : j ∈ active) :
      ∃ n : ℕ, ∃ a : ZMod q, n ∈ Finset.Ico b (b + w) ∧
        a.val ≤ L ∧ a.val / w = j ∧ (n : ZMod q) - a = x := by
    obtain ⟨y, hy, a, ha, hxy⟩ := Finset.mem_image₂.mp (Finset.mem_filter.mp hj).2
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hy
    have ha' : a.val ≤ L ∧ a.val / w = j := by simpa [shortSummandCell] using ha
    exact ⟨n, a, hS hn, ha'.1, ha'.2, hxy⟩
  have close {i j : ℕ} (hi : i ∈ active) (hj : j ∈ active) : j ≤ i + 1 := by
    obtain ⟨n₁, a₁, hn₁, hL₁, he₁, hx₁⟩ := witness hi
    obtain ⟨n₂, a₂, hn₂, hL₂, he₂, hx₂⟩ := witness hj
    obtain ⟨hb₁, ht₁⟩ := Finset.mem_Ico.mp hn₁
    obtain ⟨hb₂, ht₂⟩ := Finset.mem_Ico.mp hn₂
    have hsame : (n₁ : ZMod q) - a₁ = (n₂ : ZMod q) - a₂ := hx₁.trans hx₂.symm
    have hcast : ((n₁ + a₂.val : ℕ) : ZMod q) = ((n₂ + a₁.val : ℕ) : ZMod q) := by
      simp only [Nat.cast_add, ZMod.natCast_zmod_val]
      calc
        _ = ((n₁ : ZMod q) - a₁ + a₂) + a₁ := by abel
        _ = ((n₂ : ZMod q) - a₂ + a₂) + a₁ := by rw [hsame]
        _ = _ := by abel
    have hab : n₁ + a₂.val = n₂ + a₁.val := by
      have hq₁ : n₁ + a₂.val < q := by omega
      have hq₂ : n₂ + a₁.val < q := by omega
      simpa only [ZMod.val_natCast_of_lt hq₁, ZMod.val_natCast_of_lt hq₂] using
        congrArg ZMod.val hcast
    have ha₁ : a₁.val < (a₁.val / w + 1) * w :=
      (Nat.div_lt_iff_lt_mul hw).mp (Nat.lt_succ_self _)
    have ha₂ : a₂.val < (a₁.val / w + 2) * w := by
      rw [show a₁.val / w + 2 = (a₁.val / w + 1) + 1 by omega, Nat.add_mul, one_mul]
      omega
    have hdiv₂ := (Nat.div_lt_iff_lt_mul hw).mpr ha₂
    omega
  by_cases hactive : active.Nonempty
  · let lo := active.min' hactive
    have hlo : lo ∈ active := Finset.min'_mem active hactive
    have hs : active ⊆ ({lo, lo + 1} : Finset ℕ) := by
      intro j hj
      have hlow : lo ≤ j := Finset.min'_le active j hj
      have hhigh := close hlo hj
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    exact (Finset.card_le_card hs).trans (by simp)
  · simp [Finset.not_nonempty_iff_eq_empty.mp hactive]

/-- Equal-width cells give an energy bound with overlap constant two when
the representatives of the summands and outputs fit below half the modulus. -/
theorem short_window_convolution_energy_le {b w L : ℕ} (hw : 0 < w)
    (hL : b + w ≤ L) (hq : 2 * L < q)
    (S : Finset ℕ) (hS : S ⊆ Finset.Ico b (b + w))
    (f g : ZMod q → ℂ) (B : ℕ → ℝ)
    (hB : ∀ j ∈ Finset.range (L / w + 1), 0 ≤ B j)
    (hFourier : ∀ j ∈ Finset.range (L / w + 1), ∀ t,
      ‖ZMod.dft (restrictSignal (shortSummandCell L w j) (truncateSignal L f)) t‖ ≤ B j) :
    (∑ n ∈ S.image (fun n : ℕ => (n : ZMod q)),
        Complex.normSq (cyclicConvolution (truncateSignal L f) g n)) ≤
      (∑ j ∈ Finset.range (L / w + 1), B j ^ 2) *
        (2 * ∑ n : ZMod q, Complex.normSq (g n)) := by
  simpa using (local_convolution_energy_le_of_short_summand_bounds
    (Finset.range (L / w + 1)) (S.image (fun n : ℕ => (n : ZMod q)))
    (shortSummandCell L w) (truncateSignal L f) g B 2
    (short_cells_partition_truncated L w f)
    (short_cells_reflected_multiplicity_le_two hw hL hq S hS) hB hFourier)

end GoldbachCircleToolkit.ShortWindowConvolution
