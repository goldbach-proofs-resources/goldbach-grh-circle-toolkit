/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite dual sampling, clipping and counting at common shifts. -/
namespace GoldbachCircleToolkit.ShiftSampling

/-! Finite sampling by a bandwise dual majorant. No spacing within a band is required. -/
namespace Bands
open Finset
open scoped ComplexConjugate

variable {α τ H : Type*} [Fintype α] [Fintype τ] [DecidableEq τ] [Fintype H]
    (b : α → τ) (p : α → ℂ) {D L : ℝ}

/-- A band majorant and a per-band square mass suffice, without a pointwise weight bound. -/
theorem weighted (z : α → ℂ) (M : τ → ℝ)
    (hp : ∀ t, ∑ i with b i = t, ‖p i‖ ^ 2 ≤ D)
    (hm : ∀ t, 0 ≤ M t) (hz : ∀ i, ‖z i‖ ^ 2 ≤ M (b i)) :
    ∑ i, ‖z i * p i‖ ^ 2 ≤ D * ∑ t, M t := by
  have hc : ∀ i ∈ univ, b i ∈ univ := fun _ _ => mem_univ _
  rw [← sum_fiberwise_of_maps_to hc (fun i => ‖z i * p i‖ ^ 2), mul_sum]
  refine sum_le_sum fun t _ => le_trans ?_ (mul_le_mul_of_nonneg_right (hp t) (hm t))
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [norm_mul, mul_pow, mul_comm]
  exact mul_le_mul_of_nonneg_left ((hz i).trans_eq (congrArg M (mem_filter.mp hi).2))
    (sq_nonneg _)

/-- A dual majorant with total cost L gives the weighted sampling estimate. -/
theorem sampling (K : H → α → ℂ) (x : α → ℂ)
    (hD : 0 ≤ D) (hL : 0 ≤ L)
    (hp : ∀ t, ∑ i with b i = t, ‖p i‖ ^ 2 ≤ D)
    (dual : ∀ a : H → ℂ, ∃ M : τ → ℝ, (∀ t, 0 ≤ M t) ∧
      (∀ i, ‖∑ h, a h * K h i‖ ^ 2 ≤ M (b i)) ∧
      ∑ t, M t ≤ L * ∑ h, ‖a h‖ ^ 2) :
    ∑ h, ‖∑ i, K h i * p i * x i‖ ^ 2 ≤ D * L * ∑ i, ‖x i‖ ^ 2 := by
  let y (h : H) := ∑ i, K h i * p i * x i
  let A := ∑ h, ‖y h‖ ^ 2
  let z (i : α) := ∑ h, conj (y h) * K h i
  obtain ⟨M, hm, hz, hsum⟩ := dual (fun h => conj (y h))
  simp only [Complex.norm_conj] at hsum
  have hw : ∑ i, ‖z i * p i‖ ^ 2 ≤ D * (L * A) :=
    (weighted b p z M hp hm hz).trans (mul_le_mul_of_nonneg_left hsum hD)
  have he : (∑ i, z i * p i * x i) = ∑ h, y h * conj (y h) := by
    simp only [z, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun h _ => ?_
    rw [mul_comm (y h), show y h = ∑ i, K h i * p i * x i from rfl, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have hr : (∑ i, z i * p i * x i).re = A := by
    rw [he]
    simp only [Complex.re_sum, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, A]
  have ha : 0 ≤ A := sum_nonneg fun _ _ => sq_nonneg _
  change A ≤ _
  rcases ha.eq_or_lt with h0 | hpos
  · rw [← h0]
    exact mul_nonneg (mul_nonneg hD hL) (sum_nonneg fun _ _ => sq_nonneg _)
  have hle := hr.ge.trans ((Complex.re_le_norm _).trans (norm_sum_le _ _))
  simp only [norm_mul] at hle
  have hs := (pow_le_pow_left₀ ha hle 2).trans
    (sum_mul_sq_le_sq_mul_sq univ (fun i => ‖z i‖ * ‖p i‖) (fun i => ‖x i‖))
  simp only [norm_mul] at hw
  apply le_of_mul_le_mul_left _ hpos
  rw [← sq]
  refine (hs.trans (mul_le_mul_of_nonneg_right hw
    (sum_nonneg fun _ _ => sq_nonneg _))).trans_eq ?_
  ring

end Bands

/-! Combining row energies at common shifts. No row mass needs to be inverted. -/
namespace Rows
open Finset

variable {V H : Type*} (s : Finset V) (t : Finset H) (P e : V → ℝ)
    (z b : V → H → ℂ) {D N Q E : ℝ}
    (hD : 0 ≤ D) (hP : ∀ v ∈ s, 0 ≤ P v) (he : ∀ v ∈ s, 0 ≤ e v)
    (hN : ∑ v ∈ s, P v ≤ N) (hQ : ∑ v ∈ s, e v ≤ Q)
    (hz : ∀ v ∈ s, ∑ h ∈ t, ‖z v h‖ ^ 2 ≤ D * P v * e v)
    (hb : ∀ h ∈ t, ∑ v ∈ s, ‖b v h‖ ≤ E)

include hD hP he hN hQ hz

/-- Aggregate finite row energies without dividing by any row mass. -/
theorem main_energy :
    ∑ h ∈ t, (∑ v ∈ s, ‖z v h‖) ^ 2 ≤ D * N * Q := by
  let f (h : H) := ∑ v ∈ s, ‖z v h‖
  let L := ∑ h ∈ t, f h ^ 2
  have hL : 0 ≤ L := sum_nonneg fun _ _ => sq_nonneg _
  have hN' := (sum_nonneg hP).trans hN
  have hQ' := (sum_nonneg he).trans hQ
  change L ≤ _
  rcases hL.eq_or_lt with h | h
  · exact h.symm.le.trans (mul_nonneg (mul_nonneg hD hN') hQ')
  apply le_of_mul_le_mul_right _ h
  have hx : L = ∑ v ∈ s, ∑ i ∈ t, ‖z v i‖ * f i := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => by rw [← sum_mul, sq]
  calc
    L * L = (∑ v ∈ s, ∑ i ∈ t, ‖z v i‖ * f i) ^ 2 := by rw [← hx, sq]
    _ ≤ (∑ v ∈ s, P v) * ∑ v ∈ s, D * e v * L := by
      refine sum_sq_le_sum_mul_sum_of_sq_le_mul s hP
        (fun v hv => mul_nonneg (mul_nonneg hD (he v hv)) hL) ?_
      intro v hv
      refine (sum_mul_sq_le_sq_mul_sq t (fun i => ‖z v i‖) f).trans ?_
      exact (mul_le_mul_of_nonneg_right (hz v hv) hL).trans_eq (by ring)
    _ = D * (∑ v ∈ s, P v) * (∑ v ∈ s, e v) * L := by
      rw [← sum_mul, ← mul_sum]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left hN hD) hQ (sum_nonneg he)
        (mul_nonneg hD hN')) hL

include hb

omit hD hP he hN hQ hz in
private theorem pointwise (h : H) (hh : h ∈ t) :
    ∑ v ∈ s, ‖z v h + b v h‖ ≤ (∑ v ∈ s, ‖z v h‖) + E := by
  refine (sum_le_sum fun v (_ : v ∈ s) => norm_add_le (z v h) (b v h)).trans ?_
  rw [sum_add_distrib]
  exact add_le_add_right (hb h hh) _

/-- Above the uniform error floor, counting needs no term proportional to the shift count. -/
theorem exceptional_sharp {τ : ℝ} (hτ : E ≤ τ) :
    ((t.filter fun h => τ ≤ ∑ v ∈ s, ‖z v h + b v h‖).card : ℝ) * (τ - E) ^ 2 ≤
      D * N * Q := by
  rw [← nsmul_eq_mul, ← sum_const]
  refine le_trans ?_ (main_energy s t P e z hD hP he hN hQ hz)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset
    (fun h => τ ≤ ∑ v ∈ s, ‖z v h + b v h‖) t) fun _ _ _ => sq_nonneg _)
  refine sum_le_sum fun h hh => pow_le_pow_left₀ (sub_nonneg.mpr hτ) ?_ 2
  exact sub_le_iff_le_add.mpr ((mem_filter.mp hh).2.trans
    (pointwise s t z b hb h (mem_filter.mp hh).1))

end Rows


/-! Recover a quadratic budget and a uniform remainder from nonnegative dual tests. -/
namespace Clip
open Finset
variable {I : Type*} [Fintype I] {A B : ℝ}

/-- Nonnegative tests detect the square energy of the positive excess above B. -/
theorem excess_energy (f : I → ℝ)
    (dual : ∀ a : I → ℝ, (∀ i, 0 ≤ a i) →
      ∑ i, a i * f i ≤ A * Real.sqrt (∑ i, a i ^ 2) + B * ∑ i, a i) :
    ∑ i, (max (f i - B) 0) ^ 2 ≤ A ^ 2 := by
  let a (i : I) := max (f i - B) 0
  let S := ∑ i, a i ^ 2
  have hS : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
  have he : ∑ i, a i * f i = S + B * ∑ i, a i := by
    unfold S
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold a
    rcases le_total (f i - B) 0 with hi | hi
    · rw [max_eq_right hi]
      ring
    rw [max_eq_left hi]
    ring
  have h := dual a (fun i => le_max_right _ _)
  rw [he] at h
  change S ≤ _
  linarith only [h, sq_nonneg (A - Real.sqrt S), Real.sq_sqrt hS]

/-- For nonnegative data and cap, clipping also gives a nonnegative remainder. -/
theorem decompose (f : I → ℝ) (hf : ∀ i, 0 ≤ f i) (hB : 0 ≤ B)
    (dual : ∀ a : I → ℝ, (∀ i, 0 ≤ a i) →
      ∑ i, a i * f i ≤ A * Real.sqrt (∑ i, a i ^ 2) + B * ∑ i, a i) :
    (∑ i, (max (f i - B) 0) ^ 2 ≤ A ^ 2) ∧
      ∀ i, f i = max (f i - B) 0 + min (f i) B ∧ 0 ≤ min (f i) B ∧ min (f i) B ≤ B := by
  refine ⟨excess_energy f dual, fun i =>
    ⟨?_, le_min (hf i) hB, min_le_right _ _⟩⟩
  rcases le_total (f i) B with hi | hi
  · rw [max_eq_right (sub_nonpos.mpr hi), min_eq_left hi, zero_add]
  rw [max_eq_left (sub_nonneg.mpr hi), min_eq_right hi, sub_add_cancel]

/-- Split the complex values themselves, preserving the original phase. -/
theorem complex_split (z : I → ℂ) (hB : 0 ≤ B)
    (dual : ∀ a : I → ℝ, (∀ i, 0 ≤ a i) →
      ∑ i, a i * ‖z i‖ ≤ A * Real.sqrt (∑ i, a i ^ 2) + B * ∑ i, a i) :
    ∃ u r : I → ℂ, (∀ i, z i = u i + r i) ∧ (∑ i, ‖u i‖ ^ 2 ≤ A ^ 2) ∧
      (∀ i, ‖r i‖ ≤ B) := by
  let d (i : I) := z i / (‖z i‖ : ℂ)
  let u (i : I) := (max (‖z i‖ - B) 0 : ℝ) • d i
  let r (i : I) := (min ‖z i‖ B : ℝ) • d i
  obtain ⟨hs, hr⟩ := decompose (fun i => ‖z i‖) (fun _ => norm_nonneg _) hB dual
  have hd (i : I) : ‖d i‖ ≤ 1 := by
    unfold d
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    rcases (norm_nonneg (z i)).eq_or_lt with h | h
    · simp [← h]
    rw [div_self h.ne']
  refine ⟨u, r, fun i => ?_, le_trans (sum_le_sum fun i _ => ?_) hs, fun i => ?_⟩
  · unfold u r d
    rw [← add_smul, ← (hr i).1, Complex.real_smul]
    by_cases h : z i = 0
    · simp [h]
    exact (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h))).symm
  · apply pow_le_pow_left₀ (norm_nonneg _)
    unfold u
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact mul_le_of_le_one_right (le_max_right _ _) (hd i)
  · unfold r
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hr i).2.1]
    exact (mul_le_of_le_one_right (hr i).2.1 (hd i)).trans (hr i).2.2

end Clip

/-! Weak bounds for shifts selected independently by each row.
Only the aggregate lower bound needs a nonnegative threshold. -/
namespace Restricted
open Finset

variable {V H : Type*} (s : Finset V) (t : Finset H) (P e : V → ℝ)
    (f : V → H → ℝ) {D B N Q τ : ℝ}
    (hD : 0 ≤ D) (hB : 0 ≤ B) (hP : ∀ v ∈ s, 0 ≤ P v) (he : ∀ v ∈ s, 0 ≤ e v)
    (hN : ∑ v ∈ s, P v ≤ N) (hQ : ∑ v ∈ s, e v ≤ Q)
    (hτ : 0 ≤ τ)

include hD hB hP he hN hQ hτ

/-- Equal-size subsets may vary with the row. Only the total selected sum needs a lower bound. -/
theorem selected {m : ℕ} (hm : 0 < m)
    (hrow : ∀ v ∈ s, ∀ A : Finset H, A ⊆ t → A.card = m →
      (∑ h ∈ A, f v h) ^ 2 ≤ P v * e v * (D * m + B * (m : ℝ) ^ 2))
    (F : V → Finset H) (hF : ∀ v ∈ s, F v ⊆ t) (hc : ∀ v ∈ s, (F v).card = m)
    (hl : (m : ℝ) * τ ≤ ∑ v ∈ s, ∑ h ∈ F v, f v h) :
    (m : ℝ) * (τ ^ 2 - N * Q * B) ≤ N * Q * D := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  let K := D * m + B * (m : ℝ) ^ 2
  have hK : 0 ≤ K := add_nonneg (mul_nonneg hD hm'.le) (mul_nonneg hB (sq_nonneg _))
  have hu : ((m : ℝ) * τ) ^ 2 ≤ N * Q * K := by
    calc
      _ ≤ (∑ v ∈ s, ∑ h ∈ F v, f v h) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hm'.le hτ) hl 2
      _ ≤ (∑ v ∈ s, P v) * ∑ v ∈ s, e v * K := by
        refine sum_sq_le_sum_mul_sum_of_sq_le_mul s hP
          (fun v hv => mul_nonneg (he v hv) hK) ?_
        intro v hv
        rw [← mul_assoc]
        exact hrow v hv (F v) (hF v hv) (hc v hv)
      _ ≤ _ := by
        rw [← sum_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hN hQ (sum_nonneg he) ((sum_nonneg hP).trans hN)) hK
  apply le_of_mul_le_mul_left _ hm'
  unfold K at hu
  linarith only [hu]

/-- Restricted subset estimates bound the number of common large shifts. -/
theorem exceptional
    (hrow : ∀ v ∈ s, ∀ A : Finset H, A ⊆ t →
      (∑ h ∈ A, f v h) ^ 2 ≤ P v * e v * (D * A.card + B * (A.card : ℝ) ^ 2)) :
    ((t.filter fun h => τ ≤ ∑ v ∈ s, f v h).card : ℝ) * (τ ^ 2 - N * Q * B) ≤
      N * Q * D := by
  let A := t.filter fun h => τ ≤ ∑ v ∈ s, f v h
  change (A.card : ℝ) * _ ≤ _
  rcases Nat.eq_zero_or_pos A.card with h | h
  · rw [h, Nat.cast_zero, zero_mul]
    exact mul_nonneg (mul_nonneg ((sum_nonneg hP).trans hN) ((sum_nonneg he).trans hQ)) hD
  refine selected s t P e f hD hB hP he hN hQ hτ h ?_ (fun _ => A)
    (fun _ _ => filter_subset _ _) (fun _ _ => rfl) ?_
  · intro v hv T hT hc
    rw [← hc]
    exact hrow v hv T hT
  · rw [sum_comm, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun _ hh => (mem_filter.mp hh).2

end Restricted

open Finset

/-- Allow different partitions in each row and charge the summed error against the threshold. -/
theorem exceptional_shifts {V H α B : Type*} [Fintype H] [Fintype α] [Fintype B]
    [DecidableEq B] (s : Finset V) (P e : V → ℝ) (b : V → α → B)
    (p x : V → α → ℂ) (K : V → H → α → ℂ) (err : V → H → ℂ)
    {D L N Q E τ : ℝ} (hD : 0 ≤ D) (hL : 0 ≤ L)
    (hP : ∀ v ∈ s, 0 ≤ P v) (hN : ∑ v ∈ s, P v ≤ N) (hQ : ∑ v ∈ s, e v ≤ Q)
    (hp : ∀ v ∈ s, ∀ t, ∑ i with b v i = t, ‖p v i‖ ^ 2 ≤ D * P v)
    (hx : ∀ v ∈ s, ∑ i, ‖x v i‖ ^ 2 ≤ e v)
    (dual : ∀ v ∈ s, ∀ a : H → ℂ, ∃ M : B → ℝ, (∀ t, 0 ≤ M t) ∧
      (∀ i, ‖∑ h, a h * K v h i‖ ^ 2 ≤ M (b v i)) ∧
      ∑ t, M t ≤ L * ∑ h, ‖a h‖ ^ 2)
    (herr : ∀ h, ∑ v ∈ s, ‖err v h‖ ≤ E) (hτ : E ≤ τ) :
    (τ - E) ^ 2 * ((univ.filter fun h =>
      τ ≤ ∑ v ∈ s, ‖(∑ i, K v h i * p v i * x v i) + err v h‖).card : ℝ) ≤
      (D * L) * N * Q := by
  let z (v : V) (h : H) := ∑ i, K v h i * p v i * x v i
  have he : ∀ v ∈ s, 0 ≤ e v := fun v hv =>
    (sum_nonneg fun _ _ => sq_nonneg _).trans (hx v hv)
  have hz : ∀ v ∈ s, ∑ h, ‖z v h‖ ^ 2 ≤ (D * L) * P v * e v := by
    intro v hv
    have hd := mul_nonneg hD (hP v hv)
    refine (Bands.sampling (b v) (p v) (K v) (x v) hd hL
      (hp v hv) (dual v hv)).trans ?_
    rw [mul_right_comm D L (P v)]
    exact mul_le_mul_of_nonneg_left (hx v hv) (mul_nonneg hd hL)
  rw [mul_comm]
  exact Rows.exceptional_sharp s univ P e z err (mul_nonneg hD hL)
    hP he hN hQ hz (fun h _ => herr h) hτ

/-- The linear part of a row's dual bound costs only a shift in the threshold. -/
theorem clipped_exceptional {V H : Type*} [Fintype V] [Fintype H]
    (P e A B : V → ℝ) (z : V → H → ℂ) {D N Q E τ : ℝ}
    (hD : 0 ≤ D) (hP : ∀ v, 0 ≤ P v) (he : ∀ v, 0 ≤ e v) (hB : ∀ v, 0 ≤ B v)
    (hN : ∑ v, P v ≤ N) (hQ : ∑ v, e v ≤ Q) (hE : ∑ v, B v ≤ E)
    (hA : ∀ v, (A v) ^ 2 ≤ D * P v * e v)
    (dual : ∀ v, ∀ a : H → ℝ, (∀ h, 0 ≤ a h) →
      ∑ h, a h * ‖z v h‖ ≤ A v * Real.sqrt (∑ h, a h ^ 2) + B v * ∑ h, a h)
    (hτ : E ≤ τ) :
    (τ - E) ^ 2 * ((univ.filter fun h => τ ≤ ∑ v, ‖z v h‖).card : ℝ) ≤ D * N * Q := by
  choose u r hu using fun v => Clip.complex_split (z v) (hB v) (dual v)
  have hz (v : V) (h : H) : z v h = u v h + r v h := (hu v).1 h
  simp only [hz]
  rw [mul_comm]
  exact Rows.exceptional_sharp univ univ P e u r hD
    (fun v _ => hP v) (fun v _ => he v) hN hQ
    (fun v _ => (hu v).2.1.trans (hA v))
    (fun h _ => (sum_le_sum fun v _ => (hu v).2.2 h).trans hE) hτ

end GoldbachCircleToolkit.ShiftSampling
