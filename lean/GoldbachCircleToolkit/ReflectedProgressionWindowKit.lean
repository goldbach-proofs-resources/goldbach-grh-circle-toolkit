import GoldbachCircleToolkit.AbelSummationKit
import GoldbachCircleToolkit.ResidueClassCountKit

/-!
# Affine reflection of progression windows

The map `r ↦ N - s * r` sends a clipped row window in the class `c` modulo `k`
to a clipped progression in the class `N - s * c` modulo `s * k`. The inverse
is `(N - n) / s`. The weighted comparison uses an interval estimate in this
progression and pays the variation of the weight in the original row coordinate.
-/

open Finset
open scoped Classical

namespace GoldbachCircleToolkit.ReflectedProgressionWindow

def lower (N s lo U : ℕ) : ℕ := max lo (N - s * U)

def upper (N s lo hi L U : ℕ) : ℕ := max (lower N s lo U) (min hi (N - s * L))

def rows (N s k c lo hi L U : ℕ) : Finset ℕ :=
  (Ico L U).filter (fun r => (r ≡ c [MOD k]) ∧ lo < N - s * r ∧ N - s * r ≤ hi)

def progression (d b lo hi : ℕ) : Finset ℕ := (Ioc lo hi).filter (fun n => n ≡ b [MOD d])

theorem reflected_modEq_iff (N s k r c : ℕ) (hs : 0 < s) (hr : s * r ≤ N) (hc : s * c ≤ N) :
    (N - s * r ≡ N - s * c [MOD s * k]) ↔ r ≡ c [MOD k] := by
  constructor
  · intro he
    apply Nat.ModEq.mul_left_cancel' hs.ne'
    have hh := Nat.ModEq.sub_left (Nat.sub_le N (s * r)) (Nat.sub_le N (s * c)) he
    rw [Nat.sub_sub_self hr, Nat.sub_sub_self hc] at hh
    exact hh
  · intro he
    exact Nat.ModEq.sub_left hr hc (he.mul_left' s)

/-- Exact weighted transport, including empty windows and endpoints beyond the reflection. -/
theorem sum_rows_eq {M : Type*} [AddCommMonoid M] (N s k c lo hi L U : ℕ) (hs : 0 < s)
    (hc : s * c ≤ N) (f : ℕ → ℕ → M) :
    ∑ r ∈ rows N s k c lo hi L U, f r (N - s * r) =
      ∑ n ∈ progression (s * k) (N - s * c) (lower N s lo U) (upper N s lo hi L U),
        f ((N - n) / s) n := by
  apply sum_bij (fun r _ => N - s * r)
  · intro r hr
    obtain ⟨hLU, hrc, hlo, hhi⟩ := mem_filter.mp hr
    obtain ⟨hL, hU⟩ := mem_Ico.mp hLU
    have hrn : s * r < N := by omega
    have hsub : N - s * U < N - s * r := by
      have hprod := Nat.mul_lt_mul_of_pos_left hU hs
      omega
    have hsup : N - s * r ≤ N - s * L := Nat.sub_le_sub_left (Nat.mul_le_mul_left s hL) N
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨max_lt hlo hsub,
      (le_min hhi hsup).trans (le_max_right _ _)⟩, (reflected_modEq_iff N s k r c hs hrn.le hc).mpr hrc⟩
  · intro r hr t ht he
    have hrn : s * r ≤ N := by have := (mem_filter.mp hr).2.2.1; omega
    have htn : s * t ≤ N := by have := (mem_filter.mp ht).2.2.1; omega
    exact Nat.eq_of_mul_eq_mul_left hs (by omega)
  · intro n hn
    obtain ⟨hn, hnc⟩ := mem_filter.mp hn
    obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hn
    have hhi' : n ≤ min hi (N - s * L) := (le_max_iff.mp hhi).resolve_left (not_le_of_gt hlo)
    have hnN : n ≤ N := (le_min_iff.mp hhi').2.trans (Nat.sub_le _ _)
    have hdiv : s ∣ N - n := by
      have he := Nat.ModEq.sub_left hnN (Nat.sub_le N (s * c)) hnc
      rw [Nat.sub_sub_self hc] at he
      exact (he.dvd_iff (dvd_mul_right s k)).mpr (dvd_mul_right s c)
    let r := (N - n) / s
    have hre : s * r = N - n := Nat.mul_div_cancel' hdiv
    have hrN : s * r ≤ N := hre.le.trans (Nat.sub_le _ _)
    have hnr : N - s * r = n := by rw [hre, Nat.sub_sub_self hnN]
    have hLr : L ≤ r := by
      apply Nat.le_of_mul_le_mul_left (c := s) _ hs
      have hp := (le_min_iff.mp hhi').2
      have hn0 : 0 < n := (Nat.zero_le _).trans_lt hlo
      omega
    have hrU : r < U := by
      have hU := (le_max_right lo (N - s * U)).trans_lt hlo
      by_contra! hRU
      have hprod := Nat.mul_le_mul_left s hRU
      omega
    have hwindow : lo < N - s * r ∧ N - s * r ≤ hi := by
      rw [hnr]
      exact ⟨(le_max_left lo (N - s * U)).trans_lt hlo, (le_min_iff.mp hhi').1⟩
    have hrc := (reflected_modEq_iff N s k r c hs hrN hc).mp (by rw [hnr]; exact hnc)
    exact ⟨r, mem_filter.mpr ⟨mem_Ico.mpr ⟨hLr, hrU⟩, hrc, hwindow⟩, hnr⟩
  · intro r hr
    have hrn : s * r ≤ N := by have := (mem_filter.mp hr).2.2.1; omega
    rw [Nat.sub_sub_self hrn, Nat.mul_div_cancel_left _ hs]

/-- The endpoint norm plus ordinary discrete variation on a half-open row interval. -/
noncomputable def variation (w : ℕ → ℂ) (L U : ℕ) : ℝ :=
  if L < U then ‖w (U - 1)‖ + ∑ r ∈ Ico L (U - 1), ‖w (r + 1) - w r‖ else 0

theorem variation_mono_left (w : ℕ → ℂ) {L₁ L₂ U : ℕ} (h : L₁ ≤ L₂) :
    variation w L₂ U ≤ variation w L₁ U := by
  unfold variation
  by_cases h₂ : L₂ < U
  · rw [ite_eq_left h₂, ite_eq_left (h.trans_lt h₂)]
    apply add_le_add_right
    exact sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_left h) (fun _ _ _ => norm_nonneg _)
  · rw [ite_eq_right h₂]
    split_ifs <;> positivity

/-- Uniform unweighted error on the reflected subwindows transfers to complex
weights with the endpoint and variation cost in the original coordinate. -/
theorem norm_weighted_rows_le (N s k c lo hi L U : ℕ) (hs : 0 < s) (hc : s * c ≤ N)
    (f w : ℕ → ℂ) (E : ℝ) (hE : 0 ≤ E)
    (herr : ∀ l u, lo ≤ l → l ≤ u → u ≤ hi →
      ‖∑ n ∈ progression (s * k) (N - s * c) l u, f n‖ ≤ E) :
    ‖∑ r ∈ rows N s k c lo hi L U, f (N - s * r) * w r‖ ≤ E * variation w L U := by
  by_cases hLU : L < U
  · let a (r : ℕ) : ℂ := if (r ≡ c [MOD k]) ∧ lo < N - s * r ∧ N - s * r ≤ hi then f (N - s * r) else 0
    have hprefix (y : ℕ) (hy : y ≤ U - 1) : ‖∑ r ∈ Icc L y, a r‖ ≤ E := by
      have hI : Icc L y = Ico L (y + 1) := by ext r; simp
      rw [hI]
      change ‖∑ r ∈ Ico L (y + 1), a r‖ ≤ E
      rw [show (∑ r ∈ Ico L (y + 1), a r) = ∑ r ∈ rows N s k c lo hi L (y + 1), f (N - s * r) from by
        rw [rows, sum_filter]]
      rw [sum_rows_eq N s k c lo hi L (y + 1) hs hc (fun _ n => f n)]
      let l := lower N s lo (y + 1)
      let u := upper N s lo hi L (y + 1)
      by_cases hh : l ≤ hi
      · exact herr l u (le_max_left _ _) (le_max_left _ _) (max_le hh (min_le_left _ _))
      · have he : u = l := max_eq_left ((min_le_left _ _).trans (le_of_not_ge hh))
        change ‖∑ n ∈ progression (s * k) (N - s * c) l u, f n‖ ≤ E
        rw [he]
        simpa [progression] using hE
    have hI : Icc L (U - 1) = Ico L U := by ext r; simp only [mem_Icc, mem_Ico]; omega
    have hsum : (∑ r ∈ rows N s k c lo hi L U, f (N - s * r) * w r) =
        ∑ r ∈ Icc L (U - 1), a r * w r := by
      rw [hI, rows, sum_filter]
      apply sum_congr rfl
      intro r _
      by_cases hr : (r ≡ c [MOD k]) ∧ lo < N - s * r ∧ N - s * r ≤ hi
      · simp only [a, ite_eq_left hr]
      · simp only [a, ite_eq_right hr, zero_mul]
    rw [hsum, variation, ite_eq_left hLU]
    rw [AbelSummation.abel_discrete_Icc a w (show L ≤ U - 1 by omega), mul_add, mul_sum]
    apply (norm_sub_le _ _).trans
    apply add_le_add
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hprefix (U - 1) le_rfl) (norm_nonneg _)
    · apply (norm_sum_le _ _).trans
      exact sum_le_sum fun r hr => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hprefix r (mem_Ico.mp hr).2.le) (norm_nonneg _)
  · have hempty : Ico L U = ∅ := Ico_eq_empty_of_le (le_of_not_gt hLU)
    simp [rows, hempty, variation, hLU]

theorem abs_progression_card_sub_length (d b lo hi : ℕ) (hd : 0 < d) (hlo : lo ≤ hi) :
    |((progression d b lo hi).card : ℝ) - ((hi - lo : ℕ) : ℝ) / d| ≤ 1 := by
  let _ : NeZero d := ⟨hd.ne'⟩
  have hset : progression d b lo hi =
      (Ico (lo + 1) (lo + 1 + (hi - lo))).filter (fun n : ℕ => (n : ZMod d) ∈ ({(b : ZMod d)} : Finset (ZMod d))) := by
    ext n
    simp only [progression, mem_filter, mem_Ioc, mem_Ico, mem_singleton, ZMod.natCast_eq_natCast_iff]
    exact and_congr (and_congr (by omega) (by omega)) Iff.rfl
  rw [hset]
  simpa only [card_singleton, Nat.cast_one, mul_one] using
    ResidueClassCount.abs_card_Ico_zmod_mem_sub (lo + 1) (hi - lo) ({(b : ZMod d)} : Finset (ZMod d))

/-- Convert a continuous progression mean into a weighted, discrete reflected
mean. Rounding from interval length to the exact progression count costs `‖μ‖`. -/
theorem norm_weighted_rows_sub_mean_le (N s k c lo hi L U : ℕ) (hs : 0 < s) (hk : 0 < k)
    (hc : s * c ≤ N) (f w : ℕ → ℂ) (μ : ℂ) (E : ℝ) (hE : 0 ≤ E)
    (herr : ∀ l u, lo ≤ l → l ≤ u → u ≤ hi →
      ‖(∑ n ∈ progression (s * k) (N - s * c) l u, f n) -
        ((((u - l : ℕ) : ℝ) / (s * k : ℕ) : ℝ) : ℂ) * μ‖ ≤ E) :
    ‖∑ r ∈ rows N s k c lo hi L U, (f (N - s * r) - μ) * w r‖ ≤
      (E + ‖μ‖) * variation w L U := by
  apply norm_weighted_rows_le N s k c lo hi L U hs hc (fun n => f n - μ) w (E + ‖μ‖) (by positivity)
  intro l u hl hlu hu
  let P := progression (s * k) (N - s * c) l u
  let a := (((u - l : ℕ) : ℝ) / (s * k : ℕ) : ℝ)
  have hcount : |(P.card : ℝ) - a| ≤ 1 := abs_progression_card_sub_length _ _ _ _ (Nat.mul_pos hs hk) hlu
  change ‖∑ n ∈ P, (f n - μ)‖ ≤ _
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  have he : (∑ n ∈ P, f n) - (P.card : ℂ) * μ =
      ((∑ n ∈ P, f n) - (a : ℂ) * μ) - ((P.card : ℂ) - (a : ℂ)) * μ := by ring
  rw [he]
  refine (norm_sub_le _ _).trans (add_le_add (herr l u hl hlu hu) ?_)
  rw [norm_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right hcount (norm_nonneg _)).trans_eq (one_mul _)

end GoldbachCircleToolkit.ReflectedProgressionWindow
