/- Copyright (c) 2026 Hao Wu (@thehowiewu). Released under Apache-2.0.

The reduced-fraction kernel problem comes from @zxcipo753, toolkit issue #524, §1.
We pack intervals of variable widths to treat all denominators at once.
-/
import GoldbachCircleToolkit.FejerSamplingKit

open Finset

namespace GoldbachCircleToolkit.FareyKernelPacking

variable {ι : Type*}

private lemma width_div_le_log {d r : ℝ} (hd : 0 < d) (hr : 0 ≤ r) (hle : r ≤ d) :
    r / d ≤ 2 * (Real.log (d + r) - Real.log d) := by
  have hp : 0 < d + r := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos hd hp)
  rw [Real.log_div hd.ne' hp.ne'] at h
  have he : r / (d + r) = 1 - d / (d + r) := by field_simp; ring
  calc
    r / d ≤ 2 * (r / (d + r)) := by
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left hle hr]
    _ ≤ _ := by rw [he]; linarith

/-- Pack intervals [dᵢ, dᵢ + rᵢ] into [a,1]. Each width is at most its distance
from zero, so summing relative widths costs only a logarithm. -/
theorem sum_relative_widths_le (s : Finset ι) (d r : ι → ℝ) {a : ℝ}
    (ha : 0 < a) (ha₁ : a ≤ 1)
    (hb : ∀ i ∈ s, a ≤ d i ∧ 0 ≤ r i ∧ r i ≤ d i ∧ d i + r i ≤ 1)
    (hs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → d i ≤ d j → d i + r i ≤ d j) :
    (∑ i ∈ s, r i / d i) ≤ -2 * Real.log a := by
  classical
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h | h
    · rw [h, sum_empty]
      exact mul_nonneg_of_nonpos_of_nonpos (by norm_num) (Real.log_nonpos ha.le ha₁)
    obtain ⟨i, hi, hmin⟩ := s.exists_min_image d h
    obtain ⟨hlo, hr, hle, htop⟩ := hb i hi
    have hd := ha.trans_le hlo
    have hrec := ih (s.erase i) (erase_ssubset hi) (a := d i + r i)
      (by positivity) htop (by
        intro j hj
        obtain ⟨hne, hjs⟩ := mem_erase.mp hj
        exact ⟨hs i hi j hjs hne.symm (hmin j hjs), (hb j hjs).2⟩)
      (fun j hj k hk => hs j (mem_of_mem_erase hj) k (mem_of_mem_erase hk))
    rw [← add_sum_erase _ _ hi]
    linarith [width_div_le_log hd hr hle, Real.log_le_log ha hlo]

private lemma half_sum (s : Finset ι) (t r : ι → ℝ) {a : ℝ}
    (ha : 0 < a) (ha₁ : a ≤ 1)
    (hb : ∀ i ∈ s, a ≤ r i ∧ r i ≤ t i ∧ t i ≤ 1 / 2)
    (hs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → r i + r j ≤ |t i - t j|) :
    (∑ i ∈ s, r i / |t i|) ≤ -2 * Real.log a := by
  have he : ∑ i ∈ s, r i / |t i| = ∑ i ∈ s, r i / t i := by
    refine sum_congr rfl fun i hi => ?_
    rw [abs_of_pos (ha.trans_le ((hb i hi).1.trans (hb i hi).2.1))]
  rw [he]
  refine sum_relative_widths_le s t r ha ha₁ ?_ ?_
  · intro i hi
    obtain ⟨h₁, h₂, h₃⟩ := hb i hi
    exact ⟨h₁.trans h₂, ha.le.trans h₁, h₂, by linarith⟩
  · intro i hi j hj hne ht
    have hf := hs i hi j hj hne
    rw [abs_of_nonpos (sub_nonpos.mpr ht)] at hf
    linarith [(hb j hj).1]

private lemma far_sum (s : Finset ι) (t r : ι → ℝ) {a : ℝ}
    (ha : 0 < a) (ha₁ : a ≤ 1)
    (hb : ∀ i ∈ s, a ≤ r i ∧ r i ≤ |t i| ∧ |t i| ≤ 1 / 2)
    (hs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → r i + r j ≤ |t i - t j|) :
    (∑ i ∈ s, r i / |t i|) ≤ -4 * Real.log a := by
  let P := s.filter fun i => 0 ≤ t i
  let M := s.filter fun i => ¬0 ≤ t i
  have h₁ : (∑ i ∈ P, r i / |t i|) ≤ -2 * Real.log a := by
    refine half_sum P t r ha ha₁ ?_ fun i hi j hj =>
      hs i (mem_filter.mp hi).1 j (mem_filter.mp hj).1
    intro i hi
    obtain ⟨hi', ht⟩ := mem_filter.mp hi
    simpa only [abs_of_nonneg ht] using hb i hi'
  have h₂ : (∑ i ∈ M, r i / |t i|) ≤ -2 * Real.log a := by
    have hn (i : ι) (hi : i ∈ M) : a ≤ r i ∧ r i ≤ -t i ∧ -t i ≤ 1 / 2 := by
      obtain ⟨hi', ht⟩ := mem_filter.mp hi
      simpa only [abs_of_neg (not_le.mp ht)] using hb i hi'
    have hsep (i : ι) (hi : i ∈ M) (j : ι) (hj : j ∈ M) (hne : i ≠ j) :
        r i + r j ≤ |-t i - -t j| := by
      rw [neg_sub_neg, abs_sub_comm]
      exact hs i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 hne
    simpa only [abs_neg] using half_sum M (fun i => -t i) r ha ha₁ hn hsep
  rw [← sum_filter_add_sum_filter_not s (fun i => 0 ≤ t i)]
  exact (add_le_add h₁ h₂).trans (by linarith)

private lemma near_sum_sq (s : Finset ι) (t r : ι → ℝ) (F : ι → ℂ)
    (hs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → r i + r j ≤ |t i - t j|) :
    ‖∑ i ∈ s with ¬r i ≤ |t i|, F i‖ ^ 2 ≤ ∑ i ∈ s, ‖F i‖ ^ 2 := by
  classical
  let P := s.filter fun i => ¬r i ≤ |t i|
  have hcard : P.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi', ht⟩ := mem_filter.mp hi
    obtain ⟨hj', hu⟩ := mem_filter.mp hj
    by_contra hne
    have habs := abs_sub_le (t i) 0 (t j)
    rw [sub_zero, zero_sub, abs_neg] at habs
    linarith [hs i hi' j hj' hne]
  change ‖∑ i ∈ P, F i‖ ^ 2 ≤ _
  rcases P.eq_empty_or_nonempty with h|⟨i, hi⟩
  · rw [h, sum_empty, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    exact sum_nonneg fun _ _ => sq_nonneg _
  · have he : P = {i} := eq_singleton_iff_unique_mem.mpr
      ⟨hi, fun j hj => card_le_one.mp hcard j hj i hi⟩
    rw [he, sum_singleton]
    exact single_le_sum (f := fun j => ‖F j‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_filter.mp hi).1

/-- At most one separated center can be closer to zero than its radius.
Pay for that center in squared energy and for the rest by logarithmic packing. -/
theorem norm_sum_sq_le_of_separated (s : Finset ι) (t r : ι → ℝ) (F : ι → ℂ)
    {a A : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) (hA : 0 ≤ A)
    (hb : ∀ i ∈ s, a ≤ r i ∧ |t i| ≤ 1 / 2)
    (hs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → r i + r j ≤ |t i - t j|)
    (hf : ∀ i ∈ s, r i ≤ |t i| → ‖F i‖ ≤ A * (r i / |t i|)) :
    ‖∑ i ∈ s, F i‖ ^ 2 ≤ 2 * (A * (-4 * Real.log a)) ^ 2 + 2 * ∑ i ∈ s, ‖F i‖ ^ 2 := by
  let P := s.filter fun i => r i ≤ |t i|
  let M := s.filter fun i => ¬r i ≤ |t i|
  have hfar : ‖∑ i ∈ P, F i‖ ≤ A * (-4 * Real.log a) := by
    calc
      _ ≤ ∑ i ∈ P, ‖F i‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ P, A * (r i / |t i|) := sum_le_sum fun i hi =>
        hf i (mem_filter.mp hi).1 (mem_filter.mp hi).2
      _ ≤ _ := by
        rw [← mul_sum]
        apply mul_le_mul_of_nonneg_left _ hA
        refine far_sum P t r ha ha₁ ?_ fun i hi j hj =>
          hs i (mem_filter.mp hi).1 j (mem_filter.mp hj).1
        intro i hi
        obtain ⟨hi', ht⟩ := mem_filter.mp hi
        exact ⟨(hb i hi').1, ht, (hb i hi').2⟩
  have hnear : ‖∑ i ∈ M, F i‖ ^ 2 ≤ ∑ i ∈ s, ‖F i‖ ^ 2 := near_sum_sq s t r F hs
  rw [← sum_filter_add_sum_filter_not s (fun i => r i ≤ |t i|) F]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  change (‖∑ i ∈ P, F i‖ + ‖∑ i ∈ M, F i‖) ^ 2 ≤ _
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) hfar 2,
    sq_nonneg (‖∑ i ∈ P, F i‖ - ‖∑ i ∈ M, F i‖)]

/-- Signed distance from x to the indicated rational point on the circle. -/
noncomputable def offset (x : ℝ) (q a : ℕ) : ℝ :=
  (x - a / (q : ℝ)) - ↑(round (x - a / (q : ℝ)))

private lemma frac_bounds {a q : ℕ} (ha : a < q) : 0 ≤ (a : ℝ) / q ∧ (a : ℝ) / q < 1 := by
  have hq : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  exact ⟨by positivity, (div_lt_one hq).mpr (by exact_mod_cast ha)⟩

/-- Two different reduced fractions stay separated by the reciprocal
denominator product, even after taking representatives relative to x. -/
theorem offset_spacing (x : ℝ) {q a p b : ℕ} (ha : a < q) (hb : b < p)
    (hqa : a.Coprime q) (hpb : b.Coprime p) (hne : q = p → a ≠ b) :
    1 / ((q : ℝ) * p) ≤ |offset x q a - offset x p b| := by
  have hq : 0 < q := by omega
  have hp : 0 < p := by omega
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  let k := round (x - a / (q : ℝ)) - round (x - b / (p : ℝ))
  let z : ℤ := (b : ℤ) * q - (a : ℤ) * p - k * q * p
  have he : (z : ℝ) = (offset x q a - offset x p b) * (q * (p : ℝ)) := by
    unfold z k offset
    push_cast
    field_simp
    ring
  have hn : z ≠ 0 := by
    intro hz
    rw [hz, Int.cast_zero, eq_comm, mul_eq_zero] at he
    have heq := sub_eq_zero.mp (he.resolve_right (mul_pos hq' hp').ne')
    have hk : (k : ℝ) = (b : ℝ) / p - a / (q : ℝ) := by
      unfold k
      rw [Int.cast_sub]
      unfold offset at heq
      linarith
    obtain ⟨ha₀, ha₁⟩ := frac_bounds ha
    obtain ⟨hb₀, hb₁⟩ := frac_bounds hb
    have lo : -1 < k := by exact_mod_cast (by linarith : (-1 : ℝ) < k)
    have hi : k < 1 := by exact_mod_cast (by linarith : (k : ℝ) < 1)
    rw [show k = 0 by omega, Int.cast_zero] at hk
    have hrat : (a : ℚ) / q = (b : ℚ) / p := by
      apply Rat.cast_injective (α := ℝ)
      push_cast
      exact (sub_eq_zero.mp hk.symm).symm
    have hd := congrArg Rat.den hrat
    have hu := congrArg Rat.num hrat
    rw [rat_div_nat_den hq hqa, rat_div_nat_den hp hpb] at hd
    rw [rat_div_nat_num hq hqa, rat_div_nat_num hp hpb] at hu
    exact hne hd (Int.ofNat.inj hu)
  have h₁ : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  rw [he, abs_mul, abs_of_pos (mul_pos hq' hp')] at h₁
  exact (div_le_iff₀ (mul_pos hq' hp')).mpr h₁

/-- Unnormalized one-sided Dirichlet kernel with the sharp cutoff 1 ≤ n ≤ X. -/
noncomputable def sharpKernel (X : ℕ) (x : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 X, phase (n * x)

theorem norm_sharpKernel_le (X : ℕ) {x : ℝ} (hx : 0 < distInt x) :
    ‖sharpKernel X x‖ ≤ 1 / (2 * distInt x) := by
  by_cases hz : X = 0
  · simp [sharpKernel, hz]
    positivity
  have hX : 1 ≤ X := by omega
  have hp : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have he : sharpKernel X x = phase x * ∑ n ∈ range X, phase (n * x) := by
    unfold sharpKernel
    rw [show Icc 1 X = Ico 1 (X + 1) by ext; simp, sum_Ico_eq_sum_range,
      Nat.add_sub_cancel, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, phase_add]
  have hh := fejerKernel_le_inv_sq hX hx
  unfold fejerKernel at hh
  rw [he, norm_mul, norm_phase, one_mul]
  have hs : ‖∑ n ∈ range X, phase (n * x)‖ ^ 2 ≤ (1 / (2 * distInt x)) ^ 2 := by
    generalize ‖∑ n ∈ range X, phase ((n : ℝ) * x)‖ = y at hh ⊢
    field_simp at hh ⊢
    nlinarith
  exact le_of_sq_le_sq hs (by positivity)

/-- Representatives of the reduced residues, including 0 at denominator 1. -/
def reduced (q : ℕ) := (range q).filter (fun u => u.Coprime q)

/-- Linear combination of the translates at all reduced fractions with
denominators in S. A single coefficient is attached to each denominator. -/
noncomputable def packet (S : Finset ℕ) (c : ℕ → ℂ) (X : ℕ) (x : ℝ) : ℂ :=
  ∑ q ∈ S, ∑ u ∈ reduced q, c q * sharpKernel X (x - (u : ℝ) / q)

private noncomputable def radius (R q : ℕ) : ℝ := 1 / (2 * R * (q : ℝ))

private lemma radius_bounds {R q : ℕ} (hq : 0 < q) (hR : q ≤ R) :
    0 < radius R R ∧ radius R R ≤ radius R q ∧ radius R q ≤ 1 / 2 := by
  have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hR₁ : (q : ℝ) ≤ R := by exact_mod_cast hR
  have hp : (0 : ℝ) < R := by linarith
  unfold radius
  refine ⟨by positivity, one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left hR₁ (by positivity)), one_div_le_one_div_of_le (by norm_num) ?_⟩
  nlinarith

private lemma radii_le {R q p : ℕ} (hq : 0 < q) (hqr : q ≤ R) (hp : 0 < p) (hpr : p ≤ R) :
    radius R q + radius R p ≤ 1 / ((q : ℝ) * p) := by
  have hR : (0 : ℝ) < R := by exact_mod_cast hq.trans_le hqr
  have ha : (q : ℝ) ≤ R := by exact_mod_cast hqr
  have hb : (p : ℝ) ≤ R := by exact_mod_cast hpr
  unfold radius
  field_simp
  linarith

private lemma kernel_far {R q : ℕ} (hq : 0 < q) (hR : q ≤ R)
    (X u : ℕ) (x : ℝ) (c : ℂ) {M : ℝ} (hc : ‖c‖ * q ≤ M)
    (hd : radius R q ≤ |offset x q u|) :
    ‖c * sharpKernel X (x - (u : ℝ) / q)‖ ≤
      M * R * (radius R q / |offset x q u|) := by
  have hRp : (0 : ℝ) < R := by exact_mod_cast hq.trans_le hR
  have hp : (0 : ℝ) < q := by exact_mod_cast hq
  have hd' : 0 < distInt (x - (u : ℝ) / q) :=
    lt_of_lt_of_le (show 0 < radius R q by unfold radius; positivity) hd
  rw [norm_mul]
  calc
    _ ≤ M / q * (1 / (2 * distInt (x - (u : ℝ) / q))) :=
      mul_le_mul ((le_div_iff₀ hp).mpr hc) (norm_sharpKernel_le X hd') (norm_nonneg _)
        ((norm_nonneg _).trans ((le_div_iff₀ hp).mpr hc))
    _ = _ := by
      change _ = M * R * (radius R q / distInt (x - (u : ℝ) / q))
      unfold radius
      field_simp

/-- All denominators are treated in a single pass. Outside the possible close
fraction the weighted kernel sum is bounded by 4 M R log(2 R²), uniformly in X.
The close fraction is paid for by the diagonal sum of squares. -/
theorem packet_sq_le (S : Finset ℕ) {R : ℕ} (hR : 0 < R)
    (hs : ∀ q ∈ S, 0 < q ∧ q ≤ R) (c : ℕ → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hc : ∀ q ∈ S, ‖c q‖ * q ≤ M) (X : ℕ) (x : ℝ) :
    ‖packet S c X x‖ ^ 2 ≤ 2 * (4 * M * R * Real.log (2 * (R : ℝ) ^ 2)) ^ 2 +
      2 * ∑ q ∈ S, ∑ u ∈ reduced q, ‖c q * sharpKernel X (x - (u : ℝ) / q)‖ ^ 2 := by
  let P : Finset (Σ _q : ℕ, ℕ) := S.sigma reduced
  let t (i : Σ _q : ℕ, ℕ) := offset x i.1 i.2
  let r (i : Σ _q : ℕ, ℕ) := radius R i.1
  let F (i : Σ _q : ℕ, ℕ) := c i.1 * sharpKernel X (x - (i.2 : ℝ) / i.1)
  have info (i : Σ _q : ℕ, ℕ) (hi : i ∈ P) :
      i.1 ∈ S ∧ i.2 < i.1 ∧ i.2.Coprime i.1 := by
    simpa only [P, mem_sigma, reduced, mem_filter, mem_range] using hi
  have sep (i : Σ _q : ℕ, ℕ) (hi : i ∈ P) (j : Σ _q : ℕ, ℕ) (hj : j ∈ P) (hne : i ≠ j) :
      r i + r j ≤ |t i - t j| := by
    obtain ⟨hi', ha, ha'⟩ := info i hi
    obtain ⟨hj', hb, hb'⟩ := info j hj
    exact (radii_le (hs _ hi').1 (hs _ hi').2 (hs _ hj').1 (hs _ hj').2).trans
      (offset_spacing x ha hb ha' hb' (fun he hu => hne (Sigma.ext he (heq_of_eq hu))))
  have hb (i : Σ _q : ℕ, ℕ) (hi : i ∈ P) : radius R R ≤ r i ∧ |t i| ≤ 1 / 2 := by
    obtain ⟨hp, hl⟩ := hs _ (info i hi).1
    exact ⟨(radius_bounds hp hl).2.1, abs_sub_round _⟩
  have hf (i : Σ _q : ℕ, ℕ) (hi : i ∈ P) :
      r i ≤ |t i| → ‖F i‖ ≤ M * R * (r i / |t i|) := by
    have hm := (info i hi).1
    exact kernel_far (hs _ hm).1 (hs _ hm).2 X i.2 x _ (hc _ hm)
  have hr := radius_bounds hR le_rfl
  have hp := norm_sum_sq_le_of_separated P t r F hr.1 (hr.2.2.trans (by norm_num))
    (mul_nonneg hM (Nat.cast_nonneg R)) hb sep hf
  have he : M * R * (-4 * Real.log (radius R R)) = 4 * M * R * Real.log (2 * (R : ℝ) ^ 2) := by
    rw [radius, one_div, Real.log_inv, ← mul_assoc, show 2 * (R : ℝ) * R = 2 * (R : ℝ) ^ 2 by ring]
    ring
  rw [he] at hp
  simpa only [packet, P, sum_sigma, F] using hp

end GoldbachCircleToolkit.FareyKernelPacking
