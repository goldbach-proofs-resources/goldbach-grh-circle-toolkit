import Conjectures.Goldbach.EstermannAlmostAllPolylog
import Conjectures.Goldbach.DynThinWindowExceptions

/-! A uniform minor-arc bound for the log-weighted prime exponential sum.
The threshold in n is independent of the positive denominator cutoff H.
-/

namespace PrimeSumRationalArcs
open Finset Filter Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open GoldbachMajorArc GoldbachMajorArc.Polylog
open scoped Topology
noncomputable section

/-- Closed windows around reduced rationals of denominator at most H. -/
def arcsAt (n H : ℕ) : Set ℝ :=
  {t | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ H ∧ a ≤ q ∧ a.Coprime q ∧
    |t - (a : ℝ) / q| ≤ (H : ℝ) / ((q : ℝ) * n)}

/-- Decay in the displacement from the rational centre. -/
private theorem kernel_decay (n : ℕ) (β : ℝ) (hpos : 0 < |β|) (hsmall : |β| ≤ 1/2) :
    ‖kernel n β‖ ≤ 1 / |β| := by
  have hp : |Real.pi*β| ≤ Real.pi/2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    linarith only [mul_le_mul_of_nonneg_left hsmall Real.pi_pos.le]
  have hsin := Real.mul_abs_le_abs_sin hp
  rw [abs_mul, abs_of_pos Real.pi_pos] at hsin
  have hsin' : |β| ≤ |Real.sin (Real.pi*β)| := by
    field_simp at hsin
    nlinarith [Real.pi_pos, mul_pos Real.pi_pos hpos]
  have hpow (k : ℕ) : phase ((k:ℝ)*β) = (Complex.exp (Complex.I * (2*Real.pi*β:ℝ)))^k := by
    rw [← Complex.exp_nat_mul]; unfold phase
    congr 1; push_cast; ring
  have hkernel := OAI.Problem337.norm_geometric_phase_sum_le (abs_pos.mp (hpos.trans_le hsin')) (n+1)
  exact (show ‖kernel n β‖ ≤ 1 / |Real.sin (Real.pi*β)| by simpa only [kernel,hpow] using hkernel).trans
    (one_div_le_one_div_of_le hpos hsin')

/-- On the large-denominator arcs and the shoulders of the small-denominator
arcs the model amplitude is bounded by the inverse square root of the inner cutoff. -/
private theorem model_bound (n q a H : ℕ) (hn : 0 < n) (hq : 0 < q) (hH : 0 < H)
    (hc : a.Coprime q) (β : ℝ) (hb : |β| ≤ 1/2)
    (hout : q ≤ H → (H : ℝ) / ((q : ℝ)*n) < |β|) :
    ‖unitMean q a * kernel n β‖ ≤ 4 * n / Real.sqrt H := by
  have sqpos : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have sHpos : 0 < Real.sqrt (H : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hnr : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  rw [norm_mul]
  by_cases caseSmall : q ≤ H
  · have hβ := hout caseSmall
    have hβpos : 0 < |β| := lt_trans (by positivity) hβ
    have inv : 1 / |β| ≤ (q : ℝ)*n / H := by
      apply (div_le_div_iff₀ hβpos (Nat.cast_pos.mpr hH)).mpr
      have hx := (div_lt_iff₀ (show (0 : ℝ) < (q : ℝ)*n by positivity)).mp hβ
      linarith only [hx]
    calc
      _ ≤ (2 / Real.sqrt q) * ((q : ℝ)*n/H) :=
        mul_le_mul (ThinRamanujan.unitMean_sqrt q a hq hc) ((kernel_decay n β hβpos hb).trans inv)
          (norm_nonneg _) (by positivity)
      _ = 2 * Real.sqrt q * n / H := by
        field_simp
        nlinarith only [Real.sq_sqrt (Nat.cast_nonneg q)]
      _ ≤ 4*n/Real.sqrt H := by
        have hh := Real.sqrt_le_sqrt (show (q : ℝ) ≤ H by exact_mod_cast caseSmall)
        have hmult := mul_le_mul_of_nonneg_right hh sHpos.le
        rw [← sq, Real.sq_sqrt (Nat.cast_nonneg H)] at hmult
        apply (div_le_div_iff₀ (Nat.cast_pos.mpr hH) sHpos).mpr
        calc
          _ = 2*(n : ℝ)*(Real.sqrt q * Real.sqrt H) := by ring
          _ ≤ 2*(n : ℝ)*H := mul_le_mul_of_nonneg_left hmult (by positivity)
          _ ≤ _ := by gcongr; norm_num
  · have hh := Real.sqrt_le_sqrt (show (H : ℝ) ≤ q by exact_mod_cast (le_of_not_ge caseSmall))
    have hk : ‖kernel n β‖ ≤ (n : ℝ)+1 := by
      unfold kernel
      apply (norm_sum_le _ _).trans
      simp [phase,Complex.norm_exp]
    calc
      _ ≤ (2 / Real.sqrt H) * (2*n) :=
        mul_le_mul ((ThinRamanujan.unitMean_sqrt q a hq hc).trans (div_le_div_of_nonneg_left (by norm_num) sHpos hh))
          (hk.trans (by linarith)) (norm_nonneg _) (by positivity)
      _ = _ := by ring

/-- A uniform pointwise error on the polylogarithmic arcs, before any sum over their centers. -/
private theorem eventually_arc_error (B : ℕ) (hB : 0 < B) :
    ∀ᶠ n : ℕ in atTop, ∀ q a : ℕ, 0 < q → q ≤ cutoff B n →
      ∀ β : ℝ, |β| ≤ (cutoff B n : ℝ) / ((q : ℝ) * n) →
      ‖primeSum n ((a : ℝ)/q + β) - unitMean q a * kernel n β‖ ≤
        (n : ℝ) / (Real.log n)^2 := by
  obtain ⟨M,hM,hpre⟩ := uniform_prefix_error B (B+2) hB
  let C : ℝ := (1 + 2*Real.pi) * 4^B
  have hlim := (envelope_saving B (B+2) M).const_mul C
  simp only [mul_zero] at hlim
  filter_upwards [hpre, hlim.eventually_lt_const zero_lt_one, eventually_ge_atTop (2 : ℕ)]
    with n hp hs hn
  intro q a hq hqQ β hβ
  let Q := cutoff B n
  let E := errorEnvelope B (B+2) M n
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hE : 0 ≤ E := by dsimp [E, errorEnvelope]; positivity
  have hrat := rational_arc_error (by omega : 0 < n) hq (a := a) hβ
  have hsmall : C * ((Real.log n)^(B+2) * E) ≤ n := by
    rw [← mul_div_assoc] at hs
    simpa only [one_mul] using (div_le_iff₀ hnpos).mp hs.le
  have hcalc : ((q : ℝ) * E) * (1 + 2 * Real.pi * ((Q : ℝ)/q)) =
      ((q : ℝ) + 2 * Real.pi * Q) * E := by field_simp
  calc
    _ ≤ ((q : ℝ)*E) * (1 + 2*Real.pi*((Q : ℝ)/q)) :=
      hrat.trans (mul_le_mul_of_nonneg_right (hp q a hq hqQ) (by positivity))
    _ = ((q : ℝ) + 2 * Real.pi * Q) * E := hcalc
    _ ≤ ((Q : ℝ) + 2 * Real.pi * Q) * E := by gcongr
    _ = (1 + 2*Real.pi) * (Q : ℝ) * E := by ring
    _ ≤ (1 + 2*Real.pi) * ((4 * Real.log n)^B) * E := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (cutoff_le_log B hn) (by positivity)) hE
    _ ≤ _ := by
      apply (le_div_iff₀ (pow_pos hlog 2)).mpr
      simpa only [C, mul_pow, pow_add, mul_assoc, mul_comm, mul_left_comm] using hsmall

private theorem eventually_narrow :
    ∀ᶠ n : ℕ in atTop, (cutoff 20 n : ℝ) ≤ (n : ℝ)/2 := by
  have h := ((isLittleO_log_rpow_rpow_atTop (20 : ℝ) (by norm_num : (0 : ℝ) < 1)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).bound (by norm_num : (0 : ℝ) < 1/(2*4^20))
  filter_upwards [h, eventually_ge_atTop (2 : ℕ)] with n hb hn
  change ‖(Real.log (n : ℝ))^(20 : ℝ)‖ ≤ _ * ‖(n : ℝ)^(1 : ℝ)‖ at hb
  have hx : 0 ≤ (Real.log (n : ℝ))^20 := pow_nonneg (Real.log_natCast_nonneg n) _
  norm_num only [Real.rpow_ofNat, Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg hx,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] at hb
  have hc := cutoff_le_log 20 hn
  rw [mul_pow] at hc
  linarith only [hb,hc]

/-- Uniform amplitude outside the inner rational arcs, for every positive inner cutoff. -/
theorem eventually_prime_cap :
    ∀ᶠ n : ℕ in atTop, ∀ H : ℕ, 0 < H → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      t ∉ arcsAt n H → ‖primeSum n t‖ ≤ (n : ℝ)/(Real.log n)^2 + 4*n/Real.sqrt H := by
  obtain ⟨N, hN⟩ := GoldbachEstermann.uniformMinorSum (2 : ℝ) (by norm_num)
  rw [show 2 * ⌈(2 : ℝ)⌉₊ + 16 = 20 by norm_num] at hN
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (2 : ℕ), eventually_narrow,
    eventually_arc_error 20 (by decide)] with n hn hn2 hwidth herr
  intro H hH t ht hout
  by_cases h : t ∈ arcsAt n (cutoff 20 n)
  · obtain ⟨q,a,hq,hQ,ha,hcop,hd⟩ := h
    let β : ℝ := t - (a : ℝ)/q
    have hqn : (n : ℝ) ≤ (q : ℝ)*n :=
      le_mul_of_one_le_left (Nat.cast_nonneg n) (by exact_mod_cast hq)
    have hb : |β| ≤ 1/2 := hd.trans ((div_le_iff₀ (by positivity : (0 : ℝ) < (q : ℝ)*n)).mpr
      (by linarith only [hwidth,hqn]))
    have hinner (hle : q ≤ H) : (H : ℝ)/((q : ℝ)*n) < |β| := by
      by_contra! hbad
      exact hout ⟨q,a,hq,hle,ha,hcop,hbad⟩
    have hm := model_bound n q a H (by omega) hq hH hcop β hb hinner
    have he := herr q a hq hQ β hd
    rw [show (a : ℝ)/q + β = t by dsimp [β]; ring] at he
    have htri := norm_sub_norm_le (primeSum n t) (unitMean q a * kernel n β)
    linarith only [he,hm,htri]
  · have hf : ‖primeSum n t‖ ≤ (n : ℝ)*(Real.log n)^(-(2 : ℝ)) := (hN n hn t ht h).2
    rw [Real.rpow_neg (Real.log_natCast_nonneg n), Real.rpow_two, ← div_eq_mul_inv] at hf
    exact hf.trans (le_add_of_nonneg_right (by positivity))

end
end PrimeSumRationalArcs
