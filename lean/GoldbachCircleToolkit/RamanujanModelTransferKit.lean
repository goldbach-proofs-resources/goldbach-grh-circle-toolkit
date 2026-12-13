/- Copyright (c) 2026 Hao Wu (@thehowiewu). Released under Apache-2.0.

Translated-grid restriction for sharp Ramanujan models, after @zxcipo753,
toolkit issue #524, §1. The packing argument works across all denominator scales.
-/
import GoldbachCircleToolkit.FareyKernelPackingKit
import GoldbachCircleToolkit.DyadicGridTailKit

open Finset MeasureTheory
open GoldbachCircleToolkit.FareyKernelPacking
open GoldbachCircleToolkit.DyadicGridTail
open GoldbachCircleToolkit.ContinuousParseval

namespace GoldbachCircleToolkit.RamanujanModelTransfer

/-- Abel summation from a linear bound on weighted sums over initial intervals.
The induction retains the unused part of the bound divided by the next index. -/
theorem sum_le_harmonic_of_weighted_prefix (f : ℕ → ℝ) (C : ℝ)
    (hf : ∀ n : ℕ, ∑ i ∈ Icc 1 n, f i * i ≤ C * n) (R : ℕ) :
    ∑ i ∈ Icc 1 R, f i ≤ C * (harmonic R : ℝ) := by
  let P (n : ℕ) := ∑ i ∈ Icc 1 n, f i * i
  have hp (n : ℕ) : 0 ≤ C * n - P n := sub_nonneg.mpr (hf n)
  have hstep (n : ℕ) : (∑ i ∈ Icc 1 n, f i) + (C * n - P n) / (n + 1) ≤
      C * (harmonic n : ℝ) := by
    induction n with
    | zero => simp [P, harmonic_zero]
    | succ n ih =>
      have e : P (n + 1) = P n + f (n + 1) * ((n + 1 : ℕ) : ℝ) :=
        sum_Icc_succ_top (by omega) _
      have hlo : (0 : ℝ) < n + 1 := by positivity
      calc
        _ ≤ (∑ i ∈ Icc 1 (n + 1), f i) + (C * ↑(n + 1) - P (n + 1)) / (n + 1) := by
          apply add_le_add_right
          apply div_le_div_of_nonneg_left (hp (n + 1)) hlo
          push_cast
          linarith
        _ = (∑ i ∈ Icc 1 n, f i) + (C * n - P n) / (n + 1) + C * ((n : ℝ) + 1)⁻¹ := by
          rw [sum_Icc_succ_top (by omega), e, Nat.cast_succ]
          field_simp
          ring
        _ ≤ _ := by
          rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_succ, mul_add]
          exact add_le_add_left ih _
  exact (le_add_of_nonneg_right (div_nonneg (hp R) (by positivity))).trans (hstep R)

private noncomputable def invPhi (n : ℕ) : ℝ :=
  if Squarefree n then 1 / (n.totient : ℝ) else 0

private lemma invPhi_nonneg (n : ℕ) : 0 ≤ invPhi n := by unfold invPhi; split <;> positivity

/-- A common logarithmic bound for the reciprocal-totient sum and q / φ(q). -/
noncomputable def budget (R : ℕ) : ℝ := 3 * (1 + Real.log R)

private lemma invPhi_sum (R : ℕ) : ∑ n ∈ Icc 1 R, invPhi n ≤ budget R := by
  have hf (n : ℕ) : ∑ i ∈ Icc 1 n, invPhi i * i ≤ 3 * n := by
    by_cases hz : n = 0
    · simp [hz]
    refine le_trans (sum_le_sum ?_) (sum_sqfree_q_div_totient_le n (by omega))
    intro i hi
    unfold invPhi
    split <;> exact le_of_eq (by ring)
  exact (sum_le_harmonic_of_weighted_prefix invPhi 3 hf R).trans
    (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log R) (by norm_num))

private lemma budget_nonneg (R : ℕ) : 0 ≤ budget R :=
  (sum_nonneg fun i _ => invPhi_nonneg i).trans (invPhi_sum R)

theorem div_totient_le_budget {q R : ℕ} (hq : 0 < q) (hs : Squarefree q) (hr : q ≤ R) :
    (q : ℝ) / q.totient ≤ budget R := by
  rw [sqfree_div_totient_eq_sum hq hs]
  refine (sum_le_sum_of_subset_of_nonneg (f := invPhi) ?_ (fun i _ _ => invPhi_nonneg i)).trans
    (invPhi_sum R)
  intro d hd
  exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hq, (Nat.divisor_le hd).trans hr⟩

/-- The squared coefficients cost at most two logarithms in the diagonal energy. -/
theorem sum_sq_coeff_mul_le (S : Finset ℕ) {R : ℕ}
    (hs : ∀ q ∈ S, 0 < q ∧ q ≤ R ∧ Squarefree q)
    (c : ℕ → ℂ) (hc : ∀ q ∈ S, ‖c q‖ ≤ 1 / (q.totient : ℝ)) :
    ∑ q ∈ S, ‖c q‖ ^ 2 * q ≤ budget R ^ 2 := by
  have h₁ : ∑ q ∈ S, invPhi q ≤ budget R := by
    refine (sum_le_sum_of_subset_of_nonneg ?_ (fun q _ _ => invPhi_nonneg q)).trans (invPhi_sum R)
    exact fun q hq => mem_Icc.mpr ⟨(hs q hq).1, (hs q hq).2.1⟩
  calc
    _ ≤ ∑ q ∈ S, invPhi q * budget R := by
      refine sum_le_sum fun q hq => ?_
      obtain ⟨hp, hr, hsf⟩ := hs q hq
      have hm : ‖c q‖ * q ≤ budget R := by
        refine (mul_le_mul_of_nonneg_right (hc q hq) (Nat.cast_nonneg q)).trans ?_
        rw [one_div, inv_mul_eq_div]
        exact div_totient_le_budget hp hsf hr
      rw [sq, mul_assoc, invPhi, ite_eq_left hsf]
      exact mul_le_mul (hc q hq) hm (by positivity) (by positivity)
    _ = (∑ q ∈ S, invPhi q) * budget R := (sum_mul _ _ _).symm
    _ ≤ _ := by rw [sq]; exact mul_le_mul_of_nonneg_right h₁ (budget_nonneg R)

private lemma sharpKernel_eq (X : ℕ) (t : ℝ) :
    sharpKernel X t = ∑ n ∈ Icc 1 X, eChar ((n : ℝ) * t) := by
  rw [eChar_eq_phase]
  rfl

private lemma sharpKernel_cont (X : ℕ) : Continuous (sharpKernel X) := by
  simp_rw [show sharpKernel X = fun t => ∑ n ∈ Icc 1 X, eChar ((n : ℝ) * t) from
    funext (sharpKernel_eq X)]
  exact continuous_finsetSum _ fun _ _ => continuous_eChar.comp (continuous_const.mul continuous_id)

private lemma sharpKernel_periodic (X : ℕ) : Function.Periodic (sharpKernel X) 1 := by
  intro t
  unfold sharpKernel
  refine sum_congr rfl fun n _ => ?_
  rw [mul_add, mul_one, phase_add, phase_nat, mul_one]

private lemma sharpKernel_energy (X : ℕ) :
    (∫ t in (0 : ℝ)..1, ‖sharpKernel X t‖ ^ 2) = (X : ℝ) := by
  simp_rw [sharpKernel_eq]
  simpa [Nat.card_Icc] using continuous_parseval_nat (Icc 1 X) (fun _ => 1)

private lemma range_sum_eq_grid {q : ℕ} [NeZero q] (f : ℕ → ℝ) :
    (∑ a ∈ range q, f a) = ∑ u : ZMod q, f u.val := by
  refine sum_bij (fun a _ => (a : ZMod q)) (fun _ _ => mem_univ _) ?_ ?_ ?_
  · intro a ha b hb he
    have hv := congrArg ZMod.val he
    rwa [ZMod.val_natCast_of_lt (mem_range.mp ha), ZMod.val_natCast_of_lt (mem_range.mp hb)] at hv
  · exact fun u _ => ⟨u.val, mem_range.mpr u.val_lt, ZMod.natCast_zmod_val u⟩
  · exact fun a ha => by rw [ZMod.val_natCast_of_lt (mem_range.mp ha)]

private noncomputable def diagonal (X q : ℕ) (a : ℂ) (x : ℝ) : ℝ :=
  ∑ u ∈ reduced q, ‖a * sharpKernel X (x - (u : ℝ) / q)‖ ^ 2

private lemma diagonal_cont (X q : ℕ) (a : ℂ) : Continuous (diagonal X q a) :=
  continuous_finsetSum _ fun _ _ =>
    (continuous_const.mul ((sharpKernel_cont X).comp (continuous_id.sub continuous_const))).norm.pow 2

variable {N L R : ℕ} {r : ℝ} {V : Set ℝ}

private lemma on_subset {f : ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn f (Set.Ioc (0 : ℝ) 1 ∩ V) volume :=
  (hf.intervalIntegrable 0 1).1.mono_set Set.inter_subset_left

private lemma diagonal_integral_le {q : ℕ} [NeZero q] (X : ℕ) (a : ℂ)
    (w : ℕ → ℂ) (h : ℕ) (hw : ∀ j < N, ‖w j‖ ≤ 1) (hN : 0 < N) (hlen : N ≤ 4 * L)
    (hq : Squarefree q) (hsize : 2 ^ (L + 1) ≤ q)
    (hr : 0 ≤ r) (hV : ∀ x ∈ V, r * N ≤ ‖block w h N x‖) :
    (∫ x in Set.Ioc (0 : ℝ) 1 ∩ V, diagonal X q a x) ≤
      (‖a‖ ^ 2 * q) * (4 * X * Real.exp (-(r ^ 2 * N / 16))) := by
  let g (x : ℝ) := ∑ u : ZMod q, ‖sharpKernel X (x - (u.val : ℝ) / q)‖ ^ 2
  have hg : Continuous g := continuous_finsetSum _ fun _ _ =>
    ((sharpKernel_cont X).comp (continuous_id.sub continuous_const)).norm.pow 2
  have he := integral_grid_energy_le w h hw hN hlen hq hsize hr hV (sharpKernel X)
    (sharpKernel_cont X) (sharpKernel_periodic X)
  rw [sharpKernel_energy] at he
  calc
    _ ≤ ∫ x in Set.Ioc (0 : ℝ) 1 ∩ V, ‖a‖ ^ 2 * g x := by
      refine integral_mono (on_subset (diagonal_cont X q a)) (on_subset (continuous_const.mul hg)) ?_
      intro x
      change diagonal X q a x ≤ ‖a‖ ^ 2 * g x
      have hgrid := range_sum_eq_grid (q := q) (fun u => ‖sharpKernel X (x - (u : ℝ) / q)‖ ^ 2)
      unfold g diagonal
      rw [← hgrid]
      simp_rw [norm_mul, mul_pow]
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    _ ≤ ‖a‖ ^ 2 * (4 * q * Real.exp (-(r ^ 2 * N / 16)) * X) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left he (sq_nonneg _)
    _ = _ := by ring

private lemma packet_cont (S : Finset ℕ) (c : ℕ → ℂ) (X : ℕ) :
    Continuous (packet S c X) :=
  continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
    continuous_const.mul ((sharpKernel_cont X).comp (continuous_id.sub continuous_const))

/-- Local energy of the full reduced-fraction sum. The coefficients may have
arbitrary phases as long as their norms are bounded by the reciprocal totient. -/
theorem packet_restriction (S : Finset ℕ) (X : ℕ) (hR : 0 < R)
    (hs : ∀ q ∈ S, 2 ^ (L + 1) ≤ q ∧ q ≤ R ∧ Squarefree q)
    (c : ℕ → ℂ) (hc : ∀ q ∈ S, ‖c q‖ ≤ 1 / (q.totient : ℝ))
    (w : ℕ → ℂ) (h : ℕ) (hw : ∀ j < N, ‖w j‖ ≤ 1) (hN : 0 < N) (hlen : N ≤ 4 * L)
    (hr : 0 ≤ r) (hV : ∀ x ∈ V, r * N ≤ ‖block w h N x‖) :
    (∫ x in Set.Ioc (0 : ℝ) 1 ∩ V, ‖packet S c X x‖ ^ 2) ≤
      2 * (4 * budget R * R * Real.log (2 * (R : ℝ) ^ 2)) ^ 2 * volume.real (Set.Ioc 0 1 ∩ V) +
      8 * budget R ^ 2 * X * Real.exp (-(r ^ 2 * N / 16)) := by
  let W := Set.Ioc (0 : ℝ) 1 ∩ V
  let A := 2 * (4 * budget R * R * Real.log (2 * (R : ℝ) ^ 2)) ^ 2
  let B := 4 * X * Real.exp (-(r ^ 2 * N / 16))
  let D (x : ℝ) := ∑ q ∈ S, diagonal X q (c q) x
  have hsq (q : ℕ) (hq : q ∈ S) : 0 < q ∧ q ≤ R ∧ Squarefree q :=
    ⟨lt_of_lt_of_le (by positivity) (hs q hq).1, (hs q hq).2⟩
  have hcoeff (q : ℕ) (hq : q ∈ S) : ‖c q‖ * q ≤ budget R := by
    obtain ⟨hp, hl, hsf⟩ := hsq q hq
    refine (mul_le_mul_of_nonneg_right (hc q hq) (Nat.cast_nonneg q)).trans ?_
    rw [one_div, inv_mul_eq_div]
    exact div_totient_le_budget hp hsf hl
  have hd : (∫ x in W, D x) ≤ budget R ^ 2 * B := by
    unfold D
    rw [integral_finsetSum S (fun q _ => on_subset (diagonal_cont X q (c q)))]
    calc
      _ ≤ ∑ q ∈ S, ‖c q‖ ^ 2 * q * B := by
        refine sum_le_sum fun q hq => ?_
        have : NeZero q := ⟨(hsq q hq).1.ne'⟩
        exact diagonal_integral_le X (c q) w h hw hN hlen (hs q hq).2.2 (hs q hq).1 hr hV
      _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (sum_sq_coeff_mul_le S hsq c hc) (by unfold B; positivity)
  have hD : Continuous D := continuous_finsetSum _ fun q _ => diagonal_cont X q (c q)
  calc
    _ ≤ ∫ x in W, A + 2 * D x := by
      apply integral_mono (on_subset ((packet_cont S c X).norm.pow 2))
        (on_subset (continuous_const.add (continuous_const.mul hD)))
      exact fun x => packet_sq_le S hR (fun q hq => ⟨(hsq q hq).1, (hsq q hq).2.1⟩)
        c (budget_nonneg R) hcoeff X x
    _ = volume.real W * A + 2 * ∫ x in W, D x := by
      rw [integral_add (f := fun _ : ℝ => A) (g := fun x => 2 * D x)
        (on_subset (V := V) continuous_const) (on_subset (V := V) (continuous_const.mul hD)),
        setIntegral_const, smul_eq_mul, integral_const_mul]
    _ ≤ volume.real W * A + 2 * (budget R ^ 2 * B) := by gcongr
    _ = _ := by unfold A B W; ring

/-- The sharp Ramanujan model, written in reduced-fraction coordinates. -/
noncomputable def model (X R : ℕ) (x : ℝ) : ℂ :=
  packet (Ioc 0 R) (fun q => (ArithmeticFunction.moebius q : ℂ) / q.totient) X x

private lemma model_diff {Q : ℕ} (X : ℕ) (hQR : Q ≤ R) (x : ℝ) :
    model X R x - model X Q x =
      packet ((Ioc Q R).filter Squarefree)
        (fun q => (ArithmeticFunction.moebius q : ℂ) / q.totient) X x := by
  have hu : Ioc 0 R = Ioc 0 Q ∪ Ioc Q R := by
    ext q
    simp only [mem_Ioc, mem_union]
    omega
  have hd : Disjoint (Ioc 0 Q) (Ioc Q R) := by
    rw [disjoint_left]
    exact fun _ ha hb => (mem_Ioc.mp hb).1.not_ge (mem_Ioc.mp ha).2
  unfold model packet
  rw [hu, sum_union hd, add_sub_cancel_left]
  symm
  apply sum_filter_of_ne
  intro q _ hq
  by_contra hn
  apply hq
  simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hn]

/-- Finite model transfer. There is no lower bound on the rate at which the
measure of the exceptional set shrinks. The exponential term is uniform in
the coefficient phases and in the first dyadic exponent. -/
theorem model_restriction {Q : ℕ} (X : ℕ) (hR : 0 < R) (hQR : Q ≤ R)
    (hsize : 2 ^ (L + 1) ≤ Q + 1) (w : ℕ → ℂ) (h : ℕ)
    (hw : ∀ j < N, ‖w j‖ ≤ 1) (hN : 0 < N) (hlen : N ≤ 4 * L)
    (hr : 0 ≤ r) (hV : ∀ x ∈ V, r * N ≤ ‖block w h N x‖) :
    (∫ x in Set.Ioc (0 : ℝ) 1 ∩ V, ‖model X R x - model X Q x‖ ^ 2) ≤
      2 * (4 * budget R * R * Real.log (2 * (R : ℝ) ^ 2)) ^ 2 * volume.real (Set.Ioc 0 1 ∩ V) +
      8 * budget R ^ 2 * X * Real.exp (-(r ^ 2 * N / 16)) := by
  simp_rw [model_diff X hQR]
  refine packet_restriction _ X hR ?_ _ ?_ w h hw hN hlen hr hV
  · intro q hq
    obtain ⟨hq', hsf⟩ := mem_filter.mp hq
    exact ⟨hsize.trans (mem_Ioc.mp hq').1, (mem_Ioc.mp hq').2, hsf⟩
  · intro q _
    rw [norm_div, Complex.norm_natCast, Complex.norm_intCast]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := q))

/-- Apply the translated-grid energy estimate to the constant kernel on
an auxiliary prime grid. Its size cancels, leaving an intrinsic bound on
the exceptional set, independent of both model cutoffs. -/
theorem volume_large_le (w : ℕ → ℂ) (h : ℕ) (hw : ∀ j < N, ‖w j‖ ≤ 1)
    (hN : 0 < N) (hr : 0 ≤ r) (hV : ∀ x ∈ V, r * N ≤ ‖block w h N x‖) :
    volume.real (Set.Ioc (0 : ℝ) 1 ∩ V) ≤ 4 * Real.exp (-(r ^ 2 * N / 16)) := by
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (2 ^ (N + 1))
  have : NeZero p := ⟨hprime.ne_zero⟩
  have hg := integral_grid_energy_le w h hw hN (by omega : N ≤ 4 * N) hprime.squarefree hp
    hr hV (fun _ => 1) continuous_const (fun _ => rfl)
  have hpos : (0 : ℝ) < p := by exact_mod_cast hprime.pos
  simp only [norm_one, one_pow, sum_const, card_univ, ZMod.card, nsmul_eq_mul,
    mul_one, setIntegral_const, smul_eq_mul, intervalIntegral.integral_const,
    sub_zero] at hg
  apply (mul_le_mul_iff_left₀ hpos).mp
  linarith

open Filter
open scoped Topology

private lemma budget_estimates {X : ℕ} {σ : ℝ} (hR : 0 < R)
    (hx : (0 : ℝ) < X) (hy : 1 ≤ Real.log X)
    (hpow : (R : ℝ) ^ 2 ≤ (X : ℝ) ^ (1 + σ)) :
    budget R ≤ 3 * ((2 + |σ|) * Real.log X) ∧
    0 ≤ Real.log (2 * (R : ℝ) ^ 2) ∧ Real.log (2 * (R : ℝ) ^ 2) ≤ (2 + |σ|) * Real.log X := by
  have h₁ : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hp : (0 : ℝ) < R := by positivity
  have hr := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow, Nat.cast_ofNat, Real.log_rpow hx] at hr
  have hh := mul_le_mul_of_nonneg_right (le_abs_self σ) (by linarith : 0 ≤ Real.log X)
  refine ⟨?_, Real.log_nonneg (by nlinarith), ?_⟩
  · unfold budget
    linarith [Real.log_nonneg h₁]
  · rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Nat.cast_ofNat]
    linarith [Real.log_two_lt_d9]

private lemma normalized_bound {X : ℕ} {σ c : ℝ} (hR : 0 < R)
    (hx : (0 : ℝ) < X) (hy : 1 ≤ Real.log X)
    (hpow : (R : ℝ) ^ 2 ≤ (X : ℝ) ^ (1 + σ)) (hlog : c * Real.log X ≤ N)
    (hv : volume.real (Set.Ioc (0 : ℝ) 1 ∩ V) ≤ 4 * Real.exp (-(r ^ 2 * N / 16))) :
    (2 * (4 * budget R * R * Real.log (2 * (R : ℝ) ^ 2)) ^ 2 * volume.real (Set.Ioc 0 1 ∩ V) +
        8 * budget R ^ 2 * X * Real.exp (-(r ^ 2 * N / 16))) / X ≤
      1152 * (2 + |σ|) ^ 4 *
        (Real.log X ^ 4 * Real.exp (-(r ^ 2 * c / 16 - σ) * Real.log X)) +
      72 * (2 + |σ|) ^ 2 * (Real.log X ^ 2 * Real.exp (-(r ^ 2 * c / 16) * Real.log X)) := by
  obtain ⟨hb, h₀, hl⟩ := budget_estimates hR hx hy hpow
  have hy₀ : 0 ≤ Real.log X := by linarith
  have hb₀ := budget_nonneg R
  have he : Real.exp (-(r ^ 2 * N / 16)) ≤ Real.exp (-(r ^ 2 * c / 16) * Real.log X) :=
    Real.exp_monotone (by nlinarith [mul_le_mul_of_nonneg_left hlog (sq_nonneg r)])
  have hs : (R : ℝ) ^ 2 * Real.exp (-(r ^ 2 * N / 16)) ≤
      X * Real.exp (-(r ^ 2 * c / 16 - σ) * Real.log X) := by
    refine (mul_le_mul hpow he (by positivity) (by positivity)).trans (le_of_eq ?_)
    rw [Real.rpow_def_of_pos hx, ← Real.exp_add, show Real.log X * (1 + σ) +
        -(r ^ 2 * c / 16) * Real.log X =
        Real.log X + -(r ^ 2 * c / 16 - σ) * Real.log X by ring, Real.exp_add, Real.exp_log hx]
  let A := (2 + |σ|) * Real.log X
  have hA : 0 ≤ A := by unfold A; positivity
  rw [div_le_iff₀ hx, add_mul]
  apply add_le_add
  · calc
      _ ≤ 2 * (4 * (3 * A) * R * A) ^ 2 * (4 * Real.exp (-(r ^ 2 * N / 16))) := by gcongr
      _ = 1152 * A ^ 4 * ((R : ℝ) ^ 2 * Real.exp (-(r ^ 2 * N / 16))) := by ring
      _ ≤ 1152 * A ^ 4 * (X * Real.exp (-(r ^ 2 * c / 16 - σ) * Real.log X)) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
      _ = _ := by unfold A; ring
  · calc
      _ ≤ 8 * (3 * A) ^ 2 * X * Real.exp (-(r ^ 2 * c / 16) * Real.log X) := by gcongr
      _ = _ := by unfold A; ring

private lemma log_exp_limit (n : ℕ) (A : ℝ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun X : ℕ => A * (Real.log X ^ n * Real.exp (-b * Real.log X))) atTop (𝓝 0) := by
  have ht : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n : ℝ) b hb).comp ht
  simpa only [Function.comp_def, Real.rpow_natCast, mul_zero] using hlim.const_mul A

/-- Unconditional little-o transfer on any dyadic exceptional set. The upper
cutoff may exceed the square root by a small power depending on the
threshold. The lower cutoff only needs to accommodate four short blocks. -/
theorem model_transfer_tendsto (Q R N : ℕ → ℕ) (V : ℕ → Set ℝ)
    (w : ℕ → ℂ) (h : ℕ) (hw : ∀ j, ‖w j‖ ≤ 1)
    {c σ r : ℝ} (hc : 0 < c) (hr : 0 < r) (hσ : σ < r ^ 2 * c / 16)
    (hdata : ∀ᶠ X : ℕ in atTop,
      0 < R X ∧ Q X ≤ R X ∧ (R X : ℝ) ^ 2 ≤ (X : ℝ) ^ (1 + σ) ∧
      c * Real.log X ≤ (N X : ℝ) ∧ 2 ^ ((N X + 3) / 4 + 1) ≤ Q X + 1 ∧
      ∀ x ∈ V X, r * N X ≤ ‖block w h (N X) x‖) :
    Tendsto (fun X : ℕ =>
      (∫ x in Set.Ioc (0 : ℝ) 1 ∩ V X, ‖model X (R X) x - model X (Q X) x‖ ^ 2) / X)
      atTop (𝓝 0) := by
  have hlim := (log_exp_limit 4 (1152 * (2 + |σ|) ^ 4) (sub_pos.mpr hσ)).add
    (log_exp_limit 2 (72 * (2 + |σ|) ^ 2) (by positivity : 0 < r ^ 2 * c / 16))
  rw [zero_add] at hlim
  refine squeeze_zero' (Eventually.of_forall fun X =>
    div_nonneg (integral_nonneg fun _ => sq_nonneg _) (Nat.cast_nonneg X)) ?_ hlim
  have hlog : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hdata, hlog.eventually (eventually_ge_atTop 1), eventually_ge_atTop 2]
    with X hx hy hX
  obtain ⟨hp, hQR, hpow, hn, hs, hV⟩ := hx
  have hN : 0 < N X := by
    have hpos : (0 : ℝ) < N X := (mul_pos hc (by linarith : 0 < Real.log X)).trans_le hn
    exact_mod_cast hpos
  have hfin := model_restriction X hp hQR hs w h (fun j _ => hw j)
    hN (by omega) hr.le hV
  exact (div_le_div_of_nonneg_right hfin (Nat.cast_nonneg X)).trans
    (normalized_bound hp (by exact_mod_cast (show 0 < X by omega)) hy hpow hn
      (volume_large_le w h (fun j _ => hw j) hN hr.le hV))


/-- The sharp dyadic length in §1 of toolkit issue #524, using the natural
logarithm in the denominator. -/
noncomputable def dyadicLength (X : ℕ) : ℕ :=
  ⌊Real.log ((X : ℝ) / (16 * Real.log X ^ 2)) / Real.log 2⌋₊

/-- Normalized dyadic sum with exponents from 1 through the sharp length. -/
noncomputable def z (X : ℕ) (x : ℝ) : ℂ :=
  block (fun _ => 1) 1 (dyadicLength X) x / (dyadicLength X : ℂ)

/-- The floor and ceiling are compatible with a lower cutoff of order
`X^(1/4)` with any positive leading constant. -/
theorem dyadicLength_estimates {a : ℝ} (ha : 0 < a) :
    ∀ᶠ X : ℕ in atTop, Real.log X ≤ (dyadicLength X : ℝ) ∧
      (2 : ℝ) ^ ((dyadicLength X + 3) / 4 + 1) ≤ a * (X : ℝ) ^ (1 / 4 : ℝ) := by
  have hlog : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlim := log_exp_limit 2 16 (by norm_num : (0 : ℝ) < 1 / 8)
  filter_upwards [eventually_ge_atTop 1, hlog.eventually (eventually_ge_atTop 8),
    (Real.tendsto_log_atTop.comp hlog).eventually
      (eventually_ge_atTop (7 * Real.log 2 - 4 * Real.log a)),
    hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with X hX hy ha' he
  have hx : (0 : ℝ) < X := by exact_mod_cast hX
  have hy' : 0 < Real.log X := by linarith
  have h₂ : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h₂' : Real.log 2 ≤ 3 / 4 := by linarith [Real.log_two_lt_d9]
  have hd : 0 < 16 * Real.log X ^ 2 := by positivity
  have hsmall : Real.log (16 * Real.log X ^ 2) ≤ 1 / 8 * Real.log X := by
    rw [neg_mul, Real.exp_neg, ← mul_assoc, ← div_eq_mul_inv, div_lt_one (by positivity)] at he
    simpa only [Real.log_exp] using Real.log_le_log hd he.le
  have hlarge : 7 * Real.log 2 - 4 * Real.log a ≤ Real.log (16 * Real.log X ^ 2) :=
    ha'.trans (Real.log_le_log hy' (by nlinarith))
  let d := Real.log ((X : ℝ) / (16 * Real.log X ^ 2)) / Real.log 2
  have hdlog : d * Real.log 2 = Real.log X - Real.log (16 * Real.log X ^ 2) := by
    unfold d
    rw [div_mul_cancel₀ _ h₂.ne', Real.log_div hx.ne' hd.ne']
  have hd₀ : 0 ≤ d := nonneg_of_mul_nonneg_left (by linarith : 0 ≤ d * Real.log 2) h₂
  have hfl : (dyadicLength X : ℝ) ≤ d := Nat.floor_le hd₀
  have hceil : d < (dyadicLength X : ℝ) + 1 := Nat.lt_floor_add_one d
  constructor
  · linarith [mul_le_mul_of_nonneg_left h₂' hd₀]
  · apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow, Real.log_mul ha.ne' (by positivity), Real.log_rpow hx]
    have hk : (4 : ℝ) * ↑((dyadicLength X + 3) / 4 + 1) ≤ (dyadicLength X : ℝ) + 7 := by
      exact_mod_cast (show 4 * ((dyadicLength X + 3) / 4 + 1) ≤ dyadicLength X + 7 by omega)
    linarith [mul_le_mul_of_nonneg_right hk h₂.le, mul_le_mul_of_nonneg_right hfl h₂.le]

private lemma sharp_parameters (Q R : ℕ → ℕ) (V : ℕ → Set ℝ)
    {a b t r σ : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 2 * t < 1 + σ)
    (hdata : ∀ᶠ X : ℕ in atTop,
      a * (X : ℝ) ^ (1 / 4 : ℝ) ≤ Q X ∧ Q X ≤ R X ∧ (R X : ℝ) ≤ b * (X : ℝ) ^ t ∧
      ∀ x ∈ V X, r ≤ ‖z X x‖) :
    ∀ᶠ X : ℕ in atTop,
      0 < R X ∧ Q X ≤ R X ∧ (R X : ℝ) ^ 2 ≤ (X : ℝ) ^ (1 + σ) ∧
      Real.log X ≤ (dyadicLength X : ℝ) ∧
      2 ^ ((dyadicLength X + 3) / 4 + 1) ≤ Q X + 1 ∧
      ∀ x ∈ V X, r * dyadicLength X ≤ ‖block (fun _ => 1) 1 (dyadicLength X) x‖ := by
  have hlog : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hdata, dyadicLength_estimates ha, eventually_ge_atTop 1,
    hlog.eventually (eventually_ge_atTop 1),
    hlog.eventually (eventually_ge_atTop (2 * Real.log b / (1 + σ - 2 * t)))]
    with X h hd hX hy hb'
  obtain ⟨haX, hQR, hbX, hV⟩ := h
  have hx : (0 : ℝ) < X := by exact_mod_cast hX
  have hQ₀ : (0 : ℝ) < Q X := lt_of_lt_of_le (by positivity) haX
  have hQ : 0 < Q X := by exact_mod_cast hQ₀
  have hN : (0 : ℝ) < dyadicLength X := by linarith [hd.1]
  refine ⟨hQ.trans_le hQR, hQR, ?_, hd.1, ?_, ?_⟩
  · refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hbX 2).trans ?_
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow, Nat.cast_ofNat, Real.log_mul hb.ne' (by positivity),
      Real.log_rpow hx, Real.log_rpow hx]
    linarith [(div_le_iff₀ (sub_pos.mpr ht)).mp hb']
  · apply le_trans _ (Nat.le_succ (Q X))
    exact_mod_cast hd.2.trans haX
  · intro x hv
    have hz := hV x hv
    rw [z, norm_div, Complex.norm_natCast] at hz
    exact (le_div_iff₀ hN).mp hz

/-- With the sharp dyadic length, every fixed positive threshold gives
an unconditional little-o result for cutoffs from a constant times the
fourth root to any fixed power below `1/2 + r^2/32`. -/
theorem sharp_model_transfer (Q R : ℕ → ℕ) (V : ℕ → Set ℝ)
    {a b t r : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : t < 1 / 2 + r ^ 2 / 32) (hr : 0 < r)
    (hdata : ∀ᶠ X : ℕ in atTop,
      a * (X : ℝ) ^ (1 / 4 : ℝ) ≤ Q X ∧ Q X ≤ R X ∧ (R X : ℝ) ≤ b * (X : ℝ) ^ t ∧
      ∀ x ∈ V X, r ≤ ‖z X x‖) :
    Tendsto (fun X : ℕ =>
      (∫ x in Set.Ioc (0 : ℝ) 1 ∩ V X, ‖model X (R X) x - model X (Q X) x‖ ^ 2) / X)
      atTop (𝓝 0) :=
  model_transfer_tendsto Q R dyadicLength V (fun _ => 1) 1 (by simp)
    (by norm_num : (0 : ℝ) < 1) hr
    (by linarith : t - 1 / 2 + r ^ 2 / 32 < r ^ 2 * 1 / 16) (by
      simpa only [one_mul] using sharp_parameters Q R V ha hb
        (by linarith : 2 * t < 1 + (t - 1 / 2 + r ^ 2 / 32)) hdata)

/-- Quantitative version for an upper cutoff below the square root. The far contribution
costs only four logarithms and the other term saves any fixed log power. -/
theorem sharp_model_log_bound (Q R : ℕ → ℕ) (V : ℕ → Set ℝ)
    {a b t r : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : t < 1 / 2) (hr : 0 < r)
    (hdata : ∀ᶠ X : ℕ in atTop,
      a * (X : ℝ) ^ (1 / 4 : ℝ) ≤ Q X ∧ Q X ≤ R X ∧ (R X : ℝ) ≤ b * (X : ℝ) ^ t ∧
      ∀ x ∈ V X, r ≤ ‖z X x‖) (k : ℕ) :
    ∀ᶠ X : ℕ in atTop,
      (∫ x in Set.Ioc (0 : ℝ) 1 ∩ V X, ‖model X (R X) x - model X (Q X) x‖ ^ 2) ≤
        4608 * (R X : ℝ) ^ 2 * Real.log X ^ 4 * volume.real (Set.Ioc 0 1 ∩ V X) +
        X / Real.log X ^ k := by
  have hlog : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlim := log_exp_limit (2 + k) 288 (by positivity : 0 < r ^ 2 / 16)
  filter_upwards [sharp_parameters Q R V ha hb (by linarith : 2 * t < 1 + 0) hdata,
    hlog.eventually (eventually_ge_atTop 1), eventually_ge_atTop 2,
    hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))]
    with X hx hy hX he
  obtain ⟨hp, hQR, hpow, hn, hs, hV⟩ := hx
  obtain ⟨hb', hl, hl'⟩ :=
    budget_estimates hp (by exact_mod_cast (show 0 < X by omega)) hy hpow
  rw [abs_zero, add_zero, ← mul_assoc, show (3 : ℝ) * 2 = 6 by norm_num] at hb'
  rw [abs_zero, add_zero] at hl'
  have hy₀ : 0 < Real.log X := by linarith
  have hN : 0 < dyadicLength X := by
    have h : (0 : ℝ) < dyadicLength X := by linarith
    exact_mod_cast h
  have hb₀ := budget_nonneg (R X)
  refine (model_restriction X hp hQR hs (fun _ => 1) 1 (by simp) hN (by omega) hr.le hV).trans ?_
  apply add_le_add
  · apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
    calc
      _ ≤ 2 * (4 * (6 * Real.log X) * R X * (2 * Real.log X)) ^ 2 := by gcongr
      _ = _ := by ring
  · have he' : Real.exp (-(r ^ 2 * dyadicLength X / 16)) ≤
        Real.exp (-(r ^ 2 / 16) * Real.log X) :=
      Real.exp_monotone (by nlinarith [mul_le_mul_of_nonneg_left hn (sq_nonneg r)])
    rw [le_div_iff₀ (by positivity)]
    calc
      _ ≤ 8 * (6 * Real.log X) ^ 2 * X *
          Real.exp (-(r ^ 2 / 16) * Real.log X) * Real.log X ^ k := by gcongr
      _ = X * (288 * (Real.log X ^ (2 + k) * Real.exp (-(r ^ 2 / 16) * Real.log X))) := by
        rw [pow_add]
        ring
      _ ≤ _ := mul_le_of_le_one_right (Nat.cast_nonneg X) he.le

end GoldbachCircleToolkit.RamanujanModelTransfer
