/-
Copyright (c) 2026 keqing (@muxkin). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Exact Dickman--Buchstab Delay-ODE Duality and Three-Term Linear-Sieve Cancellation

Pure-`Mathlib` formalization of:
1. Stepwise integral construction of the normalized Buchstab linear-sieve pair `(u_F, u_f)` on `ℝ`
   with `u_F(s) = 1` on `(0, 3]`, `u_f(s) = 0` on `(-∞, 2]`, and coupled delay integral equations
   `u_F(s) - u_F(a) = ∫_a^s u_f(t - 1) / (t - 1) dt` and
   `u_f(s) - u_f(a) = ∫_a^s u_F(t - 1) / (t - 1) dt` for `2 ≤ a ≤ s`.
2. Exact normalized difference `q_norm(s) = u_F(s) - u_f(s)` and continuous Dickman function
   `dickmanRho(u) = q_norm(u + 1)` satisfying `ρ(u) - ρ(b) = -∫_b^u ρ(v - 1) / v dv` (`1 ≤ b ≤ u`).
3. Moving-window identity `u * ρ(u) = ∫_{u - 1}^u ρ(t) dt` (`u ≥ 1`), purely analytic strict
   positivity `0 < ρ(u)` (`∀ u > -1`), strict monotonicity `StrictAntiOn dickmanRho (Set.Ici 1)`,
   and decay `lim_{u → ∞} ρ(u) = 0`.
4. Closed-form two-stage Buchstab three-term cancellation (`0 < α < min(β, 1/3)`, `β ≤ 1/2`):
   `u_f(1/α) - I_{T_2}(β) - I_{T_3}(α, min(β, 1/3)) = ρ(1/β - 1) - ρ(1/α - 1) > 0`.
-/

set_option autoImplicit false

namespace GoldbachCircleToolkit.DickmanBuchstabDuality

open MeasureTheory intervalIntegral Set Filter
open scoped Topology

/-! ### Stepwise Pure-Mathlib Construction of Normalized Buchstab Pair `(u_F, u_f)` -/

/-- Stepwise integral approximation of `(u_F, u_f)` exact on `(-∞, n + 2]`. -/
noncomputable def uPairAux : ℕ → ℝ → ℝ × ℝ
  | 0, _ => (1, 0)
  | n + 1, s =>
    let prev := uPairAux n
    let k : ℝ := (n : ℝ) + 2
    if s ≤ k then prev s
    else
      ((prev k).1 + ∫ t in k..s, (prev (t - 1)).2 / max (t - 1) 1,
       (prev k).2 + ∫ t in k..s, (prev (t - 1)).1 / max (t - 1) 1)

/-- Normalized Buchstab pair `(u_F(s), u_f(s))`. -/
noncomputable def uPair (s : ℝ) : ℝ × ℝ :=
  uPairAux (Nat.ceil s) s

/-- Normalized upper linear-sieve Buchstab function `u_F(s) = s F(s) / (2 e^γ)`. -/
noncomputable def u_F (s : ℝ) : ℝ := (uPair s).1

/-- Normalized lower linear-sieve Buchstab function `u_f(s) = s f(s) / (2 e^γ)`. -/
noncomputable def u_f (s : ℝ) : ℝ := (uPair s).2

theorem uPairAux_eq_of_le :
    ∀ {m n : ℕ} {s : ℝ}, s ≤ (m : ℝ) + 2 → m ≤ n → uPairAux n s = uPairAux m s := by
  intro m n s hsm hmn
  induction n with
  | zero =>
    have hm0 : m = 0 := Nat.le_zero.mp hmn
    subst hm0
    rfl
  | succ n ih =>
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · rfl
    · have hmn' : m ≤ n := Nat.lt_succ_iff.mp hlt
      have hsn : s ≤ (n : ℝ) + 2 := by
        have : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn'
        linarith
      dsimp only [uPairAux]
      split_ifs with h
      · exact ih hmn'
      · exact absurd hsn h

theorem uPair_eq_aux {n : ℕ} {s : ℝ} (hs : s ≤ (n : ℝ) + 2) :
    uPair s = uPairAux n s := by
  unfold uPair
  have hceil : s ≤ (Nat.ceil s : ℝ) + 2 := by
    have := Nat.le_ceil s
    linarith
  have h1 := uPairAux_eq_of_le hs (le_max_left n (Nat.ceil s))
  have h2 := uPairAux_eq_of_le hceil (le_max_right n (Nat.ceil s))
  exact h2.symm.trans h1

theorem uPairAux_continuous (n : ℕ) : Continuous (uPairAux n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    let prev := uPairAux n
    let k : ℝ := (n : ℝ) + 2
    have hden_ne : ∀ t : ℝ, max (t - 1) 1 ≠ 0 := fun t => by
      have : (1 : ℝ) ≤ max (t - 1) 1 := le_max_right _ _
      linarith
    have hg2 : Continuous (fun t : ℝ => (prev (t - 1)).2 / max (t - 1) 1) :=
      ((continuous_snd.comp (ih.comp (continuous_id.sub continuous_const)))).div
        ((continuous_id.sub continuous_const).max continuous_const) hden_ne
    have hg1 : Continuous (fun t : ℝ => (prev (t - 1)).1 / max (t - 1) 1) :=
      ((continuous_fst.comp (ih.comp (continuous_id.sub continuous_const)))).div
        ((continuous_id.sub continuous_const).max continuous_const) hden_ne
    have hprim2 : Continuous (fun s : ℝ => (prev k).1 + ∫ t in k..s, (prev (t - 1)).2 / max (t - 1) 1) :=
      continuous_const.add (intervalIntegral.continuous_primitive (fun a b => hg2.intervalIntegrable a b) k)
    have hprim1 : Continuous (fun s : ℝ => (prev k).2 + ∫ t in k..s, (prev (t - 1)).1 / max (t - 1) 1) :=
      continuous_const.add (intervalIntegral.continuous_primitive (fun a b => hg1.intervalIntegrable a b) k)
    change Continuous (fun s : ℝ => if s ≤ k then prev s else
      ((prev k).1 + ∫ t in k..s, (prev (t - 1)).2 / max (t - 1) 1,
       (prev k).2 + ∫ t in k..s, (prev (t - 1)).1 / max (t - 1) 1))
    refine Continuous.if_le ih (hprim2.prodMk hprim1) continuous_id continuous_const ?_
    intro s hs
    subst hs
    simp

theorem uPair_continuous : Continuous uPair := by
  rw [continuous_iff_continuousAt]
  intro x
  let n : ℕ := Nat.ceil x + 1
  have hlt : x < (n : ℝ) + 2 := by
    have := Nat.le_ceil x
    push_cast [n]
    linarith
  refine (uPairAux_continuous n).continuousAt.congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hlt] with y hy
  exact uPair_eq_aux (le_of_lt hy)

theorem u_F_continuous : Continuous u_F := continuous_fst.comp uPair_continuous
theorem u_f_continuous : Continuous u_f := continuous_snd.comp uPair_continuous

theorem u_F_continuousOn : ContinuousOn u_F (Set.Ioi 0) := u_F_continuous.continuousOn
theorem u_f_continuousOn : ContinuousOn u_f (Set.Ioi 0) := u_f_continuous.continuousOn

theorem u_f_le_two {s : ℝ} (hs : s ≤ 2) : u_f s = 0 := by
  unfold u_f
  rw [uPair_eq_aux (n := 0) (by simpa using hs)]
  rfl

theorem u_F_on_zero_three {s : ℝ} (_hs0 : 0 < s) (hs3 : s ≤ 3) : u_F s = 1 := by
  unfold u_F
  rw [uPair_eq_aux (n := 1) (by norm_num; exact hs3)]
  simp only [uPairAux]
  split_ifs with h
  · rfl
  · simp

private lemma uPair_integral_from_two_aux :
    ∀ (n : ℕ) {s : ℝ}, 2 ≤ s → s ≤ (n : ℝ) + 2 →
      u_F s = 1 + (∫ t in (2 : ℝ)..s, u_f (t - 1) / (t - 1)) ∧
      u_f s = ∫ t in (2 : ℝ)..s, u_F (t - 1) / (t - 1) := by
  intro n
  induction n with
  | zero =>
    intro s hs2 hs0
    have hse : s = 2 := by simp at hs0; linarith
    subst hse
    have hF2 : u_F 2 = 1 := u_F_on_zero_three (by norm_num) (by norm_num)
    have hf2 : u_f 2 = 0 := u_f_le_two le_rfl
    simp [hF2, hf2]
  | succ n ih =>
    intro s hs2 hsn1
    let k : ℝ := (n : ℝ) + 2
    by_cases hsk : s ≤ k
    · exact ih hs2 hsk
    · have hks : k < s := lt_of_not_ge hsk
      have hk2 : 2 ≤ k := by
        have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        dsimp [k]
        linarith
      have ⟨ihF, ihf⟩ := ih hk2 le_rfl
      have hpair_s : uPair s =
          ((uPairAux n k).1 + ∫ t in k..s, (uPairAux n (t - 1)).2 / max (t - 1) 1,
           (uPairAux n k).2 + ∫ t in k..s, (uPairAux n (t - 1)).1 / max (t - 1) 1) := by
        rw [uPair_eq_aux (n := n + 1) hsn1]
        dsimp only [uPairAux]
        change (if s ≤ k then uPairAux n s else _) = _
        split_ifs
        rfl
      have hpair_k : uPairAux n k = (u_F k, u_f k) := by
        have hk_eq : uPair k = uPairAux n k := uPair_eq_aux le_rfl
        unfold u_F u_f
        rw [hk_eq]
      have hcongr2 : (∫ t in k..s, (uPairAux n (t - 1)).2 / max (t - 1) 1) =
          ∫ t in k..s, u_f (t - 1) / (t - 1) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [Set.uIcc_of_le hks.le] at ht
        have ht_le : t - 1 ≤ k := by
          have : s ≤ k + 1 := by push_cast [k] at hsn1 ⊢; linarith
          linarith [ht.2]
        have ht_ge1 : 1 ≤ t - 1 := by linarith [ht.1, hk2]
        have haux : uPair (t - 1) = uPairAux n (t - 1) := uPair_eq_aux ht_le
        unfold u_f
        rw [haux, max_eq_left ht_ge1]
      have hcongr1 : (∫ t in k..s, (uPairAux n (t - 1)).1 / max (t - 1) 1) =
          ∫ t in k..s, u_F (t - 1) / (t - 1) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [Set.uIcc_of_le hks.le] at ht
        have ht_le : t - 1 ≤ k := by
          have : s ≤ k + 1 := by push_cast [k] at hsn1 ⊢; linarith
          linarith [ht.2]
        have ht_ge1 : 1 ≤ t - 1 := by linarith [ht.1, hk2]
        have haux : uPair (t - 1) = uPairAux n (t - 1) := uPair_eq_aux ht_le
        unfold u_F
        rw [haux, max_eq_left ht_ge1]
      have hint_f : ∀ a b : ℝ, 2 ≤ a → a ≤ b →
          IntervalIntegrable (fun t : ℝ => u_f (t - 1) / (t - 1)) volume a b := fun a b ha hab => by
        refine (ContinuousOn.div (u_f_continuous.comp (continuous_id.sub continuous_const)).continuousOn
          (continuousOn_id.sub continuousOn_const) ?_).intervalIntegrable_of_Icc hab
        intro t ht; change t - 1 ≠ 0; linarith [ht.1, ha]
      have hint_F : ∀ a b : ℝ, 2 ≤ a → a ≤ b →
          IntervalIntegrable (fun t : ℝ => u_F (t - 1) / (t - 1)) volume a b := fun a b ha hab => by
        refine (ContinuousOn.div (u_F_continuous.comp (continuous_id.sub continuous_const)).continuousOn
          (continuousOn_id.sub continuousOn_const) ?_).intervalIntegrable_of_Icc hab
        intro t ht; change t - 1 ≠ 0; linarith [ht.1, ha]
      constructor
      · have hFs : u_F s = u_F k + ∫ t in k..s, u_f (t - 1) / (t - 1) := by
          change (uPair s).1 = u_F k + ∫ t in k..s, u_f (t - 1) / (t - 1)
          rw [hpair_s, hpair_k, hcongr2]
        rw [hFs, ihF, add_assoc,
          intervalIntegral.integral_add_adjacent_intervals (hint_f 2 k le_rfl hk2) (hint_f k s hk2 hks.le)]
      · have hfs : u_f s = u_f k + ∫ t in k..s, u_F (t - 1) / (t - 1) := by
          change (uPair s).2 = u_f k + ∫ t in k..s, u_F (t - 1) / (t - 1)
          rw [hpair_s, hpair_k, hcongr1]
        rw [hfs, ihf,
          intervalIntegral.integral_add_adjacent_intervals (hint_F 2 k le_rfl hk2) (hint_F k s hk2 hks.le)]

theorem u_F_integral_eq {a s : ℝ} (ha : 2 ≤ a) (has : a ≤ s) :
    u_F s - u_F a = ∫ t in a..s, u_f (t - 1) / (t - 1) := by
  have hceil_s : s ≤ (Nat.ceil s : ℝ) + 2 := by have := Nat.le_ceil s; linarith
  have hceil_a : a ≤ (Nat.ceil a : ℝ) + 2 := by have := Nat.le_ceil a; linarith
  have hs_eq := (uPair_integral_from_two_aux (Nat.ceil s) (ha.trans has) hceil_s).1
  have ha_eq := (uPair_integral_from_two_aux (Nat.ceil a) ha hceil_a).1
  have hint1 : IntervalIntegrable (fun t : ℝ => u_f (t - 1) / (t - 1)) volume 2 a := by
    refine (ContinuousOn.div (u_f_continuous.comp (continuous_id.sub continuous_const)).continuousOn
      (continuousOn_id.sub continuousOn_const) ?_).intervalIntegrable_of_Icc ha
    intro t ht; change t - 1 ≠ 0; linarith [ht.1]
  have hint2 : IntervalIntegrable (fun t : ℝ => u_f (t - 1) / (t - 1)) volume a s := by
    refine (ContinuousOn.div (u_f_continuous.comp (continuous_id.sub continuous_const)).continuousOn
      (continuousOn_id.sub continuousOn_const) ?_).intervalIntegrable_of_Icc has
    intro t ht; change t - 1 ≠ 0; linarith [ht.1, ha]
  have hadj := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  linarith

theorem u_f_integral_eq {a s : ℝ} (ha : 2 ≤ a) (has : a ≤ s) :
    u_f s - u_f a = ∫ t in a..s, u_F (t - 1) / (t - 1) := by
  have hceil_s : s ≤ (Nat.ceil s : ℝ) + 2 := by have := Nat.le_ceil s; linarith
  have hceil_a : a ≤ (Nat.ceil a : ℝ) + 2 := by have := Nat.le_ceil a; linarith
  have hs_eq := (uPair_integral_from_two_aux (Nat.ceil s) (ha.trans has) hceil_s).2
  have ha_eq := (uPair_integral_from_two_aux (Nat.ceil a) ha hceil_a).2
  have hint1 : IntervalIntegrable (fun t : ℝ => u_F (t - 1) / (t - 1)) volume 2 a := by
    refine (ContinuousOn.div (u_F_continuous.comp (continuous_id.sub continuous_const)).continuousOn
      (continuousOn_id.sub continuousOn_const) ?_).intervalIntegrable_of_Icc ha
    intro t ht; change t - 1 ≠ 0; linarith [ht.1]
  have hint2 : IntervalIntegrable (fun t : ℝ => u_F (t - 1) / (t - 1)) volume a s := by
    refine (ContinuousOn.div (u_F_continuous.comp (continuous_id.sub continuous_const)).continuousOn
      (continuousOn_id.sub continuousOn_const) ?_).intervalIntegrable_of_Icc has
    intro t ht; change t - 1 ≠ 0; linarith [ht.1, ha]
  have hadj := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  linarith

/-- Normalized Buchstab difference `q_norm(s) = u_F(s) - u_f(s) = s (F(s) - f(s)) / (2 e^γ)`. -/
noncomputable def q_norm (s : ℝ) : ℝ := u_F s - u_f s

/-- Exact Dickman function `ρ(u) = q_norm(u + 1)` defined directly via Buchstab duality. -/
noncomputable def dickmanRho (u : ℝ) : ℝ := q_norm (u + 1)

theorem q_norm_continuousOn : ContinuousOn q_norm (Set.Ioi 0) :=
  u_F_continuousOn.sub u_f_continuousOn

theorem dickmanRho_continuousOn : ContinuousOn dickmanRho (Set.Ioi (-1)) := by
  refine q_norm_continuousOn.comp (continuousOn_id.add continuousOn_const) ?_
  intro u hu
  change -1 < u at hu
  change 0 < u + 1
  linarith

theorem q_norm_on_zero_two {s : ℝ} (hs0 : 0 < s) (hs2 : s ≤ 2) : q_norm s = 1 := by
  unfold q_norm
  rw [u_F_on_zero_three hs0 (by linarith), u_f_le_two hs2, sub_zero]

theorem dickmanRho_on_neg_one_one {u : ℝ} (hu0 : -1 < u) (hu1 : u ≤ 1) : dickmanRho u = 1 :=
  q_norm_on_zero_two (by linarith) (by linarith)

private lemma continuousOn_div_shift_one {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Ioi 0))
    {a b : ℝ} (ha : 1 < a) :
    ContinuousOn (fun t => g (t - 1) / (t - 1)) (Set.Icc a b) := by
  refine ContinuousOn.div (hg.comp (continuousOn_id.sub continuousOn_const) ?_)
    (continuousOn_id.sub continuousOn_const) ?_
  · intro t ht; change 0 < t - 1; linarith [ht.1]
  · intro t ht; change t - 1 ≠ 0; linarith [ht.1]

theorem q_norm_integral_eq {a s : ℝ} (ha : 2 ≤ a) (has : a ≤ s) :
    q_norm s - q_norm a = -∫ t in a..s, q_norm (t - 1) / (t - 1) := by
  have hF := u_F_integral_eq ha has
  have hf := u_f_integral_eq ha has
  have hintF : IntervalIntegrable (fun t => u_F (t - 1) / (t - 1)) volume a s :=
    (continuousOn_div_shift_one u_F_continuousOn (by linarith)).intervalIntegrable_of_Icc has
  have hintf : IntervalIntegrable (fun t => u_f (t - 1) / (t - 1)) volume a s :=
    (continuousOn_div_shift_one u_f_continuousOn (by linarith)).intervalIntegrable_of_Icc has
  have hsub : ∫ t in a..s, q_norm (t - 1) / (t - 1) =
      (∫ t in a..s, u_F (t - 1) / (t - 1)) - (∫ t in a..s, u_f (t - 1) / (t - 1)) := by
    rw [← intervalIntegral.integral_sub hintF hintf]
    refine intervalIntegral.integral_congr fun t _ => ?_
    unfold q_norm
    ring
  rw [hsub]
  unfold q_norm
  linarith

/-! ### Differentiability of `u_F`, `u_f`, and `q_norm` on `(2, ∞)` -/

theorem hasDerivAt_u_F {s : ℝ} (hs : 2 < s) :
    HasDerivAt u_F (u_f (s - 1) / (s - 1)) s := by
  have hc_on : ContinuousOn (fun t => u_f (t - 1) / (t - 1)) (Set.Ioi 1) := by
    refine ContinuousOn.div (u_f_continuousOn.comp (continuousOn_id.sub continuousOn_const) ?_)
      (continuousOn_id.sub continuousOn_const) ?_
    · intro t ht; change 1 < t at ht; change 0 < t - 1; linarith
    · intro t ht; change 1 < t at ht; change t - 1 ≠ 0; linarith
  have hcont : ContinuousAt (fun t => u_f (t - 1) / (t - 1)) s :=
    hc_on.continuousAt (Ioi_mem_nhds (by linarith))
  have hint : IntervalIntegrable (fun t => u_f (t - 1) / (t - 1)) volume 2 s :=
    (continuousOn_div_shift_one u_f_continuousOn (by norm_num)).intervalIntegrable_of_Icc hs.le
  have hprim : HasDerivAt (fun x => u_F 2 + ∫ t in (2 : ℝ)..x, u_f (t - 1) / (t - 1))
      (u_f (s - 1) / (s - 1)) s := by
    have hd := intervalIntegral.integral_hasDerivAt_right hint
      (hc_on.stronglyMeasurableAtFilter isOpen_Ioi s (by simp only [Set.mem_Ioi]; linarith))
      hcont
    simpa using hd.const_add (u_F 2)
  refine hprim.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hs] with x hx
  have h := u_F_integral_eq le_rfl (le_of_lt hx)
  linarith

theorem hasDerivAt_u_f {s : ℝ} (hs : 2 < s) :
    HasDerivAt u_f (u_F (s - 1) / (s - 1)) s := by
  have hc_on : ContinuousOn (fun t => u_F (t - 1) / (t - 1)) (Set.Ioi 1) := by
    refine ContinuousOn.div (u_F_continuousOn.comp (continuousOn_id.sub continuousOn_const) ?_)
      (continuousOn_id.sub continuousOn_const) ?_
    · intro t ht; change 1 < t at ht; change 0 < t - 1; linarith
    · intro t ht; change 1 < t at ht; change t - 1 ≠ 0; linarith
  have hcont : ContinuousAt (fun t => u_F (t - 1) / (t - 1)) s :=
    hc_on.continuousAt (Ioi_mem_nhds (by linarith))
  have hint : IntervalIntegrable (fun t => u_F (t - 1) / (t - 1)) volume 2 s :=
    (continuousOn_div_shift_one u_F_continuousOn (by norm_num)).intervalIntegrable_of_Icc hs.le
  have hprim : HasDerivAt (fun x => u_f 2 + ∫ t in (2 : ℝ)..x, u_F (t - 1) / (t - 1))
      (u_F (s - 1) / (s - 1)) s := by
    have hd := intervalIntegral.integral_hasDerivAt_right hint
      (hc_on.stronglyMeasurableAtFilter isOpen_Ioi s (by simp only [Set.mem_Ioi]; linarith))
      hcont
    simpa using hd.const_add (u_f 2)
  refine hprim.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hs] with x hx
  have h := u_f_integral_eq le_rfl (le_of_lt hx)
  linarith

theorem hasDerivAt_q_norm {s : ℝ} (hs : 2 < s) :
    HasDerivAt q_norm (-q_norm (s - 1) / (s - 1)) s := by
  have h := (hasDerivAt_u_F hs).sub (hasDerivAt_u_f hs)
  have hfun : u_F - u_f = q_norm := rfl
  rw [hfun] at h
  convert h using 1
  unfold q_norm
  ring

/-! ### Moving-Window Average Identity `(s - 1) * q_norm s = ∫_{s-1}^s q_norm` and Strict Positivity -/

theorem q_norm_moving_window_eq {s : ℝ} (hs : 2 ≤ s) :
    (s - 1) * q_norm s = ∫ t in (s - 1)..s, q_norm t := by
  let W : ℝ → ℝ := fun x => (x - 1) * q_norm x - (∫ t in (1 : ℝ)..x, q_norm t) +
      (∫ t in (1 : ℝ)..(x - 1), q_norm t)
  have hsplit : ∀ x : ℝ, 2 ≤ x →
      (∫ t in (1 : ℝ)..x, q_norm t) - (∫ t in (1 : ℝ)..(x - 1), q_norm t) =
        ∫ t in (x - 1)..x, q_norm t := by
    intro x hx
    have hi1 : IntervalIntegrable q_norm volume 1 (x - 1) :=
      (q_norm_continuousOn.mono fun t ht => by simp only [Set.mem_Ioi]; linarith [ht.1]).intervalIntegrable_of_Icc
        (by linarith)
    have hi2 : IntervalIntegrable q_norm volume (x - 1) x :=
      (q_norm_continuousOn.mono fun t ht => by simp only [Set.mem_Ioi]; linarith [ht.1]).intervalIntegrable_of_Icc
        (by linarith)
    have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    linarith
  have hW2 : W 2 = 0 := by
    dsimp only [W]
    have hq2 : q_norm 2 = 1 := q_norm_on_zero_two (by norm_num) le_rfl
    have hint12 : ∫ t in (1 : ℝ)..2, q_norm t = 1 := by
      have hcongr : ∫ t in (1 : ℝ)..2, q_norm t = ∫ _ in (1 : ℝ)..2, (1 : ℝ) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [Set.uIcc_of_le (by norm_num)] at ht
        exact q_norm_on_zero_two (by linarith [ht.1]) ht.2
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
      norm_num
    have h21 : (2 : ℝ) - 1 = 1 := by norm_num
    rw [hq2, hint12, h21, intervalIntegral.integral_same]
    ring
  rcases eq_or_lt_of_le hs with rfl | hlt
  · have hsp := hsplit 2 le_rfl
    dsimp only [W] at hW2
    linarith
  · have hW_cont : ContinuousOn W (Set.Icc 2 s) := by
      have hc1 : ContinuousOn (fun x : ℝ => (x - 1) * q_norm x) (Set.Icc 2 s) :=
        (continuousOn_id.sub continuousOn_const).mul
          (q_norm_continuousOn.mono fun x hx => by simp only [Set.mem_Ioi]; linarith [hx.1])
      have hi_big : IntervalIntegrable q_norm volume 1 s :=
        (q_norm_continuousOn.mono fun t ht => by simp only [Set.mem_Ioi]; linarith [ht.1]).intervalIntegrable_of_Icc
          (by linarith)
      have hc2 : ContinuousOn (fun x => ∫ t in (1 : ℝ)..x, q_norm t) (Set.Icc 2 s) := by
        have hprim := intervalIntegral.continuousOn_primitive_interval' hi_big left_mem_uIcc
        rw [Set.uIcc_of_le (by linarith : (1 : ℝ) ≤ s)] at hprim
        exact hprim.mono (Set.Icc_subset_Icc (by norm_num) le_rfl)
      have hc3 : ContinuousOn (fun x => ∫ t in (1 : ℝ)..(x - 1), q_norm t) (Set.Icc 2 s) := by
        have hprim := intervalIntegral.continuousOn_primitive_interval' hi_big left_mem_uIcc
        rw [Set.uIcc_of_le (by linarith : (1 : ℝ) ≤ s)] at hprim
        exact hprim.comp (continuousOn_id.sub continuousOn_const) fun x hx => by
          change 1 ≤ x - 1 ∧ x - 1 ≤ s
          exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      exact (hc1.sub hc2).add hc3
    have hW_deriv : ∀ x ∈ Set.Ioo 2 s, HasDerivAt W 0 x := by
      intro x hx
      have hx2 : 2 < x := hx.1
      have hlin : HasDerivAt (fun y : ℝ => y - 1) 1 x := (hasDerivAt_id' x).sub_const 1
      have hd1 : HasDerivAt (fun y : ℝ => (y - 1) * q_norm y)
          (1 * q_norm x + (x - 1) * (-q_norm (x - 1) / (x - 1))) x :=
        hlin.mul (hasDerivAt_q_norm hx2)
      have hmeas : StronglyMeasurableAtFilter q_norm (𝓝 x) volume :=
        q_norm_continuousOn.stronglyMeasurableAtFilter isOpen_Ioi x (by simp only [Set.mem_Ioi]; linarith)
      have hmeas1 : StronglyMeasurableAtFilter q_norm (𝓝 (x - 1)) volume :=
        q_norm_continuousOn.stronglyMeasurableAtFilter isOpen_Ioi (x - 1) (by simp only [Set.mem_Ioi]; linarith)
      have hi_x : IntervalIntegrable q_norm volume 1 x :=
        (q_norm_continuousOn.mono fun t ht => by simp only [Set.mem_Ioi]; linarith [ht.1]).intervalIntegrable_of_Icc
          (by linarith)
      have hi_x1 : IntervalIntegrable q_norm volume 1 (x - 1) :=
        (q_norm_continuousOn.mono fun t ht => by simp only [Set.mem_Ioi]; linarith [ht.1]).intervalIntegrable_of_Icc
          (by linarith)
      have hd2 : HasDerivAt (fun y => ∫ t in (1 : ℝ)..y, q_norm t) (q_norm x) x :=
        intervalIntegral.integral_hasDerivAt_right hi_x hmeas
          (q_norm_continuousOn.continuousAt (Ioi_mem_nhds (by linarith)))
      have hd3_inner : HasDerivAt (fun z => ∫ t in (1 : ℝ)..z, q_norm t) (q_norm (x - 1)) (x - 1) :=
        intervalIntegral.integral_hasDerivAt_right hi_x1 hmeas1
          (q_norm_continuousOn.continuousAt (Ioi_mem_nhds (by linarith)))
      have hd3 : HasDerivAt (fun y => ∫ t in (1 : ℝ)..(y - 1), q_norm t) (q_norm (x - 1) * 1) x := by
        simpa [Function.comp_def] using hd3_inner.comp x hlin
      have hd_tot : HasDerivAt W
          (1 * q_norm x + (x - 1) * (-q_norm (x - 1) / (x - 1)) - q_norm x + q_norm (x - 1) * 1) x :=
        (hd1.sub hd2).add hd3
      have hzero : 1 * q_norm x + (x - 1) * (-q_norm (x - 1) / (x - 1)) - q_norm x + q_norm (x - 1) * 1 = 0 := by
        have hne : x - 1 ≠ 0 := by linarith
        field_simp [hne]
        ring
      rwa [hzero] at hd_tot
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlt.le hW_cont hW_deriv
      intervalIntegrable_const
    rw [intervalIntegral.integral_zero, hW2, sub_zero] at hftc
    have hsp := hsplit s hs
    have hWs : W s = (s - 1) * q_norm s - (∫ t in (1 : ℝ)..s, q_norm t) +
        (∫ t in (1 : ℝ)..(s - 1), q_norm t) := rfl
    rw [hWs] at hftc
    linarith

private theorem q_norm_pos_on_Icc_nat :
    ∀ n : ℕ, ∀ s ∈ Set.Icc (1 : ℝ) ((n : ℝ) + 2), 0 < q_norm s := by
  intro n
  induction n with
  | zero =>
    intro s hs
    rw [q_norm_on_zero_two (by linarith [hs.1]) (by norm_num at hs; exact hs.2)]
    exact zero_lt_one
  | succ n ih =>
    intro s hs
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    by_cases hle : s ≤ (n : ℝ) + 2
    · exact ih s ⟨hs.1, hle⟩
    · push Not at hle
      set B : Set ℝ := Set.Icc ((n : ℝ) + 2) (((n + 1 : ℕ) : ℝ) + 2) ∩ q_norm ⁻¹' Set.Iic 0
      by_contra hnotpos
      push Not at hnotpos
      have hB_ne : B.Nonempty := ⟨s, ⟨hle.le, hs.2⟩, hnotpos⟩
      have hB_bdd : BddBelow B := ⟨(n : ℝ) + 2, fun x hx => hx.1.1⟩
      have hB_closed : IsClosed B := by
        have hsub : Set.Icc ((n : ℝ) + 2) (((n + 1 : ℕ) : ℝ) + 2) ⊆ Set.Ioi 0 := fun x hx => by
          simp only [Set.mem_Ioi]; linarith [hx.1]
        exact (q_norm_continuousOn.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      have hs0_mem : sInf B ∈ B := hB_closed.csInf_mem hB_ne hB_bdd
      set s₀ := sInf B
      have hs₀_ge : (n : ℝ) + 2 ≤ s₀ := hs0_mem.1.1
      have hs₀_gt : (n : ℝ) + 2 < s₀ := by
        rcases eq_or_lt_of_le hs₀_ge with heq | hgt
        · have hpos_left := ih ((n : ℝ) + 2) ⟨by linarith, le_rfl⟩
          rw [heq] at hpos_left
          have hle0 : q_norm s₀ ≤ 0 := hs0_mem.2
          linarith
        · exact hgt
      have hs₀_gt2 : 2 < s₀ := by linarith
      have hq_s0 : q_norm s₀ ≤ 0 := hs0_mem.2
      have hpos_left_win : ∀ t ∈ Set.Ico (s₀ - 1) s₀, 0 < q_norm t := by
        intro t ht
        rcases le_or_gt t ((n : ℝ) + 2) with ht_le | ht_gt
        · exact ih t ⟨by linarith [ht.1], ht_le⟩
        · by_contra hle0
          push Not at hle0
          have htB : t ∈ B := ⟨⟨ht_gt.le, by linarith [ht.2, hs0_mem.1.2]⟩, hle0⟩
          have hcs := csInf_le hB_bdd htB
          linarith [ht.2]
      have hpos_end : 0 < q_norm (s₀ - 1) := hpos_left_win (s₀ - 1) ⟨le_rfl, by linarith⟩
      have hcont_end : ContinuousAt q_norm (s₀ - 1) :=
        q_norm_continuousOn.continuousAt (Ioi_mem_nhds (by linarith))
      rw [Metric.continuousAt_iff] at hcont_end
      obtain ⟨δ, hδ_pos, hδ⟩ := hcont_end (q_norm (s₀ - 1) / 2) (by linarith)
      set η := min (δ / 2) (1 / 2)
      have hη_pos : 0 < η := lt_min (by linarith) (by norm_num)
      have hη_le1 : η ≤ 1 := le_trans (min_le_right _ _) (by norm_num)
      have hi1 : IntervalIntegrable q_norm volume (s₀ - 1) (s₀ - 1 + η) :=
        (q_norm_continuousOn.mono fun t ht => by simp only [Set.mem_Ioi]; linarith [ht.1]).intervalIntegrable_of_Icc
          (by linarith)
      have hi2 : IntervalIntegrable q_norm volume (s₀ - 1 + η) s₀ :=
        (q_norm_continuousOn.mono fun t ht => by simp only [Set.mem_Ioi]; linarith [ht.1]).intervalIntegrable_of_Icc
          (by linarith)
      have hsplit_int := (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
      have hint1_pos : η * (q_norm (s₀ - 1) / 2) ≤ ∫ t in (s₀ - 1)..(s₀ - 1 + η), q_norm t := by
        have hle_on : ∀ t ∈ Set.Icc (s₀ - 1) (s₀ - 1 + η), q_norm (s₀ - 1) / 2 ≤ q_norm t := by
          intro t ht
          have hdist : dist t (s₀ - 1) < δ := by
            rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]
            have : η ≤ δ / 2 := min_le_left _ _
            linarith [ht.2]
          have hd := hδ hdist
          rw [Real.dist_eq, abs_lt] at hd
          linarith [hd.1]
        have hmono := intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hi1 hle_on
        rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
        linarith
      have hint2_nn : 0 ≤ ∫ t in (s₀ - 1 + η)..s₀, q_norm t := by
        refine intervalIntegral.integral_nonneg (by linarith) fun t ht => ?_
        rcases eq_or_lt_of_le ht.2 with rfl | hlt_s0
        · by_contra hneg
          push Not at hneg
          have hc0 : ContinuousAt q_norm s₀ :=
            q_norm_continuousOn.continuousAt (Ioi_mem_nhds (by linarith))
          rw [Metric.continuousAt_iff] at hc0
          obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hc0 (-q_norm s₀ / 2) (by linarith)
          set t₁ := max (s₀ - 1) (s₀ - δ₀ / 2)
          have ht₁_lt : t₁ < s₀ := max_lt (by linarith) (by linarith)
          have ht₁_ge : s₀ - 1 ≤ t₁ := le_max_left _ _
          have hpt := hpos_left_win t₁ ⟨ht₁_ge, ht₁_lt⟩
          have hd0 : dist t₁ s₀ < δ₀ := by
            rw [Real.dist_eq, abs_of_neg (by linarith)]
            have : s₀ - δ₀ / 2 ≤ t₁ := le_max_right _ _
            linarith
          have hclose := hδ₀ hd0
          rw [Real.dist_eq, abs_lt] at hclose
          linarith [hclose.2]
        · exact (hpos_left_win t ⟨by linarith [ht.1], hlt_s0⟩).le
      have hmw := q_norm_moving_window_eq hs₀_gt2.le
      have hlhs_le : (s₀ - 1) * q_norm s₀ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hq_s0
      have hrhs_pos : 0 < ∫ t in (s₀ - 1)..s₀, q_norm t := by
        have : 0 < η * (q_norm (s₀ - 1) / 2) := mul_pos hη_pos (by linarith)
        linarith
      linarith

/-- `q_norm s > 0` for EVERY `s > 0` (purely analytic proof, zero approximations). -/
theorem q_norm_pos {s : ℝ} (hs : 0 < s) : 0 < q_norm s := by
  rcases le_or_gt s 2 with hs2 | hs2
  · rw [q_norm_on_zero_two hs hs2]; exact zero_lt_one
  · exact q_norm_pos_on_Icc_nat (Nat.ceil s) s ⟨by linarith, by linarith [Nat.le_ceil s]⟩

/-- `dickmanRho u > 0` for EVERY `u > -1` (in particular all `u ≥ 0`). -/
theorem dickmanRho_pos {u : ℝ} (hu : -1 < u) : 0 < dickmanRho u :=
  q_norm_pos (by linarith)

/-- `q_norm` is strictly decreasing on `[2, ∞)`. -/
theorem q_norm_strictAntiOn : StrictAntiOn q_norm (Set.Ici 2) := by
  intro a ha b hb hab
  simp only [Set.mem_Ici] at ha hb
  have h := q_norm_integral_eq ha hab.le
  have hint_cont : ContinuousOn (fun t => q_norm (t - 1) / (t - 1)) (Set.Icc a b) :=
    continuousOn_div_shift_one q_norm_continuousOn (by linarith)
  have hmin_pos : ∃ c₀ > 0, ∀ t ∈ Set.Icc a b, c₀ ≤ q_norm (t - 1) / (t - 1) := by
    obtain ⟨t₀, ht₀_mem, ht₀_min⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hab.le) hint_cont
    refine ⟨q_norm (t₀ - 1) / (t₀ - 1), ?_, fun t ht => ht₀_min ht⟩
    exact div_pos (q_norm_pos (by linarith [ht₀_mem.1])) (by linarith [ht₀_mem.1])
  rcases hmin_pos with ⟨c₀, hc₀_pos, hc₀_le⟩
  have hint_ge : (b - a) * c₀ ≤ ∫ t in a..b, q_norm (t - 1) / (t - 1) := by
    have hi_ab : IntervalIntegrable (fun t => q_norm (t - 1) / (t - 1)) volume a b :=
      hint_cont.intervalIntegrable_of_Icc hab.le
    have hm := intervalIntegral.integral_mono_on hab.le intervalIntegrable_const hi_ab hc₀_le
    rwa [intervalIntegral.integral_const, smul_eq_mul] at hm
  have hpos : 0 < ∫ t in a..b, q_norm (t - 1) / (t - 1) :=
    lt_of_lt_of_le (mul_pos (by linarith) hc₀_pos) hint_ge
  linarith

/-- `dickmanRho` is strictly decreasing on `[1, ∞)`. -/
theorem dickmanRho_strictAntiOn : StrictAntiOn dickmanRho (Set.Ici 1) := by
  intro a ha b hb hab
  simp only [Set.mem_Ici] at ha hb
  exact q_norm_strictAntiOn (show (2 : ℝ) ≤ a + 1 by linarith)
    (show (2 : ℝ) ≤ b + 1 by linarith) (by linarith)

/-! ### Exact Closed-Form Chain-Rule Antiderivatives for Two-Stage Buchstab Integrals -/

theorem integral_u_F_div_sub_eq {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbc : 2 * b ≤ c) :
    ∫ x in a..b, u_F ((c - x) / x) / (x * (c - x)) = (u_f (c / a) - u_f (c / b)) / c := by
  have hc_pos : 0 < c := by linarith
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · let Φ : ℝ → ℝ := fun x => -(u_f (c / x) / c)
    have hΦ_cont : ContinuousOn Φ (Set.Icc a b) := by
      refine ContinuousOn.neg (ContinuousOn.div_const ?_ c)
      refine u_f_continuousOn.comp (continuousOn_const.div continuousOn_id fun x hx => by change x ≠ 0; linarith [hx.1]) ?_
      intro x hx; change 0 < c / x; exact div_pos hc_pos (by linarith [hx.1])
    have hΦ_deriv : ∀ x ∈ Set.Ioo a b,
        HasDerivAt Φ (u_F ((c - x) / x) / (x * (c - x))) x := by
      intro x hx
      have hx_pos : 0 < x := lt_trans ha hx.1
      have hcx_gt2 : 2 < c / x := by
        rw [lt_div_iff₀ hx_pos]; linarith [hx.2]
      have hd_div : HasDerivAt (fun y => c / y) (-c / x ^ 2) x := by
        simpa [div_eq_mul_inv, sq] using (hasDerivAt_inv hx_pos.ne').const_mul c
      have hd_uf : HasDerivAt (fun y => u_f (c / y))
          ((u_F (c / x - 1) / (c / x - 1)) * (-c / x ^ 2)) x :=
        (hasDerivAt_u_f hcx_gt2).comp x hd_div
      have hd_Φ : HasDerivAt Φ (-(((u_F (c / x - 1) / (c / x - 1)) * (-c / x ^ 2)) / c)) x :=
        (hd_uf.div_const c).neg
      convert hd_Φ using 1
      have hsub : c / x - 1 = (c - x) / x := by field_simp [hx_pos.ne']
      rw [hsub]
      have hcx_ne : c - x ≠ 0 := by linarith [hx.2]
      field_simp [hx_pos.ne', hc_pos.ne', hcx_ne]
    have hcont_int : ContinuousOn (fun x => u_F ((c - x) / x) / (x * (c - x))) (Set.Icc a b) := by
      refine ContinuousOn.div ?_ (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)) ?_
      · refine u_F_continuousOn.comp
          ((continuousOn_const.sub continuousOn_id).div continuousOn_id fun x hx => by change x ≠ 0; linarith [hx.1]) ?_
        intro x hx; change 0 < (c - x) / x
        exact div_pos (by linarith [hx.2]) (by linarith [hx.1])
      · intro x hx; change x * (c - x) ≠ 0
        exact mul_ne_zero (by linarith [hx.1]) (by linarith [hx.2])
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hΦ_cont hΦ_deriv
      (hcont_int.intervalIntegrable_of_Icc hab)
    rw [hftc]
    dsimp only [Φ]
    ring

theorem integral_u_f_div_sub_eq {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbc : 2 * b ≤ c) :
    ∫ x in a..b, u_f ((c - x) / x) / (x * (c - x)) = (u_F (c / a) - u_F (c / b)) / c := by
  have hc_pos : 0 < c := by linarith
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · let Φ : ℝ → ℝ := fun x => -(u_F (c / x) / c)
    have hΦ_cont : ContinuousOn Φ (Set.Icc a b) := by
      refine ContinuousOn.neg (ContinuousOn.div_const ?_ c)
      refine u_F_continuousOn.comp (continuousOn_const.div continuousOn_id fun x hx => by change x ≠ 0; linarith [hx.1]) ?_
      intro x hx; change 0 < c / x; exact div_pos hc_pos (by linarith [hx.1])
    have hΦ_deriv : ∀ x ∈ Set.Ioo a b,
        HasDerivAt Φ (u_f ((c - x) / x) / (x * (c - x))) x := by
      intro x hx
      have hx_pos : 0 < x := lt_trans ha hx.1
      have hcx_gt2 : 2 < c / x := by
        rw [lt_div_iff₀ hx_pos]; linarith [hx.2]
      have hd_div : HasDerivAt (fun y => c / y) (-c / x ^ 2) x := by
        simpa [div_eq_mul_inv, sq] using (hasDerivAt_inv hx_pos.ne').const_mul c
      have hd_uF : HasDerivAt (fun y => u_F (c / y))
          ((u_f (c / x - 1) / (c / x - 1)) * (-c / x ^ 2)) x :=
        (hasDerivAt_u_F hcx_gt2).comp x hd_div
      have hd_Φ : HasDerivAt Φ (-(((u_f (c / x - 1) / (c / x - 1)) * (-c / x ^ 2)) / c)) x :=
        (hd_uF.div_const c).neg
      convert hd_Φ using 1
      have hsub : c / x - 1 = (c - x) / x := by field_simp [hx_pos.ne']
      rw [hsub]
      have hcx_ne : c - x ≠ 0 := by linarith [hx.2]
      field_simp [hx_pos.ne', hc_pos.ne', hcx_ne]
    have hcont_int : ContinuousOn (fun x => u_f ((c - x) / x) / (x * (c - x))) (Set.Icc a b) := by
      refine ContinuousOn.div ?_ (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)) ?_
      · refine u_f_continuousOn.comp
          ((continuousOn_const.sub continuousOn_id).div continuousOn_id fun x hx => by change x ≠ 0; linarith [hx.1]) ?_
        intro x hx; change 0 < (c - x) / x
        exact div_pos (by linarith [hx.2]) (by linarith [hx.1])
      · intro x hx; change x * (c - x) ≠ 0
        exact mul_ne_zero (by linarith [hx.1]) (by linarith [hx.2])
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hΦ_cont hΦ_deriv
      (hcont_int.intervalIntegrable_of_Icc hab)
    rw [hftc]
    dsimp only [Φ]
    ring

/-- **Master Exact Dickman–Buchstab Three-Term Sieve Cancellation Theorem**:
For all `0 < α < β ≤ 1 / 3`, the exact two-stage Buchstab linear-sieve difference evaluates to
`dickmanRho (1 / β - 1) - dickmanRho (1 / α - 1)` and is strictly positive! -/
theorem exact_dickman_buchstab_three_term_cancellation {α β : ℝ}
    (hα : 0 < α) (hαβ : α < β) (hβ : β ≤ 1 / 3) :
    u_f (1 / α) -
      (∫ u₁ in β..(1 / 2 : ℝ), u_F ((1 - u₁) / u₁) / (u₁ * (1 - u₁))) -
      (∫ u₁ in α..β,
        (1 / u₁) * ∫ u₂ in u₁..((1 - u₁) / 2), u_F ((1 - u₁ - u₂) / u₂) / (u₂ * (1 - u₁ - u₂))) =
    dickmanRho (1 / β - 1) - dickmanRho (1 / α - 1) ∧
    0 < dickmanRho (1 / β - 1) - dickmanRho (1 / α - 1) := by
  have hβ_pos : 0 < β := lt_trans hα hαβ
  have hT2 : ∫ u₁ in β..(1 / 2 : ℝ), u_F ((1 - u₁) / u₁) / (u₁ * (1 - u₁)) = u_f (1 / β) := by
    have h := integral_u_F_div_sub_eq hβ_pos (by linarith : β ≤ 1 / 2) (by norm_num : 2 * (1 / 2 : ℝ) ≤ 1)
    have hf2 : u_f (1 / (1 / 2 : ℝ)) = 0 := u_f_le_two (by norm_num)
    rw [h, hf2, sub_zero, div_one]
  have hT3_inner : EqOn
      (fun u₁ => (1 / u₁) * ∫ u₂ in u₁..((1 - u₁) / 2),
        u_F ((1 - u₁ - u₂) / u₂) / (u₂ * (1 - u₁ - u₂)))
      (fun u₁ => u_f ((1 - u₁) / u₁) / (u₁ * (1 - u₁)))
      (Set.uIcc α β) := by
    intro u₁ hu₁
    dsimp only
    rw [Set.uIcc_of_le hαβ.le] at hu₁
    have hu₁_pos : 0 < u₁ := lt_of_lt_of_le hα hu₁.1
    have hu₁_le : u₁ ≤ (1 - u₁) / 2 := by linarith [hu₁.2]
    have h1u_pos : 1 - u₁ ≠ 0 := by linarith [hu₁.2]
    have hinner := integral_u_F_div_sub_eq hu₁_pos hu₁_le (by linarith : 2 * ((1 - u₁) / 2) ≤ 1 - u₁)
    have htwo : (1 - u₁) / ((1 - u₁) / 2) = 2 := by field_simp [h1u_pos]
    rw [hinner, htwo, u_f_le_two le_rfl, sub_zero]
    field_simp [hu₁_pos.ne', h1u_pos]
  have hT3 : ∫ u₁ in α..β,
      (1 / u₁) * ∫ u₂ in u₁..((1 - u₁) / 2), u_F ((1 - u₁ - u₂) / u₂) / (u₂ * (1 - u₁ - u₂)) =
      u_F (1 / α) - u_F (1 / β) := by
    rw [intervalIntegral.integral_congr hT3_inner]
    have h := integral_u_f_div_sub_eq hα hαβ.le (by linarith : 2 * β ≤ 1)
    rw [h, div_one]
  rw [hT2, hT3]
  have h1β_ge : (1 : ℝ) ≤ 1 / β - 1 := by
    have : (3 : ℝ) ≤ 1 / β := (le_div_iff₀ hβ_pos).mpr (by linarith)
    linarith
  have hlt_inv : 1 / β - 1 < 1 / α - 1 := by
    have : 1 / β < 1 / α := one_div_lt_one_div_of_lt hα hαβ
    linarith
  have h1α_ge : (1 : ℝ) ≤ 1 / α - 1 := le_trans h1β_ge hlt_inv.le
  have hstrict := dickmanRho_strictAntiOn h1β_ge h1α_ge hlt_inv
  have hrew : u_f (1 / α) - u_f (1 / β) - (u_F (1 / α) - u_F (1 / β)) =
      dickmanRho (1 / β - 1) - dickmanRho (1 / α - 1) := by
    unfold dickmanRho q_norm
    have h1 : 1 / β - 1 + 1 = 1 / β := by ring
    have h2 : 1 / α - 1 + 1 = 1 / α := by ring
    rw [h1, h2]
    ring
  exact ⟨hrew, by linarith⟩

/-- `q_norm` is antitone on `(0, ∞)` (constant `1` on `(0, 2]` and strictly decreasing on `[2, ∞)`). -/
theorem q_norm_antitoneOn : AntitoneOn q_norm (Set.Ioi 0) := by
  intro a ha b hb hab
  simp only [Set.mem_Ioi] at ha hb
  rcases le_or_gt b 2 with hb2 | hb2
  · rw [q_norm_on_zero_two ha (hab.trans hb2), q_norm_on_zero_two hb hb2]
  · rcases le_or_gt a 2 with ha2 | ha2
    · rw [q_norm_on_zero_two ha ha2]
      have hlt := q_norm_strictAntiOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hb2.le) hb2
      rw [q_norm_on_zero_two (by norm_num) le_rfl] at hlt
      exact hlt.le
    · exact q_norm_strictAntiOn.antitoneOn (Set.mem_Ici.mpr ha2.le) (Set.mem_Ici.mpr hb2.le) hab

/-- `q_norm s ≤ 1` for all `s > 0`. -/
theorem q_norm_le_one {s : ℝ} (hs : 0 < s) : q_norm s ≤ 1 := by
  rcases le_or_gt s 2 with hs2 | hs2
  · rw [q_norm_on_zero_two hs hs2]
  · have h := q_norm_antitoneOn (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 2)) (Set.mem_Ioi.mpr hs) hs2.le
    rwa [q_norm_on_zero_two (by norm_num) le_rfl] at h

/-- Explicit upper bound `q_norm s ≤ 1 / (s - 1)` for all `s ≥ 2` from the moving-window identity. -/
theorem q_norm_le_inv_sub_one {s : ℝ} (hs : 2 ≤ s) : q_norm s ≤ 1 / (s - 1) := by
  have hmw := q_norm_moving_window_eq hs
  have hi : IntervalIntegrable q_norm volume (s - 1) s :=
    (q_norm_continuousOn.mono fun t ht => by simp only [Set.mem_Ioi]; linarith [ht.1]).intervalIntegrable_of_Icc
      (by linarith)
  have hint_le : ∫ t in (s - 1)..s, q_norm t ≤ 1 := by
    have hm := intervalIntegral.integral_mono_on (by linarith) hi intervalIntegrable_const
      fun t ht => q_norm_le_one (by linarith [ht.1])
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm
    linarith
  rw [le_div_iff₀ (by linarith), mul_comm]
  linarith

/-- Explicit upper bound `dickmanRho u ≤ 1 / u` for all `u ≥ 1`. -/
theorem dickmanRho_le_inv {u : ℝ} (hu : 1 ≤ u) : dickmanRho u ≤ 1 / u := by
  unfold dickmanRho
  have h := q_norm_le_inv_sub_one (s := u + 1) (by linarith)
  simpa using h

/-- `dickmanRho u → 0` as `u → +∞`. -/
theorem dickmanRho_tendsto_zero : Tendsto dickmanRho atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨max 1 (2 / ε), fun u hu => ?_⟩
  have hu1 : 1 ≤ u := (le_max_left _ _).trans hu
  have huε : 2 / ε ≤ u := (le_max_right _ _).trans hu
  have hpos : 0 < dickmanRho u := dickmanRho_pos (by linarith)
  have hle : dickmanRho u ≤ 1 / u := dickmanRho_le_inv hu1
  rw [Real.dist_eq, sub_zero, abs_of_pos hpos]
  have hinv : 1 / u ≤ ε / 2 := by
    rw [div_le_iff₀ (by linarith)]
    have h1 : (2 / ε) * (ε / 2) = 1 := by field_simp [hε.ne']
    nlinarith
  linarith

/-- **General Two-Stage Dickman–Buchstab Cancellation for All `0 < β ≤ 1 / 2`**:
For all `0 < β ≤ 1 / 2` and `0 < α < min β (1 / 3)`, with `β₃ = min β (1 / 3)`:
`u_f (1 / α) - ∫_β^{1/2} ... - ∫_α^{β₃} ... = dickmanRho (1 / β - 1) - dickmanRho (1 / α - 1) > 0`. -/
theorem exact_dickman_buchstab_general_cancellation {α β : ℝ}
    (hα : 0 < α) (hβ : β ≤ 1 / 2) (hαβ : α < min β (1 / 3)) :
    let β₃ := min β (1 / 3)
    u_f (1 / α) -
      (∫ u₁ in β..(1 / 2 : ℝ), u_F ((1 - u₁) / u₁) / (u₁ * (1 - u₁))) -
      (∫ u₁ in α..β₃,
        (1 / u₁) * ∫ u₂ in u₁..((1 - u₁) / 2), u_F ((1 - u₁ - u₂) / u₂) / (u₂ * (1 - u₁ - u₂))) =
    dickmanRho (1 / β - 1) - dickmanRho (1 / α - 1) ∧
    0 < dickmanRho (1 / β - 1) - dickmanRho (1 / α - 1) := by
  intro β₃
  have hβ_pos : 0 < β := lt_of_lt_of_le hα (hαβ.le.trans (min_le_left _ _))
  have hβ₃_le : β₃ ≤ 1 / 3 := min_le_right _ _
  have hT2 : ∫ u₁ in β..(1 / 2 : ℝ), u_F ((1 - u₁) / u₁) / (u₁ * (1 - u₁)) = u_f (1 / β) := by
    have h := integral_u_F_div_sub_eq hβ_pos hβ (by norm_num : 2 * (1 / 2 : ℝ) ≤ 1)
    have hf2 : u_f (1 / (1 / 2 : ℝ)) = 0 := u_f_le_two (by norm_num)
    rw [h, hf2, sub_zero, div_one]
  have hT2_3 : ∫ u₁ in β₃..(1 / 2 : ℝ), u_F ((1 - u₁) / u₁) / (u₁ * (1 - u₁)) = u_f (1 / β₃) := by
    have hβ₃_pos : 0 < β₃ := lt_trans hα hαβ
    have h := integral_u_F_div_sub_eq hβ₃_pos (by linarith) (by norm_num : 2 * (1 / 2 : ℝ) ≤ 1)
    have hf2 : u_f (1 / (1 / 2 : ℝ)) = 0 := u_f_le_two (by norm_num)
    rw [h, hf2, sub_zero, div_one]
  have hbase := (exact_dickman_buchstab_three_term_cancellation hα hαβ hβ₃_le).1
  rw [hT2_3] at hbase
  have huF_eq : u_F (1 / β₃) = u_F (1 / β) := by
    rcases le_or_gt β (1 / 3) with hle | hgt
    · have : β₃ = β := min_eq_left hle
      rw [this]
    · have h3 : β₃ = 1 / 3 := min_eq_right hgt.le
      rw [h3, u_F_on_zero_three (by norm_num) (by norm_num),
        u_F_on_zero_three (one_div_pos.mpr hβ_pos) ((div_le_iff₀ hβ_pos).mpr (by linarith))]
  have hrew : u_f (1 / α) -
      (∫ u₁ in β..(1 / 2 : ℝ), u_F ((1 - u₁) / u₁) / (u₁ * (1 - u₁))) -
      (∫ u₁ in α..β₃,
        (1 / u₁) * ∫ u₂ in u₁..((1 - u₁) / 2), u_F ((1 - u₁ - u₂) / u₂) / (u₂ * (1 - u₁ - u₂))) =
      dickmanRho (1 / β - 1) - dickmanRho (1 / α - 1) := by
    rw [hT2]
    unfold dickmanRho q_norm at hbase ⊢
    have h1 : 1 / β₃ - 1 + 1 = 1 / β₃ := by ring
    have h2 : 1 / α - 1 + 1 = 1 / α := by ring
    have h3 : 1 / β - 1 + 1 = 1 / β := by ring
    rw [h1, h2] at hbase
    rw [h3, h2]
    linarith [huF_eq]
  have h1β_ge : (1 : ℝ) ≤ 1 / β - 1 := by
    have : (2 : ℝ) ≤ 1 / β := (le_div_iff₀ hβ_pos).mpr (by linarith)
    linarith
  have hlt_inv : 1 / β - 1 < 1 / α - 1 := by
    have hα_lt_β : α < β := lt_of_lt_of_le hαβ (min_le_left _ _)
    have : 1 / β < 1 / α := one_div_lt_one_div_of_lt hα hα_lt_β
    linarith
  have h1α_ge : (1 : ℝ) ≤ 1 / α - 1 := le_trans h1β_ge hlt_inv.le
  have hstrict := dickmanRho_strictAntiOn h1β_ge h1α_ge hlt_inv
  exact ⟨hrew, by linarith⟩

end GoldbachCircleToolkit.DickmanBuchstabDuality
