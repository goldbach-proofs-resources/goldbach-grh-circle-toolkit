/-
Pure-Mathlib long-step prime-power mean decay (`long_explicit`, `data_long`, `long_mean`,
`sixth_power`, `long_steps_exist`), failure-window structure (`failure_windows`, `from_distinct`),
and explicit `n^{11/2}` flat-barrier model separation (`flat_data`, `flat_short`, `model_separation`).

Attribution: adapted from the contributor's own closed upstream PR
`CGandGameEngineLearner/goldbach-proofs#11346` (`Conjectures/Goldbach/PoleLong/Pole*.lean`, Apache-2.0).
Full provenance lives in `docs/attribution.d/HeckePoleLongModelKit.md`.
-/

import Mathlib
import GoldbachCircleToolkit.HeckePoleBandsEvenKit
import GoldbachCircleToolkit.HeckePolePrimeKit

set_option linter.concreteInstances false

namespace GoldbachCircleToolkit.HeckePoleLong
-- === Section: PoleWaves ===
section
/- Two expressions for the Abel mean of squared even-frequency traces. -/
noncomputable section
namespace HeckeShadow.Pole
open Finset Filter EvenKernel
open scoped Topology

def lens (r a : ℝ) := (1-r)^2 / ((1-r)^2 + 4*r*Real.sin a ^ 2)
def point (r a : ℝ) := ((1-r) + (1+r)*lens r a) / 2
def kernel (r a b : ℝ) := (point r (a-b) + point r (a+b))/2
def coeff (S : Finset ℕ) (k : ℕ) := ∑ p ∈ S, EvenKernel.wave k (angle p)
def trace (S : Finset ℕ) (r : ℝ) :=
  ∑ p ∈ S, ∑ q ∈ S, kernel r (angle p) (angle q)

theorem den_pos {r : ℝ} (hr : 0 ≤ r) (hu : r < 1) (a : ℝ) :
    0 < (1-r)^2 + 4*r*Real.sin a ^ 2 := by
  have := sub_pos.mpr hu
  positivity

theorem point_nn {r : ℝ} (hr : 0 ≤ r) (hu : r < 1) (a : ℝ) : 0 ≤ point r a := by
  have := sub_pos.mpr hu
  unfold point lens
  positivity

theorem kernel_nn {r : ℝ} (hr : 0 ≤ r) (hu : r < 1) (a b : ℝ) :
    0 ≤ kernel r a b := div_nonneg (add_nonneg (point_nn hr hu _) (point_nn hr hu _)) (by norm_num)

theorem point_eq {r : ℝ} (hr : 0 ≤ r) (hu : r < 1) (a : ℝ) :
    point r a = (1-r) * ((1-r*Real.cos (2*a))/((1-r)^2 + 4*r*Real.sin a^2)) := by
  have hd := den_pos hr hu a
  rw [point,lens,Real.cos_two_mul,show Real.cos a ^ 2 = 1-Real.sin a ^ 2 by
    linarith [Real.sin_sq_add_cos_sq a]]
  field_simp
  ring

open Complex in
theorem point_sum {r : ℝ} (hr : 0 ≤ r) (hu : r < 1) (a : ℝ) :
    HasSum (fun k : ℕ => (1-r)*r^k * EvenKernel.wave k a) (point r a) := by
  let z := (r:ℂ) * exp ((↑(2*a):ℂ) * I)
  have hz : ‖z‖ < 1 := by simp [z,norm_exp,abs_of_nonneg hr,hu]
  have h := (hasSum_re (hasSum_geometric_of_norm_lt_one hz)).mul_left (1-r)
  have he : (1-r) * ((1-z)⁻¹).re = point r a := by
    have ha : z.re = r * Real.cos (2*a) := by simp [z, exp_re]
    have hb : z.im = r * Real.sin (2*a) := by simp [z, exp_im]
    have hd : normSq (1-z) = (1-r)^2 + 4*r*Real.sin a^2 := by
      rw [normSq_apply,sub_re,one_re,sub_im,one_im,ha,hb]
      have hc : Real.cos (2*a) = 1 - 2*Real.sin a^2 := by
        rw [Real.cos_two_mul]; linarith [Real.sin_sq_add_cos_sq a]
      linear_combination r^2 * Real.sin_sq_add_cos_sq (2*a) - 2*r*hc
    rw [point_eq hr hu,inv_re,hd,sub_re,one_re,ha]
  rw [← he]
  refine h.congr_fun fun k => ?_
  have ha : z^k = (↑(r^k):ℂ) * exp ((↑(↑(2*k:ℕ)*a:ℝ):ℂ)*I) := by
    unfold z
    rw [mul_pow,← exp_nat_mul,ofReal_pow]
    push_cast
    congr 2
    ring
  rw [ha,mul_re,ofReal_re,ofReal_im]
  simp [exp_re,EvenKernel.wave,mul_assoc]

theorem kernel_sum {r : ℝ} (hr : 0 ≤ r) (hu : r < 1) (a b : ℝ) :
    HasSum (fun k : ℕ => (1-r)*r^k * (EvenKernel.wave k a * EvenKernel.wave k b)) (kernel r a b) := by
  refine (((point_sum hr hu (a-b)).add (point_sum hr hu (a+b))).div_const 2).congr_fun fun k => ?_
  simp only [EvenKernel.wave,mul_sub,mul_add,Real.cos_sub,Real.cos_add]
  ring

theorem two_traces {r : ℝ} (hr : 0 ≤ r) (hu : r < 1) (S : Finset ℕ) :
    HasSum (fun k : ℕ => (1-r)*r^k * (coeff S k)^2) (trace S r) := by
  have h := hasSum_sum (s:=S) fun p _ => hasSum_sum (s:=S) fun q _ =>
    kernel_sum hr hu (angle p) (angle q)
  refine h.congr_fun fun k => ?_
  rw [coeff,pow_two,sum_mul_sum]
  simp only [mul_sum]

end HeckeShadow.Pole
end
end
-- === Section: PoleCover ===
section
/- Restrict the TH-8002 cover to one residue class modulo 60.
The same sample works for all subsequent kernel tests. -/
noncomputable section
namespace HeckeShadow.Pole
open Finset Filter HeckeSparseMoments Jacobi
open scoped Classical

def near (n : ℕ) (F : Finset ℕ) : ℝ :=
  ∑ p ∈ F, ((F.filter fun q => |value q - value p| < 8 / cutoff n).card:ℝ)

theorem count_cover (n : ℕ) (F : Finset ℕ) (Y : Finset ℝ) :
    ((F \ outside n F Y).card:ℝ)^2 ≤ Y.card * near n F := by
  let A := F \ outside n F Y
  have ha : A ⊆ F := sdiff_subset
  have hit (p : ℕ) (hp : p ∈ A) : ∃ y ∈ Y, |value p - y| < 4 / cutoff n := by
    obtain ⟨hpF,ho⟩ := mem_sdiff.mp hp
    by_contra! away
    exact ho (mem_filter.mpr ⟨hpF,away⟩)
  choose! f hfy hclose using hit
  let m (y : ℝ) := ((A.filter fun p => f p = y).card:ℝ)
  have sum_m : ∑ y ∈ Y, m y = (A.card:ℝ) := by
    simpa [m] using sum_fiberwise_of_maps_to hfy (fun _ => (1:ℝ))
  have sum_sq : ∑ y ∈ Y, m y ^ 2 = ∑ p ∈ A, m (f p) := by
    rw [← sum_fiberwise_of_maps_to hfy (fun p => m (f p))]
    apply sum_congr rfl
    intro y _
    calc
      m y ^ 2 = ∑ _p ∈ A.filter (fun p => f p = y), m y := by simp [m, pow_two]
      _ = _ := sum_congr rfl fun p hp => congrArg m (mem_filter.mp hp).2.symm
  have he : ∑ p ∈ A, m (f p) ≤ near n F := by
    unfold near
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg ha (fun _ _ _ => Nat.cast_nonneg _))
    refine sum_le_sum fun p hp => Nat.cast_le.mpr (card_le_card ?_)
    intro q hq
    obtain ⟨hqA,heq⟩ := mem_filter.mp hq
    have hq' := abs_lt.mp (hclose q hqA)
    rw [heq] at hq'
    have hp' := abs_lt.mp (hclose p hp)
    refine mem_filter.mpr ⟨ha hqA, ?_⟩
    rw [show 8 / cutoff n = 4 / cutoff n + 4 / cutoff n by ring]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have h := sq_sum_le_card_mul_sum_sq (s := Y) (f := m)
  rw [sum_m,sum_sq] at h
  exact h.trans (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))

theorem few [HeckeShadow.HeckeDeligneData] : ∀ᶠ n : ℕ in atTop,
    1024 * (((deg n:ℝ)+1) * (n:ℝ)^(1/2:ℝ)) * Real.log n ≤ n := by
  have small := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ) < 1/2)).bound
    (by norm_num : (0:ℝ) < 1/3072)
  have hl : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hl.eventually (eventually_ge_atTop 1),
    tendsto_natCast_atTop_atTop.eventually small] with n hlog h
  change 1 ≤ Real.log n at hlog
  have hd : (deg n:ℝ)+1 ≤ 3*Real.log n := by
    unfold deg
    push_cast
    linarith [Nat.floor_le (by positivity : 0 ≤ (Real.log n)^(1/8:ℝ)),
      Real.rpow_le_self_of_one_le hlog (by norm_num : (1/8:ℝ) ≤ 1)]
  change ‖Real.log n ^ (2:ℝ)‖ ≤ 1/3072 * ‖(n:ℝ)^(1/2:ℝ)‖ at h
  rw [Real.rpow_two, ← Real.sqrt_eq_rpow, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at h
  rw [← Real.sqrt_eq_rpow]
  calc
    _ ≤ 1024 * (3 * Real.log n * Real.sqrt n) * Real.log n := by
      have := Real.log_natCast_nonneg n
      gcongr
    _ = 3072 * ((Real.log n)^2 * Real.sqrt n) := by ring
    _ ≤ _ := by
      linarith [mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg (n:ℝ)),
        Real.sq_sqrt (Nat.cast_nonneg n)]

theorem many [HeckeShadow.HeckeDeligneData] [HeckeShadow.PrimeResidueLowerData] : ∀ᶠ n : ℕ in atTop, ∀ a : Fin 30, a.val.Coprime 30 →
    64*deg n ≤ (samples n a).card := by
  have small := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).bound
    (by norm_num : (0:ℝ) < 1/128)
  filter_upwards [sample_lower,tendsto_natCast_atTop_atTop.eventually small,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)]
    with n hs ht hl
  change 1 ≤ Real.log n at hl
  change ‖Real.log n‖ ≤ 1/128 * ‖(n:ℝ)^(1/2:ℝ)‖ at ht
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.log_natCast_nonneg _),Real.norm_eq_abs,
    abs_of_nonneg (by positivity)] at ht
  intro a ha
  apply Nat.cast_le (α:=ℝ) |>.mp
  unfold deg
  push_cast
  linarith [(hs a ha).1, Nat.floor_le (by positivity : 0 ≤ (Real.log n)^(1/8:ℝ)),
    Real.rpow_le_self_of_one_le hl (by norm_num : (1/8:ℝ) ≤ 1)]

theorem obstruction [HeckeShadow.HeckeDeligneData] [HeckeShadow.PrimeResidueLowerData] [HeckeShadow.HeckeUniformShadowData] : ∀ᶠ n : ℕ in atTop, Even n → ¬ GoalAt n →
    ∃ a : Fin 30, a.val.Coprime 30 ∧
      let S := samples n a
      0 < S.card ∧ 64*deg n ≤ S.card ∧ (S.card:ℝ)^2 ≤ 4 * deg n * near n S := by
  filter_upwards [failure_cover,sample_lower,few,many,sample_degree,eventually_ge_atTop 4032]
    with n hf hl hs hm hd hn
  intro he hfail
  obtain ⟨a,ha,Y,hy,ho⟩ := hf he hfail
  obtain ⟨p,hp⟩ := ha
  obtain ⟨hpa,he⟩ := mem_filter.mp hp
  obtain ⟨hi,hpr⟩ := mem_filter.mp hpa
  have ht := (mem_Icc.mp hi).1
  have hc : a.val.Coprime 30 := by
    have hcp := (hpr.coprime_iff_not_dvd.mpr (show ¬ p ∣ 30 from
      fun h => by have := Nat.le_of_dvd (by decide : 0 < 30) h; omega)).symm
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec, he] at hcp
    exact hcp
  let S := samples n a
  refine ⟨a,hc,Nat.zero_le _ |>.trans_lt (hd a hc),hm a hc,?_⟩
  have sub : outside n S Y ⊆ outside n (cls (central n) a) Y := by
    intro q hq
    obtain ⟨hq,ht⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨(in_left hc hq).1,ht⟩
  have hb : ((outside n S Y).card:ℝ) < ((deg n:ℝ)+1) * (n:ℝ)^(1/2:ℝ) :=
    lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card sub)) ho
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hhalf : 2*((outside n S Y).card:ℝ) ≤ S.card := by
    apply le_of_mul_le_mul_right _ hlog
    have h₁ : (n:ℝ) ≤ 512 * S.card * Real.log n := (hl a hc).2
    linarith only [h₁,hs,mul_le_mul_of_nonneg_right hb.le hlog.le]
  have hc' : ((S \ outside n S Y).card:ℝ) + (outside n S Y).card = S.card := by
    exact_mod_cast card_sdiff_add_card_eq_card (show outside n S Y ⊆ S from filter_subset _ _)
  have ht : (S.card:ℝ) ≤ 2*((S \ outside n S Y).card:ℝ) := by linarith only [hc',hhalf]
  have hp : 0 ≤ near n S := sum_nonneg fun _ _ => Nat.cast_nonneg _
  calc
    (S.card:ℝ)^2 ≤ (2*((S \ outside n S Y).card:ℝ))^2 := by gcongr
    _ ≤ 4 * deg n * near n S := by
      linarith only [(count_cover n S Y).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hy) hp)]

theorem near_test {n : ℕ} {S : Finset ℕ} {c : ℝ} (K : ℕ → ℕ → ℝ)
    (h₀ : ∀ p q, 0 ≤ K p q)
    (h : ∀ p ∈ S, ∀ q ∈ S, |value q - value p| < 8 / cutoff n → c ≤ K p q) :
    c * near n S ≤ ∑ p ∈ S, ∑ q ∈ S, K p q := by
  rw [near,mul_sum]
  refine sum_le_sum fun p hp => ?_
  let A := S.filter fun q => |value q - value p| < 8 / cutoff n
  calc
    _ = ∑ _q ∈ A, c := by simp [A,mul_comm]
    _ ≤ ∑ q ∈ A, K p q := sum_le_sum fun q hq =>
      h _ hp _ (mem_filter.mp hq).1 (mem_filter.mp hq).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => h₀ _ _)

end HeckeShadow.Pole
end
end
-- === Section: PoleResidue ===
section
/- The exact Abel limit on the nonzero, absolutely distinct prime samples. -/
noncomputable section
namespace HeckeShadow.Pole
open Finset Filter Jacobi
open scoped Topology

theorem cos_value [HeckeShadow.HeckeDeligneData] {p : ℕ} (hp : p.Prime) : Real.cos (angle p) = value p := by
  obtain ⟨hl,hu⟩ := abs_le.mp (prime_value_bound hp)
  exact Real.cos_arccos hl hu

theorem strict_square {p : ℕ} (hp : p.Prime) : value p ^ 2 ≠ 1 := by
  intro he
  have hc := square_integer hp.pos 1
  rw [he] at hc
  norm_num at hc
  have hh : coeffTau p ^ 2 = (2:ℤ)^2 * (p:ℤ)^11 := by
    have : (coeffTau p:ℝ)^2 = (2:ℝ)^2 * (p:ℝ)^11 := by linarith
    exact_mod_cast this
  have ht := congrArg Int.natAbs hh
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at ht
  have hv := congrArg (fun u : ℕ => u.factorization p) ht
  change ((coeffTau p).natAbs^2).factorization p = ((2:ℕ)^2*p^11).factorization p at hv
  rw [Nat.factorization_mul (by norm_num) (pow_ne_zero _ hp.ne_zero)] at hv
  simp only [Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,
    hp.factorization_self] at hv
  omega

theorem sin_prod (a b : ℝ) :
    Real.sin (a-b) * Real.sin (a+b) = Real.cos b ^ 2 - Real.cos a ^ 2 := by
  rw [Real.sin_sub,Real.sin_add]
  linear_combination Real.cos b ^ 2 * Real.sin_sq_add_cos_sq a -
    Real.cos a ^ 2 * Real.sin_sq_add_cos_sq b

theorem point_zero {r : ℝ} (hu : r < 1) : point r 0 = 1 := by
  simp [point,lens,div_self (pow_ne_zero 2 (sub_ne_zero.mpr hu.ne'))]

theorem point_vanish {a : ℝ} (ha : Real.sin a ≠ 0) :
    Tendsto (fun r => point r a) (𝓝[<] (1:ℝ)) (𝓝 0) := by
  have h : ContinuousAt (fun r => point r a) 1 := by
    unfold point lens
    fun_prop (disch := norm_num [ha])
  have he : point 1 a = 0 := by norm_num [point,lens]
  rw [← he]
  exact h.tendsto.mono_left nhdsWithin_le_nhds

theorem kernel_limit [HeckeShadow.HeckeDeligneData] {n p q : ℕ} {a : Fin 30} (ha : a.val.Coprime 30)
    (hp : p ∈ samples n a) (hq : q ∈ samples n a) :
    Tendsto (fun r => kernel r (angle p) (angle q)) (𝓝[<] (1:ℝ))
      (𝓝 (if p = q then (1:ℝ)/2 else 0)) := by
  have hs := sample_proper (Y:=n) ha
  have hpr := hs.1 _ hp
  by_cases he : p = q
  · subst q
    have h : Real.sin (angle p) ≠ 0 := by
      intro he
      have ht := Real.sin_sq_add_cos_sq (angle p)
      rw [he,cos_value hpr] at ht
      exact strict_square hpr (by linarith)
    have hh : Real.sin (angle p + angle p) ≠ 0 := by
      rw [← two_mul,Real.sin_two_mul,cos_value hpr]
      exact mul_ne_zero (mul_ne_zero (by norm_num) h) (sample_nonzero ha hp).2
    have hz : Tendsto (fun r => point r (angle p-angle p)) (𝓝[<] (1:ℝ)) (𝓝 1) := by
      rw [sub_self]
      exact tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun _ hr =>
        (point_zero hr).symm)
    simpa only [kernel,ite_true,add_zero] using (hz.add (point_vanish hh)).div_const 2
  · have h : Real.sin (angle p-angle q) * Real.sin (angle p+angle q) ≠ 0 := by
      rw [sin_prod,cos_value hpr,cos_value (hs.1 _ hq)]
      exact hs.diff hq hp (Ne.symm he)
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp h
    rw [ite_eq_right he]
    simpa only [kernel,zero_add,zero_div] using ((point_vanish h₁).add (point_vanish h₂)).div_const 2

theorem residue [HeckeShadow.HeckeDeligneData] (n : ℕ) {a : Fin 30} (ha : a.val.Coprime 30) :
    Tendsto (trace (samples n a)) (𝓝[<] (1:ℝ)) (𝓝 ((samples n a).card / (2:ℝ))) := by
  have h := tendsto_finsetSum (s:=samples n a) fun p hp =>
    tendsto_finsetSum (s:=samples n a) fun q hq => kernel_limit ha hp hq
  have he : ∑ p ∈ samples n a, ∑ q ∈ samples n a, (if p=q then (1:ℝ)/2 else 0) =
      (samples n a).card / (2:ℝ) := by
    calc
      _ = ∑ _p ∈ samples n a, (1:ℝ)/2 := by
        refine sum_congr rfl fun p hp => ?_
        simp [hp]
      _ = _ := by simp [div_eq_mul_inv]
  rw [← he]
  exact h

end HeckeShadow.Pole
end
end
-- === Section: PoleScale ===
section
/- A failure forces excess trace at every admissible scale.
The pointwise limit alone does not give the rate in n. -/
noncomputable section
namespace HeckeShadow.Pole
open Finset Filter HeckeSparseMoments Jacobi
open scoped Topology

theorem half {r a : ℝ} (hr : 0 ≤ r) (hu : r < 1)
    (ha : 4*r*Real.sin a^2 ≤ (1-r)^2) : 1/2 ≤ point r a := by
  have hl : 1/2 ≤ lens r a := by
    rw [lens,le_div_iff₀ (den_pos hr hu _)]
    linarith only [ha]
  rw [point]
  linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ 1+r by positivity),hu]

theorem close_kernel [HeckeShadow.HeckeDeligneData] {n p q : ℕ} {r : ℝ} (hr : 0 ≤ r) (hu : r < 1)
    (ht : 64 ≤ cutoff n * (1-r)^2)
    (hp : p.Prime) (hq : q.Prime) (h : |value q - value p| < 8 / cutoff n) :
    1/4 ≤ kernel r (angle p) (angle q) := by
  have hc : 0 < cutoff n := Real.exp_pos _
  have hd : 4*r*|Real.sin (angle p-angle q) * Real.sin (angle p+angle q)| ≤ (1-r)^2 := by
    rw [sin_prod,cos_value hp,cos_value hq,sq_sub_sq,abs_mul, mul_comm |value q + value p|]
    have ha := (abs_add_le (value q) (value p)).trans
      (add_le_add (prime_value_bound hq) (prime_value_bound hp))
    calc
      _ ≤ 4*1 * (8 / cutoff n * (1+1)) := by gcongr
      _ = 64 / cutoff n := by ring
      _ ≤ _ := by rw [div_le_iff₀ hc,mul_comm]; exact ht
  rw [abs_mul] at hd
  unfold kernel
  rcases le_total |Real.sin (angle p-angle q)| |Real.sin (angle p+angle q)| with ha|ha
  · have hb := (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ha (abs_nonneg _)) (show 0 ≤ 4*r by positivity)).trans hd
    rw [← sq,sq_abs] at hb
    linarith only [half hr hu hb,point_nn hr hu (angle p+angle q)]
  · have hb := (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right ha (abs_nonneg _)) (show 0 ≤ 4*r by positivity)).trans hd
    rw [← sq,sq_abs] at hb
    linarith only [half hr hu hb,point_nn hr hu (angle p-angle q)]

def off (S : Finset ℕ) (r : ℝ) :=
  ∑ p ∈ S, ∑ q ∈ S, if p = q then 0 else kernel r (angle p) (angle q)

theorem off_limit [HeckeShadow.HeckeDeligneData] (n : ℕ) {a : Fin 30} (ha : a.val.Coprime 30) :
    Tendsto (off (samples n a)) (𝓝[<] (1:ℝ)) (𝓝 0) := by
  let S := samples n a
  have hz : ∑ _p ∈ S, ∑ _q ∈ S, (0:ℝ) = 0 := by simp
  rw [← hz]
  unfold off
  refine tendsto_finsetSum (s:=S) fun p hp => tendsto_finsetSum (s:=S) fun q hq => ?_
  by_cases he : p=q
  · simp only [he,ite_true]; exact tendsto_const_nhds
  · simp only [ite_eq_right he]
    simpa only [ite_eq_right he] using kernel_limit ha hp hq

theorem trace_le {r : ℝ} (hr : 0 ≤ r) (hu : r < 1) (S : Finset ℕ) :
    trace S r ≤ S.card + off S r := by
  have hdiag (a : ℝ) : kernel r a a ≤ 1 := by
    have hl : lens r (a+a) ≤ 1 := by
      rw [lens,div_le_iff₀ (den_pos hr hu _),one_mul]
      exact le_add_of_nonneg_right (by positivity)
    rw [kernel,sub_self,point_zero hu,point]
    linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ 1+r by positivity)]
  have he : (S.card:ℝ) = ∑ p ∈ S, ∑ q ∈ S, if p=q then (1:ℝ) else 0 := by
    symm
    calc
      _ = ∑ _p ∈ S, (1:ℝ) := sum_congr rfl fun p hp => by simp [hp]
      _ = _ := by simp
  rw [he,off,trace,← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun q _ => ?_
  by_cases h : p=q
  · subst q; simpa using hdiag (angle p)
  · simp [h]

theorem failure_off [HeckeShadow.HeckeDeligneData] [HeckeShadow.PrimeResidueLowerData] [HeckeShadow.HeckeUniformShadowData] : ∀ᶠ n : ℕ in atTop, Even n → ¬ GoalAt n →
    ∃ a : Fin 30, a.val.Coprime 30 ∧
      let S := samples n a
      0 < S.card ∧ ∀ r : ℝ, 0 ≤ r → r < 1 → 64 ≤ cutoff n * (1-r)^2 →
        (S.card:ℝ)^2 ≤ 32 * deg n * off S r := by
  filter_upwards [obstruction] with n hf
  intro he hn
  obtain ⟨a,ha,hp,hm,hc⟩ := hf he hn
  let S := samples n a
  have hs := sample_proper (Y:=n) ha
  refine ⟨a,ha,hp,?_⟩
  intro r hr hu ht
  have h : 1/4 * near n S ≤ trace S r :=
    near_test (fun p q => kernel r (angle p) (angle q)) (fun _ _ => kernel_nn hr hu _ _)
      (fun _ hi _ hj hd => close_kernel hr hu ht (hs.1 _ hi) (hs.1 _ hj) hd)
  have hd : 64 * (deg n:ℝ) ≤ (S.card:ℝ) := by exact_mod_cast hm
  have hs' := mul_le_mul_of_nonneg_left (h.trans (trace_le hr hu S)) (Nat.cast_nonneg (α:=ℝ) (deg n))
  change (S.card:ℝ)^2 ≤ 4 * deg n * near n S at hc
  change (S.card:ℝ)^2 ≤ 32 * deg n * off S r
  linarith only [hc,hs',mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α:=ℝ) S.card),
    sq_nonneg (S.card:ℝ)]

def Saving : Prop := ∀ᶠ n : ℕ in atTop, Even n →
  ∀ a : Fin 30, a.val.Coprime 30 → ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ 64 ≤ cutoff n * (1-r)^2 ∧
    32 * deg n * off (samples n a) r < ((samples n a).card:ℝ)^2

theorem from_off [HeckeShadow.HeckeDeligneData] [HeckeShadow.PrimeResidueLowerData] [HeckeShadow.HeckeUniformShadowData] (h : Saving) : ∃ N : ℕ, ∀ n ≥ N, Even n → GoalAt n := by
  apply eventually_atTop.mp
  filter_upwards [failure_off,h] with n hf hs
  intro he
  by_contra hn
  obtain ⟨a,ha,_,hb⟩ := hf he hn
  obtain ⟨r,hr,hu,ht,hc⟩ := hs he a ha
  exact hc.not_ge (hb r hr hu ht)

end HeckeShadow.Pole
end
end
-- === Section: PolePacking ===
section
/- Linear, instead of quadratic, dependence on the number of separated
points in the peaked part of a double sum. -/
noncomputable section
namespace HeckeShadow.Pole
open Finset

def weight (w t : ℝ) := 2*w^2/(w+t)^2
def primitive (w t : ℝ) := 2*w*t/(w+t)

theorem telescope {w t : ℝ} (hw : 0 < w) (ht : 1 ≤ t) :
    primitive w (t-1) + weight w t ≤ primitive w t := by
  have ht' : 0 ≤ t-1 := by linarith
  have ht₀ : 0 ≤ t := by linarith
  unfold primitive weight
  field_simp
  nlinarith [sq_nonneg w]

theorem one_side {w : ℝ} (hw : 0 < w) (f : ℕ → ℝ) (S : Finset ℕ)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ |f i - f j|)
    (hpos : ∀ i ∈ S, 1 ≤ f i) (T : ℝ) (ht : 0 ≤ T) (htop : ∀ i ∈ S, f i ≤ T) :
    ∑ i ∈ S, weight w (f i) ≤ primitive w T := by
  induction S using Finset.strongInductionOn generalizing T with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he|he
    · rw [he,sum_empty,primitive]; positivity
    obtain ⟨i,hi,him⟩ := S.exists_max_image f he
    have hs := erase_subset i S
    have hle : ∀ j ∈ S.erase i, f j ≤ f i-1 := by
      intro j hj
      obtain ⟨hne,hj⟩ := mem_erase.mp hj
      have h := hsep i hi j hj (Ne.symm hne)
      rw [abs_of_nonneg (sub_nonneg.mpr (him j hj))] at h
      linarith
    have ht₁ := hpos i hi
    have hb := ih (S.erase i) (erase_ssubset hi)
      (fun _ hx _ hy => hsep _ (hs hx) _ (hs hy)) (fun _ hx => hpos _ (hs hx))
      (f i-1) (by linarith) hle
    rw [← sum_erase_add _ _ hi]
    refine ((add_le_add_left hb _).trans (telescope hw ht₁)).trans ?_
    have hh : 0 < f i := by linarith
    unfold primitive
    field_simp
    linarith only [mul_le_mul_of_nonneg_left (htop i hi) hw.le]

theorem half_line {w : ℝ} (hw : 0 < w) (f : ℕ → ℝ) (S : Finset ℕ)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ |f i - f j|)
    (hpos : ∀ i ∈ S, 1 ≤ f i) :
    ∑ i ∈ S, weight w (f i) ≤ 2*w := by
  rcases S.eq_empty_or_nonempty with he|he
  · rw [he,sum_empty]; positivity
  obtain ⟨i,hi,him⟩ := S.exists_max_image f he
  have ht : 0 ≤ f i := zero_le_one.trans (hpos i hi)
  refine (one_side hw f S hsep hpos (f i) ht him).trans ?_
  rw [primitive,div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg w]

theorem both_sides {w : ℝ} (hw : 0 < w) (f : ℕ → ℝ) (S : Finset ℕ)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ |f i - f j|)
    (hpos : ∀ i ∈ S, 1 ≤ |f i|) :
    ∑ i ∈ S, weight w |f i| ≤ 4*w := by
  rw [← sum_filter_add_sum_filter_not S (fun i => 0 ≤ f i),show 4*w = 2*w+2*w by ring]
  apply add_le_add
  · refine le_trans (le_of_eq ?_) (half_line hw f (S.filter fun i => 0 ≤ f i)
      (fun _ hx _ hy => hsep _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1) ?_)
    · exact sum_congr rfl fun _ hi => congrArg _ (abs_of_nonneg (mem_filter.mp hi).2)
    · intro i hi
      rw [← abs_of_nonneg (mem_filter.mp hi).2]
      exact hpos _ (mem_filter.mp hi).1
  · refine le_trans (le_of_eq ?_) (half_line hw (fun i => -f i)
      (S.filter fun i => ¬ 0 ≤ f i) ?_ ?_)
    · exact sum_congr rfl fun _ hi => congrArg _ (abs_of_neg (lt_of_not_ge (mem_filter.mp hi).2))
    · intro i hi j hj h
      rw [neg_sub_neg,abs_sub_comm]
      exact hsep _ (mem_filter.mp hi).1 _ (mem_filter.mp hj).1 h
    · intro i hi
      rw [← abs_of_neg (lt_of_not_ge (mem_filter.mp hi).2)]
      exact hpos _ (mem_filter.mp hi).1

end HeckeShadow.Pole
end
end
-- === Section: PoleRate ===
section
/- An effective estimate for the off-diagonal Abel mean on the actual samples.
The spacing constant is explicit, and is too costly for the TH-8002 scale. -/
noncomputable section
namespace HeckeShadow.Pole
open Finset Jacobi

theorem point_upper {r t x : ℝ} (hr : 1/2 ≤ r) (hu : r < 1)
    (hx : 0 ≤ x) (ht : x ≤ |Real.sin t|) :
    point r t ≤ (1-r)/2 + weight (1-r) x := by
  have hd := den_pos (show 0 ≤ r by linarith) hu t
  have he : 0 < 1-r := sub_pos.mpr hu
  have hh : (1-r+x)^2 ≤ 2*((1-r)^2 + 4*r*Real.sin t^2) := by
    have h : x^2 ≤ Real.sin t^2 :=
      (pow_le_pow_left₀ hx ht 2).trans_eq (sq_abs _)
    nlinarith only [sq_nonneg (1-r-x),h,sq_nonneg (Real.sin t),
      mul_le_mul_of_nonneg_right hr (sq_nonneg (Real.sin t))]
  have hl : lens r t ≤ weight (1-r) x := by
    rw [lens,weight,div_le_div_iff₀ hd (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg (1-r))]
  have hn : 0 ≤ lens r t := by unfold lens; positivity
  rw [point]
  linarith only [hl,mul_le_mul_of_nonneg_right hu.le hn]

theorem scaled_upper [HeckeShadow.HeckeDeligneData] {r B : ℝ} (hr : 1/2 ≤ r) (hu : r < 1) (hb : 0 < B)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    kernel r (angle p) (angle q) ≤
      (1-r)/2 + weight (B*(1-r)) |B*(value q^2-value p^2)| := by
  let x := |value q^2-value p^2|
  have hx : 0 ≤ x := abs_nonneg _
  have he : x = |Real.sin (angle p-angle q)| * |Real.sin (angle p+angle q)| := by
    rw [← abs_mul,sin_prod,cos_value hp,cos_value hq]
  have h₁ : x ≤ |Real.sin (angle p-angle q)| := by
    rw [he]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  have h₂ : x ≤ |Real.sin (angle p+angle q)| := by
    rw [he]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)
  have hs : weight (B*(1-r)) (B*x) = weight (1-r) x := by
    rw [weight,weight,← mul_add,mul_pow,mul_pow]
    ring_nf
    field_simp
  rw [abs_mul,abs_of_pos hb,kernel]
  change _ ≤ (1-r)/2 + weight (B*(1-r)) (B*x)
  rw [hs]
  linarith only [point_upper hr hu hx h₁,point_upper hr hu hx h₂]

theorem packed [HeckeShadow.HeckeDeligneData] {S : Finset ℕ} {r B : ℝ} (hr : 1/2 ≤ r) (hu : r < 1) (hb : 0 < B)
    (hp : ∀ i ∈ S, Nat.Prime i)
    (hs : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ B*|value i^2-value j^2|) :
    off S r ≤ (1-r)/2 * (S.card:ℝ)^2 + 4*B*(1-r)*S.card := by
  let w := B*(1-r)
  have hw : 0 < w := mul_pos hb (sub_pos.mpr hu)
  calc
    _ ≤ ∑ _p ∈ S, ((S.card:ℝ)*((1-r)/2) + 4*w) := by
      refine sum_le_sum fun p hsp => ?_
      let f (q : ℕ) := B*(value q^2-value p^2)
      have hsep : ∀ i ∈ S.erase p, ∀ j ∈ S.erase p, i ≠ j → 1 ≤ |f i - f j| := by
        intro i hi j hj h
        rw [show f i-f j = B*(value i^2-value j^2) by unfold f; ring,abs_mul,abs_of_pos hb]
        exact hs i (mem_erase.mp hi).2 j (mem_erase.mp hj).2 h
      have hpos : ∀ i ∈ S.erase p, 1 ≤ |f i| := by
        intro i hi
        rw [show f i = B*(value i^2-value p^2) from rfl,abs_mul,abs_of_pos hb]
        exact hs i (mem_erase.mp hi).2 p hsp (mem_erase.mp hi).1
      rw [← sum_erase_add _ _ hsp,ite_eq_left (show p=p from rfl),add_zero]
      calc
        _ ≤ ∑ q ∈ S.erase p, ((1-r)/2 + weight w |f q|) := by
          refine sum_le_sum fun q hq => ?_
          rw [ite_eq_right (Ne.symm (mem_erase.mp hq).1)]
          exact scaled_upper hr hu hb (hp _ hsp) (hp _ (mem_erase.mp hq).2)
        _ ≤ _ := by
          rw [sum_add_distrib,sum_const,nsmul_eq_mul]
          exact add_le_add (mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr (card_le_card (erase_subset p S))) (by linarith))
            (both_sides hw f _ hsep hpos)
    _ = _ := by rw [sum_const,nsmul_eq_mul]; unfold w; ring

theorem spacing [HeckeShadow.HeckeDeligneData] {n i j : ℕ} (hi : i ∈ pool n) (hj : j ∈ pool n) (hne : i ≠ j) :
    1 ≤ 4*(n:ℝ)^22*|value i^2-value j^2| := by
  obtain ⟨hpi,hil,_⟩ := pool_mem hi
  obtain ⟨hpj,hjl,_⟩ := pool_mem hj
  have h : 0 < (cross i j:ℝ) := by
    have hi' := hpi.pos
    have hj' := hpj.pos
    have hd := (pool_proper n).diff hi hj hne
    rw [cross_eq hi' hj']
    positivity
  have hz : 1 ≤ (cross i j:ℝ) := by
    exact_mod_cast (show 1 ≤ cross i j from Nat.cast_pos.mp h)
  rw [cross_eq hpi.pos hpj.pos] at hz
  calc
    _ ≤ _ := hz
    _ ≤ 4*(n:ℝ)^11*n^11*|value i^2-value j^2| := by gcongr
    _ = _ := by ring

theorem effective [HeckeShadow.HeckeDeligneData] {n : ℕ} (hn : 0 < n) {a : Fin 30} (ha : a.val.Coprime 30)
    {r : ℝ} (hr : 1/2 ≤ r) (hu : r < 1) :
    let N := ((samples n a).card:ℝ)
    off (samples n a) r ≤ (1-r)/2*N^2 + 16*(n:ℝ)^22*(1-r)*N := by
  have h := packed hr hu (by positivity : 0 < 4*(n:ℝ)^22) (sample_proper (Y:=n) ha).1
    (fun _ hi _ hj => spacing (sample_subset ha hi) (sample_subset ha hj))
  dsimp only
  linarith only [h]

end HeckeShadow.Pole
end
end
-- === Section: PoleStride ===
section
/- A finite alternative using a single arithmetic progression of frequencies.
The step may vary with the reduced residue class. -/
noncomputable section
namespace HeckeShadow.Pole
open Finset Filter HeckeSparseMoments Jacobi EvenKernel

theorem dilate (k d : ℕ) (x : ℝ) :
    EvenKernel.wave k ((d:ℝ)*x) = EvenKernel.wave (k*d) x := by
  unfold EvenKernel.wave
  push_cast
  congr 1
  ring

theorem stride_close [HeckeShadow.HeckeDeligneData] {n M d p q : ℕ} (hd : 0 < d) (hn : 4032 ≤ n) (hM : 256*((M*d:ℕ):ℝ)^2 ≤ cutoff n)
    (hp : p ∈ central n) (hq : q ∈ central n) (h : |value q - value p| < 8 / cutoff n) :
    3*(M:ℝ)^2/8 ≤ pair M ((d:ℝ)*angle p) ((d:ℝ)*angle q) := by
  have ht : pair M ((d:ℝ)*angle p) ((d:ℝ)*angle p) - pair M ((d:ℝ)*angle p) ((d:ℝ)*angle q) ≤
      ∑ _i ∈ range M, ∑ _j ∈ range M, (1:ℝ)/8 := by
    unfold pair
    rw [← sum_sub_distrib]
    refine sum_le_sum fun i hi => ?_
    rw [← sum_sub_distrib]
    refine sum_le_sum fun j hj => ?_
    rw [← mul_sub]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_sub_comm]
    rw [dilate,dilate]
    have hk := Nat.mul_lt_mul_of_pos_right (gap_lt hi hj) hd
    exact (mul_le_mul (Real.abs_cos_le_one _) (wave_close hk hn hM hp hq h)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  rw [sum_const, sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul] at ht
  linarith [diagonal M ((d:ℝ)*angle p)]

theorem stride_sum (S : Finset ℕ) (M d : ℕ) :
    ∑ p ∈ S, ∑ q ∈ S, pair M (d*angle p) (d*angle q) =
    ∑ i ∈ range M, ∑ j ∈ range M, (coeff S (gap i j*d))^2 := by
  have swap (f : ℕ → ℕ → ℝ) : (∑ p ∈ S, ∑ i ∈ range M, f p i) =
      ∑ i ∈ range M, ∑ p ∈ S, f p i := sum_comm
  simp only [pair,coeff,pow_two,sum_mul_sum,dilate]
  simp_rw [swap]

theorem stride_bound [HeckeShadow.HeckeDeligneData] {n M d : ℕ} {S : Finset ℕ} (hn : 4032 ≤ n)
    (hm : 0 < M) (hd : 0 < d) (hM : 256*((M*d:ℕ):ℝ)^2 ≤ cutoff n)
    (hs : S ⊆ central n) :
    3 * M * near n S ≤ 16 * ∑ k ∈ range M, (coeff S (k*d))^2 := by
  have h : 3*(M:ℝ)^2/8 * near n S ≤
      ∑ p ∈ S, ∑ q ∈ S, pair M ((d:ℝ)*angle p) ((d:ℝ)*angle q) :=
    near_test (fun p q => pair M ((d:ℝ)*angle p) ((d:ℝ)*angle q))
      (fun _ _ => pair_nonneg _ _ _)
      (fun _ hp _ hq he => stride_close hd hn hM (hs hp) (hs hq) he)
  rw [stride_sum] at h
  have hb := h.trans (sum_le_sum fun i hi =>
    row hi (fun k => (coeff S (k*d))^2) (fun _ => sq_nonneg _))
  rw [sum_const,card_range,nsmul_eq_mul] at hb
  apply le_of_mul_le_mul_left _ (show 0 < (M:ℝ) by positivity)
  linarith only [hb]

def length (n : ℕ) := 64 * deg n

theorem stride_large [HeckeShadow.HeckeDeligneData] {n d : ℕ} {S : Finset ℕ} (hn : 4032 ≤ n)
    (hm : 0 < length n) (hd : 0 < d) (hM : 256*((length n*d:ℕ):ℝ)^2 ≤ cutoff n)
    (hs : S ⊆ central n) (hc : (S.card:ℝ)^2 ≤ 4*deg n * near n S) :
    2 * (S.card:ℝ)^2 ≤ ∑ k ∈ Ico 1 (length n), (coeff S (k*d))^2 := by
  have hb := stride_bound hn hm hd hM hs
  have he : ∑ k ∈ range (length n), (coeff S (k*d))^2 =
      (S.card:ℝ)^2 + ∑ k ∈ Ico 1 (length n), (coeff S (k*d))^2 := by
    rw [show range (length n) = Ico 0 (length n) by ext; simp, sum_eq_sum_Ico_succ_bot hm]
    simp [coeff,EvenKernel.wave]
  rw [he,length,Nat.cast_mul,Nat.cast_ofNat] at hb
  unfold length
  linarith only [hb,hc]

end HeckeShadow.Pole
end
end
-- === Section: PolePowers ===
section
/- Failure on one class forces large power differences for every step.
The top step uses no fixed list of small powers. -/
noncomputable section
namespace HeckeShadow.Pole
open Finset Filter HeckeSparseMoments Jacobi

theorem length_ok : ∀ᶠ n : ℕ in atTop,
    4 ≤ length n ∧ 256*((length n * length n:ℕ):ℝ)^2 ≤ cutoff n := by
  have ht : Tendsto (fun n : ℕ => (Real.log n)^(1/8:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/8)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [ht.eventually (eventually_ge_atTop 10000000000000)] with n hn
  let t := (Real.log n)^(1/8:ℝ)
  change 10000000000000 ≤ t at hn
  have ht₁ : 1 ≤ t := by linarith
  have ht₀ : 0 ≤ t := by linarith
  have hw : (length n:ℝ) ≤ 128 * t := by
    unfold length deg
    push_cast
    linarith [Nat.floor_le ht₀]
  have he : t^7 = (Real.log n)^(7/8:ℝ) := by
    unfold t
    rw [← Real.rpow_mul_natCast (Real.log_natCast_nonneg _)]
    norm_num
  have h₃ : 32 * 256 * (128:ℝ)^4 ≤ t^3 := by
    have he' : t^1 ≤ t^3 := pow_le_pow_right₀ ht₁ (by decide)
    rw [pow_one] at he'
    linarith
  constructor
  · have hh : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by simpa using ht₁)
    change 4 ≤ 64 * (2 * ⌊t⌋₊)
    omega
  · unfold cutoff
    rw [← he]
    rw [Nat.cast_mul]
    calc
      _ ≤ 256 * (128*t * (128*t))^2 := by gcongr
      _ ≤ t^7/32 := by linarith only [mul_le_mul_of_nonneg_right h₃ (show 0 ≤ t^4 by positivity)]
      _ ≤ _ := by linarith [Real.add_one_le_exp (t^7/32)]

def atPower (p j : ℕ) := (coeffTau (p^j):ℝ) / ((p^j:ℕ):ℝ)^(11/2:ℝ)

def powerGap (S : Finset ℕ) (m : ℕ) : ℝ :=
  (∑ p ∈ S, (atPower p (2*m) - atPower p (2*m-2))) / (2*S.card)

theorem powerGap_eq [HeckeShadow.HeckeDeligneData] {S : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p)
    {m : ℕ} (hm : 0 < m) : powerGap S m = coeff S m / S.card := by
  have h (p : ℕ) (hp : p ∈ S) :
      atPower p (2*m) - atPower p (2*m-2) = 2 * EvenKernel.wave m (angle p) := by
    have he (j : ℕ) : atPower p j = normalizedTau (p^j) := by
      rfl
    rw [he,he,EvenKernel.wave,← arithCos_eq (hs p hp)]
    obtain ⟨k,hk⟩ : ∃ k, 2*m = k+2 := ⟨2*m-2,by omega⟩
    rw [hk,arithCos,Nat.add_sub_cancel]
    ring
  rw [powerGap,sum_congr rfl h,← mul_sum,coeff]
  exact mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)

def mass (S : Finset ℕ) (M d : ℕ) :=
  ∑ k ∈ Ico 1 M, (powerGap S (k*d))^2

theorem mass_large [HeckeShadow.HeckeDeligneData] {n d : ℕ} {a : Fin 30} (ha : a.val.Coprime 30)
    (hn : 4032 ≤ n) (hm : 0 < length n) (hd : 0 < d)
    (hM : 256*((length n*d:ℕ):ℝ)^2 ≤ cutoff n) (hp : 0 < (samples n a).card)
    (hc : ((samples n a).card:ℝ)^2 ≤ 4*deg n * near n (samples n a)) :
    2 ≤ mass (samples n a) (length n) d := by
  let S := samples n a
  have hs : S ⊆ central n :=
    fun _ hi => (mem_filter.mp (in_left ha hi).1).1
  have hz : 0 < (S.card:ℝ) := by exact_mod_cast hp
  calc
    (2:ℝ) ≤ (∑ k ∈ Ico 1 (length n), (coeff S (k*d))^2) / (S.card:ℝ)^2 :=
      (le_div_iff₀ (pow_pos hz _)).mpr (stride_large hn hm hd hM hs hc)
    _ = mass S (length n) d := by
      rw [sum_div,mass]
      refine sum_congr rfl fun k hk => ?_
      rw [powerGap_eq (sample_proper ha).1 (Nat.mul_pos (mem_Ico.mp hk).1 hd),div_pow]

theorem failure_powers [HeckeShadow.HeckeDeligneData] [HeckeShadow.PrimeResidueLowerData] [HeckeShadow.HeckeUniformShadowData] : ∀ᶠ n : ℕ in atTop, Even n → ¬ GoalAt n →
    ∃ a : Fin 30, a.val.Coprime 30 ∧ ∀ d : ℕ, 0 < d → d ≤ length n →
      2 ≤ mass (samples n a) (length n) d := by
  filter_upwards [obstruction,length_ok,eventually_ge_atTop 4032] with n hf hw hn
  intro he hfail
  obtain ⟨a,ha,hp,_,hc⟩ := hf he hfail
  refine ⟨a,ha,?_⟩
  intro d hd hu
  exact mass_large ha hn (by have := hw.1; omega) hd
    (le_trans (by gcongr) hw.2) hp hc

def Sparse : Prop := ∀ᶠ n : ℕ in atTop, Even n →
  ∀ a : Fin 30, a.val.Coprime 30 → ∃ d : ℕ, 4 ≤ d ∧ d ≤ length n ∧
    mass (samples n a) (length n) d < 2

theorem from_sparse [HeckeShadow.HeckeDeligneData] [HeckeShadow.PrimeResidueLowerData] [HeckeShadow.HeckeUniformShadowData] (h : Sparse) : ∃ N : ℕ, ∀ n ≥ N, Even n → GoalAt n := by
  apply eventually_atTop.mp
  filter_upwards [failure_powers,h] with n hf hs
  intro he
  by_contra hn
  obtain ⟨a,ha,hb⟩ := hf he hn
  obtain ⟨d,hd,hu,ht⟩ := hs he a ha
  exact ht.not_ge (hb d (by omega) hu)

end HeckeShadow.Pole
end
end
-- === Section: PoleBridge ===
section
/- The arithmetic Abel series, a limitation of the integer spacing estimate,
and an averaged finite sufficient condition supported on high powers. -/
noncomputable section
namespace HeckeShadow.Pole
open Finset Filter HeckeSparseMoments Jacobi

theorem power_series [HeckeShadow.HeckeDeligneData] {r : ℝ} (hr : 0 ≤ r) (hu : r < 1) {S : Finset ℕ}
    (hs : ∀ p ∈ S, Nat.Prime p) (hp : 0 < S.card) :
    HasSum (fun m : ℕ => (1-r)*r^m * (powerGap S m)^2)
      (trace S r / (S.card:ℝ)^2 - (1-r)) := by
  have hn : (S.card:ℝ) ≠ 0 := by positivity
  have h := ((two_traces hr hu S).div_const ((S.card:ℝ)^2)).sub
    (hasSum_ite_eq (0:ℕ) (1-r))
  refine h.congr_fun fun m => ?_
  by_cases he : m = 0
  · subst m
    simp [powerGap,coeff,EvenKernel.wave,mul_div_cancel_right₀ _ (pow_ne_zero 2 hn)]
  · simp only [powerGap_eq hs (Nat.pos_of_ne_zero he),ite_eq_right he,sub_zero,div_pow,
      mul_div_assoc]

/-- At the required scale the explicit upper bound in effective is at least N². -/
theorem spacing_cost {n : ℕ} (hn : 1 ≤ Real.log n) {a : Fin 30}
    (ha : a.val.Coprime 30) {r : ℝ} (hr : 0 ≤ r) (hu : r < 1)
    (ht : 64 ≤ cutoff n * (1-r)^2) :
    let N := ((samples n a).card:ℝ)
    N^2 ≤ (1-r)/2*N^2 + 16*(n:ℝ)^22*(1-r)*N := by
  have hnat : 0 < n := by
    by_contra! h
    norm_num [Nat.eq_zero_of_le_zero h] at hn
  have h₁ : 1 ≤ (n:ℝ) := by exact_mod_cast hnat
  have hc : cutoff n ≤ (n:ℝ) := by
    rw [cutoff,← Real.le_log_iff_exp_le (by positivity)]
    linarith [Real.rpow_le_self_of_one_le hn (by norm_num : (7/8:ℝ) ≤ 1)]
  have he : 0 < 1-r := sub_pos.mpr hu
  have hb : 64 ≤ (n:ℝ)*(1-r) := by
    have hsq : (1-r)^2 ≤ 1-r := by nlinarith
    exact ht.trans (mul_le_mul hc hsq (sq_nonneg _) (by positivity))
  have hc' : ((samples n a).card:ℝ) ≤ n := by
    have hs : samples n a ⊆ Icc 1 n := by
      intro p hp
      obtain ⟨hpr,hle,_⟩ := pool_mem (sample_subset ha hp)
      exact mem_Icc.mpr ⟨hpr.pos,hle⟩
    exact_mod_cast (show (samples n a).card ≤ n by simpa using card_le_card hs)
  have hd : ((samples n a).card:ℝ) ≤ 16*(n:ℝ)^22*(1-r) := by
    have hh : (n:ℝ)^2 ≤ (n:ℝ)^22 := pow_le_pow_right₀ h₁ (by decide)
    linarith only [hc',mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) n),
      mul_le_mul_of_nonneg_right hh he.le,h₁]
  dsimp only
  refine le_add_of_nonneg_of_le (by positivity) ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_right hd (by positivity)

def steps (n : ℕ) := Ioc (length n/2) (length n)

def Averaged : Prop := ∀ᶠ n : ℕ in atTop, Even n →
  ∀ a : Fin 30, a.val.Coprime 30 →
    ∑ d ∈ steps n, mass (samples n a) (length n) d < 2 * ((steps n).card:ℝ)

theorem from_average [HeckeShadow.HeckeDeligneData] [HeckeShadow.PrimeResidueLowerData] [HeckeShadow.HeckeUniformShadowData] (h : Averaged) : ∃ N : ℕ, ∀ n ≥ N, Even n → GoalAt n := by
  apply eventually_atTop.mp
  filter_upwards [failure_powers,h] with n hf hs
  intro he
  by_contra hn
  obtain ⟨a,ha,hb⟩ := hf he hn
  apply (hs he a ha).not_ge
  calc
    _ = ∑ _d ∈ steps n, (2:ℝ) := by simp [mul_comm]
    _ ≤ _ := by
      refine sum_le_sum fun d hd => ?_
      obtain ⟨hl,hu⟩ := mem_Ioc.mp hd
      exact hb d (by omega) hu

end HeckeShadow.Pole
end
end
-- === Section: PoleCluster ===
section
/- Apply adaptive integer differences before squaring normalized tau.
The distance here identifies opposite signs, as do all even modes. -/
noncomputable section
namespace HeckeShadow.Pole
open Finset Jacobi

structure Data (v : ℕ → ℝ) (S : Finset ℕ) : Prop where
  bound : ∀ p ∈ S, |v p| ≤ 1
  height : ∀ p ∈ S, ∃ z : ℤ, z ≠ 0 ∧ 2*|v p| * (p:ℝ)^(11/2:ℝ) = |(z:ℝ)|

def distAbs (v : ℕ → ℝ) (p q : ℕ) := |(|v p| - |v q|)|
def around (v : ℕ → ℝ) (S : Finset ℕ) (p : ℕ) (B : ℝ) := S.filter fun q => B * distAbs v p q ≤ 1
def scaleAt (n K : ℕ) := 2^27 * (K:ℝ)^6 * (n:ℝ)^(11/2:ℝ)

theorem height_eq {p : ℕ} (hp : 0 < p) :
    2 * |value p| * (p:ℝ)^(11/2:ℝ) = |(coeffTau p:ℝ)| := by
  rw [value,abs_div,abs_of_pos (by positivity : 0 < 2*(p:ℝ)^(11/2:ℝ))]
  field_simp

theorem actual_data [HeckeShadow.HeckeDeligneData] {n : ℕ} {a : Fin 30} (ha : a.val.Coprime 30) :
    Data value (samples n a) := by
  refine ⟨fun _ hp => prime_value_bound ((sample_proper ha).1 _ hp),?_⟩
  intro p hp
  obtain ⟨hpr,_,hm⟩ := pool_mem (sample_subset ha hp)
  exact ⟨coeffTau p,prime_nonzero hpr hm,height_eq hpr.pos⟩

theorem around_bound [HeckeShadow.HeckeDeligneData] {v : ℕ → ℝ} {n D K p : ℕ} (hn : 0 < n) (hd : 0 < D) (hk : (8*D)^64 ≤ K)
    (hs : (8192*K^6)^2 ≤ n) {a : Fin 30} (ha : a.val.Coprime 30)
    (hv : Data v (samples n a)) (hp : p ∈ samples n a) :
    D*(around v (samples n a) p (scaleAt n K)).card ≤ n := by
  obtain ⟨zp,hzp,hv₁⟩ := hv.height p hp
  have hpn := (pool_mem (sample_subset ha hp)).2.1
  have ht : 0 < 2 * |v p| := by
    have : 0 < 2 * |v p| * (p:ℝ)^(11/2:ℝ) := hv₁.symm ▸
      abs_pos.mpr (show (zp:ℝ) ≠ 0 by exact_mod_cast hzp)
    exact pos_of_mul_pos_left this (by positivity)
  have ht' : 2 * |v p| ≤ 2 := by linarith [hv.bound p hp]
  have hu : 1 ≤ 2 * |v p| * (n:ℝ)^(11/2:ℝ) := by
    have h : (1:ℝ) ≤ |(zp:ℝ)| := by exact_mod_cast Int.one_le_abs hzp
    rw [← hv₁] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hpn) (by norm_num)) ht.le)
  refine Mid.curve_sparse hn hd hk hs ht ht' hu ?_
  intro q hq
  obtain ⟨hi,he⟩ := mem_filter.mp hq
  obtain ⟨hl,_,hqr,_,_⟩ := sample_info ha hi
  obtain ⟨z,_,hz⟩ := hv.height q hi
  have hqn := (pool_mem (sample_subset ha hi)).2.1
  refine ⟨hqr.pos,hqn,(div_le_iff₀ (by norm_num)).mpr
    (by exact_mod_cast (show n ≤ q*3 by omega)),|z|,?_⟩
  have hk' : 0 < K := lt_of_lt_of_le (by positivity) hk
  have hq' := hqr.pos
  rw [Int.cast_abs,← hz,← sub_mul,← mul_sub,abs_mul,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2),abs_of_pos (by positivity : 0 < (q:ℝ)^(11/2:ℝ)),
    Mid.error,le_div_iff₀ (by positivity)]
  calc
    _ ≤ 2 * |(|v p| - |v q|)| * (n:ℝ)^(11/2:ℝ) * (2^26*(K:ℝ)^6) := by gcongr
    _ = scaleAt n K * distAbs v p q := by unfold scaleAt distAbs; ring
    _ ≤ _ := he

end HeckeShadow.Pole
end
end
-- === Section: PoleCosine ===
section
/- An elementary Dirichlet sum estimate for the even cosine modes,
uniform away from the two resonances a = ± b modulo π. -/
noncomputable section
namespace HeckeShadow.Pole
open Finset

theorem abs_cos_gap (a b : ℝ) :
    |(|Real.cos a| - |Real.cos b|)| ≤ |Real.sin (a-b)| := by
  have hh : Real.cos a * Real.cos b * Real.cos (a-b) ≤ |Real.cos a| * |Real.cos b| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  have he : Real.sin (a-b)^2 = Real.cos a^2 + Real.cos b^2 -
      2 * Real.cos a * Real.cos b * Real.cos (a-b) := by
    rw [Real.sin_sub,Real.cos_sub]
    linear_combination Real.cos b^2 * Real.sin_sq_add_cos_sq a +
      Real.cos a^2 * Real.sin_sq_add_cos_sq b
  apply sq_le_sq.mp
  rw [sub_sq,sq_abs,sq_abs,he]
  linarith only [hh]

theorem telescope_cos (L : ℕ) (x : ℝ) :
    2 * Real.sin x * (∑ m ∈ range L, Real.cos (2*m*x)) =
      Real.sin ((2*L-1)*x) + Real.sin x := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ,mul_add,ih,Nat.cast_succ,
      show (2*((L:ℝ)+1)-1)*x = 2*L*x+x by ring,
      show (2*(L:ℝ)-1)*x = 2*L*x-x by ring,Real.sin_add,Real.sin_sub]
    ring

theorem sum_cos_le (L : ℕ) {B x : ℝ} (hb : 0 ≤ B) (hx : 1 ≤ B * |Real.sin x|) :
    (∑ m ∈ range L, Real.cos (2*m*x)) ≤ B := by
  let y := ∑ m ∈ range L, Real.cos (2*m*x)
  have hh : |2 * Real.sin x * y| ≤ 2 := by
    rw [show 2*Real.sin x*y = _ from telescope_cos L x]
    refine (abs_add_le _ _).trans ?_
    linarith only [Real.abs_sin_le_one ((2*L-1)*x),Real.abs_sin_le_one x]
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hh
  have h : |Real.sin x| * |y| ≤ 1 := by linarith only [hh]
  apply (le_abs_self y).trans
  linarith only [mul_le_mul_of_nonneg_right hx (abs_nonneg y),mul_le_mul_of_nonneg_left h hb]

def phase (v : ℕ → ℝ) (p : ℕ) := Real.arccos (v p)

def corr (v : ℕ → ℝ) (L p q : ℕ) := ∑ m ∈ range L,
  EvenKernel.wave m (phase v p) * EvenKernel.wave m (phase v q)

theorem corr_far {v : ℕ → ℝ} (L : ℕ) {p q : ℕ} (hp : |v p| ≤ 1) (hq : |v q| ≤ 1)
    {B : ℝ} (hb : 0 ≤ B) (hd : 1 ≤ B * distAbs v p q) :
    corr v L p q ≤ B := by
  have h₁ := abs_cos_gap (phase v p) (phase v q)
  have h₂ := abs_cos_gap (phase v p) (-phase v q)
  rw [Real.cos_neg,sub_neg_eq_add] at h₂
  have hc {i : ℕ} (hi : |v i| ≤ 1) : Real.cos (phase v i) = v i :=
    Real.cos_arccos (abs_le.mp hi).1 (abs_le.mp hi).2
  rw [hc hp,hc hq] at h₁ h₂
  have hs := sum_cos_le L hb (hd.trans (mul_le_mul_of_nonneg_left h₁ hb))
  have ht := sum_cos_le L hb (hd.trans (mul_le_mul_of_nonneg_left h₂ hb))
  have he : 2*corr v L p q = (∑ m ∈ range L, Real.cos (2*m*(phase v p-phase v q))) +
      ∑ m ∈ range L, Real.cos (2*m*(phase v p+phase v q)) := by
    rw [corr,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun m _ => ?_
    unfold EvenKernel.wave
    push_cast
    rw [mul_sub,mul_add,Real.cos_sub,Real.cos_add]
    ring
  linarith only [hs,ht,he]

theorem corr_le (v : ℕ → ℝ) (L p q : ℕ) : corr v L p q ≤ L := by
  calc
    _ ≤ ∑ _m ∈ range L, (1:ℝ) := by
      refine sum_le_sum fun m _ => (le_abs_self _).trans ?_
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans
        (Real.abs_cos_le_one _)
    _ = _ := by simp

end HeckeShadow.Pole
end
end
-- === Section: PoleBlock ===
section
/- A large sieve estimate in terms of an actual upper bound for local mass,
followed by a multiplicity bound for sampling on arithmetic progressions. -/
noncomputable section
namespace HeckeShadow.Pole
open Finset Jacobi

def raw (v : ℕ → ℝ) (S : Finset ℕ) (m : ℕ) :=
  ∑ p ∈ S, EvenKernel.wave m (phase v p)

def signal (v : ℕ → ℝ) (S : Finset ℕ) (m : ℕ) := raw v S m / S.card
def bandMass (v : ℕ → ℝ) (S : Finset ℕ) (M d : ℕ) :=
  ∑ k ∈ Ico 1 M, (signal v S (k*d))^2

theorem coeff_corr (v : ℕ → ℝ) (S : Finset ℕ) (L : ℕ) :
    ∑ m ∈ range L, (raw v S m)^2 = ∑ p ∈ S, ∑ q ∈ S, corr v L p q := by
  simp only [raw,pow_two,sum_mul_sum,corr]
  rw [sum_comm]
  exact sum_congr rfl fun p _ => sum_comm

theorem block_bound [HeckeShadow.HeckeDeligneData] {S : Finset ℕ} {v : ℕ → ℝ} (hs : Data v S) (hS : 0 < S.card)
    {B r : ℝ} (hb : 0 ≤ B) (hr : ∀ p ∈ S, ((around v S p B).card:ℝ) ≤ r*S.card)
    (L : ℕ) : ∑ m ∈ range L, (signal v S m)^2 ≤ L*r + B := by
  have hh (p : ℕ) (hp : p ∈ S) :
      ∑ q ∈ S, corr v L p q ≤ (L*r+B)*S.card := by
    have ht : (∑ q ∈ S, corr v L p q) ≤
        ∑ q ∈ S, (B + if B*distAbs v p q ≤ 1 then (L:ℝ) else 0) := by
      refine sum_le_sum fun q hq => ?_
      split
      · exact (corr_le v L p q).trans (le_add_of_nonneg_left hb)
      · rename_i h
        rw [add_zero]
        exact corr_far L (hs.bound p hp) (hs.bound q hq) hb (le_of_not_ge h)
    rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at ht
    have hx := mul_le_mul_of_nonneg_right (hr p hp) (Nat.cast_nonneg (α:=ℝ) L)
    unfold around at hx
    linarith only [hx,ht]
  have hn : 0 < (S.card:ℝ) := by exact_mod_cast hS
  calc
    _ ≤ ∑ m ∈ range L, (raw v S m)^2 / (S.card:ℝ)^2 := by
      exact le_of_eq (sum_congr rfl fun m _ => div_pow _ _ _)
    _ ≤ _ := by
      rw [← sum_div,div_le_iff₀ (by positivity),coeff_corr]
      refine (sum_le_sum hh).trans ?_
      rw [sum_const,nsmul_eq_mul]
      exact le_of_eq (by ring)

def grid (M : ℕ) (U : Finset ℕ) := U ×ˢ Ico 1 M
def hits (M : ℕ) (U : Finset ℕ) (m : ℕ) :=
  (grid M U).filter fun z => z.2*z.1 = m

theorem grid_eq (v : ℕ → ℝ) (S : Finset ℕ) {M H : ℕ} (hh : 0 < H)
    {U : Finset ℕ} (hu : U ⊆ Ioc H (2*H)) :
    ∑ d ∈ U, bandMass v S M d =
      ∑ m ∈ range (M*(2*H)), ((hits M U m).card:ℝ)*(signal v S m)^2 := by
  have h : ∀ z ∈ grid M U, z.2*z.1 ∈ range (M*(2*H)) := by
    rintro ⟨d,k⟩ hz
    obtain ⟨hd,hk⟩ := mem_product.mp hz
    have hd' := (mem_Ioc.mp (hu hd)).2
    have hk' := (mem_Ico.mp hk).2
    exact mem_range.mpr (lt_of_le_of_lt (Nat.mul_le_mul_left _ hd')
      (Nat.mul_lt_mul_of_pos_right hk' (by positivity)))
  have he : ∑ d ∈ U, bandMass v S M d = ∑ z ∈ grid M U, (signal v S (z.2*z.1))^2 := by
    rw [grid,sum_product]; rfl
  rw [he,← sum_fiberwise_of_maps_to h]
  refine sum_congr rfl fun m _ => ?_
  calc
    _ = ∑ _z ∈ hits M U m, (signal v S m)^2 :=
      sum_congr rfl fun z hz => by rw [(mem_filter.mp hz).2]
    _ = _ := by rw [sum_const,nsmul_eq_mul]

theorem hits_le (M : ℕ) (U : Finset ℕ) (m : ℕ) : (hits M U m).card ≤ M := by
  refine le_trans ?_ (card_range M).le
  apply card_le_card_of_injOn Prod.snd
  · intro z hz
    exact mem_range.mpr (mem_Ico.mp (mem_product.mp (mem_filter.mp hz).1).2).2
  · rintro ⟨d,k⟩ hi ⟨e,l⟩ hj he
    change k = l at he
    subst l
    have hk : 0 < k := (mem_Ico.mp (mem_product.mp (mem_filter.mp hi).1).2).1
    have hd : d = e := Nat.eq_of_mul_eq_mul_left hk
      ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
    rw [hd]

theorem grid_bound [HeckeShadow.HeckeDeligneData] {S : Finset ℕ} {v : ℕ → ℝ} (hs : Data v S) (hS : 0 < S.card)
    {B r : ℝ} (hb : 0 ≤ B) (hr : ∀ p ∈ S, ((around v S p B).card:ℝ) ≤ r*S.card)
    {M H R : ℕ} (hh : 0 < H) {U : Finset ℕ} (hu : U ⊆ Ioc H (2*H))
    (hR : ∀ m, (hits M U m).card ≤ R) :
    ∑ d ∈ U, bandMass v S M d ≤ R*(2*M*H*r+B) := by
  rw [grid_eq v S hh hu]
  have hf := block_bound hs hS hb hr (M*(2*H))
  push_cast at hf
  calc
    _ ≤ ∑ m ∈ range (M*(2*H)), (R:ℝ)*(signal v S m)^2 := by
      exact sum_le_sum fun m _ => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hR m)) (sq_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hf.trans_eq (by ring)) (by positivity)

theorem prime_hits {M : ℕ} {U : Finset ℕ}
    (hp : ∀ d ∈ U, Nat.Prime d ∧ M ≤ d) (m : ℕ) : (hits M U m).card ≤ 1 := by
  apply card_le_one.mpr
  rintro ⟨d,k⟩ hi ⟨e,l⟩ hj
  obtain ⟨hi,he⟩ := mem_filter.mp hi
  obtain ⟨hj,hf⟩ := mem_filter.mp hj
  obtain ⟨hd,hk⟩ := mem_product.mp hi
  obtain ⟨hu,hl⟩ := mem_product.mp hj
  change k*d = m at he
  change l*e = m at hf
  obtain ⟨hp',hle⟩ := hp d hd
  have hdv : d ∣ l*e := (he.trans hf.symm) ▸ (dvd_mul_left d k)
  have hnd : ¬ d ∣ l := fun h => (mem_Ico.mp hl).2.not_ge
    (hle.trans (Nat.le_of_dvd (mem_Ico.mp hl).1 h))
  have hde := (Nat.prime_dvd_prime_iff_eq hp' (hp e hu).1).mp
    ((hp'.dvd_mul.mp hdv).resolve_left hnd)
  subst e
  have hkl := Nat.eq_of_mul_eq_mul_right hp'.pos (he.trans hf.symm)
  rw [hkl]

end HeckeShadow.Pole
end
end
-- === Section: PoleBudget ===
section
/- A power saving uniform in the width of the grid. The lower bound on
step size is explicit and will be compared with the TH-8002 upper bound. -/
noncomputable section
namespace HeckeShadow.Pole
open Finset Jacobi

theorem choose_scale {n : ℕ} {y : ℝ} (hy : 2^27 ≤ y) (hz : y^5400 ≤ n) :
    ∃ D K : ℕ, 0 < D ∧ y^6 ≤ D ∧ (8*D)^64 ≤ K ∧ (8192*K^6)^2 ≤ n ∧
      scaleAt n K ≤ y^2689*(n:ℝ)^(11/2:ℝ) := by
  let D := ⌈y^6⌉₊
  let K := (8*D)^64
  have h₁ : 1 ≤ y := by linarith
  have hd : y^6 ≤ (D:ℝ) := Nat.le_ceil _
  have hd' : 0 < D := by
    apply Nat.cast_pos (α:=ℝ) |>.mp
    exact lt_of_lt_of_le (by positivity) hd
  have hu : 8*(D:ℝ) ≤ y^7 := by
    have he : (D:ℝ) < y^6+1 := Nat.ceil_lt_add_one (by positivity)
    have hh : 16 ≤ y := by linarith
    rw [pow_succ]
    linarith only [he,one_le_pow₀ (n:=6) h₁,mul_le_mul_of_nonneg_left hh (sq_nonneg (y^3))]
  have hk : (K:ℝ)^6 ≤ y^2688 := by
    unfold K
    push_cast
    calc
      _ ≤ ((y^7)^64)^6 := by gcongr
      _ = _ := by rw [← pow_mul,← pow_mul]
  have hcost : (2:ℝ)^27*(K:ℝ)^6 ≤ y^2689 := by
    rw [show (2689:ℕ) = 2688+1 from rfl,pow_succ y,mul_comm]
    gcongr
  refine ⟨D,K,hd',hd,le_rfl,?_,mul_le_mul_of_nonneg_right hcost (by positivity)⟩
  apply Nat.cast_le (α:=ℝ) |>.mp
  push_cast
  have ht : 8192*(K:ℝ)^6 ≤ y^2689 :=
    (mul_le_mul_of_nonneg_right (by norm_num : (8192:ℝ) ≤ 2^27) (by positivity)).trans hcost
  refine (pow_le_pow_left₀ (by positivity) ht 2).trans ?_
  rw [← pow_mul]
  exact (pow_le_pow_right₀ h₁ (by decide : 2689*2 ≤ 5400)).trans hz

theorem scale_cap [HeckeShadow.HeckeDeligneData] {n : ℕ} (hn : 0 < n) {y : ℝ} (hy : 2^27 ≤ y) (hz : y^5400 ≤ n)
    (hl : 512*Real.log n ≤ y) {a : Fin 30} (ha : a.val.Coprime 30)
    {v : ℕ → ℝ} (hv : Data v (samples n a))
    (hs : (n:ℝ) ≤ 512*(samples n a).card * Real.log n) :
    ∃ B : ℝ, 0 ≤ B ∧ B ≤ y^2689 * (n:ℝ)^(11/2:ℝ) ∧
      ∀ p ∈ samples n a, ((around v (samples n a) p B).card:ℝ) ≤ (1/y^5)*(samples n a).card := by
  obtain ⟨D,K,hd,hd',hk,hsize,hscale⟩ := choose_scale hy hz
  have hp : 0 < y := by linarith
  refine ⟨scaleAt n K,by unfold scaleAt; positivity,hscale,?_⟩
  intro p hi
  let A := around v (samples n a) p (scaleAt n K)
  have hh : (D:ℝ)*A.card ≤ n := by exact_mod_cast around_bound hn hd hk hsize ha hv hi
  have he : (n:ℝ) ≤ y*(samples n a).card := by
    linarith only [hs,mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α:=ℝ) (samples n a).card)]
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hp
  change y*((A.card:ℝ)*y^5) ≤ _
  linarith only [he,hh,mul_le_mul_of_nonneg_right hd' (Nat.cast_nonneg (α:=ℝ) A.card)]

theorem grid_budget {n M H : ℕ} {y B : ℝ} (hy : 2^27 ≤ y) (hm : (M:ℝ) ≤ y)
    (hb : 0 ≤ B) (hc : B ≤ y^2689 * (n:ℝ)^(11/2:ℝ))
    (hh : y^2700 * (n:ℝ)^(11/2:ℝ) ≤ H) :
    (M:ℝ)*(2*M*H*(1/y^5)+B) ≤ H/y := by
  have hp : 0 < y := by linarith
  have h₁ : 1 ≤ y := by linarith
  have h₂ : 4 ≤ y^2 := by nlinarith
  have ht : y^2692 ≤ y^2700 := pow_le_pow_right₀ h₁ (by decide)
  have h₃ : (M:ℝ)*B*y ≤ H/2 := by
    have he : 2*((M:ℝ)*B*y) ≤ y^2692 * (n:ℝ)^(11/2:ℝ) := by
      calc
        _ ≤ y*(y*(y^2689*(n:ℝ)^(11/2:ℝ))*y) := by
          have h₄ : 2 ≤ y := by linarith
          gcongr
        _ = _ := by ring
    linarith only [he,hh,mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (n:ℝ)^(11/2:ℝ))]
  have h₄ : (M:ℝ)*(2*M*H*(1/y^5))*y ≤ H/2 := by
    calc
      _ ≤ y*(2*y*H*(1/y^5))*y := by gcongr
      _ = 2*H/y^2 := by field_simp
      _ ≤ _ := by
        rw [div_le_iff₀ (by positivity)]
        linarith only [mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α:=ℝ) H)]
  rw [le_div_iff₀ hp]
  linarith only [h₃,h₄]

end HeckeShadow.Pole
end
end
-- === Section: PoleLong ===
section
/- Unconditional cancellation for the same prime powers and the same dyadic
step average as in the TH-8002 criterion, at larger step sizes. -/
noncomputable section
namespace HeckeShadow.Pole
open Finset Filter Jacobi

def total (S : Finset ℕ) (M H : ℕ) := ∑ d ∈ Ioc H (2*H), mass S M d
def mean (S : Finset ℕ) (M H : ℕ) := total S M H / H

def bandMean (v : ℕ → ℝ) (S : Finset ℕ) (M H : ℕ) :=
  (∑ d ∈ Ioc H (2*H), bandMass v S M d) / H

theorem actual_mean [HeckeShadow.HeckeDeligneData] {S : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p) (M H : ℕ) :
    mean S M H = bandMean value S M H := by
  unfold mean total bandMean
  congr 1
  refine sum_congr rfl fun d hd => sum_congr rfl fun k hk => ?_
  have hp : 0 < k*d := Nat.mul_pos (mem_Ico.mp hk).1 (lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hd).1)
  rw [powerGap_eq hs hp]
  rfl

theorem long_explicit [HeckeShadow.HeckeDeligneData] {n M H : ℕ} (hn : 0 < n) {y : ℝ}
    (hy : 2^27 ≤ y) (hz : y^5400 ≤ n) (hl : 512*Real.log n ≤ y)
    (hm : (M:ℝ) ≤ y) (hh : y^2700*(n:ℝ)^(11/2:ℝ) ≤ H)
    {a : Fin 30} (ha : a.val.Coprime 30)
    {v : ℕ → ℝ} (hv : Data v (samples n a))
    (hs : (n:ℝ) ≤ 512*(samples n a).card * Real.log n) :
    bandMean v (samples n a) M H ≤ 1/y := by
  have hy' : 0 < y := by linarith
  have hh' : 0 < (H:ℝ) := lt_of_lt_of_le (by positivity) hh
  have hN : 0 < (samples n a).card := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,Nat.cast_zero,mul_zero,zero_mul] at hs
    exact (show 0 < (n:ℝ) by positivity).not_ge hs
  obtain ⟨B,hb,hb',hr⟩ := scale_cap hn hy hz hl ha hv hs
  have h := grid_bound hv hN hb hr (Nat.cast_pos.mp hh')
    (Subset.refl (Ioc H (2*H))) (hits_le M _)
  rw [bandMean,div_le_iff₀ hh',div_mul_eq_mul_div,one_mul]
  exact h.trans (grid_budget hy hm hb hb' hh)

theorem scale_eventually [HeckeShadow.HeckeDeligneData] {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/5400) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ 2^27 ≤ (n:ℝ)^t ∧ ((n:ℝ)^t)^5400 ≤ n ∧
      512*Real.log n ≤ (n:ℝ)^t ∧ (length n:ℝ) ≤ (n:ℝ)^t := by
  have small := (isLittleO_log_rpow_atTop ht).bound (by norm_num : (0:ℝ) < 1/512)
  have ht₁ := (tendsto_rpow_atTop ht).comp tendsto_natCast_atTop_atTop
  have ht₂ := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1,ht₁.eventually (eventually_ge_atTop (2^27)),
    ht₂.eventually (eventually_ge_atTop 1),tendsto_natCast_atTop_atTop.eventually small]
    with n hn hy hl hs
  change 1 ≤ Real.log n at hl
  change ‖Real.log n‖ ≤ 1/512*‖(n:ℝ)^t‖ at hs
  rw [Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ Real.log n),
    Real.norm_eq_abs,abs_of_nonneg (by positivity)] at hs
  refine ⟨hn,hy,?_,by linarith only [hs],?_⟩
  · rw [← Real.rpow_mul_natCast (by positivity)]
    apply Real.rpow_le_self_of_one_le (by exact_mod_cast hn)
    push_cast
    linarith
  · unfold length deg
    push_cast
    linarith [Nat.floor_le (by positivity : 0 ≤ (Real.log n)^(1/8:ℝ)),
      Real.rpow_le_self_of_one_le hl (by norm_num : (1/8:ℝ) ≤ 1)]

theorem data_long [HeckeShadow.HeckeDeligneData] [HeckeShadow.PrimeResidueLowerData] {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/5400) :
    ∀ᶠ n : ℕ in atTop, ∀ a : Fin 30, a.val.Coprime 30 →
      ∀ v : ℕ → ℝ, Data v (samples n a) → ∀ M H : ℕ, (M:ℝ) ≤ (n:ℝ)^t → (n:ℝ)^(11/2+2700*t) ≤ H →
        bandMean v (samples n a) M H ≤ 1/(n:ℝ)^t := by
  filter_upwards [scale_eventually ht ht',sample_lower] with n hy hs
  intro a ha v hv M H hm hh
  obtain ⟨hn,h₁,h₂,h₃,_⟩ := hy
  refine long_explicit hn h₁ h₂ h₃ hm ?_ ha hv (hs a ha).2
  rw [← Real.rpow_mul_natCast (by positivity),← Real.rpow_add (by positivity : 0 < (n:ℝ)),
    show t * ↑(2700:ℕ) + 11/2 = 11/2+2700*t by push_cast; ring]
  exact hh

theorem long_mean [HeckeShadow.HeckeDeligneData] [HeckeShadow.PrimeResidueLowerData] {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/5400) :
    ∀ᶠ n : ℕ in atTop, ∀ a : Fin 30, a.val.Coprime 30 →
      ∀ M H : ℕ, (M:ℝ) ≤ (n:ℝ)^t → (n:ℝ)^(11/2+2700*t) ≤ H →
        mean (samples n a) M H ≤ 1/(n:ℝ)^t := by
  filter_upwards [data_long ht ht'] with n h
  intro a ha M H hm hh
  rw [actual_mean (sample_proper ha).1]
  exact h a ha value (actual_data ha) M H hm hh

theorem sixth_power [HeckeShadow.HeckeDeligneData] [HeckeShadow.PrimeResidueLowerData] :
    ∀ᶠ n : ℕ in atTop, ∀ a : Fin 30, a.val.Coprime 30 →
      mean (samples n a) (length n) (n^6) ≤ 1/(n:ℝ)^(1/5400:ℝ) := by
  have ht : (0:ℝ) < 1/5400 := by norm_num
  filter_upwards [long_mean ht le_rfl,scale_eventually ht le_rfl] with n hf hs
  intro a ha
  exact hf a ha _ _ hs.2.2.2.2 (by norm_num)

theorem long_steps_exist [HeckeShadow.HeckeDeligneData] [HeckeShadow.PrimeResidueLowerData] : ∀ᶠ n : ℕ in atTop, ∀ a : Fin 30, a.val.Coprime 30 →
    ∃ d ∈ Ioc (n^6) (2*n^6), mass (samples n a) (length n) d < 2 := by
  filter_upwards [sixth_power,scale_eventually (by norm_num : (0:ℝ)<1/5400) le_rfl] with n hf hs
  intro a ha
  have hn := hs.1
  have hr : 1 ≤ (n:ℝ)^(1/5400:ℝ) := by linarith only [hs.2.1]
  have hu := (hf a ha).trans (one_div_le_one_div_of_le (by norm_num) hr)
  rw [mean,div_le_iff₀ (by positivity),div_one,one_mul] at hu
  by_contra! h
  have hi : ∑ _d ∈ Ioc (n^6) (2*n^6), (2:ℝ) ≤ total (samples n a) (length n) (n^6) :=
    sum_le_sum h
  rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,show 2*n^6-n^6 = n^6 by omega] at hi
  linarith only [hi,hu,show 0 < ((n^6:ℕ):ℝ) by positivity]

end HeckeShadow.Pole
end
end
-- === Section: PoleWindow ===
section
/- Windows where averaging suffices for the original statement. Prime steps
above the grid width make the frequency map injective. -/
noncomputable section
namespace HeckeShadow.Pole
open Finset Filter HeckeSparseMoments Jacobi

def usable (n H : ℕ) : Prop :=
  length n ≤ H ∧ 256 * ((length n*(2*H):ℕ):ℝ)^2 ≤ cutoff n

theorem usable_self : ∀ᶠ n : ℕ in atTop, usable n (length n) := by
  have ht : Tendsto (fun n : ℕ => (Real.log n)^(1/8:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/8)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [ht.eventually (eventually_ge_atTop 100000)] with n hn
  let t := (Real.log n)^(1/8:ℝ)
  change 100000 ≤ t at hn
  have ht₀ : 0 ≤ t := by linarith
  have hw : (length n:ℝ) ≤ 128 * t := by
    unfold length deg
    push_cast
    linarith [Nat.floor_le ht₀]
  have he : t^7 = (Real.log n)^(7/8:ℝ) := by
    unfold t
    rw [← Real.rpow_mul_natCast (Real.log_natCast_nonneg _)]
    norm_num
  have hh : 32 * 1024 * (128:ℝ)^4 ≤ t^3 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hn 3)
  refine ⟨le_rfl,?_⟩
  unfold cutoff
  rw [← he]
  push_cast
  calc
    _ ≤ 256*(128*t*(2*(128*t)))^2 := by gcongr
    _ ≤ t^7/32 := by linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ t^4 by positivity)]
    _ ≤ _ := by linarith [Real.add_one_le_exp (t^7/32)]

theorem usable_small : ∀ᶠ n : ℕ in atTop, ∀ H, usable n H → (H:ℝ)^2 < n := by
  have h := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop 1)
  filter_upwards [length_ok,h,eventually_ge_atTop 1] with n hw hl hn
  change 1 ≤ Real.log n at hl
  intro H hu
  have hc : cutoff n ≤ (n:ℝ) := by
    rw [cutoff,← Real.le_log_iff_exp_le (by positivity)]
    linarith [Real.rpow_le_self_of_one_le hl (by norm_num : (7/8:ℝ) ≤ 1)]
  have hm : 1 ≤ length n := by have := hw.1; omega
  have ht : H ≤ length n*(2*H) :=
    le_trans (by omega : H ≤ 2*H) (Nat.le_mul_of_pos_left _ hm)
  have hb : 0 < H := hm.trans hu.1
  calc
    _ < 256*(H:ℝ)^2 := by linarith only [sq_pos_of_pos (show 0 < (H:ℝ) by positivity)]
    _ ≤ 256*((length n*(2*H):ℕ):ℝ)^2 := by gcongr
    _ ≤ _ := hu.2.trans hc

def primeSteps (H : ℕ) := (Ioc H (2*H)).filter Nat.Prime
def products (M H : ℕ) := (grid M (primeSteps H)).image fun z => z.2*z.1

theorem primes_present {H : ℕ} (hh : 0 < H) : (primeSteps H).Nonempty := by
  obtain ⟨p,hp,hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul H hh.ne'
  exact ⟨p,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,hu⟩,hp⟩⟩

theorem prime_injective {M H : ℕ} (hm : M ≤ H) :
    Set.InjOn (fun z : ℕ × ℕ => z.2*z.1) ↑(grid M (primeSteps H)) := by
  intro x hx y hy he
  have hh (d : ℕ) (hd : d ∈ primeSteps H) : d.Prime ∧ M ≤ d :=
    ⟨(mem_filter.mp hd).2,hm.trans (mem_Ioc.mp (mem_filter.mp hd).1).1.le⟩
  exact card_le_one.mp (prime_hits hh (y.2*y.1)) x (mem_filter.mpr ⟨hx,he⟩)
    y (mem_filter.mpr ⟨hy,rfl⟩)

theorem distinct_sum (S : Finset ℕ) {M H : ℕ} (hm : M ≤ H) :
    ∑ m ∈ products M H, (powerGap S m)^2 = ∑ d ∈ primeSteps H, mass S M d := by
  rw [products,sum_image (prime_injective hm),grid,sum_product]
  rfl

theorem distinct_count {M H : ℕ} (hm : M ≤ H) :
    (products M H).card = (primeSteps H).card * (M-1) := by
  rw [products,card_image_of_injOn (prime_injective hm),grid,card_product,Nat.card_Ico]

theorem failure_windows [HeckeShadow.HeckeDeligneData] [HeckeShadow.PrimeResidueLowerData] [HeckeShadow.HeckeUniformShadowData] : ∀ᶠ n : ℕ in atTop, Even n → ¬ GoalAt n →
    ∃ a : Fin 30, a.val.Coprime 30 ∧ ∀ H, usable n H →
      ∀ d ∈ Ioc H (2*H), 2 ≤ mass (samples n a) (length n) d := by
  filter_upwards [obstruction,length_ok,eventually_ge_atTop 4032] with n hf hw hn
  intro he hfail
  obtain ⟨a,ha,hp,_,hc⟩ := hf he hfail
  refine ⟨a,ha,?_⟩
  intro H hu d hd
  obtain ⟨hl,hh⟩ := mem_Ioc.mp hd
  exact mass_large ha hn (by have := hw.1; omega) (by omega)
    (le_trans (by gcongr) hu.2) hp hc

def Distinct : Prop := ∀ᶠ n : ℕ in atTop, Even n →
  ∀ a : Fin 30, a.val.Coprime 30 → ∃ H, usable n H ∧
    ∑ m ∈ products (length n) H, (powerGap (samples n a) m)^2 < 2 * ((primeSteps H).card:ℝ)

theorem from_distinct [HeckeShadow.HeckeDeligneData] [HeckeShadow.PrimeResidueLowerData] [HeckeShadow.HeckeUniformShadowData] (h : Distinct) : ∃ N : ℕ, ∀ n ≥ N, Even n → GoalAt n := by
  apply eventually_atTop.mp
  filter_upwards [failure_windows,h] with n hf hs
  intro he
  by_contra hn
  obtain ⟨a,ha,hb⟩ := hf he hn
  obtain ⟨H,hu,ht⟩ := hs he a ha
  rw [distinct_sum _ hu.1] at ht
  apply ht.not_ge
  calc
    _ = ∑ _d ∈ primeSteps H, (2:ℝ) := by simp [mul_comm]
    _ ≤ _ := sum_le_sum fun d hd => hb H hu d (mem_filter.mp hd).1

end HeckeShadow.Pole
end
end
-- === Section: PoleModel ===
section
/- A sharp obstruction for arguments using only integer heights. The
comparison sequence has numerator 2 at every prime. It is not a modular form. -/
noncomputable section
namespace HeckeShadow.Pole
open Finset Filter Jacobi

def flat (p : ℕ) := 1 / (p:ℝ)^(11/2:ℝ)

theorem flat_data [HeckeShadow.HeckeDeligneData] {n : ℕ} {a : Fin 30} (ha : a.val.Coprime 30) :
    Data flat (samples n a) := by
  have hn (p : ℕ) (hp : p ∈ samples n a) : 1 ≤ (p:ℝ) :=
    by exact_mod_cast ((sample_proper ha).1 _ hp).pos
  constructor
  · intro p hp
    rw [flat,abs_of_nonneg (by positivity)]
    exact div_le_self (by norm_num) (Real.one_le_rpow (hn p hp) (by norm_num))
  intro p hp
  have := hn p hp
  refine ⟨2,by norm_num,?_⟩
  rw [flat,abs_of_nonneg (by positivity)]
  norm_num
  field_simp

theorem even_recurrence (m : ℕ) (x : ℝ) :
    EvenKernel.wave (m+1) x + EvenKernel.wave m x =
      2 * Real.cos ((2*m+1)*x) * Real.cos x := by
  unfold EvenKernel.wave
  push_cast
  rw [show 2*((m:ℝ)+1)*x = (2*m+1)*x+x by ring,
    show 2*(m:ℝ)*x = (2*m+1)*x-x by ring,Real.cos_add,Real.cos_sub]
  ring

theorem near_zero_phase (m : ℕ) (x : ℝ) :
    |EvenKernel.wave m x - (-1:ℝ)^m| ≤ 2*m*|Real.cos x| := by
  induction m with
  | zero => simp [EvenKernel.wave]
  | succ m ih =>
    have h : |EvenKernel.wave (m+1) x + EvenKernel.wave m x| ≤ 2*|Real.cos x| := by
      rw [even_recurrence,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num)
        (Real.abs_cos_le_one _)) (abs_nonneg _)
    rw [pow_succ,Nat.cast_succ,show EvenKernel.wave (m+1) x - (-1:ℝ)^m * (-1) =
      (EvenKernel.wave (m+1) x + EvenKernel.wave m x) -
      (EvenKernel.wave m x - (-1:ℝ)^m) by ring]
    refine (abs_sub _ _).trans ?_
    linarith only [h,ih]

theorem flat_signal [HeckeShadow.HeckeDeligneData] {n m : ℕ} {a : Fin 30} (ha : a.val.Coprime 30)
    (hs : 0 < (samples n a).card) (hm : 8*(m:ℝ) ≤ ((n:ℝ)/3)^(11/2:ℝ)) :
    3/4 ≤ |signal flat (samples n a) m| := by
  let S := samples n a
  have hb (p : ℕ) (hp : p ∈ S) :
      |EvenKernel.wave m (phase flat p) - (-1:ℝ)^m| ≤ 1/4 := by
    have h := (flat_data ha).bound p hp
    have hx : Real.cos (phase flat p) = flat p := Real.cos_arccos (abs_le.mp h).1 (abs_le.mp h).2
    obtain ⟨hl,_,hp',_,_⟩ := sample_info ha hp
    have hh : (n:ℝ)/3 ≤ p := (div_le_iff₀ (by norm_num)).mpr
      (by exact_mod_cast (show n ≤ p*3 by omega))
    have := hp'.pos
    refine (near_zero_phase m _).trans ?_
    rw [hx,flat,abs_of_nonneg (by positivity),← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [hm,Real.rpow_le_rpow (by positivity) hh (by norm_num : (0:ℝ) ≤ 11/2)]
  have hN : 0 < (S.card:ℝ) := by exact_mod_cast hs
  have hc : |signal flat S m - (-1:ℝ)^m| ≤ 1/4 := by
    rw [signal,raw,div_sub' hN.ne',abs_div,abs_of_pos hN,div_le_iff₀ hN]
    have h := (abs_sum_le_sum_abs (fun p => EvenKernel.wave m (phase flat p) - (-1:ℝ)^m) S).trans
      (sum_le_sum hb)
    rw [sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at h
    simpa [mul_comm] using h
  have h := (abs_abs_sub_abs_le _ _).trans hc
  rw [abs_pow,abs_neg,abs_one,one_pow,abs_le] at h
  exact show 3/4 ≤ |signal flat S m| by linarith only [h.1]

theorem flat_mass [HeckeShadow.HeckeDeligneData] {n M d : ℕ} {a : Fin 30} (ha : a.val.Coprime 30)
    (hs : 0 < (samples n a).card) (hm : 5 ≤ M)
    (hd : 32*(d:ℝ) ≤ ((n:ℝ)/3)^(11/2:ℝ)) :
    9/4 ≤ bandMass flat (samples n a) M d := by
  calc
    (9:ℝ)/4 = ∑ _k ∈ Ico 1 5, (3/4:ℝ)^2 := by rw [sum_const,Nat.card_Ico]; norm_num
    _ ≤ ∑ k ∈ Ico 1 5, (signal flat (samples n a) (k*d))^2 := by
      refine sum_le_sum fun k hk => ?_
      have hl : (k:ℝ) ≤ 4 := by
        have := (mem_Ico.mp hk).2
        exact_mod_cast (show k ≤ 4 by omega)
      apply sq_le_sq.mpr
      rw [abs_of_pos (by norm_num : (0:ℝ)<3/4)]
      apply flat_signal ha hs
      rw [Nat.cast_mul]
      linarith only [hd,mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α:=ℝ) d)]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right hm)
      (fun _ _ _ => sq_nonneg _)

theorem flat_short [HeckeShadow.HeckeDeligneData] {n M H : ℕ} {a : Fin 30} (ha : a.val.Coprime 30)
    (hs : 0 < (samples n a).card) (hm : 5 ≤ M) (hh : 0 < H)
    (h : 64*(H:ℝ) ≤ ((n:ℝ)/3)^(11/2:ℝ)) :
    9/4 ≤ bandMean flat (samples n a) M H := by
  rw [bandMean,le_div_iff₀ (by positivity)]
  calc
    _ = ∑ _d ∈ Ioc H (2*H), (9/4:ℝ) := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,show 2*H-H=H by omega,mul_comm]
    _ ≤ _ := by
      refine sum_le_sum fun d hd => flat_mass ha hs hm ?_
      have hu : (d:ℝ) ≤ 2*H := by exact_mod_cast (mem_Ioc.mp hd).2
      linarith

theorem model_separation [HeckeShadow.HeckeDeligneData] [HeckeShadow.PrimeResidueLowerData] : ∀ᶠ n : ℕ in atTop, ∀ a : Fin 30, a.val.Coprime 30 →
    bandMean flat (samples n a) (length n) (n^6) ≤ 1/(n:ℝ)^(1/5400:ℝ) ∧
    usable n (length n) ∧
    ∀ H, usable n H → ∀ d ≤ 2*H, 9/4 ≤ bandMass flat (samples n a) (length n) d := by
  have ht : (0:ℝ) < 1/5400 := by norm_num
  filter_upwards [data_long ht le_rfl,scale_eventually ht le_rfl,usable_self,
    usable_small,length_ok,sample_degree,eventually_ge_atTop 576] with n hl hs hw hu hm hn hN
  intro a ha
  refine ⟨hl a ha flat (flat_data ha) _ _ hs.2.2.2.2 (by norm_num),hw,?_⟩
  intro H hh d hd
  have h₁ : 5 ≤ length n := by
    have := hm.1
    unfold length at this ⊢
    omega
  apply flat_mass ha ((Nat.zero_le _).trans_lt (hn a ha)) h₁
  have hl' : (d:ℝ) ≤ 2*H := by exact_mod_cast hd
  have hy : 576 ≤ (n:ℝ) := by exact_mod_cast hN
  have ht' : (H:ℝ) < n := lt_of_le_of_lt
    (by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) H) (hu H hh)
  have he : ((n:ℝ)/3)^2 ≤ ((n:ℝ)/3)^(11/2:ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  linarith only [ht',hl',he,mul_le_mul_of_nonneg_right hy (Nat.cast_nonneg (α:=ℝ) n)]

end HeckeShadow.Pole
end
end

end GoldbachCircleToolkit.HeckePoleLong
