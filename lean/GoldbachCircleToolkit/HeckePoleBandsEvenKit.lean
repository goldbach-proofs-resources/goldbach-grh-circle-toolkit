/-
Pure-Mathlib band-discrepancy, even-kernel tensor energy, and mid-curve packing toolkit
for normalized Hecke trace sums.

Attribution: adapted from the contributor's own closed upstream PR
`CGandGameEngineLearner/goldbach-proofs#11346` (`Conjectures/Goldbach/PoleLong/`, Apache-2.0).
Full provenance lives in `docs/attribution.d/HeckePoleBandsEvenKit.md`.
-/

import Mathlib
import GoldbachCircleToolkit.HeckePoleBaseKit

set_option linter.concreteInstances false

namespace GoldbachCircleToolkit.HeckePoleLong
-- === Section: Bands ===
section
/- Keep the interval discrepancy inside TH-8004. The same U controls
both the power moments and every possible interval in label space. -/
noncomputable section
namespace HeckeShadow
open Finset Filter HeckeSparseMoments
open scoped Classical

def band (F : Finset ℕ) (J : Set ℝ) := F.filter fun p => value p ∈ J

/-- There is no restriction on the distribution of the other primes. -/
def BandsAt (n : ℕ) (F : Finset ℕ) : Prop :=
  ∃ J : Fin (deg n + 1) → Set ℝ,
    (∀ i, (J i).OrdConnected) ∧
    (∀ i, (n:ℝ)^(1/2:ℝ) ≤ (band F (J i)).card) ∧
    ∀ i j, i ≠ j → ∀ x ∈ J i, ∀ y ∈ J j, 8 / cutoff n ≤ |x - y|

def Bands : Prop :=
  ∀ᶠ n : ℕ in atTop, Even n → ∀ a : Fin 30,
    (cls (central n) a).Nonempty → BandsAt n (cls (central n) a)

def sign (U : Finset ℕ) (p : ℕ) : ℝ := 2 * (if p ∈ U then (1:ℝ) else 0) - 1

def Balanced (n : ℕ) (C : ℝ) (U F : Finset ℕ) : Prop :=
  (∀ J : Set ℝ, J.OrdConnected →
    |2 * ((band F J ∩ U).card : ℝ) - (band F J).card| ≤ budget n C) ∧
  ∀ j : Fin (deg n+1), |∑ p ∈ F, sign U p * basis (deg n) value p j| ≤ errorSize n C

/-- Explicit uniform marked-interval balanced-colouring interface (TH-8004). -/
class HeckeUniformShadowData : Prop where
  both_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, Even n →
      ∃ U ⊆ central n, (∀ p ∈ U, n - p ∉ U) ∧
        ∀ a : Fin 30, Balanced n C U (cls (central n) a)

private theorem both_bounds [HeckeShadow.HeckeUniformShadowData] :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, Even n →
      ∃ U ⊆ central n, (∀ p ∈ U, n - p ∉ U) ∧
        ∀ a : Fin 30, Balanced n C U (cls (central n) a) :=
  HeckeUniformShadowData.both_bounds

theorem clean_band [HeckeShadow.HeckeDeligneData] {n : ℕ} (hn : 4032 ≤ n) (ht : 4 ≤ cutoff n)
    {F : Finset ℕ} (hf : F ⊆ central n) (hb : BandsAt n F)
    (R : Multiset ℂ) (hR : R.card ≤ deg n) :
    ∃ J : Set ℝ, J.OrdConnected ∧ (n:ℝ)^(1/2:ℝ) ≤ (band F J).card ∧
      ∀ p ∈ band F J, separated value (2 / cutoff n) R p := by
  obtain ⟨J,hJ,hsize,hgap⟩ := hb
  by_contra bad
  have hit (i : Fin (deg n + 1)) :
      ∃ z ∈ R, ∃ x ∈ J i, |x - z.re| < 4 / cutoff n := by
    by_contra h
    apply bad
    refine ⟨J i,hJ i,hsize i,?_⟩
    intro p hp z hz
    by_contra! hh
    obtain ⟨hpf,hpj⟩ := mem_filter.mp hp
    exact h ⟨z,hz,value p,hpj,interval_transfer hn (hf hpf) ht z hh⟩
  choose z hz x hx hclose using hit
  have hinj : Function.Injective z := by
    intro i j he
    by_contra hij
    have h₁ := abs_lt.mp (hclose i)
    rw [he] at h₁
    have h₂ := abs_lt.mp (hclose j)
    apply (not_lt_of_ge (hgap i j hij (x i) (hx i) (x j) (hx j)))
    rw [show 8 / cutoff n = 4 / cutoff n + 4 / cutoff n by ring]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hcard : (univ : Finset (Fin (deg n+1))).card ≤ R.toFinset.card :=
    card_le_card_of_injOn z (fun i _ => Multiset.mem_toFinset.mpr (hz i)) hinj.injOn
  have h := hcard.trans ((Multiset.toFinset_card_le R).trans hR)
  simp at h

/-- A clean interval may depend on all the roots, but U is fixed in advance. -/
def CleanAt (n : ℕ) (F : Finset ℕ) : Prop :=
  ∀ R : Multiset ℂ, R.card ≤ deg n →
    ∃ J : Set ℝ, J.OrdConnected ∧ (n:ℝ)^(1/2:ℝ) ≤ (band F J).card ∧
      ∀ p ∈ band F J, separated value (2 / cutoff n) R p

def outside (n : ℕ) (F : Finset ℕ) (Y : Finset ℝ) : Finset ℕ :=
  F.filter fun p => ∀ y ∈ Y, 4 / cutoff n ≤ |value p - y|

def Escapes (n : ℕ) (F : Finset ℕ) : Prop :=
  ∀ Y : Finset ℝ, Y.card ≤ deg n →
    ((deg n:ℝ)+1) * (n:ℝ)^(1/2:ℝ) ≤ (outside n F Y).card

/-- Sort by the number of centres to the left. On the complement of the
open windows, each fibre is an interval, including at both endpoints. -/
private theorem outside_interval (Y : Finset ℝ) (r : ℝ) (k : ℕ) :
    Set.OrdConnected {x : ℝ | (∀ y ∈ Y, r ≤ |x - y|) ∧ (Y.filter (· ≤ x)).card = k} := by
  let L (x : ℝ) := Y.filter (· ≤ x)
  have monoL : Monotone L := by
    intro a b hab y hy
    obtain ⟨hy,hya⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hy,le_trans hya hab⟩
  constructor
  rintro a ⟨ha,hka⟩ b ⟨hb,hkb⟩ x ⟨hax,hxb⟩
  have eq : L a = L b := eq_of_subset_of_card_le (monoL (hax.trans hxb)) (by
    unfold L
    rw [hka,hkb])
  constructor
  · intro y hy
    by_cases h : y ≤ b
    · have hyb : y ∈ L b := mem_filter.mpr ⟨hy,h⟩
      rw [← eq] at hyb
      have hya := (mem_filter.mp hyb).2
      have hh := ha y hy
      rw [abs_of_nonneg (sub_nonneg.mpr hya)] at hh
      exact hh.trans ((sub_le_sub_right hax y).trans (le_abs_self _))
    · have hby := (not_le.mp h).le
      have hh := hb y hy
      rw [abs_of_nonpos (sub_nonpos.mpr hby)] at hh
      rw [abs_of_nonpos (sub_nonpos.mpr (hxb.trans hby))]
      linarith
  · change (L x).card = k
    exact le_antisymm ((card_le_card (monoL hxb)).trans (le_of_eq hkb))
      ((ge_of_eq hka).trans (card_le_card (monoL hax)))

theorem clean_of_escapes [HeckeShadow.HeckeDeligneData] {n : ℕ} (hn : 4032 ≤ n) (ht : 4 ≤ cutoff n)
    {F : Finset ℕ} (hf : F ⊆ central n) (h : Escapes n F) : CleanAt n F := by
  intro R hR
  let Y := R.toFinset.image Complex.re
  have hy : Y.card ≤ deg n := card_image_le.trans ((Multiset.toFinset_card_le R).trans hR)
  let rank (p : ℕ) := (Y.filter (· ≤ value p)).card
  have maps (p : ℕ) (_ : p ∈ outside n F Y) : rank p ∈ range (deg n + 1) :=
    mem_range.mpr (Nat.lt_succ_of_le ((card_filter_le _ _).trans hy))
  have count : (range (deg n + 1)).card • ((n:ℝ)^(1/2:ℝ)) ≤
      ∑ _p ∈ outside n F Y, (1:ℝ) := by
    simpa [nsmul_eq_mul] using h Y hy
  obtain ⟨k,_,hk⟩ := exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum maps
    (nonempty_range_iff.mpr (Nat.succ_ne_zero _)) count
  let J := {x : ℝ | (∀ y ∈ Y, 4 / cutoff n ≤ |x - y|) ∧ (Y.filter (· ≤ x)).card = k}
  refine ⟨J, outside_interval Y _ k, ?_, ?_⟩
  · have eq : band F J = (outside n F Y).filter (fun p => rank p = k) := by
      ext p
      simp only [band, outside, mem_filter, J, Set.mem_ofPred_eq, rank, and_assoc]
    rw [eq]
    simpa using hk
  · intro p hp z hz
    simp only [band, mem_filter] at hp
    obtain ⟨hpf,hpj⟩ := hp
    by_contra! near
    exact (not_lt_of_ge (hpj.1 z.re (mem_image.mpr ⟨z,Multiset.mem_toFinset.mpr hz,rfl⟩)))
      (interval_transfer hn (hf hpf) ht z near)

theorem repair_clean {n : ℕ} {C : ℝ} (hC : 0 < C)
    (hn : 4032 ≤ n) (ht : 4 ≤ cutoff n)
    (he₁ : budget n C ≤ (n:ℝ)^(1/2:ℝ)/4)
    (he₂ : ((deg n:ℝ)+1) * errorSize n C * (cutoff n)^(deg n) ≤ (n:ℝ)^(1/2:ℝ)/4)
    {F U : Finset ℕ} (hf : F ⊆ central n) (hb : F.Nonempty → CleanAt n F)
    (hw : Balanced n C U F) :
    ∃ h : ℕ → ℝ, (∀ p, 0 ≤ h p ∧ h p ≤ 3) ∧ (∀ p, p ∉ U → h p = 0) ∧
      ∀ j : Fin (deg n+1), (∑ p ∈ F, h p * basis (deg n) value p j) =
        ∑ p ∈ F, basis (deg n) value p j := by
  rcases F.eq_empty_or_nonempty with hF|hF
  · exact ⟨fun _ => 0, by simp [hF]⟩
  have ht0 : 0 < cutoff n := by linarith
  have he : 0 ≤ errorSize n C := by
    unfold errorSize budget
    have := Real.log_natCast_nonneg n
    positivity
  apply repair F U (basis (deg n) value) (errorSize n C) hw.2
  apply spread_of_mass F U value (errorSize n C) (2/cutoff n) he (by positivity)
    ((div_le_iff₀ ht0).mpr (by linarith))
  intro R hR
  obtain ⟨J,hJ,hsize,hgood⟩ := hb hF R hR
  let T := band F J ∩ U
  let S := (F ∩ U).filter (separated value (2 / cutoff n) R)
  have hts : T ⊆ S := by
    intro p hp
    obtain ⟨hpj,hpu⟩ := mem_inter.mp hp
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨(mem_filter.mp hpj).1,hpu⟩,hgood p hpj⟩
  have hs : (n:ℝ)^(1/2:ℝ)/4 ≤ ∑ p ∈ S, Real.log p := by
    calc
      _ ≤ (T.card:ℝ) := by
        unfold T
        linarith [(abs_le.mp (hw.1 J hJ)).1, show 0 ≤ (n:ℝ)^(1/2:ℝ) by positivity]
      _ ≤ (S.card:ℝ) := by exact_mod_cast card_le_card hts
      _ = ∑ _p ∈ S, (1:ℝ) := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro p hp
        have hpc := hf (mem_inter.mp (mem_filter.mp hp).1).1
        have hi := (mem_Icc.mp (mem_filter.mp hpc).1).1
        have h3 : (3:ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
        exact (Real.le_log_iff_exp_le (by linarith)).mpr (Real.exp_one_lt_three.le.trans h3)
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  push_cast
  calc
    _ = ((deg n + 1:ℝ) * errorSize n C * (cutoff n)^(deg n)) * 2^(deg n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (he₂.trans hs) (by positivity)

theorem goal_of_clean [HeckeShadow.HeckeUniformShadowData] : ∀ᶠ n : ℕ in atTop, Even n →
    (∀ a : Fin 30, (cls (central n) a).Nonempty → CleanAt n (cls (central n) a)) →
    GoalAt n := by
  obtain ⟨C,hC,hbal⟩ := both_bounds
  filter_upwards [hbal,eventual_budget C hC] with n hboth hb
  intro heven hclean
  obtain ⟨hn,ht,he₁,he₂⟩ := hb
  obtain ⟨U,hu,hr,hw⟩ := hboth heven
  choose h hh hs he using fun a => repair_clean hC hn ht he₁ he₂
    (F := cls (central n) a) (filter_subset _ _) (hclean a) (hw a)
  let tag := fun p : ℕ => (⟨p % 30, Nat.mod_lt _ (by decide)⟩ : Fin 30)
  refine ⟨fun p => h (tag p) p, fun p => hh _ _, fun p hp => hs _ _ (mt (@hu p) hp), ?_, ?_⟩
  · intro p _
    by_cases hp : p ∈ U
    · exact mul_eq_zero_of_right _ (hs _ _ (hr p hp))
    · exact mul_eq_zero_of_left (hs _ _ hp) _
  · intro a k hk
    have eq := he a ⟨k, Nat.lt_succ_of_le hk⟩
    simp only [basis, ← mul_assoc] at eq
    refine Eq.trans (sum_congr rfl ?_) eq
    intro p hp
    have ht : tag p = a := Fin.ext (mem_filter.mp hp).2
    simp only [ht]

theorem from_bands [HeckeShadow.HeckeDeligneData] [HeckeShadow.HeckeUniformShadowData] (h : Bands) : ∃ N : ℕ, ∀ n ≥ N, Even n → GoalAt n := by
  apply eventually_atTop.mp
  filter_upwards [h,goal_of_clean,eventual_budget 1 one_pos] with n hb hg ht
  intro he
  exact hg he fun a ha => clean_band ht.1 ht.2.1 (filter_subset _ _) (hb he a ha)

/-- An unconditional necessary condition for a failure of the shadow problem. -/
theorem failure_cover [HeckeShadow.HeckeDeligneData] [HeckeShadow.HeckeUniformShadowData] : ∀ᶠ n : ℕ in atTop, Even n → ¬ GoalAt n →
    ∃ a : Fin 30, (cls (central n) a).Nonempty ∧
      ∃ Y : Finset ℝ, Y.card ≤ deg n ∧
        ((outside n (cls (central n) a) Y).card:ℝ) <
          ((deg n:ℝ)+1) * (n:ℝ)^(1/2:ℝ) := by
  filter_upwards [goal_of_clean,eventual_budget 1 one_pos] with n hg ht
  intro he hfail
  by_contra! hall
  exact hfail (hg he fun a ha => clean_of_escapes ht.1 ht.2.1 (filter_subset _ _) (hall a ha))

/-- Ordered pairs in the whole central interval, including the diagonal.
No congruence or additive constraint on p,q is imposed. -/
def closePairs (n : ℕ) : ℝ :=
  ∑ p ∈ central n,
    (((central n).filter fun q => |value q - value p| < 8 / cutoff n).card:ℝ)

theorem covered_square (n : ℕ) (F : Finset ℕ) (hf : F ⊆ central n) (Y : Finset ℝ) :
    ((F \ outside n F Y).card:ℝ)^2 ≤ Y.card * closePairs n := by
  let A := F \ outside n F Y
  have ha : A ⊆ central n := (sdiff_subset).trans hf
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
  have he : ∑ p ∈ A, m (f p) ≤ closePairs n := by
    unfold closePairs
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

theorem outside_small : ∀ᶠ n : ℕ in atTop,
    128 * (((deg n:ℝ)+1) * (n:ℝ)^(1/2:ℝ)) * Real.log n ≤ n := by
  have small := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ) < 1/2)).bound
    (by norm_num : (0:ℝ) < 1/384)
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
  change ‖Real.log n ^ (2:ℝ)‖ ≤ 1/384 * ‖(n:ℝ)^(1/2:ℝ)‖ at h
  rw [Real.rpow_two, ← Real.sqrt_eq_rpow, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at h
  rw [← Real.sqrt_eq_rpow]
  calc
    _ ≤ 128 * (3 * Real.log n * Real.sqrt n) * Real.log n := by
      have := Real.log_natCast_nonneg n
      gcongr
    _ = 384 * ((Real.log n)^2 * Real.sqrt n) := by ring
    _ ≤ _ := by
      linarith [mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg (n:ℝ)),
        Real.sq_sqrt (Nat.cast_nonneg n)]

theorem failure_pairs [HeckeShadow.HeckeDeligneData] [HeckeShadow.PrimeResidueLowerData] [HeckeShadow.HeckeUniformShadowData] : ∀ᶠ n : ℕ in atTop, Even n → ¬ GoalAt n →
    (n:ℝ)^2 ≤ 16384 * deg n * (Real.log n)^2 * closePairs n := by
  filter_upwards [failure_cover, central_lower, outside_small] with n hfail hl hsmall
  intro he hn
  obtain ⟨a,ha,Y,hy,ho⟩ := hfail he hn
  let F := cls (central n) a
  have h₁ : (n:ℝ) ≤ 64 * F.card * Real.log n := (hl a ha).2
  have h₂ : ((F \ outside n F Y).card:ℝ) + (outside n F Y).card = F.card := by
    exact_mod_cast card_sdiff_add_card_eq_card (show outside n F Y ⊆ F from filter_subset _ _)
  have hlog := Real.log_natCast_nonneg n
  have h₃ : (n:ℝ) ≤ 128 * (F \ outside n F Y).card * Real.log n := by
    change ((outside n F Y).card:ℝ) < _ at ho
    linarith [mul_le_mul_of_nonneg_right ho.le hlog, congrArg (· * Real.log n) h₂]
  have hp : 0 ≤ closePairs n := sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  calc
    (n:ℝ)^2 ≤ (128 * ((F \ outside n F Y).card:ℝ) * Real.log n)^2 := by gcongr
    _ = 16384 * (Real.log n)^2 * ((F \ outside n F Y).card:ℝ)^2 := by ring
    _ ≤ 16384 * (Real.log n)^2 * ((deg n:ℝ) * closePairs n) :=
      mul_le_mul_of_nonneg_left ((covered_square n F (filter_subset _ _) Y).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hy) hp)) (by positivity)
    _ = _ := by ring

def PairSaving : Prop := ∀ᶠ n : ℕ in atTop, Even n →
  16384 * deg n * (Real.log n)^2 * closePairs n < (n:ℝ)^2

theorem from_pairs [HeckeShadow.HeckeDeligneData] [HeckeShadow.PrimeResidueLowerData] [HeckeShadow.HeckeUniformShadowData] (h : PairSaving) : ∃ N : ℕ, ∀ n ≥ N, Even n → GoalAt n := by
  apply eventually_atTop.mp
  filter_upwards [h, failure_pairs] with n hs hf
  intro he
  exact of_not_not fun hn => (not_lt_of_ge (hf he hn)) (hs he)

end HeckeShadow

theorem HeckeShadow.frozen_of_bands [HeckeShadow.HeckeDeligneData] [HeckeShadow.HeckeUniformShadowData] (h : HeckeShadow.Bands) : (by
  classical
  exact
    let tau : ℕ → ℤ := fun n => ((Polynomial.X : Polynomial ℤ) *
      (∏ j ∈ Finset.Icc 1 n, (1 - (Polynomial.X : Polynomial ℤ)^j)^24)).coeff n
    let x := fun p : ℕ => (tau p : ℝ)/(2*(p:ℝ)^(11/2:ℝ))
    ∃ N₀ : ℕ, ∀ n ≥ N₀, Even n →
      let P := (Finset.Icc ((n+2)/3) ((2*n)/3)).filter Nat.Prime
      let d := ⌊(Real.log n)^(1/8:ℝ)⌋₊
      ∃ h : ℕ → ℝ, (∀ p, 0 ≤ h p ∧ h p ≤ 3) ∧ (∀ p, p ∉ P → h p = 0) ∧
        (∀ p ∈ P, h p * h (n-p) = 0) ∧
        ∀ a : Fin 30, ∀ k : ℕ, k ≤ 2*d →
          let F := P.filter (fun p => p % 30 = a.val)
          (∑ p ∈ F, h p * Real.log p * (x p)^k) = ∑ p ∈ F, Real.log p * (x p)^k) := by
  exact HeckeShadow.from_bands h

theorem HeckeShadow.frozen_of_pairs [HeckeShadow.HeckeDeligneData] [HeckeShadow.PrimeResidueLowerData] [HeckeShadow.HeckeUniformShadowData] (h : HeckeShadow.PairSaving) : (by
  classical
  exact
    let tau : ℕ → ℤ := fun n => ((Polynomial.X : Polynomial ℤ) *
      (∏ j ∈ Finset.Icc 1 n, (1 - (Polynomial.X : Polynomial ℤ)^j)^24)).coeff n
    let x := fun p : ℕ => (tau p : ℝ)/(2*(p:ℝ)^(11/2:ℝ))
    ∃ N₀ : ℕ, ∀ n ≥ N₀, Even n →
      let P := (Finset.Icc ((n+2)/3) ((2*n)/3)).filter Nat.Prime
      let d := ⌊(Real.log n)^(1/8:ℝ)⌋₊
      ∃ h : ℕ → ℝ, (∀ p, 0 ≤ h p ∧ h p ≤ 3) ∧ (∀ p, p ∉ P → h p = 0) ∧
        (∀ p ∈ P, h p * h (n-p) = 0) ∧
        ∀ a : Fin 30, ∀ k : ℕ, k ≤ 2*d →
          let F := P.filter (fun p => p % 30 = a.val)
          (∑ p ∈ F, h p * Real.log p * (x p)^k) = ∑ p ∈ F, Real.log p * (x p)^k) := by
  exact HeckeShadow.from_pairs h
end
end
-- === Section: EvenCounts ===
section
/- Compare the population of one obstructed class with all central primes. -/
noncomputable section
namespace HeckeShadow.EvenKernel
open Filter Finset HeckeSparseMoments Chebyshev
open scoped Classical Topology

/-- Keep the main term from HeckeShadow.central_lower with a smaller log error. -/
theorem class_lower [HeckeShadow.PrimeResidueLowerData] : ∀ᶠ n : ℕ in atTop, ∀ a : Fin 30,
    (cls (central n) a).Nonempty →
    (n:ℝ) ≤ 27 * (cls (central n) a).card * Real.log n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp PrimeResidueLowerData.mod30
  have small := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).bound
    (by norm_num : (0:ℝ) < 1/2048)
  filter_upwards [eventually_ge_atTop (3*N+4032),
    tendsto_natCast_atTop_atTop.eventually small] with n hn hl
  intro a ha
  obtain ⟨p,hp⟩ := ha
  obtain ⟨hpa,he⟩ := mem_filter.mp hp
  obtain ⟨hi,hpr⟩ := mem_filter.mp hpa
  have ht := (mem_Icc.mp hi).1
  have hc : a.val.Coprime 30 := by
    have hcp := (hpr.coprime_iff_not_dvd.mpr (show ¬ p ∣ 30 from
      fun h => by have := Nat.le_of_dvd (by decide : 0 < 30) h; omega)).symm
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec, he] at hcp
    exact hcp
  have h1 := (abs_le.mp (hN (2*n/3) (by omega) a hc)).1
  have h2 := (abs_le.mp (hN (n/3) (by omega) a hc)).2
  have h3 : 2*(n:ℝ) ≤ 3*((2*n/3:ℕ):ℝ)+2 := by
    exact_mod_cast (show 2*n ≤ 3*(2*n/3)+2 by omega)
  have h4 : 3*((n/3:ℕ):ℝ) ≤ (n:ℝ) := by exact_mod_cast (show 3*(n/3) ≤ n by omega)
  have hn' : (4032:ℝ) ≤ n := by exact_mod_cast (show 4032 ≤ n by omega)
  have hlp : 0 < Real.log n := Real.log_pos (by linarith)
  change ‖Real.log n‖ ≤ 1/2048 * ‖(n:ℝ)^(1/2:ℝ)‖ at hl
  rw [← Real.sqrt_eq_rpow, Real.norm_eq_abs, abs_of_pos hlp,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at hl
  have h5 : Real.sqrt n * Real.log n ≤ (n:ℝ)/2048 := by
    nlinarith [mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg (n:ℝ)),
      Real.sq_sqrt (Nat.cast_nonneg n)]
  have h6 := Chebyshev.psi_sub_theta_le (show (1:ℝ) ≤ n by linarith)
  linarith [residue_mass n a]

theorem central_upper : ∀ᶠ n : ℕ in atTop,
    (central n).card * Real.log n ≤ 2/5 * (n:ℝ) := by
  have ht := tendsto_theta_div_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((ht.eventually (lt_mem_nhds (show (99:ℝ)/100 < 1 by norm_num))).and
      (ht.eventually (gt_mem_nhds (show (1:ℝ) < 101/100 by norm_num))))
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop (10*N+4032),
    hl.eventually (eventually_ge_atTop (100*Real.log 3))] with n hn hlog
  change 100*Real.log 3 ≤ Real.log n at hlog
  let a := 3*n/10
  let b := 2*n/3
  have ha : 0 < (a:ℝ) := by exact_mod_cast (show 0 < a by unfold a; omega)
  have hb : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by unfold b; omega)
  have h₁ := (lt_div_iff₀ ha).mp (hN a (by unfold a; omega)).1
  have h₂ := (div_lt_iff₀ hb).mp (hN b (by unfold b; omega)).2
  have hu : theta b - theta a ≤ 38/100 * (n:ℝ) := by
    have hn' : (4032:ℝ) ≤ n := by exact_mod_cast (show 4032 ≤ n by omega)
    have h₃ : 3*(n:ℝ) ≤ 10*a + 9 := by exact_mod_cast (show 3*n ≤ 10*a + 9 by unfold a; omega)
    have h₄ : 3*(b:ℝ) ≤ 2*n := by exact_mod_cast (show 3*b ≤ 2*n by unfold b; omega)
    linarith
  have hs : (central n) ⊆ b.primesLE \ a.primesLE := by
    intro p hp
    obtain ⟨hi,hp⟩ := mem_filter.mp hp
    obtain ⟨hp₁,hp₂⟩ := mem_Icc.mp hi
    exact mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hp₂,hp⟩,fun h => by
      have := (Nat.mem_primesLE.mp h).1
      unfold a at this
      omega⟩
  have hw : ∑ p ∈ central n, Real.log p ≤ theta b - theta a := by
    have hsub : a.primesLE ⊆ b.primesLE := Nat.primesLE_mono (by unfold a b; omega)
    rw [theta_eq_sum_primesLE, theta_eq_sum_primesLE, Nat.floor_natCast, Nat.floor_natCast,
      ← sum_sdiff hsub, add_sub_cancel_right]
    exact sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => Real.log_natCast_nonneg _
  have ht' : ∑ _p ∈ central n, (99/100*Real.log n) ≤ ∑ p ∈ central n, Real.log p := by
    refine sum_le_sum fun p hp => ?_
    obtain ⟨hi,hp⟩ := mem_filter.mp hp
    have := (mem_Icc.mp hi).1
    have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
    have hh := Real.log_le_log (show 0 < (n:ℝ) by exact_mod_cast (show 0 < n by omega))
      (show (n:ℝ) ≤ 3*p by exact_mod_cast (show n ≤ 3*p by omega))
    rw [Real.log_mul (by norm_num) hp'.ne'] at hh
    linarith
  rw [sum_const, nsmul_eq_mul] at ht'
  linarith only [ht'.trans (hw.trans hu), Nat.cast_nonneg (α:=ℝ) n]

theorem failure_ratio [HeckeShadow.HeckeDeligneData] [HeckeShadow.PrimeResidueLowerData] [HeckeShadow.HeckeUniformShadowData] : ∀ᶠ n : ℕ in atTop, Even n → ¬ GoalAt n →
    0 < (central n).card ∧ ((central n).card:ℝ)^2 ≤ 225 * deg n * closePairs n := by
  filter_upwards [failure_cover, class_lower, outside_small, central_upper,
    eventually_ge_atTop 2] with n hfail hl hsmall hu hn
  intro he hf
  obtain ⟨a,ha,Y,hy,ho⟩ := hfail he hf
  let F := cls (central n) a
  have h₁ : (n:ℝ) ≤ 27 * F.card * Real.log n := hl a ha
  have h₂ : ((F \ outside n F Y).card:ℝ) + (outside n F Y).card = F.card := by
    exact_mod_cast card_sdiff_add_card_eq_card (show outside n F Y ⊆ F from filter_subset _ _)
  have hlog := Real.log_pos (show (1:ℝ) < n by exact_mod_cast hn)
  have h₃ : ((central n).card:ℝ) ≤ 15 * (F \ outside n F Y).card := by
    apply le_of_mul_le_mul_right _ hlog
    change ((outside n F Y).card:ℝ) < _ at ho
    linarith [mul_le_mul_of_nonneg_right ho.le hlog.le, congrArg (· * Real.log n) h₂]
  have hp : 0 ≤ closePairs n := sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  refine ⟨card_pos.mpr (ha.mono (filter_subset _ _)), ?_⟩
  calc
    _ ≤ (15 * ((F \ outside n F Y).card:ℝ))^2 := pow_le_pow_left₀ (by positivity) h₃ 2
    _ = 225 * ((F \ outside n F Y).card:ℝ)^2 := by ring
    _ ≤ 225 * ((deg n:ℝ) * closePairs n) :=
      mul_le_mul_of_nonneg_left ((covered_square n F (filter_subset _ _) Y).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hy) hp)) (by norm_num)
    _ = _ := by ring

end HeckeShadow.EvenKernel
end
end
-- === Section: MidPacking ===
section
/- A set with many points has a popular forward difference among
T, 2T, ..., 4DT. Quantitative form for six successive differences. -/
namespace HeckeShadow.Mid
open Finset

def overlap (S : Finset ℕ) (h : ℕ) := S.filter fun x => x + h ∈ S

theorem pack {S : Finset ℕ} {D Y T : ℕ} (hd : 0 < D)
    (hT : 4*D*T ≤ Y) (hs : ∀ x ∈ S, 0 < x ∧ x ≤ Y)
    (ho : ∀ k ∈ Ioc 0 (4*D), 8*D^2 * (overlap S (k*T)).card ≤ Y) :
    D * S.card ≤ Y := by
  classical
  let B := (Ioc 0 (4*D)).biUnion fun k => overlap S (k*T)
  let U := S \ B
  have separated {a b i j : ℕ} (ha : a ∈ U) (hb : b ∈ U)
      (hi : i < 4*D) (hij : j < i) (he : a + i*T = b + j*T) : False := by
    have h : a + (i-j)*T = b := by
      rw [Nat.sub_mul]
      have := Nat.mul_le_mul_right T hij.le
      omega
    exact (mem_sdiff.mp ha).2 (mem_biUnion.mpr ⟨i-j,mem_Ioc.mpr ⟨by omega,by omega⟩,
      mem_filter.mpr ⟨(mem_sdiff.mp ha).1,h.symm ▸ (mem_sdiff.mp hb).1⟩⟩)
  have hu : (U ×ˢ range (4*D)).card ≤ (Ioc 0 (2*Y)).card := by
    apply card_le_card_of_injOn (fun z => z.1 + z.2*T)
    · rintro ⟨a,i⟩ h
      obtain ⟨ha,hi⟩ := mem_product.mp h
      have := hs a (mem_sdiff.mp ha).1
      have : i*T ≤ Y := (Nat.mul_le_mul_right T (mem_range.mp hi).le).trans hT
      exact mem_Ioc.mpr ⟨by dsimp; omega,by dsimp; omega⟩
    · rintro ⟨a,i⟩ ha ⟨b,j⟩ hb he
      obtain ⟨ha,hi⟩ := mem_product.mp ha
      obtain ⟨hb,hj⟩ := mem_product.mp hb
      change a + i*T = b + j*T at he
      rcases lt_trichotomy i j with h|h|h
      · exact (separated hb ha (mem_range.mp hj) h he.symm).elim
      · subst j
        exact Prod.ext (Nat.add_right_cancel he) rfl
      · exact (separated ha hb (mem_range.mp hi) h he).elim
  rw [card_product,card_range,Nat.card_Ioc,Nat.sub_zero] at hu
  have hb : 8*D^2 * B.card ≤ 4*D * Y := by
    refine (Nat.mul_le_mul_left _ card_biUnion_le).trans ?_
    rw [mul_sum]
    refine (sum_le_sum ho).trans_eq ?_
    rw [sum_const, Nat.card_Ioc, Nat.sub_zero, smul_eq_mul]
  have hb' : 2 * D * B.card ≤ Y := by
    apply le_of_mul_le_mul_left _ (show 0 < 4*D by positivity)
    convert hb using 1
    ring
  have h : S.card ≤ U.card + B.card :=
    (card_le_card (show S ⊆ U ∪ B from fun x hx => by
      by_cases hxB : x ∈ B
      · exact mem_union_right _ hxB
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,hxB⟩))).trans (card_union_le _ _)
  linarith [Nat.mul_le_mul_left D h]

end HeckeShadow.Mid
end

-- === Section: MidDifference ===
section
/- A quantitative integer obstruction. An n-th difference of the function
stays strictly between the error neighbourhoods of 0 and 1. -/
noncomputable section
namespace HeckeShadow.Mid
open Finset

def jet : ℕ → (ℝ → ℝ) → ℝ → ℝ → ℝ → ℝ → Prop
  | 0, f, a, b, l, u => ∀ x, a ≤ x → x ≤ b → l ≤ f x ∧ f x ≤ u
  | n+1, f, a, b, l, u => ∃ g : ℝ → ℝ,
      (∀ x, a ≤ x → x ≤ b → HasDerivAt f (g x) x) ∧ jet n g a b l u

theorem jet_step {n : ℕ} {f : ℝ → ℝ} {a b l u h : ℝ}
    (hf : jet (n+1) f a b l u) (hh : 0 < h) :
    jet n (fun x => f (x+h) - f x) a (b-h) (l*h) (u*h) := by
  induction n generalizing f with
  | zero =>
    obtain ⟨g,hg,hg'⟩ := hf
    intro x hx hy
    have hd (t : ℝ) (ht : t ∈ Set.Icc x (x+h)) := hg t (hx.trans ht.1)
      (ht.2.trans (by linarith))
    obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f g (by linarith : x < x+h)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => hd t (Set.Ioo_subset_Icc_self ht))
    have hm := hg' t (hx.trans ht.1.le) (ht.2.le.trans (by linarith))
    rw [add_sub_cancel_left,eq_div_iff hh.ne'] at he
    dsimp only
    rw [← he]
    exact ⟨mul_le_mul_of_nonneg_right hm.1 hh.le,mul_le_mul_of_nonneg_right hm.2 hh.le⟩
  | succ n ih =>
    obtain ⟨g,hg,hg'⟩ := hf
    refine ⟨_,?_,ih hg'⟩
    intro x hx hy
    exact ((hg (x+h) (by linarith) (by linarith)).comp_add_const x h).sub
      (hg x hx (by linarith))

def close (f : ℝ → ℝ) (e : ℝ) (x : ℕ) := ∃ z : ℤ, |f x - z| ≤ e

theorem sparse {n Y D K T : ℕ} {S : Finset ℕ} {f : ℝ → ℝ} {a b l u e : ℝ}
    (hd : 0 < D) (ht : 0 < T) (hK : (8*D)^(2^n) ≤ K) (htop : K*T ≤ Y)
    (hs : ∀ x ∈ S, 0 < x ∧ x ≤ Y ∧ a ≤ (x:ℝ) ∧ (x:ℝ) ≤ b ∧ close f e x)
    (hf : jet n f a b l u) (hl : 0 < l) (hu : 0 < u)
    (hlo : 2^n*e < l*(T:ℝ)^n) (hhi : u*((K:ℝ)*T)^n + 2^n*e < 1) :
    D * S.card ≤ Y := by
  induction n generalizing D S f b l u e with
  | zero =>
    simp only [pow_zero,one_mul,mul_one] at hlo hhi
    have hempty : S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨_,_,ha,hb,z,hz⟩ := hs x hx
      obtain ⟨h₁,h₂⟩ := hf x ha hb
      obtain ⟨h₃,h₄⟩ := abs_le.mp hz
      have hpos : 0 < z := by exact_mod_cast (show 0 < (z:ℝ) by linarith)
      have hlt : z < 1 := by exact_mod_cast (show (z:ℝ) < 1 by linarith)
      omega
    simp [hempty]
  | succ n ih =>
    have hdk : 4*D ≤ K :=
      (show 4*D ≤ 8*D by omega).trans ((Nat.le_pow (by positivity)).trans hK)
    apply pack hd ((Nat.mul_le_mul_right _ hdk).trans htop)
      (fun x hx => ⟨(hs x hx).1,(hs x hx).2.1⟩)
    intro k hk
    obtain ⟨hk₁,hk₂⟩ := mem_Ioc.mp hk
    let h : ℝ := ↑(k*T)
    have hh : 0 < h := by unfold h; positivity
    have h₁ : (T:ℝ) ≤ h := by unfold h; exact_mod_cast Nat.le_mul_of_pos_left T hk₁
    have h₂ : h ≤ (K:ℝ)*T := by unfold h; exact_mod_cast Nat.mul_le_mul_right T (hk₂.trans hdk)
    have hK' : (8*(8*D^2))^(2^n) ≤ K := by
      rw [show 8*(8*D^2) = (8*D)^2 by ring,← pow_mul,← pow_succ']
      exact hK
    refine ih (e:=2*e) (by positivity) hK' ?_ (jet_step hf hh)
      (by positivity) (by positivity) ?_ ?_
    · intro x hx
      obtain ⟨hx,hy⟩ := mem_filter.mp hx
      obtain ⟨hp,hxY,hxa,_,z,hz⟩ := hs x hx
      obtain ⟨_,_,_,hyb,w,hw⟩ := hs (x+k*T) hy
      rw [Nat.cast_add] at hyb hw
      refine ⟨hp,hxY,hxa,le_sub_iff_add_le.mpr hyb,w-z,?_⟩
      rw [Int.cast_sub]
      change |f (↑x + h) - f ↑x - (↑w - ↑z)| ≤ _
      rw [show f (↑x+h)-f ↑x-((w:ℝ)-z) = (f (↑x+h)-w)-(f ↑x-z) by ring]
      exact (abs_sub _ _).trans ((add_le_add hw hz).trans_eq (two_mul _).symm)
    · rw [pow_succ,pow_succ] at hlo
      linarith only [hlo,mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ l*(T:ℝ)^n)]
    · rw [pow_succ,pow_succ] at hhi
      linarith only [hhi,mul_le_mul_of_nonneg_left h₂
        (by positivity : 0 ≤ u*((K:ℝ)*T)^n)]

end HeckeShadow.Mid
end
end
-- === Section: MidCurve ===
section
/- The adaptive step size works even at the smallest nonzero integer height.
It is chosen once per centre, before extracting any differences. -/
noncomputable section
namespace HeckeShadow.Mid
open Finset

private theorem down {n : ℕ} {a b l u : ℝ} (ha : 0 < a) (c p : ℝ)
    (h : jet n (fun x => c*p*x^(p-1)) a b l u) :
    jet (n+1) (fun x => c*x^p) a b l u := by
  refine ⟨_,?_,h⟩
  intro x hx _
  rw [mul_assoc]
  exact (Real.hasDerivAt_rpow_const (Or.inl (ha.trans_le hx).ne')).const_mul c

theorem curve_jet {c Y : ℝ} (hc : 0 < c) (hy : 0 < Y) :
    jet 6 (fun x => c*x^(11/2:ℝ)) (Y/3) Y (c/√Y) (512*(c/√Y)) := by
  have ha : 0 < Y/3 := by positivity
  iterate 6 apply down ha
  intro x hx hx'
  have hp := ha.trans_le hx
  have hs := Real.sqrt_le_sqrt hx'
  have ht : √Y ≤ 2*√x := by
    rw [← Real.sqrt_sq (show 0 ≤ 2*√x by positivity),mul_pow,Real.sq_sqrt hp.le]
    exact Real.sqrt_le_sqrt (by linarith)
  norm_num
  rw [Real.rpow_neg hp.le, ← Real.sqrt_eq_rpow]
  constructor <;> field_simp <;> nlinarith [Real.sqrt_pos_of_pos hp]

private theorem step_size {Y K : ℕ} {l : ℝ} (hy : 0 < Y) (hk : 0 < K)
    (hl : 0 < l) (hmin : 1 ≤ l*(Y:ℝ)^6) (hmax : 4096*l*(K:ℝ)^6 ≤ 1) :
    ∃ T : ℕ, 0 < T ∧ K*T ≤ Y ∧ 1 < 262144*(K:ℝ)^6 * (l*(T:ℝ)^6) ∧
      4096*l*((K:ℝ)*T)^6 ≤ 1 := by
  classical
  let P := fun t : ℕ => 4096*l*((K:ℝ)*t)^6 ≤ 1
  let T := Nat.findGreatest P Y
  have h₁ : P 1 := by simpa [P] using hmax
  have ht : 1 ≤ T := Nat.le_findGreatest hy h₁
  have hh : P T := Nat.findGreatest_spec hy h₁
  have hs : K*T < Y := by
    by_contra! h
    have he : (Y:ℝ) ≤ (K:ℝ)*T := by exact_mod_cast h
    have hb := hmin.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (by positivity) he 6) hl.le)
    unfold P at hh
    linarith
  have hty : T+1 ≤ Y := (Nat.le_mul_of_pos_left T hk).trans_lt hs
  have he : ¬P (T+1) := Nat.findGreatest_is_greatest (Nat.lt_succ_self T) hty
  refine ⟨T,ht,hs.le,lt_of_lt_of_le (lt_of_not_ge he) ?_,hh⟩
  calc
    _ ≤ 4096*l*((K:ℝ)*(2*T))^6 := by
      have : ((T+1:ℕ):ℝ) ≤ 2*T := by exact_mod_cast (show T+1 ≤ 2*T by omega)
      gcongr
    _ = _ := by ring

def error (K : ℕ) : ℝ := 1/(2^26*(K:ℝ)^6)

theorem curve_sparse {Y D K : ℕ} {c : ℝ} {S : Finset ℕ}
    (hy : 0 < Y) (hd : 0 < D) (hk : (8*D)^64 ≤ K)
    (hsize : (8192*K^6)^2 ≤ Y) (hc : 0 < c) (hc' : c ≤ 2)
    (hmin : 1 ≤ c*(Y:ℝ)^(11/2:ℝ))
    (hs : ∀ x ∈ S, 0 < x ∧ x ≤ Y ∧ (Y:ℝ)/3 ≤ x ∧
      close (fun t => c*t^(11/2:ℝ)) (error K) x) :
    D*S.card ≤ Y := by
  have hy' : 0 < (Y:ℝ) := by positivity
  have hk' : 0 < K := lt_of_lt_of_le (by positivity) hk
  have hl : 0 < c/√(Y:ℝ) := by positivity
  have hm : 1 ≤ c/√(Y:ℝ)*(Y:ℝ)^6 := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    have he : (Y:ℝ)^(11/2:ℝ)*√Y = (Y:ℝ)^6 := by
      rw [Real.sqrt_eq_rpow,← Real.rpow_add hy']
      norm_num
    simpa only [mul_assoc,he] using mul_le_mul_of_nonneg_right hmin
      (Real.sqrt_nonneg (Y:ℝ))
  have hx : 4096*(c/√(Y:ℝ))*(K:ℝ)^6 ≤ 1 := by
    have h : 8192*(K:ℝ)^6 ≤ √Y := Real.le_sqrt_of_sq_le (by exact_mod_cast hsize)
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hc' (by positivity : 0 ≤ (K:ℝ)^6)]
  obtain ⟨T,ht,hty,h₁,h₂⟩ := step_size hy hk' hl hm hx
  refine sparse (n:=6) (e:=error K) hd ht hk hty (fun x hx => ?_) (curve_jet hc hy') hl
    (by positivity) ?_ ?_
  · obtain ⟨ha,hb,hc₀,he⟩ := hs x hx
    exact ⟨ha,hb,hc₀,by exact_mod_cast hb,he⟩
  · unfold error
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    linarith
  · have he : 2^6 * error K ≤ 1/4 := by
      have ho : (1:ℝ) ≤ (K:ℝ)^6 := one_le_pow₀ (by exact_mod_cast hk')
      unfold error
      rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
      linarith
    linarith only [he,h₂]

end HeckeShadow.Mid
end
end
-- === Section: Tensor ===
section
/- A real Euclidean tensor test for the close-pair obstruction.
The coordinate system is fixed. No tensor spectrum theorem is needed. -/
noncomputable section
namespace HeckeShadow
open Finset Filter HeckeSparseMoments

/-- Squared Frobenius norm of the sum of the outer products v(p) v(p)ᵀ. -/
def energy {ι : Type} [Fintype ι] (P : Finset ℕ) (v : ℕ → ι → ℝ) : ℝ :=
  ∑ i, ∑ j, (∑ p ∈ P, v p i * v p j)^2

theorem energy_eq {ι : Type} [Fintype ι] (P : Finset ℕ) (v : ℕ → ι → ℝ) :
    energy P v = ∑ p ∈ P, ∑ q ∈ P, (∑ i, v p i * v q i)^2 := by
  have swap (f : ι → ℕ → ℝ) : (∑ i, ∑ p ∈ P, f i p) = ∑ p ∈ P, ∑ i, f i p := sum_comm
  simp only [energy, pow_two, Finset.sum_mul_sum]
  simp_rw [swap]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ =>
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

private theorem sin_bound (j : ℕ) (t : ℝ) :
    |Real.sin (j*t)| ≤ j * |Real.sin t| := by
  cases j with
  | zero => simp
  | succ m =>
    rw [← Vaaler.U_sin, abs_mul, mul_comm, Nat.cast_succ]
    exact mul_le_mul_of_nonneg_right (char_bound m t) (abs_nonneg _)

theorem cos_bound (j : ℕ) (a b : ℝ) :
    |Real.cos (j*a) - Real.cos (j*b)| ≤ (j:ℝ)^2 * |Real.cos a - Real.cos b| := by
  rw [Real.cos_sub_cos, Real.cos_sub_cos,
    show ((j:ℝ)*a+j*b)/2 = j*((a+b)/2) by ring,
    show ((j:ℝ)*a-j*b)/2 = j*((a-b)/2) by ring]
  simp only [abs_mul]
  calc
    _ ≤ |(-2:ℝ)| * (j*|Real.sin ((a+b)/2)|) * (j*|Real.sin ((a-b)/2)|) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (sin_bound j _) (abs_nonneg _))
        (sin_bound j _) (abs_nonneg _) (by positivity)
    _ = _ := by ring

def freq {M : ℕ} (i : Fin M × Bool) : ℕ :=
  if i.2 then 2 * i.1.val else i.1.val

def wave (M : ℕ) (p : ℕ) (i : Fin M × Bool) := Real.cos (freq i * angle p)

private theorem double_norm (t : ℝ) :
    7/16 ≤ Real.cos t ^ 2 + Real.cos (2*t) ^ 2 := by
  rw [Real.cos_two_mul]
  nlinarith [sq_nonneg (2 * Real.cos t ^ 2 - 3/4)]

private theorem close_dot [HeckeShadow.HeckeDeligneData] {n M p q : ℕ} (hn : 4032 ≤ n)
    (hM : 128*(M:ℝ)^2 ≤ cutoff n) (hp : p ∈ central n) (hq : q ∈ central n)
    (h : |value q - value p| < 8 / cutoff n) :
    (M:ℝ) / 4 ≤ ∑ i, wave M p i * wave M q i := by
  have hδ : 0 < cutoff n := Real.exp_pos _
  have hc (j : ℕ) (hj : j ≤ 2*M) :
      |Real.cos (j*angle q) - Real.cos (j*angle p)| ≤ 1/4 := by
    have hb := cos_bound j (angle q) (angle p)
    have cos_eq (r : ℕ) (hr : r ∈ central n) : Real.cos (angle r) = value r := by
      obtain ⟨hl,hu⟩ := abs_le.mp (large_value_bound hn hr)
      exact Real.cos_arccos hl hu
    rw [cos_eq q hq, cos_eq p hp] at hb
    have hj' : (j:ℝ) ≤ 2*M := by exact_mod_cast hj
    refine hb.trans ((mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hj' 2)
      h.le (abs_nonneg _) (sq_nonneg _)).trans ?_)
    rw [← mul_div_assoc, div_le_iff₀ hδ]
    linarith
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ _ : Fin M, (1/4:ℝ) := by simp; ring
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      have h₁ := sq_le_sq.mpr ((hc i (by omega)).trans (le_abs_self _))
      have h₂ := sq_le_sq.mpr ((hc (2*i) (by omega)).trans (le_abs_self _))
      simp only [Fintype.sum_bool, wave, freq, ite_true, Bool.false_eq_true, ite_false,
        Nat.cast_mul, Nat.cast_ofNat, mul_assoc] at h₂ ⊢
      nlinarith [double_norm (i*angle p), double_norm (i*angle q)]

theorem pair_energy [HeckeShadow.HeckeDeligneData] {n M : ℕ} (hn : 4032 ≤ n) (hM : 128*(M:ℝ)^2 ≤ cutoff n) :
    ((M:ℝ)/4)^2 * closePairs n ≤ energy (central n) (wave M) := by
  rw [energy_eq, closePairs, mul_sum]
  apply sum_le_sum
  intro p hp
  let A := (central n).filter fun q => |value q - value p| < 8 / cutoff n
  calc
    _ = ∑ _q ∈ A, ((M:ℝ)/4)^2 := by simp [A, mul_comm]
    _ ≤ ∑ q ∈ A, (∑ i, wave M p i * wave M q i)^2 := by
      apply sum_le_sum
      intro q hq
      obtain ⟨hq',h⟩ := mem_filter.mp hq
      exact pow_le_pow_left₀ (by positivity) (close_dot hn hM hp hq' h) _
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)

/-- The Fourier coordinates can also be evaluated at prime powers, with no angles. -/
def arithCos (p : ℕ) : ℕ → ℝ
  | 0 => 1
  | 1 => normalizedTau p / 2
  | m+2 => (normalizedTau (p^(m+2)) - normalizedTau (p^m)) / 2

private theorem shift (m : ℕ) (t : ℝ) :
    Vaaler.U (m+2) t = Vaaler.U m t + 2 * Real.cos (((m+2:ℕ):ℝ)*t) := by
  rw [Vaaler.U_cos, Vaaler.U_cos, sum_range_succ, sum_range_succ']
  have h (i : ℕ) : 2*((i+1:ℕ):ℝ)-((m+2:ℕ):ℝ) = 2*(i:ℝ)-m := by push_cast; ring
  rw [show 2*((m+2:ℕ):ℝ)-((m+2:ℕ):ℝ) = ((m+2:ℕ):ℝ) by ring]
  simp only [h,Nat.cast_zero,mul_zero,zero_sub,neg_mul,Real.cos_neg]
  ring

theorem arithCos_eq [HeckeShadow.HeckeDeligneData] {p : ℕ} (hp : p.Prime) (m : ℕ) :
    arithCos p m = Real.cos (m*angle p) := by
  match m with
  | 0 => simp [arithCos]
  | 1 => rw [arithCos, ← twice_cos_angle hp, Nat.cast_one, one_mul]; ring
  | m+2 =>
    rw [arithCos, ← trace_prime_power hp, ← trace_prime_power hp m, shift]
    ring

def arithEnergy (n M : ℕ) : ℝ :=
  energy (central n) (fun p (i : Fin M × Bool) => arithCos p (freq i))

theorem arithEnergy_eq [HeckeShadow.HeckeDeligneData] (n M : ℕ) : arithEnergy n M = energy (central n) (wave M) := by
  unfold arithEnergy energy
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  congr 1
  apply sum_congr rfl
  intro p hp
  have hpr : p.Prime := (mem_filter.mp hp).2
  simp only [arithCos_eq hpr, wave]

theorem failure_energy [HeckeShadow.HeckeDeligneData] [HeckeShadow.PrimeResidueLowerData] [HeckeShadow.HeckeUniformShadowData] : ∀ᶠ n : ℕ in atTop, Even n → ¬ GoalAt n →
    ∀ M : ℕ, 128*(M:ℝ)^2 ≤ cutoff n →
      (n:ℝ)^2 * M^2 ≤ 262144 * deg n * (Real.log n)^2 * arithEnergy n M := by
  filter_upwards [failure_pairs, eventually_ge_atTop 4032] with n hf hn
  intro he hfail M hM
  rw [arithEnergy_eq]
  calc
    _ ≤ 16384 * deg n * (Real.log n)^2 * closePairs n * (M:ℝ)^2 :=
      mul_le_mul_of_nonneg_right (hf he hfail) (sq_nonneg _)
    _ = 262144 * deg n * (Real.log n)^2 * (((M:ℝ)/4)^2 * closePairs n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pair_energy hn hM) (by positivity)

def TensorSaving : Prop :=
  ∀ᶠ n : ℕ in atTop, Even n → ∃ M : ℕ, 128*(M:ℝ)^2 ≤ cutoff n ∧
    262144 * deg n * (Real.log n)^2 * arithEnergy n M < (n:ℝ)^2 * M^2

theorem from_tensor [HeckeShadow.HeckeDeligneData] [HeckeShadow.PrimeResidueLowerData] [HeckeShadow.HeckeUniformShadowData] (h : TensorSaving) : ∃ N : ℕ, ∀ n ≥ N, Even n → GoalAt n := by
  apply eventually_atTop.mp
  filter_upwards [h, failure_energy] with n hs hf
  intro he
  obtain ⟨M,hM,hlt⟩ := hs he
  exact of_not_not fun hn => (not_lt_of_ge (hf he hn M hM)) hlt

end HeckeShadow

theorem HeckeShadow.frozen_of_tensor [HeckeShadow.HeckeDeligneData] [HeckeShadow.PrimeResidueLowerData] [HeckeShadow.HeckeUniformShadowData] (h : HeckeShadow.TensorSaving) : (by
  classical
  exact
    let tau : ℕ → ℤ := fun n => ((Polynomial.X : Polynomial ℤ) *
      (∏ j ∈ Finset.Icc 1 n, (1 - (Polynomial.X : Polynomial ℤ)^j)^24)).coeff n
    let x := fun p : ℕ => (tau p : ℝ)/(2*(p:ℝ)^(11/2:ℝ))
    ∃ N₀ : ℕ, ∀ n ≥ N₀, Even n →
      let P := (Finset.Icc ((n+2)/3) ((2*n)/3)).filter Nat.Prime
      let d := ⌊(Real.log n)^(1/8:ℝ)⌋₊
      ∃ h : ℕ → ℝ, (∀ p, 0 ≤ h p ∧ h p ≤ 3) ∧ (∀ p, p ∉ P → h p = 0) ∧
        (∀ p ∈ P, h p * h (n-p) = 0) ∧
        ∀ a : Fin 30, ∀ k : ℕ, k ≤ 2*d →
          let F := P.filter (fun p => p % 30 = a.val)
          (∑ p ∈ F, h p * Real.log p * (x p)^k) = ∑ p ∈ F, Real.log p * (x p)^k) := by
  exact HeckeShadow.from_tensor h
end
end
-- === Section: EvenKernel ===
section
/- An unnormalised even-frequency Fejér kernel in real coordinates.
It is nonnegative on ALL pairs, so close pairs can be counted without
requiring cancellation on the complement. -/
noncomputable section
namespace HeckeShadow.EvenKernel
open Finset HeckeSparseMoments

def gap (i j : ℕ) := (i-j)+(j-i)
def wave (k : ℕ) (a : ℝ) := Real.cos (↑(2*k:ℕ) * a)
def square (M : ℕ) (a : ℝ) := ∑ i ∈ range M, ∑ j ∈ range M, wave (gap i j) a
def pair (M : ℕ) (a b : ℝ) :=
  ∑ i ∈ range M, ∑ j ∈ range M, wave (gap i j) a * wave (gap i j) b

theorem gap_lt {M i j : ℕ} (hi : i ∈ range M) (hj : j ∈ range M) : gap i j < M := by
  simp only [mem_range] at hi hj
  unfold gap
  omega

theorem gap_cos (i j : ℕ) (a : ℝ) :
    wave (gap i j) a = Real.cos (2*i*a - 2*j*a) := by
  unfold wave gap
  rcases le_total i j with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, ← Real.cos_neg (2*i*a - 2*j*a)]
    push_cast [Nat.cast_sub h]
    congr 1
    ring
  · rw [Nat.sub_eq_zero_of_le h, add_zero]
    push_cast [Nat.cast_sub h]
    congr 1
    ring

theorem square_nonneg (M : ℕ) (a : ℝ) : 0 ≤ square M a := by
  have he : square M a = (∑ i ∈ range M, Real.cos (2*i*a))^2 +
      (∑ i ∈ range M, Real.sin (2*i*a))^2 := by
    simp only [square, gap_cos, Real.cos_sub, sum_add_distrib, pow_two, sum_mul_sum]
  rw [he]
  positivity

theorem pair_identity (M : ℕ) (a b : ℝ) :
    2 * pair M a b = square M (a-b) + square M (a+b) := by
  unfold pair square
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold wave
  rw [mul_sub, mul_add, Real.cos_sub, Real.cos_add]
  ring

theorem pair_nonneg (M : ℕ) (a b : ℝ) : 0 ≤ pair M a b := by
  linarith [pair_identity M a b, square_nonneg M (a-b), square_nonneg M (a+b)]

theorem diagonal (M : ℕ) (a : ℝ) : (M:ℝ)^2 / 2 ≤ pair M a a := by
  have he := pair_identity M a a
  rw [sub_self, show square M 0 = (M:ℝ)^2 by simp [square, wave, pow_two]] at he
  linarith [square_nonneg M (a+a)]

theorem wave_close [HeckeShadow.HeckeDeligneData] {n M k p q : ℕ} (hk : k < M) (hn : 4032 ≤ n)
    (hM : 256*(M:ℝ)^2 ≤ cutoff n) (hp : p ∈ central n) (hq : q ∈ central n)
    (h : |value q - value p| < 8 / cutoff n) :
    |wave k (angle q) - wave k (angle p)| ≤ 1/8 := by
  have he (r : ℕ) (hr : r ∈ central n) : Real.cos (angle r) = value r := by
    obtain ⟨hl,hu⟩ := abs_le.mp (large_value_bound hn hr)
    exact Real.cos_arccos hl hu
  have hc := cos_bound (2*k) (angle q) (angle p)
  rw [he q hq, he p hp] at hc
  have hb : (↑(2*k:ℕ):ℝ) ≤ 2*M := by exact_mod_cast (show 2*k ≤ 2*M by omega)
  refine hc.trans ((mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hb 2)
    h.le (abs_nonneg _) (sq_nonneg _)).trans ?_)
  rw [← mul_div_assoc, div_le_iff₀ (show 0 < cutoff n from Real.exp_pos _)]
  linarith

theorem pair_close [HeckeShadow.HeckeDeligneData] {n M p q : ℕ} (hn : 4032 ≤ n) (hM : 256*(M:ℝ)^2 ≤ cutoff n)
    (hp : p ∈ central n) (hq : q ∈ central n) (h : |value q - value p| < 8 / cutoff n) :
    3*(M:ℝ)^2/8 ≤ pair M (angle p) (angle q) := by
  have ht : pair M (angle p) (angle p) - pair M (angle p) (angle q) ≤
      ∑ _i ∈ range M, ∑ _j ∈ range M, (1:ℝ)/8 := by
    unfold pair
    rw [← sum_sub_distrib]
    refine sum_le_sum fun i hi => ?_
    rw [← sum_sub_distrib]
    refine sum_le_sum fun j hj => ?_
    rw [← mul_sub]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_sub_comm]
    exact (mul_le_mul (Real.abs_cos_le_one _) (wave_close (gap_lt hi hj) hn hM hp hq h)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  rw [sum_const, sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul] at ht
  linarith [diagonal M (angle p)]

end HeckeShadow.EvenKernel
end
end
-- === Section: EvenEnergy ===
section
/- A single sum of squares bounds all close pairs. Modes 0 and 1 are free. -/
noncomputable section
namespace HeckeShadow.EvenKernel
open Finset HeckeSparseMoments

def mode (n k : ℕ) := ∑ p ∈ central n, wave k (angle p)

def Test (n M : ℕ) : Prop :=
  ∑ k ∈ Icc 2 M, (mode n k / (central n).card)^2 ≤ 1

theorem mode_arithmetic [HeckeShadow.HeckeDeligneData] (n k : ℕ) :
    mode n k = ∑ p ∈ central n, arithCos p (2*k) := by
  exact sum_congr rfl fun p hp => (arithCos_eq (mem_filter.mp hp).2 _).symm

theorem mode_bound (n k : ℕ) : (mode n k)^2 ≤ ((central n).card:ℝ)^2 := by
  apply sq_le_sq.mpr
  refine le_trans ?_ (le_abs_self ((central n).card:ℝ))
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa using (sum_le_sum (s:=central n)
    (fun p _ => show |wave k (angle p)| ≤ 1 from Real.abs_cos_le_one _))

theorem modes {n M : ℕ} (ht : Test n M) :
    ∑ k ∈ range M, (mode n k)^2 ≤ 3*((central n).card:ℝ)^2 := by
  by_cases h : (central n).card = 0
  · simp [mode, card_eq_zero.mp h]
  have hp : 0 < ((central n).card:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
  unfold Test at ht
  simp only [div_pow, ← sum_div, div_le_iff₀ (pow_pos hp 2), one_mul] at ht
  rw [← sum_filter_add_sum_filter_not (range M) (fun k => 2 ≤ k)]
  have hs : (range M).filter (fun k => 2 ≤ k) ⊆ Icc 2 M := by
    intro k hk
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hk
    exact mem_Icc.mpr ⟨h₂,(mem_range.mp h₁).le⟩
  have hl : (range M).filter (fun k => ¬ 2 ≤ k) ⊆ range 2 := by
    intro k hk
    exact mem_range.mpr (lt_of_not_ge (mem_filter.mp hk).2)
  refine (add_le_add ((sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)).trans ht)
    ((sum_le_sum_of_subset_of_nonneg hl (fun _ _ _ => sq_nonneg _)).trans
      (sum_le_sum (fun k _ => mode_bound n k)))).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  push_cast
  linarith

theorem row {M i : ℕ} (hi : i ∈ range M) (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k) :
    ∑ j ∈ range M, f (gap i j) ≤ 2 * ∑ k ∈ range M, f k := by
  have hm : ∀ j ∈ range M, gap i j ∈ range M :=
    fun _ hj => mem_range.mpr (gap_lt hi hj)
  rw [← sum_fiberwise_of_maps_to hm (fun j => f (gap i j)), mul_sum]
  refine sum_le_sum fun k _ => ?_
  let T := (range M).filter fun j => gap i j = k
  have hs : T ⊆ {i+k, i-k} := by
    intro j hj
    have h := (mem_filter.mp hj).2
    simp only [mem_insert, mem_singleton]
    unfold gap at h
    omega
  have hc : T.card ≤ 2 := (card_le_card hs).trans
    ((card_insert_le _ _).trans (by simp))
  calc
    _ = ∑ _j ∈ T, f k := sum_congr rfl fun j hj => congrArg f (mem_filter.mp hj).2
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (hf _)

theorem pair_sum (n M : ℕ) :
    ∑ p ∈ central n, ∑ q ∈ central n, pair M (angle p) (angle q) =
    ∑ i ∈ range M, ∑ j ∈ range M, (mode n (gap i j))^2 := by
  have swap (f : ℕ → ℕ → ℝ) : (∑ p ∈ central n, ∑ i ∈ range M, f p i) =
      ∑ i ∈ range M, ∑ p ∈ central n, f p i := sum_comm
  simp only [pair, mode, pow_two, sum_mul_sum]
  simp_rw [swap]

theorem close_bound [HeckeShadow.HeckeDeligneData] {n M : ℕ} (hn : 4032 ≤ n) (hM : 256*(M:ℝ)^2 ≤ cutoff n)
    (hpos : 0 < M) (ht : Test n M) :
    (M:ℝ) * closePairs n ≤ 16 * ((central n).card:ℝ)^2 := by
  have h : 3*(M:ℝ)^2/8 * closePairs n ≤
      ∑ p ∈ central n, ∑ q ∈ central n, pair M (angle p) (angle q) := by
    rw [closePairs, mul_sum]
    refine sum_le_sum fun p hp => ?_
    let A := (central n).filter fun q => |value q - value p| < 8 / cutoff n
    calc
      _ = ∑ _q ∈ A, 3*(M:ℝ)^2/8 := by simp [A, mul_comm]
      _ ≤ ∑ q ∈ A, pair M (angle p) (angle q) := by
        refine sum_le_sum fun q hq => ?_
        obtain ⟨hq',hd⟩ := mem_filter.mp hq
        exact pair_close hn hM hp hq' hd
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => pair_nonneg _ _ _)
  rw [pair_sum] at h
  have hb := h.trans (sum_le_sum fun i hi =>
    (row hi (fun k => (mode n k)^2) (fun _ => sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (modes ht) (by norm_num)))
  rw [sum_const, card_range, nsmul_eq_mul] at hb
  apply le_of_mul_le_mul_left _ (show 0 < (M:ℝ) by positivity)
  linarith only [hb]

end HeckeShadow.EvenKernel
end
end
-- === Section: EvenEndpoint ===
section
/- Only even frequencies 4, 6, …, 2M occur in the remaining hypothesis. -/
noncomputable section
namespace HeckeShadow.EvenKernel
open Finset Filter HeckeSparseMoments

def width (n : ℕ) := 4096 * deg n

theorem width_ok : ∀ᶠ n : ℕ in atTop,
    0 < width n ∧ 256*((width n:ℝ))^2 ≤ cutoff n := by
  have ht : Tendsto (fun n : ℕ => (Real.log n)^(1/8:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/8)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [ht.eventually (eventually_ge_atTop 1000000000000)] with n hn
  let t := (Real.log n)^(1/8:ℝ)
  change 1000000000000 ≤ t at hn
  have ht₁ : 1 ≤ t := by linarith
  have ht₀ : 0 ≤ t := by linarith
  have hw : (width n:ℝ) ≤ 8192 * t := by
    unfold width deg
    push_cast
    linarith [Nat.floor_le ht₀]
  have he : t^7 = (Real.log n)^(7/8:ℝ) := by
    unfold t
    rw [← Real.rpow_mul_natCast (Real.log_natCast_nonneg _)]
    norm_num
  have h₅ : 32 * 256 * (8192:ℝ)^2 ≤ t^5 := by
    have he' : t^1 ≤ t^5 := pow_le_pow_right₀ ht₁ (by decide)
    rw [pow_one] at he'
    linarith
  constructor
  · have hh : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by simpa using ht₁)
    change 0 < 4096 * (2 * ⌊t⌋₊)
    omega
  · unfold cutoff
    rw [← he]
    calc
      _ ≤ 256 * (8192*t)^2 := by gcongr
      _ ≤ t^7/32 := by linarith only [mul_le_mul_of_nonneg_right h₅ (sq_nonneg t)]
      _ ≤ _ := by linarith [Real.add_one_le_exp (t^7/32)]

theorem failure_modes [HeckeShadow.HeckeDeligneData] [HeckeShadow.PrimeResidueLowerData] [HeckeShadow.HeckeUniformShadowData] : ∀ᶠ n : ℕ in atTop, Even n → ¬ GoalAt n →
    1 < ∑ k ∈ Icc 2 (width n), (mode n k / (central n).card)^2 := by
  filter_upwards [failure_ratio, width_ok, eventually_ge_atTop 4032] with n hf hw hn
  intro he hfail
  obtain ⟨hp,hc⟩ := hf he hfail
  apply lt_of_not_ge
  intro ht
  have h := close_bound hn hw.2 hw.1 ht
  rw [width, Nat.cast_mul, Nat.cast_ofNat] at h
  have hp' : 0 < ((central n).card:ℝ) := by exact_mod_cast hp
  linarith only [hc,h,sq_pos_of_pos hp']

def Remaining : Prop := ∀ᶠ n : ℕ in atTop, Even n → Test n (width n)

theorem from_even [HeckeShadow.HeckeDeligneData] [HeckeShadow.PrimeResidueLowerData] [HeckeShadow.HeckeUniformShadowData] (h : Remaining) : ∃ N : ℕ, ∀ n ≥ N, Even n → GoalAt n := by
  apply eventually_atTop.mp
  filter_upwards [failure_modes, h] with n hf ht
  intro he
  exact of_not_not fun hfail => (not_lt_of_ge (ht he)) (hf he hfail)

end HeckeShadow.EvenKernel

theorem HeckeShadow.frozen_of_even [HeckeShadow.HeckeDeligneData] [HeckeShadow.PrimeResidueLowerData] [HeckeShadow.HeckeUniformShadowData] (h : HeckeShadow.EvenKernel.Remaining) : (by
  classical
  exact
    let tau : ℕ → ℤ := fun n => ((Polynomial.X : Polynomial ℤ) *
      (∏ j ∈ Finset.Icc 1 n, (1 - (Polynomial.X : Polynomial ℤ)^j)^24)).coeff n
    let x := fun p : ℕ => (tau p : ℝ)/(2*(p:ℝ)^(11/2:ℝ))
    ∃ N₀ : ℕ, ∀ n ≥ N₀, Even n →
      let P := (Finset.Icc ((n+2)/3) ((2*n)/3)).filter Nat.Prime
      let d := ⌊(Real.log n)^(1/8:ℝ)⌋₊
      ∃ h : ℕ → ℝ, (∀ p, 0 ≤ h p ∧ h p ≤ 3) ∧ (∀ p, p ∉ P → h p = 0) ∧
        (∀ p ∈ P, h p * h (n-p) = 0) ∧
        ∀ a : Fin 30, ∀ k : ℕ, k ≤ 2*d →
          let F := P.filter (fun p => p % 30 = a.val)
          (∑ p ∈ F, h p * Real.log p * (x p)^k) = ∑ p ∈ F, Real.log p * (x p)^k) := by
  exact HeckeShadow.EvenKernel.from_even h
end
end
-- === Section: EvenArithmetic ===
section
/- Replace the trigonometric test with averages of the actual coefficients
at even powers of primes. The estimate below costs no factor of the width. -/
noncomputable section
namespace HeckeShadow.EvenKernel
open Finset

def powerMean (n k : ℕ) : ℝ :=
  (∑ p ∈ central n, (coeffTau (p^(2*k)):ℝ) / ((p^(2*k):ℕ):ℝ)^(11/2:ℝ)) /
    (central n).card

theorem power_eq (n k : ℕ) :
    powerMean n k = (∑ p ∈ central n, normalizedTau (p^(2*k))) / (central n).card :=
  rfl

theorem difference [HeckeShadow.HeckeDeligneData] (n k : ℕ) :
    mode n (k+1) / (central n).card = (powerMean n (k+1) - powerMean n k) / 2 := by
  rw [power_eq, power_eq, mode_arithmetic, ← sub_div, ← sum_sub_distrib,
    div_right_comm _ _ 2, sum_div _ _ 2]
  congr 1

theorem power_bound [HeckeShadow.HeckeDeligneData] (n M : ℕ) :
    ∑ k ∈ Icc 2 M, (mode n k / (central n).card)^2 ≤
      ∑ k ∈ Icc 1 M, (powerMean n k)^2 := by
  let T := Icc 2 M
  let f := fun k => (powerMean n k)^2
  have sub : T ⊆ Icc 1 M := by
    intro k hk
    obtain ⟨hl,hu⟩ := mem_Icc.mp hk
    exact mem_Icc.mpr ⟨by omega,hu⟩
  have sub' : T.image (fun k => k-1) ⊆ Icc 1 M := by
    intro k hk
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
    obtain ⟨hl,hu⟩ := mem_Icc.mp hj
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hinj : Set.InjOn (fun k : ℕ => k-1) T := by
    intro i hi j hj h
    have h₁ := (mem_Icc.mp hi).1
    have h₂ := (mem_Icc.mp hj).1
    dsimp at h
    omega
  have h₁ := sum_le_sum_of_subset_of_nonneg (f:=f) sub (fun _ _ _ => sq_nonneg _)
  have h₂ := sum_le_sum_of_subset_of_nonneg (f:=f) sub' (fun _ _ _ => sq_nonneg _)
  rw [sum_image hinj] at h₂
  calc
    _ ≤ ∑ k ∈ T, (f k + f (k-1)) / 2 := by
      refine sum_le_sum fun k hk => ?_
      have hl := (mem_Icc.mp hk).1
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
      rw [Nat.succ_eq_add_one, difference, Nat.add_sub_cancel]
      unfold f
      nlinarith [sq_nonneg (powerMean n (j+1) + powerMean n j)]
    _ ≤ _ := by
      rw [← sum_div, sum_add_distrib]
      change _ ≤ ∑ k ∈ Icc 1 M, f k
      linarith only [h₁,h₂]

end HeckeShadow.EvenKernel
end
end

end GoldbachCircleToolkit.HeckePoleLong
