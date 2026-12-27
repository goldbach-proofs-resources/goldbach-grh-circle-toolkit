/-
Pure-Mathlib partial-repair, volume, certificate, and radial interpolation/covering/sampling
toolkit for separated spectral samples.

Attribution: adapted from the contributor's own closed upstream PR
`CGandGameEngineLearner/goldbach-proofs#11346` (`Conjectures/Goldbach/PoleLong/`, Apache-2.0).
Full provenance lives in `docs/attribution.d/HeckePoleRepairRadialKit.md`.
-/

import Mathlib
import GoldbachCircleToolkit.HeckePoleBaseKit

set_option linter.concreteInstances false

namespace GoldbachCircleToolkit.HeckePoleLong
-- === Section: Partial ===
section
/-
An unconditional relaxation of TH-8002. Keep every requested moment exact.
Count the remaining unordered reflection pairs by their smaller endpoint.
-/
noncomputable section
namespace HeckeShadow.Partial
open Finset Filter Topology
open scoped Classical

private def extend (S : Finset ℕ) : (S → ℝ) →ₗ[ℝ] (ℕ → ℝ) where
  toFun y i := if h : i ∈ S then y ⟨i,h⟩ else 0
  map_add' _ _ := by ext i; by_cases h : i ∈ S <;> simp [h]
  map_smul' _ _ := by ext i; by_cases h : i ∈ S <;> simp [h]

/-- A homogeneous slice of a box has a point with at most as many free
coordinates as equations. The other coordinates are exactly ±1. -/
theorem partial_signs {ι : Type} [Fintype ι]
    (T : (ℕ → ℝ) →ₗ[ℝ] (ι → ℝ)) (hc : Continuous T) (P : Finset ℕ) :
    ∃ x : ℕ → ℝ, (∀ p, -1 ≤ x p ∧ x p ≤ 1) ∧ T x = 0 ∧
      (P.filter (fun p => -1 < x p ∧ x p < 1)).card ≤ Fintype.card ι := by
  let C : Set (ℕ → ℝ) := Set.Icc (-1) 1 ∩ {x | T x = 0}
  have hcompact : IsCompact C :=
    isCompact_Icc.inter_right (isClosed_eq hc continuous_const)
  have hne : C.Nonempty := ⟨0, ⟨fun i => by simp, fun i => by simp⟩, map_zero T⟩
  obtain ⟨x,hx⟩ := hcompact.extremePoints_nonempty hne
  obtain ⟨⟨hbox,ht⟩,hext⟩ := mem_extremePoints_iff_left.mp hx
  change T x = 0 at ht
  have bx (i : ℕ) : -1 ≤ x i ∧ x i ≤ 1 := ⟨hbox.1 i,hbox.2 i⟩
  refine ⟨x,bx,ht,?_⟩
  let S := P.filter (fun p => -1 < x p ∧ x p < 1)
  change S.card ≤ _
  by_contra! h
  let L := T.comp (extend S)
  have hd : Module.finrank ℝ (ι → ℝ) < Module.finrank ℝ (S → ℝ) := by
    simpa only [Module.finrank_pi, Fintype.card_coe] using h
  obtain ⟨z,hz,hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := L) hd)
  let y := extend S z
  have hy : T y = 0 := LinearMap.mem_ker.mp hz
  have perturb : ∀ᶠ t : ℝ in 𝓝 0, x + t • y ∈ C := by
    have small : ∀ᶠ t : ℝ in 𝓝 0, ∀ i ∈ S, x i + t * y i ∈ Set.Ioo (-1:ℝ) 1 := by
      apply (eventually_all_finset S).mpr
      intro i hi
      have hxi := (mem_filter.mp hi).2
      have cont : Continuous (fun t : ℝ => x i + t * y i) := by fun_prop
      exact cont.continuousAt.eventually (isOpen_Ioo.mem_nhds (by simpa using hxi))
    filter_upwards [small] with t ht'
    have b (i : ℕ) : -1 ≤ (x + t • y) i ∧ (x + t • y) i ≤ 1 := by
      by_cases hi : i ∈ S
      · exact ⟨(ht' i hi).1.le,(ht' i hi).2.le⟩
      · have hyi : y i = 0 := by simp [y, extend, hi]
        simpa [hyi] using bx i
    exact ⟨⟨fun i => (b i).1, fun i => (b i).2⟩, by
      change T (x + t • y) = 0
      rw [map_add, map_smul, ht, hy, smul_zero, add_zero]⟩
  have neg : ∀ᶠ t : ℝ in 𝓝 0, x - t • y ∈ C := by
    have hm : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_neg.continuousAt (x := (0:ℝ))).tendsto
    simpa only [neg_smul, sub_eq_add_neg] using hm.eventually perturb
  have both := (perturb.and neg).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  obtain ⟨t,⟨htp,htm⟩,htpos⟩ := (both.and self_mem_nhdsWithin).exists
  have ht0 : 0 < t := htpos
  have eq := hext _ htp _ htm (mem_openSegment_add_sub (𝕜 := ℝ) x (t • y))
  have hy0 : y = 0 := (smul_eq_zero.mp (add_eq_left.mp eq)).resolve_left ht0.ne'
  apply hz0
  ext i
  simpa [y,extend,i.property] using congrFun hy0 i.val

/-- Residues of possible endpoints of a reflection pair. -/
def slots (b : ℕ) : Finset (Fin 30) :=
  univ.filter fun a => a.val.Coprime 30 ∧ ((b + 30 - a.val) % 30).Coprime 30

def slotCount (n : ℕ) : ℕ := (if 3 ∣ n then 2 else 1) * (if 5 ∣ n then 4 else 3)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
theorem slots_le (n : ℕ) : (slots (n % 30)).card ≤ slotCount n := by
  have table : ∀ b : Fin 30, (slots b.val).card ≤ slotCount b.val := by decide
  have eq : slotCount (n % 30) = slotCount n := by
    unfold slotCount
    simp only [show 3 ∣ n % 30 ↔ 3 ∣ n by omega, show 5 ∣ n % 30 ↔ 5 ∣ n by omega]
  rw [← eq]
  exact table ⟨n % 30, Nat.mod_lt _ (by decide)⟩

private theorem large_prime {n p : ℕ} (hn : 93 ≤ n) (hp : p ∈ central n) :
    30 < p ∧ p.Prime := by
  obtain ⟨h,hpr⟩ := mem_filter.mp hp
  have := (mem_Icc.mp h).1
  exact ⟨by omega,hpr⟩

theorem reduced {n p : ℕ} (hn : 93 ≤ n) (hp : p ∈ central n) :
    (p % 30).Coprime 30 := by
  obtain ⟨hl,hpr⟩ := large_prime hn hp
  have hc := (hpr.coprime_iff_not_dvd.mpr (show ¬ p ∣ 30 from
    fun h => by have := Nat.le_of_dvd (by decide : 0 < 30) h; omega)).symm
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec] at hc
  exact hc

private theorem compatible {n p : ℕ} (hn : 93 ≤ n) (a : Fin 30)
    (hp : p ∈ cls (central n) a) (hq : n-p ∈ central n) : a ∈ slots (n % 30) := by
  obtain ⟨hp,he⟩ := mem_filter.mp hp
  have hle := (mem_Icc.mp (mem_filter.mp hp).1).2
  have eq : (n % 30 + 30 - a.val) % 30 = (n-p) % 30 := by omega
  exact mem_filter.mpr ⟨mem_univ _,by rw [← he]; exact reduced hn hp,
    by rw [eq]; exact reduced hn hq⟩

def side (n p : ℕ) : ℝ :=
  if n-p ∈ central n then (if p < n-p then 1 else if n-p < p then -1 else 0) else 0

def delta (n : ℕ) (x : ℕ → ℝ) (p : ℕ) := side n p * x (min p (n-p))

def weight (n : ℕ) (x : ℕ → ℝ) (p : ℕ) :=
  if p ∈ central n then 1 + delta n x p else 0

/-- One linear condition for each requested moment in each compatible class. -/
def momentMap (n D : ℕ) (w v : ℕ → ℝ) :
    (ℕ → ℝ) →ₗ[ℝ] ((↥(slots (n % 30)) × Fin (D+1)) → ℝ) where
  toFun x i := ∑ p ∈ cls (central n) i.1.val, delta n x p * w p * (v p)^i.2.val
  map_add' x y := by
    ext i
    simp [delta, mul_add, add_mul, sum_add_distrib]
  map_smul' r x := by
    ext i
    simp only [delta, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sum]
    apply sum_congr rfl
    intro p _
    ring

theorem continuous_momentMap (n D : ℕ) (w v : ℕ → ℝ) : Continuous (momentMap n D w v) := by
  apply continuous_pi
  intro i
  change Continuous (fun x : ℕ → ℝ =>
    ∑ p ∈ cls (central n) i.1.val, side n p * x (min p (n-p)) * w p * (v p)^i.2.val)
  fun_prop

theorem exact_moments {n D : ℕ} (hn : 93 ≤ n) (w v x : ℕ → ℝ)
    (ht : momentMap n D w v x = 0) (a : Fin 30) (k : ℕ) (hk : k ≤ D) :
    (∑ p ∈ cls (central n) a, weight n x p * w p * (v p)^k) =
    ∑ p ∈ cls (central n) a, w p * (v p)^k := by
  have zero : (∑ p ∈ cls (central n) a, delta n x p * w p * (v p)^k) = 0 := by
    by_cases ha : a ∈ slots (n % 30)
    · exact congrFun ht (⟨a,ha⟩,⟨k,Nat.lt_succ_of_le hk⟩)
    · apply sum_eq_zero
      intro p hp
      have hq : n-p ∉ central n := fun h => ha (compatible hn a hp h)
      simp [delta,side,hq]
  conv_rhs => rw [← add_zero (∑ p ∈ cls (central n) a, w p * (v p)^k), ← zero, ← sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  rw [weight, ite_eq_left (mem_filter.mp hp).1]
  ring

/-- Count both a surviving two-point orbit and a surviving fixed point once. -/
def leftover (n : ℕ) (h : ℕ → ℝ) :=
  (central n).filter (fun p => p ≤ n-p ∧ h p * h (n-p) ≠ 0)

def fixed (n : ℕ) := if 3 ∣ n ∨ 5 ∣ n then (∅ : Finset ℕ) else {n/2}

theorem leftover_subset (n : ℕ) (hn : 93 ≤ n) (x : ℕ → ℝ)
    (bx : ∀ p, -1 ≤ x p ∧ x p ≤ 1) :
    leftover n (weight n x) ⊆
      ((central n).filter (fun p => -1 < x p ∧ x p < 1)) ∪ fixed n := by
  intro p hp
  obtain ⟨hp,hpq,hnz⟩ := mem_filter.mp hp
  obtain ⟨hl,hpr⟩ := large_prime hn hp
  rcases hpq.eq_or_lt with he|hlt
  · apply mem_union_right
    have h3 : ¬ 3 ∣ n := by
      intro hd
      have := (Nat.dvd_prime hpr).mp (show 3 ∣ p by omega)
      omega
    have h5 : ¬ 5 ∣ n := by
      intro hd
      have := (Nat.dvd_prime hpr).mp (show 5 ∣ p by omega)
      omega
    simp [fixed,h3,h5,show p = n/2 by omega]
  · apply mem_union_left
    have hq : n-p ∈ central n := by
      by_contra h
      exact hnz (mul_eq_zero_of_right _ (by simp [weight,h]))
    have hn' : n - (n - p) = p := by omega
    have h₁ : weight n x p = 1 + x p := by
      simp [weight,hp,delta,side,hq,hlt,min_eq_left hlt.le]
    have h₂ : weight n x (n-p) = 1 - x p := by
      simp [weight,hq,delta,side,hn',hp,not_lt.mpr hlt.le,hlt,min_eq_right hlt.le,sub_eq_add_neg]
    rw [h₁,h₂] at hnz
    have hne := mul_ne_zero_iff.mp hnz
    obtain ⟨ha,hb⟩ := bx p
    exact mem_filter.mpr ⟨hp,lt_of_le_of_ne ha (by intro hh; apply hne.1; linarith),
      lt_of_le_of_ne hb (by intro hh; apply hne.2; linarith)⟩

def allowance (n D : ℕ) :=
  slotCount n * (D+1) + (if 3 ∣ n ∨ 5 ∣ n then 0 else 1)

theorem allowance_le (n D : ℕ) : allowance n D ≤ 8*(D+1) := by
  unfold allowance slotCount
  split_ifs <;> omega

/-- No arithmetic hypothesis on w or v. Only pairs in the support may change.
All moment constraints are exact, and every two-point orbit keeps total weight 2. -/
theorem partial_shadow (n D : ℕ) (hn : 93 ≤ n) (w v : ℕ → ℝ) :
    ∃ h : ℕ → ℝ,
      (∀ p, 0 ≤ h p ∧ h p ≤ 2) ∧ (∀ p, p ∉ central n → h p = 0) ∧
      (∀ p ∈ central n, n-p ∉ central n → h p = 1) ∧
      (∀ p ∈ central n, n-p ∈ central n → h p + h (n-p) = 2) ∧
      (leftover n h).card ≤ allowance n D ∧
      ∀ a : Fin 30, ∀ k : ℕ, k ≤ D →
        (∑ p ∈ cls (central n) a, h p * w p * v p^k) =
        ∑ p ∈ cls (central n) a, w p * v p^k := by
  obtain ⟨x,bx,ht,hs⟩ := partial_signs (momentMap n D w v)
    (continuous_momentMap n D w v) (central n)
  refine ⟨weight n x,?_,fun p hp => by simp [weight,hp],?_,?_,?_,exact_moments hn w v x ht⟩
  · intro p
    obtain ⟨ha,hb⟩ := bx (min p (n-p))
    unfold weight delta side
    split_ifs <;> constructor <;> linarith
  · intro p hp hq
    simp [weight,hp,delta,side,hq]
  · intro p hp hq
    have hle := (mem_Icc.mp (mem_filter.mp hp).1).2
    have he : n-(n-p) = p := by omega
    simp only [weight, hp, hq, ite_true, delta, side, he, min_comm (n-p) p]
    split_ifs <;> first | omega | ring
  · have hs' : ((central n).filter (fun p => -1 < x p ∧ x p < 1)).card ≤
        (slots (n % 30)).card * (D+1) := by simpa only [Fintype.card_prod,
          Fintype.card_coe, Fintype.card_fin] using hs
    have hf : (fixed n).card = if 3 ∣ n ∨ 5 ∣ n then 0 else 1 := by
      unfold fixed
      split <;> simp
    exact (card_le_card (leftover_subset n hn x bx)).trans ((card_union_le _ _).trans
      (Nat.add_le_add (hs'.trans (Nat.mul_le_mul_right _ (slots_le n))) hf.le))

theorem hecke_partial (n : ℕ) (hn : 93 ≤ n) :
    ∃ h : ℕ → ℝ,
      (∀ p, 0 ≤ h p ∧ h p ≤ 2) ∧ (∀ p, p ∉ central n → h p = 0) ∧
      (leftover n h).card ≤ 8 * (deg n + 1) ∧
      ∀ a : Fin 30, ∀ k : ℕ, k ≤ deg n →
        (∑ p ∈ cls (central n) a, h p * Real.log p * value p^k) =
        ∑ p ∈ cls (central n) a, Real.log p * value p^k := by
  obtain ⟨h,hb,hs,_,_,hc,hm⟩ :=
    partial_shadow n (deg n) hn (fun p => Real.log p) value
  exact ⟨h,hb,hs,hc.trans (allowance_le _ _),hm⟩

end HeckeShadow.Partial
end
end
-- === Section: RadialGrid ===
section
/- Discrete cosine sampling at the Gauss–Chebyshev angles. -/
noncomputable section
namespace HeckeShadow.Radial
open Finset Polynomial Polynomial.Chebyshev Real

def node (m j : ℕ) : ℝ := (2*(j:ℝ)+1)/(2*m)*π
def wave (i : ℕ) (t : ℝ) := Real.cos ((i:ℝ)*t)
def series (m : ℕ) (c : ℕ → ℝ) (t : ℝ) := ∑ i ∈ range m, c i * wave i t
def energy (m : ℕ) (c : ℕ → ℝ) := ∑ i ∈ range m, c i ^ 2

theorem represent {m : ℕ} {g : ℝ[X]} (hg : g.natDegree < m) :
    ∃ c : ℕ → ℝ, ∀ t, eval (cos t) g = series m c t := by
  have hmem : g ∈ degreeLT ℝ m :=
    mem_degreeLT.mpr (degree_le_natDegree.trans_lt (by exact_mod_cast hg))
  rw [← Sequence.span_degreeLT (chebyshevTSequence ℝ) (by simp),
    show Set.Iio m = (Finset.range m : Set ℕ) by simp,
    Submodule.mem_span_image_finset_iff_exists_fun'] at hmem
  obtain ⟨c,rfl⟩ := hmem
  refine ⟨c,fun t => ?_⟩
  simp [eval_finsetSum,eval_smul,chebyshevTSequence,T_real_cos,series,wave]

theorem orthogonal {i j m : ℕ} (hi : i < m) (hj : j < m) :
    (∑ r ∈ range m, wave i (node m r) * wave j (node m r)) =
      if j = i then (if i = 0 then (m:ℝ) else m/2) else 0 := by
  have hpos : 0 < m := by omega
  let g := T ℝ (i:ℤ) * T ℝ (j:ℤ)
  have hdeg : g.natDegree < 2*m := by
    unfold g
    rw [natDegree_mul (T_ne_zero _ _) (T_ne_zero _ _), natDegree_T,natDegree_T]
    simp only [Int.natAbs_natCast]
    omega
  have hd : g.degree < 2*(m:WithBot ℕ) :=
    degree_le_natDegree.trans_lt (by exact_mod_cast hdeg)
  have h := integral_eq_sumZeroes hpos.ne' hd
  have he : (π/m) * ∑ r ∈ range m, wave i (node m r) * wave j (node m r) =
      ∫ x, (T ℝ (i:ℤ)).eval x * (T ℝ (j:ℤ)).eval x ∂measureT := by
    simpa only [g,eval_mul,sumZeroes,T_real_cos,Int.cast_natCast,node,wave] using h.symm
  apply mul_left_cancel₀ (by positivity : (π/(m:ℝ)) ≠ 0)
  rw [he]
  split
  · subst j
    split
    · subst i
      rw [Nat.cast_zero,integral_eval_T_real_mul_self_measureT_zero]
      field_simp
    · rename_i hn
      rw [integral_T_real_mul_self_measureT_of_ne_zero hn]
      field_simp
  · rename_i hn
    rw [integral_eval_T_real_mul_eval_T_real_measureT_of_ne (Ne.symm hn),mul_zero]

theorem grid_lower (m : ℕ) (c : ℕ → ℝ) :
    (m:ℝ)/2 * energy m c ≤ ∑ r ∈ range m, series m c (node m r)^2 := by
  have he (t : ℝ) : series m c t ^ 2 =
      ∑ i ∈ range m, ∑ j ∈ range m, c i*c j*(wave i t*wave j t) := by
    rw [series,sq,sum_mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp_rw [he]
  rw [energy,mul_sum,sum_comm (s:=range m) (t:=range m)
    (f:=fun r i => ∑ j ∈ range m, c i*c j*(wave i (node m r)*wave j (node m r)))]
  refine sum_le_sum fun i hi => ?_
  rw [sum_comm,sum_eq_single_of_mem i hi]
  · rw [← mul_sum,orthogonal (mem_range.mp hi) (mem_range.mp hi),ite_eq_left rfl]
    split
    · nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (sq_nonneg (c i))]
    · exact le_of_eq (by ring)
  · intro j hj hne
    rw [← mul_sum,orthogonal (mem_range.mp hi) (mem_range.mp hj),ite_eq_right hne,mul_zero]

end HeckeShadow.Radial
end
end
-- === Section: RadialInterpolation ===
section
/- Interpolation at a centre with geometrically separated radii.
The points can lie on either side. The norm bound has no degree factor. -/
noncomputable section
namespace HeckeShadow.Radial
open Finset Polynomial
variable {v : ℕ → ℝ} {z : ℝ} {S : Finset ℕ} {a : ℕ}

def radius (v : ℕ → ℝ) (z : ℝ) (i : ℕ) : ℝ := |v i - z|

def separated (v : ℕ → ℝ) (z : ℝ) (S : Finset ℕ) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
    radius v z i ≠ radius v z j ∧
      (4 * radius v z i ≤ radius v z j ∨ 4 * radius v z j ≤ radius v z i)

theorem separated.subset {T : Finset ℕ} (h : separated v z S) (ht : T ⊆ S) :
    separated v z T := fun i hi j hj => h i (ht hi) j (ht hj)

theorem separated.inj (h : separated v z S) : Set.InjOn v S := by
  intro i hi j hj he
  by_contra hn
  exact (h i hi j hj hn).1 (by rw [radius,radius,he])

def weight (v : ℕ → ℝ) (z : ℝ) (S : Finset ℕ) (i : ℕ) :=
  eval z (Lagrange.basis S v i)

theorem sum_weights (h : separated v z S) (hs : S.Nonempty) :
    ∑ i ∈ S, weight v z S i = 1 := by
  unfold weight
  rw [← eval_finsetSum, Lagrange.sum_basis h.inj hs, eval_one]

theorem weight_insert {i : ℕ} (ha : a ∉ S) (hi : i ∈ S) :
    weight v z (insert a S) i = ((z - v a) / (v i - v a)) * weight v z S i := by
  have hne : a ≠ i := by rintro rfl; contradiction
  unfold weight Lagrange.basis
  rw [erase_insert_of_ne hne, prod_insert (by simp [ha]), eval_mul,
    Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, eval_C, div_eq_mul_inv]
  ring

/-- Adding an inner node contracts each of the old weights. -/
theorem tail_bound (ha : a ∉ S) {t : ℝ}
    (hd : ∀ i ∈ S, (t+1)*radius v z a ≤ radius v z i) :
    t * ∑ i ∈ S, |weight v z (insert a S) i| ≤ ∑ i ∈ S, |weight v z S i| := by
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [weight_insert ha hi, abs_mul, ← mul_assoc]
  apply mul_le_of_le_one_left (abs_nonneg _)
  rw [abs_div,abs_sub_comm z,← mul_div_assoc]
  by_cases hz : |v i - v a| = 0
  · simp [hz]
  apply (div_le_iff₀ (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hz))).mpr
  have h := hd i hi
  unfold radius at h
  linarith [abs_sub_le (v i) (v a) z]

theorem norm_bound (h : separated v z S) :
    ∑ i ∈ S, |weight v z S i| ≤ 3 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases eq_empty_or_nonempty S with rfl | hs
    · simp
    obtain ⟨a,ha,hmin⟩ := S.exists_min_image (radius v z) hs
    have hd (i : ℕ) (hi : i ∈ S.erase a) :
        ((3:ℝ)+1)*radius v z a ≤ radius v z i := by
      obtain ⟨hne,hi⟩ := mem_erase.mp hi
      obtain ⟨hne',hr⟩ := h a ha i hi hne.symm
      rcases hr with hr|hr
      · linarith
      · linarith [lt_of_le_of_ne (hmin i hi) hne', show 0 ≤ radius v z a from abs_nonneg _]
    have ht := tail_bound (notMem_erase a S) (t := 3) hd
    rw [insert_erase ha] at ht
    have hb := ht.trans (ih _ (erase_ssubset ha) (h.subset (erase_subset _ _)))
    have he := sum_weights h hs
    rw [← sum_erase_add _ _ ha] at he ⊢
    have hu := abs_sum_le_sum_abs (fun i => weight v z S i) (S.erase a)
    have hv := abs_le.mp (hu.trans (show ∑ i ∈ S.erase a, |weight v z S i| ≤ 1 by linarith))
    have hw : |weight v z S a| ≤ 2 := abs_le.mpr ⟨by linarith,by linarith⟩
    linarith

theorem expansion (h : separated v z S) (g : ℝ[X]) (hg : g.natDegree < S.card) :
    eval z g = ∑ i ∈ S, eval (v i) g * weight v z S i := by
  have hd : g.degree < ↑S.card := degree_le_natDegree.trans_lt (by exact_mod_cast hg)
  have he := congrArg (eval z) (Lagrange.eq_interpolate h.inj hd)
  simpa only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C, weight] using he

theorem interpolate_bound (h : separated v z S) (g : ℝ[X]) (hg : g.natDegree < S.card)
    {M : ℝ} (hM : 0 ≤ M) (hm : ∀ i ∈ S, |eval (v i) g| ≤ M) :
    |eval z g| ≤ 3*M := by
  rw [expansion h g hg]
  calc
    _ ≤ ∑ i ∈ S, |eval (v i) g * weight v z S i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ S, |weight v z S i| * M := sum_le_sum fun i hi => by
      rw [abs_mul,mul_comm]; exact mul_le_mul_of_nonneg_left (hm i hi) (abs_nonneg _)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (norm_bound h) hM

end HeckeShadow.Radial
end
end
-- === Section: RadialCover ===
section
/- Greedy covering of small values of a polynomial by bands of radii.
All radii of the covering are distances to actual sample points. -/
noncomputable section
namespace HeckeShadow.Radial
open Finset Polynomial
open scoped Classical
variable {v : ℕ → ℝ} {z : ℝ} {S F : Finset ℕ}

/-- The interval of radii [r,4r), where r is measured to node a. -/
def inBand (v : ℕ → ℝ) (z : ℝ) (a i : ℕ) : Prop :=
  radius v z a ≤ radius v z i ∧ radius v z i < 4*radius v z a

theorem greedy (hp : ∀ i ∈ S, 0 < radius v z i) :
    ∃ T ⊆ S, separated v z T ∧ ∀ i ∈ S, ∃ a ∈ T, inBand v z a i := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases eq_empty_or_nonempty S with rfl|hs
    · exact ⟨∅,Subset.rfl, by simp [separated], by simp⟩
    obtain ⟨a,ha,hmin⟩ := S.exists_min_image (radius v z) hs
    let U := S.filter fun i => 4*radius v z a ≤ radius v z i
    have hsub : U ⊆ S := filter_subset _ _
    have hlt : U ⊂ S := ⟨hsub,fun h => by
      have h₁ := (mem_filter.mp (h ha)).2
      linarith [hp a ha]⟩
    obtain ⟨T,ht,hsep,hcov⟩ := ih U hlt (fun _ h => hp _ (hsub h))
    refine ⟨insert a T,insert_subset ha (ht.trans hsub),?_,?_⟩
    · have hn {i : ℕ} (hi : i ∈ T) : 4*radius v z a ≤ radius v z i :=
        (mem_filter.mp (ht hi)).2
      intro i hi' j hj' hij
      rcases mem_insert.mp hi' with rfl|hi <;> rcases mem_insert.mp hj' with rfl|hj
      · exact False.elim (hij rfl)
      · exact ⟨by linarith [hn hj,hp _ ha],Or.inl (hn hj)⟩
      · exact ⟨by linarith [hn hi,hp _ ha],Or.inr (hn hi)⟩
      · exact hsep i hi j hj hij
    · intro i hi
      rcases lt_or_ge (radius v z i) (4*radius v z a) with h|h
      · exact ⟨a,mem_insert_self _ _,hmin i hi,h⟩
      obtain ⟨b,hb,hc⟩ := hcov i (mem_filter.mpr ⟨hi,h⟩)
      exact ⟨b,mem_insert_of_mem hb,hc⟩

def large (v : ℕ → ℝ) (z : ℝ) (g : ℝ[X]) (F : Finset ℕ) :=
  F.filter fun i => |eval z g| ≤ 3*|eval (v i) g|

theorem small_cover (v : ℕ → ℝ) (z : ℝ) (g : ℝ[X]) (F : Finset ℕ) :
    ∃ T ⊆ F, T.card ≤ g.natDegree ∧ separated v z T ∧
      ∀ i ∈ F, i ∉ large v z g F → ∃ a ∈ T, inBand v z a i := by
  let S := F \ large v z g F
  have hs (i : ℕ) (hi : i ∈ S) : 3*|eval (v i) g| < |eval z g| := by
    obtain ⟨hf,hn⟩ := mem_sdiff.mp hi
    exact lt_of_not_ge fun h => hn (mem_filter.mpr ⟨hf,h⟩)
  have hpos : ∀ i ∈ S, 0 < radius v z i := by
    intro i hi
    apply abs_pos.mpr
    apply sub_ne_zero.mpr
    intro he
    have hh := hs i hi
    rw [he] at hh
    linarith [abs_nonneg (eval z g)]
  obtain ⟨T,ht,hsep,hcov⟩ := greedy hpos
  refine ⟨T,ht.trans sdiff_subset,?_,hsep,fun i hi h => hcov i (mem_sdiff.mpr ⟨hi,h⟩)⟩
  by_contra! hbig
  obtain ⟨i,hi,hmax⟩ := T.exists_max_image (fun i => |eval (v i) g|)
    (card_pos.mp (by omega))
  exact (hs i (ht hi)).not_ge (interpolate_bound hsep g hbig (abs_nonneg _) hmax)

theorem large_energy (v : ℕ → ℝ) (z : ℝ) (g : ℝ[X]) (F : Finset ℕ) :
    ((large v z g F).card:ℝ) * (eval z g)^2 ≤ 9 * ∑ i ∈ F, (eval (v i) g)^2 := by
  let A := large v z g F
  calc
    _ = ∑ _i ∈ A, (eval z g)^2 := by simp [A]
    _ ≤ ∑ i ∈ A, 9 * (eval (v i) g)^2 := by
      refine sum_le_sum fun i hi => ?_
      have h : |eval z g| ≤ 3*|eval (v i) g| := (mem_filter.mp hi).2
      have he := pow_le_pow_left₀ (abs_nonneg _) h 2
      rw [mul_pow, sq_abs, sq_abs] at he
      linarith
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _) (by norm_num)

end HeckeShadow.Radial
end
end
-- === Section: RadialSampling ===
section
/- Uniform perturbation estimate and a sampling theorem. A lower count in
each window suffices. No upper count or cancellation hypothesis is used. -/
noncomputable section
namespace HeckeShadow.Radial
open Finset Real
open scoped Classical

def close (m : ℕ) (s t : ℝ) : Prop := 8*(m:ℝ)^3*(s-t)^2 ≤ 1
def window (θ : ℕ → ℝ) (F : Finset ℕ) (m j : ℕ) :=
  F.filter fun p => close m (node m j) (θ p)

theorem energy_pos (m : ℕ) (c : ℕ → ℝ) : 0 ≤ energy m c := sum_nonneg fun _ _ => sq_nonneg _

theorem series_bound (m : ℕ) (c : ℕ → ℝ) (t : ℝ) :
    series m c t ^ 2 ≤ (m:ℝ) * energy m c := by
  refine (sum_mul_sq_le_sq_mul_sq (range m) c (fun i => wave i t)).trans ?_
  rw [mul_comm (m:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (energy_pos m c)
  calc
    _ ≤ ∑ _i ∈ range m, (1:ℝ) := sum_le_sum fun i _ => by
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (abs_cos_le_one _)
    _ = _ := by simp

theorem series_variation {m : ℕ} (c : ℕ → ℝ) {s t : ℝ} (h : close m s t) :
    (series m c s - series m c t)^2 ≤ energy m c / 8 := by
  have h₁ : (∑ i ∈ range m, (wave i s - wave i t)^2) ≤ 1/8 := by
    calc
      _ ≤ ∑ _i ∈ range m, ((m:ℝ)*|s-t|)^2 := by
        refine sum_le_sum fun i hi => ?_
        rw [← sq_abs]
        apply pow_le_pow_left₀ (abs_nonneg _)
        refine (abs_cos_sub_cos_le _ _).trans ?_
        rw [← mul_sub,abs_mul,Nat.abs_cast]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_range.mp hi).le) (abs_nonneg _)
      _ ≤ _ := by
        rw [sum_const,card_range,nsmul_eq_mul,mul_pow,sq_abs]
        unfold close at h
        linarith
  unfold series
  rw [← sum_sub_distrib]
  simp_rw [← mul_sub]
  refine (sum_mul_sq_le_sq_mul_sq (range m) c (fun i => wave i s - wave i t)).trans ?_
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left h₁ (energy_pos _ _)

theorem close_position {m : ℕ} (hm : 0 < m) {i : ℕ} {t : ℝ} (h : close m (node m i) t) :
    |((2*(i:ℝ)+1)*π) - 2*m*t| ≤ 1 := by
  have h₁ : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have he : (2*(i:ℝ)+1)*π - 2*m*t = 2*m*(node m i-t) := by
    unfold node
    field_simp
  rw [he]
  have hh : (2*(m:ℝ)*(node m i-t))^2 ≤ 1 := by
    unfold close at h
    refine le_trans ?_ h
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_right h₁ (sq_nonneg (m:ℝ))]
  nlinarith [sq_abs (2*(m:ℝ)*(node m i-t))]

theorem windows_disjoint (θ : ℕ → ℝ) (F : Finset ℕ) {m : ℕ} (hm : 0 < m) :
    (↑(range m) : Set ℕ).PairwiseDisjoint (window θ F m) := by
  intro i _ j _ hij
  apply Finset.disjoint_left.mpr
  intro p hi hj
  have h₁ := abs_le.mp (close_position hm (mem_filter.mp hi).2)
  have h₂ := abs_le.mp (close_position hm (mem_filter.mp hj).2)
  rcases lt_or_gt_of_ne hij with h|h
  · have hle : (i:ℝ)+1 ≤ j := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right hle pi_pos.le,pi_gt_three]
  · have hle : (j:ℝ)+1 ≤ i := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right hle pi_pos.le,pi_gt_three]

theorem single_window {θ : ℕ → ℝ} {F : Finset ℕ} {m j H : ℕ} (c : ℕ → ℝ)
    (hc : H ≤ (window θ F m j).card) :
    (H:ℝ)*(series m c (node m j)^2 - energy m c / 4) ≤
      2 * ∑ p ∈ window θ F m j, series m c (θ p)^2 := by
  obtain ⟨U,hu,hh⟩ := exists_subset_card_eq hc
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg hu fun _ _ _ => sq_nonneg _) (by norm_num))
  rw [← hh,← nsmul_eq_mul,← sum_const,mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hv := series_variation c (mem_filter.mp (hu hi)).2
  nlinarith [sq_nonneg (series m c (node m j) - 2*series m c (θ i))]

theorem sampling {θ : ℕ → ℝ} {F : Finset ℕ} {m K : ℕ} (hm : 0 < m)
    (hc : ∀ j ∈ range m, 8*K ≤ (window θ F m j).card) (c : ℕ → ℝ) (u : ℝ) :
    (K:ℝ) * series m c u ^ 2 ≤ ∑ p ∈ F, series m c (θ p)^2 := by
  let W := window θ F m
  have hs : (range m).biUnion W ⊆ F :=
    biUnion_subset.mpr fun _ _ => filter_subset _ _
  have hh := sum_le_sum (s:=range m) fun j hj => single_window c (hc j hj)
  rw [← mul_sum, sum_sub_distrib, sum_const,card_range,nsmul_eq_mul,← mul_sum,
    ← sum_biUnion (windows_disjoint θ F hm)] at hh
  push_cast at hh
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => sq_nonneg _)
  have hg := mul_le_mul_of_nonneg_left (grid_lower m c) (Nat.cast_nonneg (α:=ℝ) K)
  have hb := mul_le_mul_of_nonneg_left (series_bound m c u) (Nat.cast_nonneg (α:=ℝ) K)
  unfold W
  linarith

end HeckeShadow.Radial
end
end
-- === Section: Repair ===
section
/- Delete one low-influence endpoint of each residual pair. Preserving twice the
degree in the first step lets us use the entire retained support for correction. -/
noncomputable section
namespace HeckeShadow.Partial
open Finset
open scoped Classical

def row (D : ℕ) (p : ℕ) (j : Fin (D+1)) := value p ^ j.val

def sqMass (F : Finset ℕ) (f : ℕ → ℝ) := ∑ p ∈ F, Real.log p * (f p)^2

def light (F : Finset ℕ) (D r p : ℕ) : Prop :=
  ∀ L : (Fin (D+1) → ℝ) →L[ℝ] ℝ, ∀ q ∈ F,
    6 * r * |Real.log p * L (row D p)| * |L (row D q)| ≤
      sqMass F (fun i => L (row D i))

def matched (F : Finset ℕ) (d : ℕ) (h : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, k ≤ d →
    (∑ p ∈ F, h p * Real.log p * value p^k) =
      ∑ p ∈ F, Real.log p * value p^k

theorem squares {F : Finset ℕ} {D : ℕ} {h : ℕ → ℝ} (hm : matched F (2*D) h)
    (L : (Fin (D+1) → ℝ) →L[ℝ] ℝ) :
    (∑ p ∈ F, h p * Real.log p * (L (row D p))^2) =
      sqMass F (fun i => L (row D i)) := by
  have rep (p : ℕ) : L (row D p) = ∑ j : Fin (D+1), value p ^ j.val * L (Pi.single j 1) := by
    have eq : row D p = ∑ j : Fin (D+1), value p ^ j.val • (Pi.single j 1 : Fin (D+1) → ℝ) := by
      ext k
      simp [Pi.single_apply, row]
    rw [eq]
    simp [map_sum]
  have swap (g : ℕ → Fin (D+1) → ℝ) :
      (∑ p ∈ F, ∑ j, g p j) = ∑ j, ∑ p ∈ F, g p j := sum_comm
  unfold sqMass
  simp only [rep, pow_two, Finset.sum_mul_sum]
  simp only [mul_sum]
  simp_rw [swap]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have e := congrArg (fun t : ℝ => t * (L (Pi.single i 1) * L (Pi.single j 1)))
    (hm (i.val + j.val) (by omega))
  simp only [sum_mul, pow_add] at e
  convert e using 1 <;> apply sum_congr rfl <;> intros <;> ring

private theorem point_mass {F : Finset ℕ} {D r p : ℕ} {h : ℕ → ℝ}
    (hp : p ∈ F) (hl : light F D r p) (hb : ∀ i, 0 ≤ h i ∧ h i ≤ 2)
    (hm : matched F (2*D) h) (L : (Fin (D+1) → ℝ) →L[ℝ] ℝ) :
    3 * r * (h p * |Real.log p * L (row D p)|) ≤
      ∑ i ∈ F, h i * |Real.log i * L (row D i)| := by
  obtain ⟨q,hq,hmax⟩ := F.exists_max_image (fun i => |L (row D i)|) ⟨p,hp⟩
  have h₀ (i : ℕ) : 0 ≤ h i * |Real.log i * L (row D i)| :=
    mul_nonneg (hb i).1 (abs_nonneg _)
  by_cases hz : |L (row D q)| = 0
  · have he := abs_eq_zero.mp (le_antisymm ((hmax p hp).trans_eq hz) (abs_nonneg _))
    rw [he, mul_zero, abs_zero, mul_zero, mul_zero]
    exact sum_nonneg fun i _ => h₀ i
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hz))
  calc
    _ ≤ 6 * r * |Real.log p * L (row D p)| * |L (row D q)| := by
      have hv := mul_le_mul_of_nonneg_left (hb p).2
        (show 0 ≤ 3 * (r:ℝ) * |Real.log p * L (row D p)| * |L (row D q)| by positivity)
      linarith
    _ ≤ _ := hl L q hq
    _ = ∑ i ∈ F, h i * Real.log i * (L (row D i))^2 := (squares hm L).symm
    _ ≤ _ := by
      rw [sum_mul]
      apply sum_le_sum
      intro i hi
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hmax i hi) (h₀ i))
      simp only [abs_mul, abs_of_nonneg (Real.log_natCast_nonneg i), mul_assoc,
        ← pow_two, sq_abs, le_refl]

private theorem deletion_budget {F Z : Finset ℕ} {D r : ℕ} {h : ℕ → ℝ}
    (hr : 0 < r) (hz : Z.card ≤ r) (hl : ∀ p ∈ F ∩ Z, light F D r p)
    (hb : ∀ i, 0 ≤ h i ∧ h i ≤ 2) (hm : matched F (2*D) h)
    (L : (Fin (D+1) → ℝ) →L[ℝ] ℝ) :
    2 * (∑ p ∈ F ∩ Z, h p * |Real.log p * L (row D p)|) ≤
      ∑ p ∈ F \ Z, h p * |Real.log p * L (row D p)| := by
  let g (i : ℕ) := h i * |Real.log i * L (row D i)|
  have hn : 0 ≤ ∑ p ∈ F, g p := sum_nonneg fun i _ => mul_nonneg (hb i).1 (abs_nonneg _)
  have hs : 3 * (r:ℝ) * (∑ p ∈ F ∩ Z, g p) ≤ (r:ℝ) * ∑ p ∈ F, g p := by
    rw [mul_sum]
    calc
      _ ≤ ∑ _p ∈ F ∩ Z, ∑ i ∈ F, g i := sum_le_sum fun p hp =>
        point_mass (mem_inter.mp hp).1 (hl p hp) hb hm L
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card inter_subset_right |>.trans hz)) hn
  change 2 * (∑ p ∈ F ∩ Z, g p) ≤ ∑ p ∈ F \ Z, g p
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < r by positivity)
  rw [← sum_inter_add_sum_sdiff F Z g] at hs
  linarith

theorem repair_light {F Z : Finset ℕ} {D r : ℕ} {h : ℕ → ℝ}
    (hr : 0 < r) (hz : Z.card ≤ r) (hl : ∀ p ∈ F ∩ Z, light F D r p)
    (hb : ∀ i, 0 ≤ h i ∧ h i ≤ 2) (hm : matched F (2*D) h) :
    ∃ g : ℕ → ℝ, (∀ i, 0 ≤ g i ∧ g i ≤ 3) ∧ (∀ i, h i = 0 → g i = 0) ∧
      (∀ i ∈ Z, g i = 0) ∧ matched F D g := by
  let T : (ℕ → ℝ) →ₗ[ℝ] (Fin (D+1) → ℝ) :=
    { toFun := fun b => ∑ p ∈ F \ Z, (b p * h p * Real.log p) • row D p
      map_add' := by intro x y; simp [add_mul, add_smul, sum_add_distrib]
      map_smul' := by intro t x; simp [mul_assoc, smul_sum, mul_smul] }
  have hc : Continuous T := by
    change Continuous (fun b : ℕ → ℝ => ∑ p ∈ F \ Z, (b p * h p * Real.log p) • row D p)
    fun_prop
  let K := Set.Icc (fun _ : ℕ => (-1:ℝ)) (fun _ => (1:ℝ))
  let y := (2:ℝ) • ∑ p ∈ F ∩ Z, (h p * Real.log p) • row D p
  have hy : y ∈ T '' K := by
    by_contra hn
    obtain ⟨L,u,hu,hu'⟩ := geometric_hahn_banach_closed_point
      ((convex_Icc (𝕜 := ℝ) _ _).linear_image T) (isCompact_Icc.image hc).isClosed hn
    let b := fun p : ℕ => if 0 ≤ Real.log p * L (row D p) then (1:ℝ) else -1
    have hb' : b ∈ K := by
      constructor <;> intro p <;> simp only [b] <;> split <;> norm_num
    have hle : L y ≤ L (T b) := by
      calc
        L y ≤ 2 * ∑ p ∈ F ∩ Z, h p * |Real.log p * L (row D p)| := by
          simp only [y,map_smul,map_sum,smul_eq_mul]
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply sum_le_sum
          intro p _
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (le_abs_self _) (hb p).1
        _ ≤ _ := deletion_budget hr hz hl hb hm L
        _ = L (T b) := by
          change _ = L (∑ p ∈ F \ Z, (b p * h p * Real.log p) • row D p)
          rw [map_sum]
          apply sum_congr rfl
          intro p _
          rw [map_smul,smul_eq_mul]
          unfold b
          split
          · rw [abs_of_nonneg (by assumption)]; ring
          · rw [abs_of_neg (by linarith)]; ring
    exact (not_lt_of_ge hle) ((hu _ ⟨b,hb',rfl⟩).trans hu')
  obtain ⟨b,hb',he⟩ := hy
  let g (p : ℕ) := if p ∈ Z then 0 else h p + b p * h p / 2
  refine ⟨g,?_,fun i hi => by simp [g,hi],fun i hi => by simp [g,hi],?_⟩
  · intro i
    have hlb : -1 ≤ b i := hb'.1 i
    have hub : b i ≤ 1 := hb'.2 i
    have low := mul_le_mul_of_nonneg_right hlb (hb i).1
    have high := mul_le_mul_of_nonneg_right hub (hb i).1
    unfold g
    split <;> constructor <;> linarith [(hb i).1,(hb i).2]
  · intro k hk
    have heq := congrFun he ⟨k,Nat.lt_succ_of_le hk⟩
    change (∑ p ∈ F \ Z, (b p * h p * Real.log p) • row D p) _ = _ at heq
    simp only [y,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,row] at heq
    rw [← hm k (by omega), ← sum_inter_add_sum_sdiff F Z, ← sum_inter_add_sum_sdiff F Z
      (fun p => h p * Real.log p * value p^k)]
    have hzero : (∑ p ∈ F ∩ Z, g p * Real.log p * value p^k) = 0 :=
      sum_eq_zero fun p hp => by simp [g,(mem_inter.mp hp).2]
    have hrest : (∑ p ∈ F \ Z, g p * Real.log p * value p^k) =
        (∑ p ∈ F \ Z, h p * Real.log p * value p^k) +
        (∑ p ∈ F \ Z, b p * h p * Real.log p * value p^k) / 2 := by
      rw [sum_div, ← sum_add_distrib]
      apply sum_congr rfl
      intro p hp
      rw [show g p = h p + b p * h p / 2 from ite_eq_right (mem_sdiff.mp hp).2]
      ring
    linarith

def tag (p : ℕ) : Fin 30 := ⟨p % 30, Nat.mod_lt _ (by decide)⟩

def canDrop (n p : ℕ) : Prop :=
  light (cls (central n) (tag p)) (deg n) (8*(2*deg n+1)) p

/-- Every reflected edge (including a loop) has an endpoint of low influence. -/
def edgeTest (n : ℕ) : Prop :=
  ∀ p ∈ central n, n-p ∈ central n → canDrop n p ∨ canDrop n (n-p)

theorem goal_of_edgeTest {n : ℕ} (hn : 93 ≤ n) (ht : edgeTest n) : GoalAt n := by
  let r := 8*(2*deg n+1)
  have hr : 0 < r := by unfold r; omega
  obtain ⟨h,hb,hs,_,_,hc,hm⟩ :=
    partial_shadow n (2*deg n) hn (fun p => Real.log p) value
  let pick (p : ℕ) := if canDrop n p then p else n-p
  let Z := (leftover n h).image pick
  have hz : Z.card ≤ r := card_image_le.trans (hc.trans (allowance_le _ _))
  have hsmall (p : ℕ) (hp : p ∈ Z) : canDrop n p := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    obtain ⟨hip,_,hne⟩ := mem_filter.mp hi
    have hq : n-i ∈ central n := by
      by_contra hu
      exact hne (mul_eq_zero_of_right _ (hs _ hu))
    unfold pick
    split
    · assumption
    · exact (ht i hip hq).resolve_left (by assumption)
  have hall (a : Fin 30) (p : ℕ) (hp : p ∈ cls (central n) a ∩ Z) :
      light (cls (central n) a) (deg n) r p := by
    obtain ⟨hpa,hpz⟩ := mem_inter.mp hp
    have ha : tag p = a := Fin.ext (mem_filter.mp hpa).2
    have hlight := hsmall p hpz
    unfold canDrop at hlight
    rw [ha] at hlight
    exact hlight
  choose g hg hsub hdel hmatch using fun a => repair_light hr hz (hall a) hb (hm a)
  let H (p : ℕ) := g (tag p) p
  have support (p : ℕ) (hp : p ∉ central n) : H p = 0 := hsub _ p (hs p hp)
  have ordered (p : ℕ) (hp : p ∈ central n) (hle : p ≤ n-p) :
      H p * H (n-p) = 0 := by
    by_cases hzero : h p * h (n-p) = 0
    · rcases mul_eq_zero.mp hzero with hv|hv
      · exact mul_eq_zero_of_left (hsub _ _ hv) _
      · exact mul_eq_zero_of_right _ (hsub _ _ hv)
    have hz' : pick p ∈ Z := mem_image_of_mem pick (mem_filter.mpr ⟨hp,hle,hzero⟩)
    unfold pick at hz'
    split at hz'
    · exact mul_eq_zero_of_left (hdel _ _ hz') _
    · exact mul_eq_zero_of_right _ (hdel _ _ hz')
  refine ⟨H,fun p => hg _ p,support,?_,?_⟩
  · intro p hp
    by_cases hq : n-p ∈ central n
    · rcases le_total p (n-p) with hle|hle
      · exact ordered p hp hle
      have hpn := (mem_Icc.mp (mem_filter.mp hp).1).2
      have eq : n-(n-p) = p := by omega
      have hprod := ordered (n-p) hq (by omega)
      rw [eq,mul_comm] at hprod
      exact hprod
    · rw [support _ hq,mul_zero]
  · intro a k hk
    refine Eq.trans (sum_congr rfl ?_) (hmatch a k hk)
    intro p hp
    have ha : tag p = a := Fin.ext (mem_filter.mp hp).2
    simp only [H,ha]

theorem failure_heavy_pair {n : ℕ} (hn : 93 ≤ n) (hf : ¬ GoalAt n) :
    ∃ p ∈ central n, n-p ∈ central n ∧ ¬ canDrop n p ∧ ¬ canDrop n (n-p) := by
  have he : ¬ edgeTest n := fun h => hf (goal_of_edgeTest hn h)
  unfold edgeTest at he
  push Not at he
  exact he

end HeckeShadow.Partial
end
end
-- === Section: Volume ===
section
/-
Absolute minors, counted on ordered tuples including repetitions.
This is k! times the corresponding unordered volume. Using both
numerator and denominator at the same k removes the factorial.
-/
noncomputable section
namespace HeckeVolume
open Finset Matrix

variable {k : ℕ}

def tuples (k : ℕ) (P : Finset ℕ) : Finset (Fin k → ℕ) :=
  Fintype.piFinset fun _ => P

def rows (v : ℕ → Fin k → ℝ) (x : Fin k → ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i => v (x i)

def minor (v : ℕ → Fin k → ℝ) (x : Fin k → ℕ) : ℝ := |(rows v x).det|

def vol (v : ℕ → Fin k → ℝ) (P : Finset ℕ) : ℝ :=
  ∑ x ∈ tuples k P, minor v x

theorem exchange (v : ℕ → Fin k → ℝ) (x : Fin k → ℕ) (p : ℕ) (c : Fin k → ℝ) :
    minor v x * |v p ⬝ᵥ c| ≤
      ∑ j, minor v (Function.update x j p) * |v (x j) ⬝ᵥ c| := by
  let M := rows v x
  have eq (j : Fin k) : M.updateRow j (v p) = rows v (Function.update x j p) := by
    ext i l
    by_cases hi : i = j
    · subst i; simp [rows]
    · simp [M,rows,hi]
  have iden : M.det * (v p ⬝ᵥ c) = ∑ j, (M.updateRow j (v p)).det * (v (x j) ⬝ᵥ c) := by
    have hc := Mᵀ.mulVec_cramer (v p)
    rw [mulVec_transpose, det_transpose] at hc
    calc
      _ = (M.det • v p) ⬝ᵥ c := (smul_dotProduct _ _ _).symm
      _ = Mᵀ.cramer (v p) ⬝ᵥ (M *ᵥ c) := by rw [← hc, dotProduct_mulVec]
      _ = _ := by
        unfold dotProduct
        apply sum_congr rfl
        intro j _
        rw [cramer_transpose_apply]
        rfl
  change |M.det| * _ ≤ _
  rw [← abs_mul, iden]
  apply (abs_sum_le_sum_abs _ _).trans_eq
  exact sum_congr rfl fun j _ => by rw [abs_mul, eq]; rfl

theorem replace_sum (P : Finset ℕ) (p : ℕ) (hp : p ∈ P) (j : Fin k)
    (g : (Fin k → ℕ) → ℝ) (f : ℕ → ℝ) :
    (∑ x ∈ tuples k P, g (Function.update x j p) * f (x j)) =
    ∑ x ∈ tuples k P, if x j = p then g x * (∑ i ∈ P, f i) else 0 := by
  have update_mem (x : Fin k → ℕ) (hx : x ∈ tuples k P) (i : ℕ) (hi : i ∈ P) :
      Function.update x j i ∈ tuples k P := by
    apply Fintype.mem_piFinset.mpr
    intro l
    by_cases h : l = j
    · subst l; simpa using hi
    · rw [Function.update_of_ne h]; exact Fintype.mem_piFinset.mp hx l
  rw [← sum_filter]
  simp_rw [mul_sum]
  rw [← sum_product']
  refine sum_bij' (fun x _ => (Function.update x j p, x j))
    (fun y _ => Function.update y.1 j y.2) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    exact mem_product.mpr ⟨mem_filter.mpr ⟨update_mem x hx p hp, by simp⟩,
      Fintype.mem_piFinset.mp hx j⟩
  · intro y hy
    obtain ⟨h1,h2⟩ := mem_product.mp hy
    exact update_mem _ (mem_filter.mp h1).1 _ h2
  · intro x _; simp
  · rintro ⟨x,q⟩ h
    have he : x j = p := (mem_filter.mp (mem_product.mp h).1).2
    simp [← he]
  · intros; rfl

theorem count_once (v : ℕ → Fin k → ℝ) (p : ℕ) (x : Fin k → ℕ) :
    (∑ j, if x j = p then minor v x else 0) =
    if (∀ j, x j ≠ p) then 0 else minor v x := by
  by_cases h : ∀ j, x j ≠ p
  · simp [h]
  rw [ite_eq_right h]
  push Not at h
  obtain ⟨j,hj⟩ := h
  rw [sum_eq_single_of_mem j (mem_univ _), ite_eq_left hj]
  intro i _ hij
  split
  · rename_i hi
    have eq : rows v x i = rows v x j := by change v (x i) = v (x j); rw [hi,hj]
    simp [minor, Matrix.det_zero_of_row_eq hij eq]
  · rfl

theorem sensitivity (P : Finset ℕ) (p : ℕ) (hp : p ∈ P) (v : ℕ → Fin k → ℝ)
    (c : Fin k → ℝ) :
    vol v P * |v p ⬝ᵥ c| ≤
      (vol v P - vol v (P.erase p)) * ∑ i ∈ P, |v i ⬝ᵥ c| := by
  have he : tuples k (P.erase p) = (tuples k P).filter (fun x => ∀ j, x j ≠ p) := by
    ext x
    simp only [tuples, Fintype.mem_piFinset, mem_erase, mem_filter, forall_and, and_comm]
  unfold vol
  rw [he, sum_filter, ← sum_sub_distrib, sum_mul, sum_mul]
  apply le_trans (sum_le_sum fun x _ => exchange v x p c)
  rw [sum_comm]
  simp_rw [replace_sum P p hp _ (minor v) (fun i => |v i ⬝ᵥ c|)]
  rw [sum_comm]
  apply le_of_eq
  apply sum_congr rfl
  intro x _
  have aux (j : Fin k) (a : ℝ) :
      (if x j = p then minor v x * a else 0) =
        (if x j = p then minor v x else 0) * a := by split <;> simp
  simp_rw [aux]
  rw [← sum_mul, count_once]
  split <;> simp

theorem log_step (P : Finset ℕ) (p : ℕ) (hp : p ∈ P) (v : ℕ → Fin k → ℝ)
    (h₀ : 0 < vol v (P.erase p)) (h₁ : 0 < vol v P) (c : Fin k → ℝ) :
    |v p ⬝ᵥ c| ≤
      (Real.log (vol v P) - Real.log (vol v (P.erase p))) * ∑ i ∈ P, |v i ⬝ᵥ c| := by
  have h := Real.log_le_sub_one_of_pos (div_pos h₀ h₁)
  rw [Real.log_div h₀.ne' h₁.ne'] at h
  have hs : (vol v P - vol v (P.erase p)) / vol v P ≤
      Real.log (vol v P) - Real.log (vol v (P.erase p)) := by
    rw [sub_div, div_self h₁.ne']
    linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hs (sum_nonneg fun i _ => abs_nonneg _))
  rw [div_mul_eq_mul_div, le_div_iff₀ h₁, mul_comm]
  exact sensitivity P p hp v c

def powers (k : ℕ) (x : ℕ → ℝ) (p : ℕ) (i : Fin k) : ℝ := x p ^ (i : ℕ)

theorem powers_pos (P : Finset ℕ) (x : ℕ → ℝ) (u : Fin k → ℕ)
    (hu : ∀ i, u i ∈ P) (hx : Function.Injective (x ∘ u)) :
    0 < vol (powers k x) P := by
  refine sum_pos' (fun i _ => abs_nonneg _) ⟨u, Fintype.mem_piFinset.mpr hu, ?_⟩
  exact abs_pos.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hx)

-- One logarithm per scan once a nonsingular minor exists.
theorem log_scan (v : ℕ → Fin k → ℝ) (P : ℕ → Finset ℕ) (p : ℕ → ℕ) (n : ℕ)
    (hpos : ∀ j ≤ n, 0 < vol v (P j))
    (hmem : ∀ j < n, p j ∈ P (j+1)) (herase : ∀ j < n, (P (j+1)).erase (p j) = P j)
    (c : ℕ → Fin k → ℝ)
    (hnorm : ∀ j < n, (∑ i ∈ P (j+1), |v i ⬝ᵥ c j|) ≤ 1) :
    (∑ j ∈ range n, |v (p j) ⬝ᵥ c j|) ≤ Real.log (vol v (P n)) - Real.log (vol v (P 0)) := by
  let f j := Real.log (vol v (P j))
  change _ ≤ f n - f 0
  rw [← sum_range_sub f]
  apply sum_le_sum
  intro j hj
  have hjn := mem_range.mp hj
  have h₀ : 0 < vol v ((P (j+1)).erase (p j)) := by
    rw [herase j hjn]; exact hpos j hjn.le
  have h := log_step _ _ (hmem j hjn) v h₀ (hpos _ hjn) (c j)
  rw [herase j hjn] at h
  have hm : vol v (P j) ≤ vol v (P (j+1)) := by
    rw [← herase j hjn]
    exact sum_le_sum_of_subset_of_nonneg
      (fun u hu => Fintype.mem_piFinset.mpr fun i => mem_of_mem_erase (Fintype.mem_piFinset.mp hu i))
      (fun _ _ _ => abs_nonneg _)
  exact h.trans (mul_le_of_le_one_right
    (sub_nonneg.mpr (Real.log_le_log (hpos _ hjn.le) hm)) (hnorm j hjn))

end HeckeVolume
end
end
-- === Section: Certificate ===
section
/- A sufficient test using only equality of labels and absolute determinants.
For simultaneous applications, the witness may be a subset of a residue class
and the dimension can be larger than required. -/
noncomputable section
namespace HeckeShadow.Partial
open Finset HeckeVolume Matrix
open scoped Classical

def threshold (D : ℕ) : ℕ := (12 * (8 * (2*D+1)))^2

def certified (D : ℕ) (F : Finset ℕ) (p : ℕ) : Prop :=
  threshold D ≤ (F.filter fun i => value i = value p).card ∨
    ∃ S ⊆ F, p ∈ S ∧ ∃ k : ℕ, 2*D+1 ≤ k ∧
      let v := powers k value
      0 < vol v S ∧ (threshold D : ℝ) * (vol v S - vol v (S.erase p)) ≤ vol v S

theorem square_coeff {D k : ℕ} (hk : 2*D+1 ≤ k)
    (L : (Fin (D+1) → ℝ) →L[ℝ] ℝ) :
    ∃ c : Fin k → ℝ, ∀ p, powers k value p ⬝ᵥ c = (L (row D p))^2 := by
  let index (i j : Fin (D+1)) : Fin k := ⟨i.val+j.val,by omega⟩
  let a (i : Fin (D+1)) := L (Pi.single i 1)
  refine ⟨∑ i, ∑ j, Pi.single (index i j) (a i * a j),?_⟩
  intro p
  have rep : L (row D p) = ∑ i : Fin (D+1), value p ^ i.val * a i := by
    have eq : row D p = ∑ i : Fin (D+1), value p ^ i.val • (Pi.single i 1 : Fin (D+1) → ℝ) := by
      ext i
      simp [Pi.single_apply,row]
    rw [eq]
    simp [a,map_sum]
  rw [rep,pow_two,Finset.sum_mul_sum]
  simp only [dotProduct_sum,dotProduct_single,powers,index,pow_add]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem square_le {D : ℕ} {F : Finset ℕ} {p : ℕ} (h : certified D F p)
    (L : (Fin (D+1) → ℝ) →L[ℝ] ℝ) :
    (threshold D:ℝ) * L (row D p)^2 ≤ ∑ i ∈ F, L (row D i)^2 := by
  rcases h with ha|⟨S,hs,hp,k,hk,hpos,hvol⟩
  · let A := F.filter fun i => value i = value p
    calc
      _ ≤ (A.card:ℝ) * L (row D p)^2 :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha) (sq_nonneg _)
      _ = ∑ _i ∈ A, L (row D p)^2 := by simp
      _ = ∑ i ∈ A, L (row D i)^2 := by
        apply sum_congr rfl
        intro i hi
        have he : row D i = row D p := by ext j; simp [row,(mem_filter.mp hi).2]
        rw [he]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
  · obtain ⟨c,hc⟩ := square_coeff hk L
    let v := powers k value
    have hv := sensitivity S p hp (powers k value) c
    simp only [hc, abs_pow, sq_abs] at hv
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => sq_nonneg _)
    apply le_of_mul_le_mul_left _ hpos
    calc
      _ = (threshold D:ℝ) * (vol v S * (L (row D p))^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (threshold D))
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hvol (sum_nonneg fun _ _ => sq_nonneg _)

theorem log_ratio {n p i : ℕ} (hn : 93 ≤ n)
    (hp : p ∈ central n) (hi : i ∈ central n) : Real.log p / 2 ≤ Real.log i := by
  have h₁ := (mem_Icc.mp (mem_filter.mp hp).1).2
  have h₂ := (mem_Icc.mp (mem_filter.mp hi).1).1
  have hpi : (p:ℝ) ≤ (i:ℝ)^2 := by
    exact_mod_cast (show p ≤ i^2 by nlinarith [show p ≤ 2*i by omega, show 2 ≤ i by omega])
  have hlog := Real.log_le_log (show (0:ℝ) < p by exact_mod_cast (mem_filter.mp hp).2.pos) hpi
  rw [Real.log_pow] at hlog
  push_cast at hlog
  linarith

theorem canDrop_of_certified {n p : ℕ} (hn : 93 ≤ n) (hp : p ∈ central n)
    (hc : certified (deg n) (cls (central n) (tag p)) p) : canDrop n p := by
  intro L q hq
  let r := 8 * (2*deg n+1)
  let F := cls (central n) (tag p)
  let f i := L (row (deg n) i)
  have ha : (12 * (r:ℝ) * |f p|)^2 ≤ ∑ i ∈ F, f i ^ 2 := by
    have hs := square_le hc L
    rw [show threshold (deg n) = (12*r)^2 by rfl] at hs
    push_cast at hs
    rw [mul_pow,sq_abs]
    exact hs
  have hb : |f q|^2 ≤ ∑ i ∈ F, f i ^ 2 := by
    rw [sq_abs]
    exact single_le_sum (f := fun i => f i ^ 2) (fun i _ => sq_nonneg _) hq
  have prod : 12 * (r:ℝ) * |f p| * |f q| ≤ ∑ i ∈ F, f i ^ 2 := by
    nlinarith [sq_nonneg (12 * (r:ℝ) * |f p| - |f q|)]
  change 6 * (r:ℝ) * |Real.log p * f p| * |f q| ≤ ∑ i ∈ F, Real.log i * f i ^ 2
  rw [abs_mul,abs_of_nonneg (Real.log_natCast_nonneg _)]
  calc
    _ = Real.log p / 2 * (12 * (r:ℝ) * |f p| * |f q|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left prod (div_nonneg (Real.log_natCast_nonneg p) (by norm_num))
    _ ≤ _ := by
      rw [mul_sum]
      exact sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_right (log_ratio hn hp (mem_filter.mp hi).1) (sq_nonneg _)

def exceptions (n : ℕ) := (central n).filter fun p =>
  ¬ certified (deg n) (cls (central n) (tag p)) p

theorem failure_sum {n : ℕ} (hn : 93 ≤ n) (hf : ¬ GoalAt n) :
    ∃ p ∈ exceptions n, ∃ q ∈ exceptions n, p + q = n := by
  obtain ⟨p,hp,hq,hp',hq'⟩ := failure_heavy_pair hn hf
  have hu := (mem_Icc.mp (mem_filter.mp hp).1).2
  exact ⟨p,mem_filter.mpr ⟨hp,mt (canDrop_of_certified hn hp) hp'⟩,
    n-p,mem_filter.mpr ⟨hq,mt (canDrop_of_certified hn hq) hq'⟩,by omega⟩

/-- A shared set of exceptional primes controls all the failures in a block. -/
theorem failures_in_block (I W : Finset ℕ) (hi : ∀ n ∈ I, 93 ≤ n)
    (hw : ∀ n ∈ I, exceptions n ⊆ W) :
    (I.filter fun n => ¬ GoalAt n).card ≤ W.card ^ 2 := by
  let pairs := (W ×ˢ W).image (fun pq => pq.1 + pq.2)
  have hs : (I.filter fun n => ¬ GoalAt n) ⊆ pairs := by
    intro n hn
    obtain ⟨hn,hf⟩ := mem_filter.mp hn
    obtain ⟨p,hp,q,hq,he⟩ := failure_sum (hi n hn) hf
    exact mem_image.mpr ⟨(p,q),mem_product.mpr ⟨hw n hn hp,hw n hn hq⟩,he⟩
  refine (card_le_card hs).trans (card_image_le.trans ?_)
  rw [card_product,pow_two]

end HeckeShadow.Partial
end
end
-- === Section: RadialPeak ===
section
/- Failure of the deletion criterion forces a common polynomial peak at
two points in the same class. Their two exceptional counts multiply. -/
noncomputable section
namespace HeckeShadow.Radial
open Finset Polynomial Partial
open scoped Classical

def fibre (n p : ℕ) := cls (central n) (tag p)
def cap (n : ℕ) := 12 * (8 * (2*deg n+1))

theorem mem_fibre {n p : ℕ} (hp : p ∈ central n) : p ∈ fibre n p :=
  mem_filter.mpr ⟨hp,rfl⟩

theorem polynomial_row {D : ℕ} (L : (Fin (D+1) → ℝ) →L[ℝ] ℝ) :
    ∃ g : ℝ[X], g.natDegree ≤ D ∧ ∀ i, eval (value i) g = L (row D i) := by
  let g : ℝ[X] := ∑ j : Fin (D+1), C (L (Pi.single j 1)) * X ^ j.val
  refine ⟨g,?_,?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro j _
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ j.isLt)
  intro i
  have he : row D i = ∑ j : Fin (D+1), value i ^ j.val • (Pi.single j 1 : Fin (D+1) → ℝ) := by
    ext k
    simp [row,Pi.single_apply]
  rw [he,map_sum]
  simp only [g,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,map_smul,smul_eq_mul]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem peak {n p : ℕ} (hn : 93 ≤ n) (hp : p ∈ central n) (hd : ¬canDrop n p) :
    ∃ g : ℝ[X], g.natDegree ≤ deg n ∧ ∃ q ∈ fibre n p,
      (∑ i ∈ fibre n p, (eval (value i) g)^2) <
        (cap n:ℝ) * |eval (value p) g| * |eval (value q) g| := by
  unfold canDrop light at hd
  push Not at hd
  obtain ⟨L,q,hq,hl⟩ := hd
  obtain ⟨g,hg,he⟩ := polynomial_row L
  refine ⟨g,hg,q,hq,?_⟩
  simp only [he]
  let f i := L (row (deg n) i)
  have hlog := Real.log_pos (show 1 < (p:ℝ) by exact_mod_cast (mem_filter.mp hp).2.one_lt)
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ Real.log p / 2 by positivity)
  calc
    _ ≤ sqMass (fibre n p) f := by
      rw [mul_sum]
      exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
        (log_ratio hn hp (mem_filter.mp hi).1) (sq_nonneg _)
    _ < 6 * (↑(8 * (2*deg n+1) : ℕ) : ℝ) * |Real.log p * f p| * |f q| := hl
    _ = _ := by
      rw [abs_mul,abs_of_pos hlog]
      unfold cap f
      push_cast
      ring

theorem product_estimate {K E u w A B : ℝ} (he : 0 ≤ E)
    (h : E < K*|u| * |w|) (hb : 0 ≤ B)
    (hu : A*u^2 ≤ 9*E) (hw : B*w^2 ≤ 9*E) :
    A*B < (9*K)^2 := by
  have hpos : 0 < K*|u| * |w| := he.trans_lt h
  have hp : 0 < u^2*w^2 := by
    have hu' : u ≠ 0 := by rintro rfl; simp at hpos
    have hw' : w ≠ 0 := by rintro rfl; simp at hpos
    positivity
  apply lt_of_mul_lt_mul_right _ hp.le
  calc
    _ = A*u^2*(B*w^2) := by ring
    _ ≤ (9*E)^2 := by
      rw [sq (9*E)]
      exact mul_le_mul hu hw (by positivity) (by positivity)
    _ < (9*(K*|u| * |w|))^2 :=
      pow_lt_pow_left₀ (by linarith) (by positivity) (by decide)
    _ = _ := by simp only [mul_pow,sq_abs]; ring

theorem peak_product {n p : ℕ} (hn : 93 ≤ n) (hp : p ∈ central n) (hd : ¬canDrop n p) :
    ∃ g : ℝ[X], g.natDegree ≤ deg n ∧ ∃ q ∈ fibre n p,
      (large value (value p) g (fibre n p)).card *
      (large value (value q) g (fibre n p)).card < (9*cap n)^2 := by
  obtain ⟨g,hg,q,hq,h⟩ := peak hn hp hd
  refine ⟨g,hg,q,hq,?_⟩
  have hprod := product_estimate (E := ∑ i ∈ fibre n p, (eval (value i) g)^2)
    (sum_nonneg fun _ _ => sq_nonneg _) h (Nat.cast_nonneg _)
    (large_energy value (value p) g (fibre n p)) (large_energy value (value q) g (fibre n p))
  exact_mod_cast hprod

end HeckeShadow.Radial
end
end
-- === Section: RadialEndpoint ===
section
/- Conditions phrased only in terms of the geometry of the sample.
A reflection edge needs just one endpoint passing the product test. -/
noncomputable section
namespace HeckeShadow.Radial
open Finset Partial Filter
open scoped Classical

def outside (F : Finset ℕ) (p : ℕ) (T : Finset ℕ) :=
  F.filter fun i => ¬ ∃ a ∈ T, inBand value (value p) a i

theorem outside_pos {F : Finset ℕ} {p : ℕ} (hp : p ∈ F) (T : Finset ℕ) :
    1 ≤ (outside F p T).card := by
  apply card_pos.mpr
  refine ⟨p,mem_filter.mpr ⟨hp,?_⟩⟩
  rintro ⟨a,_,h₁,h₂⟩
  simp only [radius,sub_self,abs_zero] at h₁ h₂
  linarith

theorem outside_le (F : Finset ℕ) (p : ℕ) (g : Polynomial ℝ) :
    ∃ T ⊆ F, T.card ≤ g.natDegree ∧ separated value (value p) T ∧
      (outside F p T).card ≤ (large value (value p) g F).card := by
  obtain ⟨T,ht,hc,hs,hcov⟩ := small_cover value (value p) g F
  refine ⟨T,ht,hc,hs,card_le_card ?_⟩
  intro i hi
  obtain ⟨hi,h⟩ := mem_filter.mp hi
  exact Classical.byContradiction fun h' => h (hcov i hi h')

def narrow (n p : ℕ) : Prop :=
  ∃ q ∈ fibre n p, ∃ T ⊆ fibre n p, T.card ≤ deg n ∧ separated value (value p) T ∧
    ∃ U ⊆ fibre n p, U.card ≤ deg n ∧ separated value (value q) U ∧
      (outside (fibre n p) p T).card * (outside (fibre n p) q U).card < (9*cap n)^2

theorem narrow_of_blocked {n p : ℕ} (hn : 93 ≤ n) (hp : p ∈ central n)
    (hd : ¬canDrop n p) : narrow n p := by
  obtain ⟨g,hg,q,hq,h⟩ := peak_product hn hp hd
  obtain ⟨T,ht,htc,hts,hp'⟩ := outside_le (fibre n p) p g
  obtain ⟨U,hu,huc,hus,hq'⟩ := outside_le (fibre n p) q g
  exact ⟨q,hq,T,ht,htc.trans hg,hts,U,hu,huc.trans hg,hus,
    (Nat.mul_le_mul hp' hq').trans_lt h⟩

theorem failure_pair {n : ℕ} (hn : 93 ≤ n) (hf : ¬GoalAt n) :
    ∃ p ∈ central n, n-p ∈ central n ∧ narrow n p ∧ narrow n (n-p) := by
  obtain ⟨p,hp,hr,h₁,h₂⟩ := failure_heavy_pair hn hf
  exact ⟨p,hp,hr,narrow_of_blocked hn hp h₁,narrow_of_blocked hn hr h₂⟩

theorem centre_bound {n p : ℕ} (h : narrow n p) :
    ∃ T ⊆ fibre n p, T.card ≤ deg n ∧ (outside (fibre n p) p T).card < (9*cap n)^2 := by
  obtain ⟨q,hq,T,ht,htc,_,U,_,_,_,hb⟩ := h
  exact ⟨T,ht,htc,(Nat.le_mul_of_pos_right _ (outside_pos hq U)).trans_lt hb⟩

theorem class_bound {n p : ℕ} (hp : p ∈ central n) (h : narrow n p) :
    ∃ q ∈ fibre n p, ∃ U ⊆ fibre n p, U.card ≤ deg n ∧
      (outside (fibre n p) q U).card < 9*cap n := by
  obtain ⟨q,hq,T,ht,htc,_,U,hu,huc,_,hb⟩ := h
  rcases lt_or_ge (outside (fibre n p) p T).card (9*cap n) with h₁|h₁
  · exact ⟨p,mem_fibre hp,T,ht,htc,h₁⟩
  refine ⟨q,hq,U,hu,huc,lt_of_not_ge fun h₂ => hb.not_ge ?_⟩
  rw [sq]
  exact Nat.mul_le_mul h₁ h₂

/-- This version pays only a linear cost in the degree, at the expense of
checking every possible centre in the class. -/
def broad (F : Finset ℕ) (n : ℕ) : Prop :=
  ∀ q ∈ F, ∀ U ⊆ F, U.card ≤ deg n → 9*cap n ≤ (outside F q U).card

theorem goal_of_broad {n : ℕ} (hn : 93 ≤ n)
    (h : ∀ p ∈ central n, n-p ∈ central n →
      broad (fibre n p) n ∨ broad (fibre n (n-p)) n) : GoalAt n := by
  by_contra hf
  obtain ⟨p,hp,hr,h₁,h₂⟩ := failure_pair hn hf
  rcases h p hp hr with h|h
  · obtain ⟨q,hq,U,hu,hc,hb⟩ := class_bound hp h₁
    exact hb.not_ge (h q hq U hu hc)
  · obtain ⟨q,hq,U,hu,hc,hb⟩ := class_bound hr h₂
    exact hb.not_ge (h q hq U hu hc)

theorem goal_of_centres {n : ℕ} (hn : 93 ≤ n)
    (h : ∀ p ∈ central n, n-p ∈ central n → ¬narrow n p ∨ ¬narrow n (n-p)) : GoalAt n := by
  by_contra hf
  obtain ⟨p,hp,hr,h₁,h₂⟩ := failure_pair hn hf
  exact (h p hp hr).elim (· h₁) (· h₂)

end HeckeShadow.Radial
end
end
-- === Section: RadialNeighbours ===
section
/- At a point maximising |g| the outer interpolation nodes can be shared
by all nearby points. A single sample per outer scale suffices. -/
noncomputable section
namespace HeckeShadow.Radial
open Finset Polynomial Partial
open scoped Classical

variable {v : ℕ → ℝ} {z : ℝ} {S F : Finset ℕ} {a : ℕ}

/-- This inequality does not need separated radii. -/
theorem inner_estimate (hi : Set.InjOn v (insert a S : Finset ℕ))
    (ha : a ∉ S) (g : ℝ[X]) (hg : g.natDegree ≤ S.card)
    (hm : ∀ i ∈ S, |eval (v i) g| ≤ |eval z g|)
    (ht : (∑ i ∈ S, |weight v z (insert a S) i|) ≤ 1/2) :
    |eval z g| ≤ 3*|eval (v a) g| := by
  let T := insert a S
  let w := weight v z T
  have hsum : ∑ i ∈ T, w i = 1 := by
    unfold w weight
    rw [← eval_finsetSum,Lagrange.sum_basis hi (insert_nonempty a S),eval_one]
  have hdeg : g.natDegree < T.card := by rw [card_insert_of_notMem ha]; omega
  have he : eval z g = ∑ i ∈ T, eval (v i) g * w i := by
    have hd : g.degree < ↑T.card := degree_le_natDegree.trans_lt (by exact_mod_cast hdeg)
    have h := congrArg (eval z) (Lagrange.eq_interpolate hi hd)
    simpa only [Lagrange.interpolate_apply,eval_finsetSum,eval_mul,eval_C,w,weight,T] using h
  change ∑ i ∈ S, |w i| ≤ 1/2 at ht
  rw [sum_insert ha] at he hsum
  have hw : |w a| ≤ 3/2 := by
    have hv := abs_le.mp ((abs_sum_le_sum_abs w S).trans ht)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have ht' : |∑ i ∈ S, eval (v i) g * w i| ≤ |eval z g| * (1/2) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    apply le_trans _ (mul_le_mul_of_nonneg_left ht (abs_nonneg _))
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hm i hi) (abs_nonneg _)
  have hb := (congrArg abs he).le.trans (abs_add_le _ _)
  rw [abs_mul] at hb
  linarith [mul_le_mul_of_nonneg_left hw (abs_nonneg (eval (v a) g))]

def inner (v : ℕ → ℝ) (z : ℝ) (F S : Finset ℕ) :=
  F.filter fun a => ∀ i ∈ S, 7*radius v z a < radius v z i

theorem inner_large (hs : S ⊆ F) (hr : separated v z S)
    (g : ℝ[X]) (hg : g.natDegree ≤ S.card)
    (hm : ∀ i ∈ F, |eval (v i) g| ≤ |eval z g|) :
    inner v z F S ⊆ large v z g F := by
  intro a ha
  obtain ⟨ha,hd⟩ := mem_filter.mp ha
  have hne (i : ℕ) (hi : i ∈ S) : v a ≠ v i := by
    intro he
    have h := hd i hi
    unfold radius at h
    rw [he] at h
    linarith [abs_nonneg (v i-z)]
  have hna : a ∉ S := fun h => hne a h rfl
  have ht := tail_bound (v:=v) (z:=z) hna (t:=6)
    (fun i hi => by linarith [hd i hi])
  have hinj : Set.InjOn v (insert a S : Finset ℕ) := by
    intro i hi j hj hij
    rcases mem_insert.mp hi with hi|hi' <;> rcases mem_insert.mp hj with hj|hj'
    · exact hi.trans hj.symm
    · exact False.elim (hne j hj' (hi ▸ hij))
    · exact False.elim (hne i hi' (hj ▸ hij.symm))
    · exact hr.inj hi' hj' hij
  exact mem_filter.mpr ⟨ha,inner_estimate hinj hna g hg (fun i hi => hm i (hs hi))
    (by linarith [norm_bound hr])⟩

def supported (n : ℕ) (F : Finset ℕ) (q : ℕ) : Prop :=
  ∃ S ⊆ F, deg n ≤ S.card ∧ separated value (value q) S ∧
    9*cap n ≤ (inner value (value q) F S).card

theorem lonely_max {n p : ℕ} (hn : 93 ≤ n) (hp : p ∈ central n) (hd : ¬canDrop n p) :
    ∃ q ∈ fibre n p, ¬ supported n (fibre n p) q := by
  obtain ⟨g,hg,i,hi,h⟩ := peak hn hp hd
  let F := fibre n p
  obtain ⟨q,hq,hm⟩ := F.exists_max_image (fun j => |eval (value j) g|) ⟨i,hi⟩
  have hu : (∑ j ∈ F, (eval (value j) g)^2) < (cap n:ℝ) * (eval (value q) g)^2 := by
    apply h.trans_le
    rw [← sq_abs (eval (value q) g),sq,← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hm p (mem_fibre hp)) (Nat.cast_nonneg _))
      (hm i hi) (abs_nonneg _) (by positivity)
  refine ⟨q,hq,?_⟩
  rintro ⟨S,hs,hc,hr,hl⟩
  have hcard := hl.trans (card_le_card (inner_large hs hr g (hg.trans hc) hm))
  have ht : (9*(cap n:ℝ)) * (eval (value q) g)^2 ≤ 9 * ∑ j ∈ F, (eval (value j) g)^2 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard :
      (9:ℝ)*cap n ≤ (large value (value q) g F).card) (sq_nonneg _)).trans (large_energy _ _ _ _)
  linarith

def ready (n : ℕ) (F : Finset ℕ) : Prop := ∀ q ∈ F, supported n F q

theorem goal_of_neighbours {n : ℕ} (hn : 93 ≤ n)
    (h : ∀ p ∈ central n, n-p ∈ central n →
      ready n (fibre n p) ∨ ready n (fibre n (n-p))) : GoalAt n := by
  by_contra hf
  obtain ⟨p,hp,ht,h₁,h₂⟩ := failure_heavy_pair hn hf
  rcases h p hp ht with h|h
  · obtain ⟨q,hq,hq'⟩ := lonely_max hn hp h₁
    exact hq' (h q hq)
  · obtain ⟨q,hq,hq'⟩ := lonely_max hn ht h₂
    exact hq' (h q hq)

end HeckeShadow.Radial
end
end
-- === Section: RadialRational ===
section
/- A square-root-free comparison for distances of the signed normalised
coefficients. The factor of two is uniform even across a change of sign. -/
noncomputable section
namespace HeckeShadow.Radial
open Finset Partial

def squareLabel (p : ℕ) : ℚ := (coeffTau p:ℚ)^2 / (4 * (p:ℚ)^11)

def proxy (p i : ℕ) : ℚ :=
  let x := squareLabel p
  let y := squareLabel i
  if coeffTau p * coeffTau i ≤ 0 then 2*(x+y) else (x-y)^2/(x+y)

theorem squareLabel_eq (p : ℕ) : (squareLabel p : ℝ) = (value p)^2 := by
  have hpow : ((p:ℝ)^(11/2:ℝ))^2 = (p:ℝ)^11 := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg p)]
    norm_num
  unfold squareLabel value
  push_cast
  rw [div_pow,mul_pow,hpow]
  norm_num

theorem same_sign {x y : ℝ} (h : 0 < x*y) :
    (x-y)^2 ≤ (x^2-y^2)^2/(x^2+y^2) ∧ (x^2-y^2)^2/(x^2+y^2) ≤ 2*(x-y)^2 := by
  have hpos : 0 < x^2+y^2 := by nlinarith [sq_nonneg (x-y)]
  rw [le_div_iff₀ hpos,div_le_iff₀ hpos,show x^2-y^2=(x-y)*(x+y) by ring,mul_pow]
  constructor
  · exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
  · rw [mul_comm 2,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (x-y)]) (sq_nonneg _)

theorem proxy_bound {p i : ℕ} (hp : 0 < p) (hi : 0 < i) :
    radius value (value p) i ^ 2 ≤ (proxy p i:ℝ) ∧
    (proxy p i:ℝ) ≤ 2 * radius value (value p) i ^ 2 := by
  have hsign : value p * value i ≤ 0 ↔ coeffTau p * coeffTau i ≤ 0 := by
    unfold value
    rw [div_mul_div_comm, div_le_iff₀ (by positivity), zero_mul]
    exact_mod_cast Iff.rfl
  rw [radius,abs_sub_comm,sq_abs]
  unfold proxy
  dsimp only
  split
  · rename_i h
    push_cast
    rw [squareLabel_eq,squareLabel_eq]
    constructor <;> nlinarith [hsign.mpr h,sq_nonneg (value p + value i)]
  · rename_i h
    push_cast
    rw [squareLabel_eq,squareLabel_eq]
    exact same_sign (lt_of_not_ge (mt hsign.mp h))

/-- Strict comparison on the outer nodes also deals with coincident labels. -/
theorem proxy_gap {p i j : ℕ} (hp : 0 < p) (hi : 0 < i) (hj : 0 < j)
    {k : ℕ} (h : 2*(k:ℚ)^2 * proxy p i < proxy p j) :
    (k:ℝ) * radius value (value p) i < radius value (value p) j := by
  have ht : 2*(k:ℝ)^2 * (proxy p i:ℝ) < (proxy p j:ℝ) := by exact_mod_cast h
  have hs := (mul_le_mul_of_nonneg_left (proxy_bound hp hi).1
    (show 0 ≤ 2*(k:ℝ)^2 by positivity)).trans_lt (ht.trans_le (proxy_bound hp hj).2)
  have hs' : ((k:ℝ) * radius value (value p) i)^2 < radius value (value p) j ^ 2 := by
    rw [mul_pow]; linarith
  exact lt_of_not_ge (fun hr => hs'.not_ge (pow_le_pow_left₀ (abs_nonneg _) hr 2))

def anchors (p : ℕ) (S : Finset ℕ) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 32*proxy p i < proxy p j ∨ 32*proxy p j < proxy p i

def nearby (F : Finset ℕ) (p : ℕ) (S : Finset ℕ) :=
  F.filter fun a => ∀ i ∈ S, 98*proxy p a < proxy p i

def witness (n : ℕ) (F : Finset ℕ) (p : ℕ) : Prop :=
  ∃ S ⊆ F, deg n ≤ S.card ∧ anchors p S ∧ 864*(2*deg n+1) ≤ (nearby F p S).card

theorem rational_support {n p : ℕ} {F : Finset ℕ} (hf : F ⊆ central n) (hp : p ∈ F)
    (h : witness n F p) : supported n F p := by
  obtain ⟨S,hs,hc,ha,hm⟩ := h
  have pos {i : ℕ} (hi : i ∈ F) := (mem_filter.mp (hf hi)).2.pos
  have far {i j : ℕ} (hi : i ∈ S) (hj : j ∈ S) (h : 32*proxy p i < proxy p j) :
      4*radius value (value p) i < radius value (value p) j := by
    simpa using proxy_gap (pos hp) (pos (hs hi)) (pos (hs hj)) (k:=4) (by norm_num; exact h)
  refine ⟨S,hs,hc,?_,?_⟩
  · intro i hi j hj hij
    rcases ha i hi j hj hij with h|h
    · have ht := far hi hj h
      exact ⟨by linarith [show 0 ≤ radius value (value p) i from abs_nonneg _],Or.inl ht.le⟩
    · have ht := far hj hi h
      exact ⟨by linarith [show 0 ≤ radius value (value p) j from abs_nonneg _],Or.inr ht.le⟩
  · rw [show 9*cap n = 864*(2*deg n+1) by unfold cap; ring]
    refine hm.trans (card_le_card ?_)
    intro a ha
    obtain ⟨ha,hd⟩ := mem_filter.mp ha
    refine mem_filter.mpr ⟨ha,fun i hi => ?_⟩
    simpa using proxy_gap (pos hp) (pos ha) (pos (hs hi)) (k:=7) (by norm_num; exact hd i hi)

end HeckeShadow.Radial
end
end

end GoldbachCircleToolkit.HeckePoleLong
