/-
Pure-Mathlib prime-progression mod-4 power-series reductions, square-obstruction injectivity,
signed prime-pool sampling, energy, frame, and bit-budget toolkit.

Attribution: adapted from the contributor's own closed upstream PR
`CGandGameEngineLearner/goldbach-proofs#11346` (`Conjectures/Goldbach/PoleLong/`, Apache-2.0).
Full provenance lives in `docs/attribution.d/HeckePolePrimeKit.md`.
-/

import Mathlib
import GoldbachCircleToolkit.HeckePoleBaseKit
import GoldbachCircleToolkit.HeckePoleRepairRadialKit
import GoldbachCircleToolkit.HeckePoleScanKit

set_option linter.concreteInstances false

namespace GoldbachCircleToolkit.HeckePoleLong
-- === Section: PrimeJacobi ===
section
/- A mod-four power-series reduction for fourth and eighth powers over `ℤ⟦X⟧`. -/
noncomputable section
namespace HeckeShadow.Jacobi
open PowerSeries

theorem fourth_mod_two (f : ℤ⟦X⟧) :
    PowerSeries.map (Int.castRingHom (ZMod 2)) (f^4) =
      PowerSeries.map (Int.castRingHom (ZMod 2)) (expand 4 (by decide) f) := by
  let φ := Int.castRingHom (ZMod 2)
  have hs (g : (ZMod 2)⟦X⟧) : expand 2 (by decide) g = g^2 := by
    simpa only [ZMod.card] using FiniteField.PowerSeries.expand_card g
  rw [map_pow, map_expand]
  change (PowerSeries.map φ f)^(2*2) =
    expand (2*2) (by decide) (PowerSeries.map φ f)
  rw [expand_mul 2 (by decide) 2 (by decide),hs,hs,pow_mul]

theorem lift_two (f : ℤ⟦X⟧) :
    ∃ g : ℤ⟦X⟧, f^4 = expand 4 (by decide) f + C 2 * g := by
  let u := f^4 - expand 4 (by decide) f
  have hz : PowerSeries.map (Int.castRingHom (ZMod 2)) u = 0 := by
    unfold u
    rw [map_sub,fourth_mod_two,sub_self]
  have hd (i : ℕ) : (2:ℤ) ∣ coeff i u := by
    have h := congrArg (coeff i) hz
    rw [coeff_map,map_zero,Int.coe_castRingHom] at h
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h
  choose c hc using hd
  refine ⟨PowerSeries.mk c,?_⟩
  rw [add_comm,← sub_eq_iff_eq_add]
  change u = _
  ext i
  rw [coeff_C_mul,coeff_mk,hc]

theorem eighth_mod_four (f : ℤ⟦X⟧) (n : ℕ) :
    coeff (4*n) (f^8) ≡ coeff n (f^2) [ZMOD 4] := by
  obtain ⟨g,hg⟩ := lift_two f
  let v := expand 4 (by decide) f
  have he : f^8 = expand 4 (by decide) (f^2) + C 4 * (v*g + g^2) := by
    rw [show 8 = 4*2 by decide,pow_mul,hg,map_pow]
    unfold v
    norm_num
    ring
  rw [he,map_add,coeff_C_mul,coeff_expand_mul]
  exact Int.modEq_iff_dvd.mpr ⟨-(coeff (4*n) (v*g + g^2)), by ring⟩

def tri (r : ℕ) := (r+1).choose 2

theorem twice_tri (r : ℕ) : 2*tri r = r*(r+1) := by
  induction r with
  | zero => rfl
  | succ k ih =>
    unfold tri at ih ⊢
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    linarith

end HeckeShadow.Jacobi
end
end
-- === Section: PrimeSquares ===
section
/- Uniqueness of the sum of two triangular numbers attached to a prime. -/
namespace HeckeShadow.Jacobi

theorem unique_norm {p a b c d : ℕ} (hp : p.Prime) (h₁ : a^2+b^2 = p) (h₂ : c^2+d^2 = p)
    (hab : b < a) (hcd : d < c) : a = c ∧ b = d := by
  have : Fact p.Prime := ⟨hp⟩
  have h₀ : 0 < b := Nat.pos_of_ne_zero (fun h =>
    hp.prime.not_isSquare ⟨a, by rw [← sq]; simpa [h] using h₁.symm⟩)
  have hpos : 0 < a*d+b*c := by
    have : 0 < c := by omega
    positivity
  have hlt : a*d+b*c < p := by
    have hn : a ≠ d ∨ b ≠ c := by omega
    rcases hn with h|h
    · nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr (by exact_mod_cast h : (a:ℤ) ≠ d)),
        sq_nonneg ((b:ℤ)-c)]
    · nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr (by exact_mod_cast h : (b:ℤ) ≠ c)),
        sq_nonneg ((a:ℤ)-d)]
  have hu : (a:ZMod p)^2+b^2 = 0 := by
    exact_mod_cast (show ((a^2+b^2:ℕ):ZMod p)=0 by rw [h₁,ZMod.natCast_self])
  have hv : (c:ZMod p)^2+d^2 = 0 := by
    exact_mod_cast (show ((c^2+d^2:ℕ):ZMod p)=0 by rw [h₂,ZMod.natCast_self])
  have hprod : ((a:ZMod p)*d+b*c) * (a*d-b*c) = 0 := by
    linear_combination (d:ZMod p)^2 * hu - (b:ZMod p)^2 * hv
  have hnz : (a:ZMod p)*d+b*c ≠ 0 := by
    intro hh
    have hh' : p ∣ a*d+b*c := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact hh)
    exact hlt.not_ge (Nat.le_of_dvd hpos hh')
  have he : a*d ≡ b*c [MOD p] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp (by
      push_cast
      exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hnz))
  have hcross : a*d = b*c := by
    rw [Nat.ModEq,Nat.mod_eq_of_lt (by omega : a*d < p),
      Nat.mod_eq_of_lt (by omega : b*c < p)] at he
    exact he
  have hs : (a^2)*p = (c^2)*p := by
    calc
      _ = a^2*c^2 + (a*d)^2 := by rw [h₂.symm]; ring
      _ = _ := by rw [hcross,h₁.symm]; ring
  have hac := (sq_eq_sq₀ (Nat.zero_le a) (Nat.zero_le c)).mp (Nat.eq_of_mul_eq_mul_right hp.pos hs)
  exact ⟨hac,(sq_eq_sq₀ (Nat.zero_le b) (Nat.zero_le d)).mp (by rw [hac] at h₁; omega)⟩

theorem tri_norm {r s : ℕ} (h : s ≤ r) :
    (r+s+1)^2+(r-s)^2 = 4*(tri r + tri s)+1 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  nlinarith [twice_tri (s+t),twice_tri s]

theorem unique_tri {n r s u v : ℕ} (hp : (4*n+1).Prime)
    (h : tri r+tri s = n) (h' : tri u + tri v = n) (hrs : s ≤ r) (huv : v ≤ u) :
    r = u ∧ s = v := by
  have h₁ := tri_norm hrs
  have h₂ := tri_norm huv
  rw [h] at h₁
  rw [h'] at h₂
  obtain ⟨h₃,h₄⟩ := unique_norm hp h₁ h₂ (by omega) (by omega)
  omega

theorem prime_tri {n : ℕ} (hp : (4*n+1).Prime) :
    ∃ r s : ℕ, s < r ∧ tri r + tri s = n := by
  have : Fact (4*n+1).Prime := ⟨hp⟩
  obtain ⟨x,y,hxy⟩ := Nat.Prime.sq_add_sq (p:=4*n+1) (by omega)
  obtain ⟨a,b,he,hle⟩ : ∃ a b : ℕ, a^2 + b^2 = 4*n+1 ∧ b ≤ a := by
    rcases le_total y x with h|h
    · exact ⟨x,y,hxy,h⟩
    · exact ⟨y,x,by rw [add_comm,hxy],h⟩
  have hb : 0 < b := Nat.pos_of_ne_zero (fun h =>
    hp.prime.not_isSquare ⟨a, by rw [← sq]; simpa [h] using he.symm⟩)
  have odd : (a+b) % 2 = 1 := by
    have h (x : ℕ) : x^2 % 2 = x % 2 := by
      rw [Nat.pow_mod]
      have ht : x % 2 = 0 ∨ x % 2 = 1 := by omega
      rcases ht with ht|ht <;> rw [ht]
    have ht := congrArg (fun t : ℕ => t % 2) he
    rw [Nat.add_mod,h,h] at ht
    omega
  let r := (a+b)/2
  let s := (a-b)/2
  have hr : s < r := by unfold s r; omega
  have hu := tri_norm hr.le
  rw [show r+s+1 = a by unfold s r; omega,show r-s = b by unfold s r; omega,he] at hu
  exact ⟨r,s,hr,by omega⟩

end HeckeShadow.Jacobi
end

-- === Section: PrimeNonzero ===
section
/- Exact nonvanishing of Ramanujan `τ(p)` on primes `p ≡ 1 (mod 4)` from `HeckeDeligneData`. -/
noncomputable section
namespace HeckeShadow.Jacobi

theorem prime_nonzero [HeckeShadow.HeckeDeligneData] {p : ℕ} (hp : p.Prime) (h : p % 4 = 1) :
    coeffTau p ≠ 0 := by
  intro he
  have hm := HeckeDeligneData.prime_mod_four hp h
  rw [he] at hm
  exact (by decide : ¬ (0 : ℤ) ≡ 2 [ZMOD 4]) hm

end HeckeShadow.Jacobi
end
end
-- === Section: PrimeDistinct ===
section
/- The odd exponent 11 makes the absolute normalised labels distinct when
both integer coefficients are nonzero. -/
noncomputable section
namespace HeckeShadow.Jacobi

theorem square_obstruction {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ha : a ≠ 0) (hb : b ≠ 0) (h : a^2*q^11 = b^2*p^11) : p = q := by
  by_contra hn
  have hv : q.factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (mt (Nat.prime_dvd_prime_iff_eq hp hq).mp hn)
  have he := congrArg (fun u : ℕ => u.factorization p) h
  change (a^2*q^11).factorization p = (b^2*p^11).factorization p at he
  rw [Nat.factorization_mul (pow_ne_zero _ ha) (pow_ne_zero _ hq.ne_zero),
    Nat.factorization_mul (pow_ne_zero _ hb) (pow_ne_zero _ hp.ne_zero)] at he
  simp only [Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,
    hp.factorization_self,hv] at he
  omega

theorem prime_square_injective {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ha : coeffTau p ≠ 0) (hb : coeffTau q ≠ 0) (h : value p ^ 2 = value q ^ 2) :
    p = q := by
  rw [← Radial.squareLabel_eq,← Radial.squareLabel_eq] at h
  have he : Radial.squareLabel p = Radial.squareLabel q := by exact_mod_cast h
  have hp' := hp.pos
  have hq' := hq.pos
  unfold Radial.squareLabel at he
  have he' := (div_eq_div_iff (by positivity) (by positivity)).mp he
  have hcross : (coeffTau p:ℚ)^2 * q^11 = (coeffTau q:ℚ)^2 * p^11 := by linarith
  have hz : coeffTau p ^ 2 * (q:ℤ)^11 = coeffTau q ^ 2 * (p:ℤ)^11 := by exact_mod_cast hcross
  have hnat := congrArg Int.natAbs hz
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at hnat
  exact square_obstruction hp hq (Int.natAbs_ne_zero.mpr ha) (Int.natAbs_ne_zero.mpr hb) hnat

theorem progression_injective [HeckeShadow.HeckeDeligneData] {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hu : p % 4 = 1) (hv : q % 4 = 1) (he : value p = value q) : p=q :=
  prime_square_injective hp hq (prime_nonzero hp hu) (prime_nonzero hq hv)
    (congrArg (fun x : ℝ => x^2) he)

end HeckeShadow.Jacobi
end
end
-- === Section: PrimeStrip ===
section
/- Prime counts on a shorter interval modulo 60. The proof adapts
HeckeShadow.residue_error, residue_mass and central_lower from
Conjectures.Goldbach.RedTeamAHeckeMomentShadow to a half-interval. -/
noncomputable section
namespace HeckeShadow.Jacobi
open Filter Finset ArithmeticFunction OAI.LargePrimeGaps
open scoped Classical

def strip (n : ℕ) (a : Fin 60) :=
  ((Ioc (n/3) (5*n/12)).filter Nat.Prime).filter fun p => p % 60 = a.val

theorem residue_mass (n : ℕ) (a : Fin 60) :
    residuePrefix vonMangoldt (5*n/12) 60 a.val - residuePrefix vonMangoldt (n/3) 60 a.val
      ≤ (strip n a).card * Real.log n + (Chebyshev.psi n - Chebyshev.theta n) := by
  let S := fun b => (Ioc 0 b).filter (fun p : ℕ => p % 60 = a.val)
  let T := S (5*n/12) \ S (n/3)
  have hs : S (n/3) ⊆ S (5*n/12) := by
    intro p hp
    simp only [S,mem_filter,mem_Ioc] at hp ⊢
    exact ⟨⟨hp.1.1,by omega⟩,hp.2⟩
  have ht (p : ℕ) (hp : p ∈ T) : n/3 < p ∧ p ≤ 5*n/12 ∧ p % 60=a.val := by
    have hp := Finset.mem_sdiff.mp hp
    simp only [S,mem_filter,mem_Ioc] at hp
    exact ⟨by by_contra h; exact hp.2 ⟨⟨hp.1.1.1,by omega⟩,hp.1.2⟩,hp.1.1.2,hp.1.2⟩
  have he : residuePrefix vonMangoldt (5*n/12) 60 a.val - residuePrefix vonMangoldt (n/3) 60 a.val =
      ∑ p ∈ T, vonMangoldt p := (eq_sub_of_add_eq (sum_sdiff (f := fun p => vonMangoldt p) hs)).symm
  rw [he, ← sum_filter_add_sum_filter_not T Nat.Prime, Chebyshev.psi_sub_theta_eq_sum_not_prime,
    Nat.floor_natCast]
  apply add_le_add
  · calc
      _ ≤ ∑ _p ∈ T.filter Nat.Prime, Real.log n := by
        apply sum_le_sum
        intro p hp
        obtain ⟨h,hp⟩ := mem_filter.mp hp
        rw [vonMangoldt_apply_prime hp]
        have hle := (ht p h).2.1
        exact Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast (show p ≤ n by omega))
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg _)
        apply Nat.cast_le.mpr
        apply card_le_card
        intro p hp
        obtain ⟨h,hp⟩ := mem_filter.mp hp
        obtain ⟨h1,h2,h3⟩ := ht p h
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨h1,h2⟩,hp⟩,h3⟩
  · apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => vonMangoldt_nonneg)
    intro p hp
    obtain ⟨h,hp⟩ := mem_filter.mp hp
    have hi := mem_Ioc.mp (mem_filter.mp (mem_sdiff.mp h).1).1
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hi.1,by omega⟩,hp⟩

theorem strip_lower [HeckeShadow.PrimeResidueLowerData] : ∀ᶠ n : ℕ in atTop, ∀ a : Fin 60,
    a.val.Coprime 60 →
    (n:ℝ)^(1/2:ℝ) ≤ (strip n a).card ∧
    (n:ℝ) ≤ 512 * (strip n a).card * Real.log n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp PrimeResidueLowerData.mod60
  have small := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).bound
    (by norm_num : (0:ℝ) < 1/2048)
  filter_upwards [eventually_ge_atTop (3*N+4032),
    tendsto_natCast_atTop_atTop.eventually small] with n hn hl
  intro a ha
  have hc := ha
  have h1 := (abs_le.mp (hN (5*n/12) (by omega) a hc)).1
  have h2 := (abs_le.mp (hN (n/3) (by omega) a hc)).2
  have h3 : 5*(n:ℝ) ≤ 12*((5*n/12:ℕ):ℝ)+11 := by
    exact_mod_cast (show 5*n ≤ 12*(5*n/12)+11 by omega)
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
  have h7 : (n:ℝ) ≤ 512 * (strip n a).card * Real.log n := by
    linarith [residue_mass n a]
  refine ⟨?_,h7⟩
  rw [← Real.sqrt_eq_rpow]
  apply le_of_mul_le_mul_right _ hlp
  linarith

end HeckeShadow.Jacobi
end
end
-- === Section: PrimeSamples ===
section
/- Actual nonzero samples in every reduced class, on a common part of a
block, and enough such samples for unrestricted interpolation. -/
noncomputable section
namespace HeckeShadow.Jacobi
open Finset Filter
open scoped Classical

def liftClass (a : Fin 30) : Fin 60 :=
  if a.val % 4 = 1 then ⟨a.val,by omega⟩ else ⟨a.val+30,by omega⟩

theorem lift_spec : ∀ a : Fin 30, a.val.Coprime 30 →
    (liftClass a).val.Coprime 60 ∧ (liftClass a).val % 30=a.val ∧ (liftClass a).val % 4=1 :=
  by decide

def samples (Y : ℕ) (a : Fin 30) := strip Y (liftClass a)

theorem sample_info {Y p : ℕ} {a : Fin 30} (ha : a.val.Coprime 30) (hp : p ∈ samples Y a) :
    Y/3 < p ∧ p ≤ 5*Y/12 ∧ p.Prime ∧ p % 30=a.val ∧ p % 4=1 := by
  obtain ⟨hp,hb⟩ := mem_filter.mp hp
  obtain ⟨hp,hpr⟩ := mem_filter.mp hp
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hp
  obtain ⟨_,h₁,h₂⟩ := lift_spec a ha
  exact ⟨hl,hu,hpr,by omega,by omega⟩

theorem in_core {X Y : ℕ} {a : Fin 30} (ha : a.val.Coprime 30) (h : 2*Y ≤ 3*X) :
    samples Y a ⊆ Radial.core X Y a := by
  intro p hp
  obtain ⟨hl,hu,pr,he,_⟩ := sample_info ha hp
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,pr⟩,he⟩

theorem in_left {n p : ℕ} {a : Fin 30} (ha : a.val.Coprime 30) (hp : p ∈ samples n a) :
    p ∈ cls (central n) a ∧ 2*p < n := by
  obtain ⟨hl,hu,pr,he,_⟩ := sample_info ha hp
  exact ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,pr⟩,he⟩,by omega⟩

theorem sample_nonzero [HeckeShadow.HeckeDeligneData] {n p : ℕ} {a : Fin 30} (ha : a.val.Coprime 30) (hp : p ∈ samples n a) :
    coeffTau p ≡ 2 [ZMOD 4] ∧ value p ≠ 0 := by
  obtain ⟨_,_,pr,_,hr⟩ := sample_info ha hp
  have h₁ := pr.pos
  exact ⟨HeckeDeligneData.prime_mod_four pr hr,div_ne_zero (by exact_mod_cast prime_nonzero pr hr) (by positivity)⟩

theorem abs_inj [HeckeShadow.HeckeDeligneData] {n : ℕ} {a : Fin 30} (ha : a.val.Coprime 30) :
    Set.InjOn (fun p => |value p|) (samples n a) := by
  intro p hp q hq he
  change |value p| = |value q| at he
  obtain ⟨_,_,pr,_,hr⟩ := sample_info ha hp
  obtain ⟨_,_,qr,_,hs⟩ := sample_info ha hq
  exact prime_square_injective pr qr (prime_nonzero pr hr) (prime_nonzero qr hs)
    (by rw [← sq_abs,he,sq_abs])

theorem sample_inj [HeckeShadow.HeckeDeligneData] {n : ℕ} {a : Fin 30} (ha : a.val.Coprime 30) :
    Set.InjOn value (samples n a) :=
  fun _ hp _ hq he => abs_inj ha hp hq (congrArg abs he)

theorem sample_lower [HeckeShadow.PrimeResidueLowerData] : ∀ᶠ Y : ℕ in atTop, ∀ a : Fin 30, a.val.Coprime 30 →
    (Y:ℝ)^(1/2:ℝ) ≤ (samples Y a).card ∧
    (Y:ℝ) ≤ 512 * (samples Y a).card * Real.log Y := by
  filter_upwards [strip_lower] with Y hy
  exact fun a ha => hy (liftClass a) (lift_spec a ha).1

theorem common_samples [HeckeShadow.HeckeDeligneData] [HeckeShadow.PrimeResidueLowerData] : ∀ᶠ Y : ℕ in atTop, ∀ X : ℕ, 2*Y ≤ 3*X →
    ∀ a : Fin 30, a.val.Coprime 30 →
      ∃ S ⊆ Radial.core X Y a, (∀ p ∈ S, coeffTau p ≡ 2 [ZMOD 4] ∧ value p ≠ 0) ∧
        Set.InjOn (fun p => |value p|) S ∧
        (Y:ℝ) ≤ 512*S.card*Real.log Y := by
  filter_upwards [sample_lower] with Y h
  exact fun _ hx a ha => ⟨samples Y a,in_core ha hx,fun _ hp => sample_nonzero ha hp,
    abs_inj ha,(h a ha).2⟩

theorem twice_degree [HeckeShadow.HeckeDeligneData] [HeckeShadow.PrimeResidueLowerData] : ∀ᶠ n : ℕ in atTop, ∀ a : Fin 30, a.val.Coprime 30 →
    2*deg n ≤ (samples n a).card := by
  have small := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).bound
    (by norm_num : (0:ℝ) < 1/4)
  filter_upwards [sample_lower,tendsto_natCast_atTop_atTop.eventually small,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)]
    with n hs ht hl
  change 1 ≤ Real.log n at hl
  change ‖Real.log n‖ ≤ 1/4 * ‖(n:ℝ)^(1/2:ℝ)‖ at ht
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.log_natCast_nonneg _),Real.norm_eq_abs,
    abs_of_nonneg (by positivity)] at ht
  intro a ha
  apply Nat.cast_le (α:=ℝ) |>.mp
  unfold deg
  push_cast
  linarith [(hs a ha).1, Nat.floor_le (by positivity : 0 ≤ (Real.log n)^(1/8:ℝ)),
    Real.rpow_le_self_of_one_le hl (by norm_num : (1/8:ℝ) ≤ 1)]

theorem sample_degree [HeckeShadow.HeckeDeligneData] [HeckeShadow.PrimeResidueLowerData] : ∀ᶠ n : ℕ in atTop, ∀ a : Fin 30, a.val.Coprime 30 →
    deg n < (samples n a).card := by
  filter_upwards [twice_degree,sample_lower,eventually_ge_atTop 1] with n hd hs hn
  intro a ha
  have ht : 0 < (samples n a).card := by
    exact Nat.cast_pos (α:=ℝ) |>.mp ((show (0:ℝ) < (n:ℝ)^(1/2:ℝ) by positivity).trans_le (hs a ha).1)
  have := hd a ha
  omega

end HeckeShadow.Jacobi
end
end
-- === Section: PrimeSigned ===
section
/- Signed interpolation on reflection-free samples. All moments, including
the constant moment, use the original logarithms and normalized labels. -/
noncomputable section
namespace HeckeShadow.Jacobi
open Finset Polynomial Partial Filter
open scoped Classical

theorem lagrange {S : Finset ℕ} (hi : Set.InjOn value S)
    {g : ℝ[X]} (hg : g.natDegree < S.card) (x : ℝ) :
    eval x g = ∑ p ∈ S, eval (value p) g * Radial.weight value x S p := by
  have hd : g.degree < ↑S.card := degree_le_natDegree.trans_lt (by exact_mod_cast hg)
  have he := congrArg (eval x) (Lagrange.eq_interpolate hi hd)
  simpa only [Lagrange.interpolate_apply,eval_finsetSum,eval_mul,eval_C,Radial.weight] using he

theorem match_subset {D : ℕ} {F S : Finset ℕ} (hs : S ⊆ F) (hc : D < S.card)
    (hi : Set.InjOn value S) (hp : ∀ p ∈ S, Nat.Prime p) :
    ∃ h : ℕ → ℝ, (∀ p, p ∉ S → h p = 0) ∧ matched F D h := by
  let w (p : ℕ) := ∑ i ∈ F, Real.log i * Radial.weight value (value i) S p
  let h (p : ℕ) := if p ∈ S then w p / Real.log p else 0
  have hz : ∀ p, p ∉ S → h p = 0 := fun _ hn => ite_eq_right hn
  refine ⟨h,hz,fun k hk => ?_⟩
  have he (x : ℝ) : x^k = ∑ p ∈ S, value p^k * Radial.weight value x S p := by
    simpa only [eval_X_pow] using lagrange (g:=(X:ℝ[X])^k) hi
      (by rw [natDegree_X_pow]; omega) x
  calc
    _ = ∑ p ∈ S, h p * Real.log p * value p^k := by
      exact (sum_subset hs (fun p _ hnp => by rw [hz p hnp,zero_mul,zero_mul])).symm
    _ = ∑ p ∈ S, ∑ i ∈ F, Real.log i * (value p^k * Radial.weight value (value i) S p) := by
      refine sum_congr rfl fun p hps => ?_
      have hl := Real.log_pos (show 1 < (p:ℝ) by exact_mod_cast (hp p hps).one_lt)
      unfold h w
      rw [ite_eq_left hps,div_mul_cancel₀ _ hl.ne',sum_mul]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ => by rw [← mul_sum,← he]

def signedAt (n D : ℕ) (Z : Finset ℕ) : Prop :=
  ∃ h : ℕ → ℝ, (∀ p, h p ≠ 0 → p ∈ central n ∧ 2*p < n ∧ p ∉ Z ∧ p % 4=1) ∧
    (∀ p ∈ central n, h p * h (n-p) = 0) ∧
    ∀ a : Fin 30, matched (cls (central n) a) D h ∧
      ((cls (central n) a).filter fun p => h p ≠ 0).card ≤ D+1

theorem signed_of_count [HeckeShadow.HeckeDeligneData] {n D : ℕ} {Z : Finset ℕ} (hn : 93 ≤ n)
    (hc : ∀ a : Fin 30, a.val.Coprime 30 → D+Z.card < (samples n a).card) :
    signedAt n D Z := by
  have step (a : Fin 30) :
      ∃ h : ℕ → ℝ, (∀ p, h p ≠ 0 → p ∈ central n ∧ 2*p < n ∧ p ∉ Z ∧ p % 4=1) ∧
        matched (cls (central n) a) D h ∧
        ((cls (central n) a).filter fun p => h p ≠ 0).card ≤ D+1 := by
    by_cases ha : a.val.Coprime 30
    · have ht : D+1 ≤ (samples n a \ Z).card := by
        have hu : (samples n a).card ≤ (samples n a \ Z).card + Z.card := card_le_card_sdiff_add_card
        have := hc a ha
        omega
      obtain ⟨S,hs,hcard⟩ := exists_subset_card_eq ht
      have ht' : S ⊆ samples n a := hs.trans sdiff_subset
      have hsf : S ⊆ cls (central n) a := fun _ h => (in_left ha (ht' h)).1
      obtain ⟨h,hz,hm⟩ := match_subset (D:=D) hsf (by omega)
        ((sample_inj ha).mono (coe_subset.mpr ht')) (fun _ h => (sample_info ha (ht' h)).2.2.1)
      have hm' (p : ℕ) (hp : h p ≠ 0) : p ∈ S := Classical.byContradiction fun hn => hp (hz p hn)
      refine ⟨h,?_,hm,?_⟩
      · intro p hp
        have hS := hm' p hp
        exact ⟨(mem_filter.mp (hsf hS)).1,(in_left ha (ht' hS)).2,(mem_sdiff.mp (hs hS)).2,
          (sample_info ha (ht' hS)).2.2.2.2⟩
      · exact (card_le_card (show _ ⊆ S from fun p hp => hm' p (mem_filter.mp hp).2)).trans hcard.le
    · have hF : cls (central n) a = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro p hp
        obtain ⟨hp,he⟩ := mem_filter.mp hp
        exact ha (by rw [← he]; exact reduced hn hp)
      exact ⟨fun _ => 0,by simp,by simp [matched,hF],by simp⟩
  choose g hs hm hc' using step
  let h p := g (tag p) p
  have ht (p : ℕ) (hp : h p ≠ 0) := hs (tag p) p hp
  refine ⟨h,ht,?_,?_⟩
  · intro p _
    by_cases hp : h p = 0
    · rw [hp,zero_mul]
    by_cases hq : h (n-p) = 0
    · rw [hq,mul_zero]
    have := (ht p hp).2.1
    have := (ht (n-p) hq).2.1
    omega
  · intro a
    have he (p : ℕ) (hp : p ∈ cls (central n) a) : h p = g a p := by
      have htag : tag p = a := Fin.ext (mem_filter.mp hp).2
      simp only [h,htag]
    constructor
    · intro k hk
      exact (sum_congr rfl (fun p hp => by rw [he p hp])).trans (hm a k hk)
    · rw [filter_congr (fun p hp => by rw [he p hp] : ∀ p ∈ cls (central n) a,
        (h p ≠ 0) ↔ (g a p ≠ 0))]
      exact hc' a

theorem signed_eventually [HeckeShadow.HeckeDeligneData] [HeckeShadow.PrimeResidueLowerData] : ∀ᶠ n : ℕ in atTop, signedAt n (deg n) ∅ := by
  filter_upwards [sample_degree,eventually_ge_atTop 93] with n hs hn
  exact signed_of_count hn (by simpa using hs)

/-- Even if negative weights are allowed, the cap alone forces wide support. -/
theorem support_lower {n : ℕ} (hn : 93 ≤ n) {F : Finset ℕ} (hs : F ⊆ central n)
    {h : ℕ → ℝ} {D : ℕ} (hm : matched F D h) (hb : ∀ i ∈ F, h i ≤ 3) :
    F.card ≤ 6 * (F.filter fun i => h i ≠ 0).card := by
  rcases eq_empty_or_nonempty F with rfl|hf
  · simp
  obtain ⟨p,hp,hmax⟩ := F.exists_max_image (fun i => Real.log i) hf
  have hl := Real.log_pos (show 1 < (p:ℝ) by exact_mod_cast (mem_filter.mp (hs hp)).2.one_lt)
  let U := F.filter fun i => h i ≠ 0
  have he := hm 0 (Nat.zero_le D)
  simp only [pow_zero,mul_one] at he
  have ht : (F.card:ℝ) * (Real.log p/2) ≤ (U.card:ℝ) * (3*Real.log p) := by
    calc
      _ = ∑ _i ∈ F, Real.log p/2 := by simp
      _ ≤ ∑ i ∈ F, Real.log i := sum_le_sum fun _ hi => log_ratio hn (hs hp) (hs hi)
      _ = ∑ i ∈ U, h i * Real.log i := by
        rw [← he]
        symm
        refine sum_subset (filter_subset _ _) fun i hi hnot => ?_
        have hz : h i = 0 := Classical.byContradiction fun hne =>
          hnot (mem_filter.mpr ⟨hi,hne⟩)
        rw [hz,zero_mul]
      _ ≤ ∑ _i ∈ U, 3*Real.log p := sum_le_sum fun i hi =>
        mul_le_mul (hb i (mem_filter.mp hi).1) (hmax i (mem_filter.mp hi).1) (Real.log_natCast_nonneg _) (by norm_num)
      _ = _ := by simp
  have hc : (F.card:ℝ) ≤ 6*U.card := by
    apply le_of_mul_le_mul_right _ hl
    linarith
  exact_mod_cast hc

theorem sparse_exceeds_cap [HeckeShadow.HeckeDeligneData] [HeckeShadow.PrimeResidueLowerData] : ∀ᶠ n : ℕ in atTop, ∀ a : Fin 30, a.val.Coprime 30 →
    ∀ h : ℕ → ℝ, matched (cls (central n) a) (deg n) h →
    ((cls (central n) a).filter fun i => h i ≠ 0).card ≤ deg n+1 → ∃ i ∈ cls (central n) a, 3 < h i := by
  have small := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).bound
    (by norm_num : (0:ℝ) < 1/32)
  filter_upwards [sample_lower,eventually_ge_atTop 93,tendsto_natCast_atTop_atTop.eventually small,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)]
    with n hs hn ht hl
  intro a ha h hm hc
  by_contra! hb
  have hu := (card_le_card (show samples n a ⊆ cls (central n) a from
    fun _ hp => (in_left ha hp).1)).trans (support_lower hn (filter_subset _ _) hm hb)
  have hv : ((samples n a).card:ℝ) ≤ 6*((deg n:ℝ)+1) := by
    exact_mod_cast hu.trans (Nat.mul_le_mul_left _ hc)
  change 1 ≤ Real.log n at hl
  change ‖Real.log n‖ ≤ 1/32 * ‖(n:ℝ)^(1/2:ℝ)‖ at ht
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.log_natCast_nonneg _),Real.norm_eq_abs,
    abs_of_nonneg (by positivity)] at ht
  unfold deg at hv
  push_cast at hv
  linarith [(hs a ha).1, Nat.floor_le (by positivity : 0 ≤ (Real.log n)^(1/8:ℝ)),
    Real.rpow_le_self_of_one_le hl (by norm_num : (1/8:ℝ) ≤ 1)]

end HeckeShadow.Jacobi
end
end
-- === Section: PrimeCondition ===
section
/- A lower frame bound from interpolation after adversarial removals.
The hypothesis uses products of squared distances, with no fixed grid. -/
noncomputable section
namespace HeckeShadow.Jacobi
open Finset Polynomial
open scoped Classical

def condition (T : Finset ℕ) (i : ℕ) (B : ℝ) : Prop :=
  4^(T.card-1) ≤ B * ∏ j ∈ T.erase i, (value i - value j)^2

def robust (S : Finset ℕ) (D H : ℕ) (B : ℝ) : Prop :=
  ∀ Z ⊆ S, Z.card < H →
    ∃ T ⊆ S \ Z, T.card = D+1 ∧ ∀ i ∈ T, condition T i B

variable {S T : Finset ℕ} {B z : ℝ} {D H : ℕ}

theorem weight_sq [HeckeShadow.HeckeDeligneData] (hi : Set.InjOn value T) (hp : ∀ j ∈ T, Nat.Prime j)
    (hz : |z| ≤ 1) {i : ℕ} (hit : i ∈ T) (hc : condition T i B) :
    (Radial.weight value z T i)^2 ≤ B := by
  have hd : 0 < ∏ j ∈ T.erase i, (value i - value j)^2 := by
    apply prod_pos
    intro j hj
    obtain ⟨hne,hjt⟩ := mem_erase.mp hj
    exact sq_pos_of_ne_zero (sub_ne_zero.mpr (fun h => hne (hi hjt hit h.symm)))
  unfold Radial.weight Lagrange.basis
  rw [eval_prod,← prod_pow]
  simp only [Lagrange.basisDivisor,eval_mul,eval_C,eval_sub,eval_X,mul_pow,inv_pow,
    prod_mul_distrib,prod_inv_distrib]
  rw [inv_mul_le_iff₀ hd,mul_comm _ B]
  refine le_trans ?_ hc
  rw [← card_erase_of_mem hit,← prod_const]
  refine prod_le_prod₀ (fun _ _ => sq_nonneg _) fun j hj => ?_
  have h := prime_value_bound (hp j (mem_of_mem_erase hj))
  have hb : |z-value j| ≤ 2 := by linarith [abs_sub z (value j)]
  nlinarith [sq_abs (z-value j),abs_nonneg (z-value j)]

theorem robust_point [HeckeShadow.HeckeDeligneData] (hs : Set.InjOn value S) (hp : ∀ j ∈ S, Nat.Prime j)
    (hr : robust S D H B) (hz : |z| ≤ 1)
    {g : ℝ[X]} (hg : g.natDegree ≤ D) :
    H ≤ (S.filter fun i => (eval z g)^2 ≤
      ((D:ℝ)+1)^2 * B * (eval (value i) g)^2).card := by
  by_contra! h
  let Z := S.filter fun i => (eval z g)^2 ≤ ((D:ℝ)+1)^2 * B * (eval (value i) g)^2
  obtain ⟨T,ht,hc,hcond⟩ := hr Z (filter_subset _ _) h
  have hts : T ⊆ S := ht.trans sdiff_subset
  have hi := hs.mono (coe_subset.mpr hts)
  obtain ⟨i,hit,hmax⟩ := T.exists_max_image (fun j => (eval (value j) g)^2)
    (card_pos.mp (by omega))
  have hd : (eval z g)^2 ≤ ((D:ℝ)+1)^2 * B * (eval (value i) g)^2 := by
    rw [lagrange hi (by omega : g.natDegree < T.card) z]
    refine (sum_mul_sq_le_sq_mul_sq T (fun j => eval (value j) g)
      (fun j => Radial.weight value z T j)).trans ?_
    have hu := T.sum_le_card_nsmul _ _ hmax
    have hv := T.sum_le_card_nsmul _ B (fun j hj =>
      weight_sq hi (fun u hu => hp u (hts hu)) hz hj (hcond j hj))
    rw [nsmul_eq_mul,hc,Nat.cast_add,Nat.cast_one] at hu hv
    exact (mul_le_mul hu hv (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq (by ring)
  exact (mem_sdiff.mp (ht hit)).2 (mem_filter.mpr ⟨hts hit,hd⟩)

theorem frame [HeckeShadow.HeckeDeligneData] (hs : Set.InjOn value S) (hp : ∀ j ∈ S, Nat.Prime j)
    (hB : 0 ≤ B) (hr : robust S D H B) (hz : |z| ≤ 1)
    {g : ℝ[X]} (hg : g.natDegree ≤ D) :
    (H:ℝ) * (eval z g)^2 ≤ ((D:ℝ)+1)^2 * B * ∑ i ∈ S, (eval (value i) g)^2 := by
  let A := ((D:ℝ)+1)^2 * B
  let Z := S.filter fun i => (eval z g)^2 ≤ A * (eval (value i) g)^2
  have hm : H ≤ Z.card := robust_point hs hp hr hz hg
  calc
    _ ≤ (Z.card:ℝ)*(eval z g)^2 :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (sq_nonneg _)
    _ = ∑ _i ∈ Z, (eval z g)^2 := by simp
    _ ≤ ∑ i ∈ Z, A * (eval (value i) g)^2 :=
      sum_le_sum fun _ hi => (mem_filter.mp hi).2
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun _ _ _ => sq_nonneg _) (by unfold A; positivity)

end HeckeShadow.Jacobi
end
end
-- === Section: PrimeFrame ===
section
/- Quantitative lower bound in the actual common prime set. -/
noncomputable section
namespace HeckeShadow.Jacobi
open Finset Polynomial Filter
open scoped Classical

def crude (Y D : ℕ) : ℝ := (256*(Y:ℝ)^44)^D

theorem crude_identity {Y : ℕ} (hY : 1 ≤ Y) (D : ℕ) :
    crude Y D * (Scan.gap Y ^ 2)^D = 4^D := by
  have hy : (Y:ℝ) ≠ 0 := by positivity
  rw [crude,← mul_pow]
  congr 1
  unfold Scan.gap
  field_simp
  ring

theorem condition_of_gap {T : Finset ℕ} {i D : ℕ} (hi : i ∈ T) (hc : T.card = D+1)
    {r B : ℝ} (hB : 0 ≤ B) (hr : 0 ≤ r) (hl : 4^D ≤ B*(r^2)^D)
    (hs : ∀ j ∈ T, j ≠ i → r ≤ |value i - value j|) : condition T i B := by
  have ht : (T.erase i).card = D := by rw [card_erase_of_mem hi,hc]; omega
  unfold condition
  rw [hc,Nat.add_sub_cancel]
  refine hl.trans (mul_le_mul_of_nonneg_left ?_ hB)
  rw [← ht,← prod_const]
  refine prod_le_prod₀ (fun _ _ => sq_nonneg _) fun j hj => ?_
  rw [← sq_abs (value i - value j)]
  exact pow_le_pow_left₀ hr (hs j (mem_of_mem_erase hj) (mem_erase.mp hj).1) 2

theorem crude_robust [HeckeShadow.HeckeDeligneData] {Y : ℕ} (hY : 1 ≤ Y) {a : Fin 30} (ha : a.val.Coprime 30)
    (D : ℕ) : robust (samples Y a) D ((samples Y a).card - D) (crude Y D) := by
  intro Z hz hZ
  obtain ⟨T,ht,hc⟩ := exists_subset_card_eq
    (show D+1 ≤ (samples Y a \ Z).card by rw [card_sdiff_of_subset hz]; omega)
  refine ⟨T,ht,hc,fun i hi => condition_of_gap hi hc (by unfold crude; positivity)
    (Scan.gap_pos hY).le (crude_identity hY D).ge ?_⟩
  intro j hj hne
  have hi' := (mem_sdiff.mp (ht hi)).1
  have hj' := (mem_sdiff.mp (ht hj)).1
  obtain ⟨_,hu,hp,_⟩ := sample_info ha hi'
  obtain ⟨_,hv,hq,_⟩ := sample_info ha hj'
  exact Scan.value_gap hp hq (by omega) (by omega)
    (fun he => hne (sample_inj ha hj' hi' he.symm))

theorem prime_frame [HeckeShadow.HeckeDeligneData] {X Y D : ℕ} (hY : 1 ≤ Y) (hxy : 2*Y ≤ 3*X)
    {a : Fin 30} (ha : a.val.Coprime 30) {z : ℝ} (hz : |z| ≤ 1)
    {g : Polynomial ℝ} (hg : g.natDegree ≤ D) :
    (((samples Y a).card-D : ℕ):ℝ) * (eval z g)^2 ≤
      ((D:ℝ)+1)^2 * crude Y D * ∑ i ∈ Radial.core X Y a, (eval (value i) g)^2 := by
  have hc : 0 ≤ crude Y D := by unfold crude; positivity
  exact (frame (sample_inj ha) (fun _ hi => (sample_info ha hi).2.2.1)
    hc (crude_robust hY ha D) hz hg).trans (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (in_core ha hxy) fun _ _ _ => sq_nonneg _) (by positivity))

theorem eventual_frame [HeckeShadow.HeckeDeligneData] [HeckeShadow.PrimeResidueLowerData] : ∀ᶠ Y : ℕ in atTop, ∀ X : ℕ, 2*Y ≤ 3*X →
    ∀ a : Fin 30, a.val.Coprime 30 → ∀ z : ℝ, |z| ≤ 1 →
    ∀ g : Polynomial ℝ, g.natDegree ≤ deg Y →
      (Y:ℝ) * (eval z g)^2 ≤ 1024 * Real.log Y * ((deg Y:ℝ)+1)^2 * crude Y (deg Y) *
        ∑ i ∈ Radial.core X Y a, (eval (value i) g)^2 := by
  filter_upwards [sample_lower,twice_degree,eventually_ge_atTop 1] with Y hs hD hY
  intro X hx a ha z hz g hg
  have hl := Real.log_natCast_nonneg Y
  have hd := hD a ha
  have hu : ((samples Y a).card:ℝ) ≤ 2 * (((samples Y a).card-deg Y:ℕ):ℝ) := by
    exact_mod_cast (show (samples Y a).card ≤ 2*((samples Y a).card-deg Y) by omega)
  have hc : (Y:ℝ) ≤ 1024*Real.log Y*((((samples Y a).card-deg Y):ℕ):ℝ) := by
    linarith [(hs a ha).2,mul_le_mul_of_nonneg_right hu (Real.log_natCast_nonneg Y)]
  refine (mul_le_mul_of_nonneg_right hc (sq_nonneg (eval z g))).trans ?_
  have hf := mul_le_mul_of_nonneg_left (prime_frame hY hx ha hz hg)
    (show 0 ≤ 1024*Real.log Y by linarith)
  simpa only [mul_assoc] using hf

end HeckeShadow.Jacobi
end
end
-- === Section: PrimeEnergy ===
section
/- Logarithmic energy of the squared labels. All arguments of log off the
diagonal are positive rationals. We set the diagonal contribution to zero. -/
noncomputable section
namespace HeckeShadow.Jacobi
open Finset
open scoped Classical

def loss (i j : ℕ) : ℝ :=
  if i = j then 0 else Real.log (16/(value i^2 - value j^2)^2)
def charge (S : Finset ℕ) (i : ℕ) := ∑ j ∈ S, loss i j
def energy (S : Finset ℕ) := ∑ i ∈ S, charge S i
def proper (S : Finset ℕ) : Prop :=
  (∀ i ∈ S, Nat.Prime i) ∧ Set.InjOn (fun i => |value i|) S

variable {S T : Finset ℕ} {i j : ℕ}

theorem proper.subset (hs : proper S) (ht : T ⊆ S) : proper T :=
  ⟨fun _ h => hs.1 _ (ht h), hs.2.mono (coe_subset.mpr ht)⟩

theorem sample_proper [HeckeShadow.HeckeDeligneData] {Y : ℕ} {a : Fin 30} (ha : a.val.Coprime 30) :
    proper (samples Y a) := ⟨fun _ hi => (sample_info ha hi).2.2.1,abs_inj ha⟩

theorem loss_symm (i j : ℕ) : loss i j = loss j i := by
  unfold loss
  by_cases h : i = j
  · subst j; rfl
  · rw [ite_eq_right h,ite_eq_right (Ne.symm h),sub_sq_comm]

theorem proper.diff (hs : proper S) (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j) :
    value i^2 - value j^2 ≠ 0 := by
  intro he
  apply hne
  apply hs.2 hi hj
  exact (sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _)).mp (by rw [sq_abs,sq_abs,sub_eq_zero.mp he])

theorem loss_nonneg [HeckeShadow.HeckeDeligneData] (hs : proper S) (hi : i ∈ S) (hj : j ∈ S) : 0 ≤ loss i j := by
  unfold loss
  split
  · exact le_rfl
  · rename_i hn
    have hi' := pow_le_one₀ (abs_nonneg _) (prime_value_bound (hs.1 i hi)) (n:=2)
    have hj' := pow_le_one₀ (abs_nonneg _) (prime_value_bound (hs.1 j hj)) (n:=2)
    rw [sq_abs] at hi' hj'
    have h : |value i^2-value j^2| ≤ 1 :=
      abs_le.mpr ⟨by linarith [sq_nonneg (value i)],by linarith [sq_nonneg (value j)]⟩
    apply Real.log_nonneg
    apply (one_le_div (sq_pos_of_ne_zero (hs.diff hi hj hn))).mpr
    nlinarith [sq_abs (value i^2-value j^2),abs_nonneg (value i^2-value j^2)]

theorem charge_nonneg [HeckeShadow.HeckeDeligneData] (hs : proper S) (hi : i ∈ S) : 0 ≤ charge S i :=
  sum_nonneg fun _ hj => loss_nonneg hs hi hj

theorem energy_mono [HeckeShadow.HeckeDeligneData] (hs : proper S) (ht : T ⊆ S) : energy T ≤ energy S := by
  unfold energy
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg ht fun _ hi _ => charge_nonneg hs hi)
  exact sum_le_sum fun _ hi =>
    sum_le_sum_of_subset_of_nonneg ht fun _ hj _ => loss_nonneg hs (ht hi) hj

theorem energy_insert (hi : i ∉ S) :
    energy (insert i S) = energy S + 2*charge S i := by
  have he (j : ℕ) : charge (insert i S) j = loss i j + charge S j := by
    rw [charge,sum_insert hi,loss_symm j i]; rfl
  rw [energy,sum_insert hi]
  simp_rw [he,sum_add_distrib]
  rw [show loss i i = 0 by simp [loss],energy,charge]
  ring

theorem charge_condition [HeckeShadow.HeckeDeligneData] {A : ℝ} (hs : proper S) (hi : i ∈ S)
    (h : charge (S.erase i) i ≤ A) : condition S i (Real.exp A) := by
  have ht (j : ℕ) (hj : j ∈ S.erase i) :
      4 ≤ Real.exp (loss i j) * (value i-value j)^2 := by
    obtain ⟨hn,hj⟩ := mem_erase.mp hj
    have hpos := sq_pos_of_ne_zero (hs.diff hi hj hn.symm)
    rw [loss,ite_eq_right hn.symm,Real.exp_log (by positivity),div_mul_eq_mul_div,
      le_div_iff₀ hpos,sq_sub_sq,mul_pow]
    have h₁ := prime_value_bound (hs.1 i hi)
    have h₂ := prime_value_bound (hs.1 j hj)
    have hu : |value i + value j| ≤ 2 := by linarith [abs_add_le (value i) (value j)]
    have hb : (value i+value j)^2 ≤ 4 :=
      by nlinarith [sq_abs (value i+value j),abs_nonneg (value i+value j)]
    nlinarith [mul_le_mul_of_nonneg_right hb (sq_nonneg (value i-value j))]
  have hp := prod_le_prod₀ (s:=S.erase i) (fun _ _ => by norm_num : ∀ _ ∈ S.erase i, (0:ℝ) ≤ 4) ht
  rw [prod_const,card_erase_of_mem hi,prod_mul_distrib,← Real.exp_sum] at hp
  exact hp.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h)
    (prod_nonneg fun _ _ => sq_nonneg _))

end HeckeShadow.Jacobi
end
end
-- === Section: PrimeSelection ===
section
/- Minimise the total pair energy after trimming high charges. Exchanging
one point at a time controls every individual interpolation denominator. -/
noncomputable section
namespace HeckeShadow.Jacobi
open Finset
open scoped Classical

variable {S R T : Finset ℕ} {D : ℕ} {A : ℝ}

theorem trim [HeckeShadow.HeckeDeligneData] (hs : proper S) (ha : 0 < A) (hn : 0 < S.card)
    (he : energy S ≤ (S.card:ℝ)^2*A) :
    ∃ R ⊆ S, S.card ≤ 2*R.card ∧ ∀ i ∈ R, charge S i ≤ 2*S.card*A := by
  let U := S.filter fun i => 2*S.card*A < charge S i
  have hu : U ⊆ S := filter_subset _ _
  have ht : (U.card:ℝ)*(2*S.card*A) ≤ (S.card:ℝ)^2*A := by
    calc
      _ = ∑ _i ∈ U, 2*S.card*A := by simp
      _ ≤ ∑ i ∈ U, charge S i := sum_le_sum fun i hi =>
        (show 2*S.card*A < charge S i from (mem_filter.mp hi).2).le
      _ ≤ energy S := sum_le_sum_of_subset_of_nonneg hu fun _ hi _ => charge_nonneg hs hi
      _ ≤ _ := he
  have hc : 2*U.card ≤ S.card := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    push_cast
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < S.card*A by positivity)
    linarith
  refine ⟨S \ U,sdiff_subset,by rw [card_sdiff_of_subset hu]; omega,?_⟩
  intro i hi
  obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
  exact le_of_not_gt fun h => hn (mem_filter.mpr ⟨hi,h⟩)

theorem optimal_row (hT : T ⊆ R) (hc : T.card = D+1)
    (hmin : ∀ V ∈ R.powersetCard (D+1), energy T ≤ energy V)
    {i : ℕ} (hi : i ∈ T) (j : ℕ) (hj : j ∈ R \ T.erase i) :
    charge (T.erase i) i ≤ charge (T.erase i) j := by
  obtain ⟨hj,hne⟩ := mem_sdiff.mp hj
  have he := hmin (insert j (T.erase i)) (mem_powersetCard.mpr
    ⟨insert_subset hj ((erase_subset _ _).trans hT),
      by rw [card_insert_of_notMem hne,card_erase_of_mem hi,hc]; omega⟩)
  have h₁ := energy_insert (notMem_erase i T)
  rw [insert_erase hi] at h₁
  rw [energy_insert hne] at he
  linarith

theorem select [HeckeShadow.HeckeDeligneData] (hs : proper S) (ha : 0 < A) (hr : R ⊆ S)
    (hc : S.card ≤ 4*R.card) (hd : 8*D < S.card)
    (hb : ∀ j ∈ R, charge S j ≤ 2*S.card*A) :
    ∃ T ⊆ R, T.card = D+1 ∧ ∀ i ∈ T, condition T i (Real.exp (16*D*A)) := by
  obtain ⟨U,hu,huc⟩ := exists_subset_card_eq (show D+1 ≤ R.card by omega)
  obtain ⟨T,ht,hmin⟩ := (R.powersetCard (D+1)).exists_min_image energy
    ⟨U,mem_powersetCard.mpr ⟨hu,huc⟩⟩
  obtain ⟨ht,htc⟩ := mem_powersetCard.mp ht
  refine ⟨T,ht,htc,fun i hi => charge_condition (hs.subset (ht.trans hr)) hi ?_⟩
  let V := T.erase i
  let W := R \ V
  have hvr : V ⊆ R := (erase_subset _ _).trans ht
  have hv : V.card = D := by rw [card_erase_of_mem hi,htc]; omega
  have hw : S.card ≤ 8*W.card := by
    rw [card_sdiff_of_subset hvr]
    omega
  have hpos : 0 < W.card := by omega
  have h₁ : (W.card:ℝ)*charge V i ≤ (D:ℝ)*(2*S.card*A) := by
    calc
      _ = ∑ _j ∈ W, charge V i := by simp
      _ ≤ ∑ j ∈ W, charge V j := sum_le_sum (optimal_row ht htc hmin hi)
      _ = ∑ j ∈ V, charge W j := by
        unfold charge
        rw [sum_comm]
        exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => loss_symm k j
      _ ≤ ∑ _j ∈ V, 2*S.card*A := by
        refine sum_le_sum fun j hj => le_trans ?_ (hb j (hvr hj))
        exact sum_le_sum_of_subset_of_nonneg (show W ⊆ S from sdiff_subset.trans hr)
          fun _ hk _ => loss_nonneg hs (hr (hvr hj)) hk
      _ = _ := by rw [sum_const,nsmul_eq_mul,hv]
  apply le_of_mul_le_mul_left _ (show 0 < (W.card:ℝ) by positivity)
  refine h₁.trans ?_
  have h₂ : (S.card:ℝ) ≤ 8*W.card := by exact_mod_cast hw
  linarith [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (D:ℝ)*A by positivity)]

theorem robust_of_energy [HeckeShadow.HeckeDeligneData] (hs : proper S) (ha : 0 < A) (hd : 8*D < S.card)
    (he : energy S ≤ (S.card:ℝ)^2*A) :
    robust S D (S.card/4+1) (Real.exp (16*D*A)) := by
  intro Z hz hZ
  obtain ⟨R,hr,hc,hb⟩ := trim hs ha (by omega) he
  have hcard : S.card ≤ 4*(R \ Z).card := by
    have h : R.card ≤ (R \ Z).card + Z.card := card_le_card_sdiff_add_card
    omega
  obtain ⟨T,ht,hu⟩ := select hs ha (show R \ Z ⊆ S from sdiff_subset.trans hr)
    hcard hd (fun j hj => hb j (mem_sdiff.mp hj).1)
  exact ⟨T,ht.trans (sdiff_subset_sdiff hr (Subset.refl _)),hu⟩

end HeckeShadow.Jacobi
end
end
-- === Section: PrimePool ===
section
/- One untwisted sum on primes congruent to 1 modulo 4 works for all
eight reduced residue classes modulo 30. -/
noncomputable section
namespace HeckeShadow.Jacobi
open Finset Filter
open scoped Classical

def pool (Y : ℕ) :=
  ((Ioc (Y/3) (5*Y/12)).filter Nat.Prime).filter fun p => p % 4=1

theorem pool_mem {Y p : ℕ} (h : p ∈ pool Y) : p.Prime ∧ p ≤ Y ∧ p % 4=1 := by
  obtain ⟨h,hm⟩ := mem_filter.mp h
  obtain ⟨h,hp⟩ := mem_filter.mp h
  have ht := (mem_Ioc.mp h).2
  exact ⟨hp,by omega,hm⟩

theorem pool_proper [HeckeShadow.HeckeDeligneData] (Y : ℕ) : proper (pool Y) := by
  refine ⟨fun _ hi => (pool_mem hi).1,?_⟩
  intro i hi j hj he
  obtain ⟨hp,_,hu⟩ := pool_mem hi
  obtain ⟨hq,_,hv⟩ := pool_mem hj
  change |value i| = |value j| at he
  exact prime_square_injective hp hq (prime_nonzero hp hu) (prime_nonzero hq hv)
    (by rw [← sq_abs,he,sq_abs])

theorem sample_subset {Y : ℕ} {a : Fin 30} (ha : a.val.Coprime 30) :
    samples Y a ⊆ pool Y := by
  intro p hp
  exact mem_filter.mpr ⟨(mem_filter.mp hp).1,(sample_info ha hp).2.2.2.2⟩

theorem square_integer {p : ℕ} (hp : 0 < p) (q : ℕ) :
    4*(p:ℝ)^11*q^11*value p^2 = (coeffTau p:ℝ)^2*q^11 := by
  rw [← Radial.squareLabel_eq,Radial.squareLabel]
  push_cast
  field_simp

theorem loss_bound [HeckeShadow.HeckeDeligneData] {Y i j : ℕ} (hY : 1 ≤ Real.log Y)
    (hi : i ∈ pool Y) (hj : j ∈ pool Y) : loss i j ≤ 52*Real.log Y := by
  unfold loss
  split
  · linarith
  · rename_i hn
    obtain ⟨hp,hp',_⟩ := pool_mem hi
    obtain ⟨hq,hq',_⟩ := pool_mem hj
    have hx := hp.pos
    have hy := hq.pos
    have hz : 0 < (Y:ℝ) := by exact_mod_cast hx.trans_le hp'
    have hd := (pool_proper Y).diff hi hj hn
    have he : 1 ≤ |(4*(i:ℝ)^11*j^11)*(value i^2-value j^2)| := by
      set a : ℤ := coeffTau i ^ 2 * (j:ℤ)^11 - coeffTau j ^ 2 * (i:ℤ)^11
      have ha_eq : (4*(i:ℝ)^11*j^11)*(value i^2-value j^2) = (a : ℝ) := by
        rw [mul_sub, square_integer hx, mul_right_comm (4:ℝ), square_integer hy]
        push_cast [a]
        rfl
      rw [ha_eq]
      exact_mod_cast Int.one_le_abs (by
        exact_mod_cast (ha_eq ▸ mul_ne_zero (by positivity) hd : (a : ℝ) ≠ 0) : a ≠ 0)
    have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) he 2
    rw [one_pow,sq_abs,mul_pow] at hs
    have hu : 16/(value i^2-value j^2)^2 ≤ 256*(Y:ℝ)^44 := by
      rw [div_le_iff₀ (sq_pos_of_ne_zero hd)]
      have hb : (4*(i:ℝ)^11*j^11)^2 ≤ (4*(Y:ℝ)^11*Y^11)^2 := by gcongr
      have hc := hs.trans (mul_le_mul_of_nonneg_right hb
        (sq_nonneg (value i^2-value j^2)))
      linarith
    apply (Real.log_le_log (by positivity) hu).trans
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,
      show (256:ℝ) = 2^8 by norm_num,Real.log_pow]
    push_cast
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem pool_energy [HeckeShadow.HeckeDeligneData] : ∀ᶠ Y : ℕ in atTop,
    Real.log Y * energy (pool Y) ≤ 832*(Y:ℝ)^2 := by
  have hx : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hx.eventually (Chebyshev.eventually_primeCounting_le (show (0:ℝ) < 1 by norm_num)),
    eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)]
    with Y hπ0 hY2 hl
  rw [Nat.floor_natCast] at hπ0
  have hlog_pos := Real.log_pos (show (1:ℝ) < Y by exact_mod_cast (show 1 < Y by omega))
  have hπ : (Y.primeCounting:ℝ) * Real.log Y ≤ 4 * Y :=
    ((le_div_iff₀ hlog_pos).mp hπ0).trans (mul_le_mul_of_nonneg_right
      (by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)]) (Nat.cast_nonneg _))
  change 1 ≤ Real.log Y at hl
  have hL := Real.log_natCast_nonneg Y
  have hc : ((pool Y).card:ℝ)*Real.log Y ≤ 4*Y := by
    apply le_trans _ hπ
    apply mul_le_mul_of_nonneg_right _ hL
    rw [← Nat.primesLE_card_eq_primeCounting]
    exact Nat.cast_le.mpr (card_le_card fun p hp =>
      Nat.mem_primesLE.mpr ⟨(pool_mem hp).2.1,(pool_mem hp).1⟩)
  have he : energy (pool Y) ≤ ((pool Y).card:ℝ)^2 * (52*Real.log Y) := by
    unfold energy charge
    refine (sum_le_sum fun i hi => sum_le_sum fun j hj => loss_bound hl hi hj).trans_eq ?_
    rw [sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul]
    ring
  have hh := pow_le_pow_left₀ (by positivity) hc 2
  linarith [mul_le_mul_of_nonneg_left he hL]

end HeckeShadow.Jacobi
end
end
-- === Section: PrimeBudget ===
section
/- Explicit budget for the logarithmic energy test. -/
noncomputable section
namespace HeckeShadow.Jacobi
open Radial Finset Filter

def target (Y : ℕ) : Prop :=
  8388608 * ((deg Y:ℝ)+1) * Real.log Y * energy (pool Y) ≤ (Y:ℝ)^2

def allowance (Y : ℕ) : ℝ := Real.log Y / (32*((deg Y:ℝ)+1))

theorem class_energy [HeckeShadow.HeckeDeligneData] {Y : ℕ} {a : Fin 30} (ha : a.val.Coprime 30)
    (hl : 1 ≤ Real.log Y) (ht : target Y)
    (hc : (Y:ℝ) ≤ 512*(samples Y a).card*Real.log Y) :
    energy (samples Y a) ≤ ((samples Y a).card:ℝ)^2 * allowance Y := by
  refine (energy_mono (pool_proper Y) (sample_subset ha)).trans ?_
  unfold allowance
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < 262144*Real.log Y by linarith)
  unfold target at ht
  linarith [pow_le_pow_left₀ (Nat.cast_nonneg _) hc 2]

theorem exp_bound {Y : ℕ} (hy : 0 < Y) :
    Real.exp (16*deg Y*allowance Y) ≤ (Y:ℝ)^(1/2:ℝ) := by
  rw [Real.rpow_def_of_pos (by positivity)]
  apply Real.exp_le_exp.mpr
  rw [allowance,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith [Real.log_natCast_nonneg Y]

theorem cost_budget [HeckeShadow.HeckeDeligneData] : ∀ᶠ Y : ℕ in atTop,
    1 ≤ Real.log Y ∧
    512*Real.log Y * (4*cap Y * ((deg Y:ℝ)+1)^2 * Real.exp (16*deg Y*allowance Y)) ≤ Y := by
  have small := (isLittleO_log_rpow_rpow_atTop (↑(4:ℕ)) (by norm_num : (0:ℝ) < 1/2)).bound
    (by norm_num : (0:ℝ) < 1/10000000)
  filter_upwards [eventually_ge_atTop 1,tendsto_natCast_atTop_atTop.eventually small,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)]
    with Y hy ht hl
  change 1 ≤ Real.log Y at hl
  refine ⟨hl,?_⟩
  have hL := Real.log_natCast_nonneg Y
  change ‖(Real.log Y)^((4:ℕ):ℝ)‖ ≤ 1/10000000 * ‖(Y:ℝ)^(1/2:ℝ)‖ at ht
  rw [Real.rpow_natCast,Real.norm_eq_abs,abs_of_nonneg (by positivity),Real.norm_eq_abs,
    abs_of_nonneg (by positivity)] at ht
  have hd : (deg Y:ℝ) ≤ 2*Real.log Y := by
    unfold deg
    push_cast
    linarith [Nat.floor_le (by positivity : 0 ≤ (Real.log Y)^(1/8:ℝ)),
      Real.rpow_le_self_of_one_le hl (by norm_num : (1/8:ℝ) ≤ 1)]
  have hcap : (cap Y:ℝ) ≤ 480*Real.log Y := by
    unfold cap
    push_cast
    linarith
  have hc : (deg Y:ℝ)+1 ≤ 3*Real.log Y := by linarith
  have hp : 512*Real.log Y * (4*cap Y * ((deg Y:ℝ)+1)^2) ≤ (Y:ℝ)^(1/2:ℝ) := by
    calc
      _ ≤ 512*Real.log Y * (4*(480*Real.log Y) * (3*Real.log Y)^2) := by gcongr
      _ ≤ _ := by linarith [pow_nonneg hL 4]
  rw [← mul_assoc]
  apply (mul_le_mul hp (exp_bound hy) (Real.exp_pos _).le (by positivity)).trans_eq
  rw [← Real.rpow_add (by positivity)]
  norm_num

theorem numeric_test {Y : ℕ} {S : Finset ℕ} (hl : 1 ≤ Real.log Y)
    (hb : 512*Real.log Y * (4*cap Y * ((deg Y:ℝ)+1)^2 * Real.exp (16*deg Y*allowance Y)) ≤ Y)
    (hc : (Y:ℝ) ≤ 512*S.card*Real.log Y) :
    8*deg Y < S.card ∧
    (cap Y:ℝ) * (((deg Y:ℝ)+1)^2 * Real.exp (16*deg Y*allowance Y)) ≤ (↑(S.card/4+1:ℕ):ℝ) := by
  have hh : 4*(cap Y:ℝ)*((deg Y:ℝ)+1)^2 * Real.exp (16*deg Y*allowance Y) ≤ S.card := by
    apply le_of_mul_le_mul_left _ (show 0 < 512*Real.log Y by linarith)
    linarith
  constructor
  · have hu : (1:ℝ) ≤ ((deg Y:ℝ)+1)^2 * Real.exp (16*deg Y*allowance Y) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by simp))
        (Real.one_le_exp (by unfold allowance; have := Real.log_natCast_nonneg Y; positivity))
    have hv := mul_le_mul_of_nonneg_left hu (show (0:ℝ) ≤ 4*cap Y by positivity)
    have hw : 4*(cap Y:ℝ) ≤ S.card := by linarith
    unfold cap at hw
    push_cast at hw
    apply Nat.cast_lt (α:=ℝ) |>.mp
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) (deg Y)]
  · have hr : (S.card:ℝ) ≤ 4*(↑(S.card/4+1:ℕ):ℝ) := by
      exact_mod_cast (show S.card ≤ 4*(S.card/4+1) by omega)
    linarith

end HeckeShadow.Jacobi
end
end
-- === Section: PrimeFinish ===
section
/- The signed variant is unconditional. The original boxed problem follows
from a saving for a single logarithmic energy on each prime interval. -/
noncomputable section
namespace HeckeShadow.Jacobi
open Radial Partial Finset Polynomial Filter

theorem energy_frame [HeckeShadow.HeckeDeligneData] [HeckeShadow.PrimeResidueLowerData] : ∀ᶠ Y : ℕ in atTop, target Y →
    ∀ a : Fin 30, a.val.Coprime 30 → ∀ z : ℝ, |z| ≤ 1 →
    ∀ g : ℝ[X], g.natDegree ≤ deg Y →
      (cap Y:ℝ) * (eval z g)^2 ≤ ∑ i ∈ samples Y a, (eval (value i) g)^2 := by
  filter_upwards [sample_lower,cost_budget] with Y hs hb
  intro ht a ha z hz g hg
  obtain ⟨hl,hb⟩ := hb
  have hc := (hs a ha).2
  have he := class_energy ha hl ht hc
  obtain ⟨hd,hm⟩ := numeric_test hl hb hc
  have hr := robust_of_energy (sample_proper ha)
    (show 0 < allowance Y by
      unfold allowance
      have : 0 < Real.log Y := by linarith
      positivity) hd he
  have hf := frame (sample_inj ha) (sample_proper ha).1 (Real.exp_pos _).le hr hz hg
  apply le_of_mul_le_mul_left _ (show 0 < ((deg Y:ℝ)+1)^2 *
    Real.exp (16*deg Y*allowance Y) by positivity)
  exact le_trans (by rw [← mul_assoc,mul_comm _ (cap Y:ℝ)]
                     exact mul_le_mul_of_nonneg_right hm (sq_nonneg _)) hf

theorem energy_block [HeckeShadow.HeckeDeligneData] [HeckeShadow.PrimeResidueLowerData] : ∀ᶠ Y : ℕ in atTop, target Y →
    ∀ n : ℕ, 93 ≤ n → n ≤ Y → 2*Y ≤ 3*n → Scan.taskAt n := by
  filter_upwards [energy_frame] with Y h
  intro ht n hn hy hx
  apply goal_of_edgeTest hn
  intro p hp _
  left
  by_contra hd
  obtain ⟨g,hg,q,hq,hb⟩ := peak hn hp hd
  have hdeg := Scan.degree_mono (by omega : 1 ≤ n) hy
  have hcap : cap n ≤ cap Y := by unfold cap; omega
  have ha : (tag p).val.Coprime 30 := reduced hn hp
  have hs : samples Y (tag p) ⊆ fibre n p :=
    (in_core ha hx).trans (core_subset le_rfl hy (tag p))
  have h₁ {i : ℕ} (hi : i ∈ central n) :
      (cap n:ℝ) * (eval (value i) g)^2 ≤ ∑ j ∈ fibre n p, (eval (value j) g)^2 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcap) (sq_nonneg _)).trans
      ((h ht _ ha _ (prime_value_bound (mem_filter.mp hi).2) g (hg.trans hdeg)).trans
        (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => sq_nonneg _))
  have hv := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (cap n))
    (sq_nonneg (|eval (value p) g| - |eval (value q) g|))
  rw [sub_sq,sq_abs,sq_abs] at hv
  linarith [h₁ hp,h₁ (mem_filter.mp hq).1]

theorem failure_energy [HeckeShadow.HeckeDeligneData] [HeckeShadow.PrimeResidueLowerData] : ∀ᶠ Y : ℕ in atTop,
    ∀ n : ℕ, 93 ≤ n → n ≤ Y → 2*Y ≤ 3*n → ¬Scan.taskAt n →
      (Y:ℝ)^2 < 8388608 * ((deg Y:ℝ)+1) * Real.log Y * energy (pool Y) := by
  filter_upwards [energy_block] with Y hb
  exact fun n hn hy hx hf => lt_of_not_ge fun ht => hf (hb ht n hn hy hx)

/-- One pair of prime intervals at each dyadic scale, independent of n. -/
def sparseInput : Prop := ∀ᶠ k : ℕ in atTop, target (3*2^k) ∧ target (4*2^k)

theorem from_energy [HeckeShadow.HeckeDeligneData] [HeckeShadow.PrimeResidueLowerData] (h : sparseInput) :
    ∃ N : ℕ, ∀ n ≥ N, Even n → GoalAt n := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp h
  obtain ⟨B,hB⟩ := eventually_atTop.mp energy_block
  refine ⟨max (max 93 B) (2*2^K),fun n hn _ => ?_⟩
  let k := Nat.log 2 (n/2)
  have hk : K ≤ k := Nat.le_log_of_pow_le (by decide) (by omega)
  have h₁ : 2^k ≤ n/2 := Nat.pow_log_le_self _ (by omega)
  have h₂ : n/2 < 2^k*2 := by
    rw [← pow_succ]
    exact Nat.lt_pow_succ_log_self (by decide) _
  rcases le_total n (3*2^k) with h'|h'
  · exact hB (3*2^k) (by omega) (hK k hk).1 n (by omega) h' (by omega)
  · exact hB (4*2^k) (by omega) (hK k hk).2 n (by omega) (by omega) (by omega)

theorem frozen_of_energy [HeckeShadow.HeckeDeligneData] [HeckeShadow.PrimeResidueLowerData] (h : sparseInput) : (by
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
  exact from_energy h

/-- Exact task with only the interval constraint on h removed. -/
theorem frozen_signed [HeckeShadow.HeckeDeligneData] [HeckeShadow.PrimeResidueLowerData] : (by
  classical
  exact
    let tau : ℕ → ℤ := fun n => ((Polynomial.X : Polynomial ℤ) *
      (∏ j ∈ Finset.Icc 1 n, (1 - (Polynomial.X : Polynomial ℤ)^j)^24)).coeff n
    let x := fun p : ℕ => (tau p : ℝ)/(2*(p:ℝ)^(11/2:ℝ))
    ∃ N₀ : ℕ, ∀ n ≥ N₀, Even n →
      let P := (Finset.Icc ((n+2)/3) ((2*n)/3)).filter Nat.Prime
      let d := ⌊(Real.log n)^(1/8:ℝ)⌋₊
      ∃ h : ℕ → ℝ, (∀ p, p ∉ P → h p = 0) ∧
        (∀ p ∈ P, h p * h (n-p) = 0) ∧
        ∀ a : Fin 30, ∀ k : ℕ, k ≤ 2*d →
          let F := P.filter (fun p => p % 30 = a.val)
          (∑ p ∈ F, h p * Real.log p * (x p)^k) = ∑ p ∈ F, Real.log p * (x p)^k) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp signed_eventually
  refine ⟨N,fun n hn _ => ?_⟩
  obtain ⟨h,hs,hr,hm⟩ := hN n hn
  exact ⟨h,fun p hp => Classical.byContradiction fun hne => hp (hs p hne).1,hr,
    fun a => (hm a).1⟩

end HeckeShadow.Jacobi
end
end
-- === Section: PrimeBits ===
section
/- The energy saving can be asked as an integer problem. A pair contributes
the bit length of the integer quotient of its scale by its cross-difference. -/
noncomputable section
namespace HeckeShadow.Jacobi
open Finset

def cross (i j : ℕ) := (coeffTau i ^ 2 * (j:ℤ)^11 - coeffTau j ^ 2 * (i:ℤ)^11).natAbs
def scale (i j : ℕ) := 16*i^11*j^11
def bits (i j : ℕ) :=
  if i = j then 0 else Nat.log 2 (scale i j / cross i j) + 1
def bitSum (Y : ℕ) := ∑ i ∈ pool Y, ∑ j ∈ pool Y, bits i j

theorem cross_eq {i j : ℕ} (hi : 0 < i) (hj : 0 < j) :
    (cross i j:ℝ) = 4*(i:ℝ)^11*j^11*|value i^2-value j^2| := by
  unfold cross
  rw [← Int.cast_natCast (R:=ℝ),Int.natCast_natAbs,Int.cast_abs,
    ← abs_of_pos (show 0 < 4*(i:ℝ)^11*j^11 by positivity),← abs_mul,mul_sub,
    square_integer hi,mul_right_comm (4:ℝ),square_integer hj]
  push_cast
  rfl

theorem bits_bound [HeckeShadow.HeckeDeligneData] {Y i j : ℕ} (hi : i ∈ pool Y) (hj : j ∈ pool Y) :
    loss i j ≤ 2 * (bits i j:ℝ) := by
  by_cases he : i = j
  · simp [loss,bits,he]
  have hx := (pool_mem hi).1.pos
  have hy := (pool_mem hj).1.pos
  have hd := (pool_proper Y).diff hi hj he
  have hz : 0 < cross i j := by
    apply Nat.cast_pos (α:=ℝ) |>.mp
    rw [cross_eq hx hy]
    positivity
  have hb : scale i j < 2^(bits i j)*cross i j := by
    rw [bits,ite_eq_right he]
    exact (Nat.div_lt_iff_lt_mul hz).mp (Nat.lt_pow_succ_log_self (by decide) _)
  have hb' : (scale i j:ℝ) < 2^(bits i j)*(cross i j:ℝ) := by exact_mod_cast hb
  rw [scale,cross_eq hx hy] at hb'
  push_cast at hb'
  have ha : 4 < (2:ℝ)^bits i j * |value i^2-value j^2| := by
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 4*(i:ℝ)^11*j^11)
    linarith
  have ht : 16/(value i^2-value j^2)^2 ≤ ((2:ℝ)^bits i j)^2 := by
    rw [div_le_iff₀ (sq_pos_of_ne_zero hd),← sq_abs (value i^2-value j^2),← mul_pow]
    exact (show (16:ℝ) = 4^2 by norm_num).le.trans (pow_le_pow_left₀ (by norm_num) ha.le _)
  rw [loss,ite_eq_right he]
  refine (Real.log_le_log (by positivity) ht).trans ?_
  rw [Real.log_pow,Real.log_pow]
  push_cast
  linarith [mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
    (Nat.cast_nonneg (α:=ℝ) (bits i j)),Nat.cast_nonneg (α:=ℝ) (bits i j)]

theorem energy_bits [HeckeShadow.HeckeDeligneData] (Y : ℕ) : energy (pool Y) ≤ 2*(bitSum Y:ℝ) := by
  unfold energy charge bitSum
  push_cast
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [mul_sum]
  exact sum_le_sum fun _ hj => bits_bound hi hj

end HeckeShadow.Jacobi
end
end

end GoldbachCircleToolkit.HeckePoleLong
