/-
Pure-Mathlib base toolkit for Ramanujan Δ Hecke-shadow reductions, Vaaler Chebyshev
trace sums, and explicit arithmetic interface classes (`HeckeDeligneData`,
`PrimeResidueLowerData`, `ProgressionMomentsData`, `VaalerSandwichData`).

Attribution: adapted (decoupled from upstream `goldbach-proofs` `Conjectures.*` imports into
pure-Mathlib Tier-1 definitions and explicit hypothesis typeclasses, with zero external axioms)
from the contributor's own closed upstream PR `CGandGameEngineLearner/goldbach-proofs#11346`
(`Conjectures/Goldbach/PoleLong/HeckeShadowBase.lean`, `PrimePower.lean`, Apache-2.0, see LICENSE).
Full provenance lives in `docs/attribution.d/HeckePoleBaseKit.md`.
-/

import Mathlib

set_option linter.concreteInstances false

namespace GoldbachCircleToolkit.HeckePoleLong

-- === Pure-Mathlib foundational definitions and explicit arithmetic interface classes ===
section
open Finset Filter ArithmeticFunction
open scoped Classical

namespace Vaaler
noncomputable section

/-- Degree-`m` Chebyshev polynomial of the second kind evaluated as a symmetric exponential sum. -/
def U (m : ℕ) (t : ℝ) : ℝ :=
  ((Finset.Icc 0 m).sum (fun j =>
    Complex.exp ((((2 * (j : ℤ) - (m : ℤ) : ℤ) : ℝ) * t : ℝ) * Complex.I))).re

/-- Sato-Tate measure of `[a, b]` on `[0, π]`. -/
def mu (a b : ℝ) : ℝ :=
  (2 / Real.pi) * intervalIntegral (fun t : ℝ => (Real.sin t) ^ 2) a b MeasureTheory.volume

theorem U_cos (m : ℕ) (t : ℝ) :
    U m t = ∑ j ∈ Finset.range (m + 1), Real.cos ((2 * (j : ℝ) - m) * t) := by
  have h : Finset.Icc 0 m = Finset.range (m + 1) := by ext; simp
  simp only [U, h, Complex.re_sum, Complex.exp_ofReal_mul_I_re]
  push_cast
  rfl

theorem U_sin (m : ℕ) (t : ℝ) :
    Real.sin t * U m t = Real.sin (((m + 1 : ℕ) : ℝ) * t) := by
  let f (j : ℕ) := Real.sin ((2 * (j : ℝ) - m - 1) * t)
  have h (j : ℕ) : 2 * Real.sin t * Real.cos ((2 * (j : ℝ) - m) * t) = f (j + 1) - f j := by
    unfold f
    rw [show (2 * ((j + 1 : ℕ) : ℝ) - m - 1) * t = (2 * (j : ℝ) - m) * t + t by push_cast; ring,
        sub_mul (2 * (j : ℝ) - m) 1 t, one_mul, Real.sin_add, Real.sin_sub]
    ring
  have h₁ : f (m + 1) = Real.sin (((m + 1 : ℕ) : ℝ) * t) := by
    unfold f; push_cast; ring_nf
  have h₂ : f 0 = -Real.sin (((m + 1 : ℕ) : ℝ) * t) := by
    unfold f; rw [← Real.sin_neg]; push_cast; ring_nf
  have he : 2 * Real.sin t * U m t = 2 * Real.sin (((m + 1 : ℕ) : ℝ) * t) := by
    rw [U_cos, Finset.mul_sum]
    simp only [h, Finset.sum_range_sub, h₁, h₂]
    ring
  linarith

end
end Vaaler

namespace HeckeSparseMoments
noncomputable section

def cutoff (n : ℕ) : ℝ := Real.exp ((Real.log n) ^ (7 / 8 : ℝ) / 32)
def degree (n : ℕ) : ℕ := 2 * ⌊(Real.log n) ^ (1 / 8 : ℝ)⌋₊

theorem power_bound (n : ℕ) (hn : 2 ≤ n) (x : ℝ) (hx : |x| ≤ cutoff n)
    (j : ℕ) (hj : j ≤ degree n) : |x ^ j| ≤ (n : ℝ) ^ (1 / 16 : ℝ) := by
  let L := Real.log (n : ℝ)
  have hnR : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hL : 0 < L := Real.log_pos hnR
  have hprod : L ^ (1 / 8 : ℝ) * L ^ (7 / 8 : ℝ) = L := by
    rw [← Real.rpow_add hL]; norm_num
  have hj' : (j : ℝ) ≤ 2 * L ^ (1 / 8 : ℝ) := by
    have hfloor : (j : ℝ) ≤ 2 * (⌊L ^ (1 / 8 : ℝ)⌋₊ : ℝ) := by exact_mod_cast hj
    exact hfloor.trans (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num))
  rw [abs_pow]
  apply (pow_le_pow_left₀ (abs_nonneg _) hx j).trans
  rw [cutoff, ← Real.exp_nat_mul, Real.rpow_def_of_pos (by linarith : 0 < (n : ℝ)), Real.exp_le_exp]
  change (j : ℝ) * (L ^ (7 / 8 : ℝ) / 32) ≤ L * (1 / 16)
  have h := mul_le_mul_of_nonneg_right hj' (by positivity : 0 ≤ L ^ (7 / 8 : ℝ))
  nlinarith

end
end HeckeSparseMoments

namespace OAI.LargePrimeGaps
noncomputable section

def residuePrefix (f : ℕ → ℝ) (N q a : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Ioc 0 N).filter (fun p => p % q = a), f p

end
end OAI.LargePrimeGaps

namespace HeckeNormalization
noncomputable section

theorem normalized_abs_le_one_of_sq {z : ℤ} (p : ℕ) (hp : p.Prime)
    (h : z ^ 2 ≤ 4 * (p : ℤ) ^ 11) :
    |(z : ℝ) / (2 * (p : ℝ) ^ (11 / 2 : ℝ))| ≤ 1 := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hR : (z : ℝ) ^ 2 ≤ 4 * (p : ℝ) ^ 11 := by exact_mod_cast h
  have hden : 0 < 2 * (p : ℝ) ^ (11 / 2 : ℝ) :=
    mul_pos (by norm_num) (Real.rpow_pos_of_pos hpR _)
  have hpow : ((p : ℝ) ^ (11 / 2 : ℝ)) ^ (2 : ℕ) = (p : ℝ) ^ (11 : ℕ) := by
    calc ((p : ℝ) ^ (11 / 2 : ℝ)) ^ (2 : ℕ)
        = ((p : ℝ) ^ (11 / 2 : ℝ)) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
      _ = (p : ℝ) ^ ((11 / 2 : ℝ) * 2) := (Real.rpow_mul hpR.le _ _).symm
      _ = (p : ℝ) ^ (11 : ℕ) := by
        rw [show (11 / 2 : ℝ) * 2 = ((11 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [abs_div, abs_of_pos hden, div_le_one hden]
  apply (sq_le_sq₀ (abs_nonneg _) hden.le).mp
  rw [sq_abs, mul_pow, hpow]
  simpa only [show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num] using hR

end
end HeckeNormalization

namespace HeckeShadow
noncomputable section

/-- Explicit Ramanujan `Δ` polynomial coefficient definition (`τ(n)`). -/
def coeffTau (n : ℕ) : ℤ := ((Polynomial.X : Polynomial ℤ) *
  (∏ j ∈ Finset.Icc 1 n, (1 - (Polynomial.X : Polynomial ℤ) ^ j) ^ 24)).coeff n

/-- Normalized Ramanujan `Δ` Hecke eigenvalue at prime `p`: `τ(p) / (2 p^{11/2})`. -/
def value (p : ℕ) : ℝ := (coeffTau p : ℝ) / (2 * (p : ℝ) ^ (11 / 2 : ℝ))

/-- Normalized Ramanujan `Δ` coefficient at arbitrary `n`: `τ(n) / n^{11/2}`. -/
def normalizedTau (n : ℕ) : ℝ := (coeffTau n : ℝ) / (n : ℝ) ^ (11 / 2 : ℝ)

theorem coeffTau_one : coeffTau 1 = 1 := by
  unfold coeffTau
  have h1 : Finset.Icc (1 : ℕ) 1 = {1} := rfl
  rw [h1, Finset.prod_singleton, Polynomial.coeff_X_mul, Polynomial.coeff_zero_eq_eval_zero]
  norm_num

/-- Explicit arithmetic input interface for Ramanujan `Δ` (Deligne 1974 bound, Mordell-Hecke
prime-power recurrence, and Jacobi mod-4 nonvanishing on primes `p ≡ 1 (mod 4)`). -/
class HeckeDeligneData : Prop where
  tau_bound : ∀ p : ℕ, p.Prime → coeffTau p ^ 2 ≤ 4 * (p : ℤ) ^ 11
  normalized_rec : ∀ {p : ℕ}, p.Prime → ∀ m : ℕ,
    normalizedTau (p ^ (m + 2)) =
      normalizedTau p * normalizedTau (p ^ (m + 1)) - normalizedTau (p ^ m)
  prime_mod_four : ∀ {p : ℕ}, p.Prime → p % 4 = 1 → coeffTau p ≡ 2 [ZMOD 4]

/-- Explicit arithmetic-progression prime count interface modulo 30 and modulo 60
(e.g. from Bombieri-Vinogradov / Siegel-Walfisz). -/
class PrimeResidueLowerData : Prop where
  mod30 : ∀ᶠ N : ℕ in atTop, ∀ a : Fin 30, Nat.Coprime a.val 30 →
    |OAI.LargePrimeGaps.residuePrefix vonMangoldt N 30 a.val - (N : ℝ) / 8| ≤ (N : ℝ) / 512
  mod60 : ∀ᶠ N : ℕ in atTop, ∀ a : Fin 60, Nat.Coprime a.val 60 →
    |OAI.LargePrimeGaps.residuePrefix vonMangoldt N 60 a.val - (N : ℝ) / 16| ≤ (N : ℝ) / 2048

/-- Explicit progression-moment discrepancy interface (e.g. TH-8004). -/
class ProgressionMomentsData : Prop where
  exists_bound :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ n ≥ N₀, Even n →
      ∀ E : Finset ℕ, E ⊆ Finset.range (n + 1) →
        ∃ U : Finset ℕ, U ⊆ E ∧ (∀ p ∈ U, n - p ∉ U) ∧
          ∀ l u q r : ℕ, l ≤ u → u ≤ n → 0 < q → r < q →
            let prog := (Finset.Icc l u).filter (fun p => p % q = r)
            let A := E ∩ prog
            let err := |2 * ((U ∩ prog).card : ℝ) - (A.card : ℝ)|
            err ≤ C * (n : ℝ) ^ (1 / 4 : ℝ) ∧
              ((∀ p ∈ E, Nat.Prime p) →
                err ≤ C * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ) ∧
                  ∀ j : ℕ, j ≤ 2 * ⌊(Real.log n) ^ (1 / 8 : ℝ)⌋₊ →
                    |∑ p ∈ A, (2 * (if p ∈ U then (1 : ℝ) else 0) - 1) *
                        Real.log p * (value p) ^ j|
                      ≤ C * (n : ℝ) ^ (1 / 4 : ℝ) * (Real.log n) ^ (7 / 8 : ℝ))

/-- Explicit Vaaler-Selberg Chebyshev/Sato-Tate sandwich interface. -/
class VaalerSandwichData : Prop where
  exists_sandwich :
    ∃ C_V : ℝ, 0 < C_V ∧
      ∀ (a b : ℝ) (M : ℕ), 0 ≤ a → a ≤ b → b ≤ Real.pi → 2 ≤ M →
        ∃ (b_minus b_plus : ℕ → ℝ),
          (∀ m ≤ M, |b_minus m| ≤ C_V ∧ |b_plus m| ≤ C_V) ∧
          |b_minus 0 - Vaaler.mu a b| ≤ C_V / (M : ℝ) ∧
          |b_plus 0 - Vaaler.mu a b| ≤ C_V / (M : ℝ) ∧
          ∀ t : ℝ, 0 ≤ t → t ≤ Real.pi →
            (Finset.Icc 0 M).sum (fun m => b_minus m * Vaaler.U m t) ≤
              (if a ≤ t ∧ t ≤ b then (1 : ℝ) else 0) ∧
            (if a ≤ t ∧ t ≤ b then (1 : ℝ) else 0) ≤
              (Finset.Icc 0 M).sum (fun m => b_plus m * Vaaler.U m t)

end
end HeckeShadow
end

-- === Section: HeckeShadowBase ===
section
namespace HeckeShadow
noncomputable section
open Finset

/-- An exact simultaneous correction from a lower bound on the
weighted absolute values of all polynomials on the retained points. -/
theorem repair {D : ℕ} (F U : Finset ℕ) (v : ℕ → Fin (D+1) → ℝ) (B : ℝ)
    (err : ∀ j, |∑ p ∈ F, (2 * (if p ∈ U then (1:ℝ) else 0) - 1) * v p j| ≤ B)
    (spread : ∀ c : Fin (D+1) → ℝ,
      (∑ j, |c j| * B) ≤ ∑ p ∈ F, if p ∈ U then |∑ j, c j * v p j| else 0) :
    ∃ h : ℕ → ℝ, (∀ p, 0 ≤ h p ∧ h p ≤ 3) ∧ (∀ p, p ∉ U → h p = 0) ∧
      ∀ j, (∑ p ∈ F, h p * v p j) = ∑ p ∈ F, v p j := by
  classical
  let w (p : ℕ) := if p ∈ U then (1:ℝ) else 0
  let T : (ℕ → ℝ) →ₗ[ℝ] (Fin (D+1) → ℝ) :=
    { toFun := fun b => ∑ p ∈ F, (b p * w p) • v p
      map_add' := by intro a b; simp [add_mul, add_smul, sum_add_distrib]
      map_smul' := by intro a b; simp [mul_assoc, smul_sum, mul_smul] }
  have hc : Continuous T := by
    change Continuous (fun b : ℕ → ℝ => ∑ p ∈ F, (b p * w p) • v p)
    fun_prop
  let K := Set.Icc (fun _ : ℕ => (-1:ℝ)) (fun _ => (1:ℝ))
  let r := ∑ p ∈ F, (2 * w p - 1) • v p
  have hr : r ∈ T '' K := by
    by_contra hn
    obtain ⟨L, u, hu, hl⟩ := geometric_hahn_banach_closed_point
      ((convex_Icc (𝕜 := ℝ) _ _).linear_image T) (isCompact_Icc.image hc).isClosed hn
    let c := fun j => L (Pi.single j 1)
    have rep (y : Fin (D+1) → ℝ) : L y = ∑ j, c j * y j := by
      have hy : y = ∑ j, y j • (Pi.single j 1 : Fin (D+1) → ℝ) := by
        ext k
        simp [Pi.single_apply]
      conv => lhs; rw [hy]
      simp [map_sum, c, mul_comm]
    let b := fun p => if 0 ≤ L (v p) then (1:ℝ) else -1
    have hb : b ∈ K := by
      constructor <;> intro p <;> simp only [b] <;> split <;> norm_num
    have hle : L r ≤ L (T b) := by
      calc
        L r = ∑ j, c j * r j := rep r
        _ ≤ ∑ j, |c j| * B := by
          apply sum_le_sum
          intro j _
          refine (le_abs_self _).trans ?_
          rw [abs_mul]
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          simpa [r, w, sum_apply] using err j
        _ ≤ _ := spread c
        _ = L (T b) := by
          change _ = L (∑ p ∈ F, (b p * w p) • v p)
          rw [map_sum]
          apply sum_congr rfl
          intro p _
          rw [← rep, map_smul, smul_eq_mul]
          by_cases hp : p ∈ U
          · simp only [hp, ite_true, b, w, mul_one]
            split
            · rw [abs_of_nonneg (by assumption), one_mul]
            · rw [abs_of_neg (by linarith), neg_one_mul]
          · simp [w, hp]
    exact (not_lt_of_ge hle) (lt_trans (hu _ ⟨b,hb,rfl⟩) hl)
  obtain ⟨b, hb, he⟩ := hr
  refine ⟨fun p => (2 - b p) * w p, ?_, ?_, ?_⟩
  · intro p
    have hl : -1 ≤ b p := hb.1 p
    have hu : b p ≤ 1 := hb.2 p
    by_cases hp : p ∈ U <;> simp [w, hp]; constructor <;> linarith
  · intro p hp; simp [w,hp]
  · intro j
    have hj := congrFun he j
    change (∑ p ∈ F, (b p * w p) • v p) j = _ at hj
    simp only [r, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_mul, one_mul,
      sum_sub_distrib] at hj
    simp only [sub_mul, sum_sub_distrib]
    linarith

open Polynomial

theorem away {D : ℕ} (g : ℂ[X]) (hg : g.natDegree ≤ D)
    (z : ℂ) {δ : ℝ} (hδ : 0 < δ) (h1 : δ ≤ 1)
    (hz : ∀ a ∈ g.roots, δ * max 1 ‖a‖ ≤ ‖z-a‖) :
    δ^D * g.mahlerMeasure ≤ ‖g.eval z‖ := by
  have hs := IsAlgClosed.splits g
  have hh := Multiset.prod_map_le_prod_map₀ (s := g.roots)
    (fun a => δ * max 1 ‖a‖) (fun a => ‖z-a‖) (by intros; positivity) hz
  rw [Multiset.prod_map_mul] at hh
  simp only [Multiset.map_const', Multiset.prod_replicate, ← hs.natDegree_eq_card_roots] at hh
  rw [hs.eval_eq_prod_roots, norm_mul, Multiset.norm_prod, Multiset.map_map,
    mahlerMeasure_eq_leadingCoeff_mul_prod_roots, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hδ.le h1 hg)
    (zero_le_one.trans (one_le_prod_max_one_norm_roots g))) hh

def basis (D : ℕ) (x : ℕ → ℝ) (p : ℕ) (j : Fin (D+1)) :=
  Real.log p * x p ^ (j : ℕ)

def separated (x : ℕ → ℝ) (δ : ℝ) (R : Multiset ℂ) (p : ℕ) : Prop :=
  ∀ a ∈ R, δ * max 1 ‖a‖ ≤ ‖(x p : ℂ) - a‖

open scoped Classical in
theorem spread_of_mass {D : ℕ} (F U : Finset ℕ) (x : ℕ → ℝ)
    (B δ : ℝ) (hb : 0 ≤ B) (hδ : 0 < δ) (h1 : δ ≤ 1)
    (mass : ∀ R : Multiset ℂ, R.card ≤ D →
      ((D+1:ℕ):ℝ) * 2^D * B ≤
        (∑ p ∈ (F ∩ U).filter (separated x δ R), Real.log p) * δ^D)
    (c : Fin (D+1) → ℝ) :
    (∑ j, |c j| * B) ≤ ∑ p ∈ F, if p ∈ U then |∑ j, c j * basis D x p j| else 0 := by
  let g : ℂ[X] := ∑ j, C (c j : ℂ) * X ^ (j : ℕ)
  have hg : g.natDegree ≤ D := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ i.isLt)
  have hc (j : Fin (D+1)) : |c j| ≤ 2^D * g.mahlerMeasure := by
    have he : g.coeff j = (c j : ℂ) := by
      simp [g, Fin.val_inj]
    rw [← Real.norm_eq_abs, ← Complex.norm_real, ← he]
    apply (g.norm_coeff_le_choose_mul_mahlerMeasure j).trans
    apply mul_le_mul_of_nonneg_right _ g.mahlerMeasure_nonneg
    exact_mod_cast (Nat.choose_le_two_pow g.natDegree j).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) hg)
  let S := (F ∩ U).filter (separated x δ g.roots)
  have ms := mass g.roots ((IsAlgClosed.splits g).natDegree_eq_card_roots.symm.le.trans hg)
  calc
    _ ≤ ∑ _j : Fin (D+1), (2^D * g.mahlerMeasure) * B :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hc j) hb
    _ = ((D+1:ℕ):ℝ) * 2^D * B * g.mahlerMeasure := by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ ((∑ p ∈ S, Real.log p) * δ^D) * g.mahlerMeasure :=
      mul_le_mul_of_nonneg_right ms g.mahlerMeasure_nonneg
    _ = ∑ p ∈ S, Real.log p * (δ^D * g.mahlerMeasure) := by rw [mul_assoc, sum_mul]
    _ ≤ ∑ p ∈ S, if p ∈ U then |∑ j, c j * basis D x p j| else 0 := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hpu, hsep⟩ := mem_filter.mp hp
      rw [ite_eq_left (mem_inter.mp hpu).2]
      have he : g.eval (x p : ℂ) = ((∑ j, c j * x p ^ (j:ℕ) : ℝ) : ℂ) := by
        simp [g, eval_finsetSum]
      have h := away g hg (x p) hδ h1 hsep
      rw [he, Complex.norm_real, Real.norm_eq_abs] at h
      have hl := Real.log_natCast_nonneg p
      have eq : (∑ j, c j * basis D x p j) = Real.log p * ∑ j, c j * x p ^ (j:ℕ) := by
        rw [mul_sum]; exact sum_congr rfl (by intros; unfold basis; ring)
      rw [eq, abs_mul, abs_of_nonneg hl]
      exact mul_le_mul_of_nonneg_left h hl
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
      (fun _ hp => (mem_inter.mp (mem_filter.mp hp).1).1)
      (by intros; split <;> positivity)

open scoped Classical
def cls (P : Finset ℕ) (a : Fin 30) := P.filter (fun p => p % 30 = a.val)

def budget (n : ℕ) (C : ℝ) := C * (n:ℝ)^(1/4:ℝ)
def errorSize (n : ℕ) (C : ℝ) := budget n C * (Real.log n)^(7/8:ℝ)

def Sparse (F : Finset ℕ) (x : ℕ → ℝ) (D : ℕ) (E B : ℝ) : Prop :=
  ∃ δ K : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 ≤ K ∧
    (∀ a : ℂ, ((F.filter fun p => ‖(x p : ℂ)-a‖ < δ * max 1 ‖a‖).card : ℝ) ≤ K) ∧
    ((D+1:ℕ):ℝ) * 2^D * B ≤ (((F.card:ℝ) - E)/2 - D*K) * δ^D

theorem many_away (F U : Finset ℕ) (x : ℕ → ℝ) (δ K : ℝ) (_hk : 0 ≤ K)
    (ha : ∀ a : ℂ, ((F.filter fun p => ‖(x p : ℂ)-a‖ < δ * max 1 ‖a‖).card : ℝ) ≤ K)
    (R : Multiset ℂ) :
    ((F ∩ U).card:ℝ) ≤ ((F ∩ U).filter (separated x δ R)).card + (R.card:ℝ)*K := by
  induction R using Multiset.induction_on with
  | empty =>
    simp only [Multiset.card_zero, Nat.cast_zero, zero_mul, add_zero]
    exact_mod_cast card_le_card (show F ∩ U ⊆ (F ∩ U).filter (separated x δ 0) from
      fun p hp => mem_filter.mpr ⟨hp, by simp [separated]⟩)
  | @cons a R ih =>
    let bad := F.filter fun p => ‖(x p : ℂ)-a‖ < δ * max 1 ‖a‖
    let good := (F ∩ U).filter (separated x δ (a ::ₘ R))
    have hsub : (F ∩ U).filter (separated x δ R) ⊆ good ∪ bad := by
      intro p hp
      obtain ⟨h,hs⟩ := mem_filter.mp hp
      by_cases hh : ‖(x p : ℂ)-a‖ < δ * max 1 ‖a‖
      · exact mem_union_right _ (mem_filter.mpr ⟨(mem_inter.mp h).1,hh⟩)
      · apply mem_union_left
        refine mem_filter.mpr ⟨h,?_⟩
        intro z hz
        rcases Multiset.mem_cons.mp hz with rfl | hz
        · exact le_of_not_gt hh
        · exact hs z hz
    have he : (((F ∩ U).filter (separated x δ R)).card:ℝ) ≤
        (good.card:ℝ) + (bad.card:ℝ) := by
      exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
    have hb : (bad.card:ℝ) ≤ K := ha a
    rw [Multiset.card_cons, Nat.cast_add, Nat.cast_one]
    change _ ≤ (good.card:ℝ) + _
    linarith

theorem repair_class {D : ℕ} (F U : Finset ℕ) (x : ℕ → ℝ)
    (E B : ℝ) (hb : 0 ≤ B) (hl : ∀ p ∈ F, 1 ≤ Real.log p)
    (hc : |2 * ((F ∩ U).card:ℝ) - F.card| ≤ E)
    (hm : ∀ j : Fin (D+1), |∑ p ∈ F, (2 * (if p ∈ U then (1:ℝ) else 0) - 1)
      * basis D x p j| ≤ B)
    (hs : F.Nonempty → Sparse F x D E B) :
    ∃ h : ℕ → ℝ, (∀ p, 0 ≤ h p ∧ h p ≤ 3) ∧ (∀ p, p ∉ U → h p = 0) ∧
      ∀ j : Fin (D+1), (∑ p ∈ F, h p * basis D x p j) = ∑ p ∈ F, basis D x p j := by
  rcases F.eq_empty_or_nonempty with hf|hf
  · exact ⟨fun _ => 0, by simp [hf]⟩
  obtain ⟨δ,K,hd,h1,hk,ha,hbgt⟩ := hs hf
  apply repair F U (basis D x) B hm
  apply spread_of_mass F U x B δ hb hd h1
  intro R hR
  refine hbgt.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  let S := (F ∩ U).filter (separated x δ R)
  have hsize := many_away F U x δ K hk ha R
  have hdk := mul_le_mul_of_nonneg_right (show (R.card:ℝ) ≤ D by exact_mod_cast hR) hk
  calc
    _ ≤ (S.card:ℝ) := by unfold S; linarith [(abs_le.mp hc).1]
    _ = ∑ _p ∈ S, (1:ℝ) := by simp
    _ ≤ _ := sum_le_sum fun p hp => hl p (mem_inter.mp (mem_filter.mp hp).1).1

def central (n : ℕ) := (Finset.Icc ((n+2)/3) ((2*n)/3)).filter Nat.Prime
def deg (n : ℕ) : ℕ := 2*⌊(Real.log n)^(1/8:ℝ)⌋₊

/-- The sole remaining distribution input, independent of the chosen colouring. -/
def Distribution : Prop :=
  ∀ C : ℝ, 0 < C → ∃ N : ℕ, ∀ n ≥ N, Even n → ∀ a : Fin 30,
    (cls (central n) a).Nonempty →
      Sparse (cls (central n) a) value (deg n) (budget n C) (errorSize n C)

def GoalAt (n : ℕ) : Prop :=
  ∃ h : ℕ → ℝ, (∀ p, 0 ≤ h p ∧ h p ≤ 3) ∧ (∀ p, p ∉ central n → h p = 0) ∧
    (∀ p ∈ central n, h p * h (n-p) = 0) ∧
    ∀ a : Fin 30, ∀ k : ℕ, k ≤ deg n →
      (∑ p ∈ cls (central n) a, h p * Real.log p * (value p)^k) =
      ∑ p ∈ cls (central n) a, Real.log p * (value p)^k

theorem assemble (n : ℕ) (hn : 9 ≤ n) (C : ℝ) (hC : 0 < C)
    (U : Finset ℕ) (hu : U ⊆ central n) (hr : ∀ p ∈ U, n-p ∉ U)
    (hd : ∀ a, (cls (central n) a).Nonempty →
      Sparse (cls (central n) a) value (deg n) (budget n C) (errorSize n C))
    (hc : ∀ a, |2 * (((cls (central n) a) ∩ U).card:ℝ)
      - (cls (central n) a).card| ≤ budget n C)
    (hm : ∀ a, ∀ j : ℕ, j ≤ deg n →
      |∑ p ∈ cls (central n) a, (2*(if p ∈ U then (1:ℝ) else 0)-1)*Real.log p*value p^j|
        ≤ errorSize n C) : GoalAt n := by
  have hb : 0 ≤ errorSize n C := by
    unfold errorSize budget
    have := Real.log_natCast_nonneg n
    positivity
  have hl (a : Fin 30) (p : ℕ) (hp : p ∈ cls (central n) a) : 1 ≤ Real.log p := by
    have hi := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
    have h3 : (3:ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
    exact (Real.le_log_iff_exp_le (by linarith)).mpr (Real.exp_one_lt_three.le.trans h3)
  have hj (a : Fin 30) (j : Fin (deg n+1)) :
      |∑ p ∈ cls (central n) a, (2*(if p ∈ U then (1:ℝ) else 0)-1) *
        basis (deg n) value p j| ≤ errorSize n C := by
    simpa only [basis, mul_assoc] using hm a j (Nat.le_of_lt_succ j.isLt)
  choose h hh hs he using fun a => repair_class (cls (central n) a) U value
    (budget n C) (errorSize n C) hb (hl a) (hc a) (hj a) (hd a)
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

theorem reduction [HeckeShadow.ProgressionMomentsData] (dist : Distribution) :
    ∃ N : ℕ, ∀ n ≥ N, Even n → GoalAt n := by
  obtain ⟨C,hC,N,_,hN⟩ := ProgressionMomentsData.exists_bound
  obtain ⟨M,hM⟩ := dist C hC
  refine ⟨max 9 (max M N), ?_⟩
  intro n hn he
  let P := central n
  have hp : P ⊆ range (n+1) := by
    intro p h
    have hle := (mem_Icc.mp (mem_filter.mp h).1).2
    exact mem_range.mpr (by omega)
  have hpr : ∀ p ∈ P, Nat.Prime p := fun p h => (mem_filter.mp h).2
  obtain ⟨U, hu, hr, hu'⟩ := hN n (by omega) he P hp
  let W := fun a : Fin 30 => (Icc 0 n).filter (fun p => p % 30 = a.val)
  have eqP (a : Fin 30) : P ∩ W a = cls P a := by
    ext p
    simp only [W, cls, mem_inter, mem_filter, mem_Icc]
    have hh : p ∈ P → p < n+1 := fun h => mem_range.mp (hp h)
    exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,⟨Nat.zero_le _, Nat.le_of_lt_succ (hh h.1)⟩,h.2⟩⟩
  have eqU (a : Fin 30) : U ∩ W a = cls P a ∩ U := by
    rw [← eqP, inter_comm _ U, ← inter_assoc, inter_eq_left.mpr hu]
  apply assemble n (by omega) C hC U hu hr (hM n (by omega) he)
  · intro a
    rw [← eqU a, ← eqP a]
    exact (hu' 0 n 30 a.val (Nat.zero_le _) le_rfl (by decide) a.isLt).1
  · intro a j hj
    rw [← eqP a]
    exact ((hu' 0 n 30 a.val (Nat.zero_le _) le_rfl (by decide) a.isLt).2 hpr).2 j hj

end
end HeckeShadow

namespace HeckeShadow
open Filter Finset HeckeSparseMoments
open scoped Classical
noncomputable section

/-- A real-interval count, using only the original primes before colouring. -/
def Counts : Prop := ∀ᶠ n : ℕ in atTop, Even n → ∀ a : Fin 30,
  let F := cls (central n) a
  F.Nonempty →
    (n:ℝ)^(1/2:ℝ) ≤ F.card ∧
    ∀ y : ℝ, 8 * ((deg n:ℝ)+1) *
      ((F.filter fun p => |value p - y| < 4 / cutoff n).card:ℝ) ≤ F.card

theorem large_value_bound [HeckeShadow.HeckeDeligneData] {n p : ℕ} (_hn : 4032 ≤ n) (hp : p ∈ central n) :
    |value p| ≤ 1 := by
  obtain ⟨_, hpr⟩ := mem_filter.mp hp
  exact HeckeNormalization.normalized_abs_le_one_of_sq p hpr (HeckeDeligneData.tau_bound p hpr)

theorem interval_transfer [HeckeShadow.HeckeDeligneData] {n p : ℕ} (hn : 4032 ≤ n) (hp : p ∈ central n)
    (ht : 4 ≤ cutoff n) (z : ℂ)
    (hz : ‖(value p : ℂ)-z‖ < 2 / cutoff n * max 1 ‖z‖) :
    |value p - z.re| < 4 / cutoff n := by
  have ht0 : 0 < cutoff n := by linarith
  have h2 : 2 / cutoff n ≤ 1/2 := (div_le_iff₀ ht0).mpr (by linarith)
  have hp1 : ‖(value p : ℂ)‖ ≤ 1 := by
    simpa using large_value_bound hn hp
  have hz2 : max 1 ‖z‖ ≤ 2 := by
    refine max_le (by norm_num) ?_
    by_contra! hf
    rw [max_eq_right (by linarith : 1 ≤ ‖z‖)] at hz
    have hh := norm_sub_norm_le z (value p : ℂ)
    rw [norm_sub_rev] at hh
    linarith [mul_le_mul_of_nonneg_right h2 (norm_nonneg z)]
  have he := Complex.abs_re_le_norm ((value p : ℂ)-z)
  rw [Complex.sub_re, Complex.ofReal_re] at he
  linarith [mul_le_mul_of_nonneg_left hz2 (by positivity : 0 ≤ 2 / cutoff n),
    show 2 / cutoff n * 2 = 4 / cutoff n by ring]

theorem eventual_budget (C : ℝ) (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, 4032 ≤ n ∧ 4 ≤ cutoff n ∧
    budget n C ≤ (n:ℝ)^(1/2:ℝ)/4 ∧
    ((deg n:ℝ)+1) * errorSize n C * (cutoff n)^(deg n) ≤ (n:ℝ)^(1/2:ℝ)/4 := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/16:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/16)).comp tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hu : Tendsto cutoff atTop atTop := by
    unfold cutoff
    exact Real.tendsto_exp_atTop.comp
      (((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 7/8)).comp hl).atTop_div_const
        (by norm_num : (0:ℝ) < 32))
  filter_upwards [eventually_ge_atTop 4032, hu.eventually (eventually_ge_atTop 4),
    hl.eventually (eventually_ge_atTop 1), ht.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_ge_atTop (4096*C))] with n hn hcut hlog ht1 hc
  let t := (n:ℝ)^(1/16:ℝ)
  change 1 ≤ t at ht1
  change 4096*C ≤ t at hc
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have ht0 : 0 < t := by linarith
  have hL : Real.log n ≤ 16*t := by
    unfold t
    rw [Real.rpow_def_of_pos hn0]
    linarith [Real.add_one_le_exp (Real.log n * (1 / 16))]
  have he4 : (n:ℝ)^(1/4:ℝ) = t^4 := by
    unfold t; rw [← Real.rpow_mul_natCast hn0.le]; norm_num
  have he8 : (n:ℝ)^(1/2:ℝ) = t^8 := by
    unfold t; rw [← Real.rpow_mul_natCast hn0.le]; norm_num
  have hd : (deg n:ℝ)+1 ≤ 33*t := by
    unfold deg
    push_cast
    linarith [Nat.floor_le (by positivity : 0 ≤ (Real.log n)^(1/8:ℝ)),
      Real.rpow_le_self_of_one_le hlog (by norm_num : (1/8:ℝ) ≤ 1)]
  have hb : (Real.log n)^(7/8:ℝ) ≤ 16*t :=
    (Real.rpow_le_self_of_one_le hlog (by norm_num)).trans hL
  have hp : (cutoff n)^(deg n) ≤ t := by
    have hh := power_bound n (by omega) (cutoff n) (by rw [abs_of_pos (by linarith)]) (deg n) le_rfl
    exact (le_abs_self _).trans hh
  refine ⟨hn,hcut,?_,?_⟩
  · rw [budget, he4, he8]
    have h58 := pow_le_pow_right₀ ht1 (show 5 ≤ 8 by decide)
    linarith [pow_pos ht0 5, mul_le_mul_of_nonneg_right hc (pow_nonneg ht0.le 4)]
  · rw [errorSize, budget, he4, he8]
    calc
      _ ≤ 33*t * (C*t^4 * (16*t)) * t := by
        have hcp : 0 ≤ cutoff n := by linarith
        gcongr
      _ ≤ t^8 / 4 := by
        linarith [pow_pos ht0 8, mul_le_mul_of_nonneg_right hc (pow_nonneg ht0.le 7)]

theorem distribution_of_counts [HeckeShadow.HeckeDeligneData] (h : Counts) : Distribution := by
  intro C hC
  apply eventually_atTop.mp
  filter_upwards [h, eventual_budget C hC] with n hh hb
  intro he a hf
  obtain ⟨hn, ht, he1, he2⟩ := hb
  obtain ⟨hf1,hf2⟩ := hh he a hf
  let F := cls (central n) a
  let K := (F.card:ℝ) / (8 * ((deg n:ℝ)+1))
  have ht0 : 0 < cutoff n := by linarith
  refine ⟨2 / cutoff n, K, by positivity, (div_le_iff₀ ht0).mpr (by linarith),
    by unfold K; positivity, ?_, ?_⟩
  · intro z
    apply (le_div_iff₀ (by positivity : 0 < 8 * ((deg n:ℝ)+1))).mpr
    rw [mul_comm]
    refine le_trans ?_ (hf2 z.re)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro p hp
    obtain ⟨hp,hz⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hp,interval_transfer hn (mem_filter.mp hp).1 ht z hz⟩
  · have hk : (deg n:ℝ)*K ≤ (F.card:ℝ)/8 := by
      unfold K
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (by positivity)).mpr
      linarith [show 0 ≤ (F.card:ℝ) by positivity]
    have hz : (n:ℝ)^(1/2:ℝ)/4 ≤ ((F.card:ℝ) - budget n C)/2 - deg n*K := by
      change (n:ℝ)^(1/2:ℝ) ≤ (F.card:ℝ) at hf1
      linarith
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    push_cast
    calc
      _ = ((deg n + 1:ℝ) * errorSize n C * (cutoff n)^(deg n)) * 2^(deg n) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (he2.trans hz) (by positivity)

theorem from_counts [HeckeShadow.HeckeDeligneData] [HeckeShadow.ProgressionMomentsData] (h : Counts) : ∃ N : ℕ, ∀ n ≥ N, Even n → GoalAt n :=
  reduction (distribution_of_counts h)

end
end HeckeShadow

namespace HeckeShadow
open Filter Finset ArithmeticFunction OAI.LargePrimeGaps HeckeSparseMoments
open scoped Classical
noncomputable section

theorem residue_error [HeckeShadow.PrimeResidueLowerData] :
    ∀ᶠ N : ℕ in atTop, ∀ a : Fin 30, Nat.Coprime a.val 30 →
      |residuePrefix vonMangoldt N 30 a.val - (N:ℝ)/8| ≤ (N:ℝ)/512 :=
  PrimeResidueLowerData.mod30

theorem residue_mass (n : ℕ) (a : Fin 30) :
    residuePrefix vonMangoldt (2*n/3) 30 a.val - residuePrefix vonMangoldt (n/3) 30 a.val
      ≤ (cls (central n) a).card * Real.log n + (Chebyshev.psi n - Chebyshev.theta n) := by
  let S := fun b => (Ioc 0 b).filter (fun p : ℕ => p % 30 = a.val)
  let T := S (2*n/3) \ S (n/3)
  have hs : S (n/3) ⊆ S (2*n/3) := by
    intro p hp
    simp only [S,mem_filter,mem_Ioc] at hp ⊢
    exact ⟨⟨hp.1.1,by omega⟩,hp.2⟩
  have ht (p : ℕ) (hp : p ∈ T) : (n+2)/3 ≤ p ∧ p ≤ 2*n/3 ∧ p % 30=a.val := by
    have hp := Finset.mem_sdiff.mp hp
    simp only [S,mem_filter,mem_Ioc] at hp
    exact ⟨by by_contra h; exact hp.2 ⟨⟨hp.1.1.1,by omega⟩,hp.1.2⟩,hp.1.1.2,hp.1.2⟩
  have he : residuePrefix vonMangoldt (2*n/3) 30 a.val - residuePrefix vonMangoldt (n/3) 30 a.val =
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
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨h1,h2⟩,hp⟩,h3⟩
  · apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => vonMangoldt_nonneg)
    intro p hp
    obtain ⟨h,hp⟩ := mem_filter.mp hp
    have hi := mem_Ioc.mp (mem_filter.mp (mem_sdiff.mp h).1).1
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hi.1,by omega⟩,hp⟩

theorem central_lower [HeckeShadow.PrimeResidueLowerData] : ∀ᶠ n : ℕ in atTop, ∀ a : Fin 30,
    (cls (central n) a).Nonempty →
    (n:ℝ)^(1/2:ℝ) ≤ (cls (central n) a).card ∧
    (n:ℝ) ≤ 64 * (cls (central n) a).card * Real.log n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp residue_error
  have small := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).bound
    (by norm_num : (0:ℝ) < 1/512)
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
  change ‖Real.log n‖ ≤ 1/512 * ‖(n:ℝ)^(1/2:ℝ)‖ at hl
  rw [← Real.sqrt_eq_rpow, Real.norm_eq_abs, abs_of_pos hlp,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at hl
  have h5 : Real.sqrt n * Real.log n ≤ (n:ℝ)/512 := by
    nlinarith [mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg (n:ℝ)),
      Real.sq_sqrt (Nat.cast_nonneg n)]
  have h6 := Chebyshev.psi_sub_theta_le (show (1:ℝ) ≤ n by linarith)
  have h7 : (n:ℝ) ≤ 64 * (cls (central n) a).card * Real.log n := by
    linarith [residue_mass n a]
  refine ⟨?_,h7⟩
  rw [← Real.sqrt_eq_rpow]
  apply le_of_mul_le_mul_right _ hlp
  linarith

/-- No residue class or pair condition in the outstanding estimate. -/
def ShortIntervals : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ y : ℝ,
    512 * ((deg n:ℝ)+1) * Real.log n *
      (((central n).filter fun p => |value p - y| < 4 / cutoff n).card:ℝ) ≤ n

theorem counts_of_shortIntervals [HeckeShadow.PrimeResidueLowerData] (hi : ShortIntervals) : Counts := by
  filter_upwards [central_lower, hi, eventually_ge_atTop 2] with n hn h h2
  intro _ a
  dsimp only
  intro hf
  obtain ⟨hs,ht⟩ := hn a hf
  refine ⟨hs,fun y => ?_⟩
  have hl := Real.log_pos (show (1:ℝ) < n by exact_mod_cast (show 1 < n by omega))
  have hsub : (cls (central n) a).filter (fun p => |value p-y| < 4/cutoff n) ⊆
      (central n).filter (fun p => |value p-y| < 4/cutoff n) := by
    intro p hp
    obtain ⟨h1,h2⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(mem_filter.mp h1).1,h2⟩
  apply le_of_mul_le_mul_right _ hl
  have hh := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr (card_le_card hsub))
    (show 0 ≤ 512 * ((deg n:ℝ)+1) * Real.log n by positivity)
  linarith [h y]

theorem from_shortIntervals [HeckeShadow.HeckeDeligneData] [HeckeShadow.PrimeResidueLowerData] [HeckeShadow.ProgressionMomentsData] (hi : ShortIntervals) : ∃ N : ℕ, ∀ n ≥ N, Even n → GoalAt n :=
  from_counts (counts_of_shortIntervals hi)

end
end HeckeShadow

namespace HeckeShadow
open Filter Finset HeckeSparseMoments
open scoped Classical
noncomputable section

/-- A weak consequence of Thorner (1.3) for Delta, with no congruence
restriction, no lower bound, and no main term. This input is still needed. -/
def PrimeIntervalBound : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop, ∀ y : ℝ,
    (((Icc 1 n).filter fun p => Nat.Prime p ∧
      |value p - y| < 1 / (Real.log n)^(1/4:ℝ)).card:ℝ) *
      (Real.log n)^(5/4:ℝ) ≤ A*n

theorem short_of_bound (hi : PrimeIntervalBound) : ShortIntervals := by
  obtain ⟨A,hA,ha⟩ := hi
  have hl : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/8)).comp hl
  filter_upwards [ha, hl.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_ge_atTop (1536*A+128))] with n h hL hu
  intro y
  let L := Real.log n
  let t := L^(1/8:ℝ)
  change 1536*A+128 ≤ t at hu
  change 1 ≤ L at hL
  have hl0 : 0 < L := by linarith
  have ht1 : 1 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  have ht2 : L^(1/4:ℝ) = t^2 := by
    unfold t; rw [← Real.rpow_mul_natCast hl0.le]; norm_num
  have ht7 : L^(7/8:ℝ) = t^7 := by
    unfold t; rw [← Real.rpow_mul_natCast hl0.le]; norm_num
  have hx : 4 / cutoff n ≤ 1 / L^(1/4:ℝ) := by
    change 4 / Real.exp (L^(7/8:ℝ) / 32) ≤ _
    rw [ht2, ht7, div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : 128*t^2 ≤ t^3 := by
      linarith [mul_le_mul_of_nonneg_right (show 128 ≤ t by linarith) (sq_nonneg t)]
    linarith [pow_le_pow_right₀ ht1 (show 3 ≤ 7 by decide),Real.add_one_le_exp (t^7/32)]
  let S := (central n).filter (fun p => |value p-y| < 4/cutoff n)
  have hsub : S ⊆ (Icc 1 n).filter (fun p => Nat.Prime p ∧ |value p-y| < 1/L^(1/4:ℝ)) := by
    intro p hp
    obtain ⟨hp,hx'⟩ := mem_filter.mp hp
    obtain ⟨hp,hpr⟩ := mem_filter.mp hp
    have hpn := (mem_Icc.mp hp).2
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.pos, by omega⟩, hpr, hx'.trans_le hx⟩
  have hc : (S.card:ℝ) * L^(5/4:ℝ) ≤ A*n :=
    le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsub))
      (by positivity)) (h y)
  have he : L^(5/4:ℝ) = L*t^2 := by
    rw [← ht2]
    conv => rhs; lhs; rw [← Real.rpow_one L]
    rw [← Real.rpow_add hl0]; norm_num
  rw [he] at hc
  have hd : (deg n:ℝ)+1 ≤ 3*t := by
    unfold deg
    push_cast
    change 2*(⌊t⌋₊:ℝ)+1 ≤ _
    linarith [Nat.floor_le ht0.le]
  change 512 * ((deg n:ℝ)+1) * L * (S.card:ℝ) ≤ (n:ℝ)
  calc
    _ ≤ 512 * (3*t) * L * (S.card:ℝ) := by gcongr
    _ ≤ _ := by
      apply le_of_mul_le_mul_right _ ht0
      linarith [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) n),
        Nat.cast_nonneg (α := ℝ) n]

end
end HeckeShadow

theorem HeckeShadow.frozen_of_prime_interval_bound [HeckeShadow.HeckeDeligneData] [HeckeShadow.PrimeResidueLowerData] [HeckeShadow.ProgressionMomentsData] (h : HeckeShadow.PrimeIntervalBound) : (by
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
  exact HeckeShadow.from_shortIntervals (HeckeShadow.short_of_bound h)

namespace HeckeShadow
open Finset Filter
open scoped Classical
noncomputable section

/-- Clipping the ends at ±1 can only shrink a cosine window. -/
theorem clip_cos (z : ℝ) :
    Real.cos (Real.arccos z) = max (-1) (min 1 z) := by
  rcases le_total z (-1) with h|h
  · rw [Real.arccos_of_le_neg_one h, Real.cos_pi, max_eq_left (min_le_of_right_le h)]
  rcases le_total 1 z with k|k
  · rw [Real.arccos_of_one_le k, Real.cos_zero, min_eq_left k, max_eq_right (by norm_num)]
  rw [Real.cos_arccos h k, min_eq_right k, max_eq_right h]

theorem mu_window (y r : ℝ) (hr : 0 ≤ r) :
    Vaaler.mu (Real.arccos (y+r)) (Real.arccos (y-r)) ≤ 2*r := by
  let a := Real.arccos (y+r)
  let b := Real.arccos (y-r)
  have hab : a ≤ b := Real.arccos_le_arccos (by linarith)
  have hu : Real.cos a - Real.cos b ≤ 2*r := by
    unfold a b
    rw [clip_cos,clip_cos]
    simp only [max_def, min_def]
    split_ifs <;> linarith
  have hi : (∫ t in a..b, Real.sin t ^ 2) ≤ ∫ t in a..b, Real.sin t := by
    apply intervalIntegral.integral_mono_on hab
      ((Real.continuous_sin.pow 2).intervalIntegrable _ _)
      (Real.continuous_sin.intervalIntegrable _ _)
    intro x hx
    have h0 := Real.sin_nonneg_of_nonneg_of_le_pi
      ((Real.arccos_nonneg _).trans hx.1) (hx.2.trans (Real.arccos_le_pi _))
    change Real.sin x ^ 2 ≤ Real.sin x
    nlinarith [Real.sin_le_one x]
  rw [integral_sin] at hi
  have hc : 2 / Real.pi ≤ 1 := (div_le_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
  exact (mul_le_mul_of_nonneg_left (hi.trans hu) (by positivity : 0 ≤ 2 / Real.pi)).trans
    (mul_le_of_le_one_left (by positivity) hc)

def angle (p : ℕ) := Real.arccos (value p)
def traceSum (n m : ℕ) : ℝ := ∑ p ∈ n.primesLE, Vaaler.U m (angle p)
def traceError (n M : ℕ) : ℝ := ∑ m ∈ Icc 1 M, |traceSum n m|

theorem majorant_sum (n M : ℕ) (c : ℕ → ℝ) (K : ℝ)
    (hc : ∀ m ≤ M, |c m| ≤ K) :
    (∑ p ∈ n.primesLE, ∑ m ∈ Icc 0 M, c m * Vaaler.U m (angle p)) ≤
      c 0 * n.primeCounting + K * traceError n M := by
  have hz (p : ℕ) : Vaaler.U 0 (angle p) = 1 := by simp [Vaaler.U]
  have he : Icc 0 M = insert 0 (Icc 1 M) := by
    ext j
    simp only [mem_insert, mem_Icc]
    omega
  rw [sum_comm, he, sum_insert (by simp)]
  simp only [hz, mul_one, sum_const, nsmul_eq_mul, Nat.primesLE_card_eq_primeCounting]
  rw [mul_comm (n.primeCounting : ℝ), traceError, mul_sum]
  apply add_le_add le_rfl
  apply sum_le_sum
  intro m hm
  rw [← mul_sum]
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hc m (mem_Icc.mp hm).2) (abs_nonneg _)

def window (n : ℕ) (y r : ℝ) :=
  (Icc 1 n).filter fun p => Nat.Prime p ∧ |value p - y| < r

/-- Uniform in the centre and radius, even before taking limits. -/
theorem window_estimate [HeckeShadow.VaalerSandwichData] : ∃ K : ℝ, 0 < K ∧ ∀ n M : ℕ, 2 ≤ M →
    ∀ y r : ℝ, 0 ≤ r →
    ((window n y r).card:ℝ) ≤
      (2*r + K / M) * n.primeCounting + K * traceError n M := by
  obtain ⟨K,hK,h⟩ := VaalerSandwichData.exists_sandwich
  refine ⟨K,hK,?_⟩
  intro n M hM y r hr
  let a := Real.arccos (y+r)
  let b := Real.arccos (y-r)
  have hab : a ≤ b := Real.arccos_le_arccos (by linarith)
  obtain ⟨_,c,hc,_,he,hw⟩ := h a b M (Real.arccos_nonneg _) hab (Real.arccos_le_pi _) hM
  change |c 0 - Vaaler.mu a b| ≤ K / M at he
  have hz : c 0 ≤ 2*r + K / M := by
    have hm : Vaaler.mu a b ≤ 2*r := mu_window y r hr
    linarith [(abs_le.mp he).2]
  have hs : window n y r = n.primesLE.filter (fun p => |value p-y| < r) := by
    ext p
    simp only [window,mem_filter,mem_Icc,Nat.mem_primesLE]
    exact ⟨fun hp => ⟨⟨hp.1.2,hp.2.1⟩,hp.2.2⟩,fun hp =>
      ⟨⟨hp.1.2.pos,hp.1.1⟩,hp.1.2,hp.2⟩⟩
  calc
    _ = ∑ p ∈ n.primesLE, if |value p-y| < r then (1:ℝ) else 0 := by
      rw [hs, ← sum_filter]; simp
    _ ≤ ∑ p ∈ n.primesLE, ∑ m ∈ Icc 0 M, c m * Vaaler.U m (angle p) := by
      apply sum_le_sum
      intro p _
      refine le_trans ?_ (hw (angle p) (Real.arccos_nonneg _) (Real.arccos_le_pi _)).2
      by_cases hp : |value p-y| < r
      · obtain ⟨h1,h2⟩ := abs_lt.mp hp
        have ha : a ≤ angle p := Real.arccos_le_arccos (by linarith)
        have hb : angle p ≤ b := Real.arccos_le_arccos (by linarith)
        simp [hp,ha,hb]
      · simp only [hp, ite_false]; split <;> norm_num
    _ ≤ _ := (majorant_sum n M c K (fun m hm => (hc m hm).2)).trans
      (add_le_add (mul_le_mul_of_nonneg_right hz (by positivity)) le_rfl)

open HeckeSparseMoments

def orderCap (A n : ℕ) := A * (deg n + 1)

/-- Only a sum of absolute prime trace sums up to O((log n)^(1/8))
is needed. The outer sum skips the trivial representation. -/
def TraceCancellation : Prop :=
  ∀ A : ℕ, 2 ≤ A → ∀ᶠ n : ℕ in atTop,
    traceError n (orderCap A n) * orderCap A n * Real.log n ≤ n

theorem cap_fits (A : ℕ) : ∀ᶠ n : ℕ in atTop,
    4 * (orderCap A n : ℝ) ≤ cutoff n := by
  have hl : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/8)).comp hl
  filter_upwards [ht.eventually (eventually_ge_atTop (384*(A:ℝ)+1))] with n hu
  let t := (Real.log n)^(1/8:ℝ)
  change 384*(A:ℝ)+1 ≤ t at hu
  have ht1 : 1 ≤ t := by linarith [Nat.cast_nonneg (α := ℝ) A]
  have hd : (deg n:ℝ)+1 ≤ 3*t := by
    unfold deg
    push_cast
    change 2*(⌊t⌋₊:ℝ)+1 ≤ _
    linarith [Nat.floor_le (by linarith : 0 ≤ t)]
  have he : (Real.log n)^(7/8:ℝ) = t^7 := by
    unfold t
    rw [← Real.rpow_mul_natCast (Real.log_natCast_nonneg _)]
    norm_num
  rw [cutoff, he, orderCap, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have h1 := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) A)
  have h2 := mul_le_mul_of_nonneg_right hu (by linarith : 0 ≤ t)
  linarith [pow_le_pow_right₀ ht1 (show 2 ≤ 7 by decide), Real.add_one_le_exp (t^7/32)]

theorem primes_upper : ∀ᶠ n : ℕ in atTop, (n.primeCounting:ℝ)*Real.log n ≤ 4*n := by
  have hx : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hx.eventually (Chebyshev.eventually_primeCounting_le (show (0:ℝ) < 1 by norm_num)),
    eventually_ge_atTop 2] with n h hn
  rw [Nat.floor_natCast] at h
  have hl := Real.log_pos (show (1:ℝ) < n by exact_mod_cast (show 1 < n by omega))
  exact ((le_div_iff₀ hl).mp h).trans (mul_le_mul_of_nonneg_right
    (by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)]) (Nat.cast_nonneg _))

theorem short_of_trace [HeckeShadow.VaalerSandwichData] (hi : TraceCancellation) : ShortIntervals := by
  obtain ⟨K,hK,hw⟩ := window_estimate
  obtain ⟨A,hA⟩ := exists_nat_gt (512 * (8+5*K))
  have ha : 2 ≤ A := by exact_mod_cast (show (2:ℝ) ≤ A by linarith)
  filter_upwards [hi A ha, cap_fits A, primes_upper, eventually_ge_atTop 2] with n hs hf hp hn
  intro y
  let M := orderCap A n
  let L := Real.log n
  let r := 4 / cutoff n
  have hm : 2 ≤ M := ha.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hm0 : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hl : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hco : 0 < cutoff n := Real.exp_pos _
  have hr : 0 ≤ r := by unfold r; positivity
  have hrm : r*M ≤ 1 := by
    rw [show r = 4/cutoff n from rfl, div_mul_eq_mul_div]
    exact (div_le_iff₀ hco).mpr (by simpa only [one_mul] using hf)
  let S := (central n).filter (fun p => |value p-y| < r)
  have hsub : S ⊆ window n y r := by
    intro p h
    obtain ⟨h,h'⟩ := mem_filter.mp h
    obtain ⟨h,hp'⟩ := mem_filter.mp h
    have hpn := (mem_Icc.mp h).2
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp'.pos, by omega⟩,hp',h'⟩
  have hw' := (Nat.cast_le (α := ℝ) |>.mpr (card_le_card hsub)).trans (hw n M hm y r hr)
  have hmass : (S.card:ℝ) * M * L ≤ (8+5*K)*n := by
    have hmain : (2*r + K/M) * M ≤ 2 + K := by
      rw [add_mul, div_mul_cancel₀ _ hm0.ne']
      linarith
    calc
      _ ≤ ((2*r + K/M) * n.primeCounting + K * traceError n M) * M * L := by gcongr
      _ = ((2*r + K/M) * M) * (n.primeCounting * L) +
          K * (traceError n M * M * L) := by ring
      _ ≤ (2+K)*(4*n) + K*n := by
        exact add_le_add (mul_le_mul hmain hp (by positivity) (by positivity))
          (mul_le_mul_of_nonneg_left hs hK.le)
      _ = _ := by ring
  change 512 * ((deg n:ℝ)+1) * L * (S.card:ℝ) ≤ n
  apply le_of_mul_le_mul_left _ (by linarith : 0 < (A:ℝ))
  have he : (M:ℝ) = A*((deg n:ℝ)+1) := by simp [M,orderCap]
  rw [he] at hmass
  linarith [mul_le_mul_of_nonneg_right hA.le (Nat.cast_nonneg (α := ℝ) n)]

end
end HeckeShadow

namespace HeckeShadow
open Finset Filter
open scoped Classical
noncomputable section

def thetaTrace (n m : ℕ) : ℝ :=
  ∑ p ∈ n.primesLE, Vaaler.U m (angle p) * Real.log p

theorem char_bound (m : ℕ) (x : ℝ) : |Vaaler.U m x| ≤ (m:ℝ)+1 := by
  unfold Vaaler.U
  apply (Complex.abs_re_le_norm _).trans
  apply (norm_sum_le _ _).trans
  simp only [Complex.norm_exp_ofReal_mul_I, sum_const, Nat.card_Icc, nsmul_eq_mul]
  simp

/-- Splitting the primes at n / t^16 with log n = t^8 gives a uniform
bound on the total loss from replacing log p by log n. -/
theorem log_loss (n : ℕ) (t : ℝ) (ht : 1 ≤ t) (hl : Real.log n = t^8)
    (hp : (n.primeCounting:ℝ)*Real.log n ≤ 4*n) :
    (∑ p ∈ n.primesLE, (Real.log n - Real.log p)) * t^7 ≤ 65*n := by
  have ht0 : 0 < t := by linarith
  let S := n.primesLE.filter fun p : ℕ => (p:ℝ) ≤ n/t^16
  let T := n.primesLE.filter fun p : ℕ => ¬ (p:ℝ) ≤ n/t^16
  have hc : (S.card:ℝ) ≤ n/t^16 := by
    have hs : S ⊆ Icc 1 ⌊(n:ℝ)/t^16⌋₊ := by
      intro p h
      obtain ⟨h,hp'⟩ := mem_filter.mp h
      exact mem_Icc.mpr ⟨(Nat.mem_primesLE.mp h).2.pos,Nat.le_floor hp'⟩
    have h := card_le_card hs
    simp only [Nat.card_Icc, Nat.add_sub_cancel] at h
    exact (Nat.cast_le.mpr h).trans (Nat.floor_le (by positivity))
  have hs : (∑ p ∈ S, (Real.log n - Real.log p)) * t^7 ≤ n := by
    have h1 := sum_le_card_nsmul S (fun p => Real.log n - Real.log p) (Real.log n)
      (fun p _ => sub_le_self _ (Real.log_natCast_nonneg p))
    rw [nsmul_eq_mul, hl] at h1
    calc
      _ ≤ (S.card:ℝ) * t^8 * t^7 := by rw [hl]; gcongr
      _ = (S.card:ℝ)*t^15 := by ring
      _ ≤ (S.card:ℝ)*t^16 := by gcongr; norm_num
      _ ≤ _ := (le_div_iff₀ (by positivity)).mp hc
  have hlarge (p : ℕ) (h : p ∈ T) : Real.log n - Real.log p ≤ 16*t := by
    obtain ⟨h,hp'⟩ := mem_filter.mp h
    obtain ⟨hle,hpr⟩ := Nat.mem_primesLE.mp h
    have hpos : (0:ℝ) < p := by exact_mod_cast hpr.pos
    have hn : (0:ℝ) < n := by exact_mod_cast hpr.pos.trans_le hle
    have he := Real.log_le_log hn ((div_lt_iff₀ (by positivity)).mp (lt_of_not_ge hp')).le
    rw [Real.log_mul hpos.ne' (by positivity), Real.log_pow] at he
    norm_num at he
    linarith [Real.log_le_sub_one_of_pos ht0]
  have hT : (∑ p ∈ T, (Real.log n - Real.log p)) * t^7 ≤ 64*n := by
    have h1 := sum_le_card_nsmul T (fun p => Real.log n - Real.log p) (16*t) hlarge
    rw [nsmul_eq_mul] at h1
    have h2 : (T.card:ℝ) ≤ n.primeCounting := by
      rw [← Nat.primesLE_card_eq_primeCounting]
      exact Nat.cast_le.mpr (card_le_card (filter_subset _ _))
    rw [hl] at hp
    calc
      _ ≤ (T.card:ℝ) * (16*t) * t^7 := by gcongr
      _ ≤ (n.primeCounting:ℝ) * (16*t) * t^7 := by gcongr
      _ ≤ _ := by linarith
  rw [← sum_filter_add_sum_filter_not n.primesLE (fun p => (p:ℝ) ≤ n/t^16), add_mul]
  exact (add_le_add hs hT).trans (by linarith)

theorem remove_log (n m : ℕ) :
    |traceSum n m| * Real.log n ≤ |thetaTrace n m| +
      ((m:ℝ)+1) * ∑ p ∈ n.primesLE, (Real.log n - Real.log p) := by
  let f := fun p => Vaaler.U m (angle p)
  have h : traceSum n m * Real.log n = thetaTrace n m +
      ∑ p ∈ n.primesLE, f p * (Real.log n - Real.log p) := by
    simp only [traceSum, thetaTrace, f, mul_sub, sum_sub_distrib, sum_mul]; ring
  conv => lhs; rw [← abs_of_nonneg (Real.log_natCast_nonneg n), ← abs_mul, h]
  apply (abs_add_le _ _).trans
  apply add_le_add le_rfl
  rw [mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro p hp
  obtain ⟨hle,hpr⟩ := Nat.mem_primesLE.mp hp
  have h0 := sub_nonneg.mpr (Real.log_le_log
    (show (0:ℝ) < p by exact_mod_cast hpr.pos) (show (p:ℝ) ≤ n by exact_mod_cast hle))
  rw [abs_mul, abs_of_nonneg h0]
  exact mul_le_mul_of_nonneg_right (char_bound _ _) h0

/-- A square-root logarithmic saving for prime sums of the
symmetric-power characters of Delta. This is an explicit hypothesis. -/
def ThetaSaving : Prop :=
  ∀ A : ℕ, 2 ≤ A → ∀ᶠ n : ℕ in atTop, ∀ m ∈ Icc 1 (orderCap A n),
    |thetaTrace n m| * Real.sqrt (Real.log n) ≤ n

theorem trace_of_theta (hi : ThetaSaving) : TraceCancellation := by
  intro A ha
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/8)).comp
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [hi A ha, primes_upper, ht.eventually (eventually_ge_atTop (6*(A:ℝ)+65))]
    with n hs hp h
  let t := (Real.log n)^(1/8:ℝ)
  let M := orderCap A n
  change 6*(A:ℝ)+65 ≤ t at h
  have ht65 : 65 ≤ t := by linarith [Nat.cast_nonneg (α := ℝ) A]
  have ht1 : 1 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  have hl : Real.log n = t^8 := by
    unfold t; rw [← Real.rpow_mul_natCast (Real.log_natCast_nonneg _)]; norm_num
  have hr : Real.sqrt (Real.log n) = t^4 := by
    unfold t
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (Real.log_natCast_nonneg _)]
    norm_num
  have hd : (deg n:ℝ)+1 ≤ 3*t := by
    unfold deg
    push_cast
    change 2*(⌊t⌋₊:ℝ)+1 ≤ _
    linarith [Nat.floor_le ht0.le]
  have hm : 2*(M:ℝ) ≤ t^2 := by
    simp only [M, orderCap, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    linarith [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) A),
      mul_le_mul_of_nonneg_right h ht0.le]
  let loss := ∑ p ∈ n.primesLE, (Real.log n - Real.log p)
  have hloss : 0 ≤ loss := by
    apply sum_nonneg
    intro p h
    obtain ⟨hle,hpr⟩ := Nat.mem_primesLE.mp h
    exact sub_nonneg.mpr (Real.log_le_log (by exact_mod_cast hpr.pos) (by exact_mod_cast hle))
  have hpoint (m : ℕ) (hmem : m ∈ Icc 1 M) :
      |traceSum n m| * Real.log n * t^4 ≤ 2*n := by
    have htheta := hs m hmem
    rw [hr] at htheta
    have hm' : (m:ℝ) ≤ M := by exact_mod_cast (mem_Icc.mp hmem).2
    have hm2 : (m:ℝ)+1 ≤ t^2 := by nlinarith
    have hlt : loss*t^6 ≤ n := by
      apply le_of_mul_le_mul_right _ ht0
      have hx : loss*t^7 ≤ 65*n := log_loss n t ht1 hl hp
      linarith [mul_le_mul_of_nonneg_right ht65 (Nat.cast_nonneg (α := ℝ) n)]
    calc
      _ ≤ (|thetaTrace n m| + ((m:ℝ)+1)*loss) * t^4 :=
        mul_le_mul_of_nonneg_right (remove_log n m) (by positivity)
      _ ≤ (|thetaTrace n m| + t^2*loss) * t^4 := by gcongr
      _ ≤ _ := by linarith
  have hsum := sum_le_card_nsmul (Icc 1 M) (fun m => |traceSum n m| * Real.log n * t^4)
    (2*(n:ℝ)) hpoint
  simp only [← sum_mul, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at hsum
  change traceError n M * Real.log n * t^4 ≤ (M:ℝ) * (2*n) at hsum
  change traceError n M * M * Real.log n ≤ n
  apply le_of_mul_le_mul_right _ (show 0 < t^4 by positivity)
  have hsq : 2*(M:ℝ)^2 ≤ t^4 := by
    nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ 2*(M:ℝ)) hm 2]
  linarith [mul_le_mul_of_nonneg_right hsum (Nat.cast_nonneg (α := ℝ) M),
    mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg (α := ℝ) n)]

end
end HeckeShadow

theorem HeckeShadow.frozen_of_theta [HeckeShadow.HeckeDeligneData] [HeckeShadow.PrimeResidueLowerData] [HeckeShadow.ProgressionMomentsData] [HeckeShadow.VaalerSandwichData] (h : HeckeShadow.ThetaSaving) : (by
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
  exact HeckeShadow.from_shortIntervals (HeckeShadow.short_of_trace (HeckeShadow.trace_of_theta h))

namespace HeckeShadow
open Finset Filter
open scoped Classical
noncomputable section

/-- The form of Thorner (1.3) for the normalized Ramanujan form, at
integer cutoffs. This is a specification, not an imported theorem. -/
def DeltaDiscrepancy : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ a b : ℝ,
    0 ≤ a → a ≤ b → b ≤ Real.pi →
    |((n.primesLE.filter fun p => a ≤ angle p ∧ angle p ≤ b).card:ℝ)
       - Vaaler.mu a b * n.primeCounting| ≤
      C * n.primeCounting * Real.log (12 * Real.log n) / Real.sqrt (Real.log n)

theorem bound_of_discrepancy (hi : DeltaDiscrepancy) : PrimeIntervalBound := by
  obtain ⟨C,hC,h⟩ := hi
  refine ⟨4*(2+16*C),by positivity,?_⟩
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h,primes_upper,hl.eventually (eventually_ge_atTop 1)] with n he hp hn
  intro y
  let L := Real.log n
  let t := L^(1/4:ℝ)
  let r := 1/t
  let a := Real.arccos (y+r)
  let b := Real.arccos (y-r)
  change 1 ≤ L at hn
  have hL : 0 < L := by linarith
  have ht : 0 < t := by unfold t; positivity
  have ht1 : 1 ≤ t := Real.one_le_rpow hn (by norm_num)
  have hr : 0 ≤ r := by unfold r; positivity
  have hab : a ≤ b := Real.arccos_le_arccos (by linarith)
  have hE := (abs_le.mp (he a b (Real.arccos_nonneg _) hab (Real.arccos_le_pi _))).2
  have hsub : window n y r ⊆ n.primesLE.filter (fun p => a ≤ angle p ∧ angle p ≤ b) := by
    intro p hmem
    obtain ⟨hpn,hpr,hw⟩ := mem_filter.mp hmem
    obtain ⟨h1,h2⟩ := abs_lt.mp hw
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨(mem_Icc.mp hpn).2,hpr⟩,
      Real.arccos_le_arccos (by linarith), Real.arccos_le_arccos (by linarith)⟩
  have hlog : Real.log (12*L) ≤ 16*t := by
    have hj : Real.log t = (1/4:ℝ)*Real.log L := Real.log_rpow hL _
    rw [Real.log_mul (by norm_num) hL.ne']
    linarith [Real.log_le_sub_one_of_pos ht,
      Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<12)]
  have hsqrt : Real.sqrt (Real.log n) = t^2 := by
    change Real.sqrt L = _
    unfold t
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hL.le]; norm_num
  rw [hsqrt] at hE
  have herror : C * n.primeCounting * Real.log (12*L) / t^2 ≤
      (16*C/t)*n.primeCounting := by
    apply (div_le_iff₀ (by positivity)).mpr
    calc
      _ ≤ C * n.primeCounting * (16*t) := by gcongr
      _ = _ := by field_simp
  have hbound : ((window n y r).card:ℝ) ≤ (2+16*C)/t * n.primeCounting := by
    apply (Nat.cast_le.mpr (card_le_card hsub)).trans
    have hmu : Vaaler.mu a b ≤ 2*(1/t) := mu_window y r hr
    have hm := mul_le_mul_of_nonneg_right hmu (Nat.cast_nonneg (α := ℝ) n.primeCounting)
    have hsum := hE.trans herror
    rw [add_div, add_mul]
    rw [show 2/t = 2*(1/t) by ring]
    linarith only [hm,hsum]
  have hpow : L^(5/4:ℝ) = t*L := by
    unfold t
    conv => rhs; rhs; rw [← Real.rpow_one L]
    rw [← Real.rpow_add hL]; norm_num
  change ((window n y r).card:ℝ) * L^(5/4:ℝ) ≤ _
  rw [hpow]
  calc
    _ ≤ (2+16*C)/t * n.primeCounting * (t*L) := by gcongr
    _ = (2+16*C)*(n.primeCounting * L) := by field_simp
    _ ≤ (2+16*C)*(4*n) := mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := by ring

theorem from_discrepancy [HeckeShadow.HeckeDeligneData] [HeckeShadow.PrimeResidueLowerData] [HeckeShadow.ProgressionMomentsData] (h : DeltaDiscrepancy) : ∃ N : ℕ, ∀ n ≥ N, Even n → GoalAt n :=
  frozen_of_prime_interval_bound (bound_of_discrepancy h)

end
end HeckeShadow
end

-- === Section: PrimePower ===
section
/- An arithmetic formulation of the remaining signed trace estimate. -/
noncomputable section
namespace HeckeShadow
open Finset Filter

theorem prime_value_bound [HeckeShadow.HeckeDeligneData] {p : ℕ} (hp : p.Prime) : |value p| ≤ 1 :=
  HeckeNormalization.normalized_abs_le_one_of_sq p hp (HeckeDeligneData.tau_bound p hp)

theorem twice_cos_angle [HeckeShadow.HeckeDeligneData] {p : ℕ} (hp : p.Prime) :
    2 * Real.cos (angle p) = normalizedTau p := by
  obtain ⟨hl, hr⟩ := abs_le.mp (prime_value_bound hp)
  rw [angle, Real.cos_arccos hl hr, value, normalizedTau]
  ring

theorem trace_expansion (m : ℕ) (t : ℝ) :
    Vaaler.U m t = ∑ j ∈ range (m+1), Real.cos ((2*(j:ℝ)-m)*t) :=
  Vaaler.U_cos m t

theorem trace_rec (m : ℕ) (t : ℝ) :
    Vaaler.U (m+2) t = 2 * Real.cos t * Vaaler.U (m+1) t - Vaaler.U m t := by
  let f (j : ℕ) := Real.cos ((2*(j:ℝ)-((m+2:ℕ):ℝ))*t)
  have hs (j : ℕ) : 2 * Real.cos t * Real.cos ((2*(j:ℝ)-((m+1:ℕ):ℝ))*t) =
      f j + f (j+1) := by
    unfold f
    rw [show (2*(j:ℝ)-((m+2:ℕ):ℝ))*t = (2*(j:ℝ)-((m+1:ℕ):ℝ))*t - t by push_cast; ring,
        show (2*((j+1:ℕ):ℝ)-((m+2:ℕ):ℝ))*t = (2*(j:ℝ)-((m+1:ℕ):ℝ))*t + t by push_cast; ring,
        Real.cos_sub, Real.cos_add]
    ring
  have hm : Vaaler.U m t = ∑ j ∈ range (m+1), f (j+1) := by
    rw [trace_expansion]
    refine sum_congr rfl fun j _ => ?_
    unfold f
    push_cast
    ring_nf
  rw [hm, trace_expansion, trace_expansion, mul_sum]
  simp_rw [hs, sum_add_distrib]
  change ∑ j ∈ range (m+2+1), f j = (∑ j ∈ range (m+2), f j) +
    (∑ j ∈ range (m+2), f (j+1)) - _
  rw [sum_range_succ' f (m+2), sum_range_succ' f (m+1)]
  ring

theorem trace_prime_power [HeckeShadow.HeckeDeligneData] {p : ℕ} (hp : p.Prime) (m : ℕ) :
    Vaaler.U m (angle p) = normalizedTau (p^m) := by
  induction m using Nat.twoStepInduction with
  | zero =>
    simp [trace_expansion, normalizedTau, coeffTau_one]
  | one =>
    rw [pow_one, ← twice_cos_angle hp, trace_expansion]
    norm_num [sum_range_succ]
    ring
  | more k ih ih' =>
    rw [trace_rec, twice_cos_angle hp, ih', ih, HeckeDeligneData.normalized_rec hp]

theorem theta_prime_power [HeckeShadow.HeckeDeligneData] (n m : ℕ) :
    thetaTrace n m = ∑ p ∈ n.primesLE, normalizedTau (p^m) * Real.log p := by
  refine sum_congr rfl fun p hp => ?_
  rw [trace_prime_power (Nat.mem_primesLE.mp hp).2]

theorem thetaSaving_iff_primePower [HeckeShadow.HeckeDeligneData] : ThetaSaving ↔
    ∀ A : ℕ, 2 ≤ A → ∀ᶠ n : ℕ in atTop, ∀ m ∈ Icc 1 (orderCap A n),
      |∑ p ∈ n.primesLE, normalizedTau (p^m) * Real.log p| * Real.sqrt (Real.log n) ≤ n := by
  simp only [ThetaSaving, theta_prime_power]

end HeckeShadow
end
end

end GoldbachCircleToolkit.HeckePoleLong
