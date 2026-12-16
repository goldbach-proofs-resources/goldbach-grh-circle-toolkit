import GoldbachCircleToolkit.VaughanHeathBrownKitCore
import GoldbachCircleToolkit.LargeSieveDispersionKitCore
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# Vaughan Type I/II bridge to the large sieve and bilinear dispersion

This module connects the finite Vaughan decomposition of
`GoldbachCircleToolkit.VaughanHeathBrownKitCore` to the finite-dimensional
large-sieve and dispersion engines of
`GoldbachCircleToolkit.LargeSieveDispersionKitCore`. Everything is stated over
finite sums of natural numbers with complex weights; no analytic conjecture,
GRH hypothesis, or background assumption is used.

## Main declarations

* **Type I triangle-inequality bound** (`vaughan_typeI_norm_bound`):
  with `‖μ(d)‖ ≤ 1`,
  `‖∑ d ∈ (0, min U N], μ(d) * ∑ m ∈ (0, N / d], log(m) * F(d * m)‖`
  is at most `∑ d ∈ (0, min U N], ‖μ(d)‖ * ‖∑ m ∈ (0, N / d], log(m) * F(d * m)‖`.
  `vaughan_typeI_norm_bound_expanded` removes the Moebius weight at the price
  of bringing the triangle inequality inside each inner sum, and
  `vaughan_typeI_bound_of_inner_bound` turns any uniform inner bound `B d` into
  `‖Type I‖ ≤ ∑ d, B d`.
* **Type II bilinear regrouping** (`vaughan_typeII_bilinear_regroup`):
  the triple sum over `m ∈ (U, N]`, `k ∈ (V, N / m]`, `c ∈ [1, N / (m * k)]`
  with weight `μ(m) Λ(k) F(m * k * c)` is rewritten exactly as the bilinear sum
  `∑ u ∈ (U, N], ∑ v ∈ (V, N / u], μ(u) b_V(v) F(u * v)` with the
  divisor-convolution coefficient
  `b_V(v) = ∑ k ∈ divisors v, V < k, Λ(k)`.
  The variants `vaughan_typeI_ofReal` and `vaughan_typeII_ofReal` identify the
  complex sums with the real sums of `VaughanHeathBrownKitCore`.
* **Dispersion bounds for Type II** (`vaughan_typeII_dispersion_bound`,
  `vaughan_typeII_dispersion_bound_card`, `vaughan_typeII_energy_bound`,
  `vaughan_typeII_energy_bound_card`): the rectangle kernel
  `K(u, v) = [u * v ≤ N] F(u * v)` is fed into
  `LargeSieveDispersion.bilinear_dispersion_bound`; the Moebius norm mass
  `∑ u ∈ (U, N], ‖μ(u)‖ ^ 2` is bounded by the cardinality of the range.
* **Dyadic dispersion** (`vaughan_typeII_dyadic_decomposition`,
  `vaughan_typeII_dyadic_dispersion_bound`): splitting `u` into the dyadic
  blocks `[2 ^ i, 2 ^ (i + 1))` gives an exact decomposition and the explicit
  bound
  `‖Type II‖ ^ 2 ≤ (Nat.log 2 N + 1) * ∑ u ∈ (U, N], u * ‖inner u‖ ^ 2`,
  since a block has at most `2 ^ i` elements and `2 ^ i ≤ u` on that block.
* **Halász–Montgomery large values for Type II coefficients**
  (`vaughanTypeIIFrequencyMatrix`, `vaughanTypeIILargeValueSet`,
  `mem_vaughanTypeIILargeValueSet`, `vaughan_typeII_large_values_bound`,
  `vaughan_typeII_large_values_bound_card`): for any finite family of
  frequencies `r : ι` the Type II sum is
  `∑ u, C(r, u) μ(u)` with `C(r, u) = ∑ v ∈ (V, N], b_V(v) K_r(u, v)`, so
  `LargeSieveDispersion.halasz_montgomery_large_values` yields
  `V₀ ^ 2 * |R| ^ 2 ≤ (∑ u, ‖μ(u)‖ ^ 2) * ∑ r₁, r₂ ∈ R, ‖gramEntry C r₁ r₂‖`
  for `R = {r : V₀ ≤ ‖Type II at r‖}`, and `|R|`-free coefficient mass is
  replaced by `|(U, N]|` in the card variant.

Independently authored for `goldbach-grh-circle-toolkit`; Apache-2.0. The
module imports only targeted Mathlib modules plus the two existing toolkit
kits it bridges, and every proof is checked with the standard axioms
`propext`, `Classical.choice`, and `Quot.sound`.
-/

open scoped BigOperators
open Finset
open ArithmeticFunction
open scoped ArithmeticFunction
open scoped Moebius

namespace GoldbachCircleToolkit.VaughanLargeSieveBridge

open GoldbachCircleToolkit.VaughanHeathBrownKitCore
open GoldbachCircleToolkit.LargeSieveDispersion

/-! ### Basic private helpers -/

private lemma Ioc_zero_eq_Icc_one (n : Nat) : Finset.Ioc 0 n = Finset.Icc 1 n := by
  ext k
  simp only [Finset.mem_Ioc, Finset.mem_Icc]
  omega

private lemma norm_moebius_cast_le_one (d : Nat) : ‖((μ d : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))

private lemma sum_moebius_sq_le_card (S : Finset Nat) :
    (∑ u ∈ S, ‖((μ u : ℝ) : ℂ)‖ ^ 2) ≤ (S.card : ℝ) := by
  calc
    (∑ u ∈ S, ‖((μ u : ℝ) : ℂ)‖ ^ 2) ≤ ∑ _u ∈ S, (1 : ℝ) := by
      refine Finset.sum_le_sum fun u _ => ?_
      exact pow_le_one₀ (norm_nonneg _) (norm_moebius_cast_le_one u)
    _ = (S.card : ℝ) := by simp

private lemma norm_sum_sq_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (x : ι → ℂ) :
    ‖∑ i ∈ s, x i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖x i‖ ^ 2 := by
  have htri : ‖∑ i ∈ s, x i‖ ≤ ∑ i ∈ s, ‖x i‖ := norm_sum_le s x
  have hsq : ‖∑ i ∈ s, x i‖ ^ 2 ≤ (∑ i ∈ s, ‖x i‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ : ι => (1 : ℝ)) (fun i => ‖x i‖)
  have hcs' : (∑ i ∈ s, ‖x i‖) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖x i‖ ^ 2 := by
    simpa using hcs
  exact hsq.trans hcs'

/-! ### Type I: complex double sum and its norm bound -/

/-- Complex-valued Type I Vaughan sum
`∑ d ∈ (0, min U N], μ(d) * ∑ m ∈ (0, N / d], log(m) * F(d * m)`. -/
noncomputable def vaughanTypeIComplex (U N : Nat) (F : Nat → ℂ) : ℂ :=
  ∑ d ∈ Finset.Ioc 0 (min U N),
    ((μ d : ℝ) : ℂ) *
      ∑ m ∈ Finset.Ioc 0 (N / d), (ArithmeticFunction.log m : ℂ) * F (d * m)

/-- Outer triangle inequality for the Type I Vaughan sum, keeping the exact
Moebius modulus in front of every inner sum. -/
theorem vaughan_typeI_norm_bound (U N : Nat) (F : Nat → ℂ) :
    ‖vaughanTypeIComplex U N F‖ ≤
      ∑ d ∈ Finset.Ioc 0 (min U N),
        ‖((μ d : ℝ) : ℂ)‖ *
          ‖∑ m ∈ Finset.Ioc 0 (N / d),
            (ArithmeticFunction.log m : ℂ) * F (d * m)‖ := by
  unfold vaughanTypeIComplex
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun d _ => ?_
  rw [norm_mul]

/-- Expanded Type I norm bound: using `‖μ(d)‖ ≤ 1` and the triangle inequality
in every inner sum,
`‖Type I‖ ≤ ∑ d ∈ (0, min U N], ∑ m ∈ (0, N / d], ‖log(m) * F(d * m)‖`. -/
theorem vaughan_typeI_norm_bound_expanded (U N : Nat) (F : Nat → ℂ) :
    ‖vaughanTypeIComplex U N F‖ ≤
      ∑ d ∈ Finset.Ioc 0 (min U N),
        ∑ m ∈ Finset.Ioc 0 (N / d),
          ‖(ArithmeticFunction.log m : ℂ) * F (d * m)‖ := by
  refine (vaughan_typeI_norm_bound U N F).trans ?_
  refine Finset.sum_le_sum fun d _ => ?_
  have h1 : ‖((μ d : ℝ) : ℂ)‖ *
        ‖∑ m ∈ Finset.Ioc 0 (N / d),
          (ArithmeticFunction.log m : ℂ) * F (d * m)‖ ≤
      1 * ‖∑ m ∈ Finset.Ioc 0 (N / d),
          (ArithmeticFunction.log m : ℂ) * F (d * m)‖ :=
    mul_le_mul_of_nonneg_right (norm_moebius_cast_le_one d) (norm_nonneg _)
  rw [one_mul] at h1
  exact h1.trans (norm_sum_le _ _)

/-- Practical Type I wrapper: if every inner Type I sum with `d ∈ (0, min U N]`
is bounded by `B d`, then the whole Type I sum has norm at most `∑ d, B d`. -/
theorem vaughan_typeI_bound_of_inner_bound (U N : Nat) (F : Nat → ℂ) (B : Nat → ℝ)
    (h : ∀ d ∈ Finset.Ioc 0 (min U N),
      ‖∑ m ∈ Finset.Ioc 0 (N / d),
        (ArithmeticFunction.log m : ℂ) * F (d * m)‖ ≤ B d) :
    ‖vaughanTypeIComplex U N F‖ ≤ ∑ d ∈ Finset.Ioc 0 (min U N), B d := by
  refine (vaughan_typeI_norm_bound U N F).trans ?_
  refine Finset.sum_le_sum fun d hd => ?_
  calc
    ‖((μ d : ℝ) : ℂ)‖ *
        ‖∑ m ∈ Finset.Ioc 0 (N / d),
          (ArithmeticFunction.log m : ℂ) * F (d * m)‖
        ≤ 1 * ‖∑ m ∈ Finset.Ioc 0 (N / d),
            (ArithmeticFunction.log m : ℂ) * F (d * m)‖ :=
          mul_le_mul_of_nonneg_right (norm_moebius_cast_le_one d) (norm_nonneg _)
    _ = ‖∑ m ∈ Finset.Ioc 0 (N / d),
          (ArithmeticFunction.log m : ℂ) * F (d * m)‖ := one_mul _
    _ ≤ B d := h d hd

/-- The complex Type I sum of a real-valued function is the complex cast of
`VaughanHeathBrownKitCore.vaughanTypeISum`, whose double-sum normal form is
`VaughanHeathBrownKitCore.vaughan_typeI_double_sum`. -/
theorem vaughan_typeI_ofReal (U N : Nat) (F : Nat → ℝ) :
    vaughanTypeIComplex U N (fun n => (F n : ℂ)) =
      (vaughanTypeISum U N F : ℂ) := by
  rw [vaughan_typeI_double_sum]
  unfold vaughanTypeIComplex
  rw [Ioc_zero_eq_Icc_one (min U N)]
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Ioc_zero_eq_Icc_one (N / d)]
  rw [Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  push_cast
  ring

/-! ### Type II: divisor-convolution coefficient and bilinear regrouping -/

/-- Complex-valued Type II triple sum
`∑ m ∈ (U, N], ∑ k ∈ (V, N / m], ∑ c ∈ [1, N / (m * k)],
  μ(m) Λ(k) F(m * k * c)`. -/
noncomputable def vaughanTypeIITriple (U V N : Nat) (F : Nat → ℂ) : ℂ :=
  ∑ m ∈ Finset.Ioc U N, ∑ k ∈ Finset.Ioc V (N / m),
    ∑ c ∈ Finset.Icc 1 (N / (m * k)),
      ((μ m : ℝ) : ℂ) * (Λ k : ℂ) * F (m * k * c)

/-- The divisor-convolution coefficient
`b_V(v) = ∑ k ∈ divisors v, V < k, Λ(k)`. -/
noncomputable def vaughanTypeIIDivisorCoeff (V v : Nat) : ℂ :=
  ∑ k ∈ (Nat.divisors v).filter (fun k => V < k), (Λ k : ℂ)

/-- Complex-valued Type II bilinear sum after regrouping:
`∑ u ∈ (U, N], ∑ v ∈ (V, N / u], μ(u) b_V(v) F(u * v)`. -/
noncomputable def vaughanTypeIIBilinear (U V N : Nat) (F : Nat → ℂ) : ℂ :=
  ∑ u ∈ Finset.Ioc U N, ∑ v ∈ Finset.Ioc V (N / u),
    ((μ u : ℝ) : ℂ) * vaughanTypeIIDivisorCoeff V v * F (u * v)

/-- The rectangle kernel `K(u, v) = [u * v ≤ N] F(u * v)`. -/
def vaughanTypeIIKernel (N : Nat) (F : Nat → ℂ) (u v : Nat) : ℂ :=
  if u * v ≤ N then F (u * v) else 0

private lemma sum_divisors_gt_swap (V X : Nat) (G : Nat → Nat → ℂ) :
    (∑ v ∈ Finset.Ioc V X,
        ∑ k ∈ (Nat.divisors v).filter (fun k => V < k), G k (v / k))
      = ∑ k ∈ Finset.Ioc V X,
          ∑ c ∈ Finset.Icc 1 (X / k), G k c := by
  classical
  let S : Finset (Sigma (fun _ : Nat => Nat)) :=
    (Finset.Ioc V X).sigma (fun v => (Nat.divisors v).filter (fun k => V < k))
  let T : Finset (Sigma (fun _ : Nat => Nat)) :=
    (Finset.Ioc V X).sigma (fun k => Finset.Icc 1 (X / k))
  have hL : (∑ v ∈ Finset.Ioc V X,
        ∑ k ∈ (Nat.divisors v).filter (fun k => V < k), G k (v / k))
      = ∑ p ∈ S, G p.2 (p.1 / p.2) := by
    rw [Finset.sum_sigma']
  have hR : (∑ k ∈ Finset.Ioc V X, ∑ c ∈ Finset.Icc 1 (X / k), G k c)
      = ∑ q ∈ T, G q.1 q.2 := by
    rw [Finset.sum_sigma']
  rw [hL, hR]
  refine Finset.sum_bij'
    (fun p _ => (⟨p.2, p.1 / p.2⟩ : Sigma (fun _ : Nat => Nat)))
    (fun q _ => (⟨q.1 * q.2, q.1⟩ : Sigma (fun _ : Nat => Nat)))
    ?_ ?_ ?_ ?_ ?_
  · intro p hp
    have hp' := Finset.mem_sigma.mp hp
    have hv := Finset.mem_Ioc.mp hp'.1
    have hkf := Finset.mem_filter.mp hp'.2
    have hdiv := Nat.mem_divisors.mp hkf.1
    have hkpos : 0 < p.2 := by omega
    have hk_le_v : p.2 ≤ p.1 := Nat.le_of_dvd (Nat.pos_of_ne_zero hdiv.2) hdiv.1
    have hk_le_X : p.2 ≤ X := le_trans hk_le_v hv.2
    have hc1 : 1 ≤ p.1 / p.2 := by
      have hpos : 0 < p.1 / p.2 := Nat.div_pos hk_le_v hkpos
      omega
    have hcX : p.1 / p.2 ≤ X / p.2 := by
      refine (Nat.le_div_iff_mul_le hkpos).mpr ?_
      have hcalc : p.2 * (p.1 / p.2) ≤ X := by
        rw [Nat.mul_div_cancel' hdiv.1]
        exact hv.2
      simpa [Nat.mul_comm] using hcalc
    exact Finset.mem_sigma.mpr
      ⟨Finset.mem_Ioc.mpr ⟨hkf.2, hk_le_X⟩, Finset.mem_Icc.mpr ⟨hc1, hcX⟩⟩
  · intro q hq
    have hq' := Finset.mem_sigma.mp hq
    have hk := Finset.mem_Ioc.mp hq'.1
    have hc := Finset.mem_Icc.mp hq'.2
    have hkpos : 0 < q.1 := by omega
    have hcpos : 0 < q.2 := by omega
    have hvX : q.1 * q.2 ≤ X := by
      have hle : q.2 * q.1 ≤ X := (Nat.le_div_iff_mul_le hkpos).mp hc.2
      simpa [Nat.mul_comm] using hle
    have hvV : V < q.1 * q.2 := by
      have hle : q.1 ≤ q.1 * q.2 := Nat.le_mul_of_pos_right q.1 hcpos
      omega
    have hmemIoc : q.1 * q.2 ∈ Finset.Ioc V X := Finset.mem_Ioc.mpr ⟨hvV, hvX⟩
    have hprod0 : q.1 * q.2 ≠ 0 := Nat.ne_of_gt (Nat.mul_pos hkpos hcpos)
    have hmemDiv : q.1 ∈ Nat.divisors (q.1 * q.2) :=
      Nat.mem_divisors.mpr ⟨dvd_mul_right q.1 q.2, hprod0⟩
    exact Finset.mem_sigma.mpr ⟨hmemIoc, Finset.mem_filter.mpr ⟨hmemDiv, hk.1⟩⟩
  · intro p hp
    have hp' := Finset.mem_sigma.mp hp
    have hdiv := Nat.mem_divisors.mp (Finset.mem_filter.mp hp'.2).1
    apply Sigma.ext
    · exact Nat.mul_div_cancel' hdiv.1
    · exact heq_of_eq rfl
  · intro q hq
    have hq' := Finset.mem_sigma.mp hq
    have hkpos : 0 < q.1 := by
      have := (Finset.mem_Ioc.mp hq'.1).1
      omega
    apply Sigma.ext
    · rfl
    · exact heq_of_eq (Nat.mul_div_cancel_left q.2 hkpos)
  · intro p _hp
    rfl

private lemma vaughanTypeII_inner_regroup (V N u : Nat) (F : Nat → ℂ) :
    (∑ v ∈ Finset.Ioc V (N / u),
        vaughanTypeIIDivisorCoeff V v * F (u * v))
      = ∑ k ∈ Finset.Ioc V (N / u),
          ∑ c ∈ Finset.Icc 1 (N / (u * k)), (Λ k : ℂ) * F (u * k * c) := by
  have hswap := sum_divisors_gt_swap V (N / u) (fun k c => (Λ k : ℂ) * F (u * (k * c)))
  have hnorm : (∑ k ∈ Finset.Ioc V (N / u),
          ∑ c ∈ Finset.Icc 1 (N / (u * k)), (Λ k : ℂ) * F (u * k * c))
      = ∑ k ∈ Finset.Ioc V (N / u),
          ∑ c ∈ Finset.Icc 1 ((N / u) / k), (Λ k : ℂ) * F (u * (k * c)) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Nat.div_div_eq_div_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Nat.mul_assoc]
  rw [hnorm, ← hswap]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [vaughanTypeIIDivisorCoeff, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkdiv : k ∣ v := (Nat.mem_divisors.mp (Finset.mem_filter.mp hk).1).1
  rw [Nat.mul_div_cancel' hkdiv]

private lemma vaughanTypeIIBilinear_eq (U V N : Nat) (F : Nat → ℂ) :
    vaughanTypeIIBilinear U V N F =
      ∑ u ∈ Finset.Ioc U N, ((μ u : ℝ) : ℂ) *
        ∑ v ∈ Finset.Ioc V (N / u),
          vaughanTypeIIDivisorCoeff V v * F (u * v) := by
  unfold vaughanTypeIIBilinear
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

/-- **Type II bilinear regrouping.** The Vaughan Type II triple sum over
`m ∈ (U, N]`, `k ∈ (V, N / m]`, `c ∈ [1, N / (m * k)]` equals the clean
bilinear double sum over `u ∈ (U, N]` and `v ∈ (V, N / u]` with coefficient
`μ(u) b_V(v)`, where `b_V(v) = ∑ k ∈ divisors v, V < k, Λ(k)`. -/
theorem vaughan_typeII_bilinear_regroup (U V N : Nat) (F : Nat → ℂ) :
    vaughanTypeIITriple U V N F = vaughanTypeIIBilinear U V N F := by
  rw [vaughanTypeIIBilinear_eq]
  unfold vaughanTypeIITriple
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [vaughanTypeII_inner_regroup V N u F]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

/-- The complex Type II triple sum of a real-valued function is the complex
cast of `VaughanHeathBrownKitCore.vaughanTypeIISum`, whose triple-sum normal
form is `VaughanHeathBrownKitCore.vaughan_typeII_double_sum`. -/
theorem vaughan_typeII_ofReal (U V N : Nat) (F : Nat → ℝ) :
    vaughanTypeIITriple U V N (fun n => (F n : ℂ)) =
      (vaughanTypeIISum U V N F : ℂ) := by
  rw [vaughan_typeII_double_sum]
  unfold vaughanTypeIITriple
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  push_cast
  ring

/-! ### Type II: rectangle kernel and bilinear dispersion -/

private lemma sum_Ioc_V_kernel_eq (V N u : Nat) (hu : 0 < u) (F : Nat → ℂ) (b : Nat → ℂ) :
    (∑ v ∈ Finset.Ioc V N, b v * vaughanTypeIIKernel N F u v)
      = ∑ v ∈ Finset.Ioc V (N / u), b v * F (u * v) := by
  have hset : (Finset.Ioc V N).filter (fun v => u * v ≤ N) = Finset.Ioc V (N / u) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨hVv, _hvN⟩, hle⟩
      refine ⟨hVv, (Nat.le_div_iff_mul_le hu).mpr ?_⟩
      simpa [Nat.mul_comm] using hle
    · rintro ⟨hVv, hvdiv⟩
      have hle : u * v ≤ N := by
        have hvu : v * u ≤ N := (Nat.le_div_iff_mul_le hu).mp hvdiv
        simpa [Nat.mul_comm] using hvu
      have hvN : v ≤ N := by
        have hvu : v ≤ u * v := Nat.le_mul_of_pos_left v hu
        omega
      exact ⟨⟨hVv, hvN⟩, hle⟩
  rw [← hset, Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases h : u * v ≤ N
  · simp [vaughanTypeIIKernel, h]
  · simp [vaughanTypeIIKernel, h]

private lemma vaughanTypeIIBilinear_eq_rect (U V N : Nat) (F : Nat → ℂ) :
    vaughanTypeIIBilinear U V N F =
      ∑ u ∈ Finset.Ioc U N,
        ((μ u : ℝ) : ℂ) *
          ∑ v ∈ Finset.Ioc V N,
            vaughanTypeIIDivisorCoeff V v * vaughanTypeIIKernel N F u v := by
  rw [vaughanTypeIIBilinear_eq]
  refine Finset.sum_congr rfl fun u hu => ?_
  congr 1
  have hu0 : 0 < u := by
    have := (Finset.mem_Ioc.mp hu).1
    omega
  exact (sum_Ioc_V_kernel_eq V N u hu0 F
    (fun v => vaughanTypeIIDivisorCoeff V v)).symm

private lemma vaughanTypeII_gram_re_eq_row_energy (S : Finset Nat) (V N : Nat)
    (F : Nat → ℂ) :
    (∑ v1 ∈ Finset.Ioc V N, ∑ v2 ∈ Finset.Ioc V N,
        vaughanTypeIIDivisorCoeff V v1 * star (vaughanTypeIIDivisorCoeff V v2) *
          ∑ u ∈ S,
            vaughanTypeIIKernel N F u v1 * star (vaughanTypeIIKernel N F u v2)).re =
      ∑ u ∈ S, ‖∑ v ∈ Finset.Ioc V N,
        vaughanTypeIIDivisorCoeff V v * vaughanTypeIIKernel N F u v‖ ^ 2 := by
  have h := congrArg Complex.re
    (LargeSieveDispersion.bilinear_dispersion_energy_eq S (Finset.Ioc V N)
      (fun v => vaughanTypeIIDivisorCoeff V v)
      (fun u v => vaughanTypeIIKernel N F u v))
  rwa [Complex.ofReal_re] at h

/-- **Type II bilinear dispersion bound.** Applying
`LargeSieveDispersion.bilinear_dispersion_bound` to the rectangle sets
`(U, N]` and `(V, N]` with the kernel `K(u, v) = [u * v ≤ N] F(u * v)` gives
`‖Type II‖ ^ 2 ≤ (∑ u ∈ (U, N], ‖μ(u)‖ ^ 2) * Re Gram`, where the Gram double
sum carries the divisor-convolution weights `b_V` and the kernel correlations. -/
theorem vaughan_typeII_dispersion_bound (U V N : Nat) (F : Nat → ℂ) :
    ‖vaughanTypeIIBilinear U V N F‖ ^ 2 ≤
      (∑ u ∈ Finset.Ioc U N, ‖((μ u : ℝ) : ℂ)‖ ^ 2) *
        (∑ v1 ∈ Finset.Ioc V N, ∑ v2 ∈ Finset.Ioc V N,
          vaughanTypeIIDivisorCoeff V v1 * star (vaughanTypeIIDivisorCoeff V v2) *
            ∑ u ∈ Finset.Ioc U N,
              vaughanTypeIIKernel N F u v1 * star (vaughanTypeIIKernel N F u v2)).re := by
  rw [vaughanTypeIIBilinear_eq_rect]
  exact LargeSieveDispersion.bilinear_dispersion_bound (Finset.Ioc U N) (Finset.Ioc V N)
    (fun u => ((μ u : ℝ) : ℂ)) (fun v => vaughanTypeIIDivisorCoeff V v)
    (fun u v => vaughanTypeIIKernel N F u v)

/-- Cardinality form of `vaughan_typeII_dispersion_bound`: the Moebius square
mass `∑ u ∈ (U, N], ‖μ(u)‖ ^ 2` is at most `|(U, N]|`. -/
theorem vaughan_typeII_dispersion_bound_card (U V N : Nat) (F : Nat → ℂ) :
    ‖vaughanTypeIIBilinear U V N F‖ ^ 2 ≤
      ((Finset.Ioc U N).card : ℝ) *
        (∑ v1 ∈ Finset.Ioc V N, ∑ v2 ∈ Finset.Ioc V N,
          vaughanTypeIIDivisorCoeff V v1 * star (vaughanTypeIIDivisorCoeff V v2) *
            ∑ u ∈ Finset.Ioc U N,
              vaughanTypeIIKernel N F u v1 * star (vaughanTypeIIKernel N F u v2)).re := by
  refine (vaughan_typeII_dispersion_bound U V N F).trans ?_
  have hnonneg : 0 ≤ (∑ v1 ∈ Finset.Ioc V N, ∑ v2 ∈ Finset.Ioc V N,
      vaughanTypeIIDivisorCoeff V v1 * star (vaughanTypeIIDivisorCoeff V v2) *
        ∑ u ∈ Finset.Ioc U N,
          vaughanTypeIIKernel N F u v1 * star (vaughanTypeIIKernel N F u v2)).re := by
    rw [vaughanTypeII_gram_re_eq_row_energy (Finset.Ioc U N) V N F]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact mul_le_mul_of_nonneg_right (sum_moebius_sq_le_card (Finset.Ioc U N)) hnonneg

/-- Row-energy form of the Type II dispersion bound: the Gram double sum is
the real row energy `∑ u ∈ (U, N], ‖∑ v ∈ (V, N / u], b_V(v) F(u * v)‖ ^ 2`. -/
theorem vaughan_typeII_energy_bound (U V N : Nat) (F : Nat → ℂ) :
    ‖vaughanTypeIIBilinear U V N F‖ ^ 2 ≤
      (∑ u ∈ Finset.Ioc U N, ‖((μ u : ℝ) : ℂ)‖ ^ 2) *
        ∑ u ∈ Finset.Ioc U N,
          ‖∑ v ∈ Finset.Ioc V (N / u),
            vaughanTypeIIDivisorCoeff V v * F (u * v)‖ ^ 2 := by
  refine (vaughan_typeII_dispersion_bound U V N F).trans ?_
  have hrow : (∑ u ∈ Finset.Ioc U N,
      ‖∑ v ∈ Finset.Ioc V N, vaughanTypeIIDivisorCoeff V v *
        vaughanTypeIIKernel N F u v‖ ^ 2)
      = ∑ u ∈ Finset.Ioc U N,
          ‖∑ v ∈ Finset.Ioc V (N / u),
            vaughanTypeIIDivisorCoeff V v * F (u * v)‖ ^ 2 := by
    refine Finset.sum_congr rfl fun u hu => ?_
    have hu0 : 0 < u := by
      have := (Finset.mem_Ioc.mp hu).1
      omega
    rw [sum_Ioc_V_kernel_eq V N u hu0 F (fun v => vaughanTypeIIDivisorCoeff V v)]
  rw [vaughanTypeII_gram_re_eq_row_energy (Finset.Ioc U N) V N F, hrow]

/-- Cardinality form of `vaughan_typeII_energy_bound`. -/
theorem vaughan_typeII_energy_bound_card (U V N : Nat) (F : Nat → ℂ) :
    ‖vaughanTypeIIBilinear U V N F‖ ^ 2 ≤
      ((Finset.Ioc U N).card : ℝ) *
        ∑ u ∈ Finset.Ioc U N,
          ‖∑ v ∈ Finset.Ioc V (N / u),
            vaughanTypeIIDivisorCoeff V v * F (u * v)‖ ^ 2 := by
  refine (vaughan_typeII_energy_bound U V N F).trans ?_
  exact mul_le_mul_of_nonneg_right (sum_moebius_sq_le_card (Finset.Ioc U N))
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-! ### Type II: dyadic decomposition and dyadic dispersion -/

/-- The dyadic block `[2 ^ i, 2 ^ (i + 1))`. -/
def vaughanDyadicBlock (i : Nat) : Finset Nat := Finset.Ico (2 ^ i) (2 ^ (i + 1))

/-- The part of the `u`-range `(U, N]` lying in the `i`-th dyadic block. -/
def vaughanTypeIIDyadicSet (U N i : Nat) : Finset Nat :=
  (Finset.Ioc U N).filter (fun u => u ∈ vaughanDyadicBlock i)

private lemma card_vaughanDyadicBlock (i : Nat) : (vaughanDyadicBlock i).card = 2 ^ i := by
  have h1 : (vaughanDyadicBlock i).card = 2 ^ (i + 1) - 2 ^ i := by
    simp [vaughanDyadicBlock]
  rw [h1, pow_succ, mul_two, Nat.add_sub_cancel_left]

/-- The `i`-th dyadic piece of the Type II bilinear sum. -/
noncomputable def vaughanTypeIIDyadicBlock (U V N : Nat) (F : Nat → ℂ) (i : Nat) : ℂ :=
  ∑ u ∈ vaughanTypeIIDyadicSet U N i,
    ((μ u : ℝ) : ℂ) *
      ∑ v ∈ Finset.Ioc V (N / u),
        vaughanTypeIIDivisorCoeff V v * F (u * v)

private lemma sum_dyadic_blocks {M : Type*} [AddCommMonoid M] (U N : Nat) (g : Nat → M) :
    (∑ i ∈ Finset.range (Nat.log 2 N + 1),
        ∑ u ∈ vaughanTypeIIDyadicSet U N i, g u)
      = ∑ u ∈ Finset.Ioc U N, g u := by
  classical
  have h1 : (∑ i ∈ Finset.range (Nat.log 2 N + 1),
        ∑ u ∈ vaughanTypeIIDyadicSet U N i, g u)
      = ∑ i ∈ Finset.range (Nat.log 2 N + 1),
          ∑ u ∈ Finset.Ioc U N, if u ∈ vaughanDyadicBlock i then g u else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [vaughanTypeIIDyadicSet, Finset.sum_filter]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u hu => ?_
  have huI := Finset.mem_Ioc.mp hu
  have hu0 : u ≠ 0 := by omega
  have hlog_le : Nat.log 2 u ≤ Nat.log 2 N := Nat.log_mono_right huI.2
  have hmem : u ∈ vaughanDyadicBlock (Nat.log 2 u) := by
    unfold vaughanDyadicBlock
    rw [Finset.mem_Ico]
    exact ⟨Nat.pow_log_le_self 2 hu0, Nat.lt_pow_succ_log_self (by norm_num) u⟩
  have hlt : Nat.log 2 u ∈ Finset.range (Nat.log 2 N + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le hlog_le)
  rw [Finset.sum_eq_single (Nat.log 2 u)]
  · simp [hmem]
  · intro i _ hne
    have hnot : u ∉ vaughanDyadicBlock i := by
      intro hmem_i
      have hi' : 2 ^ i ≤ u ∧ u < 2 ^ (i + 1) := by
        simpa [vaughanDyadicBlock] using hmem_i
      have hj' : 2 ^ (Nat.log 2 u) ≤ u ∧ u < 2 ^ (Nat.log 2 u + 1) := by
        simpa [vaughanDyadicBlock] using hmem
      rcases lt_trichotomy i (Nat.log 2 u) with hlt' | heq | hgt'
      · have hle : 2 ^ (i + 1) ≤ 2 ^ Nat.log 2 u :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      · exact hne heq
      · have hle : 2 ^ (Nat.log 2 u + 1) ≤ 2 ^ i :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
    simp [hnot]
  · intro hnotmem
    exact absurd hlt hnotmem

/-- **Exact dyadic decomposition** of the Type II bilinear sum over the blocks
`[2 ^ i, 2 ^ (i + 1))` for `i < Nat.log 2 N + 1`. -/
theorem vaughan_typeII_dyadic_decomposition (U V N : Nat) (F : Nat → ℂ) :
    vaughanTypeIIBilinear U V N F =
      ∑ i ∈ Finset.range (Nat.log 2 N + 1), vaughanTypeIIDyadicBlock U V N F i := by
  rw [vaughanTypeIIBilinear_eq]
  unfold vaughanTypeIIDyadicBlock
  rw [sum_dyadic_blocks U N]

private lemma vaughanTypeIIDyadicBlock_eq (U V N i : Nat) (F : Nat → ℂ) :
    vaughanTypeIIDyadicBlock U V N F i =
      ∑ u ∈ vaughanTypeIIDyadicSet U N i,
        ((μ u : ℝ) : ℂ) *
          ∑ v ∈ Finset.Ioc V N,
            vaughanTypeIIDivisorCoeff V v * vaughanTypeIIKernel N F u v := by
  unfold vaughanTypeIIDyadicBlock
  refine Finset.sum_congr rfl fun u hu => ?_
  congr 1
  have hu0 : 0 < u := by
    have h := Finset.mem_filter.mp hu
    have := (Finset.mem_Ioc.mp h.1).1
    omega
  exact (sum_Ioc_V_kernel_eq V N u hu0 F
    (fun v => vaughanTypeIIDivisorCoeff V v)).symm

private lemma vaughanTypeIIDyadicBlock_norm_sq_le (U V N i : Nat) (F : Nat → ℂ) :
    ‖vaughanTypeIIDyadicBlock U V N F i‖ ^ 2 ≤
      ((vaughanTypeIIDyadicSet U N i).card : ℝ) *
        ∑ u ∈ vaughanTypeIIDyadicSet U N i,
          ‖∑ v ∈ Finset.Ioc V (N / u),
            vaughanTypeIIDivisorCoeff V v * F (u * v)‖ ^ 2 := by
  classical
  rw [vaughanTypeIIDyadicBlock_eq U V N i F]
  have hdisp := LargeSieveDispersion.bilinear_dispersion_bound (vaughanTypeIIDyadicSet U N i)
    (Finset.Ioc V N) (fun u => ((μ u : ℝ) : ℂ))
    (fun v => vaughanTypeIIDivisorCoeff V v)
    (fun u v => vaughanTypeIIKernel N F u v)
  have hrow : (∑ u ∈ vaughanTypeIIDyadicSet U N i,
        ‖∑ v ∈ Finset.Ioc V N,
          vaughanTypeIIDivisorCoeff V v * vaughanTypeIIKernel N F u v‖ ^ 2)
      = ∑ u ∈ vaughanTypeIIDyadicSet U N i,
          ‖∑ v ∈ Finset.Ioc V (N / u),
            vaughanTypeIIDivisorCoeff V v * F (u * v)‖ ^ 2 := by
    refine Finset.sum_congr rfl fun u hu => ?_
    have hu0 : 0 < u := by
      have h := Finset.mem_filter.mp hu
      have := (Finset.mem_Ioc.mp h.1).1
      omega
    rw [sum_Ioc_V_kernel_eq V N u hu0 F (fun v => vaughanTypeIIDivisorCoeff V v)]
  refine hdisp.trans ?_
  rw [vaughanTypeII_gram_re_eq_row_energy (vaughanTypeIIDyadicSet U N i) V N F, hrow]
  exact mul_le_mul_of_nonneg_right (sum_moebius_sq_le_card (vaughanTypeIIDyadicSet U N i))
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- **Dyadic Type II dispersion bound.** Splitting the `u`-range into the
dyadic blocks `[2 ^ i, 2 ^ (i + 1))`, `i < Nat.log 2 N + 1`, and applying the
dispersion bound on each block (whose cardinality is at most `2 ^ i ≤ u`)
gives
`‖Type II‖ ^ 2 ≤ (Nat.log 2 N + 1) * ∑ u ∈ (U, N], u * ‖inner u‖ ^ 2`,
where `inner u = ∑ v ∈ (V, N / u], b_V(v) F(u * v)` is the Type II row. -/
theorem vaughan_typeII_dyadic_dispersion_bound (U V N : Nat) (F : Nat → ℂ) :
    ‖vaughanTypeIIBilinear U V N F‖ ^ 2 ≤
      ((Nat.log 2 N + 1 : ℕ) : ℝ) *
        ∑ u ∈ Finset.Ioc U N, (u : ℝ) *
          ‖∑ v ∈ Finset.Ioc V (N / u),
              vaughanTypeIIDivisorCoeff V v * F (u * v)‖ ^ 2 := by
  rw [vaughan_typeII_dyadic_decomposition U V N F]
  have hcs := norm_sum_sq_le_card_mul_sum_sq (Finset.range (Nat.log 2 N + 1))
    (fun i => vaughanTypeIIDyadicBlock U V N F i)
  have hcard : ((Finset.range (Nat.log 2 N + 1)).card : ℝ) = ((Nat.log 2 N + 1 : ℕ) : ℝ) := by
    simp
  refine hcs.trans ?_
  rw [hcard]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have hblocks : (∑ i ∈ Finset.range (Nat.log 2 N + 1),
        ‖vaughanTypeIIDyadicBlock U V N F i‖ ^ 2)
      ≤ ∑ i ∈ Finset.range (Nat.log 2 N + 1),
          ∑ u ∈ vaughanTypeIIDyadicSet U N i,
            (u : ℝ) * ‖∑ v ∈ Finset.Ioc V (N / u),
              vaughanTypeIIDivisorCoeff V v * F (u * v)‖ ^ 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    refine (vaughanTypeIIDyadicBlock_norm_sq_le U V N i F).trans ?_
    have hcard_le : (vaughanTypeIIDyadicSet U N i).card ≤ 2 ^ i := by
      have h1 : (vaughanTypeIIDyadicSet U N i).card ≤ (vaughanDyadicBlock i).card :=
        Finset.card_le_card (fun u hu => (Finset.mem_filter.mp hu).2)
      rwa [card_vaughanDyadicBlock] at h1
    have hcardR : ((vaughanTypeIIDyadicSet U N i).card : ℝ) ≤ (2 ^ i : ℝ) := by
      exact_mod_cast hcard_le
    refine (mul_le_mul_of_nonneg_right hcardR
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u hu => ?_
    have hu_block : u ∈ vaughanDyadicBlock i := (Finset.mem_filter.mp hu).2
    have hu_ge : 2 ^ i ≤ u := (Finset.mem_Ico.mp hu_block).1
    have hu_geR : (2 ^ i : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu_ge
    exact mul_le_mul_of_nonneg_right hu_geR (sq_nonneg _)
  refine hblocks.trans ?_
  exact le_of_eq (sum_dyadic_blocks U N
    (fun u => (u : ℝ) * ‖∑ v ∈ Finset.Ioc V (N / u),
      vaughanTypeIIDivisorCoeff V v * F (u * v)‖ ^ 2))

/-! ### Type II: Halász–Montgomery large values -/

/-- The Type II frequency matrix: for a frequency `r` and a shift
`u ∈ (U, N]`, `C(r, u) = ∑ v ∈ (V, N], b_V(v) K_{F r}(u, v)`. -/
noncomputable def vaughanTypeIIFrequencyMatrix {ι : Type*} (U V N : Nat)
    (F : ι → Nat → ℂ) : ι → {u : Nat // u ∈ Finset.Ioc U N} → ℂ :=
  fun r u => ∑ v ∈ Finset.Ioc V N,
    vaughanTypeIIDivisorCoeff V v * vaughanTypeIIKernel N (F r) u.1 v

/-- The Type II large-value set: frequencies `r` whose Type II sum has norm at
least `V₀`. It is `LargeSieveDispersion.largeValueSet` for the frequency
matrix `vaughanTypeIIFrequencyMatrix` and the Moebius coefficient vector. -/
noncomputable def vaughanTypeIILargeValueSet {ι : Type*} [Fintype ι]
    (U V N : Nat) (F : ι → Nat → ℂ) (V₀ : ℝ) : Finset ι :=
  LargeSieveDispersion.largeValueSet (vaughanTypeIIFrequencyMatrix U V N F)
    (fun u : {u : Nat // u ∈ Finset.Ioc U N} => ((μ u.1 : ℝ) : ℂ)) V₀

private lemma vaughanTypeIIBilinear_eq_freq_sum {ι : Type*} (U V N : Nat)
    (F : ι → Nat → ℂ) (r : ι) :
    vaughanTypeIIBilinear U V N (F r) =
      ∑ u : {u : Nat // u ∈ Finset.Ioc U N},
        vaughanTypeIIFrequencyMatrix U V N F r u * ((μ u.1 : ℝ) : ℂ) := by
  rw [vaughanTypeIIBilinear_eq_rect]
  let g : Nat → ℂ := fun u =>
    (∑ v ∈ Finset.Ioc V N,
      vaughanTypeIIDivisorCoeff V v * vaughanTypeIIKernel N (F r) u v) * ((μ u : ℝ) : ℂ)
  have h1 : (∑ u : {u : Nat // u ∈ Finset.Ioc U N},
        vaughanTypeIIFrequencyMatrix U V N F r u * ((μ u.1 : ℝ) : ℂ))
      = ∑ u ∈ Finset.Ioc U N, g u := by
    simpa [g, vaughanTypeIIFrequencyMatrix] using
      (Finset.sum_coe_sort (Finset.Ioc U N) g)
  rw [h1]
  refine Finset.sum_congr rfl fun u _ => ?_
  dsimp [g]
  ring

/-- Membership in the Type II large-value set: `r ∈ R` iff the Type II
bilinear sum at frequency `r` has norm at least `V₀`. -/
theorem mem_vaughanTypeIILargeValueSet {ι : Type*} [Fintype ι]
    (U V N : Nat) (F : ι → Nat → ℂ) (V₀ : ℝ) (r : ι) :
    r ∈ vaughanTypeIILargeValueSet U V N F V₀ ↔
      V₀ ≤ ‖vaughanTypeIIBilinear U V N (F r)‖ := by
  rw [vaughanTypeIILargeValueSet, LargeSieveDispersion.mem_largeValueSet]
  constructor
  · intro h
    rw [vaughanTypeIIBilinear_eq_freq_sum U V N F r]
    exact h
  · intro h
    rw [vaughanTypeIIBilinear_eq_freq_sum U V N F r] at h
    exact h

/-- **Halász–Montgomery large-values bound for Type II coefficients.** For a
finite family of frequencies `r : ι` and `R = vaughanTypeIILargeValueSet`,
`V₀ ^ 2 * |R| ^ 2` is bounded by the Moebius square mass
`∑ u, ‖μ(u)‖ ^ 2` times the Gram sum
`∑ r₁, r₂ ∈ R, ‖gramEntry C r₁ r₂‖` of the Type II frequency matrix. -/
theorem vaughan_typeII_large_values_bound {ι : Type*} [Fintype ι]
    (U V N : Nat) (F : ι → Nat → ℂ) {V₀ : ℝ} (hV₀ : 0 ≤ V₀) :
    V₀ ^ 2 * ((vaughanTypeIILargeValueSet U V N F V₀).card : ℝ) ^ 2 ≤
      (∑ u : {u : Nat // u ∈ Finset.Ioc U N}, ‖((μ u.1 : ℝ) : ℂ)‖ ^ 2) *
        ∑ r1 ∈ vaughanTypeIILargeValueSet U V N F V₀,
          ∑ r2 ∈ vaughanTypeIILargeValueSet U V N F V₀,
            ‖LargeSieveDispersion.gramEntry
              (vaughanTypeIIFrequencyMatrix U V N F) r1 r2‖ := by
  have h := LargeSieveDispersion.halasz_montgomery_large_values
    (vaughanTypeIIFrequencyMatrix U V N F)
    (fun u : {u : Nat // u ∈ Finset.Ioc U N} => ((μ u.1 : ℝ) : ℂ)) hV₀
  simpa [vaughanTypeIILargeValueSet] using h

/-- Cardinality form of `vaughan_typeII_large_values_bound`, replacing
`∑ u, ‖μ(u)‖ ^ 2` by `|(U, N]|`. -/
theorem vaughan_typeII_large_values_bound_card {ι : Type*} [Fintype ι]
    (U V N : Nat) (F : ι → Nat → ℂ) {V₀ : ℝ} (hV₀ : 0 ≤ V₀) :
    V₀ ^ 2 * ((vaughanTypeIILargeValueSet U V N F V₀).card : ℝ) ^ 2 ≤
      ((Finset.Ioc U N).card : ℝ) *
        ∑ r1 ∈ vaughanTypeIILargeValueSet U V N F V₀,
          ∑ r2 ∈ vaughanTypeIILargeValueSet U V N F V₀,
            ‖LargeSieveDispersion.gramEntry
              (vaughanTypeIIFrequencyMatrix U V N F) r1 r2‖ := by
  refine (vaughan_typeII_large_values_bound U V N F hV₀).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ ?_
  · have hcard : (∑ _u : {u : Nat // u ∈ Finset.Ioc U N}, (1 : ℝ)) =
        ((Finset.Ioc U N).card : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      have h : (Finset.univ : Finset {u : Nat // u ∈ Finset.Ioc U N}).card =
          (Finset.Ioc U N).card := by
        rw [← Finset.card_attach (s := Finset.Ioc U N), Finset.attach_eq_univ]
      exact_mod_cast h
    calc
      (∑ u : {u : Nat // u ∈ Finset.Ioc U N}, ‖((μ u.1 : ℝ) : ℂ)‖ ^ 2)
          ≤ ∑ _u : {u : Nat // u ∈ Finset.Ioc U N}, (1 : ℝ) := by
            refine Finset.sum_le_sum fun u _ => ?_
            exact pow_le_one₀ (norm_nonneg _) (norm_moebius_cast_le_one u.1)
      _ = ((Finset.Ioc U N).card : ℝ) := hcard
  · exact Finset.sum_nonneg fun r1 _ =>
      Finset.sum_nonneg fun r2 _ => norm_nonneg _

end GoldbachCircleToolkit.VaughanLargeSieveBridge
