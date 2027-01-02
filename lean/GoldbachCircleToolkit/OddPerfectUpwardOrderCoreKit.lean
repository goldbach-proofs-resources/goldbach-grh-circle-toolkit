/-
Upward-order core, S={3,5} packing finite bound, local-balance obstruction, and
`EffectiveAbc`-conditional order-3 deep prime-drop barrier for odd perfect numbers.

Section breakdown (unconditional vs. conditional):
- **Unconditional sections** (zero open conjectures; pure Mathlib + `CyclotomicFactorKit`):
  `EulerCompletion`, `MDScale`, `UpwardOrder`, `OrderBalance`, `GlobalCut`, `ClosureCertificate`,
  `MDArithmetic`, `MDStep`, `MDPacking`, `MDIndex`, `MDFinite` — including
  `LocalBalance.complete_avoiding`, `LocalBalance.row_cut`, `LocalBalance.exclude_witnesses`,
  and the S={3,5} packing finite bound `UpwardOrder.MD.bound_three_five` (as well as
  `UpwardOrder.Abc.cubic_column`).
- **Conditional sections** (parameterized by an explicit hypothesis `abc : EffectiveAbc`, the
  open effective abc conjecture): `AbcInput`, `AbcRadical` (`log_bound`, `power_loss`),
  `AbcCyclotomic` (`divisor_loss`, `log_cyclotomic`, `cyclotomic_radical`, `cubic_radical`,
  `fifth_radical`), `AbcSlow` (`fixed_inputs`, `single`, `high_order_heavy`, `packing`), and
  `AbcDrop` (`deep_prime_drop`).

Pure Mathlib + `GoldbachCircleToolkit.CyclotomicFactorKit`, zero external axioms.

Upstream license & adaptation notice (preserved per Apache-2.0):
- The `OAI.NumberTheory.ABC.Effective` statement-only mirror (`AbcInput`) is adapted from
  OpenAI/math `0a7d702ba75db81ba09de7600adeefcd637588c1` (SPDX-License-Identifier: Apache-2.0,
  https://www.apache.org/licenses/LICENSE-2.0), matching the statement-only mirror in
  `goldbach-proofs` `7040a07fd2a8bffce28450ccca660b2d0a27f264`, using Mathlib's
  `UniqueFactorizationMonoid.radical` in place of a duplicate local `radical` definition.
- All remaining sections are adapted from the contributor's own closed upstream PR
  `CGandGameEngineLearner/goldbach-proofs#11347` (`Conjectures/OddPerfect/UpwardOrderUnconditional/`,
  Apache-2.0, see LICENSE). Full provenance lives in `docs/attribution.d/OddPerfectUpwardOrderCoreKit.md`.
-/

import Mathlib
import GoldbachCircleToolkit.CyclotomicFactorKit

namespace GoldbachCircleToolkit.OddPerfectUpwardOrder

-- === Section: AbcInput ===
section
/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://www.apache.org/licenses/LICENSE-2.0
Local statement-only mirror of goldbach-proofs 7040a07fd2a8bffce28450ccca660b2d0a27f264.
Imports replaced by Mathlib, reusing Mathlib's `UniqueFactorizationMonoid.radical`.
Replace this mirror with the upstream dependency when linking an actual proof.
-/

namespace OAI.NumberTheory.ABC.Effective
open UniqueFactorizationMonoid
noncomputable section


noncomputable def eta (δ : ℝ) : ℝ := δ / (1 + 2 * δ)

noncomputable def wittLength (η : ℝ) : ℕ := 2 ^ ⌈64000 / η⌉₊

noncomputable def digitCount (η : ℝ) : ℕ := 2 ^ ((wittLength η) ^ 50)

noncomputable def heightThreshold (η : ℝ) : ℕ := 2 ^ ((digitCount η) ^ 3)

noncomputable def cutoff (δ : ℝ) : ℕ := 3 ^ heightThreshold (eta δ)

def LogRadicalBound : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 2 → ∀ a b c : ℕ,
    0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    (heightThreshold η : ℝ) ≤ Real.log c →
    (1 - η) * Real.log c < Real.log (radical (a * b * c) : ℕ)


abbrev RawTriple := ℕ × ℕ × ℕ

abbrev Admissible (t : RawTriple) : Prop :=
  0 < t.1 ∧ 0 < t.2.1 ∧ t.1 + t.2.1 = t.2.2 ∧ Nat.Coprime t.1 t.2.1

def cut (δ : ℝ) : Set RawTriple := {t | Admissible t ∧ t.2.2 < cutoff δ}

noncomputable def ratio (δ : ℝ) (t : RawTriple) : ℝ :=
  (t.2.2 : ℝ) / ((radical (t.1 * t.2.1 * t.2.2) : ℕ) : ℝ) ^ (1 + δ)

noncomputable def optimum (δ : ℝ) : ℝ := sSup (ratio δ '' cut δ)

def multipliers (δ : ℝ) : Set ℝ :=
  {C | ∀ a b c : ℕ, Admissible (a, b, c) →
    (c : ℝ) ≤ C * ((radical (a * b * c) : ℕ) : ℝ) ^ (1 + δ)}


def threshold (p q : ℕ) : ℕ :=
  let e := (64000 * (q + 2 * p) + p - 1) / p
  let s0 := 2 ^ e
  let k0 := 2 ^ (s0 ^ 50)
  let h0 := 2 ^ (k0 ^ 3)
  3 ^ h0

def candidates (n : ℕ) : List RawTriple :=
  let r := List.range n
  let ts := r.flatMap (fun a => r.map (fun b => (a, b, a + b)))
  ts.filter (fun t => decide (Admissible t ∧ t.2.2 < n))

def powerCode (p q : ℕ) (t : RawTriple) : ℕ × ℕ :=
  (t.2.2 ^ q, radical (t.1 * t.2.1 * t.2.2) ^ (p + q))

def compareLE (p q : ℕ) (t u : RawTriple) : Bool :=
  let x := powerCode p q t
  let y := powerCode p q u
  decide (x.1 * y.2 ≤ y.1 * x.2)

def winners (p q : ℕ) : List RawTriple :=
  let cs := candidates (threshold p q)
  cs.filter (fun t => cs.all (fun u => compareLE p q u t))

def maximumPower (p q : ℕ) : ℕ × ℕ :=
  powerCode p q ((winners p q).headD (1, 1, 2))

def dyadic (q : ℕ) (v : ℕ × ℕ) (n : ℕ) : ℕ :=
  Nat.nthRoot q (v.1 * (2 ^ n) ^ q / v.2)

structure EffectiveBound : Prop where
  bound : ∀ δ : ℝ, 0 < δ → ∀ a b c : ℕ, 0 < a → 0 < b →
      a + b = c → Nat.Coprime a b →
      (c : ℝ) ≤ (cutoff δ : ℝ) * ((radical (a * b * c) : ℕ) : ℝ) ^ (1 + δ)
  strict : ∀ δ : ℝ, 0 < δ → ∀ a b c : ℕ, Admissible (a, b, c) →
      cutoff δ ≤ c → ratio δ (a, b, c) < ratio δ (1, 1, 2)
  optimal : ∀ δ : ℝ, 0 < δ →
      (cut δ).Finite ∧ 0 < optimum δ ∧
      IsLeast (multipliers δ) (optimum δ) ∧
      IsGreatest (ratio δ '' cut δ) (optimum δ)
  inputs : ∀ δ : ℚ, 0 < δ →
      0 < δ.num.natAbs ∧ 0 < δ.den ∧
      (δ : ℝ) = (δ.num.natAbs : ℝ) / δ.den
  threshold_eq : ∀ p q : ℕ, 0 < p → 0 < q →
      threshold p q = cutoff ((p : ℝ) / q)
  comparison : ∀ p q : ℕ, 0 < p → 0 < q →
      let δ := (p : ℝ) / q
      ∀ t u : RawTriple, Admissible t → Admissible u →
        (compareLE p q t u = true ↔ ratio δ t ≤ ratio δ u)
  enumeration : ∀ p q : ℕ, 0 < p → 0 < q →
      let δ := (p : ℝ) / q
      winners p q ≠ [] ∧
      ∀ t, t ∈ winners p q ↔ Admissible t ∧ ratio δ t = optimum δ
  value : ∀ p q : ℕ, 0 < p → 0 < q →
      let δ := (p : ℝ) / q
      let v := maximumPower p q
      0 < v.2 ∧
      optimum δ ^ q = (v.1 : ℝ) / v.2 ∧
      optimum δ = ((v.1 : ℝ) / v.2) ^ ((q : ℝ)⁻¹) ∧
      ∀ n : ℕ, dyadic q v n = ⌊optimum δ * 2 ^ n⌋₊
  effective :
      Primrec₂ threshold ∧
      Primrec₂ winners ∧
      Primrec₂ maximumPower ∧
      Primrec (fun x : ℕ × (ℕ × ℕ) × ℕ => dyadic x.1 x.2.1 x.2.2)

end
end OAI.NumberTheory.ABC.Effective

namespace UpwardOrder.Abc
open OAI.NumberTheory.ABC.Effective

/-- The exact conjunction exported by OaiEffectiveAbcMain, as an input. -/
def EffectiveAbc : Prop := LogRadicalBound ∧ EffectiveBound

theorem project_bound (h : EffectiveAbc) : EffectiveBound := h.2

end UpwardOrder.Abc
end

-- === Section: AbcRadical ===
section
namespace UpwardOrder.Abc
open OAI.NumberTheory.ABC.Effective UniqueFactorizationMonoid
open Real
noncomputable section

def L (n : ℕ) : ℝ := log n

theorem rmul (a b : ℕ) : radical (a*b) ≤ radical a * radical b := by
  have e : radical (a.gcd b) * radical (a*b) = radical a * radical b := by
    simp only [Nat.radical_eq_prod_primeFactors]
    exact Nat.prod_primeFactors_gcd_mul_prod_primeFactors_mul a b id
  rw [← e]
  exact Nat.le_mul_of_pos_left _ (Nat.radical_pos _)

theorem rpow {n : ℕ} (hn : 0 < n) (e : ℕ) : radical (n^e) ≤ n := by
  by_cases h : e = 0
  · rw [h, pow_zero]
    exact (Nat.radical_le_self_iff.mpr one_ne_zero).trans hn
  rw [Nat.radical_eq_prod_primeFactors, Nat.primeFactors_pow n h, ← Nat.radical_eq_prod_primeFactors]
  exact Nat.radical_le_self_iff.mpr hn.ne'

theorem lmono {a b : ℕ} (ha : 0 < a) (h : a ≤ b) : L a ≤ L b :=
  log_le_log (by exact_mod_cast ha) (by exact_mod_cast h)

theorem lmul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : L (a*b) = L a + L b := by
  unfold L
  rw [Nat.cast_mul, log_mul (by positivity) (by positivity)]

theorem lpow (a d : ℕ) : L (a^d) = (d : ℝ)*L a := by
  unfold L
  rw [Nat.cast_pow,log_pow]

theorem lnonneg {a : ℕ} (ha : 0 < a) : 0 ≤ L a :=
  log_nonneg (by exact_mod_cast ha : (1:ℝ) ≤ a)

theorem lr_mul (a b : ℕ) : L (radical (a*b)) ≤ L (radical a) + L (radical b) := by
  rw [← lmul (Nat.radical_pos a) (Nat.radical_pos b)]
  exact lmono (Nat.radical_pos _) (rmul a b)

theorem lr_pow {a : ℕ} (ha : 0 < a) (d : ℕ) : L (radical (a^d)) ≤ L a :=
  lmono (Nat.radical_pos _) (rpow ha d)

theorem lr_le {a : ℕ} (ha : 0 < a) : L (radical a) ≤ L a :=
  lmono (Nat.radical_pos _) (Nat.radical_le_self_iff.mpr ha.ne')

theorem log_bound (abc : EffectiveAbc) {δ : ℝ} (hd : 0 < δ)
    {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (he : a + b = c) (hg : a.Coprime b) :
    L c ≤ L (cutoff δ) + (1+δ) * L (radical (a*b*c)) := by
  have h := abc.2.bound δ hd a b c ha hb he hg
  have hc : 0 < c := by omega
  have ht : (0 : ℝ) < cutoff δ := by
    exact_mod_cast (show 0 < cutoff δ from pow_pos (by decide : 0 < 3) _)
  have hr : (0 : ℝ) < radical (a*b*c) := by exact_mod_cast Nat.radical_pos _
  have hh := log_le_log (by positivity : (0:ℝ) < c) h
  rw [log_mul ht.ne' (by positivity), log_rpow hr] at hh
  exact hh

/-- If 1 + F*m = x^d then only one power of x (plus the chosen error)
can be lost to repeated factors anywhere inside F. -/
theorem power_loss (abc : EffectiveAbc) {x d F m : ℕ} (hx : 1 < x) (hd : 0 < d)
    (he : 1 + F*m = x^d) {δ : ℝ} (hδ : 0 < δ) :
    L F - L (radical F) ≤ L (cutoff δ) + (1 + d*δ)*L x := by
  have hp : 1 < x^d := one_lt_pow₀ hx hd.ne'
  have hm : 0 < F*m := by omega
  have hf : 0 < F := Nat.pos_of_mul_pos_right hm
  have hq : 0 < m := Nat.pos_of_mul_pos_left hm
  have hs := log_bound abc hδ (by decide : 0 < 1) hm he (Nat.coprime_one_left _)
  rw [one_mul,lpow] at hs
  have he' := lmono hm (show F*m ≤ x^d by omega)
  rw [lmul hf hq,lpow] at he'
  have ht := (lr_mul (F*m) (x^d)).trans
    (add_le_add ((lr_mul F m).trans (add_le_add le_rfl (lr_le hq))) (lr_pow (by omega : 0 < x) d))
  have h0 : 0 ≤ L (cutoff δ) := lnonneg (pow_pos (by decide : 0 < 3) _)
  have hx0 : 0 ≤ L x := lnonneg (by omega)
  have h1 := hs.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht (by linarith)))
  by_contra! h
  have h2 : (d:ℝ)*L x - L F + L (radical F) + L x < (d:ℝ)*L x := by
    nlinarith [show 0 ≤ (d:ℝ)*δ*L x by positivity]
  nlinarith [mul_le_mul_of_nonneg_left (show L (radical F) + L m + L x ≤ d * L x by linarith) hδ.le]

end
end UpwardOrder.Abc
end

-- === Section: EulerCompletion ===
section
/-
An obstruction to using only the valuations on the square part.
This lemma constructs NON-perfect numbers. It is not a refutation of any
statement with a perfect-number hypothesis. The input m need not be a square.
-/
namespace LocalBalance
open Finset

private theorem sigma_mul_prime {m e : ℕ} (hc : m.Coprime e) (he : e.Prime) :
    ArithmeticFunction.sigma 1 (m*e) = ArithmeticFunction.sigma 1 m * (e+1) := by
  have hv : ArithmeticFunction.sigma 1 e = e+1 := by
    rw [ArithmeticFunction.sigma_one_apply, ← pow_one e, Nat.sum_divisors_prime_pow he]
    simp [Finset.sum_range_succ, add_comm]
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc, hv]

/-- Adjoin a special prime while avoiding a prescribed odd product W,
both in the integer and in its divisor sum. This is a negative control:
the one valuation deliberately left unmatched is that at the new prime. -/
theorem complete_avoiding {m B U W : ℕ} (hm : 0 < m) (hB : B % 6 = 1)
    (hpos : 0 < ArithmeticFunction.sigma 1 m) (hbalance : B * ArithmeticFunction.sigma 1 m = m * U)
    (hc : U.Coprime (6*m)) (ha : (2*B-1).Coprime (12*m*B)) (L : ℕ)
    (hw : 0 < W) (hmodW : (12*m*B).Coprime W) (hW : (m*ArithmeticFunction.sigma 1 m).Coprime W) :
    ∃ e C : ℕ, L < e ∧ m < e ∧ e.Prime ∧ e % 12 = 1 ∧
      ArithmeticFunction.sigma 1 (m*e) = 2*m*C ∧ C.Coprime (6*m*e) ∧
      ¬ e ∣ ArithmeticFunction.sigma 1 (m*e) ∧ ¬ (m*e).Perfect ∧
      (m*e*ArithmeticFunction.sigma 1 (m*e)).Coprime W := by
  have hb : 0 < B := by omega
  obtain ⟨z,hza,hzw⟩ := Nat.chineseRemainder hmodW (2*B-1) 1
  have hz : z.Coprime (12*m*B*W) := by
    apply Nat.Coprime.mul_right
    · exact hza.gcd_eq.trans ha.gcd_eq_one
    · exact hzw.gcd_eq.trans (Nat.coprime_one_left _).gcd_eq_one
  obtain ⟨e,he,hep,hz'⟩ := Nat.forall_exists_prime_gt_and_modEq
    (L + m + ArithmeticFunction.sigma 1 m + 2*B) (by positivity) hz
  have hmod := (hz'.of_dvd (dvd_mul_right (12*m*B) W)).trans hza
  have hew := (hz'.of_dvd (dvd_mul_left W (12*m*B))).trans hzw
  have hec : e.Coprime W := hew.gcd_eq.trans (Nat.coprime_one_left _).gcd_eq_one
  have hec' : (e+1).Coprime W := by
    have hd : 2 ∣ 12*m*B := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _
    exact (hew.add_right 1).gcd_eq.trans (hmodW.coprime_dvd_left hd).gcd_eq_one
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' (by omega : 2*B-1 ≤ e)).mp hmod.symm
  have heq : e+1 = 2*B + 12*(m*B*k) := by
    rw [show 12*(m*B*k) = 12*m*B*k by ring]
    omega
  have hcop : m.Coprime e := (hep.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt hm (by omega))).symm
  have hse := sigma_mul_prime hcop hep
  have hne : ¬ e ∣ ArithmeticFunction.sigma 1 (m*e) := by
    rw [hse]
    apply hep.not_dvd_mul (Nat.not_dvd_of_pos_of_lt hpos (by omega))
    rw [Nat.dvd_add_right (dvd_refl e)]
    exact hep.not_dvd_one
  let C := U * (1+6*m*k)
  have hc' : C.Coprime (6*m) :=
    hc.mul_left ((Nat.coprime_add_mul_left_left 1 (6*m) k).mpr (Nat.coprime_one_left _))
  have heq' : ArithmeticFunction.sigma 1 (m*e) = 2*m*C := by
    rw [hse,heq]
    calc
      _ = 2 * (B * ArithmeticFunction.sigma 1 m) * (1+6*m*k) := by ring
      _ = _ := by rw [hbalance]; unfold C; ring
  have hce : C.Coprime e := by
    apply Nat.Coprime.symm
    apply hep.coprime_iff_not_dvd.mpr
    intro hd
    exact hne (heq' ▸ dvd_mul_of_dvd_right hd (2*m))
  have havoid : (m*e*ArithmeticFunction.sigma 1 (m*e)).Coprime W := by
    rw [hse]
    exact (hW.coprime_mul_right.mul_left hec).mul_left (hW.coprime_mul_left.mul_left hec')
  refine ⟨e,C,by omega,by omega,hep,by omega,heq',hc'.mul_right hce,hne,?_,havoid⟩
  intro hperf
  have hs : ArithmeticFunction.sigma 1 (m*e) = 2*(m*e) := by
    rw [ArithmeticFunction.sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
  apply hne
  rw [hs]
  exact dvd_mul_of_dvd_right (dvd_mul_left e m) _

/-- Choose an arbitrarily large special prime e congruent to 1 modulo 12.
The old prime factors have exactly their required valuations, 2 has valuation
one when m is odd, and e itself is missing from sigma (m*e). -/
theorem complete_old_support {m B U : ℕ} (hm : 0 < m) (hB : B % 6 = 1)
    (hpos : 0 < ArithmeticFunction.sigma 1 m) (hbalance : B * ArithmeticFunction.sigma 1 m = m * U)
    (hc : U.Coprime (6*m)) (ha : (2*B-1).Coprime (12*m*B)) (L : ℕ) :
    ∃ e C : ℕ, L < e ∧ m < e ∧ e.Prime ∧ e % 12 = 1 ∧
      ArithmeticFunction.sigma 1 (m*e) = 2*m*C ∧ C.Coprime (6*m*e) ∧
      ¬ e ∣ ArithmeticFunction.sigma 1 (m*e) ∧ ¬ (m*e).Perfect := by
  obtain ⟨e,C,hL,hm',hp,h12,hs,hc',hne,hnot,_⟩ :=
    complete_avoiding hm hB hpos hbalance hc ha L (by decide : 0 < 1)
      (Nat.coprime_one_right _) (Nat.coprime_one_right _)
  exact ⟨e,C,hL,hm',hp,h12,hs,hc',hne,hnot⟩

end LocalBalance
end

-- === Section: MDScale ===
section
/- MD §§3–5. A finite permutation is a family of vertex-disjoint directed
cycles. The proof charges the log-log increments with a potential on slow
vertices. No bound on cycle lengths enters the argument. -/
namespace UpwardOrder.MD
open Finset
open scoped Classical
noncomputable section

abbrev L (x : ℕ) := Abc.L x
def height (x : ℕ) := Real.log (L x)
def fall (x y : ℕ) : ℝ := max 0 (height x - height y)
def fast (x y : ℕ) : Prop := 1008 * L x < 1000 * L y
def price (x y : ℕ) : ℝ := 3 + 340 * fall x y

private theorem Lpos {x : ℕ} (hx : 1 < x) : 0 < L x :=
  Real.log_pos (by exact_mod_cast hx)

private theorem Lpow (x k : ℕ) : L (x ^ k) = k * L x := by
  simp only [L, Abc.L, Nat.cast_pow, Real.log_pow]

theorem step_height {x y : ℕ} {r : ℝ} (hx : 1 < x) (hy : 1 < y) (hr : 0 < r)
    (h : r * L x ≤ L y) : 1 - 1 / r ≤ height y - height x := by
  have hp := Lpos hx
  have hq := Lpos hy
  have h1 : L x / L y ≤ 1 / r := by
    rw [div_le_div_iff₀ hq hr]
    linarith
  have h2 := Real.log_le_sub_one_of_pos (div_pos hp hq)
  rw [Real.log_div hp.ne' hq.ne'] at h2
  unfold height
  linarith

theorem two_step {x y z : ℕ} (hx : 1 < x)
    (h1 : 998 * L x ≤ 1000 * L y) (h2 : 998 * L y ≤ 1000 * L z)
    (h : fast x y ∨ fast y z) : 1005 * L x < 1000 * L z := by
  have := Lpos hx
  unfold fast at h
  rcases h with h|h <;> linarith

theorem price_pos (x y : ℕ) : 0 ≤ price x y := by
  unfold price fall
  positivity

def bonus (B : ℕ → Prop) (f : ℕ → ℕ) (x : ℕ) : ℝ :=
  if B x ∨ fast x (f x) then 0 else 169 / 100

theorem bonus_bounds (B : ℕ → Prop) (f : ℕ → ℕ) (x : ℕ) :
    0 ≤ bonus B f x ∧ bonus B f x ≤ 169 / 100 := by
  unfold bonus
  split <;> norm_num

theorem local_charge {x : ℕ} {B : ℕ → Prop} [DecidablePred B] {f : ℕ → ℕ}
    (hx : 1 < x) (hy : 1 < f x)
    (hstep : ¬ B x → ¬ fast x (f x) →
      998 * L x ≤ 1000 * L (f x) ∧ (B (f x) ∨ fast (f x) (f (f x)))) :
    1 ≤ (if B x then price x (f x) else 0) +
      (340 * height (f x) - bonus B f (f x)) - (340 * height x - bonus B f x) := by
  have hb := bonus_bounds B f x
  have hc := bonus_bounds B f (f x)
  by_cases h : B x
  · rw [ite_eq_left h, price, fall]
    linarith [le_max_right (0 : ℝ) (height x - height (f x))]
  rw [ite_eq_right h]
  by_cases ht : fast x (f x)
  · have hs := step_height hx hy (r := 1008/1000) (by norm_num)
      (by unfold fast at ht; linarith)
    linarith
  obtain ⟨h1,h2⟩ := hstep h ht
  have hs := step_height hx hy (r := 998/1000) (by norm_num) (by linarith)
  rw [bonus, ite_eq_left h2, bonus, ite_eq_right (not_or.mpr ⟨h,ht⟩)]
  linarith

theorem cyclic_charge {V : Finset ℕ} {f : ℕ → ℕ} (B : ℕ → Prop) [DecidablePred B]
    (hi : Set.InjOn f V) (hm : V.image f = V) (hx : ∀ x ∈ V, 1 < x)
    (hs : ∀ x ∈ V, ¬ B x → ¬ fast x (f x) →
        998 * L x ≤ 1000 * L (f x) ∧ (B (f x) ∨ fast (f x) (f (f x)))) :
    (V.card : ℝ) ≤ ∑ x ∈ V with B x, price x (f x) := by
  have hf (x : ℕ) (h : x ∈ V) : f x ∈ V := hm ▸ mem_image_of_mem f h
  let W (x : ℕ) := 340 * height x - bonus B f x
  have htot : (∑ x ∈ V, W (f x)) = ∑ x ∈ V, W x := by
    rw [← sum_image hi, hm]
  have hsum := sum_le_sum (s := V) (fun x h =>
    local_charge (hx x h) (hx _ (hf x h)) (hs x h))
  change (∑ _x ∈ V, (1 : ℝ)) ≤
    ∑ x ∈ V, ((if B x then price x (f x) else 0) + W (f x) - W x) at hsum
  rw [sum_sub_distrib, sum_add_distrib, htot, add_sub_cancel_right, ← sum_filter] at hsum
  simpa using hsum

theorem price_total (V : Finset ℕ) (f : ℕ → ℕ) :
    (∑ x ∈ V, price x (f x)) =
    3 * (V.card : ℝ) + 340 * ∑ x ∈ V, fall x (f x) := by
  simp only [price, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  ring

end
end UpwardOrder.MD
end

-- === Section: UpwardOrder ===
section
/-
A feasibility check for L-odd-perfect-square-source-upward-order-cap.
For each fixed order the bipartite graph has bounded degrees on both sides.
The final equivalence identifies the remaining global question.
-/
namespace UpwardOrder
open Finset
open scoped Classical
noncomputable section

def deg (p q : ℕ) := orderOf (p : ZMod q)

theorem per_source {p d : ℕ} (hp : p.Prime) (hd : 0 < d)
    (T : Finset ℕ) (ht : ∀ q ∈ T, q.Prime ∧ p < q ∧ deg p q = d) :
    T.card < d := by
  have h1 : 1 < p^d := one_lt_pow₀ hp.one_lt hd.ne'
  have hsub : T ⊆ (p^d - 1).primeFactors := by
    intro q hq
    obtain ⟨hq', _, he⟩ := ht q hq
    refine Nat.mem_primeFactors.mpr ⟨hq', ?_, by omega⟩
    have hpow : (p : ZMod q)^d = 1 := he ▸ pow_orderOf_eq_one (p : ZMod q)
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h1.le, Nat.cast_pow, Nat.cast_one,
      hpow, sub_self]
  have hdiv : T.prod id ∣ p^d - 1 :=
    (Finset.prod_dvd_prod_of_subset _ _ id hsub).trans (Nat.prod_primeFactors_dvd _)
  have hlt : p ^ T.card ≤ p^d - 1 :=
    (Finset.pow_card_le_prod T id p fun q hq => (ht q hq).2.1.le).trans
      (Nat.le_of_dvd (by omega) hdiv)
  exact lt_of_not_ge fun h => (Nat.not_le.mpr (Nat.sub_lt (by omega : 0 < p^d)
    (by decide : 0 < 1))) ((Nat.pow_le_pow_right hp.pos h).trans hlt)

theorem per_target {q d : ℕ} (hq : q.Prime) (hd : 0 < d)
    (T : Finset ℕ) (ht : ∀ p ∈ T, p < q ∧ deg p q = d) :
    T.card ≤ d := by
  let : Fact q.Prime := ⟨hq⟩
  refine le_trans ?_ ((Polynomial.nthRoots d (1 : ZMod q)).toFinset_card_le.trans
    (Polynomial.card_nthRoots _ _))
  refine card_le_card_of_injOn (fun p : ℕ => (p : ZMod q)) ?_ ?_
  · intro p hp
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_nthRoots hd).mpr
      ((ht p hp).2 ▸ pow_orderOf_eq_one (p : ZMod q)))
  · intro p hp r hr h
    have hv := congrArg ZMod.val h
    simpa only [ZMod.val_natCast_of_lt (ht p hp).1, ZMod.val_natCast_of_lt (ht r hr).1] using hv

def incoming (n q : ℕ) := n.primeFactors.filter fun p =>
  p ≠ q ∧ q ∣ (p ^ n.factorization p).divisors.sum id

def edge (D n p q : ℕ) : Prop :=
  p ∈ incoming n q ∧ 0 < deg p q ∧ deg p q ≤ D ∧
    1 < deg p q ∧ Even (n.factorization p) ∧ p < q

def targets (D n : ℕ) := n.primeFactors.filter fun q => ∃ p, edge D n p q

def sources (D n : ℕ) := n.primeFactors.filter fun p =>
  ∃ q ∈ n.primeFactors, edge D n p q

def cost (D : ℕ) := ∑ d ∈ Icc 2 D, d

theorem targets_le (D n : ℕ) :
    (targets D n).card ≤ (sources D n).card * cost D := by
  let T := fun p d => n.primeFactors.filter fun q => p < q ∧ deg p q = d
  refine le_trans (card_le_card ?_) (card_biUnion_le_card_mul (sources D n)
    (fun p => (Icc 2 D).biUnion (T p)) (cost D) ?_)
  · intro q hq
    obtain ⟨hqn,p,h⟩ := mem_filter.mp hq
    have hp := (mem_filter.mp h.1).1
    have ⟨_,_,hd,h2,_,hlt⟩ := h
    exact mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨hp,q,hqn,h⟩,
      mem_biUnion.mpr ⟨deg p q,mem_Icc.mpr ⟨h2,hd⟩,mem_filter.mpr ⟨hqn,hlt,rfl⟩⟩⟩
  · intro p hp
    refine card_biUnion_le.trans (sum_le_sum fun d hd => ?_)
    exact (per_source (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)
      (by have := (mem_Icc.mp hd).1; omega) (T p d) fun q hq =>
        ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1,(mem_filter.mp hq).2⟩).le

theorem sources_le (D n : ℕ) :
    (sources D n).card ≤ (targets D n).card * cost D := by
  let T := fun q d => n.primeFactors.filter fun p => p < q ∧ deg p q = d
  refine le_trans (card_le_card ?_) (card_biUnion_le_card_mul (targets D n)
    (fun q => (Icc 2 D).biUnion (T q)) (cost D) ?_)
  · intro p hp
    obtain ⟨hpn,q,hqn,h⟩ := mem_filter.mp hp
    have ⟨_,_,hd,h2,_,hlt⟩ := h
    exact mem_biUnion.mpr ⟨q, mem_filter.mpr ⟨hqn,p,h⟩,
      mem_biUnion.mpr ⟨deg p q,mem_Icc.mpr ⟨h2,hd⟩,mem_filter.mpr ⟨hpn,hlt,rfl⟩⟩⟩
  · intro q hq
    refine card_biUnion_le.trans (sum_le_sum fun d hd => ?_)
    exact per_target (Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1)
      (by have := (mem_Icc.mp hd).1; omega) (T q d) fun p hp => (mem_filter.mp hp).2

def uniform (f : ℕ → ℕ → Finset ℕ) :=
  ∀ D : ℕ, ∃ A : ℕ, ∀ n : ℕ, Odd n → n.Perfect → (f D n).card ≤ A

theorem target_iff_source : uniform targets ↔ uniform sources := by
  constructor
  · intro h D
    obtain ⟨A,hA⟩ := h D
    exact ⟨A * cost D, fun n ho hn => (sources_le D n).trans
      (Nat.mul_le_mul_right _ (hA n ho hn))⟩
  · intro h D
    obtain ⟨A,hA⟩ := h D
    exact ⟨A * cost D, fun n ho hn => (targets_le D n).trans
      (Nat.mul_le_mul_right _ (hA n ho hn))⟩

/-- The platform statement appears verbatim on the left of the equivalence. -/
theorem task_iff_source : (by
  classical
  exact
    let sigma := fun m : ℕ => m.divisors.sum id
    let incoming := fun (n q : ℕ) => n.primeFactors.filter fun p =>
      p ≠ q ∧ q ∣ sigma (p ^ n.factorization p)
    let degree := fun (p q : ℕ) => orderOf (p : ZMod q)
    let targets := fun (D n : ℕ) (choose : ℕ → ℕ → Prop) =>
      n.primeFactors.filter fun q => ∃ p ∈ incoming n q,
        0 < degree p q ∧ degree p q ≤ D ∧ choose p q
    ∀ D : ℕ, ∃ A : ℕ, ∀ n : ℕ, Odd n → n.Perfect →
      (targets D n (fun p q => 1 < degree p q ∧ Even (n.factorization p) ∧ p < q)).card ≤ A) ↔ uniform sources := by
  rw [← target_iff_source]
  dsimp only [uniform, targets, edge, incoming, deg]
  refine forall_congr' fun D => exists_congr fun A => forall_congr' fun n => ?_
  refine imp_congr_right fun _ => imp_congr_right fun _ => ?_
  apply iff_of_eq
  congr 2
  ext q
  simp only [mem_filter]

end
end UpwardOrder
end

-- === Section: OrderBalance ===
section
/-
Valuation constraints for the short upward edges in an odd perfect number.
The degree and divisibility lemmas do not assume perfection.
-/

namespace UpwardOrder
open Finset
open scoped Classical
noncomputable section

variable {D n p q r : ℕ}

theorem edge_lengths (e : edge D n p q) (hq : q.Prime) :
    deg p q ∣ n.factorization p + 1 ∧ deg p q ∣ q - 1 ∧ Odd (deg p q) := by
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨h, _, _, _, he, hlt⟩ := e
  obtain ⟨hp, _, hd⟩ := mem_filter.mp h
  have pp := Nat.prime_of_mem_primeFactors hp
  have hpow : q ∣ p^(n.factorization p+1) - 1 := by
    rw [Nat.sum_divisors_prime_pow pp] at hd
    simp only [id_eq] at hd
    rw [← geom_sum_mul_of_one_le pp.one_lt.le]
    exact dvd_mul_of_dvd_left hd _
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ pp.pos),
    Nat.cast_pow, Nat.cast_one, sub_eq_zero] at hpow
  have hne : (p : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt pp.pos hlt
  have hl : deg p q ∣ n.factorization p + 1 := orderOf_dvd_of_pow_eq_one hpow
  exact ⟨hl, orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hne),
    (show Odd (n.factorization p + 1) by
      rw [Nat.even_iff] at he
      rw [Nat.odd_iff]
      omega).of_dvd_nat hl⟩

theorem targets_empty (hD : D ≤ 2) (n : ℕ) : targets D n = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro q h
  obtain ⟨hq, p, e⟩ := mem_filter.mp h
  have hodd := (edge_lengths e (Nat.prime_of_mem_primeFactors hq)).2.2
  rw [Nat.odd_iff] at hodd
  obtain ⟨_, _, hle, hgt, _⟩ := e
  omega

theorem edge_three (e : edge D n p q) (hq : q.Prime) (hD : D ≤ 4) :
    deg p q = 3 ∧ 3 ∣ n.factorization p + 1 ∧ 3 ∣ q - 1 := by
  obtain ⟨h, h', ho⟩ := edge_lengths e hq
  rw [Nat.odd_iff] at ho
  obtain ⟨_, _, hle, hgt, _⟩ := e
  have he : deg p q = 3 := by omega
  rw [he] at h h'
  exact ⟨he, h, h'⟩

def row (n p : ℕ) := ∑ k ∈ range (n.factorization p + 1), p ^ k

theorem row_dvd_of_dvd_length (hp : p.Prime) (hr : r ∣ p - 1)
    (hl : r ∣ n.factorization p + 1) : r ∣ row n p := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hp.one_lt.le, Nat.cast_one, sub_eq_zero] at hr
  rw [← ZMod.natCast_eq_zero_iff, row, Nat.cast_sum]
  simp only [Nat.cast_pow, hr, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
  exact (ZMod.natCast_eq_zero_iff _ _).mpr hl

theorem perfect_rows (hn : n.Perfect) : ∏ p ∈ n.primeFactors, row n p = 2*n := by
  rw [← (Nat.perfect_iff_sum_divisors_eq_two_mul hn.2).mp hn, Nat.sum_divisors hn.2.ne']
  rfl

/-- A separate copy of r is counted for every row divisible by r. -/
theorem row_count (hn : n.Perfect) (hr : r.Prime) (s : Finset ℕ)
    (hs : s ⊆ n.primeFactors) (h : ∀ p ∈ s, r ∣ row n p) :
    s.card ≤ (2*n).factorization r := by
  apply (hr.pow_dvd_iff_le_factorization (mul_ne_zero (by decide) hn.2.ne')).mp
  rw [← perfect_rows hn]
  refine dvd_trans ?_ (prod_dvd_prod_of_subset _ _ (row n) hs)
  simpa only [prod_const] using prod_dvd_prod_of_dvd (fun _ => r) (row n) h

theorem odd_exponent_count (ho : Odd n) (hn : n.Perfect) :
    (n.primeFactors.filter fun p => Odd (n.factorization p)).card ≤ 1 := by
  have h2 : (2*n).factorization 2 = 1 := by
    rw [Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_self, Nat.factorization_eq_zero_of_not_dvd ho.not_two_dvd_nat]
  refine (row_count hn Nat.prime_two _ (filter_subset _ _) ?_).trans h2.le
  intro p hp
  obtain ⟨hm, he⟩ := mem_filter.mp hp
  have hop := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hm)
  rw [Nat.odd_iff] at he hop
  exact row_dvd_of_dvd_length (Nat.prime_of_mem_primeFactors hm) (by omega) (by omega)

def aligned (n r : ℕ) := n.primeFactors.filter fun p =>
  r ∣ p - 1 ∧ r ∣ n.factorization p + 1

theorem aligned_count (hn : n.Perfect) (hr : r.Prime) (hr' : 2 < r) :
    (aligned n r).card ≤ n.factorization r := by
  have h2 : (2*n).factorization r = n.factorization r := by
    rw [Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt (by decide) hr'), zero_add]
  refine (row_count hn hr _ (filter_subset _ _) ?_).trans h2.le
  intro p hp
  obtain ⟨hm, h, h'⟩ := mem_filter.mp hp
  exact row_dvd_of_dvd_length (Nat.prime_of_mem_primeFactors hm) h h'

end
end UpwardOrder
end

-- === Section: GlobalCut ===
section
/-
Tests on arbitrary coprime pieces of a perfect number, and on any set of
prime-power rows, including rows with arbitrarily large exponents.
-/
namespace LocalBalance
open Finset

theorem divisor_budget {n d : ℕ} (hn : n.Perfect) (hd : d ∣ n) :
    ArithmeticFunction.sigma 1 d ≤ 2*d := by
  rw [ArithmeticFunction.sigma_one_apply]
  obtain ⟨k,rfl⟩ := hd
  have hp := hn.2
  have hk : 0 < k := Nat.pos_of_ne_zero fun h => by simp [h] at hp
  have hsub : d.divisors.image (fun x => x*k) ⊆ (d*k).divisors := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact Nat.mem_divisors.mpr ⟨mul_dvd_mul (Nat.mem_divisors.mp hx).1 (dvd_refl k),hp.ne'⟩
  have hle := sum_le_sum_of_subset (f := fun x : ℕ => x) hsub
  rw [sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right hk h), ← sum_mul,
    (Nat.perfect_iff_sum_divisors_eq_two_mul hp).mp hn, ← mul_assoc] at hle
  exact Nat.le_of_mul_le_mul_right hle hk

def num (m : ℕ) := ArithmeticFunction.sigma 1 m / Nat.gcd (ArithmeticFunction.sigma 1 m) m
def den (m : ℕ) := m / Nat.gcd (ArithmeticFunction.sigma 1 m) m

/-- A normalized cut. For any coprime split m*x with odd sigma(m),
the unknown x must contain the reduced numerator. Its divisor sum can
be bounded using the reduced denominator alone. -/
theorem cut {m x : ℕ} (hn : (m*x).Perfect) (hcop : m.Coprime x)
    (ho : Odd (ArithmeticFunction.sigma 1 m)) :
    num m ∣ x ∧ m.Coprime (num m) ∧ ArithmeticFunction.sigma 1 (num m) ≤ 2 * den m := by
  have hm : 0 < m := Nat.pos_of_ne_zero fun h => by have := hn.2; simp [h] at this
  have hs : 0 < ArithmeticFunction.sigma 1 m := by have := Nat.odd_iff.mp ho; omega
  let g := Nat.gcd (ArithmeticFunction.sigma 1 m) m
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hm
  have he : ArithmeticFunction.sigma 1 m = g * num m :=
    (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  have hm' : m = g * den m := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
  have hsm : ArithmeticFunction.sigma 1 m ∣ m*x := by
    apply (Nat.coprime_two_right.mpr ho).dvd_of_dvd_mul_left
    have hv : ArithmeticFunction.sigma 1 (m*x) = 2*(m*x) := by
      rw [ArithmeticFunction.sigma_one_apply]
      exact (Nat.perfect_iff_sum_divisors_eq_two_mul hn.2).mp hn
    rw [← hv, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop]
    exact dvd_mul_right _ _
  have hd : num m ∣ x := by
    have hv : num m ∣ den m * x := by
      apply (Nat.mul_dvd_mul_iff_left hg).mp
      rw [← mul_assoc,← hm',← he]
      exact hsm
    exact (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left hv
  have hc := hcop.coprime_dvd_right hd
  have hbud := divisor_budget hn (Nat.mul_dvd_mul_left m hd)
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc] at hbud
  have hs' : 0 < g * num m := he ▸ hs
  refine ⟨hd,hc,Nat.le_of_mul_le_mul_left ?_ hs'⟩
  calc
    _ = ArithmeticFunction.sigma 1 m * ArithmeticFunction.sigma 1 (num m) := by rw [← he]
    _ ≤ 2*(m*num m) := hbud
    _ = 2*((g*den m)*num m) := congrArg (fun z => 2*(z*num m)) hm'
    _ = _ := by ring

/-- If a set of short geometric sums is forced, any odd divisor of
their product must itself have abundancy at most two. -/
theorem row_cut {n F : ℕ} (hn : n.Perfect) (hF : Odd F) (s : Finset ℕ) (d : ℕ → ℕ)
    (hs : ∀ p ∈ s, p ∈ n.primeFactors ∧ d p ∣ n.factorization p + 1)
    (hf : F ∣ ∏ p ∈ s, ∑ i ∈ range (d p), p^i) : ArithmeticFunction.sigma 1 F ≤ 2*F := by
  apply divisor_budget hn
  apply (Nat.coprime_two_right.mpr hF).dvd_of_dvd_mul_left
  rw [← UpwardOrder.perfect_rows hn]
  refine hf.trans (dvd_trans ?_ (prod_dvd_prod_of_subset s n.primeFactors
    (UpwardOrder.row n) (fun p hp => (hs p hp).1)))
  refine prod_dvd_prod_of_dvd _ _ fun p hp => ?_
  obtain ⟨hm,hd⟩ := hs p hp
  have h1 := (Nat.prime_of_mem_primeFactors hm).one_lt
  apply Nat.dvd_of_mul_dvd_mul_right (Nat.sub_pos_of_lt h1)
  rw [UpwardOrder.row, geom_sum_mul_of_one_le h1.le, geom_sum_mul_of_one_le h1.le]
  exact Nat.pow_sub_one_dvd_pow_sub_one p hd

end LocalBalance
end

-- === Section: ClosureCertificate ===
section
/-
A finite obstruction for the stress test in test_balance.py. No primality
oracle is required. The row hypotheses are membership in primeFactors and
divisibility of lengths, not predetermined exact exponents.
-/
namespace LocalBalance
open Finset

def compatible : List ℕ → Bool
  | [] => true
  | p :: tail => decide (1 < p) && decide (p.Coprime tail.prod) && compatible tail

theorem compatible_bound (l : List ℕ) (h : compatible l = true) :
    (l.map (fun p => p+1)).prod ≤ ArithmeticFunction.sigma 1 l.prod := by
  induction l with
  | nil => simp
  | cons p t ih =>
    simp only [compatible, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hp,hc⟩,ht⟩ := h
    have hsub : ({p,1} : Finset ℕ) ⊆ p.divisors := by
      have hn : p ≠ 0 := by omega
      intro x hx
      rcases mem_insert.mp hx with rfl|hh
      · exact Nat.mem_divisors_self _ hn
      · rw [mem_singleton.mp hh]
        exact Nat.one_mem_divisors.mpr hn
    have h1 : p+1 ≤ ArithmeticFunction.sigma 1 p := by
      rw [ArithmeticFunction.sigma_one_apply]
      have ht' := sum_le_sum_of_subset (f := id) hsub
      simpa [hp.ne'] using ht'
    rw [List.map_cons, List.prod_cons, List.prod_cons,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc]
    exact Nat.mul_le_mul h1 (ih ht)

def forced : List ℕ :=
  [7, 11, 13, 19, 31, 37, 41, 43, 61, 67, 71, 73, 79, 97, 101, 103, 109,
   127, 131, 139, 151, 157, 163, 181, 191, 193, 199, 211, 223, 229, 241,
   251, 271, 277, 283, 307, 311, 313, 331, 337, 349, 367, 379, 397, 409,
   421, 431, 433, 439]

def fifth : List ℕ :=
  [249561007, 2037757, 1424443, 25882657, 49189183, 52613263, 86927653,
   104519953, 305463007, 404955253]

def third : List ℕ :=
  [17608438073, 79234499, 2471408243, 3454836797, 1952736017, 13039157273,
   25103960153, 52736220923, 68374457, 106209023, 256758809, 327674519,
   465441149, 533623427, 932781539, 2189750333, 3335906507, 3718182023,
   5277873677, 5574113723]

def witnesses := third ++ fifth
def len (p : ℕ) := if p ∈ fifth then 5 else 3

def block (p : ℕ) := if p ∈ fifth then 1+p+p^2+p^3+p^4 else 1+p+p^2

theorem block_eq (p : ℕ) : (∑ i ∈ range (len p), p^i) = block p := by
  by_cases hp : p ∈ fifth <;> simp [len, block, hp, sum_range_succ]

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

theorem forced_abundant : 2*forced.prod < ArithmeticFunction.sigma 1 forced.prod := by
  refine lt_of_lt_of_le ?_ (compatible_bound forced (by decide +kernel))
  decide +kernel

theorem forced_divides : forced.prod ∣ ∏ p ∈ witnesses.toFinset, ∑ i ∈ range (len p), p^i := by
  simp only [block_eq]
  rw [List.prod_toFinset block (show witnesses.Nodup by decide +kernel)]
  apply Nat.dvd_of_mod_eq_zero
  decide +kernel

/-- Only 30 of the 500 prime-power rows are needed to rule out all extensions.
This certificate also covers arbitrary multiples of the specified lengths. -/
theorem exclude_witnesses {n : ℕ} (hn : n.Perfect)
    (hs : ∀ p ∈ witnesses, p ∈ n.primeFactors ∧ len p ∣ n.factorization p + 1) : False := by
  have ho : Odd forced.prod := Nat.odd_iff.mpr (by decide +kernel)
  have hb := row_cut hn ho witnesses.toFinset len
    (fun p hp => hs p (List.mem_toFinset.mp hp)) forced_divides
  exact (Nat.not_lt_of_ge hb) forced_abundant

end LocalBalance
end

-- === Section: MDArithmetic ===
section
/- The cyclotomic label on each ordinary edge, including order one.
All arithmetic in this module is unconditional. -/
namespace UpwardOrder.MD
open Finset Polynomial
open scoped Classical
noncomputable section

def idx (x y : ℕ) := if deg x y = 1 then y else deg x y
def cubic (x : ℕ) := x^2 + x + 1

private theorem phi_three (x : ℕ) : CyclotomicFactorKit.cyclotomicNat 3 x = cubic x := by
  rw [CyclotomicFactorKit.cyclotomicNat_three]; rfl

theorem totient_four {d : ℕ} (hd : 5 ≤ d) (ho : Odd d) : 4 ≤ d.totient := by
  have hc : d.Coprime 2 := (Nat.coprime_two_left.mpr ho).symm
  have ha : d.Coprime (d - 1) :=
    (Nat.coprime_self_sub_left (show 1 ≤ d by omega)).mpr (Nat.coprime_one_left d) |>.symm
  have ht : (3 : ℕ) ≤ d.totient := by
    rw [Nat.totient_eq_card_coprime]
    have sub : {1, 2, d-1} ⊆ (range d).filter (fun i => d.Coprime i) := by
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rw [mem_filter, mem_range]
      rcases hi with rfl | rfl | rfl
      · exact ⟨by omega, Nat.coprime_one_right _⟩
      · exact ⟨by omega, hc⟩
      · exact ⟨by omega, ha⟩
    have hh := card_le_card sub
    rw [card_insert_of_notMem (by simp; omega), card_insert_of_notMem (by simp; omega),
      card_singleton] at hh
    exact hh
  have he := Nat.totient_even (show 2 < d by omega)
  rw [Nat.even_iff] at he
  omega

theorem phi_big {d x : ℕ} (hd : 5 ≤ d) (ho : Odd d) (hx : 16 ≤ x) :
    x ^ 3 < CyclotomicFactorKit.cyclotomicNat d x := by
  have h1 := sub_one_pow_totient_lt_natAbs_cyclotomic_eval
    (n := d) (q := x) (by omega) (by omega)
  have h2 : (x-1)^4 ≤ (x-1)^d.totient :=
    Nat.pow_le_pow_right (by omega) (totient_four hd ho)
  have h3 : x^3 ≤ (x-1)^4 := by
    have h : x ^ 4 ≤ (2 * (x-1))^4 := Nat.pow_le_pow_left (by omega) _
    rw [mul_pow, pow_succ x] at h
    have k := Nat.mul_le_mul_left (x^3) hx
    norm_num at h
    omega
  exact lt_of_le_of_lt (h3.trans h2) h1

theorem phi_sq {d x : ℕ} (hd : 1 < d) (ho : Odd d) (hx : 16 ≤ x) :
    x ^ 2 < CyclotomicFactorKit.cyclotomicNat d x := by
  by_cases d3 : d = 3
  · rw [d3,phi_three,cubic]
    omega
  rw [Nat.odd_iff] at ho
  exact lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 3))
    (phi_big (by omega) (Nat.odd_iff.mpr ho) hx)

theorem ordered_edge {n x y : ℕ} (hin : x ∈ incoming n y) (hy : y.Prime)
    (he : Even (n.factorization x)) :
    1 < idx x y ∧ Odd (idx x y) ∧ idx x y ∣ n.factorization x + 1 ∧
    y ∣ CyclotomicFactorKit.cyclotomicNat (idx x y) x ∧
    CyclotomicFactorKit.cyclotomicNat (idx x y) x ∣ row n x := by
  let : Fact y.Prime := ⟨hy⟩
  obtain ⟨hxm, _, hr⟩ := mem_filter.mp hin
  have hx := Nat.prime_of_mem_primeFactors hxm
  rw [Nat.sum_divisors_prime_pow hx] at hr
  simp only [id_eq] at hr
  have cp : (x : ZMod y)^(n.factorization x + 1) = 1 := by
    have dv : y ∣ x^(n.factorization x + 1) - 1 := by
      rw [← geom_sum_mul_of_one_le hx.one_lt.le]
      exact dvd_mul_of_dvd_left hr _
    rwa [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ hx.pos),
      Nat.cast_pow, Nat.cast_one, sub_eq_zero] at dv
  have dg : deg x y ∣ n.factorization x + 1 := orderOf_dvd_of_pow_eq_one cp
  have caseone (h : deg x y = 1) : (x : ZMod y) = 1 := orderOf_eq_one_iff.mp h
  have hidx : 1 < idx x y ∧ idx x y ∣ n.factorization x + 1 := by
    unfold idx
    split
    next hi =>
      refine ⟨hy.one_lt, ?_⟩
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sum] at hr
      simp only [Nat.cast_pow, caseone hi, one_pow, sum_const, card_range, nsmul_eq_mul,
        mul_one] at hr
      exact (ZMod.natCast_eq_zero_iff _ _).mp hr
    next hi =>
      have := Nat.pos_of_dvd_of_pos dg (by omega)
      exact ⟨by omega, dg⟩
  have oddlen : Odd (n.factorization x + 1) := by
    rw [Nat.even_iff] at he
    rw [Nat.odd_iff]
    omega
  refine ⟨hidx.1,oddlen.of_dvd_nat hidx.2,hidx.2,?_,?_⟩
  · have rt : (cyclotomic (idx x y) (ZMod y)).eval (x : ZMod y) = 0 := by
      unfold idx
      split
      next hi => simp [cyclotomic_prime, eval_finsetSum, caseone hi]
      next hi =>
        exact IsPrimitiveRoot.isRoot_cyclotomic (Nat.pos_of_dvd_of_pos dg (by omega))
          (IsPrimitiveRoot.orderOf (x : ZMod y))
    have cast := cyclotomic.eval_apply (x : ℤ) (idx x y) (Int.castRingHom (ZMod y))
    simp only [map_natCast, Int.coe_castRingHom] at cast
    rw [cast, ZMod.intCast_zmod_eq_zero_iff_dvd] at rt
    exact Int.natAbs_dvd_natAbs.mpr rt
  · have dv := (map_dvd (evalRingHom (x : ℤ))
      (cyclotomic_dvd_geom_sum_of_dvd ℤ hidx.2 (by omega)))
    simp only [coe_evalRingHom, eval_finsetSum, eval_pow, eval_X] at dv
    have eq : (∑ i ∈ range (n.factorization x + 1), (x : ℤ)^i) = (row n x : ℤ) := by
      simp [row]
    rw [eq] at dv
    exact Int.natAbs_dvd_natAbs.mpr dv

end
end UpwardOrder.MD
end

-- === Section: AbcCyclotomic ===
section
namespace UpwardOrder.Abc
open OAI.NumberTheory.ABC.Effective UniqueFactorizationMonoid Polynomial
noncomputable section

theorem divisor_loss (abc : EffectiveAbc) {x d F : ℕ} (hx : 1 < x) (hd : 0 < d)
    (hf : F ∣ CyclotomicFactorKit.cyclotomicNat d x) {δ : ℝ} (hδ : 0 < δ) :
    L F - L (radical F) ≤ L (cutoff δ) + (1 + d*δ)*L x := by
  obtain ⟨m,hm⟩ := hf.trans (CyclotomicFactorKit.cyclotomicNat_dvd_pow_sub_one hd dvd_rfl hx.le)
  have h1 := one_lt_pow₀ hx hd.ne'
  exact power_loss abc hx hd (m := m) (by omega) hδ

theorem phi_lower {x d : ℕ} (hx : 1 < x) (hd : 1 < d) :
    (d.totient : ℝ) * (L x - L 2) ≤ L (CyclotomicFactorKit.cyclotomicNat d x) := by
  have h := sub_one_pow_totient_lt_natAbs_cyclotomic_eval hd hx.ne'
  have hp : 0 < x-1 := by omega
  have ht := lmono (pow_pos hp d.totient) h.le
  rw [lpow] at ht
  have hl := lmono (by omega : 0 < x) (by omega : x ≤ 2*(x-1))
  rw [lmul (by decide) hp] at hl
  exact le_trans (mul_le_mul_of_nonneg_left (by linarith : L x - L 2 ≤ L (x-1))
    (by positivity)) ht

theorem log_cyclotomic (abc : EffectiveAbc) {x d : ℕ} (hx : 1 < x) (hd : 1 < d)
    {ε : ℝ} (he : 0 < ε) :
    ((d.totient : ℝ) - 1 - ε)*L x ≤
      L (radical (CyclotomicFactorKit.cyclotomicNat d x)) + L (cutoff (ε/d)) + d.totient * L 2 := by
  have hdp : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hs := divisor_loss abc hx (by omega : 0 < d) dvd_rfl (div_pos he hdp)
  rw [mul_div_cancel₀ _ hdp.ne'] at hs
  linarith [phi_lower hx hd]

theorem cyclotomic_radical (abc : EffectiveAbc) {x d : ℕ} (hx : 1 < x) (hd : 1 < d)
    {ε : ℝ} (he : 0 < ε) :
    (x:ℝ) ^ ((d.totient:ℝ) - 1 - ε) ≤
      ((radical (CyclotomicFactorKit.cyclotomicNat d x) : ℕ) : ℝ) * cutoff (ε/d) * (2:ℝ)^d.totient := by
  have ht : 0 < cutoff (ε/d) := pow_pos (by decide : 0 < 3) _
  have hr : (0 : ℝ) < (radical (CyclotomicFactorKit.cyclotomicNat d x) : ℕ) :=
    by exact_mod_cast Nat.radical_pos (CyclotomicFactorKit.cyclotomicNat d x)
  have hxp : (0:ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_rpow hxp, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow]
  simpa only [L,Nat.cast_ofNat] using log_cyclotomic abc hx hd he

theorem cubic_radical (abc : EffectiveAbc) {x : ℕ} (hx : 1 < x)
    {ε : ℝ} (he : 0 < ε) :
    (x:ℝ) ^ (1-ε) ≤ ((radical (MD.cubic x) : ℕ) : ℝ) * cutoff (ε/3) * 4 := by
  have h := cyclotomic_radical abc hx (by decide : 1 < 3) he
  rw [MD.phi_three, show Nat.totient 3 = 2 by decide] at h
  norm_num at h
  exact h

theorem fifth_radical (abc : EffectiveAbc) {x : ℕ} (hx : 1 < x)
    {ε : ℝ} (he : 0 < ε) :
    (x:ℝ) ^ (3-ε) ≤ ((radical (CyclotomicFactorKit.cyclotomicNat 5 x) : ℕ) : ℝ) * cutoff (ε/5) * 16 := by
  have h := cyclotomic_radical abc hx (by decide : 1 < 5) he
  rw [show Nat.totient 5 = 4 by decide] at h
  norm_num at h
  exact h

end
end UpwardOrder.Abc
end

-- === Section: MDStep ===
section
/- The exact analytic assumptions used by MD, and their local consequences.
The empty prime set requires no analytic input. -/
namespace UpwardOrder.MD
open Finset
open scoped Classical
noncomputable section

def part (S : Finset ℕ) (m : ℕ) := ∏ p ∈ S, p ^ m.factorization p
def residual (S : Finset ℕ) (x y : ℕ) : ℕ :=
  let u := CyclotomicFactorKit.cyclotomicNat (idx x y) x / y
  u / part S u
def heavy (S : Finset ℕ) (x y : ℕ) : Prop :=
  ¬ fast x y ∧ L x < 1000 * L (residual S x y)

/-- Constant-free form of the upper estimate for S-parts, for large x. -/
def Single (S : Finset ℕ) (X : ℕ) : Prop :=
  ∀ x : ℕ, x.Prime → X ≤ x → ∀ d : ℕ, 1 < d → Odd d →
    1000 * L (part S (CyclotomicFactorKit.cyclotomicNat d x)) ≤ 1001 * L x

/-- The exclusion of simultaneous approximations, MD (4), above a threshold. -/
def Separate (S : Finset ℕ) (X : ℕ) : Prop :=
  ∀ x y : ℕ, x.Prime → y.Prime → X ≤ x → y ∣ cubic x →
    99 * L x ≤ 100 * L y → 100 * L y ≤ 101 * L x →
    99 * L x ≤ 100 * L (part S (cubic x)) →
    99 * L y ≤ 100 * L (part S (cubic y)) → False

theorem empty_inputs : Single ∅ 16 ∧ Separate ∅ 16 := by
  constructor
  · intro x hx _ _ _ _
    simp only [part, prod_empty]
    have : L 1 = 0 := by simp [L, Abc.L]
    linarith [Lpos hx.one_lt]
  · intro x _ hx _ _ _ _ _ ha _
    simp only [part, prod_empty] at ha
    have : L 1 = 0 := by simp [L, Abc.L]
    linarith [Lpos hx.one_lt]

theorem part_dvd (S : Finset ℕ) {m : ℕ} (hm : 0 < m) : part S m ∣ m := by
  have eq : part S m = ∏ p ∈ S ∩ m.primeFactors, p ^ m.factorization p := by
    refine (prod_subset inter_subset_left ?_).symm
    intro p hp hn
    have h : p ∉ m.primeFactors := fun h => hn (mem_inter.mpr ⟨hp,h⟩)
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at h
    rw [h,pow_zero]
  rw [eq]
  exact dvd_trans (prod_dvd_prod_of_subset _ _ (fun p => p ^ m.factorization p)
    inter_subset_right) (dvd_of_eq (Nat.prod_primeFactors_pow_factorization hm.ne').symm)

theorem part_mono (S : Finset ℕ) {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (hd : m ∣ k) :
    part S m ≤ part S k := by
  have hs := (Nat.factorization_le_iff_dvd hm.ne' hk.ne').mpr hd
  refine Nat.le_of_dvd (Nat.pos_of_dvd_of_pos (part_dvd S hk) hk) ?_
  exact prod_dvd_prod_of_dvd _ _ fun p _ => pow_dvd_pow p (hs p)

theorem row_split (S : Finset ℕ) {x y : ℕ} (hy : 0 < y)
    (hp : 0 < CyclotomicFactorKit.cyclotomicNat (idx x y) x)
    (hd : y ∣ CyclotomicFactorKit.cyclotomicNat (idx x y) x) :
    L (CyclotomicFactorKit.cyclotomicNat (idx x y) x) ≤
      L y + L (part S (CyclotomicFactorKit.cyclotomicNat (idx x y) x)) + L (residual S x y) := by
  let m := CyclotomicFactorKit.cyclotomicNat (idx x y) x
  let u := m / y
  have he : y * u = m := Nat.mul_div_cancel' hd
  have hu : 0 < u := Nat.div_pos (Nat.le_of_dvd hp hd) hy
  have hv := part_dvd S hu
  have pos := Nat.pos_of_dvd_of_pos hv hu
  have hr : 0 < residual S x y := Nat.div_pos (Nat.le_of_dvd hu hv) pos
  have hs : part S u * residual S x y = u := Nat.mul_div_cancel' hv
  have hL := Abc.lmono pos (part_mono S hu hp (show u ∣ m by exact ⟨y, he.symm.trans (mul_comm _ _)⟩))
  have h1 := Abc.lmul hy hu
  have h2 := Abc.lmul pos hr
  rw [he] at h1
  rw [hs] at h2
  change L m ≤ L y + L (part S m) + L (residual S x y)
  change L (part S u) ≤ L (part S m) at hL
  linarith

def Slow (S : Finset ℕ) (x y : ℕ) : Prop :=
  ¬ fast x y ∧ 1000 * L (residual S x y) ≤ L x

theorem slow_arithmetic {S : Finset ℕ} {X n x y : ℕ} (sing : Single S X) (hX : 16 ≤ X)
    (hx : X ≤ x) (hin : x ∈ incoming n y) (hy : y.Prime) (he : Even (n.factorization x))
    (hs : Slow S x y) :
    y ∣ cubic x ∧ 998 * L x ≤ 1000 * L y ∧ 1000 * L y ≤ 1008 * L x ∧
    991 * L x ≤ 1000 * L (part S (cubic x)) := by
  have pp := Nat.prime_of_mem_primeFactors (mem_filter.mp hin).1
  obtain ⟨hd,ho,_,hdv,_⟩ := ordered_edge hin hy he
  have h2 := phi_sq hd ho (hX.trans hx)
  have h3 : 0 < x ^ 2 := pow_pos pp.pos _
  have hsplit := row_split S hy.pos (h3.trans h2) hdv
  have hlo := Abc.lmono h3 h2.le
  rw [Abc.lpow] at hlo
  norm_num at hlo
  have hup := sing x pp hx _ hd ho
  obtain ⟨hf,hsmall⟩ := hs
  have hslow : 1000 * L y ≤ 1008 * L x := le_of_not_gt hf
  have hl := Lpos pp.one_lt
  have eq : idx x y = 3 := by
    by_contra h
    have d5 : 5 ≤ idx x y := by rw [Nat.odd_iff] at ho; omega
    have ht := Abc.lmono (pow_pos pp.pos 3) (phi_big d5 ho (hX.trans hx)).le
    rw [Abc.lpow] at ht
    norm_num at ht
    linarith
  have bot : 998 * L x ≤ 1000 * L y := by linarith
  rw [eq, phi_three] at hdv hsplit hlo
  exact ⟨hdv,bot,hslow,by linarith⟩

theorem no_adjacent {S : Finset ℕ} {X n x y z : ℕ} (sing : Single S X) (sep : Separate S X)
    (hX : 16 ≤ X) (hx : X ≤ x) (hy : X ≤ y)
    (hxy : x ∈ incoming n y) (hyz : y ∈ incoming n z) (hz : z.Prime)
    (hex : Even (n.factorization x)) (hey : Even (n.factorization y))
    (hs : Slow S x y) (ht : Slow S y z) : False := by
  have px := Nat.prime_of_mem_primeFactors (mem_filter.mp hxy).1
  have py := Nat.prime_of_mem_primeFactors (mem_filter.mp hyz).1
  obtain ⟨hd,h1,h2,h3⟩ := slow_arithmetic sing hX hx hxy py hex hs
  have h4 := (slow_arithmetic sing hX hy hyz hz hey ht).2.2.2
  have := Lpos px.one_lt
  have := Lpos py.one_lt
  exact sep x y px py hx hd (by linarith) (by linarith) (by linarith) (by linarith)

end
end UpwardOrder.MD
end

-- === Section: MDPacking ===
section
/- MD (2) for an attained maximum. Unused vertices are outside V. -/
namespace UpwardOrder.MD
open Finset
open scoped Classical
noncomputable section

structure Packing (n : ℕ) (V : Finset ℕ) (f : ℕ → ℕ) : Prop where
  inj : Set.InjOn f V
  image : V.image f = V
  arc : ∀ x ∈ V, x ∈ incoming n (f x)

variable {V : Finset ℕ} {f : ℕ → ℕ} {n D X : ℕ} {S : Finset ℕ}

theorem Packing.next (P : Packing n V f) {x : ℕ} (hx : x ∈ V) : f x ∈ V :=
  P.image ▸ mem_image_of_mem f hx

theorem Packing.sub (P : Packing n V f) : V ⊆ n.primeFactors :=
  fun x hx => (mem_filter.mp (P.arc x hx)).1

theorem Packing.prime (P : Packing n V f) {x : ℕ} (hx : x ∈ V) : x.Prime :=
  Nat.prime_of_mem_primeFactors (P.sub hx)

def marks (n D : ℕ) (V : Finset ℕ) (f : ℕ → ℕ) :=
  V.filter fun x => edge D n x (f x)

def scores (n D : ℕ) : Set ℕ :=
  {m | ∃ V f, Packing n V f ∧ (marks n D V f).card = m}

def maxMarks (n D : ℕ) : ℕ := sSup (scores n D)

theorem scores_bounded (n D : ℕ) : BddAbove (scores n D) := by
  refine ⟨n.primeFactors.card, ?_⟩
  rintro _ ⟨W,g,P,rfl⟩
  exact card_le_card (Subset.trans (filter_subset _ _) P.sub)

theorem score_le (P : Packing n V f) (D : ℕ) : (marks n D V f).card ≤ maxMarks n D :=
  le_csSup (scores_bounded n D) (show _ ∈ scores n D from ⟨V,f,P,rfl⟩)

theorem attained (n D : ℕ) :
    ∃ V f, Packing n V f ∧ (marks n D V f).card = maxMarks n D := by
  have hne : (scores n D).Nonempty := by
    exact ⟨0, ∅, id, ⟨by simp,by simp,by simp⟩,by simp [marks]⟩
  exact Nat.sSup_mem hne (scores_bounded n D)

theorem md_le_targets (n D : ℕ) : maxMarks n D ≤ (targets D n).card := by
  obtain ⟨V,f,P,he⟩ := attained n D
  rw [← he, ← card_image_iff.mpr (P.inj.mono (show ↑(marks n D V f) ⊆ (V : Set ℕ)
    from fun _ h => (mem_filter.mp h).1))]
  apply card_le_card
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  obtain ⟨h,h'⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨P.sub (P.next h),x,h'⟩

def flagged (n : ℕ) (S : Finset ℕ) (f : ℕ → ℕ) (x : ℕ) : Prop :=
  Odd (n.factorization x) ∨ heavy S x (f x)

def largeRows (n : ℕ) (S V : Finset ℕ) (f : ℕ → ℕ) :=
  V.filter fun x => Even (n.factorization x) ∧ heavy S x (f x)

def drops (n : ℕ) (S V : Finset ℕ) (f : ℕ → ℕ) :=
  ∑ x ∈ V with flagged n S f x, fall x (f x)

def tiny (X : ℕ) : ℝ := X * price X 2

theorem tiny_charge (P : Packing n V f) (X : ℕ) :
    (∑ x ∈ V with x < X, price x (f x)) ≤ tiny X := by
  have hcard : (V.filter (· < X)).card ≤ X :=
    (card_le_card (show V.filter (· < X) ⊆ range X from
      fun _ h => mem_range.mpr (mem_filter.mp h).2)).trans (card_range _).le
  calc
    _ ≤ ∑ _x ∈ V with _x < X, price X 2 := by
      refine sum_le_sum fun x hx => ?_
      obtain ⟨hv,hlt⟩ := mem_filter.mp hx
      have h1 : height x ≤ height X :=
        Real.log_le_log (Lpos (P.prime hv).one_lt) (Abc.lmono (P.prime hv).pos hlt.le)
      have h2 : height 2 ≤ height (f x) :=
        Real.log_le_log (Lpos (by decide : 1 < 2))
          (Abc.lmono (by decide) (P.prime (P.next hv)).two_le)
      have h3 : fall x (f x) ≤ fall X 2 :=
        max_le_max le_rfl (sub_le_sub h1 h2)
      unfold price
      linarith
    _ ≤ tiny X := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard : (_ : ℝ) ≤ (X : ℝ))
        (price_pos X 2)

theorem pack_charge (P : Packing n V f)
    (hX : 16 ≤ X) (hs : Single S X) (hp : Separate S X) :
    (V.card : ℝ) ≤ tiny X + (∑ x ∈ V with flagged n S f x, price x (f x)) := by
  let B (x : ℕ) := x < X ∨ flagged n S f x
  have reduce (x : ℕ) (h : ¬ B x) (hf : ¬ fast x (f x)) :
      X ≤ x ∧ Even (n.factorization x) ∧ Slow S x (f x) := by
    simp only [B, flagged, not_or, not_lt, Nat.not_odd_iff_even] at h
    exact ⟨h.1,h.2.1,hf,le_of_not_gt (fun ht => h.2.2 ⟨hf,ht⟩)⟩
  have lift (x : ℕ) (hx : x ∈ V) (h : ¬ B x) (hf : ¬ fast x (f x)) :
      998 * L x ≤ 1000 * L (f x) ∧ (B (f x) ∨ fast (f x) (f (f x))) := by
    obtain ⟨h0,h1,h2⟩ := reduce x h hf
    have hy := P.next hx
    refine ⟨(slow_arithmetic hs hX h0 (P.arc x hx) (P.prime hy) h1 h2).2.1,?_⟩
    by_contra hbad
    obtain ⟨h3,h4,h5⟩ := reduce (f x) (not_or.mp hbad).1 (not_or.mp hbad).2
    exact no_adjacent hs hp hX h0 h3 (P.arc x hx) (P.arc _ hy)
      (P.prime (P.next hy)) h1 h4 h2 h5
  refine (cyclic_charge B P.inj P.image (fun _ h => (P.prime h).one_lt) lift).trans ?_
  refine le_trans ?_ (add_le_add (tiny_charge P X) (le_refl (∑ x ∈ V with flagged n S f x, price x (f x))))
  rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  unfold B
  by_cases a : x < X <;> by_cases b : flagged n S f x <;>
    simp [a,b,price_pos]

theorem pack_bound (ho : Odd n) (hn : n.Perfect) (P : Packing n V f)
    (hX : 16 ≤ X) (hs : Single S X) (hp : Separate S X) :
    (V.card : ℝ) ≤ tiny X + 3 + 3 * (largeRows n S V f).card + 340 * drops n S V f := by
  let A := n.primeFactors.filter (fun x => Odd (n.factorization x))
  have sub : V.filter (flagged n S f) ⊆ A ∪ largeRows n S V f := by
    intro x hx
    obtain ⟨h,hf⟩ := mem_filter.mp hx
    by_cases he : Odd (n.factorization x)
    · exact mem_union_left _ (mem_filter.mpr ⟨P.sub h,he⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨h,Nat.not_odd_iff_even.mp he,hf.resolve_left he⟩)
  have card : (V.filter (flagged n S f)).card ≤ 1 + (largeRows n S V f).card :=
    (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (odd_exponent_count ho hn) _))
  have cast : ((V.filter (flagged n S f)).card : ℝ) ≤ 1 + (largeRows n S V f).card :=
    by exact_mod_cast card
  have h := pack_charge P hX hs hp
  rw [price_total] at h
  unfold drops
  linarith

theorem md_bound (D : ℕ) (ho : Odd n) (hn : n.Perfect) (hX : 16 ≤ X)
    (hs : Single S X) (hp : Separate S X) :
    ∃ V f, Packing n V f ∧ (marks n D V f).card = maxMarks n D ∧
      (maxMarks n D : ℝ) ≤ tiny X + 3 + 3 * (largeRows n S V f).card + 340 * drops n S V f := by
  obtain ⟨V,f,P,he⟩ := attained n D
  refine ⟨V,f,P,he,?_⟩
  have hc : maxMarks n D ≤ V.card := he ▸ card_le_card (filter_subset _ _)
  exact le_trans (by exact_mod_cast hc : (maxMarks n D : ℝ) ≤ (V.card : ℝ))
    (pack_bound ho hn P hX hs hp)

theorem md_bound_empty (D : ℕ) (ho : Odd n) (hn : n.Perfect) :
    ∃ V f, Packing n V f ∧ (marks n D V f).card = maxMarks n D ∧
      (maxMarks n D : ℝ) ≤ tiny 16 + 3 + 3 * (largeRows n ∅ V f).card + 340 * drops n ∅ V f :=
  md_bound D ho hn le_rfl empty_inputs.1 empty_inputs.2

end
end UpwardOrder.MD
end

-- === Section: MDIndex ===
section
/- Removing a fixed collection of primes from a cyclotomic value.
If p divides the index, its valuation is at most one. Otherwise the
index divides p - 1. This gives unconditional cases beyond S = ∅. -/
namespace UpwardOrder.MD
open Finset Polynomial
open scoped Classical
noncomputable section
variable {x p d : ℕ}

theorem phi_dvd_iff (d x p : ℕ) :
    p ∣ CyclotomicFactorKit.cyclotomicNat d x ↔ (cyclotomic d (ZMod p)).IsRoot (x : ZMod p) := by
  have hc := cyclotomic.eval_apply (x : ℤ) d (Int.castRingHom (ZMod p))
  simp only [map_natCast,Int.coe_castRingHom] at hc
  rw [IsRoot.def,hc,ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact (Int.natAbs_dvd_natAbs (a := (p : ℤ)) (b := (cyclotomic d ℤ).eval (x : ℤ)))

theorem phi_order {d x p : ℕ} (hd : 1 < d) (hp : p.Prime)
    (h : p ∣ CyclotomicFactorKit.cyclotomicNat d x) :
    (x : ZMod p) ^ d = 1 ∧ (x : ZMod p) ≠ 0 := by
  have rt := (phi_dvd_iff d x p).mp h
  have hu := (Polynomial.dvd_iff_isRoot.mpr rt).trans
    (cyclotomic.dvd_X_pow_sub_one d (ZMod p))
  have hh := Polynomial.dvd_iff_isRoot.mp hu
  rw [IsRoot.def,eval_sub,eval_pow,eval_X,eval_one,sub_eq_zero] at hh
  let : Fact p.Prime := ⟨hp⟩
  refine ⟨hh,?_⟩
  intro hz
  rw [hz,zero_pow (by omega)] at hh
  exact zero_ne_one hh

theorem phi_order_dvd {d x p : ℕ} (hd : 1 < d) (hp : p.Prime)
    (h : p ∣ CyclotomicFactorKit.cyclotomicNat d x) (hnd : ¬p ∣ d) : d ∣ p-1 := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero (d : ZMod p) := ⟨fun he => hnd ((ZMod.natCast_eq_zero_iff _ _).mp he)⟩
  have ht := (isRoot_cyclotomic_iff.mp ((phi_dvd_iff d x p).mp h)).eq_orderOf
  have hh := (phi_order hd hp h).2
  exact ht ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hh)

theorem div_product {k : ℕ} (hkd : k ∣ d) (hlt : k < d) (hx : 1 < x) :
    (x^k - 1) * CyclotomicFactorKit.cyclotomicNat d x ∣ x^d - 1 := by
  have hv := map_dvd (evalRingHom (x : ℤ))
    (X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ
      (Nat.mem_properDivisors.mpr ⟨hkd,hlt⟩))
  simp only [coe_evalRingHom, eval_mul, eval_sub, eval_X, eval_one, eval_pow] at hv
  have ha (a : ℕ) : ((x : ℤ)^a - 1).natAbs = x^a - 1 := by
    rw [← Int.natAbs_neg, neg_sub]
    simpa using Int.natAbs_natCast_sub_natCast_of_le
      (show 1 ≤ x^a from Nat.one_le_pow a x (by omega))
  have hr := Int.natAbs_dvd_natAbs.mpr hv
  rw [Int.natAbs_mul,ha,ha] at hr
  exact hr

theorem index_val {x d p : ℕ} (hx : 1 < x) (hd : 1 < d)
    (ho : Odd d) (hp : p.Prime) (hpd : p ∣ d) :
    (CyclotomicFactorKit.cyclotomicNat d x).factorization p ≤ 1 := by
  by_cases hdv : p ∣ CyclotomicFactorKit.cyclotomicNat d x
  · let : Fact p.Prime := ⟨hp⟩
    have hp' := hp.one_lt
    have hop := ho.of_dvd_nat hpd
    obtain ⟨hxpow,_⟩ := phi_order hd hp hdv
    obtain ⟨k,hk⟩ := hpd
    rw [mul_comm] at hk
    have hk0 : 0 < k := Nat.pos_of_ne_zero (fun h => by simp [h] at hk; omega)
    have hlt : k < d := by
      rw [hk]
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hp' hk0
    have hkr : (x : ZMod p)^k = 1 := by
      rw [hk,pow_mul] at hxpow
      rwa [ZMod.pow_card] at hxpow
    have hkn : 1 < x^k := one_lt_pow₀ hx hk0.ne'
    have hs : p ∣ x^k - 1 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hkn.le, Nat.cast_pow, Nat.cast_one,
        hkr,sub_self]
    have hnot : ¬ p ∣ x^k := by
      rw [← ZMod.natCast_eq_zero_iff,Nat.cast_pow,hkr]
      exact one_ne_zero
    have hm : (x^d - 1).factorization p =
        (x^k - 1).factorization p + p.factorization p := by
      rw [hk,pow_mul]
      have h := Nat.multiplicity_pow_sub_pow hop hkn hs hnot hp.ne_zero
      simpa only [Nat.factorization_def _ hp,one_pow] using h
    rw [hp.factorization_self] at hm
    have hdiv := div_product (show k ∣ d from ⟨p,hk⟩) hlt hx
    have hφ : (CyclotomicFactorKit.cyclotomicNat d x) ≠ 0 :=
      (lt_of_le_of_lt (Nat.zero_le _) (sub_one_lt_natAbs_cyclotomic_eval hd hx.ne')).ne'
    have hk' := (Nat.sub_pos_of_lt hkn).ne'
    have hdd := (Nat.sub_pos_of_lt (one_lt_pow₀ hx (show d ≠ 0 by omega))).ne'
    have le := (Nat.factorization_le_iff_dvd (mul_ne_zero hk' hφ) hdd).mpr hdiv p
    rw [Nat.factorization_mul hk' hφ,Finsupp.add_apply,hm] at le
    omega
  · rw [Nat.factorization_eq_zero_of_not_dvd hdv]
    omega

theorem part_bound {S : Finset ℕ} (pr : ∀ p ∈ S, Nat.Prime p)
    (hx : 1 < x) (hd : 1 < d) (ho : Odd d)
    (avoid : ∀ p ∈ S, ¬ d ∣ p-1) :
    part S (CyclotomicFactorKit.cyclotomicNat d x) ≤ ∏ p ∈ S, p := by
  unfold part
  refine prod_le_prod ?_
  intro p hm
  refine (Nat.pow_le_pow_right (pr p hm).pos (j := 1) ?_).trans (pow_one p).le
  by_cases h : p ∣ CyclotomicFactorKit.cyclotomicNat d x
  · have hp := pr p hm
    exact index_val hx hd ho hp (by
      by_contra he
      exact avoid p hm (phi_order_dvd hd hp h he))
  · rw [Nat.factorization_eq_zero_of_not_dvd h]
    omega

end
end UpwardOrder.MD
end

-- === Section: MDFinite ===
section
/- Finite reduction and special prime sets. The analytic hypothesis for
single factors only occurs for d dividing p-1 at a selected p. -/
namespace UpwardOrder.MD
open Finset
open scoped Classical
noncomputable section

def threshold (S : Finset ℕ) : ℕ := max 16 ((∏ p ∈ S, p)^2)

def relevant (S : Finset ℕ) (d : ℕ) : Prop :=
  1 < d ∧ Odd d ∧ ∃ p ∈ S, d ∣ p - 1

def FixedInputs (S : Finset ℕ) (X : ℕ) : Prop :=
  ∀ d, relevant S d → ∀ x : ℕ, x.Prime → X ≤ x →
    1000 * L (part S (CyclotomicFactorKit.cyclotomicNat d x)) ≤ 1001 * L x

variable {S : Finset ℕ} {x d X n : ℕ}

theorem relevant_finite (S : Finset ℕ) (pr : ∀ p ∈ S, Nat.Prime p) :
    {d | relevant S d}.Finite := by
  apply (finite_toSet (S.biUnion fun p => (p - 1).divisors)).subset
  rintro d ⟨_,_,p,hp,hd⟩
  have := (pr p hp).one_lt
  exact mem_biUnion.mpr ⟨p,hp,Nat.mem_divisors.mpr ⟨hd,by omega⟩⟩

theorem small_part (pr : ∀ p ∈ S, Nat.Prime p)
    (hx : x.Prime) (hX : threshold S ≤ x) (hd : 1 < d) (ho : Odd d)
    (avoid : ¬relevant S d) : 2 * L (part S (CyclotomicFactorKit.cyclotomicNat d x)) ≤ L x := by
  have h := part_bound pr hx.one_lt hd ho (fun p hp h => avoid ⟨hd,ho,p,hp,h⟩)
  have hsq := (Nat.pow_le_pow_left h 2).trans ((le_max_right _ _).trans hX)
  have hpos : 0 < CyclotomicFactorKit.cyclotomicNat d x :=
    lt_of_le_of_lt (Nat.zero_le _) (Polynomial.sub_one_lt_natAbs_cyclotomic_eval hd hx.one_lt.ne')
  have le := Abc.lmono (pow_pos (Nat.pos_of_dvd_of_pos (part_dvd S hpos) hpos) 2) hsq
  rw [Abc.lpow] at le
  norm_num at le
  exact le

theorem reduce_single (pr : ∀ p ∈ S, Nat.Prime p)
    (hX : threshold S ≤ X) (h : FixedInputs S X) : Single S X := by
  intro x hx hx' d hd ho
  by_cases hrel : relevant S d
  · exact h d hrel x hx hx'
  have hsmall := small_part pr hx (hX.trans hx') hd ho hrel
  linarith [Lpos hx.one_lt]

theorem reduce_separate (pr : ∀ p ∈ S, Nat.Prime p)
    (hX : threshold S ≤ X) (h : ¬relevant S 3) : Separate S X := by
  intro x _ hx _ hx' _ _ _ ha _
  have hh := small_part pr hx (hX.trans hx') (by decide : 1 < 3) (by decide) h
  rw [phi_three] at hh
  linarith [Lpos hx.one_lt]

theorem finite_bound (D : ℕ) (hodd : Odd n) (hn : n.Perfect)
    (pr : ∀ p ∈ S, Nat.Prime p) (hX : threshold S ≤ X)
    (hs : FixedInputs S X) (hsep : relevant S 3 → Separate S X) :
    ∃ V f, Packing n V f ∧ (marks n D V f).card = maxMarks n D ∧
      (maxMarks n D : ℝ) ≤ tiny X + 3 + 3 * (largeRows n S V f).card + 340 * drops n S V f := by
  apply md_bound D hodd hn ((le_max_left _ _).trans hX) (reduce_single pr hX hs)
  by_cases h : relevant S 3
  · exact hsep h
  exact reduce_separate pr hX h

theorem unconditional_bound (D : ℕ) (hodd : Odd n) (hn : n.Perfect)
    (pr : ∀ p ∈ S, Nat.Prime p) (hnone : ∀ d, ¬relevant S d) :
    ∃ V f, Packing n V f ∧ (marks n D V f).card = maxMarks n D ∧
      (maxMarks n D : ℝ) ≤ tiny (threshold S) + 3 +
        3 * (largeRows n S V f).card + 340 * drops n S V f :=
  finite_bound D hodd hn pr le_rfl (fun d hd => (hnone d hd).elim)
    (fun hd => (hnone _ hd).elim)

theorem three_five_inputs : Single {3,5} 225 ∧ Separate {3,5} 225 := by
  have pr : ∀ p ∈ ({3,5} : Finset ℕ), Nat.Prime p := by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl <;> decide
  have hh : ∀ d, ¬relevant {3,5} d := by
    rintro d ⟨hd,ho,p,hp,hdiv⟩
    simp only [mem_insert,mem_singleton] at hp
    have le := Nat.le_of_dvd (show 0 < p-1 by omega) hdiv
    rw [Nat.odd_iff] at ho
    have : d = 3 := by omega
    subst d
    rcases hp with rfl | rfl <;> norm_num at hdiv
  have hX : threshold {3,5} ≤ 225 := by simp [threshold]
  exact ⟨reduce_single pr hX (fun d hd => (hh d hd).elim), reduce_separate pr hX (hh 3)⟩

theorem bound_three_five (D : ℕ) (hodd : Odd n) (hn : n.Perfect) :
    ∃ V f, Packing n V f ∧ (marks n D V f).card = maxMarks n D ∧
      (maxMarks n D : ℝ) ≤ tiny 225 + 3 +
        3 * (largeRows n {3,5} V f).card + 340 * drops n {3,5} V f := by
  exact md_bound D hodd hn (by decide : 16 ≤ 225) three_five_inputs.1 three_five_inputs.2

end
end UpwardOrder.MD
end

-- === Section: AbcSlow ===
section
namespace UpwardOrder.Abc
open Finset OAI.NumberTheory.ABC.Effective
noncomputable section

def base (S : Finset ℕ) := ∏ p ∈ S, p
def margin (S : Finset ℕ) : ℝ := 1 / (2000 * (base S : ℝ))
def start (S : Finset ℕ) : ℕ :=
  max (MD.threshold S) ((cutoff (margin S) * base S)^2000)

variable {S : Finset ℕ} {x y n : ℕ}

theorem base_pos (pr : ∀ p ∈ S, Nat.Prime p) : 0 < base S :=
  prod_pos fun p hp => (pr p hp).pos

theorem part_radical (pr : ∀ p ∈ S, Nat.Prime p) (m : ℕ) :
    UniqueFactorizationMonoid.radical (MD.part S m) ≤ base S := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [MD.part, base]
  | @insert p S hp ih =>
    have ht := ih (fun q hq => pr q (mem_insert_of_mem hq))
    have h := rpow (pr p (mem_insert_self _ _)).pos (m.factorization p)
    simp only [MD.part,base,prod_insert hp] at ht ⊢
    exact (rmul _ _).trans (Nat.mul_le_mul h ht)

theorem fixed_inputs (abc : EffectiveAbc) (pr : ∀ p ∈ S, Nat.Prime p) :
    MD.FixedInputs S (start S) := by
  intro d hr x hx hX
  obtain ⟨hd,_,p,hp,hdiv⟩ := hr
  have hbp := base_pos pr
  have hδ : 0 < margin S := by unfold margin; positivity
  have ht : 0 < cutoff (margin S) := pow_pos (by decide : 0 < 3) _
  have hdle : d ≤ base S := by
    have hpp := (pr p hp).one_lt
    have hp' : p ∣ base S := dvd_prod_of_mem (fun q => q) hp
    exact (Nat.le_of_dvd (by omega) hdiv).trans
      ((Nat.sub_le _ _).trans (Nat.le_of_dvd hbp hp'))
  have hcoef : 2000 * ((d:ℝ) * margin S) ≤ 1 := by
    rw [margin, ← mul_assoc, ← mul_div_assoc, mul_one, div_le_iff₀ (by positivity),one_mul]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hdle) (by norm_num)
  have hlo := lmono (pow_pos (Nat.mul_pos ht hbp) 2000)
    ((le_max_right _ _).trans hX)
  rw [lpow,lmul ht hbp] at hlo
  norm_num only [Nat.cast_ofNat] at hlo
  have hF : 0 < CyclotomicFactorKit.cyclotomicNat d x :=
    (Nat.zero_le _).trans_lt (Polynomial.sub_one_lt_natAbs_cyclotomic_eval hd hx.one_lt.ne')
  have hl := divisor_loss abc hx.one_lt (by omega : 0 < d) (MD.part_dvd S hF) hδ
  have hr := lmono (Nat.radical_pos _) (part_radical pr (CyclotomicFactorKit.cyclotomicNat d x))
  have hc := mul_le_mul_of_nonneg_right hcoef (lnonneg hx.pos)
  change 1000 * L (MD.part S (CyclotomicFactorKit.cyclotomicNat d x)) ≤ 1001 * L x
  linarith

theorem single (abc : EffectiveAbc) (pr : ∀ p ∈ S, Nat.Prime p) :
    MD.Single S (start S) :=
  MD.reduce_single pr (le_max_left _ _) (fixed_inputs abc pr)

/-- For all odd indices at least five the residual is necessarily large
on a non-fast edge. This *adds* it to the charged set in MD. -/
theorem high_order_heavy (abc : EffectiveAbc) (pr : ∀ p ∈ S, Nat.Prime p)
    (hx : start S ≤ x) (hin : x ∈ incoming n y) (hy : y.Prime)
    (he : Even (n.factorization x)) (h5 : 5 ≤ MD.idx x y) (hs : ¬MD.fast x y) :
    MD.heavy S x y ∧ 991 * MD.L x < 1000 * MD.L (MD.residual S x y) := by
  have px := Nat.prime_of_mem_primeFactors (mem_filter.mp hin).1
  obtain ⟨hd,ho,_,hdv,_⟩ := MD.ordered_edge hin hy he
  have h16 : 16 ≤ x := le_trans (le_max_left _ _) ((le_max_left _ _).trans hx)
  have hh := MD.phi_big h5 ho h16
  have h3 := pow_pos px.pos 3
  have hb := MD.row_split S hy.pos (h3.trans hh) hdv
  have ht : MD.L (x^3) < MD.L (CyclotomicFactorKit.cyclotomicNat (MD.idx x y) x) :=
    Real.log_lt_log (by exact_mod_cast h3) (by exact_mod_cast hh)
  rw [MD.Lpow] at ht
  norm_num only [Nat.cast_ofNat] at ht
  have h1 := single abc pr x px hx _ hd ho
  have hy' : 1000 * MD.L y ≤ 1008 * MD.L x := le_of_not_gt hs
  have h2 := MD.Lpos px.one_lt
  exact ⟨⟨hs,by linarith⟩,by linarith⟩

/-- The only analytic premise left in the finite reduction is the
simultaneous cubic exclusion. The number and depth of charged steps remain. -/
theorem packing (abc : EffectiveAbc) (D : ℕ) (hodd : Odd n) (hn : n.Perfect)
    (pr : ∀ p ∈ S, Nat.Prime p) {X : ℕ} (hX : start S ≤ X)
    (hsep : MD.relevant S 3 → MD.Separate S X) :
    ∃ V f, MD.Packing n V f ∧ (MD.marks n D V f).card = MD.maxMarks n D ∧
      (MD.maxMarks n D : ℝ) ≤ MD.tiny X + 3 +
        3 * (MD.largeRows n S V f).card + 340 * MD.drops n S V f :=
  MD.finite_bound D hodd hn pr ((le_max_left _ _).trans hX)
    (fun d hr x hp hx => fixed_inputs abc pr d hr x hp (hX.trans hx)) hsep

end
end UpwardOrder.Abc
end

-- === Section: AbcDrop ===
section
namespace UpwardOrder.Abc
open Polynomial

/-- A cubic column of arbitrarily large prime index, with one fixed
nontrivial cube root defining a progression of source primes. -/
theorem cubic_column (B : ℕ) :
    ∃ y : ℕ, y.Prime ∧ B < y ∧ 3 < y ∧
      ∀ N : ℕ, ∃ x : ℕ, x.Prime ∧ N < x ∧ deg x y = 3 ∧ y ∣ MD.cubic x := by
  let t := (B+3).factorial
  have ht : 0 < t := Nat.factorial_pos _
  obtain ⟨y,hy,hdy⟩ := Nat.exists_prime_and_dvd
    (show MD.cubic t ≠ 1 by unfold MD.cubic; omega)
  have hphi : y ∣ CyclotomicFactorKit.cyclotomicNat 3 t := by rwa [MD.phi_three]
  have hn := (MD.phi_order (by decide : 1 < 3) hy hphi).2
  have hgt : B+3 < y := by
    by_contra! h
    exact hn ((ZMod.natCast_eq_zero_iff t y).mpr (Nat.dvd_factorial hy.pos h))
  have : Fact y.Prime := ⟨hy⟩
  have : NeZero (3 : ZMod y) := ⟨by
    intro h
    have hh := (ZMod.natCast_eq_zero_iff 3 y).mp (by exact_mod_cast h)
    exact (not_le.mpr (show 3 < y by omega)) (Nat.le_of_dvd (by decide) hh)⟩
  refine ⟨y,hy,by omega,by omega,?_⟩
  intro N
  obtain ⟨x,hx,hp,hr⟩ := Nat.forall_exists_prime_gt_and_eq_mod (isUnit_iff_ne_zero.mpr hn) N
  have hroot := (MD.phi_dvd_iff 3 t y).mp hphi
  rw [← hr] at hroot
  have hxphi := (MD.phi_dvd_iff 3 x y).mpr hroot
  rw [MD.phi_three] at hxphi
  exact ⟨x,hp,hx,(isRoot_cyclotomic_iff.mp hroot).eq_orderOf.symm,hxphi⟩

/-- Arbitrarily deep charged edges even for actual primes and Φ₃.
No perfect-number completion or return path is asserted. -/
theorem deep_prime_drop (abc : EffectiveAbc) {S : Finset ℕ}
    (pr : ∀ p ∈ S, Nat.Prime p) (B K : ℕ) :
    ∃ y : ℕ, y.Prime ∧ B < y ∧
      ∀ N : ℕ, ∃ x : ℕ, x.Prime ∧ N < x ∧ y^(K+2) < x ∧ deg x y = 3 ∧
        y ∣ MD.cubic x ∧ MD.heavy S x y ∧
        499 * MD.L x < 1000 * MD.L (MD.residual S x y) := by
  obtain ⟨y,hy,hB,_,hcol⟩ := cubic_column B
  refine ⟨y,hy,hB,?_⟩
  intro N
  obtain ⟨x,hx,hx0,hdeg,hdiv⟩ := hcol (max N (max (start S) (y^(K+2))))
  have hN : N < x := lt_of_le_of_lt (le_max_left _ _) hx0
  have h1 := lt_of_le_of_lt (le_max_right _ _) hx0
  have hX : start S ≤ x := (le_max_left _ _).trans h1.le
  have hK : y^(K+2) < x := lt_of_le_of_lt (le_max_right _ _) h1
  have hi : MD.idx x y = 3 := by simp [MD.idx,hdeg]
  have hm : y ∣ CyclotomicFactorKit.cyclotomicNat (MD.idx x y) x := by rwa [hi,MD.phi_three]
  have hL : MD.L (y^2) < MD.L x := by
    have h := (Nat.pow_le_pow_right hy.pos (by omega : 2 ≤ K+2)).trans_lt hK
    exact Real.log_lt_log (by exact_mod_cast pow_pos hy.pos 2) (by exact_mod_cast h)
  have h2 : x^2 < CyclotomicFactorKit.cyclotomicNat (MD.idx x y) x := by
    rw [hi,MD.phi_three,MD.cubic]; omega
  have hl := Abc.lmono (pow_pos hx.pos 2) h2.le
  rw [MD.Lpow] at hL
  rw [lpow] at hl
  norm_num only [Nat.cast_ofNat] at hL hl
  have hs := MD.row_split S hy.pos ((pow_pos hx.pos _).trans h2) hm
  have ht := single abc pr x hx hX _ (by rw [hi]; decide : 1 < MD.idx x y)
    (by rw [hi]; decide)
  have hp := MD.Lpos hx.one_lt
  exact ⟨x,hx,hN,hK,hdeg,hdiv,⟨by unfold MD.fast; linarith,by linarith⟩,by linarith⟩

end UpwardOrder.Abc
end

end GoldbachCircleToolkit.OddPerfectUpwardOrder
