/-
General cyclotomic-factor toolkit (pure Mathlib).

`cyclotomicNat n a = |Φₙ(a)|` is the natural-number value of the `n`-th cyclotomic
polynomial at the natural `a`, written through the integer cyclotomic polynomial
`Polynomial.cyclotomic n ℤ` (Mathlib has no `Nat.cyclotomic`).  This module generalises the
`Φ₃`-specialised conclusions of `GoldbachCircleToolkit.SigmaCycleKit`
(`edge_target_mod_three` / `phi3_factor_order_eq_three`) to arbitrary `n`: positivity, the
`ℕ` specialisation of `X ^ n - 1 = ∏_{d ∣ n} Φ_d`, the divisibility of `a ^ n - 1` by
`Φ_d(a)`, the order of `a` modulo a prime divisor `q` of `Φ_d(a)` (namely `orderOf (a : ZMod q)
= d` whenever `q ∤ d`), the resulting congruence `q ≡ 1 (mod d)`, and the small cases
`Φ₃`, `Φ₄`, `Φ₆`.

Nothing here imports any `GoldbachCircleToolkit.*` module (the `Φ₃` reconnection to
`SigmaCycleKit` is done in the demo), so this kit has no cyclic dependency on
`SigmaCycleKit`.

Mathematical source: classical elementary number theory — the cyclotomic factorisation
`X^n − 1 = ∏_{d ∣ n} Φ_d`, and the fact that a prime divisor `q` of `Φ_d(a)` with `q ∤ d`
makes `a` a primitive `d`-th root of unity modulo `q`, hence `d = orderOf (a : ZMod q) ∣ q − 1`.

Attribution: an independent generalisation (not a restatement) of the `d = 3` lemmas
`SigmaCycleKit.edge_target_mod_three` and `SigmaCycleKit.phi3_factor_order_eq_three`, which
are themselves adapted from the workspace-local platform modules
`Conjectures.OddPerfect.RedBPhi3Primitive` (Apache-2.0, `goldbach-proofs`).  No platform or
third-party source is copied here; every lemma is proved directly from Mathlib's cyclotomic
and order-of-element library.  Full attribution lives in
`docs/attribution.d/CyclotomicFactorKit.md`.
-/
import Mathlib

namespace GoldbachCircleToolkit.CyclotomicFactorKit

open Polynomial

/-- The natural-number value `|Φ_n(a)|` of the `n`-th cyclotomic polynomial at `a`, written
through the integer polynomial `cyclotomic n ℤ` (note `Φ_1(a) = a - 1`, so the absolute
value is needed in general). -/
noncomputable def cyclotomicNat (n a : ℕ) : ℕ :=
  ((Polynomial.cyclotomic n ℤ).eval (a : ℤ)).natAbs

/-- For `2 < n`, the cyclotomic value `Φ_n(a)` is positive for every natural `a`. -/
lemma cyclotomicNat_pos {n a : ℕ} (hn : 2 < n) : 0 < cyclotomicNat n a := by
  have hz : 0 < eval (a : ℤ) (cyclotomic n ℤ) := Polynomial.cyclotomic_pos (R := ℤ) hn (a : ℤ)
  rw [cyclotomicNat]
  exact Int.natAbs_pos.mpr hz.ne'

/-- The `ℕ` specialisation of `X ^ n - 1 = ∏_{d ∣ n} Φ_d`: for `1 ≤ a`,
`∏ d ∈ n.divisors, cyclotomicNat d a = a ^ n - 1`. -/
lemma prod_cyclotomicNat_eq_pow_sub_one {n a : ℕ} (hn : 0 < n) (ha : 1 ≤ a) :
    ∏ d ∈ n.divisors, cyclotomicNat d a = a ^ n - 1 := by
  have hpoly : ∏ d ∈ n.divisors, (cyclotomic d ℤ).eval (a : ℤ) = (a : ℤ) ^ n - 1 := by
    have h := Polynomial.prod_cyclotomic_eq_X_pow_sub_one hn ℤ
    apply_fun (eval (a : ℤ)) at h
    simpa only [eval_prod, eval_sub, eval_pow, eval_X, eval_one] using h
  have hnat := congrArg Int.natAbsHom hpoly
  rw [map_prod Int.natAbsHom] at hnat
  have hrhs : Int.natAbsHom ((a : ℤ) ^ n - 1) = a ^ n - 1 := by
    rw [Int.natAbsHom_apply, ← Int.natCast_pow]
    exact Int.natAbs_natCast_sub_natCast_of_ge (one_le_pow₀ ha)
  rw [hrhs] at hnat
  simpa [cyclotomicNat, Int.natAbsHom_apply] using hnat

/-- If `d ∣ n` and `1 ≤ a`, then `Φ_d(a) ∣ a ^ n - 1`. -/
lemma cyclotomicNat_dvd_pow_sub_one {n d a : ℕ} (hn : 0 < n) (hd : d ∣ n) (ha : 1 ≤ a) :
    cyclotomicNat d a ∣ a ^ n - 1 := by
  have hprod := prod_cyclotomicNat_eq_pow_sub_one hn ha
  have hmem : d ∈ n.divisors := Nat.mem_divisors.mpr ⟨hd, hn.ne'⟩
  have hdvd : cyclotomicNat d a ∣ ∏ e ∈ n.divisors, cyclotomicNat e a :=
    Finset.dvd_prod_of_mem (fun e => cyclotomicNat e a) hmem
  rwa [hprod] at hdvd

/-- A prime divisor `q` of `Φ_d(p)` with `q ∤ d` makes `p` a primitive `d`-th root of unity
modulo `q`, hence `orderOf (p : ZMod q) = d`. -/
lemma cyclotomic_factor_order_eq {d p q : ℕ} (_hd : 0 < d) (hq : q.Prime) (hqd : ¬ q ∣ d)
    (h : q ∣ cyclotomicNat d p) : orderOf (p : ZMod q) = d := by
  have : Fact q.Prime := ⟨hq⟩
  have hdvd_int : (q : ℤ) ∣ (cyclotomic d ℤ).eval (p : ℤ) :=
    Int.dvd_natAbs.1 (Int.natCast_dvd_natCast.2 h)
  have hroot : IsRoot (cyclotomic d (ZMod q)) (p : ZMod q) := by
    rw [IsRoot.def, ← map_cyclotomic_int d (ZMod q), ← Int.cast_natCast, eval_intCast_map,
      Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hdvd_int
  have : NeZero (d : ZMod q) := NeZero.of_not_dvd (R := ZMod q) (p := q) hqd
  exact (isRoot_cyclotomic_iff.mp hroot).eq_orderOf.symm

/-- A prime divisor `q` of `Φ_d(p)` with `q ∤ d` and `1 < d` is `≡ 1 (mod d)`. -/
lemma cyclotomic_factor_mod_one {d p q : ℕ} (hd : 1 < d) (hq : q.Prime) (hqd : ¬ q ∣ d)
    (h : q ∣ cyclotomicNat d p) : q % d = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hord : orderOf (p : ZMod q) = d :=
    cyclotomic_factor_order_eq (lt_trans Nat.zero_lt_one hd) hq hqd h
  have hpne : (p : ZMod q) ≠ 0 := by
    intro hp0
    apply Nat.ne_of_gt (lt_trans Nat.zero_lt_one hd)
    rw [← hord, hp0]
    exact orderOf_zero (ZMod q)
  have hdiv : orderOf (p : ZMod q) ∣ q - 1 := ZMod.orderOf_dvd_card_sub_one hpne
  have hdvd : d ∣ q - 1 := by rwa [hord] at hdiv
  rcases hdvd with ⟨k, hk⟩
  have hq1 : 1 ≤ q := hq.one_lt.le
  have hqeq : q = d * k + 1 := by
    calc q = q - 1 + 1 := (Nat.sub_add_cancel hq1).symm
      _ = d * k + 1 := by rw [hk]
  rw [hqeq, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt hd

/-- `Φ₃(a) = a² + a + 1`. -/
lemma cyclotomicNat_three (a : ℕ) : cyclotomicNat 3 a = a ^ 2 + a + 1 := by
  rw [cyclotomicNat, Polynomial.cyclotomic_three (R := ℤ)]
  simp only [eval_add, eval_pow, eval_X, eval_one]
  have hz : (a : ℤ) ^ 2 + (a : ℤ) + 1 = (a ^ 2 + a + 1 : ℤ) := by norm_num
  rw [hz]
  exact Int.natAbs_natCast (a ^ 2 + a + 1)

/-- `Φ₄(a) = a² + 1`. -/
lemma cyclotomicNat_four (a : ℕ) : cyclotomicNat 4 a = a ^ 2 + 1 := by
  rw [cyclotomicNat]
  have hpoly : (cyclotomic 4 ℤ : ℤ[X]) = X ^ 2 + 1 := by
    have h4 : (4 : ℕ) = 2 ^ (1 + 1) := by norm_num
    rw [h4, Polynomial.cyclotomic_prime_pow_eq_geom_sum (R := ℤ) (p := 2) (n := 1) Nat.prime_two]
    norm_num
  rw [hpoly]
  simp only [eval_add, eval_pow, eval_X, eval_one]
  have hz : (a : ℤ) ^ 2 + 1 = (a ^ 2 + 1 : ℤ) := by norm_num
  rw [hz]
  exact Int.natAbs_natCast (a ^ 2 + 1)

/-- `Φ₆(a) = a² − a + 1`. -/
lemma cyclotomicNat_six (a : ℕ) : cyclotomicNat 6 a = a ^ 2 - a + 1 := by
  rw [cyclotomicNat, Polynomial.cyclotomic_six (R := ℤ)]
  simp only [eval_sub, eval_add, eval_pow, eval_X, eval_one]
  have hle : a ≤ a ^ 2 := by
    cases a with
    | zero => norm_num
    | succ b => nlinarith [Nat.succ_le_succ (Nat.le_mul_self (Nat.succ b))]
  have hz : (a : ℤ) ^ 2 - (a : ℤ) + 1 = ((a ^ 2 - a + 1 : ℕ) : ℤ) := by
    have hsq : (a : ℤ) ^ 2 = ((a ^ 2 : ℕ) : ℤ) := by norm_num
    have hsub : ((a ^ 2 : ℕ) : ℤ) - (a : ℤ) = ((a ^ 2 - a : ℕ) : ℤ) :=
      (Int.natCast_sub hle).symm
    have hadd : ((a ^ 2 - a : ℕ) : ℤ) + 1 = ((a ^ 2 - a + 1 : ℕ) : ℤ) := by norm_num
    nlinarith [hsq, hsub, hadd]
  rw [hz]
  exact Int.natAbs_natCast (a ^ 2 - a + 1)

end GoldbachCircleToolkit.CyclotomicFactorKit
