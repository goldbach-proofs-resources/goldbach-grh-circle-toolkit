/-
Multiplicative order modulo a prime, in an odd-perfect-number-friendly wrapper (pure Mathlib).

This module fixes a single notation for the multiplicative order of a natural number `a`
modulo a prime `q`: `orderMod q a = orderOf (a : ZMod q)`.  In the odd-perfect-number
programme the order of a prime divisor `q` of a cyclotomic value modulo another prime is the
recurring constraint, so the wrappers below state the standard facts directly as statements
about `orderMod`:

* `orderMod_dvd_card_sub_one`: `orderMod q a ∣ q - 1` (Fermat's little theorem as an order
  divisibility, for `q` prime and `q ∤ a`);
* `orderMod_eq_one_iff`: `orderMod q a = 1 ↔ a ≡ 1 [MOD q]` (no hypothesis is needed);
* `orderMod_pow`: `orderMod q (a ^ k) = orderMod q a / gcd (orderMod q a) k`;
* `orderMod_dvd_of_pow_eq_one`: `a ^ n = 1` in `ZMod q` forces `orderMod q a ∣ n`;
* `orderOf_natCast_eq_orderOf_unitOfCoprime`: the monoid order of `(a : ZMod q)` agrees with
  the order of its unit `ZMod.unitOfCoprime a h` (the bridge used for cyclotomic roots);
* `orderMod_dvd_of_cyclotomic_root`: if `a` is a root of `cyclotomic d (ZMod q)` then
  `orderMod q a ∣ d`;
* `orderMod_eq_of_cyclotomic_root_not_dvd`: if moreover `q ∤ d`, then `orderMod q a = d`
  (this is the exact-order form of the cyclotomic constraint);
* `orderMod_eq_prime`: `a ^ p = 1` and `a ≠ 1` with `p` prime force `orderMod q a = p`;
* `orderMod_dvd_card_sub_one_of_eq`: `orderMod q a = d` implies `d ∣ q - 1`, i.e. `q ≡ 1
  (mod d)`.

Everything is a thin wrapper around results already proved in Mathlib; the only design choice
is the naming of `orderMod` and the odd-perfect-number-friendly hypothesis shape (`q.Prime`,
`¬ q ∣ a`).  No odd-perfect-number structure (Euler form, perfectness, special prime) is
assumed, so each statement holds for arbitrary naturals.

Attribution: independent formalization (not an adaptation of third-party code); the order-`3`
convention follows `GoldbachCircleToolkit.SigmaCycleKit.phi3_factor_order_eq_three`, whose
`orderOf (p : ZMod q) = 3` statement motivates this toolkit's generic `orderMod` wrapper.  The
underlying proofs are `Mathlib`'s (`ZMod.orderOf_dvd_card_sub_one`, `orderOf_pow`,
`Polynomial.orderOf_root_cyclotomic_dvd`, `Polynomial.isRoot_cyclotomic_iff`,
`orderOf_eq_prime`).  Apache-2.0 (see `LICENSE`); no external axioms.
-/

import Mathlib

namespace GoldbachCircleToolkit.OrderKit

/-- The multiplicative order of `a` in the multiplicative monoid `ZMod q`, written as
`orderOf (a : ZMod q)`.  For `q` prime this is the order of `a` in the cyclic group
`(ZMod q)ˣ` whenever `q ∤ a`; the definition itself makes sense for every `q`. -/
noncomputable def orderMod (q a : Nat) : Nat := orderOf (a : ZMod q)

/-- For a prime modulus `q` and `q ∤ a`, the order of `a` modulo `q` divides `q - 1`
(Fermat's little theorem read as an order divisibility). -/
lemma orderMod_dvd_card_sub_one {q a : Nat} (hq : q.Prime) (hqa : ¬ q ∣ a) :
    orderMod q a ∣ q - 1 :=
  letI : Fact q.Prime := ⟨hq⟩
  by
    have ha0 : (a : ZMod q) ≠ 0 := fun h0 => hqa ((ZMod.natCast_eq_zero_iff a q).1 h0)
    simpa [orderMod] using ZMod.orderOf_dvd_card_sub_one ha0

/-- The order is `1` exactly at the residue class `1`; no hypothesis on `q` or `a` is needed. -/
lemma orderMod_eq_one_iff {q a : Nat} : orderMod q a = 1 ↔ a ≡ 1 [MOD q] := by
  rw [orderMod, orderOf_eq_one_iff,
    show (1 : ZMod q) = ((1 : Nat) : ZMod q) from Nat.cast_one.symm]
  exact ZMod.natCast_eq_natCast_iff a 1 q

/-- The order of a power: `orderMod q (a ^ k) = orderMod q a / gcd (orderMod q a) k`. -/
lemma orderMod_pow {q a k : Nat} (hq : q.Prime) (hqa : ¬ q ∣ a) :
    orderMod q (a ^ k) = orderMod q a / Nat.gcd (orderMod q a) k :=
  letI : Fact q.Prime := ⟨hq⟩
  by
    have ha0 : (a : ZMod q) ≠ 0 := fun h0 => hqa ((ZMod.natCast_eq_zero_iff a q).1 h0)
    have hfin : IsOfFinOrder (a : ZMod q) :=
      isOfFinOrder_iff_pow_eq_one.mpr
        ⟨q - 1, Nat.sub_pos_of_lt hq.one_lt, ZMod.pow_card_sub_one_eq_one ha0⟩
    simpa [orderMod, Nat.cast_pow] using IsOfFinOrder.orderOf_pow (a : ZMod q) k hfin

/-- A power that is trivial forces the order to divide the exponent. -/
lemma orderMod_dvd_of_pow_eq_one {q a n : Nat} (h : (a : ZMod q) ^ n = 1) :
    orderMod q a ∣ n := by
  simpa [orderMod] using orderOf_dvd_of_pow_eq_one h

/-- Bridge between the monoid order of `(a : ZMod q)` and the order of its unit
`ZMod.unitOfCoprime a h`; this is what relates `orderMod` to cyclotomic-root results stated
for units. -/
lemma orderOf_natCast_eq_orderOf_unitOfCoprime {q a : Nat} (h : a.Coprime q) :
    orderOf (a : ZMod q) = orderOf (ZMod.unitOfCoprime a h) := by
  simpa using orderOf_injective (Units.coeHom (ZMod q)) Units.val_injective
    (ZMod.unitOfCoprime a h)

/-- If `a` is a root of the `d`-th cyclotomic polynomial modulo the prime `q`, then the order
of `a` modulo `q` divides `d`. -/
lemma orderMod_dvd_of_cyclotomic_root {q a d : Nat} (hq : q.Prime)
    (hroot : (Polynomial.cyclotomic d (ZMod q)).IsRoot ((a : ZMod q))) :
    orderMod q a ∣ d :=
  letI : Fact q.Prime := ⟨hq⟩
  by
    have hcop : a.Coprime q := Polynomial.coprime_of_root_cyclotomic hroot
    have hdvd : orderOf (ZMod.unitOfCoprime a hcop) ∣ d :=
      Polynomial.orderOf_root_cyclotomic_dvd hroot
    rw [← orderOf_natCast_eq_orderOf_unitOfCoprime hcop] at hdvd
    simpa [orderMod] using hdvd

/-- Exact-order form of the cyclotomic constraint: if `a` is a root of `cyclotomic d` modulo
the prime `q` and `q ∤ d`, then `orderMod q a = d`.  (Over `ZMod q` a root of `cyclotomic d`
is a primitive `d`-th root of unity precisely because `q ∤ d` makes `d` invertible.) -/
lemma orderMod_eq_of_cyclotomic_root_not_dvd {q a d : Nat} (hq : q.Prime)
    (hroot : (Polynomial.cyclotomic d (ZMod q)).IsRoot ((a : ZMod q)))
    (hqnd : ¬ q ∣ d) : orderMod q a = d :=
  letI : Fact q.Prime := ⟨hq⟩
  letI : NeZero (d : ZMod q) := NeZero.of_not_dvd (ZMod q) hqnd
  by
    have hprim : IsPrimitiveRoot (a : ZMod q) d := Polynomial.isRoot_cyclotomic_iff.mp hroot
    simpa [orderMod] using hprim.eq_orderOf.symm

/-- A prime order certificate: `a ^ p = 1` with `a ≠ 1` and `p` prime forces
`orderMod q a = p`. -/
lemma orderMod_eq_prime {q a p : Nat} (hp : p.Prime)
    (hpow : (a : ZMod q) ^ p = 1) (hne : (a : ZMod q) ≠ 1) : orderMod q a = p :=
  letI : Fact p.Prime := ⟨hp⟩
  by simpa [orderMod] using orderOf_eq_prime hpow hne

/-- If the order of `a` modulo the prime `q` is `d`, then `d ∣ q - 1`; equivalently
`q ≡ 1 (mod d)`. -/
lemma orderMod_dvd_card_sub_one_of_eq {q a d : Nat} (hq : q.Prime) (hqa : ¬ q ∣ a)
    (hd : orderMod q a = d) : d ∣ q - 1 := by
  subst hd
  exact orderMod_dvd_card_sub_one hq hqa

end GoldbachCircleToolkit.OrderKit
