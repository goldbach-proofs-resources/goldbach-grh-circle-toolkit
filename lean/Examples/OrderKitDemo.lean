import GoldbachCircleToolkit.OrderKit

/-!
End-to-end demo for `OrderKit`: concrete multiplicative orders and the two ways to read a
cyclotomic constraint as an order statement (`q ∣ Φ_d(a)` gives `ord_q(a) ∣ d`, and with
`q ∤ d` it gives the exact order `d`), plus the power and Fermat-divisibility wrappers.

The worked examples are the ones that show up in the odd-perfect-number `Φ₃`/`Φ₅` setting:
`Φ₃(2) = 7`, so `2` has order `3` modulo `7`, and `Φ₅(3) = 121 = 11²`, so `3` has order `5`
modulo `11`.  The cyclotomic-root hypotheses are proved through
`Polynomial.isRoot_cyclotomic_iff` from the order computations themselves, so the demo is
end-to-end and does not smuggle in numerical evaluation of the (noncomputable) cyclotomic
polynomial.
-/

namespace GoldbachCircleToolkitExamples.OrderKit

open GoldbachCircleToolkit.OrderKit

/-- `2` has multiplicative order `3` modulo `7`: `2 ^ 3 = 8 ≡ 1 (mod 7)` and `2 ≠ 1`. -/
theorem orderMod_seven_two : orderMod 7 2 = 3 :=
  orderMod_eq_prime (by decide) (by decide) (by decide)

/-- The order divides Fermat's exponent `7 - 1 = 6`. -/
theorem orderMod_seven_two_dvd_six : orderMod 7 2 ∣ 6 := by
  rw [orderMod_seven_two]
  decide

/-- `7` divides `Φ₃(2) = 2² + 2 + 1 = 7`, i.e. `2` is a root of `cyclotomic 3` modulo `7`. -/
private lemma phi3_root_seven : (Polynomial.cyclotomic 3 (ZMod 7)).IsRoot (2 : ZMod 7) :=
  letI : Fact (Nat.Prime 7) := ⟨by decide⟩
  letI : NeZero (3 : ZMod 7) := NeZero.of_not_dvd (ZMod 7) (by decide)
  by
    rw [Polynomial.isRoot_cyclotomic_iff, IsPrimitiveRoot.iff_orderOf]
    simpa [orderMod] using orderMod_seven_two

/-- `Φ₅(3) = 3⁴ + 3³ + 3² + 3 + 1 = 121 = 11²`, i.e. `3` is a root of `cyclotomic 5`
modulo `11`. -/
private lemma phi5_root_eleven : (Polynomial.cyclotomic 5 (ZMod 11)).IsRoot (3 : ZMod 11) :=
  letI : Fact (Nat.Prime 11) := ⟨by decide⟩
  letI : NeZero (5 : ZMod 11) := NeZero.of_not_dvd (ZMod 11) (by decide)
  by
    rw [Polynomial.isRoot_cyclotomic_iff, IsPrimitiveRoot.iff_orderOf]
    simpa [orderMod] using
      (orderMod_eq_prime (q := 11) (a := 3) (p := 5) (by decide) (by decide) (by decide))

/-- The `Φ₃` constraint only gives `ord_7(2) ∣ 3`. -/
theorem orderMod_dvd_of_phi3 : orderMod 7 2 ∣ 3 :=
  orderMod_dvd_of_cyclotomic_root (by decide) phi3_root_seven

/-- Since `7 ∤ 3`, the `Φ₃` constraint gives the exact order `ord_7(2) = 3`. -/
theorem orderMod_eq_of_phi3 : orderMod 7 2 = 3 :=
  orderMod_eq_of_cyclotomic_root_not_dvd (by decide) phi3_root_seven (by decide)

/-- The `Φ₅` constraint with `11 ∤ 5` gives the exact order `ord_11(3) = 5`. -/
theorem orderKitDemo : orderMod 11 3 = 5 :=
  orderMod_eq_of_cyclotomic_root_not_dvd (by decide) phi5_root_eleven (by decide)

/-- The exact order is `5`, hence `5 ∣ 11 - 1`, i.e. `11 ≡ 1 (mod 5)`. -/
theorem orderMod_eleven_three_dvd_ten : orderMod 11 3 ∣ 10 := by
  have h := orderMod_dvd_card_sub_one_of_eq (q := 11) (a := 3) (d := 5)
    (hq := (by decide : Nat.Prime 11)) (hqa := (by decide : ¬ 11 ∣ 3)) orderKitDemo
  rw [orderKitDemo]
  exact h

/-- The order of `3 ^ 2` modulo `11` drops the common factor: `5 / gcd 5 2 = 5`. -/
theorem orderMod_pow_eleven_three_sq : orderMod 11 (3 ^ 2) = 5 := by
  rw [orderMod_pow (by decide) (by decide)]
  rw [orderKitDemo]
  decide

/-- `(3 : ZMod 11) ^ 5 = 1` forces `ord_11(3) ∣ 5`. -/
theorem orderMod_dvd_of_pow_eq_one_demo : orderMod 11 3 ∣ 5 :=
  orderMod_dvd_of_pow_eq_one (by decide)

/-- The residue class `1` is the only class of order `1` modulo `11`. -/
theorem orderMod_eq_one_iff_demo : orderMod 11 1 = 1 ↔ 1 ≡ 1 [MOD 11] :=
  orderMod_eq_one_iff

/-- The monoid order of `(2 : ZMod 7)` is the order of the unit `2` in `(ZMod 7)ˣ`. -/
theorem orderOf_bridge_demo :
    orderOf (2 : ZMod 7) = orderOf (ZMod.unitOfCoprime (n := 7) 2 (by decide)) :=
  orderOf_natCast_eq_orderOf_unitOfCoprime (q := 7) (a := 2) (by decide)

end GoldbachCircleToolkitExamples.OrderKit
