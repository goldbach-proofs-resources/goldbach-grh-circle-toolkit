/-
Copyright 2026 The GoldbachCircleToolkit Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import Mathlib

/-!
# Divisibility of binomial coefficients

For `n ≠ 0`, the quotient `n / n.gcd k` divides `n.choose k` and, when also `k ≠ 0`,
`k / n.gcd k` divides `(n - 1).choose (k - 1)`. Both statements follow from the
identity `n * (n - 1).choose (k - 1) = k * n.choose k`, after cancellation of
`gcd n k` and Euclid's lemma for the coprime quotients. The corollaries specialize to
`n.Coprime k`: then `n ∣ n.choose k` and `k ∣ (n - 1).choose (k - 1)`.

*References:*
- [Wikipedia: Binomial coefficient](https://en.wikipedia.org/wiki/Binomial_coefficient)
- [Wikipedia: Greatest common divisor](https://en.wikipedia.org/wiki/Greatest_common_divisor)
-/

namespace GoldbachCircleToolkit.BinomialDivisibility

private lemma gcd_choose_identity {n k : ℕ} (hn : n ≠ 0) (hk : k ≠ 0) :
    (n / n.gcd k) * (n - 1).choose (k - 1) =
      (k / n.gcd k) * n.choose k := by
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn
  have hkpos : 0 < k := Nat.pos_of_ne_zero hk
  let g := n.gcd k
  let a := n / g
  let b := k / g
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left k hnpos
  have hna : n = a * g := (Nat.div_mul_cancel (Nat.gcd_dvd_left n k)).symm
  have hkb : k = b * g := (Nat.div_mul_cancel (Nat.gcd_dvd_right n k)).symm
  have hid : n * (n - 1).choose (k - 1) = n.choose k * k := by
    have h := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
    have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
    have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel (by omega)
    simpa [hn1, hk1] using h
  have h1 : g * (a * (n - 1).choose (k - 1)) = g * (b * n.choose k) := by
    calc
      g * (a * (n - 1).choose (k - 1))
          = (a * g) * (n - 1).choose (k - 1) := by ring
      _ = n * (n - 1).choose (k - 1) := by rw [hna]
      _ = n.choose k * k := hid
      _ = n.choose k * (b * g) := by rw [hkb]
      _ = (b * g) * n.choose k := by ring
      _ = g * (b * n.choose k) := by ring
  exact Nat.mul_left_cancel hgpos h1

/-- For `n ≠ 0`, the integer `n / gcd n k` divides `n.choose k`. -/
theorem div_gcd_dvd_choose {n k : ℕ} (hn : n ≠ 0) :
    n / n.gcd k ∣ n.choose k := by
  by_cases hk : k = 0
  · subst k
    have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    simp [Nat.div_self hnpos]
  · have h := gcd_choose_identity hn hk
    have hgpos : 0 < n.gcd k := Nat.gcd_pos_of_pos_left k (Nat.pos_of_ne_zero hn)
    have hcop : (n / n.gcd k).Coprime (k / n.gcd k) :=
      Nat.coprime_div_gcd_div_gcd hgpos
    have hdiv : n / n.gcd k ∣ (k / n.gcd k) * n.choose k :=
      ⟨(n - 1).choose (k - 1), h.symm⟩
    exact hcop.dvd_of_dvd_mul_left hdiv

/-- For `n ≠ 0` and `k ≠ 0`, the integer `k / gcd n k` divides `(n - 1).choose (k - 1)`. -/
theorem div_gcd_dvd_choose_pred {n k : ℕ} (hn : n ≠ 0) (hk : k ≠ 0) :
    k / n.gcd k ∣ (n - 1).choose (k - 1) := by
  have h := gcd_choose_identity hn hk
  have hgpos : 0 < n.gcd k := Nat.gcd_pos_of_pos_left k (Nat.pos_of_ne_zero hn)
  have hcop : (n / n.gcd k).Coprime (k / n.gcd k) :=
    Nat.coprime_div_gcd_div_gcd hgpos
  have hdiv : k / n.gcd k ∣ (n / n.gcd k) * (n - 1).choose (k - 1) :=
    ⟨n.choose k, h⟩
  exact hcop.symm.dvd_of_dvd_mul_left hdiv

/-- When `n` and `k` are coprime and `n ≠ 0`, `n` divides `n.choose k`. -/
theorem dvd_choose_of_coprime {n k : ℕ} (hn : n ≠ 0) (h : n.Coprime k) :
    n ∣ n.choose k := by
  have hg : n.gcd k = 1 := Nat.coprime_iff_gcd_eq_one.mp h
  simpa [hg] using div_gcd_dvd_choose (n := n) (k := k) hn

/-- When `n` and `k` are coprime, `n ≠ 0` and `k ≠ 0`, `k` divides
`(n - 1).choose (k - 1)`. -/
theorem dvd_choose_pred_of_coprime {n k : ℕ} (hn : n ≠ 0) (hk : k ≠ 0)
    (h : n.Coprime k) : k ∣ (n - 1).choose (k - 1) := by
  have hg : n.gcd k = 1 := Nat.coprime_iff_gcd_eq_one.mp h
  simpa [hg] using div_gcd_dvd_choose_pred (n := n) (k := k) hn hk

end GoldbachCircleToolkit.BinomialDivisibility
