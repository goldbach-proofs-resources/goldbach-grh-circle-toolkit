/-
Copyright (c) 2026 hoot22. Released under Apache-2.0; see LICENSE.

`fullLayer` constructs a binary word of prescribed weight in any class modulo
an odd number. `dyadicPair` and `pairAtWeights` transfer this to two summands.
The elementary complement step uses the digit recursion in the public argument
by @uctpexx-hs (CGandGameEngineLearner/goldbach-proofs, Apache-2.0, commit
9ec60d43eecb44be94f01e8fe946545ecfcaaf44), adapted to a standalone weight API.
That file has no separate copyright or license notice.
-/
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

namespace GoldbachCircleToolkit.BinaryLayerResidue

/-- Binary Hamming weight, independent of any leading zeroes. -/
def weight (a : ℕ) : ℕ := (Nat.digits 2 a).sum

private theorem step (a : ℕ) : weight a = a % 2 + weight (a / 2) := by
  unfold weight
  by_cases ha : a = 0
  · subst a; rfl
  rw [Nat.digits_def' (by decide : 1 < 2) (Nat.pos_of_ne_zero ha), List.sum_cons]

private theorem wOdd (a : ℕ) : weight (2 * a + 1) = 1 + weight a := by
  rw [step, show (2 * a + 1) % 2 = 1 by omega, show (2 * a + 1) / 2 = a by omega]

private theorem wShift (k a : ℕ) : weight (2 ^ k * a) = weight a := by
  induction k with
  | zero => rw [pow_zero, one_mul]
  | succ k ih =>
    rw [pow_succ', mul_assoc, step, show 2 * (2 ^ k * a) % 2 = 0 by omega,
      show 2 * (2 ^ k * a) / 2 = 2 ^ k * a by omega, zero_add, ih]

private theorem append {k y : ℕ} (hy : y < 2 ^ k) (x : ℕ) :
    weight (2 ^ k * x + y) = weight x + weight y := by
  induction k generalizing y with
  | zero =>
    rw [pow_zero] at hy
    rw [show y = 0 by omega, pow_zero, one_mul, add_zero, show weight 0 = 0 by rfl, add_zero]
  | succ k ih =>
    rw [pow_succ'] at hy ⊢
    rw [mul_assoc, step, show (2 * (2 ^ k * x) + y) / 2 = 2 ^ k * x + y / 2 by omega,
      ih (y := y / 2) (by omega), step y]; omega

private theorem complement {k x y : ℕ} (e : x + y + 1 = 2 ^ k) : weight x + weight y = k := by
  induction k generalizing x y with
  | zero =>
    rw [pow_zero] at e
    rw [show x = 0 by omega, show y = 0 by omega]; rfl
  | succ k ih =>
    rw [pow_succ] at e
    have h := ih (x := x / 2) (y := y / 2) (by omega)
    rw [step x, step y]; omega

private theorem joinLt {k l x y : ℕ} (hx : x < 2 ^ l) (hy : y < 2 ^ k) :
    2 ^ k * x + y < 2 ^ (k + l) := by
  have h := Nat.mul_le_mul_left (2 ^ k) (show x + 1 ≤ 2 ^ l by omega)
  rw [Nat.mul_succ] at h
  rw [pow_add]; omega

private theorem solve {m : ℕ} (hm : Odd m) (k c z : ℕ) :
    ∃ u : ℕ, u < m ∧ 2 ^ k * u + c ≡ z [MOD m] := by
  have pm : 0 < m := by obtain ⟨v, hv⟩ := hm; omega
  let f : Fin m → Fin m := fun i => ⟨(2 ^ k * i.val + c) % m, Nat.mod_lt _ pm⟩
  have inj : Function.Injective f := by
    intro a b e
    have he : 2 ^ k * a.val + c ≡ 2 ^ k * b.val + c [MOD m] := congrArg Fin.val e
    have hx : a.val ≡ b.val [MOD m] := Nat.ModEq.cancel_left_of_coprime
      ((Nat.coprime_two_left.mpr hm).pow_left k).symm (he.add_right_cancel' c)
    apply Fin.ext
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] using hx
  obtain ⟨u, hu⟩ := Finite.surjective_of_injective inj ⟨z % m, Nat.mod_lt _ pm⟩
  exact ⟨u.val, u.isLt, congrArg Fin.val hu⟩

/-- Concatenate the k-bit word v with its complement. -/
private theorem block {v k : ℕ} (hv : v < 2 ^ k) :
    ∃ a : ℕ, a < 2 ^ (k + k) ∧ weight a = k ∧ a = (2 ^ k - 1) * v + (2 ^ k - 1) := by
  let u := 2 ^ k - 1 - v
  have hu : u < 2 ^ k := by unfold u; omega
  have he : v + u + 1 = 2 ^ k := by unfold u; omega
  refine ⟨2 ^ k * v + u, joinLt hv hu, (append hu v).trans (complement he), ?_⟩
  have hmul := congrArg (fun z => z * v) (show 2 ^ k = (2 ^ k - 1) + 1 by omega)
  rw [add_mul, one_mul] at hmul; omega

/-- Two complementary blocks of half-lengths k and k + 1 give every residue. -/
theorem balancedBase {m k : ℕ} (hm : Odd m) (hk : m ≤ 2 ^ k) (z : ℕ) :
    ∃ x : ℕ, x < 2 ^ (2 * (2 * k + 1)) ∧ weight x = 2 * k + 1 ∧ x ≡ z [MOD m] := by
  let K := 2 ^ k - 1
  let L := 2 ^ (k + 1) - 1
  let D := 2 ^ (k + k)
  have hl : L = 2 * K + 1 := by
    unfold L K; rw [pow_succ]; have : 0 < 2 ^ k := Nat.pow_pos (by decide); omega
  -- The constant term of the two-block word is D * L + K. Subtract it, then
  -- choose v and u so K * v + L * (D * u) is congruent to (L - 2 * K) * r = r.
  obtain ⟨r, _, hr⟩ := solve hm 0 (D * L + K) z
  rw [pow_zero, one_mul] at hr
  obtain ⟨v, hv, hve⟩ := solve hm 0 (2 * r) 0
  rw [pow_zero, one_mul] at hve
  obtain ⟨u, hu, hue⟩ := solve hm (k + k) 0 r
  rw [add_zero] at hue
  obtain ⟨a, ha, wa, ea⟩ := block (k := k) (v := v) (by omega)
  obtain ⟨b, hb, wb, eb⟩ := block (k := k + 1) (v := u) (by rw [pow_succ]; omega)
  refine ⟨D * b + a, ?_, ?_, ?_⟩
  · rw [show 2 * (2 * k + 1) = k + k + (k + 1 + (k + 1)) by omega]; exact joinLt hb ha
  · rw [append ha, wa, wb]; omega
  · change a = K * v + K at ea
    change b = L * u + L at eb
    have he : D * u ≡ r [MOD m] := hue
    calc
      D * b + a = L * (D * u) + K * v + (D * L + K) := by rw [ea, eb]; ring
      _ ≡ L * r + K * v + (D * L + K) [MOD m] := ((he.mul_left L).add_right _).add_right _
      _ = K * (v + 2 * r) + r + (D * L + K) := by rw [hl]; ring
      _ ≡ K * 0 + r + (D * L + K) [MOD m] := ((hve.mul_left K).add_right _).add_right _
      _ ≡ z [MOD m] := by rw [mul_zero, zero_add]; exact hr

/-- Every residue occurs among fixed-length words with `i` ones and `j` zeroes.
Leading zeroes are allowed, and the odd modulus may be composite. -/
theorem fullLayer {m k i j : ℕ} (hm : Odd m) (hk : m ≤ 2 ^ k)
    (hi : 2 * k + 1 ≤ i) (hj : 2 * k + 1 ≤ j) (z : ℕ) :
    ∃ x : ℕ, x < 2 ^ (i + j) ∧ weight x = i ∧ x ≡ z [MOD m] := by
  let s := 2 * (2 * k + 1)
  let b := i - (2 * k + 1)
  let a := 2 ^ b - 1
  have p : 0 < 2 ^ b := Nat.pow_pos (by decide)
  have ha : a < 2 ^ b := by unfold a; omega
  have wa : weight a = b := by
    have h := complement (k := b) (x := a) (y := 0) (by unfold a; omega)
    rw [show weight 0 = 0 by rfl, add_zero] at h
    exact h
  obtain ⟨v, _, hv⟩ := solve hm 0 (2 ^ s * a) z
  rw [pow_zero, one_mul] at hv
  obtain ⟨x, hx, wx, he⟩ := balancedBase hm hk v
  refine ⟨2 ^ s * a + x, ?_, ?_, ?_⟩
  · exact lt_of_lt_of_le (joinLt ha hx) (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show s + b ≤ i + j by unfold s b; omega))
  · rw [append hx, wa, wx]; unfold b; omega
  · rw [Nat.add_comm]; exact (he.add_right _).trans hv

/-- Realize two weights in a sum equal to a power of two, prescribing the
first summand modulo `m`. The weight sum fixes the common binary shift. -/
theorem dyadicPair {m k t r s : ℕ} (hm : Odd m) (hk : m ≤ 2 ^ k)
    (hr : 2 * k + 2 ≤ r) (hs : 2 * k + 2 ≤ s) (ht : r + s ≤ t + 1) (z : ℕ) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 ^ t ∧ weight x = r ∧ weight y = s ∧ x ≡ z [MOD m] := by
  let l := r + s - 2
  let d := t - (l + 1)
  have td : d + (l + 1) = t := by unfold d l; omega
  obtain ⟨v, _, hv⟩ := solve hm (d + 1) (2 ^ d) z
  obtain ⟨a, ha, wa, ea⟩ := fullLayer (i := r - 1) (j := s - 1) hm hk (by omega) (by omega) v
  rw [show r - 1 + (s - 1) = l by unfold l; omega] at ha
  let b := 2 ^ l - 1 - a
  have e : a + b + 1 = 2 ^ l := by unfold b; omega
  have wb : weight b = s - 1 := by
    have h := complement e
    unfold l at h; omega
  refine ⟨2 ^ d * (2 * a + 1), 2 ^ d * (2 * b + 1), Nat.mul_pos (Nat.pow_pos (by decide)) (by omega),
    Nat.mul_pos (Nat.pow_pos (by decide)) (by omega), ?_, ?_, ?_, ?_⟩
  · rw [← mul_add, show 2 * a + 1 + (2 * b + 1) = 2 ^ (l + 1) by rw [pow_succ]; omega, ← pow_add, td]
  · rw [wShift, wOdd, wa]; omega
  · rw [wShift, wOdd, wb]; omega
  · rw [mul_add, mul_one, ← mul_assoc, ← pow_succ]
    exact ((ea.mul_left _).add_right _).trans hv

/-- Prescribe low words, upper weights and two compatible residues. The high
words sum to a power of two. No condition on the addition of the low words is
needed: the two weight calculations take place before adding the outputs. -/
theorem pairAtWeights {m k t r s h u v : ℕ} (hm : Odd m) (hk : m ≤ 2 ^ k)
    (hr : 2 * k + 2 ≤ r) (hs : 2 * k + 2 ≤ s) (ht : r + s ≤ t + 1)
    (hu : u < 2 ^ h) (hv : v < 2 ^ h) (z z' : ℕ)
    (hz : 2 ^ (h + t) + u + v ≡ z + z' [MOD m]) :
    ∃ a b : ℕ, u < a ∧ v < b ∧ a + b = 2 ^ (h + t) + u + v ∧
      weight a = r + weight u ∧ weight b = s + weight v ∧
      a ≡ u [MOD 2 ^ h] ∧ b ≡ v [MOD 2 ^ h] ∧ a ≡ z [MOD m] ∧ b ≡ z' [MOD m] := by
  obtain ⟨w, _, hw⟩ := solve hm h u z
  obtain ⟨x, y, hx, hy, he, wx, wy, ex⟩ := dyadicPair hm hk hr hs ht w
  have ax := Nat.mul_pos (show 0 < 2 ^ h from Nat.pow_pos (by decide)) hx
  have byPos := Nat.mul_pos (show 0 < 2 ^ h from Nat.pow_pos (by decide)) hy
  have sum : 2 ^ h * x + u + (2 ^ h * y + v) = 2 ^ (h + t) + u + v := by
    have hxy : 2 ^ h * x + 2 ^ h * y = 2 ^ (h + t) := by rw [← mul_add, he, pow_add]
    omega
  have az := ((ex.mul_left (2 ^ h)).add_right u).trans hw
  have low (a b : ℕ) : 2 ^ h * a + b ≡ b [MOD 2 ^ h] := by
    simpa only [zero_add] using ((dvd_mul_right (2 ^ h) a).modEq_zero_nat.add_right b)
  exact ⟨2 ^ h * x + u, 2 ^ h * y + v, by omega, by omega, sum,
    by rw [append hu, wx], by rw [append hv, wy],
    low x u, low y v, az, az.add_left_cancel (by rw [sum]; exact hz)⟩

end GoldbachCircleToolkit.BinaryLayerResidue
