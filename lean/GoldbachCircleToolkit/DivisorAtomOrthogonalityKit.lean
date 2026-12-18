/- Copyright (c) 2026 Asaiuta. Released under Apache-2.0. -/
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic

/-!
# Divisor-Atom Orthogonality, Möbius Prefix Reversal, and Order-Blind Detector Bounds

Finite combinatorial orthogonality and minimax detector bounds organized in four parts:

1. **3-Bit Boolean Cube Alternating Functional** (`alt`, `ignoresOne`,
   `alt_ignoresOne`, `alt_shell`, `alt_selector`): any 3-variable function
   independent of at least one Boolean coordinate is annihilated by the
   alternating cube functional `alt`, and so is any finite linear combination
   of such functions, while a signed parity selector achieves `≥ 4 * t`.
2. **5-Point Signed Divisor Atom** (`small_divisor`, `hit`, `atom`, `atom_hit`,
   `atom_shell`, `atom_selector`): for primes `a < b < c` with `Q < a * b` and
   replacement primes `p, r, t, z > Q`, the 5-point signed functional
   `f(a*b*c) - f(a*p) - f(b*r) - f(c*t) + 2 * f(z)` annihilates every
   divisibility indicator `hit d` with `0 < d ≤ Q`.
3. **Möbius Threshold-Jump Complement and Prefix Reversal** (`jump_complement`,
   `signed_prefix`, `prefix_le_cutoff`): exact complementarity of strict and
   non-strict divisor threshold sums of `μ(e)` and summation-order exchange for
   weighted prefix sums.
4. **Order-Blind 2-Color Detector Minimax Bound & Quadratic Band Collision**
   (`detect`, `mixed`, `least_hit_upper`, `mixed_cost_optimal`, `band_collision`,
   `sum_le_of_least_hit_upper`): pointwise upper envelope with error `1 / 2` on
   mixed occurrences, proof that `1 / 2` is minimax optimal, and a quadratic
   pair-charge bound for multi-factor bands.

Pure Mathlib (`Lean 4.36.0`), zero `sorry`, standard axioms only.
-/

open Finset ArithmeticFunction

noncomputable section

namespace GoldbachCircleToolkit.DivisorAtomOrthogonality

/-! ### Part 1: 3-Bit Boolean Cube Alternating Functional -/

/-- Alternating sum over the 3-dimensional Boolean cube `{false, true}³`. -/
def alt (f : Bool → Bool → Bool → ℝ) : ℝ :=
  f true true true - f true true false -
  f true false true + f true false false -
  f false true true + f false true false +
  f false false true - f false false false

/-- Predicate asserting that `f` is independent of at least one of its three Boolean arguments. -/
def ignoresOne (f : Bool → Bool → Bool → ℝ) : Prop :=
  (∀ j k, f true j k = f false j k) ∨
  (∀ i k, f i true k = f i false k) ∨
  (∀ i j, f i j true = f i j false)

/-- Any function ignoring at least one coordinate is annihilated by `alt`. -/
theorem alt_ignoresOne {f : Bool → Bool → Bool → ℝ}
    (h : ignoresOne f) : alt f = 0 := by
  rcases h with h | h | h <;> simp only [alt, h] <;> ring

/-- Any finite linear combination of functions ignoring a coordinate is annihilated by `alt`. -/
theorem alt_shell {D : Finset ℕ}
    (f : ℕ → Bool → Bool → Bool → ℝ) (a : ℕ → ℝ)
    (h : ∀ d ∈ D, ignoresOne (f d)) :
    alt (fun i j k => ∑ d ∈ D, a d * f d i j k) = 0 := by
  calc
    _ = ∑ d ∈ D, a d * alt (f d) := by
      unfold alt
      simp only [← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun d _ => by ring
    _ = 0 := sum_eq_zero fun d hd =>
      by rw [alt_ignoresOne (h d hd), mul_zero]

/-- Lower bound on `alt` for a signed parity selector supported on `i = true`. -/
theorem alt_selector (w : Bool → Bool → ℝ) {t : ℝ}
    (h : ∀ j k, t ≤ w j k) :
    4 * t ≤ alt (fun i j k =>
      if i then (if j = k then w j k else -w j k) else 0) := by
  simp [alt]
  linarith [h true true, h true false, h false true, h false false]

/-! ### Part 2: 5-Point Signed Divisor Atom -/

private theorem dvd_mul_prime_cases {d a b : ℕ} (ha : a.Prime) (hd : d ∣ a * b) :
    d ∣ b ∨ ∃ k, d = a * k ∧ k ∣ b := by
  by_cases h : a ∣ d
  · obtain ⟨k, rfl⟩ := h
    exact Or.inr ⟨k, rfl, Nat.dvd_of_mul_dvd_mul_left ha.pos hd⟩
  · exact Or.inl ((ha.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_left hd)

private theorem pair_cases {d a b : ℕ} (ha : a.Prime) (hb : b.Prime)
    (hd : d ∣ a * b) : d = 1 ∨ d = a ∨ d = b ∨ d = a * b := by
  rcases dvd_mul_prime_cases ha hd with h | ⟨k, rfl, h⟩
  · rcases (Nat.dvd_prime hb).mp h with rfl | rfl <;> simp
  · rcases (Nat.dvd_prime hb).mp h with rfl | rfl <;> simp

/-- Every divisor `d ≤ Q` of a product of three primes `a * (b * c)` with pairwise products
exceeding `Q` must be `1`, `a`, `b`, or `c`. -/
theorem small_divisor {d Q a b c : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hab : Q < a * b) (hac : Q < a * c) (hbc : Q < b * c)
    (hd : d ≤ Q) (h : d ∣ a * (b * c)) : d = 1 ∨ d = a ∨ d = b ∨ d = c := by
  rcases dvd_mul_prime_cases ha h with h' | ⟨k, rfl, h'⟩
  · rcases pair_cases hb hc h' with h1 | h1 | h1 | h1 <;> omega
  · have hbig : Q < a * (b * c) :=
      hbc.trans_le (Nat.le_mul_of_pos_left _ ha.pos)
    rcases pair_cases hb hc h' with rfl | rfl | rfl | rfl
    · simp
    all_goals omega

/-- Divisibility indicator `1_{d ∣ n}` valued in `ℝ`. -/
def hit (d n : ℕ) : ℝ := if d ∣ n then 1 else 0

private theorem hit_mul_large_prime {d Q a p : ℕ} (hp : p.Prime) (hl : Q < p)
    (hd : d ≤ Q) (hpos : 0 < d) : hit d (a * p) = hit d a := by
  have h : ¬ p ∣ d := fun h => (Nat.le_of_dvd hpos h).not_gt (hd.trans_lt hl)
  simp only [hit, (hp.coprime_iff_not_dvd.mpr h).symm.dvd_mul_right]

/-- Five-point signed divisor atom: one prime triple, one large-prime replacement per factor,
and a double compensating point. -/
def atom (a b c p r t z : ℕ) (f : ℕ → ℝ) : ℝ :=
  f (a * (b * c)) - f (a * p) - f (b * r) - f (c * t) + 2 * f z

/-- Exact annihilation of every small divisibility indicator `hit d` (`0 < d ≤ Q`) by `atom`. -/
theorem atom_hit {Q a b c p r t z d : ℕ}
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hab : a < b) (hbc : b < c)
    (hl : Q < a * b) (hp : p.Prime) (hr : r.Prime) (ht : t.Prime) (hz : z.Prime)
    (lp : Q < p) (lr : Q < r) (lt : Q < t) (lz : Q < z)
    (hpos : 0 < d) (hd : d ≤ Q) : atom a b c p r t z (hit d) = 0 := by
  have h₁ := hl.trans_le (Nat.mul_le_mul_left a hbc.le)
  have h₂ := h₁.trans_le (Nat.mul_le_mul_right c hab.le)
  have tri : d ∣ a * (b * c) ↔ d = 1 ∨ d = a ∨ d = b ∨ d = c := by
    refine ⟨small_divisor ha hb hc hl h₁ h₂ hd, ?_⟩
    rintro (rfl | rfl | rfl | rfl)
    · exact one_dvd _
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    · exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  unfold atom
  rw [hit_mul_large_prime hp lp hd hpos, hit_mul_large_prime hr lr hd hpos,
    hit_mul_large_prime ht lt hd hpos]
  simp only [hit, tri, Nat.dvd_prime ha, Nat.dvd_prime hb, Nat.dvd_prime hc,
    Nat.dvd_prime hz, (hd.trans_lt lz).ne, or_false]
  by_cases h : d = 1
  · norm_num [h]
  simp only [h, false_or]
  split_ifs <;> norm_num
  all_goals omega

/-- Annihilation by `atom` extends to any finite linear combination of annihilated indicators. -/
theorem atom_shell {a b c p r t z : ℕ} (D : Finset ℕ) (w : ℕ → ℝ)
    (h : ∀ d ∈ D, atom a b c p r t z (hit d) = 0) :
    atom a b c p r t z (fun n => ∑ d ∈ D, w d * hit d n) = 0 := by
  calc
    _ = ∑ d ∈ D, w d * atom a b c p r t z (hit d) := by
      unfold atom
      simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun d _ => by ring
    _ = 0 := sum_eq_zero fun d hd => by rw [h d hd, mul_zero]

/-- Lower bound on `atom` evaluated at a signed test function separating `a * (b * c)` from `a * p`. -/
theorem atom_selector {a b c p r t z : ℕ} (v : ℕ → ℝ) (l : ℝ)
    (h : l ≤ v (a * (b * c))) (hp : v (a * p) ≤ -l)
    (hr : v (b * r) = 0) (ht : v (c * t) = 0) (hz : v z = 0) :
    2 * l ≤ atom a b c p r t z v := by
  unfold atom
  linarith

/-! ### Part 3: Möbius Threshold-Jump Complement and Prefix Reversal -/

/-- Exact complementarity of strict and non-strict divisor threshold sums of `moebius`. -/
theorem jump_complement {u : ℕ} (hu : 0 < u) (H v : ℕ) :
    (∑ e ∈ u.divisors, if H * e < u * v then moebius e else 0) +
      (∑ e ∈ u.divisors, if v ≤ H * e / u then moebius e else 0) =
        (if u = 1 then (1 : ℤ) else 0) := by
  rw [← sum_add_distrib]
  calc
    _ = ∑ e ∈ u.divisors, moebius e := by
      refine sum_congr rfl fun e _ => ?_
      simp only [Nat.le_div_iff_mul_le hu, Nat.mul_comm v u]
      rcases lt_or_ge (H * e) (u * v) with h | h
      · simp [h, h.not_ge]
      · simp [h, h.not_gt]
    _ = _ := by
      rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, ArithmeticFunction.one_apply]

/-- Summation-order reversal converting a weighted strict-threshold Möbius sum (for `u > 1`)
into a negated divisor-weighted sum of prefix sums up to `H * e / u`. -/
theorem signed_prefix {u : ℕ} (hu : 1 < u) (H : ℕ) (V : Finset ℕ) (w : ℕ → ℝ) :
    (∑ v ∈ V, w v * ((∑ e ∈ u.divisors, if H * e < u * v then moebius e else 0 : ℤ) : ℝ)) =
      -∑ e ∈ u.divisors, (moebius e : ℝ) * (∑ v ∈ V with v ≤ H * e / u, w v) := by
  simp only [sum_filter, mul_sum]
  rw [sum_comm (s := u.divisors), ← sum_neg_distrib]
  refine sum_congr rfl fun v _ => ?_
  have hj := jump_complement (show 0 < u by omega) H v
  rw [ite_eq_right hu.ne', ← eq_neg_iff_add_eq_zero] at hj
  rw [hj, Int.cast_neg, Int.cast_sum, mul_neg, mul_sum]
  congr 1
  refine sum_congr rfl fun e _ => ?_
  split <;> simp [mul_comm]

/-- Every divisor-scaled prefix cutoff `H * e / u` (`e ∣ u`, `u ≠ 0`) is at most `H`. -/
theorem prefix_le_cutoff {u e : ℕ} (he : e ∈ u.divisors) (H : ℕ) :
    H * e / u ≤ H := by
  obtain ⟨hd, hn⟩ := Nat.mem_divisors.mp he
  have hp := Nat.pos_of_ne_zero hn
  calc
    _ ≤ H * u / u := Nat.div_le_div_right (Nat.mul_le_mul_left H (Nat.le_of_dvd hp hd))
    _ = H := Nat.mul_div_cancel H hp

/-! ### Part 4: Order-Blind 2-Color Detector Minimax Optimality and Band Collision -/

/-- Order-blind detector knowing only whether each color occurs (`inside`, `outside`). -/
def detect (inside outside : Bool) : ℝ :=
  ((if inside then 1 else 0) + (if inside && !outside then 1 else 0)) / 2

/-- Mixed-occurrence indicator: `1` when both colors are present, `0` otherwise. -/
def mixed (inside outside : Bool) : ℝ :=
  if inside && outside then 1 else 0

/-- Pointwise upper envelope for a signed indicator of `leastInside` using the order-blind
detector `detect` plus a `1 / 2` penalty on mixed occurrences. -/
theorem least_hit_upper (inside outside leastInside : Bool) (a : ℝ)
    (hlo : -1 ≤ a) (hhi : a ≤ 1)
    (hi : leastInside = true → inside = true)
    (ho : leastInside = false → inside = true → outside = true) :
    (if leastInside then a else 0) ≤ a * detect inside outside + mixed inside outside / 2 := by
  cases inside <;> cases outside <;> cases leastInside <;>
    simp [detect, mixed] at hi ho ⊢ <;> linarith

/-- Minimax optimality of the `1 / 2` penalty: if both orders and signs are admissible,
no order-blind detector incurs error less than `1 / 2`. -/
theorem mixed_cost_optimal (x error : ℝ)
    (hfirst : 1 ≤ x + error) (hsecond : 0 ≤ -x + error) :
    1 / 2 ≤ error := by linarith

/-- Quadratic band-collision envelope: for `r ≥ 2` total factors of which `k ≤ r` lie in the
target band and any `a ∈ [-1, 1]`, charging `1 / 2` per unordered pair gives
`(if leastInside then a else 0) ≤ a * k / 2 + r * (r - 1) / 4`. -/
theorem band_collision (r k : ℕ) (leastInside : Bool) (a : ℝ)
    (hr : 2 ≤ r) (hk : k ≤ r) (hlo : -1 ≤ a) (hhi : a ≤ 1)
    (hi : leastInside = true → 1 ≤ k)
    (ho : leastInside = false → k < r) :
    (if leastInside then a else 0) ≤ a * (k : ℝ) / 2 + (r : ℝ) * ((r : ℝ) - 1) / 4 := by
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hk' : (k : ℝ) ≤ r := by exact_mod_cast hk
  have hkn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hgap : ((r : ℝ) - 1) / 2 ≤ (r : ℝ) * ((r : ℝ) - 1) / 4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hr') (show 0 ≤ (r : ℝ) - 1 by linarith)]
  cases leastInside with
  | false =>
    have hlt : k + 1 ≤ r := ho rfl
    have hlt' : (k : ℝ) + 1 ≤ r := by exact_mod_cast hlt
    simp only [Bool.false_eq_true, ite_false]
    nlinarith [mul_nonneg (show 0 ≤ a + 1 by linarith) hkn, hgap]
  | true =>
    have hpos : (1 : ℝ) ≤ k := by exact_mod_cast hi rfl
    simp only [ite_true]
    rcases le_or_gt (k : ℝ) 2 with h | h
    · have hhalf : (1 : ℝ) / 2 ≤ (r : ℝ) * ((r : ℝ) - 1) / 4 := by
        nlinarith [mul_nonneg (show 0 ≤ (r : ℝ) - 2 by linarith)
          (show 0 ≤ (r : ℝ) + 1 by positivity)]
      nlinarith [mul_nonneg (show 0 ≤ 1 - a by linarith)
        (show 0 ≤ 2 - (k : ℝ) by linarith)]
    · nlinarith [mul_nonneg (show 0 ≤ a + 1 by linarith)
        (show 0 ≤ (k : ℝ) - 2 by linarith)]

/-- Finite-sum aggregation of `least_hit_upper` over an arbitrary index set `s`. -/
theorem sum_le_of_least_hit_upper {α : Type*} (s : Finset α)
    (inside outside leastInside : α → Bool) (a : α → ℝ)
    (hlo : ∀ x ∈ s, -1 ≤ a x) (hhi : ∀ x ∈ s, a x ≤ 1)
    (hi : ∀ x ∈ s, leastInside x = true → inside x = true)
    (ho : ∀ x ∈ s, leastInside x = false → inside x = true → outside x = true) :
    (∑ x ∈ s, if leastInside x then a x else 0) ≤
      ∑ x ∈ s, (a x * detect (inside x) (outside x) + mixed (inside x) (outside x) / 2) := by
  exact sum_le_sum fun x hx =>
    least_hit_upper _ _ _ _ (hlo x hx) (hhi x hx) (hi x hx) (ho x hx)

end GoldbachCircleToolkit.DivisorAtomOrthogonality
