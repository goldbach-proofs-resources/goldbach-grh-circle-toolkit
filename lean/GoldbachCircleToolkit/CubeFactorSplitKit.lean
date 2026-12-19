/-
Copyright (c) 2026 ftxj. Released under Apache-2.0.

Cube thresholds for prime divisors and triples of factors.
The theorem rough_factor_split separates rough composites by their least
prime divisor. The theorem weight_sum_of_product_le normalizes the six
orders of a triple by counting positions, including repeated values.
-/
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum

namespace GoldbachCircleToolkit.CubeFactorSplitKit

/-- A composite below N whose prime divisors are all at least z. -/
def RoughComp (N z m : ℕ) : Prop :=
  2 ≤ m ∧ m < N ∧ ¬ m.Prime ∧ ∀ p : ℕ, p.Prime → p ∣ m → z ≤ p

/-- Equality at the cube threshold counts as small. -/
def HasSmall (N m : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p ^ 3 ≤ N

/-- A nondecreasing pair of large prime factors, allowing equal entries. -/
def LargePair (N z m : ℕ) (u : ℕ × ℕ) : Prop :=
  u.1.Prime ∧ u.2.Prime ∧ z ≤ u.1 ∧ u.1 ≤ u.2 ∧ u.1 * u.2 = m ∧ N < u.1 ^ 3

variable {N z m p q r s : ℕ}

/-- Checking the least prime divisor suffices to detect a small prime factor. -/
theorem small_iff (hm : 2 ≤ m) : HasSmall N m ↔ m.minFac ^ 3 ≤ N := by
  constructor
  · rintro ⟨p, hp, hd, hs⟩
    exact (Nat.pow_le_pow_left (Nat.minFac_le_of_dvd hp.two_le hd) 3).trans hs
  · exact fun h => ⟨m.minFac, Nat.minFac_prime (by omega), Nat.minFac_dvd m, h⟩

/-- The least prime divisor of a rough composite meets the cutoff. -/
theorem rough_min (h : RoughComp N z m) : z ≤ m.minFac := by
  have hm := h.1
  exact h.2.2.2 _ (Nat.minFac_prime (by omega)) (Nat.minFac_dvd m)

/-- The first branch has a canonical marked prime, even when there are many. -/
theorem marked (h : RoughComp N z m) (hs : HasSmall N m) :
    ∃ p a : ℕ, p.Prime ∧ z ≤ p ∧ p ^ 3 ≤ N ∧ p ≤ a ∧ p * a = m ∧
      ∀ r : ℕ, r.Prime → r ∣ a → p ≤ r := by
  have hm := h.1
  refine ⟨m.minFac, m / m.minFac, Nat.minFac_prime (by omega), rough_min h,
    (small_iff hm).mp hs, Nat.minFac_le_div (by omega) h.2.2.1,
    Nat.mul_div_cancel' (Nat.minFac_dvd m), ?_⟩
  intro r hr hd
  have dv : m / m.minFac ∣ m := ⟨m.minFac,
    (Nat.mul_div_cancel' (Nat.minFac_dvd m)).symm.trans (Nat.mul_comm _ _)⟩
  exact Nat.minFac_le_of_dvd hr.two_le (hd.trans dv)

/-- If the quotient were composite there would be three factors at least minFac. -/
theorem cofactor_prime (h : RoughComp N z m) (hs : ¬ HasSmall N m) :
    (m / m.minFac).Prime := by
  have hm := h.1
  have lt : N < m.minFac ^ 3 := lt_of_not_ge (fun x => hs ((small_iff hm).mpr x))
  let a := m / m.minFac
  have prod : m.minFac * a = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
  have hma : m.minFac ≤ a := Nat.minFac_le_div (by omega) h.2.2.1
  have hmp := (Nat.minFac_prime (by omega : m ≠ 1)).two_le
  have ha : 2 ≤ a := hmp.trans hma
  have dv : a ∣ m := ⟨m.minFac, prod.symm.trans (Nat.mul_comm _ _)⟩
  have hr := (Nat.minFac_prime (by omega : a ≠ 1)).two_le
  have le : m.minFac ≤ a.minFac :=
    Nat.minFac_le_of_dvd hr ((Nat.minFac_dvd a).trans dv)
  change a.Prime
  by_contra hn
  have le' : a.minFac ≤ a / a.minFac := Nat.minFac_le_div (by omega) hn
  have sq : m.minFac * m.minFac ≤ a :=
    (Nat.mul_le_mul le (le.trans le')).trans_eq (Nat.mul_div_cancel' (Nat.minFac_dvd a))
  have cube : m.minFac ^ 3 ≤ m := by
    rw [pow_succ, pow_two, Nat.mul_comm]
    exact (Nat.mul_le_mul_left _ sq).trans_eq prod
  exact (not_lt_of_ge cube) (h.2.1.trans lt)

/-- An ordered pair of prime factors is determined by its product. -/
theorem ordered_eq (hp : p.Prime) (hq : q.Prime) (hpq : p ≤ q) (he : p * q = m) :
    (p, q) = (m.minFac, m / m.minFac) := by
  subst m
  have hm : p * q ≠ 1 := by
    have := Nat.mul_le_mul hp.two_le hq.two_le
    omega
  have least : (p * q).minFac = p := by
    apply le_antisymm (Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p q))
    have hmin := Nat.minFac_prime hm
    rcases hmin.dvd_mul.mp (Nat.minFac_dvd (p * q)) with d | d
    · exact le_of_eq ((hp.eq_one_or_self_of_dvd _ d).resolve_left hmin.ne_one).symm
    · exact hpq.trans_eq ((hq.eq_one_or_self_of_dvd _ d).resolve_left hmin.ne_one).symm
  rw [least, Nat.mul_div_cancel_left _ hp.pos]

/-- The smaller entry is the least prime factor of the product. -/
theorem LargePair.eq_min_pair {u : ℕ × ℕ} (h : LargePair N z m u) :
    u = (m.minFac, m / m.minFac) :=
  ordered_eq h.1 h.2.1 h.2.2.2.1 h.2.2.2.2.1

/-- Any other factorization into two primes agrees up to swapping entries. -/
theorem LargePair.unordered {u : ℕ × ℕ} (h : LargePair N z m u)
    (hr : r.Prime) (hs : s.Prime) (he : r * s = m) :
    (r, s) = u ∨ (s, r) = u := by
  rcases le_total r s with h₁ | h₂
  · exact Or.inl ((ordered_eq hr hs h₁ he).trans h.eq_min_pair.symm)
  · exact Or.inr ((ordered_eq hs hr h₂ ((Nat.mul_comm _ _).trans he)).trans h.eq_min_pair.symm)

/-- A small prime divisor rules out every large pair. -/
theorem disjoint (h : RoughComp N z m) (hs : HasSmall N m) :
    ¬ ∃ u, LargePair N z m u := by
  rintro ⟨u, hu⟩
  have lt := hu.2.2.2.2.2
  rw [hu.eq_min_pair] at lt
  exact (not_lt_of_ge ((small_iff h.1).mp hs)) lt

/-- Absence of small factors characterizes the unique ordered large pair. -/
theorem large_iff (h : RoughComp N z m) :
    (∃! u, LargePair N z m u) ↔ ¬ HasSmall N m := by
  constructor
  · rintro ⟨u, hu, _⟩ hs
    exact disjoint h hs ⟨u, hu⟩
  · intro hs
    have hm := h.1
    refine ⟨(m.minFac, m / m.minFac), ?_, fun _ hu => hu.eq_min_pair⟩
    exact ⟨Nat.minFac_prime (by omega), cofactor_prime h hs, rough_min h,
      Nat.minFac_le_div (by omega) h.2.2.1, Nat.mul_div_cancel' (Nat.minFac_dvd m),
      lt_of_not_ge (fun x => hs ((small_iff hm).mpr x))⟩

/-- A rough composite either contains a small prime or has a unique ordered large pair. -/
theorem rough_factor_split (h : RoughComp N z m) :
    (HasSmall N m ∧ ¬ ∃ u, LargePair N z m u) ∨
    (¬ HasSmall N m ∧ ∃! u, LargePair N z m u) := by
  by_cases hs : HasSmall N m
  · exact .inl ⟨hs, disjoint h hs⟩
  · exact .inr ⟨hs, (large_iff h).mpr hs⟩

/-- A list of six permutations of positions, with multiplicity. -/
def orders (p q r : ℕ) : List (ℕ × ℕ × ℕ) :=
  [(p, q, r), (p, r, q), (q, p, r), (q, r, p), (r, p, q), (r, q, p)]

/-- Count positions whose entries have cube at most N, retaining repetitions. -/
def hits (N p q r : ℕ) : ℕ :=
  (if p ^ 3 ≤ N then 1 else 0) + (if q ^ 3 ≤ N then 1 else 0) +
  (if r ^ 3 ≤ N then 1 else 0)

/-- Allocate equal mass to every ordering whose first position is eligible. -/
noncomputable def weight (N : ℕ) (u : ℕ × ℕ × ℕ) : ℝ :=
  if u.1 ^ 3 ≤ N then 1 / (2 * (hits N u.1 u.2.1 u.2.2 : ℝ)) else 0

/-- Each eligible position appears first twice among the six orders. -/
theorem weight_sum_of_hits_pos (hh : 0 < hits N p q r) :
    ((orders p q r).map (weight N)).sum = 1 := by
  by_cases hp : p ^ 3 ≤ N <;> by_cases hq : q ^ 3 ≤ N <;> by_cases hr : r ^ 3 ≤ N <;>
    norm_num [hits, hp, hq, hr] at hh
  all_goals norm_num [hits, orders, weight, hp, hq, hr]

/-- The least of the three entries has cube at most the product. -/
theorem hits_pos_of_product_le (h : p * q * r ≤ N) : 0 < hits N p q r := by
  have cube (t : ℕ) (a : t ≤ p) (b : t ≤ q) (c : t ≤ r) : t ^ 3 ≤ N := by
    rw [pow_succ, pow_two]
    exact (Nat.mul_le_mul (Nat.mul_le_mul a b) c).trans h
  unfold hits
  by_cases hp : p ^ 3 ≤ N
  · simp only [hp, ↓reduceIte]; omega
  by_cases hq : q ^ 3 ≤ N
  · simp only [hq, ↓reduceIte]; omega
  have hr : r ^ 3 ≤ N := by
    rcases le_total p q with a | a
    · have b : r ≤ p := le_of_not_ge (fun c => hp (cube p le_rfl a c))
      exact cube r b (b.trans a) le_rfl
    · have b : r ≤ q := le_of_not_ge (fun c => hq (cube q a le_rfl c))
      exact cube r (b.trans a) b le_rfl
  simp only [hr, ↓reduceIte]
  omega

/-- The weights sum to one for any triple with product at most N. -/
theorem weight_sum_of_product_le (h : p * q * r ≤ N) : ((orders p q r).map (weight N)).sum = 1 :=
  weight_sum_of_hits_pos (hits_pos_of_product_le h)

end GoldbachCircleToolkit.CubeFactorSplitKit
