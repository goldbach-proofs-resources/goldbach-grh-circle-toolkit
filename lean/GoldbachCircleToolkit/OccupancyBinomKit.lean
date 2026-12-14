import Mathlib

/-!
# Fibres of a finite map: counts, collision pairs, balance, tangent bounds and affine fibres

For a map `h : Fin n → Fin m` the fibres `{x | h x = y}` partition `Fin n`, so their cardinalities
sum to `n` (`sum_fiber_card`), and the number of ordered pairs `z` with `z.1 ≠ z.2` and
`h z.1 = h z.2` is the sum of `size y * (size y - 1)` over the fibres
(`collisionPairs_eq_sum_mul_pred`).

For `h : Fin (q ^ 2) → Fin q`, Cauchy–Schwarz on the fibre sizes gives the collision lower bound
`q ^ 2 * (q - 1) ≤ #pairs` (`collisionPairs_lower_bound`), and equality holds exactly when every
fibre is balanced, that is, has `q` elements (`balanced_iff_all_fibers_eq`).  A profile whose
entries are all `k` or `k + 1` has total `q * k` plus the number of the larger entries
(`fiber_profile_sum`), and moving one element from a larger part to a smaller one strictly lowers
the sum of the squares of the parts (`balance_step_energy_lt`).

Pascal's rule telescopes into the two tangent bounds of the binomial coefficients
(`choose_tangent_lower`, `choose_tangent_upper`), and their pointwise form, summed over a finite
index set, is `choose_tangent_aggregate`.

Over `ZMod p` with `p` prime, the affine fibre `a * x + b * y + c = v` has exactly `p` points as
soon as `(a, b) ≠ (0, 0)` (`affineFibre_card`); when both coefficients are nonzero, two distinct
points of one fibre differ in both coordinates (`affineCollision_distinct_coords`), and the
coordinate shift `(x, y) ↦ (x + b, y - a)` moves every point while preserving the value of the
left-hand side (`affineShift_moves_and_preserves`).

The twelve public statements and the private helpers that carry their proofs are **adapted**, with
their proofs, from a workspace-local Apache-2.0 Lean formalisation; see
`docs/attribution.d/OccupancyBinomKit.md` for the per-declaration correspondence.
-/

namespace GoldbachCircleToolkit.OccupancyBinom

open Finset

/-! ### Fibres of a map between finite types -/

/-- The fibres of a map `Fin n → Fin m` partition `Fin n`: their cardinalities sum to `n`. -/
theorem sum_fiber_card (n m : ℕ) (h : Fin n → Fin m) :
    (∑ y : Fin m, ((Finset.univ : Finset (Fin n)).filter (fun x => h x = y)).card) = n := by
  have hfib := Finset.card_eq_sum_card_fiberwise (f := h)
    (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset (Fin m)))
    (fun x _ => Finset.mem_univ (h x))
  simpa using hfib.symm

/-- Reads the collision pairs fibre by fibre: over one fibre the pairs of distinct elements are the
off-diagonal pairs, and there are `size * (size - 1)` of them.  This is the private workhorse of
`collisionPairs_eq_sum_mul_pred`. -/
private theorem fiberwise_offDiag_card (n m : ℕ) (h : Fin n → Fin m) :
    ((Finset.univ : Finset (Fin n × Fin n)).filter
        (fun z => z.1 ≠ z.2 ∧ h z.1 = h z.2)).card
      = ∑ y : Fin m, ((Finset.univ : Finset (Fin n)).filter (fun x => h x = y)).card *
          (((Finset.univ : Finset (Fin n)).filter (fun x => h x = y)).card - 1) := by
  have hfib := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Fin n × Fin n)).filter (fun z => z.1 ≠ z.2 ∧ h z.1 = h z.2))
    (t := (Finset.univ : Finset (Fin m)))
    (f := fun z : Fin n × Fin n => h z.1)
    (fun z _ => Finset.mem_univ _)
  rw [hfib]
  apply Finset.sum_congr rfl
  intro y _
  have hoff : (((Finset.univ : Finset (Fin n × Fin n)).filter
        (fun z => z.1 ≠ z.2 ∧ h z.1 = h z.2)).filter (fun z => h z.1 = y)).card
      = ((Finset.univ : Finset (Fin n)).filter (fun x => h x = y)).card *
          (((Finset.univ : Finset (Fin n)).filter (fun x => h x = y)).card - 1) := by
    have hset : (((Finset.univ : Finset (Fin n × Fin n)).filter
          (fun z => z.1 ≠ z.2 ∧ h z.1 = h z.2)).filter (fun z => h z.1 = y))
        = ((Finset.univ : Finset (Fin n)).filter (fun x => h x = y)).offDiag := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_offDiag]
      constructor
      · rintro ⟨⟨hne, heq⟩, hy⟩
        exact ⟨hy, by rw [← heq, hy], hne⟩
      · rintro ⟨h1, h2, hne⟩
        exact ⟨⟨hne, by rw [h1, h2]⟩, h1⟩
    rw [hset, Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
  exact hoff

/-- The number of ordered pairs of distinct arguments with equal image is the fibre sum
`∑ y, size y * (size y - 1)`. -/
theorem collisionPairs_eq_sum_mul_pred (n m : ℕ) (h : Fin n → Fin m) :
    ((Finset.univ : Finset (Fin n × Fin n)).filter
        (fun z => z.1 ≠ z.2 ∧ h z.1 = h z.2)).card
      = ∑ y : Fin m, ((Finset.univ : Finset (Fin n)).filter (fun x => h x = y)).card *
          (((Finset.univ : Finset (Fin n)).filter (fun x => h x = y)).card - 1) :=
  fiberwise_offDiag_card n m h

/-! ### The balanced minimum and its equality case -/

/-- A natural number is at most its square.  Private, and used to split `size ^ 2 - size` into
`size * (size - 1)`. -/
private lemma le_mul_self (c : ℕ) : c ≤ c ^ 2 := by
  simpa only [pow_two] using Nat.le_mul_self c

/-- `∑ y, size y * (size y - 1) = ∑ y, size y ^ 2 - q ^ 2` for a profile of total `q ^ 2`, the
identity that turns the Cauchy–Schwarz bound into a collision bound. -/
private theorem sum_tsub_size_eq_pairs (q : ℕ) (s : Fin q → ℕ)
    (hsum : ∑ y : Fin q, s y = q ^ 2) :
    ∑ y : Fin q, s y * (s y - 1) = (∑ y : Fin q, s y ^ 2) - q ^ 2 := by
  have hle : ∀ y ∈ (Finset.univ : Finset (Fin q)), s y ≤ s y ^ 2 := by
    intro y _
    exact le_mul_self (s y)
  have hsplit : ∑ y : Fin q, (s y ^ 2 - s y)
      = (∑ y : Fin q, s y ^ 2) - ∑ y : Fin q, s y :=
    Finset.sum_tsub_distrib (Finset.univ : Finset (Fin q)) hle
  have hterm : ∑ y : Fin q, s y * (s y - 1) = ∑ y : Fin q, (s y ^ 2 - s y) := by
    apply Finset.sum_congr rfl
    intro y _
    rw [Nat.mul_sub_left_distrib, mul_one, pow_two]
  rw [hterm, hsplit, hsum]

/-- If the fibre sizes of `h : Fin (q ^ 2) → Fin q` total `q ^ 2`, then they collide at least
`q ^ 2 * (q - 1)` times: this is Cauchy–Schwarz, `(∑ size) ^ 2 ≤ q * ∑ size ^ 2`. -/
theorem collisionPairs_lower_bound (q : ℕ) (h : Fin (q ^ 2) → Fin q) (hq : 2 ≤ q) :
    q ^ 2 * (q - 1) ≤
      ((Finset.univ : Finset (Fin (q ^ 2) × Fin (q ^ 2))).filter
        (fun z => z.1 ≠ z.2 ∧ h z.1 = h z.2)).card := by
  rw [fiberwise_offDiag_card]
  have hsum : ∑ y : Fin q, ((Finset.univ : Finset (Fin (q ^ 2))).filter (fun x => h x = y)).card
      = q ^ 2 := sum_fiber_card (q ^ 2) q h
  have hq0 : 0 < q := by omega
  have hX : q ^ 3 ≤ ∑ y : Fin q,
      ((Finset.univ : Finset (Fin (q ^ 2))).filter (fun x => h x = y)).card ^ 2 := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin q)))
      (f := fun y : Fin q => ((Finset.univ : Finset (Fin (q ^ 2))).filter (fun x => h x = y)).card)
    rw [hsum, Finset.card_univ, Fintype.card_fin] at hcs
    have hpq : (q ^ 2) ^ 2 = q * q ^ 3 := by ring
    rw [hpq] at hcs
    exact Nat.le_of_mul_le_mul_left hcs hq0
  have hpairs := sum_tsub_size_eq_pairs q
    (fun y : Fin q => ((Finset.univ : Finset (Fin (q ^ 2))).filter (fun x => h x = y)).card) hsum
  calc q ^ 2 * (q - 1) = q ^ 3 - q ^ 2 := by
        rw [show q ^ 3 = q ^ 2 * q by ring, Nat.mul_sub_left_distrib, mul_one]
    _ ≤ (∑ y : Fin q,
          ((Finset.univ : Finset (Fin (q ^ 2))).filter (fun x => h x = y)).card ^ 2) - q ^ 2 :=
        Nat.sub_le_sub_right hX (q ^ 2)
    _ = ∑ y : Fin q, ((Finset.univ : Finset (Fin (q ^ 2))).filter (fun x => h x = y)).card *
          (((Finset.univ : Finset (Fin (q ^ 2))).filter (fun x => h x = y)).card - 1) :=
        hpairs.symm

/-- The variance of a profile of total `q ^ 2` and square sum `q ^ 3` vanishes.  Private; the
integer cast is taken so that the sum of squares can be read in `ℤ`. -/
private theorem var_sum_eq_zero (q : ℕ) (s : Fin q → ℕ)
    (hsum : ∑ y : Fin q, s y = q ^ 2)
    (hX3 : ∑ y : Fin q, s y ^ 2 = q ^ 3) :
    ∑ y : Fin q, (((s y : ℤ) - (q : ℤ)) ^ 2) = 0 := by
  have hterm : ∑ y : Fin q, (((s y : ℤ) - (q : ℤ)) ^ 2)
      = ∑ y : Fin q, ((s y : ℤ) ^ 2 - 2 * (q : ℤ) * (s y : ℤ) + (q : ℤ) ^ 2) :=
    Finset.sum_congr rfl (fun y _ => by ring)
  rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hcast : ∑ y : Fin q, (s y : ℤ) ^ 2 = ((∑ y : Fin q, s y ^ 2 : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl (fun y _ => (Nat.cast_pow (s y) 2).symm)
  have hA : ∑ y : Fin q, (s y : ℤ) ^ 2 = (q : ℤ) ^ 3 := by
    rw [hcast, hX3, Nat.cast_pow]
  have hB : ∑ y : Fin q, 2 * (q : ℤ) * (s y : ℤ) = 2 * (q : ℤ) * (q : ℤ) ^ 2 := by
    rw [← Finset.mul_sum, ← Nat.cast_sum, hsum, Nat.cast_pow]
  have hC : ∑ y : Fin q, (q : ℤ) ^ 2 = (q : ℤ) * (q : ℤ) ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp only [nsmul_eq_mul]
  rw [hA, hB, hC]
  ring

/-- Equality in the collision lower bound forces every fibre to be balanced. -/
private theorem fibers_const_of_collision_max (q : ℕ) (s : Fin q → ℕ) (hq : 2 ≤ q)
    (hsum : ∑ y : Fin q, s y = q ^ 2)
    (hp : ∑ y : Fin q, s y * (s y - 1) = q ^ 2 * (q - 1)) :
    ∀ y, s y = q := by
  have hq0 : 0 < q := by omega
  have hX2 := sum_tsub_size_eq_pairs q s hsum
  have hXge : q ^ 2 ≤ ∑ y : Fin q, s y ^ 2 := by
    rw [← hsum]
    exact Finset.sum_le_sum (fun y _ => le_mul_self (s y))
  have hqq : q ^ 2 * (q - 1) + q ^ 2 = q ^ 3 := by
    have hstep : (q - 1) + 1 = q := Nat.sub_add_cancel (by omega : 1 ≤ q)
    calc q ^ 2 * (q - 1) + q ^ 2 = q ^ 2 * ((q - 1) + 1) := by ring
      _ = q ^ 2 * q := by rw [hstep]
      _ = q ^ 3 := by ring
  have hX3 : ∑ y : Fin q, s y ^ 2 = q ^ 3 := by
    have h1 : ∑ y : Fin q, s y ^ 2 = ((∑ y : Fin q, s y ^ 2) - q ^ 2) + q ^ 2 :=
      (Nat.sub_add_cancel hXge).symm
    rw [h1, ← hX2, hp]
    exact hqq
  have hvar := var_sum_eq_zero q s hsum hX3
  have hzero : ∀ y ∈ (Finset.univ : Finset (Fin q)), (s y : ℤ) - (q : ℤ) = 0 :=
    (Finset.sum_sq_eq_zero_iff (s := (Finset.univ : Finset (Fin q)))
      (f := fun y : Fin q => ((s y : ℤ) - (q : ℤ)))).mp hvar
  intro y
  have h3 : (s y : ℤ) = (q : ℤ) := sub_eq_zero.mp (hzero y (Finset.mem_univ y))
  exact Nat.cast_injective h3

/-- A balanced profile attains equality in the collision lower bound. -/
private theorem fibers_const_imp_collision_max (q : ℕ) (s : Fin q → ℕ)
    (hall : ∀ y, s y = q) :
    ∑ y : Fin q, s y * (s y - 1) = q ^ 2 * (q - 1) := by
  have h1 : ∀ y ∈ (Finset.univ : Finset (Fin q)), s y * (s y - 1) = q * (q - 1) := by
    intro y _
    rw [hall y]
  have h2 : ∑ y : Fin q, s y * (s y - 1) = ∑ y : Fin q, q * (q - 1) :=
    Finset.sum_congr rfl h1
  rw [h2]
  rw [Finset.sum_const_nat (m := q * (q - 1)) (fun _ _ => rfl)]
  rw [Finset.card_univ, Fintype.card_fin]
  ring

/-- The collision count of `h : Fin (q ^ 2) → Fin q` is minimal exactly when all fibres are
balanced: `#pairs = q ^ 2 * (q - 1)` if and only if every fibre has `q` elements. -/
theorem balanced_iff_all_fibers_eq (q : ℕ) (h : Fin (q ^ 2) → Fin q) (hq : 2 ≤ q) :
    ((Finset.univ : Finset (Fin (q ^ 2) × Fin (q ^ 2))).filter
        (fun z => z.1 ≠ z.2 ∧ h z.1 = h z.2)).card = q ^ 2 * (q - 1) ↔
      ∀ y : Fin q, ((Finset.univ : Finset (Fin (q ^ 2))).filter (fun x => h x = y)).card = q := by
  constructor
  · intro hp
    rw [fiberwise_offDiag_card] at hp
    exact fibers_const_of_collision_max q
      (fun y : Fin q => ((Finset.univ : Finset (Fin (q ^ 2))).filter (fun x => h x = y)).card)
      hq (sum_fiber_card (q ^ 2) q h) hp
  · intro hy
    rw [fiberwise_offDiag_card]
    exact fibers_const_imp_collision_max q
      (fun y : Fin q => ((Finset.univ : Finset (Fin (q ^ 2))).filter (fun x => h x = y)).card) hy

/-! ### Profiles with two adjacent levels -/

/-- A profile whose entries are all `k` or `k + 1` has total `q * k` plus the number of the larger
entries. -/
theorem fiber_profile_sum (q k : ℕ) (b : Fin q → ℕ) (hb : ∀ i, b i = k ∨ b i = k + 1) :
    (∑ i : Fin q, b i) = q * k + ((Finset.univ : Finset (Fin q)).filter (fun i => b i = k + 1)).card := by
  have key : ∀ i : Fin q, b i = k + (if b i = k + 1 then 1 else 0) := by
    intro i
    rcases hb i with h | h
    · rw [h]
      simp
    · rw [h]
      simp
  have hsum : (∑ i : Fin q, b i) = ∑ i : Fin q, (k + (if b i = k + 1 then 1 else 0)) :=
    Finset.sum_congr rfl (fun i _ => key i)
  have hsplit : (∑ i : Fin q, (k + (if b i = k + 1 then 1 else 0)))
      = (∑ i : Fin q, k) + ∑ i : Fin q, (if b i = k + 1 then 1 else 0) :=
    Finset.sum_add_distrib
  have hk : (∑ i : Fin q, k) = q * k := by
    rw [Finset.sum_const_nat (m := k) (fun i _ => rfl), Finset.card_univ, Fintype.card_fin]
  have hcard : (∑ i : Fin q, (if b i = k + 1 then 1 else 0))
      = ((Finset.univ : Finset (Fin q)).filter (fun i => b i = k + 1)).card := by
    rw [Finset.card_filter]
  rw [hsum, hsplit, hk, hcard]

/-- Moving one element from the larger part to the smaller one strictly lowers the sum of the
squares of a two-part profile. -/
theorem balance_step_energy_lt (a b : ℕ) (h : b < a) :
    a ^ 2 + (b + 1) ^ 2 < (a + 1) ^ 2 + b ^ 2 := by
  nlinarith

/-! ### Tangent bounds for binomial coefficients -/

/-- Pascal's rule, in the form used by the telescoping sums below. -/
private lemma pascal (j k : ℕ) (hk : 1 ≤ k) :
    (j + 1).choose k = j.choose k + j.choose (k - 1) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  have h := Nat.choose_succ_succ j k'
  rw [Nat.add_comm] at h
  simpa using h

/-- Telescoped lower tangent bound: `C(m+r, k) ≤ C(m, k) + r * C(m+r, k-1)`. -/
private lemma tangent_left (k m r : ℕ) (hk : 1 ≤ k) :
    (m + r).choose k ≤ m.choose k + r * (m + r).choose (k - 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hstep : m + (r + 1) = m + r + 1 := by omega
    rw [hstep]
    have hp : (m + r + 1).choose k = (m + r).choose k + (m + r).choose (k - 1) :=
      pascal (m + r) k hk
    have hmono : (m + r).choose (k - 1) ≤ (m + r + 1).choose (k - 1) :=
      Nat.choose_le_choose _ (by omega)
    have hkey : r * (m + r).choose (k - 1) + (m + r).choose (k - 1)
        = (r + 1) * (m + r).choose (k - 1) := by
      rw [Nat.succ_mul]
    calc (m + r + 1).choose k = (m + r).choose k + (m + r).choose (k - 1) := hp
      _ ≤ (m.choose k + r * (m + r).choose (k - 1)) + (m + r).choose (k - 1) :=
            Nat.add_le_add ih le_rfl
      _ = m.choose k + (r * (m + r).choose (k - 1) + (m + r).choose (k - 1)) :=
            Nat.add_assoc _ _ _
      _ = m.choose k + (r + 1) * (m + r).choose (k - 1) := by rw [hkey]
      _ ≤ m.choose k + (r + 1) * (m + r + 1).choose (k - 1) :=
            Nat.add_le_add_left (Nat.mul_le_mul_left _ hmono) _

/-- Telescoped upper tangent bound: `C(t, k) + r * C(t, k-1) ≤ C(t+r, k)`. -/
private lemma tangent_right (k t r : ℕ) (hk : 1 ≤ k) :
    t.choose k + r * t.choose (k - 1) ≤ (t + r).choose k := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hstep : t + (r + 1) = t + r + 1 := by omega
    rw [hstep]
    have hp : (t + r + 1).choose k = (t + r).choose k + (t + r).choose (k - 1) :=
      pascal (t + r) k hk
    have hmono : t.choose (k - 1) ≤ (t + r).choose (k - 1) := Nat.choose_le_choose _ (by omega)
    calc t.choose k + (r + 1) * t.choose (k - 1)
        = t.choose k + (r * t.choose (k - 1) + t.choose (k - 1)) := by rw [Nat.succ_mul]
      _ = (t.choose k + r * t.choose (k - 1)) + t.choose (k - 1) := (Nat.add_assoc _ _ _).symm
      _ ≤ (t + r).choose k + (t + r).choose (k - 1) := Nat.add_le_add ih hmono
      _ = (t + r + 1).choose k := hp.symm

/-- Per-index tangent inequality, valid for every `b`, with no case split on the caller's side. -/
private lemma per_index (k t : ℕ) (hk : 1 ≤ k) (b : ℕ) :
    t.choose k + b * t.choose (k - 1) ≤ b.choose k + t * t.choose (k - 1) := by
  by_cases h : b ≤ t
  · have hl := tangent_left k b (t - b) hk
    rw [Nat.add_sub_of_le h] at hl
    refine le_trans (Nat.add_le_add_right hl (b * t.choose (k - 1))) (le_of_eq ?_)
    rw [Nat.add_assoc, ← Nat.add_mul, Nat.sub_add_cancel h]
  · have hlt : t < b := not_le.mp h
    have hr := tangent_right k t (b - t) hk
    rw [Nat.add_sub_of_le (le_of_lt hlt)] at hr
    refine le_trans (le_of_eq ?_) (Nat.add_le_add_right hr (t * t.choose (k - 1)))
    rw [Nat.add_assoc, ← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hlt)]

/-- Lower tangent bound: for `m ≤ t`,
`C(t, k) ≤ C(m, k) + (t - m) * C(t, k - 1)`. -/
theorem choose_tangent_lower (k t m : ℕ) (hk : 1 ≤ k) (hmt : m ≤ t) :
    Nat.choose t k ≤ Nat.choose m k + (t - m) * Nat.choose t (k - 1) := by
  have h := tangent_left k m (t - m) hk
  rwa [Nat.add_sub_of_le hmt] at h

/-- Upper tangent bound: for `t ≤ m`,
`C(t, k) + (m - t) * C(t, k - 1) ≤ C(m, k)`. -/
theorem choose_tangent_upper (k t m : ℕ) (hk : 1 ≤ k) (htm : t ≤ m) :
    Nat.choose t k + (m - t) * Nat.choose t (k - 1) ≤ Nat.choose m k := by
  have h := tangent_right k t (m - t) hk
  rwa [Nat.add_sub_of_le htm] at h

/-- Aggregated tangent bound over a finite index set:
`q * C(t, k) + C(t, k - 1) * ∑ b ≤ ∑ C(b i, k) + q * t * C(t, k - 1)`. -/
theorem choose_tangent_aggregate (k t q : ℕ) (hk : 1 ≤ k) (b : Fin q → ℕ) :
    q * Nat.choose t k + Nat.choose t (k - 1) * (∑ i : Fin q, b i)
      ≤ (∑ i : Fin q, Nat.choose (b i) k) + q * t * Nat.choose t (k - 1) := by
  have hsum : (∑ i : Fin q, (Nat.choose t k + b i * Nat.choose t (k - 1))) ≤
      ∑ i : Fin q, (Nat.choose (b i) k + t * Nat.choose t (k - 1)) :=
    Finset.sum_le_sum (fun i _ => per_index k t hk (b i))
  have hL : (∑ i : Fin q, (Nat.choose t k + b i * Nat.choose t (k - 1)))
      = q * Nat.choose t k + Nat.choose t (k - 1) * (∑ i : Fin q, b i) := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, Nat.nsmul_eq_mul]
    ring
  have hR : (∑ i : Fin q, (Nat.choose (b i) k + t * Nat.choose t (k - 1)))
      = (∑ i : Fin q, Nat.choose (b i) k) + q * t * Nat.choose t (k - 1) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Nat.nsmul_eq_mul]
    ring
  rw [hL, hR] at hsum
  exact hsum

/-! ### Affine fibres over `ZMod p` -/

/-- An affine equation `a * x + b * y + c = v` over `ZMod p`, with `(a, b) ≠ (0, 0)`, has exactly
`p` solutions: parametrise by the coordinate whose coefficient is nonzero. -/
theorem affineFibre_card (p : ℕ) [Fact (Nat.Prime p)] (a b c v : ZMod p)
    (hab : a ≠ 0 ∨ b ≠ 0) :
    ((Finset.univ : Finset (ZMod p × ZMod p)).filter
        (fun z => a * z.1 + b * z.2 + c = v)).card = p := by
  rcases hab with ha | hb
  · have hset : (Finset.univ.filter (fun z : ZMod p × ZMod p => a * z.1 + b * z.2 + c = v))
        = Finset.univ.image (fun t : ZMod p => (a⁻¹ * (v - c - b * t), t)) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hz
        refine ⟨z.2, Prod.ext ?_ rfl⟩
        have h1 : a * z.1 = v - c - b * z.2 := by
          have h2 : a * z.1 + (b * z.2 + c) = v := by
            rw [← add_assoc]
            exact hz
          have h3 : a * z.1 = v - (b * z.2 + c) := eq_sub_iff_add_eq.mpr h2
          rw [h3]
          ring
        rw [← h1]
        exact inv_mul_cancel_left₀ ha z.1
      · rintro ⟨t, rfl⟩
        rw [mul_inv_cancel_left₀ ha]
        ring
    rw [hset]
    have hinj : Function.Injective (fun t : ZMod p => (a⁻¹ * (v - c - b * t), t)) := by
      intro s t hst
      exact congrArg Prod.snd hst
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, ZMod.card]
  · have hset : (Finset.univ.filter (fun z : ZMod p × ZMod p => a * z.1 + b * z.2 + c = v))
        = Finset.univ.image (fun t : ZMod p => (t, b⁻¹ * (v - c - a * t))) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hz
        refine ⟨z.1, Prod.ext rfl ?_⟩
        have h1 : b * z.2 = v - c - a * z.1 := by
          have hz' : b * z.2 + a * z.1 + c = v := by
            rw [add_comm (b * z.2) (a * z.1)]
            exact hz
          have h2 : b * z.2 + (a * z.1 + c) = v := by
            rw [← add_assoc]
            exact hz'
          have h3 : b * z.2 = v - (a * z.1 + c) := eq_sub_iff_add_eq.mpr h2
          rw [h3]
          ring
        rw [← h1]
        exact inv_mul_cancel_left₀ hb z.2
      · rintro ⟨t, rfl⟩
        rw [mul_inv_cancel_left₀ hb]
        ring
    rw [hset]
    have hinj : Function.Injective (fun t : ZMod p => (t, b⁻¹ * (v - c - a * t))) := by
      intro s t hst
      exact congrArg Prod.fst hst
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, ZMod.card]

/-- Two distinct points of one affine fibre, with both coefficients nonzero, differ in both
coordinates: otherwise the other coordinate would agree as well. -/
theorem affineCollision_distinct_coords (p : ℕ) [Fact (Nat.Prime p)]
    (a b c x y u v : ZMod p) (ha : a ≠ 0) (hb : b ≠ 0)
    (heq : a * x + b * y + c = a * u + b * v + c) (hne : (x, y) ≠ (u, v)) :
    x ≠ u ∧ y ≠ v := by
  have key : a * x + b * y = a * u + b * v := add_right_cancel heq
  constructor
  · intro hxu
    apply hne
    have h2 : b * y = b * v := by
      have h1 : a * x + b * y = a * u + b * v := key
      rw [hxu] at h1
      exact add_left_cancel h1
    exact Prod.ext hxu (mul_left_cancel₀ hb h2)
  · intro hyv
    apply hne
    have h2 : a * x = a * u := by
      have h1 : a * x + b * y = a * u + b * v := key
      rw [hyv] at h1
      exact add_right_cancel h1
    exact Prod.ext (mul_left_cancel₀ ha h2) hyv

/-- The coordinate shift `(x, y) ↦ (x + b, y - a)` moves every point of `ZMod m × ZMod m` as soon
as `(a, b) ≠ (0, 0)`, and preserves the value of `a * x + b * y + c`. -/
theorem affineShift_moves_and_preserves (m : ℕ) (a b c x y : ZMod m)
    (hab : a ≠ 0 ∨ b ≠ 0) :
    (x + b, y - a) ≠ (x, y) ∧
      a * (x + b) + b * (y - a) + c = a * x + b * y + c := by
  constructor
  · intro hEq
    have hx : x + b = x := congrArg Prod.fst hEq
    have hy : y - a = y := congrArg Prod.snd hEq
    have hb : b = 0 := by
      have := congrArg (fun t => t - x) hx
      simpa using this
    have ha : a = 0 := by
      have := congrArg (fun t => y - t) hy
      simpa using this
    rcases hab with ha0 | hb0
    · exact ha0 ha
    · exact hb0 hb
  · ring

end GoldbachCircleToolkit.OccupancyBinom
