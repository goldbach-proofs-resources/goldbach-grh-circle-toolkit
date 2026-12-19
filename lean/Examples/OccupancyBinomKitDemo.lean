import GoldbachCircleToolkit.OccupancyBinomKit

/-!
# Worked examples for `OccupancyBinomKit`

Every public statement of the kit is read on a concrete finite case.

* Reduction modulo `3`, as a map `Fin 4 → Fin 3`, has fibre sizes `2, 1, 1`: the sizes sum to `4`
  and there are `2` ordered pairs of distinct arguments with equal image.
* Reduction modulo `3`, as a map `Fin 9 → Fin 3`, is balanced: the collision count is exactly the
  lower bound `3 ^ 2 * (3 - 1) = 18`.
* Reduction modulo `2`, as a map `Fin 4 → Fin 2`, attains the equality case of the balance
  criterion; the constant map `Fin 4 → Fin 2` does not.
* The two-level profile `2, 2, 2, 3, 3` on `Fin 5` totals `5 * 2 + 2 = 12`, and moving one element
  from the part `5` to the part `2` lowers `a ^ 2 + b ^ 2`.
* The tangent bounds are read at `C(5, 2) = 10 ≤ 13` and `9 ≤ C(5, 2) = 10`, and the aggregated
  bound at `21 ≤ 22` for the profile `2, 3, 4`.
* Over `ZMod 5` the affine fibre `x + 2 y = 3` has `5` points; over `ZMod 7` the two distinct
  solutions `(1, 2)` and `(2, 1)` of `x + y = 3` differ in both coordinates; and the shift
  `(x, y) ↦ (x + 2, y - 1)` sends `(3, 4)` to `(0, 3)` over `ZMod 5`, keeping `x + 2 y`.
-/

namespace GoldbachCircleToolkit.OccupancyBinomDemo

open GoldbachCircleToolkit.OccupancyBinom

/-- Reduction modulo `3`, as a map `Fin 4 → Fin 3`. -/
def reduce43 : Fin 4 → Fin 3 := fun x => ⟨x.val % 3, Nat.mod_lt _ (by decide)⟩

/-- Reduction modulo `3`, as a map `Fin 9 → Fin 3`. -/
def reduce93 : Fin 9 → Fin 3 := fun x => ⟨x.val % 3, Nat.mod_lt _ (by decide)⟩

/-- Reduction modulo `2`, as a map `Fin 4 → Fin 2`. -/
def reduce42 : Fin 4 → Fin 2 := fun x => ⟨x.val % 2, Nat.mod_lt _ (by decide)⟩

/-- The constant map to `0`, as a map `Fin 4 → Fin 2`. -/
def const42 : Fin 4 → Fin 2 := fun _ => 0

/-- The two-level profile `2, 2, 2, 3, 3` on `Fin 5`. -/
def profileB (i : Fin 5) : ℕ := if i.val < 3 then 2 else 3

/-- The profile `2, 3, 4` on `Fin 3`. -/
def aggB (i : Fin 3) : ℕ := i.val + 2

/-! ### Fibre sizes and collision pairs -/

/-- The fibre sizes of `reduce43` sum to `4`. -/
theorem demo_sum_fiber_card :
    (∑ y : Fin 3, ((Finset.univ : Finset (Fin 4)).filter (fun x => reduce43 x = y)).card) = 4 :=
  sum_fiber_card 4 3 reduce43

/-- The fibre sizes of `reduce43` are `2, 1, 1`. -/
theorem demo_sum_fiber_card_fibres :
    ((Finset.univ : Finset (Fin 4)).filter (fun x => reduce43 x = 0)).card = 2 ∧
      ((Finset.univ : Finset (Fin 4)).filter (fun x => reduce43 x = 1)).card = 1 ∧
        ((Finset.univ : Finset (Fin 4)).filter (fun x => reduce43 x = 2)).card = 1 := by
  decide

/-- `reduce43` has `2` ordered pairs of distinct arguments with equal image. -/
theorem demo_collision_pairs_card :
    ((Finset.univ : Finset (Fin 4 × Fin 4)).filter
        (fun z => z.1 ≠ z.2 ∧ reduce43 z.1 = reduce43 z.2)).card = 2 := by
  decide

/-- The fibre sum of `reduce43` is `1 * 0 + 1 * 0 + 2 * 1 = 2`, the collision count. -/
theorem demo_collision_pairs_sum :
    (∑ y : Fin 3, ((Finset.univ : Finset (Fin 4)).filter (fun x => reduce43 x = y)).card *
        (((Finset.univ : Finset (Fin 4)).filter (fun x => reduce43 x = y)).card - 1)) = 2 :=
  (collisionPairs_eq_sum_mul_pred 4 3 reduce43).symm.trans demo_collision_pairs_card

/-! ### The balanced minimum and its equality case -/

/-- `reduce93` is balanced, so it attains the collision lower bound `3 ^ 2 * (3 - 1) = 18`. -/
theorem demo_lower_bound :
    3 ^ 2 * (3 - 1) ≤
      ((Finset.univ : Finset (Fin 9 × Fin 9)).filter
        (fun z => z.1 ≠ z.2 ∧ reduce93 z.1 = reduce93 z.2)).card :=
  collisionPairs_lower_bound 3 reduce93 (by norm_num)

/-- The collision count of `reduce93` is exactly `18`. -/
theorem demo_lower_bound_exact :
    ((Finset.univ : Finset (Fin 9 × Fin 9)).filter
        (fun z => z.1 ≠ z.2 ∧ reduce93 z.1 = reduce93 z.2)).card = 18 := by
  decide

/-- The balanced map `reduce42` attains the equality case: every fibre has `2` elements. -/
theorem demo_balanced_iff_balanced :
    ((Finset.univ : Finset (Fin 4 × Fin 4)).filter
        (fun z => z.1 ≠ z.2 ∧ reduce42 z.1 = reduce42 z.2)).card = 2 ^ 2 * (2 - 1) := by
  refine (balanced_iff_all_fibers_eq 2 reduce42 (by norm_num)).mpr ?_
  intro y
  fin_cases y <;> decide

/-- The constant map `const42` is not balanced: its fibre over `1` is empty. -/
theorem demo_balanced_iff_not_balanced :
    ((Finset.univ : Finset (Fin 4)).filter (fun x => const42 x = 1)).card = 0 := by
  decide

/-- Hence the constant map does not attain the equality case. -/
theorem demo_balanced_iff_constant :
    ((Finset.univ : Finset (Fin 4 × Fin 4)).filter
        (fun z => z.1 ≠ z.2 ∧ const42 z.1 = const42 z.2)).card ≠ 2 ^ 2 * (2 - 1) := by
  intro h
  have hall := (balanced_iff_all_fibers_eq 2 const42 (by norm_num)).mp h
  have h1 : ((Finset.univ : Finset (Fin 4)).filter (fun x => const42 x = 1)).card = 2 := hall 1
  rw [demo_balanced_iff_not_balanced] at h1
  exact absurd h1 (by norm_num)

/-! ### Two-level profiles -/

/-- The profile `2, 2, 2, 3, 3` totals `5 * 2` plus the two entries equal to `3`. -/
theorem demo_profile_sum :
    (∑ i : Fin 5, profileB i) =
      5 * 2 + ((Finset.univ : Finset (Fin 5)).filter (fun i => profileB i = 2 + 1)).card :=
  fiber_profile_sum 5 2 profileB (by
    intro i
    unfold profileB
    split
    · exact Or.inl rfl
    · exact Or.inr rfl)

/-- The total of that profile is `12`, and the two entries equal to `3` contribute the `2`. -/
theorem demo_profile_sum_value :
    (∑ i : Fin 5, profileB i) = 12 ∧
      ((Finset.univ : Finset (Fin 5)).filter (fun i => profileB i = 2 + 1)).card = 2 := by
  constructor <;> decide

/-- Moving one element from the part `5` to the part `2` lowers the energy: `25 + 9 < 36 + 4`. -/
theorem demo_balance_step : 25 + 9 < 36 + 4 := by
  have h := balance_step_energy_lt 5 2 (by norm_num)
  norm_num at h
  norm_num

/-! ### Tangent bounds -/

/-- At `k = 2`, `t = 5`, `m = 3`: `C(5, 2) = 10 ≤ C(3, 2) + 2 * C(5, 1) = 13`. -/
theorem demo_tangent_lower :
    Nat.choose 5 2 ≤ Nat.choose 3 2 + (5 - 3) * Nat.choose 5 (2 - 1) :=
  choose_tangent_lower 2 5 3 (by norm_num) (by norm_num)

/-- Both sides of the lower tangent bound at that point, evaluated. -/
theorem demo_tangent_lower_value :
    Nat.choose 5 2 = 10 ∧ Nat.choose 3 2 + (5 - 3) * Nat.choose 5 (2 - 1) = 13 := by
  constructor <;> decide

/-- At `k = 2`, `t = 3`, `m = 5`: `C(3, 2) + 2 * C(3, 1) = 9 ≤ C(5, 2) = 10`. -/
theorem demo_tangent_upper :
    Nat.choose 3 2 + (5 - 3) * Nat.choose 3 (2 - 1) ≤ Nat.choose 5 2 :=
  choose_tangent_upper 2 3 5 (by norm_num) (by norm_num)

/-- Both sides of the upper tangent bound at that point, evaluated. -/
theorem demo_tangent_upper_value :
    Nat.choose 3 2 + (5 - 3) * Nat.choose 3 (2 - 1) = 9 ∧ Nat.choose 5 2 = 10 := by
  constructor <;> decide

/-- At `k = 2`, `t = 2`, `q = 3`, profile `2, 3, 4`: `21 ≤ 22`. -/
theorem demo_tangent_aggregate :
    3 * Nat.choose 2 2 + Nat.choose 2 (2 - 1) * (∑ i : Fin 3, aggB i) ≤
      (∑ i : Fin 3, Nat.choose (aggB i) 2) + 3 * 2 * Nat.choose 2 (2 - 1) :=
  choose_tangent_aggregate 2 2 3 (by norm_num) aggB

/-- Both sides of the aggregated bound at that point, evaluated. -/
theorem demo_tangent_aggregate_value :
    3 * Nat.choose 2 2 + Nat.choose 2 (2 - 1) * (∑ i : Fin 3, aggB i) = 21 ∧
      (∑ i : Fin 3, Nat.choose (aggB i) 2) + 3 * 2 * Nat.choose 2 (2 - 1) = 22 := by
  constructor <;> decide

/-! ### Affine fibres over `ZMod p` -/

/-- One is not zero in `ZMod 5`. -/
theorem demo_one_ne_zero_five : (1 : ZMod 5) ≠ 0 := by decide

/-- One is not zero in `ZMod 7`. -/
theorem demo_one_ne_zero_seven : (1 : ZMod 7) ≠ 0 := by decide

/-- The points `(1, 2)` and `(2, 1)` are distinct over `ZMod 7`. -/
theorem demo_pair_ne : ((1, 2) : ZMod 7 × ZMod 7) ≠ (2, 1) := by decide

/-- Over `ZMod 5`, the fibre of `x + 2 y = 3` has `5` points. -/
theorem demo_affine_fibre :
    ((Finset.univ : Finset (ZMod 5 × ZMod 5)).filter
        (fun z => 1 * z.1 + 2 * z.2 + 0 = 3)).card = 5 :=
  @affineFibre_card 5 ⟨by norm_num⟩ 1 2 0 3 (Or.inl demo_one_ne_zero_five)

/-- Over `ZMod 7`, the points `(1, 2)` and `(2, 1)` satisfy the same affine equation `x + y = 3`. -/
theorem demo_affine_pair_sum :
    (1 : ZMod 7) * 1 + 1 * 2 + 0 = 1 * 2 + 1 * 1 + 0 := by
  decide

/-- Both coordinates of that collision differ, as the kit's criterion asserts. -/
theorem demo_affine_collision : (1 : ZMod 7) ≠ 2 ∧ (2 : ZMod 7) ≠ 1 :=
  @affineCollision_distinct_coords 7 ⟨by norm_num⟩ 1 1 0 1 2 2 1
    demo_one_ne_zero_seven demo_one_ne_zero_seven demo_affine_pair_sum demo_pair_ne

/-- Over `ZMod 5`, the shift `(x, y) ↦ (x + 2, y - 1)` sends `(3, 4)` to `(0, 3)`. -/
theorem demo_shift_computed : ((3 : ZMod 5) + 2, (4 : ZMod 5) - 1) = (0, 3) := by
  decide

/-- The shift moves the point `(3, 4)` and preserves `x + 2 y`. -/
theorem demo_shift :
    ((3 : ZMod 5) + 2, (4 : ZMod 5) - 1) ≠ (3, 4) ∧
      1 * ((3 : ZMod 5) + 2) + 2 * ((4 : ZMod 5) - 1) + 0 = 1 * 3 + 2 * 4 + 0 :=
  affineShift_moves_and_preserves 5 1 2 0 3 4 (Or.inl demo_one_ne_zero_five)

end GoldbachCircleToolkit.OccupancyBinomDemo
