/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Build profiles on an increasing chain, compare signed edge energies and recover common vertex heights. -/

namespace GoldbachCircleToolkit.SignedLayerComparison

/-! A finite chain of amplitudes with an exact weighted second moment. -/
namespace Profile

noncomputable def w (a : ℕ → ℝ) (k : ℕ) : ℝ :=
  a (k + 1) ^ 2 - a k ^ 2

noncomputable def h (a : ℕ → ℝ) (j k : ℕ) : ℝ :=
  if k < j then 1 else if k = 0 then 0 else a j ^ 2 / (a k * a (k + 1))

variable {a : ℕ → ℝ} {m j : ℕ}

/-- The full-height layers recover the squared amplitude exactly. -/
theorem prefix_eq (ha : a 0 = 0) (hj : j ≤ m) :
    (∑ k ∈ Finset.range m, if k < j then w a k else 0) = a j ^ 2 := by
  induction m, hj using Nat.le_induction with
  | base =>
    have he : ∑ k ∈ Finset.range j, (if k < j then w a k else 0) =
        ∑ k ∈ Finset.range j, w a k :=
      Finset.sum_congr rfl fun k hk => ite_eq_left (Finset.mem_range.mp hk)
    rw [he]
    unfold w
    rw [Finset.sum_range_sub (fun k => a k ^ 2)]
    simp [ha]
  | succ k hk ih =>
    rw [Finset.sum_range_succ, ih, ite_eq_right (not_lt.mpr hk), add_zero]

/-- The tail above the selected amplitude telescopes in inverse squares. -/
theorem moment_eq (ha : a 0 = 0) (hs : StrictMonoOn a (Set.Iic m)) (hj : j ≤ m) :
    (∑ k ∈ Finset.range m, w a k * (h a j k) ^ 2) =
      2 * (a j) ^ 2 - (a j) ^ 4 / (a m) ^ 2 := by
  by_cases hz : j = 0
  · subst j
    simp [h, ha]
  induction m, hj using Nat.le_induction with
  | base =>
    have hp : 0 < a j := ha ▸ hs (Set.mem_Iic.mpr (Nat.zero_le j))
      (Set.mem_Iic.mpr le_rfl) (Nat.pos_of_ne_zero hz)
    have he : ∑ k ∈ Finset.range j, w a k * (h a j k) ^ 2 =
        ∑ k ∈ Finset.range j, if k < j then w a k else 0 := by
      refine Finset.sum_congr rfl fun k hk => ?_
      simp [h, Finset.mem_range.mp hk]
    rw [he, prefix_eq ha le_rfl]
    field_simp
    ring
  | succ k hk ih =>
    have hsub : Set.Iic k ⊆ Set.Iic (k + 1) := Set.Iic_subset_Iic.mpr (Nat.le_succ k)
    have hpos : 0 < k := lt_of_lt_of_le (Nat.pos_of_ne_zero hz) hk
    have hp : 0 < a k := ha ▸ hs (Set.mem_Iic.mpr (Nat.zero_le (k + 1)))
      (Set.mem_Iic.mpr (Nat.le_succ k)) hpos
    have hq : 0 < a (k + 1) := lt_trans hp
      (hs (Set.mem_Iic.mpr (Nat.le_succ k)) (Set.mem_Iic.mpr le_rfl) (Nat.lt_succ_self k))
    rw [Finset.sum_range_succ, ih (hs.mono hsub), h, ite_eq_right (not_lt.mpr hk),
      ite_eq_right (ne_of_gt hpos), w]
    field_simp
    ring

theorem moment_le (ha : a 0 = 0) (hs : StrictMonoOn a (Set.Iic m)) (hj : j ≤ m) :
    (∑ k ∈ Finset.range m, w a k * (h a j k) ^ 2) ≤ 2 * (a j) ^ 2 := by
  rw [moment_eq ha hs hj]
  exact sub_le_self _ (by positivity)

end Profile

/-! Local costs for discrete amplitude layers and interpolation in the angle cosine. -/
namespace ScalarBounds

theorem adjacent_eq {a b : ℝ} (hb : 0 < b) :
    (b ^ 2 - a ^ 2) * (1 - a / b) ^ 2 + (b ^ 2 - a ^ 2) ^ 2 / b ^ 2 =
      2 * (1 + a / b) * (b - a) ^ 2 := by
  field_simp
  ring

theorem adjacent_le {a b : ℝ} (hab : a ≤ b) (hb : 0 < b) :
    (b ^ 2 - a ^ 2) * (1 - a / b) ^ 2 + (b ^ 2 - a ^ 2) ^ 2 / b ^ 2 ≤
      4 * (b - a) ^ 2 := by
  rw [adjacent_eq hb]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  linarith only [(div_le_one hb).mpr hab]

theorem reciprocal_diff {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    (t ^ 2 - s ^ 2) / (s * t) ^ 2 = 1 / s ^ 2 - 1 / t ^ 2 := by
  have ht := hs.trans_le hst
  field_simp

/-- For nonpositive cosine the cross term on the right can be discarded. -/
theorem nonpos_cos {x y I J c : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hI : I ≤ 2 * x ^ 2) (hJ : J ≤ 2 * y ^ 2) (hc : -1 ≤ c) (hc' : c ≤ 0) :
    (1 - c) * (I + J) ≤ 4 * (x ^ 2 + y ^ 2 - 2 * c * x * y) := by
  have h1 := mul_le_mul_of_nonneg_left (add_le_add hI hJ) (sub_nonneg.mpr (hc'.trans zero_le_one))
  have h2 := mul_nonneg (sub_nonneg.mpr hc) (add_nonneg (sq_nonneg x) (sq_nonneg y))
  have h3 := mul_nonpos_of_nonpos_of_nonneg hc' (mul_nonneg hx hy)
  linarith only [h1, h2, h3]

/-- For nonnegative cosine interpolate the separate and difference estimates. -/
theorem nonneg_cos {x y I J D c : ℝ}
    (hI : I ≤ 2 * x ^ 2) (hJ : J ≤ 2 * y ^ 2)
    (hD : D ≤ 4 * (x - y) ^ 2) (hc : 0 ≤ c) (hc' : c ≤ 1) :
    (1 - c) * (I + J) + c * D ≤ 4 * (x ^ 2 + y ^ 2 - 2 * c * x * y) := by
  have hsum : I + J ≤ 4 * (x ^ 2 + y ^ 2) := by
    linarith only [hI, hJ, sq_nonneg x, sq_nonneg y]
  linarith only [mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hc'),
    mul_le_mul_of_nonneg_left hD hc]

end ScalarBounds

/-! Lipschitz estimate for the weighted amplitude profiles on a finite chain. -/
namespace ProfileDistance

open Profile Finset

variable {a : ℕ → ℝ} {m i j : ℕ}

private theorem step {s t x y : ℝ} (hs : 0 < s) (ht : 0 < t) :
    (t ^ 2 - s ^ 2) * (y ^ 2 / (s * t) - x ^ 2 / (s * t)) ^ 2 =
      (y ^ 2 - x ^ 2) ^ 2 / s ^ 2 - (y ^ 2 - x ^ 2) ^ 2 / t ^ 2 := by
  field_simp

/-- The first changed coordinate and the exact finite inverse-square tail. -/
theorem adjacent_eq (ha : a 0 = 0) (hs : StrictMonoOn a (Set.Iic m)) (hi : i + 1 ≤ m) :
    ∑ k ∈ range m, w a k * (h a (i + 1) k - h a i k) ^ 2 =
      w a i * (1 - a i / a (i + 1)) ^ 2 + (w a i) ^ 2 / a (i + 1) ^ 2 -
        (w a i) ^ 2 / a m ^ 2 := by
  induction m, hi using Nat.le_induction with
  | base =>
    have hz : ∑ k ∈ range i, w a k * (h a (i + 1) k - h a i k) ^ 2 = 0 := by
      refine sum_eq_zero fun k hk => ?_
      have hl := mem_range.mp hk
      simp [h, hl, Nat.lt_succ_of_lt hl]
    have he : h a i i = a i / a (i + 1) := by
      by_cases hi : i = 0
      · subst i
        simp [h, ha]
      have hp : 0 < a i := ha ▸ hs (Set.mem_Iic.mpr (Nat.zero_le (i + 1)))
        (Set.mem_Iic.mpr (Nat.le_succ i)) (Nat.pos_of_ne_zero hi)
      simp only [h, lt_self_iff_false, ite_false, ite_eq_right hi]
      rw [sq, mul_div_mul_left _ _ hp.ne']
    rw [sum_range_succ, hz, zero_add, he, add_sub_cancel_right]
    simp [h]
  | succ k hk ih =>
    have hp : 0 < a k := ha ▸ hs (Set.mem_Iic.mpr (Nat.zero_le (k + 1)))
      (Set.mem_Iic.mpr (Nat.le_succ k)) (by omega)
    have hq := hp.trans (hs (Set.mem_Iic.mpr (Nat.le_succ k)) (Set.mem_Iic.mpr le_rfl)
      (Nat.lt_succ_self k))
    rw [sum_range_succ, ih (hs.mono (Set.Iic_subset_Iic.mpr (Nat.le_succ k))),
      h, h, ite_eq_right (not_lt.mpr hk), ite_eq_right (show ¬ k < i by omega),
      ite_eq_right (show k ≠ 0 by omega), ite_eq_right (show k ≠ 0 by omega)]
    unfold w
    rw [step hp hq]
    ring

/-- Neighboring profiles have squared distance at most four times the squared step. -/
theorem adjacent_le (ha : a 0 = 0) (hs : StrictMonoOn a (Set.Iic m)) (hi : i + 1 ≤ m) :
    ∑ k ∈ range m, w a k * (h a (i + 1) k - h a i k) ^ 2 ≤
      4 * (a (i + 1) - a i) ^ 2 := by
  have hp : 0 < a (i + 1) := ha ▸ hs (Set.mem_Iic.mpr (Nat.zero_le m))
    (Set.mem_Iic.mpr hi) (Nat.succ_pos i)
  rw [adjacent_eq ha hs hi]
  refine (sub_le_self _ (by positivity)).trans (ScalarBounds.adjacent_le ?_ hp)
  exact (hs (Set.mem_Iic.mpr (by omega : i ≤ m)) (Set.mem_Iic.mpr hi) (Nat.lt_succ_self i)).le

/-- Weighted triangle inequality in squared form, using positive segment lengths. -/
private theorem join {u v z p : ℕ → ℝ} {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hp : ∀ k ∈ range m, 0 ≤ p k)
    (hu : ∑ k ∈ range m, p k * (u k - v k) ^ 2 ≤ 4 * x ^ 2)
    (hv : ∑ k ∈ range m, p k * (v k - z k) ^ 2 ≤ 4 * y ^ 2) :
    ∑ k ∈ range m, p k * (u k - z k) ^ 2 ≤ 4 * (x + y) ^ 2 := by
  apply le_of_mul_le_mul_left _ (mul_pos hx hy)
  calc
    _ ≤ y * (x + y) * (∑ k ∈ range m, p k * (u k - v k) ^ 2) +
        x * (x + y) * (∑ k ∈ range m, p k * (v k - z k) ^ 2) := by
      rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun k hk => ?_
      linarith only [mul_nonneg (hp k hk)
        (sq_nonneg (y * (u k - v k) - x * (v k - z k)))]
    _ ≤ y * (x + y) * (4 * x ^ 2) + x * (x + y) * (4 * y ^ 2) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hu (by positivity))
        (mul_le_mul_of_nonneg_left hv (by positivity))
    _ = _ := by ring

private theorem ordered (ha : a 0 = 0) (hs : StrictMonoOn a (Set.Iic m))
    (hij : j ≤ i) (hi : i ≤ m) :
    ∑ k ∈ range m, w a k * (h a i k - h a j k) ^ 2 ≤ 4 * (a i - a j) ^ 2 := by
  induction i, hij using Nat.le_induction with
  | base => simp
  | succ i hij ih =>
    rcases hij.eq_or_lt with e | e
    · subst j
      exact adjacent_le ha hs hi
    have hi' := (Nat.le_succ i).trans hi
    have hx := sub_pos.mpr (hs (Set.mem_Iic.mpr hi') (Set.mem_Iic.mpr hi) (Nat.lt_succ_self i))
    have hy := sub_pos.mpr (hs (Set.mem_Iic.mpr (hij.trans hi')) (Set.mem_Iic.mpr hi') e)
    have hp : ∀ k ∈ range m, 0 ≤ w a k := by
      intro k hk
      have hkm : k + 1 ≤ m := mem_range.mp hk
      have hk' := Set.mem_Iic.mpr ((Nat.le_succ k).trans hkm)
      have hn : 0 ≤ a k := ha ▸ hs.monotoneOn (Set.mem_Iic.mpr (Nat.zero_le m)) hk'
        (Nat.zero_le k)
      exact sub_nonneg.mpr (pow_le_pow_left₀ hn
        (hs hk' (Set.mem_Iic.mpr hkm) (Nat.lt_succ_self k)).le 2)
    have H := join hx hy hp (adjacent_le ha hs hi) (ih hi')
    rwa [sub_add_sub_cancel] at H

/-- Any two profiles have weighted distance at most twice the amplitude spacing. -/
theorem distance_le (ha : a 0 = 0) (hs : StrictMonoOn a (Set.Iic m))
    (hi : i ≤ m) (hj : j ≤ m) :
    ∑ k ∈ range m, w a k * (h a i k - h a j k) ^ 2 ≤ 4 * (a i - a j) ^ 2 := by
  rcases le_total j i with he | he
  · exact ordered ha hs he hi
  · simp_rw [sub_sq_comm (h a i _) (h a j _), sub_sq_comm (a i) (a j)]
    exact ordered ha hs he hj

end ProfileDistance

/-! A single edge estimate for weighted amplitude profiles and arbitrary cosine. -/
namespace SingleEdge

open Finset Profile

/-- Positive cosine interpolates the separate moments and the profile distance.
For negative cosine the separate moments alone suffice. -/
theorem edge_le {a : ℕ → ℝ} {m i j : ℕ} {c : ℝ}
    (ha : a 0 = 0) (hs : StrictMonoOn a (Set.Iic m)) (hi : i ≤ m) (hj : j ≤ m)
    (hc : -1 ≤ c) (hc' : c ≤ 1) :
    ∑ k ∈ range m, w a k * ((1 + max (-c) 0) * ((h a i k) ^ 2 + (h a j k) ^ 2) -
      2 * max c 0 * h a i k * h a j k) ≤
        4 * ((a i) ^ 2 + (a j) ^ 2 - 2 * c * a i * a j) := by
  have hI := moment_le ha hs hi
  have hJ := moment_le ha hs hj
  rcases le_total c 0 with hn | hp
  · have hx : 0 ≤ a i := ha ▸ hs.monotoneOn (Set.mem_Iic.mpr (Nat.zero_le m))
      (Set.mem_Iic.mpr hi) (Nat.zero_le i)
    have hy : 0 ≤ a j := ha ▸ hs.monotoneOn (Set.mem_Iic.mpr (Nat.zero_le m))
      (Set.mem_Iic.mpr hj) (Nat.zero_le j)
    refine le_of_eq_of_le ?_ (ScalarBounds.nonpos_cos hx hy hI hJ hc hn)
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [max_eq_right hn, max_eq_left (neg_nonneg.mpr hn)]
    ring
  · have hD := ProfileDistance.distance_le ha hs hi hj
    refine le_of_eq_of_le ?_ (ScalarBounds.nonneg_cos hI hJ hD hp hc')
    rw [← sum_add_distrib, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [max_eq_left hp, max_eq_right (neg_nonpos.mpr hp)]
    ring

end SingleEdge

/-! Common layer coefficients for a finite edge family with any number of budgets. -/
namespace Comparison

open Finset Profile

noncomputable def psi (x y c : ℝ) : ℝ :=
  (1 + max (-c) 0) * (x ^ 2 + y ^ 2) - 2 * max c 0 * x * y

noncomputable def energy (x y c : ℝ) : ℝ :=
  x ^ 2 + y ^ 2 - 2 * c * x * y

variable {I E J : Type*} [Fintype E] {a : ℕ → ℝ} {m : ℕ} {i : I → ℕ}
    (s t : E → I) {c : E → ℝ}

/-- The edge family may contain loops, parallel edges and both orientations. -/
theorem graph_le (ha : a 0 = 0) (hs : StrictMonoOn a (Set.Iic m)) (hi : ∀ v, i v ≤ m)
    (hc : ∀ e, -1 ≤ c e ∧ c e ≤ 1) {W : E → ℝ} (hW : ∀ e, 0 ≤ W e) :
    ∑ k ∈ range m, w a k * ∑ e, W e * psi (h a (i (s e)) k) (h a (i (t e)) k) (c e) ≤
      4 * ∑ e, W e * energy (a (i (s e))) (a (i (t e))) (c e) := by
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun e _ => ?_
  rw [mul_left_comm 4]
  have H := mul_le_mul_of_nonneg_left
    (SingleEdge.edge_le ha hs (hi (s e)) (hi (t e)) (hc e).1 (hc e).2) (hW e)
  refine le_trans (le_of_eq ?_) H
  rw [mul_sum]
  exact sum_congr rfl fun k _ => mul_left_comm _ _ _

/-- The coefficients are independent of the budget index. They need not sum to one. -/
theorem simultaneous (ha : a 0 = 0) (hs : StrictMonoOn a (Set.Iic m)) (hi : ∀ v, i v ≤ m)
    (hc : ∀ e, -1 ≤ c e ∧ c e ≤ 1) {W : J → E → ℝ} (hW : ∀ j e, 0 ≤ W j e)
    {B : J → ℝ} (hB : ∀ j, ∑ e, W j e * energy (a (i (s e))) (a (i (t e))) (c e) ≤ B j) :
    (∀ k ∈ range m, 0 ≤ w a k / 4) ∧
    (∀ j, ∑ k ∈ range m, w a k / 4 *
      ∑ e, W j e * psi (h a (i (s e)) k) (h a (i (t e)) k) (c e) ≤ B j) ∧
    (∀ v, (∑ k ∈ range m, if k < i v then w a k / 4 else 0) = a (i v) ^ 2 / 4) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    have hkm : k + 1 ≤ m := mem_range.mp hk
    have hmem := Set.mem_Iic.mpr ((Nat.le_succ k).trans hkm)
    have hn : 0 ≤ a k := ha ▸ hs.monotoneOn (Set.mem_Iic.mpr (Nat.zero_le m)) hmem
      (Nat.zero_le k)
    exact div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hn
      (hs hmem (Set.mem_Iic.mpr hkm) (Nat.lt_succ_self k)).le 2)) (by norm_num)
  · intro j
    simp only [div_mul_eq_mul_div]
    simp only [div_eq_mul_inv, ← sum_mul]
    rw [← div_eq_mul_inv]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
    rw [mul_comm (B j)]
    exact (graph_le s t ha hs hi hc (hW j)).trans (mul_le_mul_of_nonneg_left (hB j) (by norm_num))
  · intro v
    rw [← prefix_eq ha (hi v), div_eq_mul_inv, sum_mul]
    refine sum_congr rfl fun k _ => ?_
    split <;> simp [div_eq_mul_inv]

end Comparison

/-! Weighted quadratic merging for arbitrary signed real couplings. -/
namespace Heights

variable {L : Type*} [Fintype L] (w x y : L → ℝ)

noncomputable def height : ℝ := √(∑ l, w l * x l ^ 2)

theorem height_sq (hw : ∀ l, 0 ≤ w l) :
    height w x ^ 2 = ∑ l, w l * x l ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun l _ => mul_nonneg (hw l) (sq_nonneg _))

theorem cross_le (hw : ∀ l, 0 ≤ w l) :
    (∑ l, w l * (x l * y l)) ≤ height w x * height w y := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun l => √(w l) * x l) (fun l => √(w l) * y l)
  have he (l : L) : √(w l) * x l * (√(w l) * y l) = w l * (x l * y l) := by
    rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt (hw l)]
  simpa only [he, mul_pow, Real.sq_sqrt (hw _), height] using h

/-- For nonnegative couplings retain the correlation. For negative couplings
charge the two squares separately. No sign constraint on the input heights. -/
theorem merge (c : ℝ) (hw : ∀ l, 0 ≤ w l) :
    height w x ^ 2 + height w y ^ 2 - 2 * c * height w x * height w y ≤
      ∑ l, w l * ((1 + max (-c) 0) * (x l ^ 2 + y l ^ 2) -
        2 * max c 0 * x l * y l) := by
  have hsum :
      (∑ l, w l * ((1 + max (-c) 0) * (x l ^ 2 + y l ^ 2) -
        2 * max c 0 * x l * y l)) =
      (1 + max (-c) 0) * (height w x ^ 2 + height w y ^ 2) -
        2 * max c 0 * ∑ l, w l * (x l * y l) := by
    rw [height_sq w x hw, height_sq w y hw, ← Finset.sum_add_distrib,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [hsum]
  rcases le_total 0 c with hc | hc
  · rw [max_eq_right (neg_nonpos.mpr hc), max_eq_left hc, add_zero, one_mul, mul_assoc (2 * c)]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (cross_le w x y hw)
      (mul_nonneg zero_le_two hc)) _
  · rw [max_eq_left (neg_nonneg.mpr hc), max_eq_right hc]
    linarith only [mul_nonneg (neg_nonneg.mpr hc) (sq_nonneg (height w x - height w y))]

theorem mass_le (S : Finset L) (hw : ∀ l, 0 ≤ w l) (hx : ∀ l ∈ S, 1 ≤ x l) :
    ∑ l ∈ S, w l ≤ height w x ^ 2 := by
  rw [height_sq w x hw]
  calc
    _ ≤ ∑ l ∈ S, w l * x l ^ 2 := Finset.sum_le_sum fun l hl =>
      le_mul_of_one_le_right (hw l) (one_le_pow₀ (hx l hl))
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun l _ _ => mul_nonneg (hw l) (sq_nonneg _)

end Heights

/-! One family of vertex heights simultaneously realizes all edge budgets. -/
namespace Assembly

open Heights

variable {I L E J : Type*} [Fintype L] [Fintype E]
    (s t : E → I) (c : E → ℝ) (w : L → ℝ) (x : I → L → ℝ)

/-- Merging by weighted root mean squares preserves every edge budget. -/
theorem graph_merge (u : E → ℝ) (hw : ∀ l, 0 ≤ w l) (hu : ∀ e, 0 ≤ u e) :
    (∑ e, u e * (height w (x (s e)) ^ 2 + height w (x (t e)) ^ 2 -
      2 * c e * height w (x (s e)) * height w (x (t e)))) ≤
    ∑ l, w l * ∑ e, u e * ((1 + max (-(c e)) 0) * (x (s e) l ^ 2 + x (t e) l ^ 2) -
      2 * max (c e) 0 * x (s e) l * x (t e) l) := by
  refine (Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left
    (merge w (x (s e)) (x (t e)) (c e) hw) (hu e)).trans ?_
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact (Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun e _ => mul_left_comm _ _ _).le

/-- The same height works for every budget, including an infinite index family. -/
theorem assemble (W : J → E → ℝ) (B : J → ℝ) (S : I → Finset L)
    (hw : ∀ l, 0 ≤ w l) (hW : ∀ j e, 0 ≤ W j e)
    (hx : ∀ i, ∀ l ∈ S i, 1 ≤ x i l)
    (hB : ∀ j, (∑ l, w l * ∑ e, W j e *
      ((1 + max (-(c e)) 0) * (x (s e) l ^ 2 + x (t e) l ^ 2) -
      2 * max (c e) 0 * x (s e) l * x (t e) l)) ≤ B j) :
    ∃ A : I → ℝ, (∀ i, 0 ≤ A i) ∧ (∀ i, ∑ l ∈ S i, w l ≤ A i ^ 2) ∧
      ∀ j, (∑ e, W j e * (A (s e) ^ 2 + A (t e) ^ 2 -
        2 * c e * A (s e) * A (t e))) ≤ B j :=
  ⟨fun i => height w (x i), fun _ => Real.sqrt_nonneg _,
   fun i => mass_le w (x i) (S i) hw (hx i),
   fun j => (graph_merge s t c w x (W j) hw (hW j)).trans (hB j)⟩

end Assembly

/-! A common upper bound for a consecutive segment of a permutation orbit. -/
namespace Orbit

variable {X : Type*} (σ : Equiv.Perm X) (p : X → ℝ)

noncomputable def q (x : X) : ℝ := max (p (σ x) - p x) 0

noncomputable def z (k : ℕ) (x : X) : ℝ :=
  p x + ∑ j ∈ Finset.range (k - 1), q σ p ((σ ^ j) x)

theorem le_z (x : X) {j k : ℕ} (hj : j < k) : p ((σ ^ j) x) ≤ z σ p k x := by
  have h : ∀ n : ℕ, p ((σ ^ n) x) ≤ p x + ∑ i ∈ Finset.range n, q σ p ((σ ^ i) x) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ← add_assoc, pow_succ', Equiv.Perm.mul_apply]
      have hd : p (σ ((σ ^ n) x)) - p ((σ ^ n) x) ≤ q σ p ((σ ^ n) x) := le_max_left _ _
      linarith only [ih, hd]
  exact (h j).trans (add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.le_sub_one_of_lt hj)) (fun _ _ _ => le_max_right _ _)))

variable [Fintype X]

theorem sum_z (k : ℕ) :
    ∑ x, z σ p k x = ∑ x, p x + ((k - 1 : ℕ) : ℝ) * ∑ x, q σ p x := by
  unfold z
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  simp only [Equiv.sum_comp, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem sum_q :
    ∑ x, q σ p x = (∑ x, |p (σ x) - p x|) / 2 := by
  have h : ∀ x, 2 * q σ p x = |p (σ x) - p x| + (p (σ x) - p x) := by
    intro x
    unfold q
    rcases le_total 0 (p (σ x) - p x) with hx | hx
    · rw [max_eq_left hx, abs_of_nonneg hx, two_mul]
    rw [max_eq_right hx, abs_of_nonpos hx, mul_zero, neg_add_cancel]
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ => h x)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, Equiv.sum_comp σ p,
    sub_self, add_zero] at hs
  linarith only [hs]

end Orbit

/-! One-sided weighted density from consecutive orbit sums. -/
namespace OrbitDensity

open Orbit

variable {X : Type*} [Fintype X] (σ : Equiv.Perm X)

theorem density (p r : X → ℝ) {k : ℕ} {K : ℝ} (hk : 1 ≤ k)
    (hp : ∀ x, 0 ≤ p x) (hr : ∀ x, 0 ≤ r x)
    (hK : ∀ x, ∑ j ∈ Finset.range k, r ((σ ^ j) x) ≤ K) :
    (k : ℝ) * (∑ x, r x * p x) ≤
      K * ((∑ x, p x) + ((k - 1 : ℕ) : ℝ) * (∑ x, |p (σ x) - p x|) / 2) := by
  have hz (x : X) : 0 ≤ z σ p k x :=
    (hp _).trans (le_z σ p x (j := 0) hk)
  calc
    _ = ∑ x, ∑ j ∈ Finset.range k, r ((σ ^ j) x) * p ((σ ^ j) x) := by
      rw [Finset.sum_comm]
      have he (j : ℕ) : ∑ x, r ((σ ^ j) x) * p ((σ ^ j) x) = ∑ x, r x * p x :=
        Equiv.sum_comp (σ ^ j) (fun x => r x * p x)
      simp only [he, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ∑ x, K * z σ p k x := by
      refine Finset.sum_le_sum fun x _ => ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (hK x) (hz x))
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun j hj =>
        mul_le_mul_of_nonneg_left (le_z σ p x (Finset.mem_range.mp hj)) (hr _)
    _ = _ := by rw [← Finset.mul_sum, sum_z, sum_q, mul_div_assoc]

theorem half_variation_sq (a : X → ℝ) :
    (∑ x, |a (σ x) ^ 2 - a x ^ 2|) / 2 ≤
      √((∑ x, a x ^ 2) * ∑ x, (a (σ x) - a x) ^ 2) := by
  have hplus : ∑ x, (a (σ x) + a x) ^ 2 ≤ 4 * ∑ x, a x ^ 2 := by
    calc
      _ ≤ ∑ x, (2 * a (σ x) ^ 2 + 2 * a x ^ 2) := by
        refine Finset.sum_le_sum fun x _ => ?_
        linarith only [sq_nonneg (a (σ x) - a x)]
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          Equiv.sum_comp σ (fun x => a x ^ 2)]
        linarith
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun x => |a (σ x) + a x|) (fun x => |a (σ x) - a x|)
  simp only [← abs_mul, ← sq_sub_sq, sq_abs] at h
  apply Real.le_sqrt_of_sq_le
  have hd : 0 ≤ ∑ x, (a (σ x) - a x) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith only [h, mul_le_mul_of_nonneg_right hplus hd]

/-- Bound the weighted density of an orbit segment by the shift energy of its amplitudes. -/
theorem density_sq (a r : X → ℝ) {k : ℕ} {K : ℝ} (hk : 1 ≤ k)
    (hr : ∀ x, 0 ≤ r x) (hK : ∀ x, ∑ j ∈ Finset.range k, r ((σ ^ j) x) ≤ K) :
    (k : ℝ) * (∑ x, r x * a x ^ 2) ≤
      K * ((∑ x, a x ^ 2) + ((k - 1 : ℕ) : ℝ) *
        √((∑ x, a x ^ 2) * ∑ x, (a (σ x) - a x) ^ 2)) := by
  rcases isEmpty_or_nonempty X with hempty | hne
  · simp
  obtain ⟨x⟩ := hne
  have hK0 : 0 ≤ K := (Finset.sum_nonneg fun _ _ => hr _).trans (hK x)
  refine (density σ (fun x => a x ^ 2) r hk (fun _ => sq_nonneg _) hr hK).trans ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (half_variation_sq σ a) (Nat.cast_nonneg _))) hK0

end OrbitDensity

/-! Finite weighted rounding for simultaneous downward-closed budgets. -/
namespace Budget

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι]

/-- A division-free quadratic minorant for clipping directly at the target. -/
theorem clip_bound {f μ y : ℝ} (hf : 0 ≤ f) (hm : f ≤ μ) (hy : 0 ≤ y) :
    f * (4 * μ * y - y ^ 2) ≤ 4 * μ ^ 2 * min f y := by
  rcases le_total f y with h | h
  · rw [min_eq_left h]
    linarith only [mul_nonneg hf (sq_nonneg (y - 2 * μ))]
  · rw [min_eq_right h]
    linarith only [mul_nonneg (mul_nonneg (hf.trans hm) hy) (sub_nonneg.mpr hm),
      mul_nonneg hf (sq_nonneg y)]

theorem clip_mean (p Y : Ω → ℝ) (f μ : ℝ)
    (hp : ∀ w, 0 ≤ p w) (hY : ∀ w, 0 ≤ Y w) (hf : 0 ≤ f) (hm : f ≤ μ)
    (h₁ : ∑ w, p w * Y w = μ) (h₂ : ∑ w, p w * Y w ^ 2 ≤ 2 * μ ^ 2) :
    f / 2 ≤ ∑ w, p w * min f (Y w) := by
  rcases (hf.trans hm).eq_or_lt with h | h
  · have hz := le_antisymm (hm.trans h.ge) hf
    rw [hz, zero_div]
    exact Finset.sum_nonneg fun w _ => mul_nonneg (hp w) (le_min le_rfl (hY w))
  apply le_of_mul_le_mul_left _ (mul_pos (show (0 : ℝ) < 4 by norm_num) (pow_pos h 2))
  calc
    _ ≤ f * (4 * μ * (∑ w, p w * Y w) - ∑ w, p w * Y w ^ 2) := by
      rw [h₁]
      linarith only [mul_le_mul_of_nonneg_left h₂ hf]
    _ ≤ _ := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun w _ => ?_
      linarith only [mul_le_mul_of_nonneg_left (clip_bound hf hm (hY w)) (hp w)]

/-- One positive-probability outcome works for every budget. -/
theorem exists_round (p : Ω → ℝ) (Y : Ω → ι → ℝ) (f μ : ι → ℝ)
    (hp : ∀ w, 0 ≤ p w) (ht : ∑ w, p w = 1)
    (hY : ∀ w i, 0 ≤ Y w i) (hf : ∀ i, 0 ≤ f i) (hm : ∀ i, f i ≤ μ i)
    (h₁ : ∀ i, ∑ w, p w * Y w i = μ i)
    (h₂ : ∀ i, ∑ w, p w * Y w i ^ 2 ≤ 2 * μ i ^ 2)
    (P : (ι → ℝ) → Prop) (down : ∀ g, (∀ i, 0 ≤ g i) → (∀ i, g i ≤ f i) → P g) :
    ∃ w, ∃ g : ι → ℝ, 0 < p w ∧ P g ∧ (∀ i, 0 ≤ g i) ∧ (∀ i, g i ≤ f i) ∧
      (∀ i, g i ≤ Y w i) ∧ (∑ i, f i) / 2 ≤ ∑ i, g i := by
  let G := fun w i => min (f i) (Y w i)
  have hav : (∑ i, f i) / 2 ≤ ∑ w, p w * ∑ i, G w i := by
    rw [div_eq_mul_inv, Finset.sum_mul]
    simp only [Finset.mul_sum, ← div_eq_mul_inv]
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun i _ =>
      clip_mean p (fun w => Y w i) _ _ hp (fun w => hY w i) (hf i) (hm i) (h₁ i) (h₂ i)
  have hex : ∃ w, 0 < p w ∧ (∑ i, f i) / 2 ≤ ∑ i, G w i := by
    by_contra! hn
    have hpos : ∃ a, 0 < p a := by
      by_contra! h
      have hh := Finset.sum_nonpos (s := Finset.univ) (fun a _ => h a)
      rw [ht] at hh
      exact one_pos.not_ge hh
    obtain ⟨a, hpa⟩ := hpos
    have hs : (∑ w, p w * ∑ i, G w i) < ∑ w, p w * ((∑ i, f i) / 2) := by
      refine Finset.sum_lt_sum (fun w _ => ?_) ⟨a, Finset.mem_univ a, mul_lt_mul_of_pos_left (hn a hpa) hpa⟩
      rcases (hp w).eq_or_lt with h | h
      · simp [← h]
      exact mul_le_mul_of_nonneg_left (hn w h).le h.le
    rw [← Finset.sum_mul, ht, one_mul] at hs
    exact hs.not_ge hav
  obtain ⟨w, hw, hwG⟩ := hex
  have h0 : ∀ i, 0 ≤ G w i := fun i => le_min (hf i) (hY w i)
  have hle : ∀ i, G w i ≤ f i := fun i => min_le_left _ _
  exact ⟨w, G w, hw, down _ h0 hle, h0, hle, fun i => min_le_right _ _, hwG⟩

/-- The clipped allocation retains half of the target mass under simultaneous linear budgets. -/
theorem exists_budget {κ : Type*} (p : Ω → ℝ) (Y : Ω → ι → ℝ) (f μ : ι → ℝ)
    (hp : ∀ w, 0 ≤ p w) (ht : ∑ w, p w = 1)
    (hY : ∀ w i, 0 ≤ Y w i) (hf : ∀ i, 0 ≤ f i) (hm : ∀ i, f i ≤ μ i)
    (h₁ : ∀ i, ∑ w, p w * Y w i = μ i)
    (h₂ : ∀ i, ∑ w, p w * Y w i ^ 2 ≤ 2 * μ i ^ 2)
    (C : κ → ι → ℝ) (d : κ → ℝ) (hC : ∀ k i, 0 ≤ C k i)
    (hd : ∀ k, ∑ i, C k i * f i ≤ d k) :
    ∃ w, ∃ g : ι → ℝ, 0 < p w ∧ (∀ k, ∑ i, C k i * g i ≤ d k) ∧ (∀ i, 0 ≤ g i) ∧
      (∀ i, g i ≤ f i) ∧ (∀ i, g i ≤ Y w i) ∧ (∑ i, f i) / 2 ≤ ∑ i, g i := by
  apply exists_round p Y f μ hp ht hY hf hm h₁ h₂ (fun g => ∀ k, ∑ i, C k i * g i ≤ d k)
  intro g _ hle k
  exact (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hle i) (hC k i)).trans (hd k)

end Budget

/-! Directed edge costs with gains and one-sided discrepancies. -/
namespace Flow

/-- A zero edge is allowed. In the equality case R = W the determinant
condition forces both to be zero. -/
theorem edge {x y g W R Q : ℝ} (hx : 0 ≤ x)
    (hR : 0 ≤ R) (hQ : 0 ≤ Q) (hRW : R ≤ W)
    (hdet : W * R ≤ Q * (W - R)) :
    R * x ^ 2 - Q * g ^ 2 * y ^ 2 ≤ W * (max (x - g * y) 0) ^ 2 := by
  rw [mul_assoc Q, ← mul_pow]
  rcases hRW.eq_or_lt with h | h
  · subst W
    have hr : R = 0 := by nlinarith [sq_nonneg R]
    rw [hr, zero_mul, zero_mul]
    exact sub_le_self _ (mul_nonneg hQ (sq_nonneg _))
  have hp := sub_pos.mpr h
  rcases le_total 0 (x - g * y) with hl | hl
  · rw [max_eq_left hl]
    apply (mul_le_mul_iff_right₀ hp).mp
    have hid : (W - R) * (W * (x - g * y) ^ 2) -
        (W - R) * (R * x ^ 2 - Q * (g * y) ^ 2) =
        ((W - R) * x - W * (g * y)) ^ 2 +
          (Q * (W - R) - W * R) * (g * y) ^ 2 := by ring
    rw [← sub_nonneg, hid]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hdet) (sq_nonneg _))
  · rw [max_eq_right hl, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_nonpos]
    have hrq : R ≤ Q := by
      apply (mul_le_mul_iff_left₀ hp).mp
      exact (mul_le_mul_of_nonneg_left (sub_le_self W hR) hR).trans
        ((mul_comm R W).le.trans hdet)
    exact mul_le_mul hrq (pow_le_pow_left₀ hx (sub_nonpos.mp hl) 2) (sq_nonneg _) hQ

variable {I E : Type*} [Fintype I] [Fintype E] [DecidableEq I]

theorem sum_by_vertex (s : E → I) (u : E → ℝ) (v : I → ℝ) :
    ∑ i, (∑ e with s e = i, u e) * v i = ∑ e, u e * v (s e) := by
  simp only [Finset.sum_mul, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

/-- Vertex residuals are covered by a base allowance and the total directed
edge cost. The proof permits loops, parallel edges and signed gains. -/
theorem global_bound (s t : E → I) (x m r : I → ℝ) (W R Q g : E → ℝ) (α : ℝ)
    (hx : ∀ i, 0 ≤ x i) (hα : 0 ≤ α)
    (hm : ∑ i, m i * x i ^ 2 ≤ 1)
    (hR : ∀ e, 0 ≤ R e) (hQ : ∀ e, 0 ≤ Q e) (hRW : ∀ e, R e ≤ W e)
    (hdet : ∀ e, W e * R e ≤ Q e * (W e - R e))
    (hcap : ∀ i, r i * m i ≤ α * m i + (∑ e with s e = i, R e) -
      ∑ e with t e = i, Q e * g e ^ 2) :
    ∑ i, r i * m i * x i ^ 2 ≤
      α + ∑ e, W e * (max (x (s e) - g e * x (t e)) 0) ^ 2 := by
  calc
    _ ≤ ∑ i, (α * m i + (∑ e with s e = i, R e) -
        ∑ e with t e = i, Q e * g e ^ 2) * x i ^ 2 :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hcap i) (sq_nonneg _)
    _ = α * (∑ i, m i * x i ^ 2) +
        ∑ e, (R e * x (s e) ^ 2 - Q e * g e ^ 2 * x (t e) ^ 2) := by
      simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [sum_by_vertex s R (fun i => x i ^ 2),
          sum_by_vertex t (fun e => Q e * g e ^ 2) (fun i => x i ^ 2), add_sub_assoc]
      simp only [Finset.mul_sum, mul_assoc]
    _ ≤ _ := add_le_add ((mul_le_mul_of_nonneg_left hm hα).trans (mul_one α).le)
      (Finset.sum_le_sum fun e _ => edge (hx (s e)) (hR e) (hQ e) (hRW e) (hdet e))

end Flow

/-! Retaining a common family of layers with one total loss bound. -/
namespace Sweep

variable {I L : Type*} [DecidableEq I]

/-- Total thickness at a vertex on the specified layers. -/
noncomputable def thickness (S : L → Finset I) (h : L → ℝ) (A : Finset L) (i : I) : ℝ :=
  ∑ l ∈ A, if i ∈ S l then h l else 0

noncomputable def retained (S : L → Finset I) (h : L → ℝ) (m θ : I → ℝ)
    (A : Finset L) (i : I) : ℝ :=
  m i * θ i * thickness S h A i

theorem retained_nonneg (S : L → Finset I) (h : L → ℝ) (m θ : I → ℝ)
    (hh : ∀ l, 0 ≤ h l) (hm : ∀ i, 0 ≤ m i) (ht : ∀ i, 0 ≤ θ i)
    (A : Finset L) (i : I) : 0 ≤ retained S h m θ A i := by
  apply mul_nonneg (mul_nonneg (hm i) (ht i))
  refine Finset.sum_nonneg fun l _ => ?_
  split_ifs
  · exact hh l
  · exact le_rfl

variable [Fintype I]

/-- Exact weighted loss on any subfamily. -/
theorem retained_mass (S : L → Finset I) (h : L → ℝ) (m θ : I → ℝ) (A : Finset L) :
    ∑ i, retained S h m θ A i = ∑ l ∈ A, h l * ∑ i ∈ S l, m i * θ i := by
  simp only [retained, thickness, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [mul_ite, mul_zero, ← Finset.sum_filter]
  have he : Finset.univ.filter (fun i => i ∈ S l) = S l := by ext; simp
  rw [he]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

variable [Fintype L] [DecidableEq L]

omit [Fintype I] in
theorem split_layers (S : L → Finset I) (h : L → ℝ) (m θ : I → ℝ)
    (bad : Finset L) (i : I) :
    retained S h m θ Finset.univ i =
      retained S h m θ badᶜ i + retained S h m θ bad i := by
  unfold retained thickness
  rw [← mul_add, add_comm, Finset.sum_add_sum_compl]

/-- Discard bad layers once, preserving every downward-closed feasibility constraint. -/
theorem sweep (S : L → Finset I) (h : L → ℝ) (m θ : I → ℝ)
    (hh : ∀ l, 0 ≤ h l) (hm : ∀ i, 0 ≤ m i) (ht : ∀ i, 0 ≤ θ i) (ht' : ∀ i, θ i ≤ 1)
    (bad : Finset L) (β : ℝ) (hb : ∑ l ∈ bad, h l * ∑ i ∈ S l, m i ≤ β)
    (P : (I → ℝ) → Prop)
    (down : ∀ f g, (∀ i, 0 ≤ g i) → (∀ i, g i ≤ f i) → P f → P g) :
    let f := retained S h m θ Finset.univ
    let g := retained S h m θ badᶜ
    (∀ i, 0 ≤ g i) ∧ (∀ i, g i ≤ f i) ∧ (∑ i, f i) ≤ (∑ i, g i) + β ∧ (P f → P g) := by
  have hn := retained_nonneg S h m θ hh hm ht
  have hle : ∀ i, retained S h m θ badᶜ i ≤ retained S h m θ Finset.univ i := by
    intro i
    rw [split_layers S h m θ bad i]
    exact le_add_of_nonneg_right (hn bad i)
  refine ⟨hn badᶜ, hle, ?_, down _ _ (hn badᶜ) hle⟩
  simp only [split_layers S h m θ bad, Finset.sum_add_distrib]
  apply add_le_add le_rfl
  rw [retained_mass]
  refine le_trans (Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_ (hh l)) hb
  exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (hm i) (ht' i)

end Sweep

/-! Splitting a feasible allocation under two scaled capacity bounds. -/
namespace Split

variable {ι : Type*} {A B : ℝ} {e f z g : ι → ℝ} {P : (ι → ℝ) → Prop}

/-- Greedily allocate up to the first scaled capacity and assign the rest to the second.
The two unscaled allocations are dominated by the original one. -/
theorem split_pointwise (hA : 1 ≤ A) (hB : 1 ≤ B)
    (he : ∀ i, 0 ≤ e i) (hf : ∀ i, 0 ≤ f i)
    (hg : ∀ i, 0 ≤ g i) (hm : ∀ i, g i ≤ A * e i + B * f i) :
    ∃ a b : ι → ℝ, (∀ i, 0 ≤ a i) ∧ (∀ i, a i ≤ e i) ∧ (∀ i, a i ≤ g i) ∧
      (∀ i, 0 ≤ b i) ∧ (∀ i, b i ≤ f i) ∧ (∀ i, b i ≤ g i) ∧
      ∀ i, g i = A * a i + B * b i := by
  have ha : 0 < A := lt_of_lt_of_le zero_lt_one hA
  have hb : 0 < B := lt_of_lt_of_le zero_lt_one hB
  let x := fun i => min (g i) (A * e i)
  have hx (i) : 0 ≤ x i := le_min (hg i) (mul_nonneg ha.le (he i))
  have hy (i) : 0 ≤ g i - x i := sub_nonneg.mpr (min_le_left _ _)
  refine ⟨fun i => x i / A, fun i => (g i - x i) / B,
    fun i => div_nonneg (hx i) ha.le, ?_, ?_,
    fun i => div_nonneg (hy i) hb.le, ?_, ?_, ?_⟩
  · intro i
    rw [div_le_iff₀ ha, mul_comm (e i)]
    exact min_le_right _ _
  · exact fun i => (div_le_self (hx i) hA).trans (min_le_left _ _)
  · intro i
    rw [div_le_iff₀ hb, mul_comm (f i), sub_le_comm]
    exact le_min (sub_le_self _ (mul_nonneg hb.le (hf i))) (sub_le_iff_le_add.mpr (hm i))
  · exact fun i => (div_le_self (hy i) hB).trans (sub_le_self _ (hx i))
  · intro i
    rw [mul_div_cancel₀ _ ha.ne', mul_div_cancel₀ _ hb.ne', add_sub_cancel]

variable [Fintype ι]

/-- Both allocations satisfy the same downward-closed budget. -/
theorem split_weighted (hA : 1 ≤ A) (hB : 1 ≤ B)
    (he : ∀ i, 0 ≤ e i) (hf : ∀ i, 0 ≤ f i)
    (hz : ∀ i, z i ≤ A * e i + B * f i)
    (hg : ∀ i, 0 ≤ g i) (hgz : ∀ i, g i ≤ z i)
    (hP : P g) (down : ∀ x y, P y → (∀ i, 0 ≤ x i) → (∀ i, x i ≤ y i) → P x) :
    ∃ a b : ι → ℝ, (∀ i, 0 ≤ a i) ∧ (∀ i, a i ≤ e i) ∧ P a ∧
      (∀ i, 0 ≤ b i) ∧ (∀ i, b i ≤ f i) ∧ P b ∧
      (∑ i, g i) ≤ A * (∑ i, a i) + B * (∑ i, b i) := by
  obtain ⟨a, b, ha, hae, hag, hb, hbf, hbg, heq⟩ :=
    split_pointwise hA hB he hf hg (fun i => (hgz i).trans (hz i))
  refine ⟨a, b, ha, hae, down a g hP ha hag, hb, hbf, down b g hP hb hbg, ?_⟩
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact (Finset.sum_congr rfl fun i _ => heq i).le

theorem split_two (he : ∀ i, 0 ≤ e i) (hf : ∀ i, 0 ≤ f i)
    (hz : ∀ i, z i ≤ 2 * (e i + f i))
    (hg : ∀ i, 0 ≤ g i) (hgz : ∀ i, g i ≤ z i)
    (hP : P g) (down : ∀ x y, P y → (∀ i, 0 ≤ x i) → (∀ i, x i ≤ y i) → P x) :
    ∃ a b : ι → ℝ, (∀ i, 0 ≤ a i) ∧ (∀ i, a i ≤ e i) ∧ P a ∧
      (∀ i, 0 ≤ b i) ∧ (∀ i, b i ≤ f i) ∧ P b ∧
      (∑ i, g i) ≤ 2 * ((∑ i, a i) + ∑ i, b i) := by
  simp only [mul_add] at hz ⊢
  exact split_weighted one_le_two one_le_two he hf hz hg hgz hP down

end Split

end GoldbachCircleToolkit.SignedLayerComparison
