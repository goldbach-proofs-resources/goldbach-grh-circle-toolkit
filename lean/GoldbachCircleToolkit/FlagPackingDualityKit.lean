/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Tactic.Ring
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Find

/-!
# Flag packing and covering certificates

A modular natural rank controls termination of uncrossing on a possibly infinite lattice.
All submodular loads decrease weakly at once. Feasible weights with matching cost
certify optimality and force tightness on the resulting flag.

Main entry points: packing_tight, exists_optimal_flag.
See docs/attribution.d/FlagPackingDualityKit.md for scope and provenance.
-/

namespace GoldbachCircleToolkit.FlagPackingDuality

section FiniteDuality

variable {I H : Type*} [Fintype I] [Fintype H]
    (r : I → H → ℝ) (d : I → ℝ) (k w : H → ℝ) (u : I → ℝ)

/-- The gap splits algebraically even for signed data and infeasible weights. -/
theorem gap :
    (∑ h, w h * k h) - (∑ i, u i * d i) =
      (∑ h, w h * (k h - ∑ i, u i * r i h)) +
      ∑ i, u i * ((∑ h, w h * r i h) - d i) := by
  have cross : (∑ h, w h * ∑ i, u i * r i h) = ∑ i, u i * ∑ h, w h * r i h := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun h _ => mul_left_comm _ _ _
  simp only [mul_sub, Finset.sum_sub_distrib, cross]
  linarith

variable (hw : ∀ h, 0 ≤ w h) (hu : ∀ i, 0 ≤ u i)
    (cover : ∀ i, d i ≤ ∑ h, w h * r i h)
    (pack : ∀ h, (∑ i, u i * r i h) ≤ k h)

include hw hu cover pack

/-- A feasible packing gives a lower bound on every feasible cover. -/
theorem weak : (∑ i, u i * d i) ≤ ∑ h, w h * k h := by
  rw [← sub_nonneg, gap r d k w u]
  exact add_nonneg
    (Finset.sum_nonneg fun h _ => mul_nonneg (hw h) (sub_nonneg.mpr (pack h)))
    (Finset.sum_nonneg fun i _ => mul_nonneg (hu i) (sub_nonneg.mpr (cover i)))

/-- Equal objectives are equivalent to all weighted slacks vanishing. -/
theorem complementary :
    (∑ h, w h * k h) = (∑ i, u i * d i) ↔
      (∀ h, w h * (k h - ∑ i, u i * r i h) = 0) ∧
      (∀ i, u i * ((∑ h, w h * r i h) - d i) = 0) := by
  have hp (h : H) : 0 ≤ w h * (k h - ∑ i, u i * r i h) :=
    mul_nonneg (hw h) (sub_nonneg.mpr (pack h))
  have hc (i : I) : 0 ≤ u i * ((∑ h, w h * r i h) - d i) :=
    mul_nonneg (hu i) (sub_nonneg.mpr (cover i))
  rw [← sub_eq_zero, gap r d k w u,
    add_eq_zero_iff_of_nonneg (Finset.sum_nonneg fun h _ => hp h)
      (Finset.sum_nonneg fun i _ => hc i),
    Finset.sum_eq_zero_iff_of_nonneg (fun h _ => hp h),
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hc i)]
  simp

/-- Matching values force equality on the positive supports. -/
theorem tight (heq : (∑ h, w h * k h) = ∑ i, u i * d i) :
    (∀ h, 0 < w h → (∑ i, u i * r i h) = k h) ∧
    (∀ i, 0 < u i → (∑ h, w h * r i h) = d i) := by
  obtain ⟨hp, hc⟩ := (complementary r d k w u hw hu cover pack).mp heq
  exact ⟨fun h hh => (sub_eq_zero.mp ((mul_eq_zero.mp (hp h)).resolve_left hh.ne')).symm,
    fun i hi => sub_eq_zero.mp ((mul_eq_zero.mp (hc i)).resolve_left hi.ne')⟩

end FiniteDuality

section Uncrossing

variable {L ι C : Type*} [Lattice L] (d : L → ℕ)
  (hd : ∀ A B, d (A ⊓ B) + d (A ⊔ B) = d A + d B) (hm : StrictMono d)

include hd hm in
/-- The exact gain in the sum of squared ranks. -/
theorem square_gain (A B : L) :
    d (A ⊓ B)^2 + d (A ⊔ B)^2 =
      d A^2 + d B^2 + 2 * (d A - d (A ⊓ B)) * (d B - d (A ⊓ B)) := by
  obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le (hm.monotone (inf_le_left : A ⊓ B ≤ A))
  obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le (hm.monotone (inf_le_right : A ⊓ B ≤ B))
  have hz : d (A ⊔ B) = d (A ⊓ B) + x + y := by have := hd A B; omega
  rw [hz, hx, hy, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
  ring

variable [AddCommMonoid C] [Preorder C] [IsOrderedAddMonoid C] (c : ι → L → C)
  (hc : ∀ i A B, c i (A ⊓ B) + c i (A ⊔ B) ≤ c i A + c i B)

/-- Sum a quantity with multiplicities. -/
def total {T : Type*} [AddCommMonoid T] (f : L → T) (S : Multiset L) : T :=
  (S.map f).sum

/-- Sum of squared ranks, counting repetitions. -/
def energy (S : Multiset L) : ℕ := total (fun X => d X ^ 2) S

include hd hm hc in
/-- Replace two terms by their meet and join without raising any load. -/
theorem uncross (A B : L) (S : Multiset L) :
    let P := A ::ₘ B ::ₘ S
    let Q := (A ⊓ B) ::ₘ (A ⊔ B) ::ₘ S
    Q.card = P.card ∧ total d Q = total d P ∧
      (∀ i, total (c i) Q ≤ total (c i) P) ∧
      energy d Q = energy d P + 2 * (d A - d (A ⊓ B)) * (d B - d (A ⊓ B)) := by
  dsimp only
  refine ⟨by simp, ?_, ?_, ?_⟩
  · simp only [total, Multiset.map_cons, Multiset.sum_cons, ← add_assoc, hd]
  · intro i
    simp only [total, Multiset.map_cons, Multiset.sum_cons, ← add_assoc]
    exact add_le_add_left (hc i A B) _
  · simp only [energy, total, Multiset.map_cons, Multiset.sum_cons, ← add_assoc]
    rw [square_gain d hd hm A B]
    omega

include hd hm hc in
/-- An incomparable pair permits a strict increase of energy. -/
theorem improve {S : Multiset L} {A B : L} (ha : A ∈ S) (hb : B ∈ S)
    (hab : ¬ A ≤ B) (hba : ¬ B ≤ A) :
    ∃ Q : Multiset L, Q.card = S.card ∧ total d Q = total d S ∧
      (∀ i, total (c i) Q ≤ total (c i) S) ∧ energy d S < energy d Q := by
  obtain ⟨T, rfl⟩ := Multiset.exists_cons_of_mem ha
  have hbt : B ∈ T := (Multiset.mem_cons.mp hb).resolve_left fun h => hba h.le
  obtain ⟨U, rfl⟩ := Multiset.exists_cons_of_mem hbt
  obtain ⟨hcard, hdim, hcost, he⟩ := uncross d hd hm c hc A B U
  refine ⟨_, hcard, hdim, hcost, ?_⟩
  have hx := hm (show A ⊓ B < A from lt_of_le_not_ge inf_le_left fun h => hab (h.trans inf_le_right))
  have hy := hm (show A ⊓ B < B from lt_of_le_not_ge inf_le_right fun h => hba (h.trans inf_le_left))
  rw [he]
  exact Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.sub_pos_of_lt hx))
    (Nat.sub_pos_of_lt hy))

include hd hm hc in
/-- Every packing of maximal energy under its own load bounds is a chain. -/
theorem chain (S : Multiset L)
    (hopt : ∀ Q : Multiset L, Q.card = S.card → total d Q = total d S →
      (∀ i, total (c i) Q ≤ total (c i) S) → energy d Q ≤ energy d S) :
    ∀ A ∈ S, ∀ B ∈ S, A ≤ B ∨ B ≤ A := by
  intro A ha B hb
  by_cases hab : A ≤ B
  · exact Or.inl hab
  right
  by_contra hba
  obtain ⟨Q, hs, he, hc', hlt⟩ := improve d hd hm c hc ha hb hab hba
  exact hlt.not_ge (hopt Q hs he hc')

omit [Lattice L] in
/-- The fixed total rank bounds energy even without a global rank bound. -/
theorem energy_le (S : Multiset L) : energy d S ≤ total d S ^ 2 := by
  induction S using Multiset.induction_on with
  | empty => simp [energy, total]
  | cons A S ih =>
    simp only [energy, total, Multiset.map_cons, Multiset.sum_cons] at ih ⊢
    rw [add_sq]
    omega

include hd hm hc in
/-- Every integer packing has a flag representative of the same size and rank,
with no larger load in any coordinate. The lattice and index type may be infinite. -/
theorem exists_flag (S : Multiset L) :
    ∃ T : Multiset L, T.card = S.card ∧ total d T = total d S ∧
      (∀ i, total (c i) T ≤ total (c i) S) ∧
      (∀ A ∈ T, ∀ B ∈ T, A ≤ B ∨ B ≤ A) := by
  classical
  let P := fun e => ∃ T : Multiset L, T.card = S.card ∧ total d T = total d S ∧
    (∀ i, total (c i) T ≤ total (c i) S) ∧ energy d T = e
  have hS : P (energy d S) := ⟨S, rfl, rfl, fun _ => le_rfl, rfl⟩
  obtain ⟨T, hcard, hdim, hcost, he⟩ := Nat.findGreatest_spec (P := P) (energy_le d S) hS
  refine ⟨T, hcard, hdim, hcost, chain d hd hm c hc T ?_⟩
  intro Q hq hr hl
  rw [he]
  have hdim' := hr.trans hdim
  apply Nat.le_findGreatest
  · rw [← hdim']
    exact energy_le d Q
  · exact ⟨Q, hq.trans hcard, hdim', fun i => (hl i).trans (hcost i), rfl⟩

end Uncrossing

section Certificates

variable {L ι : Type*} [Fintype ι] (d : L → ℕ) (c : ι → L → ℝ) (w k : ι → ℝ)

/-- Summing the covering inequalities over an integer packing. -/
theorem cover_total (cover : ∀ A, (d A : ℝ) ≤ ∑ i, w i * c i A) (S : Multiset L) :
    (↑(total d S) : ℝ) ≤ ∑ i, w i * total (c i) S := by
  induction S using Multiset.induction_on with
  | empty => simp [total]
  | cons A S ih =>
    simp only [total, Multiset.map_cons, Multiset.sum_cons, Nat.cast_add, mul_add,
      Finset.sum_add_distrib]
    exact add_le_add (cover A) ih

/-- Weak duality without any finiteness assumption on the family of objects. -/
theorem packing_bound (hw : ∀ i, 0 ≤ w i) (cover : ∀ A, (d A : ℝ) ≤ ∑ i, w i * c i A)
    (S : Multiset L) (pack : ∀ i, total (c i) S ≤ k i) :
    (↑(total d S) : ℝ) ≤ ∑ i, w i * k i :=
  (cover_total d c w cover S).trans
    (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (pack i) (hw i))

/-- A matching cover saturates every positively priced budget and every packed object. -/
theorem packing_tight (hw : ∀ i, 0 ≤ w i) (cover : ∀ A, (d A : ℝ) ≤ ∑ i, w i * c i A)
    (S : Multiset L) (pack : ∀ i, total (c i) S ≤ k i)
    (matchCost : (↑(total d S) : ℝ) = ∑ i, w i * k i) :
    (∀ i, 0 < w i → total (c i) S = k i) ∧
    (∀ A ∈ S, (d A : ℝ) = ∑ i, w i * c i A) := by
  have h₁ := cover_total d c w cover S
  have h₂ : (∑ i, w i * total (c i) S) ≤ ∑ i, w i * k i :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (pack i) (hw i)
  constructor
  · have hz : (∑ i, w i * (k i - total (c i) S)) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr (le_antisymm (matchCost ▸ h₁) h₂)
    have he := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => mul_nonneg (hw i) (sub_nonneg.mpr (pack i)))).mp hz
    intro i hi
    exact (sub_eq_zero.mp ((mul_eq_zero.mp (he i (Finset.mem_univ i))).resolve_left hi.ne')).symm
  · intro A ha
    obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem ha
    have he := h₂.trans matchCost.ge
    simp only [total, Multiset.map_cons, Multiset.sum_cons, Nat.cast_add, mul_add,
      Finset.sum_add_distrib] at he
    have hr := cover_total d c w cover R
    unfold total at hr
    exact le_antisymm (cover A) (by linarith)

variable [Lattice L]

/-- A matched integer packing can be replaced by a tight flag. Its rank dominates
all feasible integer packings, and its value bounds every other cover from below. -/
theorem exists_optimal_flag
    (hd : ∀ A B, d (A ⊓ B) + d (A ⊔ B) = d A + d B) (hm : StrictMono d)
    (hc : ∀ i A B, c i (A ⊓ B) + c i (A ⊔ B) ≤ c i A + c i B)
    (hw : ∀ i, 0 ≤ w i) (cover : ∀ A, (d A : ℝ) ≤ ∑ i, w i * c i A)
    (S : Multiset L) (pack : ∀ i, total (c i) S ≤ k i)
    (matchCost : (↑(total d S) : ℝ) = ∑ i, w i * k i) :
    ∃ T : Multiset L, T.card = S.card ∧ total d T = total d S ∧
      (∀ i, total (c i) T ≤ total (c i) S) ∧
      (∀ A ∈ T, ∀ B ∈ T, A ≤ B ∨ B ≤ A) ∧
      (∀ i, 0 < w i → total (c i) T = k i) ∧
      (∀ A ∈ T, (d A : ℝ) = ∑ i, w i * c i A) ∧
      (∀ Q : Multiset L, (∀ i, total (c i) Q ≤ k i) → total d Q ≤ total d T) ∧
      (∀ v : ι → ℝ, (∀ i, 0 ≤ v i) → (∀ A, (d A : ℝ) ≤ ∑ i, v i * c i A) →
        (↑(total d T) : ℝ) ≤ ∑ i, v i * k i) := by
  obtain ⟨T, hs, hr, hl, ht⟩ := exists_flag d hd hm c hc S
  have hp := fun i => (hl i).trans (pack i)
  have he : (↑(total d T) : ℝ) = ∑ i, w i * k i := by rw [hr, matchCost]
  obtain ⟨hpos, hrow⟩ := packing_tight d c w k hw cover T hp he
  refine ⟨T, hs, hr, hl, ht, hpos, hrow, ?_, ?_⟩
  · intro Q hQ
    exact Nat.cast_le (α := ℝ) |>.mp ((packing_bound d c w k hw cover Q hQ).trans he.ge)
  · exact fun v hv hv' => packing_bound d c v k hv hv' T hp

end Certificates

end GoldbachCircleToolkit.FlagPackingDuality
