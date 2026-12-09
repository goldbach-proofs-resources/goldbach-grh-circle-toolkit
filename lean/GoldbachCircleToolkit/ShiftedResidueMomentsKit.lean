import Mathlib

/-!
# Integer moments of weighted residue classes on a translated interval

The homogeneous system on `range H` dominates every choice of target
residues on any subset of an interval of length H. The comparison is exact
at the zero shift for nonnegative real weights. Moduli may repeat and need
not be coprime.

Contributed by lmhy006 under Apache-2.0.
-/

namespace GoldbachCircleToolkit.ShiftedResidueMoments

open Finset

variable {ι : Type*}

/-- Weighted sum of the congruences satisfied at n. -/
def residueSum {R : Type*} [AddCommMonoid R] (I : Finset ι) (m a : ι → ℕ)
    (w : ι → R) (n : ℕ) : R :=
  ∑ i ∈ I.filter (fun i => Nat.ModEq (m i) n (a i)), w i

private theorem expand (I : Finset ι) (m a : ι → ℕ) (w : ι → ℝ) (S : Finset ℕ) (k : ℕ) :
    (∑ n ∈ S, residueSum I m a w n ^ (k+1)) =
      ∑ i ∈ I, w i * ∑ n ∈ S.filter (fun n => Nat.ModEq (m i) n (a i)),
        residueSum I m a w n ^ k := by
  calc
    _ = ∑ n ∈ S, ∑ i ∈ I, if Nat.ModEq (m i) n (a i) then
          w i * residueSum I m a w n ^ k else 0 := by
      refine sum_congr rfl fun n _ => ?_
      rw [pow_succ',← sum_filter,← sum_mul]
      rfl
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ => by rw [← sum_filter,mul_sum]

/-- Each nonempty intersection of classes embeds into the homogeneous
intersection by translation by its least point, including that point itself. -/
theorem nonneg_moment_le (I : Finset ι) (m a : ι → ℕ) (w : ι → ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i) (k : ℕ) (S T : Finset ℕ)
    (hd : ∀ x ∈ S, ∀ y ∈ S, x ≤ y → y-x ∈ T) :
    (∑ n ∈ S, residueSum I m a w n ^ k) ≤
      ∑ n ∈ T, residueSum I m (fun _ => 0) w n ^ k := by
  induction k generalizing S T with
  | zero =>
    simp only [pow_zero,sum_const,nsmul_eq_mul,mul_one]
    apply Nat.cast_le.mpr
    by_cases h : S.Nonempty
    · let x := S.min' h
      have hx : x ∈ S := min'_mem ..
      have hle (y : ℕ) (hy : y ∈ S) : x ≤ y := min'_le _ _ hy
      apply card_le_card_of_injOn (fun y => y-x)
      · exact fun y hy => hd x hx y hy (hle y hy)
      · intro y hy z hz he
        change y-x=z-x at he
        have := hle y hy
        have := hle z hz
        omega
    · simp [not_nonempty_iff_eq_empty.mp h]
  | succ k ih =>
    rw [expand,expand]
    refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (ih _ _ ?_) (hw i hi)
    intro x hx y hy hxy
    obtain ⟨hxS,hxA⟩ := mem_filter.mp hx
    obtain ⟨hyS,hyA⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hd x hxS y hyS hxy,
      Nat.modEq_zero_iff_dvd.mpr ((Nat.modEq_iff_dvd' hxy).mp (hxA.trans hyA.symm))⟩

/-- Uniform comparison for normed additive group weights on any subset of
a half-open interval. The right hand side does not depend on the shift. -/
theorem norm_moment_le_range {R : Type*} [NormedAddCommGroup R]
    (I : Finset ι) (m a : ι → ℕ) (w : ι → R) (k : ℕ)
    {b H : ℕ} {S : Finset ℕ} (hS : S ⊆ Ico b (b+H)) :
    (∑ n ∈ S, ‖residueSum I m a w n‖ ^ k) ≤
      ∑ n ∈ range H, residueSum I m (fun _ => 0) (fun i => ‖w i‖) n ^ k := by
  refine le_trans ?_ (nonneg_moment_le I m a (fun i => ‖w i‖) (fun _ _ => norm_nonneg _) k S (range H) ?_)
  · exact sum_le_sum fun n _ => pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) _
  · intro x hx y hy _
    have h₁ := (mem_Ico.mp (hS hx)).1
    have h₂ := (mem_Ico.mp (hS hy)).2
    exact mem_range.mpr (by omega)

end GoldbachCircleToolkit.ShiftedResidueMoments
