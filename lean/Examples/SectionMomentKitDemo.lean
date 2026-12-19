import GoldbachCircleToolkit.SectionMomentKit

/-!
Applications to disjoint columns, counting measure and row-dependent caps.
-/

namespace GoldbachCircleToolkit.SectionMomentDemo

open Finset SectionMoment

open scoped Classical
variable {ι κ : Type*} {S : Finset ι} {T : Finset κ} {C : ι → κ → Prop}
  {w : ι → ℝ} {v : κ → ℝ} {K B : ℝ} {n : ℕ}

/-- For columns with intersection mass zero, the moment only sees diagonal terms. -/
theorem disjoint_bound (pw : ∀ i ∈ S,0 ≤ w i) (pv : ∀ t ∈ T,0 ≤ v t)
    (h : SmallIntersections S T C v 0) (hn : 0 < n) :
    (∑ t ∈ T,v t*loadAt S C w t^n) ≤ ∑ i ∈ S,w i^n*mass T v (C i) := by
  simpa using moment pw pv h hn

/-- Unit row and column weights specialize the estimate to a fourth moment
of incidence counts. -/
theorem incidence_fourth
    (h : ∀ i ∈ S,∀ j ∈ S,i ≠ j →
      ((T.filter fun t => C i t ∧ C j t).card:ℝ) ≤ K)
    (size : ∀ i ∈ S,((T.filter (C i)).card:ℝ) ≤ B) :
    (∑ t ∈ T,((S.filter fun i => C i t).card:ℝ)^4) ≤
      K*(S.card:ℝ)^4 + (B-K)*S.card := by
  have small : SmallIntersections S T C (fun _ => 1) K := by
    intro i hi j hj ne
    have eq : mass T (fun _ => 1) (fun t => C i t ∧ C j t) =
        ((T.filter fun t => C i t ∧ C j t).card:ℝ) := by
      simp only [mass,sum_const,nsmul_eq_mul,mul_one]
    exact eq.le.trans (h i hi j hj ne)
  have col : ∀ i ∈ S,mass T (fun _ => 1) (C i) ≤ B := by
    intro i hi
    simpa [mass] using size i hi
  simpa [loadAt] using moment_le (w:=fun _ => 1)
    (fun _ _ => zero_le_one) (fun _ _ => zero_le_one) small col (show 0 < 4 by decide)

/-- The fourth-power bound can keep a different quadratic cutoff on each row. -/
theorem clipped_fourth (pw : ∀ i ∈ S,0 ≤ w i) (pv : ∀ t ∈ T,0 ≤ v t)
    (h : SmallIntersections S T C v K) (kp : 0 ≤ K) (r : κ → ℝ) :
    (∑ t ∈ T,v t*(min (r t) (loadAt S C w t^2)*loadAt S C w t^2)) ≤
      K*(∑ i ∈ S,w i)^4 +
        ∑ i ∈ S,∑ t ∈ T with C i t,v t*(min (r t) (w i^2)*w i^2) := by
  simpa only [cutPower,one_mul] using pure_bound pw pv h (by decide : 0 < 2+2)
    (power_defect zero_le_one (by decide : 0 < 2) 2 r) zero_le_one kp

end GoldbachCircleToolkit.SectionMomentDemo
