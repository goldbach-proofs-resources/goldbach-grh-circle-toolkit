import GoldbachCircleToolkit.GroupedGeometricMeanKit

/-!
# Examples of summation by fibres

Apply the estimates to a positive function with a multiplicative
constraint on every union of fibres.
-/

open Finset GoldbachCircleToolkit.GroupedMeans
open Real (exp log)

namespace GoldbachCircleToolkit.GroupedMeansDemo

variable {α β : Type*} [DecidableEq β] {X : Finset α} {f : α → β} {u : α → ℝ}

/-- With at least k points per occupied fibre, the logarithmic loss
depends on the ratio |X|/k. -/
theorem geometric_sum (ne : X.Nonempty) {k : ℝ} (kp : 0 < k)
    (big : ∀ i ∈ X.image f,k ≤ size X f i)
    (bound : ∀ T ⊆ X.image f,T.Nonempty →
      exp ((∑ x ∈ group X f T,log (u x))/(group X f T).card) ≤
        (X.card:ℝ)/(group X f T).card) :
    ∑ x ∈ X,rate X f (fun y => log (u y)) (f x) ≤
      X.card*(1+log ((X.card:ℝ)/k)) := by
  rw [rate_sum]
  simpa only [Real.exp_zero,mul_one] using
    grouped_sum (g:=fun x => log (u x)) (C:=0) ne kp big (by
      intro T sub hit
      rw [zero_add]
      exact (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le
        (bound T sub hit))).mpr (bound T sub hit))

/-- The square-root test gives a uniform bound without a minimum
fibre size. The selected set of labels is arbitrary. -/
theorem square_root {I : Finset β} (sub : I ⊆ X.image f)
    (bound : ∀ T ⊆ I,T.Nonempty →
      (∑ x ∈ group X f T,log (u x))/(group X f T).card ≤
        log X.card-log (group X f T).card/2) :
    ∑ i ∈ I,size X f i*rate X f (fun y => log (u y)) i ≤
      2*X.card*Real.sqrt (group X f I).card := by
  have h := grouped_power (θ:=1/2) (C:=0) (g:=fun x => log (u x)) (by norm_num)
    (by norm_num) sub (by
      intro T inc ne
      have t := sum_pos (s:=T) (fun j hj => size_pos (sub (inc hj))) ne
      rw [size_sum] at t
      have xp : 0 < (X.card:ℝ) :=
        t.trans_le (Nat.cast_le.mpr (card_le_card (filter_subset ..)))
      rw [Real.log_div xp.ne' t.ne']
      linarith only [bound T inc ne])
  rw [Real.exp_zero,mul_one,←Real.sqrt_eq_rpow] at h
  linarith only [h]

end GoldbachCircleToolkit.GroupedMeansDemo
