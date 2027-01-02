import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Column covariance and four-corner averages

For a finite real matrix, sample two rows and two columns independently with
replacement. The mean product of the four entries dominates the square
of the second moment of the column averages. A bounded column test with
absolute covariance at least δ gives the lower bound (density² + δ²)².

For a binary matrix, removing repeated rows or columns costs at most the
sum of the reciprocal dimensions. A strictly positive remainder gives
a rectangle with four entries equal to one.

For labels of the form N − qb, the four corners of a rectangle with
distinct row and column coordinates determine its integer center.
-/

noncomputable section
open Finset
namespace GoldbachCircleToolkit.ColumnCovarianceRectangleKit

variable {α β : Type*} {I : Finset α} {J : Finset β}

def avg (I : Finset α) (f : α → ℝ) := (I.card : ℝ)⁻¹ * ∑ i ∈ I, f i

theorem avg_le {f g : α → ℝ} (h : ∀ i ∈ I, f i ≤ g i) : avg I f ≤ avg I g :=
  mul_le_mul_of_nonneg_left (sum_le_sum h) (inv_nonneg.mpr (Nat.cast_nonneg _))

theorem avg_const (hi : I.Nonempty) (a : ℝ) : avg I (fun _ => a) = a := by
  have pos : (0:ℝ)<I.card := by exact_mod_cast hi.card_pos
  rw [avg,sum_const,nsmul_eq_mul,←mul_assoc,inv_mul_cancel₀ pos.ne',one_mul]

theorem scale (I : Finset α) (a : ℝ) (f : α → ℝ) :
    avg I (fun i => a * f i) = a * avg I f := by
  rw [avg,← mul_sum,avg,mul_left_comm]

theorem scaleR (I : Finset α) (a : ℝ) (f : α → ℝ) :
    avg I (fun i => f i * a) = avg I f * a := by
  rw [avg,←sum_mul,avg,mul_assoc]

theorem subAvg (I : Finset α) (f g : α → ℝ) :
    avg I (fun i => f i - g i) = avg I f - avg I g := by
  rw [avg,sum_sub_distrib,mul_sub]
  rfl

theorem exchange (I : Finset α) (J : Finset β) (f : α → β → ℝ) :
    avg I (fun i => avg J (f i)) = avg J (fun j => avg I (fun i => f i j)) := by
  unfold avg
  rw [←mul_sum,←mul_sum,sum_comm,mul_left_comm]

theorem cs (I : Finset α) (f g : α → ℝ) :
    avg I (fun i => f i*g i)^2 ≤ avg I (fun i => f i^2)*avg I (fun i => g i^2) := by
  unfold avg
  rw [mul_pow,mul_mul_mul_comm (I.card:ℝ)⁻¹ _ (I.card:ℝ)⁻¹,←sq]
  exact mul_le_mul_of_nonneg_left (sum_mul_sq_le_sq_mul_sq I f g) (sq_nonneg _)

theorem square (hi : I.Nonempty) (f : α → ℝ) : (avg I f)^2 ≤ avg I (fun i => f i^2) := by
  simpa only [one_mul,one_pow,avg_const hi] using cs I (fun _ => 1) f

def col (I : Finset α) (A : α → β → ℝ) (j : β) := avg I (fun i => A i j)
def density (I : Finset α) (J : Finset β) (A : α → β → ℝ) := avg J (col I A)

/-- Average over ordered quadruples, including repeated rows and columns. -/
def C4 (I : Finset α) (J : Finset β) (A : α → β → ℝ) :=
  avg I fun i => avg I fun k => avg J fun j => avg J fun l =>
    (A i j * A k j) * (A i l * A k l)

/-- Covariance of the column averages with a test on column indices. -/
def cov (I : Finset α) (J : Finset β) (A : α → β → ℝ) (h : β → ℝ) :=
  avg I fun i => avg J fun j => (h j - avg J h) * A i j

theorem twoCopies (I : Finset α) (f : α → ℝ) :
    (avg I f)^2 = avg I (fun i => avg I (fun j => f i * f j)) := by
  simp only [scale,scaleR,sq]

/-- Two applications of the mean square bound after interchanging averages. -/
theorem moment (hi : I.Nonempty) (J : Finset β) (A : α → β → ℝ) :
    (avg J (fun j => (col I A j)^2))^2 ≤ C4 I J A := by
  let F := fun i k => avg J fun j => A i j * A k j
  have mean : avg J (fun j => (col I A j)^2) = avg I (fun i => avg I (F i)) := by
    unfold col
    simp only [twoCopies]
    rw [exchange]
    exact congrArg (avg I) (funext fun i => exchange J I (fun j k => A i j * A k j))
  rw [mean,C4]
  refine (square hi _).trans (avg_le fun i _ => ?_)
  refine (square hi _).trans ?_
  simp only [F,twoCopies,le_refl]

theorem varId (hi : I.Nonempty) (f : α → ℝ) :
    avg I (fun i => (f i-avg I f)^2) = avg I (fun i => f i^2) - (avg I f)^2 := by
  have pt : (fun i => (f i-avg I f)^2) =
      (fun i => f i^2 - (2 * avg I f * f i - (avg I f)^2)) := by
    funext i
    ring
  rw [pt,subAvg,subAvg,scale,avg_const hi]
  ring

theorem centered (hj : J.Nonempty) (I : Finset α) (A : α → β → ℝ) (h : β → ℝ) :
    cov I J A h = avg J (fun j => (h j-avg J h) * (col I A j-density I J A)) := by
  unfold cov
  rw [exchange]
  simp only [mul_sub,subAvg,scale,scaleR,avg_const hj,sub_self,zero_mul,sub_zero,col]

/-- Keep the loss from a nonzero mean of the column test. -/
theorem refined (hj : J.Nonempty) (I : Finset α) (A : α → β → ℝ) {h : β → ℝ}
    (cap : ∀ j ∈ J, |h j| ≤ 1) :
    (cov I J A h)^2 ≤ (1-(avg J h)^2) *
      (avg J (fun j => (col I A j)^2) - (density I J A)^2) := by
  have h2 : avg J (fun j => (h j)^2) ≤ 1 := by
    calc
      _ ≤ avg J (fun _ => 1) := by
        apply avg_le
        intro j hJ
        simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (cap j hJ) 2
      _ = 1 := avg_const hj _
  rw [centered hj,density]
  have x := cs J (fun j => h j - avg J h) (fun j => col I A j - avg J (col I A))
  rw [varId hj,varId hj] at x
  exact x.trans (mul_le_mul_of_nonneg_right (sub_le_sub_right h2 _)
    (sub_nonneg.mpr (square hj _)))

/-- A covariance lower bound increases the fourth-power density bound. -/
theorem gain (hi : I.Nonempty) (hj : J.Nonempty) (A : α → β → ℝ) {h : β → ℝ}
    (cap : ∀ j ∈ J, |h j| ≤ 1) {δ : ℝ} (pos : 0 ≤ δ) (signal : δ ≤ |cov I J A h|) :
    ((density I J A)^2+δ^2)^2 ≤ C4 I J A := by
  have lower := pow_le_pow_left₀ pos signal 2
  rw [sq_abs] at lower
  have compare := (lower.trans (refined hj I A cap)).trans
    (mul_le_mul_of_nonneg_right (sub_le_self (1:ℝ) (sq_nonneg (avg J h)))
      (sub_nonneg.mpr (square hj (col I A))))
  rw [one_mul] at compare
  have z : (density I J A)^2+δ^2 ≤ avg J (fun j => col I A j ^ 2) := by
    linarith only [compare]
  exact (pow_le_pow_left₀ (add_nonneg (sq_nonneg _) (sq_nonneg _)) z 2).trans (moment hi J A)

def cell (N q b : ℕ) := N-q*b

theorem corners {N q r b c : ℕ}
    (h₁ : q*b ≤ N) (h₂ : q*c ≤ N) (h₃ : r*b ≤ N) (h₄ : r*c ≤ N) :
    (N-cell N q b)*(N-cell N r c) = (N-cell N q c)*(N-cell N r b) := by
  unfold cell
  rw [Nat.sub_sub_self h₁,Nat.sub_sub_self h₄,Nat.sub_sub_self h₂,Nat.sub_sub_self h₃]
  ring

/-- The integer mixed difference is nonzero when both axes are distinct.
    The four corners may be re-used at a second center only if it is N. -/
theorem center {N q r b c : ℕ}
    (h₁ : q*b ≤ N) (h₂ : q*c ≤ N) (h₃ : r*b ≤ N) (h₄ : r*c ≤ N)
    (rows : q ≠ r) (cols : b ≠ c) (X : ℤ) :
    (X-cell N q b)*(X-cell N r c) = (X-cell N q c)*(X-cell N r b) ↔ X=N := by
  have nr : (q : ℤ) - r ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast rows)
  have nc : (b : ℤ) - c ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast cols)
  unfold cell
  rw [Nat.cast_sub h₁,Nat.cast_sub h₄,Nat.cast_sub h₂,Nat.cast_sub h₃]
  simp only [Nat.cast_mul]
  have eq : (X-((N:ℤ)-q*b))*(X-((N:ℤ)-r*c)) -
      (X-((N:ℤ)-q*c))*(X-((N:ℤ)-r*b)) = (X-N)*((q:ℤ)-r)*((b:ℤ)-c) := by ring
  rw [←sub_eq_zero,eq,mul_eq_zero,mul_eq_zero]
  simp only [nr,nc,or_false,sub_eq_zero]

theorem mixed {N q r b c : ℕ}
    (h₁ : q*b ≤ N) (h₂ : q*c ≤ N) (h₃ : r*b ≤ N) (h₄ : r*c ≤ N) :
    (cell N q c:ℤ) + cell N r b - cell N q b - cell N r c = ((q:ℤ)-r)*((b:ℤ)-c) := by
  unfold cell
  rw [Nat.cast_sub h₁,Nat.cast_sub h₄,Nat.cast_sub h₂,Nat.cast_sub h₃]
  simp only [Nat.cast_mul]
  ring

/-- The competing natural center must dominate all four values,
    to exclude spurious identities from truncated subtraction. -/
theorem natCenter {N M q r b c : ℕ}
    (h₁ : q*b ≤ N) (h₂ : q*c ≤ N) (h₃ : r*b ≤ N) (h₄ : r*c ≤ N)
    (rows : q ≠ r) (cols : b ≠ c)
    (k₁ : cell N q b ≤ M) (k₂ : cell N q c ≤ M)
    (k₃ : cell N r b ≤ M) (k₄ : cell N r c ≤ M)
    (eq : (M-cell N q b)*(M-cell N r c) = (M-cell N q c)*(M-cell N r b)) :
    M=N := by
  have a := congrArg (fun x : ℕ => (x:ℤ)) eq
  simp only [Nat.cast_mul,Nat.cast_sub k₁,Nat.cast_sub k₂,Nat.cast_sub k₃,Nat.cast_sub k₄] at a
  exact_mod_cast (center h₁ h₂ h₃ h₄ rows cols M).mp a

open scoped Classical

/-- Set terms with repeated indices to zero and keep the original denominator. -/
def off (I : Finset α) (J : Finset β) (A : α → β → ℝ) :=
  avg I fun i => avg I fun k => avg J fun j => avg J fun l =>
    if i = k ∨ j = l then 0 else (A i j * A k j) * (A i l * A k l)

theorem avg_congr {f g : α → ℝ} (same : ∀ i ∈ I, f i = g i) : avg I f = avg I g := by
  unfold avg
  exact congrArg _ (sum_congr rfl same)

theorem loose (hi : I.Nonempty) (hj : J.Nonempty)
    {A : α → β → ℝ} (binary : ∀ i ∈ I, ∀ j ∈ J, A i j = 0 ∨ A i j = 1) :
    C4 I J A ≤ off I J A + ((I.card:ℝ)⁻¹ + (J.card:ℝ)⁻¹) := by
  let cost := fun (i k : α) (j l : β) =>
    (if i = k then (1:ℝ) else 0) + (if j = l then (1:ℝ) else 0)
  have add (s : Finset α) (f g : α → ℝ) :
      avg s (fun i => f i + g i) = avg s f + avg s g := by
    rw [avg,sum_add_distrib,mul_add]
    rfl
  have add' (s : Finset β) (f g : β → ℝ) :
      avg s (fun i => f i + g i) = avg s f + avg s g := by
    rw [avg,sum_add_distrib,mul_add]
    rfl
  have ai (i : α) (hi' : i ∈ I) :
      avg I (fun k => if i=k then (1:ℝ) else 0) = (I.card:ℝ)⁻¹ := by simp [avg,hi']
  have aj (j : β) (hj' : j ∈ J) :
      avg J (fun l => if j=l then (1:ℝ) else 0) = (J.card:ℝ)⁻¹ := by simp [avg,hj']
  have constI (i : α) (hi' : i ∈ I) :
      avg I (fun k => avg J (fun j => avg J (cost i k j))) =
        (I.card:ℝ)⁻¹ + (J.card:ℝ)⁻¹ := by
    have constJ (k : α) : avg J (fun j => avg J (cost i k j)) =
        (if i=k then (1:ℝ) else 0) + (J.card:ℝ)⁻¹ := by
      rw [←avg_const hj ((if i=k then (1:ℝ) else 0) + (J.card:ℝ)⁻¹)]
      refine avg_congr fun j jmem => ?_
      have h := add' J (fun _ => if i=k then (1:ℝ) else 0) (fun l => if j=l then (1:ℝ) else 0)
      rw [avg_const hj] at h
      exact h.trans (congrArg (_ + ·) (aj j jmem))
    simp only [constJ,add,ai i hi',avg_const hi]
  have paid : avg I (fun i => avg I (fun k => avg J (fun j => avg J (cost i k j)))) =
      (I.card:ℝ)⁻¹ + (J.card:ℝ)⁻¹ := by
    rw [←avg_const hi ((I.card:ℝ)⁻¹ + (J.card:ℝ)⁻¹)]
    exact avg_congr constI
  rw [←paid,off,←add]
  apply avg_le
  intro i im
  rw [←add]
  apply avg_le
  intro k km
  rw [←add']
  apply avg_le
  intro j jm
  rw [←add']
  apply avg_le
  intro l lm
  unfold cost
  have one : (A i j * A k j) * (A i l * A k l) ≤ 1 := by
    rcases binary i im j jm with a|a <;> rcases binary k km j jm with b|b <;>
      rcases binary i im l lm with c|c <;> rcases binary k km l lm with d|d <;>
      simp only [a,b,c,d,mul_zero,zero_mul,one_mul,zero_le_one,le_refl]
  by_cases h : i=k <;> by_cases g : j=l <;>
    simp [h,g] at one ⊢ <;> linarith only [one]

theorem distinctGain (hi : I.Nonempty) (hj : J.Nonempty)
    {A : α → β → ℝ} (binary : ∀ i ∈ I, ∀ j ∈ J, A i j = 0 ∨ A i j = 1)
    {h : β → ℝ} (cap : ∀ j ∈ J, |h j| ≤ 1) {δ : ℝ}
    (pos : 0 ≤ δ) (signal : δ ≤ |cov I J A h|) :
    ((density I J A)^2+δ^2)^2 - ((I.card:ℝ)⁻¹ + (J.card:ℝ)⁻¹) ≤ off I J A :=
  sub_le_iff_le_add.mpr ((gain hi hj A cap pos signal).trans (loose hi hj binary))

theorem positiveCell (hi : I.Nonempty) {f : α → ℝ} (pos : 0 < avg I f) :
    ∃ i ∈ I, 0 < f i := by
  by_contra h
  have u : avg I f ≤ avg I (fun _ => 0) := by
    apply avg_le
    exact fun i im => le_of_not_gt fun hp => h ⟨i,im,hp⟩
  rw [avg_const hi] at u
  exact (not_le.mpr pos) u

/-- A positive margin after removing the diagonals gives a rectangle of ones. -/
theorem extract (hi : I.Nonempty) (hj : J.Nonempty)
    {A : α → β → ℝ} (binary : ∀ i ∈ I, ∀ j ∈ J, A i j = 0 ∨ A i j = 1)
    {h : β → ℝ} (cap : ∀ j ∈ J, |h j| ≤ 1) {δ : ℝ}
    (pos : 0 ≤ δ) (signal : δ ≤ |cov I J A h|)
    (enough : (I.card:ℝ)⁻¹ + (J.card:ℝ)⁻¹ < ((density I J A)^2+δ^2)^2) :
    ∃ i ∈ I, ∃ k ∈ I, ∃ j ∈ J, ∃ l ∈ J, i ≠ k ∧ j ≠ l ∧
      A i j = 1 ∧ A k j = 1 ∧ A i l = 1 ∧ A k l = 1 := by
  have p := lt_of_lt_of_le (sub_pos.mpr enough) (distinctGain hi hj binary cap pos signal)
  unfold off at p
  obtain ⟨i,im,u⟩ := positiveCell hi p
  obtain ⟨k,km,v⟩ := positiveCell hi u
  obtain ⟨j,jm,w⟩ := positiveCell hj v
  obtain ⟨l,lm,x⟩ := positiveCell hj w
  by_cases excluded : i=k ∨ j=l
  · rw [ite_eq_left excluded] at x
    exact False.elim (lt_irrefl _ x)
  rw [ite_eq_right excluded] at x
  refine ⟨i,im,k,km,j,jm,l,lm,fun h => excluded (.inl h),fun h => excluded (.inr h),?_,?_,?_,?_⟩
  · exact (binary i im j jm).resolve_left (fun h => by simp [h] at x)
  · exact (binary k km j jm).resolve_left (fun h => by simp [h] at x)
  · exact (binary i im l lm).resolve_left (fun h => by simp [h] at x)
  · exact (binary k km l lm).resolve_left (fun h => by simp [h] at x)

end GoldbachCircleToolkit.ColumnCovarianceRectangleKit
