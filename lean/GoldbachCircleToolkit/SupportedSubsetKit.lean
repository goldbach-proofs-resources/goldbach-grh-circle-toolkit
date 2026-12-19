import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Selecting subsets by the marginal shares of positive parts

A group contains a weighted sum of positive parts of monotone
observables. Deduct an increasing fee from each sum and add up
the remaining positive parts. Select a subset so that every proper
restriction loses more marginal value than the decrease in price.
Only groups currently above their fee contribute to this test.
The net gain drops by at most the square root of twice the initial
price times the total weighted inner thresholds.

Original Lean formalization by catouse with OpenAI Codex, Apache-2.0.
-/

open Finset

noncomputable section
namespace GoldbachCircleToolkit.SupportedSums

/-! A one-sided quadratic interpolation at a positive-part threshold.
Every slope is controlled by the original excess per unit. -/

def excess (a x : ℝ) := max 0 (x-a)
def slope (h v : ℝ) := if h ≤ v then 1 else v/h
def line (h v s : ℝ) := s*v - h*s^2/2
def smooth (h v : ℝ) := line h v (slope h v)

variable {a h v r x y : ℝ}

theorem slope_spec (vp : 0 ≤ v) :
    0 ≤ slope h v ∧ slope h v ≤ 1 ∧ h*slope h v ≤ v ∧
    (h*slope h v = v ∨ slope h v = 1) := by
  unfold slope
  split
  · rename_i yes
    exact ⟨zero_le_one,le_rfl,by simpa,Or.inr rfl⟩
  rename_i small
  have hp := vp.trans_lt (lt_of_not_ge small)
  have eq := mul_div_cancel₀ v hp.ne'
  rw [eq]
  exact ⟨div_nonneg vp hp.le,(div_le_one hp).mpr (le_of_not_ge small),le_rfl,Or.inl rfl⟩

theorem line_le (hp : 0 ≤ h) (vp : 0 ≤ v) {s : ℝ} (su : s ≤ 1) :
    line h v s ≤ smooth h v := by
  obtain ⟨_,_,limit,eq⟩ := slope_spec (h:=h) vp
  unfold smooth line
  have rem : 0 ≤ h*(s-slope h v)^2 := by positivity
  rcases eq with yes|yes
  · linarith only [rem,congrArg (fun a : ℝ => a*(s-slope h v)) yes]
  rw [yes] at limit rem ⊢
  linarith only [rem,mul_nonneg (sub_nonneg.mpr su) (sub_nonneg.mpr limit)]

theorem smooth_bounds (hp : 0 ≤ h) (vp : 0 ≤ v) :
    0 ≤ smooth h v ∧ smooth h v ≤ v ∧ v ≤ smooth h v + h/2 := by
  refine ⟨by simpa [line] using line_le hp vp zero_le_one,?_,?_⟩
  · have hi := (slope_spec (h:=h) vp).2.1
    exact (sub_le_self _ (by positivity : 0 ≤ h*(slope h v)^2/2)).trans
      (mul_le_of_le_one_left vp hi)
  · have test := line_le hp vp (le_refl (1:ℝ))
    unfold line at test
    linarith only [test]

theorem excess_nonneg (a x : ℝ) : 0 ≤ excess a x := le_max_left ..

theorem excess_drop (yx : y ≤ x) (a : ℝ) :
    excess a x - excess a y ≤ x - y := by
  unfold excess
  exact sub_le_iff_le_add.mpr (max_le
    (add_nonneg (sub_nonneg.mpr yx) (le_max_left ..))
    (by linarith only [le_max_right 0 (y-a)]))

theorem slope_charge (xp : 0 < x) (rp : 0 ≤ r) (cap : a ≤ r*h) :
    slope h (excess a x) ≤ (1+r)*(excess a x/x) := by
  let s := slope h (excess a x)
  have vp := excess_nonneg a x
  obtain ⟨sp,su,hs,_⟩ := slope_spec (h:=h) vp
  rw [←mul_div_assoc,le_div_iff₀ xp]
  calc
    _ ≤ s*(excess a x + a) :=
      mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mp (le_max_right ..)) sp
    _ ≤ excess a x + r*excess a x := by
      rw [mul_add]
      exact add_le_add (mul_le_of_le_one_left vp su)
        ((mul_le_mul_of_nonneg_left cap sp).trans
          ((show s*(r*h) = r*(h*s) by ring).le.trans (mul_le_mul_of_nonneg_left hs rp)))
    _ = _ := by ring

/-- Decreasing a nonnegative input costs at most the lost input times
the original positive excess per unit, scaled by the factor 1+r. -/
theorem smoothed_loss (yp : 0 ≤ y) (yx : y ≤ x) (rp : 0 ≤ r) (hp : 0 ≤ h) (cap : a ≤ r*h) :
    smooth h (excess a x) ≤ smooth h (excess a y) + (1+r)*((excess a x/x)*(x-y)) := by
  rcases (yp.trans yx).eq_or_lt with eq|xp
  · have ey : y = x := le_antisymm yx (eq ▸ yp)
    simp [ey]
  let s := slope h (excess a x)
  obtain ⟨sp,su,_⟩ := slope_spec (h:=h) (excess_nonneg a x)
  have peak := line_le hp (excess_nonneg a y) su
  have a₁ := mul_le_mul_of_nonneg_left (excess_drop yx a) sp
  have a₂ := mul_le_mul_of_nonneg_right (slope_charge xp rp cap) (sub_nonneg.mpr yx)
  change line h (excess a x) s ≤ _
  unfold line s at *
  linarith only [peak,a₁,a₂]

variable {α ι κ : Type*}

/-- Grouped positive parts of monotone quantities. The weights and
inner thresholds are fixed. An outer threshold may increase with the set. -/
structure System (α ι κ : Type*) where
  rows : ι → Finset κ
  weight : ι → κ → ℝ
  floorValue : ι → κ → ℝ
  size : Finset α → ι → κ → ℝ
  fee : Finset α → ι → ℝ
  weight_nonneg : ∀ t i, 0 ≤ weight t i
  floor_nonneg : ∀ t i, 0 ≤ floorValue t i
  size_nonneg : ∀ A t i, 0 ≤ size A t i
  size_mono : ∀ {A B}, A ⊆ B → ∀ t i, size A t i ≤ size B t i
  fee_mono : ∀ {A B}, A ⊆ B → ∀ t, fee A t ≤ fee B t

namespace System

variable (S : System α ι κ)

def value (A : Finset α) (t : ι) : ℝ :=
  ∑ i ∈ S.rows t, S.weight t i * excess (S.floorValue t i) (S.size A t i)

def gain (T : Finset ι) (A : Finset α) : ℝ :=
  ∑ t ∈ T, excess (S.fee A t) (S.value A t)

def openGroups (T : Finset ι) (A : Finset α) : Finset ι :=
  T.filter fun t => S.fee A t < S.value A t

def marginal (A B : Finset α) (t : ι) : ℝ :=
  ∑ i ∈ S.rows t, S.weight t i *
    (excess (S.floorValue t i) (S.size A t i) / S.size A t i * (S.size A t i - S.size B t i))

def amount (T : Finset ι) : ℝ :=
  ∑ t ∈ T, ∑ i ∈ S.rows t, S.weight t i * S.floorValue t i

def regularized (r : ℝ) (A : Finset α) (t : ι) : ℝ :=
  ∑ i ∈ S.rows t, S.weight t i *
    smooth (S.floorValue t i/r) (excess (S.floorValue t i) (S.size A t i))

def potential (r : ℝ) (T : Finset ι) (A : Finset α) : ℝ :=
  ∑ t ∈ T, excess (S.fee A t) (S.regularized r A t)

theorem marginal_nonneg {B A : Finset α} (sub : B ⊆ A) (t : ι) : 0 ≤ S.marginal A B t :=
  sum_nonneg fun i _ => mul_nonneg (S.weight_nonneg ..)
    (mul_nonneg (div_nonneg (excess_nonneg ..) (S.size_nonneg ..)) (sub_nonneg.mpr (S.size_mono sub t i)))

theorem amount_nonneg (T : Finset ι) : 0 ≤ S.amount T :=
  sum_nonneg fun t _ => sum_nonneg fun i _ => mul_nonneg (S.weight_nonneg t i) (S.floor_nonneg ..)


variable {T : Finset ι} {A B : Finset α} {r : ℝ}

theorem regularized_le (rp : 0 < r) (A : Finset α) (t : ι) :
    S.regularized r A t ≤ S.value A t := by
  apply sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left
    (smooth_bounds (div_nonneg (S.floor_nonneg t i) rp.le) (excess_nonneg ..)).2.1
    (S.weight_nonneg t i)

theorem value_le (rp : 0 < r) (A : Finset α) (t : ι) :
    S.value A t ≤ S.regularized r A t +
      (∑ i ∈ S.rows t, S.weight t i * S.floorValue t i)/(2*r) := by
  unfold value regularized
  rw [sum_div,←sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have h := (smooth_bounds (div_nonneg (S.floor_nonneg t i) rp.le)
    (excess_nonneg (S.floorValue t i) (S.size A t i))).2.2
  apply (mul_le_mul_of_nonneg_left h (S.weight_nonneg t i)).trans_eq
  ring

theorem decrease (rp : 0 < r) (sub : B ⊆ A) (t : ι) :
    S.regularized r A t ≤ S.regularized r B t + (1+r)*S.marginal A B t := by
  unfold regularized marginal
  rw [mul_sum,←sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have h := smoothed_loss (S.size_nonneg B t i) (S.size_mono sub t i) rp.le
    (div_nonneg (S.floor_nonneg t i) rp.le)
    (le_of_eq (mul_div_cancel₀ (S.floorValue t i) rp.ne').symm)
  apply (mul_le_mul_of_nonneg_left h (S.weight_nonneg t i)).trans_eq
  ring

theorem potential_le (rp : 0 < r) (T : Finset ι) (A : Finset α) :
    S.potential r T A ≤ S.gain T A := by
  apply sum_le_sum
  intro t _
  exact max_le_max le_rfl (sub_le_sub (S.regularized_le rp A t) le_rfl)

theorem gain_le (rp : 0 < r) (T : Finset ι) (A : Finset α) :
    S.gain T A ≤ S.potential r T A + S.amount T/(2*r) := by
  unfold gain potential amount
  rw [sum_div,← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  exact sub_le_iff_le_add'.mp ((excess_drop (S.regularized_le rp A t) (S.fee A t)).trans
    (sub_le_iff_le_add'.mpr (S.value_le rp A t)))

/-- Total marginal contribution only from groups that clear the
original outer threshold on the selected set. -/
def paid (T : Finset ι) (A B : Finset α) := ∑ t ∈ S.openGroups T A, S.marginal A B t

theorem potential_drop (rp : 0 < r) (sub : B ⊆ A) (T : Finset ι) :
    S.potential r T A ≤ S.potential r T B + (1+r)*S.paid T A B := by
  unfold potential paid openGroups
  rw [sum_filter,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  split
  · have down := S.decrease rp sub t
    have cost := S.fee_mono sub t
    have p := S.marginal_nonneg sub t
    have lo := le_max_right 0 (S.regularized r B t - S.fee B t)
    unfold excess
    exact max_le (add_nonneg (le_max_left ..) (by positivity))
      (by linarith only [cost,down,lo])
  rename_i h
  rw [mul_zero,add_zero]
  have low := (S.regularized_le rp A t).trans (le_of_not_gt h)
  exact (max_le le_rfl (sub_nonpos.mpr low)).trans (excess_nonneg ..)

/-- Every proper subcollection loses strictly more than the requested
decrease in price when measured by the original shares. -/
def supported (T : Finset ι) (p : Finset α → ℝ) (A : Finset α) : Prop :=
  ∀ B ⊂ A, p A - p B < S.paid T A B

private theorem least_peak (A : Finset α) (score : Finset α → ℝ) :
    ∃ W ⊆ A, score A ≤ score W ∧ ∀ B ⊂ W, score B < score W := by
  have ex : A.powerset.Nonempty := ⟨A,mem_powerset.mpr Subset.rfl⟩
  obtain ⟨Z,hz,top⟩ := A.powerset.exists_max_image score ex
  let best := A.powerset.filter fun W => score W = score Z
  obtain ⟨W,hw,minimal⟩ :=
    best.exists_min_image card ⟨Z,mem_filter.mpr ⟨hz,rfl⟩⟩
  obtain ⟨wa,eq⟩ := mem_filter.mp hw
  have inc := mem_powerset.mp wa
  refine ⟨W,inc,(top A (mem_powerset.mpr Subset.rfl)).trans_eq eq.symm,?_⟩
  intro B small
  have ba := mem_powerset.mpr (small.subset.trans inc)
  exact lt_of_le_of_ne ((top B ba).trans_eq eq.symm) fun same =>
    (card_lt_card small).not_ge (minimal B (mem_filter.mpr ⟨ba,same.trans eq⟩))

/-- A single selected subset satisfies the strict test for all
subsets and an explicit error bound for its total gain. -/
theorem select (T : Finset ι) (A : Finset α) (p : Finset α → ℝ) (rp : 0 < r) :
    ∃ W ⊆ A, S.supported T p W ∧
      S.gain T A ≤ S.gain T W + (1+r)*(p A - p W) + S.amount T/(2*r) := by
  let score (D : Finset α) := S.potential r T D - (1+r)*p D
  obtain ⟨W,inc,top,peak⟩ := least_peak A score
  refine ⟨W,inc,?_,?_⟩
  · intro B sub
    have lt := peak B sub
    have drop := S.potential_drop rp sub.subset T
    unfold score at lt
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 1+r)
    linarith only [lt,drop]
  · unfold score at top
    linarith only [top,S.gain_le rp T A,S.potential_le rp T W]

theorem universal_peak (T : Finset ι) (A : Finset α) (p : Finset α → ℝ)
    (pn : ∀ V ⊆ A, 0 ≤ p V) :
    ∃ W ⊆ A, S.supported T p W ∧
      ∀ r : ℝ, 0 < r →
        S.gain T A - p A ≤ S.gain T W - p W + p A*r + S.amount T/(2*r) := by
  classical
  let U := A.powerset.filter (S.supported T p)
  have ne : U.Nonempty := by
    obtain ⟨W,inc,sup,_⟩ := S.select T A p zero_lt_one
    exact ⟨W,mem_filter.mpr ⟨mem_powerset.mpr inc,sup⟩⟩
  obtain ⟨W,hw,peak⟩ := U.exists_max_image (fun V => S.gain T V - p V) ne
  obtain ⟨mem,sup⟩ := mem_filter.mp hw
  refine ⟨W,mem_powerset.mp mem,sup,?_⟩
  intro r rp
  obtain ⟨V,va,fits,drop⟩ := S.select T A p rp
  have good := peak V (mem_filter.mpr ⟨mem_powerset.mpr va,fits⟩)
  linarith only [good,drop,mul_nonneg rp.le (pn V va)]

theorem min_bound {u v x : ℝ} (up : 0 ≤ u) (vp : 0 ≤ v)
    (bound : ∀ r : ℝ, 0 < r → x ≤ u*r + v/(2*r)) :
    x ≤ Real.sqrt (2*u*v) := by
  by_cases np : x ≤ 0
  · exact np.trans (Real.sqrt_nonneg _)
  have xp := lt_of_not_ge np
  rcases vp.eq_or_lt with eq|pos
  · have val := bound (x/(u+1)) (by positivity)
    rw [←eq,zero_div,add_zero,←mul_div_assoc] at val
    have bad := (le_div_iff₀ (by positivity : 0 < u+1)).mp val
    linarith only [bad,xp]
  have val := bound (v/x) (by positivity)
  have simpEq : v/(2*(v/x)) = x/2 := by field_simp
  rw [simpEq,←mul_div_assoc] at val
  have m := (le_div_iff₀ xp).mp (sub_le_iff_le_add.mpr val)
  exact (Real.le_sqrt xp.le (by positivity)).mpr (by linarith only [m])

/-- The chosen set controls net gain and passes the strict marginal
test against *every* proper subset, including the empty one. -/
theorem supported_subset (T : Finset ι) (A : Finset α) (p : Finset α → ℝ)
    (pn : ∀ V ⊆ A, 0 ≤ p V) :
    ∃ W ⊆ A, S.supported T p W ∧
      S.gain T A - p A ≤ S.gain T W - p W + Real.sqrt (2*p A*S.amount T) := by
  obtain ⟨W,inc,ok,peak⟩ := S.universal_peak T A p pn
  refine ⟨W,inc,ok,?_⟩
  apply sub_le_iff_le_add'.mp
  apply min_bound (pn A Subset.rfl) (S.amount_nonneg T)
  intro r rp
  linarith only [peak r rp]

end System

end GoldbachCircleToolkit.SupportedSums
