import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Summing geometric means over a partition

Give a nonempty finite set X real scores g and labels f. For every
nonempty union U of fibres, assume the average score is at most
C + log (|X| / |U|). If every occupied fibre has size at least k > 0,
the sum over X of the exponentiated fibre averages is bounded by

  |X| exp C (1 + log (|X| / k)).

Equivalently, take g to be the logarithm of a positive function to
bound a sum of geometric means. The weighted summation lemma also
allows real masses and signed rates.

If the test has the additional term θ log |U|, where 0 < θ ≤ 1,
`grouped_power` bounds the sum on any union V by
|X| exp C |V|^θ / θ.

Original Lean formalization by catouse with OpenAI Codex, Apache-2.0.
-/

open Finset

noncomputable section
namespace GoldbachCircleToolkit.GroupedMeans

open scoped Classical
open Real (log exp)
variable {α β : Type*} {I T : Finset β} {X : Finset α} {f : α → β} {g : α → ℝ}
  {p w : β → ℝ} {A C k : ℝ} {i : β}

theorem log_payment {a b k A v : ℝ} (ap : 0 < a) (bp : 0 < b) (kp : 0 < k)
    (nn : 0 ≤ A) (bound : (a+b)*v ≤ A) :
    a*v+A*(1+log (b/k)) ≤ A*(1+log ((a+b)/k)) := by
  have t := Real.log_le_sub_one_of_pos (div_pos bp (add_pos ap bp))
  rw [Real.log_div bp.ne' (add_pos ap bp).ne'] at t
  have h : log b-log (a+b) ≤ -a/(a+b) := by
    apply t.trans_eq
    field_simp
    ring
  have p : a*v ≤ A*(log (a+b)-log b) := by
    have d := neg_le_neg h
    rw [neg_sub,neg_div,neg_neg] at d
    apply le_trans _ (mul_le_mul_of_nonneg_left d nn)
    rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left bound ap.le]
  rw [Real.log_div bp.ne' kp.ne',Real.log_div (add_pos ap bp).ne' kp.ne']
  linarith only [p]

/-- A weak estimate on every nonempty subfamily gives an integrated bound. -/
theorem weighted_sum (kp : 0 < k) (nn : 0 ≤ A) (wp : ∀ i ∈ I,k ≤ w i)
    (test : ∀ T ⊆ I,T.Nonempty → ∃ i ∈ T,(∑ j ∈ T,w j)*p i ≤ A) (ne : I.Nonempty) :
    ∑ i ∈ I,w i*p i ≤ A*(1+log ((∑ i ∈ I,w i)/k)) := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    obtain ⟨i,hi,b⟩ := test I (Subset.refl _) ne
    have d : I.erase i ⊆ I := erase_subset _ _
    have big := wp i hi
    have ip := kp.trans_le big
    rw [←sum_erase_add _ w hi,add_comm _ (w i)] at b ⊢
    rw [←sum_erase_add _ (fun j => w j*p j) hi,add_comm _ (w i*p i)]
    rcases (I.erase i).eq_empty_or_nonempty with e|m
    · simp only [e,sum_empty,add_zero] at b ⊢
      exact b.trans (le_mul_of_one_le_right nn (le_add_of_nonneg_right
        (Real.log_nonneg ((one_le_div kp).mpr big))))
    have rp := sum_pos (s:=I.erase i) (fun j hj => kp.trans_le (wp j (d hj))) m
    have l := ih (I.erase i) (erase_ssubset hi) (fun j hj => wp j (d hj))
      (fun J sub => test J (sub.trans d)) m
    exact (add_le_add le_rfl l).trans (log_payment ip rp kp nn b)

variable [DecidableEq β]

def group (X : Finset α) (f : α → β) (I : Finset β) :=
  X.filter fun x => f x ∈ I

def size (X : Finset α) (f : α → β) (i : β) : ℝ :=
  (X.filter fun x => f x=i).card

/-- Exponential of the average score on a fibre. -/
def rate (X : Finset α) (f : α → β) (g : α → ℝ) (i : β) :=
  exp ((∑ x ∈ X.filter (fun x => f x=i),g x)/size X f i)

theorem size_pos (hi : i ∈ X.image f) : 0 < size X f i := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  exact Nat.cast_pos.mpr (card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩)

theorem group_sum (X : Finset α) (f : α → β) (I : Finset β) (g : α → ℝ) :
    (∑ i ∈ I,∑ x ∈ X.filter (fun x => f x=i),g x) = ∑ x ∈ group X f I,g x := by
  have h : ∀ x ∈ group X f I,f x ∈ I := fun _ hx => (mem_filter.mp hx).2
  rw [←sum_fiberwise_of_maps_to h g]
  apply sum_congr rfl
  intro i hi
  congr 1
  ext x
  simp only [group,mem_filter]
  exact ⟨fun h => ⟨⟨h.1,h.2.symm ▸ hi⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩

theorem size_sum (X : Finset α) (f : α → β) (I : Finset β) :
    ∑ i ∈ I,size X f i=((group X f I).card:ℝ) := by
  simpa only [size,sum_const,nsmul_eq_mul,mul_one] using group_sum X f I (fun _ => 1)

theorem size_total (X : Finset α) (f : α → β) :
    ∑ i ∈ X.image f,size X f i=(X.card:ℝ) := by
  have e : group X f (X.image f)=X :=
    filter_true_of_mem (fun _ h => mem_image_of_mem _ h)
  rw [size_sum,e]

theorem rate_mean (g : α → ℝ) (h : I ⊆ X.image f) :
    ∑ i ∈ I,size X f i*log (rate X f g i)=∑ x ∈ group X f I,g x := by
  rw [←group_sum]
  apply sum_congr rfl
  intro i hi
  rw [rate,Real.log_exp,mul_div_cancel₀ _ (size_pos (h hi)).ne']

theorem small_rate (sub : I ⊆ X.image f) (ne : I.Nonempty)
    (cap : (∑ x ∈ group X f I,g x)/(group X f I).card ≤
       C+log ((X.card:ℝ)/(group X f I).card)) :
    ∃ i ∈ I,(∑ j ∈ I,size X f j)*rate X f g i ≤ X.card*exp C := by
  obtain ⟨i,hi,lo⟩ := exists_min_image I (rate X f g) ne
  have dp := sum_pos (s:=I) (fun j hj => size_pos (sub hj)) ne
  rw [size_sum] at dp
  have xp : 0 < (X.card:ℝ) :=
    dp.trans_le (Nat.cast_le.mpr (card_le_card (filter_subset ..)))
  have a : log (rate X f g i) ≤ (∑ x ∈ group X f I,g x)/(group X f I).card := by
    rw [le_div_iff₀ dp,←rate_mean g sub,←size_sum,mul_comm,sum_mul]
    exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
      (Real.log_le_log (Real.exp_pos _) (lo j hj)) (size_pos (sub hj)).le
  have t := Real.exp_le_exp.mpr (a.trans cap)
  rw [Real.exp_log (show 0 < rate X f g i from Real.exp_pos _),Real.exp_add,Real.exp_log (div_pos xp dp)] at t
  refine ⟨i,hi,?_⟩
  rw [size_sum]
  apply (mul_le_mul_of_nonneg_left t dp.le).trans_eq
  rw [mul_left_comm,mul_div_cancel₀ _ dp.ne',mul_comm]

/-- A test on unions of whole fibres suffices. -/
theorem grouped_sum (ne : X.Nonempty) (kp : 0 < k) (big : ∀ i ∈ X.image f,k ≤ size X f i)
    (test : ∀ I ⊆ X.image f,I.Nonempty →
      (∑ x ∈ group X f I,g x)/(group X f I).card ≤ C+log ((X.card:ℝ)/(group X f I).card)) :
    ∑ i ∈ X.image f,size X f i*rate X f g i ≤ X.card*exp C*(1+log ((X.card:ℝ)/k)) := by
  have t := weighted_sum (p:=rate X f g) (A:=X.card*exp C) kp (by positivity) big
    (fun I sub hit => small_rate sub hit (test I sub hit)) (ne.image _)
  rwa [size_total] at t

theorem rate_sum (X : Finset α) (f : α → β) (g : α → ℝ) :
    ∑ x ∈ X,rate X f g (f x)=∑ i ∈ X.image f,size X f i*rate X f g i := by
  rw [←sum_fiberwise_of_maps_to (t:=X.image f) (g:=f) (fun _ h => mem_image_of_mem _ h)]
  apply sum_congr rfl
  intro i _
  rw [size,←nsmul_eq_mul,←sum_const]
  exact sum_congr rfl fun _ hx => congrArg _ (mem_filter.mp hx).2

variable {θ : ℝ}

theorem power_payment {a b v : ℝ} (ap : 0 < a) (bp : 0 ≤ b) (hp : 0 < θ)
    (hs : θ ≤ 1) (nn : 0 ≤ A) (bound : (a+b)*v ≤ A*(a+b)^θ) :
    θ*(a*v)+A*b^θ ≤ A*(a+b)^θ := by
  have pos : 0 < a+b := by positivity
  have h := rpow_one_add_le_one_add_mul_self
    (s:=b/(a+b)-1) (by linarith only [div_nonneg bp pos.le]) hp.le hs
  rw [add_sub_cancel,Real.div_rpow bp pos.le] at h
  have s : (a+b)*b^θ ≤ (a+b-θ*a)*(a+b)^θ := by
    have k := (div_le_iff₀ (by positivity : 0 < (a+b)^θ)).mp h
    apply (mul_le_mul_of_nonneg_left k pos.le).trans_eq
    field_simp
    ring
  apply le_of_mul_le_mul_left _ pos
  linarith only [mul_le_mul_of_nonneg_left s nn,mul_le_mul_of_nonneg_left bound (mul_pos hp ap).le]

theorem weighted_power (hp : 0 < θ) (hs : θ ≤ 1) (nn : 0 ≤ A) (wp : ∀ i ∈ I,0 < w i)
    (test : ∀ T ⊆ I,T.Nonempty → ∃ i ∈ T,(∑ j ∈ T,w j)*p i ≤ A*(∑ j ∈ T,w j)^θ) :
    θ*(∑ i ∈ I,w i*p i) ≤ A*(∑ i ∈ I,w i)^θ := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with e|ne
    · rw [e,sum_empty,sum_empty,mul_zero]
      positivity
    obtain ⟨i,hi,b⟩ := test I (Subset.refl _) ne
    have d : I.erase i ⊆ I := erase_subset _ _
    have rp := sum_nonneg (s:=I.erase i) (fun j hj => (wp j (d hj)).le)
    have l := ih (I.erase i) (erase_ssubset hi) (fun j hj => wp j (d hj))
      (fun J sub => test J (sub.trans d))
    rw [←sum_erase_add _ w hi,add_comm _ (w i)] at b ⊢
    rw [←sum_erase_add _ (fun j => w j*p j) hi,add_comm _ (w i*p i),mul_add]
    exact (add_le_add le_rfl l).trans (power_payment (wp i hi) rp hp hs nn b)

/-- Integrate a power bound on every union of fibres inside the chosen labels. -/
theorem grouped_power (hp : 0 < θ) (hs : θ ≤ 1) (incl : I ⊆ X.image f)
    (test : ∀ T ⊆ I,T.Nonempty →
      (∑ x ∈ group X f T,g x)/(group X f T).card ≤
        C+θ*log (group X f T).card+log ((X.card:ℝ)/(group X f T).card)) :
    θ*(∑ i ∈ I,size X f i*rate X f g i) ≤
      X.card*exp C*((group X f I).card:ℝ)^θ := by
  rw [←size_sum]
  apply weighted_power hp hs (by positivity) (fun i hi => size_pos (incl hi))
  intro T sub ne
  obtain ⟨i,hi,lo⟩ := small_rate (sub.trans incl) ne (test T sub ne)
  have dp := sum_pos (s:=T) (fun j hj => size_pos (incl (sub hj))) ne
  rw [size_sum] at dp
  refine ⟨i,hi,lo.trans_eq ?_⟩
  rw [size_sum,Real.exp_add,mul_comm θ,←Real.rpow_def_of_pos dp,mul_assoc]

theorem power_sum (hp : 0 < θ) (hs : θ ≤ 1)
    (test : ∀ T ⊆ X.image f,T.Nonempty →
      (∑ x ∈ group X f T,g x)/(group X f T).card ≤
        C+θ*log (group X f T).card+log ((X.card:ℝ)/(group X f T).card)) :
    θ*(∑ x ∈ X,rate X f g (f x)) ≤ X.card*exp C*(X.card:ℝ)^θ := by
  have h := grouped_power hp hs (Subset.refl _) test
  rwa [←rate_sum,←size_sum,size_total] at h

end GoldbachCircleToolkit.GroupedMeans
