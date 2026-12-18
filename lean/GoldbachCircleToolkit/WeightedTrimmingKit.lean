import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Point weights and simultaneous control of restricted deletions

Split the weight of every finite set equally among its elements.
With a fixed threshold, the points of high load form a small list.
For every deletion set and every subfamily, restricting deletion
to that list restores few points in a weighted moment sense.
The denominator uses the number of survivors before restriction.

For ranked loads there is also a sharp power bound for the remaining
points after deleting a prescribed number of the largest scores.

Original Lean formalization by catouse with OpenAI Codex, Apache-2.0.
-/

noncomputable section

namespace GoldbachCircleToolkit.WeightedTrimming

open Finset

section

variable {ι α : Type*} [DecidableEq α] {T I : Finset ι} {C E : ι → Finset α}
    {V A : Finset α} {w : ι → ℝ} {D H L Q : ℝ} {d : ι → ℕ} {s : α} {i : ι} {k : ℕ}

/-- Split each nonempty set's weight equally among its elements. -/
def load (T : Finset ι) (C : ι → Finset α) (w : ι → ℝ) (s : α) :=
  ∑ i ∈ T,if s ∈ C i then w i / (C i).card else 0

def heavy (T : Finset ι) (C : ι → Finset α) (w : ι → ℝ) (H : ℝ) :=
  (T.biUnion C).filter fun s => H < load T C w s

theorem load_nonneg (wn : ∀ i ∈ T,0 ≤ w i) (C : ι → Finset α) (s : α) :
    0 ≤ load T C w s := by
  apply sum_nonneg
  intro i hi
  split
  · exact div_nonneg (wn i hi) (Nat.cast_nonneg _)
  exact le_rfl

theorem load_sum (T : Finset ι) (C : ι → Finset α) (w : ι → ℝ) (A : Finset α) :
    ∑ s ∈ A,load T C w s = ∑ i ∈ T,((A ∩ C i).card:ℝ)*(w i / (C i).card) := by
  unfold load
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  exact congrArg (fun E : Finset α => (E.card:ℝ)*(w i / (C i).card))
    (by ext;rw [mem_filter,mem_inter])

theorem load_bound (wn : ∀ i ∈ T,0 ≤ w i) (C : ι → Finset α) (A : Finset α) :
    ∑ s ∈ A,load T C w s ≤ ∑ i ∈ T,w i := by
  rw [load_sum]
  apply sum_le_sum
  intro i hi
  rcases (C i).eq_empty_or_nonempty with zero|ne
  · simpa [zero] using wn i hi
  have pos : 0 < ((C i).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ne)
  rw [←mul_div_assoc,div_le_iff₀ pos,mul_comm _ (w i)]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card inter_subset_right)) (wn i hi)

theorem heavy_card (wn : ∀ i ∈ T,0 ≤ w i) (C : ι → Finset α) (H : ℝ) :
    ((heavy T C w H).card:ℝ)*H ≤ ∑ i ∈ T,w i := by
  apply le_trans _ (load_bound wn C (heavy T C w H))
  rw [←nsmul_eq_mul,←sum_const]
  exact sum_le_sum fun _ h => (mem_filter.mp h).2.le

theorem load_le (hn : 0 ≤ H) (no : s ∉ heavy T C w H) : load T C w s ≤ H := by
  by_cases on : s ∈ T.biUnion C
  · exact le_of_not_gt fun gt => no (mem_filter.mpr ⟨on,gt⟩)
  have none : load T C w s = 0 :=
    sum_eq_zero fun i hi => ite_eq_right (fun m => on (mem_biUnion.mpr ⟨i,hi,m⟩))
  exact none.le.trans hn

theorem moment_term {c n d w : ℝ}
    (dn : 0 < D) (le : D ≤ d) (wn : 0 ≤ w) (size : c ≤ L*d)
    (nn : 0 ≤ n) (nc : n ≤ c) (nq : n ≤ Q) (k : ℕ) :
    D^k*(w*(n/d)^(k+1)) ≤ L*Q^k*(n*(w/c)) := by
  have dp := dn.trans_le le
  have qn := nn.trans nq
  have first : w*(n/d) ≤ L*(n*(w/c)) := by
    rcases eq_or_lt_of_le (nn.trans nc) with zero|pos
    · rw [show n = 0 by linarith]
      simp
    apply le_of_mul_le_mul_right _ (mul_pos dp pos)
    have one : n/d*(d*c)=n*c := by rw [←mul_assoc,div_mul_cancel₀ _ dp.ne']
    have two : w/c*(d*c)=w*d := by rw [mul_comm d,←mul_assoc,div_mul_cancel₀ _ pos.ne']
    rw [mul_assoc w,one,mul_assoc L,mul_assoc n,two]
    linarith only [mul_le_mul_of_nonneg_left size (show 0 ≤ w*n by positivity)]
  have step : D*(n/d) ≤ Q := by
    rw [←mul_div_assoc,div_le_iff₀ dp,mul_comm Q]
    exact mul_le_mul le nq nn dp.le
  rw [pow_succ,show D^k*(w*((n/d)^k*(n/d)))=(D*(n/d))^k*(w*(n/d)) by
    rw [mul_pow];ring]
  exact (mul_le_mul (pow_le_pow_left₀ (by positivity) step k) first (by positivity)
    (by positivity)).trans_eq (by ring)

/-- A single ranking controls every subfamily, including choices of
the surviving sizes and the tested subsets made after seeing V. -/
theorem moment (wn : ∀ i ∈ T,0 ≤ w i) (sub : I ⊆ T)
    (dn : 0 < D) (ln : 0 ≤ L)
    (low : ∀ i ∈ I,D ≤ (d i:ℝ)) (size : ∀ i ∈ I,((C i).card:ℝ) ≤ L*d i)
    (cap : (V.card:ℝ) ≤ Q) (inc : ∀ i ∈ I,E i ⊆ V ∩ C i) (k : ℕ) :
    D^k*(∑ i ∈ I,w i*(((E i).card:ℝ)/d i)^(k+1)) ≤
      L*Q^k*(∑ s ∈ V,load T C w s) := by
  have qn := (Nat.cast_nonneg V.card).trans cap
  rw [load_sum,mul_sum,mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun i hi _ => by
    have := wn i hi
    positivity))
  apply sum_le_sum
  intro i hi
  apply (moment_term dn (low i hi) (wn i (sub hi)) (size i hi)
    (Nat.cast_nonneg _) (Nat.cast_le.mpr (card_le_card ((inc i hi).trans inter_subset_right)))
    ((Nat.cast_le.mpr (card_le_card ((inc i hi).trans inter_subset_left))).trans cap) k).trans
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card (inc i hi))) (div_nonneg (wn i (sub hi)) (Nat.cast_nonneg _)))
    (by positivity)

theorem tail (wn : ∀ i ∈ T,0 ≤ w i) (sub : I ⊆ T)
    (dn : 0 < D) (ln : 0 ≤ L) (hn : 0 ≤ H)
    (low : ∀ i ∈ I,D ≤ (d i:ℝ)) (size : ∀ i ∈ I,((C i).card:ℝ) ≤ L*d i)
    (cap : (V.card:ℝ) ≤ Q) (avoid : ∀ s ∈ V,s ∉ heavy T C w H)
    (inc : ∀ i ∈ I,E i ⊆ V ∩ C i) (k : ℕ) :
    D^k*(∑ i ∈ I,w i*(((E i).card:ℝ)/d i)^(k+1)) ≤ L*Q^(k+1)*H := by
  have qn := (Nat.cast_nonneg V.card).trans cap
  have a := sum_le_sum (s:=V) fun s hs => load_le hn (avoid s hs)
  rw [sum_const,nsmul_eq_mul] at a
  apply (moment wn sub dn ln low size cap inc k).trans
  exact (mul_le_mul_of_nonneg_left (a.trans (mul_le_mul_of_nonneg_right cap hn))
    (by positivity : 0 ≤ L*Q^k)).trans_eq (by rw [pow_succ];ring)

/-- Restricting the removed points to A restores exactly the points
common to the original set and V outside A. -/
theorem restored (C V A : Finset α) : (C \ (V ∩ A)) \ (C \ V) = (V \ A) ∩ C := by
  ext
  simp only [mem_sdiff,mem_inter]
  tauto

/-- One set of candidates works simultaneously for all deletion
budgets, orders and subfamilies. The denominator is the actual number
of survivors in the original cut. -/
theorem recover (wn : ∀ i ∈ T,0 ≤ w i) (sub : I ⊆ T)
    (dn : 0 < D) (ln : 0 ≤ L) (hn : 0 ≤ H)
    (low : ∀ i ∈ I,D ≤ ((C i \ V).card:ℝ))
    (size : ∀ i ∈ I,((C i).card:ℝ) ≤ L*(C i \ V).card)
    (cap : (V.card:ℝ) ≤ Q) (keep : heavy T C w H ⊆ A) (k : ℕ) :
    D^k*(∑ i ∈ I,w i*((((C i \ (V ∩ A)) \ (C i \ V)).card:ℝ)/(C i \ V).card)^(k+1)) ≤
      L*Q^(k+1)*H := by
  apply tail (V:=V \ A) wn sub dn ln hn low size
    ((Nat.cast_le.mpr (card_le_card sdiff_subset)).trans cap)
    (fun _ h m => (mem_sdiff.mp h).2 (keep m)) _ k
  exact fun _ _ => (restored ..).subset

end

open scoped Classical
variable {α : Type*} {A G T : Finset α}
  {w : α → ℝ} {x y q : ℝ} {n : ℕ}

theorem tangent (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) :
    x^n*(((n:ℝ)+1)*y-n*x) ≤ y^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have a : 0 ≤ (y^(n+1)-x^(n+1))*(y-x) := by
      rcases le_total x y with h|h
      · exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hx h _)) (sub_nonneg.mpr h)
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr
        (pow_le_pow_left₀ hy h _)) (sub_nonpos.mpr h)
    rw [Nat.cast_succ]
    simp only [pow_succ] at ih a ⊢
    linarith only [a,mul_le_mul_of_nonneg_left ih hx]

theorem split (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) :
    ((n:ℝ)+1)^(n+1)*x^n*y ≤ (n:ℝ)^n*(x+y)^(n+1) := by
  rcases eq_zero_or_pos n with z|h
  · subst n
    simpa using hx
  have hn : 0 < (n:ℝ) := by exact_mod_cast h
  have p := tangent (show 0 ≤ ((n:ℝ)+1)*x by positivity)
    (show 0 ≤ (n:ℝ)*(x+y) by positivity) n
  rw [mul_pow,mul_pow] at p
  apply le_of_mul_le_mul_left _ hn
  simp only [pow_succ] at p ⊢
  linarith only [p]

/-- The removed and retained parts may carry different masses and may overlap
at ties. The common score on the retained side is never larger than any
removed score. -/
theorem weighted {u v : α → ℝ}
    (ua : ∀ i ∈ A,0 ≤ u i) (vt : ∀ i ∈ T,0 ≤ v i)
    (wa : ∀ i ∈ A,0 ≤ w i) (wt : ∀ i ∈ T,0 ≤ w i)
    (high : ∀ i ∈ A,∀ j ∈ T,w j ≤ w i) (qp : 0 ≤ q)
    (count : q ≤ ∑ i ∈ A,u i) (n : ℕ) :
    ((n:ℝ)+1)^(n+1)*q^n*(∑ j ∈ T,v j*(w j)^(n+1)) ≤
      (n:ℝ)^n*((∑ i ∈ A,u i*w i)+(∑ j ∈ T,v j*w j))^(n+1) := by
  let x := ∑ i ∈ A,u i*w i
  have xp : 0 ≤ x := sum_nonneg fun i hi => mul_nonneg (ua i hi) (wa i hi)
  have one (j : α) (hj : j ∈ T) : q*w j ≤ x := by
    apply (mul_le_mul_of_nonneg_right count (wt j hj)).trans
    rw [sum_mul]
    exact sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (high i hi j hj) (ua i hi)
  refine le_trans ?_ (split xp
    (sum_nonneg fun j hj => mul_nonneg (vt j hj) (wt j hj)) n)
  rw [mul_assoc,mul_assoc (((n:ℝ)+1)^(n+1)) (x^n)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro j hj
  have m := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (mul_nonneg qp (wt j hj)) (one j hj) n)
    (mul_nonneg (vt j hj) (wt j hj))
  rw [mul_pow] at m
  exact le_trans (le_of_eq (by rw [pow_succ];ring)) m

/-- Keep any subset of the tail after removing the q largest scores. -/
theorem ranked_tail [DecidableEq α] {k : ℕ} (nn : ∀ i ∈ G,0 ≤ w i)
    (inside : A ⊆ G) (size : A.card = min k G.card)
    (high : ∀ i ∈ A,∀ j ∈ G \ A,w j ≤ w i) (sub : T ⊆ G \ A) (n : ℕ) :
    ((n:ℝ)+1)^(n+1)*(k:ℝ)^n*(∑ j ∈ T,(w j)^(n+1)) ≤
      (n:ℝ)^n*(∑ i ∈ G,w i)^(n+1) := by
  have total : 0 ≤ ∑ i ∈ G,w i := sum_nonneg nn
  by_cases hk : k ≤ G.card
  · have eq := size.trans (min_eq_left hk)
    have on := sub.trans sdiff_subset
    have a := weighted (u:=fun _ => 1) (v:=fun _ => 1)
      (fun _ _ => zero_le_one) (fun _ _ => zero_le_one)
      (fun i hi => nn i (inside hi)) (fun j hj => nn j (on hj))
      (fun i hi j hj => high i hi j (sub hj)) (Nat.cast_nonneg k) (by simp [eq]) n
    simp only [one_mul] at a
    have inc : (∑ i ∈ A,w i)+(∑ j ∈ T,w j) ≤ ∑ i ∈ G,w i := by
      rw [add_comm]
      exact (add_le_add (sum_le_sum_of_subset_of_nonneg sub
        (fun j hj _ => nn j (mem_sdiff.mp hj).1)) le_rfl).trans_eq (sum_sdiff inside)
    exact a.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (add_nonneg (sum_nonneg fun i hi => nn i (inside hi))
        (sum_nonneg fun j hj => nn j (on hj))) inc _) (by positivity))
  have e := eq_of_subset_of_card_le inside (size.trans (min_eq_right (le_of_not_ge hk))).ge
  rw [e,sdiff_self] at sub
  rw [subset_empty.mp sub,sum_empty,mul_zero]
  positivity

/-- Equality occurs for n*q removed points and q retained points of equal score. -/
theorem sharp (q x : ℝ) (n : ℕ) :
    ((n:ℝ)+1)^(n+1)*((n:ℝ)*q)^n*(q*x^(n+1)) =
      (n:ℝ)^n*(n*q*x+q*x)^(n+1) := by
  rw [show (n:ℝ)*q*x+q*x=((n:ℝ)+1)*(q*x) by ring,mul_pow,mul_pow,mul_pow,
    pow_succ q n]
  ring

end GoldbachCircleToolkit.WeightedTrimming
