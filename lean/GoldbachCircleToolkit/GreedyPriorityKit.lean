import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Greedy allocation with local weight thresholds

The two endpoints of an edge are its key and its site. Weights are
in [0, 1] and may depend on the edge, including for parallel edges.
For each key at most one edge can be chosen. At each site i the
chosen weight is at most max 0 (q i + 1).

If an edge e is heavier than every chosen edge with the same key,
the chosen edges at its site of weight at least v e have total
weight strictly greater than q i. These edges at the site use
different keys, all different from the key of e. See `build`,
`Plan.visible`, `Plan.spend` and `Plan.away`.

Original Lean formalization by catouse with OpenAI Codex, Apache-2.0.
-/

noncomputable section

namespace GoldbachCircleToolkit.GreedyPriority

open Finset
open scoped Classical

variable {α β γ : Type*} {S R : Finset α} {key : α → β} {site : α → γ}
  {v : α → ℝ} {q : γ → ℝ} {e d : α} {i : γ} {b h : ℝ}

def volume (R : Finset α) (site : α → γ) (v : α → ℝ) (i : γ) :=
  ∑ a ∈ R,if site a=i then v a else 0

def upper (R : Finset α) (site : α → γ) (v : α → ℝ) (i : γ) (h : ℝ) :=
  ∑ a ∈ R,if site a=i ∧ h ≤ v a then v a else 0

/-- No selected edge at this key has at least the given edge weight. -/
def missed (R : Finset α) (key : α → β) (v : α → ℝ) (e : α) :=
  ∀ a ∈ R,key a=key e → v a < v e

structure Plan (S : Finset α) (key : α → β) (site : α → γ)
    (v : α → ℝ) (q : γ → ℝ) (R : Finset α) : Prop where
  sub : R ⊆ S
  unique : Set.InjOn key ↑R
  limit : ∀ i,volume R site v i ≤ max 0 (q i+1)
  ready : ∀ e ∈ S,missed R key v e → q (site e) < upper R site v (site e) (v e)

theorem upper_nn (nn : ∀ a ∈ R,0 ≤ v a) : 0 ≤ upper R site v i h := by
  apply sum_nonneg
  intro a ha
  split
  · exact nn a ha
  exact le_rfl

def debit (q : γ → ℝ) (i : γ) (b : ℝ) (j : γ) := q j - if i=j then b else 0

theorem limit_insert (out : e ∉ R) (cap : v e ≤ 1) (fund : 0 ≤ q (site e))
    (le : ∀ i,volume R site v i ≤ max 0 (debit q (site e) (v e) i+1)) (i : γ) :
    volume (insert e R) site v i ≤ max 0 (q i+1) := by
  have h := le i
  unfold debit at h
  unfold volume at *
  rw [sum_insert out]
  split
  · rename_i eq
    rw [ite_eq_left eq,max_eq_right (by rw [←eq];linarith)] at h
    exact le_trans (by linarith : _ ≤ q i+1) (le_max_right ..)
  rename_i ne
  simpa only [ite_eq_right ne,sub_zero,zero_add] using h

theorem upper_insert (out : e ∉ R) (first : v d ≤ v e)
    (ready : debit q (site e) (v e) (site d) < upper R site v (site d) (v d)) :
    q (site d) < upper (insert e R) site v (site d) (v d) := by
  unfold debit at ready
  unfold upper at *
  rw [sum_insert out,add_comm]
  simp only [first,and_true]
  exact sub_lt_iff_lt_add.mp ready

def rest (S : Finset α) (key : α → β) (e : α) :=
  S.filter fun a => key a ≠ key e

theorem rest_lt (he : e ∈ S) (key : α → β) : rest S key e ⊂ S :=
  ⟨filter_subset ..,fun h => (mem_filter.mp (h he)).2 rfl⟩

theorem Plan.extend (he : e ∈ S) (pos : 0 ≤ q (site e))
    (nn : ∀ a ∈ S,0 ≤ v a) (cap : v e ≤ 1)
    (first : ∀ d ∈ S,0 ≤ q (site d) → v d ≤ v e)
    (plan : Plan (rest S key e) key site v (debit q (site e) (v e)) R) :
    Plan S key site v q (insert e R) := by
  have diff (a : α) (ha : a ∈ R) : key a ≠ key e := (mem_filter.mp (plan.sub ha)).2
  have out : e ∉ R := fun h => diff e h rfl
  have inc : insert e R ⊆ S := insert_subset he (plan.sub.trans (filter_subset ..))
  refine ⟨inc,?_,limit_insert out cap pos plan.limit,?_⟩
  · intro x hx y hy same
    rcases mem_insert.mp hx with rfl|hx' <;> rcases mem_insert.mp hy with rfl|hy'
    · rfl
    · exact (diff _ hy' same.symm).elim
    · exact (diff _ hx' same).elim
    · exact plan.unique hx' hy' same
  intro d hd miss
  by_cases h : 0 ≤ q (site d)
  · have hit : d ∈ rest S key e := mem_filter.mpr ⟨hd,fun same =>
      (first d hd h).not_gt (miss e (mem_insert_self ..) same.symm)⟩
    exact upper_insert out (first d hd h)
      (plan.ready d hit (fun a ha => miss _ (mem_insert_of_mem ha)))
  exact (lt_of_not_ge h).trans_le (upper_nn fun a ha => nn _ (inc ha))

/-- Take a heaviest edge among those whose site still has a nonnegative
threshold. Remove the selected key and debit only the chosen site. -/
theorem build (S : Finset α) (key : α → β) (site : α → γ) (v : α → ℝ) (q : γ → ℝ)
    (nn : ∀ a ∈ S,0 ≤ v a) (cap : ∀ a ∈ S,v a ≤ 1) :
    ∃ R,Plan S key site v q R := by
  induction S using Finset.strongInductionOn generalizing q
  · rename_i S ih
    by_cases on : (S.filter fun a => 0 ≤ q (site a)).Nonempty
    · obtain ⟨e,he,first⟩ := exists_max_image _ v on
      obtain ⟨mem,pos⟩ := mem_filter.mp he
      have sub := rest_lt mem key
      obtain ⟨R,r⟩ := ih _ sub (debit q (site e) (v e))
        (fun a ha => nn a (sub.1 ha)) (fun a ha => cap a (sub.1 ha))
      exact ⟨_,r.extend mem pos nn (cap e mem) (fun d hd h => first d (mem_filter.mpr ⟨hd,h⟩))⟩
    refine ⟨∅,empty_subset _,by simp,fun i => by simp [volume],?_⟩
    intro e he _
    have lt : q (site e) < 0 := lt_of_not_ge fun ge => on ⟨e,mem_filter.mpr ⟨he,ge⟩⟩
    simpa [upper] using lt

variable {U : Finset β} {I : Finset γ} {z : β}

def price (R : Finset α) (key : α → β) (v : α → ℝ) (z : β) :=
  volume R key v z

theorem volume_sum (on : ∀ e ∈ R,site e ∈ I) (v : α → ℝ) :
    ∑ i ∈ I,volume R site v i = ∑ a ∈ R,v a := by
  unfold volume
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  simp [on a ha]

theorem price_nn (nn : ∀ a ∈ R,0 ≤ v a) (key : α → β) (z : β) : 0 ≤ price R key v z := by
  apply sum_nonneg
  intro a ha
  split
  · exact nn a ha
  exact le_rfl

theorem Plan.price_of (p : Plan S key site v q R) (he : e ∈ R) :
    price R key v (key e)=v e := by
  unfold price volume
  rw [sum_eq_single_of_mem e he]
  · simp
  intro a ha ne
  exact ite_eq_right fun eq => ne (p.unique ha he eq)

theorem Plan.visible (p : Plan S key site v q R)
    (he : e ∈ S) (big : price R key v (key e) < v e) :
    q (site e) < upper R site v (site e) (v e) := by
  apply p.ready e he
  intro a ha eq
  rw [←p.price_of ha,eq]
  exact big

theorem Plan.spend (p : Plan S key site v q R) (src : ∀ e ∈ S,key e ∈ U)
    (dst : ∀ e ∈ S,site e ∈ I) (nn : ∀ i ∈ I,0 ≤ q i) :
    ∑ z ∈ U,price R key v z ≤ ∑ i ∈ I,(q i+1) := by
  unfold price
  rw [volume_sum (fun a ha => src _ (p.sub ha)),←volume_sum (fun a ha => dst _ (p.sub ha)) v]
  exact sum_le_sum fun i hi => (p.limit i).trans_eq
    (max_eq_right (add_nonneg (nn i hi) zero_le_one))

def batch (R : Finset α) (site : α → γ) (v : α → ℝ) (i : γ) (h : ℝ) :=
  R.filter fun a => site a=i ∧ h ≤ v a

theorem batch_sum (R : Finset α) (site : α → γ) (v : α → ℝ) (i : γ) (h : ℝ) :
    ∑ e ∈ batch R site v i h,v e = upper R site v i h := sum_filter ..

theorem Plan.away (p : Plan S key site v q R) (a : α) (ha : a ∈ batch R site v i h)
    (cheap : price R key v z < h) : key a ≠ z := by
  obtain ⟨hR,_,le⟩ := mem_filter.mp ha
  intro eq
  rw [←eq,p.price_of hR] at cheap
  exact cheap.not_ge le

end GoldbachCircleToolkit.GreedyPriority
