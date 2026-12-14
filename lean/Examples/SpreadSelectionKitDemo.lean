import GoldbachCircleToolkit.SpreadSelectionKit

/-!
# Examples of spread selection

A colored edge may touch either of two sites. In the unit weight
example, an item needs just one site. The same selection result
then yields a bound on the number of items sent to each site.
-/

open Finset GoldbachCircleToolkit.SpreadSelection

namespace GoldbachCircleToolkit.SpreadSelectionDemo

open scoped Classical

variable {ι α β σ : Type*} {I : Finset ι} {Y : ℝ} {q : ℕ}

/-- For a graph with edge weights, choose the plans before seeing
which sites are deleted. Each plan has total edge weight at most one. -/
theorem two_sites {J : Finset β} {u : β → ℝ} {s t : β → α}
    {plans : ι → Finset σ} {edges : ι → σ → Finset β}
    (sub : ∀ i ∈ I,∀ f ∈ plans i,edges i f ⊆ J) (nn : ∀ e ∈ J,0 ≤ u e)
    (cap : ∀ i ∈ I,∀ f ∈ plans i,(∑ e ∈ edges i f,u e) ≤ 1) (yp : 0 ≤ Y)
    (rich : ∀ V : Finset α,V.card ≤ q → ∃ f : ι → σ,(∀ i ∈ I,f i ∈ plans i) ∧
      Y < ∑ i ∈ I,retainedValue (fun e => {s e,t e}) u edges V i (f i)) :
    ∃ K ⊆ I,∃ f : ι → σ,(∀ i ∈ I,f i ∈ plans i) ∧
    ∀ V : Finset α,Y <
      (∑ i ∈ K,retainedValue (fun e => {s e,t e}) u edges V i (f i))+
        V.card*(2*Y/(q+1:ℝ)+1) := by
  have rank e (_ : e ∈ J) : (({s e,t e} : Finset α).card:ℝ) ≤ 2 := by
    have h : ({s e,t e} : Finset α).card ≤ 2 :=
      (card_insert_le ..).trans (Nat.succ_le_succ (card_singleton _).le)
    exact_mod_cast h
  obtain ⟨K,inc,f,ok,D,_,_,low,_,_,keep⟩ := freeze sub nn rank cap yp
    (by positivity) zero_le_one rich
  exact ⟨K,inc,f,ok,fun V => low.trans_le (keep V)⟩

/-- If a choice made after deletion can always put more than Y
items on undeleted sites, a fixed choice on more than Y items
has multiplicity at most Y/(q+1) + 1. -/
theorem one_site {Ω : Finset α} {plans : ι → Finset α} (yp : 0 ≤ Y)
    (sub : ∀ i ∈ I,plans i ⊆ Ω)
    (rich : ∀ V : Finset α,V.card ≤ q → ∃ f : ι → α,(∀ i ∈ I,f i ∈ plans i) ∧
      Y < ((I.filter fun i => f i ∉ V).card:ℝ)) :
    ∃ K ⊆ I,∃ f : ι → α,(∀ i ∈ K,f i ∈ plans i) ∧ Y < (K.card:ℝ) ∧
      ∀ x,((K.filter fun i => f i = x).card:ℝ) ≤ Y/(q+1:ℝ)+1 := by
  let edges (_ : ι) (x : α) : Finset α := {x}
  let g (x : α) : Finset α := {x}
  let u (_ : α) := (1:ℝ)
  have inside i (hi : i ∈ I) x (hx : x ∈ plans i) : edges i x ⊆ Ω :=
    singleton_subset_iff.mpr (sub i hi hx)
  have per V i x : retainedValue g u edges V i x =
      if x ∈ V then 0 else 1 := by
    simp only [retainedValue,surviving,edges,filter_singleton]
    by_cases h : x ∈ V <;> simp [g,u,h]
  have many (V : Finset α) (hv : V.card ≤ q) :
      ∃ f : ι → α,(∀ i ∈ I,f i ∈ plans i) ∧
        Y < ∑ i ∈ I,retainedValue g u edges V i (f i) := by
    obtain ⟨f,on,big⟩ := rich V hv
    refine ⟨f,on,?_⟩
    simp only [per]
    simpa [card_filter,Nat.cast_sum,ite_not] using big
  obtain ⟨K,inc,f,on,D,pos,_,low,_,cap,_⟩ := freeze inside
    (fun _ _ => zero_le_one) (r:=1) (g:=g) (by simp [g]) (h:=1)
    (by simp [edges]) yp zero_le_one zero_le_one many
  have keep i (hi : i ∈ K) : f i ∉ D i := by
    intro h
    have p := (pos i hi).2
    rw [per,ite_eq_left h] at p
    exact (lt_irrefl _ p)
  have eq i (hi : i ∈ K) : surviving g (edges i (f i)) (D i) = {f i} := by
    simp [surviving,g,edges,keep i hi]
  dsimp only at low cap
  refine ⟨K,inc,f,fun i hi => on i (inc hi),?_,?_⟩
  · have h := sum_congr (s₁:=K) (s₂:=K) rfl (fun i hi =>
      show (∑ e ∈ surviving g (edges i (f i)) (D i),u e) = 1 by rw [eq i hi];simp [u])
    rw [h] at low
    simpa using low
  intro x
  have h := cap x
  have same := sum_congr (s₁:=K) (s₂:=K) rfl (fun i hi =>
    show atSite g u (surviving g (edges i (f i)) (D i)) x =
      (if f i = x then (1:ℝ) else 0) by rw [eq i hi];simp [atSite,g,u,eq_comm])
  rw [same,←sum_filter,sum_const,nsmul_eq_mul,mul_one,one_mul] at h
  exact h

end GoldbachCircleToolkit.SpreadSelectionDemo
