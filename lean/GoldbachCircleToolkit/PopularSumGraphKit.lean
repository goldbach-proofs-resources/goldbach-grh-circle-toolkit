import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Finset.Sigma
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Iterated sumsets from minimum degree in a sum graph

Join x and y in a finite set D when x + y lies in H. Allow loops.
Assume every vertex has at least j ≥ 1 neighbours. We construct
subsets Kᵥ of the neighbourhoods which contain each vertex at least
j/2 times. For every v there is a nonempty Y ⊆ D with

  j⁵ |Kᵥ + Y| ≤ 8 |D|² |H|³ |Y|.

Plünnecke–Ruzsa therefore controls all the iterated sumsets of every
subset of Kᵥ. For any sample of vertices, even with repetitions, one
of the Kᵥ contains at least a j/(2|D|) fraction of the sample.

Original Lean formalization by catouse with OpenAI Codex, Apache-2.0.
-/

open Finset

noncomputable section
namespace GoldbachCircleToolkit.PopularSumGraph

open scoped Pointwise
variable {G : Type*} [AddCommGroup G] [DecidableEq G] {D H X T : Finset G}
  {j : ℕ} {x y v : G}

section Weights
variable {α : Type*}

def layer (S : Finset α) (w : α → ℕ) (i : ℕ) := S.filter fun x => i < w x

theorem count_layers (S : Finset α) (w : α → ℕ) (n : ℕ) :
    ∑ i ∈ range n,(layer S w i).card = ∑ x ∈ S,min n (w x) := by
  simp only [layer,card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  have e : (range n).filter (fun i => i < w x) = range (min n (w x)) := by
    ext i
    simp
  rw [←card_filter,e,card_range]

theorem all_layers (S : Finset α) (w : α → ℕ) :
    ∑ i ∈ range (∑ x ∈ S,w x),(layer S w i).card = ∑ x ∈ S,w x := by
  rw [count_layers]
  exact sum_congr rfl (fun x hx => min_eq_right (single_le_sum (f:=w)
    (fun _ _ => Nat.zero_le _) hx))

end Weights

/-- Turn an upper bound on the mass of the additive image into an
unweighted expansion bound on a nonempty level set. -/
theorem level_expansion (X D : Finset G) (w z : G → ℕ) (wp : 0 < ∑ d ∈ D,w d)
    (hi : ∀ x ∈ X,∀ d ∈ D,w d ≤ z (x+d)) :
    ∃ Y ⊆ D,Y.Nonempty ∧
    (∑ d ∈ D,w d) * (X+Y).card ≤ (∑ s ∈ X+D,z s) * Y.card := by
  let n := ∑ d ∈ D,w d
  let L := layer D w
  let V := layer (X+D) z
  let m := ∑ s ∈ X+D,z s
  have total : ∑ i ∈ range n,(L i).card = n := all_layers D w
  have budget : ∑ i ∈ range n,(V i).card ≤ m := by
    unfold V
    rw [count_layers]
    exact sum_le_sum fun _ _ => min_le_right ..
  have sub (i : ℕ) : X+L i ⊆ V i := by
    intro t ht
    obtain ⟨x,hx,d,hd,rfl⟩ := mem_add.mp ht
    obtain ⟨hd,e⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨mem_add.mpr ⟨x,hx,d,hd,rfl⟩,e.trans_le (hi x hx d hd)⟩
  by_contra! fail
  have h (i) (ine : (L i).Nonempty) : m*(L i).card < n*(V i).card :=
    (fail _ (filter_subset ..) ine).trans_le (Nat.mul_le_mul_left _ (card_le_card (sub i)))
  have l (i) (_ : i ∈ range n) : m*(L i).card ≤ n*(V i).card := by
    rcases (L i).eq_empty_or_nonempty with e|ne
    · simp [e]
    exact (h i ne).le
  obtain ⟨i,hi,ip⟩ := exists_ne_zero_of_sum_ne_zero (total.trans_ne wp.ne')
  have t := sum_lt_sum l ⟨i,hi,h i (card_pos.mp (Nat.pos_of_ne_zero ip))⟩
  rw [←mul_sum,←mul_sum,total,mul_comm m] at t
  exact t.not_ge (Nat.mul_le_mul_left _ budget)

def adj (D H : Finset G) (x : G) := D.filter fun y => x+y ∈ H

def overlap (D H : Finset G) (x y : G) := adj D H x ∩ adj D H y

def MinDegree (D H : Finset G) (j : ℕ) := ∀ x ∈ D,j ≤ (adj D H x).card

theorem adj_mem : y ∈ adj D H x ↔ y ∈ D ∧ x+y ∈ H := mem_filter

theorem reverse (hx : x ∈ D) (h : y ∈ adj D H x) : x ∈ adj D H y :=
  adj_mem.mpr ⟨hx,add_comm x y ▸ (adj_mem.mp h).2⟩

theorem flip (hX : X ⊆ D) (hT : T ⊆ D) :
    ∑ v ∈ X,(T ∩ adj D H v).card = ∑ u ∈ T,(X ∩ adj D H u).card := by
  have e (V : Finset G) (inc : V ⊆ D) (v : G) :
      V ∩ adj D H v = V.filter fun u => v+u ∈ H := by
    ext u
    simp only [mem_inter,adj_mem,mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,inc h.1,h.2⟩⟩
  simp only [e X hX,e T hT,card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by rw [add_comm]

theorem overlap_total (reg : MinDegree D H j) (hv : v ∈ D) :
    j^2 ≤ ∑ y ∈ D,(overlap D H v y).card := by
  unfold overlap
  rw [flip (T:=adj D H v) (Subset.refl D) (filter_subset ..)]
  calc
    _ = j*j := sq _
    _ ≤ (adj D H v).card*j := Nat.mul_le_mul_right _ (reg v hv)
    _ = ∑ _ ∈ adj D H v,j := by simp
    _ ≤ _ := sum_le_sum fun u hu => by
      rw [inter_eq_right.mpr (show adj D H u ⊆ D from filter_subset ..)]
      exact reg u (adj_mem.mp hu).1

def thin (D H : Finset G) (j : ℕ) (x : G) :=
  D.filter fun u => 4*D.card^2*(overlap D H x u).card < j^3

def missing (D H : Finset G) (j : ℕ) (x v : G) :=
  thin D H j x ∩ adj D H v

def keep (D H : Finset G) (j : ℕ) (v : G) :=
  (adj D H v).filter fun x => 2*D.card*(missing D H j x v).card ≤ j^2

theorem missed_few (D H : Finset G) (j : ℕ) (x : G) :
    4*D.card^2 * ∑ v ∈ adj D H x,(missing D H j x v).card ≤ D.card*j^3 := by
  unfold missing
  rw [flip (X:=adj D H x) (T:=thin D H j x) (D:=D) (filter_subset ..) (filter_subset ..),mul_sum]
  calc
    _ ≤ ∑ _ ∈ thin D H j x,j^3 := sum_le_sum fun _ h => (mem_filter.mp h).2.le
    _ = (thin D H j x).card*j^3 := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (card_le_card (filter_subset ..))

theorem kept_many (reg : MinDegree D H j) (jp : 0 < j) (hx : x ∈ D) :
    j ≤ 2*(D.filter fun v => x ∈ keep D H j v).card := by
  let W := (adj D H x).filter fun v => j^2 < 2*D.card*(missing D H j x v).card
  let V := D.filter fun v => x ∈ keep D H j v
  have dp := card_pos.mpr (show D.Nonempty from ⟨x,hx⟩)
  have low : W.card*j^2 ≤ 2*D.card*∑ v ∈ adj D H x,(missing D H j x v).card := by
    rw [mul_sum]
    calc
      _ = ∑ _ ∈ W,j^2 := by simp
      _ ≤ ∑ v ∈ W,2*D.card*(missing D H j x v).card :=
        sum_le_sum fun _ h => (mem_filter.mp h).2.le
      _ ≤ _ := sum_le_sum_of_subset (filter_subset ..)
  have few : 2*W.card ≤ j := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < D.card*j^2)
    calc
      _ = 2*D.card*(W.card*j^2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ low
      _ = 4*D.card^2 * ∑ v ∈ adj D H x,(missing D H j x v).card := by ring
      _ ≤ D.card*j^3 := missed_few ..
      _ = _ := by ring
  have inc : adj D H x ⊆ V ∪ W := by
    intro v hv
    rcases le_or_gt (2*D.card*(missing D H j x v).card) (j^2) with e|e
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨(adj_mem.mp hv).1,
        mem_filter.mpr ⟨reverse hx hv,e⟩⟩))
    exact mem_union.mpr (.inr (mem_filter.mpr ⟨hv,e⟩))
  have hi := (reg x hx).trans ((card_le_card inc).trans (card_union_le V W))
  change j ≤ 2*V.card
  omega

def witnessMass (D H : Finset G) (j : ℕ) (v y : G) :=
  (overlap D H v y).card - j^2/(2*D.card)

theorem witness_total (reg : MinDegree D H j) (hv : v ∈ D) :
    j^2 ≤ 2*∑ y ∈ D,witnessMass D H j v y := by
  let t := j^2/(2*D.card)
  have low : j^2 ≤ (∑ y ∈ D,witnessMass D H j v y)+D.card*t := by
    apply (overlap_total reg hv).trans
    have h : D.card*t = ∑ _ ∈ D,t := by simp
    rw [h,←sum_add_distrib]
    exact sum_le_sum fun _ _ => by unfold witnessMass;dsimp only [t];omega
  have hi : 2*(D.card*t) ≤ j^2 := by
    rw [←mul_assoc]
    exact Nat.mul_div_le _ _
  omega

def reps (H : Finset G) (s : G) :=
  ((H ×ˢ H) ×ˢ H).filter fun p => p.1.1-p.1.2+p.2=s

theorem reps_total (H V : Finset G) : ∑ s ∈ V,(reps H s).card ≤ H.card^3 := by
  unfold reps
  rw [sum_card_fiberwise_eq_card_filter]
  apply (card_le_card (filter_subset ..)).trans_eq
  rw [card_product,card_product]
  ring

def middle (D H : Finset G) (j : ℕ) (x v y : G) :=
  overlap D H v y \ thin D H j x

theorem enough_middle (hx : x ∈ keep D H j v) (y : G) :
    witnessMass D H j v y ≤ (middle D H j x v y).card := by
  have dp : 0 < D.card := card_pos.mpr ⟨_,(adj_mem.mp (mem_filter.mp hx).1).1⟩
  have low : (missing D H j x v).card ≤ j^2/(2*D.card) := by
    rw [Nat.le_div_iff_mul_le (by omega),mul_comm]
    exact (mem_filter.mp hx).2
  have cover : overlap D H v y ⊆ middle D H j x v y ∪ missing D H j x v := by
    intro u hu
    by_cases e : u ∈ thin D H j x
    · exact mem_union.mpr (.inr (mem_inter.mpr ⟨e,(mem_inter.mp hu).1⟩))
    exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨hu,e⟩))
  have z := (card_le_card cover).trans (card_union_le ..)
  unfold witnessMass
  omega

theorem paths (D H : Finset G) (j : ℕ) (x v y : G) :
    ∑ u ∈ middle D H j x v y,(overlap D H x u).card ≤ (reps H (x+y)).card := by
  rw [←card_sigma]
  apply card_le_card_of_injOn (fun p => ((x+p.2,p.1+p.2),p.1+y))
  · rintro ⟨u,r⟩ hu
    obtain ⟨m,o⟩ := mem_sigma.mp hu
    obtain ⟨a,b⟩ := mem_inter.mp o
    have c := (mem_inter.mp (mem_sdiff.mp m).1).2
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨(adj_mem.mp a).2,
      (adj_mem.mp b).2⟩,?_⟩,?_⟩
    · change u+y ∈ H
      rw [add_comm]
      exact (adj_mem.mp c).2
    · dsimp only
      abel
  rintro ⟨u,r⟩ _ ⟨w,t⟩ _ e
  simp only [Prod.mk.injEq,add_left_inj,add_right_inj] at e
  rw [e.2,e.1.1]

theorem path_mass (hx : x ∈ keep D H j v) (y : G) :
    j^3*witnessMass D H j v y ≤ 4*D.card^2 * (reps H (x+y)).card := by
  apply (Nat.mul_le_mul_left _ (enough_middle hx y)).trans
  apply le_trans _ (Nat.mul_le_mul_left _ (paths D H j x v y))
  rw [mul_sum,mul_comm (j^3),←smul_eq_mul,←sum_const]
  apply sum_le_sum
  intro u hu
  obtain ⟨a,b⟩ := mem_sdiff.mp hu
  have ud := (adj_mem.mp (mem_inter.mp a).1).1
  exact le_of_not_gt fun e => b (mem_filter.mpr ⟨ud,e⟩)

/-- The same auxiliary set Y controls expansion by every subset of
the retained neighbours of v. -/
theorem expansion (reg : MinDegree D H j) (jp : 0 < j) (hv : v ∈ D) :
    ∃ Y ⊆ D,Y.Nonempty ∧
      j^5*(keep D H j v+Y).card ≤ 8*D.card^2*H.card^3*Y.card := by
  let w := fun y => j^3*witnessMass D H j v y
  let z := fun s => 4*D.card^2 * (reps H s).card
  have low : j^5 ≤ 2*∑ y ∈ D,w y := by
    dsimp only [w]
    rw [←mul_sum,mul_left_comm]
    exact le_trans (le_of_eq (by ring))
      (Nat.mul_le_mul_left (j^3) (witness_total reg hv))
  have wp : 0 < ∑ y ∈ D,w y := Nat.pos_of_mul_pos_left
    ((by positivity : 0 < j^5).trans_le low)
  obtain ⟨Y,sub,ne,small⟩ := level_expansion (keep D H j v) D w z wp
    (fun _ hx y _ => path_mass hx y)
  refine ⟨Y,sub,ne,?_⟩
  have hi : ∑ s ∈ keep D H j v+D,z s ≤ 4*D.card^2*H.card^3 := by
    dsimp only [z]
    rw [←mul_sum]
    exact Nat.mul_le_mul_left _ (reps_total ..)
  apply (Nat.mul_le_mul_right _ low).trans
  rw [mul_assoc]
  apply (Nat.mul_le_mul_left 2 (small.trans (Nat.mul_le_mul_right _ hi))).trans_eq
  ring

def scale (D H : Finset G) (j : ℕ) :=
  8*(D.card:ℝ)^2*(H.card:ℝ)^3/(j:ℝ)^5

theorem growth (reg : MinDegree D H j) (jp : 0 < j) (hv : v ∈ D)
    (inc : X ⊆ keep D H j v) (m n : ℕ) :
    ((m • X - n • X).card:ℝ) ≤ scale D H j ^ (m+n)*D.card := by
  obtain ⟨Y,sub,ne,h⟩ := expansion reg jp hv
  have c : ((Y+X).card:ℝ)/Y.card ≤ scale D H j := by
    have l : (j:ℝ)^5 * (keep D H j v+Y).card ≤
        8*(D.card:ℝ)^2*(H.card:ℝ)^3*Y.card := by exact_mod_cast h
    have yp : (0:ℝ) < Y.card := Nat.cast_pos.mpr (card_pos.mpr ne)
    rw [scale,div_le_div_iff₀ yp (by positivity),add_comm Y X,mul_comm]
    apply le_trans _ l
    exact mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (card_le_card (add_subset_add inc (Subset.refl _)))) (by positivity)
  have a := pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add ne X m n
  have b := NNRat.cast_le (K:=ℝ) |>.mpr a
  push_cast at b
  exact b.trans (mul_le_mul (pow_le_pow_left₀ (by positivity) c _)
    (Nat.cast_le.mpr (card_le_card sub)) (by positivity) (by unfold scale; positivity))

/-- Choose a neighbourhood for an arbitrary weighted sample of vertices.
Repeated vertices need no separate multiplicity factor. -/
theorem retain_sample {α : Type*} (reg : MinDegree D H j) (jp : 0 < j)
    {A : Finset α} {f : α → G} (ne : A.Nonempty) (on : ∀ a ∈ A,f a ∈ D) :
    ∃ v ∈ D,j*A.card ≤ 2*D.card*(A.filter fun a => f a ∈ keep D H j v).card := by
  have dp : D.Nonempty := by
    obtain ⟨a,h⟩ := ne
    exact ⟨_,on _ h⟩
  let L := fun v => (A.filter fun a => f a ∈ keep D H j v).card
  obtain ⟨v,hv,big⟩ := exists_max_image D L dp
  refine ⟨v,hv,?_⟩
  have e : ∑ a ∈ A,(D.filter fun v => f a ∈ keep D H j v).card =
      ∑ v ∈ D,L v := by
    simp only [L,card_filter]
    exact sum_comm
  have h := sum_le_sum (s:=A) fun a ha => kept_many reg jp (on _ ha)
  rw [sum_const,smul_eq_mul,←mul_sum,e,mul_comm A.card] at h
  apply h.trans
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  exact (sum_le_sum big).trans_eq (by simp [L])

theorem reflected_growth (reg : MinDegree D H j) (jp : 0 < j) (hv : v ∈ D)
    (c : G) (inc : ∀ x ∈ X,c-x ∈ keep D H j v) (m n : ℕ) :
    ((m • X - n • X).card:ℝ) ≤ scale D H j ^ (m+n)*D.card := by
  obtain ⟨Y,sub,ne,h⟩ := expansion reg jp hv
  have bound : (Y-X).card ≤ (keep D H j v+Y).card := by
    rw [←card_add_singleton (keep D H j v+Y) (-c)]
    apply card_le_card
    intro z hz
    obtain ⟨y,hy,x,hx,rfl⟩ := mem_sub.mp hz
    exact mem_add.mpr ⟨_,mem_add.mpr ⟨_,inc x hx,_,hy,rfl⟩,
      -c,mem_singleton_self _,by abel⟩
  have l : (j:ℝ)^5 * (Y-X).card ≤
      8*(D.card:ℝ)^2*(H.card:ℝ)^3*Y.card := by
    exact_mod_cast (Nat.mul_le_mul_left _ bound).trans h
  have c : ((Y-X).card:ℝ)/Y.card ≤ scale D H j := by
    have yp : (0:ℝ) < Y.card := Nat.cast_pos.mpr (card_pos.mpr ne)
    rw [scale,div_le_div_iff₀ yp (by positivity),mul_comm]
    exact l
  have a := pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub ne X m n
  have b := NNRat.cast_le (K:=ℝ) |>.mpr a
  push_cast at b
  exact b.trans (mul_le_mul (pow_le_pow_left₀ (by positivity) c _)
    (Nat.cast_le.mpr (card_le_card sub)) (by positivity) (by unfold scale; positivity))

theorem keep_large (reg : MinDegree D H j) (jp : 0 < j) (ne : D.Nonempty) :
    ∃ v ∈ D,j ≤ 2*(keep D H j v).card := by
  obtain ⟨v,hv,h⟩ := retain_sample (f:=id) reg jp ne (fun _ e => e)
  have sub : (D.filter fun a => id a ∈ keep D H j v) ⊆ keep D H j v :=
    fun _ h => (mem_filter.mp h).2
  refine ⟨v,hv,Nat.le_of_mul_le_mul_right ?_ (card_pos.mpr ne)⟩
  exact h.trans ((Nat.mul_le_mul_left _ (card_le_card sub)).trans_eq (by ring))

end GoldbachCircleToolkit.PopularSumGraph
