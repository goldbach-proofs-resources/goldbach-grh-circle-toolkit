import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Directed pair counts from subset moments

For each object, all endpoints of its directed pairs lie in a common set.
A table lists possible objects for every subset of that set. Double counting
estimates the total number of pairs via the sizes of the table entries.

The two explicit bounds use the moment of order `j + 2` together with
either order zero or order one. Both scalar majorants are exact at
the two consecutive sizes `b + 1` and `b + 2` when `j ≤ b`.
The capacity version permits separate masks on the pairs of each object.

Original Lean formalization by catouse with OpenAI Codex, Apache-2.0.
-/

noncomputable section

namespace GoldbachCircleToolkit.PairSupportMoment

open Finset

open scoped Classical

variable {k j n m h b : ℕ} {x y : ℝ}

/-- Binomial coefficient with values in the reals. -/
def mass (n k : ℕ) : ℝ := n.choose k

theorem nn (n k : ℕ) : 0 ≤ mass n k := Nat.cast_nonneg _
theorem pos (h : k ≤ n) : 0 < mass n k := Nat.cast_pos.mpr (Nat.choose_pos h)
theorem mono (k : ℕ) (h : n ≤ m) : mass n k ≤ mass m k :=
  Nat.cast_le.mpr (Nat.choose_le_choose k h)

theorem step (b k : ℕ) : mass (b+1) (k+1)=mass b k+mass b (k+1) := by
  unfold mass
  rw [Nat.choose_succ_succ,Nat.cast_add]

theorem lower (k b n : ℕ) (le : b ≤ n) :
    mass b k*((n:ℝ)-b)+mass b (k+1) ≤ mass n (k+1) := by
  induction n,le using Nat.le_induction with
  | base => simp
  | succ i hi ih =>
    rw [step]
    push_cast
    linarith only [ih,mono k hi]

theorem upper (k n b : ℕ) (le : n ≤ b) :
    mass b (k+1) ≤ mass b k*((b:ℝ)-n)+mass n (k+1) := by
  induction b,le using Nat.le_induction with
  | base => simp
  | succ i hi ih =>
    have first := mono k (Nat.le_succ i)
    have second := mul_le_mul_of_nonneg_right first
      (sub_nonneg.mpr (Nat.cast_le.mpr hi) : 0 ≤ (i:ℝ)-n)
    rw [step]
    push_cast
    linarith only [ih,first,second]

theorem tangent (k b n : ℕ) :
    mass b k*((n:ℝ)-b)+mass b (k+1) ≤ mass n (k+1) := by
  rcases le_total b n with h|h
  · exact lower k b n h
  linarith only [upper k n b h]

theorem next (le : k ≤ n) : mass n (k+1)*((k:ℝ)+1)=mass n k*((n:ℝ)-k) := by
  have eq := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq n k)
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_sub le] at eq
  exact eq

theorem lower_index (n k : ℕ) :
    mass (n+1) (k+1)*((k:ℝ)+1)=mass n k*((n:ℝ)+1) := by
  rcases le_or_gt k n with h|h
  · rw [step]
    linear_combination next h
  simp only [mass,Nat.choose_eq_zero_of_lt h,Nat.choose_eq_zero_of_lt (Nat.succ_lt_succ h),
    Nat.cast_zero,zero_mul]

/-- The integer parameter b sets the two adjacent contact points b+1
and b+2. The upper sample size is j+2. -/
def base (j b : ℕ) : ℝ := ((b:ℝ)+1)*j/(j+1:ℝ)
def slope (j b : ℕ) : ℝ := ((j:ℝ)+2)/mass b j

theorem base_nn (j b : ℕ) : 0 ≤ base j b := by unfold base;positivity

theorem slope_nn (j b : ℕ) : 0 ≤ slope j b := div_nonneg (by positivity) (nn ..)

theorem base_spec (le : j ≤ b) :
    mass b j*base j b=mass b j*b-mass b (j+1) := by
  rw [base,←mul_div_assoc,div_eq_iff (by positivity : (j:ℝ)+1 ≠ 0)]
  linear_combination next le

theorem slope_spec (le : j ≤ b) : mass b j*slope j b=(j:ℝ)+2 :=
  mul_div_cancel₀ _ (pos le).ne'

def pairs (h : ℕ) : ℝ := h*((h:ℝ)-1)

theorem pair_linear (le : j ≤ b) (h : ℕ) :
    pairs h ≤ base j b*h+slope j b*mass h (j+2) := by
  cases h with
  | zero => simp [pairs,mass]
  | succ n =>
    apply le_of_mul_le_mul_left _ (pos le)
    rw [mul_add,←mul_assoc,←mul_assoc (mass b j) (slope j b),base_spec le,slope_spec le]
    have eq : mass (n+1) (j+2)*((j:ℝ)+2)=mass n (j+1)*((n:ℝ)+1) := by
      simpa only [Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two] using
        lower_index n (j+1)
    have cost := mul_le_mul_of_nonneg_right (tangent j b n)
      (by positivity : 0 ≤ (n:ℝ)+1)
    unfold pairs
    push_cast
    linarith only [cost,eq]

theorem first_linear (le : j ≤ b) (h : ℕ) :
    (h:ℝ) ≤ (b:ℝ)+1+(mass h (j+2)-mass (b+1) (j+2))/mass (b+1) (j+1) := by
  rw [←sub_le_iff_le_add',le_div_iff₀ (pos (Nat.succ_le_succ le))]
  have ht := tangent (j+1) (b+1) h
  rw [Nat.cast_add,Nat.cast_one] at ht
  linarith only [ht]

def flat (j b : ℕ) : ℝ :=
  base j b*((b:ℝ)+1-mass (b+1) (j+2)/mass (b+1) (j+1))

def high (j b : ℕ) : ℝ := slope j b+base j b/mass (b+1) (j+1)

theorem pair_constant (le : j ≤ b) (h : ℕ) :
    pairs h ≤ flat j b+high j b*mass h (j+2) := by
  apply (pair_linear le h).trans
  apply (add_le_add (mul_le_mul_of_nonneg_left (first_linear le h)
    (base_nn j b)) le_rfl).trans_eq
  unfold flat high
  ring

theorem flat_nn (le : j ≤ b) : 0 ≤ flat j b := by
  simpa [pairs,mass] using pair_constant le 0

theorem high_nn (j b : ℕ) : 0 ≤ high j b :=
  add_nonneg (slope_nn ..) (div_nonneg (base_nn ..) (nn ..))

theorem high_eq (le : j ≤ b) : high j b=2*((j:ℝ)+1)/mass b j := by
  have h := lower_index b j
  have p := (pos le).ne'
  have q := (pos (Nat.succ_le_succ le)).ne'
  have f : base j b/mass (b+1) (j+1)=(j:ℝ)/mass b j := by
    rw [div_eq_div_iff q p,base,div_mul_eq_mul_div,div_eq_iff (by positivity : (j:ℝ)+1 ≠ 0)]
    linear_combination -(j:ℝ)*h
  rw [high,f,slope]
  ring

theorem flat_eq (le : j ≤ b) :
    flat j b=((b:ℝ)+1)*((b:ℝ)+2)*j/(j+2:ℝ) := by
  have h := next (Nat.succ_le_succ le)
  push_cast at h
  have q := (pos (Nat.succ_le_succ le)).ne'
  have g : mass (b+1) (j+2)/mass (b+1) (j+1)=((b:ℝ)-j)/(j+2:ℝ) := by
    rw [div_eq_div_iff q (by positivity : (j:ℝ)+2 ≠ 0)]
    linarith only [h]
  rw [flat,g,base]
  field_simp
  ring

variable {α β : Type*}
  {S : Finset α} {C A : Finset β} {G : Finset β → Finset α} {L : α → Finset β}
  {R : β × β → Finset α} {E : Finset (β × β)}

/-- Total table size on all subsets of a given cardinality. -/
def panels (C : Finset β) (G : Finset β → Finset α) (k : ℕ) : ℝ :=
  ∑ A ∈ C.powersetCard k,((G A).card:ℝ)

/-- Each object is listed at every subset of its endpoint set. -/
def Covers (C : Finset β) (S : Finset α) (L : α → Finset β)
    (G : Finset β → Finset α) :=
  ∀ z ∈ S,L z ⊆ C ∧ ∀ A ⊆ L z,z ∈ G A

theorem panels_nn (C : Finset β) (G : Finset β → Finset α) (k : ℕ) :
    0 ≤ panels C G k := sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem panels_zero (C : Finset β) (G : Finset β → Finset α) :
    panels C G 0 = (G ∅).card := by simp [panels]

theorem panels_one (C : Finset β) (G : Finset β → Finset α) :
    panels C G 1 = ∑ a ∈ C,((G {a}).card:ℝ) := by
  symm
  apply sum_bij (fun a _ => {a})
  · exact fun _ ha => mem_powersetCard.mpr ⟨singleton_subset_iff.mpr ha,card_singleton _⟩
  · exact fun _ _ _ _ h => singleton_inj.mp h
  · intro s hs
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp hs
    obtain ⟨a,rfl⟩ := card_eq_one.mp sz
    exact ⟨a,singleton_subset_iff.mp sub,rfl⟩
  exact fun _ _ => rfl

theorem mass_eq [DecidableEq β] (sub : A ⊆ C) (k : ℕ) :
    mass A.card k = ∑ T ∈ C.powersetCard k,if T ⊆ A then (1:ℝ) else 0 := by
  have eq : (C.powersetCard k).filter (· ⊆ A) = A.powersetCard k := by
    ext t
    simp only [mem_filter,mem_powersetCard]
    exact ⟨fun x => ⟨x.2,x.1.2⟩,fun x => ⟨⟨x.1.trans sub,x.2⟩,x.1⟩⟩
  rw [sum_boole,eq,card_powersetCard,mass]

theorem Covers.sum (cover : Covers C S L G) (k : ℕ) :
    (∑ z ∈ S,mass (L z).card k) ≤ panels C G k := by
  have eq : (∑ z ∈ S,mass (L z).card k) =
      ∑ z ∈ S,∑ T ∈ C.powersetCard k,if T ⊆ L z then (1:ℝ) else 0 :=
    sum_congr rfl fun z hz => mass_eq (cover z hz).1 k
  rw [eq,sum_comm]
  apply sum_le_sum
  intro A _
  rw [sum_boole]
  apply Nat.cast_le.mpr
  apply card_le_card
  intro z hz
  obtain ⟨on,sub⟩ := mem_filter.mp hz
  exact (cover z on).2 _ sub

/-- Every pair incident to an object has distinct endpoints in its assigned set. -/
def Compatible [DecidableEq β] (S : Finset α) (L : α → Finset β)
    (E : Finset (β × β)) (R : β × β → Finset α) :=
  ∀ e ∈ E,∀ z ∈ R e,z ∈ S ∧ e ∈ (L z).offDiag

theorem pairs_card [DecidableEq β] (A : Finset β) : (A.offDiag.card:ℝ)=pairs A.card := by
  rw [offDiag_card,Nat.cast_sub (by nlinarith : A.card ≤ A.card*A.card),Nat.cast_mul,pairs]
  ring

theorem Compatible.sum [DecidableEq β] (hit : Compatible S L E R) :
    (∑ e ∈ E,((R e).card:ℝ)) ≤ ∑ z ∈ S,pairs (L z).card := by
  have eq : (∑ e ∈ E,((R e).card:ℝ)) =
      ∑ e ∈ E,∑ z ∈ S,if z ∈ R e then (1:ℝ) else 0 := by
    apply sum_congr rfl
    intro e he
    rw [sum_boole]
    congr 2
    ext z
    simp only [mem_filter]
    exact ⟨fun h => ⟨(hit e he z h).1,h⟩,fun h => h.2⟩
  rw [eq,sum_comm]
  apply sum_le_sum
  intro z _
  rw [sum_boole,←pairs_card]
  apply Nat.cast_le.mpr
  apply card_le_card
  intro e he
  obtain ⟨u,v⟩ := mem_filter.mp he
  exact (hit _ u z v).2

def tariff (C : Finset β) (G : Finset β → Finset α) (J : Finset ℕ)
    (w : ℕ → ℝ) := ∑ k ∈ J,w k*panels C G k

theorem majorant [DecidableEq β] (hit : Compatible S L E R) (cover : Covers C S L G)
    (J : Finset ℕ) (w : ℕ → ℝ) (nonneg : ∀ k ∈ J,0 ≤ w k)
    (upper : ∀ h ≤ C.card,pairs h ≤ ∑ k ∈ J,w k*mass h k) :
    (∑ e ∈ E,((R e).card:ℝ)) ≤ tariff C G J w := by
  apply hit.sum.trans
  apply (sum_le_sum fun z hz => upper _ (card_le_card (cover z hz).1)).trans
  rw [sum_comm]
  unfold tariff
  apply sum_le_sum
  intro k hk
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left (cover.sum k) (nonneg k hk)

theorem two_terms [DecidableEq β] (hit : Compatible S L E R) (cover : Covers C S L G)
    (m k : ℕ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (bound : ∀ h : ℕ,pairs h ≤ x*mass h m+y*mass h k) :
    (∑ e ∈ E,((R e).card:ℝ)) ≤ x*panels C G m+y*panels C G k := by
  apply hit.sum.trans
  apply (sum_le_sum (s:=S) (fun z _ => bound (L z).card)).trans
  rw [sum_add_distrib,←mul_sum,←mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (cover.sum _) hx)
    (mul_le_mul_of_nonneg_left (cover.sum _) hy)

theorem by_singles [DecidableEq β] (hit : Compatible S L E R) (cover : Covers C S L G)
    (le : j ≤ b) :
    (∑ e ∈ E,((R e).card:ℝ)) ≤ base j b*panels C G 1+slope j b*panels C G (j+2) := by
  apply two_terms hit cover _ _ (base_nn ..) (slope_nn ..)
  intro h
  simpa only [mass,Nat.choose_one_right] using pair_linear le h

theorem by_union [DecidableEq β] (hit : Compatible S L E R) (cover : Covers C S L G)
    (le : j ≤ b) :
    (∑ e ∈ E,((R e).card:ℝ)) ≤ flat j b*panels C G 0+high j b*panels C G (j+2) := by
  apply two_terms hit cover _ _ (flat_nn le) (high_nn ..)
  intro h
  simpa only [mass,Nat.choose_zero_right,Nat.cast_one,mul_one] using pair_constant le h

theorem contact (le : j ≤ b) (at_step : h=b+1 ∨ h=b+2) :
    pairs h = base j b*h+slope j b*mass h (j+2) := by
  cases h with
  | zero => omega
  | succ n =>
    have tangent_eq : mass b j*((n:ℝ)-b)+mass b (j+1)=mass n (j+1) := by
      rcases (show n=b ∨ n=b+1 by omega) with rfl|rfl
      · simp
      rw [step]
      push_cast
      ring
    apply mul_left_cancel₀ (pos le).ne'
    rw [mul_add,←mul_assoc,←mul_assoc (mass b j) (slope j b),base_spec le,slope_spec le]
    have eq : mass (n+1) (j+2)*((j:ℝ)+2)=mass n (j+1)*((n:ℝ)+1) := by
      simpa only [Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two] using
        lower_index n (j+1)
    unfold pairs
    push_cast
    linear_combination ((n:ℝ)+1)*tangent_eq-eq

theorem flat_contact (le : j ≤ b) (at_step : h=b+1 ∨ h=b+2) :
    pairs h = flat j b+high j b*mass h (j+2) := by
  have choose_eq : mass h (j+2)=mass (b+1) (j+2)+
      ((h:ℝ)-((b:ℝ)+1))*mass (b+1) (j+1) := by
    rcases at_step with rfl|rfl
    · push_cast;ring
    rw [step (b+1) (j+1)]
    push_cast
    ring
  have he : (h:ℝ)=(b:ℝ)+1+(mass h (j+2)-mass (b+1) (j+2))/mass (b+1) (j+1) := by
    rw [choose_eq,add_sub_cancel_left,mul_div_cancel_right₀ _
      (pos (Nat.succ_le_succ le)).ne']
    ring
  rw [contact le at_step,flat,high]
  linear_combination base j b*he

def used [DecidableEq α] (E : Finset (β × β)) (R : β × β → Finset α) :=
  E.biUnion R

def endpoints [DecidableEq α] [DecidableEq β] (C : Finset β) (E : Finset (β × β)) (R : β × β → Finset α) (z : α) :=
  C.filter fun a => ∃ e ∈ E,z ∈ R e ∧ (e.1=a ∨ e.2=a)

theorem compatible [DecidableEq α] [DecidableEq β] (R : β × β → Finset α)
    (sub : E ⊆ C.offDiag) : Compatible (used E R) (endpoints C E R) E R := by
  intro e he z hz
  obtain ⟨l,r,ne⟩ := mem_offDiag.mp (sub he)
  exact ⟨mem_biUnion.mpr ⟨_,he,hz⟩,mem_offDiag.mpr
    ⟨mem_filter.mpr ⟨l,e,he,hz,.inl rfl⟩,mem_filter.mpr ⟨r,e,he,hz,.inr rfl⟩,ne⟩⟩

variable {γ : Type*} {D : Finset γ} {key : γ → α} {test : γ → β × β → Prop}
  {pick : α → γ}

/-- Each object must have one witness that passes the test for all its pairs. -/
def Allowed (E : Finset (β × β)) (R : β × β → Finset α) (D : Finset γ)
    (key : γ → α) (test : γ → β × β → Prop) (pick : α → γ) :=
  ∀ e ∈ E,∀ z ∈ R e,pick z ∈ D ∧ key (pick z)=z ∧ test (pick z) e

/-- Objects for which one witness certifies every requested endpoint. -/
def possible [DecidableEq α] [DecidableEq β] (E : Finset (β × β)) (D : Finset γ)
    (key : γ → α) (test : γ → β × β → Prop) (A : Finset β) :=
  (D.filter fun c => (∃ e ∈ E,test c e) ∧
    ∀ a ∈ A,∃ e ∈ E,test c e ∧ (e.1=a ∨ e.2=a)).image key

theorem Allowed.covers [DecidableEq α] [DecidableEq β] (ok : Allowed E R D key test pick) (C : Finset β) :
    Covers C (used E R) (endpoints C E R) (possible E D key test) := by
  intro z hz
  obtain ⟨e,he,on⟩ := mem_biUnion.mp hz
  obtain ⟨mem,eq,hit⟩ := ok e he z on
  refine ⟨filter_subset ..,?_⟩
  intro A sub
  apply mem_image.mpr
  refine ⟨pick z,mem_filter.mpr ⟨mem,⟨e,he,hit⟩,?_⟩,eq⟩
  intro a ha
  obtain ⟨_,p,hp,hop,ends⟩ := mem_filter.mp (sub ha)
  exact ⟨p,hp,(ok p hp z hop).2.2,ends⟩

variable [DecidableEq α] [DecidableEq β]

theorem possible_iff {u : α} :
    u ∈ possible E D key test A ↔ ∃ c ∈ D,key c=u ∧ (∃ e ∈ E,test c e) ∧
      ∀ a ∈ A,∃ e ∈ E,test c e ∧ (e.1=a ∨ e.2=a) := by
  simp only [possible,mem_image,mem_filter]
  grind

/-- Minimum of the support bound, the pair bound and two higher-order bounds. -/
def price (C : Finset β) (E : Finset (β × β)) (G : Finset β → Finset α)
    (j b : ℕ) : ℝ :=
  let M := panels C G
  min (min (E.card*M 0) (2*M 2))
    (min (base j b*M 1+slope j b*M (j+2))
      (flat j b*M 0+high j b*M (j+2)))

theorem Allowed.price_bound (ok : Allowed E R D key test pick)
    (sub : E ⊆ C.offDiag) (le : j ≤ b) :
    (∑ e ∈ E,((R e).card:ℝ)) ≤ price C E (possible E D key test) j b := by
  let G := possible E D key test
  have hit := compatible R sub
  have cover := ok.covers C
  apply le_min _ (le_min (by_singles hit cover le) (by_union hit cover le))
  refine le_min ?_ ?_
  · rw [panels_zero]
    apply le_trans (b:=∑ _e ∈ E,((G ∅).card:ℝ)) _ (by rw [sum_const,nsmul_eq_mul])
    apply sum_le_sum
    intro e he
    apply Nat.cast_le.mpr
    apply card_le_card
    intro z hz
    exact (cover z (hit e he z hz).1).2 ∅ (empty_subset _)
  have bound := by_singles hit cover (Nat.le_refl 0)
  simpa [base,slope,mass] using bound

variable {Q : α → Finset (β × β)} {u : α}

/-- Maximum number of directed pairs left by an item-specific mask on a
single admissible set of endpoints. -/
def capacity (C : Finset β) (Q : α → Finset (β × β)) (G : Finset β → Finset α)
    (u : α) : ℕ :=
  C.powerset.sup fun A => if u ∈ G A then (Q u ∩ A.offDiag).card else 0

theorem capacity_ge (sub : A ⊆ C) (mem : u ∈ G A) :
    (Q u ∩ A.offDiag).card ≤ capacity C Q G u := by
  unfold capacity
  apply le_trans _ (le_sup (mem_powerset.mpr sub))
  rw [ite_eq_left mem]

theorem capacity_le (h : ∀ A ⊆ C,u ∈ G A → (Q u ∩ A.offDiag).card ≤ n) :
    capacity C Q G u ≤ n := by
  apply Finset.sup_le
  intro A ha
  split
  · exact h A (mem_powerset.mp ha) (by assumption)
  exact Nat.zero_le _

theorem capacity_at (mem : u ∈ G ∅) (C : Finset β)
    (Q : α → Finset (β × β)) :
    ∃ A ⊆ C,u ∈ G A ∧ capacity C Q G u=(Q u ∩ A.offDiag).card := by
  have ne : C.powerset.Nonempty := ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  obtain ⟨A,ha,key⟩ := exists_mem_eq_sup C.powerset ne
    (fun A => if u ∈ G A then (Q u ∩ A.offDiag).card else 0)
  unfold capacity
  rw [key]
  split
  · exact ⟨A,mem_powerset.mp ha,by assumption,rfl⟩
  exact ⟨∅,empty_subset _,mem,by simp⟩

theorem capacity_zero (mon : Antitone G) (off : u ∉ G ∅) :
    capacity C Q G u=0 := by
  apply Nat.eq_zero_of_le_zero
  exact capacity_le fun A _ mem => (off (mon (empty_subset A) mem)).elim

theorem capacity_mono {F : Finset β → Finset α} (h : ∀ A,F A ⊆ G A) :
    capacity C Q F u ≤ capacity C Q G u :=
  capacity_le fun A sub mem => capacity_ge sub (h A mem)

theorem capacity_cover (mon : Antitone G) (C : Finset β)
    (Q : α → Finset (β × β)) :
    ∃ L : α → Finset β,Covers C (G ∅) L G ∧
      ∀ z ∈ G ∅,(capacity C Q G z:ℝ) ≤ pairs (L z).card := by
  choose! L sub hit eq using fun z (hz : z ∈ G ∅) => capacity_at hz C Q
  refine ⟨L,fun z hz => ⟨sub z hz,fun _ inc => mon inc (hit z hz)⟩,?_⟩
  intro z hz
  rw [eq z hz,←pairs_card]
  exact Nat.cast_le.mpr (card_le_card inter_subset_right)

theorem capacity_two (mon : Antitone G) (C : Finset β)
    (Q : α → Finset (β × β)) (m k : ℕ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (bound : ∀ h : ℕ,pairs h ≤ x*mass h m+y*mass h k) :
    (∑ z ∈ G ∅,(capacity C Q G z:ℝ)) ≤ x*panels C G m+y*panels C G k := by
  obtain ⟨L,cover,le⟩ := capacity_cover mon C Q
  apply (sum_le_sum fun z hz => (le z hz).trans (bound _)).trans
  rw [sum_add_distrib,←mul_sum,←mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (cover.sum _) hx)
    (mul_le_mul_of_nonneg_left (cover.sum _) hy)

theorem capacity_union (mon : Antitone G) (C : Finset β) (Q : α → Finset (β × β))
    (le : j ≤ b) :
    (∑ z ∈ G ∅,(capacity C Q G z:ℝ)) ≤ flat j b*panels C G 0+high j b*panels C G (j+2) := by
  apply capacity_two mon C Q _ _ (flat_nn le) (high_nn ..)
  intro h
  simpa only [mass,Nat.choose_zero_right,Nat.cast_one,mul_one] using pair_constant le h

theorem capacity_singles (mon : Antitone G) (C : Finset β) (Q : α → Finset (β × β))
    (le : j ≤ b) :
    (∑ z ∈ G ∅,(capacity C Q G z:ℝ)) ≤ base j b*panels C G 1+slope j b*panels C G (j+2) := by
  apply capacity_two mon C Q _ _ (base_nn ..) (slope_nn ..)
  intro h
  simpa only [mass,Nat.choose_one_right] using pair_linear le h

theorem capacity_any (mon : Antitone G) (S : Finset α) (C : Finset β)
    (Q : α → Finset (β × β)) :
    (∑ z ∈ S,(capacity C Q G z:ℝ)) ≤ ∑ z ∈ G ∅,(capacity C Q G z:ℝ) := by
  apply le_trans (b:=∑ z ∈ S ∪ G ∅,(capacity C Q G z:ℝ))
    (sum_le_sum_of_subset_of_nonneg subset_union_left (by intros;positivity))
  apply le_of_eq
  symm
  apply sum_subset subset_union_right
  intro z _ hz
  rw [capacity_zero mon hz,Nat.cast_zero]

theorem capacity_price (mon : Antitone G) (S : Finset α) (C : Finset β)
    (mask : ∀ u,Q u ⊆ E) (le : j ≤ b) :
    (∑ z ∈ S,(capacity C Q G z:ℝ)) ≤ price C E G j b := by
  apply (capacity_any mon S C Q).trans
  apply le_min _ (le_min (capacity_singles mon C Q le) (capacity_union mon C Q le))
  refine le_min ?_ ?_
  · rw [panels_zero]
    apply le_trans (b:=∑ _z ∈ G ∅,(E.card:ℝ)) _ (by rw [sum_const,nsmul_eq_mul,mul_comm])
    apply sum_le_sum
    intro z _
    exact Nat.cast_le.mpr (capacity_le fun _ _ _ =>
      card_le_card (inter_subset_left.trans (mask z)))
  simpa [base,slope,mass] using capacity_singles mon C Q (Nat.le_refl 0)

theorem possible_anti {γ : Type*} (E : Finset (β × β)) (D : Finset γ)
    (key : γ → α) (test : γ → β × β → Prop) : Antitone (possible E D key test) := by
  intro B A sub z hz
  obtain ⟨c,hc,eq,nonempty,pass⟩ := possible_iff.mp hz
  exact possible_iff.mpr ⟨c,hc,eq,nonempty,fun a ha => pass a (sub ha)⟩

end GoldbachCircleToolkit.PairSupportMoment
