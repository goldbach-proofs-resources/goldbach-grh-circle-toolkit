import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import GoldbachCircleToolkit.MixedAdditiveEnergyKit

/-!
# Sixth moments for finite maps with quadratic separation

For a finite set A of natural numbers, count ordered pairs of triples
with equal signed sums under a map into any abelian group. The estimate
in `sixth` is C times the cube of the cardinality times an arbitrarily
small positive power of the interval length. It assumes only the
finite collision condition `Bending`.

For an integer graph, `rounded` obtains this condition from a pointwise
error of at most one relative to a real graph with upper and lower
quadratic tangent remainders. The function and its assigned slopes need
only be controlled on the given input set. The proof is a finite
bilinear iteration. It uses the coincidence inequality from
`MixedAdditiveEnergyKit`.

Original formalization by catouse with OpenAI Codex, Apache-2.0.
-/

open Finset GoldbachCircleToolkit.MixedEnergy

noncomputable section
namespace GoldbachCircleToolkit.PlanarRestriction

open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {A B C D E F W U V : Finset ℕ} {f : ℕ → G}
  {i j n x y z : ℕ} {H R K L r s ε ρ a b w M u v : ℝ}

/-! ## Mixed sixth moments and Cauchy inequalities -/

abbrev Entry := (ℕ × ℕ) × ℕ
abbrev Pair := Entry × Entry

def grid (A B C : Finset ℕ) : Finset Entry := (A ×ˢ B) ×ˢ C

def tag (f : ℕ → G) (u : Entry) := f u.1.1+f u.1.2-f u.2

def pairs (f : ℕ → G) (A B C D E F : Finset ℕ) : Finset Pair :=
  (grid A B C ×ˢ grid D E F).filter fun p => tag f p.1=tag f p.2

def cross (f : ℕ → G) (A B C D E F : Finset ℕ) : ℝ := (pairs f A B C D E F).card
def six (f : ℕ → G) (A B C : Finset ℕ) := cross f A B C A B C
/-- Number of pairs of triples with the same signed sum. Swapping the two
negative entries turns these into ordinary three-term sum collisions. -/
def sixthEnergy (f : ℕ → G) (A : Finset ℕ) := six f A A A
def mixed (f : ℕ → G) (A B : Finset ℕ) := six f B A B

theorem cross_nn (f : ℕ → G) (A B C D E F : Finset ℕ) : 0 ≤ cross f A B C D E F :=
  Nat.cast_nonneg _

theorem cross_cs (f : ℕ → G) (A B C D E F : Finset ℕ) :
    cross f A B C D E F^2 ≤ six f A B C * six f D E F := by
  unfold six cross
  exact_mod_cast (coincidence_bound (grid A B C) (grid D E F) (tag f) (tag f) :
    (pairs f A B C D E F).card^2 ≤ (pairs f A B C A B C).card*(pairs f D E F D E F).card)

theorem six_mono (f : ℕ → G) (a : A ⊆ D) (b : B ⊆ E) (c : C ⊆ F) :
    six f A B C ≤ six f D E F := by
  have t : grid A B C ⊆ grid D E F := product_subset_product (product_subset_product a b) c
  exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (product_subset_product t t)))

theorem pure_le (f : ℕ → G) (A : Finset ℕ) : sixthEnergy f A ≤ (A.card:ℝ)^6 := by
  apply le_trans (Nat.cast_le (α:=ℝ) |>.mpr (card_filter_le ..))
  simp only [grid,card_product,Nat.cast_mul]
  ring_nf
  exact le_rfl

theorem pure_pos (f : ℕ → G) (ne : A.Nonempty) : 0 < sixthEnergy f A := by
  obtain ⟨x,h⟩ := ne
  have on : ((x,x),x) ∈ grid A A A := mem_product.mpr ⟨mem_product.mpr ⟨h,h⟩,h⟩
  exact Nat.cast_pos.mpr (card_pos.mpr ⟨(((x,x),x),((x,x),x)),mem_filter.mpr ⟨mem_product.mpr ⟨on,on⟩,rfl⟩⟩)

theorem mix (f : ℕ → G) (A B C : Finset ℕ) :
    six f A B C^2 ≤ mixed f C A * mixed f C B := by
  apply le_trans _ (cross_cs f A C A B C B)
  apply pow_le_pow_left₀ (cross_nn ..)
  apply Nat.cast_le.mpr
  let split (p : Pair) : Pair :=
    (((p.1.1.1,p.2.2),p.2.1.1),((p.2.1.2,p.1.2),p.1.1.2))
  let back (p : Pair) : Pair :=
    (((p.1.1.1,p.2.2),p.2.1.2),((p.1.2,p.2.1.1),p.1.1.2))
  apply card_le_card_of_injOn split
  · intro p hp
    change p ∈ pairs f A B C A B C at hp
    change split p ∈ pairs f A C A B C B
    rw [pairs,Finset.mem_filter,Finset.mem_product] at hp ⊢
    simp only [grid,Finset.mem_product,split,tag] at hp ⊢
    obtain ⟨⟨⟨⟨a,b⟩,c⟩,⟨⟨x,y⟩,z⟩⟩,eq⟩ := hp
    refine ⟨⟨⟨⟨a,z⟩,x⟩,⟨⟨y,c⟩,b⟩⟩,?_⟩
    apply sub_eq_zero.mp
    apply Eq.trans _ (sub_eq_zero.mpr eq)
    abel
  exact fun _ _ _ _ e => congrArg back e

theorem mixed_cs (f : ℕ → G) (A B : Finset ℕ) :
    mixed f A B^2 ≤ sixthEnergy f B * mixed f B A := mix f B A B

theorem mixed_cube (f : ℕ → G) (A B : Finset ℕ) :
    mixed f A B^3 ≤ sixthEnergy f B^2 * sixthEnergy f A := by
  rcases (cross_nn f B A B B A B).eq_or_lt with e|p
  · change 0 = mixed f A B at e
    rw [←e,zero_pow (by decide : 3 ≠ 0)]
    exact mul_nonneg (sq_nonneg _) (cross_nn ..)
  apply le_of_mul_le_mul_right _ (show 0 < mixed f A B from p)
  calc
    _ = (mixed f A B^2)^2 := by ring
    _ ≤ (sixthEnergy f B * mixed f B A)^2 := pow_le_pow_left₀ (sq_nonneg _) (mixed_cs ..) _
    _ ≤ sixthEnergy f B^2 * (sixthEnergy f A * mixed f A B) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (mixed_cs ..) (sq_nonneg _)
    _ = _ := by ring

theorem exposure (f : ℕ → G) (A B C W : Finset ℕ) :
    cross f A B C W W W^4 ≤ mixed f C A * mixed f C B * sixthEnergy f W^2 := by
  calc
    _ = (cross f A B C W W W^2)^2 := by ring
    _ ≤ (six f A B C * sixthEnergy f W)^2 :=
      pow_le_pow_left₀ (sq_nonneg _) (cross_cs ..) _
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (mix ..) (sq_nonneg _)

theorem mixed_subset (f : ℕ → G) (a : A ⊆ W) (b : B ⊆ W) :
    mixed f A B ≤ sixthEnergy f W := six_mono f b a b

theorem exposed (f : ℕ → G) (A : Finset ℕ) (bw : B ⊆ W)
    (cheap : a^4 * mixed f B A ≤ sixthEnergy f W) :
    a*cross f A W B W W W ≤ sixthEnergy f W ∧ a*cross f W A B W W W ≤ sixthEnergy f W := by
  have pw : 0 ≤ sixthEnergy f W := cross_nn ..
  have l : 0 ≤ mixed f B A := cross_nn ..
  have q : 0 ≤ mixed f B W := cross_nn ..
  have act := mixed_subset f bw (Subset.refl W)
  have total : a^4*(mixed f B A*mixed f B W*sixthEnergy f W^2) ≤ sixthEnergy f W^4 := by
    calc
      _ = (a^4*mixed f B A)*mixed f B W*sixthEnergy f W^2 := by ring
      _ ≤ sixthEnergy f W*sixthEnergy f W*sixthEnergy f W^2 := by gcongr
      _ = _ := by ring
  constructor
  · apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) pw
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left (exposure ..) (by positivity)).trans total
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) pw
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_left (exposure ..) (by positivity : 0 ≤ a^4)).trans
  rwa [mul_comm (mixed f B W)]

/-! ## Intervals and overlapping pieces -/

/-- One plus the diameter of the nonempty set A, and zero for the empty set. -/
def width (A : Finset ℕ) : ℝ :=
  if h : A.Nonempty then (A.max' h:ℝ)+1-(A.min' h:ℝ) else 0

theorem card_width (A : Finset ℕ) : (A.card:ℝ) ≤ width A := by
  by_cases ne : A.Nonempty
  · have top : A ⊆ Icc (A.min' ne) (A.max' ne) :=
      fun x hx => mem_Icc.mpr ⟨min'_le _ _ hx,le_max' _ _ hx⟩
    have b := card_le_card top
    rw [Nat.card_Icc] at b
    have le := A.min'_le (A.max' ne) (A.max'_mem ne)
    rw [width,dite_eq_left ne,←Nat.cast_one (R:=ℝ),←Nat.cast_add,←Nat.cast_sub (by omega)]
    exact Nat.cast_le.mpr b
  rw [width,dite_eq_right ne,not_nonempty_iff_eq_empty.mp ne,card_empty,Nat.cast_zero]

theorem width_nn (A : Finset ℕ) : 0 ≤ width A := (Nat.cast_nonneg _).trans (card_width A)

theorem width_pos (ne : A.Nonempty) : 0 < width A :=
  (Nat.cast_pos.mpr (card_pos.mpr ne)).trans_le (card_width _)

theorem span (hx : x ∈ A) (hy : y ∈ A) : (x:ℝ)+1 ≤ y+width A := by
  have ne : A.Nonempty := ⟨x,hx⟩
  have lo : (A.min' ne:ℝ) ≤ y := Nat.cast_le.mpr (min'_le _ _ hy)
  have hi : (x:ℝ) ≤ A.max' ne := Nat.cast_le.mpr (le_max' _ _ hx)
  rw [width,dite_eq_left ne]
  linarith

theorem width_le (hp : 0 ≤ H) (h : ∀ x ∈ A,∀ y ∈ A,(x:ℝ)+1 ≤ y+H) : width A ≤ H := by
  by_cases ne : A.Nonempty
  · rw [width,dite_eq_left ne]
    linarith only [h _ (A.max'_mem ne) _ (A.min'_mem ne)]
  rwa [width,dite_eq_right ne]

theorem width_mono (h : A ⊆ B) : width A ≤ width B :=
  width_le (width_nn _) fun _ hx _ hy => span (h hx) (h hy)

def bin (w : ℝ) (x : ℕ) : ℕ := ⌊(x:ℝ)/w⌋₊

def indices (A : Finset ℕ) (w : ℝ) := A.image (bin w)

def band (A : Finset ℕ) (w : ℝ) (n i : ℕ) :=
  A.filter fun x => bin w x ≤ i+n ∧ i ≤ bin w x+n

theorem band_sub (A : Finset ℕ) (w : ℝ) (n i : ℕ) : band A w n i ⊆ A := filter_subset _ _

theorem own (hx : x ∈ A) (w : ℝ) (n : ℕ) : x ∈ band A w n (bin w x) :=
  mem_filter.mpr ⟨hx,Nat.le_add_right ..,Nat.le_add_right ..⟩

theorem bin_bounds (wp : 0 < w) (x : ℕ) :
    (bin w x:ℝ)*w ≤ x ∧ (x:ℝ) < ((bin w x:ℝ)+1)*w :=
  ⟨(le_div_iff₀ wp).mp (Nat.floor_le (by positivity)),(div_lt_iff₀ wp).mp
    (Nat.lt_floor_add_one _)⟩

theorem neighbor (wp : 0 < w) (hx : x ∈ A) (h : |(x:ℝ)-y| ≤ w) :
    x ∈ band A w 1 (bin w y) := by
  have xv := bin_bounds wp x
  have yv := bin_bounds wp y
  obtain ⟨lo,hi⟩ := abs_le.mp h
  have f : (bin w x:ℝ) < (bin w y:ℝ)+2 := by
    apply lt_of_mul_lt_mul_right _ wp.le
    linarith only [xv.1,yv.2,hi]
  have g : (bin w y:ℝ) < (bin w x:ℝ)+2 := by
    apply lt_of_mul_lt_mul_right _ wp.le
    linarith only [xv.2,yv.1,lo]
  exact mem_filter.mpr ⟨hx,Nat.le_of_lt_succ (by exact_mod_cast f),
    Nat.le_of_lt_succ (by exact_mod_cast g)⟩

theorem band_width (A : Finset ℕ) (wp : 1 ≤ w) (n i : ℕ) :
    width (band A w n i) ≤ (2*(n:ℝ)+2)*w := by
  have p := zero_lt_one.trans_le wp
  apply width_le (by positivity)
  intro x hx y hy
  have a : (bin w x:ℝ) ≤ i+(n:ℝ) := by exact_mod_cast (mem_filter.mp hx).2.1
  have b : (i:ℝ) ≤ bin w y+(n:ℝ) := by exact_mod_cast (mem_filter.mp hy).2.2
  linarith only [mul_le_mul_of_nonneg_right a p.le,mul_le_mul_of_nonneg_right b p.le,
    (bin_bounds p x).2,(bin_bounds p y).1,wp]

theorem band_total (A : Finset ℕ) (w : ℝ) (n : ℕ) :
    (∑ i ∈ indices A w,((band A w n i).card:ℝ)) ≤ (2*(n:ℝ)+1)*A.card := by
  have b (x : ℕ) : ((indices A w).filter fun i => bin w x ≤ i+n ∧ i ≤ bin w x+n).card
      ≤ 2*n+1 := by
    have sub : (indices A w).filter (fun i => bin w x ≤ i+n ∧ i ≤ bin w x+n) ⊆
        Icc (bin w x-n) (bin w x+n) := by
      intro i hi
      obtain ⟨_,l,r⟩ := mem_filter.mp hi
      exact mem_Icc.mpr ⟨by omega,r⟩
    apply (card_le_card sub).trans
    rw [Nat.card_Icc]
    omega
  have all : (∑ i ∈ indices A w,(band A w n i).card) ≤ (2*n+1)*A.card := by
    simp only [band,card_filter]
    rw [sum_comm]
    apply le_trans (b:=∑ _ ∈ A,(2*n+1))
    · apply sum_le_sum
      intro x _
      simpa only [card_filter] using b x
    simp [mul_comm]
  exact_mod_cast all

theorem index_count (A : Finset ℕ) (wp : 0 < w) :
    ((indices A w).card:ℝ) ≤ width A / w + 2 := by
  have z := width_nn A
  apply (card_width _).trans
  apply width_le (by positivity)
  intro i hi j hj
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
  apply le_of_mul_le_mul_right _ wp
  rw [add_mul _ (width A / w+2),add_mul (width A/w),div_mul_cancel₀ _ wp.ne']
  linarith only [(bin_bounds wp x).1,(bin_bounds wp y).2,span hx hy]

/-! ## Separation and localization -/

def before (a : ℝ) (A B : Finset ℕ) : Prop := ∀ x ∈ A,∀ y ∈ B,(x:ℝ)+a ≤ y
def apart (a : ℝ) (A B : Finset ℕ) := before a A B ∨ before a B A

theorem apart.symm (h : apart a A B) : apart a B A := Or.symm h

theorem apart.restrict (h : apart a A B) (sa : U ⊆ A) (sb : V ⊆ B) : apart a U V := by
  rcases h with l|r
  · exact Or.inl fun _ x _ y => l _ (sa x) _ (sb y)
  exact Or.inr fun _ y _ x => r _ (sb y) _ (sa x)

/-- Separation of the two input sets forces the first coordinates
of a collision to be close at a quadratic scale. -/
def Bending (f : ℕ → G) (W : Finset ℕ) (K : ℝ) : Prop :=
  ∀ A ⊆ W,∀ B ⊆ W,∀ a : ℝ,0 < a → apart a A B →
    ∀ p ∈ pairs f B A B B A B,a*|(p.1.1.2:ℝ)-p.2.1.2| ≤ K*width B^2

theorem Bending.restrict (h : Bending f W K) (s : A ⊆ W) : Bending f A K :=
  fun _ a _ b => h _ (a.trans s) _ (b.trans s)

theorem bands_apart (wp : 1 ≤ w) (gap : 4*w+a ≤ b)
    (hx : x ∈ W) (hy : y ∈ W) (d : b ≤ |(x:ℝ)-y|) :
    apart a (band W w 0 (bin w x)) (band W w 0 (bin w y)) := by
  have narrow (z : ℕ) : width (band W w 0 (bin w z)) ≤ 2*w := by
    simpa using band_width W wp 0 (bin w z)
  have step (x y : ℕ) (hx : x ∈ W) (hy : y ∈ W) (d : b ≤ (y:ℝ)-x) :
      before a (band W w 0 (bin w x)) (band W w 0 (bin w y)) := by
    intro c hc e he
    linarith only [span hc (own hx w 0),span (own hy w 0) he,narrow x,narrow y,gap,d]
  rcases le_abs.mp d with p|p
  · exact Or.inr (step y x hy hx p)
  exact Or.inl (step x y hx hy (by linarith))

theorem localized (wp : 0 < w)
    (short : ∀ p ∈ pairs f B A B B A B,|(p.1.1.2:ℝ)-p.2.1.2| ≤ w) :
    mixed f A B ≤ ∑ i ∈ indices A w,mixed f (band A w 1 i) B := by
  let cells (i) := pairs f B (band A w 1 i) B B (band A w 1 i) B
  have cover : pairs f B A B B A B ⊆ (indices A w).biUnion cells := by
    intro p hp
    have q := short p hp
    obtain ⟨on,h⟩ := mem_filter.mp hp
    obtain ⟨l,r⟩ := mem_product.mp on
    obtain ⟨l,c⟩ := mem_product.mp l
    obtain ⟨r,g⟩ := mem_product.mp r
    obtain ⟨b,x⟩ := mem_product.mp l
    obtain ⟨e,y⟩ := mem_product.mp r
    exact mem_biUnion.mpr ⟨bin w p.2.1.2,mem_image_of_mem _ y,mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨b,neighbor wp x q⟩,c⟩,
        mem_product.mpr ⟨mem_product.mpr ⟨e,own y w 1⟩,g⟩⟩,h⟩⟩
  unfold mixed six cross
  rw [←Nat.cast_sum]
  exact Nat.cast_le.mpr ((card_le_card cover).trans card_biUnion_le)

theorem local_sum (wp : 0 < w) (up : 0 ≤ u) (mp : 0 ≤ M)
    (short : ∀ p ∈ pairs f B A B B A B,|(p.1.1.2:ℝ)-p.2.1.2| ≤ w)
    (est : ∀ i ∈ indices A w,u*mixed f (band A w 1 i) B ≤
      M*(band A w 1 i).card*(B.card:ℝ)^2) :
    u*mixed f A B ≤ 3*M*A.card*(B.card:ℝ)^2 := by
  apply (mul_le_mul_of_nonneg_left (localized wp short) up).trans
  rw [mul_sum]
  apply (sum_le_sum est).trans
  rw [←sum_mul,←mul_sum]
  have c : (∑ i ∈ indices A w,((band A w 1 i).card:ℝ)) ≤ 3*A.card := by
    simpa only [Nat.cast_one,show (2:ℝ)*1+1=3 by norm_num] using band_total A w 1
  apply le_trans (b:=(M*(3*A.card))*(B.card:ℝ)^2)
  · gcongr
  exact le_of_eq (by ring)

/-! ## Extremal density on subsets -/

def ratio (f : ℕ → G) (ρ : ℝ) (A : Finset ℕ) : ℝ :=
  sixthEnergy f A / ((A.card:ℝ)^3*width A^ρ)

structure Peak (f : ℕ → G) (W : Finset ℕ) (ρ M : ℝ) : Prop where
  rho : 0 < ρ
  live : W.Nonempty
  pos : 0 < M
  eq : sixthEnergy f W = M*(W.card:ℝ)^3
  best : ∀ A ⊆ W,ratio f ρ A ≤ ratio f ρ W

theorem choose_peak (f : ℕ → G) (rp : 0 < ρ) (ne : V.Nonempty) :
    ∃ W ⊆ V,∃ M : ℝ,Peak f W ρ M ∧ ratio f ρ V ≤ ratio f ρ W := by
  obtain ⟨W,hw,mx⟩ := V.powerset.exists_max_image (ratio f ρ)
    ⟨V,mem_powerset.mpr (Subset.refl V)⟩
  have le := mx V (mem_powerset.mpr (Subset.refl V))
  have good : W.Nonempty := by
    have pos : 0 < ratio f ρ V := div_pos (pure_pos f ne)
      (mul_pos (pow_pos (Nat.cast_pos.mpr (card_pos.mpr ne)) _)
        (Real.rpow_pos_of_pos (width_pos ne) _))
    by_contra bad
    simp only [ratio,not_nonempty_iff_eq_empty.mp bad,card_empty,Nat.cast_zero,
      zero_pow (by decide : 3 ≠ 0),zero_mul,div_zero] at le
    exact pos.not_ge le
  have cp : 0 < (W.card:ℝ)^3 := pow_pos (Nat.cast_pos.mpr (card_pos.mpr good)) _
  have sub := mem_powerset.mp hw
  refine ⟨W,sub,sixthEnergy f W/(W.card:ℝ)^3,⟨rp,good,div_pos (pure_pos f good) cp,
    (div_mul_cancel₀ _ cp.ne').symm,?_⟩,le⟩
  exact fun A a => mx _ (mem_powerset.mpr (a.trans sub))

theorem Peak.budget (p : Peak f W ρ M) (sub : A ⊆ W) :
    width W^ρ*sixthEnergy f A ≤ M*(A.card:ℝ)^3*width A^ρ := by
  by_cases ne : A.Nonempty
  · have h := p.best A sub
    rw [ratio,ratio,p.eq] at h
    have cp : 0 < (W.card:ℝ)^3 := pow_pos (Nat.cast_pos.mpr (card_pos.mpr p.live)) _
    have ap : 0 < (A.card:ℝ)^3 := pow_pos (Nat.cast_pos.mpr (card_pos.mpr ne)) _
    have wp := width_pos p.live
    have tp := width_pos ne
    rw [mul_comm M, mul_div_mul_left _ _ cp.ne',div_le_div_iff₀ (by positivity)
      (by positivity)] at h
    linarith only [h]
  have ha : A.card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp ne)
  have top := pure_le f A
  rw [ha,Nat.cast_zero,zero_pow (by decide : 6 ≠ 0)] at top
  rw [ha,Nat.cast_zero,zero_pow (by decide : 3 ≠ 0),mul_zero,zero_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (width_nn _) _) top

theorem Peak.scale (p : Peak f W ρ M) (sub : A ⊆ W) (rp : 0 ≤ r)
    (fit : r*width A ≤ width W) :
    r^ρ*sixthEnergy f A ≤ M*(A.card:ℝ)^3 := by
  have wp := Real.rpow_pos_of_pos (width_pos p.live) ρ
  apply le_of_mul_le_mul_right _ wp
  rw [mul_assoc,mul_comm (sixthEnergy f A)]
  apply (mul_le_mul_of_nonneg_left (p.budget sub) (Real.rpow_nonneg rp _)).trans
  rw [mul_left_comm,←Real.mul_rpow rp (width_nn _)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mul_nonneg rp (width_nn _))
    fit p.rho.le) (mul_nonneg p.pos.le (by positivity))

theorem Peak.base (p : Peak f W ρ M) (sub : A ⊆ W) :
    sixthEnergy f A ≤ M*(A.card:ℝ)^3 := by
  simpa using p.scale sub zero_le_one (by simpa using width_mono sub)

theorem Peak.mixed (p : Peak f W ρ M) (sa : A ⊆ W) (sb : B ⊆ W) :
    mixed f A B ≤ M*A.card*(B.card:ℝ)^2 := by
  have mp := p.pos
  have bp : 0 ≤ sixthEnergy f B := cross_nn ..
  have ap : 0 ≤ sixthEnergy f A := cross_nn ..
  apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity)
  apply (mixed_cube f A B).trans
  have a := p.base sa
  have b := p.base sb
  apply le_trans (b:=(M*(B.card:ℝ)^3)^2*(M*(A.card:ℝ)^3))
  · gcongr
  exact le_of_eq (by ring)

/-! ## The bilinear scale iteration -/

theorem bounded_step (kp : 0 ≤ K) (vp : 0 < v) (lp : 1 ≤ L) (rp : 1 ≤ r)
    (hp : 0 < H) (geom : 4*K*H ≤ L*v) (small : L*r*b ≤ H)
    (bp : 0 ≤ b) (hi : v*a ≤ K*b^2) :
    a ≤ H/(4*L*r^2) := by
  have p := zero_lt_one.trans_le lp
  have q := zero_lt_one.trans_le rp
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (mul_pos p vp)
  calc
    _ = 4*K*(L*r*b)^2+(v*a-K*b^2)*(4*L^2*r^2) := by ring
    _ ≤ 4*K*H^2+0*(4*L^2*r^2) := by
      have z := sub_nonpos.mpr hi
      exact add_le_add (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) small _) (by positivity))
        (mul_le_mul_of_nonneg_right z (by positivity))
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right geom hp.le]

theorem refinement (h : Bending f W K) (kp : 0 ≤ K) (vp : 0 < v)
    (lp : 1 ≤ L) (rp : 1 ≤ r) (geom : 4*K*width W ≤ L*v)
    (ne : W.Nonempty) (sa : A ⊆ W) (sb : B ⊆ W) (sep : apart v A B)
    (small : L*r*width B ≤ width W) :
    ∀ p ∈ pairs f B A B B A B,
      |(p.1.1.2:ℝ)-p.2.1.2| ≤ width W/(4*L*r^2) :=
  fun p hp => bounded_step kp vp lp rp (width_pos ne) geom small (width_nn _)
    (h A sa B sb v vp sep p hp)

theorem child_scale (A : Finset ℕ) (lp : 1 ≤ L) (rp : 1 ≤ r)
    (space : 4*L*r^2 ≤ H) (i : ℕ) :
    L*r^2*width (band A (H/(4*L*r^2)) 1 i) ≤ H := by
  have p := zero_lt_one.trans_le lp
  have q := zero_lt_one.trans_le rp
  have wp := (one_le_div (by positivity : 0 < 4*L*r^2)).mpr space
  apply (mul_le_mul_of_nonneg_left (band_width A wp 1 i) (by positivity : 0 ≤ L*r^2)).trans_eq
  push_cast
  field_simp
  ring

theorem one_gain (mp : 0 ≤ M)
    (local_bound : u^2*sixthEnergy f B ≤ M*(B.card:ℝ)^3)
    (previous : (u^2)^j*mixed f B A ≤ 9*M*B.card*(A.card:ℝ)^2) :
    u^(j+1)*mixed f A B ≤ 3*M*A.card*(B.card:ℝ)^2 := by
  have bp : 0 ≤ sixthEnergy f B := cross_nn ..
  have vp : 0 ≤ mixed f B A := cross_nn ..
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
  calc
    _ = (u^(j+1))^2*mixed f A B^2 := by rw [mul_pow]
    _ ≤ (u^(j+1))^2*(sixthEnergy f B*mixed f B A) :=
      mul_le_mul_of_nonneg_left (mixed_cs ..) (by positivity)
    _ = (u^2*sixthEnergy f B)*((u^2)^j*mixed f B A) := by rw [pow_succ];ring
    _ ≤ (M*(B.card:ℝ)^3)*(9*M*B.card*(A.card:ℝ)^2) := by gcongr
    _ = _ := by ring

theorem Peak.gain (p : Peak f W ρ M) (h : Bending f W K) (kp : 0 ≤ K)
    (vp : 0 < v) (lp : 1 ≤ L) (geom : 4*K*width W ≤ L*v) (j : ℕ)
    (rp : 1 ≤ r) (up : 0 ≤ u) (power : u^2=r^ρ) (space : 4*L*r^(2^j:ℕ) ≤ width W)
    (sa : A ⊆ W) (sb : B ⊆ W) (sep : apart v A B)
    (small : L*r*width B ≤ width W) :
    u^j*PlanarRestriction.mixed f A B ≤ 9*M*A.card*(B.card:ℝ)^2 := by
  have mp := p.pos
  have l := zero_lt_one.trans_le lp
  induction j generalizing r u A B with
  | zero =>
    rw [pow_zero,one_mul]
    apply (p.mixed sa sb).trans
    have non : 0 ≤ M*A.card*(B.card:ℝ)^2 := by positivity
    linarith only [non]
  | succ j ih =>
    have q := zero_lt_one.trans_le rp
    have ss : 4*L*r^2 ≤ width W := by
      apply le_trans _ space
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply pow_le_pow_right₀ rp
      rw [pow_succ]
      have := Nat.one_le_pow j 2 (by decide)
      omega
    let w := width W/(4*L*r^2)
    have wp : 1 ≤ w := (one_le_div (by positivity : 0 < 4*L*r^2)).mpr ss
    have short := refinement h kp vp lp rp geom p.live sa sb sep small
    rw [show (9:ℝ)*M=3*(3*M) by ring]
    apply local_sum (zero_lt_one.trans_le wp) (by positivity) (by positivity) short
    intro i _
    apply one_gain mp.le
    · rw [power]
      have non := width_nn B
      exact p.scale sb q.le ((le_mul_of_one_le_left (by positivity) lp).trans
        (by rwa [←mul_assoc]))
    apply ih (one_le_pow₀ rp) (sq_nonneg _) _ _ sb ((band_sub ..).trans sa)
      (sep.symm.restrict (Subset.refl _) (band_sub ..)) (child_scale A lp rp ss i)
    · rw [power,←Real.rpow_mul_natCast q.le,←Real.rpow_natCast_mul q.le,mul_comm ρ]
    rw [←pow_mul,←pow_succ']
    exact space

/-! ## Partition into near and far inputs -/

def closeCost (f : ℕ → G) (W : Finset ℕ) (w : ℝ) :=
  ∑ i ∈ indices W w,
    cross f (band W w 1 i) (band W w 1 i) (band W w 1 i) W W W

theorem Peak.close_piece (p : Peak f W ρ M) (aw : A ⊆ W)
    (lo : 144 ≤ r^ρ) (rp : 0 < r) (small : r*width A ≤ width W) :
    12*cross f A A A W W W ≤ M*(W.card:ℝ)^2*A.card := by
  have ap : 0 ≤ sixthEnergy f A := cross_nn ..
  have wp : 0 ≤ sixthEnergy f W := cross_nn ..
  have mp := p.pos
  have b : 144*sixthEnergy f A ≤ M*(A.card:ℝ)^3 :=
    (mul_le_mul_of_nonneg_right lo ap).trans (p.scale aw rp.le small)
  have sub : (A.card:ℝ) ≤ W.card := Nat.cast_le.mpr (card_le_card aw)
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
  calc
    _ = 144*cross f A A A W W W^2 := by ring
    _ ≤ 144*(sixthEnergy f A*sixthEnergy f W) := mul_le_mul_of_nonneg_left (cross_cs ..) (by norm_num)
    _ ≤ M*(A.card:ℝ)^3*(M*(W.card:ℝ)^3) := by
      rw [←mul_assoc,←p.eq]
      exact mul_le_mul_of_nonneg_right b wp
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_right sub
        (by positivity : 0 ≤ M^2*(A.card:ℝ)^2*(W.card:ℝ)^3)]

theorem Peak.close (p : Peak f W ρ M) (lo : 144 ≤ r^ρ) (rp : 0 < r) (wp : 1 ≤ w)
    (small : r*(4*w) ≤ width W) :
    4*closeCost f W w ≤ sixthEnergy f W := by
  have mp := p.pos
  have per (i) (_ : i ∈ indices W w) :
      12*cross f (band W w 1 i) (band W w 1 i) (band W w 1 i) W W W ≤
      M*(W.card:ℝ)^2*(band W w 1 i).card := by
    apply p.close_piece (band_sub ..) lo rp
    apply le_trans _ small
    apply mul_le_mul_of_nonneg_left _ rp.le
    simpa only [Nat.cast_one,show (2:ℝ)*1+2=4 by norm_num] using band_width W wp 1 i
  have tot := sum_le_sum per
  rw [←mul_sum,←mul_sum] at tot
  have b : (∑ i ∈ indices W w,((band W w 1 i).card:ℝ)) ≤ 3*W.card := by
    simpa only [Nat.cast_one,show (2:ℝ)*1+1=3 by norm_num] using band_total W w 1
  unfold closeCost
  rw [p.eq]
  linarith only [tot,mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ M*(W.card:ℝ)^2)]

def boxes (W : Finset ℕ) (v s : ℝ) :=
  ((indices W s) ×ˢ (indices W s)).filter fun t =>
    apart v (band W s 0 t.1) (band W s 0 t.2)

def far (f : ℕ → G) (W : Finset ℕ) (s : ℝ) (t : ℕ × ℕ) :=
  pairs f (band W s 0 t.1) W (band W s 0 t.2) W W W ∪
  pairs f W (band W s 0 t.1) (band W s 0 t.2) W W W

def near (f : ℕ → G) (W : Finset ℕ) (w : ℝ) (i : ℕ) :=
  pairs f (band W w 1 i) (band W w 1 i) (band W w 1 i) W W W

theorem split_cases (f : ℕ → G) (W : Finset ℕ)
    (wp : 0 < w) (sp : 1 ≤ s) (gap : 4*s+v ≤ w) :
    pairs f W W W W W W ⊆ (indices W w).biUnion (near f W w) ∪
      (boxes W v s).biUnion (far f W s) := by
  intro p hp
  obtain ⟨on,e⟩ := mem_filter.mp hp
  obtain ⟨l,r⟩ := mem_product.mp on
  obtain ⟨l,hz⟩ := mem_product.mp l
  obtain ⟨hx,hy⟩ := mem_product.mp l
  have cover {x : ℕ} (h : x ∈ W) (b : w ≤ |(x:ℝ)-p.1.2|) :
      (bin s x,bin s p.1.2) ∈ boxes W v s := mem_filter.mpr
    ⟨mem_product.mpr ⟨mem_image_of_mem _ h,mem_image_of_mem _ hz⟩,bands_apart sp gap h hz b⟩
  by_cases dx : w ≤ |(p.1.1.1:ℝ)-p.1.2|
  · exact mem_union_right _ (mem_biUnion.mpr ⟨_,cover hx dx,mem_union_left _ (mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨own hx s 0,hy⟩,own hz s 0⟩,r⟩,e⟩)⟩)
  by_cases dy : w ≤ |(p.1.1.2:ℝ)-p.1.2|
  · exact mem_union_right _ (mem_biUnion.mpr ⟨_,cover hy dy,mem_union_right _ (mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨hx,own hy s 0⟩,own hz s 0⟩,r⟩,e⟩)⟩)
  exact mem_union_left _ (mem_biUnion.mpr ⟨bin w p.1.2,mem_image_of_mem _ hz,mem_filter.mpr
    ⟨mem_product.mpr ⟨mem_product.mpr ⟨mem_product.mpr
      ⟨neighbor wp hx (le_of_not_ge dx),neighbor wp hy (le_of_not_ge dy)⟩,own hz w 1⟩,r⟩,e⟩⟩)

theorem split_cost (f : ℕ → G) (W : Finset ℕ)
    (wp : 0 < w) (sp : 1 ≤ s) (gap : 4*s+v ≤ w) :
    sixthEnergy f W ≤ closeCost f W w + ∑ t ∈ boxes W v s,((far f W s t).card:ℝ) := by
  have h := (card_le_card (split_cases f W wp sp gap)).trans
    ((card_union_le ..).trans (Nat.add_le_add card_biUnion_le card_biUnion_le))
  unfold sixthEnergy six closeCost cross
  rw [←Nat.cast_sum,←Nat.cast_sum,←Nat.cast_add]
  exact Nat.cast_le.mpr h

theorem Peak.far_box (p : Peak f W ρ M) (h : Bending f W K) (kp : 0 ≤ K)
    (vp : 0 < v) (lp : 1 ≤ L) (geom : 4*K*width W ≤ L*v) {t : ℕ × ℕ}
    (ht : t ∈ boxes W v s) (sp : 1 ≤ s) (small : L*2*(2*s) ≤ width W)
    (up : 0 ≤ u) (power : u^2=(2:ℝ)^ρ) (space : 4*L*2^(2^j:ℕ) ≤ width W)
    (ap : 0 ≤ a) (save : 9*a^4 ≤ u^j) :
    a*((far f W s t).card:ℝ) ≤ 2*sixthEnergy f W := by
  let A := band W s 0 t.1
  let B := band W s 0 t.2
  have aw : A ⊆ W := band_sub ..
  have bw : B ⊆ W := band_sub ..
  have lp' := zero_lt_one.trans_le lp
  have mp := p.pos
  have narrow : L*2*width A ≤ width W := by
    apply le_trans _ small
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa using band_width W sp 0 t.1
  have sep : apart v A B := (mem_filter.mp ht).2
  have g := p.gain h kp vp lp geom j (by norm_num : (1:ℝ) ≤ 2) up power space
    bw aw sep.symm narrow
  have rate : a^4*PlanarRestriction.mixed f B A ≤ sixthEnergy f W := by
    have bound : 9*M*B.card*(A.card:ℝ)^2 ≤ 9*M*W.card*(W.card:ℝ)^2 := by
      have ba := card_le_card aw
      have bb := card_le_card bw
      gcongr
    rw [p.eq]
    have c : 0 ≤ PlanarRestriction.mixed f B A := cross_nn ..
    linarith only [mul_le_mul_of_nonneg_right save c,g,bound]
  obtain ⟨x,y⟩ := exposed f A bw rate
  have sub : ((far f W s t).card:ℝ) ≤ cross f A W B W W W+cross f W A B W W W := by
    unfold cross
    rw [←Nat.cast_add]
    exact Nat.cast_le.mpr (card_union_le ..)
  linarith only [x,y,mul_le_mul_of_nonneg_left sub ap]

/-! ## Controlling the extremal interval -/

theorem boxes_bound (W : Finset ℕ) (v : ℝ) (sp : 0 < s) :
    ((boxes W v s).card:ℝ) ≤ (width W / s+2)^2 := by
  apply (Nat.cast_le (α:=ℝ) |>.mpr (card_filter_le ..)).trans
  rw [card_product,Nat.cast_mul,←sq]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (index_count W sp) _

theorem impossible (p : Peak f W ρ M) (wp : 1 ≤ w) (sp : 1 ≤ s)
    (gap : 4*s+v ≤ w) (narrow : 4*closeCost f W w ≤ sixthEnergy f W)
    (ap : 0 < a) (wide : 4*((boxes W v s).card:ℝ) ≤ a)
    (low : ∀ t ∈ boxes W v s,a*((far f W s t).card:ℝ) ≤ 2*sixthEnergy f W) : False := by
  have c := sum_le_sum low
  rw [←mul_sum,sum_const,nsmul_eq_mul] at c
  have top := split_cost f W (zero_lt_one.trans_le wp) sp gap
  have pp := pure_pos f p.live
  have half : 2*(∑ t ∈ boxes W v s,((far f W s t).card:ℝ)) ≤ sixthEnergy f W := by
    apply le_of_mul_le_mul_left _ ap
    linarith only [c,mul_le_mul_of_nonneg_right wide pp.le]
  linarith only [narrow,top,pp,half]

theorem Peak.space (p : Peak f W ρ M) (h : Bending f W K) (kp : 0 ≤ K)
    (vp : 0 < v) (lp : 1 ≤ L) (geom : 4*K*width W ≤ L*v)
    (wp : 1 ≤ w) (sp : 1 ≤ s) (gap : 4*s+v ≤ w)
    (small : L*2*(2*s) ≤ width W) (lo : 144 ≤ r^ρ) (rp : 0 < r)
    (fit : r*(4*w) ≤ width W) (up : 0 ≤ u) (power : u^2=(2:ℝ)^ρ)
    (ap : 0 < a) (wide : 4*(width W / s+2)^2 ≤ a) (save : 9*a^4 ≤ u^j) :
    width W < 4*L*2^(2^j:ℕ) := by
  by_contra! room
  apply impossible p wp sp gap (p.close lo rp wp fit) ap _ _
  · exact (mul_le_mul_of_nonneg_left (boxes_bound W v (zero_lt_one.trans_le sp))
      (by norm_num : (0:ℝ) ≤ 4)).trans wide
  exact fun _ ht => p.far_box h kp vp lp geom ht sp small up power room ap.le save

theorem Peak.bound (p : Peak f W ρ M) (h : Bending f W K) (kp : 0 ≤ K)
    (lp : 1 ≤ L) (rp : 1 ≤ r) (lo : 144 ≤ r^ρ)
    (broad : 8*r ≤ L) (geom : 32*K*r ≤ L)
    (up : 0 ≤ u) (power : u^2=(2:ℝ)^ρ)
    (save : 9*(4*(4*L+2)^2)^4 ≤ u^j) :
    width W ≤ 4*L*2^(2^j:ℕ) := by
  have l := zero_lt_one.trans_le lp
  have q := zero_lt_one.trans_le rp
  have pos := width_pos p.live
  by_cases small : width W ≤ 4*L
  · exact small.trans (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)))
  let w := width W/(4*r)
  let s := width W/(4*L)
  let v := width W/(8*r)
  have wp : 1 ≤ w := (one_le_div (by positivity : 0 < 4*r)).mpr (by linarith only [q,broad,small])
  have sp : 1 ≤ s := (one_le_div (by positivity : 0 < 4*L)).mpr (le_of_not_ge small)
  have vp : 0 < v := by unfold v;positivity
  have cmp : 4*K*width W ≤ L*v := by
    unfold v
    field_simp
    linarith only [geom]
  have gap : 4*s+v ≤ w := by
    unfold s v w
    field_simp
    linarith only [broad]
  have narrow : L*2*(2*s) ≤ width W := by
    unfold s
    field_simp
    norm_num
  have fit : r*(4*w) ≤ width W := by
    unfold w
    field_simp
    norm_num
  have price : 4*(width W / s+2)^2 ≤ 4*(4*L+2)^2 := by
    have e : width W / s = 4*L := by unfold s;field_simp
    rw [e]
  exact (p.space h kp vp lp cmp wp sp gap narrow lo q fit up power
    (by positivity) price save).le

theorem peak_limit (kp : 0 ≤ K) (p : 0 < ρ) :
    ∃ R : ℝ,0 < R ∧ ∀ (f : ℕ → G) (W : Finset ℕ) (M : ℝ),
      Peak f W ρ M → Bending f W K → width W ≤ R := by
  let r := (144:ℝ)^ρ⁻¹
  have rp : 1 ≤ r := Real.one_le_rpow (by norm_num) (by positivity)
  have lo : 144 ≤ r^ρ := (Real.rpow_inv_rpow (by norm_num : (0:ℝ) ≤ 144) p.ne').ge
  let L := 1+8*r+32*K*r
  have q := zero_lt_one.trans_le rp
  have lp : 1 ≤ L := by
    unfold L
    linarith only [q,show 0 ≤ 32*K*r by positivity]
  have l := zero_lt_one.trans_le lp
  let u := (2:ℝ)^(ρ/2)
  have up : 1 < u := Real.one_lt_rpow (by norm_num) (half_pos p)
  have power : u^2=(2:ℝ)^ρ := by
    unfold u
    rw [←Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  obtain ⟨j,save⟩ := pow_unbounded_of_one_lt (9*(4*(4*L+2)^2)^4) up
  refine ⟨4*L*2^(2^j:ℕ),by positivity,?_⟩
  intro f W M top h
  have broad : 8*r ≤ L := by unfold L;linarith only [show 0 ≤ 32*K*r by positivity]
  have geom : 32*K*r ≤ L := le_add_of_nonneg_left (by positivity)
  exact top.bound h kp lp rp lo broad geom (zero_lt_one.trans up).le power save.le

theorem Peak.ratio_le (p : Peak f W ρ M) (bound : width W ≤ R) :
    ratio f ρ W ≤ R^3 := by
  have cp : (1:ℝ) ≤ W.card := by exact_mod_cast (card_pos.mpr p.live)
  have le := card_width W
  have wp := cp.trans le
  have wr := Real.one_le_rpow wp p.rho.le
  have cw := le.trans bound
  have pos : (0:ℝ) < W.card := zero_lt_one.trans_le cp
  have wh := zero_lt_one.trans_le wr
  have rpos := pos.trans_le cw
  rw [ratio,div_le_iff₀ (by positivity)]
  apply (pure_le f W).trans
  calc
    _ = (W.card:ℝ)^3*((W.card:ℝ)^3*1) := by ring
    _ ≤ _ := by gcongr

/-! ## The finite restriction estimate -/

/-- A finite sixth moment estimate for a map satisfying the
quadratic separation condition. The constant is uniform in the map
and in the subset of the original input set. -/
theorem sixth (kp : 0 ≤ K) (p : 0 < ρ) :
    ∃ C : ℝ,0 < C ∧ ∀ (f : ℕ → G) (W : Finset ℕ),Bending f W K →
      ∀ A ⊆ W,sixthEnergy f A ≤ C*width A^ρ*(A.card:ℝ)^3 := by
  obtain ⟨R,rp,top⟩ := peak_limit (G:=G) kp p
  refine ⟨R^3,by positivity,?_⟩
  intro f W h A sub
  by_cases ne : A.Nonempty
  · obtain ⟨B,sb,M,best,hi⟩ := choose_peak f p ne
    have rate := hi.trans (best.ratio_le (top _ _ _ best (h.restrict (sb.trans sub))))
    have wp := width_pos ne
    have cp : (0:ℝ) < A.card := Nat.cast_pos.mpr (card_pos.mpr ne)
    rw [ratio,div_le_iff₀ (by positivity)] at rate
    exact rate.trans_eq (by ring)
  apply (pure_le f A).trans
  rw [card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp ne)]
  norm_num

/-! ## Tangent remainders and rounding -/

variable {F₀ g : ℕ → ℝ} {k : ℕ → ℤ}

/-- A two-sided quadratic estimate about each tangent, only on W. -/
def Curvature (F₀ g : ℕ → ℝ) (W : Finset ℕ) (K : ℝ) :=
  ∀ x ∈ W,∀ y ∈ W,
    ((x:ℝ)-y)^2 ≤ F₀ x-F₀ y-g y*((x:ℝ)-y) ∧
    F₀ x-F₀ y-g y*((x:ℝ)-y) ≤ K*((x:ℝ)-y)^2

def errorAt (F₀ g : ℕ → ℝ) (k : ℕ → ℤ) (b x : ℕ) : ℝ :=
  (k x:ℝ)-F₀ b-g b*((x:ℝ)-b)

def graph (k : ℕ → ℤ) (x : ℕ) : ℤ × ℤ := (x,k x)

theorem Curvature.slopes (h : Curvature F₀ g W K)
    (hx : x ∈ W) (hy : y ∈ W) (le : y ≤ x) :
    2*((x:ℝ)-y) ≤ g x-g y := by
  rcases le.eq_or_lt with e|p
  · rw [e];simp
  have d : 0 < (x:ℝ)-y := sub_pos.mpr (Nat.cast_lt.mpr p)
  apply le_of_mul_le_mul_right _ d
  linarith only [(h x hx y hy).1,(h y hy x hx).1]

theorem Curvature.rise (h : Curvature F₀ g W K)
    (hx : x ∈ W) (hy : y ∈ W) (hz : z ∈ W) (le : y ≤ x)
    (ap : 0 < a) (gap : (x:ℝ)+a ≤ z ∨ (z:ℝ)+a ≤ y) :
    2*a*((x:ℝ)-y) ≤ |F₀ x-F₀ y-g z*((x:ℝ)-y)| := by
  have d : 0 ≤ (x:ℝ)-y := sub_nonneg.mpr (Nat.cast_le.mpr le)
  rcases gap with l|r
  · have xz : x ≤ z := Nat.cast_le (α:=ℝ) |>.mp (by linarith)
    have b : 2*a ≤ g z-g x := by linarith only [h.slopes hz hx xz,l]
    apply le_trans _ (neg_le_abs _)
    linarith only [mul_le_mul_of_nonneg_right b d,(h y hy x hx).1,sq_nonneg ((y:ℝ)-x)]
  have zy : z ≤ y := Nat.cast_le (α:=ℝ) |>.mp (by linarith)
  have b : 2*a ≤ g y-g z := by linarith only [h.slopes hy hz zy,r]
  apply le_trans _ (le_abs_self _)
  linarith only [mul_le_mul_of_nonneg_right b d,(h x hx y hy).1,sq_nonneg ((x:ℝ)-y)]

def Rounds (k : ℕ → ℤ) (F₀ : ℕ → ℝ) (W : Finset ℕ) :=
  ∀ x ∈ W,|(k x:ℝ)-F₀ x| ≤ 1

theorem Curvature.local (h : Curvature F₀ g W K) (kp : 0 ≤ K)
    (rnd : Rounds k F₀ W) (sub : B ⊆ W) (hx : x ∈ B) (hy : y ∈ B) :
    |errorAt F₀ g k y x| ≤ K*width B^2+1 := by
  have e := abs_le.mp (rnd x (sub hx))
  have l := h x (sub hx) y (sub hy)
  have d : |(x:ℝ)-y| ≤ width B := abs_le.mpr ⟨by linarith only [span hy hx],
    by linarith only [span hx hy]⟩
  have s := pow_le_pow_left₀ (abs_nonneg _) d 2
  rw [sq_abs] at s
  have b := mul_le_mul_of_nonneg_left s kp
  unfold errorAt
  apply abs_le.mpr
  constructor
  · linarith only [l.1,e.1,sq_nonneg ((x:ℝ)-y),show 0 ≤ K*width B^2 by positivity]
  linarith only [l.2,e.2,b]

theorem Curvature.distant (h : Curvature F₀ g W K) (rnd : Rounds k F₀ W)
    (sa : A ⊆ W) (sb : B ⊆ W) (ap : 0 < a) (sep : apart a A B)
    (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ B) :
    2*a*|(x:ℝ)-y| ≤ |errorAt F₀ g k z x-errorAt F₀ g k z y|+2 := by
  have order {x y : ℕ} (hx : x ∈ A) (hy : y ∈ A) (le : y ≤ x) :
      2*a*|(x:ℝ)-y| ≤ |errorAt F₀ g k z x-errorAt F₀ g k z y|+2 := by
    have gap : (x:ℝ)+a ≤ z ∨ (z:ℝ)+a ≤ y :=
      sep.imp (fun l => l x hx z hz) (fun r => r z hz y hy)
    rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr le))]
    apply (h.rise (sa hx) (sa hy) (sb hz) le ap gap).trans
    obtain ⟨xlo,xhi⟩ := abs_le.mp (rnd x (sa hx))
    obtain ⟨ylo,yhi⟩ := abs_le.mp (rnd y (sa hy))
    unfold errorAt
    apply abs_le.mpr
    constructor
    · linarith only [xhi,ylo,neg_le_abs
        ((k x:ℝ)-F₀ z-g z*((x:ℝ)-z)-((k y:ℝ)-F₀ z-g z*((y:ℝ)-z)))]
    linarith only [xlo,yhi,le_abs_self
      ((k x:ℝ)-F₀ z-g z*((x:ℝ)-z)-((k y:ℝ)-F₀ z-g z*((y:ℝ)-z)))]
  rcases le_total y x with l|r
  · exact order hx hy l
  rw [abs_sub_comm,abs_sub_comm (errorAt ..)]
  exact order hy hx r

theorem balanced_errors (F₀ g : ℕ → ℝ) (z : ℕ) {p : Pair}
    (eq : tag (graph k) p.1=tag (graph k) p.2) :
    errorAt F₀ g k z p.1.1.2-errorAt F₀ g k z p.2.1.2 =
      errorAt F₀ g k z p.2.1.1-errorAt F₀ g k z p.1.1.1+
        (errorAt F₀ g k z p.1.2-errorAt F₀ g k z p.2.2) := by
  have a := congrArg Prod.fst eq
  have b := congrArg Prod.snd eq
  simp only [tag,graph,Prod.fst_add,Prod.fst_sub,Prod.snd_add,Prod.snd_sub] at a b
  have x := congrArg (fun t : ℤ => (t:ℝ)) a
  have y := congrArg (fun t : ℤ => (t:ℝ)) b
  push_cast at x y
  unfold errorAt
  linear_combination y-g z*x

theorem Curvature.bends (h : Curvature F₀ g W K) (kp : 0 ≤ K) (rnd : Rounds k F₀ W) :
    Bending (graph k) W (2*K+3) := by
  intro A sa B sb a ap sep p hp
  obtain ⟨on,eq⟩ := mem_filter.mp hp
  obtain ⟨l,r⟩ := mem_product.mp on
  obtain ⟨l,hy⟩ := mem_product.mp l
  obtain ⟨r,hy'⟩ := mem_product.mp r
  obtain ⟨hz,hx⟩ := mem_product.mp l
  obtain ⟨hz',hx'⟩ := mem_product.mp r
  have d := h.distant rnd sa sb ap sep hx hx' hz
  rw [balanced_errors F₀ g p.1.1.1 eq] at d
  have cost {x y : ℕ} (l : x ∈ B) (r : y ∈ B) :
      |errorAt F₀ g k p.1.1.1 x-errorAt F₀ g k p.1.1.1 y| ≤ 2*(K*width B^2+1) :=
    (abs_sub ..).trans (by
      rw [two_mul]
      exact add_le_add (h.local kp rnd sb l hz) (h.local kp rnd sb r hz))
  have e := (abs_add_le ..).trans (add_le_add (cost hz' hz) (cost hy hy'))
  have width_one : 1 ≤ width B :=
    le_trans (by exact_mod_cast (card_pos.mpr (show B.Nonempty from ⟨_,hz⟩))) (card_width B)
  linarith only [d,e,one_le_pow₀ (n:=2) width_one]

/-! ## Integer graphs and a family of perturbed parabolas -/

/-- Uniformity in the tangent slopes, the rounding function and the finite set. -/
theorem rounded (kp : 0 ≤ K) (p : 0 < ρ) :
    ∃ C : ℝ,0 < C ∧ ∀ (W : Finset ℕ) (F₀ g : ℕ → ℝ) (k : ℕ → ℤ),
    Curvature F₀ g W K → Rounds k F₀ W → ∀ A ⊆ W,
    sixthEnergy (graph k) A ≤ C*width A^ρ*(A.card:ℝ)^3 := by
  obtain ⟨C,cp,go⟩ := sixth (G:=ℤ × ℤ) (show 0 ≤ 2*K+3 by positivity) p
  exact ⟨C,cp,fun W _ _ k h rnd => go (graph k) W (h.bends kp rnd)⟩

def cubic (u : ℝ) (x : ℕ) := (x:ℝ)^2+u*(x:ℝ)^3
def slope (u : ℝ) (x : ℕ) := 2*(x:ℝ)+3*u*(x:ℝ)^2
def label (u : ℝ) (x : ℕ) := ⌊cubic u x⌋

theorem round_label (u : ℝ) (W : Finset ℕ) : Rounds (label u) (cubic u) W := by
  intro x _
  unfold label
  apply abs_le.mpr
  exact ⟨by linarith only [Int.lt_floor_add_one (cubic u x)],
    by linarith only [Int.floor_le (cubic u x)]⟩

theorem cubic_curved (up : 0 ≤ u) (top : ∀ x ∈ W,u*x ≤ 1) :
    Curvature (cubic u) (slope u) W 4 := by
  intro x hx y hy
  have e : cubic u x-cubic u y-slope u y*((x:ℝ)-y) =
      (1+u*x+2*u*y)*((x:ℝ)-y)^2 := by unfold cubic slope;ring
  rw [e]
  constructor
  · exact le_mul_of_one_le_left (sq_nonneg _) (by
      linarith only [show 0 ≤ u*(x:ℝ) by positivity,show 0 ≤ u*(y:ℝ) by positivity])
  exact mul_le_mul_of_nonneg_right (by linarith only [top x hx,top y hy]) (sq_nonneg _)

/-- Uniformity in the cubic coefficient up to the scale of the input set. -/
theorem cubic_six (p : 0 < ρ) :
    ∃ C : ℝ,0 < C ∧ ∀ (A : Finset ℕ) (u : ℝ),0 ≤ u → (∀ x ∈ A,u*x ≤ 1) →
      sixthEnergy (graph (label u)) A ≤ C*width A^ρ*(A.card:ℝ)^3 := by
  obtain ⟨C,cp,go⟩ := rounded (by norm_num : (0:ℝ) ≤ 4) p
  exact ⟨C,cp,fun A u up top => go A _ _ _ (cubic_curved up top) (round_label u A)
    A (Subset.refl A)⟩

end GoldbachCircleToolkit.PlanarRestriction
