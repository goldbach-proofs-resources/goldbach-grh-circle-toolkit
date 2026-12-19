import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conditional Shannon entropy from counts of distinct projected pairs

For a finite set X, let u, g be two observations that jointly identify a
point. On each subset Y count the distinct ordered pairs (u x, u y)
that have witnesses x, y in Y with g x = g y. Assume this count is at
most C times the product of the support sizes of k observations fᵢ on Y.

For a uniform draw from X and any further observation s, we prove
  log |X| + H(s,u) − H(s,g) − H(s)
    ≤ ∑ᵢ [H(s,fᵢ) − H(s)] + log C + k (log R + 2 log M)
whenever R > 0, M is a positive integer and |X| < R^M.
The proof groups marginal multiplicities into geometric intervals.
All logarithms are natural. Observations have arbitrary codomains.

Original Lean formalization by catouse with OpenAI Codex, Apache-2.0.
-/

open Finset

noncomputable section
namespace GoldbachCircleToolkit.ProjectionEntropy

open scoped Classical
open Real (log)
variable {α β γ κ ι ξ ω : Type*} {X Y Z : Finset α} {x y : α} {K C R : ℝ} {M : ℕ}

section

def fibre (X : Finset α) (f : α → β) (b : β) := X.filter fun x => f x = b

def mass (X : Finset α) (f : α → β) (x : α) : ℝ := (fibre X f (f x)).card

def load (X : Finset α) (f : α → β) : ℝ := ∑ x ∈ X,log (mass X f x)

def join (f : α → β) (g : α → γ) (x : α) := (f x,g x)

@[simp] theorem in_fibre {f : α → β} {b : β} : x ∈ fibre X f b ↔ x ∈ X ∧ f x=b :=
  mem_filter

theorem sub (X : Finset α) (f : α → β) (b : β) : fibre X f b ⊆ X :=
  filter_subset ..

theorem pos (f : α → β) (hx : x ∈ X) : 0 < mass X f x := by
  exact Nat.cast_pos.mpr (card_pos.mpr ⟨x,in_fibre.mpr ⟨hx,rfl⟩⟩)

theorem fixed (X : Finset α) {f : α → β} (h : f x=f y) :
    mass X f x=mass X f y := by rw [mass,mass,h]

theorem grows (h : X ⊆ Y) (f : α → β) (x : α) : mass X f x ≤ mass Y f x :=
  Nat.cast_le.mpr (card_le_card (filter_subset_filter _ h))

theorem partition (X : Finset α) (f : α → β) (w : α → ℝ) :
    ∑ b ∈ X.image f,∑ x ∈ fibre X f b,w x = ∑ x ∈ X,w x :=
  sum_fiberwise_of_maps_to (fun _ h => mem_image_of_mem _ h) w

theorem count (X : Finset α) (f : α → β) :
    ∑ b ∈ X.image f,((fibre X f b).card:ℝ) = X.card := by
  simpa only [sum_const,nsmul_eq_mul,mul_one] using partition X f (fun _ => 1)

theorem condition {f : α → β} {b : β} (hx : x ∈ fibre X f b) (g : α → γ) :
    mass (fibre X f b) g x=mass X (join f g) x := by
  have h : fibre (fibre X f b) g (g x)=fibre X (join f g) (join f g x) := by
    ext y
    simp only [in_fibre,join,Prod.mk.injEq,(in_fibre.mp hx).2,and_assoc]
  exact congrArg (fun Z => (Z.card:ℝ)) h

theorem split (X : Finset α) (f : α → β) (g : α → γ) :
    ∑ b ∈ X.image f,load (fibre X f b) g = load X (join f g) := by
  unfold load
  rw [←partition X f]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ h => congrArg _ (condition h g)

theorem self (X : Finset α) (f : α → β) :
    ∑ b ∈ X.image f,((fibre X f b).card:ℝ)*log (fibre X f b).card = load X f := by
  unfold load
  rw [←partition X f]
  refine sum_congr rfl fun b _ => ?_
  rw [←nsmul_eq_mul,←sum_const]
  refine sum_congr rfl fun x h => ?_
  rw [mass,(in_fibre.mp h).2]

end

section

theorem mean (w : α → ℝ) (positive : ∀ x ∈ X,0 < w x) (kp : 0 < K)
    (h : ∑ x ∈ X,w x ≤ X.card*K) :
    ∑ x ∈ X,log (w x) ≤ (X.card:ℝ)*log K := by
  have l := sum_le_sum (s:=X) (fun x hx => Real.log_le_sub_one_of_pos
    (div_pos (positive x hx) kp))
  have e : ∑ x ∈ X,log (w x/K)=∑ x ∈ X,log (w x)-X.card*log K := by
    rw [←nsmul_eq_mul,←sum_const,←sum_sub_distrib]
    exact sum_congr rfl fun x hx => Real.log_div (positive x hx).ne' kp.ne'
  rw [e,sum_sub_distrib,←sum_div,sum_const,nsmul_eq_mul,mul_one] at l
  exact sub_nonpos.mp (l.trans (sub_nonpos.mpr ((div_le_iff₀ kp).mpr h)))

theorem average (f g : α → ℝ) (fp : ∀ x ∈ X,0 < f x) (gp : ∀ x ∈ X,0 < g x)
    (kp : 0 < K) (h : ∑ x ∈ X,f x/g x ≤ X.card*K) :
    ∑ x ∈ X,log (f x) - ∑ x ∈ X,log (g x) ≤ (X.card:ℝ)*log K := by
  apply le_trans _ (mean _ (fun x hx => div_pos (fp x hx) (gp x hx)) kp h)
  rw [←sum_sub_distrib]
  exact le_of_eq (sum_congr rfl fun x hx => (Real.log_div (fp x hx).ne' (gp x hx).ne').symm)

theorem normalized (X : Finset α) (f : α → β) (w : β → ℝ) :
    ∑ x ∈ X,w (f x)/mass X f x = ∑ b ∈ X.image f,w b := by
  symm
  apply sum_image'
  intro x hx
  change w (f x)=∑ y ∈ fibre X f (f x),w (f y)/mass X f y
  calc
    _ = ∑ _y ∈ fibre X f (f x),w (f x)/mass X f x := by
      rw [sum_const,nsmul_eq_mul]
      change _=mass X f x*_
      exact (mul_div_cancel₀ _ (pos f hx).ne').symm
    _ = _ := sum_congr rfl fun y hy => by rw [fixed X (in_fibre.mp hy).2,(in_fibre.mp hy).2]

theorem loss (f : α → β) (g : α → γ) (kp : 0 < K)
    (h : ∀ b ∈ X.image f,((fibre X f b).image g).card ≤ K) :
    load X f-load X (join f g) ≤ X.card*log K := by
  apply average _ _ (fun _ hx => pos f hx) (fun _ hx => pos (join f g) hx) kp
  rw [←partition X f,←count X f,sum_mul]
  refine sum_le_sum fun b hb => ?_
  let D := fibre X f b
  have e : ∑ x ∈ D,mass X f x/mass X (join f g) x =
      ∑ x ∈ D,(fun _ : γ => (D.card:ℝ)) (g x)/mass D g x := by
    refine sum_congr rfl fun x hx => ?_
    rw [condition hx g,mass,(in_fibre.mp hx).2]
  rw [e,normalized D g (fun _ : γ => (D.card:ℝ)),sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (h b hb) (by positivity)

end

section

theorem unconditioned (X : Finset α) (f : α → β) (g : α → γ) :
    load X f+load X g ≤ load X (join f g)+X.card*log X.card := by
  rcases X.eq_empty_or_nonempty with e|ne
  · simp [e,load]
  let w (q : β × γ) := ((fibre X f q.1).card:ℝ)*(fibre X g q.2).card
  have bound : ∑ x ∈ X,mass X f x*mass X g x/mass X (join f g) x ≤
      (X.card:ℝ)*X.card := by
    apply le_trans (le_of_eq (normalized X (join f g) w))
    let _ : DecidableEq (β × γ) := fun a b => Classical.propDecidable (a=b)
    have inc : X.image (join f g) ⊆ X.image f ×ˢ X.image g := by
      rintro _ h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact mem_product.mpr ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hx⟩
    apply (sum_le_sum_of_subset_of_nonneg (f:=w) inc (fun _ _ _ => by unfold w;positivity)).trans_eq
    rw [sum_product]
    simp only [w,←mul_sum,count,←sum_mul]
  have t := average _ _ (fun x hx => mul_pos (pos f hx) (pos g hx))
    (fun _ hx => pos (join f g) hx) (Nat.cast_pos.mpr (card_pos.mpr ne)) bound
  rw [←sub_le_iff_le_add',load,load,←sum_add_distrib]
  have l : (∑ x ∈ X,(log (mass X f x)+log (mass X g x))) =
      ∑ x ∈ X,log (mass X f x*mass X g x) :=
    sum_congr rfl fun x hx => (Real.log_mul (pos f hx).ne' (pos g hx).ne').symm
  rw [l]
  exact t

theorem shannon (X : Finset α) (s : α → κ) (f : α → β) (g : α → γ) :
    load X (join s f)+load X (join s g) ≤
    load X (join s (join f g))+load X s := by
  have h := sum_le_sum (s:=X.image s) fun b _ => unconditioned (fibre X s b) f g
  rw [sum_add_distrib,sum_add_distrib,split,split,split,self] at h
  exact h

theorem same {f : α → β} {g : α → γ}
    (h : ∀ x ∈ X,∀ y ∈ X,f x=f y ↔ g x=g y) : load X f=load X g := by
  refine sum_congr rfl fun x hx => ?_
  have e : fibre X f (f x)=fibre X g (g x) := by
    apply filter_congr
    exact fun y hy => h y hy x hx
  rw [mass,mass,e]

end

section

/-- Distinct ordered pairs of signatures seen in a common fibre. -/
def pairs (X : Finset α) (u : α → β) (g : α → γ) :=
  ((X ×ˢ X).filter fun p => g p.1=g p.2).image fun p => (u p.1,u p.2)

theorem pair_mem {u : α → β} {g : α → γ} {p : β × β} :
    p ∈ pairs X u g ↔ ∃ x ∈ X,∃ y ∈ X,g x=g y ∧ (u x,u y)=p := by
  constructor
  · intro h
    obtain ⟨⟨x,y⟩,m,e⟩ := mem_image.mp h
    obtain ⟨a,r⟩ := mem_filter.mp m
    exact ⟨x,(mem_product.mp a).1,y,(mem_product.mp a).2,r,e⟩
  rintro ⟨x,hx,y,hy,r,rfl⟩
  exact mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,r⟩,rfl⟩

theorem ratio {u : α → β} {g : α → γ} (inj : Set.InjOn (join u g) ↑X) :
    ∑ x ∈ X,mass X g x/mass X u x ≤ ((pairs X u g).card:ℝ) := by
  let W := pairs X u g
  let d (b : β) : ℝ := (fibre W Prod.fst b).card
  have bound (x) (hx : x ∈ X) : mass X g x ≤ d (u x) := by
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun y => (u x,u y))
    · intro y hy
      obtain ⟨m,e⟩ := in_fibre.mp hy
      exact in_fibre.mpr ⟨pair_mem.mpr ⟨x,hx,y,m,e.symm,rfl⟩,rfl⟩
    intro y hy z hz e
    obtain ⟨a,c⟩ := in_fibre.mp hy
    obtain ⟨b,r⟩ := in_fibre.mp hz
    exact inj a b (Prod.ext (Prod.mk.inj e).2 (c.trans r.symm))
  have cover : X.image u ⊆ W.image Prod.fst := by
    intro b hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
    exact mem_image.mpr ⟨(u x,u x),pair_mem.mpr ⟨x,hx,x,hx,rfl,rfl⟩,rfl⟩
  calc
    _ ≤ ∑ x ∈ X,d (u x)/mass X u x :=
      sum_le_sum fun x hx => div_le_div_of_nonneg_right (bound x hx) (pos u hx).le
    _ = ∑ b ∈ X.image u,d b := normalized X u d
    _ ≤ ∑ b ∈ W.image Prod.fst,d b :=
      sum_le_sum_of_subset_of_nonneg cover fun _ _ _ => Nat.cast_nonneg _
    _ = _ := count W Prod.fst

end

section

theorem single (f : α → β) (inc : Y ⊆ X) (rp : 0 ≤ R)
    (h : ∀ y ∈ Y,mass X f x ≤ R*mass X f y) :
    mass X f x*((Y.image f).card:ℝ) ≤ R*X.card := by
  have w (b) (hb : b ∈ Y.image f) : mass X f x ≤ R*(fibre X f b).card := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    exact h y hy
  have j : Y.image f ⊆ X.image f := image_mono f inc
  have k := sum_le_sum w
  rw [sum_const,nsmul_eq_mul,mul_comm,←mul_sum] at k
  apply k.trans
  apply mul_le_mul_of_nonneg_left _ rp
  exact (sum_le_sum_of_subset_of_nonneg j
    (f:=fun b => ((fibre X f b).card:ℝ)) (fun _ _ _ => Nat.cast_nonneg _)).trans_eq (count X f)

variable [Fintype ι] {u : α → β} {g : α → γ} {f : ι → α → κ}

def volume (Y : Finset α) (f : ι → α → κ) := ∏ i,((Y.image (f i)).card:ℝ)
def product (X : Finset α) (f : ι → α → κ) (x : α) := ∏ i,mass X (f i) x

theorem box (ne : Y.Nonempty) (inc : Y ⊆ X) (rp : 0 ≤ R)
    (inj : Set.InjOn (join u g) ↑Y)
    (bound : ((pairs Y u g).card:ℝ) ≤ C*volume Y f)
    (comparable : ∀ i,∀ x ∈ Y,∀ y ∈ Y,mass X (f i) x ≤ R*mass X (f i) y) :
    ∑ x ∈ Y,mass Y g x*product X f x/mass X u x ≤ C*(R*X.card)^Fintype.card ι := by
  have vp : 0 < volume Y f :=
    prod_pos fun i _ => Nat.cast_pos.mpr (card_pos.mpr (ne.image (f i)))
  have size (x) (hx : x ∈ Y) : product X f x*volume Y f ≤ (R*X.card)^Fintype.card ι := by
    unfold product volume
    rw [←prod_mul_distrib]
    apply le_trans _ (le_of_eq (by rw [prod_const,card_univ] :
      ∏ _i : ι,R*X.card = (R*X.card)^Fintype.card ι))
    exact Finset.prod_le_prod₀ (fun i _ => mul_nonneg (pos (f i) (inc hx)).le (Nat.cast_nonneg (Y.image (f i)).card))
      (fun i _ => single (f i) inc rp (comparable i x hx))
  let D := (R*X.card)^Fintype.card ι
  apply le_of_mul_le_mul_right _ vp
  rw [sum_mul]
  calc
    _ ≤ ∑ x ∈ Y,mass Y g x/mass Y u x*D := by
      refine sum_le_sum fun x hx => ?_
      rw [mul_div_right_comm]
      calc
        _ = mass Y g x/mass X u x*(product X f x*volume Y f) := by ring
        _ ≤ _ := mul_le_mul (div_le_div_of_nonneg_left (pos g hx).le
          (pos u hx) (grows inc u x)) (size x hx)
          (mul_nonneg (prod_pos fun i _ => pos (f i) (inc hx)).le vp.le)
          (div_pos (pos g hx) (pos u hx)).le
    _ ≤ _ := by
      rw [←sum_mul]
      exact (mul_le_mul_of_nonneg_right ((ratio inj).trans bound)
        (by unfold D;positivity : 0 ≤ D)).trans_eq (by unfold D;ring)

end

section
variable [Fintype ι] {u : α → β} {g : α → γ} {f : ι → α → κ} {b : α → ξ}

structure Capacity (X : Finset α) (u : α → β) (g : α → γ) (f : ι → α → κ) (C : ℝ) : Prop where
  separate : Set.InjOn (join u g) ↑X
  bound : ∀ Y ⊆ X,((pairs Y u g).card:ℝ) ≤ C*volume Y f

theorem Capacity.mono (h : Capacity X u g f C) (inc : Y ⊆ X) : Capacity Y u g f C :=
  ⟨h.separate.mono inc,fun Z hz => h.bound Z (hz.trans inc)⟩

structure Colours (X : Finset α) (f : ι → α → κ) (b : α → ξ) (R K : ℝ) : Prop where
  size : ((X.image b).card:ℝ) ≤ K
  stable : ∀ i,∀ x ∈ X,∀ y ∈ X,b x=b y → mass X (f i) x ≤ R*mass X (f i) y

theorem sum_boxes (h : Capacity X u g f C) (c : Colours X f b R K) (cp : 0 ≤ C)
    (rp : 0 ≤ R) :
    ∑ x ∈ X,mass X (join b g) x*product X f x/mass X u x ≤
      K*(C*(R*X.card)^Fintype.card ι) := by
  rw [←partition X b]
  apply le_trans _ (mul_le_mul_of_nonneg_right c.size (by positivity :
    0 ≤ C*(R*X.card)^Fintype.card ι))
  rw [←nsmul_eq_mul,←sum_const]
  refine sum_le_sum fun t ht => ?_
  have ne : (fibre X b t).Nonempty := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    exact ⟨x,in_fibre.mpr ⟨hx,rfl⟩⟩
  have j := sub X b t
  have compare (i) (x) (hx : x ∈ fibre X b t) (y) (hy : y ∈ fibre X b t) :
      mass X (f i) x ≤ R*mass X (f i) y :=
    c.stable i x (j hx) y (j hy) ((in_fibre.mp hx).2.trans (in_fibre.mp hy).2.symm)
  apply le_trans _ (box ne j rp (h.mono j).separate (h.bound _ j) compare)
  exact le_of_eq (sum_congr rfl fun _ hx => by rw [condition hx g])

theorem tags (g : α → γ) (kp : 0 < K) (h : ((X.image b).card:ℝ) ≤ K) :
    load X g-load X (join b g) ≤ X.card*log K := by
  rw [same (f:=join b g) (g:=join g b) (X:=X) (by
    intro x _ y _
    simp only [join,Prod.mk.injEq,and_comm])]
  refine loss _ _ kp fun t _ => ?_
  have inc : (fibre X g t).image b ⊆ X.image b := image_mono b (sub ..)
  exact (Nat.cast_le.mpr (card_le_card inc)).trans h

end

section
variable [Fintype ι] {u : α → β} {g : α → γ} {f : ι → α → κ} {b : α → ξ}

theorem log_product (X : Finset α) (g : α → γ) (f : ι → α → κ) :
    ∑ x ∈ X,log (mass X g x*product X f x)=load X g+∑ i,load X (f i) := by
  unfold load
  rw [sum_comm (s:=univ) (t:=X),←sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  have pp : 0 < product X f x := prod_pos fun i _ => pos (f i) hx
  rw [Real.log_mul (pos g hx).ne' pp.ne',product,
    Real.log_prod (fun i _ => (pos (f i) hx).ne')]

theorem transfer (h : Capacity X u g f C) (c : Colours X f b R K)
    (cp : 0 < C) (rp : 0 < R) (kp : 0 < K) :
    load X g+∑ i,load X (f i) ≤ load X u+((Fintype.card ι:ℝ)-1)*(X.card*log X.card)+
      X.card*(log C+2*log K+Fintype.card ι*log R) := by
  rcases X.eq_empty_or_nonempty with e|ne
  · simp [e,load]
  have xp : 0 < (X.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ne)
  let W := K*(C*(R*X.card)^Fintype.card ι)/X.card
  have wp : 0 < W := by unfold W;positivity
  have k := sum_boxes h c cp.le rp.le
  have p (x) (hx : x ∈ X) : 0 < mass X (join b g) x*product X f x :=
    mul_pos (pos _ hx) (prod_pos fun i _ => pos (f i) hx)
  have v := average _ _ p (fun _ hx => pos u hx) wp
    (k.trans_eq (by unfold W;field_simp))
  rw [log_product] at v
  change load X (join b g)+(∑ i,load X (f i))-load X u ≤ _ at v
  have t : log W=log K+(log C+(Fintype.card ι:ℝ)*(log R+log X.card))-log X.card := by
    unfold W
    rw [Real.log_div (by positivity) xp.ne',Real.log_mul kp.ne' (by positivity),
      Real.log_mul cp.ne' (by positivity),Real.log_pow,Real.log_mul rp.ne' xp.ne']
  rw [t] at v
  linarith only [v,tags g kp c.size]

end

section
variable [Fintype ι] {u : α → β} {g : α → γ} {f : ι → α → κ} {b : α → ξ}

theorem colour_exists (f : ι → α → κ) (mp : 0 < M)
    (rp : 0 < R) (small : (X.card:ℝ) < R^M) :
    ∃ b : α → ι → Fin M,Colours X f b R ((M:ℝ)^Fintype.card ι) := by
  have intervals (x : α) (i : ι) : ∃ t : Fin M,x ∈ X →
      R^t.val ≤ mass X (f i) x ∧ mass X (f i) x ≤ R*R^t.val := by
    by_cases hx : x ∈ X
    · have h : mass X (f i) x < R^M :=
        lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card (sub ..))) small
      have a : ∃ n : ℕ,mass X (f i) x < R^n := ⟨M,h⟩
      have n := Nat.find_min' a h
      have e := Nat.find_spec a
      have z : 0 < Nat.find a := by
        by_contra! t
        rw [Nat.eq_zero_of_le_zero t,pow_zero] at e
        exact e.not_ge (Nat.one_le_cast.mpr (Nat.cast_pos.mp (pos (f i) hx)))
      refine ⟨⟨Nat.find a-1,by omega⟩,fun _ => ⟨?_,?_⟩⟩
      · exact le_of_not_gt (Nat.find_min a (show Nat.find a-1 < Nat.find a by omega))
      change mass X (f i) x ≤ R*R^(Nat.find a-1)
      rw [←pow_succ',Nat.sub_add_cancel z]
      exact e.le
    exact ⟨⟨0,mp⟩,fun h => False.elim (hx h)⟩
  choose b good using intervals
  refine ⟨b,?_,?_⟩
  · have t := card_le_univ (@image _ _ (fun a b => Classical.propDecidable (a=b)) b X)
    rw [Fintype.card_fun,Fintype.card_fin] at t
    exact_mod_cast t
  intro i x hx y hy eq
  have q := (good x i hx).2
  rw [congrFun eq i] at q
  exact q.trans (mul_le_mul_of_nonneg_left (good y i hy).1 rp.le)

def overhead (k M : ℕ) (R C : ℝ) : ℝ := log C+k*(log R+2*log M)

theorem scaled (h : Capacity X u g f C) (cp : 0 < C) (mp : 0 < M)
    (rp : 0 < R) (small : (X.card:ℝ) < R^M) :
    load X g+∑ i,load X (f i) ≤ load X u+((Fintype.card ι:ℝ)-1)*(X.card*log X.card)+
      X.card*overhead (Fintype.card ι) M R C := by
  obtain ⟨z,good⟩ := colour_exists f mp rp small
  apply (transfer h good cp rp (by positivity)).trans_eq
  rw [Real.log_pow,overhead]
  ring

end

section
variable [Fintype ι] {u : α → β} {g : α → γ} {f : ι → α → κ} {b : α → ξ}

theorem conditional (h : Capacity X u g f C) (s : α → ω) (cp : 0 < C) (mp : 0 < M)
    (rp : 0 < R) (small : (X.card:ℝ) < R^M) :
    load X (join s g)+∑ i,load X (join s (f i)) ≤
      load X (join s u)+((Fintype.card ι:ℝ)-1)*load X s+
      X.card*overhead (Fintype.card ι) M R C := by
  have e := sum_le_sum (s:=X.image s) fun z _ =>
    scaled (h.mono (sub X s z)) cp mp rp
      ((Nat.cast_le.mpr (card_le_card (sub X s z))).trans_lt small)
  simp only [sum_add_distrib,←mul_sum,←sum_mul,count,split,self] at e
  rw [sum_comm (s:=X.image s) (t:=univ)] at e
  simpa only [split] using e

/-- Shannon entropy for a uniform draw from X, in natural logarithms. -/
def entropy (X : Finset α) (u : α → β) : ℝ := log X.card-load X u/X.card

theorem collision_entropy (h : Capacity X u g f C) (s : α → ω) (ne : X.Nonempty)
    (cp : 0 < C) (mp : 0 < M) (rp : 0 < R) (small : (X.card:ℝ) < R^M) :
    log X.card+entropy X (join s u)-entropy X (join s g)-entropy X s ≤
    (∑ i,(entropy X (join s (f i))-entropy X s))+overhead (Fintype.card ι) M R C := by
  have xp : 0 < (X.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ne)
  have e := conditional h s cp mp rp small
  simp only [entropy,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,←sum_div]
  apply le_of_mul_le_mul_left _ xp
  field_simp
  linarith only [e]

end

section

variable {f : α → β} {g : α → γ}

theorem ker (h : ∀ x ∈ X,∀ y ∈ X,f x=f y ↔ g x=g y) :
    entropy X f = entropy X g := by rw [entropy,entropy,same h]

theorem submodular (X : Finset α) (s : α → κ) (f : α → β) (g : α → γ) :
    entropy X s+entropy X (join s (join f g)) ≤
    entropy X (join s f)+entropy X (join s g) := by
  have e := div_le_div_of_nonneg_right (shannon X s f g) (Nat.cast_nonneg X.card (α:=ℝ))
  rw [add_div,add_div] at e
  unfold entropy
  linarith only [e]

theorem range_bound (ne : X.Nonempty) (h : ((X.image f).card:ℝ) ≤ K) :
    entropy X f ≤ log K := by
  have xp : 0 < (X.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ne)
  have kp := lt_of_lt_of_le (Nat.cast_pos.mpr (card_pos.mpr (ne.image f))) h
  have a : ∑ x ∈ X,(X.card:ℝ)/mass X f x ≤ X.card*K := by
    rw [normalized X f (fun _ => (X.card:ℝ)),sum_const,nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left h xp.le
  have t := average (fun _ => (X.card:ℝ)) (mass X f) (fun _ _ => xp)
    (fun _ hx => pos f hx) kp a
  rw [sum_const,nsmul_eq_mul] at t
  unfold entropy load
  apply le_of_mul_le_mul_left _ xp
  rw [mul_sub,mul_div_cancel₀ _ xp.ne']
  exact t

theorem upper (ne : X.Nonempty) (kp : 0 < K) (h : ∀ x ∈ X,K ≤ mass X f x) :
    log K+entropy X f ≤ log X.card := by
  have e := sum_le_sum (s:=X) fun x hx => Real.log_le_log kp (h x hx)
  rw [sum_const,nsmul_eq_mul,mul_comm] at e
  have d : log K ≤ load X f/X.card :=
    (le_div_iff₀ (Nat.cast_pos.mpr (card_pos.mpr ne))).mpr e
  unfold entropy
  linarith only [d]

theorem lower (ne : X.Nonempty) (h : ∀ x ∈ X,mass X f x ≤ K) :
    log X.card ≤ entropy X f+log K := by
  have e := sum_le_sum (s:=X) fun x hx => Real.log_le_log (pos f hx) (h x hx)
  rw [sum_const,nsmul_eq_mul,mul_comm] at e
  have d : load X f/X.card ≤ log K :=
    (div_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr ne))).mpr e
  unfold entropy
  linarith only [d]

end

end GoldbachCircleToolkit.ProjectionEntropy
