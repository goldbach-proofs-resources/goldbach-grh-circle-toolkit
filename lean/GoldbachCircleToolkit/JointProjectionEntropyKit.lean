import GoldbachCircleToolkit.ProjectionEntropyKit

/-!
# Conditional projection entropy for repeated observations

For a uniform sample X, let u, g, fᵢ be observations and let wᵢ ≥ 0.
Suppose every nonempty subset Y has at most

  exp(C) ∏ᵢ |fᵢ(Y)| ^ wᵢ

distinct pairs (u x,u y) with x,y in Y and g x = g y. Then for any
observation s, positive R and positive integer M with |X| < R^M,

  H(g,u | s) + H(u | s) − H(g | s)
    ≤ ∑ᵢ wᵢ H(fᵢ | s) + C + 2 k log M + (∑ᵢ wᵢ) log R,

where k counts the observations fᵢ. Joint fibres of (g,u) may have
arbitrary multiplicity. The theorem `LogPairs.entropy_bound` uses the
logarithmic form of the hypothesis. The specialization
`joint_collision_entropy` gives unit weights directly from counts.

Original Lean formalization by catouse with OpenAI Codex, Apache-2.0.
-/

open Finset

noncomputable section
namespace GoldbachCircleToolkit.ProjectionEntropy

open scoped Classical
open Real (log)
variable {α β γ κ ι ξ ω : Type*} {X Y Z : Finset α} {x y : α} {K C R : ℝ} {M : ℕ}

/-- Number of distinct signatures in the fibre containing the sample. -/
def width (X : Finset α) (u : α → β) (g : α → γ) (x : α) : ℝ :=
  ((fibre X g (g x)).image u).card

theorem width_pos (u : α → β) (g : α → γ) (h : x ∈ X) : 0 < width X u g x :=
  Nat.cast_pos.mpr (card_pos.mpr ((show (fibre X g (g x)).Nonempty from
    ⟨x,in_fibre.mpr ⟨h,rfl⟩⟩).image u))

theorem width_at {b : α → ξ} {t : ξ} (hx : x ∈ fibre X b t) (u : α → β) (g : α → γ) :
    width (fibre X b t) u g x=width X u (join b g) x := by
  have h : fibre (fibre X b t) g (g x)=fibre X (join b g) (join b g x) := by
    ext y
    simp only [in_fibre,join,Prod.mk.injEq,(in_fibre.mp hx).2,and_assoc]
  rw [width,width,h]

/-- Refine `ProjectionEntropy.loss` by charging each fibre its actual width. -/
theorem width_loss (X : Finset α) (u : α → β) (g : α → γ) :
    load X g-load X (join g u) ≤ ∑ x ∈ X,log (width X u g x) := by
  rw [←self X g,←split X g u,←sum_sub_distrib,←partition X g]
  refine sum_le_sum fun t ht => ?_
  let D := fibre X g t
  have ne : D.Nonempty := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    exact ⟨x,in_fibre.mpr ⟨hx,rfl⟩⟩
  have dp : 0 < (D.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ne)
  have e := mul_le_mul_of_nonneg_left (range_bound (f:=u) ne (le_refl _)) dp.le
  rw [entropy,mul_sub,mul_div_cancel₀ _ dp.ne'] at e
  refine e.trans_eq ?_
  rw [←nsmul_eq_mul,←sum_const]
  exact sum_congr rfl fun x hx => by rw [width,(in_fibre.mp hx).2]

/-- Extend `ProjectionEntropy.ratio` to repeated joint observations by
counting distinct signatures in each fibre. -/
theorem width_ratio (X : Finset α) (u : α → β) (g : α → γ) :
    ∑ x ∈ X,width X u g x/mass X u x ≤ ((pairs X u g).card:ℝ) := by
  let W := pairs X u g
  let d (b : β) : ℝ := (fibre W Prod.fst b).card
  have bound (x) (hx : x ∈ X) : width X u g x ≤ d (u x) := by
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun b => (u x,b))
    · intro b hb
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
      obtain ⟨m,e⟩ := in_fibre.mp hy
      exact in_fibre.mpr ⟨pair_mem.mpr ⟨x,hx,y,m,e.symm,rfl⟩,rfl⟩
    exact fun _ _ _ _ e => (Prod.mk.inj e).2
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

variable [Fintype ι] {u : α → β} {g : α → γ} {f : ι → α → κ}

variable {b : α → ξ} {w : ι → ℝ}

/-- One direction of fibre containment suffices for the inequality
corresponding to `ProjectionEntropy.same`. -/
theorem load_mono {v : α → β} {w : α → γ} (h : ∀ x ∈ X,∀ y ∈ X,v x=v y → w x=w y) :
    load X v ≤ load X w := by
  refine sum_le_sum fun x hx => Real.log_le_log (pos v hx) (Nat.cast_le.mpr
    (card_le_card ?_))
  exact fun y hy => in_fibre.mpr ⟨(in_fibre.mp hy).1,
    h y (in_fibre.mp hy).1 x hx (in_fibre.mp hy).2⟩

/-- Logarithmic pair bounds can assign separate exponents to the
observations. The constant C is already in logarithmic units. -/
structure LogPairs (X : Finset α) (u : α → β) (g : α → γ) (f : ι → α → κ)
    (w : ι → ℝ) (C : ℝ) : Prop where
  nonneg : ∀ i,0 ≤ w i
  bound : ∀ Y ⊆ X,Y.Nonempty →
    log (pairs Y u g).card ≤ C+∑ i,w i*log (Y.image (f i)).card

theorem LogPairs.mono (h : LogPairs X u g f w C) (inc : Y ⊆ X) : LogPairs Y u g f w C :=
  ⟨h.nonneg,fun Z hz => h.bound Z (hz.trans inc)⟩

theorem log_pair_bound (u : α → β) (g : α → γ) (ne : X.Nonempty) :
    load X g-load X (join g u)-load X u ≤
      X.card*(log (pairs X u g).card-log X.card) := by
  have xp : 0 < (X.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ne)
  have pp : 0 < ((pairs X u g).card:ℝ) := by
    obtain ⟨x,hx⟩ := ne
    exact Nat.cast_pos.mpr (card_pos.mpr
      ⟨(u x,u x),pair_mem.mpr ⟨x,hx,x,hx,rfl,rfl⟩⟩)
  have v := average _ _ (fun _ hx => width_pos u g hx) (fun _ hx => pos u hx)
    (div_pos pp xp) ((width_ratio X u g).trans_eq (by field_simp))
  rw [Real.log_div pp.ne' xp.ne'] at v
  change _ - load X u ≤ _ at v
  linarith only [v,width_loss X u g]

theorem bucket_single {ρ : α → κ} (inc : Y ⊆ X) (rp : 0 < R)
    (ne : Y.Nonempty)
    (flat : ∀ x ∈ Y,∀ y ∈ Y,mass X ρ x ≤ R*mass X ρ y) :
    (Y.card:ℝ)*log (Y.image ρ).card+(∑ x ∈ Y,log (mass X ρ x)) ≤
      Y.card*(log R+log X.card) := by
  have vp : 0 < ((Y.image ρ).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr (ne.image _))
  have xp : 0 < (X.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr (ne.mono inc))
  rw [←nsmul_eq_mul,←sum_const,←sum_add_distrib,←nsmul_eq_mul,←sum_const]
  refine sum_le_sum fun x hx => ?_
  rw [add_comm,←Real.log_mul (pos ρ (inc hx)).ne' vp.ne',←Real.log_mul rp.ne' xp.ne']
  exact Real.log_le_log (mul_pos (pos _ (inc hx)) vp) (single ρ inc rp.le (flat x hx))

theorem LogPairs.one_bucket (h : LogPairs X u g f w C) (c : Colours X f b R K)
    (rp : 0 < R) (t : ξ) (ht : t ∈ X.image b) :
    let Y := fibre X b t
    load Y g-load Y (join g u)-load Y u+
      (∑ i,w i*(∑ x ∈ Y,log (mass X (f i) x)))+Y.card*log Y.card ≤
      Y.card*(C+(∑ i,w i)*(log R+log X.card)) := by
  intro Y
  have inc : Y ⊆ X := sub ..
  have ne : Y.Nonempty := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    exact ⟨x,in_fibre.mpr ⟨hx,rfl⟩⟩
  have a := (log_pair_bound u g ne).trans (mul_le_mul_of_nonneg_left
    (sub_le_sub (h.bound Y inc ne) (le_refl (log Y.card))) (Nat.cast_nonneg _))
  have step (i : ι) (_ : i ∈ (univ : Finset ι)) :
      (Y.card:ℝ)*(w i*log (Y.image (f i)).card)+w i*(∑ x ∈ Y,log (mass X (f i) x)) ≤
        Y.card*(w i*(log R+log X.card)) := by
    have flat (x) (hx : x ∈ Y) (y) (hy : y ∈ Y) :=
      c.stable i x (inc hx) y (inc hy) ((in_fibre.mp hx).2.trans (in_fibre.mp hy).2.symm)
    have v := mul_le_mul_of_nonneg_left (bucket_single inc rp ne flat) (h.nonneg i)
    linarith only [v]
  have v := sum_le_sum step
  rw [sum_add_distrib,←mul_sum,←mul_sum,←sum_mul] at v
  linarith only [a,v]

theorem LogPairs.all_buckets (h : LogPairs X u g f w C) (c : Colours X f b R K)
    (rp : 0 < R) :
    load X (join b g)-load X (join b (join g u))-load X (join b u)+
      (∑ i,w i*load X (f i))+load X b ≤
      X.card*(C+(∑ i,w i)*(log R+log X.card)) := by
  have e := sum_le_sum (s:=X.image b) (h.one_bucket c rp)
  simp only [sum_add_distrib,sum_sub_distrib,split,self,←sum_mul,count] at e
  rw [sum_comm (s:=X.image b) (t:=univ)] at e
  simpa only [←mul_sum,partition,load] using e

def logFee (w : ι → ℝ) (M : ℕ) (R C : ℝ) :=
  C+2*Fintype.card ι*log M+(∑ i,w i)*log R

theorem LogPairs.scaled (h : LogPairs X u g f w C) (mp : 0 < M)
    (rp : 0 < R) (small : (X.card:ℝ) < R^M) :
    load X g+∑ i,w i*load X (f i) ≤
      load X (join g u)+load X u+((∑ i,w i)-1)*(X.card*log X.card)+
        X.card*logFee w M R C := by
  rcases X.eq_empty_or_nonempty with e|ne
  · simp [e,load]
  obtain ⟨b,c⟩ := colour_exists f mp rp small
  have a := h.all_buckets c rp
  have kp : 0 < (M:ℝ)^Fintype.card ι := by positivity
  have t := tags g kp c.size
  have l := range_bound (f:=b) ne c.size
  have xp : 0 < (X.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ne)
  rw [entropy] at l
  have p := mul_le_mul_of_nonneg_left l xp.le
  rw [mul_sub,mul_div_cancel₀ _ xp.ne'] at p
  have d : load X (join b (join g u)) ≤ load X (join g u) :=
    load_mono fun _ _ _ _ e => (Prod.mk.inj e).2
  have e : load X (join b u) ≤ load X u :=
    load_mono fun _ _ _ _ e => (Prod.mk.inj e).2
  rw [Real.log_pow] at t p
  unfold logFee
  linarith only [a,t,p,d,e]

/-- Weighted form of `ProjectionEntropy.conditional` retaining the
load of the joint observation when samples can coincide. -/
theorem LogPairs.conditional (h : LogPairs X u g f w C) (s : α → ω) (mp : 0 < M)
    (rp : 0 < R) (small : (X.card:ℝ) < R^M) :
    load X (join s g)+∑ i,w i*load X (join s (f i)) ≤
      load X (join s (join g u))+load X (join s u)+((∑ i,w i)-1)*load X s+
      X.card*logFee w M R C := by
  have e := sum_le_sum (s:=X.image s) fun z _ =>
    (h.mono (sub X s z)).scaled mp rp
      ((Nat.cast_le.mpr (card_le_card (sub X s z))).trans_lt small)
  simp only [sum_add_distrib,←mul_sum,←sum_mul,count,split,self] at e
  rw [sum_comm (s:=X.image s) (t:=univ)] at e
  simpa only [←mul_sum,split] using e

/-- A separate real exponent for each coordinate. The same formula
extends `ProjectionEntropy.collision_entropy` to joint observations
with arbitrary multiplicities. -/
theorem LogPairs.entropy_bound (h : LogPairs X u g f w C) (s : α → ω)
    (ne : X.Nonempty) (mp : 0 < M) (rp : 0 < R) (small : (X.card:ℝ) < R^M) :
    entropy X (join s (join g u))+entropy X (join s u)-entropy X (join s g)-entropy X s ≤
    (∑ i,w i*(entropy X (join s (f i))-entropy X s))+logFee w M R C := by
  have xp : 0 < (X.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ne)
  have e := h.conditional s mp rp small
  simp only [entropy,mul_sub,sum_sub_distrib,←sum_mul,←mul_div_assoc,←sum_div]
  apply le_of_mul_le_mul_left _ xp
  field_simp
  linarith only [e]

/-- For joint observations separating the sample, generalize
`ProjectionEntropy.collision_entropy` to arbitrary nonnegative real
weights and a logarithmic pair bound. -/
theorem LogPairs.separated (h : LogPairs X u g f w C) (s : α → ω)
    (inj : Set.InjOn (join u g) ↑X)
    (ne : X.Nonempty) (mp : 0 < M) (rp : 0 < R) (small : (X.card:ℝ) < R^M) :
    log X.card+entropy X (join s u)-entropy X (join s g)-entropy X s ≤
    (∑ i,w i*(entropy X (join s (f i))-entropy X s))+logFee w M R C := by
  have e := h.entropy_bound s ne mp rp small
  have eq (x : α) (hx : x ∈ X) :
      fibre X (join s (join g u)) (join s (join g u) x) = {x} := by
    ext y
    rw [in_fibre,mem_singleton]
    constructor
    · rintro ⟨hy,ey⟩
      simp only [join,Prod.mk.injEq] at ey
      exact inj hy hx (Prod.ext ey.2.2 ey.2.1)
    rintro rfl
    exact ⟨hx,rfl⟩
  have z : load X (join s (join g u)) = 0 := by
    refine sum_eq_zero fun x hx => ?_
    simp [mass,eq x hx]
  have top : entropy X (join s (join g u)) = log X.card := by simp [entropy,z]
  rwa [top] at e

structure PairBound (X : Finset α) (u : α → β) (g : α → γ) (f : ι → α → κ) (C : ℝ) : Prop where
  bound : ∀ Y ⊆ X,((pairs Y u g).card:ℝ) ≤ C*volume Y f

theorem PairBound.logarithmic (h : PairBound X u g f C) (cp : 0 < C) :
    LogPairs X u g f (fun _ => 1) (log C) := by
  refine ⟨fun _ => zero_le_one,?_⟩
  intro Y sub ne
  have pp : 0 < ((pairs Y u g).card:ℝ) := by
    obtain ⟨x,hx⟩ := ne
    exact Nat.cast_pos.mpr (card_pos.mpr ⟨_,pair_mem.mpr ⟨x,hx,x,hx,rfl,rfl⟩⟩)
  have b := Real.log_le_log pp (h.bound Y sub)
  have p (i) (_ : i ∈ (univ : Finset ι)) : 0 < ((Y.image (f i)).card:ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr (ne.image _))
  rw [volume,Real.log_mul cp.ne' (prod_pos p).ne',Real.log_prod (fun i hi => (p i hi).ne')] at b
  simpa only [one_mul] using b

/-- Extend `ProjectionEntropy.collision_entropy` at unit weights by
replacing injectivity with the entropy of the joint observation.
The input bound counts distinct pairs even when samples repeat. -/
theorem joint_collision_entropy (h : PairBound X u g f C) (s : α → ω) (ne : X.Nonempty)
    (cp : 0 < C) (mp : 0 < M) (rp : 0 < R) (small : (X.card:ℝ) < R^M) :
    entropy X (join s (join g u))+entropy X (join s u)-entropy X (join s g)-entropy X s ≤
    (∑ i,(entropy X (join s (f i))-entropy X s))+overhead (Fintype.card ι) M R C := by
  have h' := (h.logarithmic cp).entropy_bound s ne mp rp small
  simp only [one_mul,logFee,sum_const,card_univ,nsmul_eq_mul,mul_one] at h'
  unfold overhead
  linarith only [h']

end GoldbachCircleToolkit.ProjectionEntropy
