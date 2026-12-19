import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card

/-!
# Crossing counts with vertex-dependent sampling

Arcs whose endpoints lie in X × Y obey a strict order on each
outgoing fan. Different fans may touch, and an interior vertex
can have the same height as an arc passing through its abscissa.
A reversal means two strict comparisons with opposite signs.

The bound uses the first vertex between each pair of consecutive
outgoing arcs. Each vertex can be charged at most twice. Independent
vertex sampling then prices an obstruction by a product over its
distinct endpoints.

Original formalization by catouse with OpenAI Codex, Apache-2.0.
-/

open Finset

noncomputable section
namespace GoldbachCircleToolkit.WeightedCrossing

open scoped Classical
variable {ι X Y R : Type*} [LinearOrder X] [LinearOrder Y] [LinearOrder R]

/-- An arc is specified by its endpoints, its height at each
abscissa and a rank for its order to the right of the source. -/
structure Chart (ι X Y R : Type*) where
  src : ι → X × Y
  dst : ι → X × Y
  ht : ι → X → Y
  rank : ι → R

variable {d : Chart ι X Y R} {E F : Finset ι} {V : Finset (X × Y)}
  {a b c e : ι} {p q : ι × ι} {v w : X × Y} {x y : X}

def Chart.span (d : Chart ι X Y R) (a : ι) (x : X) :=
  (d.src a).1 ≤ x ∧ x ≤ (d.dst a).1

def Chart.below (d : Chart ι X Y R) (a b : ι) (x : X) :=
  d.span a x ∧ d.span b x ∧ d.ht a x < d.ht b x

def Chart.reverse (d : Chart ι X Y R) (a b : ι) :=
  ∃ x y,d.below a b x ∧ d.below b a y

def Chart.regular (d : Chart ι X Y R) (a : ι) :=
  (d.src a).1 < (d.dst a).1 ∧ d.ht a (d.src a).1=(d.src a).2 ∧
    d.ht a (d.dst a).1=(d.dst a).2

structure Drawn (d : Chart ι X Y R) (V : Finset (X × Y)) (E : Finset ι) : Prop where
  ends : ∀ a ∈ E,d.src a ∈ V ∧ d.dst a ∈ V
  regular : ∀ a ∈ E,d.regular a
  distinct : ∀ a ∈ E,∀ b ∈ E,d.src a=d.src b → d.rank a=d.rank b → a=b
  ordered : ∀ a ∈ E,∀ b ∈ E,d.src a=d.src b → d.rank a < d.rank b →
    ∀ x,(d.src a).1 < x → x ≤ (d.dst a).1 → x ≤ (d.dst b).1 → d.ht a x < d.ht b x

theorem Drawn.restrict (h : Drawn d V E) (sub : F ⊆ E) : Drawn d V F :=
  ⟨fun _ ha => h.ends _ (sub ha),fun _ ha => h.regular _ (sub ha),
    fun _ ha _ hb => h.distinct _ (sub ha) _ (sub hb),
    fun _ ha _ hb => h.ordered _ (sub ha) _ (sub hb)⟩

/-- A consecutive pair in the fan of arcs starting at one vertex. -/
structure Gap (d : Chart ι X Y R) (E : Finset ι) (p : ι × ι) : Prop where
  low : p.1 ∈ E
  high : p.2 ∈ E
  start : d.src p.1=d.src p.2
  lt : d.rank p.1 < d.rank p.2
  next : ∀ c ∈ E,d.src p.1=d.src c → d.rank p.1 < d.rank c → d.rank p.2 ≤ d.rank c

def gaps (d : Chart ι X Y R) (E : Finset ι) := (E ×ˢ E).filter (Gap d E)

omit [LinearOrder X] [LinearOrder Y] in
theorem gap_mem : p ∈ gaps d E ↔ Gap d E p :=
  ⟨fun h => (mem_filter.mp h).2,fun h =>
    mem_filter.mpr ⟨mem_product.mpr ⟨h.low,h.high⟩,h⟩⟩

omit [LinearOrder X] [LinearOrder Y] in
theorem has_gap (ha : a ∈ E) (hb : b ∈ E) (eq : d.src a=d.src b) (lt : d.rank a < d.rank b) :
    a ∈ (gaps d E).image Prod.fst := by
  let S := E.filter fun c => d.src a=d.src c ∧ d.rank a < d.rank c
  obtain ⟨e,he,lowest⟩ := exists_min_image S d.rank ⟨b,mem_filter.mpr ⟨hb,eq,lt⟩⟩
  obtain ⟨mem,start,up⟩ := mem_filter.mp he
  exact mem_image.mpr ⟨(a,e),gap_mem.mpr ⟨ha,mem,start,up,
    fun c hc sc lc => lowest c (mem_filter.mpr ⟨hc,sc,lc⟩)⟩,rfl⟩

theorem fan_bound (h : Drawn d V E) : E.card ≤ V.card+(gaps d E).card := by
  let S := (gaps d E).image Prod.fst
  have inc : S ⊆ E := image_subset_iff.mpr fun _ hp => (gap_mem.mp hp).low
  have top : (E \ S).card ≤ V.card := by
    apply card_le_card_of_injOn d.src (fun _ ha => (h.ends _ (mem_sdiff.mp ha).1).1)
    intro a ha b hb eq
    obtain ⟨ma,noa⟩ := mem_sdiff.mp ha
    obtain ⟨mb,nob⟩ := mem_sdiff.mp hb
    rcases lt_trichotomy (d.rank a) (d.rank b) with lt|id|gt
    · exact (noa (has_gap ma mb eq lt)).elim
    · exact h.distinct a ma b mb eq id
    exact (nob (has_gap mb ma eq.symm gt)).elim
  exact (card_sdiff_add_card_eq_card inc).symm.trans_le (Nat.add_le_add top card_image_le)

structure Inside (d : Chart ι X Y R) (p : ι × ι) (v : X × Y) : Prop where
  right : (d.src p.1).1 < v.1
  left : v.1 ≤ (d.dst p.1).1
  stop : v.1 ≤ (d.dst p.2).1
  floor : d.ht p.1 v.1 ≤ v.2
  ceil : v.2 ≤ d.ht p.2 v.1

structure First (d : Chart ι X Y R) (V : Finset (X × Y)) (p : ι × ι) (v : X × Y)
    : Prop extends Inside d p v where
  mem : v ∈ V
  early : ∀ w ∈ V,Inside d p w → v.1 ≤ w.1

theorem Gap.exists_inside (g : Gap d E p) (h : Drawn d V E) :
    ∃ v ∈ V,Inside d p v := by
  obtain ⟨a,_,l⟩ := h.regular _ g.low
  obtain ⟨b,_,r⟩ := h.regular _ g.high
  rw [←g.start] at b
  have le := h.ordered _ g.low _ g.high g.start g.lt
  rcases le_total (d.dst p.1).1 (d.dst p.2).1 with small|small
  · exact ⟨_,(h.ends _ g.low).2,a,le_rfl,small,l.le,l.symm.le.trans (le _ a le_rfl small).le⟩
  exact ⟨_,(h.ends _ g.high).2,b,small,le_rfl,(le _ b small le_rfl).le.trans r.le,r.symm.le⟩

theorem Gap.exists_first (g : Gap d E p) (h : Drawn d V E) :
    ∃ v,First d V p v := by
  obtain ⟨w,hw,hit⟩ := g.exists_inside h
  obtain ⟨v,hv,early⟩ := exists_min_image (V.filter (Inside d p)) Prod.fst
    ⟨w,mem_filter.mpr ⟨hw,hit⟩⟩
  obtain ⟨mem,ok⟩ := mem_filter.mp hv
  exact ⟨v,ok,mem,fun w hw inw => early w (mem_filter.mpr ⟨hw,inw⟩)⟩

def Chart.place (d : Chart ι X Y R) (p : ι × ι) (v : X × Y) : Fin 2 :=
  if d.ht p.1 v.1 = v.2 then 0 else 1

theorem across (h : Drawn d V E) (ip : Inside d p v)
    (hq : Gap d E q) (iq : Inside d q v) (same : d.place p v=d.place q v) :
    d.ht p.1 v.1 < d.ht q.2 v.1 := by
  have le := ip.floor.trans iq.ceil
  refine lt_of_le_of_ne le ?_
  intro eq
  have a : d.ht p.1 v.1=v.2 := le_antisymm ip.floor (iq.ceil.trans_eq eq.symm)
  have b : d.ht q.2 v.1=v.2 := eq.symm.trans a
  have lt := h.ordered _ hq.low _ hq.high hq.start hq.lt _ iq.right iq.left iq.stop
  have no := ne_of_lt (lt.trans_eq b)
  rw [Chart.place,Chart.place,ite_eq_left a,ite_eq_right no] at same
  exact (by decide : (0:Fin 2) ≠ 1) same

def Quiet (d : Chart ι X Y R) (E : Finset ι) := ∀ a ∈ E,∀ b ∈ E,¬d.reverse a b

omit [LinearOrder R] in
theorem Quiet.transfer (s : Quiet d E) (ha : a ∈ E) (hb : b ∈ E)
    (less : d.below a b x) (ay : d.span a y) (by' : d.span b y) :
    d.ht a y ≤ d.ht b y :=
  le_of_not_gt fun lt => s _ ha _ hb ⟨x,y,less,by',ay,lt⟩

theorem Inside.spans (i : Inside d p v) (g : Gap d E p) :
    d.span p.1 v.1 ∧ d.span p.2 v.1 :=
  ⟨⟨i.right.le,i.left⟩,⟨by rw [←g.start];exact i.right.le,i.stop⟩⟩

theorem first_source (h : Drawn d V E) (s : Quiet d E)
    (hp : Gap d E p) (ip : First d V p v)
    (hq : Gap d E q) (iq : First d V q v) (same : d.place p v=d.place q v)
    (start : (d.src p.1).1 ≤ (d.src q.1).1) : d.src p.1=d.src q.1 := by
  let w := d.src q.1
  have low : d.span p.1 w.1 := ⟨start,iq.right.le.trans ip.left⟩
  have high : d.span p.2 w.1 := ⟨by rw [←hp.start];exact start,iq.right.le.trans ip.stop⟩
  have ql : d.span q.1 w.1 := ⟨le_rfl,(h.regular _ hq.low).1.le⟩
  have qu : d.span q.2 w.1 := by
    unfold w
    rw [hq.start]
    exact ⟨le_rfl,(h.regular _ hq.high).1.le⟩
  obtain ⟨a,b⟩ := ip.spans hp
  obtain ⟨c,e⟩ := iq.spans hq
  have lo : d.ht p.1 w.1 ≤ w.2 :=
    (s.transfer hp.low hq.high ⟨a,e,across h ip.toInside hq iq.toInside same⟩ low qu).trans_eq
      (by unfold w;rw [hq.start];exact (h.regular _ hq.high).2.1)
  have hi : w.2 ≤ d.ht p.2 w.1 :=
    (h.regular _ hq.low).2.1.symm.le.trans
      (s.transfer hq.low hp.high ⟨c,b,across h iq.toInside hp ip.toInside same.symm⟩ ql high)
  rcases start.eq_or_lt with eq|lt
  · have a' : d.ht p.1 w.1=(d.src p.1).2 :=
      by unfold w;rw [←eq];exact (h.regular _ hp.low).2.1
    have b' : d.ht p.2 w.1=(d.src p.1).2 :=
      by unfold w;rw [←eq,hp.start];exact (h.regular _ hp.high).2.1
    exact Prod.ext eq (le_antisymm (a'.symm.le.trans lo) (hi.trans b'.le))
  have back := ip.early w (h.ends _ hq.low).1 ⟨lt,low.2,high.2,lo,hi⟩
  exact (not_le.mpr iq.right back).elim

theorem lower_rank (h : Drawn d V E) (hp : Gap d E p) (ip : Inside d p v)
    (hq : Gap d E q) (iq : Inside d q v) (same : d.place p v=d.place q v)
    (start : d.src p.1=d.src q.1) : d.rank p.1 ≤ d.rank q.1 := by
  by_contra! lt
  have bound := hq.next _ hp.low start.symm lt
  have sep := across h ip hq iq same
  have atStart := hq.start.symm.trans start.symm
  rcases bound.eq_or_lt with eq|gt
  · have id := h.distinct _ hq.high _ hp.low atStart eq
    exact (ne_of_lt sep) (by rw [id])
  have right : (d.src q.2).1 < v.1 := by rw [←hq.start];exact iq.right
  exact (not_lt.mpr sep.le) (h.ordered _ hq.high _ hp.low atStart gt _ right iq.stop ip.left)

theorem decode_gap (h : Drawn d V E) (s : Quiet d E)
    (hp : Gap d E p) (ip : First d V p v)
    (hq : Gap d E q) (iq : First d V q v) (same : d.place p v=d.place q v) : p=q := by
  have eq : d.src p.1=d.src q.1 := by
    rcases le_total (d.src p.1).1 (d.src q.1).1 with le|ge
    · exact first_source h s hp ip hq iq same le
    exact (first_source h s hq iq hp ip same.symm ge).symm
  have ranks := le_antisymm (lower_rank h hp ip.toInside hq iq.toInside same eq)
    (lower_rank h hq iq.toInside hp ip.toInside same.symm eq.symm)
  apply Prod.ext (h.distinct _ hp.low _ hq.low eq ranks)
  apply h.distinct _ hp.high _ hq.high (hp.start.symm.trans (eq.trans hq.start))
  exact le_antisymm (hp.next _ hq.high (eq.trans hq.start) (ranks.trans_lt hq.lt))
    (hq.next _ hp.high (eq.symm.trans hp.start) (ranks.symm.trans_lt hp.lt))

theorem quiet_bound (h : Drawn d V E) (s : Quiet d E) : E.card ≤ 3*V.card := by
  have witness (p) (hp : p ∈ gaps d E) : ∃ v,First d V p v := (gap_mem.mp hp).exists_first h
  choose point first using witness
  have count : (gaps d E).card ≤ (V ×ˢ (univ : Finset (Fin 2))).card := by
    rw [←card_attach (s:=gaps d E)]
    apply card_le_card_of_injOn (fun p => (point p.1 p.2,d.place p.1 (point p.1 p.2)))
    · exact fun p _ => mem_product.mpr ⟨(first p.1 p.2).mem,mem_univ _⟩
    rintro ⟨p,hp⟩ _ ⟨q,hq⟩ _ eq
    apply Subtype.ext
    change (point p hp,d.place p (point p hp))=(point q hq,d.place q (point q hq)) at eq
    obtain ⟨same,tag⟩ := Prod.mk.inj eq
    rw [←same] at tag
    exact decode_gap h s (gap_mem.mp hp) (first p hp) (gap_mem.mp hq)
      (same.symm ▸ first q hq) tag
  rw [card_product,card_univ,Fintype.card_fin] at count
  have := fan_bound h
  omega

def Chart.ends (d : Chart ι X Y R) (a : ι) := ({d.src a,d.dst a} : Finset (X × Y))

def Chart.support (d : Chart ι X Y R) (p : ι × ι) := d.ends p.1 ∪ d.ends p.2

theorem Drawn.support (h : Drawn d V E) (hp : p ∈ E ×ˢ E) : d.support p ⊆ V := by
  have mem (a : ι) (ha : a ∈ E) : d.ends a ⊆ V :=
    insert_subset_iff.mpr ⟨(h.ends _ ha).1,singleton_subset_iff.mpr (h.ends _ ha).2⟩
  exact union_subset (mem _ (mem_product.mp hp).1) (mem _ (mem_product.mp hp).2)

theorem Drawn.ends_size (h : Drawn d V E) (ha : a ∈ E) : (d.ends a).card=2 := by
  have ne : d.src a ≠ d.dst a := fun eq => (h.regular a ha).1.ne (congrArg Prod.fst eq)
  exact card_pair ne

/-- The list of obstructions need only cover each reversal once. -/
def Blocks (d : Chart ι X Y R) (E : Finset ι) (B : Finset (ι × ι)) :=
  ∀ a ∈ E,∀ b ∈ E,d.reverse a b → (a,b) ∈ B ∨ (b,a) ∈ B

theorem deletion {B : Finset (ι × ι)} (h : Drawn d V E) (bnd : Blocks d E B) :
    E.card ≤ 3*V.card+B.card := by
  let T := B.image Prod.fst
  have no : Quiet d (E \ T) := by
    intro a ha b hb cross
    obtain ⟨ma,na⟩ := mem_sdiff.mp ha
    obtain ⟨mb,nb⟩ := mem_sdiff.mp hb
    rcases bnd a ma b mb cross with p|q
    · exact na (mem_image_of_mem _ p)
    exact nb (mem_image_of_mem _ q)
  have bound := quiet_bound (h.restrict sdiff_subset) no
  have inc : (E ∩ T).card ≤ B.card := (card_le_card inter_subset_right).trans card_image_le
  exact (card_sdiff_add_card_inter E T).symm.trans_le (Nat.add_le_add bound inc)

def chance {α : Type*} [DecidableEq α] (p : α → ℝ) (V S : Finset α) :=
  (∏ x ∈ S,(1-p x))*∏ x ∈ V \ S,p x

theorem covered_weight {α : Type*} [DecidableEq α] (p : α → ℝ) {A G : Finset α}
    (sub : A ⊆ G) :
    (∑ S ∈ G.powerset,if Disjoint A S then chance p G S else 0) = ∏ a ∈ A,p a := by
  have eq : G.powerset.filter (Disjoint A)=(G \ A).powerset := by
    ext S
    rw [mem_filter,mem_powerset,mem_powerset,subset_sdiff,disjoint_comm]
  have prob : ∑ S ∈ (G \ A).powerset,chance p (G \ A) S=1 := by
    unfold chance
    rw [←prod_add (fun x => 1-p x) p]
    simp
  rw [←sum_filter,eq,←one_mul (∏ a ∈ A,p a),←prob,sum_mul]
  apply sum_congr rfl
  intro S h
  have live : A ⊆ G \ S := subset_sdiff.mpr
    ⟨sub,(subset_sdiff.mp (mem_powerset.mp h)).2.symm⟩
  have split : (G \ A) \ S = (G \ S) \ A := by ext; simp only [mem_sdiff];tauto
  rw [chance,chance,mul_assoc,split,prod_sdiff live]

theorem expected {α γ : Type*} [DecidableEq α] (p : α → ℝ) (G : Finset α)
    (T : Finset γ) (f : γ → Finset α) (sub : ∀ a ∈ T,f a ⊆ G) :
    (∑ S ∈ G.powerset,chance p G S*((T.filter fun a => Disjoint (f a) S).card:ℝ)) =
      ∑ a ∈ T,∏ x ∈ f a,p x := by
  simp only [←sum_boole,mul_sum,mul_ite,mul_one,mul_zero]
  rw [sum_comm]
  exact sum_congr rfl fun a ha => covered_weight p (sub a ha)

theorem restriction {B : Finset (ι × ι)} (h : Drawn d V E) (bnd : Blocks d E B)
    (S : Finset (X × Y)) :
    ((E.filter fun a => Disjoint (d.ends a) S).card:ℝ) ≤
      3*((V.filter fun x => Disjoint {x} S).card:ℝ) +
        ((B.filter fun p => Disjoint (d.support p) S).card:ℝ) := by
  let T := E.filter fun a => Disjoint (d.ends a) S
  let W := V.filter fun x => Disjoint {x} S
  have sub : T ⊆ E := filter_subset ..
  have ok := h.restrict sub
  have on : Drawn d W T := by
    refine {ok with ends:=?_}
    intro a ha
    have sep : Disjoint ({d.src a,d.dst a} : Finset (X × Y)) S := (mem_filter.mp ha).2
    exact ⟨mem_filter.mpr ⟨(ok.ends a ha).1,sep.mono_left
      (singleton_subset_iff.mpr (mem_insert_self ..))⟩,mem_filter.mpr ⟨(ok.ends a ha).2,
        sep.mono_left (singleton_subset_iff.mpr (mem_insert_of_mem (mem_singleton_self _)))⟩⟩
  have obs : Blocks d T (B.filter fun p => Disjoint (d.support p) S) := by
    intro a ha b hb cross
    rcases bnd _ (sub ha) _ (sub hb) cross with p|q
    · exact Or.inl (mem_filter.mpr ⟨p,disjoint_union_left.mpr
        ⟨(mem_filter.mp ha).2,(mem_filter.mp hb).2⟩⟩)
    exact Or.inr (mem_filter.mpr ⟨q,disjoint_union_left.mpr
      ⟨(mem_filter.mp hb).2,(mem_filter.mp ha).2⟩⟩)
  exact_mod_cast deletion on obs

/-- Each vertex may have its own retention probability. An obstruction
contributes the product over its distinct endpoints. -/
theorem weighted {B : Finset (ι × ι)} (h : Drawn d V E) (bnd : Blocks d E B)
    (sub : B ⊆ E ×ˢ E) (w : X × Y → ℝ) (unit : ∀ v ∈ V,0 ≤ w v ∧ w v ≤ 1) :
    (∑ a ∈ E,w (d.src a)*w (d.dst a)) ≤
      3*(∑ v ∈ V,w v)+∑ p ∈ B,∏ v ∈ d.support p,w v := by
  have per (S) (hs : S ∈ V.powerset) : 0 ≤ chance w V S :=
    mul_nonneg (prod_nonneg fun x hx => sub_nonneg.mpr
      (unit x (mem_powerset.mp hs hx)).2)
      (prod_nonneg fun x hx => (unit x (mem_sdiff.mp hx).1).1)
  have first (a) (ha : a ∈ E) : d.ends a ⊆ V :=
    insert_subset_iff.mpr ⟨(h.ends _ ha).1,singleton_subset_iff.mpr (h.ends _ ha).2⟩
  have bills := sum_le_sum fun S hs => mul_le_mul_of_nonneg_left (restriction h bnd S) (per S hs)
  simp only [mul_add,mul_left_comm (chance w V _) 3,sum_add_distrib,←mul_sum] at bills
  rw [expected w V E d.ends first,expected w V V (fun x => {x}) (fun _ h => singleton_subset_iff.mpr h),
    expected w V B d.support (fun p hp => h.support (sub hp))] at bills
  simp only [prod_singleton] at bills
  apply le_trans _ bills
  apply sum_le_sum
  intro a ha
  have ne : d.src a ≠ d.dst a := fun eq => (h.regular a ha).1.ne (congrArg Prod.fst eq)
  rw [Chart.ends,prod_insert (by simpa using ne),prod_singleton]

theorem uniform {B : Finset (ι × ι)} (h : Drawn d V E) (bnd : Blocks d E B)
    (sub : B ⊆ E ×ˢ E) (s : ℝ) (pos : 0 ≤ s) (le : s ≤ 1) :
    E.card*s^2 ≤ 3*(V.card*s)+∑ p ∈ B,s^(d.support p).card := by
  have b := weighted h bnd sub (fun _ => s) (fun _ _ => ⟨pos,le⟩)
  simpa only [prod_const,sum_const,nsmul_eq_mul,sq] using b

end GoldbachCircleToolkit.WeightedCrossing
