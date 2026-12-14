import GoldbachCircleToolkit.MixedAdditiveEnergyKit
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Tactic.Ring

/-!
# Translation incidences and restricted differences of sums

Consider three maps g, f and v from finite sets D, A and H to an
abelian group. Let J count triples with g(d) = f(a) + v(h), let C count
the ordered pairs in D whose image difference is a difference of two
k-term sums from f(A), and write Eₖ for additive energy of order k
with multiplicities. For k ≥ 1 the main result is

  J^(2k) ≤ E₁(H,v)^k · E₁(D,g)^(k−1) · C · Eₖ(A,f).

When H and D are sets in the group, this gives an upper bound for
the number of pairs (a,h) with h + f(a) in D. The proof uses finite
Cauchy–Schwarz and log-convexity of the intermediate energy sequence.

Original Lean formalization by catouse with OpenAI Codex, Apache-2.0.
-/

open Finset

noncomputable section
namespace GoldbachCircleToolkit.TranslationIncidence

open GoldbachCircleToolkit.MixedEnergy

variable {α β γ G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Collision count of a finite map, allowing arbitrary multiplicities. -/
def density (A : Finset α) (f : α → G) := coincidences A A f f

def step (g : β → G) (f : α → G) (p : β × α) := g p.1 - f p.2

def balance (g : β → G) (f : α → G) (p : (β × α) × α) :=
  g p.1.1 - f p.1.2 + f p.2

theorem duplicate (D : Finset β) (g : β → G) (A : Finset α) (f : α → G) :
    density (D ×ˢ A) (step g f) ≤
      coincidences D ((D ×ˢ A) ×ˢ A) g (balance g f) := by
  apply card_le_card_of_injOn (fun p => (p.1.1,(p.2,p.1.2)))
  · rintro ⟨⟨x,a⟩,y,b⟩ hp
    obtain ⟨on,e⟩ := mem_filter.mp hp
    obtain ⟨l,r⟩ := mem_product.mp on
    exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_product.mp l).1,
      mem_product.mpr ⟨r,(mem_product.mp l).2⟩⟩,sub_eq_iff_eq_add.mp e⟩
  rintro ⟨⟨x,a⟩,y,b⟩ _ ⟨⟨u,c⟩,v,d⟩ _ e
  simp only [Prod.mk.injEq] at e ⊢
  tauto

theorem unsigned (D : Finset β) (g : β → G) (A : Finset α) (f : α → G) :
    density ((D ×ˢ A) ×ˢ A) (balance g f) ≤
      density ((D ×ˢ A) ×ˢ A) (step (step g f) f) := by
  apply card_le_card_of_injOn (fun p => ((p.1.1,p.2.2),(p.2.1,p.1.2)))
  · rintro ⟨⟨x,a⟩,y,b⟩ hp
    obtain ⟨on,e⟩ := mem_filter.mp hp
    obtain ⟨l,r⟩ := mem_product.mp on
    obtain ⟨hx,ha⟩ := mem_product.mp l
    obtain ⟨hy,hb⟩ := mem_product.mp r
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨hx,hb⟩,
      mem_product.mpr ⟨hy,ha⟩⟩,?_⟩
    change step g f x+f a=step g f y+f b at e
    change step g f x-f b=step g f y-f a
    exact sub_eq_sub_iff_add_eq_add.mpr e
  rintro ⟨⟨x,a⟩,y,b⟩ _ ⟨⟨u,c⟩,v,d⟩ _ e
  simp only [Prod.mk.injEq] at e ⊢
  tauto

theorem seed_square (D : Finset β) (g : β → G) (A : Finset α) (f : α → G) :
    density (D ×ˢ A) (step g f)^2 ≤
      density D g * density ((D ×ˢ A) ×ˢ A) (step (step g f) f) :=
  (Nat.pow_le_pow_left (duplicate D g A f) 2).trans
    ((coincidence_bound ..).trans (Nat.mul_le_mul_left _ (unsigned D g A f)))

section

omit [AddCommGroup G] in
theorem density_map {A : Finset α} {D : Finset β} {f : α → G} {g : β → G}
    (u : α → β) (inj : Function.Injective u) (inc : ∀ x ∈ A,u x ∈ D)
    (same : ∀ x,g (u x) = f x) : density A f ≤ density D g := by
  apply card_le_card_of_injOn (fun p => (u p.1,u p.2))
  · intro p hp
    obtain ⟨m,e⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_product.mpr ⟨inc _ (mem_product.mp m).1,
      inc _ (mem_product.mp m).2⟩,(same p.1).trans (e.trans (same p.2).symm)⟩
  exact fun _ _ _ _ e => Prod.ext (inj (Prod.mk.inj e).1) (inj (Prod.mk.inj e).2)

abbrev Word (β α : Type*) (n : ℕ) := β × (Fin n → α)
def words (D : Finset β) (A : Finset α) (n : ℕ) :=
  D ×ˢ Fintype.piFinset (fun _ : Fin n => A)

def label (g : β → G) (f : α → G) (n : ℕ) (x : Word β α n) :=
  g x.1 - ∑ i,f (x.2 i)

def moment (D : Finset β) (g : β → G) (A : Finset α) (f : α → G) (n : ℕ) :=
  density (words D A n) (label g f n)

variable {n : ℕ} {A : Finset α} {D : Finset β}

def pack (z : Word β α n × α) : Word β α (n+1) :=
  (z.1.1,Fin.cons z.2 z.1.2)

def unpack (z : Word β α (n+1)) : Word β α n × α :=
  ((z.1,Fin.tail z.2),z.2 0)

theorem unpack_pack : Function.LeftInverse (unpack (β:=β) (α:=α) (n:=n)) pack := by
  intro z
  simp [pack,unpack]

theorem pack_unpack : Function.LeftInverse (pack (β:=β) (α:=α) (n:=n)) unpack := by
  intro z
  simp [pack,unpack]

theorem pack_mem {z : Word β α n × α} (h : z ∈ words D A n ×ˢ A) :
    pack z ∈ words D A (n+1) := by
  obtain ⟨w,b⟩ := mem_product.mp h
  obtain ⟨d,a⟩ := mem_product.mp w
  refine mem_product.mpr ⟨d,Fintype.mem_piFinset.mpr ?_⟩
  intro i
  cases i using Fin.cases with
  | zero => exact b
  | succ i => exact Fintype.mem_piFinset.mp a i

theorem unpack_mem {z : Word β α (n+1)} (h : z ∈ words D A (n+1)) :
    unpack z ∈ words D A n ×ˢ A := by
  obtain ⟨d,a⟩ := mem_product.mp h
  exact mem_product.mpr ⟨mem_product.mpr ⟨d,Fintype.mem_piFinset.mpr fun i =>
    Fintype.mem_piFinset.mp a i.succ⟩,Fintype.mem_piFinset.mp a 0⟩

end

omit [DecidableEq G] in
theorem pack_value (g : β → G) (f : α → G) {n : ℕ} (z : Word β α n × α) :
    label g f (n+1) (pack z)=step (label g f n) f z := by
  simp only [label,step,pack,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
  rw [sub_sub,add_comm (f z.2)]

theorem moment_convex (D : Finset β) (g : β → G) (A : Finset α) (f : α → G) (n : ℕ) :
    moment D g A f (n+1)^2 ≤ moment D g A f n * moment D g A f (n+2) := by
  have lo : moment D g A f (n+1) ≤ density (words D A n ×ˢ A) (step (label g f n) f) :=
    density_map unpack pack_unpack.injective (fun _ h => unpack_mem h) (fun x => by
      rw [←pack_value,pack_unpack x])
  refine (Nat.pow_le_pow_left lo 2).trans ((seed_square ..).trans (Nat.mul_le_mul_left _ ?_))
  apply density_map (fun z => pack (pack z.1,z.2))
  · intro z w e
    have t := unpack_pack.injective e
    exact Prod.ext (unpack_pack.injective (Prod.mk.inj t).1) (Prod.mk.inj t).2
  · intro z hz
    exact pack_mem (mem_product.mpr ⟨pack_mem (mem_product.mp hz).1,(mem_product.mp hz).2⟩)
  intro z
  rw [pack_value]
  change label g f (n+1) (pack z.1)-f z.2=_
  rw [pack_value]
  rfl

theorem moment_base (D : Finset β) (g : β → G) (A : Finset α) (f : α → G) :
    moment D g A f 0 ≤ density D g := by
  apply density_map Prod.fst
  · exact fun _ _ e => Prod.ext e (Subsingleton.elim ..)
  · exact fun _ h => (mem_product.mp h).1
  intro z
  simp [label]

theorem ratio_up (u : ℕ → ℕ) (hu : ∀ n,u (n+1)^2 ≤ u n*u (n+2)) (n : ℕ) :
    u 1*u n ≤ u 0*u (n+1) := by
  induction n with
  | zero => exact le_of_eq (mul_comm ..)
  | succ n ih =>
    by_cases h : u n=0
    · have small := hu n
      rw [h,zero_mul] at small
      have e : u (n+1)=0 := by simpa using small
      rw [e,mul_zero]
      exact Nat.zero_le _
    apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero h)
    calc
      _ = u 1*u n*u (n+1) := by ring
      _ ≤ u 0*u (n+1)*u (n+1) := Nat.mul_le_mul_right _ ih
      _ = u 0*u (n+1)^2 := by ring
      _ ≤ u 0*(u n*u (n+2)) := Nat.mul_le_mul_left _ (hu n)
      _ = _ := by ring

theorem power_step (u : ℕ → ℕ) (hu : ∀ n,u (n+1)^2 ≤ u n*u (n+2)) (n : ℕ) :
    u 1^(n+1) ≤ u 0^n*u (n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ (u 0)]
    calc
      _ ≤ u 0^n*u (n+1)*u 1 := Nat.mul_le_mul_right _ ih
      _ = u 0^n*(u 1*u (n+1)) := by ring
      _ ≤ u 0^n*(u 0*u (n+2)) := Nat.mul_le_mul_left _ (ratio_up u hu (n+1))
      _ = _ := by ring

theorem moment_power (D : Finset β) (g : β → G) (A : Finset α) (f : α → G)
    {k : ℕ} (hk : 0 < k) :
    moment D g A f 1 ^ k ≤ density D g ^ (k-1) * moment D g A f k := by
  cases k with
  | zero => omega
  | succ n =>
    exact (power_step _ (moment_convex D g A f) n).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (moment_base ..) _))

abbrev choices (A : Finset α) (n : ℕ) := Fintype.piFinset (fun _ : Fin n => A)

def shifted (f : α → G) (n : ℕ) (v : G) (x : Fin n → α) := v - ∑ i,f (x i)

/-- Ordered endpoint pairs compatible with two sums of n labels. -/
def contacts (D : Finset β) (g : β → G) (A : Finset α) (f : α → G) (n : ℕ) : Finset (β × β) :=
  (D ×ˢ D).filter fun p => ∃ x ∈ choices A n,∃ y ∈ choices A n,
    shifted f n (g p.1) x=shifted f n (g p.2) y

theorem shifted_density (A : Finset α) (f : α → G) (n : ℕ) (v : G) :
    density (choices A n) (shifted f n v) = pureEnergy (Fin n) A f := by
  simp only [density,pureEnergy,energy,coincidences,choices,shifted,sub_right_inj]

theorem joint_le (A : Finset α) (f : α → G) (n : ℕ) (v w : G) :
    coincidences (choices A n) (choices A n) (shifted f n v) (shifted f n w) ≤
      pureEnergy (Fin n) A f := by
  by_contra! h
  apply (Nat.pow_lt_pow_left h (by decide : 2≠0)).not_ge
  apply (coincidence_bound ..).trans_eq
  exact (congrArg₂ (· * ·) (shifted_density A f n v) (shifted_density A f n w)).trans
    (sq _).symm

theorem contact_bound (D : Finset β) (g : β → G) (A : Finset α) (f : α → G) (n : ℕ) :
    moment D g A f n ≤ (contacts D g A f n).card * pureEnergy (Fin n) A f := by
  classical
  let W := ((words D A n) ×ˢ (words D A n)).filter fun p =>
    label g f n p.1=label g f n p.2
  let ends (p : Word β α n × Word β α n) := (p.1.1,p.2.1)
  have hit : ∀ p ∈ W,ends p ∈ contacts D g A f n := by
    intro p hp
    obtain ⟨on,e⟩ := mem_filter.mp hp
    obtain ⟨l,r⟩ := mem_product.mp on
    obtain ⟨a,b⟩ := mem_product.mp l
    obtain ⟨c,d⟩ := mem_product.mp r
    exact mem_filter.mpr ⟨mem_product.mpr ⟨a,c⟩,_,b,_,d,e⟩
  change W.card ≤ _
  rw [card_eq_sum_card_fiberwise hit,←smul_eq_mul,←sum_const]
  apply sum_le_sum
  intro t _
  apply le_trans _ (joint_le A f n (g t.1) (g t.2))
  apply card_le_card_of_injOn (fun p => (p.1.2,p.2.2))
  · intro p hp
    obtain ⟨h,rfl⟩ := mem_filter.mp hp
    obtain ⟨on,e⟩ := mem_filter.mp h
    obtain ⟨l,r⟩ := mem_product.mp on
    exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_product.mp l).2,(mem_product.mp r).2⟩,e⟩
  intro p hp q hq e
  have w := (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
  exact Prod.ext (Prod.ext (Prod.mk.inj w).1 (Prod.mk.inj e).1)
    (Prod.ext (Prod.mk.inj w).2 (Prod.mk.inj e).2)

theorem single_step (D : Finset β) (g : β → G) (A : Finset α) (f : α → G) :
    density (D ×ˢ A) (step g f) ≤ moment D g A f 1 := by
  apply density_map (fun p => (p.1, fun _ : Fin 1 => p.2))
  · exact fun _ _ e => Prod.ext (Prod.mk.inj e).1 (congrFun (Prod.mk.inj e).2 0)
  · intro p h
    exact mem_product.mpr ⟨(mem_product.mp h).1,
      Fintype.mem_piFinset.mpr fun _ => (mem_product.mp h).2⟩
  intro p
  simp only [step,label,Fin.sum_univ_one]

/-- The left side counts triples (d,a,h) satisfying g(d) = f(a) + v(h).
All three maps may have repeated values. -/
theorem labelled (D : Finset β) (g : β → G) (A : Finset α) (f : α → G)
    (H : Finset γ) (v : γ → G) {k : ℕ} (hk : 0 < k) :
    coincidences (D ×ˢ A) H (step g f) v ^ (2*k) ≤
      density H v ^ k * density D g ^ (k-1) *
        ((contacts D g A f k).card * pureEnergy (Fin k) A f) := by
  rw [pow_mul]
  have e : coincidences (D ×ˢ A) H (step g f) v ^ 2 ≤
      moment D g A f 1 * density H v :=
    (coincidence_bound ..).trans (Nat.mul_le_mul_right _ (single_step D g A f))
  apply (Nat.pow_le_pow_left e k).trans
  rw [mul_pow,mul_comm]
  exact (Nat.mul_le_mul_left _ ((moment_power D g A f hk).trans
    (Nat.mul_le_mul_left _ (contact_bound ..)))).trans_eq (mul_assoc ..).symm

omit [AddCommGroup G] in
theorem distinct_cost (D : Finset G) : density D id ≤ D.card := by
  apply card_le_card_of_injOn Prod.fst
  · exact fun _ h => (mem_product.mp (mem_filter.mp h).1).1
  intro p hp q hq e
  exact Prod.ext e ((show p.1=p.2 from (mem_filter.mp hp).2).symm.trans
    (e.trans (mem_filter.mp hq).2))

def hits (A : Finset α) (f : α → G) (H D : Finset G) :=
  (A ×ˢ H).filter fun p => p.2+f p.1 ∈ D

theorem translate_bound (A : Finset α) (f : α → G) (H D : Finset G)
    {k : ℕ} (hk : 0 < k) :
    (hits A f H D).card ^ (2*k) ≤ H.card^k * D.card^(k-1) *
      ((contacts D id A f k).card * pureEnergy (Fin k) A f) := by
  have c : (hits A f H D).card ≤ coincidences (D ×ˢ A) H (step id f) id := by
    apply card_le_card_of_injOn (fun p => ((p.2+f p.1,p.1),p.2))
    · intro p hp
      obtain ⟨l,e⟩ := mem_filter.mp hp
      obtain ⟨a,b⟩ := mem_product.mp l
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨e,a⟩,b⟩,add_sub_cancel_right ..⟩
    exact fun _ _ _ _ e => Prod.ext (Prod.mk.inj (Prod.mk.inj e).1).2 (Prod.mk.inj e).2
  exact (Nat.pow_le_pow_left c _).trans ((labelled D id A f H id hk).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_left (distinct_cost H) _)
      (Nat.pow_le_pow_left (distinct_cost D) _))))

def neighbourhood (A : Finset α) (f : α → G) (D : Finset G) (k : ℕ) (d : G) :=
  D.filter fun e => ∃ x ∈ choices A k,∃ y ∈ choices A k,shifted f k d x=shifted f k e y

theorem contacts_size (A : Finset α) (f : α → G) (D : Finset G) (k : ℕ) :
    (contacts D id A f k).card = ∑ d ∈ D,(neighbourhood A f D k d).card := by
  simp only [contacts,neighbourhood,id_eq,card_filter,Finset.sum_product]

theorem hits_size (A : Finset α) (f : α → G) (H D : Finset G) :
    (hits A f H D).card = ∑ x ∈ A,(H.filter fun h => h + f x ∈ D).card := by
  simp only [hits,card_filter,Finset.sum_product]

/-- Each input label reaches at least j targets. For each fixed target,
at most L others can be reached by a difference of k-fold sums. -/
theorem population (A : Finset α) (f : α → G) (H D : Finset G)
    {k j L : ℕ} (hk : 0 < k)
    (many : ∀ x ∈ A,j ≤ (H.filter fun h => h + f x ∈ D).card)
    (few : ∀ d ∈ D,(neighbourhood A f D k d).card ≤ L) :
    (A.card*j)^(2*k) ≤ (H.card*D.card)^k * L * pureEnergy (Fin k) A f := by
  have lo : A.card*j ≤ (hits A f H D).card := by
    rw [hits_size,←smul_eq_mul,←sum_const]
    exact sum_le_sum many
  have hi : (contacts D id A f k).card ≤ D.card*L := by
    rw [contacts_size,←smul_eq_mul,←sum_const]
    exact sum_le_sum few
  apply (Nat.pow_le_pow_left lo _).trans
  apply (translate_bound _ _ _ _ hk).trans
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hi)).trans_eq
  cases k with
  | zero => omega
  | succ n => rw [Nat.add_sub_cancel,mul_pow,pow_succ D.card];ring

end GoldbachCircleToolkit.TranslationIncidence
