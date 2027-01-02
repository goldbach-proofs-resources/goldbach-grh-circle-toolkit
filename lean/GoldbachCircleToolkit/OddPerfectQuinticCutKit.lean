/-
Unconditional quintic weighted cut and prefix-bound toolkit for odd perfect number upward-order graphs.

Provides the layer, cut, matching, prefix, scale, chain, and weighted-chain framework for
order-5 upward-order arguments (`UpwardOrder.Quintic.Layer.prefix_bound`,
`UpwardOrder.Quintic.Chain.weighted_bound`, etc.). Pure Mathlib, zero external axioms.

Attribution: adapted (repackaged into a single Tier-1 toolkit module without changing mathematical
statements or proofs) from the contributor's own closed upstream PR
`CGandGameEngineLearner/goldbach-proofs#11347` (`Conjectures/OddPerfect/UpwardOrderUnconditional/Quintic*.lean`,
Apache-2.0, see LICENSE). Full provenance lives in `docs/attribution.d/OddPerfectQuinticCutKit.md`.
-/

import Mathlib

namespace GoldbachCircleToolkit.OddPerfectUpwardOrder

-- === Section: QuinticLayer ===
section
/- The finite layer reduction in QUINTIC2.md. All assumptions about a layer
are explicit. The elementary counting proof does not use p-adic results. -/
namespace UpwardOrder.Quintic
open Finset
open scoped Classical
noncomputable section

theorem pair_mod {p y u v h : ℕ} (hp : p % 5 = 1) (hy : y % 5 = 1)
    (hu : u % 5 ≠ 1) (hv : v % 5 ≠ 1)
    (he : y^2+y+1 = p^h*u*v) :
    (u % 5 = 2 ∧ v % 5 = 4) ∨ (u % 5 = 4 ∧ v % 5 = 2) := by
  have hs := congrArg (fun x : ℕ => x % 5) he
  have h : 3 = (u % 5 * (v % 5)) % 5 := by
    rw [Nat.add_mod, Nat.add_mod (y^2) y, Nat.pow_mod, hy, Nat.mul_mod _ v, Nat.mul_mod _ u,
        Nat.pow_mod p h, hp] at hs
    simpa only [one_pow, Nat.mod_eq_of_lt (by decide : 1 < 5), one_mul, Nat.mod_mod] using hs
  have hu' := Nat.mod_lt u (by decide : 0 < 5)
  have hv' := Nat.mod_lt v (by decide : 0 < 5)
  generalize u % 5 = a, v % 5 = b at *
  interval_cases a <;> interval_cases b <;> norm_num at *


structure Layer where
  A : Finset ℕ
  D : Finset ℕ
  G : Finset ℕ
  J : Finset ℕ
  sa : Finset ℕ
  sd : Finset ℕ
  m : ℕ → ℕ → ℕ
  ext : ℕ → ℕ
  p : ℕ

namespace Layer
variable (L : Layer)

def aout (x : ℕ) := ∑ z ∈ L.D, L.m x z
def dout (z : ℕ) := ∑ x ∈ L.A, L.m z x
def ia := ∑ x ∈ L.A, L.ext x
def idIn := ∑ z ∈ L.D, L.ext z
def incoming := L.ia + L.idIn
def H := ∑ x ∈ L.A, (L.aout x - 2)
def singles := L.A.filter fun x => x ∉ L.sa ∧ L.aout x = 1
def pairs := L.A.filter fun x => x ∉ L.sa ∧ L.aout x = 2 ∧
  ∀ z ∈ L.D, 0 < L.m x z → z ∈ L.G

/-- Per-column capacity, row types and arithmetic data. The last field
gives the bounded exceptional set in the single-output injection. -/
structure Valid (err : ℕ) : Prop where
  Gsub : L.G ⊆ L.D
  Jsub : L.J ⊆ L.D
  disjoint : Disjoint L.G L.J
  pmod : L.p % 5 = 1
  amod : ∀ x ∈ L.A, x % 5 = 1
  dmod : ∀ z ∈ L.D, z % 5 ≠ 1
  other : ∀ z ∈ L.D, z ∉ L.G → z % 5 ≠ 3 → z ∈ L.J
  acap : ∀ x ∈ L.A, L.ext x + (∑ z ∈ L.D, L.m z x) ≤ 2
  dcap : ∀ z ∈ L.D, L.ext z + (∑ x ∈ L.A, L.m x z) ≤ 4
  factors : ∀ x ∈ L.A, x ∉ L.sa → ∃ h : ℕ, L.p^h ≤ x^2 ∧
    x^2+x+1 = L.p^h * ∏ z ∈ L.D, z^(L.m x z)
  dlow : ∀ z ∈ L.D, z ∉ L.sd → 3 ≤ L.dout z ∧ (z ∉ L.G → 5 ≤ L.dout z)
  single_inj : ∃ S : Finset ℕ, S ⊆ L.singles ∧ L.singles.card ≤ S.card + err ∧
    ∃ z : ℕ → ℕ, Set.InjOn z S ∧ ∀ y ∈ S, z y ∈ L.D ∧ z y ∉ L.G ∧ z y ∉ L.J


variable {L} {err : ℕ}

theorem Valid.apos (h : L.Valid err) (x : ℕ) (hx : x ∈ L.A) (hn : x ∉ L.sa) :
    1 ≤ L.aout x := by
  obtain ⟨k,hk,he⟩ := h.factors x hx hn
  by_contra! hf
  have hz : ∀ z ∈ L.D, L.m x z = 0 := by
    intro z hz
    have hh : L.m x z ≤ L.aout x :=
      single_le_sum (f := L.m x) (fun _ _ => Nat.zero_le _) hz
    omega
  rw [prod_eq_one (fun z hz' => by rw [hz z hz',pow_zero]), mul_one] at he
  omega

theorem get_pos {D : Finset ℕ} {m : ℕ → ℕ} (h : 0 < ∑ z ∈ D, m z) :
    ∃ z ∈ D, 0 < m z := by
  by_contra! hn
  rw [sum_eq_zero (fun z hz => Nat.eq_zero_of_le_zero (hn z hz))] at h
  omega

theorem Valid.two (h : L.Valid err) (x : ℕ) (hx : x ∈ L.A) (hn : x ∉ L.sa)
    (ht : L.aout x = 2) :
    ∃ u ∈ L.D, ∃ v ∈ L.D, ∃ k : ℕ, x^2+x+1 = L.p^k*u*v ∧
      0 < L.m x u ∧ 0 < L.m x v ∧ ∀ z ∈ L.D, 0 < L.m x z → z = u ∨ z = v := by
  obtain ⟨k,_,he⟩ := h.factors x hx hn
  unfold aout at ht
  obtain ⟨u,hu,hm⟩ := get_pos (D := L.D) (m := L.m x) (by omega)
  let r := fun z => L.m x z - (if z = u then 1 else 0)
  have hr : ∀ z, L.m x z = (if z = u then 1 else 0) + r z := by
    intro z
    unfold r
    split
    · subst z; omega
    · omega
  have hr1 : ∑ z ∈ L.D, r z = 1 := by
    have heq := sum_congr (s₁ := L.D) rfl (fun z _ => hr z)
    rw [sum_add_distrib, sum_ite_eq', ite_eq_left hu] at heq
    have eq2 := ht.symm.trans heq
    omega
  obtain ⟨v,hv,hv'⟩ := get_pos (D := L.D) (m := r) (by omega)
  have hrest : ∑ z ∈ L.D.erase v, r z = 0 := by
    rw [← add_sum_erase _ _ hv] at hr1
    omega
  have hr' : ∀ z ∈ L.D, r z = if z = v then 1 else 0 := by
    intro z hz
    split
    · subst z; rw [← add_sum_erase _ _ hv] at hr1; omega
    next hh =>
      have hb := single_le_sum (f := r) (fun _ _ => Nat.zero_le _)
        (mem_erase.mpr ⟨hh,hz⟩)
      omega
  refine ⟨u,hu,v,hv,k,?_,hm,by have := hr v; omega,?_⟩
  · have ht' : (∏ z ∈ L.D, z^(L.m x z)) =
        ∏ z ∈ L.D, ((if z = u then z else 1) * (if z = v then z else 1)) := by
      refine prod_congr rfl fun z hz => ?_
      rw [hr z,hr' z hz,pow_add]
      split_ifs <;> simp
    rw [he,ht',prod_mul_distrib,prod_ite_eq',prod_ite_eq',ite_eq_left hu,
      ite_eq_left hv,mul_assoc]
  · intro z hz hp
    have hz' := hr z
    rw [hr' z hz] at hz'
    by_contra! hf
    rw [ite_eq_right hf.1,ite_eq_right hf.2] at hz'
    omega


def mark (S : Finset ℕ) (x : ℕ) : ℕ := if x ∈ S then 1 else 0

theorem mark_le (S T : Finset ℕ) : (∑ x ∈ T, mark S x) ≤ S.card := by
  unfold mark
  rw [← sum_filter]
  simp only [sum_const, smul_eq_mul, mul_one]
  exact card_le_card fun x hx => (mem_filter.mp hx).2

theorem single_card (h : L.Valid err) :
    L.G.card + L.J.card + L.singles.card ≤ L.D.card + err := by
  obtain ⟨S, _, he, z, hi, hz⟩ := h.single_inj
  have hh : Disjoint (L.G ∪ L.J) (S.image z) := by
    rw [Finset.disjoint_left]
    intro _ hw hw'
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hw'
    exact (mem_union.mp hw).elim (hz y hy).2.1 (hz y hy).2.2
  have hs : L.G ∪ L.J ∪ S.image z ⊆ L.D := by
    refine union_subset (union_subset h.Gsub h.Jsub) ?_
    intro a ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ha
    exact (hz y hy).1
  have hc := card_le_card hs
  rw [card_union_of_disjoint hh, card_union_of_disjoint h.disjoint, card_image_of_injOn hi] at hc
  omega

theorem two_support (h : L.Valid err) {x : ℕ} (hx : x ∈ L.A)
    (hn : x ∉ L.sa) (ht : L.aout x = 2) :
    ∃ u ∈ L.D, ∃ v ∈ L.D, ∃ k : ℕ, x^2+x+1 = L.p^k*u*v ∧
      u % 5 = 2 ∧ v % 5 = 4 ∧ 0 < L.m x u ∧ 0 < L.m x v ∧
      ∀ z ∈ L.D, 0 < L.m x z → z = u ∨ z = v := by
  obtain ⟨u,hu,v,hv,k,he,hm,hv',hz⟩ := h.two x hx hn ht
  rcases pair_mod h.pmod (h.amod x hx) (h.dmod u hu) (h.dmod v hv) he with t|t
  · exact ⟨u,hu,v,hv,k,he,t.1,t.2,hm,hv',hz⟩
  · exact ⟨v,hv,u,hu,k,by rw [he,mul_right_comm],t.2,t.1,hv',hm,
      fun z hD ht' => (hz z hD ht').symm⟩

theorem to_J (h : L.Valid err) {x : ℕ} (hx : x ∈ L.A)
    (hn : x ∉ L.sa) (ht : L.aout x = 2) (hb : x ∉ L.pairs) :
    1 ≤ ∑ z ∈ L.J, L.m x z := by
  obtain ⟨u,hu,v,hv,k,_,hu',hv',_,_,hz⟩ := two_support h hx hn ht
  unfold pairs at hb
  rw [mem_filter] at hb
  have hnot : ¬ ∀ z ∈ L.D, 0 < L.m x z → z ∈ L.G :=
    fun hf => hb ⟨hx,hn,ht,hf⟩
  push Not at hnot
  obtain ⟨z,hD,hm,hn'⟩ := hnot
  have hJ := h.other z hD hn' (by rcases hz z hD hm with rfl|rfl <;> omega)
  exact hm.trans_le (single_le_sum (f := L.m x) (fun _ _ => Nat.zero_le _) hJ)


theorem from_D (h : L.Valid err) :
    L.ia + 5*L.D.card ≤ 2*L.A.card + 5*L.sd.card + 2*L.G.card := by
  have hc := sum_le_sum h.acap
  rw [sum_add_distrib, sum_comm (s := L.A) (t := L.D)] at hc
  have hb : ∑ _z ∈ L.D, 5 ≤
      ∑ z ∈ L.D, (L.dout z + 5*mark L.sd z + 2*mark L.G z) := by
    refine sum_le_sum fun z hz => ?_
    by_cases hs : z ∈ L.sd
    · simp [mark,hs]; omega
    obtain ⟨h1,h2⟩ := h.dlow z hz hs
    by_cases hg : z ∈ L.G
    · simp only [mark, ite_eq_left hg, ite_eq_right hs]; omega
    · specialize h2 hg
      omega
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum] at hb
  simp only [sum_const, smul_eq_mul] at hc hb
  have := mark_le L.sd L.D
  have := mark_le L.G L.D
  unfold ia
  unfold dout at hb
  omega

theorem from_A (h : L.Valid err) :
    L.idIn + 2*L.A.card + L.H ≤ 4*L.D.card + L.singles.card + 2*L.sa.card := by
  have hc := sum_le_sum h.dcap
  rw [sum_add_distrib, sum_comm (s := L.D) (t := L.A)] at hc
  have hb : ∑ x ∈ L.A, (2 + (L.aout x - 2)) ≤
      ∑ x ∈ L.A, (L.aout x + mark L.singles x + 2*mark L.sa x) := by
    refine sum_le_sum fun x hx => ?_
    by_cases hs : x ∈ L.sa
    · simp only [mark, ite_eq_left hs]; omega
    have := h.apos x hx hs
    by_cases ht : L.aout x = 1
    · have hm : x ∈ L.singles := mem_filter.mpr ⟨hx,hs,ht⟩
      simp only [mark, ite_eq_left hm]; omega
    omega
  simp only [sum_add_distrib, sum_const, smul_eq_mul] at hc hb
  rw [← mul_sum] at hb
  have := mark_le L.sa L.A
  have := mark_le L.singles L.A
  unfold idIn H aout
  unfold aout at hb
  omega

theorem charge (h : L.Valid err) :
    L.A.card ≤ 4*L.J.card + L.pairs.card + L.singles.card + L.sa.card + L.H := by
  have hc : ∑ z ∈ L.J, ∑ x ∈ L.A, L.m x z ≤ ∑ _z ∈ L.J, 4 := by
    exact sum_le_sum fun z hz => (Nat.le_add_left _ _).trans (h.dcap z (h.Jsub hz))
  rw [sum_comm] at hc
  have hb : ∑ _x ∈ L.A, 1 ≤ ∑ x ∈ L.A,
      ((∑ z ∈ L.J, L.m x z) + mark L.pairs x + mark L.singles x +
        mark L.sa x + (L.aout x - 2)) := by
    refine sum_le_sum fun x hx => ?_
    by_cases hs : x ∈ L.sa
    · simp only [mark, ite_eq_left hs]; omega
    have := h.apos x hx hs
    by_cases ht : L.aout x = 1
    · have hm : x ∈ L.singles := mem_filter.mpr ⟨hx,hs,ht⟩
      simp only [mark, ite_eq_left hm]; omega
    by_cases ht' : L.aout x = 2
    · by_cases hp : x ∈ L.pairs
      · simp only [mark, ite_eq_left hp]; omega
      have := to_J h hx hs ht' hp
      omega
    omega
  simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at hc hb
  have := mark_le L.sa L.A
  have := mark_le L.singles L.A
  have := mark_le L.pairs L.A
  unfold H
  omega

/-- QUINTIC2 (3), keeping the cost of the single-output exceptions. -/
theorem layer_bound (h : L.Valid err) :
    3*L.incoming + L.ia + L.H + 3*L.singles.card ≤
      2*L.pairs.card + 8*L.sa.card + 20*L.sd.card + 8*err := by
  have := single_card h
  have := from_D h
  have := from_A h
  have := charge h
  unfold incoming
  omega


end Layer
end
end UpwardOrder.Quintic
end

-- === Section: QuinticCut ===
section
/- Dual weights for arbitrary subsets of the two sides of a quintic layer.
Inspiration: the subset test in S3FarTraceAndGaleRyser and the separation
certificate in ElevenCycleFarkasCertificate. No upstream lemma is imported. -/
namespace UpwardOrder.Quintic.Layer
open Finset
open scoped Classical
noncomputable section

variable (L : Layer)

def price (z : ℕ) := 3 + 2 * mark L.J z
def toD (x z : ℕ) := L.price z * L.m x z
def toA (z x : ℕ) := 4 * L.m z x
def outsideGJ := L.D \ (L.G ∪ L.J)
def hitsJ (x : ℕ) := ∑ z ∈ L.J, L.m x z

/-- After the old H term, count each J hit in full for rows of length ≥ 3,
and charge the second J hit on length-two rows. -/
def extra (x : ℕ) := L.aout x + L.hitsJ x - 3
def costA (x : ℕ) := 4 * L.ext x + (L.aout x - 2) + 2 * L.extra x
def giveA (x : ℕ) := 2 * mark L.pairs x + 5 * mark L.singles x + 8 * mark L.sa x
def costD (z : ℕ) := L.price z * L.ext z + 8 * mark L.outsideGJ z
def giveD (z : ℕ) := 20 * mark L.sd z

def block (f : ℕ → ℕ → ℕ) (S T : Finset ℕ) := ∑ i ∈ S, ∑ j ∈ T, f i j
def enter (S T : Finset ℕ) :=
  block L.toA (L.D \ T) S + block L.toD (L.A \ S) T
def leave (S T : Finset ℕ) :=
  block L.toA T (L.A \ S) + block L.toD S (L.D \ T)

variable {L} {err : ℕ}

theorem price_sum (h : L.Valid err) (x : ℕ) :
    (∑ z ∈ L.D, L.toD x z) = 3 * L.aout x + 2 * L.hitsJ x := by
  have he : (L.D.filter (fun z => z ∈ L.J)) = L.J :=
    filter_mem_eq_inter.trans (inter_eq_right.mpr h.Jsub)
  simp only [toD,price,mark,add_mul,mul_assoc,ite_mul,one_mul,zero_mul,
    sum_add_distrib,← mul_sum,← sum_filter,he,aout,hitsJ]

theorem price_A (h : L.Valid err) {x : ℕ} (hx : x ∈ L.A) :
    L.costA x + (∑ z ∈ L.D, L.toA z x) ≤
      L.giveA x + ∑ z ∈ L.D, L.toD x z := by
  rw [price_sum h]
  simp only [costA,extra,giveA,toA,← mul_sum]
  have hc := h.acap x hx
  by_cases hs : x ∈ L.sa
  · rw [show mark L.sa x = 1 by simp [mark,hs]]
    omega
  have ht := h.apos x hx hs
  by_cases h₁ : L.aout x = 1
  · have hm : x ∈ L.singles := mem_filter.mpr ⟨hx,hs,h₁⟩
    rw [show mark L.singles x = 1 by simp [mark,hm]]
    omega
  by_cases h₂ : L.aout x = 2
  · by_cases hm : x ∈ L.pairs
    · rw [show mark L.pairs x = 1 by simp [mark,hm]]
      omega
    have hu : 1 ≤ L.hitsJ x := to_J h hx hs h₂ hm
    omega
  omega

theorem price_D (h : L.Valid err) {z : ℕ} (hz : z ∈ L.D) :
    L.costD z + (∑ x ∈ L.A, L.toD x z) ≤
      L.giveD z + ∑ x ∈ L.A, L.toA z x := by
  simp only [costD,giveD,toD,toA,← mul_sum]
  have hc := Nat.mul_le_mul_left (L.price z) (h.dcap z hz)
  rw [mul_add] at hc
  have hh : L.price z * 4 + 8 * mark L.outsideGJ z ≤
      20 * mark L.sd z + 4 * L.dout z := by
    have hd : z ∉ L.sd → 3 ≤ L.dout z ∧ (z ∉ L.G → 5 ≤ L.dout z) :=
      h.dlow z hz
    by_cases hg : z ∈ L.G
    · have hj := disjoint_left.mp h.disjoint hg
      simp [price,mark,outsideGJ,hg,hj]
      split <;> grind
    by_cases hj : z ∈ L.J <;> simp [price,mark,outsideGJ,hg,hj,hz] <;> split <;> grind
  unfold dout at hh
  omega

theorem cross_split {S T U V : Finset ℕ} (f : ℕ → ℕ → ℕ) (hs : S ⊆ U) (ht : T ⊆ V) :
    (∑ j ∈ T, ∑ i ∈ U, f i j) = block f (U \ S) T + block f S T ∧
    block f S V = block f S (V \ T) + block f S T := by
  unfold block
  constructor
  · rw [sum_comm, sum_sdiff hs]
  · rw [← sum_add_distrib]
    exact sum_congr rfl fun _ _ => (sum_sdiff ht).symm

/-- Contributions within the cut cancel exactly. Both crossing directions
are retained, including repeated prime factors. -/
theorem weighted_cut (h : L.Valid err) {S T : Finset ℕ} (hs : S ⊆ L.A) (ht : T ⊆ L.D) :
    (∑ x ∈ S, L.costA x) + (∑ z ∈ T, L.costD z) + L.enter S T ≤
      (∑ x ∈ S, L.giveA x) + (∑ z ∈ T, L.giveD z) + L.leave S T := by
  have ha := sum_le_sum fun x hx => price_A h (hs (x := x) hx)
  have hd := sum_le_sum fun z hz => price_D h (ht (x := z) hz)
  obtain ⟨a₁,a₂⟩ := cross_split L.toA ht hs
  obtain ⟨d₁,d₂⟩ := cross_split L.toD hs ht
  rw [sum_add_distrib,sum_add_distrib,a₁] at ha
  rw [sum_add_distrib,sum_add_distrib,d₁] at hd
  unfold enter leave
  unfold block at *
  omega

end
end UpwardOrder.Quintic.Layer
end

-- === Section: QuinticMatching ===
section
/- A shared column forces an exact square identity. The external p-adic
argument which bounds such collisions remains a hypothesis. -/
namespace UpwardOrder.Quintic
open Finset
open scoped Classical
noncomputable section

theorem shared_identity {u E F v w Y Z : ℤ} (hu : Prime u)
    (hy : 0 < Y) (hz : 0 < Z) (hne : Y ≠ Z)
    (h₁ : Y^2 = 4*E*u*v-3) (h₂ : Z^2 = 4*F*u*w-3) :
    ∃ t : ℤ, t ≠ 0 ∧ (Z = Y+t*u ∨ Z = -Y+t*u) ∧
      (2*t)^2 * (4*E*u*v-3) = (4*F*w-4*E*v-t^2*u)^2 := by
  have hd : u ∣ (Z-Y)*(Z+Y) := by
    refine ⟨4*F*w-4*E*v, ?_⟩
    linear_combination h₂ - h₁
  obtain ⟨t,ht⟩ : ∃ t : ℤ, Z = Y+t*u ∨ Z = -Y+t*u := by
    rcases hu.dvd_or_dvd hd with ⟨t, ht⟩|⟨t, ht⟩
    · exact ⟨t, Or.inl (by rw [mul_comm t u]; omega)⟩
    · exact ⟨t, Or.inr (by rw [mul_comm t u]; omega)⟩
  refine ⟨t, ?_, ht, ?_⟩
  · rintro rfl
    simp only [zero_mul, add_zero] at ht
    omega
  · rw [← h₁]
    rcases ht with h|h <;> rw [h] at h₂
    · have he : 4*F*w-4*E*v-t^2*u = 2*t*Y := by
        apply mul_left_cancel₀ hu.ne_zero
        linear_combination h₁ - h₂
      rw [he]; ring
    · have he : 4*F*w-4*E*v-t^2*u = -(2*t*Y) := by
        apply mul_left_cancel₀ hu.ne_zero
        linear_combination h₁ - h₂
      rw [he]; ring


namespace Layer
variable {L : Layer} {err : ℕ}

/-- Ordered arithmetic endpoints of every exceptional two-output row. -/
structure Ends (L : Layer) where
  left : ℕ → ℕ
  right : ℕ → ℕ
  exponent : ℕ → ℕ
  row : ∀ y ∈ L.pairs, left y ∈ L.G ∧ right y ∈ L.G ∧
    left y % 5 = 2 ∧ right y % 5 = 4 ∧
    y^2+y+1 = L.p^(exponent y)*left y*right y

theorem ends_exist (h : L.Valid err) : Nonempty (Ends L) := by
  have hh : ∀ x : ℕ, ∃ u v k : ℕ, x ∈ L.pairs → u ∈ L.G ∧ v ∈ L.G ∧
      u % 5 = 2 ∧ v % 5 = 4 ∧ x^2+x+1 = L.p^k*u*v := by
    intro x
    by_cases hx : x ∈ L.pairs
    · obtain ⟨ha,hs,ht,hg⟩ := mem_filter.mp hx
      obtain ⟨u,hu,v,hv,k,he,hm,hn,hi,hj,_⟩ := two_support h ha hs ht
      exact ⟨u,v,k,fun _ => ⟨hg u hu hi, hg v hv hj, hm, hn, he⟩⟩
    · exact ⟨0,0,0,fun hf => (hx hf).elim⟩
  choose u v k hk using hh
  exact ⟨⟨u,v,k,hk⟩⟩

namespace Ends
variable (E : Ends L)

def kept (N : ℕ) := L.pairs.filter fun y => N ≤ y

/-- Input from the paper's square obstruction. The two congruence classes
exclude cross collisions, so only like endpoints must be controlled. -/
def separated (N : ℕ) : Prop :=
  ∀ y ∈ kept (L := L) N, ∀ z ∈ kept (L := L) N, y ≠ z →
    E.left y ≠ E.left z ∧ E.right y ≠ E.right z

theorem discard (N : ℕ) :
    L.pairs.card ≤ (kept (L := L) N).card + N := by
  have hs : L.pairs ⊆ kept (L := L) N ∪ range N := by
    intro x hx
    rw [mem_union, mem_range]
    exact (lt_or_ge x N).imp_right (fun hn => mem_filter.mpr ⟨hx,hn⟩) |>.symm
  exact (card_le_card hs).trans ((card_union_le _ _).trans (by rw [card_range]))

variable {N : ℕ}

theorem endpoint_sum (h : E.separated N) (k : ℕ → ℕ) :
    ∑ y ∈ kept (L := L) N, (k (E.left y) + k (E.right y)) ≤
      ∑ u ∈ L.G, k u := by
  let S := kept (L := L) N
  have hs : ∀ y ∈ S, y ∈ L.pairs := fun _ hy => (mem_filter.mp hy).1
  have hl : Set.InjOn E.left S := by
    intro y hy z hz he
    exact by_contra fun hne => (h y hy z hz hne).1 he
  have hr : Set.InjOn E.right S := by
    intro y hy z hz he
    exact by_contra fun hne => (h y hy z hz hne).2 he
  have hd : Disjoint (S.image E.left) (S.image E.right) := by
    rw [Finset.disjoint_left]
    intro u hu hv
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hu
    obtain ⟨z,hz,he⟩ := mem_image.mp hv
    have := (E.row y (hs y hy)).2.2.1
    have := (E.row z (hs z hz)).2.2.2.1
    omega
  have hsub : S.image E.left ∪ S.image E.right ⊆ L.G := by
    intro u hu
    rcases mem_union.mp hu with hl'|hr'
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp hl'
      exact (E.row y (hs y hy)).1
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp hr'
      exact (E.row y (hs y hy)).2.1
  have hc := sum_le_sum_of_subset_of_nonneg (f := k) hsub (fun _ _ _ => Nat.zero_le _)
  rw [sum_union hd, sum_image hl, sum_image hr] at hc
  rw [sum_add_distrib]
  exact hc

theorem matching (h : E.separated N) : 2*L.pairs.card ≤ L.G.card + 2*N := by
  have hv := E.endpoint_sum h (fun _ => 1)
  simp only [sum_const, smul_eq_mul, mul_one] at hv
  have := discard (L := L) N
  omega


end Ends
end Layer
end
end UpwardOrder.Quintic
end

-- === Section: QuinticPrefix ===
section
namespace UpwardOrder.Quintic.Layer
open Finset
open scoped Classical
noncomputable section
variable (L : Layer)

/-- The crossing toll includes the original external edges entering the cut. -/
def toll (S T : Finset ℕ) :=
  (∑ x ∈ S, 4 * L.ext x) + (∑ z ∈ T, L.price z * L.ext z) + L.enter S T

def lowerClosed (S T : Finset ℕ) : Prop :=
  (∀ x ∈ S, ∀ z ∈ L.D, 0 < L.m x z → z ∈ T) ∧
  (∀ z ∈ T, ∀ x ∈ L.A, 0 < L.m z x → x ∈ S)

def straddlers (S T : Finset ℕ) :=
  (L.pairs \ S).filter fun y => ∀ z ∈ L.D, 0 < L.m y z → z ∈ T

variable {L} {err : ℕ}

theorem sum_marks (S T : Finset ℕ) : (∑ x ∈ S, mark T x) = (S ∩ T).card := by
  unfold mark
  rw [← sum_filter, filter_mem_eq_inter]
  simp

theorem lowerClosed.no_exit {S T : Finset ℕ} (hc : L.lowerClosed S T) : L.leave S T = 0 := by
  unfold leave block
  apply Nat.add_eq_zero_iff.mpr
  constructor
  · refine sum_eq_zero fun z hz => sum_eq_zero fun x hx => ?_
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    have he := Nat.eq_zero_of_not_pos fun hp => hn (hc.2 z hz x hx hp)
    simp [toA,he]
  · refine sum_eq_zero fun x hx => sum_eq_zero fun z hz => ?_
    obtain ⟨hz,hn⟩ := mem_sdiff.mp hz
    have he := Nat.eq_zero_of_not_pos fun hp => hn (hc.1 x hx z hz hp)
    simp [toD,he]

/-- The cut receives its own error allowance k for singles whose
assigned column is missing inside the cut. -/
theorem closed_bound (h : L.Valid err) {S T : Finset ℕ} (hs : S ⊆ L.A) (ht : T ⊆ L.D)
    (hc : L.lowerClosed S T) {k : ℕ}
    (hk : (S ∩ L.singles).card ≤ (T ∩ L.outsideGJ).card + k) :
    L.toll S T + (∑ x ∈ S, (L.aout x - 2)) + 2 * (∑ x ∈ S, L.extra x) +
      3 * (S ∩ L.singles).card ≤
      2 * (S ∩ L.pairs).card + 8 * (S ∩ L.sa).card + 20 * (T ∩ L.sd).card + 8*k := by
  have hh := weighted_cut h hs ht
  rw [hc.no_exit] at hh
  simp only [costA,costD,giveA,giveD,sum_add_distrib,← mul_sum,sum_marks] at hh
  rw [toll,← mul_sum]
  omega

/-- The stronger whole-layer inequality requires exactly the old validity
hypothesis. The second J-hit and every extra unit after the third cost two. -/
theorem enhanced_layer (h : L.Valid err) :
    3*L.incoming + L.ia + 2*(∑ z ∈ L.J, L.ext z) + L.H +
      2*(∑ x ∈ L.A, L.extra x) + 3*L.singles.card ≤
    2*L.pairs.card + 8*L.sa.card + 20*L.sd.card + 8*err := by
  have hc : L.lowerClosed L.A L.D := ⟨fun _ _ _ hz _ => hz,fun _ _ _ hx _ => hx⟩
  have hsing : L.singles ⊆ L.A := filter_subset _ _
  have hpair : L.pairs ⊆ L.A := filter_subset _ _
  have hout : L.outsideGJ ⊆ L.D := sdiff_subset
  have hk : (L.A ∩ L.singles).card ≤ (L.D ∩ L.outsideGJ).card + err := by
    rw [inter_eq_right.mpr hsing,inter_eq_right.mpr hout,outsideGJ,
      card_sdiff_of_subset (union_subset h.Gsub h.Jsub),card_union_of_disjoint h.disjoint]
    have := single_card h
    omega
  have he := closed_bound h (Subset.refl _) (Subset.refl _) hc hk
  rw [inter_eq_right.mpr hsing, inter_eq_right.mpr hpair] at he
  have hJ : ∑ z ∈ L.D, L.price z * L.ext z =
      3 * L.idIn + 2 * (∑ z ∈ L.J, L.ext z) := by
    have he' : L.D.filter (fun z => z ∈ L.J) = L.J :=
      filter_mem_eq_inter.trans (inter_eq_right.mpr h.Jsub)
    simp only [price,mark,add_mul,mul_assoc,ite_mul,one_mul,zero_mul,
      sum_add_distrib,← mul_sum,← sum_filter,he',idIn]
  rw [toll,hJ,← mul_sum] at he
  have ha : (L.A ∩ L.sa).card ≤ L.sa.card := card_le_card inter_subset_right
  have hd : (L.D ∩ L.sd).card ≤ L.sd.card := card_le_card inter_subset_right
  unfold incoming ia H
  omega

theorem straddler_cost {S T : Finset ℕ} (ht : T ⊆ L.D) :
    6*(L.straddlers S T).card ≤ L.enter S T := by
  have sub : L.straddlers S T ⊆ L.A \ S := by
    intro x hx
    obtain ⟨hp,hn⟩ := mem_sdiff.mp (mem_filter.mp hx).1
    exact mem_sdiff.mpr ⟨(mem_filter.mp hp).1,hn⟩
  have h₁ : ∑ _x ∈ L.straddlers S T, 6 ≤
      ∑ x ∈ L.straddlers S T, ∑ z ∈ T, L.toD x z := by
    refine sum_le_sum fun x hx => ?_
    obtain ⟨hm,hx'⟩ := mem_filter.mp hx
    have he : ∑ z ∈ T, L.m x z = 2 := by
      refine Eq.trans (sum_subset ht ?_) (mem_filter.mp (mem_sdiff.mp hm).1).2.2.1
      exact fun z hz hn => Nat.eq_zero_of_not_pos fun hp => hn (hx' z hz hp)
    calc
      6 = 3 * ∑ z ∈ T, L.m x z := by rw [he]
      _ ≤ _ := by
        rw [mul_sum]
        exact sum_le_sum fun z _ => Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  rw [sum_const,smul_eq_mul,Nat.mul_comm] at h₁
  exact h₁.trans ((sum_le_sum_of_subset sub).trans (Nat.le_add_left _ _))

theorem straddler_bound (h : L.Valid err) {S T : Finset ℕ} (hs : S ⊆ L.A) (ht : T ⊆ L.D)
    (hc : L.lowerClosed S T) {k : ℕ}
    (hk : (S ∩ L.singles).card ≤ (T ∩ L.outsideGJ).card + k) :
    3*(L.straddlers S T).card + (∑ x ∈ S, L.extra x) ≤
      (S ∩ L.pairs).card + 4*(S ∩ L.sa).card + 10*(T ∩ L.sd).card + 4*k := by
  have hb := closed_bound h hs ht hc hk
  have hq : 6*(L.straddlers S T).card ≤ L.enter S T := straddler_cost ht
  unfold toll at hb
  omega

/-- An injection into actual neighbours restricts to every lower set.
The abstract single_inj field of Layer.Valid alone does not say this. -/
def Attached (L : Layer) (k : ℕ) : Prop :=
  ∃ U : Finset ℕ, U ⊆ L.singles ∧ L.singles.card ≤ U.card + k ∧
    ∃ f : ℕ → ℕ, Set.InjOn f U ∧
      ∀ y ∈ U, f y ∈ L.outsideGJ ∧ 0 < L.m y (f y)

theorem Attached.local_count {k : ℕ} (hi : L.Attached k)
    {S T : Finset ℕ} (hc : L.lowerClosed S T) :
    (S ∩ L.singles).card ≤ (T ∩ L.outsideGJ).card + k := by
  obtain ⟨U,hu,he,f,hf,hm⟩ := hi
  have hsub : (S ∩ U).image f ⊆ T ∩ L.outsideGJ := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    obtain ⟨hy,hy'⟩ := mem_inter.mp hy
    obtain ⟨h₁,h₂⟩ := hm y hy'
    exact mem_inter.mpr ⟨hc.1 y hy (f y) (mem_sdiff.mp h₁).1 h₂,h₁⟩
  have hcard := card_le_card hsub
  rw [card_image_of_injOn (hf.mono (fun _ h => (mem_inter.mp h).2))] at hcard
  have hs : S ∩ L.singles ⊆ (S ∩ U) ∪ (L.singles \ U) := by
    intro y hy
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hy
    by_cases h : y ∈ U
    · exact mem_union_left _ (mem_inter.mpr ⟨h₁,h⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨h₂,h⟩)
  have hall := (card_le_card hs).trans (card_union_le _ _)
  rw [card_sdiff_of_subset hu] at hall
  omega

def below (V : Finset ℕ) (n : ℕ) := V.filter (· ≤ n)

theorem prefix_bound (h : L.Valid err) {k : ℕ} (hi : L.Attached k)
    (ha : ∀ x ∈ L.A, ∀ z ∈ L.D, 0 < L.m x z → z < x)
    (hd : ∀ z ∈ L.D, ∀ x ∈ L.A, 0 < L.m z x → x < z) (n : ℕ) :
    let S := below L.A n
    let T := below L.D n
    3*(L.straddlers S T).card + (∑ x ∈ S, L.extra x) ≤
      (S ∩ L.pairs).card + 4*(S ∩ L.sa).card + 10*(T ∩ L.sd).card + 4*k := by
  have hc : L.lowerClosed (below L.A n) (below L.D n) := by
    constructor
    · intro x hx z hz hp
      obtain ⟨hx,hle⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hz,(ha x hx z hz hp).le.trans hle⟩
    · intro z hz x hx hp
      obtain ⟨hz,hle⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨hx,(hd z hz x hx hp).le.trans hle⟩
  exact straddler_bound h (filter_subset _ _) (filter_subset _ _) hc (hi.local_count hc)

end
end UpwardOrder.Quintic.Layer
end

-- === Section: QuinticScale ===
section
/- Uniform counting for the log-scale matching. The paper's qualitative
p-adic facts enter as separation, small exponents and colour spacing. -/
namespace UpwardOrder.Quintic
open Finset
open scoped Classical
noncomputable section

/-- When matching colours cannot recur on a dyadic shell, the growth of
the first colour component bounds the whole counting function. -/
theorem dyadic_count (S : Finset ℕ) (w h tag : ℕ → ℕ) (K : ℕ)
    (hk : 0 < K) (ht : ∀ y ∈ S, tag y < 5)
    (he : ∀ y ∈ S, 10*K*(h y + 1) ≤ w y)
    (hg : ∀ y ∈ S, ∀ z ∈ S, w y ≤ 2*w z → w z ≤ 2*w y →
      h y = h z → tag y = tag z → y = z) (X : ℕ) :
    K*(S.filter fun y => w y ≤ X).card ≤ X := by
  induction X using Nat.strong_induction_on with
  | ind X ih =>
    by_cases hX : X = 0
    · subst X
      have hz : (S.filter fun y => w y ≤ 0) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro y hy
        obtain ⟨hy,hw⟩ := mem_filter.mp hy
        have hp : 0 < 10*K*(h y + 1) := by positivity
        exact (not_lt_of_ge hw) (hp.trans_le (he y hy))
      rw [hz,card_empty,mul_zero]
    have hi := ih (X/2) (by omega)
    let A := S.filter fun y => w y ≤ X/2
    let B := S.filter fun y => X/2 < w y ∧ w y ≤ X
    let code := fun y => 5*h y + tag y
    have hinj : Set.InjOn code B := by
      intro y hy z hz heq
      obtain ⟨hy,hy₁,hy₂⟩ := mem_filter.mp hy
      obtain ⟨hz,hz₁,hz₂⟩ := mem_filter.mp hz
      have := ht y hy
      have := ht z hz
      unfold code at heq
      exact hg y hy z hz (by omega) (by omega) (by omega) (by omega)
    have hs : B.image code ⊆ range (X/(2*K)) := by
      intro a ha
      obtain ⟨y, hy, rfl⟩ := mem_image.mp ha
      obtain ⟨hy,_,hw⟩ := mem_filter.mp hy
      rw [mem_range]
      have hcode : code y + 1 ≤ 5*(h y + 1) := by
        have := ht y hy
        unfold code
        omega
      apply Nat.le_div_iff_mul_le (by positivity : 0 < 2*K) |>.mpr
      calc
        (code y+1)*(2*K) ≤ 5*(h y+1)*(2*K) := Nat.mul_le_mul_right _ hcode
        _ = 10*K*(h y+1) := by ring
        _ ≤ X := (he y hy).trans hw
    have hc := card_le_card hs
    rw [card_image_of_injOn hinj,card_range] at hc
    have hb := (Nat.le_div_iff_mul_le (by positivity : 0 < 2*K)).mp hc
    rw [show B.card*(2*K) = 2*(K*B.card) by ring] at hb
    have hu : (S.filter fun y => w y ≤ X) ⊆ A ∪ B := by
      intro y hy
      obtain ⟨hy,hw⟩ := mem_filter.mp hy
      rw [mem_union]
      by_cases hq : w y ≤ X/2
      · exact Or.inl (mem_filter.mpr ⟨hy,hq⟩)
      · exact Or.inr (mem_filter.mpr ⟨hy,by omega,hw⟩)
    have hcard := Nat.mul_le_mul_left K ((card_le_card hu).trans (card_union_le A B))
    rw [mul_add] at hcard
    change K*A.card ≤ X/2 at hi
    omega

theorem low_high (S : Finset ℕ) (w : ℕ → ℕ) {a c : ℕ}
    (hc : 0 < c) (hsum : (∑ y ∈ S, w y) ≤ a)
    (hcount : ∀ X, 16*c*c*(S.filter fun y => w y ≤ X).card ≤ X) :
    c*S.card ≤ Nat.sqrt a := by
  let s := Nat.sqrt a
  let X := 8*c*s
  let A := S.filter fun y => w y ≤ X
  let B := S.filter fun y => X < w y
  have ha : 2*(c*A.card) ≤ s := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 8*c)
    rw [show 8*c*(2*(c*A.card)) = 16*c*c*A.card by ring]
    exact hcount X
  have hb : 2*(c*B.card) ≤ s := by
    have hs : B.card*(X+1) ≤ a := by
      have ht : (∑ _y ∈ B, (X+1)) ≤ ∑ y ∈ B, w y :=
        sum_le_sum fun _ hy => (mem_filter.mp hy).2
      rw [sum_const,smul_eq_mul] at ht
      exact ht.trans ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun _ _ _ => Nat.zero_le _)).trans hsum)
    have hh := Nat.lt_succ_sqrt' a
    change a < (s+1)^2 at hh
    by_cases hz : s = 0
    · rw [hz] at hh
      have hb' := Nat.mul_le_mul_left B.card (by omega : 1 ≤ X+1)
      rw [mul_one] at hb'
      rw [show B.card = 0 by omega, mul_zero,mul_zero,hz]
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 4*s)
    calc
      4*s*(2*(c*B.card)) = B.card * X := by unfold X; ring
      _ ≤ B.card * (X+1) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ a := hs
      _ ≤ 4*s*s := by nlinarith [show 1 ≤ s by omega]
  have hsplit : S.card ≤ A.card + B.card := by
    refine (card_le_card ?_).trans (card_union_le A B)
    intro x hx
    rw [mem_union]
    exact (le_or_gt (w x) X).imp (fun h => mem_filter.mpr ⟨hx,h⟩)
      (fun h => mem_filter.mpr ⟨hx,h⟩)
  have hm := Nat.mul_le_mul_left c hsplit
  rw [mul_add] at hm
  change c*S.card ≤ s
  omega



namespace Layer.Ends
variable {L : Layer} (E : Ends L) {N a c : ℕ}

/-- The input from the arithmetic and p-adic arguments at precision c.
The small-exponent threshold can depend on c. The tag is the index of
the product of the two fifth-root centres. -/
structure ScaleData (N a c : ℕ) where
  k : ℕ → ℕ
  tag : ℕ → ℕ
  hp : 1 < L.p
  matching : E.separated N
  large : ∀ u ∈ L.G, u < L.p ^ k u
  budget : (∑ u ∈ L.G, k u) ≤ a
  colours : ∀ y ∈ kept (L := L) N, tag y < 5
  small : ∀ y ∈ kept (L := L) N,
    10*(16*c*c)*(E.exponent y+1) ≤ Nat.log L.p y
  gap : ∀ y ∈ kept (L := L) N, ∀ z ∈ kept (L := L) N,
    Nat.log L.p y ≤ 2*Nat.log L.p z → Nat.log L.p z ≤ 2*Nat.log L.p y →
    E.exponent y = E.exponent z → tag y = tag z → y = z

theorem log_sum (d : E.ScaleData N a c) (hc : 0 < c) :
    (∑ y ∈ kept (L := L) N, Nat.log L.p y) ≤ a := by
  refine le_trans ?_ ((E.endpoint_sum d.matching d.k).trans d.budget)
  refine sum_le_sum fun y hy => ?_
  obtain ⟨hl,hr,_,_,he⟩ := E.row y (mem_filter.mp hy).1
  have hs := d.small y hy
  have hh : E.exponent y + 1 ≤ Nat.log L.p y := by
    have := Nat.mul_le_mul_right (E.exponent y+1)
      (by positivity : 0 < 10*(16*c*c))
    omega
  have hy' : y ≠ 0 := by
    intro hzero
    rw [hzero,Nat.log_zero_right] at hh
    omega
  have hpow := (Nat.pow_le_pow_right (by have := d.hp; omega : 0 < L.p)
    (show E.exponent y ≤ Nat.log L.p y by omega)).trans (Nat.pow_log_le_self L.p hy')
  have hprod : y < E.left y * E.right y := by
    by_contra! hn
    have ht := Nat.mul_le_mul hpow hn
    rw [← mul_assoc, ← he] at ht
    nlinarith
  have hrp := Nat.mul_lt_mul_of_lt_of_lt (d.large _ hl) (d.large _ hr)
  rw [← pow_add] at hrp
  exact (Nat.log_lt_of_lt_pow hy' (hprod.trans hrp)).le

theorem pairs_sqrt (d : E.ScaleData N a c) (hc : 0 < c) :
    c*L.pairs.card ≤ Nat.sqrt a + c*N := by
  have hcount := dyadic_count _ _ _ _ (16*c*c) (by positivity) d.colours d.small d.gap
  have hmain := low_high _ _ hc (E.log_sum d hc) hcount
  have hv := Nat.mul_le_mul_left c (discard (L := L) N)
  rw [mul_add] at hv
  omega


end Layer.Ends
end
end UpwardOrder.Quintic
end

-- === Section: QuinticChain ===
section
/- Iterate the layer estimate and isolate all analytic hypotheses
required for QUINTIC2 (7). -/
namespace UpwardOrder.Quintic
open Finset
open scoped Classical
noncomputable section

def geo : ℕ → ℕ
  | 0 => 0
  | n+1 => 7 * geo n + 1

theorem geo_spec (n : ℕ) : 6*geo n + 1 = 7^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, ← ih, geo]; ring

/-- The coefficient is the geometric sum, not a power per target. -/
theorem sweep (M : ℕ) (W I Z : ℕ → ℕ)
    (h : ∀ i < M, W (i+1) ≤ 7*W i + Z i ∧ I i ≤ 7*W i + Z i) :
    (∑ i ∈ range M, I i) ≤ geo M * (7*W 0 + ∑ i ∈ range M, Z i) := by
  induction M generalizing W I Z with
  | zero => simp [geo]
  | succ n ih =>
    have h0 := h 0 (Nat.succ_pos n)
    have ht := ih (fun i => W (i+1)) (fun i => I (i+1)) (fun i => Z (i+1))
      (fun i hi => h (i+1) (by omega))
    simp only [zero_add] at ht h0
    rw [sum_range_succ', sum_range_succ' Z, geo]
    have hb := Nat.mul_le_mul_left (geo n)
      (show 7*W 1 + (∑ i ∈ range n, Z (i+1)) ≤
        7*(7*W 0 + ((∑ i ∈ range n, Z (i+1)) + Z 0)) by omega)
    rw [show (7*geo n+1) * (7*W 0 + ((∑ i ∈ range n, Z (i+1)) + Z 0)) =
       geo n*(7*(7*W 0 + ((∑ i ∈ range n, Z (i+1)) + Z 0))) +
       (7*W 0 + ((∑ i ∈ range n, Z (i+1)) + Z 0)) by ring]
    omega


/-- Layer data. C bounds the initial cut, exceptional targets and the
two error allowances on each layer. The step field subtracts the mass
which becomes internal when a layer is included in the cut. -/
structure Chain (M C T : ℕ) where
  layer : ℕ → Layer
  W : ℕ → ℕ
  leave : ℕ → ℕ
  start : W 0 ≤ C
  target : T ≤ C + ∑ i ∈ range M, (layer i).incoming
  valid : ∀ i < M, (layer i).Valid C
  errors : ∀ i < M, (layer i).sa.card + (layer i).sd.card ≤ leave i + C
  boundary : ∀ i < M, leave i ≤ W i
  step : ∀ i < M, W (i+1) + leave i ≤ W i + (layer i).incoming

namespace Chain
variable {M C T : ℕ} (P : Chain M C T)

/-- Common bound for individual layer costs. -/
theorem capped (Z : ℕ → ℕ) (hc : ∀ i < M, 2*(P.layer i).pairs.card ≤ Z i) :
    3*T ≤ 3*C + geo M * (21*C + M*(28*C) + ∑ i ∈ range M, Z i) := by
  let cost := fun i => 28*C + Z i
  have hs : ∀ i < M, 3*P.W (i+1) ≤ 7*(3*P.W i) + cost i ∧
      3*(P.layer i).incoming ≤ 7*(3*P.W i) + cost i := by
    intro i hi
    have := Layer.layer_bound (P.valid i hi)
    have := P.errors i hi
    have := P.boundary i hi
    have := P.step i hi
    have := hc i hi
    unfold cost
    omega
  have hsum := sweep M (fun i => 3*P.W i) (fun i => 3*(P.layer i).incoming) cost hs
  rw [← mul_sum] at hsum
  simp only [cost,sum_add_distrib,sum_const,smul_eq_mul,card_range] at hsum
  have hin := Nat.mul_le_mul_left (geo M)
    (show 7*(3*P.W 0) + (M*(28*C) + ∑ i ∈ range M, Z i) ≤
        21*C + M*(28*C) + ∑ i ∈ range M, Z i by have := P.start; omega)
  have := P.target
  omega

theorem pair_total : 3*T ≤ 3*C + geo M *
    (21*C + M*(28*C) + 2*∑ i ∈ range M, (P.layer i).pairs.card) := by
  rw [mul_sum]
  exact P.capped _ (fun _ _ => le_rfl)

theorem matched_total (N : ℕ)
    (he : ∀ i < M, ∃ E : Layer.Ends (P.layer i), E.separated N) :
    3*T ≤ 3*C + geo M * (21*C + M*(28*C) +
      ((∑ i ∈ range M, (P.layer i).G.card) + M*(2*N))) := by
  have hh := P.capped (fun i => (P.layer i).G.card + 2*N) (by
    intro i hi
    obtain ⟨E,hE⟩ := he i hi
    exact E.matching hE)
  simpa only [sum_add_distrib,sum_const,card_range,smul_eq_mul] using hh

/-- Explicit finite version prior to passage to a limit. -/
theorem refined {a c N : ℕ} (hc : 0 < c)
    (he : ∀ i < M, ∃ E : Layer.Ends (P.layer i), Nonempty (E.ScaleData N a c)) :
    3*T ≤ 3*C + geo M * (21*C + M*(28*C) + M*(2*(Nat.sqrt a / c + N))) := by
  have hh := P.capped (fun _ => 2*(Nat.sqrt a / c + N)) (by
    intro i hi
    obtain ⟨E,⟨d⟩⟩ := he i hi
    have h := E.pairs_sqrt d hc
    have hle : (P.layer i).pairs.card - N ≤ Nat.sqrt a / c := by
      rw [Nat.le_div_iff_mul_le hc, mul_comm, Nat.mul_sub]
      omega
    omega)
  simpa only [sum_const,card_range,smul_eq_mul] using hh


end Chain


/-- Uniformity in the threshold is essential. No bound on the size
of a matching or the number of targets appears among these assumptions. -/
structure Family (M C : ℕ) (T a : ℕ → ℕ) where
  chain : ∀ n, Chain M C (T n)
  analytic : ∀ c : ℕ, 0 < c → ∃ N : ℕ, ∀ n, ∀ i < M,
    ∃ E : Layer.Ends ((chain n).layer i), Nonempty (E.ScaleData N (a n) c)

namespace Family
variable {M C : ℕ} {T a : ℕ → ℕ} (P : Family M C T a)

include P in
theorem uniform_sqrt (k : ℕ) :
    ∃ A : ℕ, ∀ n, A ≤ a n → k*T n ≤ Nat.sqrt (a n) := by
  let c := 4*k*geo M*M + 1
  have hc : 0 < c := Nat.succ_pos _
  obtain ⟨N,hN⟩ := P.analytic c hc
  let F := 3*C + geo M*(21*C + M*(28*C) + M*(2*N))
  refine ⟨(2*k*F)^2, ?_⟩
  intro n hn
  let s := Nat.sqrt (a n)
  have hF : 2*k*F ≤ s := Nat.le_sqrt'.mpr hn
  have ht : T n ≤ F + 2*geo M*M*(s/c) := by
    have hh := (P.chain n).refined hc (hN n)
    apply le_trans (show T n ≤ 3*T n by omega)
    refine hh.trans (le_of_eq ?_)
    unfold F s
    ring
  have hq : 2*k*(2*geo M*M*(s/c)) ≤ s := by
    rw [show 2*k*(2*geo M*M*(s/c)) = (4*k*geo M*M)*(s/c) by ring]
    exact (Nat.mul_le_mul_right _ (show 4*k*geo M*M ≤ c by unfold c; omega)).trans
      (Nat.mul_div_le s c)
  have hh := Nat.mul_le_mul_left (2*k) ht
  rw [mul_add, mul_assoc 2 k (T n)] at hh
  change k*T n ≤ s
  omega

open Filter Asymptotics

include P in
theorem little_o (ha : Tendsto a atTop atTop) :
    (fun n => (T n : ℝ)) =o[atTop] (fun n => Real.sqrt (a n : ℝ)) := by
  rw [isLittleO_iff]
  intro ε hε
  obtain ⟨k,hk⟩ := exists_nat_gt (1/ε)
  obtain ⟨A,hA⟩ := P.uniform_sqrt k
  filter_upwards [ha.eventually (eventually_ge_atTop A)] with n hn
  simp only [Real.norm_eq_abs, Nat.abs_cast, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hs : (k : ℝ)*T n ≤ Real.sqrt (a n) := by
    have hsq := Nat.le_sqrt'.mp (hA n hn)
    exact Real.le_sqrt_of_sq_le (by exact_mod_cast hsq)
  have h1 : (1 : ℝ) ≤ (k : ℝ)*ε := (div_lt_iff₀ hε).mp hk |>.le
  calc
    (T n : ℝ) = 1*T n := by ring
    _ ≤ ((k : ℝ)*ε)*T n := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = ε*((k : ℝ)*T n) := by ring
    _ ≤ ε * Real.sqrt (a n) := mul_le_mul_of_nonneg_left hs hε.le


end Family
end
end UpwardOrder.Quintic
end

-- === Section: QuinticWeightedChain ===
section
namespace UpwardOrder.Quintic
open Finset
noncomputable section

/-- The geometric sum with the unrounded layer multiplier. -/
def factorSum : ℕ → ℚ
  | 0 => 0
  | n+1 => 1 + (20/3)*factorSum n

theorem factorSum_spec (n : ℕ) :
    factorSum n = ∑ r ∈ range n, (20/3 : ℚ)^r := by
  induction n with
  | zero => simp [factorSum]
  | succ n ih =>
    rw [factorSum,ih,sum_range_succ',mul_sum]
    simp_rw [pow_succ',pow_zero]
    ring

/-- Later layers have smaller coefficients. The residual cost may be
negative. No positive-part relaxation is used during the sweep. -/
theorem signed_sweep (M : ℕ) (W I Z : ℕ → ℚ)
    (h : ∀ i < M, 3*W (i+1) ≤ 20*W i + Z i ∧ 3*I i ≤ 20*W i + Z i) :
    3*(∑ i ∈ range M, I i) ≤
      20*factorSum M*W 0 + ∑ i ∈ range M, factorSum (M-i)*Z i := by
  induction M generalizing W I Z with
  | zero => simp [factorSum]
  | succ n ih =>
    have ht := ih (fun i => W (i+1)) (fun i => I (i+1)) (fun i => Z (i+1))
      (fun i hi => h (i+1) (by omega))
    have hn : 0 ≤ factorSum n := by rw [factorSum_spec]; positivity
    obtain ⟨hw,hi⟩ := h 0 (by omega)
    have hx := mul_le_mul_of_nonneg_left hw hn
    rw [sum_range_succ',sum_range_succ' (fun i => factorSum (n+1-i)*Z i)]
    simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero,zero_add,factorSum] at ht ⊢
    linarith

def Layer.discount (L : Layer) : ℕ :=
  L.ia + 2*(∑ z ∈ L.J, L.ext z) + L.H + 2*(∑ x ∈ L.A, L.extra x) +
    3*L.singles.card + 12*L.sa.card

namespace Chain
variable {M C T : ℕ} (P : Chain M C T)

def residual (i : ℕ) : ℚ :=
  28*(C : ℚ) + 2*((P.layer i).pairs.card : ℚ) - ((P.layer i).discount : ℚ)

theorem weighted_step {i : ℕ} (hi : i < M) :
    3*(P.W (i+1) : ℚ) ≤ 20*(P.W i : ℚ) + P.residual i ∧
    3*((P.layer i).incoming : ℚ) ≤ 20*(P.W i : ℚ) + P.residual i := by
  have he := Layer.enhanced_layer (P.valid i hi)
  have herr := P.errors i hi
  have hbd := P.boundary i hi
  have hst := P.step i hi
  have aux (t : ℕ) (ht : 3*t + (P.layer i).discount ≤
      20*P.W i + (28*C + 2*(P.layer i).pairs.card)) :
      3*(t : ℚ) ≤ 20*(P.W i : ℚ) + P.residual i := by
    rw [residual,← add_sub_assoc,le_sub_iff_add_le]
    exact_mod_cast ht
  constructor <;> apply aux <;> unfold Layer.discount <;> omega

theorem weighted_total :
    3*(T : ℚ) ≤ 3*(C : ℚ) + 20*factorSum M*C +
      ∑ i ∈ range M, factorSum (M-i)*P.residual i := by
  have hs := signed_sweep M (fun i => P.W i) (fun i => (P.layer i).incoming) P.residual
    (fun _ hi => P.weighted_step hi)
  have ht : (T : ℚ) ≤ C + ∑ i ∈ range M, ((P.layer i).incoming : ℚ) := by
    exact_mod_cast P.target
  have hg : 0 ≤ factorSum M := by rw [factorSum_spec]; positivity
  have h₀ : (P.W 0 : ℚ) ≤ C := by exact_mod_cast P.start
  linarith [mul_le_mul_of_nonneg_left h₀ hg]

end Chain
end
end UpwardOrder.Quintic
end

end GoldbachCircleToolkit.OddPerfectUpwardOrder
