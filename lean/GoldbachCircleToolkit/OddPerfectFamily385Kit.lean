/-
Cubic-edge bounds (unconditional) and conditional Family-385 structural reductions
(sources, core, load, peeling, return, spectral, transfer, matching, and clean support)
for odd perfect number upward-order graphs.

Section breakdown (unconditional vs. conditional):
- **Unconditional sections / theorems**: `CubicEdges` (`cubic_density` and all order-3 edge
  bounds), `Family385Load` (`core_load`, etc.), and unconditional lemmas such as `clean_upper`.
- **Conditional sections / theorems** (taking explicit `Prop` hypotheses rather than axioms):
  - `Nagell` (open Nagell–Ljunggren equation): `Family385Sources` (`single_value`, ...),
    `Family385Core` (`core_bound`, `source_iff_core`, ...), `Family385Peel` (`extract`,
    `source_iff_expands`, ...).
  - `Beal` (open Beal conjecture): `no_high_power` in `Family385Input`.
  - `PrimeOrders`: `Family385Return` (`long_cover`, `return_count`, `high_return`, ...).
  - `EffectiveAbc` (open effective abc conjecture) and/or `EvenPowerEstimate`:
    `Family385Simple` (`abc_simple`, `even_simple`), `Family385Weight` (`abc_return`,
    `euler_return`, ...), `Family385Clean` (`large_simple`, `clean_shared`).
  - `Dihedral` (proposed extension) and `EvenPowerEstimate`: `Family385Spectral`,
    `Family385Transfer` (`charge`, `core_transfer`, `card_transfer`, `all_rows`), and
    `Family385Matching` (`local_transfer`).

Pure Mathlib + `OddPerfectUpwardOrderCoreKit`, zero external axioms.

Attribution: adapted from the contributor's own closed upstream PR
`CGandGameEngineLearner/goldbach-proofs#11347` (`Conjectures/OddPerfect/UpwardOrderUnconditional/CubicEdges.lean`
and `Family385*.lean`, Apache-2.0, see LICENSE). Full provenance lives in
`docs/attribution.d/OddPerfectFamily385Kit.md`.
-/

import Mathlib
import GoldbachCircleToolkit.OddPerfectUpwardOrderCoreKit

namespace GoldbachCircleToolkit.OddPerfectUpwardOrder

-- === Section: CubicEdges ===
section
/- Targets of order three. All bounds with D ≤ 4 also include the empty cases. -/

namespace UpwardOrder
open Finset
open scoped Classical
noncomputable section

variable {D n p q r : ℕ}

theorem cubic_dvd (e : edge D n p q) (hq : q.Prime) (hD : D ≤ 4) :
    q ∣ p^2 + p + 1 := by
  have hp := Nat.prime_of_mem_primeFactors (mem_filter.mp e.1).1
  have hlt := e.2.2.2.2.2
  have hd := (edge_three e hq hD).1
  have hpow : (p : ZMod q)^3 = 1 := hd ▸ pow_orderOf_eq_one (p : ZMod q)
  have hh : q ∣ p^3 - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ hp.pos),
      Nat.cast_pow, Nat.cast_one, hpow, sub_self]
  have he : p^3 - 1 = (p^2 + p + 1)*(p - 1) := by
    rw [Nat.mul_sub, mul_one]
    apply Nat.sub_eq_of_eq_add
    have : 1 ≤ p := hp.pos
    obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le this
    subst p
    ring_nf
    omega
  rw [he] at hh
  exact (hq.dvd_mul.mp hh).resolve_right (Nat.not_dvd_of_pos_of_lt
    (Nat.sub_pos_of_lt hp.one_lt) (by omega))

theorem cubic_unique (e : edge D n p q) (hq : q.Prime)
    (e' : edge D n p r) (hr : r.Prime) (hD : D ≤ 4) : q = r := by
  by_contra h
  have hd := ((Nat.coprime_primes hq hr).mpr h).mul_dvd_of_dvd_of_dvd
    (cubic_dvd e hq hD) (cubic_dvd e' hr hD)
  have hp := (Nat.prime_of_mem_primeFactors (mem_filter.mp e.1).1).pos
  have hl := Nat.le_of_dvd (by positivity) hd
  have hh : (p+1)*(p+1) ≤ q*r := Nat.mul_le_mul e.2.2.2.2.2 e'.2.2.2.2.2
  nlinarith

theorem cubic_targets_le_sources (hD : D ≤ 4) (n : ℕ) :
    (targets D n).card ≤ (sources D n).card := by
  let f := fun p => n.primeFactors.filter (edge D n p)
  rw [← Nat.mul_one (sources D n).card]
  refine le_trans (card_le_card ?_) (card_biUnion_le_card_mul (sources D n) f 1 ?_)
  · intro q hq
    obtain ⟨hm, p, e⟩ := mem_filter.mp hq
    exact mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨(mem_filter.mp e.1).1, q, hm, e⟩,
      mem_filter.mpr ⟨hm,e⟩⟩
  · intro p _
    refine card_le_one.mpr ?_
    intro q hq r hr
    obtain ⟨mq,eq⟩ := mem_filter.mp hq
    obtain ⟨mr,er⟩ := mem_filter.mp hr
    exact cubic_unique eq (Nat.prime_of_mem_primeFactors mq) er
      (Nat.prime_of_mem_primeFactors mr) hD

theorem cubic_target_mod (hD : D ≤ 4) (hq : q ∈ targets D n) : 3 ∣ q-1 := by
  obtain ⟨hm, _, e⟩ := mem_filter.mp hq
  exact (edge_three e (Nat.prime_of_mem_primeFactors hm) hD).2.2

theorem cubic_source_length (hD : D ≤ 4) (hp : p ∈ sources D n) :
    3 ∣ n.factorization p + 1 := by
  obtain ⟨_, _, hm, e⟩ := mem_filter.mp hp
  exact (edge_three e (Nat.prime_of_mem_primeFactors hm) hD).2.1

/-- Intersections consume one unit of the 3-adic valuation for each vertex. -/
theorem cubic_overlap (hD : D ≤ 4) (hn : n.Perfect) :
    (sources D n).card + (targets D n).card ≤ n.primeFactors.card + n.factorization 3 := by
  rw [← card_union_add_card_inter]
  refine Nat.add_le_add (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _)))
    (le_trans (card_le_card ?_) (aligned_count hn Nat.prime_three (by decide)))
  intro p hp
  obtain ⟨hs,ht⟩ := mem_inter.mp hp
  exact mem_filter.mpr ⟨(mem_filter.mp ht).1, cubic_target_mod hD ht, cubic_source_length hD hs⟩

theorem cubic_density (hD : D ≤ 4) (hn : n.Perfect) :
    2 * (targets D n).card ≤ n.primeFactors.card + n.factorization 3 := by
  have := cubic_overlap hD hn
  have := cubic_targets_le_sources hD n
  omega

def exceptional (n : ℕ) := n.primeFactors.filter fun p => Odd (n.factorization p)

def heavy (n : ℕ) := n.primeFactors.filter fun p =>
  3 ∣ p-1 ∧ Even (n.factorization p) ∧ 4 ≤ n.factorization p ∧
    ¬3 ∣ n.factorization p + 1

theorem cubic_cover (hD : D ≤ 4) (n : ℕ) :
    targets D n ⊆ (aligned n 3 ∪ exceptional n) ∪ heavy n := by
  intro q hq
  have hm := (mem_filter.mp hq).1
  have hr := cubic_target_mod hD hq
  obtain ⟨hp,hd,hn⟩ := Nat.mem_primeFactors.mp hm
  have ha := hp.factorization_pos_of_dvd hn hd
  by_cases hl : 3 ∣ n.factorization q + 1
  · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hm,hr,hl⟩))
  by_cases he : Even (n.factorization q)
  · refine mem_union_right _ (mem_filter.mpr ⟨hm,hr,he,?_,hl⟩)
    rw [Nat.even_iff] at he
    omega
  · exact mem_union_left _ (mem_union_right _
      (mem_filter.mpr ⟨hm, Nat.not_even_iff_odd.mp he⟩))

theorem cubic_high_exponents (hD : D ≤ 4) (ho : Odd n) (hn : n.Perfect) :
    (targets D n).card ≤ n.factorization 3 + 1 + (heavy n).card := by
  refine (card_le_card (cubic_cover hD n)).trans ((card_union_le _ _).trans ?_)
  exact Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add
    (aligned_count hn Nat.prime_three (by decide)) (odd_exponent_count ho hn))) _

end
end UpwardOrder
end

-- === Section: Family385Input ===
section
/- Statement interfaces only. The upstream references are in FAMILY385.md. -/
namespace UpwardOrder.Family385
open Finset Abc
noncomputable section

def rep (x m : ℕ) := ∑ j ∈ range m, x ^ j
def simple (N : ℕ) := ∏ p ∈ N.primeFactors with N.factorization p = 1, p

def Beal : Prop :=
  ∀ a b c x y z : ℕ, 0 < a → 0 < b → 0 < c →
    3 ≤ x → 3 ≤ y → 3 ≤ z → a ^ x + b ^ y = c ^ z →
    ∃ p : ℕ, Nat.Prime p ∧ p ∣ a ∧ p ∣ b ∧ p ∣ c

def PrimeOrders : Prop :=
  ∀ x m : ℕ, 2 ≤ x → 12 ≤ m → ∃ r : ℕ, r.Prime ∧
    ((rep x m).factorization r = 1 ∨ (rep x m).factorization r = 2)

def Nagell : Prop :=
  ∀ x y m k : ℕ, 1 < x → 1 < y → 2 < m → 2 ≤ k → rep x m = y ^ k →
    (x = 3 ∧ y = 11 ∧ m = 5 ∧ k = 2) ∨
    (x = 7 ∧ y = 20 ∧ m = 4 ∧ k = 2) ∨
    (x = 18 ∧ y = 7 ∧ m = 3 ∧ k = 3)

def EvenPowerEstimate : Prop :=
  ∀ x r : ℕ, 2 ≤ x → 1 ≤ r →
    (0.238 * (r : ℝ) - 9.84) * L x < L (simple (x^(2*r) - 1))

variable {x m d : ℕ}

theorem rep_pos (x : ℕ) (hm : 0 < m) : 0 < rep x m := by
  exact lt_of_lt_of_le (show 0 < x^0 by simp)
    (single_le_sum (f := fun i => x^i) (fun _ _ => Nat.zero_le _) (mem_range.mpr hm))

theorem rep_inc (hm : 1 < m) : StrictMono (fun x : ℕ => rep x m) := by
  intro x y h
  exact sum_lt_sum (fun i _ => Nat.pow_le_pow_left h.le i)
    ⟨1,mem_range.mpr hm,by simpa using h⟩

theorem rep_large (hx : 1 < x) (hm : 1 < m) : 1 < rep x m := by
  exact lt_of_lt_of_le (show 1 < x^1 by simpa)
    (single_le_sum (f := fun i => x^i) (fun _ _ => Nat.zero_le _) (mem_range.mpr hm))

private theorem rep_mul (hx : 1 < x) (m : ℕ) : rep x m * (x-1) = x^m - 1 :=
  geom_sum_mul_of_one_le hx.le _

theorem rep_dvd (hx : 1 < x) (hd : d ∣ m) : rep x d ∣ rep x m := by
  apply Nat.dvd_of_mul_dvd_mul_right (show 0 < x-1 by omega)
  rw [rep_mul hx, rep_mul hx]
  obtain ⟨k,rfl⟩ := hd
  simpa only [pow_mul,one_pow] using Nat.sub_dvd_pow_sub_pow (x^d) 1 k

theorem rep_odd (hx : Odd x) (hm : Odd m) : Odd (rep x m) := by
  rw [Nat.odd_iff] at hx hm ⊢
  have e : (x : ZMod 2) = 1 := by
    rw [← ZMod.natCast_mod x 2,hx,Nat.cast_one]
  have h : (rep x m : ZMod 2) = 1 := by
    simp only [rep,Nat.cast_sum,Nat.cast_pow,e,one_pow,sum_const,card_range,
      nsmul_eq_mul,mul_one]
    rw [← ZMod.natCast_mod m 2,hm,Nat.cast_one]
  simpa only [ZMod.val_natCast,ZMod.val_one] using congrArg ZMod.val h

theorem no_high_power (hb : Beal) (hx : 1 < x) (hm : 3 ≤ m)
    {y k : ℕ} (hk : 3 ≤ k) : rep x m * (x-1) ≠ y^k := by
  intro he
  have hp : 0 < y^k := he ▸ Nat.mul_pos (rep_pos x (by omega)) (Nat.sub_pos_of_lt hx)
  have hy : 0 < y := Nat.pos_of_ne_zero fun h => by
    rw [h,zero_pow (by omega : k ≠ 0)] at hp
    omega
  have eq : 1^3 + y^k = x^m := by
    rw [one_pow,← he,rep_mul hx]
    exact Nat.add_sub_of_le (Nat.one_le_pow _ _ hx.le)
  obtain ⟨p,pp,h,_⟩ := hb 1 y x 3 k m (by decide) hy (by omega) (by decide) hk hm eq
  exact pp.not_dvd_one h

end
end UpwardOrder.Family385
end

-- === Section: Family385Sources ===
section
namespace UpwardOrder.Family385
open Finset
open scoped Classical
noncomputable section

def S (l n : ℕ) := n.primeFactors.filter fun p => l ∣ n.factorization p + 1
def T (l n : ℕ) := n.primeFactors.filter fun q =>
  ∃ p ∈ S l n, q ∣ (p ^ (l - 1)).divisors.sum id
def supp (l p : ℕ) := (rep p l).primeFactors
def singles (l n : ℕ) := (S l n).filter fun p => (supp l p).card = 1

variable {n p q l : ℕ}

theorem row_pos (n p : ℕ) : 0 < row n p := rep_pos p (Nat.succ_pos _)

theorem row_into {r : ℕ} (hn : n.Perfect) (hp : p ∈ n.primeFactors)
    (hr : r ∈ (row n p).primeFactors) : r ∈ (2*n).primeFactors :=
  Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hr,
    (Nat.dvd_of_mem_primeFactors hr).trans (by
      rw [← perfect_rows hn]
      exact dvd_prod_of_mem (row n) hp),mul_ne_zero (by decide) hn.2.ne'⟩

theorem short_into (hp : p ∈ S l n) : rep p l ∣ row n p := by
  obtain ⟨h,hd⟩ := mem_filter.mp hp
  exact rep_dvd (Nat.prime_of_mem_primeFactors h).one_lt hd

theorem support_T (ho : Odd n) (hn : n.Perfect) (hl : Odd l)
    (hp : p ∈ S l n) : supp l p ⊆ T l n := by
  intro q hq
  have h := (mem_filter.mp hp).1
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hodd := (rep_odd (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors h)) hl).of_dvd_nat hd
  have he := row_into hn h (r := q) (Nat.mem_primeFactors.mpr
    ⟨Nat.prime_of_mem_primeFactors hq,hd.trans (short_into hp),(row_pos _ _).ne'⟩)
  rw [Nat.primeFactors_mul (by decide) hn.2.ne'] at he
  refine mem_filter.mpr ⟨(mem_union.mp he).resolve_left (fun hh => ?_),p,hp,?_⟩
  · have eq := (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hq)
      Nat.prime_two).mp (Nat.dvd_of_mem_primeFactors hh)
    exact hodd.not_two_dvd_nat (by rw [eq])
  · rw [Nat.sum_divisors_prime_pow (Nat.prime_of_mem_primeFactors h),
      Nat.sub_add_cancel hl.pos]
    exact hd

theorem support_pos (hl : 2 < l) (hp : p ∈ S l n) : 0 < (supp l p).card := by
  have h := rep_large (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).one_lt
    (show 1 < l by omega)
  obtain ⟨r,hr,hdiv⟩ := Nat.exists_prime_and_dvd (show rep p l ≠ 1 by omega)
  exact card_pos.mpr ⟨r,Nat.mem_primeFactors.mpr ⟨hr,hdiv,by omega⟩⟩

theorem single_value (nl : Nagell) (ho : Odd n) (hl : 2 < l) (hol : Odd l)
    (hp : p ∈ S l n) (he : supp l p = {q}) :
    rep p l = q ∨ (p = 3 ∧ q = 11 ∧ l = 5) := by
  have h := (mem_filter.mp hp).1
  have hpo := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors h)
  have hpp := (Nat.prime_of_mem_primeFactors h).one_lt
  have hq : q ∈ (rep p l).primeFactors := by change q ∈ supp l p; simp [he]
  have qp := Nat.prime_of_mem_primeFactors hq
  have hpos := (rep_pos p (by omega : 0 < l)).ne'
  have hk := qp.factorization_pos_of_dvd hpos (Nat.dvd_of_mem_primeFactors hq)
  have eq := Nat.prod_primeFactors_pow_factorization hpos
  unfold supp at he
  rw [he,prod_singleton] at eq
  by_cases hk1 : (rep p l).factorization q = 1
  · left
    rwa [hk1,pow_one] at eq
  rw [Nat.odd_iff] at hol hpo
  rcases nl p q l _ hpp qp.one_lt hl (by omega) eq with h1 | h2 | h3
  · exact Or.inr ⟨h1.1,h1.2.1,h1.2.2.1⟩
  · omega
  · omega

theorem same_single (nl : Nagell) (ho : Odd n) (hl : 2 < l) (hol : Odd l)
    {r : ℕ} (hp : p ∈ S l n) (hr : r ∈ S l n)
    (he : supp l p = {q}) (hf : supp l r = {q}) : p = r := by
  have small (x : ℕ) (h : x ∈ S l n) (e : rep x l = q) (hq : q = 11) (h5 : l = 5) : False := by
    rw [h5,hq] at e
    have ge := (rep_inc (by decide : 1 < 5)).monotone
      (Nat.prime_of_mem_primeFactors (mem_filter.mp h).1).two_le
    have hc : rep 2 5 = 31 := by decide
    change rep 2 5 ≤ rep x 5 at ge
    omega
  rcases single_value nl ho hl hol hp he with a|⟨a,b,c⟩ <;>
    rcases single_value nl ho hl hol hr hf with d|⟨d,f,g⟩
  · exact (rep_inc (by omega : 1 < l)).injective (a.trans d.symm)
  · exact (small p hp a f g).elim
  · exact (small r hr d b c).elim
  · exact a.trans d.symm

theorem single_count (nl : Nagell) (ho : Odd n) (hn : n.Perfect)
    (hl : 2 < l) (hol : Odd l) : (singles l n).card ≤ (T l n).card := by
  have aux (p : ℕ) (hp : p ∈ singles l n) : ∃ q, supp l p = {q} :=
    card_eq_one.mp (mem_filter.mp hp).2
  choose! f hf using aux
  apply card_le_card_of_injOn f
  · intro p hp
    exact support_T ho hn hol (mem_filter.mp hp).1 (by rw [hf p hp]; simp)
  · intro p hp r hr he
    exact same_single nl ho hl hol (mem_filter.mp hp).1 (mem_filter.mp hr).1
      (hf p hp) (by rw [hf r hr, he])

end
end UpwardOrder.Family385
end

-- === Section: Family385Core ===
section
namespace UpwardOrder.Family385
open Finset
open scoped Classical
noncomputable section

def hit (l n q : ℕ) := (S l n).filter fun p => q ∈ supp l p
def high (l n B : ℕ) := (T l n).filter fun q => B < (hit l n q).card
def core (l n B : ℕ) := (S l n).filter fun p =>
  2 ≤ (supp l p).card ∧ ∀ q ∈ supp l p, q < p ∧ B < (hit l n q).card

variable {l n q p : ℕ}

theorem cap (ho : Odd n) (hn : n.Perfect) (hq : q ∈ n.primeFactors) (l : ℕ) :
    (hit l n q).card ≤ n.factorization q := by
  have hp := Nat.prime_of_mem_primeFactors hq
  have h2 : ¬q ∣ 2 := fun h => ho.not_two_dvd_nat
    (by rw [← (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h]
        exact Nat.dvd_of_mem_primeFactors hq)
  have aux (p : ℕ) (h : p ∈ hit l n q) : q ∣ row n p :=
    (Nat.dvd_of_mem_primeFactors (mem_filter.mp h).2).trans (short_into (mem_filter.mp h).1)
  have hh := row_count hn hp (hit l n q)
    ((filter_subset _ _).trans (filter_subset _ _)) aux
  rwa [Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd h2,zero_add] at hh

theorem high_cap (ho : Odd n) (hn : n.Perfect) {B : ℕ} (hq : q ∈ high l n B) :
    B < n.factorization q :=
  (mem_filter.mp hq).2.trans_le (cap ho hn (mem_filter.mp (mem_filter.mp hq).1).1 l)

theorem root_eq (hp : p ∈ hit l n q) : (p : ZMod q)^l = 1 := by
  have pp := (Nat.prime_of_mem_primeFactors (mem_filter.mp (mem_filter.mp hp).1).1).one_lt
  have hd : q ∣ p^l - 1 := by
    rw [← rep_mul pp]
    exact dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors (mem_filter.mp hp).2) _
  rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub (Nat.one_le_pow _ _ pp.le),
    Nat.cast_pow,Nat.cast_one,sub_eq_zero] at hd
  exact hd

theorem up_bound (hl : 0 < l) (hq : q.Prime) (n : ℕ) :
    ((hit l n q).filter fun p => p ≤ q).card ≤ l-1 := by
  let : Fact q.Prime := ⟨hq⟩
  let U := (hit l n q).filter fun p => p ≤ q
  have spec (p : ℕ) (hp : p ∈ U) : p < q ∧ (p : ZMod q)^l = 1 := by
    obtain ⟨h,he⟩ := mem_filter.mp hp
    have hx := root_eq h
    refine ⟨lt_of_le_of_ne he (fun heq => ?_),hx⟩
    rw [heq,ZMod.natCast_self,zero_pow hl.ne'] at hx
    exact zero_ne_one hx
  have h1 : 1 ∉ U := fun h =>
    (Nat.prime_of_mem_primeFactors (mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).1).1).ne_one rfl
  have h (p : ℕ) (hp : p ∈ insert 1 U) : p < q ∧ (p : ZMod q)^l = 1 := by
    rcases mem_insert.mp hp with rfl|hu
    · exact ⟨hq.one_lt,by simp⟩
    exact spec p hu
  have hi : (insert 1 U).card ≤ l := by
    refine le_trans ?_ ((Polynomial.nthRoots l (1 : ZMod q)).toFinset_card_le.trans
      (Polynomial.card_nthRoots _ _))
    apply card_le_card_of_injOn (fun p : ℕ => (p : ZMod q))
    · exact fun p hp => Multiset.mem_toFinset.mpr ((Polynomial.mem_nthRoots hl).mpr (h p hp).2)
    · intro p hp r hr he
      simpa only [ZMod.val_natCast_of_lt (h p hp).1,ZMod.val_natCast_of_lt (h r hr).1]
        using congrArg ZMod.val he
  rw [card_insert_of_notMem h1] at hi
  exact Nat.le_sub_one_of_lt hi

theorem core_bound (nl : Nagell) (ho : Odd n) (hn : n.Perfect) (hl : 2 < l) (hol : Odd l)
    (B : ℕ) : (S l n).card ≤ (core l n B).card + (T l n).card * (l + B) := by
  let escape (q : ℕ) := if (hit l n q).card ≤ B then hit l n q
    else (hit l n q).filter fun p => p ≤ q
  have esc : ((T l n).biUnion escape).card ≤ (T l n).card * (l-1+B) := by
    apply card_biUnion_le_card_mul
    intro q hq
    dsimp only [escape]
    split
    · omega
    · have := up_bound (by omega : 0 < l) (Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1) n
      omega
  have sub : S l n ⊆ core l n B ∪ (singles l n ∪ (T l n).biUnion escape) := by
    intro p hp
    by_cases hs : (supp l p).card = 1
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hp,hs⟩))
    by_cases hall : ∀ q ∈ supp l p, q < p ∧ B < (hit l n q).card
    · have := support_pos hl hp
      exact mem_union_left _ (mem_filter.mpr ⟨hp,by omega,hall⟩)
    push Not at hall
    obtain ⟨q,hq,h⟩ := hall
    have hh : p ∈ hit l n q := mem_filter.mpr ⟨hp,hq⟩
    refine mem_union_right _ (mem_union_right _ (mem_biUnion.mpr
      ⟨q,support_T ho hn hol hp hq,?_⟩))
    dsimp only [escape]
    split
    · exact hh
    · exact mem_filter.mpr ⟨hh,le_of_not_gt fun e => by have := h e; omega⟩
  have hcount := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left ((card_union_le _ _).trans
      (Nat.add_le_add (single_count nl ho hn hl hol) esc)) _))
  have he : l+B = 1+(l-1+B) := by omega
  rwa [he, Nat.mul_add, Nat.mul_one]

-- The catalogue includes two unused let bindings. Preserve its bytes verbatim.
set_option linter.unusedVariables false in
theorem source_iff_core (nl : Nagell) (B : ℕ) :
    (by
  classical
  exact
    let sigma := fun m : ℕ => m.divisors.sum id
    let incoming := fun (n q : ℕ) => n.primeFactors.filter fun p =>
      p ≠ q ∧ q ∣ sigma (p ^ n.factorization p)
    let degree := fun (p q : ℕ) => orderOf (p : ZMod q)
    let sources := fun (l n : ℕ) =>
      n.primeFactors.filter fun p => l ∣ n.factorization p + 1
    let targets := fun (l n : ℕ) => n.primeFactors.filter fun q =>
      ∃ p ∈ sources l n, q ∣ sigma (p ^ (l - 1))
    ∀ l : ℕ, l.Prime → 2 < l → ∃ K : ℕ, 0 < K ∧
      ∀ n : ℕ, Odd n → n.Perfect → (sources l n).card ≤ K * ((targets l n).card + 1)) ↔
    ∀ l : ℕ, l.Prime → 2 < l → ∃ K : ℕ, 0 < K ∧
      ∀ n : ℕ, Odd n → n.Perfect → (core l n B).card ≤ K * ((T l n).card + 1) := by
  change (∀ l : ℕ, l.Prime → 2 < l → ∃ K : ℕ, 0 < K ∧
    ∀ n : ℕ, Odd n → n.Perfect → (S l n).card ≤ K * ((T l n).card + 1)) ↔ _
  constructor
  · intro h l hl h3
    obtain ⟨K,hK,hu⟩ := h l hl h3
    exact ⟨K,hK,fun n ho hn => (card_le_card (filter_subset _ _)).trans (hu n ho hn)⟩
  · intro h l hl h3
    obtain ⟨K,hK,hu⟩ := h l hl h3
    refine ⟨K+(l+B),by omega,?_⟩
    intro n ho hn
    apply (core_bound nl ho hn h3 (hl.odd_of_ne_two (by omega)) B).trans
    rw [Nat.add_mul, Nat.mul_comm (T l n).card]
    exact Nat.add_le_add (hu n ho hn) (Nat.mul_le_mul_left _ (Nat.le_succ _))

end
end UpwardOrder.Family385
end

-- === Section: Family385Load ===
section
namespace UpwardOrder.Family385
open Finset Abc
open scoped Classical
noncomputable section

variable {l n B q : ℕ}

theorem high_sub (l n B : ℕ) : high l n B ⊆ n.primeFactors :=
  (filter_subset _ _).trans (filter_subset _ _)

theorem core_sub (l n B : ℕ) : core l n B ⊆ n.primeFactors :=
  (filter_subset _ _).trans (filter_subset _ _)

theorem core_support (ho : Odd n) (hn : n.Perfect) (hol : Odd l)
    {p : ℕ} (hp : p ∈ core l n B) : (rep p l).primeFactors ⊆ high l n B := by
  obtain ⟨hs,_,hd⟩ := mem_filter.mp hp
  exact fun q hq => mem_filter.mpr ⟨support_T ho hn hol hs hq,(hd q hq).2⟩

theorem log_factor {a : ℕ} (ha : 0 < a) {U : Finset ℕ} (hu : a.primeFactors ⊆ U) :
    L a = ∑ r ∈ U, (a.factorization r : ℝ) * L r := by
  calc
    _ = L (∏ r ∈ a.primeFactors, r^a.factorization r) :=
      congrArg L (Nat.prod_primeFactors_pow_factorization ha.ne')
    _ = ∑ r ∈ a.primeFactors, (a.factorization r : ℝ) * L r := by
      unfold L
      rw [Nat.cast_prod,Real.log_prod]
      · simp only [Nat.cast_pow,Real.log_pow]
      intro r hr
      exact_mod_cast (pow_pos (Nat.prime_of_mem_primeFactors hr).pos (a.factorization r)).ne'
    _ = _ := by
      apply sum_subset hu
      intro r _ hr
      rw [← Nat.support_factorization,Finsupp.mem_support_iff] at hr
      simp [not_ne_iff.mp hr]

theorem core_valuation (ho : Odd n) (hn : n.Perfect) (hl : 0 < l)
    (hq : q ∈ n.primeFactors) (B : ℕ) :
    ∑ p ∈ core l n B, (rep p l).factorization q ≤ n.factorization q := by
  have he : ¬ q ∣ 2 := fun h => ho.not_two_dvd_nat
    (by rw [← (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hq) Nat.prime_two).mp h]
        exact Nat.dvd_of_mem_primeFactors hq)
  calc
    _ ≤ ∑ p ∈ core l n B, (row n p).factorization q := by
      apply sum_le_sum
      intro p hp
      exact (Nat.factorization_le_iff_dvd (rep_pos p hl).ne' (row_pos _ _).ne').mpr
        (short_into (mem_filter.mp hp).1) q
    _ ≤ ∑ p ∈ n.primeFactors, (row n p).factorization q :=
      sum_le_sum_of_subset_of_nonneg (core_sub _ _ _) (fun _ _ _ => Nat.zero_le _)
    _ = _ := by
      rw [← Nat.factorization_prod_apply (g := row n) (fun p _ => (row_pos n p).ne'),
        perfect_rows hn,Nat.factorization_mul (by decide) hn.2.ne',Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd he,zero_add]

theorem core_load (ho : Odd n) (hn : n.Perfect) (hol : Odd l) (B : ℕ) :
    ((l-1 : ℕ) : ℝ) * ∑ p ∈ core l n B, L p ≤
      ∑ q ∈ high l n B, (n.factorization q : ℝ) * L q := by
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ core l n B, ∑ q ∈ high l n B, ((rep p l).factorization q : ℝ) * L q := by
      apply sum_le_sum
      intro p hp
      have h := (Nat.prime_of_mem_primeFactors (core_sub l n B hp)).pos
      rw [← log_factor (rep_pos p hol.pos) (core_support ho hn hol hp),← lpow]
      apply lmono (pow_pos h _)
      exact single_le_sum (f := fun i => p^i) (fun _ _ => Nat.zero_le _)
        (mem_range.mpr (Nat.sub_lt hol.pos (by decide)))
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro q hq
      rw [← sum_mul]
      have h := high_sub l n B hq
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast core_valuation ho hn hol.pos h B)
        (lnonneg (Nat.prime_of_mem_primeFactors h).pos)

end
end UpwardOrder.Family385
end

-- === Section: Family385Peel ===
section
namespace UpwardOrder.Family385
open Finset
open scoped Classical
noncomputable section

def used (l : ℕ) (A : Finset ℕ) := A.biUnion (supp l)
def near (l : ℕ) (A C : Finset ℕ) := A.filter fun p => ∃ q ∈ C, q ∈ supp l p
def expands (l B : ℕ) (A : Finset ℕ) :=
  ∀ C ⊆ used l A, B * C.card ≤ (near l A C).card
def eligible (l n : ℕ) := core l n 0 \ T l n

variable {n l B : ℕ} {A F : Finset ℕ}

theorem used_mono (l : ℕ) (h : A ⊆ F) : used l A ⊆ used l F := by
  intro q hq
  obtain ⟨p,hp,he⟩ := mem_biUnion.mp hq
  exact mem_biUnion.mpr ⟨p,h hp,he⟩

theorem used_sub (ho : Odd n) (hn : n.Perfect) (hl : Odd l)
    (hs : A ⊆ eligible l n) : used l A ⊆ T l n := by
  intro q hq
  obtain ⟨p,hp,he⟩ := mem_biUnion.mp hq
  exact support_T ho hn hl (mem_filter.mp (mem_sdiff.mp (hs hp)).1).1 he

theorem peel (l B : ℕ) (F : Finset ℕ) :
    ∃ A ⊆ F, expands l B A ∧ F.card + B * (used l A).card ≤
      A.card + B * (used l F).card := by
  let score := fun R : Finset ℕ => R.card + B * ((used l F).card - (used l R).card)
  have hF : F ∈ F.powerset := mem_powerset.mpr Subset.rfl
  obtain ⟨A,ha,hmax⟩ := exists_max_image F.powerset score ⟨F,hF⟩
  have hs := mem_powerset.mp ha
  have hle := card_le_card (used_mono l hs)
  refine ⟨A,hs,?_,?_⟩
  · intro C hc
    let D := near l A C
    have hd : D ⊆ A := filter_subset _ _
    have hv : used l (A \ D) ⊆ used l A \ C := by
      intro q hq
      obtain ⟨p,hp,hq'⟩ := mem_biUnion.mp hq
      obtain ⟨hp',hn⟩ := mem_sdiff.mp hp
      exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨p,hp',hq'⟩,
        fun h => hn (mem_filter.mpr ⟨hp',q,h,hq'⟩)⟩
    have hw := card_le_card hv
    rw [card_sdiff_of_subset hc] at hw
    have hx := hmax (A \ D) (mem_powerset.mpr (sdiff_subset.trans hs))
    dsimp only [score] at hx
    rw [card_sdiff_of_subset hd] at hx
    have hl := card_le_card hc
    have hl' := card_le_card hd
    have hm := Nat.mul_le_mul_left B (show
        (used l F).card - (used l A).card + C.card ≤
        (used l F).card - (used l (A \ D)).card by omega)
    rw [Nat.mul_add] at hm
    change B*C.card ≤ D.card
    omega
  · have hu := hmax F hF
    dsimp only [score] at hu
    rw [Nat.sub_self,Nat.mul_zero,add_zero] at hu
    have he : B * (used l F).card = B * ((used l F).card - (used l A).card) +
        B * (used l A).card := by rw [← Nat.mul_add,Nat.sub_add_cancel hle]
    omega

theorem extract (nl : Nagell) (ho : Odd n) (hn : n.Perfect)
    (hl : 2 < l) (hol : Odd l) (B : ℕ) :
    ∃ A ⊆ eligible l n, expands l B A ∧
      (S l n).card + B * (used l A).card ≤ A.card + (l+1+B) * (T l n).card := by
  obtain ⟨A,ha,he,h⟩ := peel l B (eligible l n)
  refine ⟨A,ha,he,?_⟩
  have h1 := core_bound nl ho hn hl hol 0
  rw [Nat.add_zero,Nat.mul_comm] at h1
  have h2 : (core l n 0).card ≤ (eligible l n).card + (T l n).card := by
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro p hp
    by_cases he : p ∈ T l n
    · exact mem_union_right _ he
    exact mem_union_left _ (mem_sdiff.mpr ⟨hp,he⟩)
  have h3 := Nat.mul_le_mul_left B (card_le_card
    (used_sub ho hn hol (Subset.rfl : eligible l n ⊆ eligible l n)))
  rw [Nat.add_mul,Nat.add_mul,one_mul]
  omega

theorem source_iff_expands (nl : Nagell) (B : ℕ) :
    (∀ l : ℕ, l.Prime → 2 < l → ∃ K : ℕ, 0 < K ∧
      ∀ n : ℕ, Odd n → n.Perfect → (S l n).card ≤ K * ((T l n).card + 1)) ↔
    ∀ l : ℕ, l.Prime → 2 < l → ∃ K : ℕ, 0 < K ∧ ∀ n : ℕ, Odd n → n.Perfect →
      ∀ A ⊆ eligible l n, expands l B A → A.card ≤ K * ((T l n).card + 1) := by
  constructor
  · intro h l hp hl
    obtain ⟨K,hK,hu⟩ := h l hp hl
    refine ⟨K,hK,fun n ho hn A ha _ => (card_le_card ?_).trans (hu n ho hn)⟩
    exact ha.trans (sdiff_subset.trans (filter_subset _ _))
  · intro h l hp hl
    obtain ⟨K,hK,hu⟩ := h l hp hl
    refine ⟨K+(l+1+B),by omega,?_⟩
    intro n ho hn
    obtain ⟨A,ha,he,hc⟩ := extract nl ho hn hl (hp.odd_of_ne_two (by omega)) B
    have hle := hu n ho hn A ha he
    rw [Nat.add_mul,Nat.mul_succ (l+1+B)]
    omega

end
end UpwardOrder.Family385
end

-- === Section: Family385Return ===
section
namespace UpwardOrder.Family385
open Finset
open scoped Classical
noncomputable section

def feeds (n r : ℕ) := n.primeFactors.filter fun p => r ∣ row n p
def shared (n r : ℕ) : Prop := 2 ≤ (feeds n r).card
def ordinary (n : ℕ) (H : Finset ℕ) := H.filter fun p => Even (n.factorization p)
def exits (n : ℕ) (H : Finset ℕ) (r : ℕ) :=
  H.filter fun p => (row n p).factorization r = 1 ∨ (row n p).factorization r = 2

variable {n p r : ℕ} {H : Finset ℕ}

theorem no_loop (hp : p ∈ n.primeFactors) : ¬ p ∣ row n p := by
  intro hd
  have pp := Nat.prime_of_mem_primeFactors hp
  have ha : p ∣ p^(n.factorization p + 1) - 1 := by
    rw [← rep_mul pp.one_lt]
    exact dvd_mul_of_dvd_left hd _
  have hb : p ∣ p^(n.factorization p + 1) := by rw [pow_succ]; exact dvd_mul_left _ _
  exact pp.not_dvd_one ((Nat.dvd_sub_iff_right (Nat.one_le_pow _ _ pp.pos) hb).mp ha)

theorem in_n (ho : Odd n) (hn : n.Perfect) (hp : p ∈ n.primeFactors)
    (he : Even (n.factorization p)) (hr : r ∈ (row n p).primeFactors) : r ∈ n.primeFactors := by
  have heq := row_into hn hp hr
  have hodd : Odd (row n p) :=
    rep_odd (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)) (by
      rw [Nat.even_iff] at he
      rw [Nat.odd_iff]
      omega)
  rw [Nat.primeFactors_mul (by decide) hn.2.ne'] at heq
  apply (mem_union.mp heq).resolve_left
  intro h
  have he2 := (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hr)
    Nat.prime_two).mp (Nat.dvd_of_mem_primeFactors h)
  exact hodd.not_two_dvd_nat (he2 ▸ Nat.dvd_of_mem_primeFactors hr)

theorem unique_value (ho : Odd n) (hn : n.Perfect) (hr : r ∈ n.primeFactors)
    (hu : ¬shared n r) (hp : p ∈ feeds n r) :
    n.factorization r = (row n p).factorization r := by
  have h2 : ¬r ∣ 2 := fun h => ho.not_two_dvd_nat
    (by rw [← (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hr) Nat.prime_two).mp h]
        exact Nat.dvd_of_mem_primeFactors hr)
  calc
    _ = (2*n).factorization r := by
      rw [Nat.factorization_mul (by decide) hn.2.ne',Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd h2,zero_add]
    _ = ∑ x ∈ n.primeFactors, (row n x).factorization r := by
      rw [← perfect_rows hn,Nat.factorization_prod_apply (fun x _ => (row_pos n x).ne')]
    _ = _ := by
      apply sum_eq_single_of_mem p (mem_filter.mp hp).1
      intro x hx hne
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hd
      have hle : (feeds n r).card ≤ 1 := Nat.le_of_lt_succ (not_le.mp hu)
      exact hne (card_le_one.mp hle x (mem_filter.mpr ⟨hx,hd⟩) p hp)

theorem exit_mem (hs : H ⊆ n.primeFactors) (hr : r.Prime) (hp : p ∈ exits n H r) :
    p ∈ feeds n r := by
  obtain ⟨h,he⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hs h,(hr.dvd_iff_one_le_factorization (row_pos _ _).ne').mpr (by omega)⟩

theorem unique_exit (ho : Odd n) (hn : n.Perfect) (hs : H ⊆ n.primeFactors)
    (hr : r ∈ n.primeFactors) (hu : ¬shared n r) :
    (exits n H r).card ≤ if n.factorization r = 1 ∨ r ∈ S 3 n then 1 else 0 := by
  have sub : exits n H r ⊆ feeds n r :=
    fun _ hp => exit_mem hs (Nat.prime_of_mem_primeFactors hr) hp
  split
  · exact (card_le_card sub).trans (Nat.le_of_lt_succ (not_le.mp hu))
  · next h =>
    by_contra! hnz
    obtain ⟨p,hp⟩ := card_pos.mp hnz
    have hv := unique_value ho hn hr hu (sub hp)
    rcases (mem_filter.mp hp).2 with he | he
    · exact h (Or.inl (hv.trans he))
    · exact h (Or.inr (mem_filter.mpr ⟨hr,by rw [hv,he]⟩))

theorem long_cover (po : PrimeOrders) (ho : Odd n) (hn : n.Perfect)
    (hh : ∀ p ∈ H, p ∈ n.primeFactors ∧ Even (n.factorization p) ∧ 11 ≤ n.factorization p) :
    H ⊆ n.primeFactors.biUnion (exits n H) := by
  intro p hp
  obtain ⟨h,he,hl⟩ := hh p hp
  obtain ⟨r,hr,hv⟩ := po p (n.factorization p + 1) (Nat.prime_of_mem_primeFactors h).two_le
    (by omega)
  have hh' : p ∈ exits n H r := mem_filter.mpr ⟨hp,hv⟩
  have hrd := (mem_filter.mp (exit_mem (fun q hq => (hh q hq).1) hr hh')).2
  have hrr := in_n ho hn h he (Nat.mem_primeFactors.mpr ⟨hr,hrd,(row_pos _ _).ne'⟩)
  exact mem_biUnion.mpr ⟨r,hrr,hh'⟩

theorem return_count (po : PrimeOrders) (ho : Odd n) (hn : n.Perfect)
    (hh : ∀ p ∈ H, p ∈ n.primeFactors ∧ Even (n.factorization p) ∧ 11 ≤ n.factorization p) :
    H.card ≤ 1 + (S 3 n).card +
      ∑ r ∈ n.primeFactors with shared n r, (exits n H r).card := by
  have hss : H ⊆ n.primeFactors := fun p hp => (hh p hp).1
  have h := (card_le_card (long_cover po ho hn hh)).trans card_biUnion_le
  apply h.trans
  apply le_trans (b := (n.primeFactors.filter fun r => Odd (n.factorization r)).card +
    (S 3 n).card + ∑ r ∈ n.primeFactors with shared n r, (exits n H r).card)
  · rw [S,card_filter,card_filter,sum_filter,← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro r hr
    by_cases hs : shared n r
    · simp only [hs, ↓reduceIte]
      omega
    have hu := unique_exit ho hn hss hr hs
    simp only [S,mem_filter,hr,true_and] at hu
    simp only [Nat.odd_iff]
    split_ifs at hu ⊢ <;> omega
  · exact Nat.add_le_add_right (Nat.add_le_add_right (odd_exponent_count ho hn) _) _

theorem high_return (po : PrimeOrders) (ho : Odd n) (hn : n.Perfect) (l : ℕ) :
    (ordinary n (high l n 10)).card ≤ 1 + (S 3 n).card +
      ∑ r ∈ n.primeFactors with shared n r, (exits n (ordinary n (high l n 10)) r).card := by
  apply return_count po ho hn
  intro q hq
  obtain ⟨h,he⟩ := mem_filter.mp hq
  exact ⟨(mem_filter.mp (mem_filter.mp h).1).1,he,high_cap ho hn h⟩

end
end UpwardOrder.Family385
end

-- === Section: Family385Simple ===
section
namespace UpwardOrder.Family385
open Finset Abc OAI.NumberTheory.ABC.Effective
noncomputable section

variable {a b n x m : ℕ}

theorem simple_pos (a : ℕ) : 0 < simple a :=
  prod_pos fun _ h => (Nat.prime_of_mem_primeFactors (mem_filter.mp h).1).pos

theorem simple_lower (ha : 0 < a) :
    UniqueFactorizationMonoid.radical a ^ 2 ≤ simple a * a := by
  calc
    _ = ∏ p ∈ a.primeFactors, p ^ 2 := by
      simp only [Nat.radical_eq_prod_primeFactors, prod_pow]
    _ ≤ ∏ p ∈ a.primeFactors, (if a.factorization p = 1 then p else 1) * p ^ a.factorization p := by
      apply prod_le_prod
      intro p hp
      have pp := Nat.prime_of_mem_primeFactors hp
      have hf := pp.factorization_pos_of_dvd ha.ne' (Nat.dvd_of_mem_primeFactors hp)
      split
      · next h => rw [h,pow_one,sq]
      · rw [one_mul]
        exact Nat.pow_le_pow_right pp.pos (by omega)
    _ = _ := by
      rw [prod_mul_distrib,← Nat.prod_primeFactors_pow_factorization ha.ne']
      simp only [simple,prod_filter]

theorem simple_sum (a : ℕ) {U : Finset ℕ} (hu : a.primeFactors ⊆ U) :
    L (simple a) = ∑ p ∈ U, if a.factorization p = 1 then L p else 0 := by
  have e : (U.filter fun p => a.factorization p = 1) =
      (a.primeFactors.filter fun p => a.factorization p = 1) := by
    ext p
    simp only [mem_filter]
    refine ⟨fun h => ⟨?_,h.2⟩,fun h => ⟨hu h.1,h.2⟩⟩
    rw [← Nat.support_factorization,Finsupp.mem_support_iff,h.2]
    decide
  rw [← sum_filter,e]
  unfold simple L
  rw [Nat.cast_prod,Real.log_prod]
  intro p hp
  exact_mod_cast (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).ne_zero

theorem simple_le (ha : 0 < a) : simple a ≤ a :=
  Nat.le_of_dvd ha ((prod_dvd_prod_of_subset _ _ id (filter_subset _ _)).trans
    (Nat.prod_primeFactors_dvd a))

theorem simple_product (ha : 0 < a) (hb : 0 < b) :
    L (simple (a*b)) ≤ L (simple a) + L (simple b) := by
  let U := (a*b).primeFactors
  have hU : U = a.primeFactors ∪ b.primeFactors := Nat.primeFactors_mul ha.ne' hb.ne'
  rw [simple_sum (a*b) (U := U) (by exact Subset.rfl),
      simple_sum a (U := U) (by rw [hU]; exact subset_union_left),
      simple_sum b (U := U) (by rw [hU]; exact subset_union_right),← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  have h := lnonneg (Nat.prime_of_mem_primeFactors hp).pos
  rw [Nat.factorization_mul ha.ne' hb.ne',Finsupp.add_apply]
  split_ifs <;> first | omega | linarith

theorem abc_simple (abc : EffectiveAbc) {δ : ℝ} (hδ : 0 < δ) (hx : 1 < x) (m : ℕ) :
    ((1-2*δ) * (m+1 : ℝ) - 3) * L x - 2*L (cutoff δ) ≤ L (simple (rep x (m+1))) := by
  have h := rep_pos x (Nat.succ_pos m)
  have he : 1 + rep x (m+1) * (x-1) = x^(m+1) := by
    rw [rep_mul hx]
    exact Nat.add_sub_of_le (Nat.one_le_pow _ _ hx.le)
  have hlo := power_loss abc hx (by omega : 0 < m+1) he hδ
  rw [Nat.cast_succ] at hlo
  have hr := lmono (pow_pos (Nat.radical_pos _) _) (simple_lower h)
  rw [lpow,Nat.cast_ofNat,lmul (simple_pos _) h] at hr
  have hg := lmono (pow_pos (show 0 < x by omega) m)
    (show x^m ≤ rep x (m+1) from single_le_sum (f := fun j => x^j)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega)))
  rw [lpow] at hg
  linarith

theorem even_simple (em : EvenPowerEstimate) (hx : 1 < x) (hm : 1 ≤ m) :
    (0.238 * (m : ℝ) - 10.84) * L x < L (simple (rep x (2*m))) := by
  have h := em x m hx hm
  rw [← rep_mul hx] at h
  have ha : 0 < x-1 := by omega
  have hr := simple_product (rep_pos x (by omega : 0 < 2*m)) ha
  have hs := lmono (simple_pos (x-1)) ((simple_le ha).trans (Nat.sub_le _ _))
  linarith

end
end UpwardOrder.Family385
end

-- === Section: Family385Weight ===
section
namespace UpwardOrder.Family385
open Finset Abc OAI.NumberTheory.ABC.Effective
open scoped Classical
noncomputable section

def collision (n p : ℕ) : ℝ := ∑ r ∈ n.primeFactors with
  shared n r ∧ (row n p).factorization r = 1, L r
def lone (n p : ℕ) : ℝ := ∑ r ∈ n.primeFactors with
  ¬shared n r ∧ (row n p).factorization r = 1, L r
def price (n p : ℕ) (δ : ℝ) : ℝ :=
  ((1-2*δ) * ((n.factorization p : ℝ)+1) - 3) * L p - 2*L (cutoff δ)

variable {n p r : ℕ} {H : Finset ℕ}

theorem simple_split (n p : ℕ) : (∑ r ∈ n.primeFactors,
    if (row n p).factorization r = 1 then L r else 0) = collision n p + lone n p := by
  rw [collision,lone,sum_filter,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro r _
  by_cases h : shared n r <;> simp [h]

theorem one_feed (hp : p ∈ n.primeFactors) (hr : r ∈ n.primeFactors)
    (hv : (row n p).factorization r = 1) : p ∈ feeds n r := by
  have h := (Nat.prime_of_mem_primeFactors hr).dvd_iff_one_le_factorization
    (row_pos n p).ne'
  exact mem_filter.mpr ⟨hp,h.mpr hv.ge⟩

theorem lone_bound (ho : Odd n) (hn : n.Perfect) (hs : H ⊆ n.primeFactors) :
    ∑ p ∈ H, lone n p ≤ ∑ r ∈ n.primeFactors with n.factorization r = 1, L r := by
  simp only [lone,sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro r hr
  let W := H.filter fun p => ¬shared n r ∧ (row n p).factorization r = 1
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  change (W.card : ℝ)*L r ≤ _
  by_cases hnz : W.Nonempty
  · obtain ⟨p,hp⟩ := hnz
    have sub : W ⊆ feeds n r := by
      intro x hx
      exact one_feed (hs (mem_filter.mp hx).1) hr (mem_filter.mp hx).2.2
    have hu := (mem_filter.mp hp).2.1
    have hv := (unique_value ho hn hr hu (sub hp)).trans (mem_filter.mp hp).2.2
    have hle : W.card ≤ 1 := (card_le_card sub).trans (Nat.le_of_lt_succ (not_le.mp hu))
    have hpos := card_pos.mpr (show W.Nonempty from ⟨p,hp⟩)
    simp [hv,show W.card = 1 by omega]
  · rw [not_nonempty_iff_eq_empty.mp hnz]
    simp only [card_empty,Nat.cast_zero,zero_mul]
    split
    · exact lnonneg (Nat.prime_of_mem_primeFactors hr).pos
    · exact le_rfl

theorem abc_return (abc : EffectiveAbc) {δ : ℝ} (hd : 0 < δ)
    (ho : Odd n) (hn : n.Perfect) (hs : H ⊆ n.primeFactors) :
    ∑ p ∈ ordinary n H, price n p δ ≤
      (∑ p ∈ ordinary n H, collision n p) +
      ∑ r ∈ n.primeFactors with n.factorization r = 1, L r := by
  refine le_trans ?_ (add_le_add le_rfl (lone_bound ho hn ((filter_subset _ _).trans hs :
    ordinary n H ⊆ n.primeFactors)))
  unfold ordinary
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  obtain ⟨h,he⟩ := mem_filter.mp hp
  have hpp := hs h
  have hsub : (row n p).primeFactors ⊆ n.primeFactors := fun _ => in_n ho hn hpp he
  rw [← simple_split,← simple_sum _ hsub]
  exact abc_simple abc hd (Nat.prime_of_mem_primeFactors hpp).one_lt _

theorem euler_lone_zero (ho : Odd n) (hn : n.Perfect)
    (hp : p ∈ n.primeFactors) (he : Odd (n.factorization p)) : lone n p = 0 := by
  apply sum_eq_zero
  intro r hr
  obtain ⟨h,hu,hv⟩ := mem_filter.mp hr
  have ht := one_feed hp h hv
  have h1 := (unique_value ho hn h hu ht).trans hv
  have eq : p = r := card_le_one.mp (odd_exponent_count ho hn)
    p (mem_filter.mpr ⟨hp,he⟩) r (mem_filter.mpr ⟨h,by rw [h1]; decide⟩)
  exact (no_loop hp (eq.symm ▸ (mem_filter.mp ht).2)).elim

theorem euler_simple (ho : Odd n) (hn : n.Perfect)
    (hp : p ∈ n.primeFactors) (he : Odd (n.factorization p)) :
    L (simple (row n p)) ≤ L 2 + collision n p := by
  have hsub : (row n p).primeFactors ⊆ insert 2 n.primeFactors := by
    intro r hr
    have h := row_into hn hp hr
    rw [Nat.primeFactors_mul (by decide) hn.2.ne'] at h
    rcases mem_union.mp h with h|h
    · exact mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq
        (Nat.prime_of_mem_primeFactors hr) Nat.prime_two).mp (Nat.dvd_of_mem_primeFactors h)))
    · exact mem_insert_of_mem h
  have h2 : 2 ∉ n.primeFactors := fun h => ho.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors h)
  rw [simple_sum _ hsub,sum_insert h2,simple_split,euler_lone_zero ho hn hp he,add_zero]
  apply add_le_add _ le_rfl
  split
  · exact le_rfl
  · exact lnonneg (by decide)

theorem euler_return (em : EvenPowerEstimate) (ho : Odd n) (hn : n.Perfect)
    (hp : p ∈ n.primeFactors) (he : Odd (n.factorization p)) {m : ℕ}
    (hm : n.factorization p + 1 = 2*m) :
    (0.238 * (m : ℝ) - 10.84) * L p < L 2 + collision n p := by
  have h := euler_simple ho hn hp he
  change L (simple (rep p (n.factorization p + 1))) ≤ _ at h
  rw [hm] at h
  exact (even_simple em (Nat.prime_of_mem_primeFactors hp).one_lt (by omega)).trans_le h

end
end UpwardOrder.Family385
end

-- === Section: Family385Spectral ===
section
namespace UpwardOrder.Family385
open Finset Abc
open scoped Classical
noncomputable section

def low (m : ℕ) : ℝ := ∑ r ∈ m.primeFactors,
  if m.factorization r = 1 ∨ m.factorization r = 2 then L r else 0

/-- Proposed extension of eq:repunit, restricted to long odd lengths at odd primes.
It is a separate input, not the stated repunit theorem. -/
def Dihedral : Prop :=
  ∀ x m : ℕ, x.Prime → Odd x → Odd m → 14 ≤ m →
    ((0.146745 + 0.04202 - 1 / 6) * (m : ℝ) - 0.031) * L x -
      0.235 * low (x^m - 1) < 0.189

variable {a b x n p : ℕ}

theorem low_sum (a : ℕ) {U : Finset ℕ} (hu : a.primeFactors ⊆ U) :
    low a = ∑ r ∈ U, if a.factorization r = 1 ∨ a.factorization r = 2 then L r else 0 := by
  apply sum_subset hu
  intro r _ hr
  have he : a.factorization r = 0 := by
    rw [← Nat.support_factorization,Finsupp.mem_support_iff] at hr
    exact not_ne_iff.mp hr
  simp [he]

theorem low_le (ha : 0 < a) : low a ≤ L a := by
  apply le_trans _ (lr_le ha)
  have he : L (UniqueFactorizationMonoid.radical a) = ∑ r ∈ a.primeFactors, L r := by
    unfold L
    rw [Nat.radical_eq_prod_primeFactors, Nat.cast_prod, Real.log_prod]
    intro r hr
    exact_mod_cast (Nat.prime_of_mem_primeFactors hr).ne_zero
  rw [he]
  apply sum_le_sum
  intro r hr
  split
  · exact le_rfl
  · exact lnonneg (Nat.prime_of_mem_primeFactors hr).pos

theorem low_product (ha : 0 < a) (hb : 0 < b) : low (a*b) ≤ low a + low b := by
  let U := (a*b).primeFactors
  have hU : U = a.primeFactors ∪ b.primeFactors := Nat.primeFactors_mul ha.ne' hb.ne'
  rw [low_sum (a*b) (U := U) (by exact Subset.rfl),
      low_sum a (U := U) (by rw [hU]; exact subset_union_left),
      low_sum b (U := U) (by rw [hU]; exact subset_union_right),← sum_add_distrib]
  apply sum_le_sum
  intro r hr
  have h := lnonneg (Nat.prime_of_mem_primeFactors hr).pos
  rw [Nat.factorization_mul ha.ne' hb.ne',Finsupp.add_apply]
  split_ifs <;> first | omega | linarith

theorem log_half (hx : x.Prime) : (1 : ℝ)/2 ≤ L x := by
  apply le_trans _ (lmono (by decide : 0 < 2) hx.two_le)
  have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < (2:ℝ)⁻¹ by norm_num)
  rw [Real.log_inv] at h
  unfold L
  norm_num at h ⊢
  linarith

theorem odd_length_low (di : Dihedral) (hx : x.Prime) (ho : Odd x)
    (he : Even a) (ha : 64 ≤ a) :
    (a : ℝ) * L x / 20 ≤ low (rep x (a+1)) := by
  have hm : Odd (a+1) := by rw [Nat.even_iff] at he; rw [Nat.odd_iff]; omega
  have h := di x (a+1) hx ho hm (by omega)
  rw [← rep_mul hx.one_lt,Nat.cast_succ] at h
  have hpos := Nat.sub_pos_of_lt hx.one_lt
  have ht := low_product (rep_pos x (Nat.succ_pos a)) hpos
  have hl := (low_le hpos).trans (lmono hpos (Nat.sub_le x 1))
  have h1 := log_half hx
  have h2 := mul_le_mul_of_nonneg_right (show (64 : ℝ) ≤ a by exact_mod_cast ha)
    (lnonneg hx.pos)
  linarith

theorem even_length_low (em : EvenPowerEstimate) (hx : x.Prime) (he : Odd a)
    (ha : 160 ≤ a) : (a : ℝ) * L x / 20 ≤ L (simple (rep x (a+1))) := by
  obtain ⟨m,hm⟩ := he
  have eq : a+1 = 2*(m+1) := by omega
  rw [eq]
  have h := even_simple em hx.one_lt (Nat.succ_pos m)
  rw [Nat.cast_succ] at h
  have heq : (a:ℝ) = 2*(m:ℝ)+1 := by exact_mod_cast hm
  have h2 := mul_le_mul_of_nonneg_right (show (160 : ℝ) ≤ a by exact_mod_cast ha) (lnonneg hx.pos)
  linarith [congrArg (fun z => z * L x) heq, lnonneg hx.pos]

def lowOdd (n p : ℕ) : ℝ := ∑ r ∈ n.primeFactors,
  if (row n p).factorization r = 1 ∨ (row n p).factorization r = 2 then L r else 0

theorem simple_lowOdd (n p : ℕ) : collision n p + lone n p ≤ lowOdd n p := by
  rw [← simple_split]
  apply sum_le_sum
  intro r hr
  have h := lnonneg (Nat.prime_of_mem_primeFactors hr).pos
  split_ifs <;> first | omega | linarith

theorem all_rows (di : Dihedral) (em : EvenPowerEstimate)
    (ho : Odd n) (hn : n.Perfect) (hp : p ∈ n.primeFactors)
    (ha : 160 ≤ n.factorization p) :
    (n.factorization p : ℝ) * L p / 20 ≤ lowOdd n p +
      if Odd (n.factorization p) then L 2 else 0 := by
  have pp := Nat.prime_of_mem_primeFactors hp
  split
  · next he =>
    have h := euler_simple ho hn hp he
    have hl := simple_lowOdd n p
    rw [euler_lone_zero ho hn hp he,add_zero] at hl
    exact (even_length_low em pp he ha).trans
      (h.trans (by rw [add_comm]; exact add_le_add hl le_rfl))
  · next he =>
    have hev := Nat.not_odd_iff_even.mp he
    have sub : (row n p).primeFactors ⊆ n.primeFactors := fun _ => in_n ho hn hp hev
    rw [add_zero,lowOdd,← low_sum _ sub]
    exact odd_length_low di pp (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)) hev (by omega)

end
end UpwardOrder.Family385
end

-- === Section: Family385Transfer ===
section
namespace UpwardOrder.Family385
open Finset Abc
open scoped Classical
noncomputable section

def solo (n : ℕ) (H : Finset ℕ) := n.primeFactors.filter fun r =>
  ¬shared n r ∧ (exits n H r).Nonempty ∧
    (n.factorization r = 1 ∨ n.factorization r = 2)
def bill (n : ℕ) (H : Finset ℕ) : ℝ :=
  (∑ r ∈ solo n H, L r) +
    ∑ r ∈ n.primeFactors with shared n r, ((exits n H r).card : ℝ) * L r

variable {n l : ℕ} {H : Finset ℕ}

theorem low_account (ho : Odd n) (hn : n.Perfect) (hs : H ⊆ n.primeFactors) :
    ∑ p ∈ H, lowOdd n p = bill n H := by
  unfold lowOdd bill solo
  rw [sum_comm,sum_filter,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro r hr
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  change ((exits n H r).card : ℝ)*L r = _
  by_cases ht : shared n r
  · simp [ht]
  by_cases hne : (exits n H r).Nonempty
  · obtain ⟨p,hp⟩ := hne
    have sub : exits n H r ⊆ feeds n r :=
      fun _ hx => exit_mem hs (Nat.prime_of_mem_primeFactors hr) hx
    have hle : (exits n H r).card ≤ 1 :=
      (card_le_card sub).trans (Nat.le_of_lt_succ (not_le.mp ht))
    have hnz : (exits n H r).Nonempty := ⟨p,hp⟩
    have he := le_antisymm hle (card_pos.mpr hnz)
    have h12 : n.factorization r = 1 ∨ n.factorization r = 2 := by
      rw [unique_value ho hn hr ht (sub hp)]
      exact (mem_filter.mp hp).2
    simp [ht,hnz,h12,he]
  · simp [ht,not_nonempty_iff_eq_empty.mp hne]

theorem charge (di : Dihedral) (em : EvenPowerEstimate)
    (ho : Odd n) (hn : n.Perfect) (hs : H ⊆ n.primeFactors)
    (ha : ∀ q ∈ H, 160 ≤ n.factorization q) :
    ∑ q ∈ H, (n.factorization q : ℝ) * L q ≤ 20 * (bill n H + L 2) := by
  have hh := sum_le_sum (s := H) (fun q hq => all_rows di em ho hn (hs hq) (ha q hq))
  rw [sum_add_distrib,← sum_div,low_account ho hn hs,← sum_filter,sum_const,nsmul_eq_mul] at hh
  have hi : (H.filter fun q => Odd (n.factorization q)).card ≤ 1 :=
    (card_le_card (filter_subset_filter _ hs)).trans (odd_exponent_count ho hn)
  have hle := mul_le_mul_of_nonneg_right
    (show ((H.filter fun q => Odd (n.factorization q)).card : ℝ) ≤ 1 by exact_mod_cast hi)
    (lnonneg (by decide : 0 < 2))
  linarith

theorem core_transfer (di : Dihedral) (em : EvenPowerEstimate)
    (ho : Odd n) (hn : n.Perfect) (hol : Odd l) :
    ((l-1 : ℕ) : ℝ) * ∑ p ∈ core l n 159, L p ≤
      20 * (bill n (high l n 159) + L 2) :=
  (core_load ho hn hol 159).trans
    (charge di em ho hn (high_sub _ _ _) fun _ hq => high_cap ho hn hq)

theorem card_transfer (di : Dihedral) (em : EvenPowerEstimate)
    (ho : Odd n) (hn : n.Perfect) (hol : Odd l) :
    ((l-1 : ℕ) : ℝ) * (core l n 159).card ≤
      40 * (bill n (high l n 159) + L 2) := by
  have h := sum_le_sum (s := core l n 159) (fun _ hp =>
    log_half (Nat.prime_of_mem_primeFactors (core_sub _ _ _ hp)))
  rw [sum_const,nsmul_eq_mul] at h
  have hv := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) (l-1))
  linarith [core_transfer di em ho hn hol]

end
end UpwardOrder.Family385
end

-- === Section: Family385Matching ===
section
namespace UpwardOrder.Family385
open Finset Abc
open scoped Classical
noncomputable section

variable {n l B : ℕ} {A : Finset ℕ}

theorem distinct_sources (h : expands l B A) :
    ∃ f : (↥(used l A) × Fin B) → ℕ, Function.Injective f ∧
      ∀ i, f i ∈ A ∧ i.1.val ∈ supp l (f i) := by
  let t := fun i : (↥(used l A) × Fin B) => A.filter fun p => i.1.val ∈ supp l p
  suffices hh : ∀ s : Finset (↥(used l A) × Fin B), s.card ≤ (s.biUnion t).card by
    obtain ⟨f,hf,hf'⟩ := (all_card_le_biUnion_card_iff_exists_injective t).mp hh
    exact ⟨f,hf,fun i => mem_filter.mp (hf' i)⟩
  intro s
  let Y := s.image Prod.fst
  let C := Y.image Subtype.val
  have hc : C ⊆ used l A := by
    intro q hq
    obtain ⟨y,_,rfl⟩ := mem_image.mp hq
    exact y.property
  have he : C.card = Y.card := card_image_of_injective Y Subtype.val_injective
  have hc' : s ⊆ Y ×ˢ (univ : Finset (Fin B)) :=
    fun i hi => mem_product.mpr ⟨mem_image.mpr ⟨i,hi,rfl⟩,mem_univ _⟩
  have hd := card_le_card hc'
  rw [card_product,card_univ,Fintype.card_fin,← he,Nat.mul_comm] at hd
  refine (hd.trans (h C hc)).trans (card_le_card ?_)
  intro p hp
  obtain ⟨hp',q,hq,hdiv⟩ := mem_filter.mp hp
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hq
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hp',hdiv⟩⟩

theorem local_cap (ho : Odd n) (hn : n.Perfect) (hol : Odd l)
    (hs : A ⊆ eligible l n) (h : expands l B A)
    {q : ℕ} (hq : q ∈ used l A) : B ≤ n.factorization q := by
  have hc := h {q} (singleton_subset_iff.mpr hq)
  rw [card_singleton,Nat.mul_one] at hc
  apply le_trans hc
  refine le_trans (card_le_card ?_) (cap ho hn (mem_filter.mp (used_sub ho hn hol hs hq)).1 l)
  intro p hp
  obtain ⟨hp',r,hr,hd⟩ := mem_filter.mp hp
  obtain rfl := mem_singleton.mp hr
  exact mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp (hs hp')).1).1,hd⟩

theorem local_load (ho : Odd n) (hn : n.Perfect) (hol : Odd l)
    (hs : A ⊆ eligible l n) :
    ((l-1 : ℕ) : ℝ) * ∑ p ∈ A, L p ≤
      ∑ q ∈ used l A, (n.factorization q : ℝ) * L q := by
  have hA : A ⊆ core l n 0 := hs.trans sdiff_subset
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ A, ∑ q ∈ used l A, ((rep p l).factorization q : ℝ) * L q := by
      apply sum_le_sum
      intro p hp
      have h := (Nat.prime_of_mem_primeFactors (core_sub l n 0 (hA hp))).pos
      have sub : (rep p l).primeFactors ⊆ used l A :=
        fun _ hq => mem_biUnion.mpr ⟨p,hp,hq⟩
      rw [← log_factor (rep_pos p hol.pos) sub,← lpow]
      apply lmono (pow_pos h _)
      exact single_le_sum (f := fun i => p^i) (fun _ _ => Nat.zero_le _)
        (mem_range.mpr (Nat.sub_lt hol.pos (by decide)))
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro q hq
      rw [← sum_mul]
      have h := (mem_filter.mp (used_sub ho hn hol hs hq)).1
      apply mul_le_mul_of_nonneg_right _ (lnonneg (Nat.prime_of_mem_primeFactors h).pos)
      have hv := (sum_le_sum_of_subset_of_nonneg hA (fun _ _ _ => Nat.zero_le _)).trans
        (core_valuation ho hn hol.pos h 0)
      exact_mod_cast hv

theorem local_transfer (di : Dihedral) (em : EvenPowerEstimate)
    (ho : Odd n) (hn : n.Perfect) (hol : Odd l) (hs : A ⊆ eligible l n)
    (h : expands l 160 A) :
    ((l-1 : ℕ) : ℝ) * ∑ p ∈ A, L p ≤ 20 * (bill n (used l A) + L 2) :=
  (local_load ho hn hol hs).trans
    (charge di em ho hn ((used_sub ho hn hol hs).trans (filter_subset _ _))
      fun _ hq => local_cap ho hn hol hs h hq)

end
end UpwardOrder.Family385
end

-- === Section: Family385Clean ===
section
namespace UpwardOrder.Family385
open Finset Abc OAI.NumberTheory.ABC.Effective
open scoped Classical
noncomputable section

def threshold : ℕ := 16 + 16 * ⌈L (cutoff (1/8))⌉₊
def exceptional (n p : ℕ) := ∃ r ∈ n.primeFactors, ¬shared n r ∧
  (row n p).factorization r = 1

variable {n p q : ℕ}

theorem exceptional_unique (ho : Odd n) (hn : n.Perfect)
    (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors)
    (he : exceptional n p) (hf : exceptional n q) : p = q := by
  obtain ⟨r,hr,hu,hv⟩ := he
  obtain ⟨s,hs,hx,hy⟩ := hf
  have hi := one_feed hp hr hv
  have hj := one_feed hq hs hy
  have h1 := (unique_value ho hn hr hu hi).trans hv
  have h2 := (unique_value ho hn hs hx hj).trans hy
  have heq : r = s := card_le_one.mp (odd_exponent_count ho hn)
    r (mem_filter.mpr ⟨hr,by rw [h1]; decide⟩)
    s (mem_filter.mpr ⟨hs,by rw [h2]; decide⟩)
  subst s
  have hle : (feeds n r).card ≤ 1 := Nat.le_of_lt_succ (not_le.mp hu)
  exact card_le_one.mp hle p hi q hj

theorem clean_upper (ho : Odd n) (hn : n.Perfect)
    (hp : p ∈ n.primeFactors) (he : ¬exceptional n p) :
    L (simple (row n p)) ≤ L 2 + collision n p := by
  by_cases hx : Odd (n.factorization p)
  · exact euler_simple ho hn hp hx
  have sub : (row n p).primeFactors ⊆ n.primeFactors :=
    fun _ => in_n ho hn hp (Nat.not_odd_iff_even.mp hx)
  have h : lone n p = 0 := by
    apply sum_eq_zero
    intro r hr
    obtain ⟨hm,hu,hv⟩ := mem_filter.mp hr
    exact (he ⟨r,hm,hu,hv⟩).elim
  rw [simple_sum _ sub,simple_split,h,add_zero]
  exact le_add_of_nonneg_left (lnonneg (by decide))

theorem threshold_le {a : ℕ} (ha : threshold ≤ a) :
    16 + 16 * L (cutoff (1 / 8)) ≤ (a : ℝ) := by
  have h := Nat.le_ceil (L (cutoff (1/8)))
  unfold threshold at ha
  have hh : (16 : ℝ) + 16 * (⌈L (cutoff (1/8))⌉₊ : ℝ) ≤ a := by exact_mod_cast ha
  linarith

theorem large_simple (abc : EffectiveAbc) (hp : p.Prime) {a : ℕ} (ha : threshold ≤ a) :
    (a:ℝ)*L p / 2 + L p ≤ L (simple (rep p (a+1))) := by
  have h := abc_simple abc (by norm_num : (0:ℝ) < 1/8) hp.one_lt a
  have ht := mul_le_mul_of_nonneg_right (threshold_le ha) (lnonneg hp.pos)
  have hc : 0 ≤ L (cutoff (1/8)) := lnonneg (pow_pos (by decide : 0 < 3) _)
  have hu := mul_le_mul_of_nonneg_left (log_half hp) hc
  linarith [lnonneg hp.pos]

theorem clean_shared (abc : EffectiveAbc) (ho : Odd n) (hn : n.Perfect)
    (hp : p ∈ n.primeFactors) (he : ¬exceptional n p)
    (ha : threshold ≤ n.factorization p) :
    (n.factorization p : ℝ) ≤ 2 * (collision n p / L p) := by
  have pp := Nat.prime_of_mem_primeFactors hp
  have hl : (n.factorization p : ℝ)*L p / 2 + L p ≤ L (simple (row n p)) :=
    large_simple abc pp ha
  have hu := clean_upper ho hn hp he
  have hh := lmono (by decide : 0 < 2) pp.two_le
  rw [← mul_div_assoc,le_div_iff₀ (show 0 < L p by linarith [log_half pp])]
  linarith

theorem collision_nonneg (n p : ℕ) : 0 ≤ collision n p :=
  sum_nonneg fun _ h => lnonneg (Nat.prime_of_mem_primeFactors (mem_filter.mp h).1).pos

end
end UpwardOrder.Family385
end

end GoldbachCircleToolkit.OddPerfectUpwardOrder
