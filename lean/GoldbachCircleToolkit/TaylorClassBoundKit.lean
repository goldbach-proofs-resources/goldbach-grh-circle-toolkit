import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Nat.PrimeFin
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.Ring

/-!
# Counting residue classes from divisibility of Taylor coefficients

At an integer x, write P(x + q T) = b₀ + b₁ T + ⋯. For each prime
divisor p of q, assume every power of p dividing all bᵢ with i > 0
also divides b₀. An integer polynomial of positive degree d admits
at most d^ω(q) such residue classes modulo q, where ω(q) counts the
distinct prime factors of q.

One sufficient condition is an integer linear relation between the bᵢ
whose first weight is coprime to q. The weights can vary with x.

Original Lean formalization by catouse with OpenAI Codex, Apache-2.0.
-/

open Finset Polynomial

namespace GoldbachCircleToolkit.TaylorClassBound

variable {P : ℤ[X]} {S : Finset ℤ} {p n k d q r : ℕ} {x y : ℤ}

/-- At primes of q, any common prime power divisor of the positive-degree
coefficients of P(x + q T) divides the constant coefficient as well. -/
def Admissible (P : ℤ[X]) (q : ℕ) (x : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ q → ∀ n : ℕ,
    (∀ i : ℕ, 0 < i → (p:ℤ)^n ∣ (q:ℤ)^i * (taylor x P).coeff i) →
    (p:ℤ)^n ∣ P.eval x

/-- A relation with a unit weight on the constant term is sufficient. -/
theorem of_relation {w : ℕ → ℤ} (unit : IsCoprime (q:ℤ) (w 0))
    (eq : ∑ i ∈ range (n+1), w i * ((q:ℤ)^i * (taylor x P).coeff i) = 0) :
    Admissible P q x := by
  intro p _ dv j h
  have cop := unit.of_isCoprime_of_dvd_left (Int.natCast_dvd_natCast.mpr dv)
  apply (show IsCoprime ((p:ℤ)^j) (w 0) from cop.pow_left).dvd_of_dvd_mul_left
  rw [sum_range_succ',pow_zero,one_mul,taylor_coeff_zero] at eq
  rw [eq_neg_of_add_eq_zero_right eq]
  exact dvd_neg.mpr (dvd_sum fun i _ => dvd_mul_of_dvd_right (h _ (Nat.succ_pos i)) _)

/-- Passing to any divisor preserves the condition. -/
theorem Admissible.of_dvd (h : Admissible P q x) (dv : r ∣ q) : Admissible P r x := by
  intro p hp pr n hit
  apply h p hp (pr.trans dv) n
  exact fun i hi => (hit i hi).trans (mul_dvd_mul_right
    (pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr dv) i) _)

private def Below (p : ℕ) (x y : ℤ) : Prop :=
  ∀ n : ℕ, (p:ℤ)^n ∣ x → (p:ℤ)^n ∣ y

private theorem comparable (p : ℕ) (x y : ℤ) : Below p x y ∨ Below p y x := by
  by_cases h : Below p x y
  · exact Or.inl h
  unfold Below at h
  push Not at h
  obtain ⟨k,hx,hy⟩ := h
  right
  intro n hn
  rcases le_total n k with a|a
  · exact (pow_dvd_pow _ a).trans hx
  exact False.elim (hy ((pow_dvd_pow _ a).trans hn))

private theorem maximal_point (P : ℤ[X]) (p : ℕ) (live : S.Nonempty) :
    ∃ x ∈ S, ∀ y ∈ S, Below p (P.eval y) (P.eval x) := by
  induction S using Finset.induction_on with
  | empty => simp at live
  | @insert a S _ ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · subst S
      exact ⟨a,by simp,by simp [Below]⟩
    obtain ⟨x,hx,top⟩ := ih h
    rcases comparable p (P.eval a) (P.eval x) with e|e
    · refine ⟨x,mem_insert_of_mem hx,?_⟩
      intro y hy
      rcases mem_insert.mp hy with rfl|f
      · exact e
      exact top _ f
    refine ⟨a,mem_insert_self ..,?_⟩
    intro y hy n hn
    rcases mem_insert.mp hy with rfl|f
    · exact hn
    exact e n (top _ f n hn)

private theorem valuation (outside : ¬ (p:ℤ)^k ∣ y-x) :
    ∃ s : ℕ, s < k ∧ ∃ u : ℤ, y-x=(p:ℤ)^s*u ∧ ¬ (p:ℤ) ∣ u := by
  have ex : ∃ i : ℕ, ¬ (p:ℤ)^i ∣ y-x := ⟨k,outside⟩
  have low := Nat.find_min' ex outside
  have last := Nat.find_spec ex
  rcases e : Nat.find ex with _|s
  · simp [e] at last
  have hit := not_not.mp (Nat.find_min ex (by omega : s < Nat.find ex))
  obtain ⟨u,hu⟩ := hit
  refine ⟨s,by omega,u,hu,?_⟩
  intro h
  rw [e,pow_succ,hu] at last
  exact last (mul_dvd_mul_left _ h)


private theorem split_at (P : ℤ[X]) (x : ℤ) :
    C (P.eval x) + (X-C x) * (P /ₘ (X-C x)) = P := by
  rw [← modByMonic_X_sub_C_eq_C_eval]
  exact modByMonic_add_div P (X-C x)

private theorem higher_coeff (P Q : ℤ[X]) (e : C (P.eval x) + (X-C x)*Q=P)
    (y : ℤ) (i : ℕ) :
    (taylor y P).coeff (i+1) =
      (taylor y Q).coeff i + (y-x)*(taylor y Q).coeff (i+1) := by
  have h := congrArg (fun R => (taylor y R).coeff (i+1)) e
  simp only [map_add,taylor_C,taylor_mul,map_sub,taylor_X,add_mul,sub_mul,
    coeff_add,coeff_C_succ,coeff_sub,coeff_X_mul,coeff_C_mul] at h
  rw [←h]
  ring

/-- Dividing away an extremal point preserves the local condition away
from its residue class. Induction on n handles the linear term of the
translated product, in which the constant term of Q reappears. -/
private theorem descend (hp : p.Prime) (hk : 0 < k)
    (outside : ¬ (p:ℤ)^k ∣ y-x) (top : Below p (P.eval y) (P.eval x))
    (atY : Admissible P (p^k) y) :
    Admissible (P /ₘ (X-C x)) (p^k) y := by
  let Q := P /ₘ (X-C x)
  have splitQ : C (P.eval x)+(X-C x)*Q=P := split_at ..
  have e : (y-x)*Q.eval y=P.eval y-P.eval x := by
    have h := congrArg (eval y) splitQ
    simp only [eval_add,eval_C,eval_mul,eval_sub,eval_X] at h
    exact eq_sub_of_add_eq' h
  obtain ⟨s,sk,u,hu,un⟩ := valuation outside
  intro l hl lp n
  have same : l=p := (Nat.prime_dvd_prime_iff_eq hl hp).mp (hl.dvd_of_dvd_pow lp)
  subst l
  change (∀ i : ℕ, 0 < i → (p:ℤ)^n ∣ ((p^k:ℕ):ℤ)^i * (taylor y Q).coeff i) →
    (p:ℤ)^n ∣ Q.eval y
  simp only [Nat.cast_pow]
  induction n with
  | zero => simp
  | succ n ih =>
    intro h
    have prev := ih fun i hi => (pow_dvd_pow _ (Nat.le_succ n)).trans (h _ hi)
    have smaller (i : ℕ) : (p:ℤ)^n ∣ ((p:ℤ)^k)^i * (taylor y Q).coeff i := by
      cases i with
      | zero => simpa only [pow_zero,one_mul,taylor_coeff_zero] using prev
      | succ i => exact (pow_dvd_pow _ (Nat.le_succ n)).trans (h _ (Nat.succ_pos i))
    have hit : (p:ℤ)^(s+(n+1)) ∣ P.eval y := by
      apply atY p hp (dvd_pow_self _ hk.ne')
      rintro (_|i) hi
      · omega
      rw [Nat.cast_pow,higher_coeff P Q splitQ,mul_add]
      apply dvd_add
      · rw [pow_succ' ((p:ℤ)^k),mul_assoc,show s+(n+1)=s+1+n by omega,pow_add]
        exact mul_dvd_mul (pow_dvd_pow _ sk) (smaller i)
      rw [pow_add,mul_left_comm]
      exact mul_dvd_mul (Dvd.intro u hu.symm) (h _ hi)
    have diff := dvd_sub hit (top _ hit)
    rw [←e,hu,pow_add,mul_assoc] at diff
    have nz := pow_ne_zero s (Int.natCast_ne_zero.mpr hp.ne_zero)
    exact (Nat.prime_iff_prime_int.mp hp).pow_dvd_of_dvd_mul_left _ un
      ((mul_dvd_mul_iff_left nz).mp diff)


private theorem local_classes (hp : p.Prime) (hk : 0 < k) (nz : P ≠ 0)
    (deg : P.natDegree = d) (ok : ∀ x ∈ S, Admissible P (p^k) x) :
    (S.image (fun x => x % ((p^k:ℕ):ℤ))).card ≤ d := by
  induction d generalizing S P with
  | zero =>
    have empty : S = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => ?_
      have flat : P = C P.leadingCoeff := by
        rw [leadingCoeff,deg]
        exact eq_C_of_natDegree_eq_zero deg
      let n := P.leadingCoeff.natAbs
      have hit := ok x hx p hp (dvd_pow_self _ hk.ne') n
      have val : (p:ℤ)^n ∣ P.leadingCoeff := by
        have h : (p:ℤ)^n ∣ P.eval x := by
          apply hit
          intro i hi
          rw [flat,taylor_C,coeff_C_of_ne_zero hi.ne',mul_zero]
          exact dvd_zero _
        rwa [flat,eval_C] at h
      have cap := Int.natAbs_dvd_natAbs.mpr val
      rw [Int.natAbs_pow,Int.natAbs_natCast] at cap
      have big : n < p^n := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.two_le n)
      exact big.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr nz)) cap)
    simp [empty]
  | succ d ih =>
    rcases S.eq_empty_or_nonempty with h|live
    · simp [h]
    obtain ⟨x,hx,top⟩ := maximal_point P p live
    let M := ((p^k:ℕ):ℤ)
    let T := S.filter fun y => y % M ≠ x % M
    let Q := P /ₘ (X-C x)
    have dq : Q.natDegree = d := by
      unfold Q
      rw [natDegree_divByMonic _ (monic_X_sub_C _),natDegree_X_sub_C,deg,Nat.add_sub_cancel]
    have nq : Q ≠ 0 := by
      intro bad
      have eq : C (P.eval x)+(X-C x)*Q=P := split_at ..
      rw [bad,mul_zero,add_zero] at eq
      rw [←eq,natDegree_C] at deg
      omega
    have keep (y) (hy : y ∈ T) : Admissible Q (p^k) y := by
      obtain ⟨on,ne⟩ := mem_filter.mp hy
      have outside : ¬ (p:ℤ)^k ∣ y-x := by
        intro hit
        have h : M ∣ y-x := by simpa only [M,Nat.cast_pow] using hit
        exact ne (Int.modEq_iff_dvd.mpr h).symm
      exact descend hp hk outside (top _ on) (ok _ on)
    have sub : S.image (fun y => y % M) ⊆ insert (x % M) (T.image fun y => y % M) := by
      intro z hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      by_cases he : y % M = x % M
      · exact mem_insert.mpr (Or.inl he)
      exact mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr ⟨hy,he⟩))
    exact (card_le_card sub).trans ((card_insert_le ..).trans
      (Nat.add_le_add_right (ih nq dq keep) 1))

private theorem one_class (S : Finset ℤ) :
    (S.image (fun x => x % (1:ℤ))).card ≤ 1 := by
  simpa only [card_singleton] using card_le_card (show S.image (fun x => x % (1:ℤ)) ⊆ {0} by
    intro z h
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    simp)

private theorem combine_classes (S : Finset ℤ) {a b : ℕ} (cop : a.Coprime b) :
    (S.image (fun x => x % ((a*b:ℕ):ℤ))).card ≤
      (S.image (fun x => x % (a:ℤ))).card * (S.image (fun x => x % (b:ℤ))).card := by
  rw [Nat.cast_mul,←card_product]
  apply card_le_card_of_injOn (fun z : ℤ => (z % a,z % b))
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    dsimp only
    rw [Int.emod_emod_of_dvd x (dvd_mul_right ..),Int.emod_emod_of_dvd x (dvd_mul_left ..)]
    exact mem_product.mpr ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hx⟩
  intro x hx y hy eq
  have rel : x ≡ y [ZMOD (a:ℤ)*b] :=
    (Int.modEq_and_modEq_iff_modEq_mul (by simpa only [Int.natAbs_natCast] using cop)).mp
      (Prod.mk.inj eq)
  obtain ⟨u,_,rfl⟩ := mem_image.mp hx
  obtain ⟨v,_,rfl⟩ := mem_image.mp hy
  simpa only [Int.ModEq,Int.emod_emod] using rel

/-- The number of admissible classes modulo q is at most d^ω(q).
The leading coefficient and the discriminant are unrestricted. -/
theorem class_bound (degree : 0 < P.natDegree) (positive : 0 < q)
    (ok : ∀ x ∈ S, Admissible P q x) :
    (S.image (fun x => x % (q:ℤ))).card ≤ P.natDegree^q.primeFactors.card := by
  induction q using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => simpa using one_class S
  | prime_pow p n hp hn =>
    rw [Nat.primeFactors_prime_pow hn.ne' hp,card_singleton,pow_one]
    have nz : P ≠ 0 := by intro eq; rw [eq,natDegree_zero] at degree; omega
    exact local_classes hp hn nz rfl ok
  | coprime a b ha hb cop ihA ihB =>
    rw [cop.primeFactors_mul,card_union_of_disjoint
      ((Nat.disjoint_primeFactors (by omega) (by omega)).mpr cop),pow_add]
    exact (combine_classes S cop).trans (Nat.mul_le_mul
      (ihA (by omega) (fun x hx => (ok x hx).of_dvd (dvd_mul_right ..)))
      (ihB (by omega) (fun x hx => (ok x hx).of_dvd (dvd_mul_left ..))))


private theorem multiplier {g z : ℤ} (nz : g ≠ 0)
    (hit : ∀ p : ℕ, p.Prime → p ∣ q → ∀ j : ℕ, (p:ℤ)^j ∣ g → (p:ℤ)^j ∣ z) :
    ∃ b : ℤ, IsCoprime (q:ℤ) b ∧ g ∣ b*z := by
  let a := Int.gcd g z
  have ap : 0 < a := Int.gcd_pos_of_ne_zero_left _ nz
  obtain ⟨b,hb⟩ := Int.gcd_dvd_left g z
  change g=(a:ℤ)*b at hb
  refine ⟨b,?_,?_⟩
  · rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra ne
    obtain ⟨p,hp,dv⟩ := Nat.exists_prime_and_dvd ne
    have both := Int.natCast_dvd_natCast.mpr dv
    have pq := Int.natCast_dvd_natCast.mp (both.trans (Int.gcd_dvd_left ..))
    have pb := both.trans (Int.gcd_dvd_right ..)
    have out : ¬ (p:ℤ)^a ∣ (a:ℤ)-0 := by
      rw [sub_zero,← Nat.cast_pow,Int.natCast_dvd_natCast]
      exact fun f => (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.two_le a)).not_ge
        (Nat.le_of_dvd ap f)
    obtain ⟨s,_,u,hu,un⟩ := valuation out
    rw [sub_zero] at hu
    have div : (p:ℤ)^(s+1) ∣ g := by
      rw [hb,pow_succ]
      exact mul_dvd_mul (Dvd.intro u hu.symm) pb
    have c : (p:ℤ)^(s+1) ∣ a := Int.dvd_coe_gcd div (hit p hp pq _ div)
    rw [hu,pow_succ] at c
    exact un ((mul_dvd_mul_iff_left (pow_ne_zero s (Int.natCast_ne_zero.mpr hp.ne_zero))).mp c)
  have az : (a:ℤ) ∣ z := Int.gcd_dvd_right ..
  rw [hb,mul_comm]
  exact mul_dvd_mul_left _ az

/-- Equivalently, the coefficients of P(x + q T) satisfy an integral
linear relation with an invertible first weight modulo q. -/
theorem admissible_iff_relation (degree : 0 < P.natDegree) (positive : 0 < q) :
    Admissible P q x ↔ ∃ w : ℕ → ℤ, IsCoprime (q:ℤ) (w 0) ∧
      ∑ i ∈ range (P.natDegree+1), w i * ((q:ℤ)^i * (taylor x P).coeff i) = 0 := by
  refine ⟨fun h => ?_,fun ⟨_,u,e⟩ => of_relation u e⟩
  let f (i : ℕ) := (q:ℤ)^(i+1)*(taylor x P).coeff (i+1)
  let g := (range P.natDegree).gcd f
  have nz : g ≠ 0 := by
    apply Finset.gcd_ne_zero_iff.mpr
    refine ⟨P.natDegree-1,mem_range.mpr (by omega),?_⟩
    have np : P ≠ 0 := by intro e;rw [e,natDegree_zero] at degree;omega
    have lc : (taylor x P).coeff P.natDegree = P.leadingCoeff := by
      rw [← natDegree_taylor P x,coeff_natDegree,leadingCoeff_taylor]
    unfold f
    rw [Nat.sub_add_cancel degree,lc]
    exact mul_ne_zero (pow_ne_zero _ (Int.natCast_ne_zero.mpr positive.ne'))
      (leadingCoeff_ne_zero.mpr np)
  have localHit (p : ℕ) (hp : p.Prime) (dv : p ∣ q) (j : ℕ) (dj : (p:ℤ)^j ∣ g) :
      (p:ℤ)^j ∣ P.eval x := by
    apply h _ hp dv j
    rintro (_|i) hi
    · omega
    by_cases small : i < P.natDegree
    · exact dj.trans (Finset.gcd_dvd (f:=f) (mem_range.mpr small))
    rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor];omega :
      (taylor x P).natDegree < i+1),mul_zero]
    exact dvd_zero _
  obtain ⟨b,unit,a,ha⟩ := multiplier nz localHit
  obtain ⟨u,hg⟩ := Finset.gcd_eq_sum_mul (range P.natDegree) f
  have hga : b*P.eval x = (∑ i ∈ range P.natDegree, f i*u i)*a := ha.trans (by rw [←hg])
  let w : ℕ → ℤ := fun n => Nat.casesOn (motive:=fun _ => ℤ) n b (fun i => -(u i*a))
  refine ⟨w,unit,?_⟩
  rw [sum_range_succ',pow_zero,one_mul,taylor_coeff_zero]
  change (∑ i ∈ range P.natDegree, -(u i*a)*f i) + b*P.eval x = 0
  rw [hga,sum_mul,←sum_add_distrib]
  exact sum_eq_zero fun i _ => by ring

end GoldbachCircleToolkit.TaylorClassBound
