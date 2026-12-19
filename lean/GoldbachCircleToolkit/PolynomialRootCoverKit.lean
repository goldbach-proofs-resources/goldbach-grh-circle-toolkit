import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic.Ring

/-!
# Covering polynomial congruence roots by residue classes

For a nonconstant integer polynomial of degree d, let a be the absolute
value of its leading coefficient. Suppose all elements of a finite set S
are roots modulo a positive integer q. There is a divisor M of q with
q dividing a M^d such that S meets at most d^ω(q) residue classes modulo M.
Here ω(q) counts the distinct prime divisors. No squarefreeness or
coprimality assumption on the polynomial or modulus is needed.

The proof removes one residue class at a time at a prime power, then
combines the local covers. The interval bound uses only natural numbers.

Original Lean formalization by catouse with OpenAI Codex, Apache-2.0.
-/

open Finset Polynomial

namespace GoldbachCircleToolkit.PolynomialRootCover

variable {P : ℤ[X]} {S : Finset ℤ} {p n k d q : ℕ}

/-- Replace a factor outside the zero class modulo p^(k+1) by p^k
without losing divisibility of the product by p^n. -/
private theorem replace_factor (hp : p.Prime) {x y : ℤ}
    (outside : ¬ (p:ℤ)^(k+1) ∣ x) (hit : (p:ℤ)^n ∣ x*y) :
    (p:ℤ)^n ∣ (p:ℤ)^k*y := by
  have prime := Nat.prime_iff_prime_int.mp hp
  induction k generalizing x y with
  | zero =>
    rw [pow_zero,one_mul]
    rw [zero_add,pow_one] at outside
    exact prime.pow_dvd_of_dvd_mul_left n outside hit
  | succ k ih =>
    by_cases h : (p:ℤ) ∣ x
    · obtain ⟨z,rfl⟩ := h
      rw [pow_succ,mul_assoc]
      exact ih (x:=z) (fun hz => outside (by
        rw [pow_succ' _ (k+1)]
        exact mul_dvd_mul_left _ hz)) (by rwa [mul_left_comm,←mul_assoc])
    exact dvd_mul_of_dvd_right (prime.pow_dvd_of_dvd_mul_left n h hit) _

private theorem difference_eval (P : ℤ[X]) (x y : ℤ) :
    (y-x)*(P /ₘ (X-C x)).eval y = P.eval y-P.eval x := by
  have h := modByMonic_add_div P (X-C x)
  rw [modByMonic_X_sub_C_eq_C_eval] at h
  have e := congrArg (eval y) h
  simp only [eval_add,eval_C,eval_mul,eval_sub,eval_X] at e
  exact eq_sub_of_add_eq' e

private theorem local_bound (hp : p.Prime) (degree : P.natDegree = d) {w : ℤ}
    (small : ¬ (p:ℤ)^n ∣ w*P.leadingCoeff*((p:ℤ)^k)^d)
    (roots : ∀ x ∈ S,(p:ℤ)^n ∣ w*P.eval x) :
    (S.image (fun x => x % (p:ℤ)^(k+1))).card ≤ d := by
  induction d generalizing P S w with
  | zero =>
    have empty : S = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => small ?_
      have h := roots x hx
      have constant : P.eval x = P.leadingCoeff := by
        rw [leadingCoeff,degree]
        exact (congrArg (eval x) (eq_C_of_natDegree_eq_zero degree)).trans eval_C
      rwa [pow_zero,mul_one,←constant]
    simp [empty]
  | succ d ih =>
    rcases S.eq_empty_or_nonempty with h|⟨x,hx⟩
    · simp [h]
    let Q := P /ₘ (X-C x)
    let M := (p:ℤ)^(k+1)
    let T := S.filter fun y => y % M ≠ x % M
    have deg : Q.natDegree = d := by
      rw [show Q = P /ₘ (X-C x) from rfl,natDegree_divByMonic _ (monic_X_sub_C _),
        natDegree_X_sub_C,degree,Nat.add_sub_cancel]
    have nz : P.degree ≠ 0 := by
      intro h
      have z : P.natDegree ≤ 0 := natDegree_le_iff_degree_le.mpr (by rw [h];simp)
      omega
    have lead : Q.leadingCoeff = P.leadingCoeff := leadingCoeff_divByMonic_X_sub_C P nz x
    have left : ¬ (p:ℤ)^n ∣ ((p:ℤ)^k*w)*Q.leadingCoeff*((p:ℤ)^k)^d := by
      rw [lead]
      rw [show (p:ℤ)^k*w*P.leadingCoeff*((p:ℤ)^k)^d =
          w*P.leadingCoeff*((p:ℤ)^k)^(d+1) by ring]
      exact small
    have hit (y : ℤ) (hy : y ∈ T) : (p:ℤ)^n ∣ ((p:ℤ)^k*w)*Q.eval y := by
      obtain ⟨inS,ne⟩ := mem_filter.mp hy
      rw [mul_assoc]
      apply replace_factor hp (x:=y-x)
      · exact fun h => ne (Int.modEq_iff_dvd.mpr h).symm
      rw [mul_left_comm,show Q = P /ₘ (X-C x) from rfl,difference_eval,mul_sub]
      exact dvd_sub (roots y inS) (roots x hx)
    have sub : S.image (fun y => y % M) ⊆ insert (x % M) (T.image fun y => y % M) := by
      intro z hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      by_cases he : y % M = x % M
      · exact mem_insert.mpr (Or.inl he)
      exact mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr ⟨hy,he⟩))
    exact (card_le_card sub).trans ((card_insert_le ..).trans
      (Nat.add_le_add_right (ih deg left hit) 1))

/-- At a prime power, the occupied classes modulo p^(k+1) are bounded by
the degree whenever the leading term at p^k is nonzero modulo p^n. -/
theorem prime_power_bound (hp : p.Prime)
    (small : ¬ p^n ∣ P.leadingCoeff.natAbs * (p^k)^P.natDegree)
    (roots : ∀ x ∈ S,(p:ℤ)^n ∣ P.eval x) :
    (S.image (fun x => x % (p:ℤ)^(k+1))).card ≤ P.natDegree := by
  apply local_bound hp rfl (w:=1)
  · rw [one_mul]
    intro h
    have v := Int.natAbs_dvd_natAbs.mpr h
    exact small (by simpa only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] using v)
  simpa only [one_mul] using roots

private theorem one_class (S : Finset ℤ) :
    (S.image (fun x => x % (1:ℤ))).card ≤ 1 := by
  simpa only [card_singleton] using card_le_card (show S.image (fun x => x % (1:ℤ)) ⊆ {0} by
    intro z h
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    simp)

private theorem prime_cover (hp : p.Prime) (degree : 0 < P.natDegree)
    (roots : ∀ x ∈ S,(p:ℤ)^n ∣ P.eval x) :
    ∃ M : ℕ,M ∣ p^n ∧ p^n ∣ P.leadingCoeff.natAbs * M^P.natDegree ∧
      (S.image (fun x => x % (M:ℤ))).card ≤ P.natDegree := by
  let ok (j : ℕ) := p^n ∣ P.leadingCoeff.natAbs * (p^j)^P.natDegree
  have last : ok n := dvd_mul_of_dvd_right (dvd_pow_self _ degree.ne') _
  have ex : ∃ j,ok j := ⟨n,last⟩
  let j := Nat.find ex
  refine ⟨p^j,pow_dvd_pow _ (Nat.find_min' ex last),Nat.find_spec ex,?_⟩
  rw [Nat.cast_pow]
  rcases hj : j with _|k
  · rw [pow_zero]
    exact (one_class _).trans degree
  apply prime_power_bound hp _ roots
  exact Nat.find_min ex (show k < j by omega)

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

/-- Simultaneous cover for all the roots in S. The same M controls the
number of classes and the separation of different integers in a class. -/
theorem root_cover (degree : 0 < P.natDegree) (positive : 0 < q)
    (roots : ∀ x ∈ S,(q:ℤ) ∣ P.eval x) :
    ∃ M : ℕ,M ∣ q ∧ q ∣ P.leadingCoeff.natAbs * M^P.natDegree ∧
      (S.image (fun x => x % (M:ℤ))).card ≤ P.natDegree^q.primeFactors.card := by
  induction q using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one =>
    refine ⟨1,dvd_refl _,one_dvd _,?_⟩
    simpa using one_class S
  | prime_pow p n hp hn =>
    rw [Nat.primeFactors_prime_pow hn.ne' hp,card_singleton,pow_one]
    exact prime_cover hp degree (by simpa only [Nat.cast_pow] using roots)
  | coprime a b ha hb cop ihA ihB =>
    have ra (x) (hx : x ∈ S) : (a:ℤ) ∣ P.eval x :=
      (Nat.cast_dvd_cast (dvd_mul_right a b)).trans (roots x hx)
    have rb (x) (hx : x ∈ S) : (b:ℤ) ∣ P.eval x :=
      (Nat.cast_dvd_cast (dvd_mul_left b a)).trans (roots x hx)
    obtain ⟨m,ma,am,left⟩ := ihA (by omega) ra
    obtain ⟨l,lb,bl,right⟩ := ihB (by omega) rb
    refine ⟨m*l,Nat.mul_dvd_mul ma lb,?_,?_⟩
    · rw [mul_pow]
      exact cop.mul_dvd_of_dvd_of_dvd
        (am.trans (mul_dvd_mul_left _ (dvd_mul_right ..)))
        (bl.trans (mul_dvd_mul_left _ (dvd_mul_left ..)))
    rw [cop.primeFactors_mul,card_union_of_disjoint
      ((Nat.disjoint_primeFactors (by omega) (by omega)).mpr cop),pow_add]
    exact (combine_classes S ((cop.of_dvd_left ma).of_dvd_right lb)).trans
      (Nat.mul_le_mul left right)

variable {L : ℤ} {W : ℕ}

private theorem class_in_interval {M : ℕ} (pos : 0 < M) (rangeS : S ⊆ Icc L (L+W))
    (same : ∀ x ∈ S,∀ y ∈ S,x % (M:ℤ) = y % (M:ℤ)) :
    S.card ≤ W/M+1 := by
  rcases S.eq_empty_or_nonempty with h|live
  · simp [h]
  let a := S.min' live
  let f (i : ℕ) := a+(M:ℤ)*i
  have inc : S ⊆ (range (W/M+1)).image f := by
    intro x hx
    have lo : a ≤ x := min'_le _ _ hx
    obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp (show a ≡ x [ZMOD (M:ℤ)] from
      same _ (min'_mem S live) _ hx)
    have kp := nonneg_of_mul_nonneg_right ((sub_nonneg.mpr lo).trans hk.le)
      (Int.natCast_pos.mpr pos)
    have la : L ≤ a := (mem_Icc.mp (rangeS (min'_mem S live))).1
    have hi := (mem_Icc.mp (rangeS hx)).2
    have bound : k.toNat ≤ W/M := by
      rw [Nat.le_div_iff_mul_le pos,mul_comm]
      apply Int.ofNat_le.mp
      rw [Nat.cast_mul,Int.toNat_of_nonneg kp,←hk]
      omega
    exact mem_image.mpr ⟨k.toNat,mem_range.mpr (Nat.lt_succ_of_le bound),by
      rw [show f k.toNat = a+(M:ℤ)*k.toNat by rfl,Int.toNat_of_nonneg kp,←hk]
      omega⟩
  exact (card_le_card inc).trans (card_image_le.trans_eq (card_range _))

/-- An inclusive interval of width W contains at most floor(W/M)+1
members of each residue class in the cover. -/
theorem interval_cover (degree : 0 < P.natDegree) (positive : 0 < q)
    (rangeS : S ⊆ Icc L (L+W)) (roots : ∀ x ∈ S,(q:ℤ) ∣ P.eval x) :
    ∃ M : ℕ,0 < M ∧ M ∣ q ∧ q ∣ P.leadingCoeff.natAbs * M^P.natDegree ∧
      S.card ≤ (W/M+1)*P.natDegree^q.primeFactors.card := by
  obtain ⟨M,dv,scale,count⟩ := root_cover degree positive roots
  have pos := Nat.pos_of_dvd_of_pos dv positive
  refine ⟨M,pos,dv,scale,?_⟩
  apply le_trans _ (Nat.mul_le_mul_left _ count)
  apply card_le_mul_card_image
  intro b _
  apply class_in_interval pos ((filter_subset ..).trans rangeS)
  exact fun _ hx _ hy => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm

/-- Eliminating M gives an interval bound without real powers or rounding.
The subtraction is truncated at zero, so the formula also covers S empty. -/
theorem interval_bound (degree : 0 < P.natDegree) (positive : 0 < q)
    (rangeS : S ⊆ Icc L (L+W)) (roots : ∀ x ∈ S,(q:ℤ) ∣ P.eval x) :
    let R := P.natDegree^q.primeFactors.card
    q * (S.card-R)^P.natDegree ≤ P.leadingCoeff.natAbs * (W*R)^P.natDegree := by
  intro R
  obtain ⟨M,pos,_,scale,count⟩ := interval_cover degree positive rangeS roots
  have nz : P ≠ 0 := by
    intro h
    rw [h,natDegree_zero] at degree
    omega
  have a := Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr nz)
  have le := Nat.le_of_dvd (Nat.mul_pos a (pow_pos pos P.natDegree)) scale
  have small : S.card-R ≤ W/M*R := by
    change S.card ≤ (W/M+1)*R at count
    rw [add_mul,one_mul] at count
    omega
  have cap : M*(S.card-R) ≤ W*R := by
    apply (Nat.mul_le_mul_left M small).trans
    rw [←mul_assoc,mul_comm M]
    exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self ..)
  apply (Nat.mul_le_mul_right _ le).trans
  rw [mul_assoc,←mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cap _)

/-- On a short interval each class contains at most one root. -/
theorem short_interval (degree : 0 < P.natDegree)
    (short : P.leadingCoeff.natAbs * W^P.natDegree < q)
    (rangeS : S ⊆ Icc L (L+W)) (roots : ∀ x ∈ S,(q:ℤ) ∣ P.eval x) :
    S.card ≤ P.natDegree^q.primeFactors.card := by
  obtain ⟨M,pos,_,scale,count⟩ :=
    interval_cover degree (lt_of_le_of_lt (Nat.zero_le _) short) rangeS roots
  have nz : P ≠ 0 := by
    intro h
    rw [h,natDegree_zero] at degree
    omega
  have a := Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr nz)
  have wide : W < M := by
    apply lt_of_not_ge
    intro h
    exact short.not_ge ((Nat.le_of_dvd (Nat.mul_pos a (pow_pos pos P.natDegree)) scale).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)))
  rwa [Nat.div_eq_of_lt wide,zero_add,one_mul] at count

end GoldbachCircleToolkit.PolynomialRootCover
