import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Polynomial root counts from derivative gcds

Let n be a positive integer. Suppose that at each selected root x modulo
n the gcd of n and the derivative value divides z. For a positive degree
bound d there are at most d^ω(n) gcd(n,z) distinct selected residues.
An integer Bézout certificate or just the local derivative information
suffices. No hypothesis on the leading coefficient is imposed.

Original contribution by catouse with OpenAI Codex, Apache-2.0.
-/

noncomputable section
namespace GoldbachCircleToolkit.DerivativeRootBound

open Finset Polynomial
open scoped Classical

variable {p k d n a b : ℕ} {x y c m z : ℤ}
variable {P : ℤ[X]} {S : Finset ℤ} {ι : Type}

/-! ## Separating roots at a prime power -/

private theorem strip (prod : m ∣ y*x) (factor : (m.gcd y:ℤ) ∣ z) : m ∣ z*x := by
  have h : m ∣ (m.gcd y:ℤ)*x := by
    rw [Int.gcd_eq_gcd_ab,add_mul,mul_right_comm y]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_right ..) _) (dvd_mul_of_dvd_left prod _)
  exact dvd_trans h (mul_dvd_mul_right factor x)

private theorem higher (pp : p.Prime) (eq : m=((p^k:ℕ):ℤ))
    (strict : ¬ (m.gcd y:ℤ) ∣ z) :
    (p:ℤ) * m.gcd z ∣ y ∧ ¬ (p:ℤ) * m.gcd z ∣ z := by
  have h (x : ℤ) : m.gcd x ∣ p^k := by
    rw [←Int.natCast_dvd_natCast,←eq]
    exact Int.gcd_dvd_left ..
  obtain ⟨a,ha,A⟩ := (Nat.dvd_prime_pow pp).mp (h z)
  obtain ⟨b,hb,B⟩ := (Nat.dvd_prime_pow pp).mp (h y)
  have lt : a < b := by
    by_contra! le
    apply strict
    apply dvd_trans _ (Int.gcd_dvd_right m z)
    rw [Int.natCast_dvd_natCast,A,B]
    exact pow_dvd_pow _ le
  have increase : p*m.gcd z ∣ m.gcd y := by
    rw [A,B,←pow_succ']
    exact pow_dvd_pow _ lt
  rw [←Nat.cast_mul]
  refine ⟨dvd_trans (Int.natCast_dvd_natCast.mpr increase) (Int.gcd_dvd_right m y),?_⟩
  intro hz
  have small := Int.dvd_gcd (dvd_trans (Int.natCast_dvd_natCast.mpr increase)
    (Int.gcd_dvd_left m y)) hz
  rw [A,←pow_succ',Nat.pow_dvd_pow_iff_le_right pp.one_lt] at small
  omega

private theorem off_diag (pp : p.Prime) (eq : m=((p^k:ℕ):ℤ))
    (prod : m ∣ y*x) (different : ¬ m ∣ z*x) :
    (p:ℤ) * m.gcd z ∣ y ∧ ¬ (p:ℤ) * m.gcd z ∣ z :=
  higher pp eq (fun h => different (strip prod h))

private theorem primitive_test [Fintype ι] (pp : p.Prime) (v : ι → ℤ[X])
    (all : ∀ w : ι → ℤ,(∑ i,w i • v i)=0 → ∀ i,(p:ℤ) ∣ w i) :
    LinearIndependent ℤ v := by
  rw [Fintype.linearIndependent_iff]
  intro w rel i
  by_contra nz
  have init : ∃ n : ℕ,∃ u : ι → ℤ,(∑ j,u j • v j)=0 ∧ u i ≠ 0 ∧ (u i).natAbs=n :=
    ⟨_,w,rel,nz,rfl⟩
  obtain ⟨u,zero,un,eq⟩ := Nat.find_spec init
  choose h eh using all u zero
  have z : (∑ j,h j • v j)=0 := by
    have scaled : (p:ℤ) • (∑ j,h j • v j)=0 := by
      rw [Finset.smul_sum]
      simp only [←mul_smul,←eh]
      exact zero
    exact (smul_eq_zero.mp scaled).resolve_left (by exact_mod_cast pp.ne_zero)
  rw [eh] at un eq
  have hn := right_ne_zero_of_mul un
  have small := Nat.find_min' init ⟨h,z,hn,rfl⟩
  rw [←eq,Int.natAbs_mul,Int.natAbs_natCast] at small
  exact (not_lt_of_ge small) (lt_mul_of_one_lt_left (Int.natAbs_pos.mpr hn) pp.one_lt)

private theorem dimension [Fintype ι] (v : ι → ℤ[X]) (small : ∀ i,(v i).degree < d)
    (ind : LinearIndependent ℤ v) : Fintype.card ι ≤ d := by
  let U := degreeLT ℤ d
  let u : ι → U := fun i => ⟨v i,mem_degreeLT.mpr (small i)⟩
  have lin : LinearIndependent ℤ u := LinearIndependent.of_comp U.subtype ind
  have codes : LinearIndependent ℤ (fun i => degreeLTEquiv ℤ d (u i)) :=
    lin.map' (degreeLTEquiv ℤ d).toLinearMap (LinearEquiv.ker _)
  simpa only [Module.finrank_pi,Fintype.card_fin] using codes.fintype_card_le_finrank

private theorem read_weight (pp : p.Prime) {g : ℕ} (dn : (g:ℤ) ∣ z)
    (up : ¬(p:ℤ)*g ∣ z) (hit : (p:ℤ)*g ∣ x*z) : (p:ℤ) ∣ x := by
  by_contra bad
  have a := pp.coprime_iff_not_dvd.mpr (mt Int.natCast_dvd.mpr bad)
  have cop : IsCoprime (p:ℤ) x := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    exact a
  obtain ⟨u,v,eq⟩ := cop
  apply up
  have left : (p:ℤ)*g ∣ p*z := mul_dvd_mul_left _ dn
  convert dvd_add (dvd_mul_of_dvd_left left u) (dvd_mul_of_dvd_left hit v) using 1
  linear_combination -z*eq

private theorem separated_independent [Fintype ι] [Nontrivial ι]
    (pp : p.Prime) (eq : m=((p^k:ℕ):ℤ)) (r : ι → ℤ) (v : ι → ℤ[X])
    (prod : ∀ i j,m ∣ (v j).eval (r i)*(r i-r j))
    (different : ∀ i j,i ≠ j → ¬m ∣ (v i).eval (r i)*(r i-r j)) :
    LinearIndependent ℤ v := by
  apply primitive_test pp
  intro w rel i
  have all (j) (ne : i ≠ j) := off_diag pp eq (prod i j) (different i j ne)
  obtain ⟨j,hj⟩ := exists_ne i
  apply read_weight pp (Int.gcd_dvd_right m ((v i).eval (r i))) (all j hj.symm).2
  have z := congrArg (eval (r i)) rel
  simp only [eval_finsetSum,eval_smul,eval_zero] at z
  simp only [zsmul_eq_mul,Int.cast_id] at z
  rw [←sum_erase_add _ _ (mem_univ i)] at z
  rw [eq_neg_of_add_eq_zero_right z,dvd_neg]
  exact dvd_sum (fun j hj => dvd_mul_of_dvd_right (all j (mem_erase.mp hj).1.symm).1 _)

private def quotient (P : ℤ[X]) (x : ℤ) := P /ₘ (X-C x)

private theorem quotient_self (P : ℤ[X]) (x : ℤ) :
    (quotient P x).eval x = (derivative P).eval x := by
  have h := congrArg (eval x)
    (divByMonic_add_X_sub_C_mul_derivative_divByMonic_eq_derivative P x)
  simpa [quotient] using h

private theorem quotient_eval (P : ℤ[X]) (x y : ℤ) :
    (quotient P y).eval x*(x-y) = P.eval x-P.eval y := by
  have h := X_sub_C_mul_divByMonic_eq_sub_modByMonic P y
  rw [modByMonic_X_sub_C_eq_C_eval] at h
  rw [mul_comm]
  simpa [quotient] using congrArg (eval x) h

private theorem quotient_degree (dp : 0 < d) (deg : P.natDegree ≤ d) (x : ℤ) :
    (quotient P x).degree < d := by
  apply lt_of_le_of_lt degree_le_natDegree
  rw [quotient,natDegree_divByMonic _ (monic_X_sub_C _),natDegree_X_sub_C]
  exact_mod_cast (by omega : P.natDegree - 1 < d)

/-- A family of roots separated at the resolution of the derivative of
each root has at most d elements, even at a prime dividing the leading coefficient. -/
theorem local_separation [Fintype ι] (pp : p.Prime) (eq : m=((p^k:ℕ):ℤ))
    (dp : 0 < d) (deg : P.natDegree ≤ d) (r : ι → ℤ)
    (roots : ∀ i,m ∣ P.eval (r i))
    (apart : ∀ i j,i ≠ j → ¬m ∣ (derivative P).eval (r i)*(r i-r j)) :
    Fintype.card ι ≤ d := by
  cases subsingleton_or_nontrivial ι with
  | inl h => exact (Fintype.card_le_one_iff_subsingleton.mpr h).trans dp
  | inr h =>
    apply dimension (fun i => quotient P (r i)) (fun i => quotient_degree dp deg _)
    apply separated_independent pp eq r
    · intro i j
      rw [quotient_eval]
      exact dvd_sub (roots i) (roots j)
    intro i j ne
    rw [quotient_self]
    exact apart i j ne

/-! ## Combining the classes of distinct prime powers -/

def bounded (P : ℤ[X]) (n : ℕ) (z x : ℤ) : Prop :=
  (n:ℤ) ∣ P.eval x ∧ (((n:ℤ).gcd ((derivative P).eval x)):ℤ) ∣ z

def mark (n : ℕ) (z x : ℤ) := (z * x) % (n : ℤ)

private theorem mark_eq : mark n z x = mark n z y ↔ (n:ℤ) ∣ z*(x-y) := by
  rw [eq_comm,mul_sub]
  exact Int.modEq_iff_dvd

theorem bounded.of_dvd (h : bounded P n z x) (dv : a ∣ n) :
    bounded P a z x := by
  have ha := Int.natCast_dvd_natCast.mpr dv
  refine ⟨dvd_trans ha h.1,dvd_trans ?_ h.2⟩
  exact Int.natCast_dvd_natCast.mpr
    (Int.dvd_gcd (dvd_trans (Int.gcd_dvd_left ..) ha) (Int.gcd_dvd_right ..))

theorem bounded.read (h : bounded P n z x)
    (hit : (n:ℤ) ∣ (derivative P).eval x * (x-y)) : mark n z x = mark n z y :=
  mark_eq.mpr (strip hit h.2)

private theorem local_labels (pp : p.Prime) (dp : 0 < d) (deg : P.natDegree ≤ d)
    (roots : ∀ x ∈ S,bounded P (p^k) z x) :
    (S.image (mark (p^k) z)).card ≤ d := by
  let T := S.image (mark (p^k) z)
  have lift : ∀ i : T,∃ x ∈ S,mark (p^k) z x=i.val := fun i => mem_image.mp i.property
  choose r on label using lift
  have labels : Fintype.card T ≤ d := by
    apply local_separation (k:=k) pp rfl dp deg r (fun i => (roots _ (on i)).1)
    intro i j ne hit
    apply ne
    exact Subtype.ext ((label i).symm.trans (((roots _ (on i)).read hit).trans (label j)))
  simpa only [Fintype.card_coe] using labels

private theorem join_labels (cop : Nat.Coprime a b) (S : Finset ℤ) (z : ℤ) :
    (S.image (mark (a*b) z)).card ≤ (S.image (mark a z)).card*(S.image (mark b z)).card := by
  have l : (a:ℤ) ∣ ((a*b:ℕ):ℤ) := Int.natCast_dvd_natCast.mpr (dvd_mul_right ..)
  have r : (b:ℤ) ∣ ((a*b:ℕ):ℤ) := Int.natCast_dvd_natCast.mpr (dvd_mul_left ..)
  rw [←card_product]
  apply card_le_card_of_injOn (fun x => (x % (a:ℤ),x % (b:ℤ)))
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    simp only [mark,Int.emod_emod_of_dvd _ l,Int.emod_emod_of_dvd _ r]
    exact mem_product.mpr ⟨mem_image_of_mem _ hy,mem_image_of_mem _ hy⟩
  intro x hx y hy same
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  simp only [mark,Int.emod_emod_of_dvd _ l,Int.emod_emod_of_dvd _ r] at same
  obtain ⟨e,f⟩ := Prod.mk.inj same
  rw [mark_eq,Nat.cast_mul]
  exact cop.isCoprime.mul_dvd ((mark_eq (n:=a) (z:=z)).mp e) ((mark_eq (n:=b) (z:=z)).mp f)

theorem labels (dp : 0 < d) (deg : P.natDegree ≤ d) (nz : n ≠ 0)
    (roots : ∀ x ∈ S,bounded P n z x) :
    (S.image (mark n z)).card ≤ d^n.primeFactors.card := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => exact (nz rfl).elim
  | one =>
    rw [Nat.primeFactors_one,card_empty,pow_zero]
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    obtain ⟨v,_,rfl⟩ := mem_image.mp hy
    simp [mark]
  | prime_pow p k prime pos =>
    rw [Nat.primeFactors_prime_pow pos.ne' prime,card_singleton,pow_one]
    exact local_labels prime dp deg roots
  | coprime a b _ _ cop ha hb =>
    rw [cop.primeFactors_mul,card_union_of_disjoint cop.disjoint_primeFactors,pow_add]
    exact (join_labels cop S z).trans (Nat.mul_le_mul
      (ha (left_ne_zero_of_mul nz) (fun x hx => (roots x hx).of_dvd (dvd_mul_right ..)))
      (hb (right_ne_zero_of_mul nz) (fun x hx => (roots x hx).of_dvd (dvd_mul_left ..))))

/-! ## The cost of recovering an individual residue -/

private def position (n : ℕ) (z x : ℤ) : ℤ :=
  (((n:ℤ).gcd z:ℤ) * (x % (n:ℤ)))/(n:ℤ)

private theorem position_mem (nz : n ≠ 0) (z x : ℤ) :
    position n z x ∈ Ico (0:ℤ) ((n:ℤ).gcd z:ℤ) := by
  let g := (n:ℤ).gcd z
  have np : (0:ℤ) < n := by exact_mod_cast Nat.pos_of_ne_zero nz
  have gp : (0:ℤ) < g := by
    exact_mod_cast Nat.pos_of_ne_zero (show g ≠ 0 by
      intro eq
      have h : (g:ℤ) ∣ (n:ℤ) := Int.gcd_dvd_left ..
      rw [eq,Nat.cast_zero] at h
      exact np.ne' (zero_dvd_iff.mp h))
  refine mem_Ico.mpr ⟨Int.ediv_nonneg
    (mul_nonneg gp.le (Int.emod_nonneg _ np.ne')) np.le,?_⟩
  exact (Int.ediv_lt_iff_lt_mul np).mpr (mul_lt_mul_of_pos_left (Int.emod_lt_of_pos _ np) gp)

private theorem recover (nz : n ≠ 0) (same : mark n z x=mark n z y)
    (samepos : position n z x = position n z y) : x % (n:ℤ)=y % (n:ℤ) := by
  let g := (n:ℤ).gcd z
  have nzg : (g:ℤ) ≠ 0 := by
    intro eq
    have h : (g:ℤ) ∣ (n:ℤ) := Int.gcd_dvd_left ..
    rw [eq] at h
    exact nz (Int.ofNat_eq_zero.mp (zero_dvd_iff.mp h))
  have changeRep (u : ℤ) : mark n g (u % (n:ℤ)) = mark n g u := by
    rw [mark_eq]
    apply dvd_mul_of_dvd_right
    simpa [Int.modEq_iff_dvd] using (show u ≡ u % (n:ℤ) [ZMOD (n:ℤ)] from
      (Int.emod_emod u (n:ℤ)).symm)
  have hit : mark n g x=mark n g y := mark_eq.mpr (strip (mark_eq.mp same) (dvd_refl _))
  have eq := (changeRep x).trans (hit.trans (changeRep y).symm)
  apply mul_left_cancel₀ nzg
  rw [←Int.emod_add_mul_ediv ((g:ℤ)*(x % (n:ℤ))) (n:ℤ),←Int.emod_add_mul_ediv ((g:ℤ)*(y % (n:ℤ))) (n:ℤ)]
  exact congrArg₂ (·+·) eq (congrArg ((n:ℤ)*·) samepos)

/-- Only the gcd of the derivative with n matters at a root. Supply
any common multiple z of these gcds. -/
theorem root_count (dp : 0 < d) (deg : P.natDegree ≤ d) (nz : n ≠ 0)
    (roots : ∀ x ∈ S,bounded P n z x)
    (distinct : Set.InjOn (fun x => x % (n:ℤ)) (S:Set ℤ)) :
    S.card ≤ d^n.primeFactors.card * (n:ℤ).gcd z := by
  let T := S.image (mark n z)
  let U := Ico (0:ℤ) ((n:ℤ).gcd z:ℤ)
  have inj : S.card ≤ (T ×ˢ U).card := by
    apply card_le_card_of_injOn (fun x => (mark n z x,position n z x))
    · exact fun x hx => mem_product.mpr ⟨mem_image_of_mem _ hx,position_mem nz _ _⟩
    intro x hx y hy h
    obtain ⟨l,r⟩ := Prod.mk.inj h
    exact distinct hx hy (recover nz l r)
  rw [card_product,show U.card=(n:ℤ).gcd z by simp [U,Int.card_Ico]] at inj
  exact inj.trans (Nat.mul_le_mul_right _ (labels dp deg nz roots))

theorem root_residues (dp : 0 < d) (deg : P.natDegree ≤ d) (nz : n ≠ 0)
    (roots : ∀ x ∈ S,bounded P n z x) :
    (S.image fun x => x % (n:ℤ)).card ≤ d^n.primeFactors.card * (n:ℤ).gcd z := by
  let T := S.image (fun x => x % (n:ℤ))
  have lift : ∀ i : T,∃ x ∈ S,x % (n:ℤ)=i.val := fun i => mem_image.mp i.property
  choose r on label using lift
  have inj : Function.Injective r := by
    intro i j eq
    apply Subtype.ext
    rw [←label,←label,eq]
  have count : (univ.image r).card ≤ d^n.primeFactors.card * (n:ℤ).gcd z := by
    apply root_count dp deg nz
    · intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact roots _ (on i)
    intro x hx y hy eq
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact congrArg r (Subtype.ext ((label i).symm.trans (eq.trans (label j))))
  rwa [card_image_of_injective _ inj,card_univ,Fintype.card_coe] at count

/-! ## Certificates and binomial equations -/

theorem bounded_of_identity (root : (n:ℤ) ∣ P.eval x) {u v : ℤ}
    (eq : u*P.eval x+v*(derivative P).eval x=z) :
    bounded P n z x := by
  refine ⟨root,?_⟩
  rw [←eq]
  exact dvd_add (dvd_mul_of_dvd_right (dvd_trans (Int.gcd_dvd_left ..) root) _)
    (dvd_mul_of_dvd_right (Int.gcd_dvd_right ..) _)

theorem bezout_residues (dp : 0 < d) (deg : P.natDegree ≤ d) (nz : n ≠ 0)
    {U V : ℤ[X]} (eq : U*P+V*derivative P=C z)
    (roots : ∀ x ∈ S,(n:ℤ) ∣ P.eval x) :
    (S.image fun x => x % (n:ℤ)).card ≤ d^n.primeFactors.card*(n:ℤ).gcd z := by
  apply root_residues dp deg nz
  intro x hx
  exact bounded_of_identity (roots _ hx) (u:=U.eval x) (v:=V.eval x)
    (by simpa using congrArg (eval x) eq)

theorem binomial (dp : 0 < d) (root : (n:ℤ) ∣ x^d-c) :
    bounded (X^d-C c) n ((d:ℤ)*c) x := by
  apply bounded_of_identity (u:= -(d:ℤ)) (v:=x)
  · simpa
  simp only [eval_sub,eval_pow,eval_X,eval_C,derivative_sub,derivative_X_pow,
    derivative_C,sub_zero,eval_mul]
  rw [show x^d=x^(d-1)*x from by rw [←pow_succ,Nat.sub_add_cancel dp]]
  ring

theorem power_residues (dp : 0 < d) (nz : n ≠ 0)
    (roots : ∀ x ∈ S,(n:ℤ) ∣ x^d-c) :
    (S.image fun x => x % (n:ℤ)).card ≤ d^n.primeFactors.card*(n:ℤ).gcd ((d:ℤ)*c) :=
  root_residues dp (natDegree_X_pow_sub_C c).le nz (fun _ hx => binomial dp (roots _ hx))

theorem divisor_power (nz : n ≠ 0) : 2^n.primeFactors.card ≤ n.divisors.card := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => exact (nz rfl).elim
  | one => simp
  | prime_pow p k prime pos =>
    rw [Nat.primeFactors_prime_pow pos.ne' prime,card_singleton,pow_one,
      Nat.divisors_prime_pow prime,card_map,card_range]
    omega
  | coprime a b _ _ cop ha hb =>
    rw [cop.primeFactors_mul,card_union_of_disjoint cop.disjoint_primeFactors,pow_add,
      cop.card_divisors_mul]
    exact Nat.mul_le_mul (ha (left_ne_zero_of_mul nz)) (hb (right_ne_zero_of_mul nz))

theorem reduced (dp : 0 < d) (cap : d ≤ 2^k) (nz : n ≠ 0) (cn : c ≠ 0)
    (roots : ∀ x ∈ S,(n:ℤ) ∣ x^d-c) :
    (S.image fun x => x % (n:ℤ)).card ≤ n.divisors.card^k * (d*c.natAbs) := by
  apply (power_residues dp nz roots).trans
  apply Nat.mul_le_mul
  · apply (Nat.pow_le_pow_left cap _).trans
    rw [←pow_mul,mul_comm,pow_mul]
    exact Nat.pow_le_pow_left (divisor_power nz) _
  have h := Nat.le_of_dvd (Int.natAbs_pos.mpr
    (mul_ne_zero (Int.ofNat_ne_zero.mpr dp.ne') cn))
    (Int.natCast_dvd.mp (Int.gcd_dvd_right (n:ℤ) ((d:ℤ)*c)))
  simpa only [Int.natAbs_mul,Int.natAbs_natCast] using h

end GoldbachCircleToolkit.DerivativeRootBound
