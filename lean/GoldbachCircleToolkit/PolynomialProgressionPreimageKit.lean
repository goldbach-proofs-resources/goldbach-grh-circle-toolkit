import GoldbachCircleToolkit.PolynomialRootCoverKit
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Pulling an arithmetic progression back through a polynomial

Suppose a degree d > 0 polynomial maps a finite set of natural numbers
into a progression of step q > 0 with at most H^d terms. The input set
is covered by at most d^ω(q) progressions of length at most C(P) H + 1,
all with one step determined by the leading coefficient, d and q.
This step works for every starting point and length.

For arbitrary integer inputs, a second bound independent of the
coefficients covers the inputs by d^(ω(q)+1) progressions of 2H
terms each. Both bounds use the same step.

Original Lean formalization by catouse with OpenAI Codex, Apache-2.0.
-/

open Finset Polynomial
namespace GoldbachCircleToolkit.PolynomialProgressionPreimage

variable {P : ℤ[X]} {A : Finset ℕ} {M q H : ℕ} {t : ℤ}

theorem gap_step {x y : ℤ} (yn : 0 ≤ y) (le : y ≤ x) (i : ℕ) :
    x*(x^i-y^i) ≤ x^(i+1)-y^(i+1) := by
  rw [pow_succ,pow_succ]
  linarith only [mul_le_mul_of_nonneg_left le (pow_nonneg yn i)]

theorem power_gap {x y : ℤ} (yn : 0 ≤ y) (le : y ≤ x) (d : ℕ) (dp : 0 < d) :
    (x-y)^d ≤ x^d-y^d := by
  induction d,dp using Nat.le_induction with
  | base => simp
  | succ i _ ih =>
    have h := pow_nonneg (sub_nonneg.mpr le) i
    rw [pow_succ (x-y)]
    exact (mul_le_mul ih (sub_le_self x yn) (sub_nonneg.mpr le) (h.trans ih)).trans
      ((mul_comm ..).le.trans (gap_step yn le i))

theorem lower_order {x y : ℤ} (yn : 0 ≤ y) (le : y ≤ x) (xp : 1 ≤ x)
    {i d : ℕ} (low : i < d) : x*(x^i-y^i) ≤ x^d-y^d := by
  induction d,low using Nat.le_induction with
  | base => exact gap_step yn le i
  | succ n _ ih =>
    have h : 0 ≤ x^n-y^n := sub_nonneg.mpr (pow_le_pow_left₀ yn le _)
    exact ih.trans ((le_mul_of_one_le_left h xp).trans (gap_step yn le _))

def start (P : ℤ[X]) := 1+2*∑ i ∈ range P.natDegree,(P.coeff i).natAbs

theorem remainder (P : ℤ[X]) {x y : ℤ} (yn : 0 ≤ y) (le : y ≤ x)
    (large : (start P:ℤ) ≤ x) :
    2*|∑ i ∈ range P.natDegree,P.coeff i*(x^i-y^i)| ≤ x^P.natDegree-y^P.natDegree := by
  have xp : 1 ≤ x := by
    apply le_trans _ large
    exact_mod_cast (show 1 ≤ start P by unfold start;omega)
  let A := x^P.natDegree-y^P.natDegree
  have an : 0 ≤ A := sub_nonneg.mpr (pow_le_pow_left₀ yn le _)
  have a := abs_sum_le_sum_abs (fun i => P.coeff i*(x^i-y^i)) (range P.natDegree)
  apply (mul_le_mul_of_nonneg_left a (by norm_num : (0:ℤ) ≤ 2)).trans
  apply le_of_mul_le_mul_left _ (by omega : 0 < x)
  rw [mul_left_comm,mul_sum]
  have each (i) (hi : i ∈ range P.natDegree) :
      x*|P.coeff i*(x^i-y^i)| ≤ |P.coeff i| * A := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ yn le i)),mul_left_comm]
    exact mul_le_mul_of_nonneg_left (lower_order yn le xp (mem_range.mp hi)) (abs_nonneg _)
  apply (mul_le_mul_of_nonneg_left (sum_le_sum each) (by norm_num : (0:ℤ) ≤ 2)).trans
  rw [←sum_mul,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ an
  unfold start at large
  push_cast at large
  omega

theorem leading (hd : 0 < P.natDegree) {x y : ℤ} (yn : 0 ≤ y) (le : y ≤ x)
    (large : (start P:ℤ) ≤ x) :
    (x-y)^P.natDegree ≤ 2*|P.eval x-P.eval y| := by
  let A := x^P.natDegree-y^P.natDegree
  let R := ∑ i ∈ range P.natDegree,P.coeff i*(x^i-y^i)
  have h : P.eval x-P.eval y=R+P.leadingCoeff*A := by
    rw [eval_eq_sum_range,eval_eq_sum_range,←sum_sub_distrib,sum_range_succ]
    simp only [R,A,mul_sub,leadingCoeff]
  have lc : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by
    intro e;rw [e,natDegree_zero] at hd;omega)
  have nn : 0 ≤ A := sub_nonneg.mpr (pow_le_pow_left₀ yn le _)
  have big : A ≤ |P.leadingCoeff*A| := by
    rw [abs_mul,abs_of_nonneg nn]
    exact le_mul_of_one_le_left nn (Int.one_le_abs lc)
  have small : 2*|R| ≤ A := remainder P yn le large
  have tri : |P.leadingCoeff*A| ≤ |P.eval x-P.eval y|+|R| := by
    rw [show P.leadingCoeff*A=P.eval x-P.eval y-R by rw [h];ring]
    exact abs_sub _ _
  apply (power_gap yn le _ hd).trans
  change A ≤ _
  linarith only [big,small,tri]

def coefficient (P : ℤ[X]) := (start P)^P.natDegree+2

theorem separation (hd : 0 < P.natDegree) {x y : ℕ} (le : y ≤ x) :
    (x-y)^P.natDegree ≤ coefficient P * ((P.eval (x:ℤ)-P.eval (y:ℤ)).natAbs+1) := by
  by_cases h : start P ≤ x
  · have a : (x-y)^P.natDegree ≤ 2*(P.eval (x:ℤ)-P.eval (y:ℤ)).natAbs := by
      apply Int.ofNat_le.mp
      rw [Nat.cast_pow,Nat.cast_sub le,Nat.cast_mul,Int.natCast_natAbs]
      exact leading hd (by omega) (by omega) (by omega)
    apply a.trans
    exact Nat.mul_le_mul (by unfold coefficient;omega) (Nat.le_succ _)
  apply (Nat.pow_le_pow_left (show x-y ≤ start P by omega) P.natDegree).trans
  unfold coefficient
  exact le_trans (Nat.le_add_right _ 2) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

theorem gcd_powers (M L d : ℕ) : Nat.gcd (M^d) (L^d) = (Nat.gcd M L)^d := by
  let a := Nat.gcd M L
  obtain ⟨m,l,h,u,v⟩ := Nat.exists_coprime M L
  have same : Nat.gcd (M^d) (L^d) = Nat.gcd ((a*m)^d) ((a*l)^d) := by
    rw [show a*m=M by exact (mul_comm ..).trans u.symm,
      show a*l=L by exact (mul_comm ..).trans v.symm]
  rw [same,mul_pow,mul_pow,Nat.gcd_mul_left,(h.pow d d).gcd_eq_one,mul_one]

theorem common_step (a q d : ℕ) (qp : 0 < q) (dp : 0 < d) :
    ∃ M : ℕ,0 < M ∧ M ∣ q ∧ q ∣ a*M^d ∧ ∀ L : ℕ,0 < L → q ∣ a*L^d → M ∣ L := by
  have ex : ∃ m : ℕ,0 < m ∧ q ∣ a*m^d :=
    ⟨q,qp,(dvd_pow_self _ dp.ne').trans (dvd_mul_left ..)⟩
  let M := Nat.find ex
  obtain ⟨mp,dv⟩ := Nat.find_spec ex
  have least (L : ℕ) (_ : 0 < L) (h : q ∣ a*L^d) : M ∣ L := by
    have cover := Nat.dvd_gcd dv h
    rw [Nat.gcd_mul_left,gcd_powers] at cover
    apply Nat.gcd_eq_left_iff_dvd.mp
    exact le_antisymm (Nat.gcd_le_left L mp)
      (Nat.find_min' ex ⟨Nat.gcd_pos_of_pos_left L mp,cover⟩)
  exact ⟨M,mp,least q qp ((dvd_pow_self _ dp.ne').trans (dvd_mul_left ..)),dv,least⟩

/-- The least admissible modulus in the divisibility order. -/
def spacing (P : ℤ[X]) (q M : ℕ) : Prop :=
  0 < M ∧ M ∣ q ∧ q ∣ P.leadingCoeff.natAbs*M^P.natDegree ∧
    ∀ L : ℕ,0 < L → q ∣ P.leadingCoeff.natAbs*L^P.natDegree → M ∣ L

theorem step_exists (hd : 0 < P.natDegree) (qp : 0 < q) : ∃ M,spacing P q M :=
  common_step _ _ _ qp hd

def residues (A : Finset ℕ) (M : ℕ) := A.image fun x : ℕ => (x:ℤ) % (M:ℤ)

theorem residue_bound (hd : 0 < P.natDegree) (qp : 0 < q) (step : spacing P q M)
    (roots : ∀ x ∈ A,(q:ℤ) ∣ P.eval (x:ℤ) - t) :
    (residues A M).card ≤ P.natDegree^q.primeFactors.card := by
  let S := A.image (fun x : ℕ => (x:ℤ))
  let Q := P - Polynomial.C t
  have deg : Q.natDegree=P.natDegree := natDegree_sub_C
  have coeff : Q.leadingCoeff=P.leadingCoeff := by
    rw [leadingCoeff,deg]
    simp only [Q,coeff_sub,coeff_C_of_ne_zero hd.ne',sub_zero,leadingCoeff]
  have held : ∀ x ∈ S,(q:ℤ) ∣ Q.eval x := by
    intro x hx
    change x ∈ A.image (fun u : ℕ => (u:ℤ)) at hx
    obtain ⟨u,mem,rfl⟩ := mem_image.mp hx
    simpa only [Q,eval_sub,eval_C] using roots u mem
  obtain ⟨L,dv,scale,cap⟩ := PolynomialRootCover.root_cover (show 0 < Q.natDegree by omega) qp held
  rw [coeff,deg] at scale
  rw [deg] at cap
  have small := Int.natCast_dvd_natCast.mpr (step.2.2.2 L (Nat.pos_of_dvd_of_pos dv qp) scale)
  let T := S.image fun x => x % (L:ℤ)
  have inc : residues A M ⊆ T.image (fun x => x % (M:ℤ)) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    have h : (x:ℤ) ∈ S := mem_image.mpr ⟨x,hx,rfl⟩
    have eq : (x:ℤ) % (L:ℤ) ≡ (x:ℤ) [ZMOD (L:ℤ)] := Int.emod_emod ..
    exact mem_image.mpr ⟨_,mem_image_of_mem _ h,Int.ModEq.of_dvd small eq⟩
  exact (card_le_card inc).trans (card_image_le.trans cap)

/-- Pairwise condition for lying in a common progression of at most H^d terms. -/
def flat (P : ℤ[X]) (A : Finset ℕ) (q H : ℕ) : Prop :=
  ∀ x ∈ A,∀ y ∈ A,(q:ℤ) ∣ P.eval (x:ℤ)-P.eval (y:ℤ) ∧
    (P.eval (x:ℤ)-P.eval (y:ℤ)).natAbs < q*H^P.natDegree

theorem flat_residues (hd : 0 < P.natDegree) (qp : 0 < q) (step : spacing P q M)
    (fit : flat P A q H) : (residues A M).card ≤ P.natDegree^q.primeFactors.card := by
  rcases A.eq_empty_or_nonempty with e|⟨x,hx⟩
  · simp [e,residues]
  exact residue_bound hd qp step (t:=P.eval (x:ℤ)) (fun y hy => (fit y hy x hx).1)

def dilation (P : ℤ[X]) := coefficient P*P.leadingCoeff.natAbs

theorem positive (hd : 0 < P.natDegree) : 0 < dilation P := by
  have nz : P ≠ 0 := by intro e;rw [e,natDegree_zero] at hd;omega
  exact Nat.mul_pos (by unfold coefficient;omega) (Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr nz))

theorem index_bound (hd : 0 < P.natDegree) (step : spacing P q M)
    (fit : flat P A q H) {x y n : ℕ} (hx : x ∈ A) (hy : y ∈ A) (eq : x = y+M*n) :
    n ≤ dilation P*H := by
  have a := separation hd (show y ≤ x by omega)
  rw [eq,Nat.add_sub_cancel_left,mul_pow] at a
  have bound := Nat.succ_le_of_lt (fit x hx y hy).2
  rw [eq] at bound
  have scale := Nat.le_of_dvd (Nat.mul_pos
    (Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr (show P ≠ 0 by
      intro e;rw [e,natDegree_zero] at hd;omega))) (pow_pos step.1 P.natDegree)) step.2.2.1
  apply (Nat.pow_le_pow_iff_left hd.ne').mp
  apply le_of_mul_le_mul_left _ (pow_pos step.1 P.natDegree)
  apply a.trans
  apply (Nat.mul_le_mul_left _ (bound.trans (Nat.mul_le_mul_right _ scale))).trans
  rw [mul_pow (dilation P)]
  apply le_trans _ (Nat.mul_le_mul_left (M^P.natDegree)
    (Nat.mul_le_mul_right (H^P.natDegree) (Nat.le_self_pow hd.ne' (dilation P))))
  unfold dilation
  exact le_of_eq (by ring)

theorem from_minimum (mp : 0 < M) {x y : ℕ} (le : y ≤ x)
    (eq : (x:ℤ) % (M:ℤ) = (y:ℤ) % (M:ℤ)) : ∃ n : ℕ,x=y+M*n := by
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp (show (y:ℤ) ≡ x [ZMOD (M:ℤ)] from eq.symm)
  have kn := nonneg_of_mul_nonneg_right ((sub_nonneg.mpr (Int.ofNat_le.mpr le)).trans hk.le)
    (Int.natCast_pos.mpr mp)
  refine ⟨k.toNat,?_⟩
  apply Int.ofNat_inj.mp
  rw [Nat.cast_add,Nat.cast_mul,Int.toNat_of_nonneg kn,←hk]
  omega

def row (z M H : ℕ) := (Icc 0 H).image fun n => z+M*n

/-- Use a single step for the input progressions and choose their origins in A. -/
theorem pullback (hd : 0 < P.natDegree) (qp : 0 < q) (step : spacing P q M)
    (fit : flat P A q H) :
    ∃ E ⊆ A,E.card ≤ P.natDegree^q.primeFactors.card ∧
      A ⊆ E.biUnion fun z => row z M (dilation P*H) := by
  let U := residues A M
  let fibre (r : ℤ) := A.filter fun x : ℕ => (x:ℤ) % (M:ℤ) = r
  have exists_min (r) (hr : r ∈ U) : ∃ z ∈ fibre r,∀ x ∈ fibre r,z ≤ x := by
    obtain ⟨x,hx,eq⟩ := mem_image.mp hr
    have ne : (fibre r).Nonempty := ⟨x,mem_filter.mpr ⟨hx,eq⟩⟩
    exact ⟨_,min'_mem _ ne,fun _ h => min'_le _ _ h⟩
  choose! f data using exists_min
  refine ⟨U.image f,?_,card_image_le.trans (flat_residues hd qp step fit),?_⟩
  · intro z hz
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hz
    exact (mem_filter.mp (data r hr).1).1
  intro x hx
  let r := (x:ℤ) % (M:ℤ)
  have hr : r ∈ U := mem_image_of_mem _ hx
  obtain ⟨mem,le⟩ := data r hr
  obtain ⟨on,same⟩ := mem_filter.mp mem
  obtain ⟨n,eq⟩ := from_minimum step.1 (le x (mem_filter.mpr ⟨hx,rfl⟩)) same.symm
  exact mem_biUnion.mpr ⟨f r,mem_image_of_mem _ hr,mem_image.mpr
    ⟨n,mem_Icc.mpr ⟨Nat.zero_le _,index_bound hd step fit hx on eq⟩,eq.symm⟩⟩

theorem input_bound (hd : 0 < P.natDegree) (qp : 0 < q) (fit : flat P A q H) :
    A.card ≤ P.natDegree^q.primeFactors.card*(dilation P*H+1) := by
  obtain ⟨M,step⟩ := step_exists hd qp
  obtain ⟨E,_,sz,inc⟩ := pullback hd qp step fit
  apply (card_le_card inc).trans
  apply le_trans _ (Nat.mul_le_mul_right _ sz)
  apply card_biUnion_le_card_mul
  intro z _
  exact card_image_le.trans_eq (by rw [Nat.card_Icc];omega)

/-! ## A coefficient-independent bound over the integers -/

variable {Q : ℤ[X]} {S : Finset ℤ} {z x : ℤ} {R d : ℕ}

/-- Remove the value at a chosen point and divide by the
linear factor. The leading coefficient does not change. -/
theorem reduce_degree (hd : P.natDegree = d+1) (z : ℤ) :
    ∃ Q : ℤ[X], Q.natDegree = d ∧ Q.leadingCoeff = P.leadingCoeff ∧
      ∀ x : ℤ, P.eval x-P.eval z=(x-z)*Q.eval x := by
  obtain ⟨Q,eq⟩ := X_sub_C_dvd_sub_C_eval (p:=P) (a:=z)
  have high : (P-C (P.eval z)).natDegree = d+1 := natDegree_sub_C.trans hd
  rw [eq] at high
  have nz : Q ≠ 0 := by intro h;rw [h,mul_zero,natDegree_zero] at high;omega
  rw [natDegree_mul (X_sub_C_ne_zero _) nz,natDegree_X_sub_C] at high
  refine ⟨Q,by omega,?_,?_⟩
  · have same : (P-C (P.eval z)).leadingCoeff=P.leadingCoeff := by
      rw [leadingCoeff,natDegree_sub_C,coeff_sub,coeff_C_of_ne_zero (by omega : P.natDegree ≠ 0),
        sub_zero,leadingCoeff]
    rwa [eq,leadingCoeff_mul,leadingCoeff_X_sub_C,one_mul] at same
  intro x
  simpa only [eval_sub,eval_mul,eval_X,eval_C] using congrArg (eval x) eq

/-- The threshold for the quotient is inherited away from z. -/
theorem reduce_bound
    (hx : 2^(d+1)*(P.eval x).natAbs < P.leadingCoeff.natAbs*R^(d+1))
    (hz : 2^(d+1)*(P.eval z).natAbs < P.leadingCoeff.natAbs*R^(d+1))
    (lc : Q.leadingCoeff = P.leadingCoeff)
    (eq : P.eval x-P.eval z=(x-z)*Q.eval x) (far : R ≤ (x-z).natAbs) :
    2^d*(Q.eval x).natAbs < Q.leadingCoeff.natAbs*R^d := by
  have bound : 2^d*((P.eval x).natAbs+(P.eval z).natAbs) <
      P.leadingCoeff.natAbs*R^(d+1) := by
    rw [pow_succ 2] at hx hz
    linarith
  rw [lc]
  apply Nat.lt_of_mul_lt_mul_right (a:=R)
  rw [mul_assoc (P.leadingCoeff.natAbs),←pow_succ]
  apply lt_of_le_of_lt _ bound
  rw [mul_assoc,mul_comm _ R]
  apply Nat.mul_le_mul_left
  have h := Int.natAbs_sub_le (P.eval x) (P.eval z)
  rw [eq,Int.natAbs_mul] at h
  exact (Nat.mul_le_mul_right _ far).trans h

/-- A progression of width H with first term z. -/
def run (z : ℤ) (M H : ℕ) := (range H).image fun n : ℕ => z+(M:ℤ)*n

theorem outside (mp : 0 < M) (le : z ≤ x) (same : z ≡ x [ZMOD (M:ℤ)])
    (miss : x ∉ run z M H) : M*H ≤ (x-z).natAbs := by
  obtain ⟨k,eq⟩ := same.dvd
  have kp : 0 ≤ k := nonneg_of_mul_nonneg_right (eq ▸ sub_nonneg.mpr le)
    (by positivity : 0 < (M:ℤ))
  have large : H ≤ k.toNat := by
    by_contra! small
    apply miss
    exact mem_image.mpr ⟨k.toNat,mem_range.mpr small,by rw [Int.toNat_of_nonneg kp,←eq];ring⟩
  rw [eq,Int.natAbs_mul,Int.natAbs_natCast]
  exact Nat.mul_le_mul_left _ (by omega)

/-- In one residue class, a sufficiently small sublevel set is
covered by at most d progressions, each having H terms. -/
theorem one_residue (mp : 0 < M) (degree : P.natDegree = d)
    (same : ∀ a ∈ S,∀ b ∈ S,a ≡ b [ZMOD (M:ℤ)])
    (small : ∀ x ∈ S,2^d*(P.eval x).natAbs < P.leadingCoeff.natAbs*(M*H)^d) :
    ∃ A ⊆ S,A.card ≤ d ∧ S ⊆ A.biUnion fun z => run z M H := by
  induction d generalizing P S with
  | zero =>
    have empty : S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      have h := small x hx
      rw [eq_C_of_natDegree_eq_zero degree,eval_C,leadingCoeff_C] at h
      simp at h
    exact ⟨∅,empty_subset _,by simp,by simp [empty]⟩
  | succ d ih =>
    rcases S.eq_empty_or_nonempty with e|ne
    · exact ⟨∅,empty_subset _,by simp,by simp [e]⟩
    let z := S.min' ne
    have hz : z ∈ S := min'_mem _ ne
    let T := S \ run z M H
    have sub : T ⊆ S := sdiff_subset
    obtain ⟨Q,deg,lc,eq⟩ := reduce_degree degree z
    have bound (x) (hx : x ∈ T) :
        2^d*(Q.eval x).natAbs < Q.leadingCoeff.natAbs*(M*H)^d := by
      have sx := sub hx
      exact reduce_bound (small x sx) (small z hz) lc (eq x)
        (outside mp (min'_le S x sx) (same z hz x sx) (mem_sdiff.mp hx).2)
    obtain ⟨A,at',card,cover⟩ :=
      ih deg (fun a ha b hb => same a (sub ha) b (sub hb)) bound
    refine ⟨insert z A,insert_subset hz (at'.trans sub),
      (card_insert_le ..).trans (Nat.succ_le_succ card),?_⟩
    intro x hx
    by_cases hit : x ∈ run z M H
    · exact mem_biUnion.mpr ⟨z,mem_insert_self ..,hit⟩
    obtain ⟨u,hu,win⟩ := mem_biUnion.mp (cover (mem_sdiff.mpr ⟨hx,hit⟩))
    exact mem_biUnion.mpr ⟨u,mem_insert_of_mem hu,win⟩

/-- The same least step works for every finite set in the zero
residue class of the polynomial. -/
theorem class_count (hd : 0 < P.natDegree) (qp : 0 < q) (step : spacing P q M)
    (roots : ∀ x ∈ S,(q:ℤ) ∣ P.eval x) :
    (S.image fun x => x % (M:ℤ)).card ≤ P.natDegree^q.primeFactors.card := by
  obtain ⟨L,dv,scale,cap⟩ := PolynomialRootCover.root_cover hd qp roots
  have small := Int.natCast_dvd_natCast.mpr (step.2.2.2 L (Nat.pos_of_dvd_of_pos dv qp) scale)
  let T := S.image fun x => x % (L:ℤ)
  have inc : (S.image fun x => x % (M:ℤ)) ⊆ T.image (fun x => x % (M:ℤ)) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    have eq : x % (L:ℤ) ≡ x [ZMOD (L:ℤ)] := Int.emod_emod ..
    exact mem_image.mpr ⟨_,mem_image_of_mem _ hx,Int.ModEq.of_dvd small eq⟩
  exact (card_le_card inc).trans (card_image_le.trans cap)

/-- An absolute bound that works for all integer polynomials of
the given degree, including polynomials with large coefficients. -/
theorem cover_multiples (hd : 0 < P.natDegree) (qp : 0 < q) (step : spacing P q M)
    (roots : ∀ x ∈ S,(q:ℤ) ∣ P.eval x)
    (short : ∀ x ∈ S,(P.eval x).natAbs < q*H^P.natDegree) :
    ∃ A ⊆ S,A.card ≤ P.natDegree^q.primeFactors.card*P.natDegree ∧
      S ⊆ A.biUnion fun z => run z M (2*H) := by
  let D := S.image fun x => x % (M:ℤ)
  let fibre (r : ℤ) := S.filter fun x => x % (M:ℤ) = r
  have nz : P ≠ 0 := by intro e;simp [e] at hd
  have lc := Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr nz)
  have big := Nat.le_of_dvd (Nat.mul_pos lc (pow_pos step.1 _)) step.2.2.1
  have bound (x) (hx : x ∈ S) :
      2^P.natDegree*(P.eval x).natAbs < P.leadingCoeff.natAbs*(M*(2*H))^P.natDegree := by
    apply (Nat.mul_lt_mul_of_pos_left (short x hx) (by positivity : 0 < 2^P.natDegree)).trans_le
    apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ big)).trans_eq
    rw [mul_pow,mul_pow]
    ring
  have per (r : ℤ) : ∃ A ⊆ fibre r,A.card ≤ P.natDegree ∧
      fibre r ⊆ A.biUnion fun z => run z M (2*H) := by
    apply one_residue step.1 rfl _ (fun x hx => bound x (mem_filter.mp hx).1)
    exact fun _ ha _ hb => (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
  choose f claim using per
  refine ⟨D.biUnion f,?_,?_,?_⟩
  · intro z hz
    obtain ⟨r,_,hr⟩ := mem_biUnion.mp hz
    exact (mem_filter.mp ((claim r).1 hr)).1
  · exact (card_biUnion_le_card_mul _ _ _ (fun r _ => (claim r).2.1)).trans
      (Nat.mul_le_mul_right _ (class_count hd qp step roots))
  intro x hx
  let r := x % (M:ℤ)
  obtain ⟨z,hz,win⟩ := mem_biUnion.mp ((claim r).2.2 (mem_filter.mpr ⟨hx,rfl⟩))
  exact mem_biUnion.mpr ⟨z,mem_biUnion.mpr ⟨r,mem_image_of_mem _ hx,hz⟩,win⟩

/-- Translating the output keeps a common step for all origins. -/
theorem cover_progression (hd : 0 < P.natDegree) (qp : 0 < q) (step : spacing P q M)
    (fit : ∀ x ∈ S,(q:ℤ) ∣ P.eval x-t ∧ (P.eval x-t).natAbs < q*H^P.natDegree) :
    ∃ A ⊆ S,A.card ≤ P.natDegree^q.primeFactors.card*P.natDegree ∧
      S ⊆ A.biUnion fun z => run z M (2*H) := by
  let Q := P-C t
  have deg : Q.natDegree=P.natDegree := natDegree_sub_C
  have coeff : Q.leadingCoeff=P.leadingCoeff := by
    rw [leadingCoeff,deg]
    simp only [Q,coeff_sub,coeff_C_of_ne_zero hd.ne',sub_zero,leadingCoeff]
  have valid : spacing Q q M := by unfold spacing;rw [deg,coeff];exact step
  have vals (x) (hx : x ∈ S) : (q:ℤ) ∣ Q.eval x ∧ (Q.eval x).natAbs < q*H^Q.natDegree := by
    simpa only [Q,eval_sub,eval_C,natDegree_sub_C] using fit x hx
  simpa only [deg] using cover_multiples (P:=Q) (by omega) qp valid
    (fun x hx => (vals x hx).1) (fun x hx => (vals x hx).2)

/-- The cardinality estimate has no dependence on the coefficients
of P, the origin t, or the diameter of the set of inputs. -/
theorem progression_count (hd : 0 < P.natDegree) (qp : 0 < q)
    (fit : ∀ x ∈ S,(q:ℤ) ∣ P.eval x-t ∧ (P.eval x-t).natAbs < q*H^P.natDegree) :
    S.card ≤ P.natDegree^q.primeFactors.card*P.natDegree*(2*H) := by
  obtain ⟨M,step⟩ := step_exists hd qp
  obtain ⟨A,_,sz,cover⟩ := cover_progression hd qp step fit
  apply (card_le_card cover).trans
  apply le_trans _ (Nat.mul_le_mul_right _ sz)
  exact card_biUnion_le_card_mul _ _ _ fun _ _ => card_image_le.trans_eq (card_range _)

end GoldbachCircleToolkit.PolynomialProgressionPreimage
