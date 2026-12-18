import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Int
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite colourings for a family of polynomial congruences

Give each natural number x its own integer polynomial F x of degree
at most d. For any positive modulus q there is a finite colouring c
such that c x = c y implies gcd(q, F x (y)) divides gcd(q, F x (x)).
The colouring works on all natural numbers. The palette bound in
`uniform_bound` has no dependence on the coefficients of the family.

At a prime power one can exclude every unwanted root with at most d
tests on individual digits. The proof uses polynomial division to
reduce the degree after recording one test. The factor L in the
bound controls the alphabet used to encode a digit.
-/

open Polynomial Finset
open scoped Classical

noncomputable section
namespace GoldbachCircleToolkit.PolynomialGcdColouring
variable {p a n k d q L R x y z : ℕ} {P : ℤ[X]}

/-- Up to d tests. A test specifies a digit position, a coordinate of its encoding and the expected value. -/
abbrev Colour (a L R d : ℕ) := Fin d → Option (Fin a × Fin L × Fin R)

/-- The digit in position k, starting at the units place. -/
def digit (hp : p.Prime) (k x : ℕ) : Fin p :=
  ⟨x / p^k % p, Nat.mod_lt _ hp.pos⟩

private theorem digit_eq (hp : p.Prime) (h : x ≡ y [MOD p^(k+1)]) :
    digit hp k x = digit hp k y := by
  apply Fin.ext
  change x / p^k % p = y / p^k % p
  rw [←Nat.mod_mul_right_div_self,←Nat.mod_mul_right_div_self,←pow_succ]
  exact congrArg (fun m => m / p^k) h

private theorem digit_step (hp : p.Prime) (h : x ≡ y [MOD p^k])
    (e : digit hp k x = digit hp k y) : x ≡ y [MOD p^(k+1)] := by
  have eq : x / p^k % p = y / p^k % p := congrArg Fin.val e
  have form (z : ℕ) : z % p^(k+1) = z % p^k + p^k*(z / p^k % p) := by
    rw [pow_succ,←Nat.mod_mul_right_div_self]
    exact (Nat.mod_add_div _ (p^k)).symm.trans (by rw [Nat.mod_mul_right_mod])
  exact (form x).trans ((congrArg₂ (fun b t => b+p^k*t) h eq).trans (form y).symm)

private theorem first_digit (hp : p.Prime) (ne : ¬ x ≡ y [MOD p^n]) :
    ∃ k < n, x ≡ y [MOD p^k] ∧ digit hp k x ≠ digit hp k y := by
  induction n with
  | zero => simp [Nat.ModEq,Nat.mod_one] at ne
  | succ n ih =>
    by_cases h : x ≡ y [MOD p^n]
    · exact ⟨n,Nat.lt_succ_self _,h,fun e => ne (digit_step hp h e)⟩
    obtain ⟨i,hi,r⟩ := ih h
    exact ⟨i,Nat.lt_succ_of_lt hi,r⟩

/-- All the recorded coordinates agree with x. -/
def Checks (hp : p.Prime) (f : Fin p ↪ (Fin L → Fin R))
    (w : Colour a L R d) (x : ℕ) : Prop :=
  ∀ i k j r, w i = some (k,j,r) → f (digit hp k.val x) j = r

private theorem split_word (hp : p.Prime) (f : Fin p ↪ (Fin L → Fin R))
    (w : Colour a L R d) (e : Option (Fin a × Fin L × Fin R)) :
    Checks hp f (d:=d+1) (Fin.cons e w) x ↔
      (∀ k j r, e = some (k,j,r) → f (digit hp k.val x) j = r) ∧ Checks hp f w x := by
  constructor
  · intro h
    exact ⟨fun k j r h' => h 0 k j r (by simpa using h'),
      fun i k j r h' => h i.succ k j r (by simpa using h')⟩
  rintro ⟨h,g⟩ i k j r eq
  cases i using Fin.cases with
  | zero => exact h k j r (by simpa using eq)
  | succ i => exact g i k j r (by simpa using eq)

private theorem strip (hp : p.Prime) {u v : ℤ} (lt : k < n)
    (off : ¬ (p:ℤ)^(k+1) ∣ u) (full : (p:ℤ)^n ∣ u*v) :
    (p:ℤ)^(n-k) ∣ v := by
  have prime := Nat.prime_iff_prime_int.mp hp
  induction k generalizing u n with
  | zero =>
    rw [zero_add,pow_one] at off
    exact prime.pow_dvd_of_dvd_mul_left _ off full
  | succ k ih =>
    by_cases h : (p:ℤ) ∣ u
    · obtain ⟨t,rfl⟩ := h
      obtain _|n := n
      · omega
      rw [pow_succ',mul_assoc,mul_dvd_mul_iff_left prime.ne_zero] at full
      rw [Nat.succ_sub_succ]
      apply ih (Nat.lt_of_succ_lt_succ lt) _ full
      exact fun bad => off (by rw [pow_succ' (p:ℤ) (k+1)];exact mul_dvd_mul_left _ bad)
    exact dvd_trans (pow_dvd_pow _ (Nat.sub_le _ _)) (prime.pow_dvd_of_dvd_mul_left _ h full)

private theorem peel (hp : p.Prime) (lt : k < n) (at_x : ¬ (p:ℤ)^n ∣ P.eval (x:ℤ))
    (at_y : (p:ℤ)^n ∣ P.eval (y:ℤ)) (close : x ≡ y [MOD p^k])
    (deg : P.natDegree ≤ d+1) :
    ∃ Q : ℤ[X], Q.natDegree ≤ d ∧ (¬ (p:ℤ)^(n-k) ∣ Q.eval (x:ℤ)) ∧
      ∀ z : ℕ, (p:ℤ)^n ∣ P.eval (z:ℤ) → (¬ y ≡ z [MOD p^(k+1)]) →
        (p:ℤ)^(n-k) ∣ Q.eval (z:ℤ) := by
  let Q := P /ₘ (X-C (y:ℤ))
  have relation (b : ℤ) : (b-y)*Q.eval b = P.eval b-P.eval (y:ℤ) := by
    have e := congrArg (eval b) (modByMonic_add_div P (X-C (y:ℤ)))
    rw [modByMonic_X_sub_C_eq_C_eval,eval_add,eval_C,eval_mul,eval_sub,eval_X,eval_C] at e
    exact eq_sub_of_add_eq' e
  refine ⟨Q,?_,?_,?_⟩
  · unfold Q
    rw [natDegree_divByMonic _ (monic_X_sub_C _),natDegree_X_sub_C]
    omega
  · intro small
    have near := Nat.modEq_iff_dvd.mp close.symm
    rw [Nat.cast_pow] at near
    have large := mul_dvd_mul near small
    rw [←pow_add,Nat.add_sub_of_le lt.le,relation] at large
    exact at_x ((dvd_sub_left at_y).mp large)
  intro z hit away
  apply strip hp lt (u:=(z:ℤ)-y)
  · simpa only [Nat.modEq_iff_dvd,Nat.cast_pow] using away
  rw [relation]
  exact dvd_sub hit at_y

/-- A polynomial nonzero at x modulo pⁿ can exclude its entire zero set using at most d digit tests. -/
theorem avoid (hp : p.Prime) (f : Fin p ↪ (Fin L → Fin R))
    (cap : n ≤ a) (at_x : ¬ (p:ℤ)^n ∣ P.eval (x:ℤ)) (deg : P.natDegree ≤ d) :
    ∃ w : Colour a L R d, Checks hp f w x ∧
      ∀ y : ℕ, Checks hp f w y → ¬ (p:ℤ)^n ∣ P.eval (y:ℤ) := by
  induction d generalizing P n with
  | zero =>
    have e := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero deg)
    rw [e,eval_C] at at_x
    refine ⟨fun _ => none,(fun _ _ _ _ h => by cases h),fun y _ => ?_⟩
    rw [e,eval_C]
    exact at_x
  | succ d ih =>
    by_cases ex : ∃ y : ℕ,(p:ℤ)^n ∣ P.eval (y:ℤ)
    · obtain ⟨y,hit⟩ := ex
      have ne : ¬ x ≡ y [MOD p^n] := by
        intro h
        have t := Nat.modEq_iff_dvd.mp h.symm
        rw [Nat.cast_pow] at t
        exact at_x ((dvd_sub_left hit).mp (t.trans (sub_dvd_eval_sub _ _ P)))
      obtain ⟨k,lt,near,diff⟩ := first_digit hp ne
      obtain ⟨Q,small,off,reduce⟩ := peel hp lt at_x hit near deg
      obtain ⟨w,atx,protect⟩ := ih ((Nat.sub_le ..).trans cap) off small
      obtain ⟨j,bad⟩ := Function.ne_iff.mp (f.injective.ne diff)
      let t : Fin a := ⟨k,lt.trans_le cap⟩
      let r := f (digit hp k x) j
      refine ⟨Fin.cons (some (t,j,r)) w,(split_word hp f _ _).mpr ⟨?_,atx⟩,?_⟩
      · intro l i b eq
        cases eq
        rfl
      intro z hz wrong
      obtain ⟨test,safe⟩ := (split_word hp f _ _).mp hz
      apply protect z safe
      apply reduce z wrong
      intro eq
      exact bad ((test t j r rfl).symm.trans (congrArg (fun u => f u j) (digit_eq hp eq).symm))
    exact ⟨fun _ => none,(fun _ _ _ _ h => by cases h),fun y _ h => ex ⟨y,h⟩⟩

private theorem protect (hp : p.Prime) (f : Fin p ↪ (Fin L → Fin R))
    (P : ℤ[X]) (deg : P.natDegree ≤ d) (a x : ℕ) :
    ∃ w : Colour a L R d, Checks hp f w x ∧
      ∀ y : ℕ, Checks hp f w y → ∀ n ≤ a, (p:ℤ)^n ∣ P.eval (y:ℤ) → (p:ℤ)^n ∣ P.eval (x:ℤ) := by
  by_cases bad : ∃ n, n ≤ a ∧ ¬ (p:ℤ)^n ∣ P.eval (x:ℤ)
  · obtain ⟨cap,miss⟩ := Nat.find_spec bad
    obtain ⟨w,h,avoid'⟩ := avoid hp f cap miss deg
    refine ⟨w,h,?_⟩
    intro y hy n hn test
    by_contra wrong
    exact avoid' y hy (dvd_trans (pow_dvd_pow _ (Nat.find_min' bad ⟨hn,wrong⟩)) test)
  exact ⟨fun _ => none,(fun _ _ _ _ h => by cases h),
    fun _ _ n hn _ => Classical.byContradiction fun m => bad ⟨n,hn,m⟩⟩

/-- One colour controls all powers up to pᵃ, for any digit encoding with the stated capacity. -/
theorem local_colour (hp : p.Prime) (size : p ≤ R^L) (a : ℕ)
    (F : ℕ → ℤ[X]) (deg : ∀ x,(F x).natDegree ≤ d) :
    ∃ c : ℕ → Colour a L R d, ∀ x y : ℕ, c x = c y → ∀ n ≤ a,
      (p:ℤ)^n ∣ (F x).eval (y:ℤ) → (p:ℤ)^n ∣ (F x).eval (x:ℤ) := by
  obtain ⟨f⟩ : Nonempty (Fin p ↪ (Fin L → Fin R)) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_fun] using size)
  choose c h test using fun x => protect hp f (F x) (deg x) a x
  refine ⟨c,fun x y eq => test x y ?_⟩
  rw [eq]
  exact h y

/-- Number of available colours with an alphabet of size R p at each prime p. -/
def count (q L d : ℕ) (R : ℕ → ℕ) :=
  ∏ p ∈ q.primeFactors, (q.factorization p * (L * R p) + 1)^d

/-- The full set of colours, one word at each prime dividing q. -/
abbrev Palette (q L d : ℕ) (R : ℕ → ℕ) :=
  (p : q.primeFactors) → Colour (q.factorization p.val) L (R p.val) d

/-- The size of the palette factors over the prime divisors of q. -/
theorem palette_size (q L d : ℕ) (R : ℕ → ℕ) :
    Fintype.card (Palette q L d R) = count q L d R := by
  unfold Palette count
  rw [Fintype.card_pi]
  simp only [Colour,Fintype.card_fun,Fintype.card_option,Fintype.card_prod,Fintype.card_fin]
  exact prod_attach q.primeFactors (fun p => (q.factorization p * (L * R p) + 1)^d)

/-- A single colouring controls all prime factors and every polynomial in the family. -/
theorem colouring (qp : 0 < q) (L : ℕ) (R : ℕ → ℕ)
    (size : ∀ p ∈ q.primeFactors, p ≤ (R p)^L)
    (F : ℕ → ℤ[X]) (deg : ∀ x,(F x).natDegree ≤ d) :
    ∃ c : ℕ → ℕ, (∀ x, c x < count q L d R) ∧ ∀ x y : ℕ, c x = c y →
      Int.gcd (q:ℤ) ((F x).eval (y:ℤ)) ∣ Int.gcd (q:ℤ) ((F x).eval (x:ℤ)) := by
  choose f safe using fun p : q.primeFactors =>
    local_colour (Nat.prime_of_mem_primeFactors p.property) (size p.val p.property)
      (q.factorization p.val) F deg
  let g : ℕ → Palette q L d R := fun x p => f p x
  let e := Fintype.equivFin (Palette q L d R)
  refine ⟨fun x => (e (g x)).val,fun x => (e (g x)).isLt.trans_eq (palette_size ..),?_⟩
  intro x y eq
  have gh := e.injective (Fin.ext eq : e (g x) = e (g y))
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hit
  by_cases hz : k = 0
  · simp [hz]
  have dv : p^k ∣ q := hit.trans (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_left ..))
  have inc := Nat.mem_primeFactors.mpr
    ⟨hp,(dvd_pow_self p hz).trans dv,qp.ne'⟩
  have root := Int.natCast_dvd_natCast.mpr hit |>.trans (Int.gcd_dvd_right ..)
  rw [Nat.cast_pow] at root
  refine Int.dvd_gcd (Int.natCast_dvd_natCast.mpr dv) ?_
  rw [Nat.cast_pow]
  exact safe ⟨p,inc⟩ x y (congrFun gh ⟨p,inc⟩) k
    ((hp.pow_dvd_iff_le_factorization qp.ne').mp dv) root

private theorem radix (lp : 0 < L) (hp : p.Prime) :
    ∃ R : ℕ, p ≤ R^L ∧ R^L ≤ 2^L*p := by
  have ex : ∃ r : ℕ, p ≤ r^L := ⟨p, Nat.le_self_pow lp.ne' p⟩
  let R := Nat.find ex
  have low : p ≤ R^L := Nat.find_spec ex
  have large : 2 ≤ R := by
    by_contra! less
    have hi := Nat.pow_le_pow_left (show R ≤ 1 by omega) L
    rw [one_pow] at hi
    exact hp.one_lt.not_ge (low.trans hi)
  have prev : (R-1)^L < p := lt_of_not_ge (Nat.find_min ex (show R-1 < R by omega))
  refine ⟨R,low,?_⟩
  calc
    _ ≤ (2*(R-1))^L := Nat.pow_le_pow_left (by omega) _
    _ ≤ _ := by rw [mul_pow];exact Nat.mul_le_mul_left _ prev.le

private theorem price (rp : 0 < R) (ap : 0 < a) (size : R^L ≤ 2^L*p) :
    (a*(L*R)+1)^L ≤ (a+1)^((L+2)*L)*p := by
  have two : 2 ≤ a+1 := by omega
  have first : a*(L*R)+1 ≤ (a+1)*((L+1)*R) := by
    nlinarith only [rp,Nat.zero_le (L*R),Nat.zero_le (a*R)]
  have next : L+1 ≤ (a+1)^L := (show L+1 ≤ 2^L from Nat.lt_two_pow_self).trans (Nat.pow_le_pow_left two _)
  calc
    _ ≤ ((a+1)*((a+1)^L*R))^L :=
      Nat.pow_le_pow_left (first.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ next))) _
    _ = ((a+1)*(a+1)^L)^L * R^L := by rw [←mul_assoc, mul_pow]
    _ ≤ ((a+1)*(a+1)^L)^L * ((a+1)^L*p) :=
      Nat.mul_le_mul_left _ (size.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left two _)))
    _ = _ := by rw [←mul_assoc,←mul_pow, pow_mul,pow_add,pow_two];ring

/-- Choosing each alphabet just large enough gives a bound using the divisor count. -/
theorem cost (qp : 0 < q) (lp : 0 < L) (d : ℕ) :
    ∃ R : ℕ → ℕ, (∀ p ∈ q.primeFactors, p ≤ (R p)^L) ∧
      count q L d R ^ L ≤ (q.divisors.card^((L+2)*d))^L*q^d := by
  choose! R low high using fun p (h : p ∈ q.primeFactors) =>
    radix lp (Nat.prime_of_mem_primeFactors h)
  refine ⟨R,low,?_⟩
  let a := q.factorization
  have each (p) (h : p ∈ q.primeFactors) :
      (a p * (L * R p) + 1)^L ≤ (a p+1)^((L+2)*L)*p := by
    have pos := (Nat.prime_of_mem_primeFactors h).pos
    have nz : 0 < R p := by
      have w := low p h
      by_contra! hz
      rw [Nat.eq_zero_of_le_zero hz,zero_pow lp.ne'] at w
      omega
    have e : 0 < a p := by
      rw [←Nat.support_factorization] at h
      exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp h)
    exact price nz e (high p h)
  have prod := Finset.prod_le_prod each
  rw [prod_mul_distrib,prod_pow,prod_pow,show (∏ p ∈ q.primeFactors,(a p + 1)) =
    q.divisors.card from (Nat.card_divisors qp.ne').symm] at prod
  have lt := prod.trans (Nat.mul_le_mul_left _ (Nat.le_of_dvd qp (Nat.prod_primeFactors_dvd q)))
  unfold count
  rw [prod_pow,←pow_mul,mul_comm d L,pow_mul]
  apply (Nat.pow_le_pow_left lt d).trans_eq
  rw [mul_pow,←pow_mul,←pow_mul]
  congr 2
  ring

/-- An explicit finite colouring bound. Taking L large makes the exponent d/L of q arbitrarily small. -/
theorem uniform_bound (qp : 0 < q) (lp : 0 < L) (F : ℕ → ℤ[X])
    (deg : ∀ x,(F x).natDegree ≤ d) :
    ∃ M : ℕ, M^L ≤ (q.divisors.card^((L+2)*d))^L*q^d ∧
    ∃ c : ℕ → ℕ, (∀ x,c x < M) ∧ ∀ x y : ℕ,c x = c y →
      Int.gcd (q:ℤ) ((F x).eval (y:ℤ)) ∣ Int.gcd (q:ℤ) ((F x).eval (x:ℤ)) := by
  obtain ⟨R,size,fee⟩ := cost qp lp d
  exact ⟨_,fee,colouring qp L R size F deg⟩

end GoldbachCircleToolkit.PolynomialGcdColouring
