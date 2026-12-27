/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 dhw1225.

Original Lean development by dhw1225 with OpenAI GPT-6 in Codex.
-/
import Mathlib

/-!
# Quadratic reciprocity and Jacobi characters over the Gaussian integers

The denominator comes first in the local symbol `sym p x`.
The argument `p` is prime whenever the symbol is used multiplicatively.
For the global character, the numerator is fixed and the denominator varies.

The elementary argument uses the ordinary Jacobi symbol over the integers.
At a split prime, multiply by its real coordinate to identify the residue
with a dot product. For two such primes the product of the norms is the
sum of the squares of the dot product and the determinant. Rational
quadratic reciprocity applied to the dot product gives the Gaussian law.

* `GaussianJacobi.reciprocity` swaps odd primes with odd real coordinates.
* `GaussianJacobi.sym_i` and `GaussianJacobi.sym_pi` give the supplementary laws.
* `GaussianJacobi.character` gives the global symbol of period `8 * D` on odd inputs.
* `GaussianJacobi.same_splitting` transfers a square root between congruent odd primes.
-/

namespace GoldbachCircleToolkit.GaussianJacobi

/-- The Gaussian integers. -/
abbrev G := GaussianInt

/-- The nonnegative norm, viewed as a natural number. -/
def N (z : G) : ℕ := z.norm.natAbs

private theorem int_N (z : G) : (N z : ℤ) = z.norm := GaussianInt.abs_natCast_norm z

/-- The square root of −1 with positive imaginary part. -/
def i : G := Zsqrtd.sqrtd

/-- The ramified prime above 2. -/
def twoPrime : G := 1 + i

private theorem i_mul_i : i * i = -1 := by decide

private theorem norm_i : N i = 1 := by decide

private theorem norm_twoPrime : N twoPrime = 2 := by decide

private theorem norm_components (z : G) : (N z : ℤ) = z.re ^ 2 + z.im ^ 2 := by
  rw [int_N, Zsqrtd.norm_def]
  ring

private theorem norm_nat (n : ℕ) : N (n : G) = n ^ 2 := by
  simp [N, Zsqrtd.norm_natCast, Int.natAbs_mul, sq]

private theorem norm_neg (x : G) : N (-x) = N x := by rw [N, Zsqrtd.norm_neg, N]

private theorem norm_mul (x y : G) : N (x * y) = N x * N y := by
  simp only [N, Zsqrtd.norm_mul, Int.natAbs_mul]

private theorem norm_unit {z : G} (hu : IsUnit z) : N z = 1 := Zsqrtd.norm_eq_one_iff.mpr hu

private theorem norm_as_product (z : G) : (N z : G) = z * star z := by
  rw [N, GaussianInt.natCast_natAbs_norm, Zsqrtd.norm_eq_mul_conj]

/-- Primality of the rational norm implies primality of the element. -/
theorem prime_of_norm {z : G} (hp : (N z).Prime) : Prime z := by
  have h := (Int.prime_iff_natAbs_prime (k := z.norm) |>.mpr hp).irreducible
  apply irreducible_iff_prime.mp
  refine ⟨mt (Zsqrtd.isUnit_iff_norm_isUnit z).mp h.not_isUnit, ?_⟩
  intro a b hab
  rw [Zsqrtd.isUnit_iff_norm_isUnit, Zsqrtd.isUnit_iff_norm_isUnit]
  exact h.isUnit_or_isUnit (by rw [hab, Zsqrtd.norm_mul])

theorem prime_twoPrime : Prime twoPrime := prime_of_norm (by rw [norm_twoPrime]; exact Nat.prime_two)

/-- Divisibility by the ramified prime detects even norm. -/
theorem even_norm_iff (z : G) : Even (N z) ↔ twoPrime ∣ z := by
  constructor
  · intro h
    have hd : (2 : G) ∣ (N z : G) := by
      simpa only [Nat.cast_two] using (Nat.cast_dvd_cast (α := G) (even_iff_two_dvd.mp h))
    rw [norm_as_product] at hd
    have hh := (show twoPrime ∣ 2 from ⟨1-i, by decide⟩).trans hd
    rcases prime_twoPrime.dvd_mul.mp hh with a|⟨x,hx⟩
    · exact a
    · have he := congrArg star hx
      rw [star_star, star_mul, show star twoPrime = twoPrime * (-i) by decide] at he
      exact ⟨star x * (-i), by rw [he]; ring⟩
  · rintro ⟨x,rfl⟩
    rw [norm_mul, norm_twoPrime]
    exact even_two.mul_right _

/-- Every rational prime dividing the norm of a Gaussian prime lies below it.
Coprimality would survive conjugation and multiplication. -/
theorem lies_above {p : G} (hp : Prime p) {q : ℕ} (hq : q.Prime) (hd : q ∣ N p) :
    p ∣ (q : G) := by
  by_contra h
  have hc := hp.coprime_iff_not_dvd.mpr h
  have hc' : IsCoprime (star p) (q : G) := by
    simpa only [starRingEnd_apply, star_natCast] using hc.map (starRingEnd G)
  have hdiv := Nat.cast_dvd_cast (α := G) hd
  rw [norm_as_product] at hdiv
  have hu := (hc.mul_left hc').symm.isUnit_of_dvd hdiv
  have he := norm_unit hu
  rw [norm_nat] at he
  nlinarith [hq.two_le]

noncomputable section
open scoped Classical

variable {p q x y : G}

/-- The quadratic residue symbol with Gaussian prime denominator. -/
def sym (p x : G) : ℤ :=
  if p ∣ x then 0 else if ∃ t : G, p ∣ t^2-x then 1 else -1

theorem sym_zero : sym p x = 0 ↔ p ∣ x := by
  unfold sym
  split_ifs <;> simp_all

theorem sym_eq_one (h : ¬ p ∣ x) : sym p x = 1 ↔ ∃ t : G, p ∣ t^2-x := by
  rw [sym, ite_eq_right h]
  split_ifs <;> simp_all

theorem sym_eq_neg_one : sym p x = -1 ↔ ¬ ∃ t : G, p ∣ t^2-x := by
  by_cases h : p ∣ x
  · have : ∃ t : G, p ∣ t^2-x := ⟨0, by simpa using h⟩
    simp [sym, h, this]
  rw [sym, ite_eq_right h]
  split_ifs <;> simp_all

theorem sym_ne_zero (h : ¬ p ∣ x) : sym p x ≠ 0 := mt sym_zero.mp h

theorem sym_trichotomy (p x : G) :
    sym p x = 0 ∨ sym p x = 1 ∨ sym p x = -1 := by
  unfold sym
  split_ifs <;> simp

theorem sym_congr (h : p ∣ x-y) : sym p x = sym p y := by
  have ht (t : G) : p ∣ t^2-x ↔ p ∣ t^2-y := by
    apply dvd_iff_dvd_of_dvd_sub
    rw [show t^2-x-(t^2-y) = -(x-y) by ring]
    exact dvd_neg.mpr h
  simp only [sym, dvd_iff_dvd_of_dvd_sub h, ht]

theorem sym_assoc (h : Associated p q) (x : G) : sym p x = sym q x := by
  have hd (x : G) : p ∣ x ↔ q ∣ x := ⟨h.dvd'.trans, h.dvd.trans⟩
  simp only [sym, hd]

private def coords : G ≃ₗ[ℤ] (ℤ × ℤ) where
  toFun x := (x.re, x.im)
  invFun t := ⟨t.1, t.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' n z := by ext <;> simp

/-- Multiplicativity in the numerator follows from the finite residue field. -/
theorem sym_mul (hp : Prime p) (x y : G) :
    sym p (x*y) = sym p x * sym p y := by
  let I : Ideal G := Ideal.span {p}
  have hi : I ≠ ⊥ := fun h => hp.ne_zero (Ideal.span_singleton_eq_bot.mp h)
  have hp' : I.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  let : I.IsMaximal := hp'.isMaximal hi
  let : Module.Free ℤ G := Module.Free.of_equiv coords.symm
  let : Module.Finite ℤ G := Module.Finite.equiv coords.symm
  let : Finite (G ⧸ I) := Ideal.finiteQuotientOfFreeOfNeBot I hi
  let : Field (G ⧸ I) := Ideal.Quotient.field I
  let := Fintype.ofFinite (G ⧸ I)
  let f := Ideal.Quotient.mk I
  have hs (x : G) : sym p x = quadraticChar (G ⧸ I) (f x) := by
    have hz : f x = 0 ↔ p ∣ x :=
      (Ideal.Quotient.eq_zero_iff_mem).trans Ideal.mem_span_singleton
    have hq : IsSquare (f x) ↔ ∃ t : G, p ∣ t^2-x := by
      rw [isSquare_iff_exists_sq]
      constructor
      · rintro ⟨a, ha⟩
        obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective a
        exact ⟨t, Ideal.mem_span_singleton.mp ((Ideal.Quotient.eq (I := I)).mp
          (by rw [map_pow]; exact ha.symm))⟩
      · rintro ⟨t, ht⟩
        refine ⟨f t, ?_⟩
        rw [← map_pow]
        exact ((Ideal.Quotient.eq (I := I)).mpr (Ideal.mem_span_singleton.mpr ht)).symm
    simp only [quadraticChar_apply, quadraticCharFun, hz, hq, sym]
  rw [hs, hs, hs, map_mul, map_mul]

theorem sym_sq (hp : Prime p) (h : ¬ p ∣ x) : sym p (x^2) = 1 :=
  (sym_eq_one (mt hp.dvd_of_dvd_pow h)).mpr ⟨x, by simp⟩

private theorem imaginary_unit : IsUnit i := Zsqrtd.norm_eq_one_iff.mp norm_i

theorem sym_one (hp : Prime p) : sym p 1 = 1 :=
  (sym_eq_one (fun h => hp.not_isUnit (isUnit_of_dvd_unit h isUnit_one))).mpr ⟨1, by simp⟩

theorem sym_neg_one (hp : Prime p) : sym p (-1) = 1 := by
  rw [← i_mul_i, ← sq]
  exact sym_sq hp (fun h => hp.not_isUnit (isUnit_of_dvd_unit h imaginary_unit))

theorem sym_neg (hp : Prime p) (x : G) : sym p (-x) = sym p x := by
  rw [← neg_one_mul x, sym_mul hp, sym_neg_one hp, one_mul]

private theorem int_root {n : ℕ} [Fact n.Prime] {a : ℤ} :
    IsSquare (a : ZMod n) ↔ ∃ t : ℤ, (n:ℤ) ∣ t^2-a := by
  rw [isSquare_iff_exists_sq]
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r.val, (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp ?_⟩
    rw [Int.cast_pow, Int.cast_natCast, ZMod.natCast_zmod_val]
    exact hr
  · rintro ⟨r, hr⟩
    refine ⟨r, ?_⟩
    rw [← Int.cast_pow]
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr hr

private theorem jac_zero {n : ℕ} [Fact n.Prime] {a : ℤ} :
    jacobiSym a n = 0 ↔ (n:ℤ) ∣ a := by
  rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_zero_iff,
    ZMod.intCast_zmod_eq_zero_iff_dvd]

private theorem sym_of_dvd_root {n : ℕ} [Fact n.Prime] {a : ℤ}
    (hd : p ∣ x ↔ (n:ℤ) ∣ a)
    (hs : (∃ t : G, p ∣ t^2-x) ↔ IsSquare (a : ZMod n)) :
    sym p x = jacobiSym a n := by
  have h0 : sym p x = 0 ↔ jacobiSym a n = 0 := sym_zero.trans (hd.trans jac_zero.symm)
  have hm : sym p x = -1 ↔ jacobiSym a n = -1 :=
    sym_eq_neg_one.trans (hs.not.trans ZMod.nonsquare_iff_jacobiSym_eq_neg_one.symm)
  rcases sym_trichotomy p x with h|h|h <;>
    rcases jacobiSym.trichotomy a n with h'|h'|h' <;> omega

end
end GoldbachCircleToolkit.GaussianJacobi

namespace GoldbachCircleToolkit.GaussianJacobi
noncomputable section
open scoped Classical

variable {q : ℕ} {x y : G} {a : ℤ}

private theorem cast_dvd_re (h : (q:G) ∣ x) : (q:ℤ) ∣ x.re := by
  obtain ⟨b, rfl⟩ := h
  exact ⟨b.re, by simp [Zsqrtd.re_mul]⟩

private theorem cast_dvd_int : (q:G) ∣ (a:G) ↔ (q:ℤ) ∣ a := by
  constructor
  · intro h
    simpa using cast_dvd_re h
  · rintro ⟨k, rfl⟩
    exact ⟨k, by simp⟩

private theorem cast_dvd_star (h : (q:G) ∣ x) : (q:G) ∣ star x := by
  obtain ⟨b, rfl⟩ := h
  rw [star_mul, star_natCast]
  exact dvd_mul_left _ _

private theorem norm_congr (h : (q:G) ∣ x-y) : (q:ℤ) ∣ x.norm - y.norm := by
  apply cast_dvd_int.mp
  rw [Int.cast_sub, Zsqrtd.norm_eq_mul_conj, Zsqrtd.norm_eq_mul_conj,
    show x * star x - y * star y = (x-y) * star x + y * star (x-y) by rw [star_sub]; ring]
  exact dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_right (cast_dvd_star h) _)

private theorem cast_dvd_norm (hp : Prime (q:G)) : (q:G) ∣ x ↔ (q:ℤ) ∣ x.norm := by
  rw [← cast_dvd_int, Zsqrtd.norm_eq_mul_conj, hp.dvd_mul]
  exact ⟨Or.inl, fun h => h.elim id (fun hs => by simpa using cast_dvd_star hs)⟩

private theorem sym_int_of_square [Fact q.Prime] (h : ¬ (q:ℤ) ∣ a) (hs : IsSquare (a : ZMod q)) :
    sym (q:G) (a:G) = 1 := by
  obtain ⟨t, ht⟩ := int_root.mp hs
  apply (sym_eq_one (mt cast_dvd_int.mp h)).mpr
  exact ⟨t, by simpa only [Int.cast_sub, Int.cast_pow] using cast_dvd_int.mpr ht⟩

variable [Fact q.Prime]

private theorem inert_int (hq : q % 4 = 3) (h : ¬ (q:ℤ) ∣ a) :
    sym (q:G) (a:G) = 1 := by
  by_cases hs : IsSquare (a : ZMod q)
  · exact sym_int_of_square h hs
  have hi : ¬ IsSquare (-1 : ZMod q) := by
    rw [FiniteField.isSquare_neg_one_iff, ZMod.card]
    omega
  have hm : IsSquare ((-a:ℤ) : ZMod q) := by
    rw [Int.cast_neg, ← neg_one_mul]
    by_contra hn
    apply quadraticChar_neg_one_iff_not_isSquare.mpr at hn
    rw [map_mul, quadraticChar_neg_one_iff_not_isSquare.mpr hi,
      quadraticChar_neg_one_iff_not_isSquare.mpr hs] at hn
    norm_num at hn
  have h' := sym_int_of_square (mt dvd_neg.mp h) hm
  rwa [Int.cast_neg, sym_neg (GaussianInt.prime_of_nat_prime_of_mod_four_eq_three q hq)] at h'

private theorem inert_sign (hq : q % 4 = 3) (hx : ¬ (q:ℤ) ∣ x.norm)
    (h : (q:ℤ) ∣ a^2-x.norm) :
    ∃ c : ℤ, (q:ℤ) ∣ c^2-x.norm ∧ ¬ (q:ℤ) ∣ 2 * (x.re+c) := by
  have hp := Nat.prime_iff_prime_int.mp (Fact.out : q.Prime)
  have h2 : ¬ (q:ℤ) ∣ 2 := fun h => by
    have := Int.le_of_dvd (by decide : (0:ℤ) < 2) h
    omega
  have hc : ¬ (q:ℤ) ∣ a := fun ha => hx ((dvd_iff_dvd_of_dvd_sub h).mp
      (ha.trans (dvd_pow_self a (by decide))))
  by_cases hh : (q:ℤ) ∣ x.re+a
  · refine ⟨-a, by simpa using h, ?_⟩
    intro ha
    have hd := dvd_sub hh ((hp.dvd_mul.mp ha).resolve_left h2)
    rw [show x.re+a-(x.re+ -a) = 2*a by ring] at hd
    exact hc ((hp.dvd_mul.mp hd).resolve_left h2)
  · exact ⟨a, h, fun ha => hh ((hp.dvd_mul.mp ha).resolve_left h2)⟩

/-- Reduction to a rational Legendre symbol at a prime inert in the Gaussian integers. -/
theorem sym_inert (hq : q % 4 = 3) (x : G) :
    sym (q:G) x = jacobiSym x.norm q := by
  have hp := GaussianInt.prime_of_nat_prime_of_mod_four_eq_three q hq
  apply sym_of_dvd_root (cast_dvd_norm hp)
  rw [int_root]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t.norm, ?_⟩
    simpa only [sq, Zsqrtd.norm_mul] using norm_congr ht
  · rintro ⟨t, ht⟩
    by_cases hx : (q:G) ∣ x
    · exact ⟨0, by simpa using hx⟩
    obtain ⟨c, hc, hh⟩ := inert_sign hq (mt (cast_dvd_norm hp).mpr hx) ht
    let k := 2 * (x.re+c)
    have htr : x + star x = 2*(x.re:G) := by
      apply Zsqrtd.ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul]
      ring
    have hmul : (q:G) ∣ (x+(c:G))^2 - (k:G)*x := by
      rw [show (x+(c:G))^2 - (k:G)*x = ((c^2-x.norm:ℤ):G) by
        unfold k
        rw [Int.cast_sub, Int.cast_pow, Zsqrtd.norm_eq_mul_conj, Int.cast_mul,
          Int.cast_two, Int.cast_add]
        linear_combination x * htr]
      exact cast_dvd_int.mpr hc
    have hyn : ¬ (q:G) ∣ x+(c:G) := by
      intro hy
      have hd := (dvd_iff_dvd_of_dvd_sub hmul).mp
        (hy.trans (dvd_pow_self _ (by decide)))
      exact hx ((hp.dvd_mul.mp hd).resolve_left (mt cast_dvd_int.mp hh))
    have he := sym_congr hmul
    rw [sym_sq hp hyn, sym_mul hp, inert_int hq hh, one_mul] at he
    exact (sym_eq_one hx).mp he.symm

end
end GoldbachCircleToolkit.GaussianJacobi


namespace GoldbachCircleToolkit.GaussianJacobi
noncomputable section
open scoped Classical

variable {p x : G} {a b : ℤ} {n : ℕ}

/-- Rational reciprocity with an odd signed numerator. -/
private theorem jacobi_transform (hn : n % 4 = 1) (ha : Odd a)
    (h : a ∣ (n:ℤ)-b) :
    jacobiSym a n = jacobiSym b a.natAbs := by
  have hneg : jacobiSym (-1) n = 1 := by
    rw [jacobiSym.at_neg_one (Nat.odd_iff.mpr (by omega)), ZMod.χ₄_nat_eq_if_mod_four]
    split_ifs <;> omega
  have ht : jacobiSym a n = jacobiSym (a.natAbs:ℤ) n := by
    rw [Int.natCast_natAbs]
    rcases le_total 0 a with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, ← neg_one_mul, jacobiSym.mul_left, hneg, one_mul]
  rw [ht, jacobiSym.quadratic_reciprocity_one_mod_four' ha.natAbs hn]
  exact jacobiSym.mod_left' (Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    (Int.dvd_iff_emod_eq_zero.mp (Int.natAbs_dvd.mpr h)))

private theorem jacobi_square (b : ℤ) (n : ℕ) :
    jacobiSym (b^2) n = 0 ∨ jacobiSym (b^2) n = 1 := by
  rw [sq, jacobiSym.mul_left]
  rcases jacobiSym.trichotomy b n with h|h|h <;> simp [h]

private theorem jacobi_square_mod (hn : n % 4 = 1) (ha : Odd a)
    (he : (n:ℤ) = a^2+b^2) :
    jacobiSym a n = 0 ∨ jacobiSym a n = 1 := by
  rw [jacobi_transform (b := b^2) hn ha (by rw [he, add_sub_cancel_right]; exact dvd_pow_self _ (by decide))]
  exact jacobi_square _ _

def dot (p x : G) : ℤ := p.re * x.re + p.im * x.im

private theorem dot_dvd (p x : G) : p ∣ (p.re : G)*x - (dot p x : G) := by
  refine ⟨i * (x.im:G), ?_⟩
  apply Zsqrtd.ext <;> simp [i, dot, Zsqrtd.re_mul, Zsqrtd.im_mul]

private theorem split_dvd_int (hp : (N p).Prime) :
    p ∣ (a:G) ↔ (N p:ℤ) ∣ a := by
  constructor
  · intro h
    obtain ⟨t,ht⟩ := h
    have hd : N p ∣ a.natAbs ^ 2 := by
      refine ⟨N t, ?_⟩
      rw [← norm_mul, ← ht]
      simp [N, Zsqrtd.norm_intCast, Int.natAbs_mul, sq]
    exact Int.natCast_dvd.mpr (hp.dvd_of_dvd_pow hd)
  · intro h
    have hh := Int.cast_dvd_cast (α := G) _ _ h
    rw [Int.cast_natCast, norm_as_product] at hh
    exact (dvd_mul_right p _).trans hh

private theorem re_nonzero (hp : (N p).Prime) (ho : Odd p.re) :
    ¬ (N p:ℤ) ∣ p.re := by
  intro h
  have hr : 0 < p.re.natAbs := ho.natAbs.pos
  have hle : (N p : ℤ) ≤ (p.re.natAbs : ℤ) := by
    exact_mod_cast Nat.le_of_dvd hr (Int.natCast_dvd.mp h)
  have h2 : (2:ℤ) ≤ (N p:ℤ) := by exact_mod_cast hp.two_le
  have hsq := pow_le_pow_left₀ (by omega : (0:ℤ) ≤ (N p:ℤ)) hle 2
  rw [Int.natCast_natAbs, sq_abs] at hsq
  nlinarith [norm_components p, sq_nonneg p.im]

private theorem split_lift (hp : (N p).Prime) (ho : Odd p.re) (x : G) :
    ∃ z : ℤ, p ∣ x - (z:G) := by
  obtain ⟨r,s,he⟩ := (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr (re_nonzero hp ho)
  have he' : (r:G) * (N p:G) + (s:G)*(p.re:G) = 1 := by exact_mod_cast he
  rw [norm_as_product] at he'
  obtain ⟨t, ht⟩ := dot_dvd p x
  refine ⟨s * dot p x, (r:G) * star p * x + (s:G)*t, ?_⟩
  rw [Int.cast_mul]
  linear_combination -x * he' + (s:G) * ht

theorem sym_split_int (hp : (N p).Prime) (ho : Odd p.re) (a : ℤ) :
    sym p (a:G) = jacobiSym a (N p) := by
  let : Fact (N p).Prime := ⟨hp⟩
  apply sym_of_dvd_root (split_dvd_int hp)
  rw [int_root]
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨z, hz⟩ := split_lift hp ho t
    have hm := dvd_sub ht (dvd_mul_of_dvd_left hz (t+(z:G)))
    rw [show t^2-(a:G)-(t-(z:G))*(t+(z:G)) = ((z^2-a:ℤ):G) by
      rw [Int.cast_sub, Int.cast_pow]; ring] at hm
    exact ⟨z, (split_dvd_int hp).mp hm⟩
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    simpa only [Int.cast_sub, Int.cast_pow] using (split_dvd_int hp).mpr ht

/-- At a split prime with odd real coordinate, the dot product computes the local symbol. -/
theorem sym_split (hp : (N p).Prime) (hm : N p % 4 = 1) (ho : Odd p.re)
    (x : G) :
    sym p x = jacobiSym (dot p x) (N p) := by
  let : Fact (N p).Prime := ⟨hp⟩
  have hne := mt jac_zero.mp (re_nonzero hp ho)
  have he := (jacobi_square_mod hm ho (norm_components p)).resolve_left hne
  have h := sym_congr (dot_dvd p x)
  rwa [sym_mul (prime_of_norm hp), sym_split_int hp ho, sym_split_int hp ho,
    he, one_mul] at h

end
end GoldbachCircleToolkit.GaussianJacobi

namespace GoldbachCircleToolkit.GaussianJacobi
noncomputable section
open scoped Classical

variable {p q x y D : G}

/-- Choose an associate of an odd integer with odd real and even imaginary part. -/
def Upright (x : G) : Prop := Odd x.re ∧ Even x.im

def up (x : G) : G := if Even x.im then x else x * i

private theorem unit_cases (hu : IsUnit x) : x = 1 ∨ x = -1 ∨ x = i ∨ x = -i := by
  have hs : x.re ^ 2 + x.im ^ 2 = 1 := by
    rw [← norm_components, norm_unit hu, Nat.cast_one]
  have hr := sq_nonneg x.re
  have hi := sq_nonneg x.im
  by_cases hz : x.re = 0
  · have him : x.im ^ 2 = 1 := by simpa [hz] using hs
    rcases sq_eq_one_iff.mp him with h|h
    · exact Or.inr (Or.inr (Or.inl (Zsqrtd.ext hz h)))
    · exact Or.inr (Or.inr (Or.inr (Zsqrtd.ext (by simpa [i] using hz) h)))
  · have hp := sq_pos_of_ne_zero hz
    have him : x.im = 0 := sq_eq_zero_iff.mp (by omega)
    have hre : x.re ^ 2 = 1 := by simpa [him] using hs
    rcases sq_eq_one_iff.mp hre with h|h
    · exact Or.inl (Zsqrtd.ext h him)
    · exact Or.inr (Or.inl (Zsqrtd.ext h (by simpa using him)))

theorem up_assoc (x : G) : Associated (up x) x := by
  unfold up
  split
  · exact Associated.refl _
  · exact associated_mul_unit_left x i imaginary_unit

private theorem odd_norm (hx : ¬ twoPrime ∣ x) : Odd (N x) :=
  Nat.not_even_iff_odd.mp (mt (even_norm_iff x).mp hx)

theorem up_ok (hx : ¬ twoPrime ∣ x) : Upright (up x) := by
  have ho := Nat.odd_iff.mp (odd_norm hx)
  have h1 := Int.sq_emod_two x.re
  have h2 := Int.sq_emod_two x.im
  have h3 := norm_components x
  unfold up Upright
  split <;> simp only [i, Zsqrtd.re_sqrtd, Zsqrtd.im_sqrtd, Zsqrtd.re_mul, Zsqrtd.im_mul, mul_one, mul_zero,
    zero_add, add_zero, neg_mul, Int.odd_iff, Int.even_iff] <;>
    simp only [Int.even_iff] at * <;> constructor <;> omega

theorem Upright.mul (hx : Upright x) (hy : Upright y) : Upright (x*y) := by
  rw [Upright, Zsqrtd.re_mul, Zsqrtd.im_mul]
  exact ⟨(hx.1.mul hy.1).add_even (hy.2.mul_left _), (hy.2.mul_left _).add (hx.2.mul_right _)⟩

private theorem Upright.assoc (hx : Upright x) (hy : Upright y) (h : Associated x y) :
    y = x ∨ y = -x := by
  obtain ⟨u, hu⟩ := h
  rw [← hu] at hy ⊢
  rcases unit_cases u.isUnit with h|h|h|h
  · simp [h]
  · simp [h]
  · have hh := hy.2
    simp [h, i, Zsqrtd.im_mul] at hh
    exact False.elim ((Int.not_even_iff_odd.mpr hx.1) hh)
  · have hh := hy.2
    simp [h, i, Zsqrtd.im_mul] at hh
    exact False.elim ((Int.not_even_iff_odd.mpr hx.1) hh)

private theorem Upright.unit (hx : Upright x) (hu : IsUnit x) : x = 1 ∨ x = -1 := by
  rcases unit_cases hu with h|h|h|h
  · exact Or.inl h
  · exact Or.inr h
  · have hh := hx.1
    simp [h,i] at hh
  · have hh := hx.1
    simp [h,i] at hh

theorem odd_mul (hx : ¬ twoPrime ∣ x) (hy : ¬ twoPrime ∣ y) :
    ¬ twoPrime ∣ x*y :=
  fun h => (prime_twoPrime.dvd_mul.mp h).elim hx hy

theorem up_mul (hx : ¬ twoPrime ∣ x) (hy : ¬ twoPrime ∣ y) :
    up (x*y) = up x * up y ∨ up (x*y) = -(up x * up y) :=
  ((up_ok hx).mul (up_ok hy)).assoc (up_ok (odd_mul hx hy))
    (((up_assoc x).mul_mul (up_assoc y)).trans (up_assoc (x*y)).symm)

/-- Classification of Gaussian primes with odd real and even imaginary coordinate. -/
private theorem upright_cases (hp : Prime p) (ho : Upright p) :
    ((N p).Prime ∧ N p % 4 = 1) ∨
    ∃ n : ℕ, n.Prime ∧ n % 4 = 3 ∧ (p = (n:G) ∨ p = -(n:G)) := by
  obtain ⟨n,hn,hdiv⟩ := Nat.exists_prime_and_dvd (show N p ≠ 1 by
    intro h
    exact hp.not_isUnit (Zsqrtd.norm_eq_one_iff.mp h))
  obtain ⟨t,ht⟩ := lies_above hp hn hdiv
  by_cases ht' : IsUnit t
  · have h : Associated (n:G) p := by
      rw [ht]
      exact associated_mul_unit_left p t ht'
    let : Fact n.Prime := ⟨hn⟩
    have hn3 := GaussianInt.mod_four_eq_three_of_nat_prime_of_prime n (h.symm.prime hp)
    have hu : Upright (n:G) := by
      simp only [Upright, Zsqrtd.re_natCast, Zsqrtd.im_natCast, Int.odd_iff, Int.even_iff]
      omega
    exact Or.inr ⟨n, hn, hn3, hu.assoc ho h⟩
  · have he : N p * N t = n^2 := by rw [← norm_mul, ← ht, norm_nat]
    have he' : N p = n := ((hn.mul_eq_prime_sq_iff (mt Zsqrtd.norm_eq_one_iff.mp hp.not_isUnit)
      (mt Zsqrtd.norm_eq_one_iff.mp ht')).mp he).1
    refine Or.inl ⟨he'.symm ▸ hn,?_⟩
    have hr := Int.odd_iff.mp ho.1
    have hi := Int.even_iff.mp ho.2
    have h1 := Int.sq_emod_four p.re
    have h2 := Int.sq_emod_four p.im
    have h3 := norm_components p
    omega

private theorem sym_eq_of_nonnegative (hp : Prime p) (hq : Prime q)
    (h : 0 ≤ sym p q * sym q p) : sym p q = sym q p := by
  have he : sym p q = 0 ↔ sym q p = 0 := by
    rw [sym_zero, sym_zero]
    exact ⟨fun a => (hp.associated_of_dvd hq a).dvd',
      fun a => (hq.associated_of_dvd hp a).dvd'⟩
  rcases sym_trichotomy p q with h₁|h₁|h₁ <;>
    rcases sym_trichotomy q p with h₂|h₂|h₂ <;> simp [h₁,h₂] at h he ⊢

private theorem split_reciprocity (hp : (N p).Prime) (hm : N p % 4 = 1) (ho : Upright p)
    (hq : (N q).Prime) (hn : N q % 4 = 1) (ht : Upright q) :
    sym p q = sym q p := by
  apply sym_eq_of_nonnegative (prime_of_norm hp) (prime_of_norm hq)
  let : NeZero (N p) := ⟨hp.ne_zero⟩
  let : NeZero (N q) := ⟨hq.ne_zero⟩
  rw [sym_split hp hm ho.1, sym_split hq hn ht.1,
    show dot q p = dot p q by unfold dot; ring, ← jacobiSym.mul_right]
  have h4 : N p * N q % 4 = 1 := by rw [Nat.mul_mod, hm, hn]
  have hod : Odd (dot p q) := (ho.1.mul ht.1).add_even (ho.2.mul_right _)
  have hdet : ((N p * N q : ℕ) : ℤ) =
      (dot p q)^2 + (p.re*q.im-p.im*q.re)^2 := by
    rw [Nat.cast_mul, norm_components, norm_components]
    unfold dot
    ring
  rcases jacobi_square_mod h4 hod hdet with h|h <;> omega

private theorem inert_reciprocity (hp : Prime p) (ho : Upright p)
    {n : ℕ} [Fact n.Prime] (hn : n % 4 = 3) : sym p (n:G) = sym (n:G) p := by
  have hnp := GaussianInt.prime_of_nat_prime_of_mod_four_eq_three n hn
  rcases upright_cases hp ho with ⟨hs, hm⟩|⟨m,hm,hm3,h⟩
  · rw [sym_inert hn, ← int_N,
      jacobiSym.quadratic_reciprocity_one_mod_four hm (Nat.odd_iff.mpr (by omega))]
    simpa only [Int.cast_natCast] using sym_split_int hs ho.1 (n:ℤ)
  · apply sym_eq_of_nonnegative hp hnp
    let : Fact m.Prime := ⟨hm⟩
    have ha : Associated p (m:G) := by
      rcases h with h|h
      · rw [h]
      · rw [h]
        exact (Associated.refl _).neg_left
    rw [sym_assoc ha, sym_inert hm3, sym_inert hn, ← int_N, ← int_N,
      norm_nat, show N p = N (m:G) by
        rcases h with h|h <;> simp [h,norm_neg], norm_nat, Nat.cast_pow, Nat.cast_pow]
    exact mul_nonneg (by rcases jacobi_square (n:ℤ) m with h|h <;> omega)
      (by rcases jacobi_square (m:ℤ) n with h|h <;> omega)

/-- Gaussian quadratic reciprocity with odd real and even imaginary parts. -/
theorem reciprocity (hp : Prime p) (ho : Upright p) (hq : Prime q) (ht : Upright q) :
    sym p q = sym q p := by
  rcases upright_cases hp ho with ⟨hs,hm⟩|⟨m,hm,hm3,h⟩
  · rcases upright_cases hq ht with ⟨hs',hm'⟩|⟨n,hn,hn3,h⟩
    · exact split_reciprocity hs hm ho hs' hm' ht
    · let : Fact n.Prime := ⟨hn⟩
      rcases h with rfl|rfl
      · exact inert_reciprocity hp ho hn3
      · rw [sym_neg hp, sym_assoc (Associated.refl _).neg_left]
        exact inert_reciprocity hp ho hn3
  · let : Fact m.Prime := ⟨hm⟩
    rcases h with rfl|rfl
    · exact (inert_reciprocity hq ht hm3).symm
    · rw [sym_neg hq, sym_assoc (Associated.refl _).neg_left]
      exact (inert_reciprocity hq ht hm3).symm

end
end GoldbachCircleToolkit.GaussianJacobi

namespace GoldbachCircleToolkit.GaussianJacobi
noncomputable section
open scoped Classical

variable {p x y D : G} {a b : ℤ}

def eps (a : ℤ) : ℤ := ZMod.χ₈ (a : ZMod 8)

private theorem eps_mul (a b : ℤ) : eps (a*b) = eps a * eps b := by
  rw [eps, Int.cast_mul, map_mul, eps, eps]

private theorem eps_one : eps 1 = 1 := by simp [eps]

private theorem eps_neg (a : ℤ) : eps (-a) = eps a := by
  have hm : eps (-1) = 1 := by rw [eps, ZMod.χ₈_int_eq_if_mod_eight]; decide
  rw [← neg_one_mul, eps_mul, hm, one_mul]

private theorem eps_abs (a : ℤ) : ZMod.χ₈ (a.natAbs : ZMod 8) = eps a := by
  rw [← Int.cast_natCast, Int.natCast_natAbs]
  change eps |a| = _
  rcases le_total 0 a with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, eps_neg]

private theorem eps_sq (ha : Odd a) : eps (a^2) = 1 := by
  have h := Int.odd_iff.mp ha
  rw [sq, eps_mul, eps, ZMod.χ₈_int_eq_if_mod_eight]
  split_ifs <;> omega

private theorem eps_congr (h : (8 : ℤ) ∣ a-b) : eps a = eps b := by
  have he : (b : ZMod 8) = (a : ZMod 8) := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr h
  rw [eps, eps, he]

def linear (x : G) : ℤ := x.re + x.im

private theorem linear_neg (x : G) : linear (-x) = -(linear x) := by
  simp only [linear, Zsqrtd.re_neg, Zsqrtd.im_neg]
  ring

private theorem linear_mul (hx : Upright x) (hy : Upright y) :
    eps (linear (x*y)) = eps (linear x) * eps (linear y) := by
  rw [← eps_mul]
  apply eps_congr
  obtain ⟨r, hr⟩ := hx.2
  obtain ⟨s, hs⟩ := hy.2
  refine ⟨-r*s, ?_⟩
  simp only [linear, Zsqrtd.re_mul, Zsqrtd.im_mul, hr, hs]
  ring

private theorem Upright.not_dvd (hx : Upright x) : ¬ twoPrime ∣ x := by
  rw [← even_norm_iff]
  have h1 := Int.sq_emod_two x.re
  have h2 := Int.sq_emod_two x.im
  have h3 := norm_components x
  have hr := Int.odd_iff.mp hx.1
  have hi := Int.even_iff.mp hx.2
  rw [Nat.even_iff]
  omega

private theorem not_dvd_pi (hp : Prime p) (ho : ¬ twoPrime ∣ p) : ¬ p ∣ twoPrime :=
  fun h => ho (hp.associated_of_dvd prime_twoPrime h).dvd'

private theorem sym_i_two (hp : Prime p) (ho : ¬ twoPrime ∣ p) : sym p i = sym p 2 := by
  have he := sym_sq hp (not_dvd_pi hp ho)
  rw [show twoPrime ^ 2 = 2*i by decide, sym_mul hp] at he
  rcases sym_trichotomy p 2 with h|h|h <;> rw [h] at he ⊢ <;> omega

private theorem sym_i_up (hp : Prime p) (ho : Upright p) :
    sym p i = eps p.norm := by
  rcases upright_cases hp ho with ⟨hs,hm⟩|⟨n,hn,hn3,h⟩
  · rw [sym_i_two hp ho.not_dvd, ← int_N, eps, Int.cast_natCast,
      ← jacobiSym.at_two (Nat.odd_iff.mpr (by omega : N p % 2 = 1))]
    simpa using sym_split_int hs ho.1 2
  · let : Fact n.Prime := ⟨hn⟩
    have ha : Associated p (n:G) := by
      rcases h with h|h
      · rw [h]
      · rw [h]
        exact (Associated.refl _).neg_left
    have he : N p = n^2 := by rcases h with h|h <;> simp [h, norm_neg, norm_nat]
    rw [sym_assoc ha, sym_inert hn3, ← int_N, norm_i, Nat.cast_one,
      jacobiSym.one_left, ← int_N, he, Nat.cast_pow, eps_sq]
    rw [Int.odd_iff]
    omega

private theorem sym_pi_up (hp : Prime p) (ho : Upright p) :
    sym p twoPrime = eps (linear p) := by
  rcases upright_cases hp ho with ⟨hs,hm⟩|⟨n,hn,hn3,h⟩
  · have hl : Odd (linear p) := ho.1.add_even ho.2
    have hd : linear p ∣ (N p:ℤ) - 2*p.im^2 := by
      refine ⟨p.re-p.im, ?_⟩
      rw [norm_components, linear]
      ring
    have he : sym p twoPrime =
        eps (linear p) * jacobiSym (p.im^2) (linear p).natAbs := by
      rw [sym_split hs hm ho.1, show dot p twoPrime = linear p by simp [twoPrime,i,dot,linear],
        jacobi_transform hm hl hd, jacobiSym.mul_left, jacobiSym.at_two hl.natAbs, eps_abs]
    have hne := sym_ne_zero (not_dvd_pi hp ho.not_dvd)
    rcases jacobi_square p.im (linear p).natAbs with h|h
    · rw [h,mul_zero] at he
      exact (hne he).elim
    · rwa [h,mul_one] at he
  · let : Fact n.Prime := ⟨hn⟩
    have ha : Associated p (n:G) := by
      rcases h with h|h
      · rw [h]
      · rw [h]
        exact (Associated.refl _).neg_left
    rw [sym_assoc ha, sym_inert hn3, ← int_N, norm_twoPrime, Nat.cast_two,
      jacobiSym.at_two (Nat.odd_iff.mpr (by omega : n % 2 = 1))]
    rcases h with h|h <;> rw [h]
    · simp [linear, eps]
    · rw [linear_neg, eps_neg]
      simp [linear, eps]

private theorem up_norm (x : G) : (up x).norm = x.norm := by
  rw [← int_N, ← int_N]
  unfold up
  split <;> simp [norm_mul, norm_i]

/-- The supplementary law for the imaginary unit. -/
theorem sym_i (hp : Prime p) (ho : ¬ twoPrime ∣ p) :
    sym p i = eps p.norm := by
  rw [← sym_assoc (up_assoc p), sym_i_up ((up_assoc p).symm.prime hp) (up_ok ho), up_norm]

/-- The supplementary law for the ramified prime above two. -/
theorem sym_pi (hp : Prime p) (ho : ¬ twoPrime ∣ p) :
    sym p twoPrime = eps (linear (up p)) := by
  rw [← sym_assoc (up_assoc p), sym_pi_up ((up_assoc p).symm.prime hp) (up_ok ho)]

end
end GoldbachCircleToolkit.GaussianJacobi

namespace GoldbachCircleToolkit.GaussianJacobi
noncomputable section
open scoped Classical

variable {D E p x y : G} {χ ψ : G → ℤ}

private theorem eight_components (h : (8:G) ∣ x-y) :
    (8:ℤ) ∣ x.re-y.re ∧ (8:ℤ) ∣ x.im-y.im := by
  obtain ⟨z, hz⟩ := h
  have hr := congrArg Zsqrtd.re hz
  have hi := congrArg Zsqrtd.im hz
  exact ⟨⟨z.re, by simpa [Zsqrtd.re_mul] using hr⟩, ⟨z.im, by simpa [Zsqrtd.im_mul] using hi⟩⟩

private theorem eight_of_mul (h : 8*D ∣ x-y) : (8:G) ∣ x-y :=
  (dvd_mul_right 8 D).trans h

private theorem up_congr (h : 8*D ∣ x-y) : 8*D ∣ up x - up y := by
  have hi := (eight_components (eight_of_mul h)).2
  have hh : Even x.im ↔ Even y.im := by rw [Int.even_iff,Int.even_iff]; omega
  unfold up
  simp only [hh]
  split
  · exact h
  · rw [← sub_mul]
    exact dvd_mul_of_dvd_left h _

private theorem unit_odd (hu : IsUnit x) : ¬ twoPrime ∣ x :=
  fun h => prime_twoPrime.not_isUnit (isUnit_of_dvd_unit h hu)

private theorem up_unit (hu : IsUnit x) : up x = 1 ∨ up x = -1 :=
  (up_ok (unit_odd hu)).unit (isUnit_of_dvd_unit (up_assoc x).dvd hu)

/-- A multiplicative symbol on odd Gaussian integers, with modulus 8D. -/
structure IsSymbol (D : G) (χ : G → ℤ) : Prop where
  mul : ∀ a b : G, ¬ twoPrime ∣ a → ¬ twoPrime ∣ b → χ (a*b) = χ a * χ b
  congr : ∀ a b : G, ¬ twoPrime ∣ a → ¬ twoPrime ∣ b → 8*D ∣ a-b → χ a = χ b
  prime : ∀ p : G, Prime p → ¬ twoPrime ∣ p → χ p = sym p D
  unit : ∀ a : G, IsUnit a → χ a = 1

theorem IsSymbol.product (h : IsSymbol D χ) (k : IsSymbol E ψ) :
    IsSymbol (D*E) (fun a => χ a * ψ a) where
  mul a b ha hb := by rw [h.mul _ _ ha hb, k.mul _ _ ha hb]; ring
  congr a b ha hb hd := by
    have hd₁ : 8*D ∣ a-b := (mul_dvd_mul_left _ (dvd_mul_right _ _)).trans hd
    have hd₂ : 8*E ∣ a-b := (mul_dvd_mul_left _ (dvd_mul_left _ _)).trans hd
    rw [h.congr _ _ ha hb hd₁, k.congr _ _ ha hb hd₂]
  prime p hp ho := by rw [h.prime _ hp ho, k.prime _ hp ho, sym_mul hp]
  unit a ha := by rw [h.unit _ ha, k.unit _ ha, one_mul]

private theorem symbol_zero : IsSymbol 0 (fun a => if IsUnit a then 1 else 0) where
  mul a b _ _ := by simp only [IsUnit.mul_iff]; split_ifs <;> simp_all
  congr a b _ _ hd := by simp only [mul_zero, zero_dvd_iff, sub_eq_zero] at hd; rw [hd]
  prime p hp _ := by rw [ite_eq_right hp.not_isUnit, sym_zero.mpr (dvd_zero _)]
  unit a ha := by rw [ite_eq_left ha]

private theorem symbol_one : IsSymbol 1 (fun _ => 1) where
  mul _ _ _ _ := by simp
  congr _ _ _ _ _ := rfl
  prime _ hp _ := (sym_one hp).symm
  unit _ _ := rfl

private theorem symbol_neg_one : IsSymbol (-1) (fun _ => 1) where
  mul _ _ _ _ := by simp
  congr _ _ _ _ _ := rfl
  prime _ hp _ := (sym_neg_one hp).symm
  unit _ _ := rfl

private theorem symbol_i : IsSymbol i (fun a => eps a.norm) where
  mul a b _ _ := by rw [Zsqrtd.norm_mul, eps_mul]
  congr a b _ _ hd := by
    apply eps_congr
    have h8 : ((8:ℕ):G) ∣ a-b := by simpa using eight_of_mul hd
    simpa using norm_congr h8
  prime _ hp ho := (sym_i hp ho).symm
  unit a ha := by rw [← int_N, norm_unit ha, Nat.cast_one, eps_one]

private theorem symbol_pi : IsSymbol twoPrime (fun a => eps (linear (up a))) where
  mul a b ha hb := by
    rcases up_mul ha hb with he|he
    · rw [he, linear_mul (up_ok ha) (up_ok hb)]
    · rw [he,linear_neg, eps_neg, linear_mul (up_ok ha) (up_ok hb)]
  congr a b _ _ hd := by
    obtain ⟨hr,hi⟩ := eight_components (eight_of_mul (up_congr hd))
    apply eps_congr
    rw [linear,linear,show (up a).re+(up a).im-((up b).re+(up b).im) =
      (up a).re-(up b).re+((up a).im-(up b).im) by ring]
    exact dvd_add hr hi
  prime _ hp ho := (sym_pi hp ho).symm
  unit a ha := by
    rcases up_unit ha with h|h
    · rw [h,show linear 1 = 1 by decide,eps_one]
    · rw [h, linear_neg, eps_neg, show linear 1 = 1 by decide,eps_one]

private theorem symbol_upright (hp : Prime p) (ht : Upright p) :
    IsSymbol p (fun a => sym p (up a)) where
  mul a b ha hb := by
    rcases up_mul ha hb with he|he
    · rw [he, sym_mul hp]
    · rw [he, sym_neg hp, sym_mul hp]
  congr a b _ _ hd := sym_congr ((dvd_mul_left p 8).trans (up_congr hd))
  prime q hq ho := by
    rw [reciprocity hp ht ((up_assoc q).symm.prime hq) (up_ok ho), sym_assoc (up_assoc q)]
  unit a ha := by
    rcases up_unit ha with h|h
    · rw [h, sym_one hp]
    · rw [h, sym_neg_one hp]

private def Good (D : G) : Prop := ∃ χ : G → ℤ, IsSymbol D χ

private theorem Good.mul (hd : Good D) (he : Good E) : Good (D*E) := by
  obtain ⟨χ,hχ⟩ := hd
  obtain ⟨ψ,hψ⟩ := he
  exact ⟨_, hχ.product hψ⟩

private theorem good_unit (hu : IsUnit x) : Good x := by
  rcases unit_cases hu with rfl|rfl|rfl|rfl
  · exact ⟨_,symbol_one⟩
  · exact ⟨_,symbol_neg_one⟩
  · exact ⟨_,symbol_i⟩
  · rw [← neg_one_mul]
    exact ⟨_,symbol_neg_one.product symbol_i⟩

private theorem Good.assoc (hd : Good D) (h : Associated D E) : Good E := by
  obtain ⟨u,rfl⟩ := h
  exact hd.mul (good_unit u.isUnit)

private theorem good_prime (hp : Prime p) : Good p := by
  by_cases ho : twoPrime ∣ p
  · exact Good.assoc ⟨_,symbol_pi⟩ (prime_twoPrime.associated_of_dvd hp ho)
  · exact Good.assoc ⟨_,symbol_upright ((up_assoc p).symm.prime hp) (up_ok ho)⟩ (up_assoc p)

/-- The Gaussian Jacobi symbol with numerator D has period 8D on odd denominators. -/
theorem character (D : G) : ∃ χ : G → ℤ, IsSymbol D χ := by
  change Good D
  induction D using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact ⟨_,symbol_zero⟩
  | h₂ x hu => exact good_unit hu
  | h₃ a p ha hp ih => exact (good_prime hp).mul ih

theorem IsSymbol.root_of_one (h : IsSymbol D χ) (hp : Prime p)
    (ho : ¬ twoPrime ∣ p) (hc : χ p = 1) : ∃ t : G, p ∣ t^2-D := by
  rw [h.prime _ hp ho] at hc
  have hd : ¬ p ∣ D := fun hd => by rw [sym_zero.mpr hd] at hc; omega
  exact (sym_eq_one hd).mp hc

/-- If every prime divisor of a coprime odd denominator splits, the symbol equals one. -/
theorem IsSymbol.one_of_all (h : IsSymbol D χ) (a : G) (ha : a ≠ 0)
    (hc : IsCoprime a D)
    (hall : ∀ p : G, Prime p → p ∣ a → ¬ twoPrime ∣ p ∧ ∃ t : G, p ∣ t^2-D) :
    χ a = 1 := by
  induction a using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (ha rfl).elim
  | h₂ a hu => exact h.unit _ hu
  | h₃ a p ha' hp ih =>
    obtain ⟨ho,hr⟩ := hall p hp (dvd_mul_right _ _)
    have hnp : ¬ p ∣ D := hp.coprime_iff_not_dvd.mp
      (hc.of_isCoprime_of_dvd_left (dvd_mul_right p a))
    have hh (q : G) (hq : Prime q) (hd : q ∣ a) := hall q hq (dvd_mul_of_dvd_right hd p)
    have hna : ¬ twoPrime ∣ a :=
      fun hd => (hh _ prime_twoPrime hd).1 (dvd_refl _)
    rw [h.mul _ _ ho hna, h.prime _ hp ho, (sym_eq_one hnp).mpr hr,
        ih ha' (hc.of_isCoprime_of_dvd_left (dvd_mul_left _ _)) hh, one_mul]

/-- Square-root solvability is identical at congruent odd primes, even if a root is zero. -/
theorem same_splitting (D : G) (hp : Prime p) {q : G} (hq : Prime q)
    (ho : ¬ twoPrime ∣ p) (ht : ¬ twoPrime ∣ q) (hd : 8*D ∣ p-q) :
    (∃ t : G, p ∣ t^2-D) ↔ (∃ t : G, q ∣ t^2-D) := by
  obtain ⟨χ,h⟩ := character D
  have he := h.congr _ _ ho ht hd
  rw [h.prime _ hp ho,h.prime _ hq ht] at he
  exact not_iff_not.mp (sym_eq_neg_one.symm.trans (by rw [he,sym_eq_neg_one]))

end
end GoldbachCircleToolkit.GaussianJacobi
