/-
SPDX-License-Identifier: Apache-2.0

Adapted by @zzgtzsgm from the Energy, Diagonal and Average sections of
CGandGameEngineLearner/goldbach-proofs, PR #17170, commit
36dfdf9da2eaae9b152854383713b64c004ac6e8,
lean/Conjectures/TriangleLogSaving/Mv08/Distribution.lean.
Original notice (Apache-2.0)
/- SPDX-License-Identifier: Apache-2.0
   Moving Vaughan cutoffs in the three prime bands. Joint proof of MV08 and MV09.
   The two versions use disjoint namespaces for independent reuse.
-/
-/
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.Convert
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fourth moments of short fractions modulo varying integers

For a finite family of frequencies in ℤ/mℤ, `fourth_eval` expresses the
complete fourth moment as a weighted count of equal pair sums. Frequencies
may repeat. With weights of norm at most one, `fourth_subset` bounds the
fourth power of the sum of absolute values on any subset of the grid.

For frequencies h/p with p prime and 0 < 2h < p, `diagonal_bound` counts
the exact rational relations. Every other relation forces the modulus
to divide a nonzero integer. Combining the two counts gives
`mean_fourth_complete` for the complete grids and `mean_fourth` for
arbitrary samples. We index the positive moduli by k + 1 to include
modulus one without requiring any instance arguments from the caller.
-/

namespace GoldbachCircleToolkit.ShortFractionFourthMomentKit

open Finset
open scoped Classical ComplexConjugate
noncomputable section

variable {ι : Type*}

/-- The fourth power version of the finite Cauchy inequality. -/
private theorem sum_four (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 4 ≤ (s.card : ℝ) ^ 3 * ∑ i ∈ s, (f i) ^ 4 := by
  have h : (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have g : (∑ i ∈ s, (f i) ^ 2) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ((f i) ^ 2) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  calc
    _ = ((∑ i ∈ s, f i) ^ 2) ^ 2 := by ring
    _ ≤ ((s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h 2
    _ = (s.card : ℝ) ^ 2 * (∑ i ∈ s, (f i) ^ 2) ^ 2 := mul_pow _ _ _
    _ ≤ (s.card : ℝ) ^ 2 * ((s.card : ℝ) * ∑ i ∈ s, ((f i) ^ 2) ^ 2) := by gcongr
    _ = _ := by simp_rw [← pow_mul]; norm_num; ring

/-- Two ordered pairs of indices. -/
abbrev Quad (ι : Type*) := (ι × ι) × (ι × ι)

/-- Ordered quadruples, including repetitions. -/
def quads (s : Finset ι) : Finset (Quad ι) := (s ×ˢ s) ×ˢ (s ×ˢ s)

private theorem card_quads (s : Finset ι) : (quads s).card = s.card ^ 4 := by
  simp only [quads, card_product]
  ring

section Fourier
variable {m : ℕ} [NeZero m]

/-- The unnormalized sum of weighted additive characters. -/
def row (s : Finset ι) (v : ι → ZMod m) (w : ι → ℂ) (n : ZMod m) : ℂ :=
  ∑ i ∈ s, w i * ZMod.stdAddChar (n * v i)

/-- Frequency of a product of two characters. -/
def pairSum (v : ι → ZMod m) (u : ι × ι) : ZMod m := v u.1 + v u.2

/-- Equal pair sums in the residue ring. -/
def collision (v : ι → ZMod m) (x : Quad ι) : Prop := pairSum v x.1 = pairSum v x.2

/-- Weight of a term in the expansion of the fourth power. -/
def coefficient (w : ι → ℂ) (x : Quad ι) : ℂ := (w x.1.1 * w x.1.2) * conj (w x.2.1 * w x.2.2)

private lemma row_sq (s : Finset ι) (v : ι → ZMod m) (w : ι → ℂ) (n : ZMod m) :
    (row s v w n) ^ 2 = row (s ×ˢ s) (pairSum v) (fun x => w x.1 * w x.2) n := by
  unfold row
  rw [sq, sum_mul_sum, sum_product]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp only [pairSum, mul_add, AddChar.map_add_eq_mul]
  ring

private theorem fourth_expand (s : Finset ι) (v : ι → ZMod m) (w : ι → ℂ) (n : ZMod m) :
    ((‖row s v w n‖ ^ 4 : ℝ) : ℂ) = ∑ x ∈ quads s,
      coefficient w x * ZMod.stdAddChar (n * (pairSum v x.1 - pairSum v x.2)) := by
  have e : ‖row s v w n‖ ^ 4 = Complex.normSq ((row s v w n) ^ 2) := by
    rw [Complex.normSq_eq_norm_sq, norm_pow]
    ring
  rw [e, ← Complex.mul_conj, row_sq]
  unfold row quads
  rw [map_sum, sum_mul_sum, sum_product (s ×ˢ s) (s ×ˢ s)]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp only [coefficient, sub_eq_add_neg, mul_add, mul_neg, AddChar.map_add_eq_mul,
    AddChar.map_neg_eq_conj, map_mul]
  ring

/-- Orthogonality retains precisely the ordered quadruples with equal pair sums. -/
theorem fourth_eval (s : Finset ι) (v : ι → ZMod m) (w : ι → ℂ) :
    ((∑ n : ZMod m, ‖row s v w n‖ ^ 4 : ℝ) : ℂ) =
      ∑ x ∈ (quads s).filter (collision v), coefficient w x * (m : ℂ) := by
  rw [Complex.ofReal_sum]
  simp_rw [fourth_expand]
  rw [sum_comm, sum_filter]
  apply sum_congr rfl
  intro x _
  rw [← mul_sum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar m), ZMod.card]
  by_cases h : collision v x
  · rw [ite_eq_left h, ite_eq_left (sub_eq_zero.mpr h)]
  · rw [ite_eq_right h, ite_eq_right (fun e => h (sub_eq_zero.mp e))]
    simp

/-- For bounded weights the unweighted collision count gives an upper bound. -/
theorem fourth_complete (s : Finset ι) (v : ι → ZMod m) (w : ι → ℂ)
    (hw : ∀ i ∈ s, ‖w i‖ ≤ 1) :
    (∑ n : ZMod m, ‖row s v w n‖ ^ 4) ≤
      (m : ℝ) * ((quads s).filter (collision v)).card := by
  calc
    _ = ‖((∑ n : ZMod m, ‖row s v w n‖ ^ 4 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    _ = ‖∑ x ∈ (quads s).filter (collision v), coefficient w x * (m : ℂ)‖ := by rw [fourth_eval]
    _ ≤ ∑ x ∈ (quads s).filter (collision v), ‖coefficient w x * (m : ℂ)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _x ∈ (quads s).filter (collision v), (m : ℝ) := by
      apply sum_le_sum
      intro x hx
      have hx' := (mem_filter.mp hx).1
      simp only [quads, mem_product] at hx'
      have h : ‖coefficient w x‖ ≤ 1 := by
        rw [coefficient, norm_mul, RCLike.norm_conj, norm_mul, norm_mul]
        have h₁ := hw _ hx'.1.1
        have h₂ := hw _ hx'.1.2
        have h₃ := hw _ hx'.2.1
        have h₄ := hw _ hx'.2.2
        convert mul_le_mul (mul_le_mul h₁ h₂ (by positivity) zero_le_one)
          (mul_le_mul h₃ h₄ (by positivity) zero_le_one) (by positivity)
          (by positivity) using 1
        norm_num
      rw [norm_mul, Complex.norm_natCast]
      exact mul_le_of_le_one_left (by positivity) h
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

/-- A bound for the fourth power of the sampled ℓ¹ norm, including the empty grid. -/
theorem fourth_subset (s : Finset ι) (v : ι → ZMod m) (w : ι → ℂ)
    (hw : ∀ i ∈ s, ‖w i‖ ≤ 1) (t : Finset (ZMod m)) :
    (∑ n ∈ t, ‖row s v w n‖) ^ 4 ≤
      (t.card : ℝ) ^ 3 * ((m : ℝ) * ((quads s).filter (collision v)).card) := by
  refine (sum_four _ _).trans ?_
  exact mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun _ _ _ => by positivity)).trans (fourth_complete s v w hw)) (by positivity)

end Fourier
/-! ## Exact rational relations -/

/-- The pair (p, h) represents h/p. Conditions on p and h are packaged in `Short`. -/
abbrev FractionIndex := ℕ × ℕ

/-- Numerator of a sum of two fractions before reduction. -/
def num (x : FractionIndex × FractionIndex) : ℕ := x.1.2 * x.2.1 + x.2.2 * x.1.1

/-- Product of the denominators. -/
def den (x : FractionIndex × FractionIndex) : ℕ := x.1.1 * x.2.1

/-- Signed difference of the two pair sums after clearing their denominators. -/
def diff (x : Quad FractionIndex) : ℤ :=
  ((num x.1 * den x.2 : ℕ) : ℤ) - ((num x.2 * den x.1 : ℕ) : ℤ)

/-- Positive fractions strictly below one half, with prime denominator. -/
structure Short (a : FractionIndex) : Prop where
  prime : a.1.Prime
  pos : 0 < a.2
  small : 2 * a.2 < a.1

variable {a b c d : FractionIndex}

private lemma den_unique (ha : Short a) (hb : Short b) (hc : Short c) (hd : Short d)
    (hne : a.1 ≠ b.1) (h : num (a, b) * den (c, d) = num (c, d) * den (a, b)) :
    a.1 = c.1 ∨ a.1 = d.1 := by
  have hnd : ¬a.1 ∣ b.1 := fun z => hne ((Nat.prime_dvd_prime_iff_eq ha.prime hb.prime).mp z)
  have hna : ¬a.1 ∣ a.2 := Nat.not_dvd_of_pos_of_lt ha.pos (by have := ha.small; omega)
  have hnn : ¬a.1 ∣ num (a, b) := by
    change ¬a.1 ∣ a.2 * b.1 + b.2 * a.1
    rw [Nat.dvd_add_left (Nat.dvd_mul_left _ _), ha.prime.dvd_mul]
    exact not_or.mpr ⟨hna, hnd⟩
  have hv : a.1 ∣ num (a, b) * den (c, d) := by
    rw [h]
    exact (Nat.dvd_mul_right a.1 b.1).trans (Nat.dvd_mul_left _ _)
  have hr : a.1 ∣ c.1 * d.1 := (ha.prime.dvd_mul.mp hv).resolve_left hnn
  rwa [ha.prime.dvd_mul, Nat.prime_dvd_prime_iff_eq ha.prime hc.prime,
    Nat.prime_dvd_prime_iff_eq ha.prime hd.prime] at hr

private lemma den_unique_pair (ha : Short a) (hb : Short b) (hc : Short c) (hd : Short d)
    (hne : a.1 ≠ b.1) (h : num (a, b) * den (c, d) = num (c, d) * den (a, b)) :
    (a.1 = c.1 ∧ b.1 = d.1) ∨ (a.1 = d.1 ∧ b.1 = c.1) := by
  have hu := den_unique ha hb hc hd hne h
  have hv := den_unique hb ha hc hd (Ne.symm hne) (by
    simpa only [num, den, add_comm, mul_comm b.1 a.1] using h)
  grind

private lemma match_num (ha : Short a) (hb : Short b) (hc : Short c)
    (hne : a.1 ≠ b.1) (hac : a.1 = c.1) (hbd : b.1 = d.1)
    (h : num (a, b) * den (c, d) = num (c, d) * den (a, b)) : a = c ∧ b = d := by
  simp only [num, den, ← hac, ← hbd] at h
  have he := Nat.eq_of_mul_eq_mul_right (Nat.mul_pos ha.prime.pos hb.prime.pos) h
  have ha0 := ha.small
  have hc0 := hc.small
  have hn : a.1.Coprime b.1 := ha.prime.coprime_iff_not_dvd.mpr
    (fun z => hne ((Nat.prime_dvd_prime_iff_eq ha.prime hb.prime).mp z))
  have hm : a.2 * b.1 ≡ c.2 * b.1 [MOD a.1] := by
    have hm1 : a.2 * b.1 + b.2 * a.1 ≡ c.2 * b.1 + d.2 * a.1 [MOD a.1] := he ▸ .refl _
    have hm2 : b.2 * a.1 ≡ 0 [MOD a.1] := Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_mul_left _ _)
    have hm3 : d.2 * a.1 ≡ 0 [MOD a.1] := Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_mul_left _ _)
    simpa using (((Nat.ModEq.refl _).add hm2).symm.trans hm1).trans ((Nat.ModEq.refl _).add hm3)
  have h₂ := (Nat.ModEq.cancel_right_of_coprime hn hm).eq_of_lt_of_lt
    (by omega) (by omega)
  rw [h₂] at he
  exact ⟨Prod.ext hac h₂, Prod.ext hbd (Nat.eq_of_mul_eq_mul_right ha.prime.pos
    (Nat.add_left_cancel he))⟩

/-- An equality over the rationals is a matching of pairs up to permutation,
unless all four denominators agree and the numerator sums coincide. -/
theorem rational_cases (ha : Short a) (hb : Short b) (hc : Short c) (hd : Short d)
    (h : num (a, b) * den (c, d) = num (c, d) * den (a, b)) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) ∨
    (a.1 = b.1 ∧ a.1 = c.1 ∧ a.1 = d.1 ∧ a.2 + b.2 = c.2 + d.2) := by
  by_cases hne : a.1 ≠ b.1
  · rcases den_unique_pair ha hb hc hd hne h with ⟨hac, hbd⟩ | ⟨had, hbc⟩
    · exact .inl (match_num ha hb hc hne hac hbd h)
    · exact .inr (.inl (match_num ha hb hd hne had hbc (by
        simpa only [num, den, add_comm, mul_comm d.1 c.1] using h)))
  have hab := not_not.mp hne
  have hcd : c.1 = d.1 := by
    by_contra hne'
    have := den_unique_pair hc hd ha hb hne' h.symm
    grind
  simp only [num, den, ← hab, ← hcd] at h
  have hs : (a.2 + b.2) * c.1 = (c.2 + d.2) * a.1 := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos ha.prime.pos hc.prime.pos)
    convert h using 1 <;> ring
  have hdiv : a.1 ∣ (a.2 + b.2) * c.1 := hs.symm ▸ (Nat.dvd_mul_left _ _)
  have hsmall : ¬a.1 ∣ a.2 + b.2 := Nat.not_dvd_of_pos_of_lt (by have := ha.pos; omega)
    (by have := ha.small; have := hb.small; omega)
  have hac := (Nat.prime_dvd_prime_iff_eq ha.prime hc.prime).mp
    ((ha.prime.dvd_mul.mp hdiv).resolve_left hsmall)
  rw [← hac] at hs
  exact .inr (.inr ⟨hab, hac, hac.trans hcd, Nat.eq_of_mul_eq_mul_right ha.prime.pos hs⟩)

/-- Number of exact additive relations between the short fractions. -/
theorem diagonal_bound (P H : Finset ℕ) (h : ∀ x ∈ P ×ˢ H, Short x) :
    ((quads (P ×ˢ H)).filter (fun x => diff x = 0)).card ≤
      2 * (P.card * H.card) ^ 2 + P.card * H.card ^ 3 := by
  let S := P ×ˢ H
  let E := (quads S).filter (fun x => diff x = 0)
  -- The two permutations of a pair, then a common denominator with three free numerators.
  let A := (S ×ˢ S).image (fun ab => (ab, ab))
  let B := (S ×ˢ S).image (fun ab => (ab, (ab.2, ab.1)))
  let C := (P ×ˢ (H ×ˢ (H ×ˢ H))).image (fun z =>
    (((z.1, z.2.1), (z.1, z.2.2.1)), ((z.1, z.2.2.2), (z.1, z.2.1 + z.2.2.1 - z.2.2.2))))
  have hsub : E ⊆ A ∪ B ∪ C := by
    rintro ⟨⟨a, b⟩, c, d⟩ hx
    simp only [E, quads, mem_filter, mem_product, diff, sub_eq_zero, Nat.cast_inj] at hx
    obtain ⟨⟨⟨ha, hb⟩, hc, hd⟩, he⟩ := hx
    rcases rational_cases (h _ ha) (h _ hb) (h _ hc) (h _ hd) he with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hab, hac, had, hf⟩
    · exact mem_union.mpr (.inl (mem_union.mpr (.inl
        (mem_image.mpr ⟨(a, b), mem_product.mpr ⟨ha, hb⟩, rfl⟩))))
    · exact mem_union.mpr (.inl (mem_union.mpr (.inr
        (mem_image.mpr ⟨(a, b), mem_product.mpr ⟨ha, hb⟩, rfl⟩))))
    · apply mem_union.mpr
      right
      apply mem_image.mpr
      simp only [S, mem_product] at ha hb hc
      refine ⟨(a.1, a.2, b.2, c.2), ?_, ?_⟩
      · simp only [mem_product]
        exact ⟨ha.1, ha.2, hb.2, hc.2⟩
      · dsimp only
        rw [hf, Nat.add_sub_cancel_left]
        exact Prod.ext (Prod.ext rfl (Prod.ext hab rfl))
          (Prod.ext (Prod.ext hac rfl) (Prod.ext had rfl))
  calc
    E.card ≤ (A ∪ B ∪ C).card := card_le_card hsub
    _ ≤ (A ∪ B).card + C.card := card_union_le _ _
    _ ≤ A.card + B.card + C.card := Nat.add_le_add_right (card_union_le _ _) _
    _ ≤ (S ×ˢ S).card + (S ×ˢ S).card + (P ×ˢ (H ×ˢ (H ×ˢ H))).card :=
      Nat.add_le_add (Nat.add_le_add card_image_le card_image_le) card_image_le
    _ = _ := by simp only [S, card_product]; ring

/-! ## Averaging over positive moduli -/

/-- The residue of h/p, used only for denominators coprime to m. -/
def freq (m : ℕ) (a : FractionIndex) : ZMod m := (a.2 : ZMod m) * (a.1 : ZMod m)⁻¹

/-- Restrict to denominators invertible modulo m. -/
def valid (m : ℕ) (S : Finset FractionIndex) : Finset FractionIndex :=
  S.filter (fun a => a.1.Coprime m)

/-- Additive relations among the retained fractions modulo k + 1. -/
def hits (S : Finset FractionIndex) (k : ℕ) : Finset (Quad FractionIndex) :=
  (quads (valid (k + 1) S)).filter (collision (freq (k + 1)))

private lemma freq_clear {a b : FractionIndex} {m : ℕ} (ha : a.1.Coprime m) (hb : b.1.Coprime m) :
    pairSum (freq m) (a, b) * den (a, b) = (num (a, b) : ZMod m) := by
  have h₁ := ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime _ _).mpr ha)
  have h₂ := ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime _ _).mpr hb)
  simp only [pairSum, freq, den, num, Nat.cast_mul, Nat.cast_add]
  calc
    _ = (a.2 : ZMod m) * b.1 * ((a.1 : ZMod m) * (a.1 : ZMod m)⁻¹) +
      (b.2 : ZMod m) * a.1 * ((b.1 : ZMod m) * (b.1 : ZMod m)⁻¹) := by ring
    _ = _ := by rw [h₁, h₂, mul_one, mul_one]

private lemma hits_implies {S : Finset FractionIndex} {k : ℕ} {x : Quad FractionIndex}
    (hx : x ∈ hits S k) : x ∈ quads S ∧ k + 1 ∣ (diff x).natAbs := by
  obtain ⟨⟨a, b⟩, c, d⟩ := x
  simp only [hits, quads, valid, mem_filter, mem_product, collision] at hx
  obtain ⟨⟨⟨⟨ha, h₁⟩, ⟨hb, h₂⟩⟩, ⟨hc, h₃⟩, ⟨hd, h₄⟩⟩, he⟩ := hx
  constructor
  · simp only [quads, mem_product]
    exact ⟨⟨ha, hb⟩, hc, hd⟩
  · rw [← Int.natAbs_natCast (k + 1), Int.natAbs_dvd_natAbs,
      ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [diff, Int.cast_sub, sub_eq_zero]
    push_cast
    rw [← freq_clear h₁ h₂, ← freq_clear h₃ h₄, he]
    ring

/-- Exact relations may contribute at every modulus. For a nonzero difference,
count only its positive divisors. -/
theorem hits_average (K S H : Finset ℕ)
    (h : ∀ x ∈ S ×ˢ H, Short x) (D : ℕ)
    (hD : ∀ x ∈ quads (S ×ˢ H), diff x ≠ 0 → (diff x).natAbs.divisors.card ≤ D) :
    (∑ k ∈ K, (hits (S ×ˢ H) k).card) ≤
      K.card * (2 * (S.card * H.card) ^ 2 + S.card * H.card ^ 3) + (S.card * H.card) ^ 4 * D := by
  let A := S ×ˢ H
  let Q := quads A
  have hsum (k : ℕ) :
      (hits A k).card ≤ ∑ x ∈ Q, if k + 1 ∣ (diff x).natAbs then 1 else 0 := by
    rw [← card_filter]
    exact card_le_card (fun _ hx => mem_filter.mpr (hits_implies hx))
  -- A nonzero cleared difference can occur only at moduli among its divisors.
  have hterm (x : Quad FractionIndex) (hx : x ∈ Q) :
      (∑ k ∈ K, if k + 1 ∣ (diff x).natAbs then 1 else 0) ≤
        (if diff x = 0 then 1 else 0) * K.card + D := by
    rw [← card_filter]
    by_cases he : diff x = 0
    · rw [ite_eq_left he, one_mul]
      exact (card_filter_le _ _).trans (Nat.le_add_right _ _)
    · rw [ite_eq_right he, zero_mul, zero_add]
      refine le_trans ?_ (hD x hx he)
      apply card_le_card_of_injOn (fun k => k + 1)
      · intro k hk
        exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hk).2, Int.natAbs_ne_zero.mpr he⟩
      · intro i _ j _ hij
        exact Nat.add_right_cancel hij
  calc
    _ ≤ ∑ k ∈ K, ∑ x ∈ Q, if k + 1 ∣ (diff x).natAbs then 1 else 0 :=
      sum_le_sum (fun k _ => hsum k)
    _ = ∑ x ∈ Q, ∑ k ∈ K, if k + 1 ∣ (diff x).natAbs then 1 else 0 := sum_comm
    _ ≤ ∑ x ∈ Q, ((if diff x = 0 then 1 else 0) * K.card + D) := sum_le_sum hterm
    _ = K.card * (Q.filter (fun x => diff x = 0)).card + (S.card * H.card) ^ 4 * D := by
      rw [sum_add_distrib, ← sum_mul, ← card_filter, sum_const, smul_eq_mul, mul_comm _ K.card]
      simp only [Q, A, card_quads, card_product]
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left _ (diagonal_bound S H h)) _

/-- Complete fourth moments summed over moduli. Both the set of invertible
denominators and the complex weights may vary with k. The divisor bound D
is required only off the rational diagonal. -/
theorem mean_fourth_complete (K S H : Finset ℕ) (M D : ℕ)
    (h : ∀ x ∈ S ×ˢ H, Short x) (w : ℕ → FractionIndex → ℂ)
    (hM : ∀ k ∈ K, k + 1 ≤ M)
    (hw : ∀ k ∈ K, ∀ i ∈ valid (k + 1) (S ×ˢ H), ‖w k i‖ ≤ 1)
    (hD : ∀ x ∈ quads (S ×ˢ H), diff x ≠ 0 → (diff x).natAbs.divisors.card ≤ D) :
    (∑ k ∈ K, ∑ n : ZMod (k + 1), ‖row (valid (k + 1) (S ×ˢ H)) (freq (k + 1)) (w k) n‖ ^ 4) ≤
      (M : ℝ) * (K.card * (2 * ((S.card : ℝ) * H.card) ^ 2 + S.card * (H.card : ℝ) ^ 3) +
        ((S.card : ℝ) * H.card) ^ 4 * D) := by
  calc
    _ ≤ ∑ k ∈ K, (M : ℝ) * (hits (S ×ˢ H) k).card := by
      refine sum_le_sum fun k hk => (fourth_complete _ _ _ (hw k hk)).trans ?_
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hM k hk) (by positivity)
    _ ≤ _ := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact_mod_cast hits_average K S H h D hD

/-- Fourth power of the total sampled ℓ¹ norm. For each modulus k + 1,
one can choose an arbitrary set of at most N samples. -/
theorem mean_fourth (K S H : Finset ℕ) (M N D : ℕ)
    (h : ∀ x ∈ S ×ˢ H, Short x)
    (t : ∀ k : ℕ, Finset (ZMod (k + 1))) (w : ℕ → FractionIndex → ℂ)
    (hM : ∀ k ∈ K, k + 1 ≤ M) (hN : ∀ k ∈ K, (t k).card ≤ N)
    (hw : ∀ k ∈ K, ∀ i ∈ valid (k + 1) (S ×ˢ H), ‖w k i‖ ≤ 1)
    (hD : ∀ x ∈ quads (S ×ˢ H), diff x ≠ 0 → (diff x).natAbs.divisors.card ≤ D) :
    (∑ k ∈ K, ∑ n ∈ t k, ‖row (valid (k + 1) (S ×ˢ H)) (freq (k + 1)) (w k) n‖) ^ 4 ≤
      (K.card : ℝ) ^ 3 * (N ^ 3 * M) *
        (K.card * (2 * ((S.card : ℝ) * H.card) ^ 2 + S.card * (H.card : ℝ) ^ 3) +
          ((S.card : ℝ) * H.card) ^ 4 * D) := by
  let F (k : ℕ) (n : ZMod (k + 1)) := ‖row (valid (k + 1) (S ×ˢ H)) (freq (k + 1)) (w k) n‖
  have hb (k : ℕ) (hk : k ∈ K) :
      (∑ n ∈ t k, F k n) ^ 4 ≤ (N : ℝ) ^ 3 * ∑ n : ZMod (k + 1), F k n ^ 4 := by
    refine (sum_four _ _).trans ?_
    exact mul_le_mul (by gcongr; exact hN k hk)
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity))
      (by positivity) (by positivity)
  calc
    _ ≤ (K.card : ℝ) ^ 3 * ∑ k ∈ K, (∑ n ∈ t k, F k n) ^ 4 := sum_four K _
    _ ≤ (K.card : ℝ) ^ 3 * ∑ k ∈ K, (N : ℝ) ^ 3 * ∑ n : ZMod (k + 1), F k n ^ 4 :=
      mul_le_mul_of_nonneg_left (sum_le_sum hb) (by positivity)
    _ ≤ _ := by
      rw [← mul_sum, mul_assoc ((K.card : ℝ) ^ 3), mul_assoc ((N : ℝ) ^ 3)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (mean_fourth_complete K S H M D h w hM hw hD)
          (by positivity)) (by positivity)

end
end GoldbachCircleToolkit.ShortFractionFourthMomentKit
