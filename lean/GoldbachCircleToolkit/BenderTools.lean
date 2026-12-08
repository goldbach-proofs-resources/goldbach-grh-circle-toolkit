import Mathlib

/-!
Copyright (c) 2026 wufanghan703-commits. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Bender two-irreducibles: the `n = 2` and `n = 3` slices

Bender (arXiv:0809.4381) proves that for every `n ≥ 2` there is `Q` such that
every monic `f` of degree `n` over `F_q` (`q > Q` prime, `q ≠ 2`) splits as a
sum of monic irreducibles of degrees `n` and `n − 1`.

This module formalizes the `n = 2` slice and, for `n = 3`, the slice with
`q ≡ 1 (mod 3)` (pigeonhole on non-cubes and non-squares). All lemmas use
Mathlib only.
-/


set_option maxHeartbeats 1000000

open Polynomial

namespace GoldbachCircleToolkit


namespace BenderN2

/-- Quadratic normal form for a monic polynomial of natDegree two. -/
theorem eq_normal {q : ℕ} [Fact q.Prime] (f : Polynomial (ZMod q)) (hf : f.Monic)
    (hdeg : f.natDegree = 2) :
    f = X ^ 2 + C (f.coeff 1) * X + C (f.coeff 0) := by
  have hdeg2 : f.degree ≤ (2 : WithBot ℕ) := by
    have hnat : f.natDegree ≤ 2 := by omega
    exact Polynomial.natDegree_le_iff_degree_le.mp hnat
  rw [Polynomial.eq_quadratic_of_degree_le_two hdeg2]
  have hc : f.coeff 2 = 1 := by
    have := hf.coeff_natDegree
    rwa [hdeg] at this
  rw [hc]
  simp

/-- `C a * X + C v` has degree `< 2`. -/
private lemma deg_aux {q : ℕ} [Fact q.Prime] (a v : ZMod q) :
    (C a * X + C v : Polynomial (ZMod q)).degree < (2 : WithBot ℕ) := by
  have h1 : (C a * (X : Polynomial (ZMod q))).degree ≤ (1 : WithBot ℕ) := by
    calc (C a * X).degree ≤ (C a).degree + X.degree := Polynomial.degree_mul_le ..
      _ ≤ (0 : WithBot ℕ) + 1 := by
            refine add_le_add Polynomial.degree_C_le ?_
            rw [Polynomial.degree_X]
      _ = 1 := by norm_num
  have h2 : (C v : Polynomial (ZMod q)).degree ≤ (1 : WithBot ℕ) :=
    le_trans Polynomial.degree_C_le (by norm_num)
  have h3 : (C a * X + C v).degree ≤ max (C a * X).degree (C v).degree :=
    Polynomial.degree_add_le ..
  have h4 : max (C a * X).degree (C v).degree ≤ (1 : WithBot ℕ) := max_le h1 h2
  exact lt_of_le_of_lt (le_trans h3 h4) (by norm_num)

/-- Bender's two-irreducibles lemma for `n = 2`, over every odd prime field. -/
theorem bender_two {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2) (f : Polynomial (ZMod q))
    (hf : f.Monic) (hdeg : f.natDegree = 2) :
    ∃ g h : Polynomial (ZMod q), g.Monic ∧ Irreducible g ∧ g.natDegree = 2 ∧
      h.Monic ∧ Irreducible h ∧ h.natDegree = 1 ∧ f = g + h := by
  have hqpos : 0 < q := (Fact.out : q.Prime).pos
  haveI : NeZero q := ⟨hqpos.ne'⟩
  have hchar : ringChar (ZMod q) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hq2
  obtain ⟨y, hy⟩ := FiniteField.exists_nonsquare (F := ZMod q) hchar
  set a : ZMod q := f.coeff 1 with ha
  set c : ZMod q := f.coeff 0 with hc
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h
    have hq2dvd : q ∣ 2 := (CharP.cast_eq_zero_iff (ZMod q) q 2).mp (by simpa using h)
    have hqle : q ≤ 2 := Nat.le_of_dvd (by norm_num) hq2dvd
    have hq2' : 2 ≤ q := (Fact.out : q.Prime).two_le
    omega
  have h4 : (4 : ZMod q) ≠ 0 := by
    rw [show (4 : ZMod q) = 2 * 2 by norm_num]
    exact mul_ne_zero h2ne h2ne
  set v : ZMod q := ((a - 1) ^ 2 - y) * (4 : ZMod q)⁻¹ with hv
  let g : Polynomial (ZMod q) := X ^ 2 + C (a - 1) * X + C v
  let h : Polynomial (ZMod q) := X + C (c - v)
  have hg_eq : g = X ^ 2 + (C (a - 1) * X + C v) := by
    simp only [g, add_assoc]
  have hvardeg : (C (a - 1) * X + C v : Polynomial (ZMod q)).degree < (2 : WithBot ℕ) :=
    deg_aux (a - 1) v
  have hgm : g.Monic := by
    rw [hg_eq]
    exact Polynomial.monic_X_pow_add hvardeg
  have hgdeg : g.degree = (2 : WithBot ℕ) := by
    rw [hg_eq]
    rw [Polynomial.degree_add_eq_left_of_degree_lt (by rw [Polynomial.degree_X_pow]; exact hvardeg)]
    exact Polynomial.degree_X_pow 2
  have hgn : g.natDegree = 2 := Polynomial.natDegree_eq_of_degree_eq_some hgdeg
  have hgi : Irreducible g := by
    refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
    · rw [hgn]; decide
    · intro x hx
      have hroot : x ^ 2 + (a - 1) * x + v = 0 := by
        simpa [Polynomial.IsRoot, g, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] using hx
      have hv4 : (4 : ZMod q) * v = (a - 1) ^ 2 - y := by
        rw [hv]
        field_simp
      have key : (2 * x + (a - 1)) ^ 2 = y := by
        linear_combination (4 : ZMod q) * hroot - hv4
      exact hy ⟨2 * x + (a - 1), by simpa [pow_two] using key.symm⟩
  refine ⟨g, h, hgm, hgi, hgn, ?_, ?_, ?_, ?_⟩
  · exact Polynomial.monic_X_add_C (c - v)
  · exact Polynomial.irreducible_of_degree_eq_one (Polynomial.degree_X_add_C (c - v))
  · exact Polynomial.natDegree_X_add_C (c - v)
  · rw [eq_normal f hf hdeg]
    ext k
    simp only [g, h]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
      Polynomial.coeff_X, Polynomial.coeff_X_pow]
    rcases Nat.lt_or_ge k 3 with hk | hk
    · interval_cases k <;> simp <;> ring
    · have hk0 : k ≠ 0 := by omega
      have hk1 : k ≠ 1 := by omega
      have hk1' : ¬ (1 = k) := by omega
      have hk2 : k ≠ 2 := by omega
      simp [hk0, hk1, hk1', hk2]

end BenderN2


namespace BenderN2

/-- The `n = 2` slice of the frozen Bender statement: `Q = 0` works. -/
theorem bender_two_statement :
    ∃ Q : ℕ, ∀ q : ℕ, Q < q → Nat.Prime q → q ≠ 2 →
      ∀ f : Polynomial (ZMod q), f.Monic → f.natDegree = 2 →
        ∃ g h : Polynomial (ZMod q), g.Monic ∧ Irreducible g ∧ g.natDegree = 2 ∧
          h.Monic ∧ Irreducible h ∧ h.natDegree = 1 ∧ f = g + h := by
  refine ⟨0, ?_⟩
  intro q _hQ hq hq2 f hf hdeg
  haveI : Fact q.Prime := ⟨hq⟩
  exact bender_two hq2 f hf hdeg

end BenderN2


open Polynomial

namespace BenderN3

variable {q : Nat} [Fact q.Prime]

theorem decompose_add (a b c B Cc : ZMod q) :
    (X^3 + C (a - 1) * X^2 + C B * X + C Cc) +
      (X^2 + C (b - B) * X + C (c - Cc)) = X^3 + C a * X^2 + C b * X + C c := by
  simp only [C_sub, C_1]
  ring

theorem decompose_monic (b B c Cc : ZMod q) :
    (X^2 + C (b - B) * X + C (c - Cc) : (ZMod q)[X]).Monic := by
  monicity!

theorem decompose_natDegree (b B c Cc : ZMod q) :
    (X^2 + C (b - B) * X + C (c - Cc) : (ZMod q)[X]).natDegree = 2 := by
  compute_degree!

theorem cubic_monic (a B Cc : ZMod q) :
    (X^3 + C (a - 1) * X^2 + C B * X + C Cc : (ZMod q)[X]).Monic := by
  monicity!

theorem cubic_natDegree (a B Cc : ZMod q) :
    (X^3 + C (a - 1) * X^2 + C B * X + C Cc : (ZMod q)[X]).natDegree = 3 := by
  compute_degree!

theorem cubic_irreducible_of_no_root (a B Cc : ZMod q)
    (h : ∀ x, (X^3 + C (a - 1) * X^2 + C B * X + C Cc : (ZMod q)[X]).eval x ≠ 0) :
    Irreducible (X^3 + C (a - 1) * X^2 + C B * X + C Cc : (ZMod q)[X]) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [cubic_natDegree]; simp
  · intro x hx
    exact h x hx

theorem quadratic_irreducible_of_discrim_nonsquare (hq2 : q ≠ 2) (bB cc : ZMod q)
    (hns : ¬ IsSquare (bB ^ 2 - 4 * cc)) :
    Irreducible (X^2 + C bB * X + C cc : (ZMod q)[X]) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · have h2 : (X^2 + C bB * X + C cc : (ZMod q)[X]).natDegree = 2 := by compute_degree!
    rw [h2]; simp
  · intro x hx
    have hx' : x ^ 2 + bB * x + cc = 0 := by
      simpa using hx
    refine hns ⟨2 * x + bB, ?_⟩
    calc
      bB ^ 2 - 4 * cc = (2 * x + bB) * (2 * x + bB) - 4 * (x ^ 2 + bB * x + cc) := by ring
      _ = (2 * x + bB) * (2 * x + bB) := by rw [hx']; ring

theorem bender_three_of_exists (a b c : ZMod q) (hq2 : q ≠ 2)
    (hex : ∃ B Cc, (∀ x, (X^3 + C (a - 1) * X^2 + C B * X + C Cc : (ZMod q)[X]).eval x ≠ 0)
      ∧ ¬ IsSquare ((b - B) ^ 2 - 4 * (c - Cc))) :
    ∃ g h : (ZMod q)[X], g.Monic ∧ Irreducible g ∧ g.natDegree = 3 ∧
      h.Monic ∧ Irreducible h ∧ h.natDegree = 2 ∧
      X^3 + C a * X^2 + C b * X + C c = g + h := by
  rcases hex with ⟨B, Cc, hg, hns⟩
  exact ⟨_, _, cubic_monic a B Cc, cubic_irreducible_of_no_root a B Cc hg, cubic_natDegree a B Cc,
    decompose_monic b B c Cc, quadratic_irreducible_of_discrim_nonsquare hq2 (b - B) (c - Cc) hns,
    decompose_natDegree b B c Cc, (decompose_add a b c B Cc).symm⟩

theorem shift_eval (α β x : ZMod q) :
    (((X - C α) ^ 3 + C β : (ZMod q)[X]).eval x) = (x - α) ^ 3 + β := by
  simp

theorem eval_standard (a α β x : ZMod q) (hα : 3 * α = 1 - a) :
    (X^3 + C (a - 1) * X^2 + C (3 * α ^ 2) * X + C (β - α ^ 3) : (ZMod q)[X]).eval x
      = (x - α) ^ 3 + β := by
  have h1 : a - 1 + 3 * α = 0 := by linear_combination hα
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]
  linear_combination (x ^ 2) * h1

theorem bender_three_of_shift (hq2 : q ≠ 2) (a b c α β : ZMod q)
    (hα : 3 * α = 1 - a)
    (hnc : ¬ ∃ y : ZMod q, y ^ 3 = -β)
    (hns : ¬ IsSquare ((b - 3 * α ^ 2) ^ 2 - 4 * (c + α ^ 3 - β))) :
    ∃ g h : (ZMod q)[X], g.Monic ∧ Irreducible g ∧ g.natDegree = 3 ∧
      h.Monic ∧ Irreducible h ∧ h.natDegree = 2 ∧
      X^3 + C a * X^2 + C b * X + C c = g + h := by
  refine bender_three_of_exists a b c hq2 ⟨3 * α ^ 2, β - α ^ 3, ?_, ?_⟩
  · intro x hcon
    rw [eval_standard a α β x hα] at hcon
    apply hnc
    exact ⟨x - α, by linear_combination hcon⟩
  · have hEq : (b - 3 * α ^ 2) ^ 2 - 4 * (c - (β - α ^ 3)) =
        (b - 3 * α ^ 2) ^ 2 - 4 * (c + α ^ 3 - β) := by ring
    rw [hEq]; exact hns

end BenderN3

namespace BenderCnt

variable {q : ℕ} [Fact q.Prime]

theorem units_card : Nat.card (ZMod q)ˣ = q - 1 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime (Fact.out)]

theorem cube_range_card (h3 : 3 ∣ q - 1) :
    Nat.card (MonoidHom.range (powMonoidHom 3 : (ZMod q)ˣ →* (ZMod q)ˣ)) = (q - 1) / 3 := by
  rw [IsCyclic.card_powMonoidHom_range, units_card, Nat.gcd_eq_right h3]

theorem sq_range_card (hq2 : q ≠ 2) :
    Nat.card (MonoidHom.range (powMonoidHom 2 : (ZMod q)ˣ →* (ZMod q)ˣ)) = (q - 1) / 2 := by
  have hodd : Odd q := by
    rcases (Fact.out : q.Prime).eq_two_or_odd with h | h
    · exact absurd h hq2
    · exact Nat.odd_iff.mpr h
  obtain ⟨k, hk⟩ := hodd
  have h2 : 2 ∣ q - 1 := by
    rw [Nat.dvd_iff_mod_eq_zero]
    omega
  rw [IsCyclic.card_powMonoidHom_range, units_card, Nat.gcd_eq_right h2]

theorem card_powImage (d : ℕ) :
    (Finset.univ.filter (fun u : (ZMod q)ˣ => ∃ v : (ZMod q)ˣ, v ^ d = u)).card
      = Nat.card (MonoidHom.range (powMonoidHom d : (ZMod q)ˣ →* (ZMod q)ˣ)) := by
  rw [← Fintype.card_subtype]
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_congr
    (Equiv.subtypeEquivRight (by intro u; simp [MonoidHom.mem_range, powMonoidHom_apply]))

theorem card_cubeImage (h3 : 3 ∣ q - 1) :
    (Finset.univ.filter (fun u : (ZMod q)ˣ => ∃ v : (ZMod q)ˣ, v ^ 3 = u)).card
      = (q - 1) / 3 := by
  rw [card_powImage 3, cube_range_card h3]

theorem card_sqImage (hq2 : q ≠ 2) :
    (Finset.univ.filter (fun u : (ZMod q)ˣ => ∃ v : (ZMod q)ˣ, v ^ 2 = u)).card
      = (q - 1) / 2 := by
  rw [card_powImage 2, sq_range_card hq2]

theorem card_nonCube (h3 : 3 ∣ q - 1) :
    (Finset.univ.filter (fun u : (ZMod q)ˣ => ¬ ∃ v : (ZMod q)ˣ, v ^ 3 = u)).card
      = 2 * ((q - 1) / 3) := by
  have hcard : Fintype.card (ZMod q)ˣ = q - 1 := by
    rw [← Nat.card_eq_fintype_card]; exact units_card
  have hsplit : (Finset.univ.filter (fun u : (ZMod q)ˣ => ¬ ∃ v : (ZMod q)ˣ, v ^ 3 = u))
      = Finset.univ \ (Finset.univ.filter (fun u : (ZMod q)ˣ => ∃ v : (ZMod q)ˣ, v ^ 3 = u)) := by
    ext u; simp
  rw [hsplit, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcard,
    card_cubeImage h3]
  obtain ⟨k, hk⟩ := h3
  omega

theorem card_nonSquare (hq2 : q ≠ 2) :
    (Finset.univ.filter (fun u : (ZMod q)ˣ => ¬ ∃ v : (ZMod q)ˣ, v ^ 2 = u)).card
      = (q - 1) / 2 := by
  have hcard : Fintype.card (ZMod q)ˣ = q - 1 := by
    rw [← Nat.card_eq_fintype_card]; exact units_card
  have hsplit : (Finset.univ.filter (fun u : (ZMod q)ˣ => ¬ ∃ v : (ZMod q)ˣ, v ^ 2 = u))
      = Finset.univ \ (Finset.univ.filter (fun u : (ZMod q)ˣ => ∃ v : (ZMod q)ˣ, v ^ 2 = u)) := by
    ext u; simp
  rw [hsplit, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcard,
    card_sqImage hq2]
  have hodd : Odd q := by
    rcases (Fact.out : q.Prime).eq_two_or_odd with h | h
    · exact absurd h hq2
    · exact Nat.odd_iff.mpr h
  obtain ⟨k, hk⟩ := hodd
  omega

theorem exists_beta (hq : 11 ≤ q) (h3 : 3 ∣ q - 1) (K : ZMod q) :
    ∃ β : ZMod q, (¬ ∃ v : ZMod q, v ^ 3 = -β) ∧ (¬ ∃ w : ZMod q, w ^ 2 = K + 4 * β) := by
  have hp : q.Prime := Fact.out
  have hq2 : q ≠ 2 := by omega
  have hodd : Odd q := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact Nat.odd_iff.mpr h
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h
    have hq2' : q ∣ 2 := (CharP.cast_eq_zero_iff (ZMod q) q 2).mp h
    have := Nat.le_of_dvd (by norm_num) hq2'
    omega
  have h4ne : (4 : ZMod q) ≠ 0 := by
    have h4 : (4 : ZMod q) = (2 : ZMod q) * 2 := by norm_num
    rw [h4]
    exact mul_ne_zero h2ne h2ne
  set A : Finset (ZMod q) :=
    Finset.univ.filter (fun b : ZMod q => ¬ ∃ v : ZMod q, v ^ 3 = -b)
  set B : Finset (ZMod q) :=
    Finset.univ.filter (fun b : ZMod q => ¬ ∃ w : ZMod q, w ^ 2 = K + 4 * b)
  set NC : Finset (ZMod q)ˣ :=
    Finset.univ.filter (fun u : (ZMod q)ˣ => ¬ ∃ v : (ZMod q)ˣ, v ^ 3 = u)
  set NS : Finset (ZMod q)ˣ :=
    Finset.univ.filter (fun u : (ZMod q)ˣ => ¬ ∃ v : (ZMod q)ˣ, v ^ 2 = u)
  have hinjA : Function.Injective (fun u : (ZMod q)ˣ => (-(u : ZMod q))) := by
    intro a b hab
    have h : (a : ZMod q) = (b : ZMod q) := by
      have := congrArg Neg.neg hab
      simpa using this
    exact Units.ext h
  have hinjB : Function.Injective
      (fun u : (ZMod q)ˣ => ((u : ZMod q) - K) * (4 : ZMod q)⁻¹) := by
    intro a b hab
    have h1 : ((a : ZMod q) - K) = ((b : ZMod q) - K) :=
      mul_right_cancel₀ (inv_ne_zero h4ne) hab
    have h2 : (a : ZMod q) = (b : ZMod q) := by
      have := congrArg (fun x => x + K) h1
      simpa [sub_add_cancel] using this
    exact Units.ext h2
  have hAsub : NC.image (fun u : (ZMod q)ˣ => (-(u : ZMod q))) ⊆ A := by
    intro b hb
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hb
    have hu' : ¬ ∃ v : (ZMod q)ˣ, v ^ 3 = u := (Finset.mem_filter.mp hu).2
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ⟨v, hv⟩
    rw [neg_neg] at hv
    apply hu'
    have hv0 : v ≠ 0 := by
      intro h0
      rw [h0] at hv
      simp only [Nat.cast_zero, zero_pow (by norm_num : 3 ≠ 0)] at hv
      exact Units.ne_zero u hv.symm
    refine ⟨(isUnit_iff_ne_zero.mpr hv0).unit, ?_⟩
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec]
    exact hv
  have hBsub : NS.image (fun u : (ZMod q)ˣ => ((u : ZMod q) - K) * (4 : ZMod q)⁻¹) ⊆ B := by
    intro b hb
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hb
    have hu' : ¬ ∃ v : (ZMod q)ˣ, v ^ 2 = u := (Finset.mem_filter.mp hu).2
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ⟨w, hw⟩
    apply hu'
    have hβ : (K : ZMod q) + 4 * (((u : ZMod q) - K) * (4 : ZMod q)⁻¹) = (u : ZMod q) := by
      field_simp
      ring
    have hw0 : w ≠ 0 := by
      intro h0
      rw [h0] at hw
      simp only [Nat.cast_zero, zero_pow (by norm_num : 2 ≠ 0)] at hw
      have hu0 : (u : ZMod q) = 0 := by rw [← hβ, hw]
      exact Units.ne_zero u hu0
    refine ⟨(isUnit_iff_ne_zero.mpr hw0).unit, ?_⟩
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, hw, hβ]
  have hAlow : 2 * ((q - 1) / 3) ≤ A.card := by
    have hc : (NC.image (fun u : (ZMod q)ˣ => (-(u : ZMod q)))).card = NC.card :=
      Finset.card_image_of_injective _ hinjA
    calc 2 * ((q - 1) / 3) = NC.card := (card_nonCube h3).symm
      _ = (NC.image (fun u : (ZMod q)ˣ => (-(u : ZMod q)))).card := hc.symm
      _ ≤ A.card := Finset.card_le_card hAsub
  have hBlow : (q - 1) / 2 ≤ B.card := by
    have hc : (NS.image (fun u : (ZMod q)ˣ => ((u : ZMod q) - K) * (4 : ZMod q)⁻¹)).card = NS.card :=
      Finset.card_image_of_injective _ hinjB
    calc (q - 1) / 2 = NS.card := (card_nonSquare hq2).symm
      _ = (NS.image (fun u : (ZMod q)ˣ => ((u : ZMod q) - K) * (4 : ZMod q)⁻¹)).card := hc.symm
      _ ≤ B.card := Finset.card_le_card hBsub
  by_contra hcon
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro b hbA hbB
    have hbA' : ¬ ∃ v : ZMod q, v ^ 3 = -b := (Finset.mem_filter.mp hbA).2
    have hbB' : ¬ ∃ w : ZMod q, w ^ 2 = K + 4 * b := (Finset.mem_filter.mp hbB).2
    exact hcon ⟨b, hbA', hbB'⟩
  have hcard := Finset.card_union_add_card_inter A B
  rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.card_empty, add_zero] at hcard
  have hle : A.card + B.card ≤ q := by
    have := Finset.card_le_univ (A ∪ B)
    rw [hcard] at this
    simpa [ZMod.card] using this
  have hsum : q < 2 * ((q - 1) / 3) + (q - 1) / 2 := by
    obtain ⟨a, ha⟩ := h3
    obtain ⟨b, hb⟩ := hodd
    omega
  omega
end BenderCnt


open Polynomial

theorem bender_three_q1 {q : Nat} [Fact q.Prime] (hq : 11 ≤ q) (h3 : 3 ∣ q - 1)
    (a b c : ZMod q) :
    ∃ g h : Polynomial (ZMod q), g.Monic ∧ Irreducible g ∧ g.natDegree = 3 ∧
      h.Monic ∧ Irreducible h ∧ h.natDegree = 2 ∧
      X^3 + C a * X^2 + C b * X + C c = g + h := by
  have hq2 : q ≠ 2 := by omega
  have h3ne : (3 : ZMod q) ≠ 0 := by
    intro h
    have hdvd : q ∣ 3 := (CharP.cast_eq_zero_iff (ZMod q) q 3).mp h
    have hle := Nat.le_of_dvd (by norm_num) hdvd
    omega
  set α : ZMod q := (1 - a) * (3 : ZMod q)⁻¹
  have hα : 3 * α = 1 - a := by
    rw [show α = (1 - a) * (3 : ZMod q)⁻¹ from rfl]
    calc 3 * ((1 - a) * (3 : ZMod q)⁻¹) = (1 - a) * (3 * (3 : ZMod q)⁻¹) := by ring
      _ = 1 - a := by rw [mul_inv_cancel₀ h3ne, mul_one]
  obtain ⟨β, hnc, hns⟩ :=
    BenderCnt.exists_beta hq h3 ((b - 3 * α ^ 2) ^ 2 - 4 * c - 4 * α ^ 3)
  refine BenderN3.bender_three_of_shift hq2 a b c α β hα hnc ?_
  intro hs
  obtain ⟨r, hr⟩ := hs
  apply hns
  refine ⟨r, ?_⟩
  rw [pow_two, ← hr]
  ring

end GoldbachCircleToolkit
