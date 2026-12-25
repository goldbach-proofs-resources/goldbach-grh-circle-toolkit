/-
Adapted from nanexist's verified WeightedCharacterJointProductMoment proof in
CGandGameEngineLearner/goldbach-proofs, commit
0c21506ea1160b2f62a21e5d7f29b02c6dfbb8a3.
Released under the Apache 2.0 license described in LICENSE.

The congruent-displacement count and character-pair expansion are adapted.
Changes: arbitrary joint amplitudes, row envelopes, masks, and pointwise
fiber-energy estimates with an explicit support-size cost.
See docs/attribution.d/JointWeightCharacterProductKit.md.
-/
import Mathlib

/-! Joint weights need no tensor factorization. Character-independent weights
admit an averaged product-energy identity. Individual characters and fully
character-dependent amplitudes admit a separate fiber-energy bound. The
support-size multiplier in that bound is explicit and cannot be discarded. -/
set_option maxRecDepth 2048
set_option maxHeartbeats 800000
namespace GoldbachCircleToolkit.JointWeightCharacterProduct


open Finset

private def mismatch (q : ℕ) (a b : ℤ) : Prop :=
  (a : ZMod q) = (b : ZMod q) ∧ a ≠ b

open scoped Classical

private theorem mismatch_count {q : ℕ} (hq : 0 < q)
    {X : Finset ℤ} {u v B L Y H : ℤ} (hu : IsUnit (u : ZMod q))
    (hB : 0 < B) (hY : B ≤ Y) (hH : 0 ≤ H) (huB : B ≤ u) (hvB : B ≤ v)
    (hX : ∀ x ∈ X, L ≤ x ∧ x < L + Y)
    (hw : ∀ x ∈ X, ∀ y ∈ X, |u * x - v * y| ≤ H) :
    (((X ×ˢ X).filter fun p => mismatch q (u * p.1) (v * p.2)).card : ℝ) ≤
      4 * H * Y / ((q : ℝ) * B) := by
  let g : ℤ := Int.gcd u v
  have hg : 0 < g := by
    unfold g
    exact_mod_cast Int.gcd_pos_of_ne_zero_left v (hB.trans_le huB).ne'
  have hvg : g ∣ v := Int.gcd_dvd_right _ _
  have hug : g ∣ u := Int.gcd_dvd_left _ _
  have hgu : IsUnit (g : ZMod q) :=
    isUnit_of_dvd_unit (map_dvd (Int.castRingHom (ZMod q)) hug) hu
  let T := (q : ℤ) * g
  have ht : 0 < T := by unfold T; positivity
  let d (p : ℤ × ℤ) := u * p.1 - v * p.2
  let A := (X ×ˢ X).filter fun p => mismatch q (u * p.1) (v * p.2)
  -- Since g is a unit modulo q, each nonzero displacement is a multiple of q*g.
  have hdiv (p : ℤ × ℤ) (hp : p ∈ A) : T ∣ d p := by
    have hc := (mem_filter.mp hp).2.1
    have hd : (d p : ZMod q) = 0 := by
      rw [show d p = u * p.1 - v * p.2 from rfl, Int.cast_sub, hc, sub_self]
    obtain ⟨k, hk⟩ := show g ∣ d p from
      dvd_sub (dvd_mul_of_dvd_left hug _) (dvd_mul_of_dvd_left hvg _)
    have hkq : (q : ℤ) ∣ k := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      apply hgu.mul_left_cancel
      rw [← Int.cast_mul, ← hk, hd, mul_zero]
    rw [hk, show T = g * q from mul_comm _ _]
    exact mul_dvd_mul_left _ hkq
  let D := H / T
  let K := Y * g / B
  have hD : 0 ≤ D := Int.ediv_nonneg hH ht.le
  have hYp : 0 < Y := hB.trans_le hY
  have hK : 0 ≤ K := Int.ediv_nonneg (by positivity) hB.le
  -- At a fixed displacement, distinct x coordinates are spaced at least v/g apart.
  -- Thus their shifted and rescaled values give distinct integer bins.
  let code (p : ℤ × ℤ) := (d p / T, (p.1 - L) * g / B)
  have hc : A.card ≤ ((((Icc (-D) D).erase 0) ×ˢ Icc 0 K).card) := by
    apply card_le_card_of_injOn code
    · intro p hp
      have hmem := mem_product.mp (mem_filter.mp hp).1
      have he : d p / T * T = d p := Int.ediv_mul_cancel (hdiv p hp)
      have hne : d p ≠ 0 := sub_ne_zero.mpr (mem_filter.mp hp).2.2
      have hx := hX p.1 hmem.1
      have hd : |d p| ≤ H := hw _ hmem.1 _ hmem.2
      change code p ∈ ((Icc (-D) D).erase 0) ×ˢ Icc 0 K
      refine mem_product.mpr ⟨mem_erase.mpr ⟨?_, mem_Icc.mpr ?_⟩, mem_Icc.mpr ⟨?_, ?_⟩⟩
      · intro h
        change d p / T = 0 at h
        exact hne (by rw [← he, h, zero_mul])
      · apply abs_le.mp
        change |d p / T| ≤ H / T
        rw [Int.le_ediv_iff_mul_le ht]
        rw [← he, abs_mul, abs_of_pos ht] at hd
        exact hd
      · exact Int.ediv_nonneg (mul_nonneg (sub_nonneg.mpr hx.1) hg.le) hB.le
      · change (p.1 - L) * g / B ≤ Y * g / B
        apply (Int.le_ediv_iff_mul_le hB).mpr
        exact (Int.ediv_mul_le _ hB.ne').trans
          (mul_le_mul_of_nonneg_right (by omega) hg.le)
    · intro p hp r hr hpr
      have hd : d p = d r :=
        (Int.ediv_mul_cancel (hdiv p hp)).symm.trans
          ((congrArg (· * T) (show d p / T = d r / T from congrArg Prod.fst hpr)).trans
            (Int.ediv_mul_cancel (hdiv r hr)))
      have hz : (p.1 - L) * g / B = (r.1 - L) * g / B := congrArg Prod.snd hpr
      have hsmall : |(p.1 - r.1) * g| < B := by
        have hp₁ := Int.ediv_mul_le ((p.1 - L) * g) hB.ne'
        have hp₂ := Int.lt_ediv_add_one_mul_self ((p.1 - L) * g) hB
        have hr₁ := Int.ediv_mul_le ((r.1 - L) * g) hB.ne'
        have hr₂ := Int.lt_ediv_add_one_mul_self ((r.1 - L) * g) hB
        rw [hz] at hp₁ hp₂
        rw [abs_lt]
        constructor <;> linarith
      have dvd : v ∣ (p.1 - r.1) * g := by
        refine ⟨(p.2 - r.2) * u.gcdA v + (p.1 - r.1) * u.gcdB v, ?_⟩
        rw [show g = _ from Int.gcd_eq_gcd_ab u v]
        dsimp [d] at hd
        linear_combination (u.gcdA v) * hd
      have hx : p.1 = r.1 := by
        have hzero := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dvd (by
          apply Int.ofNat_lt.mp
          rw [Int.natCast_natAbs, Int.natCast_natAbs, abs_of_pos (hB.trans_le hvB)]
          exact hsmall.trans_le hvB)
        exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right hg.ne')
      refine Prod.ext hx (mul_left_cancel₀ (hB.trans_le hvB).ne' ?_)
      dsimp [d] at hd
      rw [hx] at hd
      exact (sub_right_inj).mp hd
  rw [card_product, card_erase_of_mem (mem_Icc.mpr (by omega)), Int.card_Icc, Int.card_Icc] at hc
  have hcard : (A.card : ℤ) ≤ 2 * D * (K + 1) := by
    have he := Int.ofNat_le.mpr hc
    rw [Nat.cast_mul] at he
    convert he using 2 <;> omega
  have hDb : D * T ≤ H := Int.ediv_mul_le _ ht.ne'
  have hKb : (K + 1) * B ≤ 2 * Y * g := by
    have h1 : K * B ≤ Y * g := Int.ediv_mul_le _ hB.ne'
    have h2 : Y * 1 ≤ Y * g := mul_le_mul_of_nonneg_left (by omega) (by omega)
    linarith
  have hmain : (A.card : ℤ) * (q * B) ≤ 4 * H * Y := by
    apply le_of_mul_le_mul_right _ hg
    calc
      _ ≤ 2 * D * (K + 1) * (q * B) * g := by gcongr
      _ = 2 * (D * T) * ((K + 1) * B) := by unfold T; ring
      _ ≤ 2 * H * (2 * Y * g) := by gcongr
      _ = _ := by ring
  apply (le_div_iff₀ (by positivity)).mpr
  exact_mod_cast hmain

private theorem norm_pairs {α : Type*} (S : Finset α) (w : α → ℂ) :
    ((‖∑ a ∈ S, w a‖ ^ 2 : ℝ) : ℂ) = ∑ a ∈ S, ∑ b ∈ S, star (w a) * w b := by
  rw [Complex.ofReal_pow, ← Complex.conj_mul', ← Complex.star_def, star_sum, sum_mul]
  simp_rw [mul_sum]

private theorem integer_pairs {α : Type*} (S : Finset α) (m : α → ℤ) (w : α → ℂ) :
    ((∑ z ∈ S.image m, ‖∑ a ∈ S.filter (fun a => m a = z), w a‖ ^ 2 : ℝ) : ℂ) =
      ∑ a ∈ S, ∑ b ∈ S, if m a = m b then star (w a) * w b else 0 := by
  rw [Complex.ofReal_sum]
  simp_rw [norm_pairs]
  rw [← sum_fiberwise_of_maps_to (g := m) (s := S) (t := S.image m)
    (fun a ha => mem_image_of_mem m ha) (fun a => ∑ b ∈ S,
      if m a = m b then star (w a) * w b else 0)]
  refine sum_congr rfl fun z _ => sum_congr rfl fun a ha => ?_
  rw [sum_filter, (mem_filter.mp ha).2]
  simp only [eq_comm]

private theorem modular_pairs {α : Type*} (S : Finset α) (m : α → ℤ) (w : α → ℂ)
    (q : ℕ) [NeZero q] (hm : ∀ a ∈ S, IsUnit (m a : ZMod q)) :
    ((∑ χ : DirichletCharacter ℂ q, ‖∑ a ∈ S, w a * χ (m a : ZMod q)‖ ^ 2 : ℝ) : ℂ) =
      (q.totient : ℂ) * ∑ a ∈ S, ∑ b ∈ S,
        if (m a : ZMod q) = (m b : ZMod q) then star (w a) * w b else 0 := by
  rw [Complex.ofReal_sum]
  simp_rw [norm_pairs]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun b _ => ?_
  have he (χ : DirichletCharacter ℂ q) :
      star (w a * χ (m a : ZMod q)) * (w b * χ (m b : ZMod q)) =
        (star (w a) * w b) * (χ ((m a : ZMod q)⁻¹) * χ (m b : ZMod q)) := by
    have hstar : star (χ (m a : ZMod q)) = χ ((m a : ZMod q)⁻¹) := by
      rw [MulChar.star_apply', MulChar.inv_apply]
      obtain ⟨u, hu⟩ := hm a ha
      rw [← hu, Ring.inverse_unit, ZMod.inv_coe_unit]
    rw [star_mul, hstar]
    ring
  simp_rw [he]
  rw [← mul_sum, DirichletCharacter.sum_char_inv_mul_char_eq ℂ (hm a ha)]
  split <;> ring

-- Character orthogonality counts congruent products. Subtracting the integer energy
-- leaves exactly those pairs with distinct products in the same residue class.
private theorem pair_gap {α : Type*} (S : Finset α) (m : α → ℤ) (w : α → ℂ)
    (q : ℕ) [NeZero q] (hm : ∀ a ∈ S, IsUnit (m a : ZMod q)) :
    (((∑ χ : DirichletCharacter ℂ q, ‖∑ a ∈ S, w a * χ (m a : ZMod q)‖ ^ 2) /
      (q.totient : ℝ) -
      ∑ z ∈ S.image m, ‖∑ a ∈ S.filter (fun a => m a = z), w a‖ ^ 2 : ℝ) : ℂ) =
    ∑ a ∈ S, ∑ b ∈ S, if mismatch q (m a) (m b) then star (w a) * w b else 0 := by
  have hq : (q.totient : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  rw [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_natCast,
    modular_pairs S m w q hm, mul_div_cancel_left₀ _ hq, integer_pairs, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun b _ => ?_
  by_cases h : m a = m b
  · simp [mismatch, h]
  · simp [mismatch, h]

private theorem separate_axes (U X : Finset ℤ) (F : ℤ → ℤ → ℤ → ℤ → ℂ) :
    (∑ a ∈ U ×ˢ X, ∑ b ∈ U ×ˢ X, F a.1 b.1 a.2 b.2) =
      ∑ u ∈ U, ∑ v ∈ U, ∑ p ∈ X ×ˢ X, F u v p.1 p.2 := by
  simp_rw [sum_product]
  exact sum_congr rfl fun _ _ => sum_comm


/-- Squared mass after collecting all amplitudes on each exact fiber. -/
noncomputable def fiberEnergy {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (m : α → β) (w : α → ℂ) : ℝ :=
  ∑ z ∈ S.image m, ‖∑ a ∈ S.filter (fun a => m a = z), w a‖^2

/-- The normalized character mean for one amplitude, independent of the character. -/
noncomputable def averagedMoment {α : Type*} [DecidableEq α] (q : ℕ) [NeZero q]
    (S : Finset α) (m : α → ℤ) (w : α → ℂ) : ℝ :=
  (∑ χ : DirichletCharacter ℂ q, ‖∑ a ∈ S, w a*χ (m a : ZMod q)‖^2)/(q.totient : ℝ)

/-- Regroup a joint amplitude by any finite collection of fibers. -/
theorem sum_eq_fiberwise {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (m : α → β) (w : α → ℂ) (phase : β → ℂ) :
    (∑ a ∈ S, w a*phase (m a)) =
      ∑ z ∈ S.image m, (∑ a ∈ S.filter (fun a => m a = z), w a)*phase z := by
  calc
    _ = ∑ z ∈ S.image m, ∑ a ∈ S.filter (fun a => m a = z), w a*phase (m a) :=
      (sum_fiberwise_of_maps_to (g := m) (s := S) (t := S.image m)
        (fun a ha => mem_image_of_mem m ha) (fun a => w a*phase (m a))).symm
    _ = _ := by
      apply sum_congr rfl
      intro z _hz
      rw [sum_mul]
      apply sum_congr rfl
      intro a ha
      rw [(mem_filter.mp ha).2]

/-- A pointwise bound for any bounded phase. No averaging or weight factorization is used. -/
theorem pointwise_le_card_fiberEnergy {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (m : α → β) (w : α → ℂ) (phase : β → ℂ)
    (hphase : ∀ z ∈ S.image m, ‖phase z‖ ≤ 1) :
    ‖∑ a ∈ S, w a*phase (m a)‖^2 ≤ ((S.image m).card : ℝ)*fiberEnergy S m w := by
  rw [sum_eq_fiberwise]
  calc
    _ ≤ (∑ z ∈ S.image m, ‖(∑ a ∈ S.filter (fun a => m a = z), w a)*phase z‖)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ (∑ z ∈ S.image m, ‖∑ a ∈ S.filter (fun a => m a = z), w a‖)^2 := by
      gcongr with z hz
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hphase z hz)
    _ ≤ _ := by
      exact sq_sum_le_card_mul_sum_sq

/-- Every individual Dirichlet character admits the exact-product energy bound.
The amplitude may have been chosen using this very character. -/
theorem character_pointwise_le {α : Type*} [DecidableEq α]
    (q : ℕ) (χ : DirichletCharacter ℂ q) (S : Finset α) (m : α → ℤ) (w : α → ℂ) :
    ‖∑ a ∈ S, w a*χ (m a : ZMod q)‖^2 ≤ ((S.image m).card : ℝ)*fiberEnergy S m w :=
  pointwise_le_card_fiberEnergy S m w (fun z => χ (z : ZMod q))
    (fun _z _hz => χ.norm_le_one _)

/-- A whole second moment with weights depending jointly on the character and all indices. -/
theorem coupled_character_family_le {α : Type*} [DecidableEq α]
    (q : ℕ) (C : Finset (DirichletCharacter ℂ q)) (S : Finset α) (m : α → ℤ)
    (w : DirichletCharacter ℂ q → α → ℂ) (ρ : DirichletCharacter ℂ q → ℝ)
    (hρ : ∀ χ ∈ C, 0 ≤ ρ χ) :
    (∑ χ ∈ C, ρ χ*‖∑ a ∈ S, w χ a*χ (m a : ZMod q)‖^2) ≤
      ((S.image m).card : ℝ)*∑ χ ∈ C, ρ χ*fiberEnergy S m (w χ) := by
  rw [mul_sum]
  apply sum_le_sum
  intro χ hχ
  calc
    _ ≤ ρ χ*(((S.image m).card : ℝ)*fiberEnergy S m (w χ)) :=
      mul_le_mul_of_nonneg_left (character_pointwise_le q χ S m (w χ)) (hρ χ hχ)
    _ = _ := by ring

/-- The domain and product map may also depend on the character.
Each term pays only for the distinct products in its own selected domain. -/
theorem coupled_character_domains_le {α : Type*} [DecidableEq α]
    (q : ℕ) (C : Finset (DirichletCharacter ℂ q))
    (S : DirichletCharacter ℂ q → Finset α)
    (m : DirichletCharacter ℂ q → α → ℤ)
    (w : DirichletCharacter ℂ q → α → ℂ) (ρ : DirichletCharacter ℂ q → ℝ)
    (hρ : ∀ χ ∈ C, 0 ≤ ρ χ) :
    (∑ χ ∈ C, ρ χ*‖∑ a ∈ S χ, w χ a*χ (m χ a : ZMod q)‖^2) ≤
      ∑ χ ∈ C, ρ χ*(((S χ).image (m χ)).card : ℝ)*fiberEnergy (S χ) (m χ) (w χ) := by
  apply sum_le_sum
  intro χ hχ
  calc
    _ ≤ ρ χ*((((S χ).image (m χ)).card : ℝ)*fiberEnergy (S χ) (m χ) (w χ)) :=
      mul_le_mul_of_nonneg_left (character_pointwise_le q χ (S χ) (m χ) (w χ)) (hρ χ hχ)
    _ = _ := by ring

/-- Without distinct congruent products, the character mean is exactly the integer energy.
No separation of the amplitude into factors is required. -/
theorem averaged_eq_energy_of_no_alias {α : Type*} [DecidableEq α]
    (q : ℕ) [NeZero q] (S : Finset α) (m : α → ℤ) (w : α → ℂ)
    (hm : ∀ a ∈ S, IsUnit (m a : ZMod q))
    (hshort : ∀ a ∈ S, ∀ b ∈ S, |m a-m b| < (q : ℤ)) :
    averagedMoment q S m w = fiberEnergy S m w := by
  apply sub_eq_zero.mp
  apply Complex.ofReal_injective
  change ((averagedMoment q S m w-fiberEnergy S m w : ℝ) : ℂ) = (0 : ℂ)
  rw [averagedMoment,fiberEnergy,pair_gap S m w q hm]
  apply sum_eq_zero
  intro a ha
  apply sum_eq_zero
  intro b hb
  by_cases he : mismatch q (m a) (m b)
  · have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ q).mp he.1.symm
    have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by
      apply Int.ofNat_lt.mp
      rw [Int.natCast_natAbs,Int.natCast_natAbs,
        abs_of_pos (by exact_mod_cast NeZero.pos q : (0 : ℤ) < (q : ℤ))]
      exact hshort a ha b hb)
    exact (he.2 (sub_eq_zero.mp hz)).elim
  · simp only [he,ite_false]

/-- Product character sum with an arbitrary amplitude in both variables. -/
noncomputable def jointSum (q : ℕ) (χ : DirichletCharacter ℂ q)
    (X U : Finset ℤ) (W : ℤ → ℤ → ℂ) : ℂ :=
  ∑ p ∈ U ×ˢ X, W p.1 p.2*χ (p.1*p.2 : ZMod q)

/-- A single-character product estimate requiring neither separated weights nor a character mean. -/
theorem joint_pointwise_le (q : ℕ) (χ : DirichletCharacter ℂ q)
    (X U : Finset ℤ) (W : ℤ → ℤ → ℂ) :
    ‖jointSum q χ X U W‖^2 ≤
      (((U ×ˢ X).image (fun p => p.1*p.2)).card : ℝ)*
        fiberEnergy (U ×ˢ X) (fun p => p.1*p.2) (fun p => W p.1 p.2) := by
  simpa only [jointSum,Int.cast_mul] using
    character_pointwise_le q χ (U ×ˢ X) (fun p => p.1*p.2) (fun p => W p.1 p.2)

/-- Any joint selector can be absorbed in an amplitude without increasing its row envelope. -/
theorem masked_row_bound (X U : Finset ℤ) (W : ℤ → ℤ → ℂ) (P : ℤ → ℤ → Prop)
    (M : ℤ → ℝ) (hM : ∀ u ∈ U, 0 ≤ M u)
    (hW : ∀ u ∈ U, ∀ x ∈ X, ‖W u x‖ ≤ M u) :
    ∀ u ∈ U, ∀ x ∈ X, ‖if P u x then W u x else 0‖ ≤ M u := by
  intro u hu x hx
  split_ifs
  · exact hW u hu x hx
  · simpa only [norm_zero] using hM u hu

/-- The product-moment discrepancy for arbitrary joint weights.
Only row envelopes are needed; they need not factor the original amplitude. -/
theorem joint_moment_discrepancy_le (q : ℕ) [NeZero q] (X U : Finset ℤ)
    (W : ℤ → ℤ → ℂ) (M : ℤ → ℝ) (B L Y H : ℤ)
    (hx : ∀ x ∈ X, IsUnit (x : ZMod q)) (hu : ∀ u ∈ U, IsUnit (u : ZMod q))
    (hB : 0 < B) (hY : B ≤ Y) (hH : 0 ≤ H) (hM : ∀ u ∈ U, 0 ≤ M u)
    (hX : ∀ x ∈ X, L ≤ x ∧ x < L+Y) (hU : ∀ u ∈ U, B ≤ u)
    (hw : ∀ u ∈ U, ∀ v ∈ U, ∀ x ∈ X, ∀ y ∈ X, |u*x-v*y| ≤ H)
    (hW : ∀ u ∈ U, ∀ x ∈ X, ‖W u x‖ ≤ M u) :
    |averagedMoment q (U ×ˢ X) (fun p => p.1*p.2) (fun p => W p.1 p.2)-
      fiberEnergy (U ×ˢ X) (fun p => p.1*p.2) (fun p => W p.1 p.2)| ≤
        (4*H*Y/((q : ℝ)*B))*(∑ u ∈ U, M u)^2 := by
  let m := fun p : ℤ × ℤ => p.1*p.2
  let w := fun p : ℤ × ℤ => W p.1 p.2
  have hm : ∀ p ∈ U ×ˢ X, IsUnit (m p : ZMod q) := by
    intro p hp
    obtain ⟨hpU,hpX⟩ := mem_product.mp hp
    dsimp only [m]
    rw [Int.cast_mul]
    exact (hu p.1 hpU).mul (hx p.2 hpX)
  let cross := fun (u v : ℤ) (p : ℤ × ℤ) => star (W u p.1)*W v p.2
  let S := fun (u v : ℤ) => (X ×ˢ X).filter fun p => mismatch q (u*p.1) (v*p.2)
  have gap : ((averagedMoment q (U ×ˢ X) m w-fiberEnergy (U ×ˢ X) m w : ℝ) : ℂ) =
      ∑ u ∈ U, ∑ v ∈ U, ∑ p ∈ S u v, cross u v p := by
    rw [averagedMoment,fiberEnergy,pair_gap (U ×ˢ X) m w q hm]
    unfold S
    simp_rw [sum_filter]
    exact separate_axes U X (fun u v x y => if mismatch q (u*x) (v*y)
      then star (W u x)*W v y else 0)
  let C := 4*H*Y/((q : ℝ)*B)
  rw [←Real.norm_eq_abs,←Complex.norm_real]
  change ‖((averagedMoment q (U ×ˢ X) m w-fiberEnergy (U ×ˢ X) m w : ℝ) : ℂ)‖ ≤ _
  rw [gap]
  calc
    _ ≤ ∑ u ∈ U, ∑ v ∈ U, C*(M u*M v) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun u hu' => ?_)
      refine (norm_sum_le _ _).trans (sum_le_sum fun v hv' => ?_)
      have hc : ((S u v).card : ℝ) ≤ C :=
        mismatch_count (L := L) (NeZero.pos q) (hu u hu') hB hY hH
          (hU u hu') (hU v hv') hX (hw u hu' v hv')
      calc
        _ ≤ ∑ _p ∈ S u v, M u*M v := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun p hp => ?_)
          obtain ⟨hpx,hpy⟩ := mem_product.mp (mem_filter.mp hp).1
          dsimp only [cross]
          rw [norm_mul,norm_star]
          exact mul_le_mul (hW u hu' p.1 hpx) (hW v hv' p.2 hpy)
            (norm_nonneg _) (hM u hu')
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hc (mul_nonneg (hM u hu') (hM v hv'))
    _ = _ := by
      dsimp only [C]
      rw [sq (∑ u ∈ U, M u),sum_mul]
      simp_rw [mul_sum]

end GoldbachCircleToolkit.JointWeightCharacterProduct
