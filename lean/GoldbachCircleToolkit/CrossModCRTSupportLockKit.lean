/-
Copyright (c) 2026 zhaojianqing93. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cross-Modulus CRT Support Collapse on Integer Intervals

Pure-Mathlib formalization of inductive multi-modulus Chinese Remainder ring
isomorphisms and interval residue-intersection counting bounds:
1. `multiCRT`: inductive `ZMod (∏ i, q i) ≃+* (∀ i, ZMod (q i))` for pairwise coprime
   moduli `q : Fin k → ℕ`.
2. `card_Ico_filter_zmod_eq_le` & `card_Ico_filter_zmod_le`: interval residue-class and
   residue-subset counting bounds on `Finset.Ico a (a + L)`.
3. `crt_coprime_pair_card_le` & `crt_multiMod_filter_Ico_le`: two-modulus and multi-modulus
   CRT support-collapse upper bounds `(L / ∏ q i + 1) * ∏ (S i).card`.
-/

open scoped BigOperators
open Finset

namespace GoldbachCircleToolkit.CrossModCRTSupportLock

private def zmodRingEquivCongr {a b : ℕ} (h : a = b) : ZMod a ≃+* ZMod b := by
  subst h
  exact RingEquiv.refl _

/-- Inductive Chinese Remainder ring isomorphism for `Fin k` pairwise coprime moduli. -/
noncomputable def multiCRT :
    ∀ {k : ℕ} (q : Fin k → ℕ),
      Pairwise (fun i j => Nat.Coprime (q i) (q j)) →
      ZMod (∏ i : Fin k, q i) ≃+* (∀ i : Fin k, ZMod (q i))
  | 0, q, _ =>
      let _ : Subsingleton (ZMod (∏ i : Fin 0, q i)) := by
        simp only [Finset.univ_eq_empty, Finset.prod_empty]
        infer_instance
      { toFun := fun _ _ => 0
        invFun := fun _ => 0
        left_inv := fun _ => Subsingleton.elim _ _
        right_inv := fun _ => Subsingleton.elim _ _
        map_mul' := fun _ _ => Subsingleton.elim _ _
        map_add' := fun _ _ => Subsingleton.elim _ _ }
  | k + 1, q, hpair =>
      let q' : Fin k → ℕ := fun i => q i.succ
      have hpair' : Pairwise (fun i j : Fin k => Nat.Coprime (q' i) (q' j)) := by
        intro i j hij
        exact hpair (fun h => hij (Fin.succ_inj.mp h))
      have hcop : Nat.Coprime (q 0) (∏ i : Fin k, q' i) := by
        have hgen : ∀ s : Finset (Fin k), Nat.Coprime (q 0) (∏ i ∈ s, q' i) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert i s hi ih =>
            rw [Finset.prod_insert hi]
            exact (hpair (Fin.succ_ne_zero i).symm).mul_right ih
        exact hgen Finset.univ
      have hprod : (∏ i : Fin (k + 1), q i) = q 0 * ∏ i : Fin k, q' i :=
        Fin.prod_univ_succ q
      let e0 : ZMod (∏ i : Fin (k + 1), q i) ≃+* ZMod (q 0 * ∏ i : Fin k, q' i) :=
        zmodRingEquivCongr hprod
      let e1 : ZMod (q 0 * ∏ i : Fin k, q' i) ≃+* ZMod (q 0) × ZMod (∏ i : Fin k, q' i) :=
        ZMod.chineseRemainder hcop
      let e2 : ZMod (∏ i : Fin k, q' i) ≃+* (∀ i : Fin k, ZMod (q' i)) :=
        multiCRT q' hpair'
      let eProd : ZMod (q 0) × ZMod (∏ i : Fin k, q' i) ≃+*
          ZMod (q 0) × (∀ i : Fin k, ZMod (q' i)) :=
        RingEquiv.prodCongr (RingEquiv.refl _) e2
      let ePi : ZMod (q 0) × (∀ i : Fin k, ZMod (q' i)) ≃+* (∀ i : Fin (k + 1), ZMod (q i)) :=
        { toFun := fun x => Fin.cons x.1 x.2
          invFun := fun f => (f 0, fun i => f i.succ)
          left_inv := fun ⟨a, g⟩ => Prod.ext (by simp) (funext fun i => by simp)
          right_inv := fun f => funext fun i => Fin.cases rfl (fun _ => rfl) i
          map_mul' := fun ⟨a₁, g₁⟩ ⟨a₂, g₂⟩ => funext fun i => Fin.cases rfl (fun _ => rfl) i
          map_add' := fun ⟨a₁, g₁⟩ ⟨a₂, g₂⟩ => funext fun i => Fin.cases rfl (fun _ => rfl) i }
      e0.trans (e1.trans (eProd.trans ePi))

/-- Single residue class count in an integer half-open interval `Finset.Ico a (a + L)`
is at most `L / M + 1` for any modulus `M > 0`. -/
theorem card_Ico_filter_zmod_eq_le (a : ℤ) (L M : ℕ) (hM : 0 < M) (r : ZMod M) :
    ((Finset.Ico a (a + (L : ℤ))).filter (fun n : ℤ => (n : ZMod M) = r)).card ≤ L / M + 1 := by
  classical
  set S := (Finset.Ico a (a + (L : ℤ))).filter (fun n : ℤ => (n : ZMod M) = r)
  by_cases hne : S.Nonempty
  · obtain ⟨n₀, hn₀, hmin⟩ := S.exists_min_image (fun n : ℤ => n) hne
    have hsub : S ⊆ (Finset.range (L / M + 1)).image (fun k : ℕ => n₀ + (M : ℤ) * (k : ℤ)) := by
      intro n hn
      have hn_le : n₀ ≤ n := hmin n hn
      have hn₀_mem := Finset.mem_filter.mp hn₀
      have hn_mem := Finset.mem_filter.mp hn
      have ha_le : a ≤ n₀ := (Finset.mem_Ico.mp hn₀_mem.1).1
      have hn_lt : n < a + (L : ℤ) := (Finset.mem_Ico.mp hn_mem.1).2
      have hcast_eq : ((n - n₀ : ℤ) : ZMod M) = 0 := by
        rw [Int.cast_sub, hn_mem.2, hn₀_mem.2, sub_self]
      have hdvd : (M : ℤ) ∣ (n - n₀) := (ZMod.intCast_zmod_eq_zero_iff_dvd (n - n₀) M).mp hcast_eq
      rcases hdvd with ⟨t, ht⟩
      have hM_posZ : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM
      have hdiff_nonneg : 0 ≤ n - n₀ := sub_nonneg.mpr hn_le
      have ht_nonneg : 0 ≤ t := by nlinarith
      set k : ℕ := t.toNat
      have hk_cast : (k : ℤ) = t := Int.toNat_of_nonneg ht_nonneg
      have hn_eq : n = n₀ + (M : ℤ) * (k : ℤ) := by
        rw [hk_cast, ← ht]
        ring
      have hMk_lt_L : M * k < L := by
        have hMkZ : ((M * k : ℕ) : ℤ) < (L : ℤ) := by
          push_cast
          rw [hk_cast, ← ht]
          omega
        exact_mod_cast hMkZ
      have hk_lt : k < L / M + 1 := by
        by_contra hge
        have hk_ge : L / M + 1 ≤ k := Nat.le_of_not_lt hge
        have hmul_ge : M * (L / M + 1) ≤ M * k := Nat.mul_le_mul_left M hk_ge
        have hL_lt : L < M * (L / M + 1) := by
          have hdiv := Nat.div_add_mod L M
          have hmod := Nat.mod_lt L hM
          nlinarith
        omega
      exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk_lt, hn_eq.symm⟩
    calc
      S.card ≤ ((Finset.range (L / M + 1)).image (fun k : ℕ => n₀ + (M : ℤ) * (k : ℤ))).card :=
        Finset.card_le_card hsub
      _ ≤ (Finset.range (L / M + 1)).card := Finset.card_image_le
      _ = L / M + 1 := Finset.card_range _
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

/-- Residue-set counting bound in an integer interval `Finset.Ico a (a + L)`:
at most `(L / M + 1) * S.card` integers satisfy `(n : ZMod M) ∈ S`. -/
theorem card_Ico_filter_zmod_le (a : ℤ) (L M : ℕ) (hM : 0 < M) (S : Finset (ZMod M)) :
    ((Finset.Ico a (a + (L : ℤ))).filter (fun n : ℤ => (n : ZMod M) ∈ S)).card ≤
      (L / M + 1) * S.card := by
  classical
  set T := (Finset.Ico a (a + (L : ℤ))).filter (fun n : ℤ => (n : ZMod M) ∈ S)
  have hmaps : ∀ n ∈ T, (n : ZMod M) ∈ S := fun n hn => (Finset.mem_filter.mp hn).2
  have hfib :
      T.card = ∑ r ∈ S, (T.filter (fun n : ℤ => (n : ZMod M) = r)).card := by
    have h := Finset.sum_fiberwise_of_maps_to (s := T) (t := S)
      (g := fun n : ℤ => (n : ZMod M)) hmaps (fun _ => (1 : ℕ))
    calc
      T.card = ∑ _n ∈ T, 1 := Finset.card_eq_sum_ones _
      _ = ∑ r ∈ S, ∑ _n ∈ T.filter (fun n : ℤ => (n : ZMod M) = r), 1 := h.symm
      _ = ∑ r ∈ S, (T.filter (fun n : ℤ => (n : ZMod M) = r)).card := by
            simp_rw [← Finset.card_eq_sum_ones]
  have hle :
      ∑ r ∈ S, (T.filter (fun n : ℤ => (n : ZMod M) = r)).card ≤
        ∑ _r ∈ S, (L / M + 1) := by
    refine Finset.sum_le_sum fun r _ => ?_
    have hsub : T.filter (fun n : ℤ => (n : ZMod M) = r) ⊆
        (Finset.Ico a (a + (L : ℤ))).filter (fun n : ℤ => (n : ZMod M) = r) := by
      intro n hn
      rw [Finset.mem_filter] at hn ⊢
      exact ⟨(Finset.mem_filter.mp hn.1).1, hn.2⟩
    exact (Finset.card_le_card hsub).trans (card_Ico_filter_zmod_eq_le a L M hM r)
  calc
    T.card = ∑ r ∈ S, (T.filter (fun n : ℤ => (n : ZMod M) = r)).card := hfib
    _ ≤ ∑ _r ∈ S, (L / M + 1) := hle
    _ = (L / M + 1) * S.card := by simp [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Two-modulus CRT support-collapse bound via `ZMod.chineseRemainder`:
for coprime `q₁, q₂ > 0` and residue sets `S₁ : Finset (ZMod q₁)`, `S₂ : Finset (ZMod q₂)`,
the number of integers `n ∈ [a, a + L)` hitting both `S₁` and `S₂` is at most
`(L / (q₁ * q₂) + 1) * S₁.card * S₂.card`. -/
theorem crt_coprime_pair_card_le (a : ℤ) (L q₁ q₂ : ℕ)
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hcop : Nat.Coprime q₁ q₂)
    (S₁ : Finset (ZMod q₁)) (S₂ : Finset (ZMod q₂)) :
    ((Finset.Ico a (a + (L : ℤ))).filter (fun n : ℤ =>
      (n : ZMod q₁) ∈ S₁ ∧ (n : ZMod q₂) ∈ S₂)).card ≤
        (L / (q₁ * q₂) + 1) * S₁.card * S₂.card := by
  classical
  let e : ZMod (q₁ * q₂) ≃+* ZMod q₁ × ZMod q₂ := ZMod.chineseRemainder hcop
  let Sprod : Finset (ZMod (q₁ * q₂)) := (S₁ ×ˢ S₂).map e.symm.toEquiv.toEmbedding
  have he_int : ∀ n : ℤ, e (n : ZMod (q₁ * q₂)) = ((n : ZMod q₁), (n : ZMod q₂)) := by
    intro n
    have h := map_intCast e n
    exact h
  have hfilter_eq :
      (Finset.Ico a (a + (L : ℤ))).filter (fun n : ℤ =>
        (n : ZMod q₁) ∈ S₁ ∧ (n : ZMod q₂) ∈ S₂) =
      (Finset.Ico a (a + (L : ℤ))).filter (fun n : ℤ => (n : ZMod (q₁ * q₂)) ∈ Sprod) := by
    ext n
    simp only [Finset.mem_filter, Sprod, Finset.mem_map, Equiv.toEmbedding_apply,
      Finset.mem_product]
    constructor
    · rintro ⟨hn, h1, h2⟩
      refine ⟨hn, ⟨((n : ZMod q₁), (n : ZMod q₂)), ⟨h1, h2⟩, ?_⟩⟩
      apply e.injective
      simp [he_int]
    · rintro ⟨hn, ⟨⟨x₁, x₂⟩, ⟨hx₁, hx₂⟩, hsym⟩⟩
      have hpair : e (n : ZMod (q₁ * q₂)) = (x₁, x₂) := by
        rw [← hsym]
        exact e.apply_symm_apply (x₁, x₂)
      rw [he_int] at hpair
      have hfst : (n : ZMod q₁) = x₁ := congrArg Prod.fst hpair
      have hsnd : (n : ZMod q₂) = x₂ := congrArg Prod.snd hpair
      rw [hfst, hsnd]
      exact ⟨hn, hx₁, hx₂⟩
  rw [hfilter_eq]
  have hbound := card_Ico_filter_zmod_le a L (q₁ * q₂) (Nat.mul_pos hq₁ hq₂) Sprod
  have hcard : Sprod.card = S₁.card * S₂.card := by
    simp [Sprod, Finset.card_map, Finset.card_product]
  rw [hcard] at hbound
  simpa [mul_assoc] using hbound

/-- Multi-modulus inductive CRT support-collapse bound over `Fin k` pairwise coprime moduli `q`:
the number of integers `n ∈ [a, a + L)` satisfying `∀ i, (n : ZMod (q i)) ∈ S i` is at most
`(L / (∏ i, q i) + 1) * ∏ i, (S i).card`. -/
theorem crt_multiMod_filter_Ico_le {k : ℕ} (a : ℤ) (L : ℕ) (q : Fin k → ℕ)
    (hq : ∀ i : Fin k, 0 < q i) (hpair : Pairwise (fun i j => Nat.Coprime (q i) (q j)))
    (S : ∀ i : Fin k, Finset (ZMod (q i))) :
    ((Finset.Ico a (a + (L : ℤ))).filter (fun n : ℤ =>
      ∀ i : Fin k, (n : ZMod (q i)) ∈ S i)).card ≤
        (L / (∏ i : Fin k, q i) + 1) * ∏ i : Fin k, (S i).card := by
  classical
  set Q : ℕ := ∏ i : Fin k, q i
  have hQ_pos : 0 < Q := Finset.prod_pos fun i _ => hq i
  let e : ZMod Q ≃+* (∀ i : Fin k, ZMod (q i)) := multiCRT q hpair
  let Spi : Finset (∀ i : Fin k, ZMod (q i)) := Fintype.piFinset S
  let Sprod : Finset (ZMod Q) := Spi.map e.symm.toEquiv.toEmbedding
  have he_int : ∀ (n : ℤ) (i : Fin k), (e (n : ZMod Q)) i = (n : ZMod (q i)) := by
    intro n i
    have h := map_intCast e n
    exact congrFun h i
  have hfilter_eq :
      (Finset.Ico a (a + (L : ℤ))).filter (fun n : ℤ => ∀ i : Fin k, (n : ZMod (q i)) ∈ S i) =
      (Finset.Ico a (a + (L : ℤ))).filter (fun n : ℤ => (n : ZMod Q) ∈ Sprod) := by
    ext n
    simp only [Finset.mem_filter, Sprod, Finset.mem_map, Equiv.toEmbedding_apply,
      Spi, Fintype.mem_piFinset]
    constructor
    · rintro ⟨hn, hall⟩
      refine ⟨hn, ⟨fun i => (n : ZMod (q i)), hall, ?_⟩⟩
      apply e.injective
      ext i
      erw [e.apply_symm_apply]
      exact (he_int n i).symm
    · rintro ⟨hn, ⟨f, hf, hsym⟩⟩
      refine ⟨hn, fun i => ?_⟩
      have heq : e (n : ZMod Q) = f := by
        rw [← hsym]
        exact e.apply_symm_apply f
      have hi : (e (n : ZMod Q)) i = f i := congrFun heq i
      rw [he_int] at hi
      rw [hi]
      exact hf i
  rw [hfilter_eq]
  have hbound := card_Ico_filter_zmod_le a L Q hQ_pos Sprod
  have hcard : Sprod.card = ∏ i : Fin k, (S i).card := by
    simp [Sprod, Spi, Finset.card_map, Fintype.card_piFinset]
  rw [hcard] at hbound
  exact hbound

end GoldbachCircleToolkit.CrossModCRTSupportLock
