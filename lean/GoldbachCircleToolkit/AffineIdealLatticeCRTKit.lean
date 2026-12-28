/-
Copyright (c) 2026 dhw1225. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Order.Interval.Finset.Box
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Affine Ideal-Lattice Box CRT without Rational Coprimality

In non-Galois number fields or non-maximal orders, a rational prime can split into prime
ideals both dividing and coprime to an ideal modulus `𝔐`. Hence `IsCoprime 𝔐 𝔟` does NOT
imply that the ideal norms are coprime as rational integers.

This pure-Mathlib module establishes affine ideal-lattice box averaging in complete
ideal-theoretic generality for ANY commutative ring `R`, ANY finite index type `ι`,
ANY coprime ideals `𝔐, 𝔟 : Ideal R` with finite quotient `R ⧸ 𝔟`, ANY `m > 0` satisfying
`∀ x : R, (m : R) * x ∈ 𝔟` (for example `m = Fintype.card (R ⧸ 𝔟)`), and ANY `ℤ`-basis
`e : Module.Basis ι ℤ 𝔐`:
- `crtHom` and `crtHom_surjective`: the additive homomorphism `(ι → ZMod m) →+ (R ⧸ 𝔟)`
  induced by `e` is surjective.
- `sum_surj_addHom`: exact uniform-fiber shifted average for any surjective additive
  homomorphism between finite additive groups.
- `ideal_crt_cube_sum`: averaging any `Φ : (R ⧸ 𝔟) → ℂ` over any `m^{|ι|}` period cube
  in `𝔐`-basis coordinates equals `𝔼_{r ∈ R ⧸ 𝔟} Φ(r)` identically.
- `ideal_crt_basis_box_avg`: averaging over any finite-dimensional integer box
  `boxPi l N = ∏ i : ι, Ico (l i) (l i + N i)` in `𝔐`-basis coordinates matches
  `𝔼_{r ∈ R ⧸ 𝔟} Φ(r)` with explicit error at most `2 * (∑ i : ι, (m : ℝ) / N i) * M`
  whenever `‖Φ r‖ ≤ M`.
-/

noncomputable section

open Finset Module
open scoped Classical BigOperators

namespace GoldbachCircleToolkit.AffineIdealLatticeCRT

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]

/-- Surjective additive homomorphism `(ι → ZMod m) →+ (R ⧸ 𝔟)` induced by a `ℤ`-basis of `𝔐`
    whenever `m • R ⊆ 𝔟`. -/
def crtHom {𝔐 𝔟 : Ideal R} {m : ℕ} (hm : 0 < m)
    (hm𝔟 : ∀ x : R, (m : R) * x ∈ 𝔟) (e : Basis ι ℤ 𝔐) :
    (ι → ZMod m) →+ (R ⧸ 𝔟) where
  toFun c := Ideal.Quotient.mk 𝔟 (∑ i : ι, ((c i).val : ℤ) • (e i : R))
  map_zero' := by
    have : NeZero m := ⟨hm.ne'⟩
    simp
  map_add' := by
    have : NeZero m := ⟨hm.ne'⟩
    intro c₁ c₂
    rw [← map_add, Ideal.Quotient.eq]
    have hsum : (∑ i : ι, (((c₁ + c₂) i).val : ℤ) • (e i : R)) -
        ((∑ i : ι, ((c₁ i).val : ℤ) • (e i : R)) +
         (∑ i : ι, ((c₂ i).val : ℤ) • (e i : R))) =
        ∑ i : ι, ((((c₁ i + c₂ i).val : ℤ) - ((c₁ i).val : ℤ) - ((c₂ i).val : ℤ)) • (e i : R)) := by
      rw [← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      simp only [Pi.add_apply, sub_smul]
      abel
    rw [hsum]
    refine 𝔟.sum_mem fun i _ => ?_
    have hmod : ((c₁ i + c₂ i).val : ℤ) ≡ ((c₁ i).val : ℤ) + ((c₂ i).val : ℤ) [ZMOD (m : ℤ)] := by
      have h1 : (c₁ i + c₂ i).val = ((c₁ i).val + (c₂ i).val) % m := ZMod.val_add (c₁ i) (c₂ i)
      rw [h1, Int.ModEq]
      norm_cast
      exact Nat.mod_mod _ _
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hmod.symm
    have hdiff : ((c₁ i + c₂ i).val : ℤ) - ((c₁ i).val : ℤ) - ((c₂ i).val : ℤ) = (m : ℤ) * k := by
      linarith
    rw [hdiff, zsmul_eq_mul, Int.cast_mul, Int.cast_natCast, mul_assoc]
    exact hm𝔟 _

lemma crtHom_intCast {𝔐 𝔟 : Ideal R} {m : ℕ} (hm : 0 < m)
    (hm𝔟 : ∀ x : R, (m : R) * x ∈ 𝔟) (e : Basis ι ℤ 𝔐) (c : ι → ℤ) :
    crtHom hm hm𝔟 e (fun i => (c i : ZMod m)) =
      Ideal.Quotient.mk 𝔟 (∑ i : ι, c i • (e i : R)) := by
  have : NeZero m := ⟨hm.ne'⟩
  dsimp only [crtHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [Ideal.Quotient.eq, ← sum_sub_distrib]
  refine 𝔟.sum_mem fun i _ => ?_
  have hmod : (((c i : ZMod m).val : ℤ)) ≡ c i [ZMOD (m : ℤ)] := by
    rw [Int.ModEq]
    have := ZMod.intCast_eq_intCast_iff (((c i : ZMod m).val : ℤ)) (c i) m
    have hcast : ((((c i : ZMod m).val : ℤ) : ZMod m)) = (c i : ZMod m) := by
      simp
    exact this.mp hcast
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hmod.symm
  have hdiff : (((c i : ZMod m).val : ℤ) - c i) = (m : ℤ) * k := by linarith
  rw [← sub_smul, hdiff, zsmul_eq_mul, Int.cast_mul, Int.cast_natCast, mul_assoc]
  exact hm𝔟 _

theorem crtHom_surjective {𝔐 𝔟 : Ideal R} {m : ℕ} (hm : 0 < m)
    (hcop : IsCoprime 𝔐 𝔟) (hm𝔟 : ∀ x : R, (m : R) * x ∈ 𝔟) (e : Basis ι ℤ 𝔐) :
    Function.Surjective (crtHom hm hm𝔟 e) := by
  intro r
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective r
  have htop : 𝔐 ⊔ 𝔟 = ⊤ := hcop.sup_eq
  have hy : y ∈ 𝔐 ⊔ 𝔟 := htop.symm ▸ Submodule.mem_top
  rw [Submodule.mem_sup] at hy
  obtain ⟨u, hu𝔐, v, hv𝔟, huv⟩ := hy
  let uM : 𝔐 := ⟨u, hu𝔐⟩
  let c : ι → ℤ := fun i => e.repr uM i
  refine ⟨fun i => (c i : ZMod m), ?_⟩
  rw [crtHom_intCast]
  have hu_eq : ∑ i : ι, c i • (e i : R) = u := by
    have hsum := e.sum_repr uM
    have hval := congrArg Subtype.val hsum
    simpa only [c, uM, Submodule.coe_sum, Submodule.coe_smul_of_tower] using hval
  rw [hu_eq, Ideal.Quotient.eq]
  have hsub : u - y = -v := by linear_combination huv
  rw [hsub]
  exact 𝔟.neg_mem hv𝔟

/-- Uniform fibres of a surjective hom between finite additive groups give
the same average after any shift `x₀` in the target. -/
theorem sum_surj_addHom {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [Fintype G] [Fintype H] (φ : G →+ H) (hsurj : Function.Surjective φ)
    (x₀ : H) (Φ : H → ℂ) :
    ((Fintype.card H : ℂ) * ∑ g : G, Φ (x₀ + φ g)) =
      (Fintype.card G : ℂ) * ∑ r : H, Φ r := by
  let f : G → H := fun g => x₀ + φ g
  have hfib : ∀ r : H, (univ.filter fun g : G => f g = r).card = Fintype.card φ.ker := by
    intro r
    obtain ⟨g₀, hg₀⟩ := hsurj (r - x₀)
    have hfg₀ : f g₀ = r := by dsimp only [f]; rw [hg₀]; abel
    have hbij : (univ.filter fun g : G => f g = r).card = (univ : Finset φ.ker).card := by
      refine Finset.card_bij (fun g hg => (⟨g - g₀, by
        rw [mem_filter] at hg
        rw [AddMonoidHom.mem_ker, map_sub]
        have : φ g = φ g₀ := by
          have h1 : x₀ + φ g = x₀ + φ g₀ := hg.2.trans hfg₀.symm
          exact add_left_cancel h1
        rw [this, sub_self]⟩ : φ.ker)) ?_ ?_ ?_
      · intro _ _; exact mem_univ _
      · intro g₁ _ g₂ _ heq
        have hsub : g₁ - g₀ = g₂ - g₀ := congrArg Subtype.val heq
        exact sub_left_injective hsub
      · intro k _
        refine ⟨k.val + g₀, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
        · dsimp only [f]
          rw [map_add, AddMonoidHom.mem_ker.mp k.property, zero_add]
          exact hfg₀
        · ext; simp
    rw [hbij, card_univ]
  have hcardG : Fintype.card G = Fintype.card H * Fintype.card φ.ker := by
    have hpart := card_eq_sum_card_fiberwise (s := (univ : Finset G)) (t := (univ : Finset H))
      (f := f) (fun _ _ => mem_univ _)
    simp only [card_univ] at hpart
    rw [hpart, sum_congr rfl (fun r _ => hfib r), sum_const, card_univ, smul_eq_mul]
  have hsum : ∑ g : G, Φ (f g) = (Fintype.card φ.ker : ℂ) * ∑ r : H, Φ r := by
    rw [← sum_fiberwise_of_maps_to (s := (univ : Finset G)) (t := (univ : Finset H))
      (g := f) (fun _ _ => mem_univ _)]
    have hinner : ∀ r ∈ (univ : Finset H),
        (∑ g ∈ univ.filter (fun g => f g = r), Φ (f g)) = (Fintype.card φ.ker : ℂ) * Φ r := by
      intro r _
      have hconst : ∑ g ∈ univ.filter (fun g => f g = r), Φ (f g) =
          ∑ _g ∈ univ.filter (fun g => f g = r), Φ r :=
        sum_congr rfl fun g hg => by rw [(mem_filter.mp hg).2]
      rw [hconst, sum_const, hfib r, nsmul_eq_mul]
    rw [sum_congr rfl hinner, ← mul_sum]
  change (Fintype.card H : ℂ) * ∑ g : G, Φ (f g) = _
  rw [hsum, hcardG, Nat.cast_mul]
  ring

/-- Finite-dimensional integer box `∏_{i : ι} Ico (l i) (l i + N i)` as a `Finset (ι → ℤ)`. -/
def boxPi (l : ι → ℤ) (N : ι → ℕ) : Finset (ι → ℤ) :=
  Fintype.piFinset fun i : ι => Ico (l i) (l i + (N i : ℤ))

lemma mem_boxPi {l : ι → ℤ} {N : ι → ℕ} {c : ι → ℤ} :
    c ∈ boxPi l N ↔ ∀ i : ι, l i ≤ c i ∧ c i < l i + (N i : ℤ) := by
  simp [boxPi, Fintype.mem_piFinset, mem_Ico]

lemma card_boxPi (l : ι → ℤ) (N : ι → ℕ) :
    (boxPi l N).card = ∏ i : ι, N i := by
  rw [boxPi, Fintype.card_piFinset]
  refine prod_congr rfl fun i _ => ?_
  rw [Int.card_Ico]
  omega

/-- **Exact period-cube average**:
    For any coprime ideals `𝔐, 𝔟 : Ideal R` with finite `R ⧸ 𝔟`, `m > 0` with `m • R ⊆ 𝔟`,
    any `ℤ`-basis `e : Basis ι ℤ 𝔐`, any shift `x : R`, any integer corner `l : ι → ℤ`, and any
    `Φ : (R ⧸ 𝔟) → ℂ`, summing `Φ(x + ∑ c_i e_i mod 𝔟)` over the `m^{|ι|}` period cube
    `boxPi l (fun _ => m)` equals `m^{|ι|} * 𝔼_{r ∈ R ⧸ 𝔟} Φ(r)`. -/
theorem ideal_crt_cube_sum {𝔐 𝔟 : Ideal R} [Fintype (R ⧸ 𝔟)] {m : ℕ} (hm : 0 < m)
    (hcop : IsCoprime 𝔐 𝔟) (hm𝔟 : ∀ x : R, (m : R) * x ∈ 𝔟) (e : Basis ι ℤ 𝔐)
    (x : R) (l : ι → ℤ) (Φ : (R ⧸ 𝔟) → ℂ) :
    ((Fintype.card (R ⧸ 𝔟) : ℂ) *
      ∑ c ∈ boxPi l (fun _ => m), Φ (Ideal.Quotient.mk 𝔟 (x + ∑ i : ι, c i • (e i : R)))) =
    ((m ^ Fintype.card ι : ℕ) : ℂ) * ∑ r : R ⧸ 𝔟, Φ r := by
  have : NeZero m := ⟨hm.ne'⟩
  let x' : R := x + ∑ i : ι, l i • (e i : R)
  let emb : (ι → ZMod m) → (ι → ℤ) := fun g i => l i + ((g i).val : ℤ)
  have hbij : ∑ c ∈ boxPi l (fun _ => m),
      Φ (Ideal.Quotient.mk 𝔟 (x + ∑ i : ι, c i • (e i : R))) =
      ∑ g : ι → ZMod m, Φ (Ideal.Quotient.mk 𝔟 x' + crtHom hm hm𝔟 e g) := by
    refine (Finset.sum_bij (fun g _ => emb g) ?_ ?_ ?_ ?_).symm
    · intro g _
      rw [mem_boxPi]
      intro i
      have hlt : (g i).val < m := ZMod.val_lt (g i)
      dsimp only [emb]
      omega
    · intro g₁ _ g₂ _ heq
      ext i
      have hi : l i + ((g₁ i).val : ℤ) = l i + ((g₂ i).val : ℤ) := congrFun heq i
      have hval : (g₁ i).val = (g₂ i).val := by omega
      exact ZMod.val_injective m hval
    · intro c hc
      rw [mem_boxPi] at hc
      refine ⟨fun i => ((c i - l i : ℤ) : ZMod m), mem_univ _, ?_⟩
      ext i
      have hi := hc i
      have hnn : 0 ≤ c i - l i := by omega
      have hlt : (c i - l i).toNat < m := by omega
      have hcast : ((c i - l i : ℤ) : ZMod m) = (((c i - l i).toNat : ℕ) : ZMod m) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]
      dsimp only [emb]
      rw [hcast, ZMod.val_natCast_of_lt hlt]
      omega
    · intro g _
      congr 1
      dsimp only [emb, x', crtHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [← map_add]
      congr 1
      have hsum : ∑ i : ι, (l i + ((g i).val : ℤ)) • (e i : R) =
          (∑ i : ι, l i • (e i : R)) + ∑ i : ι, ((g i).val : ℤ) • (e i : R) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun i _ => add_smul _ _ _
      rw [hsum, add_assoc]
  rw [hbij]
  have hmain := sum_surj_addHom (crtHom hm hm𝔟 e) (crtHom_surjective hm hcop hm𝔟 e)
    (Ideal.Quotient.mk 𝔟 x') Φ
  have hcard : Fintype.card (ι → ZMod m) = m ^ Fintype.card ι := by
    simp [ZMod.card]
  rwa [hcard] at hmain

/-- **Arbitrary-dimension affine ideal-lattice box averaging**:
    On any `|ι|`-dimensional box `boxPi l N` in `𝔐`-basis coordinates with positive side lengths
    `N i > 0`, averaging `Φ(x + ∑ c_i e_i mod 𝔟)` matches `𝔼_{r ∈ R ⧸ 𝔟} Φ(r)` up to
    `2 * (∑ i : ι, (m : ℝ) / N i) * M` whenever `‖Φ r‖ ≤ M`. -/
theorem ideal_crt_basis_box_avg {𝔐 𝔟 : Ideal R} [Fintype (R ⧸ 𝔟)] [Nonempty (R ⧸ 𝔟)]
    {m : ℕ} (hm : 0 < m) (hcop : IsCoprime 𝔐 𝔟) (hm𝔟 : ∀ x : R, (m : R) * x ∈ 𝔟)
    (e : Basis ι ℤ 𝔐) (x : R) (l : ι → ℤ) (N : ι → ℕ)
    (hN : ∀ i, 0 < N i) (Φ : (R ⧸ 𝔟) → ℂ) {M : ℝ} (hM : 0 ≤ M) (hΦ : ∀ r, ‖Φ r‖ ≤ M) :
    let avgΦ : ℂ := (∑ r : R ⧸ 𝔟, Φ r) / (Fintype.card (R ⧸ 𝔟) : ℂ)
    ‖(∑ c ∈ boxPi l N, Φ (Ideal.Quotient.mk 𝔟 (x + ∑ i : ι, c i • (e i : R)))) /
        ((boxPi l N).card : ℂ) - avgΦ‖ ≤
      2 * (∑ i : ι, (m : ℝ) / (N i : ℝ)) * M := by
  intro avgΦ
  have hcardH : (0 : ℝ) < (Fintype.card (R ⧸ 𝔟) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcardH_ne : (Fintype.card (R ⧸ 𝔟) : ℂ) ≠ 0 := by exact_mod_cast hcardH.ne'
  have hcardB_pos : 0 < (boxPi l N).card := by
    rw [card_boxPi]; exact prod_pos fun i _ => hN i
  have hcardB_real : (0 : ℝ) < ((boxPi l N).card : ℝ) := Nat.cast_pos.mpr hcardB_pos
  have hcardB_ne : ((boxPi l N).card : ℂ) ≠ 0 := by exact_mod_cast hcardB_real.ne'
  let q : ι → ℕ := fun i => N i / m
  let Nin : ι → ℕ := fun i => q i * m
  have hNin_le : ∀ i, Nin i ≤ N i := fun i => Nat.div_mul_le_self (N i) m
  have hsub : boxPi l Nin ⊆ boxPi l N := by
    intro c hc
    rw [mem_boxPi] at hc ⊢
    intro i
    have hi := hc i
    have hle : (Nin i : ℤ) ≤ (N i : ℤ) := Int.ofNat_le.mpr (hNin_le i)
    omega
  let Qgrid : Finset (ι → ℕ) := Fintype.piFinset fun i : ι => range (q i)
  let cube (idx : ι → ℕ) : Finset (ι → ℤ) :=
    boxPi (fun i => l i + ((idx i * m : ℕ) : ℤ)) (fun _ => m)
  have hpart : boxPi l Nin = Qgrid.biUnion cube := by
    ext c
    simp only [mem_boxPi, mem_biUnion, Qgrid, Fintype.mem_piFinset, mem_range, cube]
    constructor
    · intro hc
      refine ⟨fun i => (c i - l i).toNat / m, fun i => ?_, fun i => ?_⟩
      · have hi := hc i
        have hlt : (c i - l i).toNat < Nin i := by omega
        exact Nat.div_lt_of_lt_mul (by dsimp only [Nin] at hlt; rwa [mul_comm])
      · have hi := hc i
        have hnn : 0 ≤ c i - l i := by omega
        have htn : ((c i - l i).toNat : ℤ) = c i - l i := Int.toNat_of_nonneg hnn
        have hdiv : (c i - l i).toNat / m * m ≤ (c i - l i).toNat := Nat.div_mul_le_self _ m
        have hlt : (c i - l i).toNat < ((c i - l i).toNat / m) * m + m := by
          have := Nat.lt_div_mul_add (a := (c i - l i).toNat) hm
          linarith
        have hdivZ : (((c i - l i).toNat / m * m : ℕ) : ℤ) ≤ c i - l i := by
          rw [← htn]; exact Int.ofNat_le.mpr hdiv
        have hltZ : c i - l i < (((c i - l i).toNat / m * m : ℕ) : ℤ) + (m : ℤ) := by
          rw [← htn]; exact_mod_cast hlt
        dsimp only
        omega
    · rintro ⟨idx, hidx, hc⟩ i
      have hi := hc i
      have hqi := hidx i
      have hbound : idx i * m + m ≤ Nin i := by
        dsimp only [Nin]
        calc idx i * m + m = (idx i + 1) * m := by ring
          _ ≤ q i * m := Nat.mul_le_mul_right m hqi
      have hboundZ : ((idx i * m : ℕ) : ℤ) + (m : ℤ) ≤ (Nin i : ℤ) := by exact_mod_cast hbound
      omega
  have hdisj : Set.PairwiseDisjoint (Qgrid : Set (ι → ℕ)) cube := by
    intro idx₁ _ idx₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro c hc₁ hc₂
    rw [mem_boxPi] at hc₁ hc₂
    apply hne; ext i
    have h1 := hc₁ i
    have h2 := hc₂ i
    have hlt1 : idx₁ i * m < (idx₂ i + 1) * m := by
      have hZ : ((idx₁ i * m : ℕ) : ℤ) < ((idx₂ i * m + m : ℕ) : ℤ) := by push_cast; omega
      have hN' : idx₁ i * m < idx₂ i * m + m := Int.ofNat_lt.mp hZ
      linarith
    have hlt2 : idx₂ i * m < (idx₁ i + 1) * m := by
      have hZ : ((idx₂ i * m : ℕ) : ℤ) < ((idx₁ i * m + m : ℕ) : ℤ) := by push_cast; omega
      have hN' : idx₂ i * m < idx₁ i * m + m := Int.ofNat_lt.mp hZ
      linarith
    have hi1 : idx₁ i < idx₂ i + 1 := Nat.lt_of_mul_lt_mul_right hlt1
    have hi2 : idx₂ i < idx₁ i + 1 := Nat.lt_of_mul_lt_mul_right hlt2
    omega
  let F : (ι → ℤ) → ℂ := fun c => Φ (Ideal.Quotient.mk 𝔟 (x + ∑ i : ι, c i • (e i : R)))
  have hsum_in : ∑ c ∈ boxPi l Nin, F c = ((boxPi l Nin).card : ℂ) * avgΦ := by
    have hcard_in : (boxPi l Nin).card = Qgrid.card * m ^ Fintype.card ι := by
      rw [card_boxPi, Fintype.card_piFinset]
      simp only [card_range, Nin]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    have hcube : ∀ idx ∈ Qgrid, ∑ c ∈ cube idx, F c = ((m ^ Fintype.card ι : ℕ) : ℂ) * avgΦ := by
      intro idx _
      have hc := ideal_crt_cube_sum hm hcop hm𝔟 e x (fun i => l i + ((idx i * m : ℕ) : ℤ)) Φ
      dsimp only [avgΦ, F, cube] at hc ⊢
      rw [mul_div_assoc', eq_div_iff hcardH_ne]
      simpa [mul_comm] using hc
    calc ∑ c ∈ boxPi l Nin, F c
        = ∑ c ∈ Qgrid.biUnion cube, F c := by rw [hpart]
      _ = ∑ idx ∈ Qgrid, ∑ c ∈ cube idx, F c := sum_biUnion hdisj
      _ = ∑ _idx ∈ Qgrid, ((m ^ Fintype.card ι : ℕ) : ℂ) * avgΦ := sum_congr rfl hcube
      _ = ((Qgrid.card : ℂ) * ((m ^ Fintype.card ι : ℕ) : ℂ)) * avgΦ := by
            rw [sum_const, nsmul_eq_mul, mul_assoc]
      _ = ((boxPi l Nin).card : ℂ) * avgΦ := by rw [hcard_in, Nat.cast_mul]
  have hdiff_eq : (∑ c ∈ boxPi l N, F c) / ((boxPi l N).card : ℂ) - avgΦ =
      (∑ c ∈ boxPi l N \ boxPi l Nin, (F c - avgΦ)) / ((boxPi l N).card : ℂ) := by
    have hsplit : ∑ c ∈ boxPi l N, F c =
        (∑ c ∈ boxPi l Nin, F c) + ∑ c ∈ boxPi l N \ boxPi l Nin, F c :=
      (sum_sdiff hsub).symm.trans (add_comm _ _)
    have hcard_sdiff : ((boxPi l N \ boxPi l Nin).card : ℂ) + ((boxPi l Nin).card : ℂ) =
        ((boxPi l N).card : ℂ) := by
      exact_mod_cast (card_sdiff_add_card_eq_card hsub)
    rw [hsplit, hsum_in, sum_sub_distrib, sum_const, nsmul_eq_mul]
    field_simp [hcardB_ne]
    linear_combination avgΦ * hcard_sdiff
  have havg_bound : ‖avgΦ‖ ≤ M := by
    dsimp only [avgΦ]
    rw [norm_div, Complex.norm_natCast]
    calc ‖∑ r : R ⧸ 𝔟, Φ r‖ / (Fintype.card (R ⧸ 𝔟) : ℝ)
        ≤ (∑ r : R ⧸ 𝔟, ‖Φ r‖) / (Fintype.card (R ⧸ 𝔟) : ℝ) :=
            div_le_div_of_nonneg_right (norm_sum_le _ _) hcardH.le
      _ ≤ (∑ _r : R ⧸ 𝔟, M) / (Fintype.card (R ⧸ 𝔟) : ℝ) :=
            div_le_div_of_nonneg_right (sum_le_sum fun r _ => hΦ r) hcardH.le
      _ = M := by rw [sum_const, card_univ, nsmul_eq_mul]; field_simp [hcardH.ne']
  rw [hdiff_eq, norm_div, Complex.norm_natCast]
  have hnum : ‖∑ c ∈ boxPi l N \ boxPi l Nin, (F c - avgΦ)‖ ≤
      ((boxPi l N \ boxPi l Nin).card : ℝ) * (2 * M) := by
    calc ‖∑ c ∈ boxPi l N \ boxPi l Nin, (F c - avgΦ)‖
        ≤ ∑ c ∈ boxPi l N \ boxPi l Nin, ‖F c - avgΦ‖ := norm_sum_le _ _
      _ ≤ ∑ _c ∈ boxPi l N \ boxPi l Nin, (2 * M) := by
            refine sum_le_sum fun c _ => ?_
            exact (norm_sub_le _ _).trans
              (by linarith [hΦ (Ideal.Quotient.mk 𝔟 (x + ∑ i : ι, c i • (e i : R)))])
      _ = ((boxPi l N \ boxPi l Nin).card : ℝ) * (2 * M) := by rw [sum_const, nsmul_eq_mul]
  have hratio : ((boxPi l N \ boxPi l Nin).card : ℝ) / ((boxPi l N).card : ℝ) ≤
      ∑ i : ι, (m : ℝ) / (N i : ℝ) := by
    have hprod_le : (1 - ∑ i : ι, (m : ℝ) / (N i : ℝ)) ≤
        ∏ i : ι, (Nin i : ℝ) / (N i : ℝ) := by
      have hfac : ∀ i : ι, (1 : ℝ) - (m : ℝ) / (N i : ℝ) ≤ (Nin i : ℝ) / (N i : ℝ) := by
        intro i
        have hNi : (0 : ℝ) < (N i : ℝ) := Nat.cast_pos.mpr (hN i)
        have hrem : N i < Nin i + m := by
          have := Nat.lt_div_mul_add (a := N i) hm
          dsimp only [Nin, q]; linarith
        have hremR : (N i : ℝ) < (Nin i : ℝ) + (m : ℝ) := by exact_mod_cast hrem
        rw [sub_le_iff_le_add, ← add_div, one_le_div hNi]
        linarith
      by_cases hneg : 1 ≤ ∑ i : ι, (m : ℝ) / (N i : ℝ)
      · have hrhs : 0 ≤ ∏ i : ι, (Nin i : ℝ) / (N i : ℝ) :=
          prod_nonneg fun i _ => by positivity
        linarith
      · push Not at hneg
        have hlt1 : ∀ i : ι, (m : ℝ) / (N i : ℝ) < 1 := fun i =>
          lt_of_le_of_lt (single_le_sum (f := fun j => (m : ℝ) / (N j : ℝ))
            (fun j _ => by positivity) (mem_univ i)) hneg
        have hstep : ∏ i : ι, (1 - (m : ℝ) / (N i : ℝ)) ≤
            ∏ i : ι, (Nin i : ℝ) / (N i : ℝ) := by
          gcongr with i _
          · intro j _; linarith [hlt1 j]
          · exact hfac i
        have hbern : ∀ (s : Finset ι) (a : ι → ℝ),
            (∀ i ∈ s, 0 ≤ a i) → (∀ i ∈ s, a i ≤ 1) →
            1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
          intro s a
          induction s using Finset.induction_on with
          | empty => intro _ _; simp
          | @insert y s hy ih =>
            intro ha0 ha1
            rw [sum_insert hy, prod_insert hy]
            have hay0 : 0 ≤ a y := ha0 y (mem_insert_self _ _)
            have hay1 : a y ≤ 1 := ha1 y (mem_insert_self _ _)
            have hs0 : ∀ i ∈ s, 0 ≤ a i := fun i hi => ha0 i (mem_insert_of_mem hi)
            have hs1 : ∀ i ∈ s, a i ≤ 1 := fun i hi => ha1 i (mem_insert_of_mem hi)
            have hsum_nn : 0 ≤ ∑ i ∈ s, a i := sum_nonneg hs0
            have hih := ih hs0 hs1
            have hmul : (1 - a y) * (1 - ∑ i ∈ s, a i) ≤ (1 - a y) * ∏ i ∈ s, (1 - a i) :=
              mul_le_mul_of_nonneg_left hih (by linarith)
            nlinarith
        exact (hbern univ (fun i => (m : ℝ) / (N i : ℝ))
          (fun i _ => by positivity) (fun i _ => (hlt1 i).le)).trans hstep
    have hsdiff : ((boxPi l N \ boxPi l Nin).card : ℝ) =
        ((boxPi l N).card : ℝ) - ((boxPi l Nin).card : ℝ) := by
      have := card_sdiff_add_card_eq_card hsub
      have hcast : ((boxPi l N \ boxPi l Nin).card : ℝ) + ((boxPi l Nin).card : ℝ) =
          ((boxPi l N).card : ℝ) := by exact_mod_cast this
      linarith
    have hdiv_in : ((boxPi l Nin).card : ℝ) / ((boxPi l N).card : ℝ) =
        ∏ i : ι, (Nin i : ℝ) / (N i : ℝ) := by
      rw [card_boxPi, card_boxPi, Nat.cast_prod, Nat.cast_prod, ← prod_div_distrib]
    rw [hsdiff, sub_div, div_self hcardB_real.ne', hdiv_in]
    linarith
  calc ‖∑ c ∈ boxPi l N \ boxPi l Nin, (F c - avgΦ)‖ / ((boxPi l N).card : ℝ)
      ≤ (((boxPi l N \ boxPi l Nin).card : ℝ) * (2 * M)) / ((boxPi l N).card : ℝ) :=
          div_le_div_of_nonneg_right hnum hcardB_real.le
    _ = (((boxPi l N \ boxPi l Nin).card : ℝ) / ((boxPi l N).card : ℝ)) * (2 * M) := by ring
    _ ≤ (∑ i : ι, (m : ℝ) / (N i : ℝ)) * (2 * M) :=
          mul_le_mul_of_nonneg_right hratio (by linarith)
    _ = 2 * (∑ i : ι, (m : ℝ) / (N i : ℝ)) * M := by ring

end GoldbachCircleToolkit.AffineIdealLatticeCRT
