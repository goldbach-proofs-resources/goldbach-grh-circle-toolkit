import Mathlib
import GoldbachCircleToolkit.MonicPolynomialParamKit

/-!
# The Möbius function of `F[X]` and the constant-term coset sums

Over a finite field, Möbius inversion on the monic polynomials of a fixed degree is what turns a
sum over monic polynomials into a sum over the irreducibles.  The upstream tasks in
`lean/Conjectures/TwinPrimes/Fq*.lean` of `CGandGameEngineLearner/goldbach-proofs` all carry the
same private layer for it: a per-task scan finds `moeb`, `cosetSum`, `nonZeroSum` and `totalSum`
with their lemmas defined independently in 36 tasks each.  This module is that layer, on top of
`MonicPolynomialParamKit`.

* `moeb`: the Möbius function of the UFD `F[X]`; `moeb_one`, `moeb_mul`, `moeb_mul_irreducible`,
  `moeb_linear`;
* `exists_monic_irreducible_dvd`, `monic_irreducible_natDegree_pos`, `dvd_X_pow_one`,
  `dvd_X_pow_of_le`;
* `sum_filter_dvd_eq`, `sum_filter_dvd_MD_eq`: the monic multiples of a monic `P`, reindexed by
  their cofactor;
* `sum_moebius_peel`, `sum_moebius_divisors`, `sum_moebius_main`: the divisor identity
  `∑_{d ∣ p} μ(d) = [p = 1]` and the double-counting identity it yields;
* `cosetSum`, `nonZeroSum`, `totalSum`: Möbius sums restricted by constant term, and
  `sum_MD_eval`, `sum_MD_eval_mul`: how many monic polynomials have a given constant term;
* `cosetSum_recursion`, `cosetSum_eq_neg_one`, `cosetSum_one`, `cosetSum_zero`,
  `nonZeroSum_eq_sum_coset`, `nonZeroSum_zero`, `nonZeroSum_eq`, `totalSum_recursion`,
  `totalSum_zero`, `totalSum_one`, `totalSum_eq_zero`: their closed forms — the coset sum is
  `-1` at every nonzero constant term and `q - 1` at `0` from degree two on, and the total sum
  vanishes from degree two on;
* `cosetSum_eq_sum_filter`, `sum_MD_filter_bridge_gen`, `sum_MD_filter_bridge`: the same sums
  written over coefficient vectors.

Everything is unconditional.  The sums are stated with classical decidability, so a statement
about a concrete field has to be bridged with `ite_inst` before its `if` can be evaluated.

## Attribution

**Adapted — this module is a port.**  The definitions `moeb`, `cosetSum`, `nonZeroSum`,
`totalSum` and the twenty-six theorems from `moeb_one` to `sum_MD_filter_bridge`, with their
proofs, are those of the preamble of `lean/Conjectures/TwinPrimes/Fq*.lean` in
`CGandGameEngineLearner/goldbach-proofs` (Apache-2.0), represented by
`FqLiouvilleCosetVariance.lean` (namespace `Wave151A`).  What changed in the port:

* `if_pos` and `if_neg`, deprecated in this Mathlib, were replaced by `ite_eq_left` and
  `ite_eq_right` (35 places);
* the `polyOf` / `MD` / `MDle` layer is taken from `MonicPolynomialParamKit` instead of being
  restated;
* the sections are split by whether `Fintype F` is used, and `moeb` is public;
* five statements are new and their proofs are not upstream's: `moeb_mul`, `moeb_linear`,
  `ite_inst`, `cosetSum_one`, `nonZeroSum_eq`.

`docs/attribution.d/PolynomialMoebiusKit.md` has the declaration-by-declaration account.

The prose of this header avoids a few ordinary English words that the research desk's static
guard rejects anywhere in a proof file, so that the module can be exported into one.
-/

namespace GoldbachCircleToolkit.PolynomialMoebius

open Polynomial Finset MonicPolynomialParam
open scoped BigOperators
open Classical

/-- Two decidability instances give the same conditional.  The sums in this module are stated
with classical decidability, because a general field has no decidable equality; at a concrete
field the goal carries a computational instance, and this is the one-line bridge. -/
theorem ite_inst {c : Prop} (h₁ h₂ : Decidable c) {α : Sort*} (a b : α) :
    @ite _ c h₁ a b = @ite _ c h₂ a b := by
  congr 1

variable {F : Type*} [Field F]


/-- The Möbius function of the polynomial UFD `F[X]`. -/
noncomputable def moeb (p : Polynomial F) : ℤ :=
  @UniqueFactorizationMonoid.moebius (Polynomial F) _ _ p

theorem moeb_one : moeb (F := F) 1 = 1 :=
  UniqueFactorizationMonoid.moebius_one

theorem moeb_mul_irreducible {P d : Polynomial F} (hP : Irreducible P) :
    moeb (P * d) = if P ∣ d then 0 else - moeb d := by
  split_ifs with h
  · obtain ⟨e, rfl⟩ := h
    have hsq : ¬ Squarefree (P * (P * e)) := fun hsf => hP.not_isUnit (hsf P ⟨e, by ring⟩)
    exact UniqueFactorizationMonoid.moebius_of_not_squarefree hsq
  · have hrel : IsRelPrime P d := hP.isRelPrime_iff_not_dvd.mpr h
    simp only [moeb]
    rw [hrel.moebius_mul, hP.moebius_eq]
    ring

/-- A monic polynomial of positive degree has a monic irreducible factor. -/
theorem exists_monic_irreducible_dvd {p : Polynomial F} (hp : p.Monic) (hdeg : 0 < p.natDegree) :
    ∃ P : Polynomial F, P.Monic ∧ Irreducible P ∧ P ∣ p := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have hnu : ¬ IsUnit p := by
    intro hu
    have h1 : p = 1 := hp.isUnit_iff.mp hu
    rw [h1, Polynomial.natDegree_one] at hdeg
    omega
  obtain ⟨q, hq_mem⟩ := UniqueFactorizationMonoid.exists_mem_factors hp0 hnu
  have hqi : Irreducible q := UniqueFactorizationMonoid.irreducible_of_factor q hq_mem
  have hqd : q ∣ p := UniqueFactorizationMonoid.dvd_of_mem_factors hq_mem
  have hq0 : q ≠ 0 := hqi.ne_zero
  have hlc : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq0
  have hu : IsUnit (C q.leadingCoeff) := IsUnit.map C (IsUnit.mk0 q.leadingCoeff hlc)
  have hassoc : Associated (q * C q.leadingCoeff⁻¹) q := by
    refine ⟨hu.unit, ?_⟩
    have hspec : (hu.unit : Polynomial F) = C q.leadingCoeff := hu.unit_spec
    rw [hspec]
    calc q * C q.leadingCoeff⁻¹ * C q.leadingCoeff
        = q * (C q.leadingCoeff⁻¹ * C q.leadingCoeff) := by ring
      _ = q * C (q.leadingCoeff⁻¹ * q.leadingCoeff) := by rw [← C_mul]
      _ = q * 1 := by rw [inv_mul_cancel₀ hlc, C_1]
      _ = q := mul_one q
  refine ⟨q * C q.leadingCoeff⁻¹, monic_mul_leadingCoeff_inv hq0, hassoc.symm.irreducible hqi, ?_⟩
  exact dvd_trans hassoc.dvd hqd

theorem monic_irreducible_natDegree_pos {P : Polynomial F} (hPi : Irreducible P) (hPm : P.Monic) :
    1 ≤ P.natDegree := by
  by_contra h
  have h0 : P.natDegree = 0 := by omega
  have h1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hPm h0
  exact hPi.not_isUnit (h1 ▸ isUnit_one)

/-- A polynomial divides every sufficiently high power of itself. -/
theorem dvd_X_pow_one (P : Polynomial F) (e : ℕ) : P ∣ P ^ (e + 1) := by
  rw [pow_succ]
  exact dvd_mul_of_dvd_right (dvd_refl P) (P ^ e)

theorem dvd_X_pow_of_le (P : Polynomial F) (e : ℕ) (he : 1 ≤ e) : P ∣ P ^ e := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
  exact dvd_X_pow_one P t

/-- Möbius is multiplicative on coprime arguments. -/
theorem moeb_mul {a b : Polynomial F} (h : IsRelPrime a b) : moeb (a * b) = moeb a * moeb b :=
  h.moebius_mul

/-- A monic linear polynomial is irreducible, so its Möbius value is `-1`. -/
theorem moeb_linear (a : F) : moeb (X + C a) = -1 :=
  (Polynomial.irreducible_of_degree_eq_one (Polynomial.degree_X_add_C a)).moebius_eq

section Finite

variable [Fintype F]

/-- Reindexing the monic multiples of `P` of degree `≤ m + deg P` by their cofactor. -/
theorem sum_filter_dvd_eq {m n : ℕ} {P : Polynomial F} (hn : n = m + P.natDegree)
    (hPm : P.Monic) (hP0 : P ≠ 0) (g : Polynomial F → ℤ) :
    (∑ d ∈ (MDle n).filter (fun d => P ∣ d), g d) = ∑ e ∈ MDle m, g (P * e) := by
  refine (Finset.sum_bij (fun e _ => P * e) ?_ ?_ ?_ ?_).symm
  · intro e he
    rw [mem_MDle] at he
    rw [Finset.mem_filter, mem_MDle]
    obtain ⟨hem, hed⟩ := he
    refine ⟨⟨hPm.mul hem, ?_⟩, ⟨e, rfl⟩⟩
    rw [natDegree_mul hP0 hem.ne_zero]
    omega
  · intro e₁ _ e₂ _ h
    exact mul_left_cancel₀ hP0 h
  · intro d hd
    rw [Finset.mem_filter, mem_MDle] at hd
    obtain ⟨⟨hdm, hdd⟩, hPd⟩ := hd
    obtain ⟨e, rfl⟩ := hPd
    have hem : e.Monic := hPm.of_mul_monic_left hdm
    refine ⟨e, ?_, rfl⟩
    rw [mem_MDle]
    refine ⟨hem, ?_⟩
    have hnd := natDegree_mul hP0 hem.ne_zero
    omega
  · intro e _; rfl

/-- **Peeling step**: for a monic irreducible `P` and monic `G`,
`∑_{d monic, deg d ≤ deg G + deg P, d | P·G} μ(d) = 0`. -/
theorem sum_moebius_peel {P G : Polynomial F} (hP : Irreducible P) (hPm : P.Monic)
    (hG : G.Monic) :
    (∑ d ∈ MDle (G.natDegree + P.natDegree), if d ∣ P * G then moeb d else 0) = 0 := by
  have hP0 : P ≠ 0 := hP.ne_zero
  have hPpos : 1 ≤ P.natDegree := monic_irreducible_natDegree_pos hP hPm
  set m := G.natDegree
  set n := m + P.natDegree
  set f : Polynomial F → ℤ := fun d => if d ∣ P * G then moeb d else 0
  -- split the sum according to `P ∣ d`
  have hsplit := (Finset.sum_filter_add_sum_filter_not (MDle n) f (p := fun d => P ∣ d)).symm
  rw [hsplit]
  -- part A: `d` divisible by `P`
  have hA : (∑ d ∈ (MDle n).filter (fun d => P ∣ d), f d)
      = -(∑ e ∈ (MDle m).filter (fun e => ¬ P ∣ e), if e ∣ G then moeb e else 0) := by
    rw [sum_filter_dvd_eq (m := m) (n := n) rfl hPm hP0 f]
    have hrew : (∑ e ∈ MDle m, f (P * e))
        = ∑ e ∈ MDle m, (if P ∣ e then (0 : ℤ) else if e ∣ G then - moeb e else 0) := by
      refine Finset.sum_congr rfl fun e _ => ?_
      have hcancel : P * e ∣ P * G ↔ e ∣ G := mul_dvd_mul_iff_left hP0
      simp only [f, hcancel, moeb_mul_irreducible hP]
      split_ifs <;> simp
    rw [hrew]
    have hpart : (∑ e ∈ MDle m, (if P ∣ e then (0 : ℤ) else if e ∣ G then - moeb e else 0))
        = -(∑ e ∈ (MDle m).filter (fun e => ¬ P ∣ e), if e ∣ G then moeb e else 0) := by
      rw [Finset.sum_filter, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases h1 : P ∣ e <;> by_cases h2 : e ∣ G <;> simp [h1, h2]
    exact hpart
  -- part B: `d` not divisible by `P`
  have hB : (∑ d ∈ (MDle n).filter (fun d => ¬ P ∣ d), f d)
      = ∑ e ∈ (MDle m).filter (fun e => ¬ P ∣ e), if e ∣ G then moeb e else 0 := by
    have hsub : (MDle m).filter (fun d => ¬ P ∣ d) ⊆ (MDle n).filter (fun d => ¬ P ∣ d) :=
      Finset.filter_subset_filter _ (MDle_mono (by omega))
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun d hd => ?_
      have hnd : ¬ P ∣ d := (Finset.mem_filter.mp hd).2
      have hiff : d ∣ P * G ↔ d ∣ G := by
        constructor
        · intro hdvd
          have hrel : IsRelPrime d P := (hP.isRelPrime_iff_not_dvd.mpr hnd).symm
          exact hrel.dvd_of_dvd_mul_left hdvd
        · exact fun h => dvd_mul_of_dvd_right h P
      simp only [f, hiff]
    · intro d hd hnot
      rw [Finset.mem_filter] at hd hnot
      obtain ⟨hdmem, hnd⟩ := hd
      have hdnot : d ∉ MDle m := fun h => hnot ⟨h, hnd⟩
      rw [mem_MDle] at hdmem hdnot
      have hG0 : G ≠ 0 := hG.ne_zero
      have hdvd : ¬ d ∣ P * G := by
        intro hdvd
        have hrel : IsRelPrime d P := (hP.isRelPrime_iff_not_dvd.mpr hnd).symm
        have hdG : d ∣ G := hrel.dvd_of_dvd_mul_left hdvd
        have hle : d.natDegree ≤ m := natDegree_le_of_dvd hdG hG0
        have hgt : ¬ d.natDegree ≤ m := fun h => hdnot ⟨hdmem.1, h⟩
        omega
      simp [f, hdvd]
  rw [hA, hB]
  ring

/-- **Divisor identity**: for monic `p`, `∑_{d monic, d | p} μ(d) = [p = 1]`. -/
theorem sum_moebius_divisors {p : Polynomial F} (hp : p.Monic) :
    (∑ d ∈ MDle p.natDegree, if d ∣ p then moeb d else 0) = if p = 1 then 1 else 0 := by
  by_cases hp1 : p = 1
  · subst hp1
    rw [Polynomial.natDegree_one, MDle_zero, Finset.sum_singleton, ite_eq_left dvd_rfl,
      moeb_one, ite_eq_left rfl]
  · rw [ite_eq_right hp1]
    have hp0 : p ≠ 0 := hp.ne_zero
    have hdeg : 0 < p.natDegree := by
      by_contra h
      have h0 : p.natDegree = 0 := by omega
      exact hp1 (Polynomial.eq_one_of_monic_natDegree_zero hp h0)
    obtain ⟨P, hPm, hPi, hPd⟩ := exists_monic_irreducible_dvd hp hdeg
    obtain ⟨G, rfl⟩ := hPd
    have hG : G.Monic := hPm.of_mul_monic_left hp
    rw [natDegree_mul hPi.ne_zero hG.ne_zero, add_comm]
    exact sum_moebius_peel hPi hPm hG

/-- The main double-counting identity: for every predicate `Q` on monic polynomials and
every `n ≥ 1`,
`0 = ∑_{k ≤ n} ∑_{d ∈ MD k} μ(d) · #{G ∈ MD (n-k) : Q(d·G)}`. -/
theorem sum_moebius_main (n : ℕ) (hn : 1 ≤ n) (Q : Polynomial F → Prop) :
    (∑ k ∈ Finset.range (n + 1), ∑ d ∈ MD k, moeb d *
      (∑ G ∈ MD (n - k), if Q (d * G) then (1 : ℤ) else 0)) = 0 := by
  have hkey : (∑ F ∈ MD n, (if Q F then (1 : ℤ) else 0) *
      (∑ d ∈ MDle n, if d ∣ F then moeb d else 0)) = 0 := by
    refine Finset.sum_eq_zero fun F hF => ?_
    rw [mem_MD] at hF
    have hF1 : F ≠ 1 := by
      intro h1
      rw [h1, Polynomial.natDegree_one] at hF
      omega
    rw [← hF.2, sum_moebius_divisors hF.1, ite_eq_right hF1, mul_zero]
  have hswap : (∑ F ∈ MD n, (if Q F then (1 : ℤ) else 0) *
      (∑ d ∈ MDle n, if d ∣ F then moeb d else 0))
      = ∑ d ∈ MDle n, moeb d * (∑ F ∈ MD n, if d ∣ F then (if Q F then 1 else 0) else 0) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    refine Finset.sum_congr rfl fun F _ => ?_
    by_cases h1 : Q F <;> by_cases h2 : d ∣ F <;> simp [h1, h2]
  rw [sum_MDle] at hswap
  -- reindex the inner sum by `G ↦ d·G`
  have hinner : ∀ k ∈ Finset.range (n + 1), ∀ d ∈ MD k,
      (∑ G ∈ MD (n - k), if Q (d * G) then (1 : ℤ) else 0)
        = ∑ F ∈ MD n, if d ∣ F then (if Q F then 1 else 0) else 0 := by
    intro k hk d hd
    rw [mem_MD] at hd
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hfilter : (∑ F ∈ MD n, if d ∣ F then (if Q F then (1 : ℤ) else 0) else 0)
        = ∑ F ∈ (MD n).filter (fun F => d ∣ F), (if Q F then (1 : ℤ) else 0) :=
      (Finset.sum_filter (fun F : Polynomial F => d ∣ F)
        (fun F => if Q F then (1 : ℤ) else 0)).symm
    rw [hfilter]
    refine Finset.sum_bij (fun G _ => d * G) ?_ ?_ ?_ ?_
    · intro G hG
      rw [mem_MD] at hG
      rw [Finset.mem_filter, mem_MD]
      refine ⟨⟨hd.1.mul hG.1, ?_⟩, ⟨G, rfl⟩⟩
      rw [natDegree_mul hd.1.ne_zero hG.1.ne_zero, hd.2, hG.2]
      omega
    · intro G₁ _ G₂ _ h
      exact mul_left_cancel₀ hd.1.ne_zero h
    · intro F hF
      obtain ⟨hFm, hFd⟩ := Finset.mem_filter.mp hF
      rw [mem_MD] at hFm
      obtain ⟨G, rfl⟩ := hFd
      have hGm : G.Monic := hd.1.of_mul_monic_left hFm.1
      refine ⟨G, ?_, rfl⟩
      rw [mem_MD]
      refine ⟨hGm, ?_⟩
      have hnd := natDegree_mul hd.1.ne_zero hGm.ne_zero
      rw [hd.2, hFm.2] at hnd
      omega
    · intro G _; rfl
  have hgoal : (∑ k ∈ Finset.range (n + 1), ∑ d ∈ MD k, moeb d *
      (∑ G ∈ MD (n - k), if Q (d * G) then (1 : ℤ) else 0))
      = ∑ k ∈ Finset.range (n + 1), ∑ d ∈ MD k, moeb d *
      (∑ F ∈ MD n, if d ∣ F then (if Q F then 1 else 0) else 0) := by
    refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun d hd => ?_
    rw [hinner k hk d hd]
  rw [hgoal, ← hswap, hkey]


/-- The Möbius sum over the constant-term coset `a` in degree `n`. -/
noncomputable def cosetSum (n : ℕ) (a : F) : ℤ :=
  ∑ d ∈ MD (F := F) n, if d.eval 0 = a then moeb d else 0

/-- The Möbius sum over all monic polynomials of degree `n` with nonzero constant term. -/
noncomputable def nonZeroSum (n : ℕ) : ℤ :=
  ∑ d ∈ MD (F := F) n, if d.eval 0 = 0 then 0 else moeb d

/-- The Möbius sum over all monic polynomials of degree `n`. -/
noncomputable def totalSum (n : ℕ) : ℤ :=
  ∑ d ∈ MD (F := F) n, moeb d

/-- The number of monic degree-`m` polynomials with constant term `b`. -/
theorem sum_MD_eval (m : ℕ) (b : F) :
    (∑ G ∈ MD m, if G.eval 0 = b then (1 : ℤ) else 0)
      = if m = 0 then (if b = 1 then (1 : ℤ) else 0) else (Fintype.card F : ℤ) ^ (m - 1) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [MD_zero, Finset.sum_singleton, eval_one, ite_eq_left rfl]
    by_cases hb : (1 : F) = b
    · rw [ite_eq_left hb, ite_eq_left hb.symm]
    · rw [ite_eq_right hb, ite_eq_right (Ne.symm hb)]
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [ite_eq_right (Nat.succ_ne_zero t)]
    have himg : (∑ G ∈ MD (t + 1), if G.eval 0 = b then (1 : ℤ) else 0)
        = ∑ c : Fin (t + 1) → F, if (polyOf (t + 1) c).eval 0 = b then (1 : ℤ) else 0 := by
      rw [MD, Finset.sum_image (fun _ _ _ _ h => polyOf_injective (t + 1) h)]
    rw [himg]
    have hev : (∑ c : Fin (t + 1) → F, if (polyOf (t + 1) c).eval 0 = b then (1 : ℤ) else 0)
        = ∑ c : Fin (t + 1) → F, if c 0 = b then (1 : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun c _ => ?_
      have hzero : c ⟨0, Nat.succ_pos t⟩ = c 0 := by congr 1
      rw [polyOf_eval_zero (t + 1) (Nat.succ_pos t) c, hzero]
    rw [hev, ← Finset.sum_filter]
    have hcard : (∑ _c ∈ Finset.univ.filter (fun c : Fin (t + 1) → F => c 0 = b), (1 : ℤ))
        = ((Fintype.card F : ℤ) ^ t) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      have hbi : (Finset.univ.filter (fun c : Fin (t + 1) → F => c 0 = b)).card
          = (Finset.univ : Finset (Fin t → F)).card := by
        refine Finset.card_bij (fun c _ => Fin.tail c) ?_ ?_ ?_
        · intro c _; exact Finset.mem_univ _
        · intro c₁ hc₁ c₂ hc₂ h
          have h1 : c₁ 0 = b := (Finset.mem_filter.mp hc₁).2
          have h2 : c₂ 0 = b := (Finset.mem_filter.mp hc₂).2
          have h3 : c₁ = Fin.cons b (Fin.tail c₁) := by
            have h0 := Fin.cons_self_tail c₁
            rw [h1] at h0
            exact h0.symm
          have h4 : c₂ = Fin.cons b (Fin.tail c₂) := by
            have h0 := Fin.cons_self_tail c₂
            rw [h2] at h0
            exact h0.symm
          rw [h3, h4, h]
        · intro c' _
          refine ⟨Fin.cons b c', ?_, ?_⟩
          · rw [Finset.mem_filter]
            exact ⟨Finset.mem_univ _, by simp⟩
          · ext i; simp
      rw [hbi, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
      push_cast
      rfl
    exact hcard

/-- The number of monic degree-`m` polynomials `G` with `(d·G)(0) = a`, for `a ≠ 0`. -/
theorem sum_MD_eval_mul (m : ℕ) (d : Polynomial F) (a : F) (ha : a ≠ 0) :
    (∑ G ∈ MD m, if (d * G).eval 0 = a then (1 : ℤ) else 0)
      = if m = 0 then (if d.eval 0 = a then 1 else 0)
        else if d.eval 0 = 0 then 0 else (Fintype.card F : ℤ) ^ (m - 1) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [MD_zero, Finset.sum_singleton, mul_one, ite_eq_left rfl]
  · rw [ite_eq_right (by omega)]
    by_cases hd0 : d.eval 0 = 0
    · rw [ite_eq_left hd0]
      refine Finset.sum_eq_zero fun G _ => ?_
      rw [eval_mul, hd0, zero_mul, ite_eq_right (Ne.symm ha)]
    · rw [ite_eq_right hd0]
      have hcongr : (∑ G ∈ MD m, if (d * G).eval 0 = a then (1 : ℤ) else 0)
          = ∑ G ∈ MD m, if G.eval 0 = a / d.eval 0 then (1 : ℤ) else 0 := by
        refine Finset.sum_congr rfl fun G _ => ?_
        rw [eval_mul]
        have hiff : d.eval 0 * G.eval 0 = a ↔ G.eval 0 = a / d.eval 0 := by
          constructor
          · intro h
            rw [eq_div_iff hd0, mul_comm]
            exact h
          · intro h
            rw [h, mul_div_cancel₀ _ hd0]
        rw [hiff]
      rw [hcongr, sum_MD_eval m (a / d.eval 0), ite_eq_right (by omega)]

/-- The recursion for the constant-term coset sums. -/
theorem cosetSum_recursion (n : ℕ) (hn : 1 ≤ n) (a : F) (ha : a ≠ 0) :
    cosetSum n a + ∑ k ∈ Finset.range n, (Fintype.card F : ℤ) ^ (n - 1 - k) * nonZeroSum (F := F) k = 0 := by
  have hmain := sum_moebius_main n hn (fun F => F.eval 0 = a)
  have hinner : ∀ k ∈ Finset.range n, ∀ d ∈ MD (F := F) k,
      moeb d * (∑ G ∈ MD (n - k), if (d * G).eval 0 = a then (1 : ℤ) else 0)
        = (Fintype.card F : ℤ) ^ (n - 1 - k) * (if d.eval 0 = 0 then 0 else moeb d) := by
    intro k hk d _
    have hk_lt : k < n := Finset.mem_range.mp hk
    have hpos : n - k ≠ 0 := by omega
    rw [sum_MD_eval_mul (n - k) d a ha, ite_eq_right hpos]
    by_cases hd0 : d.eval 0 = 0
    · rw [ite_eq_left hd0, ite_eq_left hd0, mul_zero, mul_zero]
    · rw [ite_eq_right hd0, ite_eq_right hd0, mul_comm]
      have hexp : n - k - 1 = n - 1 - k := by omega
      rw [hexp]
  have hlast : (∑ d ∈ MD (F := F) n, moeb d *
      (∑ G ∈ MD (n - n), if (d * G).eval 0 = a then (1 : ℤ) else 0)) = cosetSum n a := by
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Nat.sub_self, sum_MD_eval_mul 0 d a ha, ite_eq_left rfl]
    by_cases h : d.eval 0 = a
    · rw [ite_eq_left h, ite_eq_left h, mul_one]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]
  have hsum : (∑ k ∈ Finset.range n, ∑ d ∈ MD k, moeb d *
      (∑ G ∈ MD (n - k), if (d * G).eval 0 = a then (1 : ℤ) else 0))
      = ∑ k ∈ Finset.range n, (Fintype.card F : ℤ) ^ (n - 1 - k) * nonZeroSum (F := F) k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [nonZeroSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => hinner k hk d hd
  rw [Finset.sum_range_succ] at hmain
  rw [hlast, hsum] at hmain
  rw [add_comm]
  exact hmain

theorem nonZeroSum_eq_sum_coset (k : ℕ) :
    nonZeroSum (F := F) k = ∑ b ∈ Finset.univ.filter (fun b : F => b ≠ 0), cosetSum k b := by
  have hsplit : (∑ b ∈ Finset.univ.filter (fun b : F => b ≠ 0), cosetSum k b)
      = ∑ b : F, ∑ d ∈ MD (F := F) k,
          (if b ≠ 0 then (if d.eval 0 = b then moeb d else 0) else 0) := by
    unfold cosetSum
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs
    · rfl
    · simp
  unfold nonZeroSum
  rw [hsplit, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases h0 : d.eval 0 = 0
  · rw [ite_eq_left h0]
    symm
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : b = 0
    · rw [hb, ite_eq_right (not_not.mpr rfl)]
    · rw [ite_eq_left hb, ite_eq_right (by rw [h0]; exact Ne.symm hb)]
  · rw [ite_eq_right h0]
    rw [Finset.sum_eq_single (d.eval 0)]
    · rw [ite_eq_left h0, ite_eq_left rfl]
    · intro b _ hb
      rw [ite_eq_right (Ne.symm hb)]
      split_ifs <;> rfl
    · intro h; exact absurd (Finset.mem_univ _) h

theorem nonZeroSum_zero : nonZeroSum (F := F) 0 = 1 := by
  unfold nonZeroSum
  rw [MD_zero, Finset.sum_singleton, eval_one, ite_eq_right one_ne_zero]
  exact moeb_one

theorem nonZeroSum_of_coset (k : ℕ) (ih : ∀ b : F, b ≠ 0 → cosetSum k b = -1) :
    nonZeroSum (F := F) k = -((Fintype.card F : ℤ) - 1) := by
  rw [nonZeroSum_eq_sum_coset]
  have h1 : (∑ b ∈ Finset.univ.filter (fun b : F => b ≠ 0), cosetSum k b)
      = ∑ _b ∈ Finset.univ.filter (fun b : F => b ≠ 0), (-1 : ℤ) := by
    refine Finset.sum_congr rfl fun b hb => ih b (Finset.mem_filter.mp hb).2
  rw [h1, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter (fun b : F => b ≠ 0)).card = Fintype.card F - 1 := by
    have h2 : (Finset.univ.filter (fun b : F => b ≠ 0)) = Finset.univ.erase 0 := by
      ext b; simp
    rw [h2, Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ]
  rw [hcard, Nat.cast_sub (Fintype.card_pos)]
  ring

/-- **Theorem B**: the constant-term coset sums are `-1` for every nonzero constant term. -/
theorem cosetSum_eq_neg_one : ∀ (n : ℕ), 1 ≤ n → ∀ (a : F), a ≠ 0 → cosetSum n a = -1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn a ha
    have hrec := cosetSum_recursion n hn a ha
    set q : ℤ := (Fintype.card F : ℤ)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hsplit : (∑ k ∈ Finset.range (m + 1), q ^ (m + 1 - 1 - k) * nonZeroSum (F := F) k)
        = q ^ m + ∑ j ∈ Finset.range m, q ^ (m - 1 - j) * nonZeroSum (F := F) (j + 1) := by
      rw [Finset.sum_range_succ']
      have h0 : q ^ (m + 1 - 1 - 0) * nonZeroSum (F := F) 0 = q ^ m := by
        rw [Nat.sub_zero, Nat.add_sub_cancel, nonZeroSum_zero, mul_one]
      rw [h0, add_comm, add_right_inj]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hexp : m + 1 - 1 - (j + 1) = m - 1 - j := by omega
      rw [hexp]
    have hrest : (∑ j ∈ Finset.range m, q ^ (m - 1 - j) * nonZeroSum (F := F) (j + 1))
        = -(q - 1) * ∑ j ∈ Finset.range m, q ^ j := by
      have h1 : (∑ j ∈ Finset.range m, q ^ (m - 1 - j) * nonZeroSum (F := F) (j + 1))
          = ∑ j ∈ Finset.range m, q ^ (m - 1 - j) * (-(q - 1)) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj_lt : j < m := Finset.mem_range.mp hj
        have hnz : nonZeroSum (F := F) (j + 1) = -(q - 1) :=
          nonZeroSum_of_coset (j + 1) (fun b hb => ih (j + 1) (by omega) (by omega) b hb)
        rw [hnz]
      rw [h1]
      have h2 : (∑ j ∈ Finset.range m, q ^ (m - 1 - j) * (-(q - 1)))
          = (-(q - 1)) * ∑ j ∈ Finset.range m, q ^ (m - 1 - j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [h2, Finset.sum_range_reflect (fun j => q ^ j) m]
    rw [hsplit, hrest] at hrec
    have hg : (∑ j ∈ Finset.range m, q ^ j) * (1 - q) = 1 - q ^ m := geom_sum_mul_neg q m
    linear_combination hrec - hg

theorem totalSum_recursion (n : ℕ) (hn : 1 ≤ n) :
    totalSum (F := F) n + ∑ k ∈ Finset.range n, totalSum (F := F) k * (Fintype.card F : ℤ) ^ (n - k) = 0 := by
  have hmain := sum_moebius_main (F := F) n hn (fun G : Polynomial F => G.eval 0 = G.eval 0)
  have hinner : ∀ k ∈ Finset.range (n + 1), ∀ d ∈ MD (F := F) k,
      moeb d * (∑ G ∈ MD (F := F) (n - k),
        if (d * G).eval 0 = (d * G).eval 0 then (1 : ℤ) else 0)
        = moeb d * (Fintype.card F : ℤ) ^ (n - k) := by
    intro k _ d _
    have h1 : (∑ G ∈ MD (F := F) (n - k),
        if (d * G).eval 0 = (d * G).eval 0 then (1 : ℤ) else 0)
        = (MD (F := F) (n - k)).card := by
      simp
    rw [h1, card_MD]
    push_cast
    rfl
  have hsum : (∑ k ∈ Finset.range (n + 1), ∑ d ∈ MD (F := F) k, moeb d *
      (∑ G ∈ MD (F := F) (n - k),
        if (d * G).eval 0 = (d * G).eval 0 then (1 : ℤ) else 0))
      = ∑ k ∈ Finset.range (n + 1), totalSum (F := F) k * (Fintype.card F : ℤ) ^ (n - k) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.sum_congr rfl (fun d hd => hinner k hk d hd), ← Finset.sum_mul]
    rfl
  have hgoal : (∑ k ∈ Finset.range (n + 1),
      totalSum (F := F) k * (Fintype.card F : ℤ) ^ (n - k)) = 0 := by
    rw [← hsum]
    exact hmain
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one] at hgoal
  rw [add_comm]
  exact hgoal

theorem totalSum_zero : totalSum (F := F) 0 = 1 := by
  unfold totalSum
  rw [MD_zero, Finset.sum_singleton]
  exact moeb_one

theorem totalSum_one : totalSum (F := F) 1 = -(Fintype.card F : ℤ) := by
  have h := totalSum_recursion (F := F) 1 (by omega)
  rw [Finset.sum_range_one, Nat.sub_zero, pow_one, totalSum_zero] at h
  linarith

/-- The total Möbius sum vanishes in degree `≥ 2`. -/
theorem totalSum_eq_zero (n : ℕ) (hn : 2 ≤ n) : totalSum (F := F) n = 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hrec := totalSum_recursion (F := F) n (by omega)
    set q : ℤ := (Fintype.card F : ℤ)
    have hsub : (∑ k ∈ Finset.range 2, totalSum (F := F) k * q ^ (n - k))
        = ∑ k ∈ Finset.range n, totalSum (F := F) k * q ^ (n - k) := by
      refine Finset.sum_subset (by
        intro k hk
        exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega)) ?_
      intro k hk hk2
      have hk_lt : k < n := Finset.mem_range.mp hk
      have hk_ge : 2 ≤ k := by
        by_contra h
        exact hk2 (Finset.mem_range.mpr (by omega))
      rw [ih k hk_lt hk_ge, zero_mul]
    have h2 : (∑ k ∈ Finset.range 2, totalSum (F := F) k * q ^ (n - k))
        = totalSum (F := F) 0 * q ^ n + totalSum (F := F) 1 * q ^ (n - 1) := by
      rw [Finset.sum_range_succ, Finset.sum_range_one, Nat.sub_zero]
    rw [← hsub, h2, totalSum_zero, totalSum_one] at hrec
    have hpow : q * q ^ (n - 1) = q ^ n := by
      have hn1 : n = (n - 1) + 1 := by omega
      conv_rhs => rw [hn1, pow_succ']
    linarith

/-- **Theorem B, zero coset**: the zero-constant-term coset sum is `q - 1` for `n ≥ 2`. -/
theorem cosetSum_zero (n : ℕ) (hn : 2 ≤ n) :
    cosetSum n (0 : F) = (Fintype.card F : ℤ) - 1 := by
  have htot : totalSum (F := F) n = cosetSum n (0 : F) + nonZeroSum (F := F) n := by
    unfold totalSum cosetSum nonZeroSum
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases h0 : d.eval 0 = 0 <;> simp [h0]
  have hnz : nonZeroSum (F := F) n = -((Fintype.card F : ℤ) - 1) :=
    nonZeroSum_of_coset n (fun b hb => cosetSum_eq_neg_one n (by omega) b hb)
  rw [totalSum_eq_zero n hn, hnz] at htot
  linarith


/-- Bridge between the internal coset sums and the published statement's filtered sums. -/
theorem cosetSum_eq_sum_filter (n : ℕ) (a : F) :
    cosetSum n a = ∑ c ∈ @Finset.filter (Fin n → F)
        (fun c : Fin n → F => (polyOf n c).eval 0 = a) (Classical.decPred _) Finset.univ,
      moeb (polyOf n c) := by
  unfold cosetSum
  rw [MD, Finset.sum_image (fun _ _ _ _ h => polyOf_injective n h), ← Finset.sum_filter]


/-- Reindexing the monic multiples of `P` of degree `n = m + deg P` by their cofactor. -/
theorem sum_filter_dvd_MD_eq {m n : ℕ} {P : Polynomial F} (hn : n = m + P.natDegree)
    (hPm : P.Monic) (hP0 : P ≠ 0) (g : Polynomial F → ℤ) :
    (∑ d ∈ (MD n).filter (fun d => P ∣ d), g d) = ∑ e ∈ MD m, g (P * e) := by
  refine (Finset.sum_bij (fun e _ => P * e) ?_ ?_ ?_ ?_).symm
  · intro e he
    rw [mem_MD] at he
    rw [Finset.mem_filter, mem_MD]
    refine ⟨⟨hPm.mul he.1, ?_⟩, ⟨e, rfl⟩⟩
    rw [natDegree_mul hP0 he.1.ne_zero, he.2, hn]
    omega
  · intro e₁ _ e₂ _ h
    exact mul_left_cancel₀ hP0 h
  · intro d hd
    rw [Finset.mem_filter, mem_MD] at hd
    obtain ⟨⟨hdm, hdd⟩, hPd⟩ := hd
    obtain ⟨e, rfl⟩ := hPd
    have hem : e.Monic := hPm.of_mul_monic_left hdm
    refine ⟨e, ?_, rfl⟩
    rw [mem_MD]
    refine ⟨hem, ?_⟩
    have hnd := natDegree_mul hP0 hem.ne_zero
    rw [hdd, hn] at hnd
    omega
  · intro e _; rfl


theorem sum_MD_filter_bridge_gen (n : ℕ) (Q : Polynomial F → Prop) (f : Polynomial F → ℤ) :
    (∑ d ∈ MD (F := F) n, if Q d then f d else 0)
      = ∑ c ∈ @Finset.filter (Fin n → F) (fun c : Fin n → F => Q (polyOf n c))
          (Classical.decPred _) Finset.univ, f (polyOf n c) := by
  rw [MD, Finset.sum_image (fun _ _ _ _ hh => polyOf_injective n hh), ← Finset.sum_filter]

theorem sum_MD_filter_bridge (n : ℕ) (Q : Polynomial F → Prop) :
    (∑ d ∈ MD (F := F) n, if Q d then moeb d else 0)
      = ∑ c ∈ @Finset.filter (Fin n → F) (fun c : Fin n → F => Q (polyOf n c))
          (Classical.decPred _) Finset.univ, moeb (polyOf n c) :=
  sum_MD_filter_bridge_gen n Q moeb

/-- Degree one: the coset sum is `-1` at every constant term, `0` included. -/
theorem cosetSum_one (a : F) : cosetSum 1 a = -1 := by
  rw [cosetSum, sum_MD 1]
  have hterm : ∀ c : Fin 1 → F,
      (if (polyOf 1 c).eval 0 = a then moeb (polyOf 1 c) else 0) =
        if c 0 = a then (-1 : ℤ) else 0 := by
    intro c
    have hev : (polyOf 1 c).eval 0 = c 0 := by
      rw [polyOf_eval_zero 1 (by norm_num) c]
      rfl
    have hmoeb : moeb (polyOf 1 c) = -1 := by
      rw [polyOf_one]
      exact moeb_linear (c 0)
    rw [hev, hmoeb]
  simp only [hterm]
  rw [← Finset.sum_filter]
  have hone : (Finset.univ.filter (fun c : Fin 1 → F => c 0 = a)) = {fun _ => a} := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      funext i
      have hi : i = (0 : Fin 1) := Subsingleton.elim i 0
      subst hi
      exact h
    · rintro rfl
      simp
  rw [hone, Finset.sum_singleton]

/-- Closed form of the nonzero-constant-term Möbius sum in positive degree. -/
theorem nonZeroSum_eq (n : ℕ) (hn : 1 ≤ n) :
    nonZeroSum (F := F) n = -((Fintype.card F : ℤ) - 1) :=
  nonZeroSum_of_coset n fun b hb => cosetSum_eq_neg_one n hn b hb

end Finite

end GoldbachCircleToolkit.PolynomialMoebius
