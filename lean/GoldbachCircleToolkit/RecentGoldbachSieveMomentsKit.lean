import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# RecentGoldbachSieveMomentsKit

Elementary finite pure-Mathlib Lean 4.36.0 lemmas motivated by five October–December 2026
arXiv `math.NT` preprints. **No theorem, asymptotic estimate, or prime-distribution result
from these papers is formalized here**; each section only provides reusable finite algebraic,
combinatorial, or Markov/Chebyshev helper lemmas that arise when organizing arguments in the
style of those preprints:

1. **`(1 + α)` Goldbach–Chen notation and finite/asymptotic gluing**
   (motivated by Guo–Li–Luo–Shen–Yan, `arXiv:2612.04463`):
   monotonicity in `α`, inclusion of binary Goldbach for `α ≥ 1`, ordering of semiprime
   factors for `α = 2`, factor-power exponent conversion `r ≤ (r * q)^((α - 1) / α)`,
   and combining finite-range and asymptotic hypotheses on even integers `N ≥ 4`.
2. **General even-power (`2 * m`) finite Markov/Chebyshev exceptional-set bounds**
   (motivated by Li–Liu, `arXiv:2610.26756` [conditional on a quasi-Riemann hypothesis],
   and Althöfer–Chen–Perelli–Pintz, `arXiv:2611.09386`):
   a single general even-power API generalizing
   `BinaryBridgeAndRecentGoldbachKit.exceptional_set_l2_card_le` (`m = 1`) to arbitrary
   even exponents `2 * m`, covering half-main-term, zero-representation, shared-budget
   dual-set, and injective-subsequence counting.
3. **Elementary finite truncated `k`-fold sumset and symmetric-difference counting**
   (motivated by Leonetti, `arXiv:2610.15758`):
   finite `k`-fold truncated sumset cardinality bound `|(A₁ + ⋯ + Aₖ) ∩ [0, x]| ≤ ∏ |Aᵢ ∩ [0, x]|`,
   `P.card ≤ S.card + (symmDiff S P).card`, and two elementary rearrangements.
4. **Finite-endpoint affine positivity and triangle-inequality cancellation transfer**
   (motivated by Matomäki–Pandey–Pliego–Teräväinen–Wang, `arXiv:2610.09567`):
   endpoint positivity reduction for finite families of affine functions on `[u, v]`
   and triangle-inequality average cancellation transfer from a model function.

All definitions and proofs are written independently under Apache-2.0 using only targeted
Mathlib imports and the standard three axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace GoldbachCircleToolkit.RecentGoldbachSieveMoments

open scoped BigOperators

/-! ## Section 1: `(1 + α)` Notation & Gluing Helpers (motivated by `arXiv:2612.04463`) -/

/-- An integer `N` satisfies the `(1 + α)` representation property if `N = p + r * q` with
`p, q` prime, `r = 1` or `r` prime, and `(r : ℝ) ≤ (q : ℝ) ^ (α - 1)`. -/
def SatisfiesOnePlusAlpha (α : ℝ) (N : ℕ) : Prop :=
  ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ (r = 1 ∨ r.Prime) ∧
    (r : ℝ) ≤ (q : ℝ) ^ (α - 1) ∧ N = p + r * q

/-- Any binary Goldbach representation `N = p + q` satisfies `SatisfiesOnePlusAlpha α N`
for every `α ≥ 1`. -/
theorem satisfiesOnePlusAlpha_of_goldbach {α : ℝ} (hα : 1 ≤ α) {N p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hN : N = p + q) :
    SatisfiesOnePlusAlpha α N := by
  refine ⟨p, q, 1, hp, hq, Or.inl rfl, ?_, ?_⟩
  · have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.one_le
    have hpow : (1 : ℝ) ≤ (q : ℝ) ^ (α - 1) := Real.one_le_rpow hq1 (by linarith)
    simpa using hpow
  · simpa using hN

/-- Monotonicity of `SatisfiesOnePlusAlpha` in the exponent `α`. -/
theorem satisfiesOnePlusAlpha_mono {α β : ℝ} (hαβ : α ≤ β) {N : ℕ}
    (h : SatisfiesOnePlusAlpha α N) :
    SatisfiesOnePlusAlpha β N := by
  rcases h with ⟨p, q, r, hp, hq, hr, hbound, hN⟩
  refine ⟨p, q, r, hp, hq, hr, ?_, hN⟩
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.one_le
  exact hbound.trans (Real.rpow_le_rpow_of_exponent_le hq1 (by linarith))

/-- Ordering the prime factors of any `N = p + r * q` (with `r = 1` or `r` prime) yields
`SatisfiesOnePlusAlpha 2 N`. -/
theorem satisfiesOnePlusAlpha_two_of_semiprime {N p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r = 1 ∨ r.Prime) (hN : N = p + r * q) :
    SatisfiesOnePlusAlpha 2 N := by
  rcases hr with rfl | hrp
  · exact satisfiesOnePlusAlpha_of_goldbach (by norm_num) hp hq (by simpa using hN)
  · by_cases hle : r ≤ q
    · refine ⟨p, q, r, hp, hq, Or.inr hrp, ?_, hN⟩
      have hsub : (2 : ℝ) - 1 = 1 := by norm_num
      rw [hsub, Real.rpow_one]
      exact_mod_cast hle
    · refine ⟨p, r, q, hp, hrp, Or.inr hq, ?_, ?_⟩
      · have hsub : (2 : ℝ) - 1 = 1 := by norm_num
        rw [hsub, Real.rpow_one]
        exact_mod_cast Nat.le_of_not_ge hle
      · simpa [Nat.mul_comm] using hN

/-- Elementary exponent conversion: if `N = p + r * q` with `p, q, r` prime, `1 < α`, and
`(r : ℝ) ≤ ((r * q : ℕ) : ℝ) ^ ((α - 1) / α)`, then `(r : ℝ) ≤ (q : ℝ) ^ (α - 1)` and hence
`SatisfiesOnePlusAlpha α N`. -/
theorem satisfiesOnePlusAlpha_of_factor_power_bound {α : ℝ} (hα : 1 < α) {N p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hN : N = p + r * q)
    (hfactor : (r : ℝ) ≤ ((r * q : ℕ) : ℝ) ^ ((α - 1) / α)) :
    SatisfiesOnePlusAlpha α N := by
  refine ⟨p, q, r, hp, hq, Or.inr hr, ?_, hN⟩
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr.pos
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.pos
  have hα_pos : (0 : ℝ) < α := by linarith
  have hα_ne : α ≠ 0 := ne_of_gt hα_pos
  have hpow_le : (r : ℝ) ^ α ≤ (((r * q : ℕ) : ℝ) ^ ((α - 1) / α)) ^ α :=
    Real.rpow_le_rpow hr_pos.le hfactor hα_pos.le
  rw [← Real.rpow_mul (by positivity)] at hpow_le
  have hcancel : (α - 1) / α * α = α - 1 := by field_simp [hα_ne]
  rw [hcancel, Nat.cast_mul, Real.mul_rpow hr_pos.le hq_pos.le] at hpow_le
  have hsplit : (r : ℝ) ^ α = (r : ℝ) ^ (α - 1) * (r : ℝ) := by
    conv_lhs => rw [show α = (α - 1) + 1 by ring]
    rw [Real.rpow_add hr_pos, Real.rpow_one]
  rw [hsplit] at hpow_le
  have hrpow_pos : (0 : ℝ) < (r : ℝ) ^ (α - 1) := Real.rpow_pos_of_pos hr_pos (α - 1)
  exact le_of_mul_le_mul_left hpow_le hrpow_pos

/-- Elementary case-split gluing over even integers `N ≥ 4`: given finite-range coverage up to
`N₀` with exponent `α₁` and asymptotic coverage above `N₀` with exponent `α₂`, every even
`N ≥ 4` satisfies `SatisfiesOnePlusAlpha (max α₁ α₂) N`. For instance, a finite Goldbach
check (`α₁ = 1`) up to `N₀` combined with an asymptotic `(1 + α)` sieve bound above `N₀`
yields a uniform bound for all even `N ≥ 4` with exponent `max 1 α`. -/
theorem satisfiesOnePlusAlpha_uniform_of_split {α₁ α₂ : ℝ} {N₀ : ℕ}
    (hfin : ∀ N : ℕ, 4 ≤ N → N ≤ N₀ → Even N → SatisfiesOnePlusAlpha α₁ N)
    (hasym : ∀ N : ℕ, N₀ < N → Even N → SatisfiesOnePlusAlpha α₂ N) :
    ∀ N : ℕ, 4 ≤ N → Even N → SatisfiesOnePlusAlpha (max α₁ α₂) N := by
  intro N h4 hev
  by_cases hle : N ≤ N₀
  · exact satisfiesOnePlusAlpha_mono (le_max_left α₁ α₂) (hfin N h4 hle hev)
  · exact satisfiesOnePlusAlpha_mono (le_max_right α₁ α₂) (hasym N (Nat.lt_of_not_ge hle) hev)

/-! ## Section 2: General Even-Power Finite Markov/Chebyshev Bounds -/

private theorem pow_two_mul_nonneg (x : ℝ) (m : ℕ) : 0 ≤ x ^ (2 * m) := by
  rw [pow_mul]
  positivity

private theorem pow_two_mul_le_of_le_sub {a x y : ℝ} (m : ℕ) (ha : 0 ≤ a) (h : a ≤ y - x) :
    a ^ (2 * m) ≤ (x - y) ^ (2 * m) := by
  have hsq : a ^ 2 ≤ (x - y) ^ 2 := by nlinarith
  have hpow : (a ^ 2) ^ m ≤ ((x - y) ^ 2) ^ m := pow_le_pow_left₀ (by positivity) hsq m
  simpa [pow_mul] using hpow

/-- Elementary finite Markov/Chebyshev bound for any even moment `2 * m`:
on any subset `B ⊆ E` where `c ≤ M n` (`0 < c`) and `R n ≤ M n / 2`,
`B.card * (c / 2)^(2 * m) ≤ ∑ n ∈ E, (R n - M n)^(2 * m)`.

This generalizes `BinaryBridgeAndRecentGoldbachKit.exceptional_set_l2_card_le` (the `m = 1`
case) to arbitrary even exponents `2 * m` (e.g., `m = 2` for fourth-moment bounds motivated
by `arXiv:2610.26756`, which is conditional on a quasi-Riemann hypothesis). It does not
formalize any analytic moment estimate from that paper. -/
theorem exceptional_set_even_pow_half_card_le {ι : Type*} [DecidableEq ι]
    (E B : Finset ι) (R M : ι → ℝ) (c : ℝ) (m : ℕ)
    (hBE : B ⊆ E) (hc : 0 < c)
    (hM : ∀ n ∈ B, c ≤ M n)
    (hfail : ∀ n ∈ B, R n ≤ M n / 2) :
    (B.card : ℝ) * (c / 2) ^ (2 * m) ≤ ∑ n ∈ E, (R n - M n) ^ (2 * m) := by
  have hstep : ∀ n ∈ B, (c / 2) ^ (2 * m) ≤ (R n - M n) ^ (2 * m) := by
    intro n hn
    have hMn : c ≤ M n := hM n hn
    have hRn : R n ≤ M n / 2 := hfail n hn
    exact pow_two_mul_le_of_le_sub m (by linarith) (by linarith)
  calc
    (B.card : ℝ) * (c / 2) ^ (2 * m) = ∑ _n ∈ B, (c / 2) ^ (2 * m) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ B, (R n - M n) ^ (2 * m) := Finset.sum_le_sum hstep
    _ ≤ ∑ n ∈ E, (R n - M n) ^ (2 * m) := Finset.sum_le_sum_of_subset_of_nonneg hBE
      (fun n _ _ => pow_two_mul_nonneg _ m)

/-- Elementary finite Markov/Chebyshev bound for any even moment `2 * m` when `R n = 0` on `B`:
if `B ⊆ E`, `0 < c`, `c ≤ M n`, and `R n = 0` on `B`, then
`B.card * c^(2 * m) ≤ ∑ n ∈ E, (R n - M n)^(2 * m)`.

Extends the zero-representation case of `BinaryBridgeAndRecentGoldbachKit.exceptional_set_l2_card_le`
to arbitrary even powers `2 * m`. -/
theorem exceptional_set_even_pow_zero_card_le {ι : Type*} [DecidableEq ι]
    (E B : Finset ι) (R M : ι → ℝ) (c : ℝ) (m : ℕ)
    (hBE : B ⊆ E) (hc : 0 < c)
    (hM : ∀ n ∈ B, c ≤ M n)
    (hzero : ∀ n ∈ B, R n = 0) :
    (B.card : ℝ) * c ^ (2 * m) ≤ ∑ n ∈ E, (R n - M n) ^ (2 * m) := by
  have hstep : ∀ n ∈ B, c ^ (2 * m) ≤ (R n - M n) ^ (2 * m) := by
    intro n hn
    have hMn : c ≤ M n := hM n hn
    have hRn : R n = 0 := hzero n hn
    exact pow_two_mul_le_of_le_sub m hc.le (by linarith)
  calc
    (B.card : ℝ) * c ^ (2 * m) = ∑ _n ∈ B, c ^ (2 * m) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ B, (R n - M n) ^ (2 * m) := Finset.sum_le_sum hstep
    _ ≤ ∑ n ∈ E, (R n - M n) ^ (2 * m) := Finset.sum_le_sum_of_subset_of_nonneg hBE
      (fun n _ _ => pow_two_mul_nonneg _ m)

/-- Adding `exceptional_set_even_pow_zero_card_le` for two exceptional subsets `Bplus, Bminus ⊆ E`
sharing a common even-moment budget `B2m` gives `(|Bplus| + |Bminus|) * c^(2 * m) ≤ 2 * B2m`.
Elementary finite Markov corollary (does not formalize any result of `arXiv:2610.26756`). -/
theorem dual_sum_diff_even_pow_exceptional_card_le {ι : Type*} [DecidableEq ι]
    (E Bplus Bminus : Finset ι) (Rplus Mplus Rminus Mminus : ι → ℝ) (c B2m : ℝ) (m : ℕ)
    (hBp : Bplus ⊆ E) (hBm : Bminus ⊆ E) (hc : 0 < c)
    (hMp : ∀ n ∈ Bplus, c ≤ Mplus n) (hZp : ∀ n ∈ Bplus, Rplus n = 0)
    (hMm : ∀ n ∈ Bminus, c ≤ Mminus n) (hZm : ∀ n ∈ Bminus, Rminus n = 0)
    (hB2mp : ∑ n ∈ E, (Rplus n - Mplus n) ^ (2 * m) ≤ B2m)
    (hB2mm : ∑ n ∈ E, (Rminus n - Mminus n) ^ (2 * m) ≤ B2m) :
    ((Bplus.card : ℝ) + (Bminus.card : ℝ)) * c ^ (2 * m) ≤ 2 * B2m := by
  have hp := (exceptional_set_even_pow_zero_card_le E Bplus Rplus Mplus c m hBp hc hMp hZp).trans hB2mp
  have hm := (exceptional_set_even_pow_zero_card_le E Bminus Rminus Mminus c m hBm hc hMm hZm).trans hB2mm
  linarith

/-- Injective-subsequence even-moment Markov bound (motivated by sparse-subsequence counting
such as `arXiv:2611.09386`, without formalizing any polynomial-Goldbach theorem):
if `φ` is injective on `I` and `B ⊆ I` satisfies `R (φ n) = 0` and `c ≤ M (φ n)` (`0 < c`),
then `B.card * c^(2 * m) ≤ ∑ y ∈ I.image φ, (R y - M y)^(2 * m)`. -/
theorem sparse_inj_even_pow_exceptional_card_le {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (I B : Finset ι) (φ : ι → κ) (R M : κ → ℝ) (c : ℝ) (m : ℕ)
    (hBI : B ⊆ I) (hinj : Set.InjOn φ (I : Set ι)) (hc : 0 < c)
    (hM : ∀ n ∈ B, c ≤ M (φ n))
    (hzero : ∀ n ∈ B, R (φ n) = 0) :
    (B.card : ℝ) * c ^ (2 * m) ≤ ∑ y ∈ I.image φ, (R y - M y) ^ (2 * m) := by
  have hsub : B.image φ ⊆ I.image φ := Finset.image_subset_image hBI
  have hinjB : Set.InjOn φ (B : Set ι) := hinj.mono (by exact_mod_cast hBI)
  have hcard : (B.image φ).card = B.card := Finset.card_image_of_injOn hinjB
  have hM' : ∀ y ∈ B.image φ, c ≤ M y := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨n, hn, rfl⟩
    exact hM n hn
  have hzero' : ∀ y ∈ B.image φ, R y = 0 := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨n, hn, rfl⟩
    exact hzero n hn
  rw [← hcard]
  exact exceptional_set_even_pow_zero_card_le (I.image φ) (B.image φ) R M c m hsub hc hM' hzero'

/-! ## Section 3: Elementary Finite Truncated Sumset & Symmetric-Difference Counting -/

/-- Truncated finite `2`-fold sumset `((A + B) ∩ [0, x])`. -/
def sumsetTrunc (A B : Finset ℕ) (x : ℕ) : Finset ℕ :=
  (Finset.image₂ (· + ·) A B).filter (· ≤ x)

private theorem card_sumsetTrunc_le_mul_aux (A B : Finset ℕ) (x : ℕ) :
    (sumsetTrunc A B x).card ≤ (A.filter (· ≤ x)).card * (B.filter (· ≤ x)).card := by
  have hsub : sumsetTrunc A B x ⊆ Finset.image₂ (· + ·) (A.filter (· ≤ x)) (B.filter (· ≤ x)) := by
    intro s hs
    rcases Finset.mem_filter.mp hs with ⟨himg, hsx⟩
    rcases Finset.mem_image₂.mp himg with ⟨a, ha, b, hb, rfl⟩
    exact Finset.mem_image₂.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, le_trans (Nat.le_add_right a b) hsx⟩,
      b, Finset.mem_filter.mpr ⟨hb, le_trans (Nat.le_add_left b a) hsx⟩, rfl⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image₂_le _ _ _)

/-- Finite `k`-fold Minkowski sumset of a list of finite subsets of `ℕ`. -/
def kFoldSumset : List (Finset ℕ) → Finset ℕ
  | [] => {0}
  | A :: rest => Finset.image₂ (· + ·) A (kFoldSumset rest)

/-- Elementary `k`-fold truncated sumset cardinality bound:
`|(A₁ + ⋯ + Aₖ) ∩ [0, x]| ≤ ∏ᵢ |Aᵢ ∩ [0, x]|`. -/
theorem card_kFoldSumset_filter_le_prod (L : List (Finset ℕ)) (x : ℕ) :
    ((kFoldSumset L).filter (· ≤ x)).card ≤ (L.map (fun A => (A.filter (· ≤ x)).card)).prod := by
  induction L with
  | nil =>
    simp [kFoldSumset]
    exact (Finset.card_filter_le ({0} : Finset ℕ) (· ≤ x)).trans (by simp)
  | cons A rest ih =>
    have hsub : ((kFoldSumset (A :: rest)).filter (· ≤ x)) ⊆
        Finset.image₂ (· + ·) (A.filter (· ≤ x)) ((kFoldSumset rest).filter (· ≤ x)) := by
      intro s hs
      rcases Finset.mem_filter.mp hs with ⟨himg, hsx⟩
      rcases Finset.mem_image₂.mp himg with ⟨a, ha, b, hb, rfl⟩
      exact Finset.mem_image₂.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, le_trans (Nat.le_add_right a b) hsx⟩,
        b, Finset.mem_filter.mpr ⟨hb, le_trans (Nat.le_add_left b a) hsx⟩, rfl⟩
    calc
      ((kFoldSumset (A :: rest)).filter (· ≤ x)).card
          ≤ (Finset.image₂ (· + ·) (A.filter (· ≤ x)) ((kFoldSumset rest).filter (· ≤ x))).card :=
            Finset.card_le_card hsub
      _ ≤ (A.filter (· ≤ x)).card * ((kFoldSumset rest).filter (· ≤ x)).card :=
            Finset.card_image₂_le _ _ _
      _ ≤ (A.filter (· ≤ x)).card * (rest.map (fun B => (B.filter (· ≤ x)).card)).prod :=
            Nat.mul_le_mul_left _ ih
      _ = ((A :: rest).map (fun B => (B.filter (· ≤ x)).card)).prod := by simp

/-- Elementary symmetric-difference covering inequality: `|P| ≤ |S| + |symmDiff S P|`. -/
theorem card_le_add_card_symmDiff {α : Type*} [DecidableEq α] (S P : Finset α) :
    P.card ≤ S.card + (symmDiff S P).card := by
  have hsub : P ⊆ S ∪ symmDiff S P := by
    intro x hx
    by_cases hxS : x ∈ S
    · exact Finset.mem_union_left _ hxS
    · exact Finset.mem_union_right _ (Finset.mem_symmDiff.mpr (Or.inr ⟨hx, hxS⟩))
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le S (symmDiff S P))

/-- Elementary rearrangement of `|(A + B) ∩ [0, x]| ≤ |A ∩ [0, x]| * |B ∩ [0, x]|` and
`|P| ≤ |S| + |symmDiff S P|`: an upper bound `|A ∩ [0, x]| ≤ U` (`0 < U`) together with
`|symmDiff (sumsetTrunc A B x) P| ≤ |P| / 2` forces `|P| / (2 * U) ≤ |B ∩ [0, x]|`.
Motivated by inverse-Goldbach counting (`arXiv:2610.15758`); does not formalize Leonetti's
theorems. -/
theorem inverse_goldbach_lower_from_upper (A B P : Finset ℕ) (x : ℕ) (U : ℝ)
    (hU : 0 < U)
    (hA : ((A.filter (· ≤ x)).card : ℝ) ≤ U)
    (hdiff : ((symmDiff (sumsetTrunc A B x) P).card : ℝ) ≤ (P.card : ℝ) / 2) :
    (P.card : ℝ) / (2 * U) ≤ ((B.filter (· ≤ x)).card : ℝ) := by
  have hcov : (P.card : ℝ) ≤ (sumsetTrunc A B x).card + (symmDiff (sumsetTrunc A B x) P).card := by
    exact_mod_cast card_le_add_card_symmDiff (sumsetTrunc A B x) P
  have hmul : ((sumsetTrunc A B x).card : ℝ) ≤
      ((A.filter (· ≤ x)).card : ℝ) * ((B.filter (· ≤ x)).card : ℝ) := by
    exact_mod_cast card_sumsetTrunc_le_mul_aux A B x
  have hBnonneg : (0 : ℝ) ≤ ((B.filter (· ≤ x)).card : ℝ) := Nat.cast_nonneg _
  have hAB : ((sumsetTrunc A B x).card : ℝ) ≤ U * ((B.filter (· ≤ x)).card : ℝ) :=
    hmul.trans (mul_le_mul_of_nonneg_right hA hBnonneg)
  have hhalf : (P.card : ℝ) / 2 ≤ U * ((B.filter (· ≤ x)).card : ℝ) := by linarith
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * U)]
  linarith

/-- Elementary rearrangement of `|P| ≤ |S| + |symmDiff S P|`: if `|S| ≤ θ * |P|` then
`(1 - θ) * |P| ≤ |symmDiff S P|`. Motivated by `arXiv:2610.15758`; does not formalize
Leonetti's theorems. -/
theorem symmDiff_card_ge_of_density_defect {α : Type*} [DecidableEq α]
    (S P : Finset α) (θ : ℝ) (hS : (S.card : ℝ) ≤ θ * (P.card : ℝ)) :
    (1 - θ) * (P.card : ℝ) ≤ ((symmDiff S P).card : ℝ) := by
  have hcov : (P.card : ℝ) ≤ (S.card : ℝ) + ((symmDiff S P).card : ℝ) := by
    exact_mod_cast card_le_add_card_symmDiff S P
  linarith

/-! ## Section 4: Finite-Endpoint Affine Positivity & Cancellation Transfer -/

/-- Positivity of a single affine function `a * t + b` on `[u, v]` follows from positivity at
the two endpoints `u` and `v`. -/
theorem affine_pos_on_Icc_of_endpoints {a b u v t : ℝ}
    (hu : 0 < a * u + b) (hv : 0 < a * v + b) (hut : u ≤ t) (htv : t ≤ v) :
    0 < a * t + b := by
  by_cases ha : 0 ≤ a
  · nlinarith
  · nlinarith

/-- Elementary finite-endpoint positivity reduction (motivated by piecewise-linear region checks
in `arXiv:2610.09567`, without formalizing any prime or Möbius result): a finite family of
affine functions `aᵢ t + bᵢ` is strictly positive on `[u, v]` if and only if every branch is
strictly positive at both endpoints `u` and `v`. -/
theorem finite_affine_min_pos_on_Icc_iff {ι : Type*} (I : Finset ι)
    (a b : ι → ℝ) {u v : ℝ} (huv : u ≤ v) :
    (∀ t, u ≤ t → t ≤ v → ∀ i ∈ I, 0 < a i * t + b i) ↔
    (∀ i ∈ I, 0 < a i * u + b i ∧ 0 < a i * v + b i) := by
  constructor
  · intro hall i hi
    exact ⟨hall u le_rfl huv i hi, hall v huv le_rfl i hi⟩
  · intro hend t hut htv i hi
    exact affine_pos_on_Icc_of_endpoints (hend i hi).1 (hend i hi).2 hut htv

/-- Elementary triangle-inequality cancellation transfer on any finite index set `I`: if `f`
approximates a model `g` with average discrepancy at most `δ` on `I` and `g` itself cancels
to within `η`, then `f` cancels to within `δ + η` on `I`. -/
theorem short_interval_cancellation_of_model_close {ι : Type*}
    (I : Finset ι) (f g : ι → ℝ) (δ η : ℝ)
    (hdiff : |∑ n ∈ I, (f n - g n)| ≤ δ * (I.card : ℝ))
    (hmodel : |∑ n ∈ I, g n| ≤ η * (I.card : ℝ)) :
    |∑ n ∈ I, f n| ≤ (δ + η) * (I.card : ℝ) := by
  have hsplit : ∑ n ∈ I, f n = (∑ n ∈ I, (f n - g n)) + (∑ n ∈ I, g n) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun n _ => by ring)
  rw [hsplit]
  calc
    |(∑ n ∈ I, (f n - g n)) + (∑ n ∈ I, g n)|
        ≤ |∑ n ∈ I, (f n - g n)| + |∑ n ∈ I, g n| := abs_add_le _ _
    _ ≤ δ * (I.card : ℝ) + η * (I.card : ℝ) := add_le_add hdiff hmodel
    _ = (δ + η) * (I.card : ℝ) := by ring

end GoldbachCircleToolkit.RecentGoldbachSieveMoments
