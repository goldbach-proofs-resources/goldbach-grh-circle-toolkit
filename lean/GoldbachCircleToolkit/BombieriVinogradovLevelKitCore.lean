import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-!
# Finite Bombieri–Vinogradov distribution-level machinery

This module provides a finite, unconditional interface for the
Bombieri–Vinogradov distribution level and for the propagation of
arithmetic-progression errors through averaging, dyadic splitting, Type I
convolutions, and a Cauchy–Schwarz `L¹`/`L²` transfer. Every quantity is a
finite sum over natural numbers (or a finite supremum over reduced residue
classes), and no conjecture, GRH, or analytic estimate is assumed as an input.

## Main declarations

* `apError f mainTerm X q a`: the deviation of the weighted count of
  `n ∈ [1, X]` in the residue class `a mod q` from a supplied main term.
* `apMaxError f mainTerm X q`: the largest absolute error over reduced residue
  classes modulo `q`, defined by `Finset.sup'` over
  `(Finset.Ico 0 q).filter (Nat.Coprime · q)`; it is set to `0` when that set
  is empty (which happens only for `q = 0`).
* `bvAverageError f mainTerm X Q`: the accumulated error
  `∑ q ∈ [1, Q], apMaxError f mainTerm X q`.
* `bv_weighted_remainder_bound` and `bv_weighted_remainder_bound_const`:
  triangle-inequality bounds for weighted sums of progression errors, with
  the constant specialization giving `C * bvAverageError`.
* `bv_dyadic_level_decomposition` and `bv_dyadic_level_uniform_bound`:
  the exact partition of `[1, Q]` into the dyadic blocks
  `[2 ^ j, min (2 ^ (j + 1) - 1) Q]` and a uniform block bound.
* `typeIConv`, `typeI_ap_sum_eq`, `typeI_congruence_coprime`,
  `typeI_congruence_cancel`, `typeI_apError_eq`, `typeIMainTerm`, and
  `bv_typeI_level_reduction`: the Type I convolution model with outer cutoff
  `D`, the exact congruence reduction for unit and general outer divisors, the
  error rearrangement, and the accumulated distribution-level bound.
* `bv_cauchy_schwarz_l2_transfer`: the weighted Cauchy–Schwarz bridge between
  the weighted `L¹` error sum and the weighted mean-square error.

## Design notes and corrections

The supplied main term in `apError` is evaluated at the residue argument `a`
itself. Consequently, for a residue `a` that is not the canonical
representative `a % q`, reducing `a` modulo `q` is harmless only when the main
term is a function of the residue class. The weighted bound therefore carries
the explicit hypothesis
`mainTerm X q (a q) = mainTerm X q (a q % q)`; it holds by `rfl` whenever
`a q` is chosen in `[0, q)`, which is the standard convention. The same
phenomenon is avoided in the Type I model by evaluating the inner main term at
the canonical residue `(shift q d * a) % q`.

`apMaxError` is defined over the canonical reduced residues `0 ≤ a < q`; for
`q = 0` the filter is empty and the definition returns `0`. For every `q ≥ 1`
the set is nonempty (`0` works for `q = 1` and `1` works for `q ≥ 2`), and
`reducedResidues_nonempty` records this.

For a Type I convolution, an outer divisor `d` that is a unit modulo `q` sends
the progression `d * m ≡ a (mod q)` to `m ≡ shift q d * a (mod q)` for any
`shift q d` with `d * shift q d ≡ 1 (mod q)`. The resulting main term uses the
inner main term at the canonical residue. For a non-unit `d` with
`g = gcd d q`, the congruence is equivalent to
`(d / g) * m ≡ a / g (mod q / g)` when `g ∣ a` (`typeI_congruence_cancel`),
which is the exact product/modulus reduction used by Vaughan- and
Heath-Brown-type factorizations. The accumulated bound
`bv_typeI_level_reduction` is stated in the unit case; this is the case needed
for the main outer range of a Type I decomposition and keeps the interface
free of extra modulus-splitting bookkeeping.
-/

open scoped BigOperators
open Finset

namespace GoldbachCircleToolkit.BombieriVinogradovLevel

noncomputable section

/-- The reduced residue classes modulo `q`: residues `a ∈ [0, q)` with
`Nat.Coprime a q`. For `q = 0` this finite set is empty. -/
def reducedResidues (q : ℕ) : Finset ℕ :=
  (Finset.Ico 0 q).filter (fun a => Nat.Coprime a q)

/-- The progression error of `f` in the residue class `a mod q`:
the weighted count over `n ∈ [1, X]` minus the supplied main term
`mainTerm X q a`. -/
def apError (f : ℕ → ℝ) (mainTerm : ℕ → ℕ → ℕ → ℝ) (X q a : ℕ) : ℝ :=
  (∑ n ∈ Finset.Icc 1 X, if n % q = a % q then f n else 0) -
    mainTerm X q a

/-- The largest absolute progression error over reduced residues modulo `q`.
The supremum is taken with `Finset.sup'` over `reducedResidues q`; when that
set is empty (`q = 0`) the value is defined to be `0`. -/
def apMaxError (f : ℕ → ℝ) (mainTerm : ℕ → ℕ → ℕ → ℝ) (X q : ℕ) : ℝ :=
  if h : (reducedResidues q).Nonempty then
    (reducedResidues q).sup' h (fun a => |apError f mainTerm X q a|)
  else 0

/-- The accumulated Bombieri–Vinogradov-type error over moduli `q ∈ [1, Q]`. -/
def bvAverageError (f : ℕ → ℝ) (mainTerm : ℕ → ℕ → ℕ → ℝ) (X Q : ℕ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 Q, apMaxError f mainTerm X q

/-- For every `q ≥ 1` the reduced residue set is nonempty: `0` is coprime to
`1`, and `1` is coprime to every `q ≥ 2`. -/
lemma reducedResidues_nonempty {q : ℕ} (hq : 1 ≤ q) :
    (reducedResidues q).Nonempty := by
  rcases eq_or_lt_of_le hq with rfl | hq2
  · exact ⟨0, by simp [reducedResidues]⟩
  · exact ⟨1, by simp [reducedResidues, hq2]⟩

/-- The canonical representative of a residue coprime to `q` is again coprime
to `q`. -/
lemma coprime_mod {a q : ℕ} (ha : Nat.Coprime a q) : Nat.Coprime (a % q) q := by
  rw [Nat.coprime_iff_gcd_eq_one]
  rw [(Nat.mod_modEq a q).gcd_eq]
  exact Nat.coprime_iff_gcd_eq_one.mp ha

/-- For `q ≥ 0`, the maximal reduced-residue error is nonnegative. -/
lemma apMaxError_nonneg (f : ℕ → ℝ) (mainTerm : ℕ → ℕ → ℕ → ℝ) (X q : ℕ)
    (hq : 1 ≤ q) : 0 ≤ apMaxError f mainTerm X q := by
  have hne := reducedResidues_nonempty (q := q) hq
  rw [apMaxError, dite_eq_left hne]
  rcases hne with ⟨a, ha⟩
  exact le_trans (abs_nonneg _)
    (Finset.le_sup' (fun b => |apError f mainTerm X q b|) ha)

/-- If `a` is coprime to `q` and the main term is invariant under replacing
`a` by its canonical representative `a % q`, then the absolute error at `a` is
bounded by `apMaxError`. -/
lemma apError_abs_le_apMaxError (f : ℕ → ℝ) (mainTerm : ℕ → ℕ → ℕ → ℝ)
    (X q a : ℕ) (hq : 1 ≤ q) (ha : Nat.Coprime a q)
    (hmain : mainTerm X q a = mainTerm X q (a % q)) :
    |apError f mainTerm X q a| ≤ apMaxError f mainTerm X q := by
  have hne := reducedResidues_nonempty (q := q) hq
  rw [apMaxError, dite_eq_left hne]
  have hlt : a % q < q := Nat.mod_lt a (by omega)
  have hcop : Nat.Coprime (a % q) q := coprime_mod ha
  have hmem : a % q ∈ reducedResidues q := by
    simp only [reducedResidues, Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨Nat.zero_le _, hlt⟩, hcop⟩
  have heq : |apError f mainTerm X q a| =
      |apError f mainTerm X q (a % q)| := by
    simp only [apError, Nat.mod_mod, hmain]
  rw [heq]
  exact Finset.le_sup' (fun b => |apError f mainTerm X q b|) hmem

/-- **Weighted remainder bound.** If the weights satisfy `|λ q| ≤ L q`,
every `a q` is coprime to `q`, and the supplied main term is invariant under
reduction of `a q` modulo `q`, then the weighted sum of progression errors is
bounded by the corresponding weighted sum of maximal reduced-residue errors.
-/
theorem bv_weighted_remainder_bound (f : ℕ → ℝ)
    (mainTerm : ℕ → ℕ → ℕ → ℝ) (X Q : ℕ) (lam L : ℕ → ℝ) (a : ℕ → ℕ)
    (hlam : ∀ q ∈ Finset.Icc 1 Q, |lam q| ≤ L q)
    (ha : ∀ q ∈ Finset.Icc 1 Q, Nat.Coprime (a q) q)
    (hmain : ∀ q ∈ Finset.Icc 1 Q, mainTerm X q (a q) = mainTerm X q (a q % q)) :
    |∑ q ∈ Finset.Icc 1 Q, lam q * apError f mainTerm X q (a q)| ≤
      ∑ q ∈ Finset.Icc 1 Q, L q * apMaxError f mainTerm X q := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro q hq
  have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
  rw [abs_mul]
  have hM : |apError f mainTerm X q (a q)| ≤ apMaxError f mainTerm X q :=
    apError_abs_le_apMaxError f mainTerm X q (a q) hq1 (ha q hq) (hmain q hq)
  have hL : 0 ≤ L q := le_trans (abs_nonneg _) (hlam q hq)
  exact mul_le_mul (hlam q hq) hM (abs_nonneg _) hL

/-- Constant specialization of `bv_weighted_remainder_bound`: weights bounded
by `C ≥ 0` give the accumulated bound `C * bvAverageError`. -/
theorem bv_weighted_remainder_bound_const (f : ℕ → ℝ)
    (mainTerm : ℕ → ℕ → ℕ → ℝ) (X Q : ℕ) (lam : ℕ → ℝ) (a : ℕ → ℕ) (C : ℝ)
    (hlam : ∀ q ∈ Finset.Icc 1 Q, |lam q| ≤ C)
    (ha : ∀ q ∈ Finset.Icc 1 Q, Nat.Coprime (a q) q)
    (hmain : ∀ q ∈ Finset.Icc 1 Q, mainTerm X q (a q) = mainTerm X q (a q % q)) :
    |∑ q ∈ Finset.Icc 1 Q, lam q * apError f mainTerm X q (a q)| ≤
      C * bvAverageError f mainTerm X Q := by
  calc
    |∑ q ∈ Finset.Icc 1 Q, lam q * apError f mainTerm X q (a q)|
        ≤ ∑ q ∈ Finset.Icc 1 Q, C * apMaxError f mainTerm X q :=
          bv_weighted_remainder_bound f mainTerm X Q lam (fun _ => C) a
            hlam ha hmain
    _ = C * bvAverageError f mainTerm X Q := by
          rw [bvAverageError, Finset.mul_sum]

/-- The `j`-th dyadic block of moduli in `[1, Q]`:
`[2 ^ j, min (2 ^ (j + 1) - 1) Q]`. -/
def bvDyadicBlock (Q j : ℕ) : Finset ℕ :=
  Finset.Icc (2 ^ j) (min (2 ^ (j + 1) - 1) Q)

/-- Distinct dyadic blocks are disjoint. -/
lemma bvDyadicBlock_disjoint {Q i j : ℕ} (hij : i ≠ j) :
    Disjoint (bvDyadicBlock Q i) (bvDyadicBlock Q j) := by
  rw [Finset.disjoint_left]
  intro q hqi hqj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hi := Finset.mem_Icc.mp hqi
    have hj := Finset.mem_Icc.mp hqj
    have hle : q ≤ 2 ^ (i + 1) - 1 := (le_min_iff.mp hi.2).1
    have hpow : 2 ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpos : 0 < 2 ^ (i + 1) := by positivity
    omega
  · have hi := Finset.mem_Icc.mp hqi
    have hj := Finset.mem_Icc.mp hqj
    have hle : q ≤ 2 ^ (j + 1) - 1 := (le_min_iff.mp hj.2).1
    have hpow : 2 ^ (j + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpos : 0 < 2 ^ (j + 1) := by positivity
    omega

/-- The dyadic blocks over `j ∈ [0, Nat.log 2 Q]` partition `[1, Q]`. -/
lemma bv_dyadic_biUnion (Q : ℕ) :
    Finset.Icc 1 Q =
      (Finset.range (Nat.log 2 Q + 1)).biUnion (fun j => bvDyadicBlock Q j) := by
  ext q
  constructor
  · intro hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hqQ : q ≤ Q := (Finset.mem_Icc.mp hq).2
    refine Finset.mem_biUnion.mpr ⟨Nat.log 2 q, ?_, ?_⟩
    · rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (Nat.log_mono_right (b := 2) hqQ)
    · rw [bvDyadicBlock, Finset.mem_Icc]
      have hpow : 2 ^ Nat.log 2 q ≤ q := Nat.pow_log_le_self 2 (by omega)
      have hlt : q < 2 ^ (Nat.log 2 q + 1) :=
        Nat.lt_pow_succ_log_self (by norm_num) q
      have hpos : 0 < 2 ^ (Nat.log 2 q + 1) := by positivity
      exact ⟨hpow, le_min (by omega) hqQ⟩
  · intro hq
    rcases Finset.mem_biUnion.mp hq with ⟨j, _, hqj⟩
    rw [bvDyadicBlock, Finset.mem_Icc] at hqj
    have hpow1 : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
    exact Finset.mem_Icc.mpr ⟨le_trans hpow1 hqj.1, (le_min_iff.mp hqj.2).2⟩

/-- **Dyadic level decomposition.** The accumulated error over `[1, Q]` is the
exact sum of the block errors over the dyadic blocks
`[2 ^ j, min (2 ^ (j + 1) - 1) Q]` for `0 ≤ j ≤ Nat.log 2 Q`. -/
theorem bv_dyadic_level_decomposition (f : ℕ → ℝ)
    (mainTerm : ℕ → ℕ → ℕ → ℝ) (X Q : ℕ) :
    bvAverageError f mainTerm X Q =
      ∑ j ∈ Finset.range (Nat.log 2 Q + 1),
        ∑ q ∈ bvDyadicBlock Q j, apMaxError f mainTerm X q := by
  unfold bvAverageError
  conv_lhs => rw [bv_dyadic_biUnion Q]
  rw [Finset.sum_biUnion]
  intro i _ j _ hne
  exact bvDyadicBlock_disjoint hne

/-- **Uniform dyadic block bound.** If each block error is at most a block
constant `B j`, the accumulated error is bounded by
`∑ j, |block j| * B j`. -/
theorem bv_dyadic_level_uniform_bound (f : ℕ → ℝ)
    (mainTerm : ℕ → ℕ → ℕ → ℝ) (X Q : ℕ) (B : ℕ → ℝ)
    (hB : ∀ j ∈ Finset.range (Nat.log 2 Q + 1),
      ∀ q ∈ bvDyadicBlock Q j, apMaxError f mainTerm X q ≤ B j) :
    bvAverageError f mainTerm X Q ≤
      ∑ j ∈ Finset.range (Nat.log 2 Q + 1), ((bvDyadicBlock Q j).card : ℝ) * B j := by
  rw [bv_dyadic_level_decomposition]
  apply Finset.sum_le_sum
  intro j hj
  calc
    ∑ q ∈ bvDyadicBlock Q j, apMaxError f mainTerm X q
        ≤ ∑ q ∈ bvDyadicBlock Q j, B j :=
          Finset.sum_le_sum (fun q hq => hB j hj q hq)
    _ = ((bvDyadicBlock Q j).card : ℝ) * B j := by
          rw [Finset.sum_const, nsmul_eq_mul]

/-- **Dyadic level sum bound.** If the error of each dyadic block is bounded
by `C j`, then the accumulated error is bounded by `∑ j, C j`. -/
theorem bv_dyadic_level_sum_bound (f : ℕ → ℝ)
    (mainTerm : ℕ → ℕ → ℕ → ℝ) (X Q : ℕ) (C : ℕ → ℝ)
    (hC : ∀ j ∈ Finset.range (Nat.log 2 Q + 1),
      ∑ q ∈ bvDyadicBlock Q j, apMaxError f mainTerm X q ≤ C j) :
    bvAverageError f mainTerm X Q ≤
      ∑ j ∈ Finset.range (Nat.log 2 Q + 1), C j := by
  rw [bv_dyadic_level_decomposition]
  exact Finset.sum_le_sum hC

/-! ### Type I reduction

For an arithmetic function given by a truncated Dirichlet convolution
`f n = ∑ d ∈ [1, D], d ∣ n, α d * β (n / d)`, the progression condition on
`n = d * m` is reduced to a condition on `m` modulo `q`. When `d` is a unit
modulo `q`, it becomes `m ≡ shift q d * a (mod q)`; the general common-gcd
cancellation is recorded separately. -/

/-- Truncated Type I convolution with outer divisors in `[1, D]`. -/
def typeIConv (α β : ℕ → ℝ) (D n : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 D, if d ∣ n then α d * β (n / d) else 0

/-- The inner progression sum of `β` at a fixed outer divisor `d`, using the
product condition `d * m ≡ a (mod q)`. -/
def typeIInnerSum (β : ℕ → ℝ) (X q a d : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 (X / d), if d * m % q = a % q then β m else 0

/-- The progression sum of the Type I convolution over `n ∈ [1, X]`,
rearranged as a sum over outer divisors. -/
def typeIApSum (α β : ℕ → ℝ) (D X q a : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 D, α d * typeIInnerSum β X q a d

/-- **Exact convolution rearrangement.** The progression sum of
`typeIConv α β D` equals the outer-divisor sum of `α` times the inner
progression sums of `β`, with the product condition `d * m ≡ a (mod q)`. -/
theorem typeI_ap_sum_eq (α β : ℕ → ℝ) (D X q a : ℕ) :
    (∑ n ∈ Finset.Icc 1 X,
        if n % q = a % q then typeIConv α β D n else 0) =
      typeIApSum α β D X q a := by
  unfold typeIConv typeIApSum typeIInnerSum
  have h1 : (∑ n ∈ Finset.Icc 1 X,
        if n % q = a % q then
          ∑ d ∈ Finset.Icc 1 D, if d ∣ n then α d * β (n / d) else 0
        else 0) =
      ∑ n ∈ Finset.Icc 1 X, ∑ d ∈ Finset.Icc 1 D,
        if n % q = a % q ∧ d ∣ n then α d * β (n / d) else 0 := by
    apply Finset.sum_congr rfl
    intro n _
    by_cases hP : n % q = a % q
    · rw [ite_eq_left hP]
      apply Finset.sum_congr rfl
      intro d _
      by_cases hdvd : d ∣ n
      · simp [hP, hdvd]
      · simp [hdvd]
    · simp [hP]
  rw [h1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  have hdpos : 0 < d := by
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    omega
  have hbij : (∑ n ∈ (Finset.Icc 1 X).filter (fun n => d ∣ n),
        if n % q = a % q then α d * β (n / d) else 0) =
      ∑ m ∈ Finset.Icc 1 (X / d),
        if d * m % q = a % q then α d * β m else 0 := by
    refine Finset.sum_bij' (fun n _ => n / d) (fun m _ => d * m) ?_ ?_ ?_ ?_ ?_
    · intro n hn
      rw [Finset.mem_Icc]
      have hnI := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
      have hdvd := (Finset.mem_filter.mp hn).2
      have hle : d ≤ n := Nat.le_of_dvd (by omega) hdvd
      exact ⟨Nat.div_pos hle hdpos, Nat.div_le_div_right hnI.2⟩
    · intro m hm
      rw [Finset.mem_filter, Finset.mem_Icc]
      have hmI := Finset.mem_Icc.mp hm
      refine ⟨⟨?_, ?_⟩, dvd_mul_right d m⟩
      · have hmpos : 0 < m := hmI.1
        have hpos : 0 < d * m := Nat.mul_pos hdpos hmpos
        omega
      · calc
          d * m ≤ d * (X / d) := Nat.mul_le_mul_left d hmI.2
          _ ≤ X := Nat.mul_div_le X d
    · intro n hn
      exact Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2
    · intro m _
      exact Nat.mul_div_cancel_left m hdpos
    · intro n hn
      have hn' : d * (n / d) = n :=
        Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2
      rw [hn']
  have hsplit : (∑ n ∈ Finset.Icc 1 X,
        if n % q = a % q ∧ d ∣ n then α d * β (n / d) else 0) =
      ∑ n ∈ (Finset.Icc 1 X).filter (fun n => d ∣ n),
        if n % q = a % q then α d * β (n / d) else 0 := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    by_cases hdvd : d ∣ n
    · by_cases hP : n % q = a % q <;> simp [hdvd, hP]
    · simp [hdvd]
  rw [hsplit, hbij, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  by_cases hP : d * m % q = a % q <;> simp [hP]

/-- **Unit congruence reduction.** If `d * r ≡ 1 (mod q)`, then
`d * m ≡ a (mod q)` if and only if `m ≡ r * a (mod q)`. -/
lemma typeI_congruence_coprime {q d a r m : ℕ}
    (hdr : (d * r) % q = 1 % q) :
    (d * m) % q = a % q ↔ m % q = (r * a) % q := by
  have h1 : d * r ≡ 1 [MOD q] := hdr
  have hr : r * d ≡ 1 [MOD q] := by
    rw [mul_comm]
    exact h1
  constructor
  · intro h
    have hdm : d * m ≡ a [MOD q] := h
    have h2 : r * (d * m) ≡ r * a [MOD q] := hdm.mul_left r
    have h3 : (r * d) * m ≡ m [MOD q] := by
      simpa using hr.mul_right m
    have h4 : r * (d * m) ≡ m [MOD q] := by
      simpa [mul_assoc] using h3
    exact h4.symm.trans h2
  · intro h
    have hm : m ≡ r * a [MOD q] := h
    have h2 : d * m ≡ d * (r * a) [MOD q] := hm.mul_left d
    have h3 : (d * r) * a ≡ a [MOD q] := by
      simpa using h1.mul_right a
    have h4 : d * (r * a) ≡ a [MOD q] := by
      simpa [mul_assoc] using h3
    exact h2.trans h4

/-- **General congruence cancellation.** Let `g = gcd d q`. If `g ∣ a`, then
`d * m ≡ a (mod q)` is equivalent to
`(d / g) * m ≡ a / g (mod q / g)`, where the common factor `g` has been
cancelled from coefficients and modulus. -/
lemma typeI_congruence_cancel {d q a m : ℕ} (hd : 0 < d)
    (hga : Nat.gcd d q ∣ a) :
    (d * m) % q = a % q ↔
      ((d / Nat.gcd d q) * m) % (q / Nat.gcd d q) =
        (a / Nat.gcd d q) % (q / Nat.gcd d q) := by
  set g := Nat.gcd d q with hg
  have hga' : g ∣ a := by
    rw [hg]
    exact hga
  have hgpos : 0 < g := by
    rw [hg]
    exact Nat.gcd_pos_of_pos_left q hd
  have hgd : g * (d / g) = d := by
    rw [hg]
    exact Nat.mul_div_cancel' (Nat.gcd_dvd_left d q)
  have hgq : g * (q / g) = q := by
    rw [hg]
    exact Nat.mul_div_cancel' (Nat.gcd_dvd_right d q)
  have ha_eq : g * (a / g) = a := Nat.mul_div_cancel' hga'
  have hdm_eq : d * m = g * ((d / g) * m) := by
    conv_lhs => rw [← hgd]
    rw [mul_assoc]
  have hdmq : (d * m) % q = g * (((d / g) * m) % (q / g)) := by
    conv_lhs =>
      rw [hdm_eq]
      rw [← hgq]
    rw [Nat.mul_mod_mul_left]
  have haq : a % q = g * ((a / g) % (q / g)) := by
    conv_lhs =>
      rw [← ha_eq]
      rw [← hgq]
    rw [Nat.mul_mod_mul_left]
  rw [hdmq, haq]
  exact Nat.mul_left_cancel_iff hgpos

/-- **Non-invertible outer divisor.** If `g = gcd d q` does not divide `a`,
then the congruence `d * m ≡ a (mod q)` has no solution. -/
lemma typeI_congruence_none {d q a m : ℕ} (hga : ¬ Nat.gcd d q ∣ a) :
    (d * m) % q ≠ a % q := by
  intro h
  set g := Nat.gcd d q with hg
  have hga' : ¬ g ∣ a := by
    rw [hg]
    exact hga
  apply hga'
  have hgq : g ∣ q := by
    rw [hg]
    exact Nat.gcd_dvd_right d q
  have hgd : g ∣ d := by
    rw [hg]
    exact Nat.gcd_dvd_left d q
  have hgdm : g ∣ d * m := dvd_mul_of_dvd_left hgd m
  have hmod : g ∣ (d * m) % q := by
    have hdecomp : (d * m) % q + q * ((d * m) / q) = d * m :=
      Nat.mod_add_div (d * m) q
    have hqterm : g ∣ q * ((d * m) / q) := dvd_mul_of_dvd_left hgq _
    have hsub : g ∣ d * m - q * ((d * m) / q) := Nat.dvd_sub hgdm hqterm
    have heq : (d * m) % q = d * m - q * ((d * m) / q) := by omega
    rwa [heq]
  have hga_mod : g ∣ a % q := by
    rwa [h] at hmod
  have hqterm : g ∣ q * (a / q) := dvd_mul_of_dvd_left hgq _
  have hsum : g ∣ a % q + q * (a / q) := Nat.dvd_add hga_mod hqterm
  simpa [Nat.mod_add_div] using hsum

/-- The inner progression sum at a unit outer divisor `d` becomes the
progression sum of `β` in the shifted residue class `r * a mod q` whenever
`d * r ≡ 1 (mod q)`. -/
lemma typeIInnerSum_eq_apSum (β : ℕ → ℝ) (X q a d r : ℕ)
    (hdr : (d * r) % q = 1 % q) :
    typeIInnerSum β X q a d =
      ∑ m ∈ Finset.Icc 1 (X / d),
        if m % q = (r * a) % q then β m else 0 := by
  unfold typeIInnerSum
  apply Finset.sum_congr rfl
  intro m _
  have hiff : (d * m) % q = a % q ↔ m % q = (r * a) % q :=
    typeI_congruence_coprime hdr
  by_cases h : (d * m) % q = a % q
  · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
  · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]

/-- The Type I main term attached to a shift function `shift` and an inner
main term `mainTermβ`. The inner residue is the canonical representative
`(shift q d * a) % q`. -/
def typeIMainTerm (α : ℕ → ℝ) (mainTermβ : ℕ → ℕ → ℕ → ℝ)
    (shift : ℕ → ℕ → ℕ) (D X q a : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 D,
    α d * mainTermβ (X / d) q ((shift q d * a) % q)

/-- **Type I error rearrangement.** For `q ≥ 1` and outer divisors `d ∈ [1, D]`
that are units modulo `q` through `shift q d`, the progression error of the
convolution model equals the weighted sum of the inner progression errors of
`β`, with residues `(shift q d * a) % q`. -/
theorem typeI_apError_eq (α β : ℕ → ℝ) (mainTermβ : ℕ → ℕ → ℕ → ℝ)
    (shift : ℕ → ℕ → ℕ) (D X q a : ℕ)
    (hshift : ∀ d ∈ Finset.Icc 1 D, (d * shift q d) % q = 1 % q) :
    apError (typeIConv α β D) (typeIMainTerm α mainTermβ shift D) X q a =
      ∑ d ∈ Finset.Icc 1 D, α d *
        apError β mainTermβ (X / d) q ((shift q d * a) % q) := by
  have hsum : (∑ n ∈ Finset.Icc 1 X,
        if n % q = a % q then typeIConv α β D n else 0) =
      ∑ d ∈ Finset.Icc 1 D, α d *
        ∑ m ∈ Finset.Icc 1 (X / d),
          if m % q = (shift q d * a) % q then β m else 0 := by
    rw [typeI_ap_sum_eq]
    unfold typeIApSum
    apply Finset.sum_congr rfl
    intro d hd
    rw [← typeIInnerSum_eq_apSum β X q a d (shift q d) (hshift d hd)]
  calc
    apError (typeIConv α β D) (typeIMainTerm α mainTermβ shift D) X q a
        = (∑ n ∈ Finset.Icc 1 X,
            if n % q = a % q then typeIConv α β D n else 0) -
          typeIMainTerm α mainTermβ shift D X q a := rfl
    _ = (∑ d ∈ Finset.Icc 1 D, α d *
            ∑ m ∈ Finset.Icc 1 (X / d),
              if m % q = (shift q d * a) % q then β m else 0) -
          ∑ d ∈ Finset.Icc 1 D,
            α d * mainTermβ (X / d) q ((shift q d * a) % q) := by
          rw [hsum]
          rfl
    _ = ∑ d ∈ Finset.Icc 1 D, α d *
          ((∑ m ∈ Finset.Icc 1 (X / d),
              if m % q = (shift q d * a) % q then β m else 0) -
            mainTermβ (X / d) q ((shift q d * a) % q)) := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro d _
          ring
    _ = ∑ d ∈ Finset.Icc 1 D, α d *
          apError β mainTermβ (X / d) q ((shift q d * a) % q) := by
          apply Finset.sum_congr rfl
          intro d _
          rw [apError, Nat.mod_mod]

/-- **Type I distribution-level accumulated bound.** If each pair `(q, d)`
with `q ≤ Q` and `d ≤ D` has a unit inverse `shift q d` modulo `q`, weights
satisfy `|λ q| ≤ L q`, residues `a q` are coprime to `q`, then the weighted
sum of convolution-model errors over `q ≤ Q` is bounded by
`∑ d |α d|` times the accumulated weighted maximal error of `β` at `X / d`. -/
theorem bv_typeI_level_reduction
    (α β : ℕ → ℝ) (mainTermβ : ℕ → ℕ → ℕ → ℝ) (shift : ℕ → ℕ → ℕ)
    (D X Q : ℕ) (lam L : ℕ → ℝ) (a : ℕ → ℕ)
    (hshift : ∀ q ∈ Finset.Icc 1 Q, ∀ d ∈ Finset.Icc 1 D,
      (d * shift q d) % q = 1 % q)
    (hlam : ∀ q ∈ Finset.Icc 1 Q, |lam q| ≤ L q)
    (ha : ∀ q ∈ Finset.Icc 1 Q, Nat.Coprime (a q) q) :
    |∑ q ∈ Finset.Icc 1 Q, lam q *
        apError (typeIConv α β D) (typeIMainTerm α mainTermβ shift D) X q (a q)| ≤
      ∑ d ∈ Finset.Icc 1 D, |α d| *
        ∑ q ∈ Finset.Icc 1 Q, L q * apMaxError β mainTermβ (X / d) q := by
  have hrew : (∑ q ∈ Finset.Icc 1 Q, lam q *
        apError (typeIConv α β D) (typeIMainTerm α mainTermβ shift D) X q (a q)) =
      ∑ d ∈ Finset.Icc 1 D, α d *
        ∑ q ∈ Finset.Icc 1 Q, lam q *
          apError β mainTermβ (X / d) q ((shift q d * a q) % q) := by
    calc
      (∑ q ∈ Finset.Icc 1 Q, lam q *
          apError (typeIConv α β D) (typeIMainTerm α mainTermβ shift D) X q (a q)) =
          ∑ q ∈ Finset.Icc 1 Q, lam q *
            ∑ d ∈ Finset.Icc 1 D, α d *
              apError β mainTermβ (X / d) q ((shift q d * a q) % q) := by
            apply Finset.sum_congr rfl
            intro q hq
            rw [typeI_apError_eq α β mainTermβ shift D X q (a q) (hshift q hq)]
      _ = ∑ q ∈ Finset.Icc 1 Q, ∑ d ∈ Finset.Icc 1 D,
            lam q * (α d * apError β mainTermβ (X / d) q ((shift q d * a q) % q)) := by
            apply Finset.sum_congr rfl
            intro q _
            rw [Finset.mul_sum]
      _ = ∑ d ∈ Finset.Icc 1 D, ∑ q ∈ Finset.Icc 1 Q,
            lam q * (α d * apError β mainTermβ (X / d) q ((shift q d * a q) % q)) :=
            Finset.sum_comm
      _ = ∑ d ∈ Finset.Icc 1 D, α d *
            ∑ q ∈ Finset.Icc 1 Q, lam q *
              apError β mainTermβ (X / d) q ((shift q d * a q) % q) := by
            apply Finset.sum_congr rfl
            intro d _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro q _
            ring
  rw [hrew]
  calc
    |∑ d ∈ Finset.Icc 1 D, α d *
        ∑ q ∈ Finset.Icc 1 Q, lam q *
          apError β mainTermβ (X / d) q ((shift q d * a q) % q)|
        ≤ ∑ d ∈ Finset.Icc 1 D, |α d *
            ∑ q ∈ Finset.Icc 1 Q, lam q *
              apError β mainTermβ (X / d) q ((shift q d * a q) % q)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ d ∈ Finset.Icc 1 D, |α d| *
          |∑ q ∈ Finset.Icc 1 Q, lam q *
            apError β mainTermβ (X / d) q ((shift q d * a q) % q)| := by
          apply Finset.sum_congr rfl
          intro d _
          rw [abs_mul]
    _ ≤ ∑ d ∈ Finset.Icc 1 D, |α d| *
          ∑ q ∈ Finset.Icc 1 Q, L q * apMaxError β mainTermβ (X / d) q := by
          apply Finset.sum_le_sum
          intro d hd
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          refine bv_weighted_remainder_bound β mainTermβ (X / d) Q lam L
            (fun q => (shift q d * a q) % q) hlam ?_ ?_
          · intro q hq
            have hsh := hshift q hq d hd
            have hcop_shift : Nat.Coprime (shift q d) q := by
              apply Nat.coprime_of_mul_modEq_one d
              rw [mul_comm]
              exact hsh
            exact coprime_mod (hcop_shift.mul_left (ha q hq))
          · intro q _
            rw [Nat.mod_mod]

/-- Constant specialization of `bv_typeI_level_reduction`: if `|λ q| ≤ C`,
the inner accumulated weighted error becomes `C * bvAverageError` for `β`. -/
theorem bv_typeI_level_reduction_const
    (α β : ℕ → ℝ) (mainTermβ : ℕ → ℕ → ℕ → ℝ) (shift : ℕ → ℕ → ℕ)
    (D X Q : ℕ) (lam : ℕ → ℝ) (a : ℕ → ℕ) (C : ℝ)
    (hshift : ∀ q ∈ Finset.Icc 1 Q, ∀ d ∈ Finset.Icc 1 D,
      (d * shift q d) % q = 1 % q)
    (hlam : ∀ q ∈ Finset.Icc 1 Q, |lam q| ≤ C)
    (ha : ∀ q ∈ Finset.Icc 1 Q, Nat.Coprime (a q) q) :
    |∑ q ∈ Finset.Icc 1 Q, lam q *
        apError (typeIConv α β D) (typeIMainTerm α mainTermβ shift D) X q (a q)| ≤
      ∑ d ∈ Finset.Icc 1 D, |α d| * (C * bvAverageError β mainTermβ (X / d) Q) := by
  refine (bv_typeI_level_reduction α β mainTermβ shift D X Q lam
    (fun _ => C) a hshift hlam ha).trans ?_
  apply Finset.sum_le_sum
  intro d _
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [bvAverageError, Finset.mul_sum]

/-! ### Weighted Cauchy–Schwarz transfer -/

/-- Weighted `L¹` error of a chosen residue family `a`. -/
def bvWeightedL1Error (f : ℕ → ℝ) (mainTerm : ℕ → ℕ → ℕ → ℝ)
    (X Q : ℕ) (w : ℕ → ℝ) (a : ℕ → ℕ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 Q, w q * |apError f mainTerm X q (a q)|

/-- Weighted `L²` energy (mean-square error) of a chosen residue family `a`. -/
def bvWeightedL2Energy (f : ℕ → ℝ) (mainTerm : ℕ → ℕ → ℕ → ℝ)
    (X Q : ℕ) (w : ℕ → ℝ) (a : ℕ → ℕ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 Q, w q * (apError f mainTerm X q (a q)) ^ 2

/-- **Weighted Cauchy–Schwarz `L¹`/`L²` transfer.** For nonnegative weights
`w` and any residue family `a`, the square of the weighted `L¹` error sum is
at most the total weight times the weighted `L²` energy. This is the finite
form of the passage from an average-bounded weighted error sum to a
Barban–Davenport–Halberstam-type mean-square variance. -/
theorem bv_cauchy_schwarz_l2_transfer (f : ℕ → ℝ)
    (mainTerm : ℕ → ℕ → ℕ → ℝ) (X Q : ℕ) (w : ℕ → ℝ) (a : ℕ → ℕ)
    (hw : ∀ q ∈ Finset.Icc 1 Q, 0 ≤ w q) :
    (bvWeightedL1Error f mainTerm X Q w a) ^ 2 ≤
      (∑ q ∈ Finset.Icc 1 Q, w q) * bvWeightedL2Energy f mainTerm X Q w a := by
  let e : ℕ → ℝ := fun q => apError f mainTerm X q (a q)
  let u : ℕ → ℝ := fun q => Real.sqrt (w q)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 Q) u
    (fun q => u q * |e q|)
  have hL : (∑ q ∈ Finset.Icc 1 Q, u q * (u q * |e q|)) =
      bvWeightedL1Error f mainTerm X Q w a := by
    unfold bvWeightedL1Error
    apply Finset.sum_congr rfl
    intro q hq
    have hsq : u q * u q = w q := by
      dsimp only [u]
      rw [← pow_two]
      exact Real.sq_sqrt (hw q hq)
    calc
      u q * (u q * |e q|) = (u q * u q) * |e q| := by ring
      _ = w q * |e q| := by rw [hsq]
  have hR1 : (∑ q ∈ Finset.Icc 1 Q, u q ^ 2) =
      ∑ q ∈ Finset.Icc 1 Q, w q := by
    apply Finset.sum_congr rfl
    intro q hq
    dsimp only [u]
    exact Real.sq_sqrt (hw q hq)
  have hR2 : (∑ q ∈ Finset.Icc 1 Q, (u q * |e q|) ^ 2) =
      bvWeightedL2Energy f mainTerm X Q w a := by
    unfold bvWeightedL2Energy
    apply Finset.sum_congr rfl
    intro q hq
    have hsq : u q ^ 2 = w q := by
      dsimp only [u]
      exact Real.sq_sqrt (hw q hq)
    calc
      (u q * |e q|) ^ 2 = u q ^ 2 * |e q| ^ 2 := by ring
      _ = w q * (e q) ^ 2 := by rw [hsq, sq_abs]
  rw [hL, hR1, hR2] at hcs
  simpa [e] using hcs

/-- Square-root form of `bv_cauchy_schwarz_l2_transfer`: the weighted `L¹`
error is bounded by the square root of total weight times weighted `L²`
energy. -/
theorem bv_l1_le_sqrt_l2 (f : ℕ → ℝ)
    (mainTerm : ℕ → ℕ → ℕ → ℝ) (X Q : ℕ) (w : ℕ → ℝ) (a : ℕ → ℕ)
    (hw : ∀ q ∈ Finset.Icc 1 Q, 0 ≤ w q) :
    bvWeightedL1Error f mainTerm X Q w a ≤
      Real.sqrt ((∑ q ∈ Finset.Icc 1 Q, w q) *
        bvWeightedL2Energy f mainTerm X Q w a) := by
  apply Real.le_sqrt_of_sq_le
  exact bv_cauchy_schwarz_l2_transfer f mainTerm X Q w a hw

/-- Unit-weight specialization: the unweighted `L¹` error sum is at most the
square root of `Q` times the unweighted `L²` energy. -/
theorem bv_l1_le_sqrt_card_mul_l2 (f : ℕ → ℝ)
    (mainTerm : ℕ → ℕ → ℕ → ℝ) (X Q : ℕ) (a : ℕ → ℕ) :
    (∑ q ∈ Finset.Icc 1 Q, |apError f mainTerm X q (a q)|) ≤
      Real.sqrt ((Q : ℝ) *
        ∑ q ∈ Finset.Icc 1 Q, (apError f mainTerm X q (a q)) ^ 2) := by
  have h := bv_l1_le_sqrt_l2 f mainTerm X Q (fun _ => 1) a (fun _ _ => by norm_num)
  have hcard : (∑ q ∈ Finset.Icc 1 Q, (1 : ℝ)) = (Q : ℝ) := by
    rw [Finset.sum_const, Nat.card_Icc]
    norm_num
  simpa [bvWeightedL1Error, bvWeightedL2Energy, hcard] using h

end

end GoldbachCircleToolkit.BombieriVinogradovLevel
