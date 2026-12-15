/-
Inverse-square sums over separated real point sets.

For real points `x 0, ..., x (n-1)` with `δ ≤ x 0` and gaps `x j - x i ≥ δ` for `i < j`, the
reciprocal-square sum is at most `π² / (6 δ²)`.  A finite `δ`-separated set `S` of reals inside
`[δ, ∞)` satisfies the same bound, and a `δ`-separated set that merely avoids `(-δ, δ)`
satisfies `∑ 1 / x² ≤ π² / (3 δ²)`.  Each term is compared with the lattice term `δ (i + 1)`,
and the incomplete sum `∑_{k < n} 1 / (k + 1)²` is bounded by `π² / 6` (`hasSum_zeta_two`) or
by the elementary constant `2` (`sum_Ioo_inv_sq_le`).

Main theorems:
  - `ordered_separated_inverse_squares` (ordered points), `positive_set_inverse_squares`
    (set in `[δ, ∞)`), `separated_set_inverse_squares` (two-sided);
  - constant-pluggable forms `*_of_bound`, elementary-constant forms `*_le_two` and
    `*_le_four`, and weighted forms `*_weighted` with weights in `[0, 1]`.

Attribution and provenance.  The three headline statements, the auxiliary lemmas
`ordered_separated_lower` and `finite_positive_inverse_squares`, and the core of their proofs
are adapted from `lean/Conjectures/Goldbach/CosetBlockModelL1.lean`, lines 4757–4885, of the
repository CGandGameEngineLearner/goldbach-proofs at commit 1e0dc60e (Apache-2.0), where they
sit in the namespace `OAI.Ostmann` behind the markers `-- Upstream module SeparatedInverseSquares`
and `-- Upstream module SeparatedSetSquares`.  Those lines carry no notice of their own; the
section of the upstream file that contains them opens with the notice, reproduced verbatim:

    The sharp separated additive large sieve and its auxiliary proofs are adapted from
    OpenAI, openai/math, revision 3344da59991ed94f9ba711217b29c1d760badfa6,
    lean/OAI/NumberTheory/Ostmann/Preliminaries (Apache License 2.0).

and the upstream file header says, verbatim:

    The general finite estimates below are from DFQDZZ, goldbach-proofs PR #316,
    revision e4ab24712555ae8c2c926adf19d368a9fb392c35 (Apache-2.0).

The constant-pluggable, elementary-constant and weighted forms, and the reorganisation of the
set-level proofs around `sum_orderEmbOfFin`, are new; see
docs/attribution.d/SeparatedInverseSquareKit.md for the statement-by-statement account.

Depends only on Mathlib; the only axioms used are `propext`, `Classical.choice` and
`Quot.sound`.
-/
import Mathlib

namespace GoldbachCircleToolkit.SeparatedInverseSquare

/-! ## Ordered separated points -/

/-- For points `x 0 ≤ x 1 ≤ ...` starting at `δ` or above, with every gap `x j - x i` (`i < j`)
at least `δ`, the point of index `i` is at least `δ (i + 1)`. -/
theorem ordered_separated_lower {n : ℕ} (x : Fin n → ℝ) (δ : ℝ)
    (hfirst : ∀ i, δ ≤ x i)
    (hgap : ∀ i j, i < j → δ ≤ x j - x i) :
    ∀ i, δ * (i.val + 1) ≤ x i := by
  have hi : ∀ k : ℕ, ∀ hk : k < n, δ * ((k : ℝ) + 1) ≤ x ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro hk; simpa using hfirst ⟨0, hk⟩
    | succ k ih =>
      intro hk
      have hp := ih (by omega)
      have hg := hgap ⟨k, by omega⟩ ⟨k + 1, hk⟩ (by simp)
      push_cast
      linarith
  intro i
  exact hi i.val i.isLt

/-- The incomplete sum of reciprocal squares, reindexed: `∑_{i < n} 1 / (i + 1)²` is the sum of
`1 / j²` over `j < n + 1` (the `j = 0` term vanishes). -/
theorem finite_positive_inverse_squares_eq (n : ℕ) :
    (∑ i : Fin n, 1 / ((i.val : ℝ) + 1) ^ 2) =
      ∑ j ∈ Finset.range (n + 1), 1 / (j : ℝ) ^ 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => 1 / ((j : ℝ) + 1) ^ 2) n,
    Finset.sum_range_succ']
  simp

/-- The incomplete sum of reciprocal squares `∑_{i < n} 1 / (i + 1)²` is at most `π² / 6`, the
total mass of the zeta-two series (`hasSum_zeta_two`). -/
theorem finite_positive_inverse_squares (n : ℕ) :
    (∑ i : Fin n, 1 / ((i.val : ℝ) + 1) ^ 2) ≤ Real.pi ^ 2 / 6 := by
  rw [finite_positive_inverse_squares_eq, ← hasSum_zeta_two.tsum_eq]
  exact hasSum_zeta_two.summable.sum_le_tsum _ (fun j _ => by positivity)

/-- Elementary constant for the incomplete sum: `∑_{i < n} 1 / (i + 1)² ≤ 2`, from
`sum_Ioo_inv_sq_le`; no value of `π` enters.  In the form over `Finset.range n` the same bound
is `GoldbachCircleToolkit.DIProposition3Oscillatory.sum_range_shift_inv_sq_le_two`; that module
is not imported here, so the two-line proof is repeated, and the lemma is kept private so that
the module does not publish a second name for it. -/
private theorem finite_positive_inverse_squares_le_two (n : ℕ) :
    (∑ i : Fin n, 1 / ((i.val : ℝ) + 1) ^ 2) ≤ 2 := by
  have hsub : Finset.Ioo 0 (n + 1) ⊆ Finset.range (n + 1) :=
    fun j hj => Finset.mem_range.mpr (Finset.mem_Ioo.mp hj).2
  rw [finite_positive_inverse_squares_eq, ← Finset.sum_subset hsub]
  · simp only [one_div]
    exact le_trans (sum_Ioo_inv_sq_le 0 (n + 1)) (by norm_num)
  · intro j hj1 hj2
    have hj0 : j = 0 := by
      have h1 : j < n + 1 := Finset.mem_range.mp hj1
      simp only [Finset.mem_Ioo, not_and, not_lt] at hj2
      omega
    simp [hj0]

/-- Each term of a separated inverse-square sum is at most `δ⁻²` times the lattice term
`1 / (i + 1)²`. -/
theorem one_div_sq_le_of_ordered_separated {n : ℕ} (x : Fin n → ℝ) (δ : ℝ)
    (hδ : 0 < δ) (hfirst : ∀ i, δ ≤ x i)
    (hgap : ∀ i j, i < j → δ ≤ x j - x i) (i : Fin n) :
    1 / (x i) ^ 2 ≤ (δ ^ 2)⁻¹ * (1 / ((i.val : ℝ) + 1) ^ 2) := by
  have hx := ordered_separated_lower x δ hfirst hgap
  have hs : (δ * ((i.val : ℝ) + 1)) ^ 2 ≤ (x i) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (hx i) 2
  calc
    _ ≤ 1 / (δ * ((i.val : ℝ) + 1)) ^ 2 := one_div_le_one_div_of_le (by positivity) hs
    _ = _ := by simp only [mul_pow, one_div, mul_inv]

/-- Constant-pluggable form of `ordered_separated_inverse_squares`: any constant `C` that
bounds every incomplete sum `∑_{i < m} 1 / (i + 1)²` gives `∑ 1 / x i² ≤ C / δ²`. -/
theorem ordered_separated_inverse_squares_of_bound {n : ℕ} (x : Fin n → ℝ) (δ : ℝ) (C : ℝ)
    (hδ : 0 < δ) (hfirst : ∀ i, δ ≤ x i)
    (hgap : ∀ i j, i < j → δ ≤ x j - x i)
    (hC : ∀ m : ℕ, ∑ i : Fin m, 1 / ((i.val : ℝ) + 1) ^ 2 ≤ C) :
    (∑ i, 1 / (x i) ^ 2) ≤ C / δ ^ 2 := by
  have hb : ∀ i : Fin n,
      1 / (x i) ^ 2 ≤ (δ ^ 2)⁻¹ * (1 / ((i.val : ℝ) + 1) ^ 2) :=
    one_div_sq_le_of_ordered_separated x δ hδ hfirst hgap
  calc
    _ ≤ ∑ i : Fin n, (δ ^ 2)⁻¹ * (1 / ((i.val : ℝ) + 1) ^ 2) :=
      Finset.sum_le_sum (fun i _ => hb i)
    _ = (δ ^ 2)⁻¹ * ∑ i : Fin n, 1 / ((i.val : ℝ) + 1) ^ 2 := (Finset.mul_sum _ _ _).symm
    _ ≤ (δ ^ 2)⁻¹ * C := mul_le_mul_of_nonneg_left (hC n) (by positivity)
    _ = _ := by ring

/-- One-sided inverse-square estimate: for points in `[δ, ∞)` whose consecutive gaps (in index
order) are at least `δ`, `∑ 1 / x i² ≤ π² / (6 δ²)`. -/
theorem ordered_separated_inverse_squares {n : ℕ} (x : Fin n → ℝ) (δ : ℝ)
    (hδ : 0 < δ) (hfirst : ∀ i, δ ≤ x i)
    (hgap : ∀ i j, i < j → δ ≤ x j - x i) :
    (∑ i, 1 / (x i) ^ 2) ≤ Real.pi ^ 2 / (6 * δ ^ 2) := by
  have h := ordered_separated_inverse_squares_of_bound x δ (Real.pi ^ 2 / 6) hδ hfirst hgap
    finite_positive_inverse_squares
  rw [div_div] at h
  exact h

/-- Elementary-constant form of `ordered_separated_inverse_squares`: `∑ 1 / x i² ≤ 2 / δ²`,
with the constant `2` of `sum_Ioo_inv_sq_le` in place of `π² / 6`. -/
theorem ordered_separated_inverse_squares_le_two {n : ℕ} (x : Fin n → ℝ) (δ : ℝ)
    (hδ : 0 < δ) (hfirst : ∀ i, δ ≤ x i)
    (hgap : ∀ i j, i < j → δ ≤ x j - x i) :
    (∑ i, 1 / (x i) ^ 2) ≤ 2 / δ ^ 2 :=
  ordered_separated_inverse_squares_of_bound x δ 2 hδ hfirst hgap
    finite_positive_inverse_squares_le_two

/-- Weighted form of `ordered_separated_inverse_squares`: weights in `[0, 1]` do not increase
the sum, `∑ w i / x i² ≤ π² / (6 δ²)`. -/
theorem ordered_separated_inverse_squares_weighted {n : ℕ} (x : Fin n → ℝ) (δ : ℝ)
    (w : Fin n → ℝ)
    (hδ : 0 < δ) (hfirst : ∀ i, δ ≤ x i)
    (hgap : ∀ i j, i < j → δ ≤ x j - x i)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1) :
    (∑ i, w i / (x i) ^ 2) ≤ Real.pi ^ 2 / (6 * δ ^ 2) := by
  have hb : ∀ i : Fin n,
      1 / (x i) ^ 2 ≤ (δ ^ 2)⁻¹ * (1 / ((i.val : ℝ) + 1) ^ 2) :=
    one_div_sq_le_of_ordered_separated x δ hδ hfirst hgap
  have hterm : ∀ i : Fin n,
      w i / (x i) ^ 2 ≤ (δ ^ 2)⁻¹ * (1 / ((i.val : ℝ) + 1) ^ 2) := by
    intro i
    have hnonneg : 0 ≤ (δ ^ 2)⁻¹ * (1 / ((i.val : ℝ) + 1) ^ 2) := by positivity
    calc
      w i / (x i) ^ 2 = w i * (1 / (x i) ^ 2) := by rw [one_div, div_eq_mul_inv]
      _ ≤ w i * ((δ ^ 2)⁻¹ * (1 / ((i.val : ℝ) + 1) ^ 2)) := mul_le_mul_of_nonneg_left (hb i) (hw i)
      _ ≤ 1 * ((δ ^ 2)⁻¹ * (1 / ((i.val : ℝ) + 1) ^ 2)) :=
        mul_le_mul_of_nonneg_right (hw1 i) hnonneg
      _ = _ := by ring
  calc
    _ ≤ ∑ i : Fin n, (δ ^ 2)⁻¹ * (1 / ((i.val : ℝ) + 1) ^ 2) :=
      Finset.sum_le_sum (fun i _ => hterm i)
    _ = (δ ^ 2)⁻¹ * ∑ i : Fin n, 1 / ((i.val : ℝ) + 1) ^ 2 := (Finset.mul_sum _ _ _).symm
    _ ≤ (δ ^ 2)⁻¹ * (Real.pi ^ 2 / 6) :=
      mul_le_mul_of_nonneg_left (finite_positive_inverse_squares n) (by positivity)
    _ = _ := by ring

/-! ## Finite separated sets -/

/-- Summing over a finite set in a linear order is summing along its order embedding. -/
theorem sum_orderEmbOfFin {α : Type*} [LinearOrder α] {M : Type*} [AddCommMonoid M]
    (S : Finset α) (f : α → M) :
    (∑ x ∈ S, f x) = ∑ i : Fin S.card, f (S.orderEmbOfFin rfl i) := by
  classical
  conv_lhs => rw [← S.image_orderEmbOfFin_univ rfl]
  rw [Finset.sum_image]
  exact fun i _ j _ hij => (S.orderEmbOfFin rfl).injective hij

/-- The order embedding of a finite set of reals that all lie in `[δ, ∞)` lands in `[δ, ∞)`. -/
theorem orderEmbOfFin_first (S : Finset ℝ) (δ : ℝ) (hfirst : ∀ x ∈ S, δ ≤ x)
    (i : Fin S.card) :
    δ ≤ S.orderEmbOfFin rfl i :=
  hfirst _ (S.orderEmbOfFin_mem rfl i)

/-- Consecutive points of the order embedding of a `δ`-separated finite set of reals are at
least `δ` apart. -/
theorem orderEmbOfFin_gap (S : Finset ℝ) (δ : ℝ)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ |x - y|) (i j : Fin S.card) (hij : i < j) :
    δ ≤ S.orderEmbOfFin rfl j - S.orderEmbOfFin rfl i := by
  have hij' : S.orderEmbOfFin rfl i < S.orderEmbOfFin rfl j := (S.orderEmbOfFin rfl).strictMono hij
  have hh := hsep _ (S.orderEmbOfFin_mem rfl j) _ (S.orderEmbOfFin_mem rfl i) (ne_of_gt hij')
  rwa [abs_of_pos (sub_pos.mpr hij')] at hh

/-- Constant-pluggable form of `positive_set_inverse_squares`: any constant `C` that bounds
every incomplete sum `∑_{i < m} 1 / (i + 1)²` gives `∑_{x ∈ S} 1 / x² ≤ C / δ²` for every finite
`δ`-separated set `S ⊆ [δ, ∞)`. -/
theorem positive_set_inverse_squares_of_bound (S : Finset ℝ) (δ : ℝ) (C : ℝ) (hδ : 0 < δ)
    (hfirst : ∀ x ∈ S, δ ≤ x)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ |x - y|)
    (hC : ∀ m : ℕ, ∑ i : Fin m, 1 / ((i.val : ℝ) + 1) ^ 2 ≤ C) :
    (∑ x ∈ S, 1 / x ^ 2) ≤ C / δ ^ 2 := by
  rw [sum_orderEmbOfFin S (fun x : ℝ => 1 / x ^ 2)]
  exact ordered_separated_inverse_squares_of_bound (fun i => S.orderEmbOfFin rfl i) δ C hδ
    (orderEmbOfFin_first S δ hfirst) (orderEmbOfFin_gap S δ hsep) hC

/-- Inverse-square estimate for a finite `δ`-separated set of reals inside `[δ, ∞)`:
`∑_{x ∈ S} 1 / x² ≤ π² / (6 δ²)`.  The other inverse-square bounds on `main` concern
different sums: `GoldbachCircleToolkit.TotientReciprocalTail.sum_inv_sq_filter_dvd_le`
(multiples of a fixed integer in an interval) and
`GoldbachCircleToolkit.EulerProductSecondOrder.sum_one_div_sq_le_one` (integers at least two). -/
theorem positive_set_inverse_squares (S : Finset ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hfirst : ∀ x ∈ S, δ ≤ x)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ |x - y|) :
    (∑ x ∈ S, 1 / x ^ 2) ≤ Real.pi ^ 2 / (6 * δ ^ 2) := by
  have h := positive_set_inverse_squares_of_bound S δ (Real.pi ^ 2 / 6) hδ hfirst hsep
    finite_positive_inverse_squares
  rw [div_div] at h
  exact h

/-- Elementary-constant form of `positive_set_inverse_squares`: `∑_{x ∈ S} 1 / x² ≤ 2 / δ²`. -/
theorem positive_set_inverse_squares_le_two (S : Finset ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hfirst : ∀ x ∈ S, δ ≤ x)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ |x - y|) :
    (∑ x ∈ S, 1 / x ^ 2) ≤ 2 / δ ^ 2 :=
  positive_set_inverse_squares_of_bound S δ 2 hδ hfirst hsep
    finite_positive_inverse_squares_le_two

/-- Weighted form of `positive_set_inverse_squares`: for weights in `[0, 1]`,
`∑_{x ∈ S} w x / x² ≤ π² / (6 δ²)`. -/
theorem positive_set_inverse_squares_weighted (S : Finset ℝ) (δ : ℝ) (w : ℝ → ℝ) (hδ : 0 < δ)
    (hfirst : ∀ x ∈ S, δ ≤ x)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ |x - y|)
    (hw : ∀ x ∈ S, 0 ≤ w x) (hw1 : ∀ x ∈ S, w x ≤ 1) :
    (∑ x ∈ S, w x / x ^ 2) ≤ Real.pi ^ 2 / (6 * δ ^ 2) := by
  rw [sum_orderEmbOfFin S (fun x : ℝ => w x / x ^ 2)]
  exact ordered_separated_inverse_squares_weighted (fun i => S.orderEmbOfFin rfl i) δ
    (fun i => w (S.orderEmbOfFin rfl i)) hδ (orderEmbOfFin_first S δ hfirst)
    (orderEmbOfFin_gap S δ hsep)
    (fun i => hw _ (S.orderEmbOfFin_mem rfl i)) (fun i => hw1 _ (S.orderEmbOfFin_mem rfl i))

/-- Constant-pluggable form of `separated_set_inverse_squares`: if `C` bounds every incomplete
sum `∑_{i < m} 1 / (i + 1)²`, then every finite `δ`-separated set of reals avoiding `(-δ, δ)`
satisfies `∑_{x ∈ S} 1 / x² ≤ 2 C / δ²`, the one-sided bound on each side of zero. -/
theorem separated_set_inverse_squares_of_bound (S : Finset ℝ) (δ : ℝ) (C : ℝ) (hδ : 0 < δ)
    (hfirst : ∀ x ∈ S, δ ≤ |x|)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ |x - y|)
    (hC : ∀ m : ℕ, ∑ i : Fin m, 1 / ((i.val : ℝ) + 1) ^ 2 ≤ C) :
    (∑ x ∈ S, 1 / x ^ 2) ≤ 2 * C / δ ^ 2 := by
  classical
  let P := S.filter (fun x => 0 < x)
  let N := S.filter (fun x => ¬0 < x)
  let R := N.image (fun x => -x)
  have hP := positive_set_inverse_squares_of_bound P δ C hδ
    (fun x hx => by
      have h := Finset.mem_filter.mp hx
      simpa only [abs_of_pos h.2] using hfirst x h.1)
    (fun x hx y hy hxy => hsep x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hxy)
    hC
  have hRfirst (x : ℝ) (hx : x ∈ R) : δ ≤ x := by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    have hy' := Finset.mem_filter.mp hy
    simpa only [abs_of_nonpos (le_of_not_gt hy'.2)] using hfirst y hy'.1
  have hRsep (x : ℝ) (hx : x ∈ R) (y : ℝ) (hy : y ∈ R) (hxy : x ≠ y) : δ ≤ |x - y| := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    have hh := hsep a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
      (fun hab => hxy (congrArg Neg.neg hab))
    simpa only [neg_sub_neg, abs_sub_comm] using hh
  have hR := positive_set_inverse_squares_of_bound R δ C hδ hRfirst hRsep hC
  have hsum : (∑ x ∈ P, 1 / x ^ 2) + (∑ x ∈ N, 1 / x ^ 2) = ∑ x ∈ S, 1 / x ^ 2 :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  have he : (∑ x ∈ R, 1 / x ^ 2) = ∑ x ∈ N, 1 / x ^ 2 := by
    rw [Finset.sum_image]
    · simp
    · exact fun _ _ _ _ hab => neg_injective hab
  rw [he] at hR
  rw [← hsum]
  have hid : 2 * C / δ ^ 2 = C / δ ^ 2 + C / δ ^ 2 := by ring
  rw [hid]
  linarith [hP, hR]

/-- Inverse-square estimate for a finite `δ`-separated set of reals avoiding `(-δ, δ)`:
`∑_{x ∈ S} 1 / x² ≤ π² / (3 δ²)`, twice the one-sided bound.  For the sum against a fixed
point of a separated set see `GoldbachCircleToolkit.Red2Tools.local_spacing_right_inv_sq_sum_le`
(constant `2`, locally varying gaps); for a Gaussian weight on a separated set see
`GoldbachCircleToolkit.DIHybridLargeSieve.gaussian_separated_row_sum`. -/
theorem separated_set_inverse_squares (S : Finset ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hfirst : ∀ x ∈ S, δ ≤ |x|)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ |x - y|) :
    (∑ x ∈ S, 1 / x ^ 2) ≤ Real.pi ^ 2 / (3 * δ ^ 2) := by
  have h := separated_set_inverse_squares_of_bound S δ (Real.pi ^ 2 / 6) hδ hfirst hsep
    finite_positive_inverse_squares
  rw [show 2 * (Real.pi ^ 2 / 6) / δ ^ 2 = Real.pi ^ 2 / (3 * δ ^ 2) by ring] at h
  exact h

/-- Elementary-constant form of `separated_set_inverse_squares`: `∑_{x ∈ S} 1 / x² ≤ 4 / δ²`. -/
theorem separated_set_inverse_squares_le_four (S : Finset ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hfirst : ∀ x ∈ S, δ ≤ |x|)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ |x - y|) :
    (∑ x ∈ S, 1 / x ^ 2) ≤ 4 / δ ^ 2 := by
  have h := separated_set_inverse_squares_of_bound S δ 2 hδ hfirst hsep
    finite_positive_inverse_squares_le_two
  rw [show 2 * 2 / δ ^ 2 = (4 : ℝ) / δ ^ 2 by norm_num] at h
  exact h

/-- Weighted form of `separated_set_inverse_squares`: for weights in `[0, 1]`,
`∑_{x ∈ S} w x / x² ≤ π² / (3 δ²)`. -/
theorem separated_set_inverse_squares_weighted (S : Finset ℝ) (δ : ℝ) (w : ℝ → ℝ) (hδ : 0 < δ)
    (hfirst : ∀ x ∈ S, δ ≤ |x|)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ |x - y|)
    (hw : ∀ x ∈ S, 0 ≤ w x) (hw1 : ∀ x ∈ S, w x ≤ 1) :
    (∑ x ∈ S, w x / x ^ 2) ≤ Real.pi ^ 2 / (3 * δ ^ 2) := by
  classical
  let P := S.filter (fun x => 0 < x)
  let N := S.filter (fun x => ¬0 < x)
  let R := N.image (fun x => -x)
  have hP := positive_set_inverse_squares_weighted P δ w hδ
    (fun x hx => by
      have h := Finset.mem_filter.mp hx
      simpa only [abs_of_pos h.2] using hfirst x h.1)
    (fun x hx y hy hxy => hsep x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hxy)
    (fun x hx => hw x (Finset.mem_filter.mp hx).1)
    (fun x hx => hw1 x (Finset.mem_filter.mp hx).1)
  have hRfirst (x : ℝ) (hx : x ∈ R) : δ ≤ x := by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    have hy' := Finset.mem_filter.mp hy
    simpa only [abs_of_nonpos (le_of_not_gt hy'.2)] using hfirst y hy'.1
  have hRsep (x : ℝ) (hx : x ∈ R) (y : ℝ) (hy : y ∈ R) (hxy : x ≠ y) : δ ≤ |x - y| := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    have hh := hsep a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
      (fun hab => hxy (congrArg Neg.neg hab))
    simpa only [neg_sub_neg, abs_sub_comm] using hh
  have hRw (x : ℝ) (hx : x ∈ R) : 0 ≤ w (-x) := by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    simpa using hw y (Finset.mem_filter.mp hy).1
  have hRw1 (x : ℝ) (hx : x ∈ R) : w (-x) ≤ 1 := by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    simpa using hw1 y (Finset.mem_filter.mp hy).1
  have hR := positive_set_inverse_squares_weighted R δ (fun x => w (-x)) hδ hRfirst hRsep hRw hRw1
  have hsum : (∑ x ∈ P, w x / x ^ 2) + (∑ x ∈ N, w x / x ^ 2) = ∑ x ∈ S, w x / x ^ 2 :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  have he : (∑ x ∈ R, w (-x) / x ^ 2) = ∑ x ∈ N, w x / x ^ 2 := by
    rw [Finset.sum_image]
    · simp
    · exact fun _ _ _ _ hab => neg_injective hab
  rw [he] at hR
  rw [← hsum, show Real.pi ^ 2 / (3 * δ ^ 2) = 2 * (Real.pi ^ 2 / (6 * δ ^ 2)) by ring]
  linarith

end GoldbachCircleToolkit.SeparatedInverseSquare
