import Mathlib

/-!
# Monic polynomials over a field, parametrised by their coefficients

A monic polynomial of degree `n` over `F` is fixed by its `n` lower coefficients.  Writing it as
`polyOf n c = X ^ n + ∑ i, C (c i) * X ^ i` turns statements about *all* monic polynomials of a
given degree into statements about the coefficient vectors `c : Fin n → F`, where they are finite
sums.  Upstream tasks in `CGandGameEngineLearner/goldbach-proofs` carry this parametrisation as a
private preamble: a scan of `lean/Conjectures` there finds `polyOf` defined independently in 48
tasks, `polyOf_monic`, `polyOf_natDegree` and `polyOf_coeff_lt` in 46 each, `polyOf_injective` in
47, `polyOf_eval_zero` in 39, and the sets `MD` and `MDle` with `card_MD` in 36 each.  This
module states it once.

* `polyOf`, `polyOf_coeff_lt`, `polyOf_coeff_self`, `polyOf_coeff_gt`: the parametrisation and
  its coefficients;
* `tail_natDegree_le`, `tail_natDegree_lt`, `polyOf_natDegree`, `polyOf_monic`,
  `polyOf_ne_zero`, `polyOf_injective`, `polyOf_of_monic`, `polyOf_eq_iff_coeff`: degree, monicity,
  and that `polyOf n` is a bijection onto the monic polynomials of degree `n`;
* `polyOf_eval_zero`, `polyOf_zero`, `polyOf_one`: evaluations and the first two degrees;
* `MD`, `mem_MD`, `MD_zero`, `card_MD`, `sum_MD`, `prod_MD`, `disjoint_MD`: the monic polynomials
  of degree `n` as a `Finset`, with `q ^ n` elements, and sums over them reindexed by coefficients;
* `MDle`, `mem_MDle`, `MDle_mono`, `sum_MDle`, `MDle_zero`: the monic polynomials of degree at
  most `n`, split by degree;
* `geom_sum_pred_mul`, `card_MDle`, `card_MDle_mul`, `card_MDle_mul_int`, `card_MDle_rat`: their
  number, as a geometric sum and in closed form.

Everything is elementary algebra over a field; `Fintype F` is assumed only from `MD` on.

## Attribution

**Adapted** from the upstream task repository `CGandGameEngineLearner/goldbach-proofs`
(Apache-2.0).  The definitions `polyOf`, `MD` and `MDle` and the statements of
`polyOf_coeff_lt`, `tail_natDegree_le`, `tail_natDegree_lt`, `polyOf_monic`, `polyOf_natDegree`,
`polyOf_ne_zero`, `polyOf_injective`, `polyOf_of_monic`, `polyOf_eval_zero`, `MD`, `mem_MD`,
`MD_zero`, `card_MD`, `MDle`, `mem_MDle`, `MDle_mono`, `sum_MDle` and `MDle_zero` are those of the
preamble that `lean/Conjectures/TwinPrimes/FqLiouvilleCosetVariance.lean` (namespace `Wave151A`)
and forty-odd sibling files repeat.  About half of the proofs here are the same one- or two-line
applications of Mathlib lemmas that upstream uses; the others were rewritten, mostly because
`if_pos`, `if_neg`, `dif_pos` and `dif_neg` are deprecated in this Mathlib.
`docs/attribution.d/MonicPolynomialParamKit.md` says which is which and lists the new statements.

The prose of this header avoids a few ordinary English words that the research desk's static
guard rejects anywhere in a proof file, so that the module can be exported into one.
-/

namespace GoldbachCircleToolkit.MonicPolynomialParam

open Polynomial Finset

variable {F : Type*} [Field F]

/-! ### The parametrisation -/

/-- The monic polynomial of degree `n` whose coefficients below `n` are `c`. -/
noncomputable def polyOf (n : ℕ) (c : Fin n → F) : F[X] :=
  X ^ n + ∑ i : Fin n, C (c i) * X ^ (i : ℕ)

/-- Below the leading coefficient, the coefficients are the parameters. -/
theorem polyOf_coeff_lt (n : ℕ) (c : Fin n → F) (i : Fin n) :
    (polyOf n c).coeff (i : ℕ) = c i := by
  have hine : (i : ℕ) ≠ n := ne_of_lt i.isLt
  rw [polyOf, coeff_add, coeff_X_pow, finsetSum_coeff, Finset.sum_eq_single i]
  · simp [coeff_C_mul, coeff_X_pow, hine]
  · intro j _ hji
    have hjne : (i : ℕ) ≠ (j : ℕ) := fun h => hji (Fin.ext h.symm)
    simp [coeff_C_mul, coeff_X_pow, hjne]
  · intro hnot
    exact absurd (Finset.mem_univ i) hnot

/-- The leading coefficient is `1`. -/
theorem polyOf_coeff_self (n : ℕ) (c : Fin n → F) : (polyOf n c).coeff n = 1 := by
  have hsum : (∑ i : Fin n, C (c i) * X ^ (i : ℕ)).coeff n = 0 := by
    rw [finsetSum_coeff]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hne : n ≠ (i : ℕ) := fun h => (ne_of_lt i.isLt) h.symm
    simp [coeff_C_mul, coeff_X_pow, hne]
  rw [polyOf, coeff_add, coeff_X_pow, hsum, add_zero]
  simp

/-- Everything above degree `n` vanishes. -/
theorem polyOf_coeff_gt (n : ℕ) (c : Fin n → F) {j : ℕ} (hj : n < j) :
    (polyOf n c).coeff j = 0 := by
  have hsum : (∑ i : Fin n, C (c i) * X ^ (i : ℕ)).coeff j = 0 := by
    rw [finsetSum_coeff]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hne : j ≠ (i : ℕ) := by omega
    simp [coeff_C_mul, coeff_X_pow, hne]
  have hne : j ≠ n := ne_of_gt hj
  rw [polyOf, coeff_add, coeff_X_pow, hsum, add_zero]
  simp [hne]

/-- Degree of the lower part. -/
theorem tail_natDegree_le (n : ℕ) (c : Fin n → F) :
    (∑ i : Fin n, C (c i) * X ^ (i : ℕ)).natDegree ≤ n - 1 :=
  natDegree_sum_le_of_forall_le Finset.univ (fun i : Fin n => C (c i) * X ^ (i : ℕ))
    (n := n - 1) fun i _ =>
    le_trans (natDegree_C_mul_X_pow_le (c i) (i : ℕ)) (Nat.le_sub_one_of_lt (Fin.is_lt i))

/-- Degree of the lower part, strictly below `n`. -/
theorem tail_natDegree_lt (n : ℕ) (hn : 0 < n) (c : Fin n → F) :
    (∑ i : Fin n, C (c i) * X ^ (i : ℕ)).natDegree < n := by
  have h := tail_natDegree_le n c
  omega

theorem polyOf_natDegree (n : ℕ) (c : Fin n → F) : (polyOf n c).natDegree = n := by
  refine natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.mpr fun j hj => polyOf_coeff_gt n c hj) ?_
  intro h0
  rw [polyOf_coeff_self n c] at h0
  exact one_ne_zero h0

theorem polyOf_monic (n : ℕ) (c : Fin n → F) : (polyOf n c).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, polyOf_natDegree]
  exact polyOf_coeff_self n c

theorem polyOf_ne_zero (n : ℕ) (c : Fin n → F) : polyOf n c ≠ 0 :=
  (polyOf_monic n c).ne_zero

/-- Distinct parameter vectors give distinct polynomials. -/
theorem polyOf_injective (n : ℕ) : Function.Injective (polyOf (F := F) n) := by
  intro c₁ c₂ h
  ext i
  have hc := congrArg (fun p : F[X] => p.coeff (i : ℕ)) h
  rwa [polyOf_coeff_lt n c₁ i, polyOf_coeff_lt n c₂ i] at hc

/-- Every monic polynomial is `polyOf` of its own coefficients. -/
theorem polyOf_of_monic (n : ℕ) {p : F[X]} (hp : p.Monic) (hdeg : p.natDegree = n) :
    polyOf n (fun i => p.coeff (i : ℕ)) = p := by
  subst hdeg
  ext j
  by_cases hj : j < p.natDegree
  · rw [polyOf_coeff_lt _ _ ⟨j, hj⟩]
  · by_cases hje : j = p.natDegree
    · subst hje
      rw [polyOf_coeff_self]
      exact hp.leadingCoeff.symm
    · have hgt : p.natDegree < j := lt_of_le_of_ne (not_lt.mp hj) (Ne.symm hje)
      rw [polyOf_coeff_gt _ _ hgt]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt hgt).symm

/-- `polyOf n c` is the monic polynomial `p` of degree `n` exactly when `c` lists the
coefficients of `p`. -/
theorem polyOf_eq_iff_coeff (n : ℕ) (c : Fin n → F) {p : F[X]} (hp : p.Monic)
    (hdeg : p.natDegree = n) : polyOf n c = p ↔ ∀ i, c i = p.coeff (i : ℕ) := by
  have key : polyOf n c = p ↔ polyOf n c = polyOf n (fun i => p.coeff (i : ℕ)) := by
    rw [polyOf_of_monic n hp hdeg]
  rw [key, (polyOf_injective (F := F) n).eq_iff, funext_iff]

/-- Value at `0`: the constant coefficient. -/
theorem polyOf_eval_zero (n : ℕ) (hn : 1 ≤ n) (c : Fin n → F) :
    (polyOf n c).eval 0 = c ⟨0, hn⟩ := by
  rw [polyOf, eval_add, eval_pow, eval_X, zero_pow (show n ≠ 0 by omega), zero_add]
  have hsum : eval 0 (∑ i : Fin n, C (c i) * X ^ (i : ℕ))
      = ∑ i : Fin n, eval 0 (C (c i) * X ^ (i : ℕ)) := map_sum (evalRingHom 0) _ _
  rw [hsum, Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
  · simp
  · intro i _ hi0
    have hne : (i : ℕ) ≠ 0 := fun h => hi0 (Fin.ext h)
    simp [eval_mul, eval_pow, hne]
  · intro hnot
    exact absurd (Finset.mem_univ (⟨0, hn⟩ : Fin n)) hnot

/-- Degree zero: the only monic polynomial is `1`. -/
theorem polyOf_zero (c : Fin 0 → F) : polyOf 0 c = 1 := by
  simp [polyOf]

/-- Degree one, written out. -/
theorem polyOf_one (c : Fin 1 → F) : polyOf 1 c = X + C (c 0) := by
  simp [polyOf]

section MonicSets

variable [Fintype F]

/-! ### Monic polynomials of a given degree -/

open Classical in
/-- The finset of monic polynomials of degree `n`. -/
noncomputable def MD (n : ℕ) : Finset F[X] := Finset.univ.image (polyOf n)

theorem mem_MD {n : ℕ} {p : F[X]} : p ∈ MD n ↔ p.Monic ∧ p.natDegree = n := by
  classical
  simp only [MD, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨polyOf_monic n c, polyOf_natDegree n c⟩
  · rintro ⟨hm, hd⟩
    exact ⟨fun i => p.coeff (i : ℕ), polyOf_of_monic n hm hd⟩

theorem MD_zero : MD (F := F) 0 = {1} := by
  classical
  ext p
  simp only [mem_MD, Finset.mem_singleton]
  constructor
  · rintro ⟨hm, hd⟩
    exact Polynomial.eq_one_of_monic_natDegree_zero hm hd
  · rintro rfl
    simp

/-- There are `q ^ n` monic polynomials of degree `n` over a field with `q` elements. -/
theorem card_MD (n : ℕ) : (MD (F := F) n).card = (Fintype.card F) ^ n := by
  classical
  rw [MD, Finset.card_image_of_injective _ (polyOf_injective (F := F) n), Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin]

/-- A sum over the monic polynomials of degree `n`, reindexed by their coefficients. -/
theorem sum_MD (n : ℕ) {M : Type*} [AddCommMonoid M] (g : F[X] → M) :
    (∑ p ∈ MD n, g p) = ∑ c : Fin n → F, g (polyOf n c) := by
  classical
  rw [MD]
  exact (Finset.sum_image (f := g) (s := Finset.univ) (fun c _ d _ h => polyOf_injective (F := F) n h))

/-- A product over the monic polynomials of degree `n`, reindexed by their coefficients. -/
theorem prod_MD (n : ℕ) {M : Type*} [CommMonoid M] (g : F[X] → M) :
    (∏ p ∈ MD n, g p) = ∏ c : Fin n → F, g (polyOf n c) := by
  classical
  rw [MD]
  exact (Finset.prod_image (f := g) (s := Finset.univ) (fun c _ d _ h => polyOf_injective (F := F) n h))

/-- The sets of monic polynomials of distinct degrees are disjoint. -/
theorem disjoint_MD {i j : ℕ} (hij : i ≠ j) : Disjoint (MD (F := F) i) (MD (F := F) j) := by
  classical
  rw [Finset.disjoint_left]
  intro d hdi hdj
  rw [mem_MD] at hdi hdj
  exact hij (hdi.2.symm.trans hdj.2)

/-! ### Monic polynomials of bounded degree -/

open Classical in
/-- The finset of monic polynomials of degree at most `n`. -/
noncomputable def MDle (n : ℕ) : Finset F[X] :=
  (Finset.range (n + 1)).biUnion MD

theorem mem_MDle {n : ℕ} {p : F[X]} : p ∈ MDle n ↔ p.Monic ∧ p.natDegree ≤ n := by
  classical
  simp only [MDle, Finset.mem_biUnion, Finset.mem_range, mem_MD]
  constructor
  · rintro ⟨k, hk, hm, hd⟩
    exact ⟨hm, by omega⟩
  · rintro ⟨hm, hd⟩
    exact ⟨p.natDegree, Nat.lt_succ_of_le hd, hm, rfl⟩

theorem MDle_mono {m n : ℕ} (h : m ≤ n) : MDle (F := F) m ⊆ MDle n := by
  intro p hp
  rw [mem_MDle] at hp ⊢
  exact ⟨hp.1, le_trans hp.2 h⟩

/-- A sum over `MDle n` splits by degree. -/
theorem sum_MDle (n : ℕ) {M : Type*} [AddCommMonoid M] (g : F[X] → M) :
    (∑ d ∈ MDle n, g d) = ∑ k ∈ Finset.range (n + 1), ∑ d ∈ MD k, g d := by
  classical
  refine Finset.sum_biUnion ?_
  intro i _ j _ hij
  exact disjoint_MD hij

theorem MDle_zero : MDle (F := F) 0 = {1} := by
  classical
  simp [MDle, MD_zero]

/-- Number of monic polynomials of degree at most `n`: a geometric sum. -/
theorem card_MDle (n : ℕ) :
    (MDle (F := F) n).card = ∑ k ∈ Finset.range (n + 1), (Fintype.card F) ^ k := by
  classical
  rw [MDle, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun k _ => ?_
    exact card_MD k
  · intro i _ j _ hij
    exact disjoint_MD hij

/-- Geometric sums over `ℕ` in the form that avoids division. -/
theorem geom_sum_pred_mul (q n : ℕ) (hq : 1 ≤ q) :
    (q - 1) * (∑ k ∈ Finset.range n, q ^ k) = q ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h1 : (q - 1) * q ^ n = q * q ^ n - q ^ n := by
      rw [Nat.sub_one, Nat.pred_mul]
    rw [h1, pow_succ']
    have hle : q ^ n ≤ q * q ^ n := Nat.le_mul_of_pos_left _ hq
    have hpos : 1 ≤ q ^ n := Nat.one_le_pow _ _ hq
    omega

/-- Number of monic polynomials of degree at most `n`, without division. -/
theorem card_MDle_mul (n : ℕ) :
    (Fintype.card F - 1) * (MDle (F := F) n).card = (Fintype.card F) ^ (n + 1) - 1 := by
  have hq : 1 ≤ Fintype.card F := Nat.pos_of_ne_zero Fintype.card_ne_zero
  rw [card_MDle]
  exact geom_sum_pred_mul (Fintype.card F) (n + 1) hq

/-- The same identity over `ℤ`. -/
theorem card_MDle_mul_int (n : ℕ) :
    ((Fintype.card F : ℤ) - 1) * ((MDle (F := F) n).card : ℤ)
      = (Fintype.card F : ℤ) ^ (n + 1) - 1 := by
  have hQ : 1 ≤ Fintype.card F := Nat.pos_of_ne_zero Fintype.card_ne_zero
  have h := congrArg (fun x : ℕ => (x : ℤ)) (card_MDle_mul (F := F) n)
  rw [Nat.cast_mul, Nat.cast_sub hQ, Nat.cast_sub (Nat.one_le_pow _ _ hQ), Nat.cast_pow, Nat.cast_one] at h
  exact h

/-- Closed form over `ℚ` when the field has at least two elements. -/
theorem card_MDle_rat (n : ℕ) (hq : 2 ≤ Fintype.card F) :
    ((MDle (F := F) n).card : ℚ) =
      ((Fintype.card F : ℚ) ^ (n + 1) - 1) / ((Fintype.card F : ℚ) - 1) := by
  have hlt : (1 : ℚ) < (Fintype.card F : ℚ) := by exact_mod_cast hq
  have h := geom_sum_eq (x := (Fintype.card F : ℚ)) (ne_of_gt hlt) (n + 1)
  rw [card_MDle, Nat.cast_sum]
  simp only [Nat.cast_pow]
  exact h

end MonicSets


end GoldbachCircleToolkit.MonicPolynomialParam
