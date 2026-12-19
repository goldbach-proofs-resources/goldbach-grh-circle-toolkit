import Mathlib

/-!
# Function-field Goldbach: reduction to a counting inequality

Over a finite field `K`, the function-field Goldbach statement says that every monic
`f : K[X]` of large degree `n` splits as `a + b` with `a` monic irreducible of degree
`n - 1` and `b` monic irreducible of degree `n`.

This kit isolates the *elementary* half of that reduction. The main structural facts are:

* `sub_monic_of_natDegree_pred`: if `f` is monic of degree `n` and `a` has degree `n - 1`,
  then `f - a` is automatically monic of degree `n`. Hence the candidate pairs `(a, f - a)`
  are indexed by the monic polynomials `a` of degree `n - 1`.
* `exists_irreducible_pair_of_card_lt`: a pigeonhole principle for such candidate sets. If
  the bad candidates (those where `a` or `f - a` is reducible) are contained in a set `T`
  with `T.card < S.card`, then a good pair exists.
* `exists_pair_of_counting_bound`: consequently, the Goldbach statement follows from the
  existence, for every `(n, f)`, of a candidate set whose bad part is strictly smaller than
  the whole set.

The remaining input is therefore a purely counting/equidistribution statement about
irreducible polynomials in a fixed residue class, of the shape used in the function-field
sieve literature. The kit deliberately contains no analytic estimate: it only packages the
elementary reduction so that such an estimate can be plugged in.

Attribution: independent formalization (only `Mathlib`). The reduction shape is motivated by
the function-field twin-prime / Goldbach circle of ideas (Lichtman, A short proof of the
twin prime and Goldbach conjectures over F_q[T]), and by a public research-desk discussion
of the function-field Goldbach task (goldbach-proofs discussion #10646). No upstream proof
text is copied or adapted; the analytic content is *not* claimed here.
-/

namespace GoldbachCircleToolkit.FunctionFieldGoldbachReduction

open Polynomial

variable {K : Type*} [Field K]

/-- Subtracting a polynomial of degree `n - 1` from a monic polynomial of degree `n`
preserves being monic of degree `n`. -/
theorem sub_monic_of_natDegree_pred {f a : Polynomial K} {n : ℕ}
    (hn : 1 ≤ n) (hf : f.Monic) (hfd : f.natDegree = n) (had : a.natDegree = n - 1) :
    (f - a).Monic ∧ (f - a).natDegree = n := by
  have hfn : f.coeff n = 1 := by
    rw [← hfd]
    exact hf.coeff_natDegree
  have han : a.coeff n = 0 := by
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    rw [had]; omega
  have hcn : (f - a).coeff n = 1 := by
    rw [Polynomial.coeff_sub, hfn, han]
    ring
  have hle : (f - a).natDegree ≤ n := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rw [Polynomial.coeff_sub]
    have h1 : f.coeff m = 0 := by
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      rw [hfd]; omega
    have h2 : a.coeff m = 0 := by
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      rw [had]; omega
    rw [h1, h2]
    ring
  have hge : n ≤ (f - a).natDegree := by
    rcases lt_or_ge (f - a).natDegree n with hlt | hge
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt] at hcn
      exact absurd hcn.symm one_ne_zero
    · exact hge
  have hnat : (f - a).natDegree = n := le_antisymm hle hge
  refine ⟨?_, hnat⟩
  show (f - a).leadingCoeff = 1
  rw [Polynomial.leadingCoeff, hnat]
  exact hcn

/-- Pigeonhole for candidate sets: if every bad candidate of `S` lies in the strictly
smaller set `T`, then `S` contains an irreducible `a` with `f - a` irreducible. -/
theorem exists_irreducible_pair_of_card_lt {f : Polynomial K} {S T : Finset (Polynomial K)}
    (hT : T.card < S.card)
    (hcover : ∀ a ∈ S, (¬ Irreducible a ∨ ¬ Irreducible (f - a)) → a ∈ T) :
    ∃ a ∈ S, Irreducible a ∧ Irreducible (f - a) := by
  by_contra h
  push Not at h
  have hsub : S ⊆ T := by
    intro a ha
    apply hcover a ha
    by_cases h1 : Irreducible a
    · by_cases h2 : Irreducible (f - a)
      · exact absurd h2 (h a ha h1)
      · exact Or.inr h2
    · exact Or.inl h1
  exact absurd hT (not_lt.mpr (Finset.card_le_card hsub))

/-- **Main reduction.** The function-field Goldbach statement (every monic polynomial of
large degree is a sum of a monic irreducible of degree `n - 1` and a monic irreducible of
degree `n`) follows from a counting inequality on candidate sets. -/
theorem exists_pair_of_counting_bound
    (h : ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n → ∀ f : Polynomial K, f.Monic → f.natDegree = n →
      ∃ S T : Finset (Polynomial K),
        (∀ a ∈ S, a.Monic ∧ a.natDegree = n - 1) ∧ T.card < S.card ∧
          (∀ a ∈ S, (¬ Irreducible a ∨ ¬ Irreducible (f - a)) → a ∈ T)) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ f : Polynomial K, f.Monic → f.natDegree = n →
      ∃ a b : Polynomial K,
        a.Monic ∧ a.natDegree = n - 1 ∧ b.Monic ∧ b.natDegree = n ∧
          Irreducible a ∧ Irreducible b ∧ a + b = f := by
  obtain ⟨N, hN1, hN⟩ := h
  refine ⟨N, fun n hn f hf hfd => ?_⟩
  obtain ⟨S, T, hm, hT, hcov⟩ := hN n hn f hf hfd
  obtain ⟨a, haS, hia, hib⟩ := exists_irreducible_pair_of_card_lt hT hcov
  obtain ⟨hamon, hadeg⟩ := hm a haS
  obtain ⟨hbmon, hbdeg⟩ := sub_monic_of_natDegree_pred (n := n) (by omega) hf hfd hadeg
  exact ⟨a, f - a, hamon, hadeg, hbmon, hbdeg, hia, hib, by ring⟩

end GoldbachCircleToolkit.FunctionFieldGoldbachReduction

namespace GoldbachCircleToolkit.FunctionFieldGoldbachReduction

open Polynomial

variable {K : Type*} [Field K]

/-! ## Prime powers on either side

The von Mangoldt weights of the function-field sieve vanish off prime powers, so the
combinatorial content of the peel-off-prime-powers step is: a candidate that is a prime
power on both sides and is *not* a proper power must be irreducible on both sides. -/

/-- `a` is a prime power: `a = P ^ k` with `P` monic irreducible and `k ≥ 1`. -/
def IsPrimePower (a : Polynomial K) : Prop :=
  ∃ (P : Polynomial K) (k : ℕ), P.Monic ∧ Irreducible P ∧ 1 ≤ k ∧ a = P ^ k

/-- `a` is a proper prime power: `a = P ^ k` with `P` monic irreducible and `k ≥ 2`. -/
def IsProperPrimePower (a : Polynomial K) : Prop :=
  ∃ (P : Polynomial K) (k : ℕ), P.Monic ∧ Irreducible P ∧ 2 ≤ k ∧ a = P ^ k

lemma isPrimePower_of_irreducible {a : Polynomial K} (hm : a.Monic) (hi : Irreducible a) :
    IsPrimePower a :=
  ⟨a, 1, hm, hi, le_refl 1, (pow_one a).symm⟩

/-- A prime power that is not irreducible is a *proper* prime power. -/
theorem isProperPrimePower_of_isPrimePower_of_not_irreducible {a : Polynomial K}
    (hp : IsPrimePower a) (hi : ¬ Irreducible a) : IsProperPrimePower a := by
  obtain ⟨P, k, hPm, hPi, hk1, rfl⟩ := hp
  refine ⟨P, k, hPm, hPi, ?_, rfl⟩
  rcases Nat.lt_or_ge k 2 with h | h
  · have hk : k = 1 := by omega
    rw [hk, pow_one] at hi
    exact absurd hPi hi
  · exact h

/-- **Peeling off proper prime powers (abstract covering form).** If every non-irreducible
candidate on either side is covered by one of two sets `T₁`, `T₂` whose total size is
strictly smaller than `|S|`, then some candidate has both sides irreducible.

Concretely, the sieve applies this with `T₁`, `T₂` the *proper* prime powers on the two
sides: a candidate that is a prime power on both sides and not proper on either side is
irreducible on both sides (`isProperPrimePower_of_isPrimePower_of_not_irreducible`). -/
theorem exists_irreducible_pair_of_cover_card_lt {f : Polynomial K} {S T₁ T₂ : Finset (Polynomial K)}
    (hT : T₁.card + T₂.card < S.card)
    (hcov₁ : ∀ a ∈ S, ¬ Irreducible a → a ∈ T₁)
    (hcov₂ : ∀ a ∈ S, ¬ Irreducible (f - a) → a ∈ T₂) :
    ∃ a ∈ S, Irreducible a ∧ Irreducible (f - a) := by
  classical
  by_contra h
  push Not at h
  have hsub : S ⊆ T₁ ∪ T₂ := by
    intro a ha
    by_cases h1 : Irreducible a
    · exact Finset.mem_union_right _ (hcov₂ a ha (h a ha h1))
    · exact Finset.mem_union_left _ (hcov₁ a ha h1)
  have hle : S.card ≤ T₁.card + T₂.card := by
    calc S.card ≤ (T₁ ∪ T₂).card := Finset.card_le_card hsub
      _ ≤ T₁.card + T₂.card := Finset.card_union_le T₁ T₂
  omega

/-! ## The different-degree interface

For the different-degree version `f = a + b` with `a` of degree `n - 1` and `b` of degree
`n`: for monic `C` of degree `j ≤ n - 1` the map `B ↦ f - C * B` sends monic `B` of degree
`n - 1 - j` to monic `b` of degree `n` with `b ≡ f [MOD C]` and second-highest coefficient
`f.coeff (n - 1) - 1`. That is exactly the extra coefficient condition that the
different-degree short-divisor step has to control. -/

/-- Multiplying a monic `B` by a monic `C` and subtracting from a monic `f` gives a monic
polynomial of degree `n` whose coefficient at `n - 1` dropped by one, and which agrees with
`f` modulo `C`. -/
theorem sub_mul_monic_shift {f C B : Polynomial K} {n j : ℕ}
    (hn : 1 ≤ n) (hj : j ≤ n - 1) (hf : f.Monic) (hfd : f.natDegree = n)
    (hC : C.Monic) (hCd : C.natDegree = j) (hB : B.Monic) (hBd : B.natDegree = n - 1 - j) :
    (f - C * B).Monic ∧ (f - C * B).natDegree = n ∧
      (f - C * B).coeff (n - 1) = f.coeff (n - 1) - 1 ∧
      C ∣ f - (f - C * B) := by
  have hCB : (C * B).Monic := hC.mul hB
  have hCBdeg : (C * B).natDegree = n - 1 := by
    rw [Polynomial.natDegree_mul hC.ne_zero hB.ne_zero, hCd, hBd]
    omega
  have hshift := sub_monic_of_natDegree_pred (K := K) (f := f) (a := C * B) (n := n)
    hn hf hfd hCBdeg
  refine ⟨hshift.1, hshift.2, ?_, ⟨B, by ring⟩⟩
  rw [Polynomial.coeff_sub]
  have hcoeff : (C * B).coeff (n - 1) = 1 := by
    have h1 : (C * B).coeff (C * B).natDegree = 1 := hCB.coeff_natDegree
    rwa [hCBdeg] at h1
  rw [hcoeff]

end GoldbachCircleToolkit.FunctionFieldGoldbachReduction
