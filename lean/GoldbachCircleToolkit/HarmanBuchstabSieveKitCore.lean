import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-!
# Harman–Buchstab finite sieve kit

Finite, weighted versions of the Buchstab identity and of the Harman role
decomposition / comparison steps, stated over an arbitrary finite set of
natural numbers `A` and an arbitrary real weight `w : ℕ → ℝ`. Everything here
is unconditional and purely combinatorial: no analytic input, no unproved
hypothesis, and no special property of the weight is needed except explicit
nonnegativity where a nonnegative remainder is discarded.

The central object is the rough weighted sieve sum

` sieveSum A w z = ∑ n ∈ A, if (∀ p prime, p < z → ¬ p ∣ n) then w n else 0 `,

the weight of those `n ∈ A` which have no prime divisor below `z`. The
partition of the newly sifted elements by their **smallest prime factor**
`minFac n ∈ [z₁, z₂)` is the engine behind all identities below.

## Main declarations

* `rough`: the rough condition `∀ p prime, p < z → ¬ p ∣ n`.
* `sieveSum`: the finite weighted sieve sum `S(A, w, z)`.
* `siftedPart`, `multiplesPart`: the surviving part of `A` and the multiples
  `A_p = {n ∈ A | p ∣ n}`.
* **Finite Buchstab identity** (`buchstab_identity_finset`): for `z₁ ≤ z₂`,
  `S(A, w, z₂) = S(A, w, z₁) - ∑_{z₁ ≤ p < z₂, p prime} S(A_p, w, p)`.
  Every newly sifted `n` is assigned to its unique smallest prime factor `p`.
* **Two-step Buchstab expansion** (`buchstab_two_step_identity`): expanding the
  first-order terms once more gives the exact identity
  `S(A, w, z₂) = S(A, w, z₁) - ∑_p S(A_p, w, z₁) + ∑_{z₁ ≤ q < p < z₂} S(A_{pq}, w, q)`,
  separating main term, first-order negative terms and second-order positive
  terms. (The first-order term is `S(A_p, w, z₁)`, not `S(A_p, w, p)`; this is
  the form in which the second layer is exact.)
* **Harman role split** (`harman_role_split_identity`): for an arbitrary
  decidable predicate `good` on primes, splitting the primes in `[z₁, z₂)` and
  expanding the `¬ good` roles one more Buchstab layer yields an exact identity
  with an explicitly positive remainder `harmanDiscarded`.
* **Harman lower bound** (`harman_role_decomposition_lower_bound`): assuming
  `0 ≤ w n` for `n ∈ A`, the discarded remainder is nonnegative and may be
  dropped:
  `S(A, w, z₂) ≥ S(A, w, z₁) - ∑_{p good} S(A_p, w, p) - ∑_{p bad} S(A_p, w, z₁)`.
* **Harman comparison** (`harman_comparison_lower_bound`): if the base value
  and each good/bad role value of `w` are bounded below/above by those of a
  comparison weight `w*` up to errors whose sum is at most `E`, then
  `S(A, w, z₂) ≥ S(A, w*, z₂) - harmanDiscarded(w*) - E`.
-/

open scoped BigOperators

namespace GoldbachCircleToolkit.HarmanBuchstabSieve

/-- `rough z n` holds when no prime `p < z` divides `n`. -/
def rough (z n : ℕ) : Prop := ∀ p, p.Prime → p < z → ¬ p ∣ n

/-- Decidability of `rough z n`, obtained by restricting the quantifier to the
finite range `Finset.range z`. This is a computable decision procedure, so
concrete small-prime instances can be evaluated by `decide`. -/
instance roughDecidable (z n : ℕ) : Decidable (rough z n) :=
  decidable_of_iff (∀ p ∈ Finset.range z, p.Prime → ¬ p ∣ n) (by
    constructor
    · intro h p hprime hlt
      exact h p (Finset.mem_range.2 hlt) hprime
    · intro h p hp hprime
      exact h p hprime (Finset.mem_range.1 hp))

/-- The finite weighted sieve sum: the `w`-weight of those `n ∈ A` which are
not divisible by any prime `p < z`. -/
def sieveSum (A : Finset ℕ) (w : ℕ → ℝ) (z : ℕ) : ℝ :=
  ∑ n ∈ A, if rough z n then w n else 0

/-- The part of `A` which survives the sieve at level `z`. -/
def siftedPart (A : Finset ℕ) (z : ℕ) : Finset ℕ := A.filter (fun n => rough z n)

/-- The `p`-multiples inside `A`, i.e. `A_p = {n ∈ A | p ∣ n}`. -/
def multiplesPart (A : Finset ℕ) (p : ℕ) : Finset ℕ := A.filter (fun n => p ∣ n)

/-- The rough condition is the same as `n = 1` or `z ≤ minFac n`. This is the
form in which the smallest-prime-factor partition is used. -/
lemma rough_iff (z n : ℕ) : rough z n ↔ n = 1 ∨ z ≤ n.minFac := by
  constructor
  · intro h
    by_cases hn : n = 1
    · exact Or.inl hn
    · refine Or.inr ?_
      have hprime := Nat.minFac_prime hn
      have hdvd := Nat.minFac_dvd n
      by_contra hlt
      exact h n.minFac hprime (Nat.lt_of_not_ge hlt) hdvd
  · rintro (rfl | hz) p hp hlt hpn
    · exact hp.not_dvd_one hpn
    · have hle := Nat.minFac_le_of_dvd hp.two_le hpn
      omega

/-- Raising the sieve level shrinks the surviving set. -/
lemma rough_mono {z₁ z₂ : ℕ} (h : z₁ ≤ z₂) {n : ℕ} (hn : rough z₂ n) : rough z₁ n :=
  fun p hp hlt => hn p hp (lt_of_lt_of_le hlt h)

/-- `sieveSum` as a plain sum over the surviving part. -/
lemma sieveSum_eq_sum_filter (A : Finset ℕ) (w : ℕ → ℝ) (z : ℕ) :
    sieveSum A w z = ∑ n ∈ siftedPart A z, w n := by
  rw [sieveSum, siftedPart, Finset.sum_filter]

/-- Difference of two sieve sums is the sum over the elements newly sifted when
the level increases from `z₁` to `z₂`. -/
lemma sieveSum_sub_sieveSum (A : Finset ℕ) (w : ℕ → ℝ) {z₁ z₂ : ℕ} (h : z₁ ≤ z₂) :
    sieveSum A w z₁ - sieveSum A w z₂
      = ∑ n ∈ A.filter (fun n => rough z₁ n ∧ ¬ rough z₂ n), w n := by
  have hsub : siftedPart A z₂ ⊆ siftedPart A z₁ := by
    intro n hn
    simp only [siftedPart, Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, rough_mono h hn.2⟩
  have hsdiff : siftedPart A z₁ \ siftedPart A z₂
      = A.filter (fun n => rough z₁ n ∧ ¬ rough z₂ n) := by
    ext n
    simp only [siftedPart, Finset.mem_sdiff, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hnA, hr1⟩, hnot⟩
      exact ⟨hnA, hr1, fun hr2 => hnot ⟨hnA, hr2⟩⟩
    · rintro ⟨hnA, hr1, hr2⟩
      exact ⟨⟨hnA, hr1⟩, fun h => hr2 h.2⟩
  rw [sieveSum_eq_sum_filter, sieveSum_eq_sum_filter, ← hsdiff]
  have hsum := Finset.sum_sdiff (s₁ := siftedPart A z₂) (s₂ := siftedPart A z₁) (f := w) hsub
  linarith

/-- An element newly sifted between levels `z₁ ≤ z₂` is exactly one whose
smallest prime factor `minFac n` lies in `[z₁, z₂)`. -/
lemma rough_sdiff_iff (z₁ z₂ n : ℕ) :
    (rough z₁ n ∧ ¬ rough z₂ n) ↔ n ≠ 1 ∧ z₁ ≤ n.minFac ∧ n.minFac < z₂ := by
  rw [rough_iff, rough_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have hn : n ≠ 1 := fun h => h2 (Or.inl h)
    have hz2 : ¬ z₂ ≤ n.minFac := fun h => h2 (Or.inr h)
    have hz1 : z₁ ≤ n.minFac := h1.resolve_left hn
    exact ⟨hn, hz1, Nat.lt_of_not_ge hz2⟩
  · rintro ⟨hn, hz1, hz2⟩
    refine ⟨Or.inr hz1, ?_⟩
    rintro (h | h)
    · exact hn h
    · omega

/-- The newly sifted weight grouped by the smallest prime factor. -/
lemma sum_rough_diff_eq_prime_fibers (A : Finset ℕ) (w : ℕ → ℝ) (z₁ z₂ : ℕ) :
    ∑ n ∈ A.filter (fun n => rough z₁ n ∧ ¬ rough z₂ n), w n
      = ∑ p ∈ (Finset.Ico z₁ z₂).filter Nat.Prime,
          ∑ n ∈ A.filter (fun n => n.minFac = p), w n := by
  have hmaps : ∀ n ∈ A.filter (fun n => rough z₁ n ∧ ¬ rough z₂ n),
      n.minFac ∈ (Finset.Ico z₁ z₂).filter Nat.Prime := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ico] at hn ⊢
    obtain ⟨_hnA, hr1, hr2⟩ := hn
    obtain ⟨hn1, hge, hlt⟩ := (rough_sdiff_iff z₁ z₂ n).mp ⟨hr1, hr2⟩
    exact ⟨⟨hge, hlt⟩, Nat.minFac_prime hn1⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps w]
  refine Finset.sum_congr rfl ?_
  intro p hp
  congr 1
  ext n
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨⟨hnA, _hr⟩, hmin⟩
    exact ⟨hnA, hmin⟩
  · rintro ⟨hnA, hmin⟩
    obtain ⟨hIco, hpprime⟩ := Finset.mem_filter.mp hp
    obtain ⟨hz1p, hpz2⟩ := Finset.mem_Ico.mp hIco
    have hn1 : n ≠ 1 := by
      rintro rfl
      rw [Nat.minFac_one] at hmin
      exact hpprime.ne_one hmin.symm
    refine ⟨⟨hnA, ?_, ?_⟩, hmin⟩
    · rw [rough_iff]
      exact Or.inr (by omega)
    · intro hr
      rcases (rough_iff z₂ n).mp hr with h1 | h2
      · exact hn1 h1
      · omega

/-- The sieve sum over the `p`-multiples equals the `minFac = p` fiber sum. -/
lemma sieveSum_multiplesPart_prime (A : Finset ℕ) (w : ℕ → ℝ) {p : ℕ} (hp : p.Prime) :
    sieveSum (multiplesPart A p) w p
      = ∑ n ∈ A.filter (fun n => n.minFac = p), w n := by
  rw [sieveSum_eq_sum_filter, siftedPart, multiplesPart]
  have hfilter : (A.filter (fun n => p ∣ n)).filter (fun n => rough p n)
      = A.filter (fun n => n.minFac = p) := by
    ext n
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hnA, hpn⟩, hrough⟩
      have hn1 : n ≠ 1 := by
        rintro rfl
        exact hp.not_dvd_one hpn
      have hle : p ≤ n.minFac := by
        rcases (rough_iff p n).mp hrough with h | h
        · exact absurd h hn1
        · exact h
      have hge : n.minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le hpn
      exact ⟨hnA, by omega⟩
    · rintro ⟨hnA, hmin⟩
      refine ⟨⟨hnA, ?_⟩, ?_⟩
      · rw [← hmin]
        exact Nat.minFac_dvd n
      · rw [rough_iff]
        exact Or.inr (by omega)
  rw [hfilter]

/-- **Finite Buchstab identity.** For `z₁ ≤ z₂`, the strongly sifted sum equals
the weakly sifted sum minus the first-order terms, one for each prime
`p ∈ [z₁, z₂)`. Each newly sifted `n` is counted exactly once, at
`p = minFac n`. -/
theorem buchstab_identity_finset (A : Finset ℕ) (w : ℕ → ℝ) {z₁ z₂ : ℕ} (h : z₁ ≤ z₂) :
    sieveSum A w z₂
      = sieveSum A w z₁
        - ∑ p ∈ (Finset.Ico z₁ z₂).filter Nat.Prime,
            sieveSum (multiplesPart A p) w p := by
  have hdiff := sieveSum_sub_sieveSum A w h
  have hgroup := sum_rough_diff_eq_prime_fibers A w z₁ z₂
  have hfib : ∑ p ∈ (Finset.Ico z₁ z₂).filter Nat.Prime,
        sieveSum (multiplesPart A p) w p
      = ∑ p ∈ (Finset.Ico z₁ z₂).filter Nat.Prime,
          ∑ n ∈ A.filter (fun n => n.minFac = p), w n := by
    refine Finset.sum_congr rfl ?_
    intro p hp
    exact sieveSum_multiplesPart_prime A w (Finset.mem_filter.mp hp).2
  rw [hfib, ← hgroup]
  linarith

/-- The product of the underlying sets of two distinct prime multiples:
`(A_p)_q = A_{pq}` for distinct primes `p, q`. -/
lemma multiplesPart_multiplesPart (A : Finset ℕ) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) :
    multiplesPart (multiplesPart A p) q = multiplesPart A (p * q) := by
  ext n
  simp only [multiplesPart, Finset.mem_filter]
  constructor
  · rintro ⟨⟨hnA, hpn⟩, hqn⟩
    refine ⟨hnA, ?_⟩
    exact (Nat.coprime_primes hp hq).mpr hne |>.mul_dvd_of_dvd_of_dvd hpn hqn
  · rintro ⟨hnA, hpqn⟩
    exact ⟨⟨hnA, dvd_trans ⟨q, rfl⟩ hpqn⟩,
      dvd_trans ⟨p, by rw [mul_comm]⟩ hpqn⟩

/-- Expanding the first-order prime sum one more Buchstab layer. -/
lemma sum_step_expand (A : Finset ℕ) (w : ℕ → ℝ) (z₁ z₂ : ℕ) :
    ∑ p ∈ (Finset.Ico z₁ z₂).filter Nat.Prime,
        sieveSum (multiplesPart A p) w p
      = ∑ p ∈ (Finset.Ico z₁ z₂).filter Nat.Prime,
          sieveSum (multiplesPart A p) w z₁
        - ∑ p ∈ (Finset.Ico z₁ z₂).filter Nat.Prime,
            ∑ q ∈ (Finset.Ico z₁ p).filter Nat.Prime,
              sieveSum (multiplesPart A (p * q)) w q := by
  have hstep : ∀ p ∈ (Finset.Ico z₁ z₂).filter Nat.Prime,
      sieveSum (multiplesPart A p) w p
        = sieveSum (multiplesPart A p) w z₁
          - ∑ q ∈ (Finset.Ico z₁ p).filter Nat.Prime,
              sieveSum (multiplesPart (multiplesPart A p) q) w q := by
    intro p hp
    have hz1p : z₁ ≤ p := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
    exact buchstab_identity_finset (multiplesPart A p) w hz1p
  rw [Finset.sum_congr rfl hstep, Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro p hp
  have hpprime : p.Prime := (Finset.mem_filter.mp hp).2
  refine Finset.sum_congr rfl ?_
  intro q hq
  have hqprime : q.Prime := (Finset.mem_filter.mp hq).2
  have hqp : q < p := (Finset.mem_Ico.mp (Finset.mem_filter.mp hq).1).2
  rw [multiplesPart_multiplesPart A hpprime hqprime (by omega)]

/-- Triangular swap of the second-order sum:
`∑_{p} ∑_{q < p} = ∑_{q} ∑_{p > q}` over primes in `[z₁, z₂)`. -/
lemma two_step_double_sum_reindex (A : Finset ℕ) (w : ℕ → ℝ) (z₁ z₂ : ℕ) :
    ∑ p ∈ (Finset.Ico z₁ z₂).filter Nat.Prime,
        ∑ q ∈ (Finset.Ico z₁ p).filter Nat.Prime,
          sieveSum (multiplesPart A (p * q)) w q
      = ∑ q ∈ (Finset.Ico z₁ z₂).filter Nat.Prime,
          ∑ p ∈ ((Finset.Ico z₁ z₂).filter Nat.Prime).filter (fun p => q < p),
            sieveSum (multiplesPart A (p * q)) w q := by
  have hinner : ∀ p ∈ (Finset.Ico z₁ z₂).filter Nat.Prime,
      (Finset.Ico z₁ p).filter Nat.Prime
        = ((Finset.Ico z₁ z₂).filter Nat.Prime).filter (fun q => q < p) := by
    intro p hp
    ext q
    simp only [Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hz1q, hqp⟩, hqprime⟩
      have hpz2 : p < z₂ := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).2
      exact ⟨⟨⟨hz1q, lt_trans hqp hpz2⟩, hqprime⟩, hqp⟩
    · rintro ⟨⟨⟨hz1q, _hqz2⟩, hqprime⟩, hqp⟩
      exact ⟨⟨hz1q, hqp⟩, hqprime⟩
  calc
    ∑ p ∈ (Finset.Ico z₁ z₂).filter Nat.Prime,
        ∑ q ∈ (Finset.Ico z₁ p).filter Nat.Prime,
          sieveSum (multiplesPart A (p * q)) w q
        = ∑ p ∈ (Finset.Ico z₁ z₂).filter Nat.Prime,
            ∑ q ∈ ((Finset.Ico z₁ z₂).filter Nat.Prime).filter (fun q => q < p),
              sieveSum (multiplesPart A (p * q)) w q := by
          refine Finset.sum_congr rfl ?_
          intro p hp
          rw [hinner p hp]
    _ = ∑ p ∈ (Finset.Ico z₁ z₂).filter Nat.Prime,
            ∑ q ∈ (Finset.Ico z₁ z₂).filter Nat.Prime,
              if q < p then sieveSum (multiplesPart A (p * q)) w q else 0 := by
          refine Finset.sum_congr rfl ?_
          intro p hp
          exact Finset.sum_filter (s := (Finset.Ico z₁ z₂).filter Nat.Prime)
            (p := fun q => q < p)
            (f := fun q => sieveSum (multiplesPart A (p * q)) w q)
    _ = ∑ q ∈ (Finset.Ico z₁ z₂).filter Nat.Prime,
            ∑ p ∈ (Finset.Ico z₁ z₂).filter Nat.Prime,
              if q < p then sieveSum (multiplesPart A (p * q)) w q else 0 :=
          Finset.sum_comm
    _ = ∑ q ∈ (Finset.Ico z₁ z₂).filter Nat.Prime,
            ∑ p ∈ ((Finset.Ico z₁ z₂).filter Nat.Prime).filter (fun p => q < p),
              sieveSum (multiplesPart A (p * q)) w q := by
          refine Finset.sum_congr rfl ?_
          intro q hq
          exact (Finset.sum_filter (s := (Finset.Ico z₁ z₂).filter Nat.Prime)
            (p := fun p => q < p)
            (f := fun p => sieveSum (multiplesPart A (p * q)) w q)).symm

/-- **Two-step Buchstab expansion.** Expanding each first-order term of the
Buchstab identity at the base level `z₁` gives the main term `S(A, w, z₁)`,
the first-order negative sum `∑_p S(A_p, w, z₁)`, and the second-order
positive sum over pairs `z₁ ≤ q < p < z₂` of `S(A_{pq}, w, q)`. -/
theorem buchstab_two_step_identity (A : Finset ℕ) (w : ℕ → ℝ) {z₁ z₂ : ℕ} (h : z₁ ≤ z₂) :
    sieveSum A w z₂
      = sieveSum A w z₁
        - ∑ p ∈ (Finset.Ico z₁ z₂).filter Nat.Prime,
            sieveSum (multiplesPart A p) w z₁
        + ∑ q ∈ (Finset.Ico z₁ z₂).filter Nat.Prime,
            ∑ p ∈ ((Finset.Ico z₁ z₂).filter Nat.Prime).filter (fun p => q < p),
              sieveSum (multiplesPart A (p * q)) w q := by
  have hone := buchstab_identity_finset A w h
  have hexp := sum_step_expand A w z₁ z₂
  have hre := two_step_double_sum_reindex A w z₁ z₂
  rw [hone, hexp, hre]
  ring

/-- Primes `p ∈ [z₁, z₂)` satisfying the role predicate `good`. -/
def goodPrimes (z₁ z₂ : ℕ) (good : ℕ → Prop) [DecidablePred good] : Finset ℕ :=
  ((Finset.Ico z₁ z₂).filter Nat.Prime).filter good

/-- Primes `p ∈ [z₁, z₂)` which do not satisfy the role predicate `good`. -/
def badPrimes (z₁ z₂ : ℕ) (good : ℕ → Prop) [DecidablePred good] : Finset ℕ :=
  ((Finset.Ico z₁ z₂).filter Nat.Prime).filter (fun p => ¬ good p)

/-- The positive remainder discarded when the bad roles are expanded one more
Buchstab layer: the second-order sums over `q ∈ [z₁, p)` for bad primes `p`. -/
def harmanDiscarded (A : Finset ℕ) (w : ℕ → ℝ) (z₁ z₂ : ℕ) (good : ℕ → Prop)
    [DecidablePred good] : ℝ :=
  ∑ p ∈ badPrimes z₁ z₂ good, ∑ q ∈ (Finset.Ico z₁ p).filter Nat.Prime,
      sieveSum (multiplesPart A (p * q)) w q

/-- Splitting a prime sum over `[z₁, z₂)` into its `good` and `bad` roles. -/
lemma sum_over_primes_split (z₁ z₂ : ℕ) (good : ℕ → Prop) [DecidablePred good] (f : ℕ → ℝ) :
    ∑ p ∈ (Finset.Ico z₁ z₂).filter Nat.Prime, f p
      = ∑ p ∈ goodPrimes z₁ z₂ good, f p + ∑ p ∈ badPrimes z₁ z₂ good, f p := by
  rw [goodPrimes, badPrimes]
  exact (Finset.sum_filter_add_sum_filter_not ((Finset.Ico z₁ z₂).filter Nat.Prime) good f).symm

/-- **Harman role split identity.** Good roles keep their full first-order
Buchstab value `S(A_p, w, p)`; bad roles are expanded one further layer at the
base level `z₁`, and the resulting positive second-order sum is recorded
exactly as `harmanDiscarded`. -/
theorem harman_role_split_identity (A : Finset ℕ) (w : ℕ → ℝ) {z₁ z₂ : ℕ} (h : z₁ ≤ z₂)
    (good : ℕ → Prop) [DecidablePred good] :
    sieveSum A w z₂
      = sieveSum A w z₁
        - ∑ p ∈ goodPrimes z₁ z₂ good, sieveSum (multiplesPart A p) w p
        - ∑ p ∈ badPrimes z₁ z₂ good, sieveSum (multiplesPart A p) w z₁
        + harmanDiscarded A w z₁ z₂ good := by
  rw [buchstab_identity_finset A w h]
  have hsplit := sum_over_primes_split z₁ z₂ good
    (fun p => sieveSum (multiplesPart A p) w p)
  have hbad_expand : ∑ p ∈ badPrimes z₁ z₂ good, sieveSum (multiplesPart A p) w p
      = ∑ p ∈ badPrimes z₁ z₂ good, sieveSum (multiplesPart A p) w z₁
        - harmanDiscarded A w z₁ z₂ good := by
    rw [harmanDiscarded]
    have hstep : ∀ p ∈ badPrimes z₁ z₂ good,
        sieveSum (multiplesPart A p) w p
          = sieveSum (multiplesPart A p) w z₁
            - ∑ q ∈ (Finset.Ico z₁ p).filter Nat.Prime,
                sieveSum (multiplesPart A (p * q)) w q := by
      intro p hp
      have hpP : p ∈ (Finset.Ico z₁ z₂).filter Nat.Prime := (Finset.mem_filter.mp hp).1
      have hz1p : z₁ ≤ p := (Finset.mem_Ico.mp (Finset.mem_filter.mp hpP).1).1
      have hb := buchstab_identity_finset (multiplesPart A p) w hz1p
      rw [hb]
      congr 1
      refine Finset.sum_congr rfl ?_
      intro q hq
      have hpprime : p.Prime := (Finset.mem_filter.mp hpP).2
      have hqprime : q.Prime := (Finset.mem_filter.mp hq).2
      have hqlt : q < p := (Finset.mem_Ico.mp (Finset.mem_filter.mp hq).1).2
      rw [multiplesPart_multiplesPart A hpprime hqprime (by omega)]
    rw [Finset.sum_congr rfl hstep, Finset.sum_sub_distrib]
  rw [hsplit, hbad_expand]
  ring

/-- Nonnegativity of a sieve sum for a weight which is nonnegative on `A`. -/
lemma sieveSum_nonneg {A : Finset ℕ} {w : ℕ → ℝ} (hw : ∀ n ∈ A, 0 ≤ w n) (z : ℕ) :
    0 ≤ sieveSum A w z := by
  rw [sieveSum_eq_sum_filter]
  refine Finset.sum_nonneg ?_
  intro n hn
  exact hw n (Finset.mem_filter.mp hn).1

/-- The discarded remainder is nonnegative when the weight is nonnegative on
`A`. -/
lemma harmanDiscarded_nonneg (A : Finset ℕ) (w : ℕ → ℝ) (z₁ z₂ : ℕ) (good : ℕ → Prop)
    [DecidablePred good] (hw : ∀ n ∈ A, 0 ≤ w n) :
    0 ≤ harmanDiscarded A w z₁ z₂ good := by
  rw [harmanDiscarded]
  refine Finset.sum_nonneg ?_
  intro p _hp
  refine Finset.sum_nonneg ?_
  intro q _hq
  refine sieveSum_nonneg ?_ q
  intro n hn
  exact hw n (Finset.mem_filter.mp hn).1

/-- **Harman role decomposition, lower bound.** For a weight nonnegative on
`A`, the discarded second-order remainder of the bad roles is nonnegative; so
the good-role first-order terms and the base-level bad-role terms give a lower
bound for `S(A, w, z₂)`. -/
theorem harman_role_decomposition_lower_bound (A : Finset ℕ) (w : ℕ → ℝ) {z₁ z₂ : ℕ}
    (h : z₁ ≤ z₂) (good : ℕ → Prop) [DecidablePred good] (hw : ∀ n ∈ A, 0 ≤ w n) :
    sieveSum A w z₂
      ≥ sieveSum A w z₁
        - ∑ p ∈ goodPrimes z₁ z₂ good, sieveSum (multiplesPart A p) w p
        - ∑ p ∈ badPrimes z₁ z₂ good, sieveSum (multiplesPart A p) w z₁ := by
  rw [harman_role_split_identity A w h good]
  have hD := harmanDiscarded_nonneg A w z₁ z₂ good hw
  linarith

/-- **Harman comparison principle.** Let `w` be a real weight nonnegative on
`A` and `w*` a comparison weight. Suppose:

* the base value is controlled below: `S(A, w*, z₁) - Ebase ≤ S(A, w, z₁)`;
* each good role of `w` exceeds that of `w*` by at most `egood p`;
* each bad role at the base level of `w` exceeds that of `w*` by at most `ebad p`;
* `Ebase + ∑_{good} egood + ∑_{bad} ebad ≤ E`.

Then the role lower bound for `w`, the exact role split identity for `w*`, and
`0 ≤ harmanDiscarded(w*)` give

` S(A, w, z₂) ≥ S(A, w*, z₂) - harmanDiscarded(w*) - E `.

The comparison weight `w*` is not required to be nonnegative for the algebraic
inequality; when it is, `harmanDiscarded_nonneg` exhibits the subtracted term
as a nonnegative loss. -/
theorem harman_comparison_lower_bound (A : Finset ℕ) (w wstar : ℕ → ℝ) {z₁ z₂ : ℕ}
    (h : z₁ ≤ z₂) (good : ℕ → Prop) [DecidablePred good] (hw : ∀ n ∈ A, 0 ≤ w n)
    (egood ebad : ℕ → ℝ) {E Ebase : ℝ}
    (hbase : sieveSum A wstar z₁ - Ebase ≤ sieveSum A w z₁)
    (hgood : ∀ p ∈ goodPrimes z₁ z₂ good,
      sieveSum (multiplesPart A p) w p ≤ sieveSum (multiplesPart A p) wstar p + egood p)
    (hbad : ∀ p ∈ badPrimes z₁ z₂ good,
      sieveSum (multiplesPart A p) w z₁ ≤ sieveSum (multiplesPart A p) wstar z₁ + ebad p)
    (hE : Ebase + (∑ p ∈ goodPrimes z₁ z₂ good, egood p)
        + (∑ p ∈ badPrimes z₁ z₂ good, ebad p) ≤ E) :
    sieveSum A wstar z₂ - harmanDiscarded A wstar z₁ z₂ good - E ≤ sieveSum A w z₂ := by
  have hlow := harman_role_decomposition_lower_bound A w h good hw
  have hG : ∑ p ∈ goodPrimes z₁ z₂ good, sieveSum (multiplesPart A p) w p
      ≤ (∑ p ∈ goodPrimes z₁ z₂ good, sieveSum (multiplesPart A p) wstar p)
        + ∑ p ∈ goodPrimes z₁ z₂ good, egood p := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hgood
  have hB : ∑ p ∈ badPrimes z₁ z₂ good, sieveSum (multiplesPart A p) w z₁
      ≤ (∑ p ∈ badPrimes z₁ z₂ good, sieveSum (multiplesPart A p) wstar z₁)
        + ∑ p ∈ badPrimes z₁ z₂ good, ebad p := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hbad
  have hstar := harman_role_split_identity A wstar h good
  linarith

end GoldbachCircleToolkit.HarmanBuchstabSieve
