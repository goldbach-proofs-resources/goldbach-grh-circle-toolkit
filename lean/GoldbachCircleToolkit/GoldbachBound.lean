/-
# The two-dimensional sieve applied to Goldbach representations (`GoldbachBound.lean`)

`GoldbachBound.lean` turns the two-dimensional sieve of `PairSieve.lean` into an
explicit bound for the number of Goldbach representations of an even integer `n`:

```lean
theorem goldbach_reps_le (n z : ℕ) (hz : 1 ≤ z)
    (hn : Nat.Coprime n (oddPrimesProd z)) :
    #{u ≤ n : u.Prime ∧ (n - u).Prime} ≤ n · ∏_{odd p ≤ z} (1 - 2/p) + τ(M)² + 2(z+1)
```

where `M = oddPrimesProd z = ∏_{p ≤ z, p odd} p`.

**Why the modulus is odd.**  If `2` were part of the modulus, the sieve's local factor
would be `1 - 2/2 = 0`, and the hypothesis `Nat.Coprime n M` would already be false for
every even `n` as soon as `z ≥ 2` — the bound would be vacuous exactly where it is meant
to apply.  For an even `n` the correct local density at `p = 2` is `1 - 1/2`, so the
modulus must contain only odd primes; `coprime_two_mul_prime_oddPrimesProd` records a
concrete non-vacuous case (`n = 2q`, `q > z` prime).

The factor `∏_{odd p ≤ z} (1 - 2/p)` is the Eratosthenes–Legendre constant of the
two-dimensional sieve.  The singular-series correction `∏_{p | n}(p-1)/(p-2)` for
`p | n` is *not* included: the two-dimensional sieve's error term zeroes every term with
`¬ d.Coprime e`, so the sharp constant requires splitting the double sum by `gcd(d,e)`.
-/

import GoldbachCircleToolkit.PairSieve

open Finset
open scoped ArithmeticFunction.Moebius

open GoldbachCircleToolkit.SelbergSieve
open GoldbachCircleToolkit.PairSieve

namespace GoldbachCircleToolkit.GoldbachBound

/-- The product of the **odd** primes up to `z`.  Dropping `2` from the modulus is
what makes the Goldbach bound usable for even `n`. -/
def oddPrimesProd (z : ℕ) : ℕ := ((Nat.primesLE z).filter (fun p => p ≠ 2)).prod id

/-- A prime `u > z` is coprime to the product of the odd primes up to `z`. -/
lemma coprime_oddPrimesProd_of_lt {u z : ℕ} (hu : u.Prime) (hz : z < u) :
    Nat.Coprime u (oddPrimesProd z) := by
  rw [oddPrimesProd, Nat.coprime_prod_right_iff]
  intro p hp
  obtain ⟨hpz, hpp⟩ := Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1
  change Nat.Coprime u p
  rw [Nat.coprime_primes hu hpp]
  intro hup
  omega

/-- `oddPrimesProd` is squarefree. -/
lemma squarefree_oddPrimesProd (z : ℕ) : Squarefree (oddPrimesProd z) := by
  have hpf : (oddPrimesProd z).primeFactors = (Nat.primesLE z).filter (fun p => p ≠ 2) := by
    rw [oddPrimesProd]
    refine Nat.primeFactors_prod ?_
    intro p hp
    exact (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2
  have h := Nat.squarefree_prod_primeFactors (oddPrimesProd z)
  rwa [hpf] at h

/-- Goldbach representations of `n` are contained in the two-dimensional sieve's
count, up to the primes below `z` on either side. -/
lemma filter_goldbach_subset (n z : ℕ) :
    (Finset.range (n + 1)).filter (fun u => u.Prime ∧ (n - u).Prime) ⊆
      (Finset.range (n + 1)).filter
          (fun u => Nat.Coprime u (oddPrimesProd z) ∧
                    Nat.Coprime (n - u) (oddPrimesProd z))
        ∪ ((Finset.range (n + 1)).filter (fun u => u ≤ z)
            ∪ (Finset.range (n + 1)).filter (fun u => n - u ≤ z)) := by
  intro u hu
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union] at hu ⊢
  obtain ⟨hlt, hpu, hqv⟩ := hu
  by_cases hz1 : u ≤ z
  · exact Or.inr (Or.inl ⟨hlt, hz1⟩)
  · by_cases hz2 : n - u ≤ z
    · exact Or.inr (Or.inr ⟨hlt, hz2⟩)
    · exact Or.inl ⟨hlt, coprime_oddPrimesProd_of_lt hpu (Nat.lt_of_not_le hz1),
        coprime_oddPrimesProd_of_lt hqv (Nat.lt_of_not_le hz2)⟩

/-- Product of two indicator functions is the indicator of the conjunction. -/
lemma ite_mul_ite (a b : Prop) [Decidable a] [Decidable b] :
    ((if a then (1 : ℝ) else 0) * (if b then (1 : ℝ) else 0))
      = (if (a ∧ b) then 1 else 0) := by
  by_cases ha : a <;> by_cases hb : b <;> simp [ha, hb]

/-- `oddPrimesProd z` is odd, hence coprime to `2`. -/
lemma coprime_two_oddPrimesProd (z : ℕ) : Nat.Coprime 2 (oddPrimesProd z) := by
  rw [oddPrimesProd, Nat.coprime_prod_right_iff]
  intro p hp
  obtain ⟨hpz, hpp⟩ := Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1
  have hne : p ≠ 2 := (Finset.mem_filter.mp hp).2
  change Nat.Coprime 2 p
  rw [Nat.coprime_primes Nat.prime_two hpp]
  exact fun h => hne h.symm

/-- The Goldbach bound is not vacuous for even `n`: `n = 2q` with `q > z` prime is
coprime to the odd-prime modulus. -/
lemma coprime_two_mul_prime_oddPrimesProd {q z : ℕ} (hq : q.Prime) (hz : z < q) :
    Nat.Coprime (2 * q) (oddPrimesProd z) := by
  rw [Nat.coprime_mul_iff_left]
  refine ⟨coprime_two_oddPrimesProd z, ?_⟩
  rw [oddPrimesProd, Nat.coprime_prod_right_iff]
  intro p hp
  obtain ⟨hpz, hpp⟩ := Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1
  change Nat.Coprime q p
  rw [Nat.coprime_primes hq hpp]
  intro hqp
  omega

/-- **Goldbach upper bound from the two-dimensional sieve.**  For a squarefree odd
modulus `M = ∏_{p ≤ z, p odd} p` coprime to `n`, the number of `u ≤ n` with both
`u` and `n - u` prime is at most `n · ∏_{odd p ≤ z} (1 - 2/p) + τ(M)² + 2(z+1)`.
Since `2 ∤ M`, this applies to even `n`. -/
theorem goldbach_reps_le (n z : ℕ) (hz : 1 ≤ z)
    (hn : Nat.Coprime n (oddPrimesProd z)) :
    (((Finset.range (n + 1)).filter (fun u => u.Prime ∧ (n - u).Prime)).card : ℝ)
      ≤ (n : ℝ) * ∏ p ∈ (Nat.primesLE z).filter (fun p => p ≠ 2), (1 - 2 / (p : ℝ))
          + (((oddPrimesProd z).divisors.card : ℕ) : ℝ) ^ 2
          + 2 * ((z : ℝ) + 1) := by
  classical
  set M := oddPrimesProd z with hMdef
  have hM0 : M ≠ 0 := by
    rw [hMdef, oddPrimesProd]
    refine Finset.prod_ne_zero_iff.2 ?_
    intro p hp
    exact (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2.ne_zero
  have hpf : M.primeFactors = (Nat.primesLE z).filter (fun p => p ≠ 2) := by
    rw [hMdef, oddPrimesProd]
    refine Nat.primeFactors_prod ?_
    intro p hp
    exact (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2
  have hM : Squarefree M := by
    rw [hMdef]
    exact squarefree_oddPrimesProd z
  set reps := (Finset.range (n + 1)).filter (fun u => u.Prime ∧ (n - u).Prime) with hreps
  set A := (Finset.range (n + 1)).filter
    (fun u => Nat.Coprime u M ∧ Nat.Coprime (n - u) M) with hAdef
  set B := (Finset.range (n + 1)).filter (fun u => u ≤ z) with hBdef
  set C := (Finset.range (n + 1)).filter (fun u => n - u ≤ z) with hCdef
  have hsub : reps ⊆ A ∪ (B ∪ C) := by
    rw [hreps, hAdef, hBdef, hCdef, hMdef]
    exact filter_goldbach_subset n z
  have hcard1 : (reps.card : ℝ) ≤ (A.card : ℝ) + ((B ∪ C).card : ℝ) := by
    have hle := Finset.card_le_card hsub
    have h3 := Finset.card_union_le A (B ∪ C)
    have : reps.card ≤ A.card + (B ∪ C).card := le_trans hle h3
    exact_mod_cast this
  have hcard2 : ((B ∪ C).card : ℝ) ≤ (B.card : ℝ) + (C.card : ℝ) := by
    have h3 : (B ∪ C).card ≤ B.card + C.card := Finset.card_union_le B C
    exact_mod_cast h3
  have hAeq : ((A.card : ℕ) : ℝ) = pairSiftedSum n M := by
    rw [hAdef, Finset.card_filter]
    push_cast
    unfold pairSiftedSum
    exact Finset.sum_congr rfl (fun u _ => (ite_mul_ite _ _).symm)
  have hBle : ((B.card : ℕ) : ℝ) ≤ (z : ℝ) + 1 := by
    rw [hBdef]
    have hsubB : (Finset.range (n + 1)).filter (fun u => u ≤ z) ⊆ Finset.range (z + 1) := by
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_range] at hu ⊢
      omega
    have hc := Finset.card_le_card hsubB
    rw [Finset.card_range] at hc
    have : ((z + 1 : ℕ) : ℝ) = (z : ℝ) + 1 := by push_cast; ring
    calc (((Finset.range (n + 1)).filter (fun u => u ≤ z)).card : ℝ)
        ≤ ((z + 1 : ℕ) : ℝ) := by exact_mod_cast hc
      _ = (z : ℝ) + 1 := this
  have hCle : ((C.card : ℕ) : ℝ) ≤ (z : ℝ) + 1 := by
    rw [hCdef]
    have hsubC : (Finset.range (n + 1)).filter (fun u => n - u ≤ z) ⊆ Finset.Icc (n - z) n := by
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_range] at hu
      simp only [Finset.mem_Icc]
      omega
    have hc := Finset.card_le_card hsubC
    have hIcc : ((Finset.Icc (n - z) n).card : ℝ) ≤ (z : ℝ) + 1 := by
      have h : (Finset.Icc (n - z) n).card ≤ z + 1 := by
        rw [Nat.card_Icc]
        omega
      exact_mod_cast h
    calc (((Finset.range (n + 1)).filter (fun u => n - u ≤ z)).card : ℝ)
        ≤ ((Finset.Icc (n - z) n).card : ℝ) := by exact_mod_cast hc
      _ ≤ (z : ℝ) + 1 := hIcc
  have hbound := pair_sift_bound n M hM hn
  rw [hpf] at hbound
  linarith

/-! ### Local densities (building blocks of the singular series) -/

/-- For `p ∣ n`, `n > 0` and `u < p` (so `u ≤ n`), the residues `u` and `n - u` are
simultaneously divisible by `p` exactly when `u` is. -/
lemma dvd_sub_iff_dvd_of_dvd {p n u : ℕ} (hpn : p ∣ n) (hn : 0 < n) (hu : u < p) :
    (p ∣ (n - u) ↔ p ∣ u) := by
  have hp0 : 0 < p := by
    rcases Nat.eq_zero_or_pos p with rfl | h
    · simp at hpn
      omega
    · exact h
  have hu_le_n : u ≤ n := by
    obtain ⟨k, hk⟩ := hpn
    have hk0 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | h
      · rw [Nat.mul_zero] at hk
        omega
      · exact h
    nlinarith
  have h1 : (u ≡ n [MOD p]) ↔ p ∣ (n - u) := Nat.modEq_iff_dvd' hu_le_n
  have h2 : (u ≡ n [MOD p]) ↔ (u ≡ 0 [MOD p]) := by
    constructor
    · intro h
      exact h.trans (Nat.modEq_zero_iff_dvd.mpr hpn)
    · intro h
      exact h.trans (Nat.modEq_zero_iff_dvd.mpr hpn).symm
  have h3 : (u ≡ 0 [MOD p]) ↔ p ∣ u := Nat.modEq_zero_iff_dvd
  exact (h1.symm.trans (h2.trans h3))

/-- If `p ∣ n` with `n > 0`, then among the residues `0, …, p-1` exactly `p - 1` have
both `u` and `n - u` coprime to `p` (the local density `1 - 1/p`). -/
lemma card_filter_not_dvd_of_dvd {p n : ℕ} (hp : p.Prime) (hpn : p ∣ n) (hn : 0 < n) :
    ((Finset.Ico 0 p).filter (fun u => ¬ p ∣ u ∧ ¬ p ∣ (n - u))).card = p - 1 := by
  have hp0 : 0 < p := hp.pos
  have hset : ((Finset.Ico 0 p).filter (fun u => ¬ p ∣ u ∧ ¬ p ∣ (n - u)))
      = ((Finset.Ico 0 p).filter (fun u => ¬ p ∣ u)) := by
    refine Finset.filter_congr ?_
    intro u hu
    have hu_lt : u < p := (Finset.mem_Ico.mp hu).2
    rw [dvd_sub_iff_dvd_of_dvd hpn hn hu_lt]
    tauto
  have hmem0 : (0 : ℕ) ∈ Finset.Ico 0 p := Finset.mem_Ico.mpr ⟨le_rfl, hp0⟩
  have herase : ((Finset.Ico 0 p).filter (fun u => ¬ p ∣ u)) = (Finset.Ico 0 p).erase 0 := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hu, hnd⟩
      refine ⟨?_, hu⟩
      rintro rfl
      exact hnd (Nat.dvd_zero p)
    · rintro ⟨hne, hu⟩
      have hu_lt : u < p := (Finset.mem_Ico.mp hu).2
      refine ⟨hu, ?_⟩
      intro hdvd
      have hpos : 0 < u := by
        rcases Nat.eq_zero_or_pos u with rfl | h
        · exact absurd rfl hne
        · exact h
      exact Nat.not_dvd_of_pos_of_lt hpos hu_lt hdvd
  rw [hset, herase, Finset.card_erase_of_mem hmem0, Nat.card_Ico, Nat.sub_zero]

/-- If `p ∤ n`, then `p ∣ n - u` exactly when `u ≡ n (mod p)`, for `u ≤ n`. -/
lemma dvd_sub_iff_eq_mod_of_not_dvd {p n u : ℕ} (hu : u < p) (hup : u ≤ n) :
    (p ∣ (n - u) ↔ u = n % p) := by
  have h1 : (u ≡ n [MOD p]) ↔ p ∣ (n - u) := Nat.modEq_iff_dvd' hup
  rw [← h1, Nat.ModEq, Nat.mod_eq_of_lt hu]

/-- If `p ∤ n`, exactly `p - 2` of the residues `0, …, p-1` have both `u` and
`n - u` coprime to `p` (the local density `1 - 2/p`). -/
lemma card_filter_not_dvd_of_not_dvd {p n : ℕ} (hp : p.Prime) (hn : ¬ p ∣ n)
    (hpn : p ≤ n) :
    ((Finset.Ico 0 p).filter (fun u => ¬ p ∣ u ∧ ¬ p ∣ (n - u))).card = p - 2 := by
  have hp0 : 0 < p := hp.pos
  have hmod_lt : n % p < p := Nat.mod_lt _ hp0
  have hmod_ne : n % p ≠ 0 := by
    intro h
    exact hn (Nat.dvd_of_mod_eq_zero h)
  have hset : ((Finset.Ico 0 p).filter (fun u => ¬ p ∣ u ∧ ¬ p ∣ (n - u)))
      = ((Finset.Ico 0 p).erase 0).erase (n % p) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨h0, hu_lt⟩, hnd1, hnd2⟩
      have hup : u ≤ n := by omega
      refine ⟨?_, ?_, h0, hu_lt⟩
      · intro h
        exact hnd2 ((dvd_sub_iff_eq_mod_of_not_dvd hu_lt hup).mpr h)
      · intro h
        subst h
        exact hnd1 (Nat.dvd_zero p)
    · rintro ⟨hne_mod, hne0, h0, hu_lt⟩
      have hup : u ≤ n := by omega
      refine ⟨⟨h0, hu_lt⟩, ?_, ?_⟩
      · intro hdvd
        have hzero : u = 0 := by
          rcases Nat.eq_zero_or_pos u with h | h
          · exact h
          · exact absurd hdvd (Nat.not_dvd_of_pos_of_lt h hu_lt)
        exact hne0 hzero
      · intro hdvd
        exact hne_mod ((dvd_sub_iff_eq_mod_of_not_dvd hu_lt hup).mp hdvd)
  have hmem0 : (0 : ℕ) ∈ Finset.Ico 0 p := Finset.mem_Ico.mpr ⟨le_rfl, hp0⟩
  have hmemmod : n % p ∈ (Finset.Ico 0 p).erase 0 := by
    simp only [Finset.mem_erase, Finset.mem_Ico]
    exact ⟨hmod_ne, Nat.zero_le _, hmod_lt⟩
  rw [hset, Finset.card_erase_of_mem hmemmod, Finset.card_erase_of_mem hmem0, Nat.card_Ico,
    Nat.sub_zero]
  omega

/-! ### Two-dimensional pair counts and the Chinese remainder theorem -/

def pairCountZ (M b : ℕ) : ℕ :=
  if h : M = 0 then 0
  else
    letI : NeZero M := ⟨h⟩
    (Finset.univ.filter (fun x : ZMod M => IsUnit x ∧ IsUnit ((b : ZMod M) - x))).card

set_option linter.style.haveILetI false in
lemma pairCountZ_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hmn : m.Coprime n) (b : ℕ) :
    pairCountZ (m * n) b = pairCountZ m b * pairCountZ n b := by
  letI : NeZero m := ⟨hm⟩
  letI : NeZero n := ⟨hn⟩
  letI : NeZero (m * n) := ⟨Nat.mul_ne_zero hm hn⟩
  rw [pairCountZ, pairCountZ, pairCountZ, dite_eq_right (Nat.mul_ne_zero hm hn), dite_eq_right hm,
    dite_eq_right hn]
  rw [← Fintype.card_subtype (p := fun x : ZMod (m * n) => IsUnit x ∧ IsUnit ((b : ZMod (m * n)) - x)),
    ← Fintype.card_subtype (p := fun x : ZMod m => IsUnit x ∧ IsUnit ((b : ZMod m) - x)),
    ← Fintype.card_subtype (p := fun x : ZMod n => IsUnit x ∧ IsUnit ((b : ZMod n) - x)),
    ← Fintype.card_prod]
  have hb : (ZMod.chineseRemainder hmn) (b : ZMod (m * n)) = ((b : ZMod m), (b : ZMod n)) := by
    refine Prod.ext ?_ ?_
    · simp [ZMod.chineseRemainder]
    · simp [ZMod.chineseRemainder]
  have hsub : ∀ x : ZMod (m * n),
      (ZMod.chineseRemainder hmn) ((b : ZMod (m * n)) - x)
        = ((b : ZMod m) - ((ZMod.chineseRemainder hmn) x).1,
           (b : ZMod n) - ((ZMod.chineseRemainder hmn) x).2) := by
    intro x
    rw [map_sub, hb]
    rfl
  let q : ZMod m × ZMod n → Prop := fun z =>
    (IsUnit z.1 ∧ IsUnit ((b : ZMod m) - z.1)) ∧ (IsUnit z.2 ∧ IsUnit ((b : ZMod n) - z.2))
  have e1 : {x : ZMod (m * n) // IsUnit x ∧ IsUnit ((b : ZMod (m * n)) - x)} ≃ {z // q z} :=
    (ZMod.chineseRemainder hmn).toEquiv.subtypeEquiv (q := q) (by
      intro x
      constructor
      · rintro ⟨h1, h2⟩
        have h1' : IsUnit ((ZMod.chineseRemainder hmn) x) := h1.map _
        have h2' : IsUnit ((ZMod.chineseRemainder hmn) ((b : ZMod (m * n)) - x)) := h2.map _
        rw [hsub] at h2'
        rw [Prod.isUnit_iff] at h1' h2'
        exact ⟨⟨h1'.1, h2'.1⟩, ⟨h1'.2, h2'.2⟩⟩
      · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
        have h2' : IsUnit ((ZMod.chineseRemainder hmn) ((b : ZMod (m * n)) - x)) := by
          rw [hsub]
          exact Prod.isUnit_iff.mpr ⟨h2, h4⟩
        have h1' : IsUnit ((ZMod.chineseRemainder hmn) x) := Prod.isUnit_iff.mpr ⟨h1, h3⟩
        exact ⟨by simpa using h1'.map (ZMod.chineseRemainder hmn).symm,
          by simpa using h2'.map (ZMod.chineseRemainder hmn).symm⟩)
  have e2 : {z : ZMod m × ZMod n //
      (IsUnit z.1 ∧ IsUnit ((b : ZMod m) - z.1)) ∧ (IsUnit z.2 ∧ IsUnit ((b : ZMod n) - z.2))}
      ≃ {x : ZMod m // IsUnit x ∧ IsUnit ((b : ZMod m) - x)}
        × {x : ZMod n // IsUnit x ∧ IsUnit ((b : ZMod n) - x)} :=
    Equiv.subtypeProdEquivProd (p := fun x : ZMod m => IsUnit x ∧ IsUnit ((b : ZMod m) - x))
      (q := fun x : ZMod n => IsUnit x ∧ IsUnit ((b : ZMod n) - x))
  exact Fintype.card_congr (e1.trans e2)

/-! ### The single-prime pair count -/

lemma zmod_natCast_eq_zero_iff_dvd {p b : ℕ} : ((b : ZMod p) = 0) ↔ p ∣ b := by
  rw [← Nat.cast_zero (R := ZMod p), ZMod.natCast_eq_natCast_iff, Nat.modEq_zero_iff_dvd]

set_option linter.style.haveILetI false in
lemma pairCountZ_prime {p : ℕ} (hp : p.Prime) (b : ℕ) :
    pairCountZ p b = if p ∣ b then p - 1 else p - 2 := by
  have hp0 : p ≠ 0 := hp.ne_zero
  haveI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp0⟩
  have hset : (Finset.univ.filter (fun x : ZMod p => IsUnit x ∧ IsUnit ((b : ZMod p) - x)))
      = Finset.univ.filter (fun x : ZMod p => x ≠ 0 ∧ x ≠ (b : ZMod p)) := by
    refine Finset.filter_congr ?_
    intro x _
    rw [isUnit_iff_ne_zero, isUnit_iff_ne_zero, sub_ne_zero]
    tauto
  have hcard : (Finset.univ.filter (fun x : ZMod p => x ≠ 0 ∧ x ≠ (b : ZMod p))).card
      = if (b : ZMod p) = 0 then p - 1 else p - 2 := by
    by_cases hb : (b : ZMod p) = 0
    · have hset' : (Finset.univ.filter (fun x : ZMod p => x ≠ 0 ∧ x ≠ (b : ZMod p)))
          = Finset.univ.erase 0 := by
        rw [hb]
        ext x
        simp [ne_eq]
      rw [hset', hb, ite_eq_left rfl, Finset.card_erase_of_mem (Finset.mem_univ 0),
        Finset.card_univ, ZMod.card p]
    · have hset' : (Finset.univ.filter (fun x : ZMod p => x ≠ 0 ∧ x ≠ (b : ZMod p)))
          = (Finset.univ.erase 0).erase (b : ZMod p) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq]
        tauto
      have hmem : (b : ZMod p) ∈ Finset.univ.erase (0 : ZMod p) := by
        simp [hb]
      rw [hset', ite_eq_right hb, Finset.card_erase_of_mem hmem,
        Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod p)), Finset.card_univ, ZMod.card p]
      omega
  rw [pairCountZ, dite_eq_right hp0, hset, hcard]
  by_cases hpb : p ∣ b
  · rw [ite_eq_left hpb, ite_eq_left (zmod_natCast_eq_zero_iff_dvd.mpr hpb)]
  · rw [ite_eq_right hpb, ite_eq_right (fun h => hpb (zmod_natCast_eq_zero_iff_dvd.mp h))]

/-! ### The two-dimensional pair count as an Euler product -/

lemma pairCountZ_one (b : ℕ) : pairCountZ 1 b = 1 := by
  have hunit : ∀ x : ZMod 1, IsUnit x := fun x => by
    have hx : x = 0 := Subsingleton.elim x 0
    rw [hx]
    have h0 : (0 : ZMod 1) = 1 := Subsingleton.elim _ _
    rw [h0]
    exact isUnit_one
  rw [pairCountZ, dite_eq_right (by norm_num : (1 : ℕ) ≠ 0)]
  have hset : (Finset.univ.filter (fun x : ZMod 1 => IsUnit x ∧ IsUnit ((b : ZMod 1) - x)))
      = Finset.univ :=
    Finset.filter_true_of_mem (fun x _ => ⟨hunit x, hunit _⟩)
  rw [hset, Finset.card_univ, ZMod.card]

lemma squarefree_coprime_div {M p : ℕ} (hM : Squarefree M) (hp : p.Prime) (hpd : p ∣ M) :
    p.Coprime (M / p) := by
  rw [Nat.Prime.coprime_iff_not_dvd hp]
  intro hdiv
  have hsq : p * p ∣ M := by
    obtain ⟨k, hk⟩ := hdiv
    have hMp : M = p * (M / p) := (Nat.mul_div_cancel' hpd).symm
    rw [hMp, hk]
    exact ⟨k, by ring⟩
  exact hp.ne_one (Nat.isUnit_iff.mp (hM p hsq))

set_option linter.style.haveILetI false in
lemma pairCountZ_prod_primeFactors (M : ℕ) (hM0 : M ≠ 0) (hM : Squarefree M) (b : ℕ) :
    pairCountZ M b = ∏ p ∈ M.primeFactors, (if p ∣ b then p - 1 else p - 2) := by
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr hM0) with h1 | hgt
    · subst h1
      have hpf : (1 : ℕ).primeFactors = ∅ := by simp
      rw [pairCountZ_one, hpf, Finset.prod_empty]
    · obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hgt.ne'
      have hp0 : p ≠ 0 := hp.ne_zero
      have hMp : M = p * (M / p) := (Nat.mul_div_cancel' hpd).symm
      have hm0 : M / p ≠ 0 := by
        rintro h
        rw [h, Nat.mul_zero] at hMp
        exact hM0 hMp
      have hmsq : Squarefree (M / p) :=
        fun x hx => hM x (dvd_trans hx (Nat.div_dvd_of_dvd hpd))
      have hmlt : M / p < M := Nat.div_lt_self (Nat.pos_of_ne_zero hM0) hp.one_lt
      have hcop : p.Coprime (M / p) := squarefree_coprime_div hM hp hpd
      have hprod : M.primeFactors = insert p (M / p).primeFactors := by
        conv_lhs => rw [hMp]
        rw [Nat.primeFactors_mul hp0 hm0, hp.primeFactors]
        rfl
      have hnotmem : p ∉ (M / p).primeFactors := by
        rw [Nat.mem_primeFactors]
        exact fun h => (Nat.Prime.coprime_iff_not_dvd hp).mp hcop h.2.1
      calc pairCountZ M b
          = pairCountZ (p * (M / p)) b := congrArg (fun X => pairCountZ X b) hMp
        _ = pairCountZ p b * pairCountZ (M / p) b := pairCountZ_mul hp0 hm0 hcop b
        _ = (if p ∣ b then p - 1 else p - 2) * pairCountZ (M / p) b := by
              rw [pairCountZ_prime hp b]
        _ = (if p ∣ b then p - 1 else p - 2)
              * ∏ q ∈ (M / p).primeFactors, (if q ∣ b then q - 1 else q - 2) := by
              rw [ih (M / p) hmlt hm0 hmsq]
        _ = ∏ q ∈ insert p (M / p).primeFactors, (if q ∣ b then q - 1 else q - 2) := by
              rw [Finset.prod_insert hnotmem]
        _ = ∏ q ∈ M.primeFactors, (if q ∣ b then q - 1 else q - 2) := by rw [← hprod]

/-! ### Range of the pair count: the two local products -/

lemma pairCountZ_le_prod_sub_one (M b : ℕ) (hM0 : M ≠ 0) (hM : Squarefree M) :
    pairCountZ M b ≤ ∏ p ∈ M.primeFactors, (p - 1) := by
  rw [pairCountZ_prod_primeFactors M hM0 hM b]
  refine Finset.prod_le_prod (fun p hp => ?_)
  by_cases hpb : p ∣ b
  · rw [ite_eq_left hpb]
  · rw [ite_eq_right hpb]
    omega

lemma prod_sub_two_le_pairCountZ (M b : ℕ) (hM0 : M ≠ 0) (hM : Squarefree M)
    (hb : Nat.Coprime b M) :
    ∏ p ∈ M.primeFactors, (p - 2) ≤ pairCountZ M b := by
  rw [pairCountZ_prod_primeFactors M hM0 hM b]
  refine Finset.prod_le_prod (fun p hp => ?_)
  have hp' : p.Prime := (Nat.mem_primeFactors.mp hp).1
  have hpd : p ∣ M := (Nat.mem_primeFactors.mp hp).2.1
  have hnpb : ¬ p ∣ b := by
    intro hpb
    have hcop : Nat.Coprime p b := (hb.coprime_dvd_right hpd).symm
    exact (Nat.Prime.coprime_iff_not_dvd hp').mp hcop hpb
  rw [ite_eq_right hnpb]

lemma pairCountZ_between_prod (M b : ℕ) (hM0 : M ≠ 0) (hM : Squarefree M)
    (hb : Nat.Coprime b M) :
    ∏ p ∈ M.primeFactors, (p - 2) ≤ pairCountZ M b
      ∧ pairCountZ M b ≤ ∏ p ∈ M.primeFactors, (p - 1) :=
  ⟨prod_sub_two_le_pairCountZ M b hM0 hM hb, pairCountZ_le_prod_sub_one M b hM0 hM⟩

lemma pairCountZ_eq_prod_sub_two_of_coprime (M b : ℕ) (hM0 : M ≠ 0) (hM : Squarefree M)
    (hb : Nat.Coprime b M) :
    pairCountZ M b = ∏ p ∈ M.primeFactors, (p - 2) := by
  rw [pairCountZ_prod_primeFactors M hM0 hM b]
  refine Finset.prod_congr rfl (fun p hp => ?_)
  have hp' : p.Prime := (Nat.mem_primeFactors.mp hp).1
  have hpd : p ∣ M := (Nat.mem_primeFactors.mp hp).2.1
  have hnpb : ¬ p ∣ b := by
    intro hpb
    have hcop : Nat.Coprime p b := (hb.coprime_dvd_right hpd).symm
    exact (Nat.Prime.coprime_iff_not_dvd hp').mp hcop hpb
  rw [ite_eq_right hnpb]

lemma sum_mul_pairCountZ_le (M n : ℕ) (hM0 : M ≠ 0) (hM : Squarefree M) (w : ℕ → ℝ)
    (hw : ∀ d, 0 ≤ w d) :
    ∑ d ∈ M.divisors, w d * (pairCountZ M (n - d) : ℝ)
      ≤ (∑ d ∈ M.divisors, w d) * ((∏ p ∈ M.primeFactors, (p - 1) : ℕ) : ℝ) := by
  have hle : ∑ d ∈ M.divisors, w d * (pairCountZ M (n - d) : ℝ)
      ≤ ∑ d ∈ M.divisors, w d * ((∏ p ∈ M.primeFactors, (p - 1) : ℕ) : ℝ) := by
    refine Finset.sum_le_sum (fun d hd => ?_)
    refine mul_le_mul_of_nonneg_left ?_ (hw d)
    exact_mod_cast pairCountZ_le_prod_sub_one M (n - d) hM0 hM
  calc ∑ d ∈ M.divisors, w d * (pairCountZ M (n - d) : ℝ)
      ≤ ∑ d ∈ M.divisors, w d * ((∏ p ∈ M.primeFactors, (p - 1) : ℕ) : ℝ) := hle
    _ = (∑ d ∈ M.divisors, w d) * ((∏ p ∈ M.primeFactors, (p - 1) : ℕ) : ℝ) := by
          rw [Finset.sum_mul]

end GoldbachCircleToolkit.GoldbachBound
