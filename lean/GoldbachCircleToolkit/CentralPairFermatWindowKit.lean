import Mathlib

/-!
Copyright (c) 2026 Xsingh-Luo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Fermat-window counting versus central Goldbach pairs

For a modulus `m` and a residue window `[A, 2A)` that sits below `m`, Fermat's little
theorem in the form `a^(m-1) ≡ 1 (mod m)` is satisfied by *every* unit `a` of the window.
Consequently, summing the number of solutions of `a^(m-1) % m = 1` over a family of
window-compatible moduli `m = N - p` that are prime yields at least `A` per modulus.

This module isolates the reusable half of that observation: a purely combinatorial
inequality

  `A N * #{p : p prime ∧ N - p prime ∧ p ∈ [N/3, 2N/3]} ≤ T N`,

together with the squaring step that turns a *pointwise* lower bound for the central
prime-pair count of an even integer into the corresponding `N^3`-type inequality.
The complementary upper bound on the prime-pair count is not asserted here: such a
count is Hardy--Littlewood strength and is out of scope for a pure-Mathlib counting kit.
-/
open scoped BigOperators
open Finset

namespace GoldbachCircleToolkit.CentralPairFermatWindow

noncomputable section

/-- `A N = ⌊N^(2/3)⌋₊`, the length of the residue interval. -/
noncomputable def windowBase (N : ℕ) : ℕ := ⌊(N : ℝ) ^ (2 / 3 : ℝ)⌋₊

/-- Number of `a ∈ [A N, 2 A N)` with `a^(m-1) ≡ 1 (mod m)`, `m = N - p`. -/
noncomputable def fermatUnitTerm (N p : ℕ) : ℕ :=
  ((Finset.Ico (windowBase N) (2 * windowBase N)).filter
    (fun a : ℕ => (a ^ (N - p - 1)) % (N - p) = 1)).card

/-- The kernel count `T N` of the frozen statement. -/
noncomputable def weightedFermatWindow (N : ℕ) : ℕ :=
  ∑ p ∈ ((Finset.Icc (N / 3) (2 * N / 3)).filter
      (fun p : ℕ => p.Prime ∧ Squarefree (N - p) ∧ N < (N - p).minFac ^ 3)),
    fermatUnitTerm N p

/-- The number `G N` of Goldbach prime pairs in the middle third. -/
def centralPairCount (N : ℕ) : ℕ :=
  ((Finset.Icc (N / 3) (2 * N / 3)).filter (fun p : ℕ => p.Prime ∧ (N - p).Prime)).card

/-- `2 * ⌊N^(2/3)⌋₊ ≤ N / 3` for `N ≥ 216`. -/
lemma two_mul_windowBase_le (N : ℕ) (hN : 216 ≤ N) :
    2 * windowBase N ≤ N / 3 := by
  have hNR : (216 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := by linarith
  -- cube of `N^(2/3)` is `N^2`
  have hx3real : ((N : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℝ) = (N : ℝ) ^ 2 := by
    rw [← Real.rpow_mul hN0 (2 / 3 : ℝ) (3 : ℝ)]
    norm_num
  have hx3 : ((N : ℝ) ^ (2 / 3 : ℝ)) ^ 3 = (N : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast ((N : ℝ) ^ (2 / 3 : ℝ)) 3]
    exact hx3real
  have hstep : (2 * (N : ℝ) ^ (2 / 3 : ℝ)) ^ 3 ≤ ((N : ℝ) / 3) ^ 3 := by
    have h1 : (2 * (N : ℝ) ^ (2 / 3 : ℝ)) ^ 3 = 8 * (N : ℝ) ^ 2 := by
      rw [mul_pow, hx3]; norm_num
    have h2 : ((N : ℝ) / 3) ^ 3 = (N : ℝ) ^ 3 / 27 := by ring
    rw [h1, h2]
    nlinarith [mul_nonneg (sq_nonneg (N : ℝ)) (by linarith : (0 : ℝ) ≤ (N : ℝ) - 216)]
  have h2A : 2 * (N : ℝ) ^ (2 / 3 : ℝ) ≤ (N : ℝ) / 3 := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : (3 : ℕ) ≠ 0)).mp hstep
  have hAle : (windowBase N : ℝ) ≤ (N : ℝ) ^ (2 / 3 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg hN0 _)
  have h6 : (6 : ℝ) * (windowBase N : ℝ) ≤ (N : ℝ) := by linarith
  have h6' : 6 * windowBase N ≤ N := by
    have hcast : ((6 * windowBase N : ℕ) : ℝ) ≤ (N : ℝ) := by push_cast; linarith
    exact_mod_cast hcast
  omega

/-- For a prime complement `m = N - p` every `a ∈ [A N, 2 A N)` satisfies the
Fermat congruence, so the whole interval contributes `A N`. -/
lemma fermatUnitTerm_eq (N p : ℕ) (hN : 217 ≤ N) (hp : p ≤ 2 * N / 3)
    (hm : (N - p).Prime) : fermatUnitTerm N p = windowBase N := by
  have hN216 : 216 ≤ N := by omega
  have h2A : 2 * windowBase N ≤ N / 3 := two_mul_windowBase_le N hN216
  have hApos : 1 ≤ windowBase N := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) ^ (2 / 3 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
    exact Nat.le_floor h1
  have hmem : ∀ a ∈ Finset.Ico (windowBase N) (2 * windowBase N),
      (a ^ (N - p - 1)) % (N - p) = 1 := by
    intro a ha
    rw [Finset.mem_Ico] at ha
    have ha0 : 0 < a := by omega
    have ham : a < N - p := by omega
    have hm2 : 2 ≤ N - p := hm.two_le
    have hfact : Fact (N - p).Prime := ⟨hm⟩
    have hne : (a : ZMod (N - p)) ≠ 0 := by
      intro hzero
      have hmod : a % (N - p) = 0 := by
        have h1 : (a : ZMod (N - p)) = ((0 : ℕ) : ZMod (N - p)) := by simpa using hzero
        have h2 := (ZMod.natCast_eq_natCast_iff' a 0 (N - p)).mp h1
        simpa using h2
      rw [Nat.mod_eq_of_lt ham] at hmod
      omega
    have hfermat : (a : ZMod (N - p)) ^ (N - p - 1) = 1 :=
      ZMod.pow_card_sub_one_eq_one hne
    have hcast : ((a ^ (N - p - 1) : ℕ) : ZMod (N - p)) = ((1 : ℕ) : ZMod (N - p)) := by
      push_cast
      simpa using hfermat
    have hmod := (ZMod.natCast_eq_natCast_iff' (a ^ (N - p - 1)) 1 (N - p)).mp hcast
    have h1m : 1 % (N - p) = 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1m] at hmod
    exact hmod
  rw [fermatUnitTerm, Finset.filter_true_of_mem hmem]
  simp
  omega

/-- Every central prime pair contributes the full interval `[A N, 2 A N)`. -/
theorem windowBase_mul_centralPairCount_le_weightedFermatWindow (N : ℕ) (hN : 217 ≤ N) :
    windowBase N * centralPairCount N ≤ weightedFermatWindow N := by
  have hN216 : 216 ≤ N := by omega
  -- the central-pair filter is contained in the kernel filter
  have hsub : ((Finset.Icc (N / 3) (2 * N / 3)).filter
        (fun p : ℕ => p.Prime ∧ (N - p).Prime)) ⊆
      ((Finset.Icc (N / 3) (2 * N / 3)).filter
        (fun p : ℕ => p.Prime ∧ Squarefree (N - p) ∧ N < (N - p).minFac ^ 3)) := by
    intro p hp
    rw [Finset.mem_filter] at hp ⊢
    obtain ⟨hpI, hpprime, hmprime⟩ := hp
    refine ⟨hpI, hpprime, ?_, ?_⟩
    · exact Prime.squarefree hmprime.prime
    · have hmin : (N - p).minFac = N - p := by
        have hdvd : (N - p).minFac ∣ (N - p) := Nat.minFac_dvd (N - p)
        rcases (Nat.dvd_prime hmprime).mp hdvd with h1 | h2
        · exact absurd h1 (Nat.minFac_prime hmprime.ne_one).ne_one
        · exact h2
      rw [hmin]
      rw [Finset.mem_Icc] at hpI
      set m := N - p with hmdef
      have hmlow : N / 3 ≤ m := by omega
      have hNle : N ≤ 3 * m + 2 := by omega
      have hm72 : 72 ≤ m := by omega
      have hbig : 3 * m + 2 < 72 * m ^ 2 := by
        have hZ : (3 * (m : ℤ) + 2) < 72 * (m : ℤ) ^ 2 := by
          have hm1 : (1 : ℤ) ≤ (m : ℤ) := by omega
          nlinarith [hm1, sq_nonneg ((m : ℤ) - 1)]
        exact_mod_cast hZ
      have hcube : 72 * m ^ 2 ≤ m ^ 3 := by
        have hZ : (72 : ℤ) * (m : ℤ) ^ 2 ≤ (m : ℤ) ^ 3 := by
          have hm72' : (72 : ℤ) ≤ (m : ℤ) := by omega
          nlinarith [hm72', sq_nonneg ((m : ℤ))]
        exact_mod_cast hZ
      omega
  -- the central-pair sum equals `A N * G N`
  have hpoint : ∀ p ∈ ((Finset.Icc (N / 3) (2 * N / 3)).filter
        (fun p : ℕ => p.Prime ∧ (N - p).Prime)),
      fermatUnitTerm N p = windowBase N := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Icc] at hp
    exact fermatUnitTerm_eq N p hN hp.1.2 hp.2.2
  have hsmall : ∑ p ∈ ((Finset.Icc (N / 3) (2 * N / 3)).filter
        (fun p : ℕ => p.Prime ∧ (N - p).Prime)), fermatUnitTerm N p
      = windowBase N * centralPairCount N := by
    rw [Finset.sum_congr rfl hpoint, Finset.sum_const, smul_eq_mul, mul_comm, centralPairCount]
  rw [weightedFermatWindow, ← hsmall]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => Nat.zero_le _)

/-- Conditional form: a per-`N` central prime-pair bound implies the frozen kernel
inequality `81 * N^3 < (T N)^2`. -/
theorem kernel_of_central_pair_bound (N : ℕ) (hN : 217 ≤ N)
    (h : 9 * (N : ℝ) * Real.sqrt (N : ℝ) < (windowBase N : ℝ) * (centralPairCount N : ℝ)) :
    81 * (N : ℝ) ^ 3 < ((weightedFermatWindow N : ℝ)) ^ 2 := by
  have hAG : (windowBase N : ℝ) * (centralPairCount N : ℝ) ≤ (weightedFermatWindow N : ℝ) := by
    exact_mod_cast windowBase_mul_centralPairCount_le_weightedFermatWindow N hN
  have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) :=
    Real.mul_self_sqrt (by positivity)
  have hsq' : (9 * (N : ℝ) * Real.sqrt (N : ℝ)) * (9 * (N : ℝ) * Real.sqrt (N : ℝ))
      = 81 * (N : ℝ) ^ 3 := by
    have hre : (9 * (N : ℝ) * Real.sqrt (N : ℝ)) * (9 * (N : ℝ) * Real.sqrt (N : ℝ))
        = 81 * (N : ℝ) ^ 2 * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by ring
    rw [hre, hsq]; ring
  have hLT : 9 * (N : ℝ) * Real.sqrt (N : ℝ) < (weightedFermatWindow N : ℝ) := lt_of_lt_of_le h hAG
  have hsquare := mul_self_lt_mul_self (by positivity : (0 : ℝ) ≤ 9 * (N : ℝ) * Real.sqrt (N : ℝ)) hLT
  rw [hsq'] at hsquare
  simpa [pow_two] using hsquare

end

end GoldbachCircleToolkit.CentralPairFermatWindow
