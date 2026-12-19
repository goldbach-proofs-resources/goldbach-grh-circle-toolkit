# ReflectedCorrelationKitCore

## Summary

`GoldbachCircleToolkit.ReflectedCorrelationKitCore` provides unconditional,
pure-Mathlib finite identities for reflected correlation sums

`∑ k ∈ Finset.Ioo 0 N, f k * g (N - k)`

and three reusable layers built on them:

1. **Reflection symmetry, parity, and residue classes modulo six.**
   - Reflection symmetry `reflectedSum_comm`; on a finite index set closed under
     `k ↦ N - k`, the factors may be exchanged together with the reflection
     (`sum_reflect_comm`).
   - Even/odd decomposition `reflectedSum_even_odd_split`; for even `N`, reflection
     preserves both the even part and the odd part (`evenPart_reflect_mem`,
     `oddPart_reflect_mem`), and each part is symmetric under exchanging the
     factors (`reflectedSum_evenPart_comm`, `reflectedSum_oddPart_comm`).
   - Modulo-six partition `reflectedSum_partition_mod_six` (and a general
     `reflectedSum_partition_mod`), reflection `reflectedSum_residueClass_reflect`
     sending class `r` to class `(N + 6 - r) % 6`, and the pairing
     `reflectedSum_mod_six_pairing` for `N ≡ 0 (mod 6)`.

2. **Exact gcd slices and Möbius expansion.**
   - `reflected_gcd_slice_identity`: the exact partition of the reflected sum by
     `d = gcd(k, N)`, with `k = d * m` and `N - k = d * (N / d - m)` where
     `0 < m < N / d` and `Nat.Coprime m (N / d)`.
   - `coprime_indicator_eq_sum_moebius`: the finite Möbius inversion identity
     `[Nat.Coprime m q] = ∑_{r | m, r | q} μ(r)` for `m > 0`, together with the
     divisor-sum lemma `sum_moebius_divisors_eq_ite`.
   - `reflected_coprime_mobius_expansion`: the resulting expansion of the reflected
     correlation sum over all divisors `d` of `N` and all `m ∈ (0, N / d)`.

3. **Discrete Abel summation removing a logarithmic weight.**
   - `abel_summation_reflected_unweight`: for `1 ≤ M` and any real sequence `a`,

     `∑_{k=1}^{M} (log k) a(k) = (log M) * prefixSum a M
       - ∑_{k=1}^{M-1} prefixSum a k * (log(k+1) - log k)`,

     where `prefixSum a t = ∑_{k=1}^{t} a(k)`.
   - `abel_summation_reflected_unweight_bound`: if `|prefixSum a t| ≤ B` for all
     `1 ≤ t ≤ M`, then
     `|∑_{k=1}^{M} (log k) a(k) - (log M) * prefixSum a M| ≤ B * log M`.
     The bound is proved from the exact identity, the triangle inequality, and
     the telescoping sum `∑_{k<M} (log(k+1) - log k) = log M`.

## Origin and independent authorship

Independently authored by `@ClaydenPyridine`; Apache-2.0; Mathlib only.

The module was written from scratch for this repository, using only targeted
Mathlib imports. No proof bodies were copied from external repositories. It is
self-contained and does not depend on any unproved conjecture, external
assumption, or the full `Mathlib` import.

## Relation to nearest kits

- The exact gcd-slice reindexing and Möbius kernel are related in spirit to
  `ReflectedGcdStepKit` (`exactGcdSlice`, `coprimeSlice`, paired Möbius support)
  and to `LogAbelEndpointsKit` (continuous Abel summation with exact endpoint
  counts). This module works with arbitrary real sequences `f`, `g` and provides a
  discrete, purely finite telescoping identity with an explicit `B * log M`
  error bound.
- The elementary Möbius lemmas `sum_moebius_divisors_eq_ite` and the coprime
  indicator identity also appear in `SelbergSieveKit`. They are deliberately kept
  self-contained here so that this module retains a minimal, targeted import
  closure instead of inheriting a full-`Mathlib` dependency.
- Companion demo: `lean/Examples/ReflectedCorrelationKitCoreDemo.lean` contains
  concrete instantiations and prints `#print axioms` for every declaration.

## Verification

- Compiled the module and the demo under Lean 4.36.0 with Mathlib
  (`leanprover/lean4:v4.36.0`), with zero compiler errors and zero warnings.
- All `#print axioms` outputs are `[propext, Classical.choice, Quot.sound]`.
- Passed `scripts/audit_statements.py`, `scripts/check_guards.py`,
  `scripts/check_tool_catalog.py`, `scripts/check_links.py`,
  `scripts/check_tier1_imports.py`, `.github/scripts/main_guard.py`, and the
  repository unittest suite.
