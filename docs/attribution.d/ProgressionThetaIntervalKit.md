# ProgressionThetaIntervalKit — attribution

## Nature of the contribution

**Adapted** from the upstream proof repository by the author of the upstream file.

- Source: `CGandGameEngineLearner/goldbach-proofs`, file
  `lean/Conjectures/Goldbach/KcTargetThm12Asymptotic/PrimeAP.lean`, commit
  `d0eb482f7f6a9a723633784119f3e336bbe4c0d8` (the accepted proof of the desk task
  `L-goldbach-kc-target-thm12-asymptotic`, merged by the merge train PR 9110, merge commit
  `53d8d7b5f7bad70f84687b78355db277cc31dec5`). Upstream author of that commit: `zicanc`, the
  GitHub account `ZicanC` that submits this module.
- Licence: the upstream repository is Apache-2.0. The upstream file carries no copyright or
  licence notice of its own, so there is no notice to reproduce beyond this statement.
- The hypothesis `PsiProgressionBound` copies the *shape of the conclusion* of the verified
  upstream theorem `Conjectures.Goldbach.GrhProgressionError` (file
  `lean/Conjectures/Goldbach/GrhProgressionError.lean`, a different contributor's module). Only
  that statement shape is used; none of its proof is reproduced.

| Declaration here | Upstream declaration (`KcThm12.`) | Change |
| --- | --- | --- |
| `PsiProgressionBound` | conclusion of `primeAP_psi` | a hypothesis here; upstream it is an imported theorem |
| `psi_sub_theta_class` | `primeAP_psi_theta` with `primeAP_nonprime_sum` inlined | constant `2` of Mathlib instead of `4`, for `1 ≤ x` |
| `sum_Icc_filter_eq_sub` | `primeAP_Icc_split` | renamed |
| `error_arith` | `primeAP_arith` | constants `2` and `9 C + 12` |
| `theta_range_of_psi` | `primeAP_theta_initial` | explicit constant `9 C + 12`, hypothesis as an argument |
| `theta_Icc_of_psi` | `theta_ap_interval` | explicit constant `18 C + 24`, main term with a real subtraction |
| `exists_theta_Icc_of_psi` | `theta_ap_interval` | the quantified form, from a quantified hypothesis |

## What is proved

Everything below the hypothesis is elementary.

1. **Unconditional.** For `1 ≤ x` and every residue class `r` modulo `M` (reduced or not),

   ```
   0 ≤ ∑ {k ≤ x, k ≡ r (M)} Λ(k) - ∑ {p ≤ x prime, p ≡ r (M)} log p ≤ 2 √x log x,
   ```

   from Mathlib's `Chebyshev.psi_sub_theta_le`. The bound for all classes together already has
   two wrappers in this repository (`nonPrimeMangoldt_sum_le` in `PlancherelMellinPrimeKit` and
   `TwistedGRHResidue.nonprime_sum_le` in Tier 2), so it is not restated here; the class form
   is the new statement.
2. **Conditional on `PsiProgressionBound C`.** For `0 < M ≤ X`, `r` prime to `M`, `2 ≤ X`:
   - `theta_range_of_psi`: for `y ≤ X + 1`,
     `|∑ {p < y prime, p ≡ r (M)} log p - y / φ(M)| ≤ (9 C + 12) √X (log X)^2`;
   - `theta_Icc_of_psi`: for `n₁ ≤ m + 1` and `m ≤ X`,
     `|∑ {p ∈ [n₁, m] prime, p ≡ r (M)} log p - (m + 1 - n₁) / φ(M)| ≤ (18 C + 24) √X (log X)^2`.

   The error term does not depend on `M`, `n₁` or `m`; this is the uniformity a sieve needs
   when it applies the estimate to many moduli and to short pieces of `[1, X]` at once.

## What is assumed, and where it comes from

`PsiProgressionBound C` is **not proved in this repository**. It says that for every modulus
`q`, every `a` prime to `q` and every `X ≥ 2`,

```
|∑ {k ≤ X, k ≡ a (q)} Λ(k) - X / φ(q)| ≤ C √X (log (2 q X))^2.
```

Upstream, `Conjectures.Goldbach.GrhProgressionError` proves `∃ C, 0 < C ∧ (this bound)` from
the Riemann hypothesis for Dirichlet L-functions in the form `DirichletLZerosOnLine`, which
the pinned library provides as the theorem `LFunction_eq_zero_re`; the term
`Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re` therefore has exactly the type
that `exists_theta_Icc_of_psi` takes. That step needs the upstream closure and is outside the
audit of this module; a user who wants an unconditional-looking statement must run the Tier-2
procedure on their own file.

## Axioms

Pure Mathlib (`import Mathlib` only). No `sorry`, `admit`, `axiom`, `unsafe`, `native_decide`
or `implemented_by`. The axiom audit of every declaration of the module and of its demo reports
only `propext`, `Classical.choice` and `Quot.sound`. The hypothesis is an explicit argument,
not an axiom.

## Generation and review

- 生成模型: Claude Fable 5.2 (`claude-fable-5-2`)
- Harness: Claude Code (desktop app; the version number was not recorded)
- The upstream file was generated with the same model and harness and was accepted by the
  desk's Lean compilation and kernel replay as part of the proof named above.
- Machine checks for this adaptation: compiled with Lean 4.36.0 (commit
  `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`,
  followed by the declaration-by-declaration axiom audit of `verify.py` restricted to the new
  modules.
- Human review level: no line-by-line human reading of the proofs has been done; the evidence
  is the Lean kernel and the audit output quoted in the pull request.
