# SiegelWalfiszMajorArcKitCore

## Summary

`GoldbachCircleToolkit.SiegelWalfiszMajorArcKitCore` provides an unconditional
finite interface for the local major-arc approximation
`S(a / q + beta) ~ (mu(q) / phi(q)) * v(beta)` and for the major/minor finite
energy split used by circle-method variance arguments. The namespace is
`GoldbachCircleToolkit.SiegelWalfiszMajorArc`. No GRH hypothesis, zero-density
input, or unproved conjecture is assumed anywhere.

1. **Finite model.**
   - `arcPhase t = exp(2 * pi * i * t)` is the additive character.
   - `expSum w X alpha = sum_{n = 1}^{X} w n * e(alpha n)`,
     `archimedeanSum X beta = sum_{n = 1}^{X} e(beta n)`.
   - `apCount w X q r` and `apExpSum w X q r beta` are the weight count and
     exponential sum over `1 <= n <= X` with `n % q = r`.
   - `majorArcLocalModel q X beta = (mu(q) / phi(q)) * v(beta)`.
   - `majorArcLocalDiff S M t = S t - M t`, `majorSet full P = full.filter P`,
     `minorSet full P = full \ majorSet full P`, and `arcEnergy F s` is the
     finite L2 energy `sum_{t in s} ||F t||^2`.

2. **Major/minor partition and replacement.**
   - `major_minor_exact_partition` rewrites any product sum
     `sum_{t in full} S t * G t` as the model sum on the major set, the local
     error sum on the major set, and the untouched minor sum.
   - `major_minor_triangle_bound` replaces `S ^ 2 * G` on the major set by
     `M ^ 2 * G`: under `||S t - M t|| <= epsilon` on the major set, the total
     replacement error is at most
     `epsilon * sum_{major} (||S t|| + ||M t||) * ||G t||
     + sum_{minor} ||S t||^2 * ||G t||`.

3. **Ramanujan sums and singular factor.**
   - The module reuses `GoldbachCircleToolkit.CoprimeRamanujan.ramanujanSum`
     from `CoprimeRamanujanExponentialKit`; it does not introduce a second
     Ramanujan-sum definition and does not reprove the Mobius inversion or the
     Holder formula already available there.
   - `ramanujan_sum_orthogonality_mod_q` records the reduced-residue
     orthogonality `sum_{b in (Z/q)^×} e(m b / q) e(-n b / q) = c_q(m - n)`,
     conjugate symmetry `conj c_q(m) = c_q(-m) = c_q(m)`, real-valuedness, and
     the exact bound `||c_q(m)|| <= phi(q)` (the definition is a sum of `phi(q)`
     unit-modulus phases).
   - `major_arc_singular_factor_split` takes a unit `a` modulo `q >= 1` and
     proves that the reduced-residue phase average times `v(beta)` equals
     `(mu(q) / phi(q)) * v(beta) = majorArcLocalModel q X beta`.

4. **Unconditional Siegel-Walfisz transfer.**
   - `siegel_walfisz_ap_to_exp_sum_transfer` fixes weights `w`, a modulus
     `q >= 1`, a unit `a`, and `beta`. Its two arithmetic inputs are: every
     reduced residue class has error at most `E` at every level `n <= X`
     (`apCount w n q r` versus `n / phi(q)`), and the sum of `||apCount||` over
     all non-reduced residue classes (`gcd(r, q) > 1`, the small-prime tail) is
     at most `T` at every level `n <= X`.
   - The conclusion is the explicit bound
     `||expSum w X (a / q + beta) - majorArcLocalModel q X beta||
     <= phi(q) * E * (1 + X * B) + T * (1 + X * B)` with
     `B = ||e(beta) - 1||`.
   - Proof outline: partition the sum by `n % q`, rewrite each progression sum
     with `Finset.sum_range_by_parts'` (discrete Abel summation, with the
     differences `e(beta (n + 1)) - e(beta n) = e(beta n) * (e(beta) - 1)`),
     apply the reduced-progression error hypothesis, bound the non-reduced
     classes by the tail hypothesis, and sum the rational phases against the
     reduced-residue Ramanujan sum. This is the finite, unconditional core of
     the classical Siegel-Walfisz major-arc transfer.

5. **L2 energy comparison.**
   - `major_arc_l2_energy_comparison`: under a local error bound `epsilon` on
     the major set,
     `arcEnergy S full <= arcEnergy S minor + 2 * arcEnergy M major
     + 2 * |major| * epsilon^2`.
   - `major_arc_l2_energy_comparison_reverse` uses the reverse triangle
     inequality to get the matching bound with `S` and `M` interchanged, and
     both proofs use the elementary inequality
     `||A + B||^2 <= 2 ||A||^2 + 2 ||B||^2`.

## Origin and independent authorship

Independently authored by `@ClaydenPyridine`; Apache-2.0. The module was
written from scratch for this repository from the standard finite circle-method
identities. It imports only targeted Mathlib modules and the existing
`CoprimeRamanujanExponentialKit` toolkit module. No proof bodies were copied
from external repositories; no GRH hypothesis is assumed; and the module uses
no full `Mathlib` import, no `sorry`, no `admit`, no custom `axiom`, no
`native_decide`, and no global `@[simp]` attribute.

## Relation to nearest kits

- `CoprimeRamanujanExponentialKit` (imported): supplies `ramanujanSum`,
  `ramanujanSum_eq_sum_divisors_moebius`, and
  `ramanujanSum_coprime_eq_moebius`. The new module adds the orthogonality /
  conjugate-symmetry / reality / totient-bound package and the singular-factor
  split, without restating the earlier Mobius formulas.
- `CongruenceVarianceCircleKit`: supplies
  `GoldbachCircleToolkit.ramanujanSum` and DFT identities; the present module
  uses the `CoprimeRamanujan` range-based sum and its bridge instead.
- `MajorArcSetKit`: formalizes measurable major-arc sets on the real line and
  their Lebesgue measure. The present module works with finite `Finset`
  frequency partitions and does not duplicate those measure-theoretic results.
- `KuznetsovHeckeAbstractKit`: has its own `Ramanujan.cR` sum and norm bound by
  `gcd`; the present module reuses `CoprimeRamanujan.ramanujanSum` and states
  the distinct orthogonality/reality package plus the Siegel-Walfisz transfer.
- `MAJOR_ARCS_GRH`, `MajorArcGRH`, `MajorArcDesk`, and `MajorArcSingular`
  (Tier 2): these are GRH-conditional or platform-specific major-arc results.
  The present kit is unconditional and finite, and does not import or restate
  any Tier-2 declaration.
- `HyperbolicMajorArcBourgainKit` and `DirichletCharacterCountingKit`: these
  concern separated/hyperbolic large-value bounds and character counts
  respectively; the present module's major/minor partition and L2 comparison
  are new finite interfaces and do not duplicate their public declarations.

## Companion example

`lean/Examples/SiegelWalfiszMajorArcKitCoreDemo.lean` instantiates the
major/minor partition and quadratic replacement bound on `{0, 1, 2, 3}` with
major set `{0, 1}`, evaluates the reduced-residue orthogonality and reality
statements at `q = 6`, applies the singular-factor split at `q = 6, a = 5`,
checks a tight Siegel-Walfisz transfer instance at `q = 1, X = 1, beta = 0`,
and instantiates both L2 energy comparison theorems. It ends with
`#print axioms` for every public theorem of the module.

## Verification

- Compiled the module and the demo under Lean 4.36.0 with the pinned Mathlib
  (`leanprover/lean4:v4.36.0`, Mathlib
  `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`), with zero compiler errors and
  zero warnings.
- All main-theorem axiom reports are `[propext, Classical.choice, Quot.sound]`.
- Passed `scripts/audit_statements.py`, `scripts/check_tool_catalog.py`,
  `scripts/check_links.py`, `scripts/check_tier1_imports.py`,
  `scripts/olean_budget.py check`, `.github/scripts/main_guard.py`, the
  repository unittest suite with a clean temporary directory, and
  `scripts/ci_pr_gate.py evaluate` gates G1-G5 with `near_dups=0`.
