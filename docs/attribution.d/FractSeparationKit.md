# Attribution Shard: `FractSeparationKit`

- **Component paths**: `lean/GoldbachCircleToolkit/FractSeparationKit.lean` and
  `lean/Examples/FractSeparationKitDemo.lean`, together with a declaration-by-declaration axiom
  audit performed locally on that build (standard axioms `[propext, Classical.choice,
  Quot.sound]` only). The audit file and the `.olean` artifacts are local build outputs and are
  deliberately not part of this shard; the repository stays free of compiled files.
- **Nature and licence**: an Apache-2.0 Lean 4.36.0 module with Mathlib as its only dependency.
  Unlike an independent development, its mathematical statements and proof strategy are a
  distillation of a proof that exists, in several byte-identical copies, in the Apache-2.0
  external project `goldbach-proofs` (https://github.com/CGandGameEngineLearner/goldbach-proofs).
  No code was copied verbatim; the two main declarations were restated with minimal hypotheses
  and re-proved here, and the three corollaries are new packaging of the same argument.
- **Content**: let `α : ℝ` be approximated by the reduced fraction `a / q` (`q > 0`,
  `IsCoprime a q`) with error at most `1 / q ^ 2`, and let `h : ℤ` satisfy `h ≠ 0` and
  `2 * |h| ≤ q`. The module proves `1 / (2 * q) ≤ |α * h - k|` for every integer `k`, i.e. `α * h`
  keeps distance at least `1 / (2 * q)` from the whole integer lattice; the pair form
  `1 / (2 * q) ≤ |Int.fract (α * m) - Int.fract (α * n)|` for distinct `m n : ℤ` with
  `2 * |m - n| ≤ q`; and three specialisations: distance from `0`, distance from both ends of
  the unit interval (`fract` and `1 - fract`), and the consecutive-index case. The proof rewrites
  `α * h - k` against the integer `a * h - k * q`, whose absolute value is at least `1` because
  `q ∤ h` would contradict `IsCoprime a q` and `h ≠ 0`; a triangle inequality then absorbs the
  approximation error `q * |α - a / q| * |h| ≤ 1 / 2`. The module contains no Goldbach statement,
  no platform task proof and no third-party mathematical source beyond the upstream proof it
  distils.
- **Sources and duplicate check**: the distilled proof is in
  `BeaumontAlternateNormalShift.lean:7010` and `:7052` (theorems
  `separation_of_rational_approximation` and `fract_separation`). The same two proofs appear,
  byte for byte, at `BeaumontCentralGapDensity.lean:7006` and `:7048`, and at
  `BeaumontCentralImbalanceBudget.lean:7009` and `:7051`; the three files share a SHA-256 for the
  surrounding block, which identifies them as copies of one template. All three copies were read
  and compared before choosing the statement; the line numbers above are from the local checkout
  at `J:\goldbach\work\goldbach-proofs\lean`. Mathlib inputs: `Int.fract_neg`
  (`Mathlib/Algebra/Order/Floor/Ring.lean:551`) in the endpoints corollary, `Int.fract_nonneg`
  (`:438`) and `Int.fract_lt_one` (`:445`) for the sign and range facts, `IsCoprime.dvd_of_dvd_mul_left`
  (`Mathlib/RingTheory/Coprime/Basic.lean:103`) for the coprimality step, and `Int.one_le_abs`
  (`Mathlib/Data/Int/Abs.lean`) for integrality. A repository-wide search found no other statement
  of this separation bound: the nearest users of `Int.fract` in `lean/` are
  `DyadicExpSumOrbitCountingKit.lean:874` (cell indexing) and `NormalisedExpKit.lean:275` (a
  sign split), neither of which bounds a distance to `ℤ`.
- **Relation and provenance**: the two main theorems are **a distillation of repeated upstream
  proofs, not a new result**. The upstream pair is reproduced with the same hypotheses
  (`0 < q`, `IsCoprime a (q : ℤ)`, `|α - a / q| ≤ 1 / q ^ 2`, `2 * |h| ≤ q`, `h ≠ 0`), so no
  hypothesis was added or dropped, and no square-freeness or other number-theoretic assumption is
  needed: coprimality plus the size condition already force `q ∤ h`. Relative to Mathlib, the
  nearest neighbours are the `Int.fract` API (`Int.fract_eq_fract`
  `Mathlib/Algebra/Order/Floor/Ring.lean:491`, `Int.fract_neg` `:551`), which describes the
  fractional part but never separates two of them; no Mathlib lemma gives a positive lower bound
  on `dist (α * h) ℤ` under a rational-approximation hypothesis.
- **Generation and review statement**: generation model: deepseek-v4.1-flash. Harness: DeepSeek
  Harness. Review scope: a verbatim line-by-line comparison of the two upstream proofs with the
  submitted statements, a check that the three upstream copies agree, an independent re-run of
  both compiles with zero output, a `#print axioms` audit of all eleven declarations, and the
  three repository guards (`main_guard.py`, `check_tool_catalog.py`, `check_links.py`). The
  submitter (@Dr-HeartBeat) is responsible for the content.
