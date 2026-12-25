# Root proof obligations

The [planner](../../scripts/proof_obligations.py), [tests](../../tests/test_proof_obligations.py), [three-layer graph](../tooling/three_layer_obligations.json) and additions to [the example](../../lean/Examples/ReflectionParityGramKitDemo.lean) are original work by @Airmongsity with GPT-6 in Codex Desktop, under Apache-2.0. The example uses the existing three-layer identity by @yxydw98. See [module attribution](ReflectionParityGramKit.md). The planner is offline and uses the Python standard library. No external proof bodies are included.

## Follow the three-layer route

Run in the toolkit root with Python 3.10 or newer.

```sh
graph=docs/tooling/three_layer_obligations.json
python scripts/proof_obligations.py "$graph"
python scripts/proof_obligations.py "$graph" --format json --require-complete
python scripts/proof_obligations.py "$graph" --root Margin128 --format lean --require-complete > Check128.lean
python scripts/proof_obligations.py "$graph" --root InvalidFour
```

The second command exits 1 by design. The example separates the finite endpoint from the even tail.

- `AtFour` has the witness 2 + 2. `InvalidFour` separately proves that the strict window with z = 2 discards it.
- `At128` has the witness 19 + 109. It supplies the independent starting point for deriving `Margin128` through the checked equivalence.
- `TailPairs` and `TailMargins` imply each other for even inputs from six on. Neither supplies a starting proof. One possible input, `TailBounds`, requests bounds on the same candidate set with a strict positive remainder. The existence of bounds is a specification. Choosing the actual counts as bounds would bring back the original margin problem. [Finite numerical estimates](../attempts/2026-12-07-reflection-barrier-and-k1-gram-spectrum.md) do not prove the universal statement.

## Reuse with a different theorem

Define the root and its scoped premises as named closed Lean propositions within one namespace. Fix ranges, hypotheses and parameters in those definitions. Select a module importing them. Each node needs a summary and optionally a proof declaration or a non-proving evidence label (`numerical`, `conditional`, `excluded`). A rule names a theorem of the exact type `A → B → C` for ordered premises A, B and goal C. Separate rules for the same goal are alternatives. An equivalence names a theorem of type `A ↔ B`. Module and namespace are dotted names, with simple ASCII identifiers for all components. Keep notes in summaries rather than embedding Lean source.

Only named facts start the derivation. An implication can fire once all its premises are available. The planner records the first successful derivation and prunes unused alternatives. `open_inputs` lists reachable unsupplied leaves across alternatives. They need not all be necessary. A cycle can have no such leaves, so check `plan_complete` and `unresolved` as well. `--require-complete` distinguishes an incomplete plan (1) from invalid input (2).

## Verify the composition

A complete plan only establishes connectivity. It does not verify the names or the mathematics. Use `--format lean` to emit typed edges with axiom reports. An open plan deliberately omits the assembled theorem. For a complete plan check `RootObligationCheck.assembled` in the pinned Lean environment with the example and toolkit modules on the import path. For example, with the compiled modules under `BUILD` and a prepared mathlib project under `PROJECT/lean`, run

```sh
python scripts/compile_fast.py Check128.lean --repo "$PROJECT" -L "$BUILD" --olean-out "$BUILD/Check128.olean"
LEAN_PATH="$BUILD:$LEAN_PATH" leanchecker -v Check128
```

Use absolute build paths and include Mathlib in the replay environment. Inspect the root statement and every emitted axiom report. The three-layer example allows only `propext`, `Classical.choice` and `Quot.sound`. A different root with a similarly named declaration is still a different problem. Review the graph and imported modules before compiling generated code. Keep all normal repository checks and independent replay in place.
