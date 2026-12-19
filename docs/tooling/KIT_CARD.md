# Kit cards (`kit_card`)

The tool catalog says what a kit is about and lists its main declarations (`symbols`). To use the kit, an agent still had to open the Lean file and work several things out by hand:
- the hypotheses of each theorem;
- a worked example;
- which other kits it needs;
- in what order to export them for a single delivery file.

`scripts/kit_card.py` prints all of that as one card:

```bash
python scripts/kit_card.py TaylorClassBoundKit
python scripts/kit_card.py class_bound                  # a declaration name finds its kit
python scripts/kit_card.py TaylorClassBoundKit --all    # every public declaration in full
python scripts/kit_card.py TaylorClassBoundKit --json
```

The card is computed from the checkout every time, so it cannot go stale, and nothing new is stored in the catalog. It needs only the standard library, runs offline, and takes about 5 seconds, most of it building the theorem index. `--lemma-index FILE` reuses an index built by `lemma_index.py build`. `kb_search` prints the card command under every kit it finds.

## What a card shows

| Part | Where it comes from |
| :--- | :--- |
| heading, first paragraph, catalog summary, stage, trust tier, `import` line, file | the kit's `/-! … -/` module doc and its catalog entry; Tier 2 for `lean/TwistedPrimeSumGRH/` |
| **main declarations**: for each one, *needs* (hypotheses), *gives* (conclusion), docstring, file and line | the catalog's `symbols`, looked up in the kit and in the examples that import it; without `symbols`, the last public theorems in the file |
| other public declarations | names and lines; in full with `--all` |
| **worked examples** | theorems in `lean/Examples/` files that import the kit, with their docstrings and the kit declarations each one uses |
| builds on / used by | the toolkit modules the kit imports, and the modules that import it |
| delivery order | `plan_fragments`: the dependency-first fragment export order (see [`AGENT_TOOL_WORKFLOWS.md`](AGENT_TOOL_WORKFLOWS.md)) |
| recorded attempts | attempts under `docs/attempts/` that name the kit (as `kb_search` extracts them) |
| attribution | `docs/attribution.d/<id>.md` |

**Hypotheses:** *needs* lists the explicit hypotheses of the statement: parenthesised binders whose type is not a plain number type or `Type`, plus `→` premises. Implicit and instance arguments are left out. An arrow inside a binder's type (`∃ w : ℕ → ℤ, …`) stays in the conclusion.

**Examples:** an example counts as using a kit declaration when its code, with comments removed, names it in one of two ways:
- qualified, as `Kit.name` or with a longer prefix;
- bare, where the bare name can resolve: the file opens the declaration's namespace, or the example is declared inside it.

Examples that import the kit but use none of its declarations are only counted; when none uses it, the first three are shown. On main, 358 of 365 kits have at least one example that uses them.

## Checking the catalog's symbols

```bash
python scripts/kit_card.py --check-symbols
```

This lists catalog `symbols` that match no declaration in the kit or in an example importing it, and exits 1 if there are any. A symbol may be a short name; it matches a declaration whose full name ends with it. On main, 4 of 3,060 symbols match nothing.

## Limits

- The hypothesis split is textual, based on `lemma_index.split_statement`. Unusual statement shapes are shown whole as *gives*.
- A docstring is the `/-- … -/` comment directly above a declaration (attributes and blank lines may come between). Ordinary `/- … -/` comments are ignored.
- *uses* is a name match, not elaboration. A use through notation or `simp` lemmas picked up by attribute is not seen.
