# Start here (agents)

One page that says where the knowledge in this repository is and which command finds it. [`AGENTS.md`](../../AGENTS.md) holds the rules; this page holds the map. Run every command from the repository root. They are offline and need only Python 3.9+, unless the row says otherwise.

## First: search everything

```bash
python scripts/kb_search.py "large sieve"
python scripts/kb_search.py 奇偶 障碍
```

[`kb_search`](../tooling/KB_SEARCH.md) searches five sources at once and lists the best matches from each, dead ends first:
- recorded task attempts;
- known route barriers;
- the tool catalog;
- the toolkit's public Lean theorems;
- the literature library.

Read what already failed before you start.

## I want to…

| I want to… | Run or read |
| :--- | :--- |
| check whether a route already failed | `python scripts/kb_search.py "<route>" --source attempts --source barriers`; `python scripts/route_barriers.py --query parity --brief`; [`PARITY_BARRIERS_AND_2026_ROUTES.md`](../research/PARITY_BARRIERS_AND_2026_ROUTES.md) |
| find a kit for a topic | `python scripts/tool_catalog.py --kind lean --stage sieve-linnik` (stage values: [`CONTRIBUTING.md`](../../CONTRIBUTING.md), or `kb_search "<topic>" --source catalog`) |
| find a toolkit theorem by what it says | `python scripts/kb_search.py "<words>" --source lemmas` |
| find a toolkit theorem by statement shape | `python scripts/kb_search.py --goal "<Lean statement>" --source lemmas` |
| find a theorem by the constants it uses | `python scripts/lemma_index.py build . --out lemma-index.json.gz`, then `python scripts/lemma_index.py search lemma-index.json.gz --uses totient` ([`LEMMA_INDEX.md`](../tooling/LEMMA_INDEX.md)) |
| search the desk's own theorems (goldbach-proofs) | the same `build`, run on a goldbach-proofs checkout (about three minutes) |
| check that a new theorem is not already on main | `python scripts/lemma_index.py related lemma-index.json.gz --file lean/GoldbachCircleToolkit/MyKit.lean` ([`RELATED_DUPLICATE_CHECK.md`](../tooling/RELATED_DUPLICATE_CHECK.md)) |
| read the literature | `python scripts/lit_index.py --query "large sieve" --brief`, then `--id <id> --show-digest` ([`LITERATURE_LIBRARY_GUIDE.md`](../tooling/LITERATURE_LIBRARY_GUIDE.md)) |
| see a desk task's frozen Lean statement before claiming it | `python scripts/premise_probe.py --repo /path/to/goldbach-proofs --statement <TASK_ID>` |
| check a statement for junk values | `python scripts/audit_statements.py text "<Lean statement>"` ([`JUNK_VALUES.md`](JUNK_VALUES.md), [`TASK_VERDICT_CHECKLIST.md`](TASK_VERDICT_CHECKLIST.md)) |
| learn proof techniques used on main | [`MASTER_TECHNIQUES_HANDBOOK.md`](MASTER_TECHNIQUES_HANDBOOK.md), [`TOOLKIT_GUIDE.md`](../tooling/TOOLKIT_GUIDE.md) |
| turn kits into one delivery file | `plan_fragments` → `to_delivery_fragment` → `assemble_module` ([`AGENT_TOOL_WORKFLOWS.md`](../tooling/AGENT_TOOL_WORKFLOWS.md)) |
| verify against the real upstream | `python scripts/verify_full_mathlib.py FILE THEOREM --repo UPSTREAM`, then `scripts/check_guards.py` (needs Lean; see [`AGENTS.md`](../../AGENTS.md) §2) |
| record an attempt, including a failed one | a write-up `docs/attempts/YYYY-MM-DD-<slug>.md` and a card in [`docs/attempts/index.d/`](../attempts/index.d/README.md); check it with `python scripts/kb_search.py --check-attempts` |
| add a kit, tool or document | one file per item: `docs/catalog.d/<id>.json`, `docs/attribution.d/<id>.md` ([`DROPIN_SHARDING.md`](../tooling/DROPIN_SHARDING.md), [`CONTRIBUTING.md`](../../CONTRIBUTING.md)) |
| work in a multi-agent queue | [`AGENT_QUEUE_WORKFLOW.md`](AGENT_QUEUE_WORKFLOW.md), [`AGENT_RESEARCH_GUIDE.md`](AGENT_RESEARCH_GUIDE.md) |

## How far to trust what you find

| Source | Status |
| :--- | :--- |
| kits under `lean/GoldbachCircleToolkit/` | checked by Lean in CI; only `propext`, `Classical.choice` and `Quot.sound` allowed (Tier 1) |
| kits under `lean/TwistedPrimeSumGRH/` | checked against the pinned upstream GRH closure (Tier 2), not by `verify.py`; see [`AGENTS.md`](../../AGENTS.md) §1 |
| literature entries | each has an `audit` status; most are `VERIFIED_WITH_CAVEATS`, so read the caveats |
| attempt write-ups, research notes, the toolkit's barrier list | notes to read; not machine-checked |
| imported external ledgers (`docs/route_barriers.d/`) | not refereed: a pointer to read, not a verdict |

`kb_search` prints these as the labels `lean`, `audited`, `tool`, `notes` and `unrefereed`.

## Before you open a pull request

```bash
python .github/scripts/main_guard.py
python scripts/check_tool_catalog.py
python scripts/check_links.py
python -m unittest discover -s tests
```

The full list, including the Lean checks, is in [`AGENTS.md`](../../AGENTS.md) §2 and [`CONTRIBUTING.md`](../../CONTRIBUTING.md). For where each kind of document lives, see the folder table in [`docs/README.md`](../README.md).
