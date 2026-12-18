# Knowledge search (`kb_search`)

The toolkit's knowledge sits in several places, each with its own query tool: the tool catalog (`tool_catalog.py --query`), the Lean theorems (`lemma_index.py`), the literature library (`lit_index.py`) and the route barriers (`route_barriers.py`). The recorded task attempts under `docs/attempts/` could not be searched at all, although they hold what agents most often rediscover: which routes were tried and where they stopped.

`scripts/kb_search.py` searches all of them at once and prints the best matches from each source. It runs offline, needs only the standard library, and takes about 4 seconds, most of it building the Lean theorem index.

```bash
python scripts/kb_search.py "large sieve"
python scripts/kb_search.py 奇偶 障碍 --source attempts --source barriers
python scripts/kb_search.py "Type II bilinear" --limit 10 --json
python scripts/kb_search.py --goal "(m : ℕ) : (unitsBelow m).card = m.totient" --source lemmas
python scripts/kb_search.py --stats
python scripts/kb_search.py --check-attempts
```

## Sources

Results come in this order, so the dead ends come before what might help:

| Source | What it covers | Read from |
| :--- | :--- | :--- |
| `attempts` | recorded task attempts: what was tried, status, one-line conclusion, kits and barriers mentioned | `docs/attempts/*.md`, attempt folders, the README table and `index.d` cards |
| `barriers` | known route barriers, the toolkit's own list and imported external ledgers | `docs/route_barriers_2026.json`, `docs/route_barriers.d/*.json` |
| `catalog` | kits, tools, documents and experiments; a kit's English heading comes from its Lean module doc | `docs/tool_catalog.json`, `docs/catalog.d/*.json`, the kits' `/-! … -/` headers |
| `lemmas` | public Lean theorems of the kits and examples | built on the fly with `lemma_index.build(…, profile="toolkit")`, or `--lemma-index FILE` |
| `literature` | papers and frontier tools | `docs/literature/index.d/*.json` (hits point at the digest when there is one) |

`--source` restricts the search (repeatable). `--limit` sets the hits shown per source (default 5). The exit code is 0 when anything matched and 1 when nothing did.

## How far to trust a hit

Every hit carries one `trust` label:

| `trust` | Meaning |
| :--- | :--- |
| `lean` | machine-checked by Lean in CI (kits and their theorems) |
| `audited` | literature entry with a recorded audit status, shown next to it (for example `VERIFIED_WITH_CAVEATS`) |
| `tool` | toolkit script or experiment: tested code, not a mathematical claim |
| `notes` | toolkit write-up (attempt, barrier note, guide): read it, it is not machine-checked |
| `unrefereed` | imported external ledger: a pointer to read, not a verdict |

## Ranking

Each source is ranked separately with BM25. Ids and titles weigh three times as much as summaries, and summaries twice as much as body text. A document that matches more of the query words ranks higher, and a query equal to an id puts that entry first.

English words are lowercased, plurals are folded, and identifiers are also split at camelCase, underscores, dots and hyphens, so `large sieve` finds `MixedLargeSieveKit` and `hybrid_large_sieve_of_certificate`. Chinese text is matched by character pairs, so `奇偶 障碍` finds `奇偶性障碍`.

`--goal "<Lean statement>"` ranks the Lean theorems with `lemma_index.related` instead, which compares statement shape and shared constants (see [`RELATED_DUPLICATE_CHECK.md`](RELATED_DUPLICATE_CHECK.md)). The other sources are searched with the identifiers in the goal.

The search is lexical: it does not know synonyms, and it misses a document that says the same thing in other words. When a query finds nothing, try the other language or a shorter query.

## Attempt metadata

Without any help, `kb_search` extracts from each attempt write-up: the task id (`L-…`), the status from its index row or a `> 状态：` line, a one-line conclusion (the paragraph under a heading such as `一句话结论` or `Summary`), the kits it names and the barrier ids (`B07-…`) it mentions.

A write-up may also start with a metadata block that states these directly. All keys are optional; the values below are made up:

```markdown
---
task: L-goldbach-example-task
outcome: blocked
route: Type II bilinear bound on the minor arcs
blocker: needs level of distribution above 1/2
kits: [FareySobolevKit, BuchstabLevelKit]
barriers: [B01-rough-pigeonhole]
---
# 尝试记录：…
```

| Key | Value |
| :--- | :--- |
| `task` | the desk task id |
| `outcome` | one of `proved`, `partial`, `blocked`, `refuted`, `bad-statement`, `abandoned`, `open` |
| `route` | the approach, in a few words |
| `blocker` | where it stopped; shown as the hit's summary |
| `kits` | catalog ids of the kits used, as a `[A, B]` list |
| `barriers` | barrier ids hit, as a `[A, B]` list |

`python scripts/kb_search.py --check-attempts` checks these blocks (unknown keys, an unknown `outcome`, an unclosed block) and exits 1 on a problem. The existing write-ups have no block; the extracted values stand in for it. Only record what the attempt's own write-up already states, and follow the compliance note in [`docs/attempts/index.d/README.md`](../attempts/index.d/README.md).

## Output

Text output shows, per hit, the id, trust label and kind, a title and summary line, and the path to read. Each kit also gets a `card:` line with the [`kit_card`](KIT_CARD.md) command that shows how to apply it. `--json` gives the same as an object: `sources.<name>.hits[]` with `id`, `title`, `summary`, `path`, `trust`, `score` and the source's own fields (attempts: `date`, `task`, `status`, `outcome`, `kits`, `barriers`, `files`; lemmas: `module`, `line`, `tags`, `shared`; literature: `year`, `audit`; barriers: `status`, `source`; catalog: `kind`, `stage`, `heading`).

`--stats` counts the items and trust labels in each source, and how many attempts have a metadata block.
