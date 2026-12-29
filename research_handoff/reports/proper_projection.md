# A seven-point obstruction to extending a prescribed decoder

The [robust-point conjecture in the N10 notes](https://github.com/tangle-discovery/sample-compression-obstruction/blob/328588c3daeefd665f1b80c41825b7fe3eda712e/pf/notes.md) asks whether every class of VC dimension at most two has a coordinate at which **every** proper size-two decoder on the projection extends. The attached finite certificate gives a counterexample. At each of the seven coordinates of N10 it supplies a different projected decoder that cannot extend. The same tables also witness failure when only pairs are allowed.

This tests the order of the quantifiers. It leaves open how to select a favorable decoder during induction. The N10 notes report successful proper compression of N10 itself.

## What is checked

A sample is a labeling on a subset of coordinates that occurs in at least one row of the class. A proper decoder assigns each realizable labeled key a row of the class agreeing on the key. It serves a sample if some key inside that sample decodes to a row agreeing on the entire sample. In the first format keys have size at most two. In the second, keys have size exactly two and samples of size below two are exempt.

Deleting coordinate $i$ gives a projected class. An extension must preserve the projected output of each key avoiding $i$. For each $i$ the certificate chooses a projected decoder and a bit $b$.

1. Check that no triple has all eight patterns. The example has VC dimension exactly two since coordinates 0 and 1 have all four patterns.
2. Check all projected entries for properness. Enumerate every projected sample of size at least two and require a serving pair. This proves validity in both formats since smaller samples in the first format can use themselves.
3. Consider every such sample $S$ that also occurs on side $i=b$. Keep it if **every** serving key of size zero, one or two has a projected output with no lift on this side. Any extension must serve the augmented sample with a key containing $(i,b)$.
4. For each key containing $(i,b)$, group its possible proper outputs together. Each output covers a subset of the retained samples, requiring both key containment and agreement. Check exhaustively whether choosing at most one output per group can cover them all.

For step 4, pick a remaining sample with the fewest options in unused groups. Branch over every way to cover it, removing that group and all samples the chosen output covers. A solution must use one such branch. Each move consumes a group, so this recursion terminates. The empty remainder succeeds, and a nonempty remainder with no option for a required sample fails.

Failure proves impossibility even though step 3 grants each discarded sample its own favorable lift. The pairs-only restriction also fails because it has fewer keys available to cover exactly these retained samples. Success in this relaxed search would be inconclusive.

## Replay and format

Run from the toolkit root with Python 3.10 or newer.

```sh
python3 research_handoff/tools/verify_projection_obstruction.py research_handoff/tools/projection_n10.json
```

| Deleted coordinate | Side | Projected samples of size at least two | Samples requiring the deleted coordinate |
| ---: | ---: | ---: | ---: |
| 0 | 1 | 375 | 41 |
| 1 | 1 | 379 | 70 |
| 2 | 1 | 357 | 84 |
| 3 | 1 | 389 | 69 |
| 4 | 0 | 379 | 57 |
| 5 | 0 | 375 | 57 |
| 6 | 1 | 357 | 68 |

The [input](../tools/projection_n10.json) stores the number of coordinates in `dimension`, integer row masks in `concepts`, and one object per coordinate in `witnesses`. Bit $i$ gives the label at coordinate $i$, counting from the least significant bit. A witness supplies `point`, `side`, and `values`. Clear the deleted bit without renumbering. Enumerate all distinct pairs $(D,h \mathbin{\&} D)$ with $D$ a submask of the remaining coordinates of size at most two and $h$ a row. Sort lexicographically by the two integers. The values array gives one projected row mask for each entry in that order.

A satisfiability search generated the tables. Replay uses only the [standard-library checker](../tools/verify_projection_obstruction.py), with direct enumeration and exact integer set operations. The checker accepts 3 to 10 coordinates and its running time can grow exponentially. This is a finite computational certificate. See the [attribution](../../docs/attribution.d/verify_projection_obstruction.md) for provenance.
