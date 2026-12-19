# SpreadSelectionKit

Original Lean formalization by catouse, contributed under Apache-2.0.

## Setting and conclusions

There are finitely many items. An item can use any one plan from its
menu. A plan comprises weighted records. The weights are nonnegative,
the total weight of a plan is at most h, and each record touches at
most r sites. Deleting a site removes every record that touches it.

Suppose that after any q or fewer sites are deleted, it is possible
to choose plans of remaining total weight greater than Y. The theorem
`freeze` selects a subset of items and fixes one plan per item,
so that for every further test with k deleted sites the surviving
weight exceeds

    Y - k (r Y / (q + 1) + h).

The new test starts from the fixed plans. The theorem also identifies
a subcollection of their records with total weight in (Y, Y + h] and
incident weight at each site at most r Y / (q + 1) + h.

The [examples](../../lean/Examples/SpreadSelectionKitDemo.lean) specialize
the result to graph edges and to assignment of a single site per item.

## Proof

Keep the sites whose current load is strictly above r Y / (q + 1).
While the total weight is at most Y, there are at most q such sites.
Choose an unused item with positive value on deleting these sites,
and fix its best plan there. Such an item exists because the best
remaining value of any earlier item can only decrease as the set
of excluded sites grows.

Once a site exceeds the threshold it receives no more weight. The
last increment at each site is at most h. Summing incident weights
over a new deletion set gives the bound on lost weight.

The abstract theorem `select` also permits real site loads with
a separate bound b for each increment at a site. The loads themselves
need not vary monotonically.

## Provenance and checks

No external proof code was adapted. Generated with OpenAI GPT-6 in
Codex 0.177.4. The contributor authorized submission. Compilation and
axiom checks are automated on Lean 4.36.0. Only `propext`,
`Classical.choice` and `Quot.sound` are allowed.
No manual proof review is claimed.
