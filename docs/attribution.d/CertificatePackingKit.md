# CertificatePackingKit

Original Lean formalization by catouse, contributed under Apache-2.0.

## Statement

A monotone map K sends finite sets of resources to finite sets of outputs.
For each z in K(G) choose a certificate s(z) ⊆ G satisfying z ∈ K(s(z)).
Request i names a set Aᵢ. It can be served by z if its certificate meets Aᵢ.

For every choice of certificates and every ban on at most k outputs,
distinct available outputs can serve all requests if and only if, for
every nonempty set J of requests,

```text
|K(G) ∖ K(G ∖ ⋃_{i ∈ J} Aᵢ)| ≥ |J| + k.
```

## Argument

Every lost output must use the union of requested resources. This gives
the union bounds for Mathlib's finite Hall theorem. Conversely, for a
fixed union, choose a certificate outside the union whenever possible,
then ban as many as allowed of the outputs lost under deletion.

For any real-valued fee p choose a smallest H ⊆ G maximizing |K(H)| − p(H).
Every proper restriction loses strictly more outputs than the saved fee.
The result supports grouped quotas even with overlapping resource sets.
If each coalition's fee saving covers its total quota plus k, one can ban
up to k + 1 outputs. H is chosen before the requests.

For a family of sets Sᵢ of resources the fee may be a sum of concave
integer costs cᵢ(dᵢ), where dᵢ = |Sᵢ ∩ H|. At degree d choose an integer
rate w bounded by every earlier increment of that cost. Give w units
to each resource in the set, and cᵢ(d) − d w units to the set as a whole.
The sum of quotas is exactly the fee, and all can be met simultaneously.

The [example](../../lean/Examples/CertificatePackingKitDemo.lean)
treats supplier catalogues with one request per supplier. It derives
the exact criterion in terms of the number of private items. A second example uses a capped linear fee.

## Provenance and checks

Uses Mathlib's finite Hall marriage theorem. No external proof code was
adapted. Generated with OpenAI GPT-6 in Codex 0.177.4. The contributor
authorized submission. Compilation and axiom checks are automated on
Lean 4.36.0. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
No manual proof review is claimed.
