---
outcome: partial
route: random-hash model of Erdős #1109 (independent uniform h_q(n) mod q^2); union bound over antipode-free class sets plus a first-moment count for the upper bound; the Theorem G greedy with model inputs for the lower bound
blocker: part (ii) is exactly as reliable as the Theorem G record (revision 3); a random model is heuristic evidence only for the integers
---
# Erdős #1109: in a random-hash model the answer is Θ((ln N · lnln N)²) (Theorem R)

> **Status: research-stage, written proof, not refereed.** Part (i) was re-checked line by line and by an independent
> Claude subagent referee: correct as stated. Part (ii) reduces to the Theorem G record
> (`docs/attempts/2026-12-25-erdos1109-theorem-g.md`, revision 3), so it holds exactly as far as that record does. The
> model is evidence about the true order of f(N), not a statement about the integers. For toolkit purposes this is
> `literature_reference`-type material, not `direct_import`.

## The model

For each odd prime q ≤ √(2N) let h_q : [1, N] → ℤ/q²ℤ be a uniformly random function, all values independent over q and n.
A ⊆ [1, N] is RM-valid if h_q(a) + h_q(b) ≢ 0 (mod q²) for every odd q and all a, b ∈ A (a = b allowed). f_RM(N) is the
largest size of an RM-valid set. In reality h_q(n) = n mod q²; the model keeps the uniform marginals and the antipodal
constraint, and replaces the arithmetic by independence.

## Statement

**Theorem R.**
- (i) With probability 1 − o(1), f_RM(N) < (5.1 + o(1))(ln N · lnln N)².
- (ii) If Theorem G (revision 3) is correct, then with probability 1 − o(1), f_RM(N) ≥ (c′δ₄/2 + o(1))(ln N · lnln N)².

So in the model the order is (ln N · lnln N)², matching Theorem G. That suggests (but does not prove) that Theorem G
has the right order for f(N), and that beating it would need arithmetic structure (APs and the like) that the model
removes.

## Files

All in [`2026-12-25-erdos1109-theorem-r/`](2026-12-25-erdos1109-theorem-r/):
- `theoremR-rev3.md` — the check of (i) (Lemma R1(a),(b), independence, the prime sum, the first moment) and the
  reduction of (ii) to revision 3: a table (M1–M8) replacing every arithmetic input of Theorem G by a model input, with
  where it is used. Review log in §3.
- `thmR-randommodel.md` — the source note (statement, model and first proof), included verbatim with a header. Where it
  differs from `theoremR-rev3.md`, the latter wins.
- `r_prime_sums.py` — numeric check of the per-prime bound and the prime sums behind the constant 5.1 (stdlib only;
  `python3 -I r_prime_sums.py`).

## Checks

- `r_prime_sums.py` runs and reproduces the ratios quoted in `theoremR-rev3.md` §1 (they are not monotone in m, as noted
  there).
- One independent subagent review: six MINOR findings, all fixed (`theoremR-rev3.md` §3).

## Provenance

Theorem R came from a ProofMesh research session run by JasperHuwww with Claude (Anthropic) on 24 December 2026. The
check of (i) and the reduction of (ii) were done in a Claude Code session on 25 December 2026.
