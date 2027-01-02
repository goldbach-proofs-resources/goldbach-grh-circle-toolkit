---
outcome: partial
route: double-kill random greedy with Konyagin random halves; cell potentials with stopping-time caps; Hoeffding decomposition of the kill fraction; Rankin unrolling to a finite fixed point
blocker: needs independent (human) verification; asymptotic only, with an astronomically large N0
---
# Erdős #1109: f(N) ≫ (ln N · lnln N)² (Theorem G, revision 3)

> **Status: research-stage, written proof, not refereed.** If correct, this improves Konyagin's 2004 lower bound
> f(N) ≫ (ln N)² lnln N by a factor lnln N. It was written and checked only by Claude sessions, including several
> independent subagent referees. **No human has checked it.** Four earlier revisions each turned up a new defect
> (D1–D8, logged in the files), so read it as a candidate proof that needs careful outside review. For toolkit purposes
> this is `literature_reference`-type material, not `direct_import`.

## Statement

f(N) := max{|A| : A ⊆ [1, N], a + a′ squarefree for all a, a′ ∈ A, including a = a′}.

**Theorem G (claimed).** f(N) ≥ (c′δ₄/2 − o(1))(ln N · lnln N)², with δ₄ = 0.0289 and c′ = 0.3δ₄, that is
f(N) ≥ (1.25·10⁻⁴ − o(1))(ln N · lnln N)².

| | Bound | Source |
| :--- | :--- | :--- |
| Lower, published | (ln N)² lnln N | Konyagin, Izv. Math. 68:3 (2004); still the best cited in van Doorn–Tao, [arXiv:2512.01087](https://arxiv.org/abs/2512.01087) §1.3 |
| Lower, this record | (ln N · lnln N)² | Theorem G (claimed) |
| Upper, published | N^{11/15+o(1)} | Konyagin (2004) |

A random-model companion (Theorem R, separate record) suggests (ln N · lnln N)² is the true order for "unstructured" sets.

## Idea in one paragraph

Start from Konyagin's random halves: for every odd prime p < z₁ = δ₄ ln N lnln N, keep one class from each antipodal
pair {c, −c} mod p², so no sum of two survivors is divisible by p². Then run a random greedy on the survivors that picks
elements one at a time; after each pick a it deletes, for every prime q ≥ z₁, the classes mod q² that would make a later
sum with a divisible by q² (the "double kill"; big primes are handled separately). The analysis follows
cell potentials Φ_C (squared relative deviations of the surviving set in every residue cell C) under stopping-time caps,
and shows by a Rankin-type unrolling that no cell drifts too far before ≈ (ln N lnln N)² picks have been made. Konyagin's
Lemma 10 (checked against the source in `theoremG-completion.md` §1) gives the initial potentials.

## Files (read in this order)

All in [`2026-12-25-erdos1109-theorem-g/`](2026-12-25-erdos1109-theorem-g/):
1. `theoremG-completion.md` — **revision 3; where files disagree, this one wins.** K1 checked against Konyagin's text;
   recursion, Lemma 3.1′, Lemma O.1, the one-step decomposition, the fixed point (Lemma 7.2), the closure and final
   parameters (β = 0.1, Y = N^{0.035}, κ = 0.045); defect D8 and its repair; review log (§11); Lemma 5.1′ (§12).
2. `theoremG-merged.md` — the merged write-up (revisions 1–2): construction, definitions, lemmas, defect table D1–D7.
3. `O1-closure.md` — closure of the overlap-noise item O1; defect D7 (class 0) and the "step 0" repair; per-class
   condition (S0′) indexed by modulus.
4. `propG-repair.md` — the first repair note (defects D1–D3 in the original stopping-time closure). Superseded; kept for
   the audit trail.
5. `params_check.py` — the exponent constraints of the final parameter set (stdlib only; `python3 -I params_check.py`).
6. `TheoremG_Support.lean` — sorry-free Lean 4 (Mathlib) for the deterministic parts: the target statement (stated,
   not proved), validity of the double-kill greedy (`greedy_output_admissible`), the Rankin unrolling, the fixed point
   with cross edges (`fixed_point`, `child_condition`), and the exponent constraints (`params_*`, plus `ginf_*` for the
   G∞ record). It does **not** formalise the probabilistic analysis.

## External inputs

- **K1** = Konyagin (2004), Lemma 10 (mean and variance of B_{d,l}(S₂), uniformly in the residue l, including class 0).
  Checked against the published text, `theoremG-completion.md` §1.
- **K2** = Mertens-type prime sums. Standard.

## What a reviewer should check first

`theoremG-completion.md` §10 lists the risks. In short:
1. coverage of every edge family in the recursion (§7 there, against Lemma 5.1);
2. the (1 − h_C), (1 − m_C), ν and ξ bookkeeping;
3. the stopping-time closure (§9) and the (S3)-at-τ intersection;
4. Lemma 5.1′ (§12), which drops the death set.

## Checks

- `params_check.py`: all nine constraints pass; final constant c′δ₄/2 = 1.2528·10⁻⁴.
- `TheoremG_Support.lean` compiles with Lean 4.36.0 and Mathlib fc4f59e5 (no `sorry`, standard axioms only). It is not
  part of the toolkit's verified Lean tree.

## Provenance

The construction and first proof attempt came from ProofMesh research sessions run by JasperHuwww with Claude
(Anthropic) on 24 December 2026. The repairs, revisions 1–3, the Lean file and the reviews were done in a Claude Code
session on 25 December 2026. Earlier, pre-repair versions were posted on ProofMesh as notes; this record supersedes
them.
