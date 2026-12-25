---
outcome: partial
route: multi-scale version of the Theorem G greedy (N_{i+1} = N_i^2); old picks kill only on a polylog prime window; uniform reference and Minkowski over prime sets for deep old-step terms; pathwise centring above M_top
blocker: rests on the Theorem G record (revision 3); K1′ (conditioned Konyagin), the single-kill Hoeffding identity and the section 4.2 rows are sketches or rerun substitutions
---
# Erdős #1109: an infinite sumset-squarefree set with |A ∩ [1, M]| ≫ (ln M · lnln M)² (Theorem G∞)

> **Status: research-stage, written proof, not refereed, and conditional.** It builds on the Theorem G record
> (`docs/attempts/2026-12-25-erdos1109-theorem-g.md`, revision 3), which is itself not yet checked by a human. Three
> steps are proof sketches or "rev-3 computations rerun with substitutions" ([SKETCH]/[SUBST] in the file). Four
> independent Claude subagent referees reviewed it; every finding has a fix applied, and the last two fixes have not been
> re-reviewed. For toolkit purposes this is `literature_reference`-type material, not `direct_import`.

## Statement

**Theorem G∞ (claimed).** There is an infinite A ⊂ ℕ with a + b squarefree for all a, b ∈ A (a = b allowed) and
|A ∩ [1, M]| ≥ 7.8·10⁻⁶ (ln M · lnln M)² for all M ≥ A₀. In particular a_n ≪ exp(C√n / ln n).

For comparison, Theorem G gives finite sets of size (1.25·10⁻⁴ − o(1))(ln N lnln N)² at each single scale N; G∞ makes one
infinite set achieve the same order at every scale, at the cost of the constant.

## Construction in brief

- Scales N_{i+1} = N_i², with a fresh run of the Theorem G greedy in each universe U_i.
- Picks from stage i keep killing residue classes in later universes only for primes in a polylog window
  K_i = [z_i, w_i], with w_i = L_i²(ln L_i)³ (L_i = ln N_i). Later conflicts above w_i are deleted, which costs a
  negligible fraction (≤ 1.4·10⁻⁴/ln L₀ in total).
- Each universe U_j is analysed with the Theorem G potentials, plus the effect of all old picks. The old-step terms split
  into (E) (equidistribution bias and noise), (Bi) (deep hits by one old pick at many window primes) and (BN) (pathwise).

## The (Bi) step, which needed two rounds of repair

The first version bounded (Bi) through the single worst child, which loses the centring. The repaired §4.4:
1. uses a uniform reference for the (Bi) part of the old-step prediction, so no comparison with the R-reference is needed;
2. sums over the child classes centred at ν, so no offset term appears;
3. applies Minkowski over prime sets V. The sum converges exactly when w_i^σ = o(L_i ln w_i), which is why the window
   is w_i = L_i²(ln L_i)³ and not L_i⁴;
4. treats every old-step edge to a child above M_top pathwise (Lemma 3.2′: centring at 0, X_b ≤ 2N_j^{a+o(1)}), because
   ν can drift there; this turns those edges into ν-free additive terms of the allowed type.

## Files

All in [`2026-12-25-erdos1109-theorem-ginf/`](2026-12-25-erdos1109-theorem-ginf/):
- `Ginf-rev3.md` — the full write-up: construction, compactness, validity, the U_j recursion, the old-step analysis
  ((E) §4.1–4.3, (Bi) §4.4, (BN) §4.5), branching budget and fixed point (§5), ν-control (§5.1), conflicts and density
  (§6), parameter table (§7), what still needs checking (§8), and the review log of all four reviews (§9).
- `params_ginf.py` — numeric check of every constraint in §7, including the new rows bi, xi, xi2, dp, dpw, wK, sw, and
  the density constant (stdlib only; `python3 -I params_ginf.py`).

The linear constraints are also checked in Lean (`ginf_*` in `TheoremG_Support.lean`, in the Theorem G record folder).

## What a reviewer should check first

From `Ginf-rev3.md` §8, ranked by risk:
1. the [SUBST] rows of §4.2 (Lemma O.4 rerun for the old stage's measure on K_i);
2. K1′ (§3.2): Konyagin's (6.13) and (6.19) with the modified prime set;
3. the repaired (Bi) step (§4.4), including Lemma 3.2′ and the §5.1 window extension, added after the fourth review;
4. Lemma 5.1′ and the global stopping time (§3.1).

## Checks

- `params_ginf.py`: ALL OK; density constant c′_∞δ₄/16 = 7.830·10⁻⁶.
- The Lean lemmas `ginf_*` compile (see the Theorem G record).

## Provenance

An outline of G∞ came from ProofMesh research sessions run by JasperHuwww with Claude (Anthropic) on 24 December 2026.
It rested on the pre-repair Theorem G and is superseded. The rebuild on revision 3, the repairs and the four reviews were
done in a Claude Code session on 25 December 2026.
