> **镜野诗缇SiTsk.、小王123 · 研究手稿 v1**　[目录](../../attempts/2026-12-16-triangle-log-saving-v1.md) · [来源与 MIT 许可](../../attribution.d/2026-12-16-triangle-log-saving-v1.md)　文中结论及证明状态为原稿记录，未经本库认证。

# Round 39: the tail estimate (T) — what it is and how far it holds (rs_subset.py)

2026-12-09, user: 继续 (attack the random-phase tail).

## 1. What (T) has to give

The volume lemma (rs_stability.md §1) needs, for uniformly random unimodular phases and X = |W̃|²/E|W̃|²,

    μ(X > x) ≤ A e^{−cx}   for x up to about K log(π/η) + log(A/p)  (≈ 3.6 K at t = 10⁴ with η = 0.25/α).

Above the true maximum (≈ 1.4 K) the probability is zero, so the content is the range x ≲ 1.4 K, where the
probabilities are of order e^{−K}.

## 2. An equivalent form: alignment costs entropy

By the Gibbs variational principle (Donsker–Varadhan), log E_μ e^{λX} = sup_ν (λ E_ν X − H(ν|μ)) over
probability measures ν on the torus. So an exponential tail with rate c is the same as: for λ < c and every ν,

    λ E_ν X ≤ H(ν|μ) + C(λ),

i.e. a phase distribution that makes the alignment large on average must have relative entropy at least
proportional to that alignment. A cube of half-width η around a configuration costs K log(π/η); this is where
the parameter count K enters, and it is the volume lemma read backwards.

## 3. Why the usual tools stop short of x ≍ K

- Gaussian approximation over K independent phases is reliable for deviation probabilities down to about
  e^{−K^δ}; (T) needs e^{−K}.
- Moments E X^p need p ≍ K, hence 2p-point correlations of zeros. Once 4p exceeds the 2K real parameters, the
  joint law of (Z, Z') at 2p points lives on a lower-dimensional set and the Kac–Rice formula degenerates,
  exactly at the order needed.
- Lipschitz concentration (log-Sobolev on the torus, Herbst) needs a global bound on ‖∇|W̃|‖. That bound is a
  multi-frequency alignment statement (Σ_k e^{iLγ_k} ∂_nγ_k is a weighted Weyl sum at frequencies L ± ω_n),
  i.e. the lemma itself one level up.
- Martingale over the phases: a single low phase moves every zero by about 5/√n radians at L ≈ 21, so one
  coordinate can re-randomise W; martingale differences are ≍ √n₀ and Freedman's inequality gives only
  e^{−c√x}.

So (T) at x ≍ K is the rigidity again, in probabilistic form: the number of independent phases (K) is exactly
what limits how far an exponential tail can extend. The volume lemma turns the worst-case statement into a
large-deviation statement about random Steinhaus sums; it does not reduce it to a known theorem.

## 4. Measured tail (subset simulation: levels of conditional probability 0.1, Metropolis moves inside each
level, N = 2000 per level at t = 10⁴)

t = 10⁴, c = 2, L = 2.3 log t, K = 40, E|W|² = 161:

| level | 1 | 5 | 10 | 15 | 20 |
|---|---|---|---|---|---|
| log P(X > x) | −2.30 | −11.51 | −23.03 | −34.54 | −46.05 |
| x, seed 1 | 2.22 | 11.22 | 22.06 | 31.02 | 39.64 |
| x, seed 2 | — | — | 21.33 | 30.34 | 35.19 |

t = 3·10⁴, K = 69, E|W|² = 298, N = 1000:

| level | 5 | 10 | 15 | 20 | 25 | 30 |
|---|---|---|---|---|---|---|
| log P(X > x) | −11.51 | −23.03 | −34.54 | −46.05 | −57.56 | −69.08 |
| x | 11.49 | 24.26 | 32.98 | 40.63 | 47.70 | 52.34 |

Here the sampler got trapped near x ≈ 55 (one configuration left at level 33), well below the optimiser's
maximum x* ≈ 98 at this height, so only the part up to x ≈ 40 (rate 0.95–1.13) is reliable; the steeper slope
beyond (1.21 at 47.7, 1.32 at 52.3) may be partly an artefact of poor mixing.

So at t = 10⁴, log P(X > x) ≈ −x up to x ≈ 20 and ≈ −1.16 x to −1.31 x at x ≈ 35–40 ≈ K: exponential with rate slightly
above 1 all the way to the parameter count, then steeper (the maximum, ≈ 52–58, has to cut it off). A first
attempt with tilted Metropolis chains did not mix and was discarded.

Caveat: the sampler moves continuously inside level sets, so a rare region not connected to the bulk (a
needle) would be missed. The unimodular class has no needles of the Round 34 kind, and the optimiser's maxima
lie just above the deepest level reached.

## 5. Where the route stands

Proved: the volume lemma; the chain U* ⟹ task (sketch, rs_chain.md). Numerically true in exactly the
needed range: (T) (this file), stability with a fixed η·α (rs_stability.md), U* (rs_lemma.md Round 37).
Unproved: (T) as a large-deviation bound at speed K for Weyl sums of zeros of random K-term Steinhaus sums,
and the second-order part of stability. Both are the same rigidity ("each unit of alignment costs one unit of
entropy"), now stated as a precise probabilistic conjecture that implies the task.
