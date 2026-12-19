> **镜野诗缇SiTsk.、小王123 · 研究手稿 v1**　[目录](../../attempts/2026-12-16-triangle-log-saving-v1.md) · [来源与 MIT 许可](../../attribution.d/2026-12-16-triangle-log-saving-v1.md)　文中结论及证明状态为原稿记录，未经本库认证。

# Round 35: plan for proving the unimodular lemma (rs_smallset.py)

2026-12-09. User: 可以 (start on the proof), plus a pasted suggestion that both open pieces reduce to a
small-value (anti-concentration) estimate for |f|.

## The statement

Model of Rounds 33–34: Z_a(τ) = 2 Re(e^{iθ(τ)} f_a(τ)), f_a(τ) = Σ_{n≤K} a_n n^{−1/2−iτ}, K = ⌊√(t/2π)⌋,
window I = [t, t + c√t] with n₀ = |I| log(t/2π)/2π expected zeros, α = L/(2θ'), H_K = Σ_{n≤K} 1/n (the mean of
|f|² for |a_n| = 1). W(a) = Σ_{γ∈I} e^{iLγ} over the zeros of Z_a (a smooth window weight later).

Lemma U (target). There are C, c₀ such that for t ≥ t₀, c ≥ c₀, every a with |a_n| = 1 and every L in the
range the task needs, |W(a)|² ≤ C·K·n₀.

Numerically max |W|² ≈ (1.1–1.3)·K·n₀ for t ≤ 10⁵ (Round 34). For arbitrary coefficients it is false
(Round 34 needles), for multiplicative unimodular a the numbers suggest C·π(K)·n₀.

## The pasted suggestion, checked

Zeros are the points where g = e^{2iθ} f/f̄ = −1, and Poisson summation over the zero counting function gives
Σ_γ e^{iLγ} = (1/2π) Σ_r (−1)^r ∫ e^{iLτ + irΦ(τ)} |Φ'(τ)| dτ with Φ = 2θ + 2 arg f, Φ' = 2θ' + 2 Im(f'/f).
The second term of Φ' is wild where |f| is small, and the |f|²-weighted mean value argument of Round 34 does
not see those places. All of this is right. Two parts are not.

1. Zeros in the small-value set are not a fraction ≈ ε of all zeros. Riemann–von Mangoldt counts zeros in
   intervals, and its error term is the arg f part. Next to each zero of f close to the critical line, arg f
   turns by about π, and that puts one zero of Z right inside the set where |f| is small. Measured with
   rs_smallset.py (t = 10⁴, c = 2, E(d) = {|f| < d√H_K}, ε = |E|/|I|):

   | d | a = 1: ε / zeros in E | random phases | maximising phases |
   |---|---|---|---|
   | 0.05 | 0.0086 / 0.061 | 0.0021 / 0.019 | 0.0058 / 0.049 |
   | 0.10 | 0.031 / 0.130 | 0.0081 / 0.044 | 0.019 / 0.103 |
   | 0.20 | 0.094 / 0.213 | 0.032 / 0.114 | 0.055 / 0.200 |
   | 0.50 | 0.400 / 0.526 | 0.196 / 0.291 | 0.245 / 0.384 |

   Zeros in E ≈ (0.4–0.85)·√ε, not ε (for a = 1, ε = 0.0086 already holds 6 % of the zeros). With the
   suggested ε ≈ (log t)^{−1/2}, about (log t)^{−1/4} of the zeros would sit in E; the lemma's scale
   √(K/n₀) ≈ (log t)^{−1/2} needs ε ≈ 1/log t.
2. It is not the same gap. In the configuration that maximises the alignment, the zeros in E carry
   1.14–1.26 times their share of the zeros in W (d = 0.05: 4.9 % of the zeros, 5.7 % of W; d = 0.2: 20 % and
   25 %; d = 0.5: 38 % and 49 %). The alignment is spread over the whole window, mostly where |f| is not
   small, so a small-value estimate alone cannot give the generic part.

Separately, the resonant part (L ≈ 2mθ') may not need a proof at all: in ζ's class the resonance only affects,
for each window I and each m, the O(1) partner windows whose a* makes log a* resonant; bounding those trivially
looks affordable. This still has to be checked against the exact pair weights of the triangle sum.

## A route for the generic part: concentration plus volume

Data (rs_smallset.py, 3000 random phase vectors, t = 10⁴, c = 2, L = 2.3 log t): |W|² is exponentially
distributed, mean 162.9 ≈ 0.69 n₀.

| x | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|---|---|
| P(\|W\|² > x·mean) | 0.371 | 0.140 | 0.047 | 0.015 | 0.0060 | 0.0023 | 0.0003 | 0 |
| e^{−x} | 0.368 | 0.135 | 0.050 | 0.018 | 0.0067 | 0.0025 | 0.0009 | 0.0003 |

The maximum over the torus found by the optimiser is 58 × mean ≈ 1.45 K × mean.

Argument this suggests:

1. Tail. For uniformly random phases, P(|W|² > x·E|W|²) ≤ C e^{−cx} for x up to a multiple of K.
2. Stability. For every a* with |W(a*)|² ≥ C'·K·E|W|², changing each phase independently by at most η
   (η a fixed multiple of 1/α) keeps |W| ≥ |W(a*)|/2 with probability ≥ 1/2.
3. The cube of half-width η around a* has measure (η/π)^K, so
   (η/π)^K / 2 ≤ P(|W|² ≥ |W(a*)|²/4) ≤ C e^{−c|W(a*)|²/(4E|W|²)}, and
   |W(a*)|² ≤ (4/c)·E|W|²·(K log(π/η) + O(1)) = O(K n₀) for every a*.

Why this fits Rounds 33–34: the bound counts free phases (K log(π/η)); with multiplicative coefficients the
torus has π(K) dimensions. In the free class the tail in step 1 fails: the cells where one or two coefficients
dominate have Gaussian measure e^{−O(K)} but alignment |W|² of order n₀², which is exactly the needle of
Round 34.

Size of η: a phase change δφ moves a zero by ⟨∇γ, δφ⟩ with |∂γ/∂φ_n| ≤ 2n^{−1/2}/|Z'(γ)| and
|Z'(γ)| = 2|f(γ)||ψ'(γ)|, ψ = θ + arg f. For a typical zero (|f|² ≈ 0.7 H_K, ψ' ≈ θ') the phase e^{iLγ} keeps a
spread below 0.5 rad when η ≲ 1/(2α); then K log(π/η) ≈ 2.9 K at t = 10⁴.

Where small values enter: step 2 needs the zeros that move fast under phase changes (small |Z'(γ)|, i.e. small
|f(γ)| or two zeros about to merge) not to carry the alignment. That is an anti-concentration statement at the
zeros of Z, for every unimodular a, and a different one from the pasted version. Two zeros about to merge move
fast in opposite directions with almost the same phase, so their joint contribution stays smooth; W only jumps
(by about 2) when such a pair disappears.

## Known results nearby (from abstracts, papers not read in full)

- Exponential concentration of the number of zeros of stationary Gaussian processes with compactly supported
  spectral measure: Basu, Dembo, Feldheim, Zeitouni, arXiv:1709.06760 (IMRN). Over/undercrowding tails:
  Feldheim, Feldheim, Priya, arXiv:2303.14808. Our process is driven by K random phases with spectrum in
  [0, θ'] (compact), but it is not Gaussian, not stationary (θ'' ≠ 0), and W is a Weyl sum of zeros, not a
  count. Closest model for step 1.
- Erdős–Turán: zeros of a polynomial are equidistributed in angle with discrepancy ≪ √(N log(M/√|c₀c_N|));
  short Fourier proof by Soundararajan, arXiv:1802.06506; sharper constant: arXiv:2104.00105. The mechanism
  (positivity of log max − log|p|) applied to Z gives only the trivial bound here, because max|f| / geometric
  mean of |f| is about √K.
- Upper tails of log|ζ| (Radziwiłł arXiv:1108.5092; Arguin–Bailey arXiv:2202.06799, 2403.19803) concern one
  fixed function at random heights, not a bound uniform in the coefficients. No small-value (lower tail)
  estimate for Dirichlet polynomials turned up in this search.

## Steps

1. E|W|² for random phases (Kac–Rice for the zeros of Z_a): should give ≈ 0.7 n₀. Provable with known tools.
2. Step 1 of the route: moments E|W|^{2p} for p up to a multiple of K, or a log-Sobolev / bounded-differences
   inequality on the torus with a gradient bound that holds outside a set of measure e^{−cK}. The jumps when a
   merging pair disappears need care.
3. Step 2 of the route: for every unimodular a, the fast-moving zeros carry a small share of W; and a lower
   bound for the volume of the set of good perturbations (a polytope cut out by n₀ slabs in K dimensions).
4. Numerical checks: the tail at larger x by importance sampling toward the optimiser; the same picture in the
   multiplicative class.

# Round 36: three ideas checked (rs_fullcount.py, rs_fullcount_geo.py)

2026-12-09, user: 有什么想法吗.

1. What the lemma says for zeta (explicit formula). For a smooth window of length l at height t and x = e^L,
   W ≈ −(l/2π√x) Σ_n Λ(n) ŵ(l log(n/x)) (n/x)^{−it}, a twisted sum over n within x/l of x. The trivial bound
   |W| ≤ n₀ is the RH-level bound |Σ| ≲ √x log(t/2π); the lemma |W|² ≤ C K n₀ is |Σ| ≲ 1.6 √(C/c) √(x log t),
   a √log t saving beyond RH-level, pointwise in (t, x). Random model for Σ: ≈ √(2x log x / l), far smaller,
   so the lemma is plausible, but it is a beyond-RH prime statement and has to come from the K-term structure.
   No shortcut by averaging over L: the pair geometry of the triangle sum samples W_I at L-values spaced
   ≈ c/(2√t), about 4π/c² samples per L-cell of width 2π/l, and ∫|W_I(L)|² dL over an O(1) range is ≈ n₀ log t
   in the worst case, which is exactly one fully aligned cell. Energy cannot tell spread from concentrated.
2. RH inside the model. Every optimum of Rounds 33–35 lost 7–20 % of the real zeros; zeta's window keeps all
   (230 of n₀ = 234.7 at t = 10⁴, c = 2). Forbidding the loss: gradient ascent from zeta gets stuck (6 of 500
   steps accepted, F² = 0.028), but a random search inside the all-real set reaches F² = 0.10 at 229 zeros
   (free gradient optimum 0.205, random level 0.0043). Random phase perturbations of size 0.01 / 0.03 / 0.1 /
   0.3 keep the full count with probability 0.96 / 0.86 / 0.13 / 0. So RH costs the adversary at most about a
   factor 2; it is not the missing key. Side fact: zeta's full count belongs to the exact combination
   Re(e^{iθ} f): Re(e^{iβ} e^{iθ} f) has 199, 175, 169, 161, 159, 171, 204 zeros for β = π/8 … 7π/8, so the
   Riemann–Siegel main sum is not a Hermite–Biehler (de Branges) function and that theory does not apply as is.
3. Smoothed analysis for the stability step. Perturb the adversary's phases by an independent random δ in a
   cube of half-width η. The randomness of δ supplies the small-value estimates (the perturbed f has a random
   part of size ≈ η√H_K at every τ), so no small-value lemma uniform in the coefficients is needed; the linear
   change E|⟨∇W, δ⟩|² = (η²/3)‖∇W‖² is ≈ α² n₀ η² for typical configurations, far below |W*|²/4 ≈ K n₀/4.
   What stays adversarial: zeros with small |Z'| (a zero of f close to the line, or two zeros about to merge)
   move by more than 1/L and must not carry the alignment. Heuristic: each such engineered zero costs about
   one condition on the K phases, so at most ≈ K of them, while |W*| ≈ √(K n₀). Turning this count into a
   proof, plus the random-phase tail bound (K independent phases: martingale / Freedman inequality with
   small-ball estimates for random Dirichlet polynomials), would prove Lemma U.

Cheap next test: let the optimiser maximise the alignment carried only by zeros with small |Z'| and compare
the maximum with K and with √(K n₀).

# Round 37: the plan carried out (rs_fragile.py, rs_multifreq.py, rs_chain.md)

2026-12-09, user: 那你做吧.

## Fragile zeros (rs_fragile.py, t = 10⁴, gradients checked against finite differences)

Fragile = |Z'(γ)| small compared with the median 8.6 of random phases; soft weight w = exp(−(|Z'|/s₀)²),
s₀ = ε · median. The adversary maximises either the alignment carried by fragile zeros, |Σ w e^{iLγ}|, or their
number Σ w (5 starts, 500 steps).

| c | K | n₀ | √(K n₀) | ε = 0.1: max fragile alignment / max count | ε = 0.25: same | random phases (ε = 0.25) |
|---|---|---|---|---|---|---|
| 2 | 40 | 235 | 97 | 2.6 / 4.6 | 19.8 / 24.4 | 1.1 / 6.0 |
| 4 | 40 | 469 | 137 | 4.0 / 9.7 | 15.3 / 35.1 | 2.1 / 12.3 |

The adversary creates fewer than K fragile zeros, and doubling the window (n₀ doubles) does not raise the
fragile alignment (19.8 → 15.3). In the configuration that maximises |W| itself, zeros with |Z'| below half
the median are 13 % (c = 2) and 18 % (c = 4) of the zeros and carry 16 % and 30 % of W; below a quarter of the
median, 2–5 % of the zeros and 3–9 % of W. So the stability step looks safe: fragile zeros cannot carry a
large share of a large alignment, and their number scales with K, not with n₀.

## Multi-frequency form (rs_multifreq.py, t = 10⁴, c = 2, K = 40, n₀ = 234.7, frequencies two cells apart)

| J | fixed test function, same phase: max²/(n₀J) | fixed, random phases | energy form: max Σ\|W\|²/n₀ (random level) | K + J |
|---|---|---|---|---|
| 1 | 40.6 | 36.8 | 40.9 (0.6) | 41 |
| 4 | 42.3 | 34.7 | 54.6 (2.8) | 44 |
| 16 | 21.3 | 30.2 | 62.7 (10.7) | 56 |
| 40 | 12.6 | 30.9 | 83.7 (27.1) | 80 |
| 80 | 7.8 | 34.4 | 120.5 (56.2) | 120 |

For a fixed test function the maximum stays near K (no "+J" needed, as the volume argument predicts for a
fixed linear statistic); aligning all frequencies in one direction gets harder as J grows. The energy form
stays within 1.0–1.25 × (K + J) n₀, its excess over the random level growing only from 40 to 64. Lemma U*
holds in these tests with C ≈ 1.25.

## Second moment for random phases (1500 samples, t = 10⁴, c = 2)

Mean zero count 159.8 (n₀ = 234.7; a flat-spectrum Gaussian model gives 135.5). E|W|² / E n_z = 0.78
(α = L/log(t/2π) = 0.5), 9.0 (α = 1), 1.17 (1.5), 1.02 (2), 0.97 (2.87), 1.06 (4), 1.02 (L = 4θ'). So for
α ≥ 1.5 the second moment equals the mean zero count within the expected (log K / L)² correction. The spike at
α = 1 (L = 2θ') is the first Gram resonance: f̄² has the constant term a₁², so e^{−2i arg f} has a window mean
≈ a₁² E|f|^{−2} and W ≈ n₀ / H_K; that is F² ≈ 1/H_K², below the dof level 2.5/(c log t) for large t. For ζ
this is the known bias of zeros relative to Gram points.

## Where the proof stands

1. Chain (rs_chain.md): Lemma U* for all windows ⟹ |S(N)| ≤ C' N log² N, sketch with the points to write out.
2. Lemma U* numerically: C ≈ 1.25 at t = 10⁴ (multi-frequency), single frequency to t = 10⁵.
3. Route for U*: volume argument + smoothed analysis. Inputs: (a) E|W|² = E n_z (1 + O((log K/L)²)) for random
   phases, numerically confirmed, provable by Kac–Rice; (b) exponential tail up to x ≍ K, open (moments
   E|W|^{2p}, p ≲ K, or a martingale over the K phases); (c) fragile zeros carry a small share, numerically
   confirmed, open as a theorem (each engineered fragile zero ≈ one condition on the phases).

## Fragile counting: first attempt at a proof (open)

(Superseded by Round 38, rs_stability.md: fragile zeros are merging pairs, small-|f| zeros are not
fragile, and the smoothed alignment W̃ removes the need to count them.)

What the stability step needs at the adversary's point a*: the zeros that a perturbation of size η scatters
carry at most a quarter of |W(a*)| whenever |W(a*)|² ≥ C K n. Sufficient: at most (1/4)√(C K n) ≈ c' K √(log t)
fragile zeros, for every unimodular a. Taking η ≈ 1/(10α) makes "fragile" mean |Z'(γ)| < 0.1 × median, where the
numerics give at most 5–10 such zeros at t = 10⁴ (K = 40).

Two kinds. (i) Two zeros about to merge: harmless for W, because the pair's contribution
e^{iLγ₁} + e^{iLγ₂} = 2e^{iLm} cos(L√(d/c)) (Z ≈ c(τ−m)² − d) is smooth in the phases; W only jumps, by about 2,
when the pair leaves the line. (ii) A zero of f close to the critical line: there |Z'(γ)| = 2|f(γ)||ψ'(γ)| is
small and the pinned zero of Z follows the zero of f. Both are zeros of H = Z + iZ'/θ' close to the real axis.

Attempt: Littlewood's lemma for H in the strip 0 ≤ Im τ ≤ y gives
Σ_{zeros}(y − Im ρ)_+ = (1/2π) ∫_I (log|H(u+iy)| − log|H(u)|) du + boundary terms. If ∫_I log|H(u)| du fell short
of its typical value by at most C K (a Turán–Nazarov type bound for K-term sums), the excess of zeros within
y/2 of the axis would be at most C K/(π y). At the fragility scale y ≈ ε/θ' this is C K θ'/(π ε) ≈ C K log t/ε,
a factor √(log t) more than the stability step can afford. Missing: either a deficit bound of order K/√(log t),
or a way to use that each near-axis zero of H costs one condition on the phases (which the numerics show).
