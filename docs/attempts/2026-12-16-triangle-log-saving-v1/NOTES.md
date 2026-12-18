> **镜野诗缇SiTsk.、小王123 · 研究手稿 v1**　[目录](../../attempts/2026-12-16-triangle-log-saving-v1.md) · [来源与 MIT 许可](../../attribution.d/2026-12-16-triangle-log-saving-v1.md)　文中结论及证明状态为原稿记录，未经本库认证。

# L-goldbach-centered-triangle-log-saving: working notes (2026-12-09)

Target (frozen): with z(n) = Λ(n) − 1, assuming RH,
  S(N) := Σ_{a,b≥1, a+b≤N} z(a) z(b)  satisfies  |S(N)| ≤ C N log² N  for all N ≥ 2.
Source: Goldston–Yang, arXiv 1601.06902 (Theorem 1 = Languasco–Zaccagnini: error O(N log³ N)).
S(N) equals the Fujii error term E_2(N) up to O(N) (the zero sums cancel exactly).

## Numerics (numerics.py, FFT, checked against direct sums)
N ≤ 8.4e6: max|S|/N grows 0.46 → 2.9 (roughly like (log N)^{2/3});
max |S|/(N log² N) falls 0.053 → 0.012. S(N) is uncorrelated with E(N)² (|corr| < 0.06).
So the target is numerically very loose; the difficulty is entirely in the proof.

## Where log³ comes from (read from the paper)
Lemma 1/5: ∫ S_0(α,x)² I(−α,N) dα does not depend on x ≥ N, so average x over [N,2N]
  (this kills the truncation-edge term K(x,h) ~ (ψ(x)−x)², Lemma 6 (6.5): E_N K ≪ hN).
Gallagher (4.3) + Saffari–Vaughan/Selberg J(x,h) ≪ h x log²(2x/h) per scale.
Dyadic shells |α| ~ 2^k/N each give ≪ N k², summed over k ≤ log N: N log³ N.
The paper itself says (6.4) improves under a pair correlation conjecture.

## The natural new method and why it stops short
Aggregate over shells before bounding: Q ≪ N log N + Σ_k (2^k/N) J(2N, N/2^k).
Via the explicit formula, shell k is governed by local zero-pair sums
  Σ_{γ,γ' ∈ [T,2T]} X^{i(γ−γ')} w(γ−γ'),  X ~ N, T ~ 2^k,
i.e. Montgomery's F(β, T) at β = log N / log T averaged over a window of width ~1/log T
(the window comes from averaging t (or x) over a factor-2 range).
Pair correlation (F ≈ 1) gives Σ_k k ≈ log² N. Selberg's bound = allowing a unit-mass spike of F
in every window, giving Σ_k k² ≈ log³ N.
Montgomery (RH): F ≥ 0 and ∫_b^{b+1} F(β,T) dβ ≪ 1 for each T. This does NOT combine across
different heights T: each height block can put its unit mass into its own window.

Resonance model: zeros in a height block snapped to the lattice (2π/log(N/2))Z. Then N^{i(γ+γ')} = 1,
the double zero sum S/N ≈ Σ G(ρ,ρ') N^{ρ+ρ'} with G ≈ c u^{-3/2} e^{-iuH(γ/u)} (u = γ+γ') keeps its
stationary-phase part near γ ≈ γ' and gives S/N ≈ (√(2π)/(12π²)) (log T_max)³ ≈ 0.02 (log T_max)³.
Snapping is invisible to Montgomery's α ≤ 1 theorem only where β0 = log N/log T → ∞ (phase error ~π/β0),
so RH + Montgomery seem to allow S ≈ N (log N/β0)³: o(N log³ N) at best, not N log² N unless resonance is
excluded for all heights with β0 ≤ (log N)^{1/3}. That needs narrow-window control of F(β) for
1 < β ≤ (log N)^{1/3}, a pair-correlation-type statement that is not known.

## Literature check (2026-12-09)
arXiv search "average Goldbach representations Riemann hypothesis": after GY16 the relevant paper is
Goldston–Suriajaya, "On an average Goldbach representation formula of Fujii", Nagoya Math. J. 250 (2023)
511–532, arXiv 2110.14250 (text saved in gs2021.txt). Their state of the art:
- Theorem 4 (RH): ℰ(N) ≪ N log³ N (same as LZ12/GY16).
- Theorem 5(A) (RH + F(x,T) = o(T log² T) for T ≤ x ≤ T^A): ℰ(N) = o(N log³ N).
- Theorem 5(B) (RH + F(x,T) ≪ T log x for T ≤ x ≤ T^{log T}): J(x,h) ≪ h x log x, hence ℰ(N) ≪ N log² N.
  (F(x,T) = Σ x^{i(γ−γ')} w(γ−γ'), Montgomery's function; only F ≤ F(1,T) ≪ T log² T is known for x > T.)
So the target bound is known only under a pair-correlation-type hypothesis; even o(N log³ N) needs one.
This matches the resonance obstruction above. Also: Theorem 7 shows E(N) or E_even(N) is Ω(N log N).
Related: Languasco–Perelli–Zaccagnini [LPZ12, LPZ16, LPZ17] connect pair correlation and primes.

## Round 3 (keep thinking)
- RH proof in the package (Alpöge): prime side is only a one-sided bound R_{q0}(x) ≤ x^{-1/2+ε} for a
  twisted weighted prime sum (New/Reduction/OneSidedBound.lean, Zeros/Criterion.lean); no zero-correlation
  information, and weaker than RH at log precision. Nothing to mine.
- Quantitative Montgomery idea: F(x,T) is a positive-definite function of y = log x with known values on
  |y| ≤ log T (error O(log log T/log T)). Independent snapping of zeros to (2π/L)Z would show up there
  (phase errors ~π/β), which would confine resonance to log T ≲ (log N)^{2/3} and give ~log² N.
  BUT a lattice-valued process with GUE-weighted spacings has pair form factor = Σ_m R̂(α + mβ) by
  Poisson summation; R̂_GUE is supported on |α| ≤ 1, so for β ≥ 2 it equals GUE exactly on [0,1]
  while carrying a full spike at α = β. So blocks with T ≤ N^{1/2} can resonate invisibly to Montgomery's
  theorem (any error term), giving S/N ~ (log N)³ in the model. Conclusion unchanged.
- GRH for other characters does not help: the problematic shells |α| ≤ N^{-1/2} sit on the q = 1 arc.
- What a proof needs, in these terms: for all large N, no lattice-like pair structure at frequency
  log(N/2) among zeros at heights N^{1/B} ≤ T ≤ N^{1/2}, i.e. pair-correlation control for α ∈ [2, B].

## Round 4: positivity and the square-function picture
- Band T at the point x: A_T(x) = Σ_{γ∈[T,2T]} x^{iγ}/γ is the normalized prime excess in intervals of length
  h ≈ x/T around x. Positivity of Λ and Brun–Titchmarsh give |A_T(x)| ≲ √x/T, better than the RH bound
  log T only for T ≳ √x/log T. So positivity excludes resonance only at heights ≳ √N/log N, the same range
  as Montgomery's theorem. Exact form: full alignment of all zeros up to T at x makes the smoothed prime
  density 1 − x^{-1/2}(T/π)log T, negative iff T log T > π√x.
- Γ-ratio phase: G(ρ1,ρ2) = Γ(ρ1)Γ(ρ2)/Γ(ρ1+ρ2+1) ≈ √(2π) u^{-3/2} e^{-3πi/4} e^{-iu h(p)}, u = γ1+γ2,
  p = γ1/u, h = binary entropy (nats). With N^{iu}: phase u(log N − h(p)), stationary at p = 1/2, which is
  the frequency log(N/2). Opposite-sign pairs are exponentially small.
- Hence S(N)/N ≈ Σ_T Q_T(N), Q_T ≈ ∫ ĝ_T(t) A_T(N e^t/2) A_T(N e^{-t}/2) dt (chirp ĝ_T from
  e^{i(γ1−γ2)²/(2u)}); resonant band: Q_T ≈ 0.044 (log T)² per dyadic band. RH bounds every |A_T| by log T
  separately: Σ_T (log T)² = log³. Same mechanism as von Koch: √x log² x = √x Σ_T log T.
- GS Theorem 3 (ψ(N) − N ≪ √(ℰ log N)) is for the ABSOLUTE integral ℰ = ∫|Ψ−I|²|I_N| (their (18)),
  proved by Cauchy–Schwarz on the linear formula (20). So an ℰ-route proof of N log² N would improve von
  Koch to √N log^{3/2} N. For the signed S(N) I found no such implication (bounds on partial sums of the
  coefficients of f² say nothing pointwise about f).

## Round 5: four more tools, same wall
- Landau–Gonek: Σ_{0<γ≤T} x^ρ = −(T/2π)Λ(x) + O(x log 2xT log log 3x) + ... Divided by √x, the zero Weyl sum
  at frequency log x is controlled only for T ≳ √x · log. Again heights ≳ √N only.
- Unit-window bounds on F (Carneiro–Chandee–Chirre–Milinovich 2022 type, ∫_b^{b+1} F ≤ 1 + δ) only change
  the constant. An exactly lattice-valued configuration has β-periodic F, so its window at β has the same
  mass as the window at 0, 1.25 (∫_{-1/2}^{1/2}(T^{-2|α|}log T + |α|), forced by Montgomery on [0,1]); a
  bound with δ < 1/4 for b ≥ 1 would exclude EXACT lattice resonance. But align only a sub-band of
  relative length f inside [T,2T]: window excess ≈ f/4 (F is linear in local pairs), while Q_T ∝ f²
  (quadratic in the aligned Weyl sum). So δ fixed allows f ≈ 4δ and S/N ≈ c(4δ)²(log N)³. Killing log³
  needs δ → 0 for b ≥ 2, i.e. ∫_b^{b+1} F ≤ 1 + o(1): a form of the pair correlation conjecture itself.
  (Exact constants of CCCM not checked; the argument does not depend on them.)
- Mean values: E_N |A_T(N/2)|² ≪ (log² T)/T under RH (F ≪ T log² T). Cauchy–Schwarz on the bilinear Q_T:
  E_N |Q_T| ≲ √T (log² T)/T, summable, so heuristically E_N |S(N)|/N = O(1) under RH: the target holds for
  all N outside a thin set. Large sieve: each band is fully resonant on O(1) windows of relative width 1/T
  per dyadic range of N. Not rigorous (needs Fujii's double sum with error control; cross-band terms carry
  Landau resonances at ratios γ1/γ2 near prime powers). The circle-method route to the same needs the 4th
  moment of Z, i.e. 4-point zero counts; the trivial count #{|γ1+γ2−γ3−γ4| ≤ 1} ≪ T³ log⁴ T loses a factor T.
- Size bookkeeping: one fully resonant band at T ≈ √N gives ≈ 0.011 N log² N, inside the target. The target
  fails only if unboundedly many bands (≳ 90 C) resonate at the same N. A proof must show: at every N, the
  number of near-resonant bands at frequency log(N/2) among heights ≤ √N is O(1).
- Prime side cannot see it: resonance shifts counts in intervals of length h = x/T ≥ √x by ≈ √x log T,
  far below h/log x and below sieve precision (constants). S(N) is a second-order term after N² main
  terms cancel, so relative precision N^{-1} log² N in averaged Goldbach is required.
- Beurling literature (web, 2026-12-09): Broucke–Debruyne–Vindas, Adv. Math. 2020 (arXiv 2004.11501):
  RH system with π(x) = Li(x) + O(√x) and oscillating integers; Broucke–Vindas (arXiv 2102.08478):
  random approximation, primes even O(1)-regular; Diamond–Montgomery–Vorhauer 2006: de la Vallée Poussin
  optimal. No result found that von Koch's √x log² x is attained by an RH Beurling system.
  Barrier sketch (not pursued): continuous system dΠ = (1 − Σ_ρ x^{ρ−1}) dx/log x on [x0,∞) plus a
  positive patch on [1,x0]; ζ_P = Π(s−ρ)/(s−1)·exp(entire), RH holds; lattice zeros up to T_max with
  T_max log T_max ≤ π√(2N) keep dΠ ≥ 0 on [~T log T, ∞) and give S_P(N) ≈ 0.02 N (log T_max)³;
  discretizing (Broucke–Vindas) would give "RH alone cannot give the log saving" rigorously.

## Round 6: new-angle attempts, then a fake prime world (model_world.py)
Attempts (none closes the gap):
- Echo: exact alignment at L = log(N/2) makes the low-band prime error quasi-periodic in y = log x:
  E_low(y+L) = 2Re[e^{2πic} H(y)] (H = analytic signal). Primes near (N/2)u would echo the small-prime
  staircase near u (bias ∝ Λ(u)/√u at u = 2,3,4,5,7,...): relative size ~1/log N in windows of length
  ~√N log N, far below RH precision. No contradiction.
- Riemann–Siegel: Z(t) = 2|D(t)| cos(θ(t) + arg D(t)), D of length √(t/2π). Aligned zeros need
  (arg D)' = L/(2k) − θ' with integer local gaps k. Band limits do not stop high-frequency alignment of
  zeros (cos ωt has periodic zeros). Contour version: W_T(L) = sum over M-smooth m ≈ e^L of the
  coefficients of log D (fake primes) + zeros of D near the line. No gain.
- Location of the excess: worst-case density in β is ∝ β^{-4}; 70% from β ∈ [2,3] (heights N^{1/3}..N^{1/2}),
  just below the Landau–Gonek edge. Control up to any fixed β ≤ B leaves (log N)³/B³. Linear control just
  above β = 2 already means pointwise prime counts in intervals ~√x to precision o(√x log x).
- Discreteness: beyond α = 1 the input is averaged twin-prime correlations up to h ~ N/T
  (Goldston–Montgomery), known only at RH precision.

Fake prime world: continuous Beurling system with zeros 1/2 ± iγ_j, γ_j = (2π/L)(k_j + c), k_j from
Wigner-surmise (GUE) gaps at the Riemann–von Mangoldt density snapped to the lattice, M = 0.45√(N/2)
zeros. dψ = (1 − Σ_ρ x^{ρ−1})dx on [1.5,∞), no primes below 1.5, positive patch ν = max(0,−density) on
[1.5, x0]. ζ_P = C Π(s−ρ)/(s−1) · exp(entire): RH holds, prime and integer measures are positive.
Exact: S_P(N) = Σ_{ρ1,ρ2} Γ(ρ1)Γ(ρ2)/Γ(ρ1+ρ2+1) N^{ρ1+ρ2} (+ patch effect, bounded below).
Phase scan, N = 1e7: S/N ∝ sin(4πc), max 8.59 at c = 1/8, ≈ 0 at c = 0 and 1/4 (as predicted).
c = 1/8, seed 1 ("unsnapped" = same gaps, no lattice):

| N | M | T_max | x0 | S/N | S/N unsnapped | S/(N log²N) | patch: abs dS/N ≤ |
|---|---|---|---|---|---|---|---|
| 1e5 | 100 | 229 | 1.5e3 | 2.58 | 0.15 | 0.0195 | 0.34 |
| 1e6 | 318 | 566 | 5.2e3 | 4.91 | −0.01 | 0.0257 | 0.29 |
| 1e7 | 1006 | 1427 | 2.1e4 | 8.59 | −0.04 | 0.0331 | 0.34 |
| 1e8 | 3181 | 3698 | 7.1e4 | 13.88 | 0.10 | 0.0409 | 0.34 |
| 1e9 | 10062 | 9900 | 2.6e5 | 21.36 | −0.13 | 0.0497 | 0.34 |
| 1e10 | 31819 | 27046 | 1.4e6 | 31.33 | 0.13 | 0.0591 | (not run) |

Zeros per unit window ≤ 0.56 log t for all N. Per dyadic band ≈ 0.06–0.075 (log T)² (the constant 0.044
above was low by ~1.5×). Real primes for comparison: max |S|/N ≈ 2.9 for N ≤ 8.4e6, S/(N log²N) falling.
Conclusion: RH + positive prime and integer measures + zero density ≤ A log t do NOT give
|S(N)| ≤ C(A) N log² N; in these systems S/(N log²N) grows ∝ log N. A proof must use more of the real
primes. Not found in the literature I checked. Limitations: finitely many zeros (none above ~√N/3),
continuous prime measure, so Montgomery's α ≤ 1 theorem is not modelled.
Next level (not done): discrete version via Broucke–Vindas random approximation, which should also carry
the diagonal Σ Λ² and hence Montgomery's theorem; rigorous asymptotic S_P(N)/N ≍ (log N)³.

## Round 7: discrete fake prime world (discrete_world.py, rs_zeros.py)
Construction for each N:
1. Zeros, "lattice GUE": sites (2π/L)(Z + 1/8), L = log(N/2), occupied by a determinantal process with
   the unfolded discrete sine kernel (blocks of 1000 sites, exact sequential DPP sampler), density =
   Riemann–von Mangoldt, M = 0.45√(N/2) zeros. Lattice-valued, so (N/2)^{iγ} = e^{iπ/4} for all γ.
2. Guide: dψ_c = dx on [1.5, x0] (uniform patch; x0 = 1.05 × last point where 2x^{-1/2}|Σ x^{iγ}| > 1),
   dψ_c = (1 − 2x^{-1/2} Σ cos(γ log x)) dx beyond (checked ≥ 0.05). ζ_c = C Π(s−ρ)/(s−1) exp(entire).
3. Beurling primes: stratified sampling of the prime-power measure Π_c (one prime per cell of Π-mass 1,
   placed in the middle half; prime powers fed back by a fixed-point loop). |Π_P − Π_c| ≤ 1.46, so
   log ζ_P − log ζ_c = s ∫ x^{-s-1}(Π_P − Π_c) dx is analytic in Re s > 0: in Re s > 0 the zeros of ζ_P
   are exactly the chosen ones, all on Re s = 1/2 (RH). ψ_P = ψ_c + O(log x).
4. S_P(N) = Σ_{a+b≤N} w_a w_b − 2 Σ w_a (N−a) + N²/2 over prime powers a, w = log p.

Montgomery check (zeros of the N = 1e8 world, T = 3698, β = log(N/2)/log T = 2.158; F normalized by
(T/2π) log T; real zeros by Riemann–Siegel, 10142 up to 10^4 = N(10^4)):

| α | 0.25 | 0.50 | 0.75 | 1.00 | 1.90 | 2.15 |
|---|---|---|---|---|---|---|
| real zeros | 0.273 | 0.469 | 0.670 | 0.683 | 0.645 | 0.670 |
| lattice GUE | 0.301 | 0.473 | 0.664 | 0.635 | 0.299 | 3.264 |
| renewal + snap (Round 6) | 0.296 | 0.504 | 0.593 | 0.656 | 0.295 | 3.358 |

On [0,1] the lattice-GUE zeros track the real zeros (mostly within 0.03, at most 0.05). The alias dip
and the resonance spike at α = β lie outside Montgomery's range.

Results (seed 1; seed 2 in brackets):

| N | M | T_max | primes | S_cont/N | S_disc/N | S_disc/(N log²N) | same world at 0.77N, 1.21N | real S/N |
|---|---|---|---|---|---|---|---|---|
| 1e6 | 318 | 571 | 100016 | 4.71 | 4.72 | 0.0247 | −0.29, 0.00 | 0.09 |
| 1e7 | 1006 | 1423 | 849154 | 8.39 | 8.38 [8.39] | 0.0323 [0.0323] | −0.31, 0.06 | 0.52 |
| 1e8 | 3181 | 3713 | 7378084 | 13.73 | 13.73 [13.68] | 0.0405 [0.0403] | 0.42, −0.10 | |

Continuous model continues 0.0497 (1e9), 0.0591 (1e10). The 1e9 discrete run needs ~5 GB (4.2 free).
RH-consequence checks in every run: max |ψ_P(x) − x|/(√x log² x) = 0.027 on x ≥ 73.2 (Schoenfeld's RH
constant 1/(8π) = 0.0398); H(N)/N² ≈ 0.03 (Cramér); J(N,h)/(hN log²(2N/h)) ≈ 0.04 at h = √N and
0.09–0.15 at h = N^{3/4} (Saffari–Vaughan); consecutive primes ≥ 0.3 log p apart.
Conclusion: RH (all zeros in Re s > 0 on the line), zero density, Montgomery's α ≤ 1 pair correlation at
real-zero accuracy, discrete well-spaced primes, the explicit formula for x ≥ x0 with O(log x) error,
von Koch with Schoenfeld's constant, Cramér and Saffari–Vaughan together do NOT give
|S(N)| ≤ C N log² N with a uniform C: in these worlds S/(N log²N) grows ∝ log N.
Not modelled, so a proof must use at least one of: (1) the global analytic structure of ζ (functional
equation, finite order, zeros at all heights; here ζ_P has zeros only up to ~√N/3 and a factor exp(A(s))
that is wild near Re s = 0); (2) the arithmetic of ℤ (primes are integers, primes in progressions,
additive structure / circle method at q > 1). Each N uses its own world (finitely many zeros), so the
statement is about uniform constants.

## Round 8: attacking the two loopholes the fake worlds leave open
Literature and tools (web + repo, 2026-12-09):
- Banks, arXiv 2502.20569 v2 (Jul 2026): under RH, pair correlation of sums γ1+γ2 (Montgomery's method,
  4-point): G_2(α,T) = {log T/T^{2α} + 4α³/(3T^α)}{1 + O(1/log log T)} for 0 ≤ α ≤ 2/3 − 2 log log T/log T;
  sums behave like Poisson. Relevant to mean values of S over N (almost-all-N), not to α = β ≥ 2.
- Rudnick, arXiv 2605.22059 (May 2026): for degree d > 1 automorphic L-functions the early-time GUE form
  factor follows from RH; degree 1 (ζ) not covered.
- Alpöge RH/GRH proof (announced 2026-11-20, Lean, ~17M lines): repo copy exports RH/GRH only; grep for
  pair correlation / short intervals / variance / simple zeros finds nothing usable.
Entrance 1, additive structure + GRH (GRH is available as a theorem in the package):
- Circle method: arcs a/q with q ≥ 2 have |K_N(−a/q)| ≤ q, so they contribute O(N); the whole problem
  sits on the q = 1 arc, i.e. on ζ's zeros only.
- GRH reaches ζ's zero statistics only through averaged identities (Parseval over arcs, Montgomery–Hooley
  variance). They give lower or averaged bounds (GGOS: F(α) ≥ 3/2 − α on [1, 3/2]); a narrow spike at
  α = β ≥ 2 is untouched. Extracting narrow-window upper bounds from GRH would also give new short-interval
  prime results under GRH, which nobody has. Closed.
Entrance 2, one global ζ (zeros at all heights, consistency across N):
- Resonance at N (lattice 2π/log(N/2)) also resonates at N' with N'/2 = (N/2)^k, phase c → kc. Landau–Gonek
  at intermediate frequencies (e.g. L/2) only forces parity-type balance of lattice indices, which a
  GUE-like occupation satisfies (checked numerically in spirit: structure factor at θ = 1/2 is 1).
- A single Beurling world can carry a whole tower of resonances: N_{k+1}/2 = (N_k/2)^3, c_1 = 1/8, so the
  phases cycle 1/8, 3/8 (|sin 4πc| = 1) and the lattices nest ((2π/L_k)(Z+1/8) ⊂ (2π/L_{k+1})(Z+3/8)).
  Use guide k on [X_{k−1}, X_k] with X_k ≈ 8√N_{k+1} (≫ N_k): changes on compact sets add no zeros, each
  patch changes S(N_{k+1}) by O(N_{k+1}). Then |S(N_k)|/(N_k log² N_k) → ∞ in ONE world with RH
  (zero-free Re s > 1/2), discrete primes and the prime-side RH estimates. Sketch only (N_2 would be
  ~2.5e11 already for N_1 = 1e4, too big to run). So "uniform constants" was not the escape either.
Net: a proof must establish something about primes near N/2 in intervals of length N^{1/2}..N^{1−ε}
that is stronger than what RH gives and is currently unknown (narrow-window pair correlation at
α ∈ [2, B], or equivalently an averaged Hardy–Littlewood statement at RH-beating precision).
Realistic remaining output on this task: the almost-all-N theorem, where Banks' 4-point result might be
an input (needs a weighted version with the chirp; the Fresnel factorization makes the weights split).

## Round 9: an almost-all-N theorem (own argument, no outside input)
Theorem A (RH; blueprint B8, a sketch). For X ≥ 3:  (1/log X) ∫_X^{X²} (S(N)/N)² dN/N  ≪  (log X)⁴.
Corollary: for K ≥ 1, {N : |S(N)| > K N log² N} has upper logarithmic density ≪ 1/K². So the target bound
holds for all N outside sets of arbitrarily small log-density; exceptions can only be sparse (as in the
fake worlds, where resonances occupy log-measure ~1/T_max).
Short windows: (1/X) ∫_X^{2X} (S(N)/N)² dN ≪ (log X)⁵, i.e. S(N) ≪ N (log N)^{5/2} f(N) for almost all N
(natural density), any f → ∞.
Proof sketch:
1. S(N) = ∫∫_{x+y≤N, x,y>0} (dψ − dx)(dψ − dy) + O(N).
2. Smooth the zeros: w(γ) = e^{−|γ|/U}, U = X⁴ ≥ N². R_U(y) := −Σ_ρ w(γ) y^ρ/ρ (+ constant/trivial
   terms) = ∫ P_U(v) e^{−v/2} R(y e^v) dv, P_U the Cauchy kernel of width 1/U in v = log-scale.
   Then ∫∫_{x+y≤N} dR_U dR_U = ∫∫ P_U(v)P_U(v') e^{−(v+v')/2} S_{v,v'}(N), S_{v,v'} = the same sum over the
   slanted triangle X e^{−v} + Y e^{−v'} ≤ N. For |v|,|v'| ≤ 1/N only prime-power pairs ON the line
   a + b = N change (half weight); Cauchy tails cost ≪ N log³N · N/U. Hence
   ∫∫ dR_U dR_U = S(N) − ½ (z*z)(N) + O(N), and (z*z)(N) ≪ N log log N (upper-bound sieve).
3. Zero side: ∫∫_{x,y≥2, x+y≤N} dR_U dR_U = Σ_{ρ,ρ'} w(γ)w(γ') G(ρ,ρ') N^{ρ+ρ'} + O(√N log⁴ U),
   G = Γ(ρ)Γ(ρ')/Γ(ρ+ρ'+1), absolutely convergent. Same-sign pairs: |G| = √(2π) u^{−3/2}(1+o(1)), exactly
   from |Γ(½+iγ)|² = π/cosh πγ and |Γ(1+iu)|² = πu/sinh πu (u = γ+γ'); opposite-sign pairs ≪ e^{−14π};
   w(γ)w(γ') = e^{−u/U}. So S(N)/N = 2Re Σ_p c_p N^{i u_p} + O(log log N), |c_p| ≤ C u_p^{−3/2} e^{−u_p/U}.
4. Mean square over y = log N ∈ [log X, 2 log X], smooth weight of width H = log X:
   ≤ C Σ_{p,p'} |c_p||c_{p'}| (1 + H|u_p − u_{p'}|)^{−3} ≤ C Σ_{V dyadic} V^{−3} e^{−V/U} E(V, 1/H),
   E(V,δ) := #{γ1..γ4 ∈ (0,3V] : γ1+γ2 ∈ [V,2V], |γ1+γ2−γ3−γ4| ≤ δ}.
5. Fejér majorant: E(V,δ) ≤ (δ/c) ∫_{|t|≤1/δ} |W_{3V}(t)|⁴ dt, W_V(t) = Σ_{0<γ≤V} e^{iγt}.
   ∫|W|⁴ ≤ N(3V)² ∫|W|². Montgomery (RH): F ≥ 0, ∫_b^{b+1} F ≪ 1, and F(α) = (2π/(V log V))
   ∫ e^{−2|s|} |W_V(α log V + s)|² ds, so ∫_{|t|≤M} |W_V|² ≪ V log²V · max(1, M/log V).
   Hence E(V, 1/log X) ≪ V³ log⁴V · max(1/log X, 1/log V).
6. Σ_{V≤X} log³V + Σ_{X<V≲U log U} log⁴V/log X ≪ log⁴X. With H = log 2 instead: E(V,1) ≪ V³log⁴V, total log⁵X.
Consistency: Theorem A also holds in the fake worlds (it is an average), so no clash with Rounds 6–8.
Real data (S.npy): log-average of (S/N)² over N ∈ [X, X²] = 0.45, 0.55, 0.56 for X = 100, 1000, 3162;
plain mean over [X, 2X] = 0.56, 0.58, 0.58 for X = 1e5, 1e6, 5e6. The truth looks like E(S/N)² = O(1)
(variance ≈ 0.57). The log⁴ comes from using |c_p| only; the stationary-phase cancellation (Fresnel
factorization) is not used. Not checked against the literature for novelty.
To write out fully: Cauchy-tail estimate in step 2 (slanted triangles for |v| > 1/N), the constant and
trivial-zero terms of R_U, and the cross terms between dyadic ranges in step 4.

## Round 10: full version via the one structure the fake worlds lack
The fake worlds have RH, Euler product, discrete positive primes, Montgomery statistics. What they lack is
that the integers are 1, 2, 3, … (Poisson summation ⇒ functional equation ⇒ Riemann–Siegel).
Riemann–Siegel route:
- Zeros in [T,2T] are the zeros of Z(t) = 2|D_M(t)| cos Φ(t) + O(t^{-1/4}), Φ = θ + arg D_M,
  D_M(t) = Σ_{n≤M} n^{-1/2-it}, M = ⌊√(t/2π)⌋. Level-crossing Poisson formula (Φ monotone):
  Σ_{γ∈[T,2T]} e^{iLγ} = (1/π) Σ_m (−1)^m ∫_T^{2T} e^{i(Lt + 2mΦ(t))} Φ'(t) dt.
- θ alone (zeros at Gram points): the m = −j term is stationary at 2jθ'(t) = L, i.e. t = 2π (N/2)^{1/j},
  a chirp of width √(t/j): contribution ≈ √T log T ("Gram resonance"), far below the T log T needed.
- Full resonance needs (arg D_M)' ≈ L/(2k(t)) − θ'(t) piecewise, with integer local gaps k(t) that vary like
  GUE gaps. Since N(T) = θ(T)/π + 1 + S(T), S = O(log T/log log T), arg D_M has no net drift; the required
  structure is a statement about where the zeros of the partial sums D_M(s) sit within ~1/log N of the
  critical line at heights ≤ √N. Nothing known controls that, and by Landau–Gonek it is the same as the prime
  excess near N/2 at scale N/T. Expanding e^{2imΦ} with |m| ≈ β gives stationary "small integers"
  m' ≈ (t/2π)^{|m|}/(N/2) ∈ [1, 2^β], but the factor |D_M|^{-2|m|} makes it non-polynomial; no usable formula.
- So the functional equation adds nothing beyond the explicit formula for this question.
Real zeros (zeros_rs_10000.npy), max over L ∈ [2 log 2T, 23] (N/2 up to e^23 ≈ 1e10) of |Σ_{band} e^{iLγ}|/count:
  [625,1250) 0.115, [1250,2500) 0.089, [2500,5000) 0.061, [5000,10000) 0.041; random-phase expectation
  √(log K/count) = 0.132, 0.090, 0.062, 0.042. Real zeros are random-like here; resonance needs ~1.
What a proof needs, in prime terms: beyond-RH control (by a log factor) of primes in intervals of length
N^{1/2}..N^{2/3} near N/2, in a square-function sense over scales. Same kind of gap as Legendre's conjecture:
RH gives a prime in [x, x + c√x log x], Legendre needs [x, x + 2√x]; a log at the √x scale.
Verdict for the full version: not provable with known mathematics; no route found in 10 rounds.

## Round 11: a genuinely different tool, the 2026 RH proof (Alpöge with Claude; repo grh_show_term)
What it is (GUIDE.md, New/Reduction/MainInequality.lean, OneSidedBound.lean, Zeros/Criterion.lean):
- Not zeros, not explicit formula. A "sums over primes by size against divisibility" argument, in the
  family of Gelfond–Schnirelman (Pritsker 2005), Stepanov–Bombieri (RH for curves), Granville–Stark.
  Auxiliary objects: chains of theta lifts between definite hermitian spaces over a CM field
  E = Q(√−d)(ζ_{q1}); jets (Taylor coefficients) of theta functions are divisible by primes ("derivatives
  that count primes"); size bounds (archimedean) + divisibility (p-adic gains) + a lower bound for a
  determinant (norms of theta lifts, Siegel–Weil/Rallis, Hecke L-values, congruences via Galois
  representations, Selmer groups, p-adic Hodge theory) + the product formula.
- Output: R_{q0}(x) ≤ φ(q0)(log b)^6/m + |R_{q0}(x1)| + log b·|R_1(x1)|, m ∈ [√x, 2√x], where
  R_q(x) = Σ_{n≤x, n≡1 (q)} Λ(n)(1 − χ_K(n))(1/n − 1/x) − log x/φ(q) − c_q (nonnegative weights).
  With log b ≈ x^ε: R ≤ x^{−1/2+6ε}; then Landau's lemma (one-sided bound for nonnegative coefficients)
  gives no zeros in Re s > 1/2. All Lib.* / New.* are importable on the platform (AGENTS.md).
Why it cannot reach the triangle problem:
- It bounds ONE long, smooth (Riesz-mean) prime sum from ONE side, at RH strength. Even optimized
  (bootstrapping with GRH at x1 = x^{10^6}, log b ≈ (log x)^{36}) it gives R ≪ x^{−1/2}(log x)^C, which GRH
  already gives for this smooth sum. Like Stepanov for curves: it yields RH, not the distribution of the
  zeros (Katz–Sarnak needs monodromy in families). The resonance is invisible to it.
- What would be needed from such a method: two-sided, log-precise bounds for ψ(x+h) − ψ(x) − h at every
  x for h ∈ [√x, x^{2/3}] (an excess-type coherence makes S ≪ −N log³N, a deficit-type makes S ≫ +N log³N,
  so one side is not enough). Gelfond–Schnirelman-type objects localized to short intervals pick up
  the small primes through lcm(x..x+h) at order h, the same size as the count itself.
- A research direction, not a session task: a localized size-vs-divisibility argument for short-interval
  prime sums at log precision. Nothing in the repo or literature found suggests how.

## Round 12: the platform hint tested on real zeros (band_test.py)
- Literature: Ford–Soundararajan–Zaharescu (Math. Ann.; arXiv 0805.2745), Ford–Zaharescu (math/0405459),
  Ford–Meng–Zaharescu (1511.06814): {αγ} mod 1 for FIXED α; secondary terms at α = a log p/(2πq); the
  unconditional error grows like αT. Nothing uniform for α ~ log T, which is what band non-resonance needs.
- Real zeros (Riemann–Siegel, up to 2500 / 6000), 400 N log-uniform in [1e6, 1e7]: per-band contributions
  to S/N (bands m = 3..11, (γ+γ')/2 ∈ [2^m, 2^{m+1})) have rms 0.023 0.088 0.109 0.108 0.109 0.085 0.072
  0.060 0.012; adjacent-band correlations within ±0.06, all off-diagonal mean −0.004 (range −0.13..+0.07);
  mean (Σ bands)² / Σ mean(band²) = 0.963. Bands are independent: the hint "cancellation between dyadic
  bands before absolute values" has no empirical basis, so it cannot be the mechanism of a proof.
- The low-zero double sum explains little of the real S/N (rms 0.16–0.17 vs 0.69; corr ≈ −0.1 to −0.2):
  real S/N is dominated by arithmetic O(1) terms (parity of a+b, singular-series average), which are
  O(N) in S and harmless for the target. Zeros contribute small, independent band pieces (~0.1 rms each,
  vs the resonance level ≈ 0.07 (log T)² ≈ 2–5 for these bands).

## Round 13: the integer-lattice route, z = μ * (log − τ) (mobius_split.py)
- Λ = μ * log and 1 = μ * τ give z = μ * f, f(m) = log m − τ(m); Σ_{m≤x} f = −2γx + O(x^{1/3})
  (divisor problem). Checked numerically (max error 4e-15). F(s) = Σ f(m)m^{−s} = −ζ'(s) − ζ(s)² is entire
  except a simple pole at 1 (residue −2γ). So S(N) = Σ_d μ(d) Σ_{a'≤N/d} f(a') R(N − d a') exactly, and
  two-sided: Σ_{d,e} μ(d)μ(e) Σ_{da'+eb'≤N} f(a')f(b') (lattice points in triangles, Dedekind-sum type
  corrections). Integer spacing enters only through these lattice sums.
- Zeros: Z = −ζ'/ζ − ζ = F/ζ, residue at ρ is F(ρ)/ζ'(ρ) = −1. The random-looking phases 1/ζ'(ρ) carried by
  μ are cancelled exactly by F(ρ) = −ζ'(ρ) from the lattice side, so the zero structure (the smooth weights
  G(ρ,ρ') and the resonance) is identical. Nothing is gained; it is only redistributed.
- Numerics: dyadic d-pieces are each O(N) at N = 1e6 but the small-d pieces grow like √N:
  d=1 piece/N = 4.91, 3.33, 3.36, 8.17, −0.06, 16.56 at N = 1e4, 3e4, 1e5, 3e5, 1e6, 2e6 (√N/100 = 1..14),
  cancelling against d = 2, 3 down to S/N = O(1). These are the one-zero terms ∫R ~ N^{3/2}·Σρ N^{iγ}/(ρ(ρ+1))
  times Σ_{d∈range} μ(d)/d. The decomposition replaces an O(N) quantity by N^{3/2} pieces that cancel; the
  resonance sits in the remainder, i.e. in Möbius cancellation along lattice structures at log precision.
- Context: modern Möbius results of this shape are averaged (Matomäki–Radziwiłł: almost all short
  intervals; Tao: logarithmically averaged two-point Chowla). Pointwise versions are open, mirroring
  Theorem A (averaged; a sketch, blueprint B8) versus the full version (pointwise).
- This was the last structural route on the list. Status: no viable path to the full version.

## Round 14: "dimension" viewpoints (user's suggestion)
1. Phase torus. For a band with K zeros, (γ_j L mod 2π)_j is a point on a K-dimensional torus moving
   linearly with L; resonance = it passes near the diagonal point. For speeds with no near-integer
   relations, getting within ε of a given point needs L ~ ε^{−K}, while here L ≈ 2..B log T and
   K ≈ T log T: resonance needs K − 1 approximate integer relations among the zeros (zeros near a lattice).
   Real zeros, best alignment max_L |W|/K over L ∈ [2 log 2T, 23]: bands [100,200) .. [800,1600):
   0.321, 0.261, 0.157, 0.111; random speeds with the same count: 0.380, 0.240, 0.166, 0.121 (≈ 1/√K).
   So the statement is "true for dimensional reasons"; a proof needs a quantitative linear-independence
   statement for zeros (no near-integer relations at scale 1/L), which is open even qualitatively (LI).
2. Lifting dimension (as in Alpöge's proof, ranks ~ x^5). There, high dimension spreads the errors of a
   ONE-sided LINEAR inequality (covolume vs index, per dimension). Resonance is a joint event at one point.
   A determinant that sees it: Gram([v, 1]) with v = (e^{iγ_j y0})_j has det = K² − |W(y0)|², small iff the
   band resonates; a lower bound for it IS the single-band non-resonance statement. Band functions are
   orthogonal (disjoint spectra) whether or not their peaks coincide, so a Gram determinant across bands
   does not see simultaneous peaks. An Alpöge-type proof would need algebraic objects whose divisibility
   counts primes in (N/2, N/2 + h] for many h at once; factorial ratios do this but mix in all primes ≤ h at
   order h (Legendre's formula), the same size as the count. No construction known.

## Round 15: algebraic geometry, transfer principles, multidimensional sieves (user's question)
- Algebraic geometry. (a) In function fields the phenomenon is absent. Over F_q[T] the norm is
  ultrametric: |a+b| ≤ max(|a|,|b|), so the "triangle" {|a+b| ≤ q^n, |a|,|b| ≤ q^n} is the full square and the
  analogue of S is (Σ z)²; moreover Σ_{d|n} d π_q(d) = q^n exactly, so Σ_{deg ≤ n} (Λ − 1) = 0 and the analogue
  of S vanishes. For a curve of genus g there are 2g zeros, errors ≪ g² q^n, no growing log. The difficulty
  is archimedean: infinitely many zeros, growing in number, meeting the ordering of Z (Γ-ratio phases,
  stationary point a ≈ b ≈ N/2). (b) Where algebraic geometry gives zero STATISTICS (Katz–Sarnak; Keating–
  Rudnick for primes in short intervals in F_q[T] as q → ∞, arXiv 1204.0708) it is monodromy in families
  with q → ∞; a single ζ over Q has no family. (c) Over Q, algebraic geometry already enters through
  Alpöge's proof (étale cohomology, p-adic Hodge theory, Galois representations): it yields RH, not statistics
  (Round 11).
- Transfer principles. Green–Tao transference gives counts of linear patterns in primes with o(1) relative
  error; the target needs relative error log²N/N in a sum of size N², i.e. second-order terms. Model-theoretic
  transfer (Ax–Kochen–Ershov) concerns first-order statements over valued fields, not archimedean error terms.
- Multidimensional sieves (GPY, Maynard–Tao, Selberg). They give positivity / constant-factor bounds and meet
  the parity barrier. The resonance changes prime counts in intervals of length ≥ 3√N by at most ~8% (top
  band, positivity-limited) to a few tens of percent; Brun–Titchmarsh allows +100% and sieves give no lower
  bound at that length. Precision is off by far more than a log.
- Net: none of the three reaches the gap; the first even shows the gap has no function-field counterpart.

## Round 16: the barrier as a theorem (barrier_theorem.md, full_lattice_check.py)
RH is now a theorem (Alpöge with Claude, 2026-11-20; Lean FRO + Mathlib certified 11-21; peer review
pending), so the task is unconditional; its difficulty is unchanged.
Theorem B (rigorous, standard lemmas only: Titchmarsh 4.2, 4.6, 4.8, Stirling): for N ≥ N₀ there is a
continuous Beurling system with ζ_N = C e^{H}(s−1)^{−1}∏(s−ρ), all ρ on Re s = 1/2, ≤ 2 log(|t|+2) zeros per
unit window, exact explicit formula for x ≥ (log N)², positive prime measure, and
S_N(N) = N (log N)³/(8π) (1 + O(log log N/log N)).
Construction: ALL lattice points γ_k = (2π/L)(k + 1/8) in [N^{1/4}, T_b], M = ⌊√(N/2)/(2√e)⌋ of them.
The full lattice makes Σ x^{iγ_k} a Dirichlet kernel, so positivity is exact (worst value 1/√e).
Check: S/N vs (L²/2π) log(T_b/T_a) = 104.87/107.62, 161.18/163.59, 235.95/238.10 at N = 1e8, 1e9, 1e10.
Not covered: discrete primes (sketch: +O(N log N)), RvM density and Montgomery statistics (DPP version,
numerical only), integer arithmetic.

## Round 17 (2026-12-09, user picked "the problem is all in the hard edge"): edge_layers.md, layers.py
- Exact: S(N) = C(N) − C(N−1), C(n) = Σ_b E(b)E(n−b). Under RH |C(n)| ≤ A n² (Cramér + Cauchy–Schwarz),
  so a fixed soft edge gives O(N) and window averages of length ≥ N/log²N give O(N log² N). Rigorous.
- Hard edge = a_H + Σ dyadic layers Λ_h (Goldbach counts in triangle windows below N). Per layer RH gives
  N log²(N/h) (Fejér kernel + Gallagher + Saffari–Vaughan); the sum over ~log N layers is the known log³.
- RH + (V) [∫_X^{2X}(ψ(x+H)−ψ(x)−H)² ≪ HX log X, all H] ⇒ the task (Proposition 3). (V) is pair
  correlation at α ≥ 2 in prime form (Goldston–Montgomery; Goldston–Suriajaya's hypothesis). Pointwise-in-N
  is not the obstacle (Parseval); sign cancellation between layers alone cannot work (random signs give
  log^{5/2}). So this route ends at route 1 below.
- Numbers at N = 10^7: real layers (h ≥ 256) RMS 0.035–0.085 N, mean 0, only neighbours correlate;
  fake layers h = 2048..16384 are 0.33, 1.10, 2.51, 1.76 N, all positive, 15–30 × the real RMS.

## Round 18 (2026-12-09, idea 2: the functional equation): fe_route.md, fe_check.py
- Exact: e^{iLγ_k} = (−1)^m e^{−2πimS(γ_k)} e^{iΦ(γ_k)}, Φ' = L − m log(t/2π). The FE's own (Gram)
  alignment sits at t_m = 2π(N/2)^{1/m} with strength c_m = |mean e^{2πimS}| ≈ (log t)^{−m²}. Seen in real
  zeros: excess |A|² ≈ 0.02 at t_1 = πN, matching c_1²; c_2, c_3 at noise level by t ~ 10³.
- Riemann–Siegel bandwidth does not forbid alignment: a Kadets-1/4 snap of sin(Ωt)'s zeros to the
  lattice gives a real exponential-type-Ω function with all zeros on the lattice. Sampling constraint
  (mean Z'² over zeros ≤ (1/f) × continuous mean, 1/f ≥ 2) holds for real zeros with ratio ≈ 1.2.
- Hamburger rigidity = integer structure = route 2. Dangerous alignment = S locked mod 1/m in one window
  per N, invisible to all known (averaged) results on S. Idea 2 ends at route 2.

## Round 19 (2026-12-09, idea 3: Alpöge's method): alpoge_route.md, alpoge_check.py
- The method's prime output is R_{q₀}(x) ≤ φ(q₀) log⁶b/m + (terms at x₁ ≥ x^{10⁶}), R = Σ λ(n)(1/n − 1/x)
  − main terms, b ≥ x^{10¹²}. It is RH-level (any RH system has |R| ≪ x^{−1/2}), one-sided, a long
  average, and loses ≥ 10^{72} log⁶x. Measured: √x|R(x) − R(N)| ≤ 0.024 (real), 0.148 (fake, N = 10^7);
  the resonance moves it by a few hundredths. Not usable without four upgrades (two-sided, short
  interval, log-precise, beyond RH).
- All three "new math" ideas of 2026-12-09 end at known walls: edge layers → (V) = pair correlation at
  α ≥ 2 (route 1); functional equation → integer structure (route 2); Alpöge → RH-level only.

## Consolidated summary of all rounds (Chinese): SUMMARY.md

## Review of another model's run ([path omitted]), 2026-12-09
- Correct and adopted: the "random level" must be N(T)/T ≈ log(T/2πe)/2π, not (log T)/2π. With it the real
  zeros are AT the random level (F ≈ 1.00–1.03 for α ∈ [1,3]); "below random" in Rounds 21–22 was wrong.
  Fixed in almost_all.md §4, conditional_theorem.md §8, SUMMARY.md.
- Correct (accounting): in the layer method's RH budget Σ N j², the layers with α ∈ [1,2] (h ≤ √N) carry
  7/8 of the log³ and α ≥ 2 carries 1/8; Montgomery's α ≤ 1 covers only h ≤ 2. The fixed-A "mass theorem"
  ≪ N L³/A³ + N L² is the statement of conditional_theorem.md §9 with octave corrections; their explicit
  coefficient (N/log 2)[…] is not justified (per-layer bounds carry ≪ constants).
- Caveat on "主战场": 7/8 is where the upper-bound budget sits; the barrier world only realizes resonance at
  α ≥ 2. Both ranges need beyond-RH input; neither is known. [Round 24: withdrawn in part — worlds with many
  alignment points resonate at α down to 1.62 at N = 10⁷ (heuristically to α → 1), so the 7/8 part is not
  protected by positivity either.]
- 09_counterexample: (a) not a single system — one system per N₁ (per C), so still a per-N family; (b)
  F_f + F_ζ doubles the primes: ζ_P has a double pole, ψ_P ~ 2x (only a footnote there); (c) Lemma 4's
  cross-term argument is wrong: on the batch lattice the phase step per zero is ≈ 2π (that is the
  resonance), so summing over the batch gives no cancellation; Cross is small only because the real zeros
  are not aligned at log(N₁/2), which needs a statement about the real zeros at that N₁. Real gain: per-N
  barrier worlds with zeros at all heights (real ones added), at the price of the double pole.
- Lean MassIdentity.lean: S_eq_C_sub, S_eq_layers, abs_S_le, mass_bound, abs_a_le compile with standard
  axioms; mass_bound_err FAILS (line 143: `Finset.sum_mul` needs `← Finset.sum_mul`), so the file as a whole
  does not compile (exit 1). Not edited (their folder).

## Round 74 (2026-12-13, user: 这个题太难了 — record the state, attack the task under RH alone; then: learn OpenAI's new tools)
- M1-W paused before any run (m1_prime.md §20, rs_maier.md end). Written: rs_newE.py (E_δ and its gradient),
  rs_newE_check.py (agrees with central differences except the needle at p = 23). W1–W6 not run.
- OpenAI's 12-12 manuscripts (github.com/openai/math: abc, Vojta, Zilber–Pink, Schanuel family, ERH for Dedekind zeta):
  the tool is arithmetic tensor geometry (a geometric tensor functional, monotone under local linear maps, additive
  under ⊗, linear in distances, log rank for a matrix at unit distance; p-adic versions; an adelic product formula).
  The ERH proof is Stepanov–Bombieri over Z: multiplicity m ≍ X^{1/2−δ} at primes from z^p ≡ z (mod p), height
  (m + A) log q, against the excess of weighted primes over dilation-persistent unions of intervals that an off-line
  zero forces. Output RH-strength, one-sided, linear, multiplicative, X^δ losses: no help for the task
  (openai_tensor_route.md). Its short-interval corollary is the standard RH consequence. No pair-correlation, GUE or
  random-matrix manuscript among the 748; the matrix-multiplication paper (ω = 9/4) is algebraic complexity.
- PCC on the web: no accepted proof; Jerby (arXiv 2511.18275, claims PCC under RH) and a Tishkov preprint unvetted,
  not read. Compact α-ranges would give only o(N log³N).
- The RH-only line (rh_only.md): Theorem 1.1 rules out RH-level information; the input has to be something smooth
  reweighting of the primes destroys (Round 32): ζ as the Dirichlet series of the integers (Riemann–Siegel, Euler
  product). Candidates for the first step written there; the choice is the user's.
- R′ quantified (the user's pasted note: O must be registered, δ(C) independent of K): registered O_1, D², O_w and the
  readings R′-1, R′-2 before any data (rs_maier.md). Correction to (i): partial needles keep e^{−cD²} of the needle's
  excess, which grows like log K, so the threshold must grow like c^{−1} ln(log K / y); zeta's distance grows like
  lnln K − lnlnln K under RH (q = 1) and GRH, (1/3) lnln K for characters under RH alone; R′ ∧ (Z) ⟹ U* needs c > 1
  (c > 3 without GRH). User asked what R′ is for: it is the one open link of route (a) (rh_only.md §3).
- W2–W4 at 399, local (m1_prime.md §22; rs_maier.md end): W3 0/12 (registered: the old weight's artefact), R′-1 none,
  R′-2 gaps +0.245 and +0.266 in O_1. Zeta among the random points in every distance. Not registered: the climbs'
  objective (2b probe) differs from the reading probe (d0_new = −3.70, never used by the chain); at the 2b probe the ends
  reach zeta's level, about half the needle's. Post hoc D²_{>7}, D²_{>13}: at K = 399 they do not separate partial needles
  with θ ≤ 0.7 from random points; everything with R_new ≥ 0.15 is within 0.173. Next proposed: W3′ at K = 1500.
- W3′ (the user's three points, pasted after the M1-W results; m1_prime.md §23, rs_maier.md end). (1) U* directly on
  zeta's windows (24 disjoint windows per K0; a window must sit in one K-cell, so they come from 24 neighbouring K):
  kernel energy at d* = 2.20 is 0.76 n0 at K0 = 126, 399, 800, 1500, 0.19 n0 above the torus mean; no growth; registered
  verdict "no sign against U*". (2)–(3) The step rule shared with M1-W stopped climbs early; revised and re-registered.
  ρ = 0.376, 0.260, 0.195 (K0 = 399, 800, 1500), registered decision "falling"; needle +27%, best non-template end down to
  zeta's level. Both servers unreachable overnight (rented box shut down), everything ran locally; K0 = 4000 of (1)
  still running.

## Round 73 (2026-12-11, user: 允许换 — move steps 1–3 to the subtorus; pasted note on the modulation formula): rs_maier.md §31
- The formula E_φ(L) ≈ Σ_M |c_M|² S(L + M log p) for turning f(p) checks algebraically; it leaves out the truncation
  term B_p (not small: ≈ |c₁| p^{−1/2} √(log p), low-frequency, couples L to L ± θ′), (arg f)′, the amplitude, and must
  be reconciled with Haar invariance (mean shift ≤ 0.03).
- No Gram spike on single subtorus points (bump medians 0.065, 0.037, 0.015 at K = 126, 399, 1500; a₁ coset 0.30–0.39).
- Turning b₂, b₃, b₅: formula correlates with the change (+0.5 typical at K = 399), explains 10–75%; first-order part
  mean 0, spread ≈ n₀/√K. Remainder as large as the explained part.
- Prime gradient / T^K gradient: 0.55, 0.39, 0.44, 0.43 (K = 126, 399, 799, 1500), kernel average similar; no log log.
  On Λ^⊥ the entropy term carries a 1/log K, so b_×/b ≲ log K suffices: the log log worry is harmless.
- User: the needle lives on Λ^⊥. Checked: on Λ^⊥ the cutoff transition (0.4√K/α) exceeds the diameter from log K ≈ 60α²,
  Herbst meets the needle from log K ≈ 80–100α^{1.5}; the thickened subtorus does not help (ζ and needle both at twist 0).
  Correction: defect profiles grow as a whole with θ′, so the T^K coset sup has no known counterexample. Route map with
  decision rules: route_map.md; T^K archive: fallback_TK.md.
- Rules 1 and 2 run as written (user: 同意按规则先跑第 1、2 条, with four additions), rs_maier.md §32:
  - The needle's excess is a peak moving right as c falls; c = 0.125 is as strong in the chain's stretch as c = 0.5–2
    (kernel +0.35 … +0.46 at K = 1500). The template family (u = O(K), §9.4) already contains these c.
  - L-templates (12 non-principal characters mod 3, 4, 5, 7, 8, c′ = qc): χ₀-form has needle-shaped peaks at d ≈ 0.1–0.4;
    unimodular χ̃-form peaks +0.05 … +0.26, kernel at 1.54 +0.02 … +0.12. Needle-like but weaker, as Round 48 found for
    real characters (route_map.md had wrongly called them untested); complex characters join the family too.
  - Additive twists, log² chirps, two defects: all cosets below Λ^⊥ at K = 399 and 1500; growth < 0.01 n₀ per unit θ′
    not excludable; O-gap of the β = 0.5 chirp shrinks at d₀ = 1.54 (pending). First defect-plus-block pairing void
    (block outside [1, K] at K = 399); rerun with blocks [200, 220], [300, 390]: below Λ^⊥ at both K, gaps not
    shrinking (O −0.010 … −0.021 at K = 1500); covered.
  - Round 68 split: O's coherent tail slope ≈ 1 (0.98 ± 0.29, 0.81 ± 0.58; 1.09 ± 0.53 with numbers ≤ 128), D's ≈ 1.6–1.9: O alone keeps the failure
    point near 2·10⁷–6·10⁷. The coset sup stays the price.
  - Bochner first test: O's coefficients on Λ have no negative family; mode n = 4 negative at 2.4σ (10⁻³ n₀).
  - route_map.md §6: candidate tools T1–T6 with notes, only T1 open; "no handle" defined, not triggered. §7: Conjecture D.
- User asked how far the needle family reaches and how far it is from ζ against the cutoff (§32.9): needles at every c
  from 3 to −5 (c = −2 peaks in the stretch); closest distance to a_n = 1 is 1.23–1.50√K (K = 126–1500), core 0.2–0.35√K
  plus transition 0.24–0.34√K/α fit on the full torus (factor ≈ 2); a head cutoff needs M ≳ K/3 (M = 0.1K does not fit).
- Bochner second round (user: 可以，你做吧; §32.10): O's head coefficients follow the first-order κ pattern (slope ≈ 0.35),
  which turns negative on more small relations as K grows: exact positivity expected to fail, T1 → T1′. Degree 6: no
  negative family. Phase-field proxy: does not follow the energy, and is itself not positive definite. More K = 126
  samples running for the n = 4 sign. User asked whether C would be faster than Python: hot spot is evaluating F, F′ at
  the Newton candidates (≈ 60–65% of the time); numba is installed.
- Third round (user: 可以改, and three points; §32.11–32.12): F compiled with numba, equivalent on hard cases; the
  argument principle finds complex pairs near the band edge that the finder misses (energy weight < 0.03). Powers of 2
  flipped (all 1·2m = 2·m at π): far below Λ^⊥ (O −0.15 at K = 399); first order right for it, wrong for η by 0.15:
  the coset mean rewards Euler products. Negative mass: head bounded, small-number region grows like (log K)².
- T7 (user: record T1′ as (c), write T7 in two halves; §32.13): per-prime local-factor contributions decay faster than
  p^{−2} (p^{−1} excluded): the multiplicative family reduces to p = 2, 3. Consistent changes cost far less than single
  points. Deficits not monotone in the distance to the multiplicative family; dichotomy holds in the data (far cosets
  at or below the plateau). n = 4 final: −2.4 ± 0.7 (3.3σ).
- T7 structure (user's three points; §32.14): local factors are zero-free in |z| < 1/2, so the topological part exists only
  at p = 2, 3 (proved; tighter than Rouché) and only lowers D (predicted −0.087, measured −0.090 for p = 2). K = 1500: all
  per-prime contributions ≤ 0, decay p^{−2}; the d₀ = 3 positives were noise. Relation-weighted distance: two groups
  (saturating, overshooting), no single curve; both below Λ^⊥. The overshooting group is Gram-locked (more real zeros),
  not topological. Scan at p = 2, 3 (§32.15): standard factor highest everywhere, no jump where a zero enters the disc,
  D additive across primes, O deficits sub-additive.
- Limit functional (user's two notes; §32.16): depth J and smooth phase S2 fit the scan within errors; standard factor
  the unique maximum in that form. Background test: D survives an independent or Gaussian background for p ≥ 5, O does not
  (half or less, sign flips at d₀ = 3): O's functional must keep the other primes' Euler product.
- Source of the interaction (user's experiment; §32.17): with everything but 5 random, turning F₅ raises O (3–6σ); small
  primes ≤ 13 restore most of the sign, large primes alone only to zero; the base O excess saturates over either set.
  The earlier 'factor 2–4 above the local model' for p = 5 at K = 1500 was mostly a fluctuation (1.5σ now).
- Two-step T7 half 1 (user; §32.18): step 1 in E_13, step 2 the large primes' marginal effect. E_13 differs from the
  full ensemble only on coefficients with two or more prime factors > 13 (0.2–1.1 % of Σ 1/n for K ≤ 1500), so step 2
  is about 0 at small K by construction; at K = 1500 it is −0.002 for p = 2, 3, 5 (1–1.6σ, deepening). For fixed Q
  that set grows toward everything (15.6 % at K = 10⁶); only Q a power of K keeps it small. Gaussian rough parts match
  E_13 from K = 799.
- Before K = 10⁴ (user: speed up and test first, rules before the run, Q ≈ K^{1/3}; then: paper work while the
  laptop computes): fast finder and adjudicated equivalence test (§32.19); paired E_Q design; K = 1500 pilot with
  Q = 7, 11, 13 (shares matched to K = 10⁴'s Q = 13, 19): step-2 terms ≤ 0, base O excess rises with the share.
  Rules in route_map.md §6 (halves added). Written: blueprint.md, fallback_TK.md (F1–F3), step1_J0.md (exact
  two-point Kac–Rice in E_Q), steps34_interface.md, b_half_tools.md (dual-group view: the coset fourth moment is the
  L⁴ norm of the twisted sequence's transform on M; large ⇒ correlation with a completely multiplicative function).
- K = 10⁴ test (§32.20): rule A. Step-2 terms ≤ 0 for p = 2, 3, 5 and Q = 13, 19; base O excess rises with the share.
  Target lemma L2 (large-prime relations only deepen the standard factor's advantage) in route_map.md §6; its form
  (additive or saturating in the share) open; with all 64 configurations p = 2 deepens at 2.6σ, S(13)/S(19) = 1.1–1.4.
- First-priority audit (user; §32.21): old-finder errors listed (close-pair lottery at every K, ≤ 1.6e-3 energy per
  configuration; duplicates only once positions resolve to ≳ 1e-7, i.e. K ≳ 9000, absent from all earlier data);
  reruns of split_1500_{a,unc,mt,blk2} and ltemplate2_1500 on the same configurations: largest change of a paired
  difference 7e-5 against se ≥ 0.0024; the needles' +0.35 … +0.46 agree to the third decimal. Large blocks at
  K = 1500: the toy's +0.02 block excess shrinks to ≤ +0.003 (≈ 1σ).
- J₀ program (third priority; §32.22): the one-point density of real zeros in E_13 from Π J₀ agrees with simulation at
  K = 399 (0.9σ) and K = 1500 (1.0σ) on the fine grid. Next piece: the two-point densities.
- L2 shape (§32.23): four Q paired at K = 10⁴; S rises monotonically for p = 2, no significant step down anywhere;
  the multiplicativity bonus is not proportional to the share at the large primes.
- Blueprint review (user's paste, seven points, all accepted): B11 item 3 cut to what the proof gives, the heuristic
  moved to a remark with a one-direction argument-principle bound (complex zeros of F ≤ 2 × zeros of f right of the
  line + O(log t)); Lemma P split into PC (B7) and P_N (B10) in all files; head size n_h; w_cut in B9; (M) back to
  Montgomery's absolute-error form with every use checked; B4 needs T ≤ x only; B7's exact wording; RH note (Lean/Mathlib,
  not yet refereed). My slip in the reply: a zero of f right of the line costs 2π of arg f (two real zeros), not π.
- Website tree (public API, read only; blueprint §4): two live cuts. p60src's open half (sharp-cutoff window moments,
  h > log N) implies ψ(N) − N ≪ √N log N under RH through the window h ≈ N, so that branch needs a one-log improvement
  of von Koch; its proved half (h ≤ log N, sieve) is our Lemmas 5–6 at small h without NA. yaheya's open leaves are the
  task restricted to N = 2^k and to strip increments. None is closed by B3 or B5.
- Literature (agent plus my spot checks; lit_check.md): nothing found for (A) almost all N, (B) the mean square, (C) the
  e^{(log x)^{2/3}} range on the Goldbach side (Goldston–Suriajaya 2022 has the PNT analogue); for (D) only
  Languasco–Zaccagnini 2012's final remark, which blocks one L² step. Google Scholar, Granville and Rüppel 2009 not covered.
- Amplified twist at K = 10⁴ (§32.27): by the pre-registered rules L2 takes the monotone form; the factorization
  S_g(Q) = −κ_g B(Q) is supported only by the single-flip tests (the T_π/2 and T_π fits and their ratio pass almost
  automatically); p = 5 cannot be separated from noise (κ₅ = −0.01 ± 0.12 against the 0.08 expected).
- Background split at K = 1500 (§32.28): mechanism (a) refuted (the small-|R| tercile carries 0.02 ± 0.10 of T_π's
  deficit); the deficits sit where |P| or |f| is small, which any perturbation of f does; H's 8.1σ was a trend, H′
  written before run B.
- K = 10⁸ plan (§32.29, bigK_plan.md): the present program cannot go there; three changes; pieces nearly independent
  at K = 1500 (variance ratio 0.95–1.49, lag-1 correlation 0.03), no long tails, stratification gains 1–3%.
- Run B at K = 10⁴ (§32.30): mechanism (a) not supported at K = 10⁴ either; the step-2 term S = −0.0067 ± 0.0011 is
  readable but its R split is unclear and unstable, and unlike step 1 it does not sit at small |P|; H′: blk:600 not
  seen, blk:3000 unclear (+2.5σ, ratio 0.10 ± 0.04), both blocks at or below the subtorus at d₂; the first harmonic of
  blk:600 moved from −5.50 to −6.45 between K = 1500 and 10⁴ (unexplained).
- First harmonics and B3 follow-up (§32.31, user's three points): H′ used K = 10⁴'s own d₁. Every perturbation has a
  deep trough in O − O(mult) at d ≈ −θ′ + 0.4 (not the finder: completed zero sets change it by < 0.02); the
  blocks' bumps sit on its flank (n₁ = 300 … 600 all at ≈ −5.5 at K = 1500), so the argmax d₁ moves with K and
  fits neither −2c log n₁ nor a law in n₁/K; the 'never in the stretch for d₁ > −5.55' rule is withdrawn; block scan
  at K = 1500, 10⁴, 10⁵ designed. P1/P2 on run B: S uniform by |P| (not independent), B not stable, window
  coherence unclear (intervals ± 0.3); run C needed.
- User's paste before the block scan and run C (§32.31 end): block scan fits a × template + bump (a free, |δ| ≤ 0.3)
  and judges the stretch by a max-t statistic calibrated on the bootstrap null (99% point, family-wise over blocks and
  K), checked on mt:2:2:π and an unpaired placebo. P2 made quantitative: the dual form fixes only the mean of B; the
  coherent variance is the sum over rough-content classes of squared class sums, so r_B − r_C = u/N_eff with
  u = 0.024 (K = 1500), 0.89 (K = 10⁴); run B gives N_eff > 2.7, and P2 becomes a measurement of N_eff rather than a
  test. u grew × 37 from K = 1500 to 10⁴ (B's signal/noise per configuration 0.19 → 1.43), so run C at K = 10⁵ is
  likely cheaper than more configurations at 10⁴; first measure u at 10⁵. The trough at L ≈ θ′ + 0.4 (e^L ≈ 1.5K)
  is the next analytic target after the speed tests and the block scan.
- New program, completed zero sets (§32.32): the old candidate set misses complex zeros, also in the C-sum's band
  (K = 10⁴ per window: mult 4–6, T^K 122–132, blocks 32–40); completion by argument-principle boxes, halving and
  deflated Newton agrees exactly with brute force at K = 1500, 10⁴, 10⁶ and costs about one more old candidate set.
  The misses move C_tail by up to 0.013 (0.6 of its sd at K = 1500) and O by up to 4·10⁻⁴; goal (a) needs completed
  sets, earlier C_tail values carry this error.
- Speed of the new program (§32.32, bigK_plan.md §6): per configuration 0.0013–0.0015 core-hours at K = 10⁴, 0.006
  (sampled) and 0.019 (10⁵-piece stretch) at 10⁶, 0.007 and 0.017 (5·10⁴) at 10⁷; extrapolated C_tail on 3·10⁵ / 10⁶
  pieces 0.21 / 0.61 core-hours and goal (b) 0.044 at K = 10⁸. Memory is the limit: 0.25, 1.4, 3.3 GB at 10⁴, 10⁶,
  10⁷, 15–20 GB at 10⁸ with the present code, 2–4 GB once everything runs in chunks of n (not written). First C_tail
  values at K = 10⁶ (PE's C-sum, T^K): it grows about linearly with the stretch length, at about 5 times Round 68's
  rate, in line with the undivided PE slope ≈ 2.7 of the D/O split; O's own C-sum, which sets the failure point, is
  not computed yet.
- O's C-sum and the block scans (§32.33): 1.8 is where condition (A) of Lemma 2.0 fails with the constants measured
  so far, and Round 68's 3·10⁷ is where the prediction reaches it (one estimate). O's C-sum (D's gradient subtracted)
  checked against finite differences; O's C_tail is about 0.01 at 3·10⁴ and 10⁵ pieces (K = 10⁶), not growing, while
  D's grows; in one normalization the D–O mixed term is small and positive. Block scans at K = 1500 and 10⁴: no block
  above the subtorus in the stretch (max-t); the template fit fails; perturbations lower the subtorus's peak at
  e^L ≈ 1.5K in place and lift O left of it above the subtorus, so T7 holds only for the chain-stretch probes; clear
  first harmonics follow d₁ = −log n₁ − 0.07 at both K, and at the second harmonics this law predicts every block is
  at or below the subtorus. New classes eq:Q, mt, blk and the |P|, |R| backgrounds in the new program; at K = 10⁴ it
  reproduces run B's B and S.
- K = 10⁷ C-sums and the whole window (§32.33): at the same stretch length K = 10⁶ and 10⁷ agree for PE, D and O
  (within 1.5 se), so the stretch C-sums depend on the length only; O's slope over five points is 0.73 ± 0.30 of the
  prediction (PE's units), which puts its threshold at K ≈ 3–4·10⁷. The deciding length is the whole window: there
  flat and slope 1 differ by 0.05, against 0.0095 at 3·10⁵ pieces. The C-sum is now accumulated over chunks of units
  (equal to the one-pass version to 10⁻¹¹), so the whole window of K = 10⁶ fits in about 2.5 GB; rule proposed, not
  run.
- u at K = 10⁵ (§32.33): B = +0.0147 (twice K = 10⁴), S = −0.0061 (as at 10⁴, deepening); u = 25, and by the P2 rule
  B has a part common to all pieces beyond the control (r_B − r_C = +1.71, 95% +0.28 … +3.09), N_eff ≈ 15 (8 … 89);
  the covariance of the window's halves gives the same size without the control, not significant alone. Sizing run,
  not run C.
- The trough, first look (§32.33 end): each block's lobe left of the peak sits at e^L = the block's centre (5 of 5
  on the grid, within 0.1), so it is the block seen directly through the log-derivative coefficients; for completely
  multiplicative f those are f(n) c(n) with c(n) = Λ(n) up to K and Λ(n) − log n · Σ_{m|n, m<n/K} μ(m) beyond, whose
  mean square jumps by about log K at n = K and is largest on (K, 2K], where O(mult) peaks. A mechanism for the peak's
  place, not yet a computation of O.
- The user's three points (§32.33 end): the whole window runs first (batches of 4, error-only stop); 3·10⁵ needs a
  third batch (se 0.0034). κ fell from 0.80 (run B) to 0.41 (95% 0.32 … 0.49), but S = B_T − B, so this is B doubling at
  constant S (−0.0067, −0.0061); κ ≥ 0 is S ≤ 0. Run C proposed with Q = 13, 19, 29. The k = 0 series reproduces the
  subtorus's PE from the hole through the peak (3–10%, no free parameter) at K = 1500 and 10⁴, and fails past e^L ≈ 4–5K,
  in the chain stretch by factors 20–45; for the twisted classes it has the wrong sign already at the peak: zeros of F
  right of the line (T7's topological part) make the series grow where the line spectrum decays. The chain stretch has
  to be reached through the line quantity and the sawtooth, not through n > K² coefficients.
- Point (3) checked (§32.33 end, pre-registered): below K the k = 0 series is right for the zero-free twists (p = 5,
  7, and nearly p = 3) and wrong only for p = 2, so the zeros in the disc are what breaks it there; but every twist
  lowers the subtorus's peak, p = 5 by 0.081 ± 0.005 and p = 7 by 0.027 ± 0.004 (series: +0.01), so the lowering is
  neither J nor a k = 0 effect. At K = 10⁴ the step-2 term follows S = −κB across Q (χ² 2.4 against 23.0 for S
  constant); run C repeats that comparison at K = 10⁵.
- S(13) at K = 10⁶ running (rule before the run: difference to K = 10⁵ with both errors, a branch for S > 0). The p
  exponents of the z² flips at K = 1500 differ between the peak and the chain stretch: O p^{−2.9} at the peak against
  p^{−0.8} at d = 1.55 (difference +2.1, 95% +1.3 … +2.8); at d = 1.55 PE's p^{−1.8} is D (p^{−2.8}) plus O. Two
  mechanisms, probably.
- K = 10⁶ sampled block run: T7 per probe fails as written (max-t 20.9 against 3.83 at blk:600, d = 8.2; blk:300 too).
  The excess, +0.02 n₀, sits at d ≈ 2θ′ − 3 log n₁ and only for n₁ ≤ √K; confirmed out of sample at K = 10⁵ (blk:150 at
  8.10 against 7.99); not the sign of a_n a_{n²} (blk:480000 flat). Earlier K had no block with n₁ ≤ √K. The strict T7
  fails; the bounded form depends on how the excess scales. S(13) at K = 10⁶ unchanged (−0.0041 ± 0.0009). PE split:
  peak lowering in the complex-zero part, chain-stretch deficit in the real-zero harmonics.
- Whole window at K = 10⁶ (12 configurations): O's tail C-sum 0.0714 ± 0.0046 in PE's units, 13.6 se above flat; the
  line over four lengths has 1.11 ± 0.09 times Round 68's slope, so (A) for O fails near K ≈ 2–3·10⁷. By the rule's
  letter "unclear" (2.5 se from the intercept-free 0.060), the boundary case the user foresaw.
- K = 10⁴ small-block test (§32.33 end, 30 configurations): the j = 3 law holds at K = 10⁴ (blk:50, 70, 90 all
  pass); max-t 22.8 against 3.72, so strict T7 fails at K = 10⁴, 10⁵ and 10⁶; nothing at d₄; the flip is the worst turn
  (1 − cos α, χ² 2.9 against 108.5). The wide block [50, 100] has its largest excess at the low end of the stretch
  (+0.043 at d = 1.55), where the narrow blocks are all negative; additivity would need 13 of its members to add
  +0.08 there (unlikely, not excluded; the interaction run splits it exactly). User's point (1):
  at ε = 0.3 the three excesses fit a constant (the fall is 1.6σ); counting all members is out (−4.3σ), counting those
  up to √K is 2.5σ low at blk:70 (paired bootstrap with the prediction's error). Interaction
  test (A = [50, 65], B = [80, 100], C = [66, 100], B′ = [210, 260] above √K; turned by π and π/2) running, rule first.
- Equivalence test at K = 10⁴: the new program is wrong at 4 adjudicated places, all close triples that the production
  path misses too (it is wrong at 23). The 3·10⁵ point at its stop (36 configurations): +0.0206 ± 0.0029, follows the
  prediction; O's failure K stays at 1.9–3.0·10⁷.
- Interaction test (K = 10⁴, 30 configurations, rule first): super-additive at both points (+0.010 at d = 6.40, z 4.7;
  +0.059 at 1.55, z 23.6); the wide block's low-d excess is all interaction (halves −0.036, whole +0.044). The control
  above √K (products with A all > K) is flat at 1.55 but couples strongly at 4.65 (+0.038, z 19.5): the humps sit where
  the two sets' mixed products n^a m^b (a + b = 3, 4) fall, not where nm ≤ K. The angle ratio (0.33, 0.71) fits neither
  lowest-order reading. T7′ has to bound unions: a count of multiplicative representations inside the twisted set.
- PE split, 60 configurations: the peak lowering is in the complex zeros (p^−3.25, 85–98% of ΔPE), the chain-stretch
  deficit in the real zeros' harmonics (p^−1.9); complex part in the stretch only at p = 2, 3. Run C runs locally since
  20:29 (the friend's server has no numpy/numba and refuses native libraries).
- User's predictor (count of a + b = 3, 4 products of turned members, weight (∏n)^{−1/2}): the literal count is
  excluded (angle: 1 − cos 3α, χ² 66.5; parity: A²B′, AB′² give no interaction in it, yet the A, B′ hump sits there);
  a pair model at the mixed-product positions with several kernels, weights and envelopes misses the interaction curves
  by 3–4 se and predicts A, C off by up to 0.02. Existing data cannot fix a predictor; a pair-kernel map is needed.
- Width test: part B saturates (largest block [40, √K] 1.20 times the narrow one), parts A and C unclear; no j = 2
  excess at K = 10⁶; no squares part. Over the whole stretch wide blocks reach +0.088, +0.089 n₀ at K = 10⁵, 10⁶ (at the
  mixed-product positions), flat between those two K.
- Stronger bridge, Lemma 2.0* (step2_lemma.md, to be reviewed): Herbst on the whole torus for (Φ̃ − P_ΛΦ̃ + S′)₊ with a
  head-weighted volume set gives Φ̃(ζ) ≤ 4 sup_E P_ΛΦ̃ + 3 E_μΦ̃ + 6bV. The projection removes all atoms (the cause of the
  failure at 2–3·10⁷; measured atom-free parts ≤ 10% of the allowance); no head is fixed, no sup over all cosets is
  needed, and the local wall is 10⁻⁴ and falling at first order. T7′ would then carry no load.
- Run C (64 configurations, on the friend's server, checked to 10⁻⁹): S = −κB with κ = 0.43 constant in Q at
  K = 10⁵ (M1 χ² 0.33 against M2 54.5); S(13) unchanged from 10⁴ to 10⁵; P2 unclear (N_eff > 38). With the better
  reference S(13) at 10⁶ is "intermediate" (+2.14σ toward 0), so the K = 10⁷ point is triggered and runs on the server.
- User's review of 2.0*: the body holds; in PE's terms the atom-free part is 0.24 ± 0.51 against 1.8 (not ≲ 10%); the
  tilt reweights cosets exponentially in K, so the near-atom density is needed per coset — the weakest link, shared with
  the old Lemma 2.0; the chain only needs ζ's points on M (blueprint corrected; B4, B6 use nothing else). Local-wall
  runs W4, W5 with weighted twists, rule first.
- Pair-kernel map (run M on the server, M5 local): higher-order terms are large and negative in every triple
  (−0.04 … −0.06), and the seven-union [20, 125] has only +0.008 over the stretch, 0.37 below the pairwise sum; pairs
  couple without decay in spacing, but the set function saturates. T2, T3 unclear (no growth from 10⁴ to 10⁵). By the
  rule fixed in advance the worst case is searched directly; the largest measured remain ε = 1.0 blocks (0.09 n₀).
- Local wall of 2.0* (W4, W5, local, rule first): weighted twists do not raise the coset mean beyond the 99% max-t
  point at K = 10⁴ or 10⁵ (largest +0.0006, +0.0032 n₀, the placebo's size) and the largest does not grow, so the
  local wall holds as far as measured. Unweighted random twists lower the mean by 8%.
- The tilt worked further (step2_lemma.md (vi‴), rough): it can only pin the defects of relations among the
  smallest numbers, so the per-coset near-atom density is needed only with those pinned, probably at 0, ζ's value
  (exploratory: at K = 10⁵ M has the largest coset variance, far cosets 0.72–0.78 of it). A fiber version of 2.0*
  with those defects fixed at 0 leaves nothing to pin; test proposed: the C-sum on head-multiplicative
  configurations.
- User's three points on the C-sum rule, checked: a K-trend criterion added (H2); W4/W5 bound sup_E P from below
  only (record corrected; the upper bound is the coefficient-table bound, second order since P is even at M; the odd
  part is tested by O1); the variance observation becomes a registered test V on fresh configurations (W4 already
  seen), and the main route needs the C-sum at the pinned values in any case. Rules H and V/O1 written before the
  runs; K = 10⁴ local.
- S(13) at K = 10⁷ (rented server; the stop rule stops at 8 configurations): −0.0069 ± 0.0007, 2.5σ further from 0
  than at 10⁶ (rule: intermediate), 1σ from 10⁵; S(13) sits at −0.006 to −0.007 from 10⁴ to 10⁷, so L2's margin
  does not shrink. K = 10⁵ block scan complete (30 configurations): j = 3 excesses at blk:150 and blk:300 confirmed,
  and blk:300's j = 2 excess confirmed (z 12, 30/30); nothing above √K.
- K = 10⁴ results. Rule H: within and same for every base; V: mixed (M's coset variance the largest, one class
  significant); O1: no odd part. Found on the way: the C-sum program counts the modulus derivative of each a_n
  together with the phase derivative, and the torus needs only the phase. In phase-only form the head's large slopes
  vanish (M 3.37 → 0.02, head-multiplicative 1.16, 2.47 → 0.01, 0.05), T^K keeps a small phase slope (0.10, its
  atoms), and every base's phase-only C-sum is about 0. Rule H switched to the phase-only form before the K = 10⁵
  data; the server runs K = 10⁵ (H, V) after reproducing the local K = 10⁴ files.
- K = 10⁵ (rented server): V void by its rule (the placebo's interval missed 1; an unpaired F-test finds nothing),
  the paired defect classes again all below M; no odd part. H in phase-only form: within and same for every base
  (intercepts −0.03 … +0.00 ± 0.02); in phase form only T^K has a slope, its atoms (window 0.10 → 0.45 from 10⁴ to
  10⁵, the K/H⁴ law), none where the small defects are 0 or on M. K = 10⁶ (32 configurations) runs on the server.
- Review: Lemma 2.4* (the tilt splits over cosets, so a per-coset bound with one b suffices) written; 2.0*'s remark
  that T7′ carries no load was wrong (through the tilt, coset energy levels enter (A*)); the ratio form Lemma 2.0**
  replaces the needed upper bound on coset means by a lower bound. Structured cosets at K = 10⁴: no coset effect on
  the atom-free cross-piece part. New gap: step 1's within-piece ratio depends on the coset (×1.2 … ×1.7 on the
  head-multiplicative cosets, ×3.2 → ×4.6 on M), and step 1 is established for uniform phases only.
- n₁ scan (K = 10⁴): step 1's within-piece ratio on cosets multiplicative up to n₁ grows like 0.43 + 0.275 ln n₁
  (16 … 2048, χ² p 0.59), and M (3.28) is above even that. b stays bounded only if the tilt's multiplicative reach
  does; turning a_6 by π lowers the window variance by a quarter, enough for the tilt to pin it from K ≈ 10⁶.
- Tests A and B: turning one coefficient a_n of M by π lowers the window variance by δ(n) ≈ 0.85 n^{−0.48 ± 0.12}
  (n = 2 … 10, K = 10⁴; the coefficient's own size), below the noise (± 0.1 … 0.2) from n = 30. Step 1's ratio does
  not grow at fixed n₁ (2.52, 2.56, 2.39 for n₁ = 2048 at K = 10⁴, 3·10⁴, 10⁵), grows like ln n₁ at fixed n₁/K, and
  M's 0.56 per e-fold is log or power, undecided. At face value the pinned range grows like a power of K and b like
  ln K: one log lost (N log³N, known under RH). Undecided until δ is known to about 0.01 for n ~ 10³ … 10⁵.
- Test Z: step 1's excess on M is the small-slope effect (isolated zeros with small |F′| carry 76–80% of r_M − 1,
  pairs in one bin 21–25%, pairs split by a bin edge 0); its growth with K comes from the far tail of ln|F′|, which
  widens from zero to zero (Var ln λ on M 0.80 → 0.88 from 10⁴ to 10⁵, the per-window level flat). Ceding the
  lowest-level windows within budget changes nothing (the growth stays at 0.98 of r's). In the ratio form b on M
  is r_M/1.44, still growing. The bridge needs the tilt not to reach M-like cosets.
- Test RT (the ratio form's tilt, existing files): coset means sit at or below M's (single flips lower it by 33%
  for a_2, 12% for a_10, 1.5% for a_100, like 1/n); relative variance is M's within ± 0.2 on 124 cosets (six
  significant, at chance level and not repeated across files): undecided by the rule. The ratio form fails
  anyway: ∇log P is O(1) (Σ_n a_n²/2 ≈ 0.08 against ≲ 1/(36K) needed under Herbst's tilts). Test A's drops are
  mostly the mean's (1 − m² ≈ 1.9 n^{−0.96}), so 2.0*'s pinning range is about K/log²K and b grows like ln K at
  0.24 per e-fold. Both forms lose one log; the bridge as designed reaches only N log³N.
- Rule H at K = 10⁶: phase-only atom-free intercepts within (|a| ≤ 0.03 ± 0.03 for hm:16, hm:128, M; T^K −0.10 ±
  0.07), same as T^K, not growing from 10⁴ to 10⁶ (slopes ≤ 0.02 ± 0.02 per decade), fiber metric alike. The old
  head numbers of (v′) were modulus. The cross-piece part of the bridge holds; the lost log is in the within part.
- Rule 4 triggered (user agreed): the bridge loses one log by construction; review in route_map.md §8. True ζ has
  the same growth (Hejhal, Gonek's J_{−1}: the mean of 1/λ² over zeros ≫ log T). New, testable: in M's prime
  coordinates the local Euler-product amplitude may cancel from a zero's sensitivity; the single-coefficient
  directions of T^K are what bring in E[1/|P|²] ~ log. Candidates (i) moments (→ pair correlation at α ≥ 1),
  (ii) weighted energy (≈ N log^{2.5}N at best, beyond RH), (iii) scale split (waits for the prime-coordinate test).
- Test F (prime coordinates, K = 10⁴, 32 configurations, rule before the run): in M's own coordinates (θ₀, ψ_p)
  the within-piece ratio is r_F = 1.155 [1.115, 1.198] of T^K's unit, against r_single = 3.263 in single-coefficient
  coordinates; measured over the incoherent toy 0.070 (the control 0.752): the amplitude cancels. b·V proxy
  R_bV = 0.142 (radius factor left out). No 1/u end at the large primes (flat, slope +0.008). F1 by the rule:
  "none", a hump over n₁ made by hm's independent tail, so the n₁ scan does not give M's K-trend. Post-hoc: the
  energy sits at small primes, E_p ≈ (1.3–2)·θ₀/(p − 1) (Euler factor; |F| drops out), which predicts ln ln K
  growth (+6% at 10⁵). Open: M's K-trend, the radius factor, the tilt.
- Rule FK (user agreed; with D′ added before any 3·10⁴ verdict or 10⁵ data): M's K-trend in prime coordinates,
  decisive Q = R(10⁵)/R(10⁴) with the radius factor from a box inclusion (M's box maps into T^K's, factor ≈ 1.16 at
  every K); recurrence kernel 3.7 × faster, within 3e-12 of the old one. 10⁴ extra run: one indep configuration with
  ρ_single 4.4 × the median from a four-zero cluster (step 1's case (c)). Holomorphic weights (user's suggestion)
  cut its piece's within energy by only 46%: not a definitional effect, a rare-event question. 3·10⁴, the tilt
  check and 10⁵ run overnight.
- Rules FK and FK-M, verdicts (Windows Update killed three 10⁵ configurations at 07:01; re-run on the rented server,
  their indep lines reproduced exactly). D: Q(10⁵) = 0.92 [0.85, 1.04], undecided — the interval is the 10⁴ unit's
  cluster configuration; D′ falls (0.88, 0.90). r_F grows +19% (+13% trimmed), not ln ln K's +6%: the whole fiber
  energy grows, θ₀'s share flat at 16%. Rule FK-M (the reviewer's M-only term of C, registered before the last
  three): 6 b_M V_M/n_z = 268 → 249 → 233, Q_M(10⁵) = 0.870 [0.858, 0.881], falls.
  θ₀ per piece (the reviewer's test): per zero the global grows 38.7% from 10⁴ to 10⁵ and the median 41.8%, so the
  growth is the typical piece's ("bulk"); the top-1% share stays at 33%, the θ₀ share per piece is flat.
  Tilt by regression: T(5.9σ) = 1.03 [1.00, 1.06], undecided (a model extrapolation). Case (c) still needs its
  rare-event argument, for M as for T^K.
- b_M by Kac–Rice, the reviewer's three points checked (§32.33 end): V_M/n_z = (V_M/π(K))(π(K) ln K/K) π/(λκ)/ln²K
  with λ = 2√(2π) fixed, κ the band fraction (measured V_M/n_z · ln²K = 2.99 → 2.94). b ∝ m (zeros per piece ∝
  ln K) even for a converged local law: T^K's unit/m is flat (109.5 → 108.6); M's β = b/m grows 101 → 114, so
  X ≈ 3.5 β/ln K, bounded iff β = O(ln K). M's exact mean and covariance are those of T^K with a₁ = 1, so a
  Gaussian Kac–Rice computes that model, not M. Plan: measure the local law, Gaussian Kac–Rice checked on T^K,
  then M's own law.
- Rule KR step 1 (measurement): M's density of small θ₀ velocities (|v|/θ′ < 0.2) rises 13% over the decade, with
  β_M (+12%); T^K's does not move near 0. a₁ = 1 changes nothing measurable, so M's difference is the
  multiplicative structure. The Gaussian decoupling misses the bulk by 17% (M) and 28% (T^K) — a W-dependent
  variance of T, four-point — but the miss is K-independent within ±5%, so steps 2–3 divide by it.
- Rule KR step 2a (server, short stretches, K = 10⁴ … 10⁷): M's density of small θ₀ velocities grows +13.9%,
  +9.7%, +7.7% per decade — falling, as √(ln K) predicts (+9.5%, +8.0%), not a fixed rate; it tracks β_M at
  10⁴ → 10⁵ within 1.4%. So X ∝ β_M/ln K falls if β_M follows. The phase version of the one-point law matches
  the zeros within 1% at every K. Open: β_M itself beyond 10⁵, the pair part, case (c).
- Rule KR step 2b (server, β_M directly at 10⁶ on 400 short stretches; 10⁵ check passes): β_M = 122.46 ± 0.8%,
  1.8% below the proxy's prediction 124.65 — inside the registered ±3%, but 1.3% from its lower edge, so
  provisional until 400 more stretches. 6X falls 233 → 205 over the decade, β_M/ln K 11.0 → 9.9 → 8.9; growth
  ×1.06–1.08, local exponent in ln K 0.34–0.41 after 0.52. Near-collision bins add 0.4 of the 6.4 points; no
  stretch holds more than 1% of the total, the per-bin tail has Hill α about 2.
- After KR 2b (the user's three points): 400 more stretches at 10⁶ and 400 at 10⁵ on the server (second
  amendment; the verdict once, on the 800). The split "β_M ≤ C × proxy, then the proxy by one-point Kac–Rice" is a
  candidate in route_map §8; the comparison holds the pair and decoupling parts, so it is not one-point. The per-bin
  tail is lighter at 10⁶ in direction, by no indicator 2 SE (rs_kr3_tail.txt).
- KR 2b final (800 stretches per K): β_M(10⁶) = 122.95 [121.46, 124.47], −1.4% against the proxy's prediction, the
  whole interval inside the registered band: follows the proxy. 6X 233 → 206 over the decade, local exponent in
  ln K 0.40–0.43 after 0.52; β_M/proxy −1.4% per decade twice. On 800 the tail shows no trend.
- Rule M1-P (M1 in prime coordinates, m1_prime.md): partial needles — the primes up to K^0.7–K^0.9 aligned with a
  needle, the rest random — keep 10–90% of its excess, while costing only π(K^θ) coordinates. The tilt's gain over
  their entropy is 0.12, 0.33, 0.87 at 10⁴, 10⁵, 10⁶ and grows like K^{1−θ}: the global Herbst on M fails from about
  10⁶–10⁷, and no cutoff fixes it. Candidate: fix the small primes at ζ's values (untested).
- Reviewer's M1-C points (12-12; rs_maier.md end, m1_prime.md §7–9): ζ's weighted misalignment from the needle
  family is ζ on the 1-line (Riesz mean of log ζ, RH), checked to 0.010 and 0.0036 at K = 10³, 10⁴; with only the
  primes above √K, s_ζ ≥ 0.386 − o(1) for every t (RH; GRH for χ-templates), explicit constant open, so no large-K
  sampling: the deciding number is s* from the collapse (per-K curves added before the data). Rule M1-L:
  χ̃-templates in M are weak (q = 3 about 16% of the needle at K = 1500, zero within noise from q = 11) and fall with
  q (α ≈ 1.6 at 1500; 399 too noisy, so the registered verdict reads "no cutoff"); Q ≤ 3 up to 10⁸. The
  fourth-moment check of the template count fails even for the needles alone (my earlier remark was asymptotic).
  The multi-scale idea for M2 is in route_map.md §8 with four reservations.
- Reviewer's follow-up (12-12): the χ-template step uses GRH for Dirichlet L-functions, which the same Lean proof
  gives (Statements.lean: DirichletLNonvanishingRightOfHalf); with ζ's RH alone only fixed q (Vinogradov–Korobov),
  and a fixed Q₀ cannot come from the power law (open_items.md M12). B5 absorbs any fixed height threshold into L₀
  (§11.3 concedes all windows below t_c(x)); recorded in route_map.md §8.
- Rule M1-C verdict (server, all files match): y_min none up to p = 37 (fixing small primes at ζ's values does not stop
  the excess); no collapse in s — holes on 2, 3 keep more than partial needles at equal s — but the two K agree and
  R > 0.05 only below s ≈ 1.5; ζ typical (never below 0.3, medians within 0.013 of random). Since ζ's and the bulk's s
  grow without bound and B5 absorbs finite heights, a fixed-threshold penalty on s still works if R's support stays
  fixed in K (open). B2 self-check written in route_map.md §8: the ζ side holds for the barrier systems; the chain
  breaks at S4 (no functional equation) and the model uses the integers (near-atom counts). Thread test of rs_kr3.py:
  ×9.5 at 16 threads, results identical up to 3.6e-7 relative.
- Rule TC (the user's first-order tilt diagnostic): b_λ = E_λG/E_λΦ moves +0.8% / +0.7% at λ_max on the 800 KR
  stretches (10⁵, 10⁶); near-collision bins hold 10% / 13% of Cov(G, Φ): minor. Rule M1-S registered (R against
  s_mid, the misalignment above √K, at K = 399, 1500, 4000; 1500 and 4000 on the server); K = 399: s_mid* = 0.109.
- Rule M1-S verdict (four amendments; the reviewer's last two from the relayed and pasted comments): θ_c = 0.65,
  0.60, 0.65; separated only at 4000 (+0.027), and only because of the R ≥ 0.05 floor (θ = 0.6 has 0.034 ± 0.007
  there). θ ≤ 0.55 carries no excess anywhere. e(θ) ≈ 0.5 for θ = 0.65–0.8; the asymptotic question (does e turn
  nonpositive below some θ* > ½) goes to theory; B10 does not carry over directly. Needle family's lower end near
  c = −8, possibly moving with K. The penalty's self-bounding form (m1_prime.md §11) and rule M1-T (K = 10⁴ on the
  server, 240 GB) set up.
- Review of 12-12 (Debye–Waller form; relaxing to (29)) and the user's literature (CCCM, GGÖS, KLM, AH):
  m1_prime.md §14–15. R falls exponentially in V = E|δf|² with no threshold; the M1-S "edge" was the noise floor.
  No first-principles DW version reproduces R (rs_m1dw.py). β = b·⟨Z²⟩ = 8.9, 9.2, 10.2 decides the branch; the
  K = 10⁴ prediction was registered before the data. (29) does not ease M1. AH's even atoms sit in B5's conceded
  bands (NA_B does not exclude AH with P₀ = 1; (29) does). KLM is not an average over q and stays at α ≤ 1;
  0.9278/1.3302 are CCCM's constants, 2310.01913 has 0.9303/1.3208.
- The user's request (12-13): the old constraint fails (the bound goes invalid, and cutoffs, penalties or weights
  cannot keep the tilt out of the danger zone); find a new one. Proposed: the head-only cutoff (m1_prime.md §16;
  cutoff on the primes ≤ √K, tilt on the tail). Rule M1-H at 399 and 1500: decision 1 supports (head damping above ½,
  but 0.5–4.4 depending on which head primes are off); decision 2 against (tail ascents with ζ's head reach 2.3–5.4
  times the aligned value). Post-hoc check: the end points are not templates and lie 0.2–0.46 rad per phase from
  their starts; decision 2 measured height, not volume, so the cutoff is not decided (LEDGER §5).
- Rule M1-T verdict (K = 10⁴, server, 165 jobs; sha_m1t.txt matches): the DW form holds; b = 1.175 ± 0.063,
  β = 10.4 ± 0.6 (flat or rising undecided); R at fixed θ ≤ 0.65 flat from 1500 to 10⁴; θ = 0.575 and 0.55
  significantly positive because the floor dropped; separated with the floor (+0.076), not without (−0.048);
  e(0.65) = 0.45 ± 0.07, e(0.7) = 0.49 ± 0.04; the family's lower end still between −7.5 and −8.
- The user's follow-up (12-13): check whether the high points' zeros are on the line (if not, the conversion may
  add weight); their absolute energies and (C), the maximum against K later at 1500; single-prime decay and
  superadditivity with theory. Rule M1-V at 399: off the line, and the excess sits on complex pairs (real zeros only
  keep 0–30%); ζ has no complex zeros; (C) holds at r = 0.1–0.2 with PE up to 1.76 n₀; climbs need no ζ head; peaks
  expensive; single primes follow mechanism (i) (small-amplitude 16(1 − cos Δψ)/p, at least 16 per unit v), the
  80% for p = 2 at 1500 came from four small-angle draws (uniform average 0.32); mid primes subadditive, 2, 3, 5
  superadditive. My M1-H reading (height does not matter) corrected: Lemma 2.0's conclusion is pointwise.
- The user (12-13): something must have gone wrong; analyze first. Root cause: Round 51 replaced the flat W~ of
  Round 39 by the analytic e^{iLρ} w(L Im ρ) to make step 4 a contour integral; on the torus this amplifies
  off-line zeros (24% of a random point's zeros), which Lemma 2.0 must control while ζ has none. Round 51's own
  table showed +53–66% at α = 1. Fine-grid check: zero counts right; climbs double the pairs at u = 1–1.5. The
  needle is genuine. Options (a) flat weight plus a step-4 localization lemma, then redo the climbs; (b) concentrate
  on all-real configurations (hard). Waiting for the user's choice.

## Round 72 (2026-12-10, pasted notes: Lemma 3 with the Bragg band, split off the count; next-step ideas): rs_maier.md §30
- User during the round: 有些判断有问题，请你保持思考能力不要盲信. Each point checked; five judgments of the note
  corrected (§30.1–30.2): overlap is for every x, not finitely many K; with the note's band the chain uses the energy
  only from K ≈ 1050; the a₁₇/a₂₀ test cannot see the band edge; the diagonal is not the real-zero count (complex
  zeros weigh up to 4.55); the subtorus is not at the cap. My own Round 71 slip (8% "at K = 399" was K = 199) fixed.
- Proved: Theorem B (conditional_theorem.md §11: NA outside the Bragg band ⟹ task, cost ≤ 182 N log²(4N) in the
  layer sum, no log log) and the count cap (step2_lemma.md: band zeros ≤ n₀ + O(log t) for any unimodular
  coefficients, so D ≤ 4.55 (n₀ + O(log t))). Independent subagent review: no breaking error; ten corrections applied.
- Split PE = D + O at the chain's probes: the subtorus' O excess +0.040, +0.039, +0.038 n₀ at K = 126, 399, 1500
  (L − 2θ′ = 1.54), flat; 80–96% of the energy offset is in the capped D. Monte Carlo coefficients (4400 / 1500 T^K
  configurations): the negative ones (relations with 1) sit in D; O's are ≤ 3·10⁻³ and do not grow.
- Defect cosets at K = 1500 (where the chain first uses the energy): n = 17 … 100 and a₁ flipped all below the
  subtorus in PE and O. Tail defects: first harmonics at c ≈ 0.45, heights ∝ n^{−0.8}; second harmonics invisible.
- Head size M: O's excess needs M ∝ K (share 0.12 at M = 64, K = 1500; 0.9–1.0 at M = K/2 for every K), so a
  head-exact two-point computation cannot do the coset sup; Gaussian tail = unimodular tail to 0.003 (K = 126).
  Gram-phase sweep at K = 399: E[O | h] moves ±2–3% of E PE.
- Next (my view): the step-2 core is now the sup over cosets of the coset mean of O; no argument yet.
- Continued (user: 可以; then 你先再想想再问我): tail-defect first harmonics grow like θ′ (×1.2 from K = 399 to 1500);
  block defects (a run of n flipped) give 2.4–4.4× a single defect, no peak in the non-conceded stretch at K = 1500.
  So on T^K the coset sup probably grows like 10⁻³ θ′ n₀ (if second harmonics follow): at best N log²N log log N.
  The sup is the price of proving the bound on all of T^K; ζ's windows lie on Λ^⊥, where there are no shared
  modes, no defects and no coset sup (option (3) of Round 59). Prime-coordinate cross-piece share ≈ 0 at K = 126,
  399 (T^K coordinates +0.06 … +0.14 at the same points). New work there: S1(b), S1(c), S3, S4 (rs_maier.md §30.13);
  recommended start: S1(b), the prime-gradient transfer through the Euler factors.

## Round 71 (2026-12-10, pasted note: structured twists, coefficient table, harmonics, kernel C-sum): rs_maier.md §29
- Fit G(1 − e^{−cδ²}) to the paired directions: c ≈ 13, G ≈ 0.14 (checks at δ = 0.1). Structured Euler-factor twists
  at K = 126 through the kernel k (rs_defect.py tw:p:x, rs_kavg.py): η −0.113 … −0.073, p = 2 φ = π/2 −0.045 … −0.029,
  p = 3 φ = 2π/3 −0.033 … −0.007, p = 5 level, against the subtorus: no second ridge; the special points are lower.
- First-order coefficient table (rs_ktable.py): negative part ≈ 10% of the total and growing with K (−0.016 … −0.026
  at K = 126, −0.047 … −0.069 at K = 1000), held by relations with the number 1; "sup ≤ subtorus + 2 × negative part"
  is not K-independent at first order.
- Harmonics (rs_harm_table.py, K = 69 … 399): D − 2 second/first ≈ 0.21 from K = 126 on (peak at L − 4θ′ ≈ −0.8),
  third 0.065–0.076; a₂ flipped has a second harmonic at L − 4θ′ ≈ −1.9 growing to 0.165. Concession cost per unit
  width ∝ m^{−3}, so all harmonics go at O(W N log² N), windows growing like m for defects.
- C-sum at the chain's probes (rs_pern2.py, K = 399, 120 configurations): α = 1.06 reproduces Round 63 (n = 1
  +0.045 ± 0.017); through the kernel +0.036 ± 0.023, +0.024 ± 0.022, +0.005 ± 0.019 at L − 2θ′ = 1.54, 2, 4; the
  n = 1 part falls (paired −0.053 ± 0.020 to L − 2θ′ = 4). Residual ≈ +0.025 ± 0.009 away from the spike, in n ≤ 16;
  n > 16 zero within ± 0.003. Round 63's head-design errors rechecked over head means: unchanged.

## Round 70 (2026-12-10, user: 开始吧 — NA_loc near the Bragg windows; coset climb): rs_maier.md §28
- The chain needs NA_loc only in the content range T < x, for windows below T: L − 2θ′(t_j) > log 2π. The Gram
  resonance (L − 2θ′ ≤ 0.5) never enters except through the tail of e^{−2abs(τ)}; a compactly supported kernel k
  (k ≥ 1 on [0, log 2]) removes that and keeps Lemma 1, positivity, the error term and Montgomery's range.
- Harmonics m ≥ 2 conceded: cost O(W N log² N) through Lemmas 3, 5, 6 (sketch). α = 1.06 (old standard probe) is
  below the needed range at K ≤ 399; use fixed L − 2θ′ instead.
- Coset climb K = 126 (rs_cosetclimb.py): gains on 32 climbing draws are noise; on fresh draws the climbed cosets are
  0.012–0.035 below the subtorus (from near it) and at the T^K level (from random twists). Paired random directions
  (rs_cosetdir.py, 12 directions): every one goes down at every α; ε = 0.4: −0.122 ± 0.009 at α = 1.25. The subtorus
  is a local maximum of the coset energy; nothing above it found.

## Round 69 (2026-12-10, pasted note: D − 2 as the constant-flipped ζ, cutoff for small-n defects): rs_maier.md §27
- P(abs D < 1) ≈ 0.38–0.39 for K = 126 … 10⁴ (rs_dsmall.py). Count along the a₁ path falls (0.903 → 0.828): the
  excess is coherence, energy only (rs_defect.py, paired f across variants).
- K = 126: a₁ excess only at α ≤ 1.04 (+0.51 at α = 1 for a₁ = −1), quadratic from 0, deficit at α = 1.06 … 1.5;
  a₂, a₃, a₅, a₁₇ defects and the turned tail: no excess at α ≥ 1. Partial heads: ∝ M/K. a₁ … a₄ random: peak α ≈ 0.9.
- K = 69 … 399: D − 2 at α = 1 = 0.205 (θ′ − 2.33) n₀; fixed width in L (≈ 0.3 above, ≈ 1 below 2θ′); deficit beyond
  2θ′ + 0.7; a₂ flipped peaks below α = 1; second harmonic at α = 2 grows (0.002 … 0.095).
- Proposal written: concede L-windows around the Gram harmonics (cost O(N log² N log N_def), shells near α = j weigh
  j^{−2}) instead of cutting the family; then the Round 68 routes meet no Gram-dominated members at the other L.

## Round 68 (2026-12-10, pasted note: frequency-decaying bound, scaled variables, a² = bc and the exact head): rs_maier.md §26
- Correction: the subtorus offset is ratio − 1 (0.217 … 0.172 at K = 126), not log ratio; first order 19–63% high.
- a² = bc was in the sum (−1 to −2%). First-order total = 0.0089 H_K² (K = 69 … 1000) while the ratio stays flat.
- Exact head (rs_headexact.py: head multiplicative or independent by Monte Carlo, tail Gaussian, 1-D integral for
  E log abs(m + Z)): matches the measured head curves at K = 69, 126, 199 within 0.005, the α-trend, and closes the
  §25.2 gap (unit modulus of n ≤ 6). K = 10³, 10⁴: total ≈ 1.22–1.24, small heads dip to 0.95, 0.91.
- T (n₀ = 16) ≈ 0.045–0.05 up to K = 1000, then 0.17 (10⁴) … 5.1 (10¹²): κ of relations among small numbers → −10
  (merged limit ν = 1). Predicted coherent tail C-sum crosses 1.8 near K ≈ 3·10⁷. Lemma 2.3 as stated is false for
  large K; the old inference "signed cut ⇒ small squares" was wrong. κ_∞(ν; α) ∈ [−10.5, +1.4], extreme at ν = 1.
- Fixes and their costs written in rs_maier.md §26.7 and step2_lemma.md: head n₀ ≳ K/(log K)² (then (B) meets
  Gram-dominated heads, D − 2), or projecting the atoms out (needs sup over cosets of the coset mean).

## Round 67 (2026-12-10, pasted note: count via expected log-modulus, log³, α-dependent radius): rs_maier.md §25
- Non-circular Gaussian E log abs(Z) formula verified (principal axes). Local model: σ²(y) = Σ(2/n)cosh(2ω_n y), p = Σ 2/n;
  band share ℓ′(Y)/θ′ matches measured counts within 1–4% (gap ≍ ζ(2)/H², shrinking with K) — rs_plcount.py.
- Fourth order (rs_kcount.py): explicit κ_count(a,b,c,d; α). Summed over 6973 relations at K = 126: predicted
  log(count ratio) 0.26–0.28 vs measured 0.16–0.20; reproduces negative smallest relations, cut ≈ K/7–K/5, more
  negative small relations at larger α. Single relations at K = 199: 0.66–1.37, trends as in the amplified runs.
- step2_lemma.md: radius may shrink like 1/α (log(6α)), not with K; log³ of Shiu likely absorbed by 1/H⁴.

## Round 66 (2026-12-10, pasted note: step-3 interface, atoms + continuous, DFT, count vs energy): rs_maier.md §24
- step2_lemma.md: interface condition for step 3 (RMS stability radius independent of K; ball constant c₀ = √(2π/e));
  Lemma 2.2's spectral measure split into atoms (Lemma 2.3) and a continuous part (Shiu-type short-interval counting,
  needs only a bounded kernel).
- 4D DFT on a 3⁴ phase grid (rs_r4dft.py): per-background relation coefficient fluctuates ≈ 500× its expected mean
  at true amplitude (near-merging zeros); single relations cannot be measured. Bands [x, 2x] (rs_band.py) hold too
  few relations. Both abandoned after smoke tests.
- Count vs energy (rs_multcompare.py with α option, K = 126): 58–96% of the subtorus energy offset is the count of
  zeros near the line, smooth in α; the per-zero part peaks at α ≈ 1.06 and fades by 2.5. The formula for 𝒦 starts
  from the count response (one-point Kac–Rice, no phases).

## Round 65 (2026-12-10, pasted plan: two lines, R₄ measurement and lemmas 2.0–2.2): rs_maier.md §23, step2_lemma.md
- step2_lemma.md: Lemma 2.0 written as a full reduction (Herbst + tail volume, C = 3C_B + 6(b/n_z)(K − n₀)log(π/r),
  no head entropy); Lemma 2.1 with its error bound; Lemma 2.2 in spectral form for the partition-averaged energy,
  conditional on a density bound of the tail-gradient spectral measure near 0; NA_loc control with two piece lengths.
- Prediction written before measuring: single-relation response peaked at α ≈ k ± ω/θ′ (Gram peaks). Measured
  (rs_r4.py, K = 199, three relations, three amplifications each): wrong; responses smooth in α, mostly positive;
  not yet quartic (κ falls with ε). Next: common backgrounds across ε.
- Seed bug: the first launch passed "92.71" as an integer seed; all R₄ lanes died at once and were relaunched.
- K = 399 φ₁ sweeps (3 heads): −4.1 … +2.5, −7.5 … +5.0, −3.0 … +3.8%: same size as K = 199, no shrinkage visible.

## Round 64 (2026-12-10, pasted note: worst head, 4-mode model for 𝒦, more α, error bars): rs_maier.md §22
- φ₁ sweep (K = 199, 3 heads × 16 values × 16 tails): E[PE | h] moves 3–6% with the Gram phase alone.
- Head climbs (rs_headclimb.py, 3 starts): +7.7%, +7.8%, +8.7% over random heads on fresh tails (training showed
  ≈ 11%; half over-fitting); template overlap typical (0.60–0.66 vs median 0.64). Worst head found ≈ 1.08 × mean.
- Cut vs α (K = 199): N_min ≈ K/8 (1.06), K/12 (1.25), K/2 (1.5), and at α = 2 negative shares for small and middle
  relations: 𝒦 changes sign; the 1/N-with-cut description holds for α ≤ 1.25 only.
- Error bars added: fixed-head ρ_E 1.29 ± 0.10 (K = 399) vs 1.09 ± 0.09 (K = 599), not a K-dependence.
- step2_lemma.md: 4-mode + Gaussian background model for 𝒦 with two numerical checks (amplified modes; band
  experiment); worst-head data in Lemma 2.0.

## Round 63 (2026-12-10, pasted notes: fixed heads, step 2 as lemmas 2.0–2.4, mixed relations, cut vs λ; user: 具体做什么由你决定): rs_maier.md §21, step2_lemma.md
- Fixed heads (rs_headfix.py, 8 heads × 40 tails, independent phases): with the head (n ≤ 16) fixed the tail part
  of the C-sum is 0 ± 0.003 at K = 399 and 599 (mixed and pure-tail relations together); all of the C-sum sits in
  n ≤ 16. E[PE | h] varies ± 2% (399), ± 1% (599). ρ_E: 1.44 → 1.29 (399), 1.10 → 1.09 (599).
- Correction: ρ_E at K = 599 is 1.10 ± 0.09 here against 1.48 ± 0.15 in Round 62; "ρ_E − 1 ∝ K" withdrawn.
- Split by n (rs_pern.py, K = 399): the C-sum is n = 1 (+0.068 ± 0.021 of +0.072 at c = 2), the Gram term a_1 e^{iθ};
  the near-resonant n = 9 / 13 give nothing. My near-resonance guess was wrong.
- Cut vs λ (rs_multhead.py at c = 1.6 and 2.4, K = 199): same shares, cut 20 and 24: not the piece window. Cut
  moves with α (≈ K/8 at α = 1.06, ≈ K/2 at α = 1.5): the response of the zeros at L.
- Not done: partition-origin averaging as a test (mean C-sum independent of s by stationarity); a separate
  mixed-relation design (the tail part, which contains them, is already ≈ 0).
- step2_lemma.md drafted: lemmas 2.0–2.4 with changes (mixed relations with two tail numbers do not oscillate and
  belong to 2.3; s-averaging as a device needs two piece lengths to still control NA_loc).

## Round 62 (2026-12-10, pasted note: "the signal lives on the subtorus"; user: may use more CPU and GPU): rs_maier.md §20
- The note's premise was wrong: the K = 399 signal is on independent phases (T^K). My Round 61 report had not
  labelled the class. Its reverse logic was right: on the subtorus exact relations are constant, no energy variance.
- Coset test (rs_coset.py, K = 399, 80 × 4): ρ_Λ (exact relations) +0.18 ± 0.08 of ρ_E − 1 ≈ 0.28 at α = 1.06; the
  C-sum between points of one coset ≈ 0 (+0.009 ± 0.009). Energy excess mostly exact relations, C-sum not.
- Growth (independent, α = 1.06): ρ_E 1.13, 1.17, 1.32, 1.48 at K = 199, 299, 399, 599 (∝ K^{1.1}): shared part
  ≈ 3% of E PE at fixed relative size. C-sum 0.04, 0.08, 0.05, 0.08: not growing, ≤ 1/20 of the limit.
- Multiplicative class: ρ_E ≈ 1 at every K; C-sum 0.07 → 0.28, equal across configurations: common structure of the
  aligned relations, in the quadrature part of A_n; the Λ-gradient itself vanishes on the subtorus.
- Threat with a size: if the smallest relations keep coefficients ≈ 0.01 X̂₀ independent of K, their coherent
  gradient reaches the self-bounding allowance near K ≈ 1e5. Cure: condition on the first ≈ 16 coefficients; test
  next (fixed head, ρ_E should fall to ≈ 1).
- Speed: four processes × 2 threads in parallel; GPU (RTX 4060 Laptop) not used, its FP64 is 1/64 of FP32 and the
  phases need double precision.
- Image the user showed (Zhihu "复杂动力学系统谱特点AI提示词"): a generic six-step prompt checklist (scale, structure,
  measure, normalization, consistency audit, spectrum); overlaps with what we do, no mathematical content.

## Round 61 (2026-12-10, user: 开始吧; pasted suggestions, 只是建议: replicate, profile, c = 2.2, regression first): rs_maier.md §19
- Two-level zero scan (rs_piecestate.ChunkModel): 0.08 s instead of 5.8 s at K = 399; must use numpy's actual
  arange step (t + 0.004) − t, else the grids drift 6e-5 apart. Z agrees to ≤ 3e-10, marks identical.
- Defect found by the regression: abs(F) < 1e-8 sits at the rounding floor at t = 1e6 and dropped 1.0% of the real
  zeros at random at K = 399 (811 of 79 264; PE −0.3% on average, up to −1.5%); none at K ≤ 126, 1 in 35 264 at
  K = 199. Fixed: root_tol(t) = max(1e-8, 1e-12 t). All K = 399 results before Round 61 carry this.
- Newton only on candidates still moving (step ≥ max(1e-9, 1e-15 t)): zeros_fixed 0.59 s instead of 2.81 s at
  K = 399; identical lists on 80 configurations, stable under 1e-10 perturbations. A few nearly double roots are
  ill-conditioned (gradient differs up to 18% between scans, PE 0.3%).
- Replication at K = 399 (rs_csumprofile.py, 150 fresh configurations, c = 2 and 2.2): C-sum at α = 1.06
  +0.052 ± 0.024 and +0.102 ± 0.026 (combined with Round 60: +0.08 ± 0.015), at large D only; cross-configuration
  control zero; ρ_E 1.27–1.40 at both α. Real, long-range, not λ-resonance (persists at c = 2.2), not common
  structure. Possibly ∝ K (limit near K ≈ 1e4 if so). Next: coset ANOVA (exact Λ or approximate relations) and the
  K-dependence at 199 … 599.
- User asked why so slow and whether C would help: after the scan and Newton fixes the remaining time is mostly
  BLAS matrix products; numba (installed) is the option if needed, MSVC exists but is not on PATH.

## Round 60 (2026-12-10, pasted note: two normalizations, perturbation decay, multiplicative head): rs_maier.md §18
- The note swapped the per-zero values (my Round 59 report did not label them): per zero near the line independent
  0.833, multiplicative 0.959, ζ 0.811. On the subtorus both count and per-zero energy rise; ζ's excess is the count.
- Lemma: the Fourier coefficients of the piece energy on Λ are real (mirror symmetry u → −u with a → ā), so the
  single-mode imaginary part must vanish (measured −0.0035 ± 0.0038 n_z).
- Perturbation decay (rs_multperturb.py): offset ∝ e^{−s r²/2} with s = 6.0, 6.5, 6.5, 7.5 at K = 69, 126, 199, 399
  (α = 1.06; α = 1.5: 7.5, 7.5, 8, 8): carried by the lowest relations ab = cd, a² = bc (abs(j)² = 4, 6).
- Multiplicative head (rs_multhead.py): share(M) nearly a function of M/K (0 at 0.1, 0.40 at 0.35, 0.82 at 0.75);
  fits relations ab = cd weighted 1/N with a cut N_min = 8, 16, 32 at K = 69, 126, 199 (≈ K/7); the smallest
  relations carry −7 ± 4%. Equal weights ruled out. Squares then fall like 1/K: no plateau from these relations.
- Phase drift (rs_phasevel.py, K = 126): real fraction = 1 + v + e exactly up to ends; v = −0.433, −0.397, −0.355
  (indep, mult, ζ), extra crossings e = 0.091, 0.158, 0.355. The Euler product does not remove zeros of f right of
  the line; it makes them shallow (heuristic).
- K = 399: offset ratio 1.42 / 1.25; C-sum +0.095 ± 0.037 (K = 126, 199: +0.030, +0.021), ρ_E 1.34 ± 0.19 at
  α = 1.06. A weak cross-piece signal not explained by the low-order relations; C(D) profile needed [Open].
- Proof: condition on the first n₀ coefficients (n₀ ≈ 16, or K/log K for safety); step 2 then = bound on
  E[PE | head] over heads with χ > 0 plus the tilted self-bounding inequality in the remaining phases.
- Runtime: at K = 399 one configuration takes ≈ 8 s, almost all in the zero scan (2·10⁸ complex exponentials on one
  core); a two-level grid (block starts × offsets, one matrix product) would remove most of it.

## Round 59 (2026-12-10, pasted observation: ζ lies on the multiplicative subtorus): rs_maier.md §17
- Exact: completely multiplicative phases times a global phase form the subtorus Λ^⊥ where all invariants
  Σ j = 0, Π m^{j_m} = 1 vanish (ζ, its windows, the templates). PE = K Σ_{j∈Λ} X̂_j e^{ij·φ} + oscillating, so the
  shared part is constant on cosets of Λ^⊥, and E_{Λ^⊥} PE − E PE = K Σ_{Λ∖0} X̂_j.
- rs_multcompare.py (400, 400, 300 per class): E PE on the subtorus = 1.32, 1.36, 1.40 × T^K at α = 1.06 and
  1.23, 1.22, 1.24 at α = 1.5 (K = 40, 69, 126), flat in n₀ units; real-zero fraction +0.105 at every K (same
  covariance, so a higher-moment effect); spread and ρ_E as on T^K.
- rs_zetawin.py (140 windows, K = 90–159): all zeros real; PE/n₀ = 0.811 ± 0.006 and 0.749 ± 0.005, i.e. at the
  subtorus level in n₀ units, but per zero the quietest (0.811 vs 0.833 indep, 0.959 mult). ζ's excess is its
  zero count. No K trend.
- One mode, 300 pairs: Re c₁ = (−0.0009 ± 0.0016) n_z, Im c₁ = (−0.0035 ± 0.0038) n_z. With ρ_E ≈ 1 the 40% offset
  must be spread over ≳ K/2 points of Λ.
- rs_multgrad.py: in the prime coordinates abs(Vg)² ≈ 0.5 abs(g)² at subtorus points (components on multiples of p
  cancel 4–6×), R_× = 83–157 below T^K's 141–214. My guess of a log log K loss was wrong.
- Plan: (1) right, §16.3(iii) corrected; (2) right, a constant for the T^K argument (tilts cannot be drawn there,
  the volume bound covers it, no Kronecker–Weyl needed); left: the gradient plateau, harmless if the spreading
  persists and the carrying modes have abs(j)² ≪ 1300 α²; (3) possible (no shared modes, smaller b) but the
  Gaussian step-1 inputs fail there and needles capture the tilts from log K ≈ 80 α^{1.5}; kept on T^K.

## Round 58 (2026-12-10, pasted heuristic: parity, unit modulus, resonances; user: 继续): rs_maier.md §16
- Test of the heuristic (rs_ycorr2.py, K = 69, 126, 399): gradient cross-piece sums ≈ 0 ± 0.3 for unimodular AND
  complex Gaussian coefficients (no tail); energy variance ratio ρ_E: unimodular 1.52, 1.20, 0.93, Gaussian 3.77,
  5.84, 12.68 = 1 + (0.57–0.77) K ζ(2)/H_K² as predicted, 78% from n ≤ 3. So unit modulus keeps the energies
  independent; the gradient correlations decay for any law because the φ_n-derivative kills the j_n = 0 mode.
- Exact non-oscillating modes: Σ j_m = 0 and Π m^{j_m} = 1 (1·4 = 2·2, 1·6 = 2·3, ...), shared by all pieces even for
  unit modulus, the mn = kl terms of the fourth moment; zero at templates. Paired test (rs_resmode.py): no effect
  beyond ±0.02 in PE/n_z, heuristic ≈ 0.017, undecided. Possible asymptotic threat (cK/H⁴ tail), invisible at K ≤ 399.

## Round 57 (2026-12-10, pasted note: dimension of the cutoff, local cap, step 2 as a tilted mean and as decay of correlations): rs_maier.md §15
- Partial needles (rs_partialneedle.py, K = 126, 199, 399): needle phases on n ≤ M only keep 7–25% of the excess at
  M ≈ 2–4√K and 24–45% at M = 0.6 K, not growing with K at fixed M/√K; on n > M only: gone. The needle needs nearly
  all coefficients (head collapses, tail must cancel; random tail = noise of variance log(K/M)). Volume e^{−cK}:
  the §14.3 threshold stands. Cutoff defined by the head overlap with M ≍ K (0.1–0.8 K): fits.
- Local cap: right in magnitude; under Herbst's tilts Φ sits ≈ 0.9% above the mean, so (Φ − c)₊ is not a few sd for
  large K; not needed given volume e^{−cK}; kept as an alternative.
- Step 2 as a tilted mean: E_λ[χ² Q_arith] ≤ C E_λ[χ² Σ abs(Y)²].
- Correlations (rs_ycorr.py): random phases C(D)/C(0) = 0 ± 0.02 for every D ≥ 1, total within ±0.3, flat in K;
  needles: plateau 0.03–0.13 (n ≤ 3: 0.1–0.4) to D ≈ 80, totals ∝ K (12.9 at K = 399). Step 2 = no plateau.
- Out of the needle (K = 199): Q_arith/Q_cont at the random level from η ≈ 0.1–0.2, before the energy excess
  (η ≈ 0.3); 4Q loose only for η < 0.1.

## Round 56 (2026-12-10, pasted note: Γ stability, step 1 as a file, two tests for step 2): rs_maier.md §14, step1_lemma.md
- step1_lemma.md: step 1 as statements, proved (A1–A6) / argument + numerics (B1–B5) / missing (C1–C4).
- Γ scan K = 40 … 399, α = 1 … 16 (rs_weighted2.py): 1.22–1.44 at α ≤ 2, no growth with K; noisy at α ≥ 8.
- Zero-finder bug: real pairs closer than the 0.004 grid lost one zero (V_J = 8.6e6 at t = 1e5); partner search in
  rs_piecestate.zeros_fixed.
- Test 2 checked: ∂_n PE = −2 Re(i a_n n^{−1/2} A_n) exactly (1e-15); |∇PE|² ≤ 4Q = 4(Q_cont + Q_arith);
  Titchmarsh 4.11 sign as in the note. Q_arith/Q_cont: random 0.1–0.4, needle 1.1 → 15 for K = 40 → 399 (≈ K^{1.1}),
  81–96% at n ≤ 3 (n = 1 first); but the true gradient at the needle is only 1/30–1/7 of 4Q (quadrature).
- Test 1: needle centre total/within in the random range at every K; template direction share small (ridge);
  flanks: half-width η ≈ 0.15–0.3, R ≈ 2×, total/within ≈ 1.3, gradient points back weakly (cos 0.1–0.2).
- Structure: Herbst + volume contradict a fixed-width needle only for log K ≳ 1e4 α³; so needles must be cut out
  (step 0: Φ̃ = χΦ, transition width ≳ 0.25–0.35 √K/α), and steps 1–2 are needed only where χ > 0. Step 2 there:
  Q_arith ≤ C Σ abs(Y)².

## Round 55 (2026-12-10, pasted note: three corrections and two withdrawn opinions): within_piece.md §3, §3.5, rs_weighted.py
- Local limit theorem: "abs(A_n ξ) ≍ abs(ξ) for all but three n" was false (direction (0,0,1): ω_n² ≈ 0 for n in
  (K/e, K]). Rewritten with three ranges of ξ in scaled coordinates; the note's fixed small n (2..20) only give
  integrability at infinity, since in scaled coordinates they are nearly coplanar for large θ' (v_n ≈ 1); the
  uniform bound comes from the quadratic range of the large n (v in [0, ½] non-degenerate).
- Small slopes also come from stretches of small amplitude abs(f) (normal spacing, singles); covered by Lemma W in its
  Σ abs(c_γ)² form, finite on average (extra factor abs(y)); a small-value question pointwise.
- Herbst needs the abs(W̃_J)²-weighted mean. rs_weighted.py (smooth cos² pieces, gradient checked): Γ = 1.30–1.46
  at α = 1, 1.06, 1.5, 2, 2.5, 4 (integer α not special). Pair pieces: abs(W)² ×1.25–1.76, V ×1.9–16, but the
  pair split explains only 0.05–0.12 of Γ − 1; outside pairs the phase-free diagonal gives the same Γ (1.15–1.25), and
  dividing by the zero count c_J removes it (0.89–0.94): the coupling is the count. Herbst's λ* = 2/b is
  0.002–0.067/sd(PE), a PE shift of ≤ 1%; tilts of 8–730 λ* (PE/n_z +5% to +75%): nothing changes up to +25%,
  Hw ×1.5–1.8 and Γ up to 2 at +40–75%, close pairs +40% at most. b ≈ 230–350 α² m.
- My guess that the phase-coherent Hilbert cross terms caused Γ > 1 was wrong (the diagonal shows the same Γ).

## Round 54 (2026-12-10, user: 可以，继续): within_piece.md, rs_pairs.py
- Step 1 written. Lemma H (Hilbert inequality for Σ_n n^{−1} abs(Σ x_k n^{−iγ_k})², complete n-sum, Montgomery–Vaughan),
  Lemma W and Corollary W: V_J ≤ C α² m_J for real r₀-separated zeros with slopes ≥ κ typical, any coefficients.
- Small slopes = close pairs. Lemma C: the pair's gradient as a divided difference of h'∂_nF/Q, bounded through the
  merger; Corollary C with constants (real 12, complex 48); Lemma W′ splits a piece into singles, pairs, clusters.
  Complex pairs share the weight G_J(x)w(Ly), so G_J need not be holomorphic.
- Proposition K (Gaussian Kac–Rice, argument): unmerged mean infinite (log), merged mean C α²(1 + log α) m_J; the
  F''² in the pair density cancels the 1/c² of the pair size; triples are lower order (L⁶/F'''² × L^{−5}).
- rs_pairs.py (t = 30200 and 10⁵): Rice real fraction 0.668/0.657 vs 0.648/0.640; pair gradient vs quadratic model
  0.3–8 % (median); merged mean 13–18 units at both heights, about +2 units per doubling of α to α = 8; unmerged
  21 vs 71. Curvature of close pairs: small values rarer than Gaussian. Mean dominated by complex pairs in the
  taper band and pairs with 1 ≤ L abs(d) < 4.
- Bookkeeping now N log²N (log log N)³. Left in step 1: local limit theorem for uniform phases, tilted measures,
  clusters ≥ 3.

## Round 53 (2026-12-10, user: 注意我发的东西你可以参考，如果你觉得你的更好可以你来改 + pasted note): rs_maier.md §13
- α² bookkeeping: NA_loc loss C α² log(αm) → NA loss ∝ α log(αm) → |S(N)| ≪ N log²N (log log N)² via the §9 layers
  (not "eats the ε"); Goldston–Suriajaya's Theorem 8 would give only (log N)^{7/3}.
- Within-piece inequality: Hilbert inequality in the zeros, coefficient-free; at needles 1–2.7× random. The
  cross-piece ratio goes up to 2.3 at needles: locking near templates. Contour form adopted for the small slopes.

## Round 52 (2026-12-10, user: 可以，继续): rs_maier.md §12, rs_selfbound3.py
- Self-bounding ratio for the bridgeable cutoff energy (complex zeros, C0 term): mean about 230 α² m, flat for
  K = 40, 69, 126, tail shrinking, pieces incoherent (R/R_d ≈ 1), no rise under tilting. 15× the |Z'|-weighted
  value because small-|F'| zeros now count fully; soft pieces do not change it.

## Round 51 (2026-12-10, pasted note: e^{iLs} grows off the axis): rs_maier.md §11, rs_complexzeros.py
- Right: §10.1's contour at 2/log log t only works for α < (1/8) log log t (the note forgot the perimeter √t).
- Fix adopted: contour at distance 1/L; RH gives abs(ζ) ≥ t^{−A} there with A absolute; more RS terms; Rouché;
  energy with the cutoff w(L Im ρ). Without the cutoff the family energy explodes (up to 10⁸ n₀ at α = 3).
- mpmath check: the reference zeros are accurate to about 1e-5; C0 cuts the model error by about 2000.

## Round 50 (2026-12-10, pasted note: add step 4, the bridge from sums to zeros): rs_maier.md §10, rs_bridge.py
- Two bridges. Model ↔ ζ: bare main sum is off by 0.2–0.9 of the random level in zero-sum energy at t ≤ 10⁴;
  with the C0 correction the zeros agree to 5e-7 (partly circular: the reference zeros are RS-computed) and the
  argument principle closes it with crude bounds (remainder t^{−3/4}).
- Smoothing: |Z'|-weights would need small-value control of ζ'(ρ); the Im-weighted W̃ (complex zeros near
  the line) equals the true sum for ζ under RH. Plan: redo steps 1–3 for {unimodular sum + C0} with that W̃.

## Round 49 (2026-12-10, user: 可以 — write the near-template half as a theorem): needle_theorem.md, rs_needle_check.py
- Proved: collapse F = 2Z(τ − τ0) cos Θ + O(K^{−1/2}); zeros of the main part = regular points ∪ shifted ζ-zeros;
  explicit regular-family energy ≍ log K · n₀ (formula matches t = 10⁶ within 5 %).
- The lower bound for the needle itself needs ζ's half of the zeros not to cancel the regular half: only a
  dichotomy is provable (needle aligned, or ζ's own zeros at height ~√t aligned), and even that needs Lemma P_N
  (the actual zeros differ from the idealised ones by little in energy). Lemma P_N meets small values of ζ near its
  zeros (negative moments of ζ'(ρ)): open. Numerically the error is 0.29 n₀ → 0.16 n₀ from 10⁵ to 10⁶.
- Side result only; not on the path of the task (which needs the far-from-template half).

## Round 48 (2026-12-09, user: 下面我说点东西你想一下，如果觉得不好可以改 + three pasted ideas): rs_maier.md §9, rs_templates.py, rs_walkout.py
- Lerch collapses e(λn) n^{iτ0} make no needle; character templates with the unimodular patch are weaker than
  ζ's; randomising the gcd > 1 positions removes them. Templates = Hardy-Z-form collapses.
- Walking out from the needle and re-climbing: no ridge; plateau 2.4–2.6 flat for K = 40…399; near-needle
  climbs 2.6–3.1 and stay near; small n carry the needle (n ≤ 0.1K random kills it, top 20 % random does not).
- c = 3: nothing changes measurably. R rewritten as R′ (closeness on n ≤ C√K).

## Round 47 (2026-12-09, user: 证刚性猜想 R 吗？现在手上的数据对于 R 你有什么想法): rs_maier.md §8, rs_rtest.py
- Climbed maxima (PẼ ≈ 2× random, flat from K = 40 to 126) are as far from templates as random phases.
- The overlap ρ is too coarse (ζ window 0.66–0.79, no needle effect); R needs a closeness measure counting
  almost all terms, and τ0 restricted to within O(K) of the window.
- With that, R implies NA_loc for ζ, so it is at least as hard as the task. Near-template half looks provable.

## Round 46 (2026-12-09, user: 下载并检验; 下载多少都可以): rs_maier.md §7, rs_hiary.py, hiary_zeros/
- Odlyzko's server times out from here; used Hiary's data (people.math.osu.edu/hiary.1/amortized.html): first
  2 MB of each of 17 files, about 174 000 real zeros per height T = 10¹², …, 10²⁸.
- Gram harmonic r = 1: A₁ (log T)² = 1.08 ± 0.18, no clear trend over 16 orders of magnitude (the note's law,
  constant about 1); r = 2, 3 pure noise.
- Piece level at every r, and piece energy over α ∈ [1, 3]: random level at every height (0.95–1.05, the size
  of the noise). No local alignment and no needle-like structure in the real zeros up to 10²⁸.

## Round 45 (2026-12-09, pasted note only: Gram-harmonic mechanism via Gaussian S, proposed test): rs_maier.md §6, rs_gram.py
- Window-level Gram alignment of the ζ model at r = 1: A₁ ≈ 1.4–1.7 (log t)^{−2} (0.0187, 0.0112, 0.0068 at
  10⁴, 10⁵, 10⁶; real zeros 0.022–0.033 near 10³–10⁴); r ≥ 2 below noise. The note's prediction holds there.
- Its order random < ζ fails: random classes are ~3× ζ at r = 1 (arg f drifts, coarser lattice).
- Piece level (what the task needs) is at the random level for ζ at every r; only the needle grows.
- The mechanism restates the claim at the zeros (e^{2πirS(γ_k)} = e^{−2irθ(γ_k)}); its decoupling gap is the
  arrangement problem itself. Its needle explanation via the boundary term is off (corrected in §6).

## Round 44 (2026-12-09, user: 那就去解零点排序，放在第一位; pasted critique of the volume step): rs_maier.md §5, rs_resonant.py, rs_resonant2.py
- The critique's suggested check (resonant points, all p^{−it} ≈ 1) finds a needle. a_n = n^{iτ0} with τ0
  just below the window makes the sum ζ(½+iu) at low heights; half the zeros become a regular family; excess
  piece energy ≈ 0.15 (log K/α) n₀ (measured 0.41 / 0.65 / 0.86 at 10⁴ / 10⁵ / 10⁶; formula 0.79 at 10⁶).
- So the torus conjecture (LEDGER 3.5) and its weak form are false. (T) and the self-bounding route fail
  asymptotically (contradiction at log K ≈ 400 with C ≈ 15). The volume lemma itself is fine.
- ζ avoids these needles: RH ⟹ Lindelöf ⟹ Σ_{n≤K} n^{−1/2−iτ0} ≪ t^ε, while a needle needs ≈ 2√K. Bohr-type
  small-prime resonance makes no needle (y ≤ 100 at K = 399 looks random); random ±1 multiplicative signs
  neither.
- New target: Conjecture R (rigidity, LEDGER 3.6): large alignment forces a large overlap with an
  L-function template. Open.

## Round 43 (2026-12-09, user: 先试一下maier，用sonnet子代理查东西，你证明(log N)^(3−ε)): rs_maier.md §1–4, rs_maier.py, rs_selfbound.py, rs_selfbound2.py
- Three Sonnet agents (small primes vs zeros; novelty; probability tools). GS Theorem 8 with
  ℒ = (log x)^{2−ε} is the weak version at the level of 𝓕 (checked against the text); even o(log³) needs
  their conjecture (27). Barrier theorem and Theorem AA look new (checked against GS 2023 only;
  Round 73 check in lit_check.md); NA′ is not a corollary of their Theorem 8.
- Maier test: low-dominated pieces carry their share of the energy in all three classes, ζ included; only a
  mild excess at α = 1 (the Gram resonance), predicted by the low part. Nothing arithmetic to split off in
  typical windows.
- Correction to Round 42 §5: a per-piece bound m^{−C} is not enough; the localized basis covers only
  n ≳ 0.4cK.
- Entropy route: if |∇PẼ|² ≤ C α² m PẼ (on average under tilting), Herbst gives (T) at speed K. Measured
  R̃ = 12–16, flat in t and α, no cross-piece coherence. Round 44 shows it cannot hold uniformly in K.
- (log N)^{3−ε} not proved.

## Ledger (2026-12-09, user: 先整理, then 先只给自己): LEDGER.md
- Internal consolidation, not for others: every result with its rigor label and source file, closed routes,
  open statements ordered by strength, numbers worth keeping, mistakes fixed, file map. Read it first when
  resuming.

## Round 42 (2026-12-09, user: 继续 — the weak version): rs_weak.md, rs_piececorr.py
- Weak target: NA_loc with loss (log t)^{1−ε} ⟹ |S(N)| ≪ N(log N)^{3−ε} (Round 21 carries the loss linearly);
  in pieces: PE ≤ C n m^{1−ε}, alignment fraction ≤ m^{−ε/2} on average.
- Reduction: cells of polynomial size η = m^{−A} are affordable (cost A K log m ≪ K m^{1−ε}), so stability is a
  polynomial-loss argument; what remains is (T_weak): P(PE ≥ n m^{1−ε}) ≤ m^{−CK} (independent heuristic gives
  e^{−K m^{1−ε}}: lots of slack).
- Data: piece energies uncorrelated (|corr| ≤ 0.01), correlation-matrix spectrum at the independent-noise level
  (1.22 vs 1.23 at K = 40; 1.44 vs 1.43 at K = 69), Var ratio 0.98/1.02: no collective mode.
- Obstacle: phase coordinates independent but global; localized coordinates local but not independent on the
  torus; Gaussian class has local independent coordinates but needles. Hybrid model plan (low unimodular +
  Gaussian localized bulk) breaks at pieces dominated by the low part: recursion M → √M with constant loss per
  level costs a power of log K, the whole margin. Open.

## Round 41 (2026-12-09, user: 你决定下一步怎么办): rs_local_global.md
- Decision: make the chain rigorous first. Found a shorter route: U* (energy form) averaged over a unit
  frequency interval = NA_loc (per window, ∫e^{−2|τ|}|W_j(L+τ)|² ≤ C₁ n_j); Lemma NA_loc ⟹ NA (partition of
  unity Σφ_j² = 1, error |E| ≪ √T log³T, partial window by zero counting); NA ⟹ task is Round 21's complete
  proof. The bilinear bookkeeping of rs_chain.md is no longer needed.
- Consequence: the conjecture (energy form) implies NA, in fact F(α) ≪ 1 on average for all α ≥ 1 — more than
  Goldston–Suriajaya's (29). It is at least as hard as that open problem; per-window arguments cannot prove
  less. The task itself is strictly weaker (Round 25); avoiding NA-strength needs cross-band directions.
- Real zeros: NA_loc ratio 1.00–1.02 mean, ≤ 1.54 max (t = 2000, 5000, 9000); snapped windows 5.5–7.1.
- A weak version would already be new: NA_loc with loss (log t)^{1−ε} gives |S(N)| ≪ N (log N)^{3−ε} under
  RH (Round 21's proof carries the loss linearly). Crude arguments lose exactly log K, the threshold.

## Round 40 (2026-12-09, user: 继续证猜想): rs_local.md, rs_local.py
- Mechanism (t = 10⁴, K = 40 pieces of length 5): in the optimum each piece is only mildly aligned
  (|W_j|²/m_j = 2.10 vs 1.00) but the piece directions agree (coherence 0.83 vs 0.16; 93 % forward).
- Per-parameter universality: with only some phases free (others random), max x ≈ 1.2–1.9 per free phase,
  equally for n ≤ 3 (1.87), n ≤ 25 (1.49), n > 3 (1.26), n > 25 (1.24): amplitude does not matter, the count does.
- Joint property: redrawing either the low or the high phases of the optimum gives x ≈ 0.8–1.1.
- Local equivalent: |W|² ≤ K Σ_j|W_j|², and Σ_j|W_j|² ≈ (1/K)Σ over the K cells near L of |W(L_c)|² (U* energy
  form, J = K). So the conjecture ⟺ (constants) piece energy Σ_j|W_j|² ≤ C n₀ for pieces of fixed length ≈ 5;
  directions irrelevant. Gap form: (arg f)' averaged over gaps cannot lock to {L/(2j) − θ'} beyond chance.
- Proof needs: (1) restricted-isometry bound for sampling matrices (fully aligned pieces ≤ 4K/m) — plausible,
  not the binding regime; (2) entropy cost ≈ y nats per piece at energy level y·m — the binding regime (optimum
  = mild boosts everywhere). Not done.

## Round 39 (2026-12-09, user: 继续 — the random-phase tail): rs_tail.md, rs_subset.py (rs_tail.py: failed tilted chains)
- (T) ⟺ (Donsker–Varadhan) λ E_ν X ≤ H(ν|μ) + C(λ) for all phase laws ν: alignment costs entropy; a cube of
  half-width η costs K log(π/η). Gaussian approximation, moments (Kac–Rice degenerates at p ≍ K/2), Lipschitz
  concentration (needs a global gradient bound = the lemma one level up) and martingales (one low phase
  re-randomises W) all stop short of x ≍ K. So (T) is the rigidity in probabilistic form, not a reduction.
- Subset simulation (levels of probability 0.1): t = 10⁴ (K = 40): log P(X > x) ≈ −x to x ≈ 20, slope
  1.16–1.31 at x ≈ 35–40 (two seeds), P ≈ e^{−46} there. t = 3·10⁴ (K = 69): slope 0.95–1.13 to x ≈ 40;
  sampler trapped near 55 (optimiser max 98), so the far end is not measured there.
- Status: proved = volume lemma, chain sketch; numerically true in the needed range = U*, stability, (T);
  unproved = (T) as an LDP at speed K and the second-order stability. Both are one conjecture:
  "each unit of alignment costs one unit of entropy".

## Round 38 (2026-12-09, user: 继续 — attack the fragile count): rs_stability.md, rs_stability.py
- Stability measured directly: maximiser of |W| (c = 2, t = 10³, 10⁴, 3·10⁴) keeps ≥ ½ of its alignment in
  100 % of random perturbations of size 0.25/α (mean 0.76–0.85), 68–99 % at 0.5/α; no trend in t.
- Fragile zeros are merging pairs (nearest gap 0.08–0.12 spacings); small-|f| zeros are NOT fragile
  (|Z'| ≈ 0.5 median; |Z'| ≈ 2|f'| since ψ' ≈ 1/y). Corrects Rounds 35–37 wording.
- Count not needed: W̃ = Σ over zeros with |Im ρ| ≤ 2y₀ of e^{iL Re ρ} φ(Im ρ) is Lipschitz through mergers
  (2e^{iLm}cos(L√(D/A)) ↔ 2e^{iLm}φ(√(|D|/A))). For ζ (RH) W̃ = W.
- Volume lemma written as a rigorous statement (rs_stability.md §1). Left: (T) tail for random phases (BDFZ
  small-deviation regime analogue) and the second-order condition (sensitivity-weighted alignment); worst case
  costs ¼ log log t, i.e. N log²N log log N; numerics show no such loss.

## Round 37 (2026-12-09, user: 那你做吧): rs_chain.md, rs_lemma.md "Round 37", rs_fragile.py, rs_multifreq.py
- Correction to Round 33: one frequency per window is not enough (a window is probed by ~√t partners at
  different frequencies; per-frequency bound + energy gives (log N)^{5/2}). Needed: Lemma U*,
  |Σ_j v_j W_I(L_j)|² ≤ C(K+J) n_I Σ|v_j|² (one frequency per cell). With it the bilinear sum is
  Σ_I ⟨v_I, X_I⟩ ≤ (Σ C(K+J)n)^{1/2}(Σ‖v_I‖²)^{1/2}, energy form on partners with cell clustering:
  |P_{T,S}| ≲ (1.7C/c)√(S/T)√(log S log T) ⇒ O(log² N). Points to write out listed in rs_chain.md §4.
- Fragile test: adversary makes < K fragile zeros (ε = 0.25: 24 at c = 2, 35 at c = 4); their alignment
  ≤ 20 vs |W*| ≈ 90–140, not growing with n₀. Supports the stability step.
- U* numerically: fixed test functions max ≈ K n₀ J; energy form ≤ 1.25 (K+J) n₀ for J = 1…80.
- Random phases: E|W|² / E n_z ≈ 1 for α ≥ 1.5 (0.97–1.17); α = 1 spike (9×) = first Gram resonance from a₁².

## Round 36 (2026-12-09, user: 有什么想法吗): rs_lemma.md "Round 36", rs_fullcount.py, rs_fullcount_geo.py
- Explicit formula: for zeta the lemma is a √log t saving beyond the RH-level bound for the twisted short sum
  Σ_{|n−x|≲x/l} Λ(n)(n/x)^{−it}, pointwise in (t, x); random model is far smaller, so plausible, but it is a
  beyond-RH prime statement. Averaging over L gives only the trivial bound (≈ 4π/c² samples per L-cell).
- RH in the model: optima lose 7–20 % of real zeros; forbidding it, random search in the all-real set still
  reaches F² = 0.10 (free 0.205, random 0.0043): RH costs the adversary ≤ 2×. Rotating Re(e^{iβ}e^{iθ}f) drops
  the count to 159–204, so the main sum is not Hermite–Biehler.
- Smoothed analysis: random perturbation supplies small-value estimates; the adversarial core shrinks to
  "zeros with small |Z'| cannot carry the alignment" (heuristic: ≲ K of them vs |W*| ≈ √(K n₀)).

## Round 35 (2026-12-09, user: 可以 — start the proof; pasted: both gaps = one small-value estimate): rs_lemma.md, rs_smallset.py
- Paste checked. Right: zeros = {e^{2iθ} f/f̄ = −1}, weight Φ' = 2θ' + 2 Im(f'/f) is wild where |f| is small, and
  the |f|²-weighted energy argument is blind there. Wrong: (1) zeros in E = {|f| < d√H_K} are ≈ (0.4–0.85)·√ε,
  not ε (a = 1, ε = 0.0086 holds 6 % of zeros): each zero of f near the line pins a zero of Z inside E; so
  ε ≈ 1/log t is needed, not (log t)^{−1/2}. (2) Not one gap: in the maximising configuration the zeros in E
  carry only 1.14–1.26× their share of W; the alignment lives where |f| is not small.
- Resonant part may be bypassed (O(1) partner windows per window and m; check against exact pair weights).
- Route for the generic part: concentration + volume. Random phases: |W|² exponential, mean 0.69 n₀, tail
  matches e^{−x} to x = 7 (3000 samples); optimum 58× mean ≈ 1.45 K × mean. If (1) P(|W|² > x·mean) ≤ Ce^{−cx}
  up to x ≍ K and (2) every a* with large |W| keeps half of it on a cube of half-width η ≈ 1/(2α), then
  (η/π)^K/2 ≤ Ce^{−c|W*|²/(4 mean)} gives |W*|² = O(K n₀). Explains the parameter count; fails in the free
  class because needle cells have measure e^{−O(K)} with |W|² ≍ n₀². Small values enter in (2) as
  "fast-moving zeros (small |Z'| = 2|f||ψ'|) carry little of W", for every unimodular a.
- Literature (abstracts): Basu–Dembo–Feldheim–Zeitouni 1709.06760 (exponential concentration of zero counts,
  stationary Gaussian, compact spectrum), Feldheim–Feldheim–Priya 2303.14808, Erdős–Turán via Soundararajan
  1802.06506 (gives only the trivial bound here), upper tails of log|ζ| (1108.5092, 2202.06799, 2403.19803);
  no lower-tail result for Dirichlet polynomials found.

## Round 34 (2026-12-09, user: 继续 — push the numerics): rs_rigidity.md "Round 34", rs_unimod.py, rs_resonance.py
- Free coefficients: the law max F² ≈ 1.2·2K/n₀ holds to t = 10⁵ (K = 126; ratio 1.14–1.23 at c = 2, 4) and for
  L = α log t, α = 1.25…3.6 (ratio 0.87–1.34); 3000 steps instead of 500 change nothing.
- But the free family has needles. a = e₁ at L = 4θ' gives F = 0.957 (Fresnel |∫₀¹ e^{is²} ds| = 0.956); two
  equal terms n, n' resonate at L = 2m(θ' − ½ log nn'). At every height up to 10²⁰ some (m, k) gives
  F² ≈ 0.05–0.1 at c = 2 (t = 10⁶: 0.36), while the law falls to 0.068 at 10²⁰. So no lemma for all
  coefficients; random and a = 1 starts never find the needles.
- ζ's class: unimodular a (K parameters) and multiplicative unimodular a (π(K)). Mean value theorem:
  Im(e^{−iφ} f) keeps ≥ (1 − 1/H_K)/2 − O(1/(c log K)) of ∫|f|² for every φ (0.383 at K = 40; optimised
  phases reach 0.36–0.37), so no few-term resonance; at L = 4θ' unimodular F² stays generic. Per class
  max F² ≈ (1.1–1.5)·(real parameters)/n₀ (2K, K, π(K)), t = 3000…10⁵.
- New target lemma: for |a_n| = 1, |Σ_{γ∈I} e^{iγL}|² ≤ C·K·n_I (gives N log²N; the multiplicative class
  would give one more log). Open core: Fourier coefficients of (f/f̄)^r, from Poisson summation over the
  zero counting function with Φ = θ + arg f.

## Round 33 (2026-12-09, user: 可以 — test my idea): rs_rigidity.md, rs_rigidity.py
- Idea: near height t, ζ's zeros come from a Riemann–Siegel sum of K ≈ √(t/2π) terms; a Fresnel window has
  ≈ 0.4 log(t/2π) times more zeros than real parameters; heuristic max alignment² ≈ parameters/zeros ≈ 3/log t
  per window, which summed over bands gives N log²N. Barrier worlds lack this structure.
- Test: Z_a = 2 Re(e^{iθ} Σ_{n≤K} a_n n^{−1/2−iτ}), a ∈ C^K free, maximise F = |Σ_{zeros} e^{iγ log x}|/max(n_z, n₀)
  at x = t^{2.3}, windows c√t. max F² ÷ (2K/n₀) ∈ [0.84, 1.54] over t = 10³, 3·10³, 10⁴ and c = 1…16
  (mostly 1.0–1.3); a = 1 and random a stay at 1/√n₀. Gradient checked; a = 1 zeros match true zeros
  (median error 0.015; close pair needs C₀).
- Status: numerical law max F² ≈ 1.2·2K/n₀, optimiser lower bounds, small t-range, one L. Next: larger t,
  designed starts, resonant x, uniform L; a lemma |Σ_{γ∈I} e^{iγL}|² ≤ C K n_I for K-term sums.

## Round 32 (2026-12-09, pasted four ideas, user: 再想想？): reweighted_world.py
- Idea 1 (zeros in arithmetic progressions): papers checked — Martin–Ng 1109.1788, Lee–Sourmelidis–Steuding–
  Suriajaya 1710.11367, Li–Radziwiłł 1208.2684 (≥ 1/3 of AP points are not zeros; the paste credited FSZ and
  "half"). All: fixed step, length → ∞, heights ≫ e^{2π/step} (the Landau side). And they concern zeros ON
  AP points (closed condition); alignment is an open condition (nudge the zeros, alignment stays). Dead end.
- Idea 2 (one world for all N): Round 8 already has a single-world tower. New, stronger: keep the REAL primes,
  weights Λ'(n) = Λ(n)(1 + δ(n) + β(n)) for prime powers n ≥ x0, δ = −2n^{−1/2} Re Σ_j (n^{iγ'_j} − n^{iγ_j})
  moving the lowest M = 954 real zeros (heights ≤ 1365) onto (2π/L)(Z + 1/8) (nudges ≤ 0.341 < lattice step
  0.410), β(n) = (2/n) Σ_j (1 − cos(ν_j log n)) cancelling the systematic term δ·(Λ − 1) produces
  (δ contains −n^{iγ_j}, the prime fluctuation contains the same oscillation; without β everything rose by ≈ 10).
  N0 = 9e6: factors 1 + δ + β ∈ [0.16, 2.48] above x0 = 1.37e4. S(N0)/N0: real 1.249 → world 9.382
  (zero-pair formula predicts +8.33); elsewhere changes match the formula (0.5N0 +0.69/+0.63, 0.8N0 +0.06/
  +0.11, 2N0/3 −2.66/−2.75), small-N residues 0.1–0.6. So integer support + all real zeros (nudged) + exact
  density + positivity do not protect the task; a proof must use Λ(p) = log p exactly (Euler product), i.e.
  zero positions to precision ≈ 1/log N. Tower → infinitely many N_k as in Round 8.
- Idea 3 (inverse theorem): steps 1–2 = Theorem T + Round 25 sign analysis; step 4 = the missing principle;
  known inverse theorems (Gowers norms, nilsequences) have o(1) precision over long ranges and do not see a
  single-point cusp (the world above changes prime counts by ~60 % in windows of length ≈ √N log N at N0/2).
- Idea 4 (AI search with fake worlds as filter): the filter is now stronger (must fail in the re-weighted
  real-prime world, so must use exact log p weights / the functional equation); data cannot tell provable
  from true. Most uncertain.

## Round 31 (2026-12-09, user: 找人类的数学直觉；platform discussions are mostly AI, so MathOverflow etc.)
- MO 444951 (Montgomery's short-interval conjecture ψ(x+h) − ψ(x) = h + O(h^{1/2}x^ε)): support = Selberg's
  mean square (almost all t) + Cramér model with Hoeffding/Borel–Cantelli; Maier forbids polylog slack, so
  the model must include small-prime divisibility (Granville). Our Round 30 split S = A (small primes) +
  N/2 + independent zero bands is that refined model, seen in data.
- MO 164874 (Σμ(n)/√n diverges; Lucia: Mellin + residue at the first zero): pointwise Ω-type statements
  come from single zeros; Ingham: M(x)/√x unbounded under LI; Gonek's conjecture (log log log x)^{5/4};
  Odlyzko–te Riele found low-zero alignment by LLL. MO 96027 (Stopple): explicit formula = uncertainty
  principle, no zero-by-zero duality.
- Literature: von Koch never improved under RH alone; Heath-Brown and Gallagher–Mueller: + pair
  correlation ⇒ o(√x log²x); Gallagher 1980: under RH outside a set of finite log measure; α > 1 only
  averaged bounds (∫_b^{b+1}F ≤ 1.3302, arXiv 2310.01913); Alternative Hypothesis papers (arXiv
  2508.10857) = human-built lattice-like zero worlds. Goldston–Suriajaya: stronger pair-correlation input
  does not push E(N) below N log²N by their method; truth likely ≈ N log log N (BSP Ω).
- Every human intuition here is probabilistic (random model, LI); in every analogous problem (von Koch,
  Montgomery's short intervals, Mertens growth) it has produced conjectures and almost-all theorems, not
  pointwise proofs. Same three-level picture as ours: conditional on pair correlation / almost all / open.

## Round 30 (2026-12-09, user: 看公式本体的函数): real_function.md, real_function.py, real_bands.npz
- Generating function Φ₂(s) = Σ ψ₂(n)n^{−s} (Egami–Matsumoto 2007: natural boundary Re s = 1 conjectured;
  Bhowmik–Schlage-Puchta 2010: conditional natural boundaries, E ≪ N log⁵N, Ω-term). Pair poles ρ + ρ'
  sit on Re s = 1. Its analytic data near Re s = 1 ⇔ Mellin averages of E(N) (the task and Round 9's
  mean square give the same (σ−1)^{−3} bound; Perron back gives only N log⁴N). No single-N leverage.
- Real S(N), N ∈ [1e5, 1e7]: singular-series part A(N) = Σ(n−1)(𝔖(n)−1) explains 88.6 % of var(S/N);
  R = S − A − N/2 (fitted c = 0.4993); real-zero pair sum explains 81.8 % (T ≤ 1e3) / 94.0 % (T ≤ 1e4) of
  var(R/N), corr 0.97. max|S|/N ≈ 2.98, max|A|/N ≈ 2.9, max|R|/N ≈ 1.0, std R/N ≈ 0.26.
- Ten height bands of the zero part: band–band corr ≤ 0.012 (adjacent), ≤ 0.001 (others); max|Z|/N = 1.039
  = independent-band null 1.037 ± 0.074, against 2.669 if all bands peaked together. Real zeros: no
  same-direction excess, no locked alternation.
- Conjecture D written down (Σ_m Z_m(N) ≤ C log²N); random-band form suggests S = A + N/2 + O(N√log N).

## Round 29 (2026-12-09, user: 那你优化一下工具？) — pushing each tool toward the needed range
- Landau–Gonek: its error is the prime count in the window of length X/T around X taken in absolute value.
  Replacing |Λ| by Λ − 1 and using RH pointwise gives ≲ T√X log²X, better than Gonek only for T < √X/log X
  where the trivial bound already wins. Reaching the random level √(T)·polylog at one X needs
  square-root cancellation of primes in every window of length X/T around X — far beyond RH, and false
  at polylog lengths: Maier 1985 (π(x + (log x)^λ) − π(x) oscillates by constant factors) gives, at some
  X, Σ_{γ ≲ X/h} X^{iγ} ≈ c√X with h = (log X)^λ, i.e. a real single-point alignment at the Gonek/positivity
  cap, heights ≈ X/polylog (α ≈ 1). So "no alignment at any single point" is false; only "no same-direction
  alignment across many bands" can hold (Maier's is one band, arithmetic, inside the singular series).
- Theorem AA's averaging window: by the Lemma Q mechanism a log-window of length ℓ gives
  𝓕_avg ≲ N(T)(1 + log T/ℓ); NA level needs ℓ ≳ log T/α = log x/α², so zeros with α near 1 need the
  full window log x. No room to shrink toward single N.
- Averaged prime pairs (MRT etc.): relative error log^{−A} vs needed log x/H — a power of x, not tunable.
- Verdict: each limit is structural (smoothed counts / averaging / log-power precision); pushing any of
  them into the range is the variance or pair-correlation conjecture. No optimization found.

## Round 28 (2026-12-09, user: 找一个能在单个点上控制零点方向、又不用控制幅度的办法)
- Known single-point phase results: Landau 1912 / Gonek 1985, Σ_{0<γ≤T} X^ρ = −(T/2π)Λ(X)
  + O(X log(2XT) loglog 3X) + O(log X min(T, X/⟨X⟩)) + O(log 2T min(T, 1/log X)); Ford–Zaharescu 2005
  ({αγ} for fixed α, density g_α, bias only when α is a rational multiple of log p/2π); Ford–
  Soundararajan–Zaharescu 2009 (discrepancy; ties to pair correlation and primes in short intervals);
  Ford–Meng–Zaharescu (several α). All fixed X, T → ∞, or uniform with an error of size X.
- [Corrected in Round 29: the first version compared with (T/2π)log T and forgot the factor X^{1/2} of
  the trivial bound X^{1/2}N(T).] Correct: the Landau–Gonek error beats the trivial bound for
  T > X^{0.754} (N = 10⁷), X^{0.681} (10¹⁰), X^{0.594} (10²⁰), i.e. above √X·polylog; at T = X it is
  0.018 (10⁷) … 7·10⁻⁹ (10²⁰) of trivial, at T = √X about 70–80× above. So it does give a single-point
  bound, but on magnitude: |Σ_{γ≤T} X^{iγ}| ≲ √X log X loglog X for every T — the same level as
  positivity; Theorem B's aligned mass M ≈ 0.3√X (678 at N = 10⁷ against a cap ≈ 8.5·10⁴) sits far
  inside. The direction signal (T/2π)Λ(X) beats the error only for T ≳ X log X loglog X (X^{1.24} …
  X^{1.11}): integer structure fixes the phases only above height X.
- Why: below height X the phases at X encode a smoothed prime count around X at scale X/T > 1; integrality
  constrains single integers (resolution < 1, heights > X). Directions across scales at X and N − X = a
  binary (Goldbach-type) correlation at square-root precision = the task.
- Other mechanisms: functional equation (Round 18: locking ↔ S(t) locked in a window; results on S(t) are
  averages over t); positivity (Round 24); GRH for L(s,χ) (a cusp spread evenly over residue classes leaves
  L-zeros unaligned); large values of Dirichlet polynomials incl. Guth–Maynard 2024 (counting bounds allow
  O(1) fully aligned points per unit of log x, which is all a barrier world uses); LI / Kronecker, Selberg's
  CLT: averages.
- Pattern: every phase-sensitive tool averages (over x or t) or works above height x. A single-x statement
  below height x needs a new rigidity principle for ζ; applied to the linear sum the same tool would
  improve von Koch. No method found; the barrier worlds are the test any candidate must fail.

## Round 27 (2026-12-09, pasted question: does the task imply the J bound?): j_spike.py, converse.md §3b
- Answer at the RH level: no. In the alt world of Round 25 the local variance near x0 = N0/2 gives
  J/(h·2x0·log 2x0) ≥ 4.7, 6.7, 8.6 (N0 = 1e8, 1e9, 1e10, middle h), ~10× the real-prime level and
  growing, so GS (30) fails there while |S| ≤ 0.12 N log²N for all N.
- So J bound ⇒ task ⇏ J bound: no "task ⟺ Selberg-minus-one-log" equivalence. The Goldbach-only gap holds
  the statement "zeros at many heights do not line up at one point with the same S-phase". Precedent with
  the same shape: improving von Koch (PC ⇒ it, Gallagher–Mueller; the converse not known), empty of
  tools since 1901. Entering the gap needs control of the phases x^{iγ} at ONE x; every known
  phase-sensitive tool averages over x (that is how Theorem AA works) — quantitative LI is the nearest
  name, open even qualitatively.

## Round 26 (2026-12-09, pasted list: circle method, bilinear forms, averaged twin primes)
- Circle method: not untried — T(N) = ∫ S₀(α)² Ī(α,N) dα is where log³ comes from (LZ 2012, GY 2017); our
  Round 17 layers are its dyadic α-blocks. Arcs at a/q, q ≥ 2 carry the singular series (≈ N log log N,
  the bulk of T(N) numerically, #7112). The log is lost on the q = 1 arc, |α| ∈ [1/N, 1/√N], which is
  primes in short intervals = zeros; Beurling worlds have no q ≥ 2 arcs and the same q = 1 arc, so any
  circle-method bound using RH-level input there stays at log³. The only known integer input on that arc
  is Montgomery's diagonal (Λ(n)² ⇒ F(α) for α ≤ 1); beyond α = 1 one needs the off-diagonal prime-pair
  terms, i.e. the third item.
- Bilinear forms (Friedlander–Iwaniec 1998, Heath-Brown 2001, Vaughan/Heath-Brown identities): they get
  main terms of thin sets right (relative o(1) or log^{−A}), far below the precision needed here (error
  N log²N against terms of size N^{3/2}, i.e. beyond RH by a log). Round 13: splitting Λ = μ*(log − τ)
  moves the resonance into Möbius sums unchanged; bilinear pieces inherit it.
- Averaged twin primes: Lavrik 1961; Mikawa, Perelli–Pintz (H ≥ x^{1/3+ε}); MRT 2019 (Proc. LMS,
  x^{8/33+ε} ≤ H ≤ x^{1−ε}): HL for all but O(H log^{−A}) shifts h ≤ H, saving log^{−A}. What would
  suffice is GS (30): J(x,h) ≪ hx log x for all h, i.e. the Fejér-weighted signed average of HL errors
  over |h| < H at most Hx log x, relative precision log x/H against the trivial H²x; known: log^{−A}, so
  the gap is a factor ≈ H/log^{A+1}x (a power of x for H = x^c). Also a pairing mismatch: these are
  twin-type pairs (n, n+h) = the pair-correlation side, which Round 25 shows is more than the task needs;
  the task's own pairs are Goldbach-type (a, N−a), whose averaged form is the task itself.
- Net: all three deliver the wrong kind of precision (main terms, or log^{−A} relative savings); the task
  needs error terms one log below RH. No new route.

## Who else works on it (checked 2026-12-09, public api/task + GitHub, read only)
- api/task: unproved, challenge_only, [score omitted]; active_claims 3 (identities not public), reported_users 0,
  pending verifications 0; history 22 claims / 17 people, 13 released, 4 rejected, 4 accepted. Cuts
  closed; live cuts yaheya12138-cmyk (2^k bound + strip increment) and p60src (window moments; short part
  proved). Sub-cuts by mochi-wang and haoran-yao: each = proved easy half + open hard half; the hard halves
  (off-diagonal at 2^k: 14 claims/10 people; strip premise 1: 18 claims/17 people, all released) have one
  active claim each.
- PR #6677 (wuduanduan, open, no review): Lean tools CenteredTriangleReduction (S = Σ z(a)(ψ(N−a)−(N−a))),
  CenteredTriangleRhBound (|S| ≤ (ψ(N)+N)(√N log²N/8π + 500), the N^{3/2} level), RhPsi1Explicit.
- Discussion #7112 (Jul11us): open problem = removing GS Thm 5(B)'s hypothesis; window energies have no
  cross-scale cancellation; numerics: singular-series term explains ~90% of the variance of T(N).
- Discussion #8289 (GithubUser02022, 14 comments): Lean-checked T(N) = E_Fujii(N) − 2ε − N/2, |ε| ≤ 4N
  (our conditional_theorem.md §7, now machine-checked by them); Gallagher mean-square chain in Lean;
  numerics J(x,h) ≍ hx log(x/h). Nobody there has a barrier, an almost-all result or the converse failure.

## Round 25 (2026-12-09, pasted suggestion: prove the converse): converse.md, alt_phase_world.py, alt_phase_range.py
- Literature (web, 2026-12-09): Goldston–Montgomery 1987 equivalence (pair correlation ⟺ short-interval
  variance, under RH) confirmed; prime pairs only one-way (Montgomery–Soundararajan: HL ⇒ variance).
  von Koch analogue: RH ⇒ O(√x log²x), never improved under RH alone; Gallagher–Mueller 1978 o(·) under
  pair correlation; Gallagher 1980 under RH outside a set of finite log measure (GS arXiv 2205.06503).
- Converse "task ⇒ pair-correlation bound" is NOT provable from RH-level information. S is a Hankel form
  (γ + γ', no conjugate), 𝓕 a Toeplitz form (γ − γ', |·|²); band phases θ_m = π/4, 3π/4 alternating keep
  |B_m| maximal but flip the sign of each band's S-contribution (S-phase 2θ − π/2).
- Test world = Theorem B's lattice with offsets 1/8, 3/8 in alternate bands of ratio √2. NA ratio
  𝓕(x0,T_b)/(T_b log x0): same 2.46/2.93/3.37, alt 2.36/2.87/3.34 (N0 = 1e8/1e9/1e10, growing in both);
  max over N ∈ [N0^{1/2}, N0²] of |S|/(N log²N): same 0.307/0.375/0.442 (growing), alt 0.112/0.114/0.103
  (flat). Full period of log N (S/N has period 8L): alt bounded by 0.12 for all N (sup sits at N ≈ 2, inside
  the patch). Density ≥ 0 above x = 27/38/46 < L².
- So: pair-correlation bound ⇒ task, task ⇏ pair-correlation bound, RH-level ⇏ task (strict sandwich).
  The task needs only "no same-S-phase alignment across many height bands at one point" — the bilinear
  analogue of improving von Koch. Not a theorem: needs a sharp band-end estimate in the 4.9 lemma (crude
  O(L²) per end would sum to O(L³)).

## Round 24 (2026-12-09, user: 你继续推理): spread_world.md, window_world.py, spread_world.py
- Question from the review: is the 7/8 part (zeros above √N, α ∈ [1,2]) protected by positivity of the
  prime measure? Answer (numerics + heuristic scaling, not a theorem): no.
- A pair term of S uses the two points a* = Nγ/(γ+γ') and N − a*. Groups aligned at A pair with groups at
  N − A at heights in ratio A : (N − A); A = N/2 is not forced.
- One alignment point: inside a Fresnel zone the phases must agree up to sign; the Fejér mean near the point
  is ≍ n_T d_T √T, so positivity caps T ≲ N^{2/3}(2π/log T)^{4/3} (sign windows; one lattice: √N/log N).
  N = 10⁷: one lattice reaches T = 1427 (S/N 8.59), alternating windows T = 3540 (9.76), then fail at N/2.
- Many alignment points (mirror-paired windows, A ∈ [0.34 N, 0.66 N]): cap ≍ N/(κ log N)². N = 10⁷,
  T = 1.4·10⁴, κ = 4: positivity for x ≥ 0.017 N (max r 0.91 at 32× sampling), uniform patch below,
  exact bookkeeping S = S₁₁ + 2S₀₁ + S₀₀ with Cauchy–Schwarz on the patch integral (0.085 N):
  S ≥ 16.44 N, 8.12 N of it from zeros above √N, α_min = 1.62. T = 2·10⁴ fails (bumps overlap, r = 1.24).
- Consequence: beyond-RH input is needed at every α > 1 down to ≈ 1 + 2 log log N/log N (where Montgomery's
  α ≤ 1 stops); Λ ≥ 0 cannot shorten NA'. The review caveat "the barrier only realizes α ≥ 2" is withdrawn.
- Rigorous Theorem B′ looks reachable up to T = N^{3/4−ε} (α ≥ 4/3) with full-lattice windows (Dirichlet
  kernels, triangle inequality) + Cauchy–Schwarz for the patch + window version of the 4.9 lemma; beyond
  N^{3/4} it needs cancellation in ∫R₁(x)g₁(N−x)dx. Not written.

## Round 23 (2026-12-09): Lean check of the elementary core, triangle/lean/EdgeIdentity.lean
- Compiled with `lake env lean` from goldbach-work/lean (Lean v4.36.0, the repo's Mathlib); axioms only
  propext, Classical.choice, Quot.sound. Theorems: `S_eq_C_sub` (S N = C N − C (N−1)), `abs_C_le`
  (Cauchy–Schwarz), `window_sum` (∑_{j<h} S (N−j) = C N − C (N−h)), `window_sum_le` (Cramér-type
  hypothesis ∑_{b≤n} E(b)² ≤ A n² ⇒ every window sum ≤ 2A N²). The task's double sum is `S` with z = Λ − 1
  by `rfl`.
- Note: the first `lake env lean` ran without ELAN_HOME and made elan download the pinned toolchain again
  into [path omitted] (3.2 GB, official releases.lean-lang.org); the toolchain already lives in
  [path omitted]. The C: copy was moved to the Recycle Bin; with $env:ELAN_HOME='[path omitted]' the file compiles in 33 s.
- Gotcha: a check file written by PowerShell 5.1 `Set-Content -Encoding UTF8` gets a BOM and Lean then fails
  at 1:0; write with UTF8Encoding($false).

## Round 22 (2026-12-09, goal 继续推进): almost_all.md, align_sum.py
- Transfer inequality (RH): |S(N)| ≤ C N log²N + C Σ_r (N/2^r)[𝒮(N/2^r) + 𝒮(2N/2^r)], with the alignment
  sum 𝒮(x) = Σ_{2^m ≤ 2x²} [𝓕(x,2^m)/2^m + ∫_{2^m}^{2^{m+1}} 𝓕(x,t)t^{−2}dt]. Trivial 𝒮 ≪ log³x gives
  Goldston–Yang's log³; only x ∈ [N/log N, 2N] matter at full weight.
- NA_avg (𝒮(x) ≤ C₀ log²x: alignment bounded on average over dyadic heights) suffices; weaker than NA.
- Theorem AA (RH only): Σ_N φ(log N/log Y)|S(N)|/(N² log²N) ≪ log Y, so |S(N)| ≤ λ N log²N outside a
  set of upper logarithmic density O(1/λ). Inputs: Theorem T + Montgomery's pair counts (Lemma PC) + the
  log-average of 𝓕 over x (Lemma Q, smooth weight to avoid a log log loss).
- Numbers: per height, real zeros below the random level (0.28→0.76 vs 0.66→1.21); fake N = 10^8 world
  0.45→3.87, growing like m². Real partial sums ≈ 5 for x = 10^6..10^12.
- Rigor pass: Theorem T now has a step-by-step proof (grid X_r = N/2^r tied to N, dyadic T₀, last block
  ending at a power of two Z ∈ [X², 2X²) so all heights stay inside 𝒮(Y)); Lemma PC has a full proof from
  Montgomery's theorem (test function sinc², K = max(1, D log t/π)). Theorem AA rests only on RH and
  Montgomery's uniform α ≤ 1 theorem.

## Round 21 (2026-12-09, user picked B): conditional_theorem.md, na_check.py
- Zeros-only hypothesis NA: 𝓕(x,T) = Σ_{0<γ,γ'≤T} x^{i(γ−γ')} 4/(4+(γ−γ')²) ≤ C₀ T log x for x ≥ x₀,
  2 ≤ T ≤ x². Meaning: for every x the zeros are at most a factor log x/log T more aligned with
  (2π/log x)Z (unit windows) than random. Trivial for T ≤ e^{√log x}, Montgomery's theorem for T ≥ x,
  so the content is pair correlation at α ∈ [1, √log x]; checking x = 2^k suffices (log-Lipschitz).
- Complete proof RH + NA ⇒ task: Lemma 1 (log-scale mean value ≤ 4·𝓕), Cramér, Lemma 3 (NA ⇒ variance
  ≪ HX log X: low zeros by C–S in s, high zeros by dyadic blocks + partial summation + weighted C–S),
  then layers + Gallagher + Fejér (edge_layers.md).
- Same implication already in Goldston–Suriajaya, Nagoya Math. J. 250 (2023), Thm 5(B)/Cor. 1,
  hypothesis (29) F(x,T) ≪ T log x for T ≤ x ≤ T^{log T} (they call it a new conjecture). Our proof is a
  different route.
- Numbers: real zeros F/(T log x) = 0.03–0.11 (x = 10^4..10^10, T ≤ 10^4), normalized 0.55–0.71;
  fake worlds at x = N/2: 0.216 (N = 10^7), 0.273 (N = 10^8), normalized 2.9 and 3.7, growing.
- Sharpening (Section 9): the range e^{(log x)^{2/3}} ≤ T ≤ x² (α ≤ (log x)^{1/3}) suffices; layers with
  j = log(2N/h) ≤ (log N)^{2/3} use Saffari–Vaughan (cost N j³-sum ≪ N log²N). GS's (29) needs
  α ≤ (log x)^{1/2}. Exponent 1/3 is the limit of the layer argument; fixed-α ranges only improve the
  constant of log³ (cost N log³N/A³).

## Round 20 (2026-12-09, user: 继续动手解这题): literature and the remaining inputs
- Literature sweep (four searches): no result beyond log³ under RH (Bhowmik–Schlage-Puchta log⁵ →
  Languasco–Zaccagnini / Goldston–Yang log³; Goldston–Suriajaya log² only under a pair-correlation
  hypothesis; unconditional versions tie the error to zero-free regions). Nothing in 2025–2026 improves
  Saffari–Vaughan's log² or bounds F(α) for α > 1 from above. Rudnick 2605.22059 (degree d > 1 automorphic
  L-functions, form factor from RH) does not cover ζ.
- Known beyond-RH inputs checked against the cusp of the fake world near N/2 (deviation ≈ √N log²N over
  windows N^{1/2}..N^{3/4}): its contribution to prime-pair correlations is ≈ √N log²N (MRT-type averages
  allow X/log^A X), to level-of-distribution sums ≪ √N log²N log Q (BFI/Zhang allow x/log^A x), to sieve
  counts a constant-factor-invisible amount. None of these known results excludes it.
- So with present tools the task stands or falls with one of two open inputs: (V) (pair correlation at
  α ≥ 2, averaged) or "no lattice alignment of zeta zeros in windows of length √t at heights N^{1/4}..N^{1/2}
  for every N" (a quantitative LI statement). No route found that avoids both.

## Platform check 2026-12-09 (user asked for a weaker, submittable version)
- Only the frozen statement can be submitted to this task; new cuts are closed (takes_cuts false,
  cuts_closed). Siblings in route rh-grh-windows: grh-progression-error and wheel-coarse-mean already
  have proofs in lean/Conjectures/Goldbach; selberg-theta-single-log is (V) with explicit constants.
- Live cuts of this task (from /api/task): yaheya12138-cmyk → 7bf5d6 (bound at N = 2^k only) and c96339
  (increment S(N) − S(2^k)); p60src → 5100bc (window second moments, H ≤ log N, proved) and cc757
  (RH: Σ over dyadic H = 2^k > log N of (1/H) Σ_j c_j² ≤ C N log²N, c_j = coefficients of
  (Σ_{n≤N} z(n)X^n)(Σ_{i<H} X^i)).
- None of the open children is easier. 7bf5d6 and c96339: fake worlds can be tuned to any N, so they
  carry the same resonance. cc757 is harder than the parent: its windows run past N, so for H = 2^k ∈
  (N/2, N] the boundary coefficients are E(N) − E(y), y ∈ (N−H, N); with (a−b)² ≥ a²/2 − b² and Cramér
  (Σ_{y≤N} E(y)² ≤ A N²) the child forces E(N)²/4 ≤ C N log²N + O(N), i.e. ψ(N) − N = O(√N log N),
  a one-log improvement of von Koch (open). The parent does not force this (a pure even cusp at N/2 has
  large E(N/2) and S ≈ 0 by the area formula).

## Paused 2026-12-09 (user: 先放放). Route map for resuming
A summary the user pasted splits the search for "new math" into four routes. Status of each here:
1. Extend Montgomery (zeros do not line up at larger frequencies). Needed: narrow-window pair correlation
   at α ∈ [2, B] (GS Theorem 5(B) hypothesis), same level as the pair correlation conjecture. Open.
2. Work on the prime side with integer structure (sieve, circle method, Type I/II), possibly a hybrid
   with zero information. Round 13: z = μ*(log − τ) moves the resonance into Möbius sums unchanged;
   Round 15: sieves are constant-factor tools, function fields lack the phenomenon. No concrete handle.
   (Correction to the summary: sieves alone do not reach log³; log³ comes from circle method + RH.)
3. Upgrade the fake world until it cannot be built. The two upgrades the summary lists are ALREADY done
   numerically (Round 7): discrete primes and lattice-GUE zeros with Montgomery-type statistics. The fake
   world survives both (S/(N log²N) still grows), which by the summary's own logic points to route 2.
   Rigorous so far: continuous full-lattice version only (barrier_theorem.md). Remaining suspects:
   (a) zeros at ALL heights with exactly the Riemann–von Mangoldt density (the continuous-guide method
   cannot do this: zeros above √N make the guide density negative at small x; a single world with a tower
   of resonances is sketched in Round 8 but has no continuation to the line), (b) the functional equation,
   (c) integer arithmetic. Failing to build (a) or (b) is itself a lead.
4. Quantitative linear independence of zeros (no large-scale alignment). Open even qualitatively (LI).
Cheapest next steps when resuming: rigorous discrete version of Theorem B (+O(N log N), Round 7 method);
a fake world with zeros at all heights, or a proof that none exists with positive prime measure.

## Repository facts
Cut tree (website, 2026-12-09): diag/off-diag, 2^k + strip increment, dyadic window moments; all open
leaves (off-diag premise 2 = k > 10^6, low-band cancellation, long-window second moments) are the core
difficulty restated; only the parent is claimable ([score omitted], challenge_only).
Tools available: ZetaTruncatedExplicitPsi, GmSmoothedExplicitFormula, GmDirichletZeroCount; Main exports
RH/GRH (Alpöge). No zero pair-correlation results anywhere in the repository.

## Verdict
Beyond current methods with high confidence: the log saving needs information on zero correlations
beyond RH (Goldston–Yang say the same). Rounds 3–5: even o(N log³ N) is out of reach with RH + Montgomery
(lattice-GUE model), positivity, Landau–Gonek, unit-window extremal bounds; all of them see only heights
≳ √N. The missing statement is "no simultaneous resonance of many height bands ≤ √N at one point", the same
kind of statement as an improvement of von Koch's √x log² x.
Round 6 makes the barrier concrete: a continuous RH system with positive prime measure where
S/(N log²N) grows like log N (table above). Round 7 makes it discrete: Beurling primes, RH, zeros with
Montgomery-compatible pair correlation, all standard RH prime estimates; S/(N log²N) still grows.
Rigorous outputs still possible on this task (no platform points): (a) target bound for almost all N (log density, as in Theorem AA) under
RH; (b) Beurling barrier written as a theorem, continuous now, discrete next.
Round 9 does (a) in log-density: Theorem A (mean square over N ∈ [X, X²] ≪ log⁴X), proof sketch above.
