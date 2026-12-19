> **镜野诗缇SiTsk.、小王123 · 研究手稿 v1**　[目录](../../attempts/2026-12-16-triangle-log-saving-v1.md) · [来源与 MIT 许可](../../attribution.d/2026-12-16-triangle-log-saving-v1.md)　文中结论及证明状态为原稿记录，未经本库认证。

# Round 30: the real S(N) itself, and the direction conjecture (real_function.py)

2026-12-09. After Rounds 25–29 the missing input reads "zeros at many heights do not line up at one point
with the same S-phase". The user asked to keep researching by looking at the function in the formula itself.
Two readings were checked: the generating Dirichlet series of the Goldbach counts, and the real S(N) for
N ≤ 10⁷ (S.npy, all N) against 10142 real zeros up to height 10⁴ (zeros_rs_10000.npy).

## 1. The generating function

Φ₂(s) = Σ ψ₂(n) n^{−s}, ψ₂(n) = Σ_{a+b=n} Λ(a)Λ(b). Egami–Matsumoto (2007) studied it under RH and
conjectured that Re s = 1 is its natural boundary; Bhowmik–Schlage-Puchta (Nagoya Math. J. 200, 2010;
arXiv 0806.3295) proved E(N) ≪ N log⁵N under RH, an Ω-term, and conditional natural boundaries. The pair
poles s = ρ + ρ' all sit on Re s = 1, so the task is about the boundary behaviour of Φ₂.
Why this view cannot give single-N bounds (my derivation): via Mellin, the task gives
|Φ₂ − poles|(σ + it) ≪ (σ − 1)^{−3} uniformly in t; the mean-square result of Round 9 gives the same
bound (Cauchy–Schwarz on ∫ |E(x)| x^{−σ−1} dx); and going back by Perron at σ = 1 + 1/log N loses
a factor log T, so a uniform bound of that size returns only E(N) ≪ N log⁴N. Analytic information on
Φ₂ near Re s = 1 is information about averages of E(N).

## 2. The real function: three parts

A(N) = Σ_{n≤N} (n − 1)(𝔖(n) − 1) with the Hardy–Littlewood singular series 𝔖 (0 for odd n,
2C₂ ∏_{p|n, p>2} (p−1)/(p−2) for even n); R(N) = S(N) − A(N) − cN, c fitted. Z(N) = N·2 Re Σ_{j,k}
G(ρ_j, ρ_k) N^{i(γ_j+γ_k)} over the real zeros up to T. Over N ∈ [10⁵, 10⁷]:

| quantity | value |
|---|---|
| var(S/N) explained by A | 88.6 % (matches discussion #7112's "about 90 %") |
| fitted c | 0.4993 (so R = S − A − N/2) |
| max abs S/N, max abs A/N, max abs R/N, std R/N on [10⁵,10⁶] | 2.839, 2.834, 1.099, 0.261 |
| same on [10⁶,10⁷] | 2.984, 2.905, 0.997, 0.255 |
| corr(R/N, Z/N), zeros ≤ 10³ (649) | 0.904, explains 81.8 % of var(R/N), slope 0.995 |
| corr(R/N, Z/N), zeros ≤ 10⁴ (10142) | 0.970, explains 94.0 %, slope 0.966 |

So, on this range, S(N) = (singular series) + N/2 + (zero-pair sum) + a remainder that shrinks as more
zeros are added. The arithmetic part carries the largest values; the zero part is at the random level
(std 0.25 N), nowhere near the RH budget.

## 3. Directions at real zeros

Z split into ten bands by the pair's mean height, [14·2^m, 14·2^{m+1}), m = 0..9; band std 0.076, 0.098,
0.111, 0.103, 0.095, 0.079, 0.065, 0.056, 0.047, 0.013 (in units of N).

- Band–band correlation over N: adjacent bands mean abs corr 0.003 (max 0.012), others ≤ 0.001.
- Coherence abs(Σ Z_m)/Σ abs Z_m: median 0.30, 99 % quantile 0.94. At the top 0.1 % of abs Z the bands
  mostly share the sign (8.5 of 10, coherence 0.94) — as at any maximum of a sum.
- max abs Z/N = 1.039; with the bands shifted independently in log N (cross-band phases destroyed):
  1.037 ± 0.074 (20 shuffles); if every band reached its own maximum with the same sign: 2.669.

The extremes of the real function are exactly what independent bands produce; there is no excess
same-direction alignment (and no anti-alignment either). In the fake worlds of Rounds 16 and 25 the bands
are fully coherent (same) or locked in alternation (alt); the real zeros are neither.

## 4. The conjecture, stated

Conjecture D (no same-direction alignment). With Z_m(N) the contribution of zero pairs of mean height in
the dyadic band m to the zero part of S(N)/N, for all N ≥ 2

    Σ_m Z_m(N) ≤ C (log N)².

Under RH this is the zero side of the task (the arithmetic part is handled separately; known: the total
error is Ω(N log log N), Bhowmik–Schlage-Puchta). It is implied by pair-correlation bounds (Round 21) but
does not imply them (Rounds 25, 27); it says nothing about the size of single bands, only that many bands
do not add with one sign. Stronger random-band form suggested by §3: the Z_m(N) behave like independent
variables with variances summing to O(1), so max_{N≤X} abs Σ_m Z_m(N) ≍ √(log X); then
S(N) = A(N) + N/2 + O(N √log N), far inside the task. The data cover heights ≤ 10⁴ and N ≤ 10⁷ only;
they support the conjecture but cannot reach the worst case over all N, which is the whole difficulty.

Erratum 2026-12-14 (band survey, band_survey.md, r_prime.md item 50): the band-band correlations in section 3 are near 0 for any
bands with disjoint frequencies, so they are no evidence of independence; the shuffle comparison of the maximum is. With zeros
up to 1e5 (not 1e4) the zero part also carries the large-modulus part of the singular series for N <~ qT/pi, so the split
S = A + N/2 + Z + R counts that part twice there (corr on [1e6, 1e7] drops to 0.966 instead of rising).
