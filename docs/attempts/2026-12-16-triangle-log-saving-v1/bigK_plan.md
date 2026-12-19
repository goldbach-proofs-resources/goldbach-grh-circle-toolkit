> **镜野诗缇SiTsk.、小王123 · 研究手稿 v1**　[目录](../../attempts/2026-12-16-triangle-log-saving-v1.md) · [来源与 MIT 许可](../../attribution.d/2026-12-16-triangle-log-saving-v1.md)　文中结论及证明状态为原稿记录，未经本库认证。

# Plan for K = 10⁸ (Round 73)

Design only; nothing of it is implemented. Written after the user's question about equipment for K = 10⁸ and the
user's five points on it. Numbers in §3 from rs_piecevar.py and rs_piecestrat.py on split_1500_bg_{a,b,c,d}.npz
(piecevar_1500.txt, piecestrat_1500.txt).

## 1. Why the present program cannot go there

- Cost per configuration and class grows like K²: the coarse grid has l/0.04 ≈ 125 K nodes of K terms each, and every
  complex Newton step calls the compiled F with K terms. Measured at K = 10⁴: 640 class measurements in 58.5 min on
  4 processes × 3 threads (the amplified run), i.e. ≈ 22 s per class per process. K = 10⁸ is 10⁸ times that.
- Memory: the 0.004 scan grid has 500√t ≈ 1.25·10¹¹ nodes at K = 10⁸ (≈ 5 TB at the 40 bytes per node FastGrid keeps).
- Precision: at t ≈ 6.3·10¹⁶, t log n and θ(t) are ≈ 10¹⁸; in double precision the phases are wrong by ~10² rad.

## 2. The three changes

(a) Coefficients absorb n^{−it}. For every class of rs_split_big.py the law of (a_n n^{−it}) is the law of (a_n): a
completely multiplicative Steinhaus f times a completely multiplicative unimodular function is again one; fresh phases
(eq, hm, indep, rt) stay uniform; complex Gaussian rough parts stay circular. The pairing is kept (one f′ for all
classes). The model then depends on t only through θ, g and K. θ(t + h) = θ(t) + θ′(t)h + θ″(t)h²/2: the second-order
term h²/(4t) is 1 rad at h = 2√t for every K, the third ≈ (2/3)t^{−1/2} (user's point 1). In law the piece statistics
depend neither on θ(t) mod 2π nor on the quadratic term: once n^{−it} is absorbed the model is stationary in h, and a
constant phase acts as a shift of the window by at most 2π/θ′ (the quadratic one locally as a shift ≤ 1/θ′). That is
why §26.4 of rs_maier.md could replace the window average by a uniform ψ₀ (the "+1" coordinate). The exact θ(t) and
the second order matter for the pointwise comparison with the old program; both are kept. Equivalence tests take θ(t)
from the old code; at K = 10⁸ θ(t) mod 2π once in high precision (or a uniform ψ₀ per configuration).

(b) f on the coarse grid by a non-uniform FFT (type 1: sources at the frequencies log n, outputs at the equally spaced
coarse nodes; the Odlyzko–Schönhage idea), segment by segment. Cost per segment ≈ K·w (spreading, w ≈ 13 for 10⁻¹²) +
N_s log N_s, instead of N_s·K.

(c) Pieces sampled. Piece energies, the background quantities and the real-zero count are local (each zero enters at
most two pieces), so a set of pieces chosen independently of the configuration gives unbiased window means.
Not usable for cross-piece quantities (§4, point 5a).

## 3. Checks on the K = 1500 pieces (run A, 120 configurations)

- Var(window total)/(K × piece variance) of the paired per-piece differences: 0.95 … 1.49 (median ≈ 1.2); mult's own O:
  1.35 / 1.21 (d₀ = 1.54 / 2). Neighbour correlation +0.03 at lag 1, 0.00 at lags 2 and 5; lag 1 explains ≈ 0.06 of
  the excess over 1, the rest is a configuration-level part.
- Tails: excess kurtosis 2.6 … 4.5 for the paired differences, 5.2 … 5.4 for mult's O; the top 1% of pieces carry
  16 … 21% of the variance, the top 0.1% 3 … 5%. No small group of pieces dominates.
- Stratified sampling by the reference's log|P|, log|f| (deciles, or 5 × 5 in both): variance gain 1.01 (proportional)
  to 1.03 (Neyman) for every class. The per-decile sd varies by about ± 15% (lowest log|f| decile 1.05 … 1.14 × the
  average, highest 0.78 … 0.91 ×), and the per-piece mean shifts (0.01 … 0.03) are 30 … 80 times below the per-piece sd
  (≈ 0.8). The concentration of the deficit at small |P| and |f| (§32.28) is in the mean, not in the noise, so
  stratifying gains nothing. Not pursued; reopen if at K = 10⁴ (run B; log|P| only, run B has no f rows) the Neyman
  gain exceeds 1.3.

## 4. The user's five points

(1) Second order in θ: agreed (§2a).

(2) Equivalence test before large K: agreed, with the protocol of §32.19 (rs_fasttest.py). Same configurations (the new
program is fed a_n n^{−it} formed from the old draws, and the old θ(t)), K = 1500 and 10⁴, the hard cases (needles,
near-double real and complex pairs, defects, the paired E₁₃ point, a block, random T^K points); every place where the
zero sets differ is adjudicated by the argument principle; the new path must be wrong at no adjudicated place; the
energies on the d-grid agree to the old path's rounding floor elsewhere; the NUFFT tolerance is fixed here (the loosest
for which nothing changes). Added: (i) the two changes are tested apart, full window new against old first, then a
subset against the full window; (ii) the local phases h log n reach ≈ 10¹⁰ at K = 10⁸ against ≈ 5·10⁵ at K = 10⁴,
outside what the small-K tests see, so at K = 10⁸ itself: f at a few hundred random points against direct summation
(10⁸ terms each, compensated), and zero counts on a few segments with the scan step halved (the grid has 43 nodes per
mean zero spacing at K = 10⁸ against 85 at 10⁴).

(3) Errors: agreed that the independence formula is for planning only. Final errors by bootstrap over configurations
(independent draws, piece subsets drawn afresh per configuration), which contains the piece part and the
configuration part. A block bootstrap over pieces inside a configuration misses the configuration part, which is what
makes the ratio exceed 1, so it is not used for final errors. "Piece variance does not grow with K": checked on run B,
the first per-piece data at K = 10⁴ (mult, T_π, eq:13, eq:13+T_π, blk:600:0.3 are common with run A). Long tails: none
at K = 1500 (§3); rechecked at K = 10⁴. Stratification: tested, no gain (§3). The subset-against-full test (§5 step 4)
can be done on run B's stored pieces without a new run.

(4) Memory: agreed in substance. Windows has no fork; read-only tables by np.load(mmap_mode="r") share the page cache.
Simpler still: generate the coefficients chunk by chunk (segmented sieve for the factorizations; f(p) and the fresh E_Q
phases from a counter-based generator keyed by (seed, p) and (seed, m)), so no array of length K stays in a process;
the NUFFT is linear in the sources, so it runs on chunks of n and adds up. Memory per process is then set by the chunk
and segment buffers (≈ 1–2 GB). For the equivalence tests an input mode takes the old program's draws.

(5) First K = 10⁸ run: the two goals kept; neither needs a full round. (a) needs its own design:
- (a) Round 68's failure point concerns the coherent tail C-sum, the cross-piece part of the gradient form on T^K with
  the head n ≤ 16 fixed (rs_maier.md §21.1, §26.5, §26.7; the Round 73 split: O alone has slope ≈ 1, failure near
  2·10⁷–6·10⁷), not the energy of the standard coset. It needs the T^K base, tail gradients and cross-piece sums. Exact
  relations ab = cd have k·ω = 0, so their part is the same in every piece of the window; scattered pieces making up a
  fraction q of the window see a fraction q of it. So (a) runs on long contiguous segments: on K_s pieces the
  exact-relation part is C_tail·K_s/K, and two lengths (e.g. 3·10⁵ and 10⁶ pieces) test that scaling. Gradients by
  finite differences along random tail directions (each gives an unbiased estimate of the squared gradient) or by one
  adjoint pass per configuration (all K partial derivatives at once, a type-3 non-uniform FFT from the zeros to the
  frequencies log n); to be designed. Prediction to fix before the run, from the formula of §26.5: C_tail ≈ 3·10⁻⁴,
  0.06, ≈ 0.6, ≈ 6 at K = 10⁴, 10⁶, 10⁷, 10⁸ (10⁴ and 10⁷ interpolated), self-bounding limit ≈ 1.8. A growth curve
  over K = 10⁶, 10⁷, 10⁸ says more than one point; K = 10⁶ is the first K where it is measurable (the small-K
  precision was ± 0.003).
- (b) The flat O excess (subtorus minus T^K at L − 2θ′ = 1.54 / 2: +0.040, +0.039, +0.038 / +0.030, +0.031, +0.031 at
  K = 126, 399, 1500) is piece-local, so sampled pieces work; two classes, mult and indep, unpaired. Per-piece sd of
  mult's O at K = 1500 is 0.64 in units where the window mean is 0.036 … 0.040; for ± 0.002 on the difference about
  3·10⁵ pieces per class if the sd does not grow and the configuration part stays at 20 … 35%, over ≥ 20 configurations
  so that the bootstrap is reliable. K = 10⁴ is missing so far; the present program can give it, and the same
  configurations serve as reference data for the equivalence test.

## 5. Order

1. Run B analysis by its rules (§32.26, §32.28), plus the K = 10⁴ checks of §3 on its pieces: variance ratio, tails,
   stratification by log|P|, per-piece sd against K = 1500.
2. K = 10⁴ mult + indep with the present program (fourth point of the flat excess; reference data for step 4).
3. New program: §2 (a)–(c), coefficients generated by chunks.
4. Equivalence tests (§4, point 2); the subset-against-full test on run B's pieces: random subsets of 1% and 10% per
   configuration; the subset estimate within 2σ_sub of the full-window value for each pre-registered statistic, and the
   bootstrap σ_sub within 0.8 … 1.25 of the spread over 200 repeated subsets.
5. K = 10⁸ spot checks (§4, point 2 (ii)); then goal (b) at K = 10⁸ and goal (a) at K = 10⁶, 10⁷, 10⁸.

## 6. Measured cost (Round 73, rs_maier.md §32.32)

Per configuration, 2-thread processes, completion on: K = 10⁴ 0.0013 core-hours (S, 10⁴ class-pieces) and 0.0015
(L, whole window); K = 10⁶ 0.0060 (S, 3·10⁴) and 0.019 (L, 10⁵ pieces); K = 10⁷ 0.0069 (S, 2·10⁴) and 0.017 (L,
5·10⁴). Extrapolated: C_tail on 3·10⁵ / 10⁶ pieces 0.06 / 0.20 (10⁶), 0.08 / 0.25 (10⁷), 0.21 / 0.61 (10⁸)
core-hours; (b) with 1.5·10⁴ pieces a class 0.010 (10⁷), 0.044 (10⁸). Peak memory 0.25, 1.4, 3.3 GB at K = 10⁴, 10⁶,
10⁷ (L); at 10⁸ 15–20 GB with the present code, 2–4 GB once everything runs in chunks of n (to be written; transform
time × 1.5–2). The old candidate set misses complex zeros that the C-sum sees; all large-K runs use completed sets.

K = 10⁷ C-sums (§32.33): at the same stretch length equal to K = 10⁶ for PE, D and O, so between 10⁶ and 10⁷ the
stretch C-sums depend on the length only, and the next question is the length, up to the whole window. For that the
C-sum is accumulated over chunks of units (rs_bigk_grad.run_stretch_chunked, rs_bigk_speed.py RS_CHUNK), which needs
one chunk's memory (2.5–3.5 GB at K = 10⁶) instead of about 10 GB; the chunking in n for K = 10⁸ is not needed for
this. Measured cost of the 3·10⁵-piece runs with the three C-sums: 0.085 core-hours at 10⁶ (not 0.06), 0.087 at 10⁷.
