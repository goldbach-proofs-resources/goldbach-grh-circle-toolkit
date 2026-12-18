> **镜野诗缇SiTsk.、小王123 · 研究手稿 v1**　[目录](../../attempts/2026-12-16-triangle-log-saving-v1.md) · [来源与 MIT 许可](../../attribution.d/2026-12-16-triangle-log-saving-v1.md)　文中结论及证明状态为原稿记录，未经本库认证。

# Round 40: how the alignment is built, and a local form of the conjecture (rs_local.py)

2026-12-09, user: 继续证猜想.

## 1. Measurements (t = 10⁴, c = 2, L = 2.3 log t, K = 40, n₀ = 234.7, optimum |W|²/E|W|² = 53 = 1.32 K)

Pieces. The window is cut into K pieces of length l/K = 5 (about 4.2 zeros each), W = Σ_j W_j.
- Inside each piece the optimum is only mildly aligned: mean |W_j|²/m_j = 2.10 (random configurations 1.00).
- The directions agree: Σ_j Re(W_j e^{−i arg W}) / Σ_j |W_j| = 0.83 (random ≈ 1/√K = 0.16); 93 % of the pieces
  point forward. The alignment is made by turning K roughly random piece sums to one direction, not by lining
  up the zeros inside pieces.

Which phases do the work. Maximum of |W|²/E|W|² when only some phases are free (the others random):

| free phases | n > 3 (37) | n ≤ 3 (3) | n > 8 (32) | n ≤ 8 (8) | n > 14 (26) | n ≤ 14 (14) | n > 25 (15) | n ≤ 25 (25) |
|---|---|---|---|---|---|---|---|---|
| max x | 46.5 | 5.6 | 42.8 | 10.4 | 30.0 | 21.0 | 18.6 | 37.2 |
| per free phase | 1.26 | 1.87 | 1.34 | 1.30 | 1.15 | 1.50 | 1.24 | 1.49 |

Every phase is worth about the same, 1.2–1.9 units of x, whether it belongs to a large-amplitude global term
(small n) or to a small-amplitude term (large n). The law counts parameters, not amplitudes, which is what the
entropy form of Round 39 says.

Joint property. Keeping the optimum's phases n ≤ M and redrawing the others gives E x = 0.81–1.10; keeping
n > M and redrawing n ≤ M gives 0.81–1.02. Neither part carries the alignment alone.

## 2. A local equivalent of the conjecture

Let I_1, …, I_K be the pieces of length λ = l/K (a fixed length, ≈ 2.5c, independent of t), each with
m ≈ n₀/K ≈ 0.8 c log K zeros, W_j their sums. Then:

- |W|² ≤ K Σ_j |W_j|² (Cauchy–Schwarz), so a piece-energy bound Σ_j |W_j|² ≤ C n₀ gives |W|² ≤ C K n₀.
- With smooth pieces, Σ_j |W_j|² is (up to constants) (1/K) Σ_c |W(L_c)|² over the K frequency cells within
  2π/λ of L, so the piece-energy bound at every L is the energy form of Lemma U* with J = K.

So, up to constants, the conjecture is: for every unimodular configuration, the zeros grouped into intervals
of fixed length ≈ 5 have piece sums whose total energy is at most a constant times its random value n₀.
Directions play no role. The optimum has piece energy 2.1 × random.

In terms of gaps: a piece is strongly aligned when the gaps between its consecutive zeros are close to
multiples of 2π/L. With ψ = θ + arg f, a gap g between consecutive zeros satisfies g · (mean of ψ' over the
gap) = π, so quantised gaps mean that the mean of (arg f)' over each gap sits near one of the values
L/(2j) − θ'. The conjecture says a K-term unimodular sum cannot lock (arg f)' to that discrete set on more
than a bounded proportion of its n₀ gaps beyond chance: about n₀ conditions, K parameters.

## 3. What a proof along these lines needs

1. Fully aligned pieces: if p pieces have all their zeros within δ of lattice points, Z ∈ V (dimension 2K over
   R) is small at p·m prescribed points. For p·m ≥ 4K and a well-conditioned sampling matrix (exponentials
   e^{i(θ(τ)−τ log n)} at those points), no unit-norm Z does this, so p ≤ 4K/m and these pieces carry
   energy ≤ 4K m = 4 n₀. Needed: a lower bound for the smallest singular value of every such sampling matrix,
   uniformly over the e^{O(pm)} choices of lattice points (a restricted-isometry statement for exponential
   systems). Plausible, not done.
2. Partially aligned pieces: each level of piece energy y·m must cost about y nats of entropy (Round 39), so that
   the number of pieces at level y is ≲ K log(1/η)/y; summing over dyadic y then gives Σ_j |W_j|² ≲ n₀ log m,
   a log log t loss, or O(n₀) with a sharper count. This is the same entropy statement as before, now for a sum
   of K local terms, where large-deviation tools for weakly dependent sums might apply. The obstacle: under
   random phases the K piece functions are not weakly dependent in the usual sense; they share K phases and
   each lives in an m-dimensional local space, n₀ local dimensions in all against K parameters.
