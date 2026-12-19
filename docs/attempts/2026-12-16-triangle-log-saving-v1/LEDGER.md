> **镜野诗缇SiTsk.、小王123 · 研究手稿 v1**　[目录](../../attempts/2026-12-16-triangle-log-saving-v1.md) · [来源与 MIT 许可](../../attribution.d/2026-12-16-triangle-log-saving-v1.md)　文中结论及证明状态为原稿记录，未经本库认证。

# Ledger (internal), state of 2026-12-09

One place for every result on L-goldbach-centered-triangle-log-saving: what it says, how solid it is, where
the proof or the data is, which routes are closed, what is open. For my own use; not polished for others.

Labels. [Theorem]: complete proof in the cited file (standard lemmas quoted with references).
[Lemma, short]: complete short proof here or in the cited file. [Sketch]: argument complete in outline,
details not written. [Numerics]: measured, scripts cited. [Argument]: reasoning without full proof. [Open].

## 0. Task and literature

S(N) = Σ_{a,b≥1, a+b≤N} (Λ(a)−1)(Λ(b)−1). Task: |S(N)| ≤ C N log²N for all N ≥ 2, under RH. RH is a theorem
(Alpöge with Claude, announced 2026-11-20, Lean statement and proof certified 2026-11-21), so the task is
unconditional now.

- RH ⟹ S(N) ≪ N log³N: Languasco–Zaccagnini; Goldston–Yang (arXiv 1601.06902).
- Unconditionally S(N) = Ω(N log log N): Bhowmik–Schlage-Puchta, as quoted by Goldston–Suriajaya.
- RH + their hypothesis (29) (𝓕(x,T) ≪ T log x for T ≤ x ≤ T^{log T}) ⟹ O(N log²N): Goldston–Suriajaya,
  Nagoya Math. J. 250 (2023), Thm 5(B), Cor. 1 (arXiv 2110.14250). They call (29) a new conjecture.
- S(N) differs from the error term in Fujii's average Goldbach formula by O(N) (conditional_theorem.md §7).
- GS Theorem 8 (checked against the arXiv v2 text): RH and 𝓕(x,T) ≪ T ℒ(x) for e^{√ℒ(x)} ≤ T ≤ x, with
  log x ≤ ℒ ≤ log²x, give E(N) ≪ N ℒ(N) log N. With ℒ = (log x)^{2−ε} this is the weak version (3.4) at the
  level of 𝓕. GS Theorem 5(A): 𝓕 = o(T log²T) for T ≤ x ≤ T^A gives o(N log³N); they state it as a
  conjecture. No pointwise bound F(α) = o(log T) is known for any α > 1.

## 1. Results of this project that are proved

1.1 Barrier theorem [Theorem] (barrier_theorem.md). For every large N there is a continuous Beurling system
Π_N with: ζ_N meromorphic, all zeros on Re s = ½ (finitely many, 2M of them);
#{ρ: |Im ρ − t| ≤ 1} ≤ 2 log(|t|+2) for every real t; explicit formula exact (ψ_N(x) = x − 2 − Σ (x^ρ − x₀^ρ)/ρ for x ≥ x₀);
prime measure ≥ 0; and S_N(N) = N (log N)³/(8π) (1 + O(log log N/log N)). Construction: zeros on the lattice
2π/log(N/2) · (Z + 1/8) between N^{1/4} and ≈ 1.35√N/log N. Consequence: no argument using only these
properties (with constants depending only on the density bound) gives log²; the log³ of Goldston–Yang is
optimal at that level. Exact double sums: S/N against (L²/2π) log(T_b/T_a) = 0.975, 0.985, 0.991 at
N = 10⁸, 10⁹, 10¹⁰ (full_lattice_check.py).
Zero count (review 2026-12-14): the lattice density L/2π is 2-4 times the Riemann-von Mangoldt density log(t/2π)/2π on
[N^{1/4}, √N] (in total 4.5, 4.3, 4.1 times the main term at N = 3·10⁶, 10⁷, 3·10⁷), so the corollary covers only arguments
that use the local density bound, not the exact count. With the exact count there are numerics only: the DPP version (below,
barrier_theorem.md §8) and the Round 32 world BN (screen): S - S_real = N (1/6π)[log³(T_b/2π) - log³(γ₁/2π)] within 5% at
N = 3·10⁶-3·10⁷, i.e. ~ N log³N/(48π) [Numerics + heuristic; not written] (rs_maier.md "审阅三条的核对").
Theorem version of BN, conditions (second review, rs_maier.md "审阅第二轮的核对"): move each zero with its multiplicity m_j
(beta weighted by m_j²), so simplicity is not used; M = c(N) sqrt(N/2) with log(c(N) sqrt N) ≍ log N (keeps log³; c = 1/log N keeps
the constant 1/(48π)); positivity on [x₀, 16M²] has no pointwise bound for sum_{γ<=T_b} n^{iγ} better than M (Gonek's error term is
larger there), so either a patch up to x₀ ≍ M² with a new estimate of its effect on S, or a new pointwise bound. Numerically the
margin near N/2 for c = 0.45 stays 0.155-0.167 for N = 10⁸-10¹³ (screen/margin_check.py); it does not tend to 0.
BN family written up (2026-12-14, user: write the BN family as a theorem, with the sign flips; bn_theorem.md). Theorem BN-1
[Theorem]: zeros in J moved with their multiplicity to the nearest point of δ(Z + c_j) (several may share a point, so |ν_j| <= δ/2),
beta weighted m_j², Λ_W = Λ(1 + δ) for n >= x₀: zeta_W is meromorphic on C; in Re s > 0 its only pole is s = 1 and its zeros are the
unmoved zeros and 1/2 ± i s_j; the cluster at s = 0 cancels exactly; N_W(T) = N(T) + O(log T). With x₀ = (N/2)(1 - η) >= 16M²
positivity is the trivial bound (M <= sqrt(x₀)/4). Lemma F [Lemma]: S_W - S = 2 sum g(a) E(N - a) + sum g(a) g(b) exactly, and the
second Fourier coefficient F₂ in the lattice offset c contains none of the real world's own terms. Theorem BN-2 [Conditional on
Lemmas M, E]: for each large N the real system or some W(c) has |S| >= (7/(1536π) - o(1)) N log³N; flips (c + 1/2 on windows) leave
the extraction unchanged, so this holds with octave sums theta_m small. Open: Lemma M (stationary phase on the occupied lattice, p = 2
Landau echo) and Lemma E (the (Λ - 1)(Λ - 1) part of E2 summed trivially over (j, k) is of the order of the main term). Numerics
(screen/bn_harmonic.py, registered; N = 10⁷, 3·10⁷): |F₂|/(A/2) = 0.97-1.00, arg F₂ = -π/2 within 0.02 (BN(c) and the theorem
parameters x₀ = 0.45N, T_a = N^{1/4}); flipped kappa = 4: 0.85, rotated by -0.59 rad (registered prediction (b) failed: it used the
value at fixed c, i.e. a projection); |F₁| <= 0.07N.
E1 review (2026-12-14, user): exact form E1 = -2 ∫ [T(t) + T(-t)] e^{-2iLt} w(t) dt + E1_beta, w = δ^{-1} sum_j m_j 1_{I_j}, I_j the δ-window at γ_j, independent of the flips [Lemma]; the twisted sum's trivial bound 0.033 N log²N is (0.033 + o(1)) sqrt(N)/log N times sqrt(N) log³N, the same power saving the known log³ theorem makes for S; generic large sieve gives only N^{5/4} log³N; window cancellation + Gallagher + Saffari-Vaughan (f part) and a Hormander-type block bound with the trivial local energy (smooth part) give E1 << N log²N [Derivation, not written] (rs_maier.md "E1 的核对").
Inverse theorem, steps 1-2 (2026-12-14, user: start with the inverse theorem; write step 3 as a statement about the real mu;
Remaining candidates checked against the user's criteria (2026-12-14; rs_maier.md "剩下两个候选按三条标准的核对"): extra arithmetic input inside an RH-controllable zero representation, no 1/zeta or 1/zeta'(rho), acting on the quadratic local energy at fixed x. Needle height descent fails (Lemma P_N needs 1/zeta'(rho) or the mean of 1/|zeta| near the line; the needle's own regular points violate NA_loc, so it gives no upper bound). Hooley switch fails: complementary divisors of Lambda = mu * log bring in mu; the BDH switch of moduli under GRH acts only on q >= 2 arcs, while the local energy sits on the q = 1 arc (closed 2026-12-09, NOTES.md Entrance 1). Known inputs meeting all three (Montgomery-Vaughan spacing, sieve upper bounds) stop at alpha = 1 + O(log log T/log T) [Judgement]; sieve information is one-sided (parity), and BN's anomaly is a deficit window.
Chebyshev-Voronoi dilation system (channel (a); 2026-12-14, user: keep the criteria, go with (a); optimise precision, add new quantities; registered; screen/dilation_system.py, dilation_v2.py, N = 10⁷, x = N/2). Exact mu-free identity sum_{m>=1} m^{-1/2} P_T(y/m) = Q_T(y), Q_T the smoothed tau(N) - log N field [Lemma; checked to 1e-7 with all m]. Q flips at T ~ 2 pi sqrt x as Voronoi predicts: |Q|²/E = 0.02, 0.08, 0.53, 1.31 at alpha = 2.12, 1.78, 1.61, 1.50 [Numerics]. Real world: dilated energies at the random level, cross-correlations given by the explicit Landau terms at prime-power ratios, twisted off-diagonals <= 0.09 of sqrt(E E') and falling with T. Barrier test: the screen BN (low patch x0 ~ 3e4) breaks the identity only at the random level (defect 15-37% of its excess) because it reweights all n >= x0 and the alignment is carried to the dilated points; the theorem-version V2 (x0 = 0.45 N) breaks it strongly (defect 1.2x its excess). [Judgement] Only exact per-line cancellation (sum_{m<=h} m^{-1/2-i gamma} ~ 0, i.e. gamma a zero of zeta) separates the low-patch BN, which is knowing the zeros, so this gives no tool. Side fact: the identity forces barriers to reweight far below N/2, where their positivity rests on the random size of sum_j n^{i gamma_j}, not on RH-level bounds (rs_maier.md "Chebyshev–Voronoi 伸缩系统").
Dilation identity, closure analysis (2026-12-15; user's plan: Jutila for the right side, Montgomery and GGOS as lower bounds at the dilated points, the twisted off-diagonal as first target; rs_maier.md "伸缩恒等式的闭合分析", r_prime.md item 60) [Derivation]. P_T(z) = 2 Re Z_T(z) + R(z), R the integer-discreteness part of f's -1, small for z >= T. The zero part of sum_m m^{-1/2} P_T(y/m) is sum_gamma c_gamma y^{i gamma} sum_{m<=y} m^{-rho}, i.e. only a main term pointwise for every alpha > 1 (per-line cancellation); sum_m m^{-1/2} R(y/m) = Q_T(y). So ||Q_T||^2 (Jutila) is the integer part's energy and carries no information on zero alignment. Expanding ||sum_m m^{-1/2} Z_T(./m)||^2 ~ 0 gives a sum rule: the twisted off-diagonal term is T(x) = -N_k log T int_1^alpha (F - 1) + O(N_k) for every alpha > 1 (Montgomery for alpha' < 1, where int_0^1 (F - 1) = 0). Hence it cannot be bounded on its own: the plan reduces NA' at alpha to the averaged pair correlation on (1, alpha) to precision O(1/log T), upper and lower; with o(1) precision positivity gives E(x) <= (alpha - 1 + o(1)) N_k log T (alpha - 9/8 with GGOS). An independent bound on T needs two-time correlations, i.e. binary prime correlations along mn - m'n' = h with power savings.
Closed 2026-12-15 (user): the O(1/log T)-precise average on (1, alpha) is not weaker than NA': differencing in alpha gives O(1/log T) on windows of width 1/log T, and smoothness plus positivity of F at that scale give F = O(1) pointwise; on the prime side it is the short-interval variance asymptotic to O(hX) (Montgomery-Soundararajan level). The zero part of the dilation identity encodes only zeta(rho) = 0 and comes back to the standard mechanism 'pointwise <= log T x local average'.
everything in mean square; run flipped BN as well) [Numerics, registered; screen/inverse_decomp.py, N = 10⁷]. Step 1 is an identity:
P_T(y) = 2 Re Z_T(y) + small (Guinand-Weil with the triangle kernel); relative L² error 2e-4 (real), 0.024-0.043 (BN worlds, from the
Re s = 0 singularities). Flipped BN spreads its energy excess over ~10x more lobes than BN, at |u| ~ 0.05, with nothing at the
alignment point (central-bin ratio ~1, BN ~100); its lobes are still 8-14 real RMS, so first-power window statistics miss it and
mean squares do not. Step 2 (Lambda = mu * log, d > 300, smooth dyadic blocks in m): kappa_c = 5.0-7.7 ~ 0.12 log²T (post hoc);
blocks with m <~ T/6 each carry about the total, m >= 4T is negligible; sharp blocks gave 24-181, an artefact of cutting smooth
m-windows. Block b has spectral amplitude -L_b(rho)/zeta'(rho) at each zero, summing to 1 over b, so blockwise bounds need negative
moments of zeta'(rho) (J_{-1}(T) >= (3/2pi³ - eps)T under RH and simple zeros, Gonek 1989, not checked) [Derivation]; the joint bound
is NA' itself. Step 3 must use arithmetic of mu that does not pass through the zeros (multiplicativity), at square-root precision
in mean square (rs_maier.md "反向定理第 1–3 步").
Novelty (agent search, Round 43): no Goldbach-type or pair-sum result for Beurling primes found; closest are
Diamond–Montgomery–Vorhauer (Math. Ann. 2006), Broucke–Debruyne–Vindas (Adv. Math. 2020, arXiv 2004.11501),
Broucke–Debruyne–Révész (arXiv 2309.01567, systems with prescribed finite zero sets: the reference to check
for a discrete version).
Not written: discrete-prime version (numerically to 10⁸, Round 7), version with Riemann–von Mangoldt density
and Montgomery statistics (determinantal lattice process, numerically to 10⁸), and Theorem B′ reaching
heights N^{3/4} (Round 24, looked doable).
Update 2026-12-14 (user's three remarks, checked step by step; barrier_theorem.md §6–§8, r_prime.md items 43, 45):
(a) Scope. Theorem B is a family {Π_N}; the corollary excludes only arguments whose C and N₁ depend on the density
constant alone (not on x₀, the lowest zero height or the growth of ζ_Π). Excluding "N₁(Π) for each system" needs one system
that violates the bound at infinitely many N (splicing, open; the Round 8 sketch would only cover arguments that use a
zero-free region and prime-side estimates). H_N has exponential type log x₀, so ζ_N has infinite order; no functional equation.
(b) Discrete version now written (§7, Theorem B_disc): quantile placement gives |Π_P − Π_N| ≤ ½ (unit masses) or
≤ ½(1 + log log₂ x) (Beurling primes with powers; M → ⌊M/2⌋, L ≥ 14); ζ_P has exactly Z_N in Re s > 0;
S_P − S_N = O(N log N), resp. O(N log N log log N). Zeros unchanged, so no Montgomery α-term: the atoms' diagonal sits in
e^{G}, G = log ζ_P − log ζ_N. Broucke–Vindas (arXiv 2102.08478) Thm 1.2 gives bounded discrepancy and square-root
cancellation; Diamond–Montgomery–Vorhauer and Zhang give only √x discrepancy at t = 0.
(c) Montgomery (DPP) version partly written (§8): positivity forces x₀ ≍ n log n ≍ √N log N (measured 2.38, 2.46 n log n);
concentration Lemma C for DPP linear statistics; S₀₁ ≪ N^{3/4}(log N)^{3/2}; main term (1/6π)[log³(t/2π)]_{T_a}^{T_b}.
Missing: the DPP version of 4.9 with concentration of S₁₁, and property 2 with high probability.
Broucke–Debruyne–Révész (arXiv 2309.01567): "prescribed finite zero sets" not confirmed from its abstract and introduction.

1.2 Elementary identities [Theorem, Lean-checked] (edge_layers.md §1, §3; lean/EdgeIdentity.lean, Round 23).
With E(b) = ψ(b) − ⌊b⌋ and C(n) = Σ_{b≤n} E(b)E(n−b): S(N) = C(N) − C(N−1); Σ_{j<h} S(N−j) = C(N) − C(N−h);
Cauchy–Schwarz bound for C. Under RH (Cramér mean square Σ_{b≤n} E(b)² ≤ A n²): window averages of S over
length h are ≤ 2A N²/h, and a soft edge gives |S_w(N)| ≤ A N ∫|w''| (O(N) for a fixed soft edge). The whole
difficulty is going from window length N/log²N down to length 1.

1.3 Conditional theorem [Theorem] (conditional_theorem.md §0–7). RH + NA ⟹ |S(N)| ≤ C N log²N, where
NA: 𝓕(x,T) := Σ_{0<γ,γ'≤T} x^{i(γ−γ')} 4/(4+(γ−γ')²) ≤ C₀ T log x for x ≥ x₀, 2 ≤ T ≤ x².
Route: S = C(N) − C(N−1), hard-edge layers, a variance bound for primes in short intervals from NA (Lemma 3),
Gallagher. The implication itself is GS 2023's; the route is different.
Theorem′ (§9): the smaller range e^{(log x)^{2/3}} ≤ T ≤ x² (α ≤ (log x)^{1/3}) suffices, using
Saffari–Vaughan; GS's (29) asks α ≤ (log x)^{1/2}. Not a corollary of GS Theorem 8 (whose range for
ℒ = log x is α ≤ (log x)^{1/2}); §9 handles the extra band by its own layer count (checked, Round 43).
Loss carries linearly: 𝓕 ≤ C λ T log x gives |S| ≪ λ N log²N (used in 3.4).
Update 2026-12-14 (step-by-step check, r_prime.md item 44): Theorem′'s proof holds. Two omissions fixed: the h log⁴N term
of the top-layer sum (its total is < H log⁴N ≤ N log²N by the choice of H) and the same term in edge_layers.md
Proposition 2. NA′ is used only at x ∈ {X, 2X}, T ∈ [X/H, X). Positioning (checked against arXiv 2110.14250v2): Theorem′
is a range improvement of GS Theorems 5(B)/8 at ℒ = log x. GS make every layer h > 2x e^{−√ℒ} cost ≪ h x ℒ by
Saffari–Vaughan (their Lemma 1), which forces the lower end e^{√log x}; §9 sums the Saffari–Vaughan costs of the top
J₀ ≍ (log N)^{2/3} layers, Σ_{j≤J₀} N j² ≪ N log²N. No ℒ in Theorem 8 gives this (NA′ through Theorem 8 gives only
N (log N)^{7/3}). RH + (29) ⟹ NA′; the converse is not known and no separating world has been constructed; (24)
implies neither. Languasco–Perelli–Zaccagnini 2012/2016/2017: no Goldbach-average results; their short-interval
statements use polynomial ranges, but the ψ bound of LPZ16 Theorem 3 has a free lower end U(x) (as far as checked,
not exhaustive).

1.4 Transfer inequality T and Theorem AA, almost all N in logarithmic density [Theorem; blueprint B7] (almost_all.md).
Theorem T (RH):
|S(N)| ≤ C N log²N + C Σ_r (N/2^r)[𝒮(N/2^r) + 𝒮(2N/2^r)], 𝒮 = dyadic sum of 𝓕(x,2^m)/2^m.
Corollary 1: RH + NA_avg (𝒮(x) ≤ C₀ log²x) ⟹ task. Theorem AA (RH alone, with Montgomery's theorem for
α ≤ 1): Σ_N φ(log N/log Y)|S(N)|/(N² log²N) ≪ log Y; for fixed λ the N with |S(N)| > λ N log²N have upper
logarithmic density ≪ 1/λ, and for any ω(N) → ∞, |S(N)| ≤ ω(N) N log²N outside a set of logarithmic density 0.
Novelty: GS 2023 has no mean-square or almost-all statement (an agent read the full text, Round 43);
2306.04807, 2306.09102, Languasco–Zaccagnini and Goldston–Yang seen only as abstracts; systematic check in
Round 73 (lit_check.md). Names: Theorem AA = B7 (proved); Theorem A = B8 (mean square, sketch).

1.5 Local-to-global lemma [Lemma, short] (rs_local_global.md §2). NA_loc (per window [t_j, t_j + c√t_j],
∫e^{−2|τ|}|Σ φ_j(γ) e^{i(L+τ)γ}|² dτ ≤ C₁ n_j for L ≥ L₀) ⟹ 𝓕(x,T) ≤ C₂ T log T + C₃, hence NA, hence the task.
Error terms: |E| ≪ √T log³T, cut window ≪ √T log²T.

1.6 Volume lemma [Lemma, short] (rs_stability.md §1). Tail μ(F > s) ≤ A e^{−s/σ²} plus stability on cubes
of half-width η ⟹ sup F ≤ 4σ²(K log(π/η) + log(A/p)).

1.7 Needle theorem [Theorem modulo Lemma P_N; Lemma P_N open] (needle_theorem.md, Round 49). For the needle
a_n = n^{iτ0}, τ0 = t − K/2, c = 2: F = 2 Z(τ − τ0) cos Θ(τ) + O(K^{−1/2}) in the strip abs(Im τ) ≤ 1/log K
(Titchmarsh 4.11 + functional equation; proved); the zeros of the main part are the regular points R and the
ζ-zeros Q (proved); E_R(L) = (2Θ'²/π)(w*/j)κ(1 + o(1)) at the j-th resonance, ≥ 0.13 log K · n₀ for j = 2
(stationary phase; proved; matches t = 10⁶ numerics to 5 %). Dichotomy (given Lemma P_N: the zero sum of F differs
from that of R ∪ Q by o(E_R) in energy): either the needle violates NA_loc by ≍ log K, or ζ's own zeros at some
height in [K/2, 6K] do. Lemma P_N: strong collisions handled by averaging τ0 (Fubini); the first-order zero shifts
need cancellation or small-value control of ζ near its zeros (negative moments of ζ'(ρ)) — open. Numerically the
error energy is 0.29 n₀ (10⁵), 0.16 n₀ (10⁶), ζ's low zeros at the random level.

1.8 Arithmetic side of the band amplification law [Lemmas 1, 2 and Proposition 3 proved; the unresolved range only heuristic
and numerical] (arith_lemma.md; rs_maier.md "算术一侧的引理"). Objects: F_N(x) = Σ_n Φ(n/N)(𝔖(n) − 1)e(nx), a smooth band
weight w_θ of relative width δ, ν = Σ_{q≥2} μ²(q)φ(q)⁻⁴ Σ_{(a,q)=1} δ_{a/q}, z = θ√N = h/(π√N).
Lemma 1: ν((0, β]) = (K′/3)β³ + O(β^{7/2−ε}), K′ = 12.0058, the constant of the amplification law.
Lemma 2: for θ ≥ N^{−1/2+3ε}, i.e. h ≥ πN^{1/2+3ε}, ∫|F_N|²w_θ = N‖Φ‖²∫w_θ dν + O(N^{1−ε}θ³). So the arithmetic part of
the law holds rigorously where it is large (x ≫ 1).
Proposition 3: for every band, ∫|F_N|²w_θ ≪ (log N)(log log N)²(Nθ³ + θ log N); for z ≤ 1 this only gives 𝒜² − 1 ≪
(log log N)²/δ.
Numerics, N₀ = 1e5-1e7: the ratio to the diagonal behaves like 1 − 0.2/z² for z > 2 and like 1.4 z for z < 0.5
(slope 1.00 ± 0.08); a registered check at N₀ = 2e7 (n in [2e7, 4e7]) passed all three criteria, slope 1.08 ± 0.10. Heuristic: the short-interval variance of squarefree numbers grows like H^{1/2}.
The bands h ≤ T_b of the paper formulation have z ≲ 0.43/log N; there only Proposition 3 is proved. Literature (arith_lemma.md §5.3):
Gorodetsky-Matomäki-Radziwiłł-Rodgers, GAFA 31 (2021), Thm 1: variance ~ C√H for H ≤ X^{6/11−ε} (Hall 1982: X^{2/9−ε}); Thm 3: RH iff the
variance is ≪ H^{1/2+δ} for all H ≤ X^{1−ε}. Our weight μ²(q)(q/φ(q))² has Dirichlet series ζ(s)/ζ(2s) times an Euler product absolutely
convergent in Re s > 0, so a weighted Thm 3 (not done) plus three elementary steps would give, under RH, ℰ ≪ z^{1−δ}𝒟 for every band
h ≥ N^ε, hence an arithmetic part O(log^{−5+δ}N) in the bands h ≤ T_b. The random side (four-point correlations of zeros) is not touched.

## 2. Routes that are closed

- RH-level information alone (zeros on the line, local density, explicit formula, positivity) [Theorem 1.1].
- The website's window-moment cut (p60src, blueprint §4) [Proof, short]: its open half bounds sharp-cutoff
  window second moments for h > log N; the window h = 2^{⌊log₂N⌋} alone forces |ψ(N) − N| ≪ √N log N under RH, a
  one-log improvement of von Koch. Our Lemma 6 uses a smooth cutoff and avoids that term.
- Positivity protecting zeros above √N [Numerics + Argument] (spread_world.md, Round 24): worlds with
  positive prime measure resonate down to α ≈ 1.6; S ≥ 16.4 N at N = 10⁷, half from zeros above √N.
- Hard-edge layers (edge_layers.md, Round 17): reduce to a one-log saving in Selberg's short-interval
  variance = pair correlation at α ≥ 2 [Argument].
- Functional equation (fe_route.md, Round 18) and Alpöge's method (alpoge_route.md, Round 19): nothing
  beyond the explicit formula / RH-strength, one-sided, long averages [Argument].
- OpenAI's arithmetic tensor geometry (abc and ERH manuscripts of 2026-12-12; openai_tensor_route.md, Round 74)
  [Argument]: a Stepanov–Bombieri argument over Z (multiplicity from Fermat's congruence, a geometric tensor
  functional with an adelic product formula). Output: an upper bound for weighted prime sums over dilation-persistent
  unions of intervals at precision X^{−1/2+δ}. RH-strength, one-sided, linear in the primes, multiplicative.
- Circle method, bilinear forms, averaged twin primes (Round 26): end at Montgomery's diagonal α ≤ 1 or need
  prime-pair input [Argument].
- Converse (converse.md, Round 25) [Numerics + Argument]: a world with alternating band directions keeps the
  zeros aligned (NA, NA_avg, (29) all fail) while |S(N)| ≤ 0.12 N log²N for all N. The task is strictly
  weaker than pair-correlation bounds. Same on the prime side (j_spike.py, Round 27): short-interval variance
  near N/2 about ten times the real one and growing, so the task does not imply Selberg-minus-one-log.
- Re-weighted real primes (reweighted_world.py, Round 32) [Numerics]: smooth weights 0.16–2.48 on the real
  primes, lowest 954 real zeros nudged onto the lattice; S(N)/N 1.25 → 9.38 at N = 9·10⁶. A proof must use
  Λ(p) = log p exactly (the Euler product), not only that primes are integers.
- Per-window bounds [Sketch] (rs_chain.md §1, rs_local_global.md §4): one frequency per window gives only
  (log N)^{5/2}; the multi-frequency energy form gives log² but implies NA_loc, hence NA. So any argument
  that bounds height windows separately must be at least NA-strength.
- NA′ through Hardy–Littlewood errors, and "the barrier world has no Farey spectrum" (side chat, user's review 2026-12-14;
  rs_maier.md "侧聊的四个想法与用户的审阅") [Argument]. Splitting NA′ into diagonal + singular-series mean + the (h−k)-weighted
  mean of E(X;k) := Σ_{n≤X}Λ(n)Λ(n+k) − 𝔖(k)X is the Goldston–Montgomery equivalence in HL-error form:
  J(X,h) = hX log(X/h) + O(hX) + 2Σ_{k<h}(h−k)E(X;k), so J ≪ hX log X iff the weighted E-mean is ≪ (X/h) log X.
  As written this needs h ≤ X^{1/2}/log²X; for larger h the first-moment term −2h∫(Δψ − h), of size h²X^{1/2} under RH, must be kept.
  MRT (PLMS 118, 2019) and Mikawa bound Σ|E| and lose the cancellation in k, short by ≍ h(log X)^{−A−1}. BDH under GRH acts on the
  q ≥ 2 arcs only; the q = 1 arc is the zeros up to X/h, i.e. 𝓕 again. The barrier system satisfies the same explicit formula, so
  "pair correlation is controlled by prime-pair correlation" holds in both worlds. The Farey spectrum sits on the major arcs and is
  what makes the small-N towers, so it cannot exclude them. Finite-height measurements of 𝓕_k (at x ≤ 4·10⁶ the NA′ range is only
  α ≤ (log x)^{1/3} ≈ 2.5) and prime-side variances (already in Montgomery–Soundararajan math/0003234) cannot test unbounded α.
  Still doable: the arithmetic-side lemma, a mean-square bound for the band-passed singular series. It does not touch the q = 1 arc.
- Montgomery's theorem plus positivity at the level of F(α) (fork_falpha/F_alpha_peaks.md; rs_maier.md "F(α) 在 α > 1 的峰")
  [Proposition, checked]. These give (F∗K)(b) ≤ (F∗K)(0) for K̂ ≥ 0, hence Fejér averages ≤ 4/3 + o(1) on unit α-windows.
  𝓕(e^{s+δ}) ≥ e^{−2|δ|}𝓕(e^s) makes pointwise bounds equivalent to 1/log T windows, so one log T is lost. The 2-periodic
  extension of |α| + T^{−2|α|}log T is positive definite, has mean 1 + o(1), satisfies (4 − ∂_s²)𝓕 ≥ 0, and equals log T
  at α = 2. So no argument using only these properties bounds F(2) by o(log T).
- Quantum chaos, i.e. periodic-orbit theory (rs_maier.md "量子混沌与 H 的补回"; user 2026-12-14) [Literature + Heuristic]. The lost
  factor H is the diagonal approximation K(tau) = tau growing past the Heisenberg time. Physics restores K = 1 for tau > 1 in two
  ways: orbit-pair correlations (Bogomolny-Keating, i.e. Hardy-Littlewood; this is our Farey spectrum), or Riemann-Siegel
  resummation of the numerator determinants with identical pairings to the unresummed denominators (Heusler et al., PRL 98 (2007);
  Keating-Mueller, arXiv 0708.2375), whose number-theoretic form is the swap term of the ratios conjecture (Conrey-Snaith,
  math/0509480). Both are heuristic and both come back to Hardy-Littlewood or ratios; no source derives tau > 1 from the functional
  equation alone. The sieve recovers one log only: F(alpha) <= (pi^2/4) alpha (1 + (4 pi/3)(C_S - 1) H/log x)(1 + o(1)) for
  T <= x <= T (log T)^A, C_S = 8 (Selberg) [Proposition, proof sketch checked, constants not written out] (fork_falpha/peak_bound.md
  §7.1, corrected in rs_maier.md "分叉会话结论汇总的核对").
- The screen (screen/screen.md; rs_maier.md "筛子"; user 2026-12-14) [Numerics, N = 10⁷]. Real primes reweighted by a barrier density,
  Lambda(n) f(n) (BR: full lattice; BRD: DPP lattice with Riemann-von Mangoldt density and Montgomery's alpha < 1 statistics), keep
  the local Hardy-Littlewood shape of the real primes for k <= 2000 (residual rms 0.461 against 0.454) and still give S(N)/(N log^2 N)
  = 0.24 resp. 0.031 (real 0.002). So local prime-pair arithmetic does not exclude the barrier; the difference from the real world
  is the weights (Lambda f against log p), seen only through large-scale quantities: the amplitude b - 1 = <(f-1)^2> (BR 0.0025 at
  49.6 se), the variance at alpha about 2.5-2.9 (|z| 43-246 with the real-world noise), coherent k-sums, and zero alignment.
  Correction (version 3, N = 3·10⁶, 10⁷, 3·10⁷; rs_maier.md "筛子第三版") [Numerics]: with a block jackknife over n the amplitude
  is not significant (the OLS se was 11-16 times too small; at 10⁷ BR is 2.0 and BRD 0.9 real-world jackknife se). The Round 32 world
  (BN: real prime powers with smooth weights, the lowest 0.45 sqrt(N/2) real zeros nudged onto the lattice, zero count exact) is the
  hardest barrier: same HL shape and amplitude as the real world, S/(N log^2 N) = 0.033-0.041, separated only by local quantities
  (window deficit D = -0.43 at h = 0.64 sqrt(x) log x near N/2, 11-21 sigma; variance at alpha 2.5, 10-18 sigma; F_n peak 3.8-4.5
  at alpha 2.1, 30-67 sigma; coherent k-sums). B, B1-B3, BR, BRD violate the Riemann-von Mangoldt count (2.0-5.5 times the main term).
  Review (2026-12-14; rs_maier.md "审阅三条的核对") [Proposition + Numerics]: in Re s > 0 the BN zero set is exact (simple zeros,
  exact count; the explicit formula holds by residues), but zeta_BN has signed zeros and poles on Re s = 0 from (Lambda - 1) delta
  (their share of the window deficit is 1-6%). BN lacks Lambda(p) = log p and the functional equation. It shows that RH and the
  count in Re s > 0, positivity and prime-power support cannot prove D > -0.43 (one-sided); it gives no limit on what they can prove.
  Where the log lives [Heuristic + literature; Gonek's statement checked by the user against arXiv 2601.18025 Thm 2]: S/(N log²N) ≈ (log 2/2π) sum_m theta_m² (log(T_m/2π)/log N)²
  over octaves m (theta_m = aligned fraction); theta_m <= 1 - eps only changes the log³ constant. Positivity limits full alignment to
  T <~ π sqrt(x)/log x; Gonek's uniform Landau formula bounds theta(T) only above T* ≈ 6π sqrt(x) log log x (x = 5·10⁶: about
  1.25·10⁵, against T_b = 1427), and those octaves give O(N log²N). So a log² proof must make sum theta_m² (log T_m/log N)² = O(1) on
  [N^eps, sqrt(N)/log N], where neither positivity nor Landau-Gonek says anything; per octave on average one log below positivity.
  T <= sqrt x is alpha = log x/log T >= 2: the same region as the k-direction cancellation of the NA′ bullet above (r_prime.md
  items 54, 55); the screen's kcancel statistic (sqrt X <= h <= X/10) lives there.
  Correction (same day; rs_maier.md "θ 版定理′的检验") [Numerics + derivation]: S's zero double sum is a holomorphic quadratic
  form in v = (N/2)^{iγ} whose kernel couples only |γ - γ'| <~ sqrt γ, so flipping the sign of v on windows longer than sqrt γ
  keeps S and kills the first-power octave sums theta_m. At N = 10⁸: S at 0.92-1.20 times BN with sum w theta² (sup over
  |u| <= 0.05) at 13-15% of BN. A theta-version of Theorem' must use a local energy (NA-type), not theta_m. Sign-random alignment
  escapes positivity and Landau-Gonek (both first-power): at N = 10⁸ it uses zeros up to 1.7 sqrt x (dip 0.89) and gives S/N
  16.4-18.7 against BN's 13.75; heuristically up to x^{2/3}/polylog. So for the quadratic alignment S depends on, the region
  without pointwise information is alpha >= 3/2, not alpha >= 2; the alpha >= 2 statement holds for sign-coherent alignment.

## 3. Open statements, weakest first

3.1 The task.
3.2 Conjecture D (real_function.md, Round 30): the height bands' contributions do not add up with one sign,
Σ_m Z_m(N) ≤ C log²N. Exactly the extra information the task needs beyond RH (2, converse). No mechanism
known. Real data: band correlations ≤ 0.012, max 1.04 against 2.67 if all bands had one sign.
Update 2026-12-14 (band survey, band_survey.md; rs_maier.md "BS", "BSR"; r_prime.md item 50): (a) correction: band correlations
≈ 0 are automatic for bands with disjoint frequencies (even in a full-lattice tower world), so the 0.012 above is no evidence;
the evidence is max/coincidence/event structure against shuffled bands. (b) Zeros to 1e5, 61 pair bands, N in [1e5, 1e11]:
for N <~ qT/pi the high zeros carry the large-modulus part of the singular series and the bands lock in phase (real cross-band
towers, |Z| up to 1.70, bounded by A(N) << N); Round 30's split S = A + N/2 + Z double counts there. (c) For N in [1e8, 1e11]
the bands are indistinguishable from independent ones and from GUE worlds; a tower with every band up one sd at once would be
seen, none is. So the random form of D can only be stated for zeros with gamma << N [Numerics, finite height].
Update 2026-12-14 (band survey stage 2, zeros to 1e6, 79 complete pair bands to h = 4.76e5; rs_maier.md "BS 第二期：结果", r_prime.md item 51):
(d) the singular-series content of a band follows a parameter-free law from the Ramanujan expansion, A^2 - 1 = (K'/2 pi^2) h^2/(N L^2),
K' = 12.006, L = log(h/(pi e)); confirmed on the 26 new bands (fitted c 0.863 against the predicted 0.895; the version without the log
is excluded); it overestimates below x = h/(sqrt(N) log(h/2pi)) of about 0.2. (e) For N <= 1e7 the zero bands are the band-passes of
S/N (corr >= 0.994) and split as Z_m = A_m + R_m, A_m being the singular series in amplitude and phase, R_m uncorrelated with it;
R_m is below GUE where theta = h/(pi N) >~ 1e-3, set by theta and not by A's share; 86% of the random variance sits in bands h < 1000,
where R matches GUE. (f) For N in [2e10, 1e11]: no tower; a diffuse 2.1 sigma excess in hi5k sign agreement and max K = 8 at the edge
of the shuffles, kept open. (g) Correction to (b): with per-decade normalisation and shuffles the stage-1 D_5 excess is P_hi 3.68
against [2.26, 3.11], not 7.35 against 2.1-3.1; in stage 2 the bands align in D_6, D_5 cannot tell, and in D_7 the envelopes move
together while the signs do not [Numerics, finite height].
(h) Exploration (rs_maier.md "BS 探索", "X1 结果", "X1 结果的更正", "X2 结果"; r_prime.md item 52): the fine structure of the
single-zero form factor just above alpha = 1 is the Farey spectrum of the Hardy-Littlewood singular series, the known heuristic
formula of Bogomolny (arXiv nlin/0011023, sec. 3.1, eq. (95), sum over all coprime p, q >= 1; also Keating-Smith arXiv 1903.07057;
equation numbers as supplied, not checked): peaks at H = 2 pi e^s/gamma = q/p with heights proportional to mu(q)^2 phi(q)^-2 q/p.
Peak-by-peak check on zeros in [1e6, 2e6], registered: positions, absence for non-squarefree q, relative heights within a few
percent, including H = 1 (ratio 0.48 against 1/2) and H = 6/7. On the Bragg lines alpha = 2, 3, 4 alone the power matches GUE
(gamma <= 9e5) and 1 (gamma in [1e6, 2e6]) within 1.1-5.3 percent standard errors, so the bands conceded in B5 are where the
chain cannot prove its bound, not a resonance of zeta [Numerics, finite height].
Edges of the Farey cluster (rs_maier.md "Farey 峰簇两端的独立检验：结果", registered, run once; zeros in [1e6, 2e6], H in
[0.074, 0.74) and (20, 270]): all 55 peaks above 5 sigma sit on Farey sticks (offset sd 0.002), the feet are flat to about 5 percent
of the peak, and the end peaks are 5-7 percent weaker than the formula calibrated at H = 2 (2.6-4.3 sd), the same as for gamma in
[5e5, 1e6] [Numerics, finite height].
(i) BS2R (rs_maier.md "BS2R：结果"; registration "注册：Y‴ 复检 BS2R" and "BS2R 核对细则与补充登记"). With 2000 shuffles and Holm the
Y''' edge excess of stage 2 is not significant: p = 0.092, 0.035, 0.352 for max|Z|, mean P_hi (hi5k), mean P_hi (hi50k), Holm 0.18,
0.10, 0.35 (the 40-shuffle quantiles of stage 2 were too low). On the independent range N in [1e11, 1e12] the real world shows no
excess, p = 0.92, 0.87, 0.60. The registered GUE-control clause failed in one scale-dependent entry: max|Z| of GUE world 103,
caused by the world-to-world spread of the low-band variance (sigma_sum 0.240-0.282); the clause was also too strict, since
P(all 12 inside) is about 0.95^12 = 0.54. Finite-height term on the new range: b = 0.089 +- 0.022 (stage 2: 0.121 +- 0.016).
No local phase clustering at the Y''' events (z = 1.69). The q-correlation sd is largest in the real world on Y''' and Y''''
(not registered) [Numerics, finite height].
(j) Tower regions stacked and joined (rs_maier.md "塔区叠加 TS：结果", "塔区连接 TC：结果", "补登记：TC′", "TC′：结果"; registered;
r_prime.md item 59). BS2R envelopes, 79 complete bands, five worlds, N in [2e10, 1e12]. A tower is the highest |D| in a zero-to-zero
run of D with |D| >= 2 sd, on two scales: A (bands h < 1105, 74-104 towers per world) and B (h in [1562.5, 6250), about 1100).
[Lemma] Under LI, bands whose lower edge is at least twice the highest detection frequency have conditional mean exactly 0 at the
towers, whatever the selection (shift the phases of the higher zeros by pi); the same holds in GUE worlds. Stacked: these bands
do not take part (real P-bar +1.13 (A), -0.45 (B), inside the GUE spread; nothing at any lag from start to end), so any per-band
same-sign participation is below 0.037 s_m (A), 0.012 s_m (B); power inside the towers, body profile, top curvature, asymmetry,
length and 90 % width match GUE. Top: the body is a smooth dome; at full resolution the maximum sits on a crest of the high-band
ripple about 2 sigma_R above the dome top and 0.02 l away, with about 1.4e4 times the dome's curvature, and is round again at
1e-6; real = GUE. Joined end to end: about a third of neighbouring B towers (8-13 % for A) share a zero, which broke the
registered random-placement null in all five worlds (TC1, TC3); with adjacent towers merged into blocks (TC', post hoc) the
spectrum and the seams match random segments in every world, and the order of the towers (sign correlation of neighbours -0.31
(A), -0.27 (B), heights uncorrelated, gap/length 2.5 and 5.0) matches GUE [Numerics, finite height]. [Derivation] The pointed
look of the F tower is the kernel e^{-2|tau|} of w = 4/(4+u^2), round only for |u| <~ 1/T; the BN S tower is flat for
|v| <~ 1/(2T_b) and falls like log^3(1/|v|) (to leading order 90 % height at N|v| ~ N^0.515, half height at N^0.587); on the
integers S zigzags by about N between parities (odd N: R(N) = -N + O(sqrt(N) log^2 N) under RH).
Random-wave check (rs_maier.md "随机波模型 RW：结果"; registered): a Gaussian process with the same band spectrum reproduces the B towers: rate 286 per unit y (GUE 281, real 289), adjacent share P(j = 1) 0.333 (0.335, 0.335), sign correlation of neighbours -0.298 (-0.300, -0.273), gap/length 5.17 (5.22, 5.05), mean length 5.66e-4 (5.71e-4, 5.70e-4), all within 2.4 model sd; exactly, the sign product of neighbouring towers is (-1)^j for j runs apart. So the joined picture shows wave groups set by the spectrum [Numerics, finite height].
3.3 NA_avg (1.4) ⟸ NA (1.3) ⟸ NA_loc (1.5).
3.4 Weak NA_loc: loss (log t)^{1−ε} per window ⟹ |S(N)| ≪ N (log N)^{3−ε} (by 1.3's linear loss and 1.5).
Would already improve the known N log³N. In pieces: average alignment fraction ≤ m^{−ε/2}. Reduced to one
large-deviation estimate (T_weak): P(PE ≥ n m^{1−ε}) ≤ m^{−CK} for random phases (rs_weak.md) [Open].
At the level of 𝓕 this reduction is GS Theorem 8 (§0). A per-piece bound m^{−C} does not give (T_weak); it
needs exp(−C m^ε log m) (rs_maier.md §3). The torus form of (T_weak) is false (3.5).
3.5 Riemann–Siegel class conjecture (Rounds 33–42) [FALSE on the torus, Round 44]. Unimodular K-term sums
Z = 2 Re(e^{iθ} Σ_{n≤K} a_n n^{−1/2−iτ}), windows of length c√t, n₀ zeros:
Σ_j |W(L_j)|² ≤ C (K + J) n₀ for J frequencies one per cell (energy form of U*); equivalently piece energy
Σ_j |W_j|² ≤ C n₀ over pieces of length l/K. Implies NA_loc for ζ (with the Riemann–Siegel remainder and
the Lipschitz smoothed sum W̃), so it contains F(α) ≪ 1 on average for all α ≥ 1: at least as hard as the
averaged upper bound in Montgomery's pair correlation conjecture. False for free coefficients (needles of
one or two dominant terms, F² ≈ 0.05–0.1 at every height to 10²⁰).
Proof route: volume lemma (1.6) + tail (T) ⟺ "alignment costs entropy" (Donsker–Varadhan) + stability (S).
Jumps removed by W̃ (counts complex zeros near the line with a smooth weight); second-order part of (S) open.
Counterexample (rs_maier.md §5): the Bohr-resonant configuration a_n = n^{iτ0}, τ0 = t − dK, turns the sum
into ζ(½+iu) at low heights u = τ − τ0, Z ≈ 2 Z_ζ(u) cos(θ(τ) − θ(u)), so about half the zeros form a regular
family. Excess piece energy ≈ 0.15 (log K/α) n₀ near α ≈ j/2: measured 0.41, 0.65, 0.86 at t = 10⁴, 10⁵, 10⁶
(formula 0.79 at 10⁶). Climbs from random starts never reach it. So (T) and the self-bounding route (§4 of
rs_maier.md) cannot hold uniformly in K; the volume lemma is fine, its hypothesis fails.
3.6 Conjecture R (rigidity, Round 44) [Open]. Large piece energy (≥ (1+y) n₀, y ≥ y₀) forces a large overlap
sup_{τ0, χ real, small conductor} abs(Σ a_n χ̃(n) n^{−1/2−iτ0}) ≥ K^{δ(y)}. ζ's windows have overlaps ≪ t^ε
(RH ⟹ Lindelöf; Weyl-type bounds for fixed χ) [Argument], and Bohr-type small-prime resonances make no needle
[Numerics]. R plus a restricted tail and stability statement would give NA_loc for ζ.
Round 47 (rs_maier.md §8): τ0 must be restricted to within O(K) of the window, and closeness must count almost
all terms (ρ is too coarse: the ζ window has ρ = 0.66–0.79 and no needle effect). Climbed maxima (PẼ ≈ 2×
random, not growing from K = 40 to 126) are as far from templates as random phases. With the restriction, R
implies NA_loc for ζ, so R is at least as hard as the task; the near-template half looks provable.
Round 48 (rs_maier.md §9) → R′: templates are collapses to a Hardy-Z-form function at a low height (ζ shifts
strongest; real-character twists with the unimodular patch weaker; Lerch e(λn) n^{iτ0} and mixed collapses
make no needle); closeness is measured on the coefficients up to about C√K (randomising n ≤ 0.1K kills a
needle, randomising the top 20 % does not). Walking out from the needle and re-climbing finds no ridge: starts
at D ≥ 0.4 end on the random-start plateau 2.4–2.6 (flat for K = 40…399), near-needle climbs reach 2.6–3.1 and
stay near. c = 3 changes nothing measurable.
3.7 Step 4, the bridge to the zeros (Round 50, rs_maier.md §10). (a) Model ↔ ζ: the bare main sum differs from
ζ by t^{−1/4} and moves zero-sum energies by 0.2–0.9 of the random level at t ≤ 10⁴ (rs_bridge.py); with the
first Riemann–Siegel correction C0 in the model the difference is O(t^{−3/4}) and the argument principle (RH
lower bound on Im τ = ±2/log log t) closes the bridge with crude bounds [Argument]. (b) Smoothing: the
|Z'|-weighted energy of rs_selfbound2 would need a lower-tail bound for ζ'(ρ) (Lemma P_N's wall); the Im-weighted
W̃ of Round 39 equals the true zero sum for ζ by RH, so use that. Hence steps 1–3 must be done for the family
{unimodular sum + fixed C0 term} with the Im-weighted W̃.
Round 51 correction (rs_maier.md §11): abs(e^{iLτ}) grows like e^{L·Im τ}, so the contour at 2/log log t only
works for α < (1/8) log log t; the e^{iLρ}-weighted energy explodes on the family (×10–10⁸ for random phases at
α = 1–3, t = 10⁴). Fix: contour at distance ≍ 1/L, where RH gives abs(ζ) ≥ t^{−A} with A absolute (partial
fractions + S(t) bound) [Argument]; Riemann–Siegel to k > 2A + ½ terms; Rouché; energy with
W̃ = Σ e^{iLρ} w(L Im ρ), w = 1 on [−1, 1] (measured: close to the real-zero energy). File zeros checked against
mpmath: accurate to about 1e-5.
Round 52 (rs_maier.md §12): the self-bounding ratio of this cutoff energy (complex zeros included, C0 in the
model) is about 230 α² m (15× the |Z'|-weighted value), flat in K = 40, 69, 126, tail shrinking with K,
cross-piece/within-piece ≈ 1, unchanged under tilting. Soft pieces change nothing.
Round 53 (rs_maier.md §13): the α² is structural, but through conditional_theorem.md §9 a NA_loc loss
C α² log(αm) gives |S(N)| ≪ N log²N (log log N)² [Argument] (NA absorbs one α; the windows where α² is trivial are
the RH layers). The within-piece inequality is a Hilbert inequality in the zeros, valid for any coefficients up to
small slopes; at needles its ratio is 1–2.7× random, while the cross-piece ratio rises to 1.9–2.3 (locking appears
near templates, as expected).
Round 54 (within_piece.md): step 1. Proved: V_J ≤ C α² m_J for real, c₀-separated zeros with slopes not too small
(Hilbert inequality in the zeros over the complete n-sum, coefficient-free), and the small slopes, which are close
pairs: a pair (real, complex, or in the taper band) written as a divided difference has gradient
≲ L⁴H_K q^{−2} min(1, (L abs(d))^{−2}) through the merger (Lemma C), and a piece splits into singles, pairs and
clusters (Lemma W′). Argument (Gaussian Kac–Rice): the single-zero sum has infinite mean, the pair-merged one is
C α² (1 + log α) m_J (small curvatures cost nothing: the density carries F''²); the bookkeeping becomes
N log²N (log log N)³. Open in step 1: density bound for uniform phases (local limit theorem), the tilted
measures, clusters of ≥ 3.
Round 55 (within_piece.md §3, §3.5): the local limit theorem rewritten (three ranges of ξ, uniform in K); small
slopes also from small-amplitude stretches (singles; Lemma W covers them). Herbst needs the abs(W̃_J)²-weighted mean:
measured Γ = 1.3–1.5 (pairs and the zero count; given the count the weight decouples), b ≈ 230–350 α² m; nothing
changes for tilts up to 30 λ* (Herbst needs λ < λ* = 2/b, a PE shift ≤ 1%), Hw ×1.5–1.8 only at PE shifts of
40–75%. Open: the weighted Kac–Rice bound and weak dependence of pieces under the tilt (the step-2 question).
Round 56 (rs_maier.md §14, step1_lemma.md): Γ stable for K = 40 … 399 (1.22–1.44 at α ≤ 2). The whole gradient is an
exact quadratic form, |∇PE|² ≤ 4(Q_cont + Q_arith) [Lemma], Q_cont harmless on the whole window, Q_arith (kernel
ζ(1+iz) − 1/(iz)) small for random phases and large at needles (≈ K^{1.1}, from n ≤ 3). The gradient does not single
out the needle at accessible K (centre and flanks), and Herbst + volume would only conflict with a fixed-width
needle for log K ≳ 10⁴ α³; so the plan gets a step 0 (cut out template neighbourhoods, Φ̃ = χΦ) and steps 1–2 are
needed only where χ > 0. Step 2 there: Q_arith ≤ C Σ abs(Y)² [Open].
Round 57 (rs_maier.md §15): the needle needs nearly all K coefficients (partial needles keep ≤ 25% at M = 2–4√K,
≤ 45% at M = 0.6 K), so its neighbourhood has volume e^{−cK}; the cutoff χ is defined by the overlap of the first
M ≍ K coefficients with the templates. Step 2 as a tilted mean, E_λ[χ² Q_arith] ≤ C E_λ[χ² Σ abs(Y)²] [Open], and
as decay of correlations: for random phases the cross-piece correlations of the gradient field vanish beyond one
piece (sum within ±0.3, flat in K), at needles they form a plateau (sum ∝ K).
Round 58 (rs_maier.md §16): the decay of the gradient correlations is a derivative effect (the j_n = 0 mode of
∂_{φ_n}X vanishes), and holds for Gaussian coefficients too; unit modulus is what keeps the piece energies
independent (Var(PE) ∝ K; Gaussian: ∝ K²/H_K²). The only exactly non-oscillating modes are the multiplicative ones
(Σ j = 0, Π m^{j_m} = 1), shared by all pieces, zero at templates; invisible at K ≤ 399, a possible asymptotic threat
of size c K/H_K⁴ [Open].
Round 59 (rs_maier.md §17): ζ, its windows and the templates lie on the subtorus Λ^⊥ where all multiplicative
invariants vanish; the shared part of PE is a function of the invariants (constant on cosets of Λ^⊥), and its value
on Λ^⊥ is the non-oscillating Fourier mass K Σ_{Λ∖0} X̂_j [Lemma]. Measured: 1.24–1.40 times the T^K mean, flat in K
in n₀ units; ζ's windows at that level in n₀ units (all zeros on the line), per zero at or below the T^K level. For
the T^K argument a constant (the cutoff must not and need not remove Λ^⊥); what remains of the Round 58 threat is
the gradient plateau, harmless if the measured spreading (≳ K/2 points of Λ) persists [Open]. On Λ^⊥ the gradient in
the prime coordinates is half the full one; moving the argument there is possible but loses the Gaussian tools of
step 1.
Round 60 (rs_maier.md §18): the offset is carried by the lowest multiplicative relations (abs(j)² ≈ 6–8, from the
decay under perturbation, K = 69 … 399), spread over relations of all sizes nearly as a function of M/K (cut at
numbers ≈ K/7; the smallest relations carry slightly negative weight). So the squares of the shared modes fall like
1/K and give no plateau [Argument + Numerics]. The Fourier coefficients on Λ are real [Lemma]. Real-zero fraction =
1 + v + e [Lemma]; the multiplicative excess is in the extra crossings e, not in the drift v. At K = 399 a weak
cross-piece signal (C-sum +0.095 ± 0.037, ρ_E 1.34 ± 0.19, α = 1.06) of unknown origin [Open]. Proof route for the
shared modes: condition on the first n₀ coefficients; step 2 becomes a bound on E[PE | head] plus self-bounding in
the remaining phases.
Round 61 (rs_maier.md §19): the K = 399 signal replicates with fresh seeds and a fixed zero finder (C-sum
+0.08 ± 0.015 at α = 1.06, at large piece distances; ρ_E ≈ 1.3 at both α), is not common structure and not a
piece-length resonance (persists at c = 2.2). A shared part of PE of about 3% of the mean at K = 399, possibly
growing ∝ K [Open]. The zero finder dropped 1% of the real zeros at K = 399 (fixed); the scan is 70× faster.
Round 62 (rs_maier.md §20): on T^K the shared energy part grows like K² in variance (ρ_E 1.13 → 1.48 from K = 199
to 599), a fixed ≈ 3% of E PE, about 60% of it exact relations (coset test); the gradient C-sum does not grow
(≈ 0.06, its exact part ≈ 0.005). On the subtorus ρ_E ≈ 1 and the C-sum is common structure. Threat sized: the
smallest relations, if their coefficients do not decay, break self-bounding near K ≈ 1e5; cure = conditioning on the
first ≈ 16 coefficients [Open, test next].
Round 63 (rs_maier.md §21, step2_lemma.md): with the head n ≤ 16 fixed, the tail part of the cross-piece gradient
sum is 0 ± 0.003 at K = 399 and 599 (independent phases); the whole C-sum is the Gram term n = 1. Lemma 2.0 has its
numerical basis. The cut of the relation weights does not move with the piece length and does move with α: it is
the zeros' response at L, the target for the kernel 𝒦 of Lemma 2.3. "ρ_E − 1 ∝ K" withdrawn (K = 599 resampled:
1.10). Step 2 is drafted as lemmas 2.0–2.4 [Open].
Round 64 (rs_maier.md §22): the worst heads found by climbing give E[PE | h] ≈ 1.08 × the random-head mean (fresh-tail
validation), not template-like; the Gram phase φ₁ alone moves it 3–6%. The cut of the relation weights is not
monotone in α (K/8, K/12, K/2 at α = 1.06, 1.25, 1.5) and at α = 2 small relations weigh negatively: 𝒦 changes sign.
Round 65 (rs_maier.md §23, step2_lemma.md): Lemma 2.0 proved as a reduction (inputs (A) tail self-bounding, (B)
conditional mean, (C) tail stability; no head entropy); Lemma 2.1 with error bound; Lemma 2.2 as a spectral identity,
conditional on a density bound near zero frequency. Single-relation responses R₄ measured at K = 199: smooth in α,
mostly positive; the Gram-peak prediction made beforehand failed; amplified runs not yet quartic.
Round 66 (rs_maier.md §24): single-relation coefficients at true amplitude are unmeasurable (per-background
fluctuation ≈ 500× the mean; the mean must come from Kac–Rice). The aggregate subtorus offset is 58–96% the count
of zeros near the line, smooth in α (α = 1 … 3); the per-zero part peaks near α ≈ 1. Step-3 interface: an RMS
stability radius independent of K. Lemma 2.2's density = Shiu-type counting plus a bounded kernel [Open].
Round 67 (rs_maier.md §25): the count of zeros in the band from the expected log-modulus (non-circular Gaussian)
matches measured counts within 1–4% [Lemma for the Gaussian model + Numerics]; its fourth-order response to a
relation is explicit (κ_count); summed over all relations it gives the subtorus count offset within ≈ 40% and the
measured profile in M (negative smallest relations, cut ≈ K/7). The kernel 𝒦 is mainly this count response.
Round 68 (rs_maier.md §26): Lemma 2.3 as stated (fixed head, tail atoms bounded in the gradient) is false for large K
if energy coefficients follow count coefficients: relations among numbers ≪ K have κ → κ_∞(1,1,1,1) ≈ −10, the
squares T grow, and the coherent tail C-sum crosses the self-bounding limit near K ≈ 3·10⁷ [Numerics from the
formula, confirmed for small heads by the exact-head computation]. The exact head with a Gaussian tail reproduces
all measured counts (within 0.005); the first-order lattice sum grows like H² and is not the right total.
Open: route (i) head n₀ ≳ K/(log K)² with (B) uniform over heads, or (ii) atoms projected out with a sup over cosets.
Round 69 (rs_maier.md §27): configurations with a defect at a small n over a completely multiplicative rest
(D − 2 is a₁ flipped) lock zeros to the lattice θ′ − log n where abs D is small; their energy excess is a Bragg
resonance at L = 2j(θ′ − log n), fixed width in L, deficit beside it; only n = 1 peaks in α ≥ 1 (at α = 1), growing
like 0.205 (θ′ − 2.33) n₀ [Numerics, K = 69 … 399]. Proposal [Argument, conditions open]: concede L-windows around
the Gram harmonics (cost O(N log² N log N_def)) rather than cutting the family; outside them all defect cosets
measured are below the subtorus.
Round 70 (rs_maier.md §28): the chain needs the energy bound only for L − 2θ′ ≥ log 2π − δ (content-range windows
of NA_loc ⟹ NA); with a compactly supported kernel in NA_loc the Gram resonance never enters [Argument]; the
harmonics m ≥ 2 can be conceded at O(W N log² N) [Argument, sketch]. No coset above the subtorus found by a climb
at K = 126, α = 1.25, 1.5 [Numerics, local].
Round 71 (rs_maier.md §29): the structured Euler-factor twists (η and the points with factor zeros on the line) are
at or below the subtorus at the chain's probes, so no second ridge [Numerics, K = 126]; the first-order negative part
of the coefficient table grows with K, so it gives no K-independent coset sup [Numerics]; all harmonics can be
conceded with windows growing like m at total cost O(W N log² N), since a window's cost per unit width is ∝ m^{−3}
[Argument, sketch]; at the chain's probes the cross-piece C-sum is a head quantity (n ≤ 16), the n = 1 Gram part of
Round 63 being the spike's edge [Numerics, K = 399].
Round 72 (rs_maier.md §30): Theorem B, NA outside the Bragg band [2m(θ′ − log 16), 2mθ′ + m/2] (m ≥ 2, widened by the
kernel's support) implies the task, the concession costing ≤ 182 N log²(4N) in the layer sum [Proved,
conditional_theorem.md §11, independently reviewed]; with this band the chain uses the energy bound only from
K ≈ 1050 on. Count cap: for any unimodular coefficients the strip abs(Im ρ) ≤ 3/2 holds n₀ + O(log t) zeros, so the
diagonal part D ≤ 4.55 (n₀ + O(log t)) for every configuration [Proved, step2_lemma.md]. Hence route (ii) needs only
the sup over cosets of the coset mean of the off-diagonal part O [Open]; measured: the subtorus' O excess flat in K
up to 1500, defect cosets below it, O's excess spread over all relations (needs a multiplicative range ∝ K)
[Numerics]. Tail and block defects have first harmonics growing like θ′, so on T^K the coset sup is probably unbounded
(≈ 10⁻³ θ′ n₀ if second harmonics follow) and the T^K route gives at best N log²N log log N [Numerics + Argument].
On the subtorus Λ^⊥, which holds every window of ζ, there are no shared modes and no defect cosets: Lemma 2.3 and
the coset sup disappear; open there: S1(b) prime-gradient transfer, S1(c) Steinhaus probability, S3 stability in
prime coordinates, S4 the subtorus mean of O (rs_maier.md §30.13, 30.15) [Argument].
Round 73 (rs_maier.md §31; the user moved steps 1–3 to Λ^⊥): turning a small prime is, up to the truncation term, a
frequency modulation of the zeros with no first-order main term [Argument + Numerics]; the prime gradient is ≈ 0.4 of
the T^K gradient, flat in K up to 1500 [Numerics]; on Λ^⊥ the self-bounding constant may grow like log K without
harm, since the dimension is π(K) + 1 [Argument]. Open: S1(b) as a lemma (main term exact; cross terms, truncation term
and slope corrections bounded), S1(c), S3, S4.
Round 73, decision rules of route_map.md (rs_maier.md §32): back on T^K. Rule 1: L-function templates are needle-like
but weaker (as Round 48 found for real characters); complex characters too, so the template family of R′ is
extended to all characters (χ̃ completely multiplicative, free values at p | q, c′ = qc ∈ [1/4, 3]) [Numerics]. Rule 2: additive twists, log² chirps, two defects, defect plus
block all below Λ^⊥ at K = 399 and 1500; growth below ≈ 0.01 n₀ per unit θ′ not excludable; O-gap of the β = 0.5 chirp shrinking at
d₀ = 1.54, pending [Numerics]. Round 68's failure point split: O alone has the coherent tail pattern at the level
Round 68 assumed for PE (slope 0.98 ± 0.29 / 0.81 ± 0.58 at K = 126 / 399), so an O-only argument with a fixed head
still fails near K ≈ 2·10⁷–6·10⁷; the way out remains the coset sup [Numerics + Argument]. Rule 4: candidate tools
for the coset sup written with feasibility notes, only Bochner positive-definiteness not rejected (first test passes
at the family level; mode n = 4 negative at 2.4σ); "no handle" defined, not triggered; Conjecture D placed as the
weakest link of the chain [Argument]. Second Bochner round (§32.10): O's coefficients on the 46 head relations follow the
first-order count pattern with slope ≈ 0.35 (≈ 5σ), and the pattern turns negative on more small relations as K grows
(13 → 26 of 46 from K = 126 to 399), so exact positive-definiteness is expected to fail; no negative family at degree
6; the phase-field proxy does not follow the energy and is itself not positive definite. T1 replaced by T1′ (the
first-order quartic form in the defects has its coset sup at Λ^⊥ up to O(1) n₀) [Numerics + Argument]. Third round
(§32.11–32.12): the model function compiled (numba; equivalent to 10⁻⁸ in positions, 10⁻⁸ in energies, faster by 3.5–6
at K ≤ 399 and 1.6 at K = 1500); the argument principle shows the finder misses complex pairs near the edge of the
search band (weight < 0.03 in D). Flipping all powers of 2 (every 1·2m = 2·m at phase π) puts the coset far below
Λ^⊥ (O −0.15 n₀ at K = 399); first order gets that right but misses η by +0.15 n₀: the coset mean rewards Euler-product
structure beyond degree 4. Negative mass at first order: head saturates, the small-number region grows like (log K)²
[Numerics + Argument]. T1′ recorded as (c) on all cosets (user agreed); T7 (multiplicative twists, one local factor per prime) written as a
new candidate (§32.13): the per-prime contributions decay faster than p^{−2} (p^{−1} excluded), so the multiplicative
family reduces to p = 2, 3; changing coefficients consistently with the Euler product costs far less than changing one;
deficits are not monotone in the distance to the multiplicative family, but far cosets sit at or below the T^K plateau
and near ones just below Λ^⊥ (a dichotomy). Not rejected; both ends of half 2 lack tools [Numerics + Argument].
T7 structure (§32.14): every Euler-product-preserving local factor is zero-free in |z| < 1/2, hence in the critical
disc for p ≥ 5 [Theorem, elementary]; a topological part (zeros of the series right of the line) exists only at p = 2, 3
and only lowers D (predicted −0.087 for p = 2 at K = 399, measured −0.090). At K = 1500 every per-prime contribution is
≤ 0 at every probe, decaying like p^{−2}; the relation-weighted distance does not give one saturation curve [Numerics]. Scan of the local factors at p = 2, 3
(§32.15): the standard factor is highest in every direction, the energy is continuous across the entry of a zero into
the critical disc, and changes at 2 and 3 are additive in D, sub-additive in the O deficit [Numerics]. Limit functional
(§32.16): two descriptors (depth sum J, smooth phase S2) fit the scan within errors (O = −0.034 S2 − 0.032 J), the standard
factor is the unique maximum in that form; but with p ≥ 5 replaced by an independent or Gaussian background D's response
survives (80–95 %) and O's does not (30–90 %, wrong sign at d₀ = 3 for the Gaussian one): O needs the Euler product of the
other primes [Numerics]. Source of the interaction (§32.17, K = 1500): with all other primes random, turning F₅ raises O
(3–6σ); small primes ≤ 13 restore most of the correct sign, large primes alone bring it to about zero; the subtorus' O excess
is carried by either set and saturates (0.040 small alone, 0.019 large alone, 0.043 together above 'only 5') [Numerics].
Two-step form (user; §32.18, K = 399, 799, 1500, Q = 13): E_13 differs from the full ensemble only on the coefficients
whose 13-rough part has two or more prime factors (4 / 22 / 79 of them, 0.2 / 0.6 / 1.1 % of Σ 1/n) [Proved, elementary];
the step-2 term is about 0 at K = 399, 799 and −0.002 for p = 2, 3, 5 at K = 1500 (1–1.6σ each, same sign), deepening;
for fixed Q that set grows toward all of Σ 1/n (Q = 13: 15.6 % at K = 10⁶), and stays small only for Q a power of K
(K^{1/3}: 2.3 %). Gaussian rough parts match E_13 within 0.003 at K = 799, 1500 [Numerics].
Before K = 10⁴ (§32.19): fast finder rs_fastfinder.py (coarse grid + interpolation, interpolated real F, compiled
energies, near-real snap), 5.5 times faster at K = 1500; adjudicated equivalence test rs_fasttest.py: every difference
from the old path goes against the old path (close real pairs) [Numerics]. Paired E_Q construction (class eq:Q):
variance of the step-2 term only 1.7 times smaller. Paired pilot K = 1500 (Q = 7, 11, 13): step-2 terms all ≤ 0 or
≈ 0, about −0.0007 per 1 % of share; the base O excess rises +0.0015 per 1 % of share [Numerics]. Decision rules for
K = 10⁴ written before the run (route_map.md §6; rs_kdecide.py). B-half toy (K = 40): far cosets (ρ₄ ≈ 0) at or below
the plateau, but a block [20, 30] is above the subtorus at d₀ = 2.5, 3 (3σ); the single-point fourth-moment bound fails
[Numerics].
K = 10⁴ test (§32.20, 64 configurations): verdict A by the pre-registered rules; step-2 terms −0.0025 … −0.0000 (± 0.0010),
p = 2 deepening at 2.6σ (Q = 13) and 2.3σ (Q = 19), no probe above +0.3σ; share checks within 2σ, S(13)/S(19) = 1.1–1.4
(form open); base O excess +0.008 from the large-prime relations (Q = 13). Target lemma L2 in route_map.md §6 [Numerics].
Large K (§32.32–32.33): O's C_tail grows with the stretch length at 0.73 ± 0.30 of the prediction (PE's units), the same at
K = 10⁶ and 10⁷ for equal lengths, which puts the failure of (A) for O at K ≈ 3–4·10⁷; the whole window of K = 10⁶
(chunked C-sum, checked) would decide flat against growth, rule proposed [Numerics]. At K = 10⁵ (16 configurations)
S = −0.0061 ± 0.0009 as at 10⁴ and B = +0.0147 ± 0.0009; by the P2 rule B has a part common to all pieces,
N_eff ≈ 15 (8 … 89) [Numerics].
Round 73, K = 10⁶ (§32.33 end): T7 per probe fails as written — blocks with n₁ ≤ √K exceed the subtorus in the
chain stretch by about 0.02 n₀ at d ≈ 2θ′ − 3 log n₁ (max-t 20.9 against 3.83; out of sample at K = 10⁵); the
bounded form (sup over the multiplicative family + O(1) n₀) is open and turns on the excess's scaling [Numerics].
S(13) at K = 10⁶ unchanged at −0.0041 ± 0.0009, so L2's margin holds there [Numerics].
Round 73, K = 10⁴ (§32.33 end): the j = 3 excess and strict T7's failure hold at K = 10⁴ too (max-t 22.8 against
3.72); a wide block [50, 100] has a larger excess at the low end of the stretch (+0.043 at d = 1.55), where the narrow
blocks are negative; if the interaction run confirms that it is not additive, the bounded form has to bound unions of
blocks, not single blocks [Numerics].
Round 73, bookkeeping (route_map.md §6, rule 4): T7's strict form is now case (a) of the "no foothold" rule; its
bounded form T7′ (coset mean ≤ the subtorus value + C n₀ on every chain-stretch probe, C independent of K and of the
twist, unions of blocks included) is written as the remaining candidate and is not refuted. If T7′ also falls into
(a), the rule triggers: the framework is stuck at N log² N and the overall strategy is reconsidered (Conjecture D).
Round 73, interaction test at K = 10⁴ (§32.33 end): two flipped blocks are super-additive (+0.059 at d = 1.55, z 23.6);
they couple at the probes where their members' mixed threefold and fourfold products sit, also when every product of a
member of one with a member of the other exceeds K; so T7′ has to bound unions of blocks, through a count of
multiplicative representations inside the twisted set [Numerics].
Round 73, Lemma 2.0* (step2_lemma.md) [Argument, to be reviewed]: Herbst on the whole torus for
(Φ̃ − P_ΛΦ̃ + S′)₊ with a head-weighted volume set bounds Φ̃(ζ) by 4 sup_E P_ΛΦ̃ + 3 E_μΦ̃ + 6bV; the exact relations leave
the self-bounding input through the projection, so the failure at K ≈ 2–3·10⁷ does not arise, and no sup over all
cosets is needed. Open: near-atom density, tilts, stability on the weighted set, the two means, the local wall beyond
first order.
Round 73, run C (§32.33 end): at K = 10⁵ the step-2 term follows S = −κB with κ = 0.43 independent of Q (M1 χ² 0.33
against M2 54.5), S(13) unchanged from 10⁴; against this reference S(13) at 10⁶ moved +2.1σ toward 0, so a K = 10⁷
point is due [Numerics]. Lemma 2.0*'s weakest link (user's review): the tilt reweights cosets exponentially in K, so
the near-atom density must hold per coset; the old Lemma 2.0 has the same gap [Argument].
Round 73, local wall of Lemma 2.0* (§32.33 end, W4 and W5): weighted twists of M raise the coset mean by at most
+0.0006 ± 0.0012 n₀ (K = 10⁴) and +0.0032 ± 0.0012 (10⁵, the placebo's size), below the 99% max-t points and not
growing; at these points, which bound sup_E P from below, the wall holds; the upper bound is the coefficient-table
bound of step2_lemma.md (iv) (second order: P is even at M), with the energy's own coefficients open [Numerics]. The tilt can only pin the defects of relations among the
smallest numbers, so the per-coset near-atom density is needed with those pinned (exploratory: probably at ζ's value
0), and a fiber version of 2.0* with those defects fixed at 0 leaves nothing to pin (step2_lemma.md (vi‴))
[Argument, rough].
Round 73, S(13) at K = 10⁷ (§32.33 end): −0.0069 ± 0.0007 (8 configurations, where the stop rule stops), 2.5σ
further from 0 than at 10⁶ and 1σ from 10⁵: the step-2 term stays negative with a margin that does not shrink from
K = 10⁴ to 10⁷ [Numerics].
Round 73, phase versus modulus (§32.33 end): with only the phase derivative, as Herbst on T^K needs, the window
C-sum at K = 10⁴ is about 0 for T^K, for the cosets with the small defects at 0 and for M (intercepts −0.06 …
+0.02, slopes ≤ 0.10 per 10⁴ pieces); the program's head slopes up to 3.4 were modulus derivatives [Numerics].
Round 73, K = 10⁵ (§32.33 end): the same in phase-only form (intercepts −0.03 … 0.00 ± 0.02 for T^K, the cosets
with the small defects at 0 and M); only T^K keeps a phase slope, its exact atoms, growing like K/H⁴ (window
0.10 → 0.45 from 10⁴ to 10⁵) and removed by the projection [Numerics].
Round 73, Lemma 2.4* (step2_lemma.md) [Proved as a reduction]: (A*) follows from the self-bounding inside every
M-coset with one b, whatever the tilt does to the coset weights. Lemma 2.0** (the ratio form Ψ₂ = P(0)(Φ̃/P − 1 +
s)₊) [Argument]: needs a lower bound on coset means where 2.0* needs an upper one. Open for both: step 1 on the
cosets the tilt reaches, where the within-piece ratio grows with the multiplicative range (×1.2 … ×1.7 measured on
head-multiplicative cosets, ×3.2 → ×4.6 on M) [Numerics, exploratory].
Round 73, the n₁ scan (§32.33 end): on cosets multiplicative up to n₁, step 1's within-piece ratio grows like
0.43 + 0.275 ln n₁ (K = 10⁴, n₁ = 16 … 2048), M higher still (3.28); the bridge's b stays bounded only if the
tilt's multiplicative reach does, and a single small defect (a_6) changes the window variance by a quarter
[Numerics].
Round 73, tests A and B (§32.33 end): one coefficient of M turned by π lowers the window variance by
δ(n) ≈ 0.85 n^{−0.48 ± 0.12} (n = 2 … 10, K = 10⁴; the coefficient's own size), below the noise from n = 30; step
1's ratio does not grow at fixed n₁ (n₁ = 2048 over K = 10⁴ … 10⁵) and grows like ln n₁ at fixed n₁/K; M 0.56 per
e-fold, log or power undecided. At face value the self-consistent pinned range grows like a power of K and b like
ln K, so the bridge would give N log³N, already known under RH; undecided until δ(n) is known to about 0.01 for
n ~ 10³ … 10⁵ [Numerics].
Round 73, test Z (§32.33 end): step 1's excess on M comes from isolated zeros with small |F′| (76–80% of r_M − 1;
pairs in one bin 21–25%; pairs split by a bin edge, the only route of the collision singularity since PE is a
smooth symmetric function of the zeros, 0). Its growth comes from the far tail of ln|F′|, widening from zero to
zero, and ceding the lowest-level windows within Lemma 7's budget O(1/log t) leaves it unchanged; in the ratio
form b on M is r_M/1.44. So b grows like ln K on M-like cosets in either form, and the target needs the tilt to
stay away from them [Numerics].
Round 73, test RT (§32.33 end): coset means sit at or below M's and fall from it like 1/n per coefficient
(a_2 turned: −33%); relative variance equals M's within ± 0.2 on 124 cosets (undecided). Lemma 2.0** fails as
written: Σ_n (∂_n log P)² ≈ 0.08, while (A**) under Herbst's tilts needs ≲ 1/(36K). Lemma 2.0*'s tilt follows
the coset mean (absolute drops 1 − m² ≈ 1.9 n^{−0.96}) and pins defects up to about K/log²K, where step 1's
constant grows like ln K. Both forms lose one log: the bridge as designed gives N log³N, known under RH
[Numerics; the tilt in its small-λ form].
Round 73, rule H at K = 10⁶ (§32.33 end): the atom-free cross-piece C-sum in phase-only form is about 0 on T^K,
hm:16, hm:128 and M (intercepts within ± 0.03–0.07) and does not grow from 10⁴ to 10⁶ (slopes ≤ 0.02 ± 0.02 per
decade), in T^K's metric and the fiber's [Numerics].
Round 73, rule 4 triggered (route_map.md §8): on ζ-like configurations the mean of 1/|F′|² over zeros grows like
log T (Hejhal under RH and a spacing hypothesis; Gonek's J_{−1}, lower bound under RH and simple zeros), so any
concentration through the gradient of the zero energy in single-coefficient coordinates loses a log [Literature,
Numerics]. Open, testable: whether the amplitude cancels in M's prime coordinates [Heuristic].
Round 73, test F (§32.33 end): in M's prime coordinates (θ₀, ψ_p) the within-piece ratio at K = 10⁴ is 1.155
[1.115, 1.198] times T^K's unit, against 3.263 in single-coefficient coordinates (measured/incoherent 0.070, the
control 0.752), and b·V is 0.142 of T^K's (radius factor left out); no 1/u end at the large primes. The n₁ scan
cannot give M's K-trend (hm's independent tail makes a hump) [Numerics]. The energy sits at small primes,
E_p ≈ (1.3–2)·θ₀/(p − 1), as the Euler factor gives with |F| cancelled, which predicts at most ln ln K growth
[Heuristic]. Open: M's K-trend, the radius factor, the ratio under the tilt.
Round 73, step 1's case (c) (§32.33 end): a four-zero cluster (two real zeros 0.19 apart, a complex pair between
them) gave one indep configuration 4.4 × the median within ratio; with a holomorphic piece weight its gradient
energy falls only 46%, because the cluster spans 2–6/L, beyond the merger regime of Lemma C. Clusters at the
scale 1/L need a rare-event bound under the tilt; the weight's form does not remove them [Numerics].
Round 73, rules FK and FK-M (§32.33 end): in M's prime coordinates Lemma 2.0's second term 6 b V/n_z is 268, 249,
233 at K = 10⁴, 3·10⁴, 10⁵ (Q_M(10⁵) = 0.870 [0.858, 0.881]) [Numerics]. b itself grows 38% over the decade,
faster than the Euler-factor picture's ln ln K (that prediction fails), with θ₀'s share flat [Numerics]; against
T^K's unit the decisive ratio is undecided only through one indep cluster configuration at 10⁴ [Numerics].
The growth is the typical piece's: per zero the median piece's θ₀ energy grows as much as the mean (41.8% against
38.7% from 10⁴ to 10⁵) and the top-1% share stays at a third [Numerics].
Whether b stays below ln²K, so that the term stays bounded, is open [Open].
Round 73, rule KR step 1 (§32.33 end): b ∝ m, the zeros per piece, for a converged local law (T^K's b/m flat to
1%), so X ≈ (c₁ + ½) β/ln K with β = b/m [Numerics]. M's β grows 12% over the decade together with its density
of small θ₀ velocities (+13%), while T^K's does not; the second-moment (Gaussian) decoupling misses the level by
17–28% but not the K-trend [Numerics]. Whether β_M = O(ln K) is open [Open].
Round 73, rule KR step 2a (§32.33 end): up to K = 10⁷, M's density of small θ₀ velocities, which tracks β_M at
10⁴ → 10⁵, grows +13.9%, +9.7%, +7.7% per decade — like (ln K)^0.5 with a falling exponent, not at a fixed
rate [Numerics]; the one-point phase law reproduces the zeros' law within 1% [Numerics]. β_M itself beyond 10⁵
is not measured [Open].
Round 73, rule KR step 2b (§32.33 end): measured directly on 400 short stretches, β_M(10⁶) = 122.46 [120.66,
124.41], 1.8% below the one-point proxy's prediction and inside the registered ±3%; provisional, being 1.3% from
the lower edge [Numerics]. Through K = 10⁶ the term 6 b_M V_M/n_z falls (268, 249, 233 on full windows at 10⁴,
3·10⁴, 10⁵; 205 on stretches at 10⁶) and β_M/ln K falls (11.0, 9.9, 8.9 at 10⁴, 10⁵, 10⁶) [Numerics]. Whether
β_M = O(ln K) for all K is open [Open].
Final on 800 stretches per K: β_M(10⁶) = 122.95 [121.46, 124.47], the whole interval inside the band, so β_M
follows the one-point proxy to 10⁶ (β_M/proxy −1.4% per decade twice) [Numerics].
Round 73, rule M1-P (m1_prime.md): on M in prime coordinates, configurations aligned with a needle on the primes up
to K^0.7 keep about a seventh of its excess at an entropy cost of π(K^0.7) coordinates; the tilt's gain over that
cost is 0.12, 0.33, 0.87 at 10⁴, 10⁵, 10⁶ and grows like a power of K, so the global Herbst on M fails from about
10⁶–10⁷ [Numerics + Argument]. A version with the small primes fixed at ζ's values is untested [Open].
Round 73, M1-C addendum and rule M1-L (m1_prime.md §7–9): ζ's weighted misalignment from the needle at τ₀ is
2Σw_p − 2[ln K log|ζ(1+iτ₀)| + Re ζ′/ζ(1+iτ₀) − Re P_K] + O(K^{−1/2}) (Riesz mean of log ζ, RH; checked to 0.0036 at
K = 10⁴), and the primes above √K alone give s_ζ ≥ 0.386 − o(1) for every t (RH; GRH for χ-templates) [Argument;
explicit constant open]. χ̃-templates in M are weaker needles that fall with q (α ≈ 1.6 at K = 1500) [Numerics].
Controlling ζ's side over the template family with the fourth moment fails at reachable K even for the needles
[Numerics + Argument].
Theorem B (conditional_theorem.md §11) needs NA_B only above t_c(x) = e^{(1+o(1))√(6 log x)}, so any fixed height
threshold goes into L₀ ≈ (log T₀)²/6 [Proved, §11.3]. The χ-template step uses GRH for Dirichlet L-functions, which
the Lean development of RH proves too [Lean]; with ζ's RH alone it holds for fixed q only (Vinogradov–Korobov) [Open
for q up to Q(K)].
Round 73, rule M1-C (m1_prime.md §10): R is not a function of the weighted misalignment s across kinds (holes on
small primes keep more than partial needles at equal s), and fixing up to 12 small primes at ζ's values does not stop
the excess [Numerics]. R > 0.05 only below s ≈ 1.5, the same at K = 399 and 1500; ζ's and the bulk's s grow without
bound (RH; union bound over templates) [Argument], so a penalty below a fixed s separates them from some K on if R's
support stays fixed [Open].
Round 73, rule TC: on the 800 KR stretches per K the self-bounding ratio E_λG/E_λΦ moves by +0.8% (10⁵) and +0.7%
(10⁶) at λ_max, and near-collision bins hold 10% and 13% of Cov(G, Φ) [Numerics]; needles and clusters of three
or more zeros are not visible in a random sample [Open].
Round 73, rule M1-S (m1_prime.md §12–13): in the mid-prime misalignment s_mid, partial needles with θ ≤ 0.55 carry
no excess at K = 399, 1500, 4000, θ = 0.6 a small one (0.03–0.06) [Numerics]; whether ρ's growth exponent e(θ)
turns nonpositive below some θ* > ½, which decides the separation asymptotically, is open; B10 does not carry over to
partial needles as it stands [Argument].
Round 73, Debye–Waller check (m1_prime.md §14–15): R of the partial needles falls exponentially in the mean square
V = 2Σ_{p>K^θ} H(K/p)/p of the misaligned part at every K, with no threshold between θ = 0.6 and 0.55 [Numerics]; no
first-principles version of the factor reproduces R yet; at fixed θ, R does not fall from K = 399 to 4000 [Numerics].
Relaxing the per-window bound to C n₀ log x/log t ((29)) does not help M1, and NA_B and (29) are not nested; AH's even
atoms (Baluyot et al. 2025) lie in B5's conceded bands, so NA_B does not exclude AH with P₀ = 1, while (29) excludes AH
[Argument].
Round 73, rule M1-T (K = 10⁴, server; m1_prime.md §17): the DW form holds at 10⁴ (all six cells within 2 SE of the
registered bands), b = 1.175 ± 0.063, β = b⟨Z²⟩ = 10.4 ± 0.6, between the flat and rising readings; at fixed θ ≤ 0.65,
R does not fall from K = 1500 to 10⁴, and bV at fixed θ is the same at all four K [Numerics]. θ = 0.575 and 0.55 are
significantly positive at 10⁴ because the floor dropped, not the support. Separated with the 0.05 floor (+0.076), not
without it (−0.048).
Round 73, rule M1-H (the user's request of 12-13 for a new constraint; m1_prime.md §16): head-only cutoff (head =
primes ≤ √K, tilt on the tail). At K = 399 and 1500 the head damping rate exceeds ½ but depends on which head primes
are off (0.5–4.4) [Numerics]. Tail ascents with ζ's head reach 2.3–5.4 times the aligned value and pass the needle
from random tails, ending at non-template tails after moves of 0.2–0.46 rad per phase [Numerics]; this measures
height, not volume, so it does not decide the cutoff; every start had a near-template head [Argument].
Round 73, rule M1-V (m1_prime.md §18, K = 399): the climbed high points are off the line (more complex zeros than
every random configuration at 11 of 12) and their excess sits on the weight of complex pairs: 0–30% remains with real
zeros only, about half with the flat weight; the needle's excess is on real zeros and ζ has no complex zeros
[Numerics]. So the high points come from the energy's extra weight on off-line zeros, which ζ's side never sees
[Argument]. They satisfy (C) at r = 0.1–0.2 with PE up to 1.76 n₀ [Numerics]. The decay per turned prime is
mechanism (i): the Euler factor's phase moving inside a piece, times 4 at the j = 2 resonance; small-amplitude limit
16(1 − cos Δψ)/p, at least 16 per unit v [Numerics, post hoc formula without fitted constants]. Several mid primes
together are subadditive (55–67% of the summed damage), 2, 3, 5 superadditive [Numerics].
Round 73, pair-kernel map (§32.33 end): the coset mean is not a quadratic form in the turned set — every triple
carries a large negative higher-order term and the union of seven blocks [20, 125] stays at +0.008, far below the
pairwise sum; T7′'s worst case has to be found directly [Numerics].
Round 73, the whole window at K = 10⁶ (§32.33 end): O's tail C-sum grows with the stretch at 1.11 ± 0.09 times Round
68's slope through the whole window (0.0714 ± 0.0046, 13.6 se above flat), so condition (A) for O fails near
K ≈ 2–3·10⁷ [Numerics].
Round 73, the user's three points (§32.33 end): κ = −S/B fell from 0.80 to 0.41 (3.7σ), which is B doubling at constant
S (S = B_T − B identically); the k = 0 log-derivative series gives the subtorus's PE from the hole through the peak
(no free parameter) and fails past e^L ≈ 4–5K and for the twisted classes, because zeros of F right of the line
make the series grow where the line spectrum decays [Numerics + Argument].

Round 74 (2026-12-13; the user: the torus problem is too hard, record the state and attack the task under RH alone):
rule M1-W paused before any run (m1_prime.md §20: E_δ and its gradient written; the gradient check fails only at the
needle, p = 23). The RH-only line restarts from rh_only.md. By Theorem 1.1, "only RH" has to mean RH plus an arithmetic
input that smooth reweighting of the primes destroys (Round 32), i.e. that ζ is the Dirichlet series of the integers;
Rounds 3–30 found that every tool seeing zero phases averages over x or t or works above height x (NOTES, Round 26)
[Theorem + Argument]. OpenAI's tensor method checked (openai_tensor_route.md): RH-strength output, no help [Argument].
No pair-correlation manuscript in OpenAI's repository; web hits claiming PCC (Jerby, arXiv 2511.18275, "under RH";
a Tishkov preprint) not read and not accepted; PCC on compact α-ranges would give only o(N log³N) (GS Thm 5(A)), log²
needs 𝓕 ≪ T log x up to α ≈ (log x)^{1/3} (Theorem′) [Literature + Argument].
Round 74, rule M1-W at K = 399 (the user: run W3 and W4 at 399 first, (b) of rh_only.md as the fallback; m1_prime.md §22,
rs_maier.md end): in the kernel form of E_δ at the needle's probe d0_new = −3.70, 0 of 12 uniform-start climb ends pass W3
(R_new ≤ 0.045), registered decision "the old weight's artefact"; no non-template high point (R′-1); configurations with
C_obs ≥ 1.5 have max_T O_1 ≥ 0.979 against zeta's 0.733 (R′-2) [Numerics, registered]. Zeta sits among random points in
every template distance (O_1, D², and post hoc D²_{>7}, D²_{>13}); retention near templates ≈ e^{−cD²}, c ≈ 7–11 [Numerics].
The climbs' objective was the 2b probe, not d0_new; there the ends reach zeta's level, about half the needle's excess, and
only that probe region is near the chain's stretch d ≥ 1.54 (B6) [Numerics, descriptive]. Whether R′ survives depends on
how this ratio moves with K; next proposed: W3′ at K = 1500 with objective and reading at one chain probe.
Round 74, rule W3′ (the user's three points: test U* directly first; register the dimension-count prediction for ρ and the
criterion; comparable search with convergence curves; m1_prime.md §23, rs_maier.md end). U* on zeta's own windows, 24
disjoint windows at each K0 ∈ {126, 399, 800, 1500}, kernel E_δ at d* = 2.20 (a kernel position NA_B uses at K = 1500):
zeta's energy is 0.76 n0 at every K, a constant 0.19 n0 above the torus mean; max over windows does not grow (slope in θ′
−0.018 ± 0.004 against 0.137 for log K growth); registered verdict "no sign against U*" [Numerics]. The registered
step rule stopped climbs early (alternating gains and failures shrink the step to its floor); it also ran M1-W's climbs.
With a revised, re-registered search (all ends converged): ρ = best non-template end over the needle at d* = 0.376,
0.260, 0.195 at K0 = 399, 800, 1500; registered decision "falling" (not compatible with ρ constant); the needle grows
27% from 399 to 1500, the best non-template end falls to zeta's own level [Numerics]. Local ascent bounds the supremum
from below only [Caveat].
Round 75 (2026-12-15), charge-2 test C2 in model class M (discussion on whether the charge-2 inverse theorem is weaker than
R′; rs_maier.md "C2"). K0 = 399, windows 4 and 12, octave kernel at d* = 2.20; piece statistic C2(L) = Σ_J W_J(L)², Z2 = even
and odd pieces normalised by Σ|W_J|⁴ (null 99% interval [0.65, 1.44]). Zeta, random a, the starts and the eight energy-climb
ends sit at the null (Z2 0.78–1.33): energy climbs do not synchronise piece phases. The needle also sits at the null
(Z2 1.03, 0.97; the registered prediction failed): on near-real pieces W_J² ∝ e^{−8iφ_J}, and the template's chirp θ(τ − τ0)
makes that phase quadratic in J, κ = ±λ²/(πN0); with the chirp compensated its runs are coherent (ρ 0.86–0.90 against a null
95% point of 0.59, fitted κ 0.98–1.02 κ_p, opposite signs on the two clusters; post-hoc registration, all four held).
Charge-2 climbs from the same starts reach Z2 1.73–2.50 (null 99.9% point 1.54) without strings (near-real ≤ 0.023,
longest run ≤ 2, D² to every q = 1 template ≥ 0.60): non-template phase synchronisation exists in M, of limited size
(coherent part C_k from about 0.035 n0 to 0.06–0.10 n0; free-dimension count D_K ν ≈ 0.18 n0) [Numerics, registered].
V2 missed its tolerance at h = 1e−6 (zero-finder noise); a post-hoc step scan agrees to ≤ 8.3e−4 at h = 1e−4.
## 4. Numbers worth keeping

- Real primes, N ≤ 10⁷: max |S(N)|/N = 2.98; max |S(N)|/(N log²N) = 0.034 at N = 1122.
- Real S(N) (real_function.md): singular series explains 88.6 % of the variance of S/N on [10⁵, 10⁷]; the
  zero pair sum with zeros to 10⁴ explains 94 % of the rest.
- Real zeros (zeros_rs_10000.npy): Montgomery sums at the random level in the N(T) normalization
  (F ≈ 1.00–1.03 for α ∈ [1, 3]); NA_loc ratio 1.00–1.02 mean, 1.44–1.54 max at t = 2000, 5000, 9000
  (fully aligned windows: 5.5–7.1).
- RS class at t = 10⁴, c = 2 (K = 40, n₀ = 234.7): free max F² ≈ 1.2 · 2K/n₀, unimodular ≈ 1.1 · K/n₀,
  multiplicative ≈ 1.45 · π(K)/n₀; U* energy form ≤ 1.25 (K+J) n₀ for J ≤ 80; each free phase worth 1.2–1.9
  units of |W|²/E|W|², whatever its amplitude; tail of |W|²/E|W|² exponential to x ≈ 35–40 (P ≈ e^{−46});
  maximiser keeps half its alignment under every perturbation of size 0.25/α (t = 10³…3·10⁴); optimum built
  by direction coherence of pieces (0.83) with mild in-piece boost (×2.1); piece energies uncorrelated
  (spectrum at the independent-noise level for K = 40 and 69).
- Maier test (rs_maier.py, t = 10⁵ and 10⁶, 30 windows per class): low-dominated pieces (D ≥ 4: 9–14 % of
  pieces) carry their share of the energy in ζ, random multiplicative and independent classes alike; only at
  α = 1 a mild excess ×1.1–1.4, predicted by the low part alone (corr 0.5–0.7).
- Self-bounding ratio R̃ = |∇PẼ|²/(α² m PẼ) (rs_selfbound2.py): 12–16 for t = 10⁴…10⁵ and α ∈ [1.15, 2.5],
  cross-piece over within-piece 0.96–1.05, unchanged in tilted chains up to PẼ/n_z ≈ 1.5.
- Resonant needle at t = 10⁶ (d = 4K): PE/n_z 1.86; half-width in per-phase perturbation η ≈ 0.15.
- Gram harmonics (rs_gram.py, exact phase e^{−2irθ(γ)}): ζ model window level A₁ ≈ 1.4–1.7 (log t)^{−2}
  (Gaussian-S prediction), r ≥ 2 at noise; piece level at the random level for every r; random classes have
  larger A₁ than ζ (coarser zero lattice); needle piece level grows 1.26 → 1.63 from 10⁴ to 10⁶.
- Real zeros at T = 10¹², …, 10²⁸ (Hiary's data, about 174 000 zeros per height, rs_hiary.py): A₁ (log T)² =
  1.08 ± 0.18; piece level at every Gram harmonic and piece energy over α ∈ [1, 3] at the random level
  (0.95–1.05, noise size) at every height.
- Random unimodular model (rs_pairs.py): real zeros are 0.668 of all zeros at t = 30200 and 0.657 at 10⁵ (Rice
  for the flat spectrum on [0, θ']: 0.648, 0.640; 1/√3 in the limit); nearest-neighbour gaps P(gap < s) ≈ 0.3–0.45 s²
  (s in mean spacings). Close pairs follow the quadratic model L⁴S_F sinc²(L d)/c² to 0.3–8 % in the median; the
  pair-merged per-zero gradient is 13–18 units of L²H_K/(2Λ₂) at both heights (α = 1–8), the unmerged one is
  unstable (21 vs 71 at the two heights).
- Weighted within-piece mean (rs_weighted.py, smooth pieces, t = 30200): Γ = E[abs(W)²V]/(E abs(W)² E V) =
  1.30–1.46 for α ∈ [1, 4]; 0.89–0.94 after dividing by the zero count; b = 4 Σ abs(W)²V/Σ abs(W)² = 233–347 α² m;
  Herbst's largest tilt 2/b = 0.067/sd(PE) at α = 1, 0.010/sd at α = 2.
- Γ for K = 40, 69, 126, 199, 399 (rs_weighted2.py): 1.35, 1.29, 1.22, 1.27, 1.27 at α = 1; 1.44, 1.44, 1.41, 1.41,
  1.36 at α = 2; b/(α² m) = 221 … 269 at α = 1.
- Needle a_n = n^{iτ0} (τ0 = t − K/2, α = 1.06): Q_arith/Q_cont = 1.1, 2.1, 3.5, 7.2, 15.0 at K = 40 … 399, 81–96% of
  Q at n ≤ 3; random phases 0.1–0.4. Needle half-width in per-phase perturbation η ≈ 0.15–0.3 for K = 69 … 199.
- Partial needles (needle phases on n ≤ M, random above), share of the full excess: M ≈ 2√K: 7–25%; M = 0.6 K:
  24–45% (K = 126, 199, 399); needle phases on n > M only: −20% to +8%.
- Cross-piece correlation of the gradient field, Σ_{D≥1} C(D)/C(0): random −0.13, +0.17, +0.11 (sd ≤ 0.34) at
  K = 69, 126, 399; needle d = 0.5: 1.65, 2.82, 12.9.
- Energy variance ratio ρ_E = Var(PE)/Σ local variances (rs_ycorr2.py): unimodular 1.52, 1.20, 0.93; complex
  Gaussian 3.77, 5.84, 12.68 (K = 69, 126, 399), i.e. 1 + 0.7 K ζ(2)/H_K².
- Multiplicative subtorus (rs_multcompare.py; 400, 400, 300 per class at K = 40, 69, 126): E PE (Steinhaus) over
  E PE (independent) = 1.32, 1.36, 1.40 at α = 1.06 and 1.23, 1.22, 1.24 at α = 1.5; PE/n₀ 0.863–0.869 and
  0.721–0.732 (Steinhaus), 0.617–0.656 and 0.583–0.597 (independent); real-zero fraction 0.789, 0.773, 0.762
  against 0.680, 0.668, 0.657. ζ's own windows (rs_zetawin.py, 140, K = 90–159): all zeros real, PE/n₀ =
  0.811 ± 0.006 (α = 1.06) and 0.749 ± 0.005 (α = 1.5), sd 0.065. Mode 1·4 = 2·2 (300 pairs, K = 126):
  abs(c₁) ≲ 0.012 n_z. Gradient in the prime coordinates (rs_multgrad.py): abs(Vg)²/abs(g)² = 0.48–0.59,
  R_× = 83–157 against R = 141–214 on T^K.
- Carriers of the subtorus offset (rs_multperturb.py, rs_multhead.py): decay e^{−s r²/2} with s = 6.0, 6.5, 6.5, 7.5
  (α = 1.06) at K = 69, 126, 199, 399; share(M) at M/K = 0.1, 0.2, 0.35, 0.5, 0.75 ≈ 0, 0.14, 0.40, 0.55, 0.82 at
  every K; best cut of the 1/N-weighted relations N_min = 8, 16, 32 (K = 69, 126, 199); smallest relations −7 ± 4%.
  Subtorus / T^K PE/n₀ at α = 1.06: 0.861/0.652, 0.863/0.620, 0.846/0.614, 0.839/0.591 (K = 69, 126, 199, 399).
  Gradient C-sum (α = 1.06): +0.030 ± 0.035, +0.021 ± 0.037, +0.095 ± 0.037 (K = 126, 199, 399); ρ_E 1.03, 1.06,
  1.15, 1.34. Phase drift (K = 126): v = −0.433, −0.397, −0.355, extra crossings 0.091, 0.158, 0.355 (indep, mult,
  ζ); Gaussian v = −0.444.
- K = 399 cross-piece signal (rs_csumprofile.py, 150 configurations, fixed finder): C-sum (α = 1.06) +0.052 ± 0.024
  (c = 2), +0.102 ± 0.026 (c = 2.2); α = 1.5 +0.018, +0.016 (± 0.02); cross-configuration control ≈ 0; ρ_E 1.40/1.39
  (c = 2), 1.27/1.33 (c = 2.2). Zero finder: old tolerance lost 1.0% of real zeros at K = 399, 3e-5 at K = 199.
- Coset test K = 399 (rs_coset.py): ρ_Λ = 0.18 ± 0.08 (α = 1.06); same-coset C-sum 0.009 ± 0.009. Independent,
  α = 1.06: ρ_E 1.13, 1.17, 1.32, 1.48 and C-sum 0.040, 0.081, 0.054, 0.076 at K = 199, 299, 399, 599.
  Multiplicative: ρ_E 1.10, 1.07, 0.90, 1.00; C-sum 0.071, 0.151, 0.227, 0.275 (cross-configuration equal).
- Fixed heads (rs_headfix.py, independent tails, 8 × 40): tail C-sum 0 ± 0.003 (K = 399, 599); C-sum in n ≤ 16:
  +0.047, +0.076; ρ_E with head fixed 1.29, 1.09 (α = 1.06); E[PE | h] spread ± 2%, ± 1%. Split by n (K = 399):
  n = 1 carries +0.068 ± 0.021 of +0.072. Head shares at K = 199: c = 1.6 and 2.4 agree (cut 20, 24 at α = 1.06;
  96 at α = 1.5).
- Worst head at K = 199 (rs_headclimb.py): φ₁ sweep 3–6%; climbs +7.7 … +8.7% on fresh tails; overlap with template
  heads 0.60–0.66 (random median 0.64). Cut: N_min 16 at α = 1.25; α = 2 shares −0.15, −0.03, +0.10, +0.22, +0.37 at
  M/K = 0.1 … 0.5.
- Round 68 (count, α = 1.06 unless noted): first-order subtorus offset 0.204, 0.263, 0.307, 0.384, 0.495 at
  K = 69, 126, 199, 399, 1000 (= 0.0089 H²); measured ratio − 1 = 0.209, 0.215, 0.218 (K = 69, 126, 199); exact head
  at M = 0.95K: 1.217 (K = 10³), 1.224 (10⁴). Small heads, exact: M = 16 gives 0.949 (K = 10³), 0.947 (10⁴); M = 100
  gives 0.912 at 10⁴ (first order 0.916). T (n₀ = 16): 0.045–0.05 for K ≤ 1000, 0.17, 1.0, 2.3, 5.1 at 10⁴, 10⁶, 10⁸,
  10¹². κ(1·6 = 2·3): −2.2 (10³) … −7.7 (10¹⁶); κ_∞ range [−10.5, +0.78] (α = 1) … [−6.5, +1.4] (α = 3), min at ν = 1.
  Within-piece form per coefficient ≈ 1/n (K = 399); W(n₀) ≈ 1.2 log n₀/n₀. Limit band share 0.638 (α = 1.06).
- Round 69 (energy PE/n0, paired against the subtorus): D − 2 at α = 1: +0.392, +0.510, +0.611, +0.751 (K = 69,
  126, 199, 399), per zero +0.58 … +0.98; at α = 1.06: −0.107 … −0.211; at α = 2: +0.002 … +0.095. K = 126 path
  a₁ = e^{iφ}: +0.043, +0.140, +0.342, +0.469, +0.510 at φ = π/8, π/4, π/2, 3π/4, π (α = 1). Partial heads (flip over
  [1, M]): +0.110, +0.283, +0.379, +0.498 at M = 25, 63, 94, 126. a₂ flipped peaks below α = 1: +0.445, +0.548, +0.629
  (K = 69, 199, 399). P(abs D < 1) = 0.39, 0.38, 0.375 (K = 126, 10³, 10⁴).
- Round 70: coset climb K = 126, fresh draws minus subtorus at α = 1.25 / 1.5: −0.025, −0.035 (start near the subtorus),
  −0.160, −0.124 (random start; these stay at the T^K level). Paired random twists (12 directions), ε = 0.2 / 0.4:
  −0.057 / −0.122 at α = 1.25, −0.033 / −0.070 at α = 1.5 (± 0.008), all directions down. Needed probe range: α ≥ 1 + (log 2π − δ)/(2θ′)
  (≈ 1.13–1.19 at K ≤ 399).
- Round 71: ridge fit G ≈ 0.14, c ≈ 13. Twists minus subtorus at K = 126 (kernel k, L − 2θ′ = 1.54 / 4): η −0.113 /
  −0.073, p = 2 φ = π/2 −0.045 / −0.029, p = 3 φ = 2π/3 −0.033 / −0.007, p = 3 φ = π −0.055 / −0.035, p = 5 −0.006 /
  +0.007, D − 2 −0.328 / −0.036 (± 0.006); subtorus 0.792 / 0.720. First-order negative part −0.016 … −0.026 (K = 126),
  −0.032 … −0.048 (399), −0.047 … −0.069 (1000). D − 2 harmonics: first +0.408, +0.545, +0.640, +0.785 (K = 69, 126,
  199, 399), second/first 0.17, 0.21, 0.20, 0.22 (peak at L − 4θ′ ≈ −0.8), third/first 0.004, 0.018, 0.065, 0.076;
  a₂ flipped second/first 0.007 … 0.165 at L − 4θ′ ≈ −1.9. C-sum K = 399 through the kernel at L − 2θ′ = 1.54, 2, 4:
  +0.036, +0.024, +0.005 (± 0.02), at α = 1.06 +0.056; n = 1 there +0.042, paired drop to L − 2θ′ = 4: −0.053 ± 0.020;
  residual away from the spike ≈ +0.025 ± 0.009 (n ≤ 16); n > 16 within ± 0.003.
- Round 72: subtorus minus T^K at L − 2θ′ = 1.54 (kernel k): PE +0.197, +0.204, +0.212, D +0.157, +0.165, +0.173,
  O +0.040, +0.039, +0.038 (± 0.002 … 0.004) at K = 126, 399, 1500; O at L − 2θ′ = 2: +0.030, +0.031, +0.031; T^K O ≈ 0.
  D per band zero 0.83–0.89; max D/(4.55 n_b) over configurations 0.21. Monte Carlo (10⁻³; D / O / n_b, K = 126 → 399):
  1·4 = 2·2 −15.4 → −15.5 / −2.8 → −2.0 / −15.3 → −13.2; 1·6 = 2·3 −11.1 → −13.5 / −3.2 → −0.2 / −13.5 → −13.6; first
  order for n_b −6.7, −5.6 (K = 126). Sum over the 46 relations ≤ 16: O +34 → −8 (± 10), n_b −21 → −50. K = 1500 defect
  cosets minus subtorus (L − 2θ′ = 1.54 … 3): PE −0.072 … −0.011, O −0.027 … −0.003 (n = 17 … 100), a₁ flipped PE
  −0.36 … −0.29. Tail-defect first harmonics (K = 399): c ≈ 0.45, +0.130, +0.109, +0.072, +0.031, +0.023 for n = 17, 20,
  32, 64, 100. Share of O's offset with n ≤ M multiplicative: 0.09 / 0.51 / 0.89 (M = 16 / 32 / 64, K = 126); −0.08 /
  0.04 / 0.30 / 0.58 / 0.72 (M = 16 … 200, K = 399); −0.12 / 0.12 / 0.46 / 0.98 (M = 16 / 64 / 256 / 750,
  K = 1500). Gaussian minus unimodular tail ≤ 0.002 ± 0.003 (K = 126). Gram phase (K = 399): PE −3.7 … +4.6%, D part
  −2.2 … +3.2%, O part −2.0 … +2.3% of E PE.
  Tail-defect first harmonics K = 1500 (c 0.46–0.49): +0.162, +0.116, +0.091, +0.044, +0.024 (n = 17 … 100), ×1.04–1.42
  over K = 399. Blocks (ε = 0.1) at K = 1500: first harmonics +0.106, +0.068, +0.040 (n₁ = 60, 200, 600); in the
  stretch [1.54, 3.54] PE −0.035 … −0.072, O ± 0.004. Cross-piece share of the gradient at subtorus points, prime
  coordinates: +0.04, +0.06, −0.03 (± 0.05, K = 126), −0.06, −0.06, +0.03 (± 0.08, K = 399); T^K coordinates
  +0.01, −0.03, +0.02 (K = 126), +0.14, +0.06, +0.11 (± 0.05, K = 399).
- Round 73: prime gradient / T^K gradient at subtorus points, single probe (L − 2θ′ = 1.54 / 2 / 4): 0.58 / 0.55 / 0.52
  (K = 126), 0.38 / 0.40 / 0.40 (399), 0.40 / 0.48 / 0.44 (799), 0.45 / 0.42 / 0.42 (1500); kernel k 0.53 / 0.52 / 0.45
  (126), 0.40 / 0.42 / 0.56 (399); p = 2 share 0.3–0.55. Modulation test (kernel k): correlation of change and
  prediction +0.5 typical at K = 399; first-order spread 0.03–0.06 n₀/rad (399), 0.012–0.029 (1500). Single-point bumps
  near 2θ′ (median): 0.065, 0.037, 0.015 (K = 126, 399, 1500).
- Round 73, rules: needle peak (excess PE/n₀ over Λ^⊥, K = 399 → 1500) +0.47 → +0.64 at d ≈ 1.0–1.25 (c = 0.125),
  +0.59 → +0.73 (0.5), +0.55 → +0.83 (1), +0.73 → +0.99 (2), +0.86 → +1.12 at d ≈ 0.5 (3); kernel at d₀ = 1.54,
  K = 1500: +0.35 … +0.46 for c ∈ [0.125, 2]. L-templates at K = 1500: χ₀-form peaks +0.2 … +0.6 at d ≈ 0.1–0.4;
  χ̃-form peaks +0.05 … +0.26, kernel at 1.54 +0.02 … +0.12, mean by modulus +0.105, +0.054, +0.070, +0.031, +0.015
  (q = 3, 4, 5, 7, 8; K = 399: +0.096, +0.018, +0.035, +0.017, −0.023), by parity and type +0.03 … +0.05; reference
  spread 0.012. Coset gaps
  (K = 1500, d₀ = 1.54, PE / O): e(n/3) −0.150 / −0.032, e(n/4) −0.166 / −0.035, e(n/5) −0.190 / −0.043, chirp 0.1
  −0.152 / −0.069, chirp 0.5 −0.292 / −0.124, defects 17 + 64 −0.069 / −0.021, 20 + 100 −0.069 / −0.024; defect at 20
  plus block [200, 220] −0.099 / −0.019, plus block [300, 390] −0.133 / −0.021; blocks alone −0.065 / −0.014 and
  −0.111 / −0.019 (their O gaps ≈ 0 at K = 399); rate errors 0.0035–0.0048 per unit θ′. Slopes on Round 68's pattern (numbers ≤ 96): n_b 1.32 / 1.66, D 1.7 / 1.85, O 0.98 ± 0.29 /
  0.81 ± 0.58 (K = 126 / 399); numbers ≤ 128 at K = 399: O 1.09 ± 0.53, D 1.58, n_b 1.41. O family sums on Λ (10⁻³ E PE, K = 126 / 399): single-defect +9 ± 7 / +3 ± 7, composite
  with 1 +43 ± 12 / +24 ± 12, without 1 +13 ± 54 / +80 ± 60; mode n = 4 −2.65 ± 1.1 combined. D on relations with 1:
  single-defect −22 / −35, 1·2m = 2·m −22 / −50.
- Round 73, Bochner second round: head slopes on the first-order pattern (K = 126 / 399): n_b 2.3 / 1.95, D 2.05 / 1.95,
  O 0.43, 0.29 / 0.27, 0.45 (± 0.13–0.16); pattern negative on 13 / 26 of 46, pattern sum −11.6 / −31.0, O head sum
  +34 ± 10 / −8, −19 ± 10 (10⁻³ E PE). Degree 6, numbers ≤ 48: O single-defect (Ω = 3) sum −3.6 ± 4.9 / +7.0 ± 4.7; D
  there +8.2 / +15.7. Quadrature over φ₄: variance ÷ 4 per sample. Phase-field proxy (K = 126, 1000 samples): mean
  0.12–0.20 n₀ (PE 0.60), corr with PE ≤ 0.25, with O ≤ 0.28; its own n = 4 mode −5.9 ± 1.1.
- Round 73, T7 at K = 1500 (40 configurations, d₀ = 1.54): PE −0.090, −0.052, −0.019, −0.009, O −0.017, −0.017,
  −0.010, −0.007 (p = 2, 3, 5, 7), p^{−2} from p = 3 predicts −0.0187, −0.0096; single point n = p²: O −0.117, −0.062,
  −0.019. Local zero of the flipped z² factor:
  z₀ = −0.5652, Re s = 0.823 (p = 2), 0.519 (p = 3). Relation-weighted distance fit: rms residual 0.038 (O).
- Round 73, T7 (K = 399, O at d₀ = 1.54, ± 0.004): z² of F_p turned by π: p = 2, 3, 5, 7: −0.021, −0.007, −0.001, −0.002
  (PE −0.111, −0.043, −0.005, −0.003); single point n = p²: −0.095, −0.035, −0.019 (p = 2, 3, 5). First order on the
  same: −0.226, −0.142, −0.049, −0.020 (s E PE), about p^{−3}. Distances d_T7² (over H): blocks 0.06–0.16, defects
  0.02–0.15, power flips 0.17–0.59, additive 0.56–0.76, chirps 0.08, 0.81. n = 4 final (16325 + 1500 samples):
  −2.4 ± 0.7 (10⁻³ E PE), 3.3σ; n = 6: −2.1 ± 0.8.
- Round 73, third round: cosets at K = 399 (O, d₀ = 1.54): powers of 2 flipped −0.147, powers of 3 −0.116, η −0.019,
  powers of 2 by π/2 −0.071 (± 0.004); K = 1500: −0.135, −0.116, −0.016, −0.058. n = 4 mode (K = 126, 13825 samples,
  with K = 399): −2.3 ± 0.8 (10⁻³ E PE), about 3σ. First order (s E PE units): powers of 2 −0.147, −0.156, −0.155, −0.148
  (K = 126, 399, 1500, 3000), η −0.19, −0.27, −0.37, −0.44. Negative mass (Σ|pred|, pred < 0): head 0.020, 0.032,
  0.040, 0.042; 1·2m = 2·m (2m > 16) 0, 0.002, 0.007, 0.010; other with 1 0, 0.003, 0.011, 0.016; rest 0, 0.0001, 0.004,
  0.009. Compiled F: 3000 points 9.5 / 22 / 79 ms against 33.5 / 130 / 126 ms (K = 126 / 399 / 1500).
- Round 73, step-0 geometry (rs_maier.md §32.9): needle kernel excess at 1.54, K = 399, for c = 0.0625 … −5: +0.32 … +0.47
  (c = −2: peak +0.73 at d = 2.7). Core radius by Gaussian jitter: gone by η ≈ 0.35 per coordinate (0.2–0.35√K) for
  c = 0.5 and −2. Closest geodesic distance of the template family to a_n = 1: 1.23, 1.37, 1.50√K (K = 126, 399,
  1500; χ̃ mod 3–5 1.04–1.17, 1.24–1.39, 1.45–1.51√K; random 1.81√K); heads M = 0.5K: 0.71, 0.84, 0.99√K; M = 0.1K: 0.11, 0.23, 0.32√K. Needed core + transition
  0.44–0.69√K at α = 1.

L2 status (Round 73, after the amplified run; user: settle the form before turning to the mechanism of T7). Form:
monotone in Q, i.e. the band increment β_{Q,Q′} is largest at the standard local factors (L2_monotone.md §1, §7),
supported at K = 10⁴ by the pre-registered amplified test (T_π: steps ≥ −0.5σ, slope −5.4σ; §32.27), with the weaker
form S(Q) ≤ 0 for every Q as the fallback. Data state: K = 1500 (Q = 7, 11, 13; 240 configurations) and K = 10⁴ (Q = 13,
19, 29, 37; 64 configurations), single flips at p = 2, 3, 5 and the combined twist at two strengths; per step the
resolution is ≈ 0.001, enough only with the amplified twist. Candidate factorization S_g(Q) = −κ_g B(Q) (passed a weak
check at K = 1500). Reopen L2 numerics only if: (i) the work on the mechanism of T7 predicts a specific κ_g or a specific
Q-dependence of B(Q), which can then be tested with rules fixed first; (ii) a twist of a different kind (zeros deep
inside the disc, J ≫ S2) is needed; (iii) the background split (B3, §32.26) points to a mechanism that L2 has to carry
separately. Otherwise more configurations at these K are not worth it (twenty times more for a per-step decision).

- Prime side, X = 3·10⁷ (hgap/prime_variance.py; rs_maier.md "素数侧：方差的对角/非对角分解"): J(h)/MS(h) in [0.988, 1.029] for
  h <= 8510 (alpha <= 2.11) and in [0.959, 1.039] for h <= 4.75·10⁵ (alpha <= 4.15), MS = hX(log(X/h) - gamma_0 - log 2 pi). The
  diagonal part grows like alpha; the off-diagonal part follows 2X sum_{k<h}(h-k)(S(k) - 1) to within 0.026 hX log(X/h) for
  alpha <= 4.2. E(k) has rms 0.68 sqrt(X) log X for even k; its (h-k)-weighted sum is 0.002-0.48 (median 0.15) of the random-sign
  size for 1.4·10⁴ <= h <= 7.9·10⁵.
- Tails of the band intensity (hgap/tail_recheck.py): the deficit of <u^2> below 2 sits on the Farey peaks (1.66-1.80 on peaks,
  1.97-2.04 off peaks, GUE 1.97-2.05 off peaks); the few-terms heuristics of the fork do not fit.

- Screen precision (screen/screen_1e+07_out.txt): FFT against direct sums 6e-12 (S) and 3e-13 (c(k)); real-world noise sigma_S = 0.0077
  for |S(n)|/(n log^2 n) on [N/10, N], sigma_F = 0.0087 for F_n; the "k-cancellation stronger than random" of the prime-side entry is
  only p = 0.05 against the random-sign null (null median 0.62, 5-95% [0.24, 1.53], real 0.22) at N = 10⁷.
- Precision requirement (screen/precision_table_out.txt, screen/window_out.txt; N = 3·10⁶, 10⁷, 3·10⁷; against BN) [Numerics]:
  window D = (psi(x + h/2) - psi(x - h/2) - h)/h near N/2 at h = 2 pi (N/2)/T_b = 0.62-0.66 sqrt(x) log x: BN -0.43 to -0.44, needed
  delta 0.21-0.22, real sd 0.019, 0.013, 0.011, best explicit RH bound (Lee-Nosal, arXiv 2312.05628 Thm 1.2, both ends) 1.49, 1.58,
  1.66 = 7.0-7.5 delta. Zero side: positivity F(alpha) <= F(0), real F_n(0) = 4.23, 4.69, 5.12 at T = 877, 1427, 2243, BN peak at
  0.88-0.92 of its own F(0), known precision 2.2-2.3 delta. F_n(0) = log(T/2 pi) - 1 + 1/(log(T/2 pi) - 1) within 0.05 for
  206 <= T <= 3·10⁴, not log T. Real-world HL amplitude: jackknife se 0.00129, 0.00065, 0.00034 (OLS 0.00008, 0.00005, 0.00003).
  Correction (review): excluding BN needs only one-sided bounds. Window: D > -0.43 against the trivial D >= -1, a factor 2.3 (the
  7.0-7.5 above used the symmetric delta and the two-sided bound); zero side: F < F_BN against F <= F(0), a factor 1.1-1.2 in the
  excess over the real value. The order of magnitude is asymptotic: the sum over the ~(1/2) log₂ N octaves of theta_m² (theta_m =
  aligned fraction) must stay O(1), while positivity allows up to the number of octaves [Heuristic].
- Octave table at x = N/2 (screen/octave_table.py, octave_out.txt, fig_octaves.png; N = 10⁷, 3·10⁷, 10¹⁰, 10¹³) [Numerics]: in every
  octave with alpha >= 2 the real zeros' alignment theta_m is at the random-phase level (ratio to 0.886/sqrt N_m in 0.13-2.46);
  sum_m w_m theta_m² = 7e-4, 3e-4, 1.4e-4, 2e-4 (real) against 0.029, 0.033, 0.057, 0.085 (BN). Landau-Gonek (constant 1) is >= 1 in all
  7, 8, 12, 16 octaves with alpha >= 2, positivity gives theta_m <= 1 there; needed weighted mean theta_m² <~ C/K, K = (1/2) log₂ N =
  11.6-21.6: the order of magnitude per octave. Prime side, same alpha: |RK|/RS of BN 14-27 at alpha 2.3-2.6, real 0.01-0.35 for
  alpha >= 2.5 and random-level (0.7-1.5) at alpha 2.1-2.4.
  Superseded as a specification (2026-12-14, user: keep the table, mark why): theta_m is a first-power sum, S is a holomorphic quadratic form in v = (N/2)^{i gamma} whose kernel couples only |gamma - gamma'| <~ sqrt(gamma); sign flips on windows longer than sqrt(gamma) keep S and cancel theta_m (N = 10⁸: octave sum 13-15% of BN, S 0.92-1.20 x BN). The numbers stand; the spec is the local energy (NA′ at x in {X, 2X}, T in [X/H, X), or NA_loc at L = log x), rs_maier.md "规格改写：按局部能量".
- Spec rewritten as local energy (2026-12-14, user; rs_maier.md "规格改写：按局部能量"). Needed: NA′, 𝓕(x,T) <= C₀ T log x at
  x in {X, 2X}, T in [X/H, X) (alpha in (1, (log x)^{1/3}]), or NA_loc at L = log x; loss linear. Known pointwise: w >= 0 gives
  𝓕(x,T) <= 𝓕(1,T) << T log²T, a factor log x/alpha² off [Lemma]; averaged over alpha in windows of length 1 (log x windows of length
  log T), ∫_{b-1/2}^{b+1/2} F(alpha) d alpha <= 8/3 + o(1) from Montgomery's theorem and w >= 0 [Derivation]. Sign flips on windows of
  length kappa sqrt t change 𝓕 by a relative O(log T/(kappa sqrt T)) [Derivation]; checked (screen/energy_spec.py, N = 10⁷, 10⁸)
  [Numerics]: flipped/BN at x = N/2, T = T_b is 0.89-0.93 (alternating), 0.96 (random), rising with T; BN equals the trivial bound for
  T <= T_b; real F_n = 𝓕/n(T) in [0.85, 1.09]. Registered prediction (c) for x = N failed: the moved zeros keep the real repulsion,
  whose hole adds -(1 - |u|/log(T/2 pi))₊ (post hoc, within 1.2% for T <= T_b).
- Top band concedable (2026-12-15; rs_maier.md "推导：顶带可以让出") [Derivation, not written out; needs a Round-72-type check of Lemma 7, Lemma 3′ and Theorem B with an m = 1 type band]. The chain's total is N log N times the sum over the ≍ log N dyadic layers of the per-layer loss: layer h uses 𝓕 at x ≈ N, T ≈ N/h, with geometric weights over the shells, over X and over the high blocks. So a bounded set of layers may take the trivial bound. Theorem B's tent sum, placed at m = 1, concedes heights t ∈ [x e^{-c}, x) (offsets log 2π ≤ log(2πx/t) ≤ log 2π + c) at cost ≪ (c + 6) N log²N. Hence the bounded-x/t band, which contains the C2 resonance d* ≈ 2.2 (x/t ≈ 1.44), is not needed. What is needed is x/t from e^c to x^{1−(log x)^{−1/3}}; 7/8 of the trivial excess comes from alpha in (1, 2]. With c ≈ 1.7 the model needs the energy bound at no offset for K ≲ 2400, the K = 1500 probes included.
- Layer-sign hypothesis (C2) (2026-12-15; rs_maier.md "层内符号 (C2)") [Statement; open]. Λ_h(N) = Σ_k R_z(k) t_h(N−k)/(2h) (Lemma 4), the signed layer before Lemma 5's Cauchy–Schwarz ∫F²Ĝ ≤ ∫|F|²|Ĝ|. (C2): there is C with Σ_{e^c ≤ 2^i ≤ 2N e^{−J₀(N)}} |Λ_{2^i}(N)| ≤ C N log²N for all N ≥ N₀ (J₀ as in §9). RH + (C2) ⟹ |S(N)| ≪ N log²N (the other layers by RH as in §9 and the top-band concession, a_H by Lemma 2); NA′ ⟹ (C2) (Lemmas 3, 5, 6), converse not known; the task is weaker still (layer signs may cancel, Conjecture D). RH alone gives |Λ_h(N)| ≪ N log²(2N/h), which is Languasco–Zaccagnini (Proc. AMS 2017, arXiv 1606.00869, Thm 2; statement checked on arXiv) for the triangle-weighted short-interval sum of R − (2ψ − n); no RH result is known that beats it for any h (Languasco–Perelli 1994 and Chirre–Hagen 2025 use the same Selberg mean square). Zero side: a charge-2 product of two Landau sums at x± = (N/2)e^{±ξ} > T under a Fresnel chirp of width √(2s).
- Necessary-law question (2026-12-15, the user's idea; rs_maier.md "用户的想法") [Argument]. Single-point charge-2 towers (many bands aligned at one x with the same S-phase, i.e. a violation of (C2)) are not excluded by: positivity of the prime measure (choose B_m(x0) = |B_m| e^{5πi/4}: charge 2 aligned, charge 1 a prime excess), an exact explicit formula for all x, exact zero density, or regular integers N(x) = x + O(x^θ) even with θ < 1/4 (the balanced-semiprime deviation a tower causes is far below the random fluctuation of primes in the same interval, so a sub-random retuning at x0² absorbs it; construct dN regular, interpolate the zeros, the only constraint left is log_*(dN) ≥ 0). So a law excluding counterexamples must use the functional equation or the additive arithmetic of N. Functional-equation branch: via the harmonic expansion of the model and stationary phase, the band sums become exponential sums over K-smooth rationals, Σ ψ_{j,k} e(|j|(x0/R_k)^{1/|j|}); the Kronecker point integrates out, Baker does not apply, Lindelöf controls only sizes; this is (C2) rewritten (W2), and the part specific to the functional equation is coefficient rigidity, i.e. R′ (W3). The |j| = 1 terms e(x0 n′/n) are the Voronoi dual already met in the Chebyshev–Voronoi dilation system (closed 2026-12-15). Closed; additive side = second-order HL (W1/W2).
- Tool design 1 and single-point zero count (2026-12-15; rs_maier.md "造工具：设计一", "单点零点计数") [Numerical]. Design 1 (a divisor-problem analogue: the Voronoi dual coefficients ψ_{1,k} of Φ/Φ̄ fed to exponential-sum methods) is dead. At K = 40 the coefficients are neither the Euler-product values nor multiplicative (median relative deviation 0.68). For n in (K/2, K], ψ_{1,v(n)} ≈ 0.5 n^{−1/2}, a truncation-edge response. User's idea (tower worlds are a further map of ζ with the same number of zeros): true literally in M. In 6 climbed worlds at K0 = 399 the number of real zeros equals ζ's (3729/3815/3905), with none off the line and the order kept. The order-matched displacement is |δ| median 1.4–2.9% of the mean spacing, max 21–35%, lag-1 autocorrelation −0.76 to −0.79: staggered pairing, the first-order shift −ΔZ/Z′. Counting, RH and order cannot see towers. A law excluding them must control the staggered component of zero positions at the 1–3% spacing scale (W3).

## 5. Mistakes found and fixed (do not repeat)

- Random level of Montgomery sums: normalize by N(T) ≈ (T/2π) log(T/2πe), not (T/2π) log T; "below
  random" in Rounds 21–22 was this error (found in the goldbach-084 review).
- Round 28 table comparing Gonek with the trivial bound dropped a factor √X.
- Round 33 count: one frequency per window is not enough (corrected in Round 37, superseded by 1.5).
- Rounds 35–37: "small |f| makes a zero fragile" is wrong; pinned zeros have |Z'| ≈ 2|f'|; fragile zeros
  are merging pairs (Round 38).
- spread_world.py: S/N divided by N twice; patch bound started at 2 and missed [1, 2) (Round 24).
- Tilted Metropolis chains for the far tail did not mix (step size ran away); use subset simulation.
- Rounds 33–43 treated the sup over the whole unimodular torus as the target. Climbs and samples from random
  starts never reach the Bohr-resonant needle, which breaks it (Round 44). Before trusting a sup statement
  over a parameter space, test the structured points (full resonances, functional-equation templates).
- Round 42 §5 thought a per-piece bound m^{−C} suffices for (T_weak); it does not (rs_maier.md §3).
- Hard pieces (indicator functions, rs_selfbound3 default) split close pairs at the edges and lose their
  cancellation; gradient statements need smooth pieces (within_piece.md).
- Round 53's (log log N)² assumed V_J ≤ C α² m pointwise; the mean carries 1 + log α, giving (log log N)³.
- Round 54 said "abs(A_n ξ) ≍ abs(ξ) for all but three n" in the local limit theorem; false in the direction
  (0, 0, 1), where ω_n ≈ 0 for most n. And "small slopes = close pairs" missed small-amplitude stretches.
- Round 55 guessed that phase coherence made abs(W_J)² and V_J correlated; the phase-free diagonal shows the same
  correlation, and the zero count explains it. Test a guess about a correlation by removing the suspected cause.
- Adaptive Metropolis steps run past 2π at small tilts (again); harmless for periodic phases, but read the step size
  before trusting a chain.
- The zero finder of rs_selfbound3 (sign changes on a 0.004 grid, then Newton) keeps only one zero of a real pair
  closer than the grid: no sign change, and the extremum candidate converges to one of the two. The lone zero has a
  tiny slope and no partner to cancel it (Round 56, t = 10⁵: slope 0.0098 against a median of 15, V_J = 8.6·10⁶,
  tripling the sample mean). About one such pair per run of a few hundred configurations (P(gap < s) ≈ 0.39 s²).
  Fixed by a partner search in rs_piecestate.zeros_fixed (quadratic prediction γ − 2F'/F'', Newton). Rounds 54–55
  showed no such outlier (their means agree across heights and seeds), but any mean over V_J needs the fixed finder.
- Round 58 wrote that the template cutoff removes the multiplicative modes "when they all vanish". They vanish on the
  whole multiplicative subtorus, which contains ζ and all its windows; the cutoff removes only the needle arc
  (found by the Round 59 note). It also wrote that random completely multiplicative coefficients behave like
  independent ones; that held only for the statistics tested in Rounds 43 and 52, the energy level is 24–40% higher.
  When a set is defined by "some invariants vanish", check whether ζ is in it before planning to cut it out.
- Round 59 guessed that the gradient in the prime coordinates carries an extra factor log log K (from Σ_p 1/p); that
  is the value for uncorrelated components, and on the subtorus they cancel 4–6×, so it is half the full gradient.
- Round 59's report gave per-zero values as "0.811, against 0.833 and 0.959" without saying which class was which;
  the next pasted note read them swapped and drew the opposite conclusion. Label every number in a comparison.
- Round 60 guessed that complete multiplicativity raises the real-zero fraction by removing zeros of f right of the
  line (the drift of arg f); measured, the drift changes little (−0.397 against −0.433, ζ −0.355) and the excess is
  in the extra crossings.
- The root test abs(F) < 1e-8 of the zero finders (rs_selfbound3, rs_piecestate until Round 61) is at the rounding
  floor for t near 1e6 (θ and τ log n are ≈ 6e6) and dropped 1% of the real zeros at random at K = 399 in every run
  from Round 52 on. Found only because a faster scan gave different lists. A fixed absolute tolerance must be
  checked against the rounding floor at the largest height used; root_tol(t) = max(1e-8, 1e-12 t) now.
- numpy's arange(t, t + l, h) fills with the step (t + h) − t, not h; at t = 1e6 the grid drifts 6e-5 over the
  window. Rebuilding a grid by formula must use xs[1] − xs[0].
- Round 61's report gave the K = 399 C-sums and ρ_E without saying they were on independent phases; the next note
  took them for multiplicative ones and built an argument on that. Second time in two rounds: the class (and the
  normalization) goes into every table header and every sentence that quotes a number.
- Round 62 called ρ_E − 1 "∝ K" from one 200-configuration value at K = 599 (1.48 ± 0.15); 320 new configurations
  gave 1.10 ± 0.09. A trend resting on its last point needs that point repeated before it is quoted.
- Round 61 said the K = 399 C-sum is not a piece-length resonance because it survived c = 2.2, and Round 63 first
  suspected the resonance after all (the C-sum had doubled at c = 2.2); the split by n showed it is n = 1 and the
  doubling was noise. Locate a signal in its own variables (here n) before reading its response to a parameter.
- rs_multhead.py reused the name c for a column index after reading the window constant, so its npz files stored
  c = 3.0; fixed (cwin). λ in those files is right.
- Round 65 passed seeds like "92.71" (built from the amplification) to int(); all three R₄ lanes died at start.
  Build seeds from loop counters, and look at each log once right after launching a batch.
- Round 65's waiting loop stopped on a stale Traceback from the failed first launch. When relaunching into the
  same log names, delete the old logs first or test only files newer than the launch.
- Rounds 60–67 concluded from the measured head profile (relations below ≈ K/7 carry nothing in the signed sum) that
  the squares of the relation coefficients fall like 1/K and a fixed head n₀ ≈ 16 suffices. A signed sum near zero
  says nothing about the squares: the small relations are individually large and of one sign, with small total
  weight (Round 68). Before inferring a bound on squares from a sum, check the size of the individual terms.
- Round 67 compared the first-order offset with the logarithm of the measured ratio; the Poisson identity gives
  ratio − 1. Compare like with like: write down the identity that links the computed and the measured quantity.
- Round 68 (§26.7) guessed that a Gram-dominated configuration locks in "half of the window" and has "≈ log K times
  the mean" energy at α ≈ 1. Measured (Round 69): 39% of the window, an excess of ≈ 0.2 θ′ n₀ over the subtorus
  (×1.86 at K = 399), only within ≈ 0.3 of the Gram frequency in L, and a lower zero count (the excess is coherence).
  The growth was right, the size five times too large. A guessed size is not a number; mark it [Heuristic] or measure.
- Rounds 52–68 used α = 1.06 as the standard probe "close to the Gram frequency" without checking which probes the
  chain needs; the chain needs only L − 2θ′ ≥ log 2π − δ, above α = 1.06 at every K computed. Before measuring
  near a boundary of a parameter range, read off from the proof which side of it is used.
- Rounds 69–70 read the second Gram harmonic of D − 2 at α = 2 exactly (+0.002 … +0.095, "weak but growing"). Its
  peak sits at L − 4θ′ ≈ −0.8, and there it is +0.069 … +0.175, a fixed ≈ 0.21 of the first (Round 71). Measure a
  resonance on a grid around the predicted place, not at the nominal point.
- Round 71 quoted "+8% at the climbed heads" without its K; the next note read it as K = 399 (it was K = 199). Every
  number carries its K and probe.
- Round 71 ended by proposing a head-exact, tail-Gaussian two-point computation of "O's coset mean". A Gaussian tail
  averages out every relation that involves the tail, so that computes the head conditional mean, not a coset mean;
  and O's coset excess needs a multiplicative range ∝ K (Round 72). Before proposing a tool, check that it computes
  the quantity the proof needs.
- Round 72 Theorem B first said the dyadic sum above T_m⁺ of T_m⁺/T₀ is ≤ 1; it can approach 2 (review). Geometric
  tails start at an arbitrary point of the grid: bound them by the first term over (1 − ratio).
- Round 72 recommended moving steps 1–3 to the subtorus without rechecking step 0 there: on Λ^⊥ the needle's cutoff
  needs a transition (≈ 0.4√K/α) longer than the subtorus' diameter (π√(K/log K)) from log K ≈ 60α² on, and the
  Herbst bound meets the needle from log K ≈ 80–100α^{1.5} (my first estimate, 20α, dropped the entropy term). The user
  pointed it out. Before moving an argument to another space, recheck every step whose constants depend on the
  dimension, step 0 included.
- Round 72 §30.15 called the coset sup on T^K "probably unbounded" from growing defect peaks, without the deficits beside
  them; the whole defect profile grows with θ′ (Round 73), and in the chain's stretch the defect cosets stay below the
  subtorus. A growing peak matters only net of what grows with it.
- Round 73: route_map.md's first version called the L-templates untested, and I read the needle range as
  [t − 5K, t − 0.5K]; Round 48 (rs_maier.md §9.1, §9.4) had tested real characters with the unimodular patch (weaker
  needles) and defined the template family by collapse at u = O(K); the narrow range was one measurement of Round 64.
  Before calling something untested or a family too narrow, search the project's own earlier rounds.
- Round 73, rule 1: the first template run judged needle-likeness by the kernel at d₀ = 1.54 and used the same c grid
  for every q. The needle's excess is a peak that moves with c (at c = 3 it is the highest and lies left of the
  stretch), and L(s, χ) at height T behaves like ζ at height qT, so the grid has to be c′ = qc. Also, χ(n) with zeros
  at gcd(n, q) > 1 is not a point of T^K; the unimodular completion χ̃ is, and behaves differently (lower peaks).
  Look at the whole profile, scale the parameter to the object, and test only points of the space in question.
- Round 73: the zero finder misses complex pairs near the edge of the search band (|Im| ≈ 0.16–0.17 with Y = 0.183, two
  of 8 random T^K points at K = 126) and lost one zero of a constructed real pair 10⁻⁴ apart; found only by counting with
  the argument principle (user's point 3). Energies are not affected (weights < 0.03), counts near the band edge are.
  When a quantity depends on counting zeros, check the count by the argument principle.
- Round 73: §32.14–32.16 read the K = 1500 δO for p = 5, 7 from 40 configurations as 2–4 times the local model; with 120
  configurations it is −0.0043 ± 0.0020 for p = 5 (model −0.0035). A 2σ excess in one run is not a finding; rerun with
  more configurations before building an explanation on it.
- Round 73: after the first 120 K = 1500 configurations of §32.18 I told the user the share recovered by Q = 13 was
  about 1 at every K; with the planned 240 it is 0.86 for p = 2 and the step-2 term changes sign across K. Give interim
  numbers as interim, and do not summarize a trend before the planned statistics are in.
- Round 73: from the K = 399 step-2 term (+0.003/+0.004, 1–1.6σ) I told the user that 'only deepens' fails at K = 399.
  The two ensembles differ there on 4 coefficients (0.2 % of Σ 1/n), so the term is about 0 by construction and those
  values are fluctuations. Before reading a difference between two ensembles as an effect, check on which coordinates
  their laws actually differ and how much weight those carry.
- Round 73: the first fast finder lost a zero at two close real pairs where the Newton step stopped at Im ~ 1e-8
  (the old finder has the same lottery and loses it elsewhere); an equivalence test that only counts zeros would not
  have shown it. Adjudicate every difference by a local argument-principle count, not only the totals.
- Round 73 (latent, in rs_piecestate): the old finder's partner search accepts a zero more than 1e-7 from known
  zeros, below the position resolution at t ≳ 1e8 (doubles near 6e8 are 1.2e-7 apart); at K = 10⁴ it over-counts by
  24–509 zeros per configuration (3.6 % energy on a needle). Every threshold in the finder must be checked against the
  height's rounding floor before a run at a new height; use rs_fastfinder.zeros_fast above K ≈ 3000.
- Round 73: I wrote that the J₀ route needs an 8-dimensional characteristic function for two complex points; the
  |F′|² factors are polynomial and go out through J₁, J₂ moments, so every two-point type needs at most 4 dimensions
  (step1_J0.md). Also (3.1) first took E[Ȳ e^{i Re(ξc)}] as the conjugate of E[Y e^{i Re(ξc)}]; the weight is complex,
  so it is −conj instead (checked at u = 0).
- Round 73: I first explained the coset that overshoot the T^K plateau (powers of 2 and 3 flipped, a₄ alone) by the
  topological part of T7 (zeros pushed right of the line). Their real-zero share is higher than the subtorus', not
  lower (0.797 against 0.745): they are Gram-locked. Check the real share before naming a mechanism.
- Round 73: route_map.md §6 proposed "the Euler product makes the phase-field spectrum largest" as T1's mechanism before
  checking that the phase-field picture tracks the energy; it does not (correlation ≤ 0.28), and the proxy itself has a
  negative n = 4 coefficient. A heuristic that has only been checked as an algebraic identity is not a mechanism; test it
  against the measured quantity before building on it.
- route_map.md's step-0 cell ("the transition is about 8% of the diameter, it fits") compared the transition alone with
  the diameter: it left out the core of the cut region and used a typical point instead of the closest point of the
  family to ζ. Also §15.1's head cutoff allowed M down to 0.1K, where at K ≤ 1500 the closest head distance
  (0.11–0.32√K) is shorter than the transition. Compare the closest distance with core plus transition, in the
  coordinates the cutoff actually uses.
- Round 73, rule 2: the defect-plus-block class put the block at [600, 660]; at K = 399 those n do not exist, so the
  "shrinking gap" compared two different cosets. A paired comparison across K needs a class that exists at both K.
- Round 73, D/O split: with relations ≤ 48 the O slope at K = 399 came out −0.66 ± 0.76, with ≤ 96 it is 0.81 ± 0.58;
  the small set was not stable. Quote the projection only once enlarging the relation set no longer moves it.
- Debye–Waller (Round 71 → 72, the note's correction): harmonic ratios 0.21 and 0.07 are not Gaussian (a Gaussian
  jitter with ratio 0.21 gives 0.016 for the third); the decay is closer to j^{−2.2…2.3}. The third ratio was still
  rising with K, and peak heights of a paired excess are not the structure factor at 2mθ′; the cost of the concession
  does not depend on the shape.

- Round 73, blueprint review (user's paste): (i) B11 item 3 said "F has a pair of complex zeros (two fewer real
  zeros)" as if proved; the proof only gives the row of zeros of s ↦ F_p(p^{−s}) on Re s = ½ + y_m. A statement that
  chains a proved step to a heuristic correspondence must keep the heuristic in a remark. (ii) "Lemma P" named two
  lemmas (B7's pair count, proved; B10's error set, open), n₀ meant both the zero count and the head size, and B9's
  weight formula wrote w for w_cut. Check every new symbol against the whole document. (iii) (M) was quoted with a
  relative error, 𝓕 = (T/2π)(x^{−2}log²T + log x)(1 + o(1)), stronger than Montgomery's theorem (absolute o(1) in F);
  every use survived, but a standard input must be quoted in its original form. (iv) Novelty of B7 was claimed after
  reading one paper; say "checked against X" until a search across the literature is done.

- Round 73, amplified-twist design: I quoted S/R = 0.01 for p = 5 without its error (± 0.37) and wrote a mechanism for it
  ("the twisted coefficients meet the broken relations only through heavy terms"), then used it as evidence that the
  step-2 term depends on the twist. The number was noise. Quote a ratio with its bootstrap error before reading anything
  into it, and do not explain a number that is not yet different from its neighbours.

- Round 73, the H statistic of §32.26 (pre-registered): "window maximum minus the mean over the rest of the stretch"
  reads a smooth trend as a peak; it called a monotone rise across the stretch a second harmonic at 8.1σ. A bump test
  must fit the baseline (at least a line) and use the expected width; check the profile before believing a pre-registered
  verdict that rests on a single summary number.
- Round 73 (user caught it): "a block with d₁ > −5.55 keeps its second harmonic in the conceded band at every K" (§32.28)
  held only for a fixed d₁; the measured d₁ of the same block moves with K (blk:600: −5.50 at K = 1500, −6.45 at
  K = 10⁴), apparently because the bump sits on the flank of a trough at d ≈ −θ′ + 0.4 that every perturbation shares.
  A K-independence claim must be checked on the measured positions at two K, not derived from a formula that
  assumes it; a peak next to a large structure is not located by its argmax.
- Round 73: the C-sum values before §32.32 used zero sets from the old candidate finder, which misses complex zeros
  in clusters (a near-triple found as one real zero); the C-sum weights each zero by 1/F′, so one missing member
  moved C_tail by up to 0.6 of its sd, far more than it moved the energies. Before a gradient quantity is used,
  check the zero set's completeness by the argument principle on the band it uses.
- Round 73, follow-up: the d₁ positions read off argmaxes next to the trough were pulled by it (blk:600 −5.50 at
  K = 1500), and run B's H′ read blk:3000's second harmonic at d₂ = 4.52 from such a d₁; where the bump is clear
  (three estimators within 0.2) d₁ = −log n₁ − 0.07 at both K, and at the law's d₂ = 2.27 blk:3000 is 7 standard
  errors below the subtorus. A position next to a large structure needs several estimators that agree, not one argmax.
- Round 73: C-sums of different functionals are each divided by their own within part; compare them in one unit
  (here PE's) before adding or subtracting them.
- Round 73: the block scans' list n₁ = 150 … 4800 had no block with n₁ ≤ √K at K = 1500 and 10⁴, the only blocks
  that show an excess in the stretch; "no block above the subtorus" at those K said nothing about them. A list of
  probes for a family should scale with K where the family's structure does (here √K).
- Round 73 (candidate, to be confirmed): at K = 10⁵ blk:300 is above the subtorus at its j = 2 position (d = 11.25–11.48,
  +0.004 to +0.0055, z 5–20 on 5 configurations, where the se is itself poor; the block straddles √K). A second
  strict-T7 violation besides the j = 3 excesses if the scan's 30 configurations and the max-t rule confirm it. Confirmed
  (§32.33 end): +0.0040 ± 0.0003 at d = 11.35, z 12.2 against the max-t point 3.91, 30 of 30 positive.
- Round 73: a growth exponent read off one wide/narrow pair (E ∝ N^0.76 at K = 10⁴, called unfavourable to the
  bounded form) moved the number of members and the log-width together; at fixed ε the series blk:50, 70, 90 shows no
  growth with the number. Read a scaling from a series that moves one variable (user's point).
- Round 73: from the interaction curves I wrote that two sets couple "where their mixed products fall" because the
  humps sat on the bands of A²B′ and AB′²; a parity check shows that products even in one set give no interaction
  if each product counts by its own sign, so the coincidence named no mechanism. Check the algebra of a proposed
  mechanism against the data before writing it down.
- Round 73: I read the C-sum's slope against stretch length as exact atoms throughout. The program's C-sum is that of
  the complex amplitudes c_n A_n, so it counts the modulus derivative of each a_n together with the phase derivative;
  in the head the slope is almost all modulus (on M, where exact atoms vanish by symmetry, 3.37 against a phase-only
  0.02 per 10⁴ pieces). Check what a measured quantity contains before naming its parts.
- Round 73: I wrote in Lemma 2.0*'s remark (vii) that T7′ carries no load because the twists lie outside the volume
  set. Through the tilt they enter (A*): subtracting the coset mean leaves Ψ's mean the same on every coset while its
  gradient grows with the coset's energy, and the tilt prefers the high-energy cosets. Follow every input of a
  lemma through the tilted measure, not only through the volume step.
- Round 73 (user caught it): Lemma 2.0** remark (i) sized the term (R/P)∇P with the untilted E(R/P)² ≈ 1.2/K; Herbst
  needs (A**) under tilts whose mean is of order 6bV, where R/P is in the hundreds and the term is 2Ψ₂²|∇log P|²,
  quadratic in Ψ₂; with |∇log P|² ≈ 0.08 measured it is 10⁴–10⁵ times too large (test RT). Size every term of a
  self-bounding inequality where the tilt puts its mass, not at the untilted mean.
- Round 73, test F's rule: F1 fitted shapes to r_F of hm:n₁, the sum of the independent tail above n₁ (single
  coordinates) and the fiber head; the tail's share (0.61 → 0.08, known from test B) makes a hump that says nothing
  about M's K-trend, and my prediction "flat or log log" missed it. The control's expected toy ratio "near 1"
  ignored that at a zero only the part of a direction orthogonal to the slope ln(K/n) survives (θ₀ keeps 1/4,
  measured 0.233). Split a measured quantity into the parts that answer the question before fitting its shape,
  and work out what the zero constraint does to each direction of a control before writing its expected value.
- Round 73: when M1-C was set up I said the Chebyshev threshold with (template count)^{1/4} stays far below full
  alignment for θ > ½ with the needles alone. That was the asymptotic exponent K^{1/4−θ/2}; at θ = 0.7 and
  K = 10⁶–10⁸ the ratio is 1.8–2.2 (w = 1) and 29–89 (w = ln(K/p)/p). Evaluate an asymptotic margin at the K in
  question before leaning on it.
- Round 73, rule M1-L: the decision asked for α's interval at both K, and at K = 399 the reference spread (0.04)
  left α undetermined, so the rule's literal verdict ("no conductor cutoff") came from noise. A rule that fits at
  several K should say what happens when one K cannot determine the fit.
- Round 73, M1-S: I read the null cells at θ ≤ 0.55 as "no excess" and the step from 0.6 to 0.55 as a steep drop,
  the edge of R's support. An exponential in the misaligned mean square fits all significant cells and predicts
  values under the noise floor there (0.016 and 0.006 at 4000, measured 0.006 ± 0.006 and 0.008 ± 0.006). Before
  reading a null cell as zero, fit the trend of the significant cells and see what it predicts at the null ones.
- Round 73: I wrote that NA_B is stronger than Goldston–Suriajaya's (29). That holds only away from the Bragg bands:
  NA_B concedes them and (29) does not, so neither contains the other. State the comparison with its range.
- Round 73, M1-H: I registered decision 2 on heights reached by gradient ascent. The tilt cares about volume times
  e^{λΨ}; the needle was dangerous because a few small primes aligned coarsely already carry its excess. Ascents
  find high points near every start (0.2–0.5 rad away), so a height test cannot separate a new structure from the
  ordinary fluctuation that self-bounding prices. A test of "is there a dangerous structure" has to measure the
  volume (partial alignment, noise) of what it finds, with a control start that has nothing aligned.
- Round 73, M1-H reading (corrected by the user, 12-13): I said height cannot matter, only volume. Lemma 2.0's
  conclusion is pointwise: every point outside the cut that satisfies (C) has Φ ≤ C n_z, derived from concentration
  through the volume of the (C)-ball. A high point with (C) is exactly what it bounds, so the maximum over (C)-points
  against K is a fair test. Before dismissing a height measurement, check what the lemma concludes pointwise.
- Round 73, M1-V: none of the earlier climbs or needle studies looked at where the energy sat (real zeros or
  complex pairs). The energy gives a complex pair up to 4.55 times the weight of two real zeros, and climbs exploit
  it. When a functional of the zeros is maximized, report its split by real and complex zeros.
- Round 51 (found in Round 73, rs_maier.md end, m1_prime.md §19): to make step 4 a contour integral, the flat
  W~ of Round 39 (e^{iL Re ρ} φ(Im ρ)) was replaced by Σ e^{iLρ} w(L Im ρ), recorded as "close to the real-zero
  energy". The round's own table had +53% and +66% for multiplicative phases at α = 1; only α = 2, 3 were close.
  On the torus the analytic weight multiplies off-line zeros by e^{L|Im ρ|}; a random point has 24% of its zeros off
  the line, and climbs move pairs to the weight's peak. When an extension is chosen to make one step exact, check
  it at the points the other steps must control, at every probe used, not only at ζ and not only on average.
- Screen, 2026-12-14: (a) the OLS standard error of a slope fitted over k (Hardy-Littlewood amplitude) treats the k as independent;
  E(k) is correlated across k and the error was 11-16 times too small. Use a block jackknife over n for any fit over k.
  (b) The positivity bound was quoted as log T at T ≈ 10³; the exact bound F(0) is about log(T/2 pi e), 35% lower. Quote F(0)
  computed from the zeros, not the leading term. (c) A blind spot ("no world with real arithmetic, the right zero count and
  resonance") was declared without checking §2, which had the Round 32 world. Check §2 before declaring a gap.
  (d) The precision table first used delta = |s_B - s_R|/2 and a two-sided known bound. Excluding a barrier needs a one-sided
  bound, and a trivial one-sided bound (D >= -1 from Lambda >= 0) can beat a two-sided theorem; report the one-sided requirement.
  (e) A barrier world gives a lower bound on what a set of properties cannot prove, never an upper bound on what they can prove.

## 6. Where things are

| topic | files |
|---|---|
| the screen: real, GUE and barrier worlds (B1-B3 integer, BR/BRD real primes x barrier density, BD DPP, BN nudged real zeros) with precision; precision requirement table (2026-12-14) | screen/screen.md, screen/worlds.py, screen/screen.py, screen/screen_fig.py, screen/window_stat.py, screen/precision_table.py, screen/bn_check.py, screen/margin_check.py, screen/octave_table.py (fig_octaves.png), screen/meso_test.py, screen/meso_test2.py, screen/screen_<N>_out.txt (N = 3e+06, 1e+07, 3e+07), screen/window_out.txt, screen/precision_table_out.txt, screen/fig_screen_1e+07.png, screen/fig_precision.png, rs_maier.md "筛子", "筛子第三版" |
| BN family theorem (structure proved, dichotomy conditional) and local-energy spec check (2026-12-14) | bn_theorem.md, screen/bn_harmonic.py, screen/bn_harmonic_<N>.json, screen/energy_spec.py, screen/energy_spec_<N>.json, rs_maier.md "规格改写：按局部能量", "BN 族定理的数值前置", "BN 族写成定理" |
| inverse theorem steps 1-2: mean-square identity, flipped BN, Lambda = mu * log blocks (2026-12-14) | screen/inverse_decomp.py, screen/inverse_decomp_1e7.json, screen/inverse_decomp_1e7.npz, screen/inverse_decomp_1e7_log.txt, screen/inverse_decomp_1e7_log_sharp.txt, rs_maier.md "反向定理第 1–3 步" |
| Chebyshev-Voronoi dilation system: dilated prime fields, divisor field, Landau cross terms, barrier defects (2026-12-14) | screen/dilation_system.py, screen/dilation_v2.py, screen/dilation_system_1e+07.json, screen/dilation_v2_1e+07.json, screen/dilation_system_1e7_log.txt, rs_maier.md "Chebyshev–Voronoi 伸缩系统" |
| tower regions stacked and joined, shape of the top (TS, TC, TC′; 2026-12-14) | tower_stack.py, tower_stack_fig.py, tower_concat.py, tower_concat2.py, tower_stack_out.txt, tower_concat_out.txt, tower_concat2_out.txt, tower_stack.npz, tower_concat.npz, tower_concat2.npz, tower_stack.png, tower_stack_top.png, tower_concat.png, tower_wave.py, tower_wave_out.txt, rs_maier.md "塔区叠加 TS", "塔区连接 TC", "TC′", "随机波模型 RW" |
| H problem: prime-side variance split, k-cancellation, zero-side figures, quantum-chaos reading (2026-12-14) | hgap/prime_variance.py, hgap/zero_identity.py, hgap/tail_recheck.py, hgap/make_figs.py, hgap/fig_*.png, rs_maier.md "素数侧", "量子混沌与 H 的补回", "分叉会话结论汇总的核对" |
| the RH-only line restarted; OpenAI's tensor method checked (Round 74) | rh_only.md, openai_tensor_route.md |
| M1-W paused: new energy E_δ and its gradient check (Round 74) | m1_prime.md §20, rs_maier.md end, rs_newE.py, rs_newE_check.py, rs_newE_check.txt |
| M1-W at 399: W2–W4 results and post hoc large-prime distances (Round 74) | m1_prime.md §22, rs_maier.md end, rs_m1w.py, rs_zcount.py, rs_m1w_an.py, rs_m1w_post.py, m1w_399_<t>_local.npz/.txt, m1w_399_local_an.txt, m1w_399_<t>_post.txt |
| W3′: U* on zeta's windows; ρ at one chain probe with a revised search (Round 74) | m1_prime.md §23, rs_maier.md end, rs_ustar.py, rs_ustar_an.py, ustar_<K0>_<i0>.npz/.txt, ustar_an.txt, rs_w3p.py (old search), rs_w3p2.py, rs_w3p_an.py, rs_w3p2_an.py, rs_w3p2_plot.py, w3p_399_*, w3p2_*, w3p2_an.txt, w3p2_convergence.png, w3p_jobs.txt |
| charge-2 piece statistic and charge-2 climb in M; template chirp (C2, C2-chirp; Round 75, 2026-12-15) | rs_c2climb.py, rs_c2chirp.py, rs_c2fd.py, c2_399_4.npz/.txt, c2_399_12.npz/.txt, c2chirp_399_4.npz/.txt, c2chirp_399_12.npz/.txt, c2fd_399_4.txt, c2fd_399_12.txt, rs_maier.md "C2" |
| R′ proof plan: interface (R′-a) → (b1)/(b2), Lemma A (level sets), Poisson identity, gaps (Round 74) | r_prime.md, rs_crystal_S.py, rs_repair.py, rs_ustar3.py, rs_ustar_tail_an.py, rs_w3p4.py, rs_w3p4_an.py, rs_w3p_fam2.py, rs_cD2_an.py |
| run C verdict from the server's summary, the K = 10⁷ S(13) trigger, the local wall of Lemma 2.0* (Round 73) | rs_maier.md §32.33 end, rs_runC_summary.py, runC_1e5_summary.npz, runC_T_a/b.npz, rs_kappa.py, rs_l2models.py, s13_1e7_*.npz (server), rs_localwall_an.py, blockscan_1e4_wall.npz/txt, blockscan_1e5_wall.npz/txt, rs_bigk_blockscan.py (wtw classes), rs_cosetvar_an.py, rs_hmcsum.py, rs_hmcsum_an.py, rs_cosetvar_test.py, rs_s13_an.py, rs_atomcheck.py, rs_phasecheck_an.py, hmcsum_1e4_*.npz, blockscan_1e4_var_*.npz, server2/dl/hmcsum_1e5_s*.npz, server2/dl/blockscan_1e5_var_s*.npz, server2/sha_1e5.txt, rs_cosetcsum_an.py, hmcsum_1e4_cls_*.npz, rs_n1scan_an.py, hmcsum_1e4_n1_*.npz, rs_reach_an.py, rs_reach_an_1e4.txt, blockscan_1e4_reach_768*.npz, rs_b1map_an.py, rs_b1map_an_B.txt, hmcsum_b1_81*.npz, rs_zsplit.py, rs_zsplit_an.py, rs_zsplit_an.txt, zsplit_*_85*.npz, rs_ratiotilt_an.py, rs_ratiotilt_an.txt, rs_hmcsum_an_H6.txt, server2/dl/hmcsum_1e6_s83*.npz, server2/sha_1e6.txt, rs_fibscan.py, rs_hmcsum_dirs.py, rs_fibscan_an.py, rs_fibscan_an.txt, rs_fibscan_post.py, rs_fibscan_post.txt, fibscan_1e4_852*.npz/txt, rs_fib_volume.py, rs_fibcore.py, rs_fibK.py, rs_fibK_check.py, rs_fibK_check.txt, rs_fibK_an.py, rs_fibK_tilt.py, fibK_*.npz/txt, rs_cluster_an.py, rs_cluster_an.txt, rs_fibK_an.txt, rs_fibK_an_3e4.txt, rs_fibK_an_1e5i.txt, rs_fibK_tilt_an.txt, rs_fibK_M.py, rs_fibK_M.txt, rs_fibK_M_1e5i.txt, rs_fibK_tiltreg.py, rs_fibK_tiltreg.txt, rs_fibK_tiltreg_1e5i.txt, rs_fibpc.py, rs_fibK_pc.py, rs_fibK_pcan.py, rs_fibK_pcan.txt, rs_fibK_pcan_3e4i.txt, rs_kr1.py, rs_kr1_an.py, rs_kr1_an.txt, rs_kr1_an_3e4i.txt, kr1_*.npz/txt, rs_kr2.py, rs_kr2_an.py, rs_kr2_an.txt, server2/dl/kr2_*.npz/txt, server2/sha_kr2.txt, rs_kr3.py, rs_kr3_an.py, rs_kr3_an.txt, rs_kr3_an_1e5.txt, server2/dl/kr3_*.npz/txt, server2/dl/kr3check.txt, server2/dl/kr3t_1e6.npz/txt, server2/sha_kr3.txt, server2/sha_kr3b.txt, rs_kr3_an_800.txt, rs_kr3_tail_800.txt, m1_prime.md, rs_m1partial.py, rs_m1partial_an.py, rs_m1partial_an.txt, m1p_*.npz/txt, rs_m1dist.py, rs_m1dist.txt, rs_m1hole.py, rs_m1align.py, rs_m1hole_an.py, rs_m1riesz.py, rs_m1riesz_1000.txt, rs_m1riesz_10000.txt, rs_m1chi.py, rs_m1chi_an.py, rs_m1chi_an.txt, m1chi_399.npz/txt, m1chi_1500_{a,b,c}.npz/txt, rs_m1hole_an.txt, server2/dl/m1h_*.npz/txt, server2/dl/m1align_*.npz/txt, server2/sha_m1c.txt, server2/dl/kr3thr_*.npz/txt, server2/sha_kr3thr.txt, rs_tiltcov.py, rs_tiltcov.txt, rs_m1mid.py, rs_m1mid_an.py, rs_m1mid_an.txt, rs_m1mid_an_399.txt, rs_m1mid_an_c8.txt, rs_m1mid_fit.py, rs_m1midmin.py, rs_m1dw.py, rs_m1t_dw.py, rs_m1t_dw.txt, rs_m1mid_an_1e4.txt, rs_m1mid_fit_1e4.txt, server2/dl/m1t_1e4_*.npz/txt, server2/dl/m1midmin_1e4_*.npz/txt, server2/sha_m1t.txt, rs_m1head.py, rs_m1head_an.py, rs_m1head_an_399.txt, rs_m1head_an_1500.txt, m1head_*.npz/txt, rs_m1headasc.py, m1headasc_*.npz/txt, m1headasc2b_399_*.npz/txt, rs_m1head2b_an.py, rs_m1head2b_an.txt, rs_m1peak.py, m1peak_399_*.npz/txt, rs_m1single.py, m1single_399.npz/txt, rs_m1v_an.py, rs_m1v_an_399.txt, rs_m1v_theory.py, rs_m1v_theory.txt, rs_m1v_check.py, rs_m1v_check.txt, m1midmin_*.npz/txt, m1mid_399_*.npz/txt, server2/dl/m1mid_*.npz/txt, server2/sha_m1s.txt, server2/sha_m1s_ext.txt, m1chi_neg*_*.npz/txt, m1chi_pos_*.npz/txt, m1chi_scan_*.npz/txt, m1chi_edge_4000.npz/txt, m1p_4000_refs.npz, rs_fibpc2.py, rs_fibpc2_check.py, fibpc2_check_1e5.txt, fibpc2_check_1e6.txt, rs_kr3_tail.py, rs_kr3_tail.txt, open_items.md, server2/dl/fibK*.npz/txt, server2/sha_fibK.txt, blockscan_1e5_all.npz, server2/dl/bs_1e5_c18–c29.npz, s13_1e7_*_server.txt |
| Lemma 2.0* (projected, truncated, head-weighted bridge), the width-test verdict (Round 73) | step2_lemma.md (Lemma 2.0*), rs_maier.md §32.33 end, rs_bridge_wall.py, rs_ctail_fit.py, ocsum_1e6_*.txt, rs_width_an.py, blockscan_1e4_width.npz/txt, blockscan_1e5_width.npz/txt, blockscan_1e6_width.npz/txt |
| user's predictor: parity and angle checks, pair-model fits of the interaction curves (Round 73) | rs_maier.md §32.33 end, rs_pair_parity_check.py, rs_pair_model.py, rs_pair_model2.py, rs_pair_model3.py, blockscan_1e4_inter.npz, blockscan_1e4_small.npz |
| K = 10⁴ small-block verdict, profiles, interaction test, equivalence test at K = 10⁴, the 3·10⁵ verdict (Round 73) | rs_maier.md §32.33 end, rs_k4_small.py, rs_k4_profiles.py, rs_count_law_boot.py, blockscan_1e4_small.npz/txt, rs_inter_an.py, blockscan_1e4_inter.npz/txt, rs_bigk_blockscan.py (rng classes), rs_bigk_test.py, bigk_test_10000_p0/p1.txt, rs_ctail_stop.py, ocsum_1e6_3e5*.txt, rs_ctail_fit.py |
| PE split, T7 at K = 10⁶ (max-t over three K), S(13) verdict (Round 73) | rs_maier.md §32.33 end, rs_pe_split.py, rs_pe_split_an.py, pe_split_1500_mt.npz/txt, rs_blockscan_fit.py, blockscan_fit_3K.txt, blockscan_1e6s.npz/txt, blockscan_1e5.npz (partial) |
| S(13) at K = 10⁶ on sampled pieces, p exponents at the peak and in the chain stretch (Round 73) | rs_maier.md §32.33 end, rs_bigk_s13.py, rs_s13_stop.py, s13_1e6_*.npz/txt, rs_mt_exponent.py, mt_exponent_1500.txt |
| model comparison S = −κB against S = const, the p = 2, 3, 5, 7 peak test, run C queue (Round 73) | rs_maier.md §32.33 end, rs_l2models.py, l2models_10000.txt, rs_mt_peak.py, mt_peak_1500.txt, blockscan_1500_mt.npz/txt, logderiv_power_1500_mt.npz, rs_bigk_blockscan.py (RS_MT), rs_ctail_fit.py |
| whole-window run and stopping scripts, κ, the k = 0 power profile, Run C setup (Round 73) | rs_maier.md §32.33 end, rs_win_stop.py, rs_ctail_stop.py, ocsum_1e6_win_*.txt, ocsum_1e6_3e5_s*.txt, rs_kappa.py, kappa.txt, rs_logderiv_power.py, logderiv_power_1500/10000.npz/txt, rs_bigk_u.py (RS_QS) |
| K = 10⁷ C-sums, the chunked whole-window C-sum and its proposed rule, u and P2 at K = 10⁵ (Round 73) | rs_maier.md §32.33 end, rs_bigk_grad.py (run_stretch_chunked, _qamps_add), rs_bigk_speed.py (RS_CHUNK), rs_chunk_check.py, chunk_check.txt, ocsum_1e7_1e5.txt, ocsum_1e7_3e5.txt, rs_p2halves.py, p2halves.txt, p2pred_1e5.txt, u_1e5.npz/txt |
| old-finder audit, J₀ one-point check, L2 shape with four Q, blueprint review, website tree, literature (Round 73) | rs_maier.md §32.21–32.23, blueprint.md §4, lit_check.md, L2_monotone.md, rs_audit.py, rs_j0.py, rs_l2mono.py, split_1500_{a,unc,mt,blk2}_fast.npz, ltemplate2_1500_fast.npz, split_1500_bigblk.npz, split_10000_eqb_{a,b,c,d}.npz, l2mono_10000.txt, j0_1500_q13*.txt |
| J₀ two-point and complex densities, amplified twist at K = 10⁴, background split and second harmonics (Round 73) | rs_maier.md §32.24–32.28, step1_J0.md §11, L2_monotone.md §7–8, b_half_tools.md §7, rs_j0pair.py, rs_j0cplx.py, rs_l2amp.py, rs_split_pieces.py, rs_bgsplit.py, k4_classes_amp.txt, k15_classes_bg.txt, k4_classes_bgk.txt, split_10000_amp_{a,b,c,d}.npz/txt, l2amp_10000.txt, split_1500_bg_{a,b,c,d}.npz/txt, bgsplit_1500.txt, j0pair_399*.txt, j0cplx_399*.txt; run B split_10000_bgk_{a,b,c,d}.npz/txt |
| K = 10⁸ plan, piece-sampling checks at K = 1500 (Round 73) | bigK_plan.md, rs_maier.md §32.29, rs_piecevar.py, rs_piecestrat.py, piecevar_1500.txt, piecestrat_1500.txt |
| run B results, first harmonics and the trough at d ≈ −θ′, B3 follow-up P1/P2 (Round 73) | rs_maier.md §32.30–32.31, bgsplit_10000.txt, rs_harm1.py, rs_trough.py (uses rs_bigk.py with line candidates), rs_b3coh.py, b3coh_10000.txt |
| new program at large K: completed zero sets and their effect, speed at K = 10⁴, 10⁶, 10⁷ and the cost model, P2 made quantitative (Round 73) | rs_maier.md §32.31 end, §32.32, bigK_plan.md §6, rs_bigk.py, rs_bigk_grad.py, rs_complete_check.py, rs_complete_check2.py, rs_csum_complete.py, rs_bigk_speed.py, rs_nufft_bench.py, rs_bigk_cost.py, rs_p2pred.py, complete_check2.txt, csum_complete_1500.txt, csum_complete_10000.txt, speed_*.txt, nufft_bench.txt, bigk_cost.txt, p2pred.txt |
| O's C-sum, the threshold 1.8, block scans at K = 1500 and 10⁴, the d₁ law and the second harmonics, new classes and backgrounds, u (Round 73) | rs_maier.md §32.33, route_map.md (T7), rs_bigk_grad.py (csum, csum_v1), rs_bigk.py (class_turns, gen_class, pieces_background), rs_bigk_ocheck.py, ocheck.txt, rs_bigk_blockscan.py, blockscan_1500/10000.npz/txt, rs_blockscan_fit.py, blockscan_fit*.txt, rs_blockscan_checks.py, blockscan_checks.txt, rs_harm2_law.py, harm2_law.txt, rs_ctail_sum.py, rs_ctail_mixed.py, ocsum_*.txt, rs_bigk_u.py, u_10000.npz/txt, u_1e5.npz/txt |
| summary for the user (Chinese) | SUMMARY.md |
| round-by-round log | NOTES.md |
| barrier theorem | barrier_theorem.md, full_lattice_check.py, model_world.py, discrete_world.py |
| identities, soft edge, layers | edge_layers.md, layers.py, lean/EdgeIdentity.lean |
| conditional theorem (NA, NA′) | conditional_theorem.md, na_check.py |
| transfer inequality T, Theorem AA (almost all N, log density) | almost_all.md, align_sum.py |
| local-to-global lemma | rs_local_global.md |
| closed routes | spread_world.md, converse.md, fe_route.md, alpoge_route.md, real_function.md, reweighted_world.py, j_spike.py |
| RS class conjecture | rs_rigidity.md, rs_lemma.md, rs_chain.md, rs_stability.md, rs_tail.md, rs_local.md, rs_weak.md and the rs_*.py scripts |
| Maier test, self-bounding route, resonant needle, Conjecture R, Gram harmonics | rs_maier.md, rs_maier.py, rs_selfbound.py, rs_selfbound2.py, rs_resonant.py, rs_resonant2.py, rs_gram.py |
| real zeros at 10¹²–10²⁸ (Hiary's data, first 2 MB per file) | rs_hiary.py, hiary_zeros/ |
| template overlap, template types, walking out from the needle | rs_rtest.py, rs_templates.py, rs_walkout.py |
| needle theorem (dichotomy, Lemma P_N open) | needle_theorem.md, rs_needle_check.py |
| bridge to the zeros, cutoff energy, its self-bounding ratio (step 4) | rs_maier.md §10–13, rs_bridge.py, rs_complexzeros.py, rs_selfbound3.py |
| step 2 as five lemmas (draft) | step2_lemma.md |
| count of zeros from the expected log-modulus, fourth-order count response (Round 67) | rs_maier.md §25, step2_lemma.md (Lemma 2.3), rs_plcount.py, rs_kcount.py |
| kernel sums over K, limit K → ∞, exact head with Gaussian tail, failure of Lemma 2.3 for large K (Round 68) | rs_maier.md §26, step2_lemma.md, rs_ksum.py, rs_klimit.py, rs_ksup.py, rs_headexact.py, rs_kfirst.py, rs_wpern.py, rs_wn0.py, ksum_a.txt, klimit.txt, headexact_*.txt |
| defects at small n over a multiplicative rest, Bragg windows (Round 69) | rs_maier.md §27, step2_lemma.md (Lemma 2.3), rs_defect.py, rs_defect_merge.py, rs_defect_table.py, rs_dsmall.py, rs_headexact.py (defects), defect_126_*.npz, defectK_*.npz, defectC_126_*.npz, hexdef_126_*.txt |
| where the chain needs NA_loc, compact kernel, conceded harmonics, coset climb (Round 70) | rs_maier.md §28, step2_lemma.md (Lemma 2.3), rs_cosetclimb.py, rs_cosetdir.py, cclimb_126_*.npz, cdir_126_*.npz |
| structured twists, first-order coefficient table, harmonic heights, C-sum at the chain's probes (Round 71) | rs_maier.md §29, step2_lemma.md (Lemma 2.3), rs_defect.py (tw variant, probe grid), rs_kavg.py, rs_ktable.py, rs_harm_table.py, rs_pern2.py, rs_pern2_merge.py, rs_headexact.py (twp), twist_126_*.npz/txt, ktable_126.txt, ktable_399_1000.txt, harm_69/126/199/399.npz/txt, pern2_399_*.npz/txt, pern2_399_merged.txt |
| NA outside the Bragg band (Theorem B), count cap, split PE = D + O, tail defects, Monte Carlo coefficients, head size, Gram phase split (Round 72) | conditional_theorem.md §11, rs_local_global.md §5, step2_lemma.md (Round 72 paragraph), rs_maier.md §30, rs_split.py (classes mult, indep, hm:M, gt:M), rs_split_big.py (K ≈ 1500: sparse pieces, model function from the primes, defect variants), rs_split_coef.py, rs_split_pair.py, rs_mscan.py, rs_tail_table.py, rs_headsplit.py, rs_defect.py (grid lo:hi:step), split_126_*.npz, split_399_*.npz, split_1500_*.npz, split_126_coef.txt, split_399_coef.txt, split_126_mscan.txt, split_1500_mscan.txt, split_1500_d_pair.txt, tail_126/399.npz/txt, tail_399_table.txt, headsplit_399.npz/txt, split_399_mscan.txt, split_1500_t1.npz/txt, tail_growth.txt, split_1500_blk.npz/txt, split_1500_blk_pair.txt, rs_primecsum.py, primecsum_126/399.npz/txt |
| route map and the T^K archive (Round 73) | route_map.md, fallback_TK.md |
| decision rules 1, 2, 4: L-templates, needle range, uncovered families, Round 68 split into D and O, Bochner test, candidate tools, Conjecture D (Round 73) | rs_maier.md §32, route_map.md §1, §4, §6, §7, rs_ltemplate.py, rs_ltemplate2.py, rs_ltsum.py, rs_split_big.py (classes add, chirp, dd, dblk), rs_gapgrowth.py, rs_tailcoef.py, rs_bochner.py, ltemplate_399/1500.npz/txt, ltemplate2_126/399/1500.npz/txt, split_399_unc.npz/txt, split_1500_unc.npz/txt, split_399_blk2.npz/txt, split_1500_blk2.npz/txt; step-0 geometry (§32.9): rs_needledist.py, rs_needlejit.py, needle_smallc_399.npz/txt, needlejit_399.npz/txt, needledist_1500.txt; Bochner second round (§32.10): rs_tailcoef.py (head projection), rs_quadmode.py, rs_bochner6.py, rs_phasefield.py, rs_phasefield_check.py, quadmode_126_pilot.npz, phasefield_126.npz, split_126_c/d/e.npz; third round (§32.11–32.12): rs_numbaF.py, rs_zerotest.py, rs_zerolocate.py, rs_firstorder_coset.py, rs_split_big.py (class pow), split_399_pow.npz/txt, split_1500_pow.npz/txt, zerotest_399.txt, firstorder_coset_big.txt; T7 (§32.13): rs_split_big.py (class mt), rs_multdist.py, rs_firstorder_coset.py (pt and general twists), split_399_mt.npz/txt, split_1500_mt.npz/txt, rs_reldist.py (§32.14), split_399_lfscan_a/b.npz/txt (§32.15), rs_lfdesc.py, rs_split_big.py (RS_BASE), split_399_semi23_a/b, split_399_gauss23_a/b (§32.16), rs_x5table.py, split_1500_x5_*.npz/txt (§32.17), rs_kqtable.py, rs_roughlaw.py, rs_split_big.py (RS_SEL, RS_XI), split_399_kq_full/e13/g13, split_799_kq_full/e13/g13, split_1500_kq_full/e13/fullb/e13b/g13 .npz/txt (§32.18); rs_fastfinder.py, rs_fasttest.py, fasttest_399/1500/10000_p*.txt, rs_split_big.py (RS_FINDER, classes eq:Q, rt:s:seed), rs_eqtable.py, rs_kdecide.py, split_1500_eq_a.npz/txt, split_1500_eq_a2.npz/txt, rs_toy4.py, split_40_toy.npz/txt (§32.19); split_10000_eq_a/b/c/d.npz/txt, k4_classes.txt, kdecide_10000_48/64.txt, eqtable_10000_48/64.txt (§32.20); blueprint.md, fallback_TK.md (rewritten), step1_J0.md, steps34_interface.md, b_half_tools.md |
| the subtorus route: modulation formula, turning small primes, prime gradient (Round 73) | rs_maier.md §31, rs_fmtest.py, rs_fmtable.py, rs_primegrad.py (kernel option), rs_fastF.py, fmtest_399/1500.npz/txt, fmtest_*_table.txt, primegrad_126/399/799/1500.npz/txt, primegradk_126/399/799.npz/txt |
| DFT of one relation, bands, count against energy over α (Round 66) | rs_maier.md §24, rs_r4dft.py, rs_band.py, rs_band_merge.py, rs_multcompare.py (alphas), multcompare_126_alphas.txt |
| single-relation response R₄ (amplified modes), K = 399 Gram-phase sweep (Round 65) | rs_maier.md §23, rs_r4.py, r4_199_*.{txt,npz}, headscan_399_*.* |
| worst head (φ₁ sweep, climbs), cut at α = 1.25 and 2 (Round 64) | rs_maier.md §22, rs_headclimb.py, headscan_199_*, headclimb_199_*, multhead_199_a125_2.* |
| fixed heads, split of the C-sum by n, cut against piece length (Round 63) | rs_maier.md §21, rs_headfix.py, rs_headfix_merge.py, rs_pern.py, rs_pern_merge.py, rs_multhead.py (c, seed, npz), rs_multhead_merge.py, headfix_*.npz, pern_399_*.npz, multhead_199_c16_*.npz, multhead_199_c24_*.npz |
| exact against approximate relations (cosets), growth with K, multiplicative class (Round 62) | rs_maier.md §20, rs_coset.py, rs_csumprofile.py (class option), coset_399.txt, csumprofile_199/299/599.txt, csumprofile_199/299/399/599_mult.txt |
| zero finder regression and fixes, K = 399 signal replicated (Round 61) | rs_maier.md §19, rs_piecestate.py (two-level scan, root_tol, active-set Newton), rs_scancheck.py, rs_newtoncheck.py, rs_csumprofile.py, scancheck.txt, newtoncheck.txt, csumprofile_399.txt, csumprofile_399_c22.txt |
| carriers of the subtorus offset: perturbation decay, multiplicative head, phase drift, K = 399 tests (Round 60) | rs_maier.md §18, rs_multperturb.py, rs_multhead.py, rs_phasevel.py, multperturb_69/126/199/399.txt, multhead_69/126/199.txt, phasevel.txt |
| multiplicative subtorus, ζ's own windows, gradient in the prime coordinates (Round 59) | rs_maier.md §17, rs_multcompare.py, rs_zetawin.py, rs_multgrad.py, multcompare.txt, resmode300.txt, zetawin.txt, multgrad.txt |
| unit modulus against Gaussian coefficients, multiplicative modes (Round 58) | rs_maier.md §16, rs_ycorr2.py, rs_resmode.py, ycorr2.txt, resmode.txt |
| partial needles, shape of the cutoff, correlations of the gradient field (Round 57) | rs_maier.md §15, rs_partialneedle.py, rs_ycorr.py, partial_needle.txt, ycorr.txt, needle_flank_quad.txt |
| step 1 as statements; needle in the gradient, template cutoff, arithmetic form (Round 56) | step1_lemma.md, rs_maier.md §14, rs_piecestate.py, rs_weighted2.py, rs_needlegrad.py, rs_needleflank.py, gamma_scan.txt, needle_grad.txt, needle_flank.txt |
| weighted mean and tilts (step 1, Herbst's weight) | within_piece.md §3.5, rs_weighted.py, weighted_30200.txt, weighted_30200_nonint.txt, weighted_30200_diag.txt, weighted_30200_count.txt |
| within-piece inequality (step 1), close pairs | within_piece.md, rs_pairs.py, pairs_30200.txt, pairs_1e5.txt, pairs_30200_alpha.txt, pairs_30200.npz, pairs_30200_5.npz |
