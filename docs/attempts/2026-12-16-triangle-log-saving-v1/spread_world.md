> **镜野诗缇SiTsk.、小王123 · 研究手稿 v1**　[目录](../../attempts/2026-12-16-triangle-log-saving-v1.md) · [来源与 MIT 许可](../../attribution.d/2026-12-16-triangle-log-saving-v1.md)　文中结论及证明状态为原稿记录，未经本库认证。

# Round 24: does positivity protect the zeros above √N? (window_world.py, spread_world.py)

2026-12-09. Question raised by the review of goldbach-084: in the RH budget for S(N) the zero heights
T ∈ [√N, N] (α = log N/log T ∈ [1, 2]) carry 7/8 of the log³ and heights ≤ √N carry 1/8. The worlds of
Theorem B (barrier_theorem.md) resonate only at heights ≤ √N/log N, because they align all zeros at the
single point x = N/2 and positivity of the prime measure there allows only about √N aligned zeros. Is the
7/8 part protected by positivity (then a proof could use Λ ≥ 0 there), or only by that construction?

Answer (numerics plus heuristic scaling, not a theorem): it is not protected. With one alignment point the
heights are capped near N^{2/3}; with many alignment points they reach about N/(log N)². At N = 10⁷ there is
an RH world with positive prime measure and S(N) ≥ 16.4 N, half of it from zeros above √N; the best
one-point world found gives 9.8 N.

## 1. Which points a pair term looks at

From barrier_theorem.md (E): for zeros 1/2 + iγ, 1/2 + iγ' with γ, γ' > 0 and u = γ + γ',

    G(ρ, ρ') N^{ρ+ρ'} = N·√(2π)·u^{−3/2}·exp(i[γ log a* + γ' log(N − a*) − 3π/4])·(1 + O(1/γ)),   a* = Nγ/u.

So a pair term sees the two points a* and N − a*. Let the zeros of a group W near height s be aligned at a
point A (γ log A ≡ π/4 mod 2π for γ ∈ W), and those of a group W' near s' = s(N − A)/A at N − A (same
phase). For fixed γ ∈ W the phase is stationary in γ' at γ' = γ(N − A)/A, with second derivative
A/(u(N − A)); the sum over γ' ∈ W' is a Fresnel sum of width ≈ √(2u(N − A)/A) and phase +π/4, so the
total phase is 0 and the contribution is real and positive. Per unit height its size is
4π d d' √(A(N − A))/(uN) (d, d' the zero densities), which for A = N/2, W' = W is π d²/t, the single-point
rate of Theorem B. Nothing forces A = N/2: any pair of points (A, N − A) works if the two groups sit at
heights in the ratio A : (N − A).

## 2. One alignment point: the cap near N^{2/3}

Suppose all coherent pairs use A = N/2 (W' = W). Coherence inside a Fresnel zone (|γ − γ'| ≲ √T) needs
e^{i(θ+θ')} constant there, θ = γ log A, including θ' = θ; so θ ∈ {θ₀, θ₀ + π}, constant on each zone.
Write the phases at A as e^{iθ₀}ε_j with ε_j = ±1 constant on blocks of length ≳ √T. Near A, x = A e^y,

    Σ_j x^{iγ_j} = e^{iθ₀} Σ_j ε_j e^{iγ_j y}.

The Fejér mean of |Σ_j ε_j e^{iγ_j y}|² over |y| ≤ Y = 1/√T is Σ_{j,k} ε_j ε_k sinc²(Y(γ_j − γ_k)/2), and
pairs inside one block count +1, so it is ≍ n_T d_T √T (n_T zeros of density d_T in [T, 2T]). The real
part of e^{iθ₀}Σ turns through all phases within Δy ≈ 2π/T ≪ Y, so positivity (2x^{−1/2} Re Σ ≤ 1)
forces T^{3/4} d_T ≲ √N:

    T ≲ N^{2/3} (2π/log T)^{4/3}     (one point, sign windows).

With no sign changes the whole group adds up, n ≤ √(N/2)/2 and T ≲ √N/log N (Theorem B). This is a
heuristic argument (the Fejér step is exact; "real part reaches the modulus" is not proved).

Numbers (window_world.py; zeros at the Riemann–von Mangoldt density, GUE-like gaps, snapped to
(2π/L)(Z + 1/8 + ε_w/2), windows of length 4√t; S/N from the exact pair formula; "fails" means the prime
density turns negative next to x = N/2):

| N | world | zeros | top height | α_min | positivity from x ≥ | S/N |
|---|---|---|---|---|---|---|
| 10⁶ | one lattice | 318 | 566 | 2.07 | 5.2·10³ | 4.91 |
| 10⁶ | one lattice ×1.5 | 477 | 771 | 1.97 | fails | — |
| 10⁶ | random sign windows ×1.5 | 477 | 771 | 1.97 | 1.2·10⁴ | 5.50 |
| 10⁶ | alternating windows ×2 | 636 | 974 | 1.91 | 7.7·10³ | 4.93 |
| 10⁶ | alternating windows ×3 | 954 | 1362 | 1.82 | fails | — |
| 10⁷ | one lattice | 1006 | 1427 | 2.12 | 2.1·10⁴ | 8.59 |
| 10⁷ | random sign windows ×2 | 2012 | 2531 | 1.97 | 4.4·10⁴ | 9.68 |
| 10⁷ | alternating windows ×3 | 3018 | 3540 | 1.89 | 8.0·10⁴ | 9.76 |
| 10⁷ | alternating windows ×4 | 4024 | 4504 | 1.83 | fails | — |

From 10⁶ to 10⁷ the usable top height grows ×2.5 for one lattice (√N/log N predicts ×2.8) and ×3.6 for
sign windows (N^{2/3}/(log)^{4/3} predicts ×3.7).

## 3. Many alignment points: the spread world (spread_world.py)

Construction. Bands [T₁, 2T₁] with T₁ = T_top/2^k ≥ 40. In a band, a window W = [s, s + κ√s] of the lower
half goes with its image rW, r = 2T₁²/(s(s + κ√s)) (the map γ ↦ 2T₁²/γ, linearised on W); W is aligned at
A = N/(1 + r), rW at N − A, both with phase π/4 (zeros snapped to (2π/log A)(Z + 1/8)). The windows tile the
band except a central part with r < 1.1, which is left unaligned (12–17 % of the zeros). The alignment
points fill [0.34 N, 0.66 N].

Why the cap moves. Each window is a bump in y = log x of height n_W (its number of zeros) and main-lobe
width ≈ 4π/ℓ_W. For R = 2 a band has about 0.35√T₁/κ lower windows, whose alignment points spread over
y-range log(3/2.1) ≈ 0.36, so they cover it about 12/κ² times (0.8 for κ = 4); lower bands have smaller
bumps. Positivity next to the alignment points then needs only that the largest bump stays below a fixed
fraction η of √A/2 ≥ 0.29√N: n_top = d_T κ √T ≤ 0.29 η √N, i.e.

    T ≲ 0.084 η² N/(κ d_T)² ≍ N/(κ log N)²     (η ≈ 1/2 in the runs below),

so α_min → 1. Away from the alignment points the sum of all M zeros is at the random level √M, so the
density turns negative below x₀ ≈ C·M log M. There the world uses the uniform patch of Theorem B:
density 0 on [1, 2), 1 on [2, x₀), 1 − Σ_ρ x^{ρ−1} on [x₀, ∞). By barrier_theorem.md 4.3 this changes ζ
only by an entire factor e^H, so the zeros (all on the line) stay as they are.

Bookkeeping (barrier_theorem.md 4.7, needs 2x₀ ≤ N). With g₁ = −Σ_ρ x^{ρ−1}, R₁(Y) = ∫_1^Y g₁,
R₀(Y) = ∫_0^Y g₁:

    S = S₁₁ + 2S₀₁ + S₀₀,
    S₁₁ = N·(pair formula) − E,   E = 2∫_0^1 g₁(x) R₀(N − x) dx − R₀(1)²,
    S₀₁ = −∫_1^2 R₁(N − x) dx − R₁(x₀) R₁(N − x₀) − ∫_1^{x₀} R₁(x) g₁(N − x) dx   (parts, R₁(1) = 0),
    S₀₀ = (1 + R₁(x₀))².

The last integral is bounded by Cauchy–Schwarz, ‖R₁‖_{L²[1,x₀]}·‖g₁(N − ·)‖_{L²[1,x₀]}, both computed
from the zero sums; the other terms are evaluated directly. Positivity on [x₀, ∞) is checked by scanning
r(y) = 2e^{−y/2} Σ_j cos(γ_j y) (exact recurrence) up to y = 2 log(2M), beyond which r < 1 trivially;
grid 8 points per period of the top zero, rechecked with 32 near the alignment points and above x₀.

Numbers (R = 2, r_min = 1.1):

| N | top height | κ | zeros | α_min | positivity from x₀ | max r next to alignment points | patch + edges | S/N ≥ | from heights > √N |
|---|---|---|---|---|---|---|---|---|---|
| 10⁶ | 2500 | 3 | 1982 | 1.68 | 0.022 N | 0.77 | 0.030 N | 6.53 | 2.07 |
| 10⁶ | 2500 | 6 | 1982 | 1.68 | 0.019 N | 0.95 (0.996 just above x₀: borderline) | 0.032 N | 7.12 | 2.46 |
| 10⁶ | 4000 | 3 | 3488 | 1.58 | fails (bumps overlap, r = 1.07) | | | — | |
| 10⁷ | 10000 | 4 | 10187 | 1.67 | 0.016 N | 0.75 | 0.052 N | 14.61 | 7.29 |
| 10⁷ | 14000 | 3 | 15004 | 1.62 | 0.017 N | 0.90 | 0.078 N | 14.57 | 6.78 |
| 10⁷ | 14000 | 4 | 15004 | 1.62 | 0.017 N | 0.91 | 0.085 N | 16.44 | 8.12 |
| 10⁷ | 20000 | 4 | 22604 | 1.56 | fails (r = 1.24) | | | — | |

The pair sum reaches 68 % of (log(T/2π))³/(6π), the value if every zero up to T were aligned at one point;
the losses are the unaligned central parts and the window edges (Fresnel zones cut off). From 10⁶ to 10⁷
the usable top height grows ×4 at about the same bump size, which is what N/(κ log T)² predicts (κ 3 → 4).

## 4. What this says

- Positivity of the prime measure does not protect the zeros above √N. The N^{2/3} cap belongs to
  one-point constructions; with many alignment points the fake worlds use heights up to about
  N/(log N)², i.e. the shape of the whole RH budget, the 1/8 and the 7/8. At N = 10⁷: S ≥ 16.4 N, half of
  it from above √N, against at most 9.8 N for every one-point world tried.
- So whatever a proof needs beyond RH + positivity, it needs it at every α > 1, down to about
  α = 1 + 2 log log N/log N, which is where Montgomery's α ≤ 1 theorem stops. This matches NA'
  (conditional_theorem.md §9: α ∈ [1, (log x)^{1/3}]) and shows the range cannot be shortened by Λ ≥ 0.
  In the Montgomery–Goldston language: what is missing is an upper bound of the right order for the
  variance of primes in short intervals around one point, for all interval lengths (Selberg's bound
  improved by one log), which is open.
- The review's caveat ("the barrier world only realizes α ≥ 2") is withdrawn: fake worlds live in the
  7/8 part too.
- Not a theorem. A rigorous version (a Theorem B′) would need:
  (a) positivity for a sum of lattice windows with different spacings. With full-lattice windows (all
  lattice points occupied, density log A/2π) each window is a Dirichlet kernel, so the triangle
  inequality gives positivity above x₀ ≈ W² (W = number of windows ≍ √T) and next to the alignment
  points as long as n_top + L·W·log W ≲ √N;
  (b) the patch: Cauchy–Schwarz gives |ΔS| ≲ M²(log M)^{3/2}/√N, enough while M ≪ N^{3/4};
  (c) the stationary-phase lemma of barrier_theorem.md 4.9 for pairs of windows at (A, N − A).
  With these, heights up to N^{3/4−ε} (α ≥ 4/3) look provable with the same tools as Theorem B
  (Titchmarsh 4.2, 4.6, 4.8). Heights between N^{3/4} and N/(log N)² would need cancellation in the
  patch integral ∫ R₁(x) g₁(N − x) dx, which the numbers show but the triangle inequality cannot.
