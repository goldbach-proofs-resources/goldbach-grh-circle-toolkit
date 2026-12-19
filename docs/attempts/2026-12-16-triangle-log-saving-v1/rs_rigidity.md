> **镜野诗缇SiTsk.、小王123 · 研究手稿 v1**　[目录](../../attempts/2026-12-16-triangle-log-saving-v1.md) · [来源与 MIT 许可](../../attribution.d/2026-12-16-triangle-log-saving-v1.md)　文中结论及证明状态为原稿记录，未经本库认证。

# Round 33: Riemann–Siegel degrees of freedom limit zero alignment (rs_rigidity.py)

2026-12-09. Round 32 showed that a proof must use the exact structure of ζ (Dirichlet coefficients 1 and the
functional equation): the real primes with smoothly re-weighted weights already break the task. The one
place where that structure fixes the zeros locally is the Riemann–Siegel formula

    Z(τ) ≈ 2 Σ_{n ≤ √(τ/2π)} n^{−1/2} cos(θ(τ) − τ log n),

a sum of only K ≈ √(t/2π) terms near height t. The S-resonance needs the zeros of a Fresnel window (length
≈ 2√t, about √t log t/π zeros) lined up at one point x. Zeros outnumber the real parameters 2K by a factor
≈ 0.4 log(t/2π). Heuristic: the best alignment² is about (parameters)/(zeros); per Fresnel window that is
≈ 3/log t, and summed over height bands it gives exactly N log²N — the task. Round 18's objection
("band-limited functions can have lattice zeros", Kadets snap) does not apply: a band-limited function has
infinitely many degrees of freedom, a K-term sum has 2K.

## Test

Family Z_a(τ) = 2 Re(e^{iθ(τ)} Σ_{n≤K} a_n n^{−1/2−iτ}), a ∈ C^K free (a_n = 1 is ζ's Riemann–Siegel main
sum), K = ⌊√((t+ℓ)/2π)⌋ terms kept across the whole window (more freedom than Riemann–Siegel, so
conservative). Window [t, t + ℓ], ℓ = c√t; n₀ = ℓ log(t/2π)/2π expected zeros. Alignment at x = t^{2.3}
(a frequency unrelated to the functional equation):

    F(a) = |Σ_{zeros γ in window} e^{iγ log x}| / max(n_z, n₀)

(dividing by max(n_z, n₀) so that dropping or adding zeros does not help). F was maximised by Adam on the 2K
real parameters with exact zero derivatives dγ/da = −(∂Z/∂a)/(∂Z/∂τ) (checked against finite differences),
500 steps, one start at a = 1 and three random starts. Sanity check: for a = 1 the zeros match the true zeros
(median error 0.015; a close pair at 5010.81/5010.93 needs the Riemann–Siegel correction term C₀, which
restores the count 151).

## Results: max F² and the prediction 2K/n₀

| t | c = 1 | c = 2 | c = 4 | c = 8 | c = 16 |
|---|---|---|---|---|---|
| 1000 | 0.851 / 0.941 | 0.787 / 0.509 | 0.331 / 0.255 | 0.151 / 0.137 | 0.074 / 0.073 |
| 3000 | 0.687 / 0.818 | 0.506 / 0.409 | 0.257 / 0.205 | 0.127 / 0.107 | 0.070 / 0.056 |
| 10000 | 0.584 / 0.682 | 0.409 / 0.341 | 0.206 / 0.170 | 0.110 / 0.087 | 0.047 / 0.045 |

(each cell: max F² / (2K/n₀)). The ratio max F² ÷ (2K/n₀) lies in [0.84, 1.54] in all 15 cases, mostly
1.0–1.3: **max F² ≈ 1.2 · 2K/n₀**. The coefficients a = 1 (ζ) and random coefficients stay at the random
level 1/√n₀ (e.g. t = 10⁴, c = 16: ζ 0.005, random 0.016, 1/√n₀ = 0.023).

## What it would give

(Round 37: the count below is too quick. A per-frequency bound is not enough; the multi-frequency
Lemma U* is needed, and with it the sum is O(N log²N). See rs_chain.md.)

If max F² ≤ C·2K/n₀ held for every Fresnel window (c ≈ 2) at frequencies away from the functional-equation
resonances x ≈ (t/2π)^m·(small rational), then each window's coherent pair sum is at most F² of its fully
resonant value, i.e. ≲ (5C/2)/log t of it; a dyadic band contributes ≲ (5C/2)(log T)/(2π)·log 2 and the sum
over bands up to N is ≍ C·N log²N. Exceptional bands near the resonant set are O(1) per x and add O(N log²N).
The barrier worlds of Rounds 16, 24, 25, 32 have no Riemann–Siegel structure, so nothing there contradicts this.

## Caveats

- An optimiser gives lower bounds for the maximum; the steady ratio suggests a real law, not proof.
- The tested range t ∈ [10³, 10⁴] moves log(t/2π) only from 5.1 to 7.4; the 1/c dependence is clearly
  confirmed, the 1/log t dependence only through the constancy of the ratio.
- One foreign frequency only; near-resonant x and uniformity in L (needed for the Fresnel kernel) untested.
- The family drops the Riemann–Siegel remainder and lets all coefficients vary; ζ itself is one fixed point
  of it, far below the bound.

## Next (as planned after Round 33; done in Round 34 below)

1. Push numerics: t = 3·10⁴…10⁵ (K = 69…126) at c = 2, 4; more and designed starts (single dominant term,
   Gram-resonant patterns); near-resonant x; several L at once.
2. A lemma to prove: for K-term Riemann–Siegel-type sums and an interval with n_I zeros,
   |Σ_{γ∈I} e^{iγL}|² ≤ C·K·n_I for L outside a resonant set. Possible tools: zeros as level crossings of
   2θ + 2 arg f (argument principle), Turán/Nazarov lemmas for exponential sums, the large sieve; literature
   on zeros of exponential polynomials.

# Round 34: larger t, several L, resonances, and the coefficient class

2026-12-09. Scripts: rs_rigidity.py (designed starts, `resM` / `pairM_k` frequencies, env RS_STEPS,
RS_RANDOM), rs_unimod.py (restricted coefficient classes), rs_resonance.py (few-term resonances at any height).

## 1. Free coefficients: larger t, several L

t = 3·10⁴ (K = 69) and 10⁵ (K = 126), L = 2.3 log t, 800 Adam steps, 7 starts (a = 1, two single-term
starts, four random). Cells: max F² / (2K/n₀) (ratio).

| t | c = 2 | c = 4 |
|---|---|---|
| 3·10⁴ | 0.363 / 0.295 (1.23) | 0.174 / 0.148 (1.18) |
| 10⁵ | 0.295 / 0.259 (1.14) | 0.155 / 0.129 (1.20) |

With Round 33, from t = 10³ to 10⁵ (log(t/2π) from 5.1 to 9.7) the c = 2 maximum falls from 0.787 to 0.295 and
the ratio settles at 1.14–1.24 for t ≥ 3000. Other L at t = 10⁴ (L = α log t, α = 1.25, 1.7, 1.85, 2.9, 3.6):
ratio 0.87–1.34. Longer optimisation (t = 10⁴, c = 4, 3000 steps instead of 500): 0.206 → 0.207. In every
large-t case the best start was a = 1, not a single-term start.

## 2. The free family has arithmetic resonances that do not fade with t

- Leading term alone (a = e₁): Z = 2 cos θ, zeros on the lattice θ = π/2 + kπ. At L = 4θ'(t) (x ≈ (t/2π)²)
  they line up apart from the chirp θ'' = 1/(2t): F = 0.957 at c = 2, which is the Fresnel value
  |∫₀¹ e^{is²} ds| = 0.956 (ratio 2.69 to the law); c = 4: 0.630 (ratio 2.33; e₁ alone gives 0.464). ζ itself
  (a = 1) stays at the random level there: F = 0.068, 1/√n₀ = 0.065.
- Two equal terms n, n' (a_n = √n, a_{n'} = √n' e^{iψ}): Z = 4 cos(τ·½log(n'/n) − ψ/2)·cos(θ − ½log(nn')·τ + c₀).
  The second factor's zeros line up at L = 2m(θ' − ½ log nn'). rs_resonance.py searches m and k = nn' for
  each (t, L), with the Fresnel closed form for the resonant harmonic (agrees with explicit zero sums for
  t ≤ 10⁶; double precision limits it to t ≤ 10²⁰). c = 2, L = 2.3 log t:

| t | 10³ | 10⁴ | 10⁵ | 10⁶ | 10⁸ | 10¹⁰ | 10¹² | 10¹⁵ | 10²⁰ |
|---|---|---|---|---|---|---|---|---|---|
| best two-term F² | 0.086 | 0.071 | 0.163 | 0.359 | 0.078 | 0.072 | 0.067 | 0.098 | 0.053 |
| free law 1.2·2K/n₀ | 0.611 | 0.409 | 0.311 | 0.251 | 0.181 | 0.142 | 0.117 | 0.092 | 0.068 |

  For m a bit above 2α there are always integers k = nn' (n, n' ≤ K) close enough to the target, giving
  F ≈ (α/m)·(chirp loss), F² ≈ 0.05–0.1 at every height; lucky (t, L) do better (t = 10⁶: k = 4, m = 3,
  F² = 0.36, above the law).
- Optimisation from a = 1 or random starts never finds these; they are isolated needles.
- Consequence: no lemma "for all coefficients, |Σ_{γ∈I} e^{iγL}|² ≤ C·K·n_I" holds for all large t (the law
  falls like 1/log t, the needles stay at ≈ 0.07). The parameter count is right only for configurations
  without arithmetic coincidences, so the free family is the wrong class.

## 3. ζ's own class excludes them, and the law holds there with fewer parameters

ζ's coefficients are a_n = 1. Two classes contain them: unimodular a (|a_n| = 1, K real parameters; contains
every shift a_n = n^{−iu}) and completely multiplicative unimodular a (π(K) real parameters; also contains
every n^{−iu}).

- No few-term resonance in the unimodular class. One dominant term or two equal terms would need the rest of
  f(τ) = Σ a_n n^{−1/2−iτ} to be small, or f to be nearly real after a rotation, on the window. The mean value
  theorem forbids this: ∫_I f² = a₁² ℓ + O(K/log K) and ∫_I |f|² = ℓ H_K + O(K) (Montgomery–Vaughan), so for
  every rotation φ the part Im(e^{−iφ} f) keeps at least (1 − 1/H_K)/2 − O(1/(c log K)) of the energy
  (0.383 at K = 40). Numerically, phases optimised to make f as real as possible still leave 36–37 % in the
  imaginary part, and from those starts F² at L = 4θ' reaches only 0.17–0.21 (c = 2) and 0.06–0.07 (c = 4),
  the generic level. This part is a proof for the energy statement; turning it into a bound on the zero sum is
  not done (energy is weighted by |f|², zeros are not).
- The law in the restricted classes (rs_unimod.py, 500 steps, a = 1 plus 4 random starts per class; the free
  column here has no designed starts, so it misses the needle at 4θ'). Cells: max F² (parameters/n₀).

| t | L | c | free (2K/n₀) | unimodular (K/n₀) | multiplicative (π(K)/n₀) |
|---|---|---|---|---|---|
| 3000 | 2.3 log t | 2 | 0.506 (0.409) | 0.250 (0.205) | 0.114 (0.074) |
| 3000 | 2.3 log t | 4 | 0.257 (0.205) | 0.114 (0.102) | 0.051 (0.037) |
| 3000 | 4θ' | 2 | 0.366 (0.409) | 0.253 (0.205) | 0.109 (0.074) |
| 3000 | 4θ' | 4 | 0.210 (0.205) | 0.115 (0.102) | 0.055 (0.037) |
| 10⁴ | 2.3 log t | 2 | 0.409 (0.341) | 0.204 (0.170) | 0.070 (0.051) |
| 10⁴ | 2.3 log t | 4 | 0.206 (0.170) | 0.094 (0.085) | 0.044 (0.026) |
| 10⁴ | 4θ' | 2 | 0.346 (0.341) | 0.193 (0.170) | 0.078 (0.051) |
| 10⁴ | 4θ' | 4 | 0.187 (0.170) | 0.086 (0.085) | 0.029 (0.026) |
| 3·10⁴ | 2.3 log t | 2 | 0.363 (0.295) | 0.189 (0.148) | 0.063 (0.041) |
| 10⁵ | 2.3 log t | 2 | 0.295 (0.259) | 0.135 (0.129) | 0.035 (0.031) |

  Ratios: free 0.89–1.24, unimodular 1.05–1.28, multiplicative 1.1–1.7. In each class
  max F² ≈ (1.1–1.5) × (real parameters)/n₀. From t = 3000 to 10⁵ the multiplicative maximum falls by 3.3,
  the unimodular one by 1.9.

## 4. What this changes

- The lemma must be stated for ζ's class. Target: for |a_n| = 1 (n ≤ K) and windows I of length c√t,
  |Σ_{γ∈I} e^{iγL}|² ≤ C·K·n_I for the L the problem needs. That is the per-window factor ≈ 1/log t which
  gives N log²N. The multiplicative class would give π(K)/n₀ ≈ 5/(c log²(t/2π)), one log better.
- The resonance part has the mean value argument above; the generic part is the open core. A way to write it:
  with Φ = θ + arg f and Poisson summation over the zero counting function,
  Σ_γ e^{iLγ} = (1/π) Σ_r (−1)^r ∫ e^{iLτ + 2irΦ(τ)} Φ'(τ) dτ. For L away from the values 2mθ' no harmonic
  resonates with θ, and each term is a Fourier coefficient of (f/f̄)^r at a fixed frequency. The lemma says
  these coefficients stay small when f has K unimodular terms.
- Still numerical: all maxima are optimiser lower bounds, K ≤ 126.
