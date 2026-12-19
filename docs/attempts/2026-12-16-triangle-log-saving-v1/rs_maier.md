> **镜野诗缇SiTsk.、小王123 · 研究手稿 v1**　[目录](../../attempts/2026-12-16-triangle-log-saving-v1.md) · [来源与 MIT 许可](../../attribution.d/2026-12-16-triangle-log-saving-v1.md)　文中结论及证明状态为原稿记录，未经本库认证。

# Round 43: the Maier idea, and an attempt at (log N)^{3−ε} (rs_maier.py, rs_selfbound.py, rs_selfbound2.py)

2026-12-09, user: 先试一下 maier，用 sonnet 子代理查东西，你证明 (log N)^(3−ε). Three literature agents
(small primes vs zeros; novelty of our results; probability tools) reported back; their key claims about
Goldston–Suriajaya were checked against the arXiv v2 text.

## 1. What the weak version needs

Goldston–Suriajaya, Nagoya Math. J. 250 (2023), arXiv 2110.14250, checked against the text:

- Theorem 8. RH; ℒ(x) continuous increasing, log x ≤ ℒ(x) ≤ log²x. If 𝓕(x,T) ≪ T ℒ(x) uniformly for
  e^{√ℒ(x)} ≤ T ≤ x, then J(x,δ) ≪ δx²ℒ(x) for 1/x ≤ δ ≤ 2e^{−√ℒ(x)}, then J(x,h) ≪ hxℒ(x) for
  1 ≤ h ≤ 2xe^{−√ℒ(x)}, and E(N) ≪ N ℒ(N) log N.
- Theorem 5(A). 𝓕(x,T) = o(T log²T) for T ≤ x ≤ T^A (each fixed A) gives E(N) = o(N log³N). They present this
  hypothesis (27) as a conjecture, weaker than Montgomery's (24).

With ℒ = (log x)^{2−ε}, Theorem 8 is the weak version: 𝓕(x,T) ≪ T (log x)^{2−ε} for e^{(log x)^{1−ε/2}} ≤ T ≤ x
gives E(N) ≪ N (log N)^{3−ε}. So the reduction of Round 42 (weak NA_loc ⟹ (log N)^{3−ε}, through Round 21) is
Theorem 8 at the level of 𝓕; what is ours is only the local form. In Montgomery's normalisation the hypothesis is

    F(α) ≪ α^{2−ε} (log T)^{1−ε}   for 1 ≤ α ≤ (log T)^{ε/2},

against the trivial F(α) ≤ F(0) ≪ log T (their (25)). No pointwise bound better than log T is known for any
α > 1 (none found by the agents; GS state every intermediate ℒ as a conjecture; Soundararajan, arXiv 0805.2745,
conjectures Σ_{γ≤T} x^{iγ} = o(T) for α > 1 and proves it only for log x = o(√log T)). By Goldston–Montgomery
this is a log-power improvement of the Selberg / Saffari–Vaughan RH variance J(x,h) ≪ hx log²(2x/h).

The barrier theorem applies unchanged: the barrier systems satisfy every RH-level input and have
S ≍ N log³N/(8π). A proof of (log N)^{3−ε} has to use something those systems do not have: pair correlation
beyond α = 1, or the structure of ζ itself (functional equation, Euler product), which is what the RS route uses.
  [12-12: the Euler product does not separate them. The barrier systems have one in Beurling's sense, and the
  ζ-side step of M1-C (m1_prime.md §7) holds for them; what they lack is the functional equation (so the RS formula
  and θ(t)) and the integers themselves (route_map.md §8, B2 self-check).]

## 2. The Maier idea

2.1 Prime side. Splitting off the singular series is Montgomery–Soundararajan's computation (RH plus
Hardy–Littlewood with uniform error terms, arXiv math/0409258): Σ_{k≤h}(h−k)(𝔖(k)−1) produces the expected main
term h log(x/h), and what is left is the average over k ≤ h of the errors in Σ_n Λ(n)Λ(n+k) − 𝔖(k)x. Under RH
alone that remainder is bounded only through the variance itself, so the split is circular. On the zero side
the arithmetic part of pair correlation (Bogomolny–Keating) is proved for |α| < 1 only (Rodgers, arXiv
1203.3275). Maier's irregularities concern intervals of length (log x)^λ at special x; no paper explains them
through sums over zeros (agent report), and in the dual picture they would matter only for α − 1 of order
log log T / log T.

2.2 RS side, the version worth keeping. Theorem 8 needs only window averages (𝓕 sums over all heights up to T).
The low part n ≤ M = T^δ has window statistics equal to those of the random model up to degree about 1/δ
(mean value theorem for Dirichlet polynomials of length M^k ≤ T), so it does not need a sup over its phases.
That removes the specific obstruction of Round 42 §5 (adversarial low phases dominating a constant fraction
of pieces). The bulk n > M still needs a sup: its window statistics match the random model only at degree 2
(Montgomery–Vaughan), and from degree 4 on they carry the off-diagonal terms that encode prime pairs.

2.3 Numerics (rs_maier.py). RS sum Σ_{n≤K} a_n n^{−1/2−iτ}, c = 2, K pieces of length l/K, 30 windows per class
spread over [t, 2t]; classes zeta (a_n = 1, so 30 different windows of the ζ RS sum), mult (random completely
multiplicative), indep (independent phases). D_j = mean |f_low|² / mean |f_bulk|² on piece j,
e_j = |W_j|²/m_j at L = 2αθ'.

| t | M | class | share of pieces D ≥ 2 / D ≥ 4 | mean e, D ≥ 4 vs rest, α = 1 | same, α ∈ [1.25, 3] | energy share of D ≥ 4 pieces | corr(e, low-only e), α = 1 / α ≥ 1.25 |
|---|---|---|---|---|---|---|---|
| 10⁵ | √K | zeta | 0.38 / 0.14 | 1.14 / 0.96 | 0.96–1.06 / 0.99–1.03 | 0.12–0.16 | 0.64 / ≤ 0.18 |
| 10⁵ | √K | mult | 0.38 / 0.14 | 1.16 / 1.08 | 0.80–1.06 / 0.96–0.99 | 0.14–0.17 | 0.62 / ≤ 0.14 |
| 10⁵ | √K | indep | 0.33 / 0.11 | 0.94 / 1.05 | 0.75–1.13 / 0.97–1.03 | 0.10–0.14 | 0.51 / ≤ 0.16 |
| 10⁶ | √K | zeta | 0.36 / 0.12 | 1.06 / 0.98 | 0.86–1.07 / 0.98–1.02 | 0.10–0.13 | 0.55 / ≤ 0.13 |
| 10⁶ | √K | mult | 0.36 / 0.12 | 1.16 / 1.08 | 0.81–1.04 / 0.97–1.00 | 0.12–0.15 | 0.58 / ≤ 0.12 |
| 10⁶ | √K | indep | 0.30 / 0.09 | 0.91 / 1.03 | 0.84–1.06 / 0.97–1.01 | 0.09–0.12 | 0.44 / ≤ 0.15 |
| 10⁶ | K^{1/3} | zeta | 0.14 / 0.03 | 1.39 / 0.98 | 0.75–1.08 / 0.99–1.01 | 0.02–0.04 | 0.70 / ≤ 0.09 |
| 10⁶ | K^{1/3} | mult | 0.15 / 0.03 | 1.35 / 1.08 | 0.71–1.20 / 0.95–1.00 | 0.03–0.04 | 0.61 / ≤ 0.08 |
| 10⁶ | K^{1/3} | indep | 0.08 / 0.01 | 0.93 / 1.02 | 0.62–1.24 / 0.96–1.01 | 0.01–0.02 | 0.62 / ≤ 0.09 |

Per window PE/n_z averaged 0.99–1.01 in every class; its largest value over the 30 windows was 1.03–1.40,
depending on α and class, with no class or α standing out.

- Low dominance is common, a constant share of pieces of the same size in all three classes, ζ included.
- Dominated pieces carry their share of the energy and no more at α ∈ [1.25, 3]; at α = 1.25 they are even
  less aligned (0.62–0.96).
- Only at α = 1 (L = 2θ', the Gram resonance) do they show a mild excess (×1.1–1.4), and there the low part
  alone predicts the piece sums (corr 0.5–0.7). At α = 1 the phase e^{iLγ} at a zero equals −e^{−2i arg f(γ)}
  up to a constant, and on a dominated piece arg f ≈ arg f_low varies slowly.
- Side remark: the random classes have fewer zeros (5–6 per piece against 8 for ζ at 10⁶). For random phases
  arg f turns backwards at the mean rate −½ log K, which halves ψ' = θ' + (arg f)'; for ζ the rate is ≈ 0.

Conclusion: in typical windows there is nothing arithmetic to split off, and ζ's low terms behave like random
ones. The danger for a proof sits in rare configurations of the bulk, which the Maier split does not touch.

## 3. Correction to Round 42 §5

- A per-piece bound P(E_j) ≤ m^{−C} is not enough. The union over s = K m^{−ε}/2 pieces with a separated
  subset of s/3 gives exponent s((1/3) log(1/p) − log(2e m^ε)); beating the cell cost A K log m needs
  log(1/p) ≥ 6A m^ε log m. The single-piece lemma must give exp(−C m^ε log m) or better (an exponential tail of
  e_j at level m^{1−ε} would).
- The localized basis exists only for the top terms: frequencies log n are closer than the window resolution
  √(2π)/(cK) only for n ≳ 0.4cK. The other lines are resolved one by one and act on the whole window; for c = 2
  that is 80 % of the terms. The hybrid model of Round 42 treated the whole bulk as localizable.

## 4. A different route to (T): the entropy method with a self-bounding gradient

Herbst argument. The uniform measure on T^K satisfies a log-Sobolev inequality with constant 1 (circle,
tensorised). If F ≥ 0 satisfies E_λ|∇F|² ≤ b E_λ F under the tilted measures dμ_λ ∝ e^{λF} dμ, 0 < λ < 2/b
(pointwise |∇F|² ≤ bF is enough), then log E e^{λF} ≤ λ EF/(1 − λb/2), and λ = 1/b gives
P(F ≥ 2EF + u) ≤ e^{−u/b}. For F = PẼ, EF ≈ n₀ = Km and b = Cα²m:

    P(PẼ ≥ 2n₀ + K m y) ≤ exp(−K y/(C α²)),

the tail (T) at speed K, with no per-piece independence anywhere.

Smoothing. Raw PE jumps when two zeros merge; rs_selfbound.py gives R = |∇PE|²/(α²m PE) mean 68 with a heavy
tail from small |Z'| (E 1/Z'² diverges logarithmically by Kac–Rice), although R/R_d = 1.0 already. Use
W̃_j = Σ_{k∈j} w_k e^{iLγ_k}, w_k = Z'_k²/(Z'_k² + s0²): a merging pair fades out continuously, and both
terms of ∂W̃ stay bounded (≤ L/(2s0) and ≤ 2|Z''|/s0²). Gradients checked against finite differences.

Data (rs_selfbound2.py, c = 2, s0 = 0.3 × median |Z'|; 300 random configurations, a 400-step climb, tilted
Metropolis chains with fixed step 0.15 at λ = (0.5, 1, 1.5)/b0; R̃_d = within-piece part):

| t | K | α | R̃ random mean / median / q90 / max | R̃/R̃_d random | tilted: R̃ mean, R̃/R̃_d | climb top: PẼ/n_z, R̃, R̃_d |
|---|---|---|---|---|---|---|
| 10⁴ | 40 | 1.5 | 13.4 / 12.0 / 20.7 / 59.6 | 1.00 | 11.8–12.5, 0.98–1.03 | 1.86, 0.7, 5.5 |
| 3·10⁴ | 69 | 1.5 | 13.0 / 12.3 / 19.3 / 39.8 | 0.97 | 12.7–13.4, 0.98–1.05 | 2.12, 0.4, 6.4 |
| 10⁵ | 126 | 1.5 | 14.5 / 13.9 / 19.9 / 35.9 | 1.00 | 14.0–14.7, 0.98–1.04 | 2.09, 1.4, 7.8 |
| 3·10⁴ | 69 | 1.15 | 16.0 / 14.4 / 23.4 / 49.8 | 1.01 | 15.4–16.8, 1.02–1.04 | 1.69, 0.6, 7.1 |
| 3·10⁴ | 69 | 2.5 | 12.1 / 11.2 / 17.8 / 30.4 | 0.99 | 11.2–12.3, 0.96–1.02 | 1.93, 1.3, 6.3 |

- R̃ ≈ 12–16, flat over a decade of t (K from 40 to 126) and over α ∈ [1.15, 2.5] once α² is divided out; the
  sample maximum falls as t grows.
- R̃/R̃_d ≈ 1: the pieces' contributions to the gradient add like independent terms, at random points and in
  the tilted chains.
- On climbs R̃ drops towards 0 at the top (a critical point) while R̃_d stays 5–8: the within-piece gradients
  cancel across pieces there, they do not lock.
- Limit: the tilted chains reached only PẼ/n_z ≈ 1.0–1.5. Levels ≥ 2 were seen only on climb paths, which are
  not samples of the tilted measures.

What would turn this into a proof:
1. Within-piece part, Σ_n Σ_j g_nj² ≤ C α² m PẼ pointwise. ∂_n W̃_j is a Dirichlet polynomial in n evaluated
   at the zeros of piece j; Montgomery–Vaughan's generalized Hilbert inequality (individual spacings δ_k, with
   weights w_k that vanish as δ_k → 0) should give it. Plausible, not written.
2. Cross-piece part: its tilted average ≤ C α² m E_λ PẼ. Expanding Σ_n (1/n)|Σ_k C_k n^{−iγ_k}|², the part not
   covered by the Hilbert inequality reduces to cross-piece sums Σ_j W̄_j W_j^{(n)} between the piece sums at L
   and twisted piece sums at L ∓ log n for small n. Pointwise these can reach K times the diagonal (phase-locked
   pieces), so what is needed is that tilting by PẼ, which sees only the moduli |W̃_j|, does not lock these
   phases across pieces. This is the open core, now in a specific form. A loss up to m^{1−ε'} here still gives
   the weak version.
3. Stability for the volume lemma: average drop over cubes of half-width η ≈ √(y/m)/α from the trace of the
   Hessian (Round 42 §2), now with W̃ smooth.
If 1–3 hold: (T) at speed K, NA_loc with loss O(α² log m), and through the layer count of
conditional_theorem.md §9 a bound N log²N (log log N)^{O(1)} (not written out).

## 5. Round 44: the resonant needle (rs_resonant.py, rs_resonant2.py)

User, 2026-12-09: 那就去解零点排序，放在第一位, with a pasted critique of the volume-lemma step: small
probability does not exclude existence; cells shrink exponentially in K; the template "concentration +
stability ⟹ no aligned point" fails for g(θ) = (1/K) Σ cos θ_k; needles; by Kronecker–Bohr "every height"
means "every phase combination"; check the resonant points where all p^{−it} ≈ 1; the conclusion is
suspiciously strong.

5.1 The needle. a_n = n^{iτ0}, u = τ − τ0 ∈ [dK, dK + l]. For |u| < 2πK/1.25,
Σ_{n≤K} n^{−1/2−iu} = ζ(½+iu) − K^{1/2−iu}/(½−iu) + O(K^{−1/2}) (Titchmarsh Thm 4.11), so

    Z(τ) ≈ 2 Z_ζ(u) cos Θ(τ),   Θ = θ(τ) − θ(u),   Θ' = ½ log(τ/u).

The zeros are ζ's low zeros (at heights u) plus a regular family Θ ≡ π/2 (mod π) of density
(1/2π) log(τ/u), about half of all zeros when u ~ K. The family lines up at L = 2jΘ'(u) around
u_j = 2π K^{2(1−α/j)}, over a stretch Δu ≈ 0.6 u_j/j. Excess piece energy ≈ 0.6 u_j L α/(2π j³ K) · n₀;
for u_j of order K (α ≈ j/2) this is ≈ 0.15 (log K/α) n₀, unbounded in K.

Data (c = 2; max of PE/n_z over α ∈ [1, 3]):

| t | log K | ζ | random | needle d = 1K / 2K / 4K | zeros with abs(cos Θ) < 0.1 (chance 0.06) |
|---|---|---|---|---|---|
| 10⁴ | 3.69 | 1.29 | 1.32–1.43 | 1.41 / 1.31 / 1.41 | 0.42 / 0.38 / 0.24 |
| 10⁵ | 4.84 | 1.18 | 1.16–1.20 | 1.24 / 1.39 / 1.65 | 0.50 / 0.47 / 0.26 |
| 10⁶ | 5.99 | 1.10 | 1.13–1.15 | 1.46 / 1.52 / 1.86 | 0.53 / 0.44 / 0.29 |

At 10⁶, d = 4K, the formula predicts excess 0.79 (j = 2, α = 1.03) and 0.60 (j = 3, α = 1.5); measured 0.86
and 0.57. The ζ and random maxima shrink towards 1 as K grows; the needle grows like log K.

Width and type (rs_resonant2.py, d = 4K, t = 10⁶ unless stated):
- Perturbing every phase by η U_n (U uniform on [−1, 1]): 1.70 (η = 0.05), 1.57 (0.1), 1.36–1.49 (0.2),
  1.26 (0.4); full needle 1.86.
- Bohr-type partial resonance (a_p = p^{iτ0} for p ≤ y, random above): y ≤ 100 looks random (1.11–1.24);
  y = K/2 gives 1.35–1.47. At 10⁵: y ≤ 31 random-like, y ≥ K/2 partial needle (1.36–1.47).
- Random ±1 completely multiplicative signs times n^{iτ0}: 1.08–1.24, no needle.
- Real characters χ̃(n) n^{iτ0} (D = −4, −3, 5): 1.23–1.40; their resonance sits at u_j/q, partly outside
  this window; not explored further.

5.2 What this settles.
- LEDGER 3.5 (piece energy ≤ C n₀ for every unimodular coefficient vector) is false, and so is its weak form
  (≤ n₀ m^{1−ε}): the needle's excess grows like log K.
- Hence (T) and the self-bounding inequality of §4 cannot hold uniformly in K. With the measured C ≈ 15 the
  contradiction only appears at log K ≈ 400 (needle cell cost K(log 2πj + ½ log log K) against the (SB) tail
  exponent K y/(Cα²) with y ≈ 0.14 log K), which is why no sampling saw it. Typical local maxima from random
  starts stay at PE/n₀ ≈ 2–3 (the degrees-of-freedom law); the needle passes them only for log K ≳ 10.
- The critique is right on the main point. Two corrections: (a) the volume lemma is valid; it applies only
  when the tail exponent beats the cell cost, which never happens for g (bounded range), so g is not a
  counterexample to the lemma; here the hypothesis is what fails. (b) ζ does not pass through these needles
  at the scale that matters: a needle needs Σ_{n≤K} n^{−1/2−iτ0} ≈ 2√K at a height τ0 ~ t, while RH ⟹
  Lindelöf gives ≪ t^ε (Perron, line moved to Re s = ½ + ε) [Argument]. The Bohr-type resonances of small
  primes that ζ does pass through make no needle (data above); aligning all primes up to K needs heights far
  beyond t, where the sum has many more terms.

5.3 What replaces the torus statement.
Every needle found comes from an approximate functional equation: the coefficients collapse the sum to an
L-function at a low height, whose phase is smooth, so a constant fraction of the zeros are regular.

Conjecture R (rigidity) [Open]. If a unimodular K-term sum has piece energy ≥ (1 + y) n₀ with y ≥ y₀, then
it has a large overlap with an L-function template: sup over τ0 and real characters χ of small conductor of
abs(Σ_n a_n χ̃(n) n^{−1/2−iτ0}) ≥ K^{δ(y)}.

For ζ's windows these overlaps are ≪ t^ε (Lindelöf for ζ; for fixed χ a Weyl-type bound ≪ t^{1/6+ε} ≪ √K
already suffices) [Argument]. So R plus a tail and stability statement restricted to small-overlap
configurations would give NA_loc for ζ. R is a local, quantitative cousin of Hamburger's theorem (a Dirichlet
series with ζ's functional equation is ζ). Whether it holds is open; partial structures with mild alignment
are the real question for the weak version.

## 6. Round 45: the Gram harmonics on their own (rs_gram.py)

Pasted note (no other words from the user): at the r-th Gram harmonic the zero sum is the window average of
e^{2ir arg f(γ)}; with arg f ≈ πS + smooth and S Gaussian of variance (1/2π²) log log t this is
≈ (log t)^{−r²}, so alignment² ≈ (log t)^{−2r²}; per-window CLT for P_x via mean values (x = t^{1/(2k)});
"far from templates" = "arg f follows its own Euler product"; gaps: decoupling of the zero-dependent part E
from P_x (like the Gonek–Hughes–Keating splitting conjecture), non-monotone phase, non-harmonic frequencies.
Proposed test: measure ζ windows at r = 1, 2; predicted decay ×0.44 from 10⁴ to 10⁶; order random < ζ < needle.

Measured with the exact Gram phase e^{−2irθ(γ)} (no chirp), c = 2. A_r = window level
abs(mean over zeros)², random level 1/n_z; P_r = piece level (pieces l/K), random level 1.

| heights | class | A₁ (A₁·n_z) | (log t)^{−2} | A₂·n_z | A₃·n_z | P₁ / P₂ / P₃ |
|---|---|---|---|---|---|---|
| 1.5–3·10³ | real zeros | 0.033 (2.9) | 0.014 | 1.3 | 1.0 | 0.97 / 0.90 / 1.05 |
| 3–6·10³ | real zeros | 0.025 (3.5) | 0.014 | 1.0 | 0.7 | 0.99 / 1.04 / 0.98 |
| 6–9.7·10³ | real zeros | 0.022 (4.4) | 0.014 | 0.7 | 1.0 | 0.97 / 0.93 / 1.02 |
| 1–2·10⁴ | ζ RS | 0.0187 (4.5) | 0.011 | 0.8 | 1.0 | 0.99 / 1.00 / 1.01 |
| 1–2·10⁵ | ζ RS | 0.0112 (11.2) | 0.0070 | 0.9 | 1.1 | 1.00 / 1.02 / 0.99 |
| 1–2·10⁶ | ζ RS | 0.0068 (26.8) | 0.0049 | 1.0 | 0.8 | 1.01 / 0.99 / 1.00 |
| 1–2·10⁶ | random mult | 0.0183 (53.0) | | 0.8 | 1.0 | 1.09 / 0.98 / 0.97 |
| 1–2·10⁶ | independent | 0.0230 (57.7) | | 1.0 | 0.8 | 1.01 / 1.00 / 1.01 |
| 1–2·10⁶ | needle d = 4K | 0.0202 (62.2) | | 18.0 | 5.0 | 1.63 / 1.15 / 1.00 |

- The mean-field prediction holds for r = 1: A₁ ≈ 1.4–1.7 (log t)^{−2} for the ζ model, falling ×0.36 from 10⁴
  to 10⁶ (predicted ×0.44); the real zeros agree. For r ≥ 2 the coherent part is below the noise level.
- The order is not random < ζ: at r = 1 both random classes are about three times ζ. Random phases make arg f
  drift at the mean rate −½ log K, so their zeros sit near a lattice twice as coarse, and α = 1 is a harmonic
  of that lattice. Needle > ζ holds, and the needle also shows a coherent r = 2 part (A₂·n_z = 18).
- At the piece level ζ is at the random level for every r (P ≈ 1.00); only the needle grows (P₁ = 1.26,
  1.43, 1.63 at 10⁴, 10⁵, 10⁶).
- So the window-level Gram peaks are real but harmless: their width in L is about 1/l, so in the energy form
  they contribute ≈ 1.5 n_z / log t. The note's target C·K/n_z is the single-frequency target of Round 33,
  which Round 37 showed is not enough for the task.
- On the mechanism: the per-window CLT for P_x is right (mean values hold on any interval of length ≥ x^k). But
  at a zero e^{2πirS(γ_k)} = e^{−2irθ(γ_k)} identically, so "S is Gaussian at the zeros" restates the claim;
  Selberg's CLT is for t chosen uniformly. All the content is in the decoupling, which is the arrangement
  problem itself. The unconditional Gonek–Hughes–Keating splitting reaches only X = (log t)^A, which would give
  a (log log t)-type damping, not (log t)^{−r²}.
- Correction to the note's point 3: in the needle region (u ≈ 4K–9K) the boundary term K^{1/2−iu}/(½−iu) is
  of size K^{−1/2}; the sum is ζ(½+iu) itself, and arg f follows −θ(u), the phase of the low-height
  functional equation. The boundary term dominates only for abs(u) ≲ √K, where zeros are sparse. Needles also
  sit at half-integer α (j odd), not only at Gram harmonics of θ(τ).

## 7. Round 46: real zeros at 10¹² … 10²⁸ (rs_hiary.py, hiary_zeros/)

User: 下载并检验, then 下载多少都可以. Odlyzko's server (www-users.cse.umn.edu) times out from this network, so
the data are Ghaith Hiary's (people.math.osu.edu/hiary.1/amortized.html, files outd/<T>.zeros.*.gz: 10⁷
consecutive zeros near each T = 10¹², …, 10²⁸, accuracy about 5·10⁻¹², checked by him against Odlyzko's data
at 10¹⁵, 10¹⁹, 10²²). Downloaded: the first 2 MB of each of the 17 files (byte range), about 172 000 to
176 000 zeros per height, kept in hiary_zeros/. Only relative positions enter: with x = γ − T,
θ(T + x) − θ(T) = θ'(T) x + x²/(4T) + O(x³/T²), and the common phase drops out. Run as
python -P -E rs_hiary.py hiary_zeros.

| T | A₁ (log T)² | same, blocks of 2000 | A₂ n_z, A₃ n_z | P₁ / P₂ / P₃ | PE(α), α ∈ [1, 3]: max (at α), min |
|---|---|---|---|---|---|
| 10¹² | 1.08 | 1.03 | 1.02, 1.64 | 0.995 / 0.993 / 0.995 | 1.031 (1.03), 0.967 |
| 10¹⁴ | 1.29 | 1.18 | 1.81, 0.09 | 0.998 / 1.001 / 0.993 | 1.025 (2.39), 0.974 |
| 10¹⁶ | 1.04 | 0.95 | 1.31, 1.12 | 0.994 / 1.005 / 0.988 | 1.040 (1.10), 0.966 |
| 10¹⁸ | 1.16 | 1.05 | 2.14, 0.10 | 1.001 / 0.997 / 1.028 | 1.034 (2.18), 0.969 |
| 10²⁰ | 0.81 | 0.82 | 0.14, 0.22 | 1.008 / 0.994 / 1.014 | 1.036 (2.53), 0.960 |
| 10²² | 1.29 | 1.27 | 5.55, 0.35 | 1.014 / 0.996 / 1.001 | 1.038 (1.07), 0.961 |
| 10²⁴ | 0.92 | 0.73 | 2.41, 3.06 | 0.995 / 1.010 / 0.984 | 1.034 (2.26), 0.967 |
| 10²⁶ | 1.19 | 1.18 | 0.72, 0.72 | 0.980 / 0.999 / 0.972 | 1.051 (2.19), 0.951 |
| 10²⁸ | 0.66 | 0.80 | 1.41, 0.15 | 0.994 / 0.996 / 0.996 | 1.042 (1.61), 0.960 |

(All 17 heights in the run log; the odd exponents look the same.)

- Gram harmonic r = 1, window level: A₁ (log T)² = 1.08 ± 0.18 over the 17 heights (block version 0.99 ± 0.17),
  with at most a slight drift (mean 1.15 for 10¹²–10¹⁹, 1.02 for 10²⁰–10²⁸). The (log t)^{−2} law of the pasted note holds over 16 orders of magnitude;
  the constant is about 1, lower than the 1.4–2 seen at 10³–10⁶. The noise level 1/n_z ≈ 6·10⁻⁶ is 30–250
  times smaller than A₁.
- r = 2, 3: A_r n_z averages 1.34 and 1.05 over the 17 heights, i.e. pure noise, as predicted.
- Piece level, the quantity the task needs: P_r between 0.958 and 1.032 for every r and height; the piece energy
  PE(α) over 201 frequencies α ∈ [1, 3] has mean 0.999–1.001 and extremes 0.951–1.051 at every height, which is
  the size of the sampling noise (one standard deviation 0.011–0.017 for 3 500–8 300 pieces).
- So the real zeros show no local alignment at any tested frequency up to 10²⁸, and nothing like the resonant
  needle. This is evidence for NA_loc at large heights, not a proof; the proof gap of §5–6 is unchanged.

## 8. Round 47: where the climbed maxima sit, and what this says about R (rs_rtest.py)

Template overlap ρ(a) = max over τ0 ∈ [t − 10K, t + l + 10K] and χ ∈ {1, (−4/·), (−3/·), (5/·)} of
abs(Σ_n a_n χ̃(n) n^{−1/2−iτ0}) / Σ_n n^{−1/2}; ρ = 1 at a full needle. Climbs of the smoothed piece energy
(α = 1.5, 400 Adam steps, 2 restarts):

| t | K | ρ random (mean, max of 8) | ρ ζ window | climbs: PẼ/n_z, ρ |
|---|---|---|---|---|
| 10⁴ | 40 | 0.494, 0.549 | 0.788 | 2.33, 0.479; 2.06, 0.535 |
| 3·10⁴ | 69 | 0.410, 0.448 | 0.760 | 2.38, 0.382; 2.14, 0.456 |
| 10⁵ | 126 | 0.342, 0.411 | 0.661 | 2.09, 0.327; 2.04, 0.339 |

- The climbed maxima are as far from every template as random phases are, and their level (about 2× random)
  does not grow from K = 40 to 126. Alignment without a template plateaus at a constant factor here, as R says.
- The overlap ρ is too coarse a closeness measure: the ζ window has ρ = 0.66–0.79 (above random) and shows no
  needle effect at all, while the needle needs nearly every term in phase (per-phase jitter 0.2 already halves
  it). R must be stated with a distance that counts almost all terms, e.g. the 1/√n-weighted mass of n with
  abs(a_n − c χ̃(n) n^{iτ0}) > η, not with ρ ≥ K^δ.
- τ0 must be restricted to within O(K) of the window (collapse to a low height). Otherwise τ0 = 0 makes ζ's own
  window a template (ρ = 1), and R would contradict itself.
- With that restriction, R implies NA_loc for ζ (ζ's windows are far from the restricted templates), hence the
  task. So R is at least as hard as the task: a reformulation that suggests a dichotomy proof (near a template:
  explicit; far from templates: the old core, now without needles), not a shortcut. The near-template half
  looks provable with the approximate functional equation; the far half is open.

## 9. Round 48: three pasted ideas tested (rs_templates.py, rs_walkout.py; rs_rtest.py, rs_resonant.py, rs_maier.py at c = 3)

User: 下面我说点东西你想一下，如果觉得不好可以改. Ideas: (1) define templates by the functional equation in
Hardy-Z form (real times smooth phase), with the Kaczorowski–Perelli degree-1 classification as support, and a
Lerch control a_n = e(λn) n^{iτ0}; randomise the gcd(n, q) > 1 positions of character templates to measure
the "almost all terms" threshold. (2) Walk out from the needle instead of climbing from random starts.
(3) c = 2 gives l/(2πK) ≈ 0.80 < 1, so the top frequencies are not resolved; redo the tests at c = 3.
Changes made: in (1) the classification covers exact Selberg-class functions only, so it explains the
template list but cannot exclude approximate collapses; in (2) every step out is followed by a 120-step climb
(a ridge need not lie on the straight path).

9.1 Which collapses make a needle (max PE/n_z over α ∈ [1, 3], c = 2; random 1.10–1.29):

| configuration | t = 10⁵ | t = 10⁶ |
|---|---|---|
| ζ needle, d = 4K | 1.65 | 1.86 |
| Lerch e(λn) n^{iτ0}, λ = golden, √2 − 1, e − 2; d = K, 4K | 1.15–1.25 | 1.06–1.14 |
| λ = 1/2 (alternating zeta, (1 − 2^{1−s}) ζ) | 1.37 | 1.35 |
| λ = 1/3, 1/4 (mixtures of L-functions) | 1.18 | 1.20–1.25 |
| real χ, Euler factor 1 at p dividing q (D = −3, −4, 5) | 1.15–1.40 | 1.22–1.43 |
| same with gcd(n, q) > 1 positions random (20–50 % of terms) | 1.15–1.21 | 1.09–1.19 |

- Lerch collapses make no needle: a functional equation without the Hardy-Z form is not enough. This also
  settles the worry that ζ's coefficients look locally like e(λn): that resemblance does not create needles.
- Character templates are weaker than ζ's: the unimodular patch at p dividing q multiplies by
  (1 − p^{−s})^{−1}, whose phase wobbles by up to 0.5–0.8 rad with period 2π/log p and spoils the alignment.
  Randomising the gcd > 1 positions removes the effect completely.

9.2 Walk out and climb again (t = 10⁵, needle at α* = 1.04; D = 1 − abs(Σ n^{−1/2} a_n conj(T_n))/Σ n^{−1/2}):

| path | parameter: D before → PE before; after climb D, PE |
|---|---|
| jitter η | 0: 0 → 1.65; 0.08, 3.02 · 0.2: 0.007 → 1.50; 0.09, 3.03 · 0.5: 0.045 → 1.19; 0.14, 2.72 · 1.2: 0.22 → 1.20; 0.40, 2.44 · 2.0: 0.61 → 1.18; 0.64, 2.36 |
| random fraction p | 0.05: 0.02 → 1.49; 0.12, 3.14 · 0.1: 0.15 → 1.17; 0.22, 2.46 · 0.3: 0.29 → 1.25; 0.43, 2.40 · 0.7: 0.60 → 1.23; 0.64, 2.59 |
| only n > (1 − p)K random | 0.2: 0.11 → 1.50; 0.20, 3.05 · 0.4: 0.25 → 1.34; 0.29, 2.84 |
| only n ≤ pK random | 0.05: 0.17 → 1.53; 0.39, 2.80 · 0.1: 0.25 → 1.17; 0.41, 2.41 · 0.4: 0.61 → 1.16; 0.75, 2.45 |
| random starts | D ≈ 0.9 → 1.1–1.2; after climb 2.34–2.66 |

Same at other heights (jitter 0 and 0.2, three random starts; climbs at α*):

| t | K | needle | near-needle climbs (D after) | random-start climbs |
|---|---|---|---|---|
| 10⁴ | 40 | 1.24 | 2.44–2.49 (0.05–0.09) | 2.37–2.57 |
| 3·10⁴ | 69 | 1.68 | 2.58–2.74 (0.08) | 2.37–2.47 |
| 10⁵ | 126 | 1.65 | 2.92–3.07 (0.07–0.09) | 2.34–2.66 |
| 10⁶ | 399 | 1.87 | 2.83–2.89 (0.06–0.07) | 2.39–2.50 |

- No ridge: every start at D ≥ 0.4 climbs to the random-start plateau 2.4–2.6, which is flat from K = 40 to
  399. Climbs that start near the needle go higher (2.6–3.1 for K ≥ 69) and stay near it (D ≤ 0.1).
- The needle effect is gone by D ≈ 0.05–0.15, and the small n matter most: randomising n ≤ 0.1K kills it,
  randomising the top 20 % of n does not. That fits the mechanism: the collapse is to ζ(½ + iu) at a height
  u ≈ 4K–9K, whose Riemann–Siegel length √(u/2π) ≈ √K is where the coefficients must match.

9.3 c = 3 (l/(2πK) ≈ 1.2): random-start climbs at α = 1.5 reach PẼ/n_z 2.00–2.13, 2.15–2.16, 2.28–2.37 for
K = 40, 69, 126 (c = 2: 2.06–2.33, 2.14–2.38, 2.04–2.09), template overlap of the maxima 0.36–0.48 (random
0.35–0.49); the needle at t = 10⁵ is 1.73 (c = 2: 1.65); ζ windows at t = 10⁵ stay at the random level (window
max 1.05–1.25), with low-dominated pieces carrying their share. So c = 2 hides nothing in these quantities; a
slight rise of the c = 3 plateau with K (2.07, 2.16, 2.33 on average) is within the noise of two restarts.

9.4 Revised form of R. Templates: collapses to a function of Hardy-Z form at a height u = O(K) inside or near
the window, i.e. ζ shifts (strongest) and real-character twists with the unimodular patch (weaker); Lerch and
mixed collapses do not count. Closeness: measured on the coefficients up to about C√K, weighted towards small
n, not by the overlap ρ. Conjecture R′: if PE ≥ (1 + y) n₀ with y ≥ y₀ (y₀ ≈ 1.5 from the plateau), the
coefficients n ≤ C√K are within a small distance of such a template. The near-template half (an exact
template gives a regular family of zeros and an excess ≍ log K · n₀) looks provable with the approximate
functional equation; the far half is the old core.

## 10. Round 50: step 4, the bridge from sums back to zeros (rs_bridge.py)

Pasted note: the short-term plan (steps 1–3) is about sums and phases, while NA_loc sums over the actual zeros;
the needle theorem died on exactly this bridge (Lemma P_N, negative moments of ζ'(ρ)); add a step 4 and assess it
before investing in steps 1–3. Agreed. There are two different bridges.

10.1 Model ↔ ζ (Riemann–Siegel remainder). Real zeros below 10⁴ against model zeros, windows [t, t + 2√t]:

| t | fixed-K main sum: median / max distance, max_α E_diff/n | true-length main sum | main sum + C0 term |
|---|---|---|---|
| 2000 | 4.7e-2 / 0.33, 0.94 | 3.7e-2 / 0.13, 0.82 | 4.3e-7 / 1.9e-6, 0.0000 |
| 5000 | 1.5e-2 / 0.057, 0.22 | 1.5e-2 / 0.057, 0.22 | 4.1e-7 / 8.0e-6, 0.0000 |
| 9000 | 2.4e-2 / 0.14, 0.49 | 2.1e-2 / 0.10, 0.35 | 5.1e-7 / 4.3e-6, 0.0000 |

(The reference zeros were themselves computed with the Riemann–Siegel formula and corrections, so the last
column is partly circular; the true remainder after C0 is O(t^{−3/4}).) The bare main sum (the torus model)
differs from ζ by t^{−1/4}, which at these heights moves zero-sum energies by 0.2–0.9 of the random level: a
result proved only for unimodular sums would need a Lemma-P-type transfer. With the first correction
(−1)^{N−1}(t/2π)^{−1/4}C0(p) included in the model, the difference is O(t^{−3/4}) and the argument principle
closes the bridge with crude bounds: on Im τ = ±2/log log t, RH gives abs(ζ) ≥ t^{−o(1)}, so the strip zero
sums of ζ and of the corrected model differ by ≪ (perimeter)·L·t^{o(1)}·t^{−3/4} = t^{−1/4+o(1)}; vertical sides
by the two-constants argument of needle_theorem.md. [Argument, routine.]

10.2 Smoothed energy ↔ true energy. rs_selfbound2 smoothed by down-weighting real zeros with small |Z'|
(w_k = Z'²/(Z'² + s0²)). Removing that weight for ζ needs the share of zeros with small abs(ζ'(ρ)) to be
≤ (log t)^{−ε}: a lower-tail estimate for ζ'(ρ), the same wall as Lemma P_N. Round 39's W̃ smooths differently:
it counts complex zeros near the line with a smooth weight φ(Im ρ), φ(0) = 1. It is just as continuous
through mergers (a merging real pair becomes a complex pair with small imaginary part, and symmetric functions
of the pair are smooth), and for ζ, by RH, W̃ equals the true zero sum exactly. So this bridge can be avoided.

10.3 Why Lemma P_N was different: there the actual zeros had to be compared with an idealised structure (regular
points plus ζ-zeros) differing by K^{−1/2}, and the crude bounds lose a log. The main route needs no idealised
comparison: only upper bounds for the actual family, plus 10.1.

Revised plan: steps 1–3 are to be done for the family {unimodular RS sum + the fixed C0 correction} with the
Im-weighted W̃ (complex zeros counted), not the |Z'|-weighted energy; step 4 is then 10.1. To check first:
the self-bounding ratio with the Im-weighted W̃ (needs complex zeros of the model near the line; random phases
leave only about 64 % of the zeros real).

## 11. Round 51: e^{iLρ} grows off the axis; contour at distance 1/L (rs_complexzeros.py; mpmath check)

Pasted note: at distance δ from the axis abs(e^{iLs}) ≤ e^{Lδ}; with δ = 2/log log t and L = α log t this is
t^{2α/log log t}, not t^{o(1)} once α is comparable to log log t; the task needs α up to (log x)^{1/3}. Same
problem in the family: complex zeros with abs(β) ≍ 1/log t get e^{L abs(β)}. Proposed fix: contour at
distance ≍ 1/L, an RH lower bound abs(ζ) ≥ t^{−A} there, enough Riemann–Siegel terms, Rouché, and the energy
with a smooth cutoff w(L·Im ρ).

11.1 The objection is right, and slightly understated: the contour error also carries the perimeter √t, so
§10.1's "t^{−1/4+o(1)}" is t^{−1/4 + 2α/log log t + o(1)}, small only for α < (1/8) log log t (about 0.5 at
t = 10²⁸). §10.1 is withdrawn in that form.

11.2 The lower bound at distance 1/L holds with an absolute A [Argument]. For s = ½ + 1/L + it,
log abs(ζ(s)) ≥ Σ_{abs(γ−t)≤1} log abs(s − ρ) − C log t (Titchmarsh 9.6(A), integrated from 2 + it), and
Σ log max(1/L, abs(γ − t)) = −∫_{1/L}^1 N(x) dx/x with N(x) ≤ (x/π) log t + C₁ log t/log log t (RH bound for
S(t)). Hence log abs(ζ(s)) ≥ −(1/π + C₁(1 + log α/log log t) + C) log t: A is absolute for α ≤ (log t)^{O(1)}.
So the Riemann–Siegel expansion is needed to k > 2A + ½ correction terms; then Rouché on the rectangle with
horizontal sides at ±1/L (vertical sides as in needle_theorem.md) puts the model's zeros in the same count as
ζ's, all within the strip, and the strip zero sums agree up to t^{−ε}. With w = 1 on [−1, 1], the cutoff
version equals e^{iLρ} there, so for the model at ζ it is the true zero sum of ζ.

11.3 Reference zeros checked independently (mpmath siegelz + findroot, 25 digits, about 28 zeros per height):
abs(true − (main sum + C0)) median 2.0e-5 / 6.5e-6 / 8.3e-6 at t = 2000 / 5000 / 9000 (max ≤ 1.3e-4); the file
zeros_rs_10000.npy is at the same level (median 7e-6–2e-5); the bare main sum is off by 1.6e-2–3.6e-2. So the
file is accurate to about 1e-5, enough for every energy computed here, and C0 cuts the error by about 2000.

11.4 Complex zeros of the model (t = 10⁴, K = 40, strip abs(Im) ≤ 0.6; pairs found by Newton from the
extrema of Z that do not reach zero, count checked by the argument principle):

| class | real / complex pairs / count | median abs(Im) (× log K) | E/n₀ at α = 1, 2, 3: real zeros; e^{iLρ}; cutoff w(L Im ρ) |
|---|---|---|---|
| ζ model | 227 / 2 / 231 | 0.06 (0.22) | 1.06, 1.01, 0.94; 1.15, 1.12, 1.24; 1.15, 1.08, 0.95 |
| independent | 169 / 16 / 211 | 0.32 (1.19) | 0.96, 0.75, 0.61; 28, 5.9e4, 1.6e8; 1.05, 0.78, 0.67 |
| independent | 165 / 21 / 215 | 0.29 (1.07) | 0.84, 0.70, 0.65; 32, 4.6e4, 6.4e7; 0.92, 0.73, 0.65 |
| multiplicative | 176 / 28 / 232 | 0.20 (0.75) | 0.96, 0.74, 0.79; 7.2, 724, 1.3e5; 1.47, 0.72, 0.79 |
| multiplicative | 173 / 30 / 233 | 0.20 (0.74) | 0.80, 0.75, 0.79; 8.9, 2188, 1.0e6; 1.33, 0.84, 0.83 |

- Without the cutoff the energy explodes (cosh(L Im ρ) up to 8·10⁴ at α = 3): steps 1–3 cannot be done for the
  e^{iLρ} version on the family. Typical amplification is about e^{2α}, larger than the note's e^{α}.
- With the cutoff the energy is close to the real-zero energy; 75–100 % of the complex pairs have L·abs(Im) > 1
  and are cut. The ζ model's two pairs are artefacts of fixed K without corrections.

Revised step 4: contour at distance ≍ 1/L, RH lower bound t^{−A}, Riemann–Siegel to k > 2A + ½ terms, Rouché.
Revised steps 1–3: the family {unimodular sum + C0, …, C_k} with the energy built from
W̃(L) = Σ_ρ e^{iLρ} w(L·Im ρ), w = 1 on [−1, 1], w = 0 beyond 2.

## 12. Round 52: the self-bounding test for the cutoff energy (rs_selfbound3.py)

User: 可以，继续. The test of §4 redone with the functional that can be bridged to ζ: complex zeros included,
W̃_j = Σ_{Re ρ ∈ piece j} e^{iLρ} w(L Im ρ), w = 1 on [−1, 1], cosine taper to 0 at 2; model = unimodular sum
plus the C0 term (window with N(τ) = K throughout). Complex zeros by vectorised Newton from the real-axis
extrema; gradient d ρ/d φ_n = −(∂F/∂φ_n)(ρ)/F'(ρ) for every zero, checked against finite differences (relative
error about 1e-5, hard and soft pieces).

| t | K | α | random R mean / median / q90 / max | R/R_d | tilted R mean | climbs reach PẼ/n_z |
|---|---|---|---|---|---|---|
| 10100 | 40 | 1.5 | 239 / 162 / 396 / 1654 (indep), 229 / 205 / 361 / 378 (mult) | 1.00, 0.90 | 242–254 | 3.2–3.5 |
| 10100 | 40 | 2.5 | 222 / 148 / 488 / 830 (indep), 358 / 274 / 683 / 959 (mult) | 1.04, 0.96 | 263–457 | 3.1 |
| 10100 | 40 | 1.5, no C0 | 232 / 195 / 425 / 656 (indep) | 0.96 | 238–253 | 3.0–3.7 |
| 10100 | 40 | 1.5, soft pieces | 250 / 151 / 412 / 1682 (indep) | 1.32 | 263–292 | 3.3–3.8 |
| 10100 / 30200 / 100000 | 40 / 69 / 126 | 1.5 | 221 / 141 / 450 / 1358 · 252 / 181 / 463 / 1143 · 236 / 203 / 374 / 653 | 0.97 / 0.99 / 0.96 | | |

- The ratio is about 15 times larger than for the |Z'|-weighted energy of §4 (12–16): every real zero now has
  weight 1, including those with small |F'|, whose derivatives are ≍ 1/F'. Soft (Gaussian, analytic) pieces do
  not change it, so the hard piece boundaries are not the cause.
- What matters for the entropy method holds: the mean is flat in K (221, 252, 236 for K = 40, 69, 126), the
  tail shrinks with K (max 1358 → 653, q90 450 → 374), the pieces' contributions add like independent terms
  (R/R_d ≈ 1), and tilting does not raise the ratio at the levels reached.
- The C0 term changes nothing visible, as expected (it is the same for every a).
So the self-bounding constant of the bridgeable functional is about 230 α² m, stable in K. Constants this
large make the bound useless at practical heights but do not matter asymptotically.

## 13. Round 53: where the α² goes, and the within-piece inequality at the needle

Pasted note (user: 注意我发的东西你可以参考，如果你觉得你的更好可以你来改): (1) the α² in the self-bounding
constant is structural (∂e^{iLγ} = iL e^{iLγ} ∂γ) and might eat the ε of the weak version at the lowest windows,
where α² ≈ log t; (2) Montgomery–Vaughan fails on pieces of length 5, so the within-piece inequality may need
"far from templates" (coherent cells in log n), test it at the needle; (3) a contour form
Σ_n abs(∂W̃_j/∂φ_n)² ≲ ∫_{∂R_j} abs(g')²/abs(F)² abs(ds), which shows the L² and turns small slopes into small
values of F on a contour.

13.1 Bookkeeping of the α² [Argument; changes the note's conclusion].
- If the entropy route works: Herbst with b = C α² m gives P(PẼ ≥ 2n₀ + Kmy) ≤ exp(−Ky/(Cα²)); the volume lemma
  with cubes of half-width η ≈ √(y/m)/α costs K(log α + ½ log(m/y) + O(1)). So NA_loc holds with loss
  λ_loc(α) = C α² log(αm) times the random level (the note left out this log).
- Local-to-global: 𝓕(x, T) ≈ λ_loc(α_T) N(T), α_T = log x/log T, while NA's normalisation is
  C₀ T log x = 2πC₀ α_T N(T). So NA holds with the loss C₀(α) = λ_loc/(2πα) = (C/2π) α log(αm): one α is
  absorbed because T log x already contains it.
- conditional_theorem.md §9, layer j = log(2N/h) (heights T ≈ e^j, α ≈ log N/j, αm ≍ log N): NA layers cost
  ≪ C₀(α) N log N ≍ C N log²N log log N / j; RH layers cost ≪ N j². Use RH for j < J₀ ≍ (C log log N)^{1/3}(log N)^{2/3}
  and NA above. Total ≪ N J₀³ + C N log²N log log N · log(log N/J₀) ≪ N log²N (log log N)².
- So the α² costs only (log log N)², not a power of log: the windows where α² reaches the trivial level are exactly
  the layers below J₀, which the RH bound covers anyway. Plugging the same loss into Goldston–Suriajaya's
  Theorem 8 instead gives only (log N)^{7/3+o(1)}, because Theorem 8 uses one bound ℒ(x) for all T ≥ e^{√ℒ}.

13.2 The within-piece inequality is a different object from Montgomery–Vaughan on the piece. The gradient involves
the complete sum over n with weights 1/n, evaluated at the zeros of the piece:
Σ_n (1/n) abs(Σ_k c_k n^{−iγ_k})² = Σ_k abs(c_k)² H_K + Σ_{k≠k'} c_k c̄_{k'} ζ_K(1 + i(γ_k − γ_{k'})), and the
off-diagonal kernel is ≈ 1/(iΔ) plus a bounded smooth part, so the generalised Hilbert inequality in the points
γ_k gives ≤ C(log t + m) Σ abs(c_k)², for any unimodular coefficients (a_n only enters as a unit factor that drops
out of the modulus). Coherence in f makes abs(f) and the slopes larger, i.e. the zeros stiffer. What can hurt is
small slopes, which the note's contour form (point 3) turns into small values of F on a contour; for random
configurations E abs(F(s))^{−2} diverges logarithmically at a fixed s, so the contour has to be chosen per
configuration. This small-value estimate is needed only on the family, not for ζ.

13.3 Test at the needle (rs_selfbound3, cutoff energy with C0; single needles d = 0.5 and 4, 20 random configs):

| t | K | α | needle d = 0.5: R_d, R/R_d | needle d = 4: R_d, R/R_d | random R_d mean (median) |
|---|---|---|---|---|---|
| 10100 | 40 | 1.06 | 168, 2.29 | 258, 0.82 | 199 (192) |
| 10100 | 40 | 1.5 | 243, 0.92 | 142, 0.63 | 177 (142) |
| 30200 | 69 | 1.06 | 249, 1.15 | 320, 1.03 | 163 (167) |
| 30200 | 69 | 1.5 | 475, 0.80 | 378, 1.98 | 225 (130) |
| 100000 | 126 | 1.06 | 307, 0.84 | 319, 0.58 | 216 (192) |
| 100000 | 126 | 1.5 | 475, 0.74 | 469, 1.93 | 236 (170) |

- The within-piece ratio at the needle is about 1–2.7 times the random one and does not blow up: consistent with an
  unconditional within-piece inequality (13.2).
- The cross-piece ratio, about 1 at random points, reaches 1.9–2.3 at some needles: there the pieces start to add
  in the same direction. So "far from templates" is needed exactly for the cross-piece step, as planned.

## 14. Round 56: the needle in the gradient, a template cutoff, and step 2 as an arithmetic quadratic form

Pasted note (下面是一些你可以修改的意见): (a) state whether the weight factor Γ is stable for α = 1–16, K = 40–399;
(b) make step 1 a standalone file (done: step1_lemma.md); (c) test 1: at the needle the cross-piece part should be
≫ the within-piece part and grow with K, else the three-step structure needs a second look; (d) test 2: the whole
gradient is a quadratic form with the kernel S(Δ) = Σ_{n≤K} n^{−1−iΔ} = ζ(1+iΔ) − K^{−iΔ}/(iΔ) + O(1/K)
(Titchmarsh 4.11, valid since l = 2√t < 2πK/1.25; c = 3 would leave the range), whose Hilbert part is harmless on
the whole window, so cross-piece locking can only come from R(Δ) = ζ(1+iΔ) − 1/(iΔ).
Scripts: rs_piecestate.py (shared, smooth pieces, chunked model for K in the hundreds, fixed zero finder),
rs_weighted2.py, rs_needlegrad.py, rs_needleflank.py; outputs gamma_scan.txt, needle_grad.txt, needle_flank.txt.

14.1 (d) checked [Lemma, proved; Numerics]. For real and complex zeros of the strip,
∂_n PE = −2 Re(i a_n n^{−1/2} A_n), A_n = Σ_p Y_p n^{−iζ_p} over the points ζ_p ∈ {ρ_k} ∪ {ρ̄_k} with explicit Y_p
(rs_piecestate.py; agrees with the direct gradient to 10⁻¹⁵ at every K). Hence abs(∇PE)² ≤ 4Q, Q = Σ_n abs(A_n)²/n,
and Q = Q_cont + Q_arith with Q_cont = ∫₀^{log K} abs(Ŷ(u))² du (kernel (1 − K^{−iz})/(iz), large sieve, the whole
window at once) and Q_arith the rest (kernel R(z) + O(1/K)). The sign in 4.11: S = ζ(1+iΔ) − K^{−iΔ}/(iΔ) + O(1/K),
as in the note. Measured (t = 10⁴ … 10⁶, K = 40 … 399, α = 1.06 and 1.5):
- random phases: abs(∇PE)²/(4Q) = 0.4–0.5; Q_cont = (0.6–1.1) Σ abs(Y)² log K; Q_arith/Q_cont = 0.1–0.4 on average
  (max 1.5), not growing with K;
- the needle a_n = n^{iτ0}, τ0 = t − dK: Q_arith/Q_cont = 1.1, 2.1, 3.5, 7.2, 15.0 at K = 40, 69, 126, 199, 399
  (d = 0.5, α = 1.06; about K^{1.1}), 1.0 → 2.9 for d = 4, up to 5.9 at α = 1.5; 81–96% of Q sits at n ≤ 3, the
  largest term always n = 1 (random phases: 13–49%);
- but at the needle the true gradient is only 1/30 to 1/7 of 4Q: the arithmetic peaks of A_n are in quadrature with
  a_n and drop out of Re(i a_n A_n).
So the reformulation holds and Q_arith detects templates sharply, through the smallest n, as the note predicted;
bounding Q_arith is the natural form of step 2 away from templates, and it must fail near them, where the true
gradient survives only through the phase.

14.2 (c) measured. At the needle centre, total/within = 0.6–1.8 at every K (random 0.9–1.3, max 2.4), no growth;
R = abs(∇PE)²/(α² m PE) is 1–4.5 times the random median; the gradient share along the template direction
v_n = log n is below that of a random direction (the template family is a ridge: PE is nearly constant along τ0).
On the flanks (needle displaced by η per phase): the excess of PE/n_z halves at η ≈ 0.15–0.3 for K = 69–199 (no
sign of narrowing), R ≈ 2× random, total/within ≈ 1.3, and the gradient points back to the needle only weakly
(cosine 0.1–0.2 against ±0.05 noise). So at accessible K neither part of the gradient singles out the needle.

14.3 What that means for the structure [Argument]. With the measured b ≈ 270 α² m, a needle of width η and excess
y per zero contradicts Herbst plus the volume lemma only if y²/(8 (b/(α² m)) α² (0.83 + y/4)) > log(π/η); with
y ≈ 0.15 log K/α and η ≈ 0.2 that needs log K ≳ 10⁴ α³. So no measurement at accessible K can show where the
argument breaks, but for larger K it must break near needles of fixed width: once λ* · excess beats the volume
e^{−K log(π/η)}, the tilted measures concentrate there and E_λ abs(∇Φ)² ≤ b E_λ Φ fails. (If instead the width
shrank like K^{−1/2}, the flanks would violate the inequality pointwise but carry no weight under the tilts.) Hence
the plan needs a step 0: cut the template neighbourhoods out, Φ̃ = χ Φ with χ = 0 near the template family and a
smooth transition; abs(∇Φ̃)² ≤ 2χ² abs(∇Φ)² + 2Φ² abs(∇χ)², so the transition must be wide enough that
Φ abs(∇χ)² ≤ (b/4) χ; with χ = ψ² this is abs(∇ψ)² ≤ b/(16Φ), so the Euclidean width of the transition is
≳ 4√(Φ/b) ≈ 0.25–0.35 √K/α (Φ ≈ (1 + y) K m, b ≈ 270 α² m), comparable to the needle width 0.2 √K; the
cut region (a tube of radius about 0.5 √K around an O(K)-parameter family) has small measure; ζ's configuration
lies in {χ = 1} by Lindelöf under RH (rs_maier.md §5, Conjecture R′). Steps 1–2 are then needed only where χ > 0,
which is exactly where R′'s far half says no strong alignment occurs. Step 2 becomes: where χ > 0,
Q_arith ≤ C Σ abs(Y_p)² (with the pairs merged as in Lemma C). The note's test 1 was right to ask: the needle is
not excluded by steps 1–2, it has to be excluded by the cutoff.

14.4 (a) the weight factor, fixed zero finder (gamma_scan.txt; 300, 200, 120, 60, 30 configurations):

| α | K = 40 | 69 | 126 | 199 | 399 |
|---|---|---|---|---|---|
| Γ, α = 1 | 1.35 | 1.29 | 1.22 | 1.27 | 1.27 |
| Γ, α = 2 | 1.44 | 1.44 | 1.41 | 1.41 | 1.36 |
| Γ, α = 4 | 1.36 | 1.35 | 1.41 | 1.83 | 1.17 |
| Γ, α = 8 | 1.49 | 1.57 | 1.50 | 0.86 | 1.05 |
| Γ, α = 16 | 1.15 | 1.36 | 1.24 | 1.26 | 1.65 |
| b/(α² m), α = 1 | 221 | 229 | 236 | 262 | 269 |
| b/(α² m), α = 2 | 266 | 302 | 332 | 389 | 334 |

Γ divided by the zero count: 0.61–1.12 (mostly 0.85–1.03). Γ stays in 1.2–1.5 where the samples are rich (α ≤ 4)
and does not grow with K (slightly falls, as the count variance ≍ 1/m predicts); at α = 8, 16 the pieces holding
a close pair are 0.04–0.4% and Γ scatters between 0.86 and 1.65. b/(α² m) drifts up by about 20% from K = 40 to
399 at α = 1 with shrinking steps (the finite-θ' corrections are of this size). So the weight changes the
constant only.

14.5 The zero finder (LEDGER §5): a real pair closer than the 0.004 grid kept one zero; fixed by a partner search;
the scan above added one partner each at K = 126 and K = 399, the needle and flank runs four in all.

## 15. Round 57: how many coefficients the needle needs, the shape of the cutoff, step 2 as decay of correlations

Pasted note (下面是一点想法): (a) the width of the step-0 cutoff depends on how many coefficients the needle needs; if
it needs only the first M = C√K, the cutoff must live on those M coordinates, the transition (≳ 0.25 √K/α) no
longer fits in that subtorus once K ≳ 2·10⁴ C² α⁴, and the tilts are captured much earlier (√K log K ≳ 2500 C α³);
proposed test: a_n = n^{iτ0} for n ≤ M, random above; proposed fix if C√K: a local cap Φ̃ = Φ − ψ (Φ − c)₊ with
c = (1 + δ) E Φ, δ ~ α²/√K, transition width O(1). (b) Write step 2 as a tilted mean,
E_λ[χ² Q_arith] ≤ C E_λ[χ² Σ abs(Y)²], not pointwise. (c) Read Q_arith as discrete-minus-continuous sampling of
abs(Ŷ)² at u = log n, i.e. as decay of cross-piece correlations of Y; measure the correlation function. (d) 4Q is
loose near templates; measure along the path out of the needle where Q_arith returns to the random level.
Scripts rs_partialneedle.py, rs_ycorr.py, rs_needleflank.py quad; outputs partial_needle.txt, ycorr.txt,
needle_flank_quad.txt. α = 1.06, τ0 = t − dK.

15.1 (a) The needle needs nearly all coefficients [Numerics]. Fraction of the full excess of PE/n_z kept when the
needle phases are used on n ≤ M only (random above; 3 draws; noise about ±9%, ±7%, ±3% of the full excess at
K = 126, 199, 399):

| | K = 126 | 199 | 399 |
|---|---|---|---|
| M ≈ 2√K, d = 0.5 / d = 4 | 25% / −15% | 7% / 8% | 14% / 12% |
| M ≈ 4√K, d = 0.5 / d = 4 | 21% / 10% | 25% / 12% | 26% / 10% |
| M = 0.4 K, d = 0.5 / d = 4 | 21% / 2% | 40% / 14% | 19% / 21% |
| M = 0.6 K, d = 0.5 / d = 4 | 37% / 28% | 38% / 24% | 45% / 25% |

With the needle phases on n > M only (random head, M = 2√K and 0.2 K): −20% to +8%, i.e. gone. At fixed M/√K the
kept fraction does not grow with K, so the needle is not carried by C√K coefficients. The reading: the head
(n ≲ u/2π, u = τ − τ0) makes the collapse to ζ(½ + iu); the tail must cancel (by Titchmarsh 4.11 the template tail
Σ_{M<n≤K} n^{−1/2−iu} is O(√K/u)), and random tail phases replace that cancellation by noise of variance
log(K/M), enough to undo most of the alignment. Q_arith/Q_cont of these partial needles is at the random level
too. So a needle neighbourhood constrains essentially all K coordinates; its volume is e^{−cK}, and the estimate
of §14.3 (tilts captured only for log K ≳ 10⁴ α³) stands. Configurations with a template head and some other quiet
tail are not ruled out by this test; the cutoff should therefore be defined by the overlap of the head with the
template family (R′), with M a fixed fraction of K covering n ≤ u/2π for the relevant d (0.1–0.8 K, since
needles need u/2π < K/1.25, i.e. d ≲ 5): then the transition fits (the note's condition M ≳ 0.006 K/α²), the cut
set has measure e^{−cM}, and head-aligned configurations with random tails are cut as well, which costs nothing.

15.2 The local cap of the note [Argument]. Φ̃ = Φ − ψ (Φ − c)₊ has ∇Φ̃ = ∇Φ on {Φ ≤ c}, ∇Φ̃ = 0 on {ψ = 1, Φ > c}, and
abs(∇Φ̃)² ≤ 2(1 − ψ)² abs(∇Φ)² + 2(Φ − c)₊² abs(∇ψ)² in the transition, where Φ̃ ≥ c. The cutoff term needs
abs(∇ψ) ≲ √(b c)/(2(Φ − c)₊); if (Φ − c)₊ is a few standard deviations of Φ, abs(∇ψ) ≲ 2α suffices, as the note
says. One correction: under the tilts Herbst uses, the typical Φ sits λ Var(Φ) ≈ 2 Var(Φ)/b ≈ 0.9% (α = 1, K = 69) above
E Φ everywhere, which for large K is many standard deviations; with δ ~ α²/√K the cap then sits below the tilted
level, (Φ − c)₊ ≈ 0.006 K m/α², and the transition needs width ≳ √K/(1650 α³); with δ fixed above the tilted level
the capped set attracts the tilts once λ δ E Φ beats its volume. With the volume e^{−cM}, M ∝ K, of 15.1 neither
matters: the multiplicative cutoff χΦ already works (Φ̃ = 0 on the cut set, no attraction; transition
0.25–0.35 √K/α inside a subtorus of diameter π√M). The cap stays an alternative if some template family with
o(K) essential coordinates turns up. Also: on {ψ = 1, Φ ≤ c} (templates with low energy, e.g. α = 1.5, d = 0.5,
PE/n_z ≈ 0.5, R up to 4.5× random at K = 399) the uncapped inequality is needed; pointwise it fails, in the
tilted mean these configurations carry no weight.

15.3 (b) adopted. Step 2: for 0 ≤ λ < 2/b, E_λ[χ² Q_arith] ≤ C E_λ[χ² Σ_p abs(Y_p)²] (pairs merged as in Lemma C),
with χ the head-overlap cutoff of 15.1. Pointwise it is probably false (Bohr-type or other structured points); the
mean is what Herbst uses, and the data below are of that kind.

15.4 (c) measured. Split A_n = Σ_J A_n^{(J)} by pieces, M_{JJ'} = Σ_n A_n^{(J)} conj(A_n^{(J')})/n (so Q = Σ M_{JJ'}),
C(D) = Σ_{abs(J−J')=D} Re M_{JJ'}:
- random phases: C(D)/C(0) = 0 ± 0.02 at every D ≥ 1 (all n) and 0 ± 0.05 (n ≤ 3); the total Σ_{D≥1} C(D)/C(0) is
  −0.13 ± 0.08, +0.17 ± 0.26, +0.11 ± 0.34 at K = 69, 126, 399 (n ≤ 3: +0.36, −0.24, +0.03, sd 0.4–1.0). The
  correlations die within one piece, and the sum does not grow with K;
- needles: a plateau, C(D)/C(0) ≈ 0.03–0.13 (all n) and 0.1–0.4 (n ≤ 3) out to D ≈ 80 pieces; totals 1.65, 2.82,
  12.9 (d = 0.5) and 0.30, 0.84, 2.40 (d = 4) at K = 69, 126, 399; n ≤ 3: up to 41.7.
So step 2 is "no plateau away from templates": the cross-piece correlations of the gradient field must stay
summable. The note's mechanism is confirmed: a smooth abs(Ŷ)² (no long-range coherence of Y) makes the sampling
at u = log n agree with the integral, and the plateau, carried by n ≤ 3, is exactly what a template produces.

15.5 (d) measured (K = 199, α = 1.06, d = 0.5, needle displaced by η per phase): Q_arith/Q_cont = 7.2, 1.8, 0.75, 0.43,
0.19, 0.28, −0.06 at η = 0, 0.05, 0.1, 0.2, 0.3, 0.5, 1; the excess of PE/n_z over random is 0.49, 0.48, 0.46, 0.27,
0.17, 0.09, 0.04; abs(∇PE)²/(4Q) = 0.04, 0.16, 0.29, 0.46, 0.40, 0.48, 0.38. So Q_arith returns to the random level
at η ≈ 0.1–0.2, before the energy excess (η ≈ 0.3), and the 4Q bound is loose only for η < 0.1. A transition placed
where the excess has decayed (η ≳ 0.3) sees Q_arith at the random level: there the step-2 bound is not stronger
than needed. (d = 4 at this K has Q_arith/Q_cont = 0.6 at the centre and is random from η = 0.1 on.)

## 16. Round 58: why the gradient correlations decay, what unit modulus does, and the multiplicative modes

Pasted heuristic (启发式): (1) a → −a leaves the zeros (C0 aside) and the gradient field unchanged, so in a chaos
expansion only even orders occur and the lowest cross-piece term is ∝ r(Δ)², summable for the continuous part of
the spectrum; (2) small n are isolated spectral lines with non-decaying covariance; in second order a line gives a
non-oscillating part ∝ Var(abs(a_n)²), zero for unimodular coefficients and ≍ ζ(2)/(2H_K²) per distance for complex
Gaussian ones, plus oscillating a_n² parts with bounded geometric sums; (3) what remains are resonances, where
phases locked by a template make a plateau. Proposed test: complex Gaussian coefficients should give a
non-decaying positive tail growing with K. Implications: step 2 cannot be done in the Gaussian approximation; a
proof should condition on the small-n coefficients exactly. Scripts rs_ycorr2.py, rs_resmode.py; outputs
ycorr2.txt, resmode.txt.

16.1 The test [Numerics]. Cross-piece sum of the gradient field, Σ_{D≥1} C(D)/C(0) (rs_ycorr.py statistic), and the
energy variance ratio ρ_E = Var(PE)/Σ_J Var_local(abs(W̃_J)²) (≈ 1 for independent pieces), α = 1.06:

| law | K = 69: C-sum, ρ_E | K = 126 | K = 399 |
|---|---|---|---|
| unimodular | −0.01, 1.52 | +0.06, 1.20 | −0.08, 0.93 |
| complex Gaussian | +0.08, 3.77 | −0.13, 5.84 | −0.12, 12.68 |
| Gaussian for n ≤ 3 only | +0.11, 2.76 | −0.01, 2.12 | +0.19, 10.15 |
| Gaussian for n > 3 only | −0.09, 1.20 | −0.02, 0.56 | −0.14, 1.00 |
| K ζ(2)/H_K² | 4.89 | 7.06 | 15.22 |

(C-sums have sd 0.1–0.3; ρ_E from 30, 16, 6 configurations.) sd(PE)/mean(PE): unimodular 0.155, 0.097, 0.050
(∝ K^{−1/2}), Gaussian 0.245, 0.224, 0.194 (flat).
- The energy: the mechanism of (2) is there, with the predicted size: ρ_E − 1 = (0.57, 0.69, 0.77) · K ζ(2)/H_K² for
  Gaussian coefficients, n ≤ 3 carries 78% of it at K = 399 (prediction 1.36/1.645 = 83%), and unit modulus removes
  it (ρ_E ≈ 1, sd(PE) ∝ √K). So abs(a_n) = 1 is what keeps the piece energies independent, which the volume and
  Herbst arguments rely on.
- The gradient: no tail for any law. Reason [Lemma, elementary]: for a smooth function X of the phases,
  ∂_{φ_n} X has zero mean in φ_n, so in E[∂_n X_J ∂_n X_{J'}] = Σ_{j} j_n² X̂_{J,j} conj(X̂_{J',j}) only modes with
  j_n ≠ 0 occur, and by stationarity X̂_{J,j} = e^{−i Σ_m j_m ψ_m(τ_J)} ξ_j, ψ_m(τ) = θ(τ) − τ log m. Each term carries
  e^{−i Σ_m j_m ω_m (τ_J − τ_{J'})} and oscillates in the piece distance unless Σ_m j_m ω_m = 0. Amplitude
  fluctuations of a line (the j = 0 part) cannot enter, whatever the law. So the fast decay of the gradient
  correlations comes from the derivative, not from unit modulus; (2) holds for energy-type statistics.
- Consequence for (1) of the implications: the Gaussian approximation is wrong for the global fluctuations of the
  energy (by a factor ≍ K/H_K² in Var(PE)), right for the gradient correlations. A proof has to keep the small-n
  coefficients exactly unimodular, as the note says.

16.2 The non-oscillating modes are arithmetic [Lemma, elementary; size Argument]. Σ_m j_m ω_m = 0 for every θ' iff
Σ_m j_m = 0 and Π_m m^{j_m} = 1; then Σ_m j_m ψ_m(τ) ≡ 0 exactly, the mode is the same in every piece. Examples:
φ₁ + φ₄ − 2φ₂ (1·4 = 2·2), φ₁ + φ₆ − φ₂ − φ₃ (1·6 = 2·3); in general φ_n − Σ_p v_p(n) φ_p − (1 − Σ_p v_p(n)) φ₁ for
every composite n, so there are K − π(K) − 1 independent ones. They are the off-diagonal terms mn = kl of the fourth
moment of a Dirichlet polynomial, and all of them vanish for completely multiplicative phases, in particular at the
templates a_n = n^{iτ0}: this is how a template locks the pieces. For random unimodular phases they are uniform,
but shared by all pieces, the unimodular analogue of the shared amplitude in (2). Heuristic size: the mode
(1, 2, 4) enters a local statistic with weight ≈ Π (relative amplitude)^{abs(j_m)} = 1/(4H_K²), so the shared part
of PE/n_z is ≈ ±1/(4H_K²) and the cross-piece sum of the gradient gets a tail ≈ c K/H_K⁴. Measured: paired
configurations differing only in Θ = φ₁ + φ₄ − 2φ₂ (or φ₁ + φ₆ − φ₂ − φ₃) by π change PE/n_z by −0.013 ± 0.017,
−0.009 ± 0.021 (K = 126) and +0.004 ± 0.022, −0.029 ± 0.022 (K = 199), a non-resonant control by +0.013 ± 0.020,
+0.013 ± 0.021; the heuristic predicts ≈ 0.017, so the test cannot decide. Random completely multiplicative
coefficients (all these modes zero at once) behaved like independent ones in Rounds 43 and 52 [Round 59: only in
the statistics tested there, the low-piece share and the gradient ratio; their energy level is 1.24–1.40 times
higher, §17.2]. The gradient sums
(16.1) show no growth up to K = 399, where c K/H_K⁴ ≈ 0.2 c. So at accessible K the arithmetic modes are invisible;
if c > 0 they make a coherent part of the gradient that breaks the self-bounding inequality only for very large K
(about K ≳ 4000 α² H_K⁶ with b ≈ 270 α² m), the same kind of asymptotic threat as the needles.

16.3 For the proof of step 2. Agreed with the note: condition on the small-n coefficients (n ≤ n₀) and treat them
exactly as unit complex numbers, Gaussian-type approximation only for n > n₀. Additions: (i) the decay of the
gradient correlations is a derivative effect, so the large-n part gives oscillating sums for any rotation-invariant
law; (ii) the single-line resonances k ω_n λ ∈ 2πℤ and the two-line ones log(m/n) λ ∈ 2πℤ depend on the piece length
λ, which the method can choose to avoid them; (iii) the arithmetic modes of 16.2 are exactly resonant and shared by
all pieces; with the small-n phases conditioned on, the low-order ones become deterministic shared terms, and
their size has to be bounded explicitly. [Round 59: the parenthesis that stood here, "they are what the template
cutoff removes when they all vanish", was wrong. They vanish on the whole multiplicative subtorus, which contains ζ
and all its windows; the cutoff removes only the needle arc of the template curve. §17.]

## 17. Round 59: the multiplicative subtorus, which contains ζ

Pasted note (一个要紧的观察): ζ's coefficients a_n = 1, and every shift of its window (a_n = n^{−is} up to a global
phase), are completely multiplicative, so all the invariants of §16.2 vanish there, as at the templates. Hence
(1) whatever they do cannot be cut out; (2) on that subtorus they are constant, so their effect there is a uniform
offset of the energy, which may be harmless; (3) the argument could be done on the multiplicative torus itself
(Steinhaus model, Kronecker–Weyl, dimension π(K)). Requested: 300 paired configurations for one multiplicative
combination, and about 300 random completely multiplicative against 300 independent configurations at K = 126
(mean and variance of PE/n₀). Added: ζ's own windows, and the gradient in the prime coordinates. Scripts
rs_multcompare.py, rs_resmode.py, rs_zetawin.py, rs_multgrad.py; outputs multcompare.txt, resmode300.txt,
zetawin.txt, multgrad.txt.

17.1 The subtorus and its offset [Lemma, elementary]. Let Λ = {j ∈ ℤ^K : Σ_n j_n = 0, Π_n n^{j_n} = 1}, the
non-oscillating modes of §16.2. The map (ψ, (φ_p)_{p≤K}) ↦ φ_n = ψ + Σ_p v_p(n) φ_p has as image the torus T_× of
completely multiplicative phases times a global phase (dimension π(K) + 1), and e^{ij·φ} is constant on T_× iff
j ∈ Λ. Λ is the kernel of a map into a free group, hence saturated, so T_× = Λ^⊥ is exactly the set where all
multiplicative invariants vanish. It contains ζ (a_n = 1), its window shifts, and the template curve a_n = n^{iτ0}.
With the stationarity of §16.1, X_J(φ) = X(φ + ψ(τ_J)) for the piece energies X_J = abs(W̃_J)², so

  PE = K Σ_{j∈Λ} X̂_j e^{ij·φ} + Σ_{j∉Λ} X̂_j e^{ij·φ} D(ω_j),   abs(D(ω)) ≤ min(K, 1/abs(sin(λω/2))),

with ω_j = Σ_m j_m ω_m, up to the slow drift of θ′ and C0 across the window. The first part depends on the
invariants only, so it is constant on every coset of Λ^⊥ (this is (2) in exact form), and averaging over Λ^⊥
removes all other characters:

  E_{Λ^⊥} PE − E_{T^K} PE = K Σ_{j∈Λ∖0} X̂_j

(the class measured below fixes a_1 = 1 instead of averaging ψ, which adds only global-phase harmonics with bounded
sums D). So the offset on the subtorus is the non-oscillating Fourier mass of the piece energy. The threat of
§16.2, a cross-piece plateau of the gradient, is a different functional of the same coefficients,
Σ_{j∈Λ∖0} abs(j)² abs(X̂_j)² per pair of pieces; and on T^K the first part has variance K² Σ_{Λ∖0} abs(X̂_j)², which
raises ρ_E by K Σ_{Λ∖0} abs(X̂_j)²/Var(X_J).

17.2 The energy levels [Numerics]. Steinhaus coefficients (a_p uniform, a_n = Π_p a_p^{v_p(n)}, a_1 = 1) against
independent uniform phases, same windows and pieces, 400, 400, 300 configurations per class; ζ's own windows: two
disjoint windows for each K = 90 … 159 (140 windows, mean K 124, each with its own model). n_z = zeros with
abs(Im ρ) < 2/L, n₀ = the θ-count of the window; the class means have standard errors ≤ 0.007.

| | K = 40 | 69 | 126 | ζ, K = 90–159 |
|---|---|---|---|---|
| real-zero fraction, indep / mult | 0.680 / 0.789 | 0.668 / 0.773 | 0.657 / 0.762 | 1.000 |
| PE/n₀ at α = 1.06, indep / mult | 0.656 / 0.865 | 0.638 / 0.869 | 0.617 / 0.863 | 0.811 ± 0.006 |
| PE/n₀ at α = 1.5, indep / mult | 0.596 / 0.732 | 0.597 / 0.726 | 0.583 / 0.721 | 0.749 ± 0.005 |
| PE/n_z at α = 1.06, indep / mult | 0.852 / 0.937 | 0.845 / 0.954 | 0.833 / 0.959 | 0.811 |
| PE/n_z at α = 1.5, indep / mult | 0.818 / 0.844 | 0.835 / 0.853 | 0.830 / 0.857 | 0.749 |
| E PE, mult over indep, α = 1.06 / 1.5 | 1.32 / 1.23 | 1.36 / 1.22 | 1.40 / 1.24 | |

Spread of PE/n_z per configuration: indep 0.142, 0.100, 0.077, mult 0.146, 0.113, 0.087 (both ∝ K^{−1/2}), ζ windows
0.065; ρ_E 0.97–1.12 (indep) and 0.87–1.14 (mult).
- The offset is real and of fixed relative size: on the subtorus E PE is 1.32–1.40 times the T^K mean at α = 1.06
  and 1.22–1.24 at α = 1.5. In n₀ units the subtorus level does not move with K; the slow rise of the ratio at
  α = 1.06 is the T^K level falling with its real-zero fraction (towards 1/√3, LEDGER §4).
- It has two parts: more zeros near the line (n_z/n₀ = 0.90–0.92 against 0.74–0.77) and more energy per such zero
  (+10–15% at α = 1.06, +2–3% at α = 1.5). Both classes have the same covariance (E a_m ā_n = δ_mn), so the Rice
  formula gives them the same real-zero fraction; the +0.105 at every K is a higher-moment effect (on the subtorus
  E abs(f)⁴ ≍ (log K)⁴, against 2H_K² for independent phases).
- ζ's windows have every zero on the line. In n₀ units ζ is at the subtorus level (0.811 against 0.863; 0.749
  against 0.721), 1.31 and 1.28 times the T^K level; per zero on the line it is the quietest of the three (0.811
  against 0.833 and 0.959; 0.749 against 0.830 and 0.857). So ζ's excess over T^K is its zero count (all n₀ zeros
  on the line, where a random point of T^K has three quarters of them), not more energy per zero; given the count
  the weight decouples (Round 55), and per zero ζ is at the T^K level or below. No trend over K = 90–159 (0.809 and
  0.813 for the two halves) or with the phase p of C0 (0.803, 0.819); the single windows at K = 40, 69, 126 (0.850,
  0.795, 0.727) lie in the spread.
- One mode (K = 126, α = 1.06, 300 pairs, Θ = φ₁ + φ₄ − 2φ₂ set to 0 or π, the rest random): ΔPE/n_z =
  −0.0035 ± 0.0064, difference of the gradient along the unit mode direction +24.9 ± 26.9. If c₁ e^{iΘ} + c.c. is
  the first harmonic of PE in Θ (c₁ = K X̂_j for this j ∈ Λ), the first number is 4 Re c₁/n_z and the second
  −4√6 Im c₁, so Re c₁ = (−0.0009 ± 0.0016) n_z and Im c₁ = (−0.0035 ± 0.0038) n_z (n_z ≈ 720). This mode adds
  2 Re c₁ ≈ 0 to the offset and has abs(c₁) ≲ 0.012 n_z; the §16.2 heuristic abs(c₁) ≈ n_z/(8H_K²) ≈ 0.004 n_z is
  neither confirmed nor excluded.
- How the offset is spread [Argument]. Σ_{Λ∖0} X̂_j = 0.40 X̂₀ (α = 1.06, K = 126), while ρ_E − 1 = −0.03 … 0.12
  (± 0.08) at K = 40 … 126 bounds K Σ_{Λ∖0} abs(X̂_j)² by about 0.2 Var(X_J) ≈ 0.25 X̂₀² (sd(PE)/E PE = 0.097 at
  K = 126 with ρ_E ≈ 1 gives Var(X_J) ≈ 1.2 X̂₀²). By Cauchy–Schwarz, (Σ X̂_j)² ≤ N Σ abs(X̂_j)², the offset is
  carried by at least N ≈ 0.16 K/0.25 ≈ K/2 points of Λ: a collective effect of many multiplicative combinations,
  not of the low ones (consistent with the null for 1·4 = 2·2).

17.3 The gradient in the prime coordinates [Numerics]. On Λ^⊥ the coordinates are the prime phases; by the chain
rule the gradient there is V g, V_pn = v_p(n). At random points of the subtorus (150 per height):

| | K = 40 | 69 | 126 |
|---|---|---|---|
| E abs(Vg)²/E abs(g)², α = 1.06 / 1.5 | 0.59 / 0.55 | 0.50 / 0.57 | 0.50 / 0.48 |
| abs(Vg)² over its value for uncorrelated g_n | 0.26 / 0.21 | 0.19 / 0.20 | 0.17 / 0.16 |
| R_× = abs(Vg)²/(α² m PE), mean, α = 1.06 / 1.5 | 83 / 119 | 90 / 157 | 99 / 143 |
| R on T^K at random phases, mean, α = 1.06 / 1.5 | 141 / 191 | 159 / 214 | 172 / 199 |

The uncorrelated value Σ_n (Σ_p v_p(n)²) g_n² is 2.3–3.1 times abs(g)²; p = 2, 3 carry 51–60% of abs(Vg)². The
components of g on the multiples of a prime cancel by a factor 4–6, more as K grows, and the gradient in the prime
coordinates is about half the full gradient at the same point; R_×/R = 0.57–0.73. I expected the opposite, a
factor log log K from Σ_p 1/p; that is the uncorrelated value, and the subtorus does not behave like it.

17.4 What it means for the plan [Argument].
- (1) holds, and §16.3(iii) was wrong: the cutoff χ removes the needle arc of the template curve (head overlap,
  §15.1); Λ^⊥ contains ζ and all its windows and is not to be cut.
- (2) holds in the exact form of 17.1, and ζ shares it: in n₀ units ζ carries 1.3 times the T^K mean, flat in K.
  For the argument on T^K this is a constant. The tilts cannot be drawn to a neighbourhood of Λ^⊥ (codimension
  K − π(K) − 1, excess y ≈ 0.3 per zero and not growing; the criterion of §14.3 would need
  y²/(8 · 270 α² (0.83 + y/4)) ≈ 5·10⁻⁵/α² to exceed log(π/η), i.e. a neighbourhood that is practically the
  whole torus), and the volume argument bounds PE by C n₀ at every point of {χ > 0}, the subtorus included, with
  a C far above 1.4. That bound needs no typicality of ζ, and the bridge of step 4 (§10–11) uses none either, so
  Kronecker–Weyl is not needed. (ζ's windows are points of Λ^⊥, but over the range 4πK of one K they
  equidistribute only for characters of small order; the Steinhaus measure describes ζ through few-prime
  statistics only.)
- What is left of the §16.2 threat is the gradient plateau. By 17.2 the Λ-mass is spread over ≳ K/2 points with
  squares ≲ 0.25 X̂₀²/K in all; if this holds for larger K, the coherent gradient K² Σ_{Λ∖0} abs(j)² abs(X̂_j)² stays
  below b K X̂₀ as long as the carrying modes have abs(j)² ≪ b/(0.25 X̂₀) ≈ 1300 α² (b ≈ 270 α² m, X̂₀ ≈ 0.83 m).
  The test is ρ_E, and the gradient C-sum of §15.4, at larger K: a growing K Σ abs(X̂_j)² shows there first [Open].
  [Round 60: order abs(j)² ≈ 6–8 at K = 69 … 399 and the spreading measured directly, §18.3–18.7; a weak C-sum and
  ρ_E signal at K = 399 is not explained by these relations, §18.6.]
- (3) as an alternative: on Λ^⊥ every nonconstant character oscillates along the window (the mode k = (k₀, k_p)
  has frequency k₀θ′ − Σ_p k_p log p, which vanishes identically only for k = 0, by the variation of θ′ and the
  linear independence of the log p), so there are no shared modes at all; the dimension is π(K) + 1; and by 17.3
  the self-bounding constant is smaller. Two costs: the Gaussian inputs of step 1 (C1, C2 of step1_lemma.md) are
  statements about T^K and fail on Λ^⊥ (the real-zero fraction alone is off by 0.105 from what the common
  covariance gives), and the templates lie inside Λ^⊥ with codimension π(K): with volume e^{−π(K) log(π/η)} and
  b_× ≈ 0.6 b, the §14.3 criterion puts the capture of the tilts at log K ≈ 80 α^{1.5} instead of 10⁴ α³, so the
  cutoff has real work to do. Choice: steps 1–3 stay on T^K, where the Gaussian tools are, and Λ^⊥ serves as the
  bookkeeping of 17.1 for the shared modes in step 2.

## 18. Round 60: which multiplicative combinations carry the offset

Pasted note (三个建议): agrees with 17.4 (1), and checks (2) by orders of magnitude: the excess ≈ 0.3 n₀ times
λ* ≈ 2/(270 α² m) is ≈ 0.002 K/α², the tube around Λ^⊥ costs ≈ (K − π(K)) log(π/r) ≈ 2K at r ≈ 0.4; both ∝ K,
the first a thousand times smaller, unlike a needle, whose excess grows with K. Suggestions: (i) report both
normalizations (per n₀ and per zero near the line); (ii) perturb random completely multiplicative phases by
independent N(0, r²) and read the order abs(j)² of the carrying combinations from the decay e^{−abs(j)² r²/2},
at K = 69, 126, 399; (iii) make the phases multiplicative on n ≤ M only and independent above, to see where the
offset lives. Together with the K = 399 measurements planned in 17.4. Scripts rs_multperturb.py, rs_multhead.py,
rs_phasevel.py (rs_piecestate.compute got the option quad = "Y": only Y and the points); outputs
multperturb_69.txt, multperturb_126.txt, multperturb_199.txt, multperturb_399.txt, multhead_69.txt,
multhead_126.txt, multhead_199.txt, phasevel.txt.

18.1 Two normalizations [correction]. The note read the per-zero values of 17.2 as ζ 0.811, multiplicative 0.833,
independent 0.959, and concluded that the offset is the zero count and that multiplicative phases align less per
zero. The values are swapped (my report did not label them): per zero near the line, independent 0.833,
multiplicative 0.959, ζ 0.811 at K = 126, α = 1.06 (0.830, 0.857, 0.749 at α = 1.5). So on the subtorus both
parts contribute, the count (n_z/n₀ ×1.21 at α = 1.06, ×1.20 at α = 1.5) and the energy per zero (×1.15, ×1.03);
the note's reading holds for ζ, whose excess over T^K is the count alone. Both normalizations are given below.

18.2 The coefficients of Λ are real [Lemma, up to the drift inside a piece]. With φ′ = φ + ψ(τ_J) the local
function of piece J is F_J(u) = 2 Re(e^{iuθ′} Σ_n e^{iφ′_n} n^{−1/2−iu}) + C0. Replacing φ′ by −φ′ and u by −u
gives 2 Re(conj(e^{iuθ′} Σ_n e^{iφ′_n} n^{−1/2−iu})) + C0 = F_J(u): the zero set is mirrored (x + iy ↦ −x ∓ iy),
and since the window G_J is even and w is real, W̃_J goes to its conjugate and X_J = abs(W̃_J)² is unchanged. So
X(−φ′) = X(φ′), hence X̂_{−j} = X̂_j, and X real gives X̂_{−j} = conj(X̂_j): X̂_j is real. For j ∈ Λ the coefficient is
the same in every piece (j·ψ(τ_J) = 0). Broken only by θ″u²/2 ≤ λ²/(8t) and by the change of C0 across a piece.
Consequences: the offset 17.1 is the plain sum of real coefficients, and in the single-mode test the imaginary
part of c₁ should vanish; measured −0.0035 ± 0.0038 (in units of n_z). The real part, −0.0009 ± 0.0016, is 2.3
standard errors below the §16.2 heuristic for this mode (c₁ ≈ 0.0028 n_z if every relation carried the weight
1/N with the measured total), and 18.4 shows why: the smallest relations carry nothing.

18.3 The order of the carrying combinations [Numerics]. offset(r)/offset(0) on paired paths (120 bases and 240
independent references per height; bootstrap errors 0.02–0.03 at K = 126, 0.03–0.06 at K = 69):

| r | 0.05 | 0.1 | 0.15 | 0.2 | 0.3 | 0.45 | 0.7 | 1.0 |
|---|---|---|---|---|---|---|---|---|
| K = 69, α = 1.06 | 1.00 | 0.99 | 0.94 | 0.88 | 0.76 | 0.52 | 0.23 | 0.08 |
| K = 126, α = 1.06 | 0.99 | 0.98 | 0.94 | 0.88 | 0.73 | 0.49 | 0.26 | 0.06 |
| K = 199, α = 1.06 (60 bases, 120 references) | | | 0.95 | | 0.74 | 0.49 | 0.24 | |
| K = 69, α = 1.5 | 0.97 | 0.89 | 0.84 | 0.78 | 0.72 | 0.48 | 0.23 | 0.02 |
| K = 126, α = 1.5 | 0.99 | 0.98 | 0.90 | 0.80 | 0.59 | 0.42 | 0.25 | 0.12 |
| K = 199, α = 1.5 | | | 0.84 | | 0.66 | 0.39 | 0.23 | |

One Gaussian e^{−s r²/2} fits α = 1.06 with s = 6.0, 6.5, 6.5 (K = 69, 126, 199); two terms put 40–50% at s = 4
and the rest at s = 8–10. At α = 1.5 one term gives s = 7.5, 7.5, 8.0, two terms 65–80% at s = 4–6 and 20–35% at
s ≈ 30. At K = 399 (40 paths, 100 references) the ratio is 0.853, 0.616, 0.415 at r = 0.2, 0.35, 0.5 for
α = 1.06 (± 0.03; s ≈ 7.5 ± 0.5) and 0.80, 0.63, 0.37 for α = 1.5 (s ≈ 8). In Λ
abs(j)² is even (Σ j_n = 0) and at least 4: 4 for ab = cd with four different numbers, 6 for a² = bc and for
abc = def. So the offset is carried by the lowest relations, the off-diagonal terms of the fourth and sixth
moments, and their order does not move between K = 69 and 199 and creeps up only a little at K = 399. The
real-zero excess decays at the same rate
(K = 126: 0.107, 0.073, 0.052, 0.028, 0.011 at r = 0, 0.3, 0.45, 0.7, 1), and so do both parts of the energy
offset (n_z/n₀ 0.900 → 0.757 and PE/n_z 0.959 → 0.839 from r = 0 to 1; independent 0.741, 0.836).

18.4 Where the carriers live [Numerics]. share(M) = offset(M)/offset(K), 120 paired draws per height:

| M/K | 0.05 | 0.1 | 0.2 | 0.35 | 0.5 | 0.75 |
|---|---|---|---|---|---|---|
| K = 69, α = 1.06 (M = 3, 7, 14, 24, 34, 52) | −0.01 | −0.07 | +0.12 | +0.40 | +0.50 | +0.82 |
| K = 126, α = 1.06 | −0.08 | +0.04 | +0.17 | +0.37 | +0.56 | +0.82 |
| K = 199, α = 1.06 (60 draws) | | +0.05 | +0.13 | +0.42 | +0.58 | |
| K = 126, α = 1.5 | −0.17 | −0.11 | +0.05 | +0.19 | +0.39 | +0.72 |
| K = 199, α = 1.5 | | −0.03 | +0.10 | +0.33 | +0.48 | |
| K = 126: rank of Λ on [1, M] | 0.02 | 0.06 | 0.16 | 0.31 | 0.46 | 0.73 |
| K = 126: relations ab = cd within [1, M], weight 1/N | 0.03 | 0.10 | 0.24 | 0.41 | 0.57 | 0.79 |
| the same without N < 16 | 0.00 | 0.04 | 0.17 | 0.36 | 0.54 | 0.78 |
| K = 126: relations ab = cd within [1, M], counted | 0.00 | 0.00 | 0.02 | 0.08 | 0.19 | 0.49 |

Errors 0.03–0.05 at α = 1.06, 0.05–0.09 at α = 1.5. The share grows steadily with M/K (the note's second case):
the offset is spread over relations of all sizes and is not held by the first coefficients. At the three heights
the share is nearly a function of M/K alone: about 0 at M/K = 0.1, 0.14 at 0.2, 0.40 at 0.35, 0.55 at 0.5, 0.82
at 0.75. Against the relations ab = cd weighted by 1/N (the §16.2 weight, the product of the relative amplitudes),
with those below a cut N_min left out, the best cut is N_min = 8, 16, 32 at K = 69, 126, 199 (χ² 5.4, 6.0, 4.9 for
6, 6, 4 points; a fixed N_min = 16 gives 12.3, 6.0, 14.4), i.e. N_min ≈ K/6 to K/9: relations whose numbers are
all below about K/7 carry nothing. The very smallest ones (1·4 = 2·2, 1·6 = 2·3, …) even carry a little less
(−7 ± 5% at M = 7, K = 69; −8 ± 4% at M = 6, K = 126; −17 ± 6% at α = 1.5), as the single-mode test found (18.2).
Counting relations with equal weights is ruled out. With a multiplicative head the real-zero fraction first falls
(0.657 → 0.621 at M = 13, K = 126; 0.649 → 0.607 at M = 20, K = 199) and rises only from M ≈ K/3 on: here too the
small relations act the other way.

18.5 The real-zero fraction and the drift of arg f [Lemma, up to boundary terms; Numerics; Heuristic]. For every
a the zero count of F in a wide strip over the window is n₀ (above the line e^{−iθ}f* dominates, below it e^{iθ}f,
and far out both sums reduce to their n = 1 term). On the line F = 2 abs(f) cos Φ + C0 with Φ = θ + arg f, so
(C0 aside) the real zeros are ΔΦ/π plus the extra crossings where Φ turns back across a level. The argument
principle below the line gives Δ arg f = −2π N_>, N_> the number of zeros of Σ a_n n^{−s} in Re s > 1/2 at these
heights. Hence real fraction = 1 + v + e with v = −2N_>/n₀ and e ≥ 0. For Gaussian f, E (arg f)′ is minus the
spectral mean of log n, v ≈ −0.444 at K = 126. Measured (rs_phasevel.py, K = 126, 40 configurations per class; ζ:
10 windows, K = 120–129):

| | v | 1 + v | real fraction | e |
|---|---|---|---|---|
| independent | −0.433 | 0.568 | 0.658 | 0.091 |
| completely multiplicative | −0.397 | 0.603 | 0.761 | 0.158 |
| ζ | −0.355 | 0.645 | 1.000 | 0.355 |

So the partial sums have zeros right of the line in all three cases, ζ's included (0.18 n₀ in the window), and
complete multiplicativity lowers their number only a little (N_>/n₀ = 0.199 against 0.216). The zeros of F are
pushed onto the line by the extra crossings. Reading [Heuristic]: a zero of f at depth d below the line turns
arg f back by π over a stretch of length ≈ d. If d ≪ 1/θ′ this is a jump: cos Φ changes sign once and Φ makes the
π up afterwards, so no real zero of F is lost (two extra crossings per such zero). If d ≳ 1/θ′, θ wins, Φ only
slows down, and a
pair of real zeros becomes complex. Then real fraction = 1 − 2N_deep/n₀, and the shallow share of the zeros right
of the line is about 20% for independent phases, 40% for completely multiplicative ones and all of them for ζ. The
note's remark that the Euler product pushes zeros onto the line holds in this sense, and it is where the Gaussian
Kac–Rice inputs fail on the subtorus: v stays near its Gaussian value in both classes (−0.433 and −0.397 against
−0.444), the extra crossings do not. A direct measurement of the depths would test the reading.

18.6 The levels and the direct tests across K [Numerics]. α = 1.06 / α = 1.5:

| K | 69 | 126 | 199 | 399 |
|---|---|---|---|---|
| PE/n₀, subtorus | 0.861 / 0.746 | 0.863 / 0.716 | 0.846 / 0.720 | 0.839 / 0.689 |
| PE/n₀, T^K | 0.652 / 0.594 | 0.620 / 0.578 | 0.614 / 0.576 | 0.591 / 0.553 |
| ratio | 1.32 / 1.26 | 1.39 / 1.24 | 1.38 / 1.25 | 1.42 / 1.25 |
| ρ_E on T^K (240, 240, 120, 100 configurations) | 1.03 / 1.24 | 1.06 / 0.97 | 1.15 / 0.89 | 1.34 / 1.11 |
| gradient C-sum on T^K, α = 1.06 (60, 60, 50) | | +0.030 ± 0.035 | +0.021 ± 0.037 | +0.095 ± 0.037 |

(ρ_E has a standard error of about 0.14 ρ_E at 100 configurations.) Both levels fall slowly in n₀ units, the T^K
one faster (its zeros leave the line), so the ratio creeps up; per zero near the line the subtorus stays at
0.94–0.96 and T^K at 0.83–0.86. At K = 399 two statistics move at α = 1.06: the C-sum is 2.6 standard errors above
zero (with the 6 configurations of Round 57, +0.097 ± 0.035), and ρ_E is 1.34 ± 0.19. Constant (≈ 0.05) and ∝ K
(≈ 2.4·10⁻⁴ K) both fit the three C-sums. The level is 1/20 of the one at which the self-bounding inequality would
fail (C-sum ≈ b/(R α² m) ≈ 1.8), but the models of 18.7 give 10⁻⁴–10⁻³ here, so if it is real it does not come
from the low-order relations in the form measured above. Candidates: the near-resonances λω_n ∈ 2πℤ of §16.3(ii)
(n ≈ 0.29 K, 0.08 K, … for λ = 2√(2π)), whose coherence length in pieces grows like K; approximate relations
ab ≈ cd with abs(log(ab/cd)) < 2π/l, which look shared over a window of length l; or a bias of the statistic.
The profile C(D) at K = 399 separates these (a plateau to large D, a slow oscillation, or the nearest pieces
only) [Open].

18.7 What it means [Argument].
- (i) adopted (18.1), with the swapped values corrected. (ii) answered: the offset sits at abs(j)² ≈ 4–10
  (s = 6.0, 6.5, 6.5, 7.5 at K = 69, 126, 199, 399), far below the 1300 α² of 17.4. (iii) answered: it is spread
  over relations of all sizes, nearly as a function of M/K, with nothing below numbers of about K/7.
- The squares. In the 1/N model with the cut N_min ≈ K/7 of 18.4 (X̂_j = (κ/2) X̂₀/(N H_K²) for each relation
  ab = cd with N ≥ N_min, j and −j alike; κ = 0.97, 0.86, 0.73 at K = 69, 126, 199 from the offset), the sum of
  squares falls like 1/K (K T₂′ = 0.026, 0.022, 0.018 at K = 69, 126, 199 with T₂′ = Σ 1/(N² H_K⁴)). Then the
  Λ-part adds ≈ 0.005 to ρ_E and ≈ 10⁻⁴ to the C-sum, and the coherent gradient K² Σ abs(j)² X̂_j² stays a fixed
  small fraction of b K X̂₀ at every K: no plateau from these relations as long as the profile stays a function of
  M/K. A fixed cut (N_min = 16, disfavoured at K = 199: χ² 14.4 against 4.9) would give squares ∝ 1/H_K^{3–4} and a
  plateau reaching the limit near K ≈ 10⁸ (α = 1).
- The smallest relations (numbers ≤ 7) carry −7 ± 4% of the offset at K = 69 and 126, i.e. coefficients of about
  −0.005 X̂₀ each, at the edge of the single-mode test. If these do not decay, their coherent gradient grows like K²
  and passes the self-bounding allowance near K ≈ 10⁶, while their effect on PE itself stays below about 3% of the
  mean.
- For the proof: condition on the first n₀ coefficients and treat them exactly (§16.3). Relations inside the head
  become constants, bounded by the head's own offset (≤ 0.4 E PE in the data); relations with a number above n₀ have
  N > n₀. n₀ ≈ 16 removes the smallest relations; n₀ = K/log K would remove the plateau even in the fixed-cut model,
  with a volume cost n₀ log(π/r) = o(K). Step 2 then needs E[PE | head] ≤ C E PE for every head with χ > 0, and the
  tilted self-bounding inequality in the remaining phases, where the K = 399 hint of 18.6 has to be understood
  first.
- §17.4 assumed that the squares of the Λ-mass fall like 1/K; 18.4 supports it (cut ∝ K), with the two caveats
  above.

## 19. Round 61: the K = 399 signal, and two defects of the zero finder

Pasted note (建议; the user: 只是建议): (1) replicate the K = 399 signal with fresh seeds, at α = 1.06 and 1.5, since
one 2.6σ excursion among many statistics is not rare; (2) the candidates look different in C(D): a near-resonance
oscillates with a period set by k ω_n λ, approximate relations ab ≈ cd decay slowly over a wide range, a bias of the
statistic is a constant offset; (3) change the window constant c from 2 to 2.2 (Titchmarsh 4.11 needs l < 2πK/C
with C > 1, i.e. c < √(2π) ≈ 2.5): a resonance moves or vanishes, approximate relations stay; jackknife or split
halves for a bias; (4) before using a new zero scan, regression-test it on configurations with close pairs, since
a lost partner once made a false gradient. Scripts rs_scancheck.py, rs_newtoncheck.py, rs_csumprofile.py;
rs_piecestate.py changed (two-level scan, root_tol, active-set Newton); outputs scancheck.txt, newtoncheck.txt,
csumprofile_399.txt, csumprofile_399_c22.txt.

19.1 The two-level scan [Numerics]. f on the grid is (B ∘ b) Off with B_jn = n^{−i x_j} at the block starts
x_j = xs[128 j] and Off_nk = n^{−ikh}: one matrix product instead of len(xs)·K exponentials, 0.08 s instead of
5.8 s at K = 399. A detail that mattered: numpy's arange fills with the step (t + 0.004) − t, which at t = 10⁶
differs from 0.004 by a rounding error that adds up to 6·10⁻⁵ over the window, so h has to be xs[1] − xs[0]; with
h = 0.004 the scans disagreed by 6·10⁻⁵. With the right h, Z agrees to 7·10⁻¹², 3·10⁻¹¹, 8·10⁻¹¹, 3·10⁻¹⁰ at
K = 69, 126, 199, 399, and the sign-change and extremum sets are identical in all 160 configurations tested.

19.2 A defect of the old finder [Numerics; correction]. Comparing the scans showed real zeros with ordinary slopes
present in one list and absent from the other. Cause: a converged root has abs(F) at the rounding floor, about
10⁻¹⁶ t Σ abs(b_n) (θ and τ log n are of size t log t); at t = 10⁶ that is 10⁻⁹ … 1.5·10⁻⁸, and the acceptance
test abs(F) < 10⁻⁸ dropped roots at random. Old test against the new root_tol(t) = max(10⁻⁸, 10⁻¹² t):

| K | 69 | 126 | 199 | 399 |
|---|---|---|---|---|
| real zeros dropped by the old test | 0 of 20 218 | 0 of 27 528 | 1 of 35 264 | 811 of 79 264 (1.0%) |
| PE change, mean (largest) | 0 | 0 | −3·10⁻⁵ (−8·10⁻⁴) | −0.3% (−1.5%) |
| change of abs(∇PE)², mean (largest) | 0 | 0 | 2·10⁻⁷ | 0.45% (1.3%) |

So every K = 399 result before this round lost about 1% of its real zeros at random (Γ and b of §14.4, the needle
and partial-needle runs, ycorr and ycorr2, the K = 399 column of §18): PE low by 0.3% on average, the gradient
off by about half a percent. K ≤ 199 is not affected. The Model class used for K < 150 keeps abs(F) < 10⁻⁸, which is
safe there.

19.3 The Newton step [Numerics]. 30 full iterations over all ≈ 2800 candidates took 2.5 s at K = 399, and at
t = 10⁶ the step never falls below 10⁻¹² (it jitters at ≈ 5·10⁻¹⁰), so all 30 always ran. Now only candidates whose
last step exceeded max(10⁻⁹, 10⁻¹⁵ t) are iterated: zeros_fixed takes 0.59 s instead of 2.81 s at K = 399 (0.15
against 0.67 at K = 199). Regression on 40 configurations at each of K = 399 and 199 (six partner additions, i.e.
close pairs, among them): identical lists, positions within 4·10⁻⁸, PE within 7·10⁻¹⁰. Stability: with every b_n
multiplied by 1 + 10⁻¹⁰ ε (ε random unimodular) no list changes in these 80 configurations. One caveat from the scan
comparison of 19.1: in 3 of 30 configurations at K = 399 the two scans (new tolerance, full Newton) still gave lists
whose gradients differ by up to 18% while PE differs by 0.3%; those 30 had exactly three partner additions, so
these are probably nearly double roots, whose positions and 1/F′ are ill-conditioned at the rounding level. PE is
continuous through such a merger and the gradient is not; Lemma C of step 1 is what handles them.

19.4 The signal at K = 399, replicated [Numerics]. Fresh seeds, the fixed finder, 150 independent configurations
per run (rs_csumprofile.py):

| | c = 2 (λ = 5.01) | c = 2.2 (λ = 5.52) | Round 60 (old finder) |
|---|---|---|---|
| C-sum, α = 1.06 | +0.052 ± 0.024 | +0.102 ± 0.026 | +0.095 ± 0.037 |
| of which D > 80 | +0.046 ± 0.016 | +0.062 ± 0.017 | |
| C-sum, α = 1.5 | +0.018 ± 0.020 | +0.016 ± 0.017 | |
| across configurations, α = 1.06 / 1.5 | +0.011 ± 0.017 / −0.003 ± 0.012 | −0.004 ± 0.016 / +0.006 ± 0.012 | |
| ρ_E, α = 1.06 / 1.5 (± 0.16) | 1.40 / 1.39 | 1.27 / 1.33 | 1.34 / 1.11 |

C(D)/C(0) is within ± 0.002 at every D = 1 … 10, so there is no boundary effect between neighbouring pieces; the
excess sits at D ≳ 80 (c = 2) or spreads from D ≈ 10 (c = 2.2), with no visible oscillation. Readings:
- It replicates. At α = 1.06 the three C-sums combine to +0.08 ± 0.015; ρ_E is 1.3–1.4 at both α in all runs
  (combined 1.34 ± 0.09 and 1.28 ± 0.09). At K = 126 and 199 the C-sum was +0.030 ± 0.035 and +0.021 ± 0.037 and ρ_E
  1.06/0.97 and 1.15/0.89 (§18.6).
- It is not structure common to all configurations (the cross-configuration control is zero) and not a bias at
  piece boundaries (nothing at small D).
- It does not follow the piece length: with c = 2.2 the near-resonances move (k = 1: n = 114 → 128; k = 2 becomes
  coherent at n = 41) and the signal stays. So the λ-resonances are not its source. Of the three candidates the
  approximate relations remain, and one more: exact Λ-modes with larger squares than the model of 18.7. That model
  took the squares from signed sums (the offset and the head shares); Λ-coefficients of mixed sign would cancel in
  those and still add to ρ_E.
- Size. ρ_E − 1 ≈ 0.3 is a part of PE shared by all pieces with a standard deviation of about 3% of E PE; the
  C-sum ≈ 0.08 is about 1/20 of the level at which the self-bounding inequality fails (b/(R α² m) ≈ 1.8). Neither
  matters at K = 399; their growth does. At α = 1.06, ρ_E − 1 = 0.03, 0.06, 0.15, 0.34 and the C-sum 0.03, 0.02,
  0.08 at K = 69/126, 126, 199, 399: both are consistent with growth ∝ K, which would bring the C-sum to the limit
  near K ≈ 10⁴ [extrapolation from three points, Open].

19.5 Next [Open]. (a) Separate exact from approximate relations by cosets: points of one coset φ + Λ^⊥ (multiply
a_n by a random completely multiplicative unimodular function and a global phase) share the Λ-part exactly, while
every other character, near-resonant or not, is re-randomized; the variance of the coset means of PE estimates
K² Σ_{Λ∖0} abs(X̂_j)² directly. (b) The K-dependence of ρ_E and of the C-sum at K = 199, 299, 399, 599 with a few
hundred configurations each. If the shared part grows like K, step 2 needs it removed in the proof, by
conditioning (18.7) if it is exact Λ, or by a cutoff in the frequencies of approximate relations if it is not.

## 20. Round 62: exact or approximate relations, and the growth with K

Pasted note (补充): it took the K = 399 signal to be measured on completely multiplicative configurations, i.e. on
the subtorus, and concluded that it cannot hurt the argument on T^K. Correction: all the C-sums and ρ_E values of
§19.4 (and the K = 399 column of §18.6) are on independent uniform phases, i.e. on T^K; only the ratio 1.42 is the
subtorus level over the T^K level, another quantity. (My §19 report did not say which class, right after LEDGER got
the rule to label every number.) The note's other argument is right and useful the other way round: on the subtorus
the exact relations are constant, so they cannot make energy variance there. It asked for both statistics in the
coset test, for independent and multiplicative configurations at every K, and for the decay of the signal off the
subtorus (not done: the signal is not on the subtorus). It also noted that ρ_E − 1 rises with a log–log slope of
about 1.4 over the four earlier points. Runs: rs_coset.py (80 cosets × 4 points, K = 399), rs_csumprofile.py with the
class option (200 configurations per class at K = 199, 299, 599, and multiplicative at 399; four processes in
parallel, 2 threads each, by the user's leave to use more of the machine); outputs coset_399.txt,
csumprofile_199/299/599.txt, csumprofile_199/299/399/599_mult.txt.

20.1 Cosets [Numerics]. K = 399, α = 1.06 / 1.5: ρ_E over all 320 points 1.28 / 1.10; the exact-relation part
ρ_Λ = +0.18 ± 0.08 / +0.13 ± 0.07; the rest, within cosets, ρ_rest = 1.10 / 0.97. C-sum within a configuration
+0.054 ± 0.012 / +0.002 ± 0.014; between two points of one coset +0.009 ± 0.009 / −0.002 ± 0.007; between cosets
−0.011 ± 0.021 / −0.019 ± 0.017. So about 60% of the excess energy variance at α = 1.06 is carried by exact
relations, while the cross-piece sum of the gradient form is not: what two points of one coset share gives almost
nothing. The two statistics have different sources, as the note expected.

20.2 Growth with K [Numerics]. Independent configurations (T^K), α = 1.06:

| K | 69 | 126 | 199 | 299 | 399 | 599 |
|---|---|---|---|---|---|---|
| ρ_E | 1.03 ± 0.09 | 1.06 ± 0.10 | 1.13 ± 0.11 | 1.17 ± 0.12 | 1.32 ± 0.08 | 1.48 ± 0.15 |
| C-sum | | +0.030 ± 0.035 | +0.040 ± 0.020 | +0.081 ± 0.020 | +0.054 ± 0.010 | +0.076 ± 0.020 |

(K = 399 combines the three runs with the fixed finder and Round 60; K ≤ 126 from §18.6.) At α = 1.5 ρ_E is 1.05,
1.22, 1.10–1.39, 1.01 at K = 199 … 599 and the C-sum 0.002–0.057: no clear trend. The cross-configuration control
stays at zero for T^K (|value| ≤ 0.02). Readings:
- ρ_E − 1 grows like K^{1.1–1.2} between K = 199 and 599 (log–log slope 1.1; the note's 1.4 used the K = 69 and
  126 points, which are consistent with zero). With ρ_E − 1 ∝ K the shared part of PE keeps a fixed relative size,
  about 3% of E PE at K = 399 and 599: it does not threaten the concentration of PE.
- The C-sum does not grow over K = 199 … 599 (constant ≈ 0.06 fits; growth ∝ K is 2.2 standard errors off at
  K = 599), and stays 1/20–1/40 of the self-bounding limit. Its exact-relation part (20.1) is ≈ 0.005 at K = 399.

Multiplicative configurations (the subtorus), α = 1.06: ρ_E 1.10, 1.07, 0.90, 1.00 at K = 199, 299, 399, 599, i.e.
no excess, as the constancy of the exact relations there requires; but the C-sum is 0.071, 0.151, 0.227, 0.275,
and between different multiplicative configurations it is the same (0.229 at K = 399, 0.267 at 599). So on the
subtorus the cross-piece correlation of the gradient form is a structure common to all its points: the aligned
exact relations. It sits in the parts of A_n in quadrature with a_n, which drop out of the true gradient (§14.1); by
the reality of the coefficients (18.2) the gradient of the Λ-part itself vanishes on the subtorus, where the Λ-part
is at its maximum. It does not enter the argument on T^K.

20.3 What it means [Argument].
- On T^K the energy has a shared part whose variance grows like K² and which is about 60% exact relations. If those
  relations have coefficients that do not decay with K (S_Λ = Σ abs(X̂_j)² ≈ 5·10⁻⁴ X̂₀² at K = 399, which a few of
  the smallest relations at about 0.01 X̂₀ each would give, within the single-mode bound of 18.2), their coherent
  gradient K² Σ abs(j)² X̂_j² grows like K² and reaches the self-bounding allowance b K X̂₀ near K ≈ 10⁵: the C-sum of
  their part, ≈ 0.005 at K = 399, would reach ≈ 1.8 there. This is the threat of 18.7 (smallest relations), now with
  a measured size.
- The cure is the conditioning of 18.7: fix the first n₀ ≈ 16 coefficients and run Herbst in the others. Direct
  test: configurations whose first n₀ phases are the same for all draws; if the smallest relations carry the shared
  part, ρ_E falls back towards 1 [Open, next].
- The non-exact part of the C-sum (≈ 0.05, not growing with K) and of ρ_E (≈ 0.1 at K = 399) is not identified;
  candidates that do not depend on λ include the top coefficients n ≈ K, whose phases turn slowly against θ
  (ω_n = θ′ − log n ≈ (K − n + p)/K), the terms where the Riemann–Siegel sum is cut. [Round 63: it is n = 1, §21.2.]

## 21. Round 63: conditioning on the head, and where the shared parts live

Pasted notes (一些建议, 两点补充; the user: 具体做什么由你决定): (1) fixed heads, 5–10 of them, to see both ρ_E with
the head fixed and the spread of E[Φ | h]; (2) average the partition origin s over [0, λ) to see whether the
unexplained C-sum is a near-resonance residue; (3) a writing plan for step 2 as lemmas 2.0–2.4 (now step2_lemma.md,
with changes); (4) mixed head–tail relations decide how large n₀ must be, depending on whether the kernel 𝒦
suppresses small n; record them separately; (5) does the cut at ω ≈ log 7 move with the piece length λ? Not done
as proposed: (2) cannot work as a test, since shifting the partition by s is the measure-preserving rotation
φ_n → φ_n + s ω_n of T^K, so the mean C-sum does not depend on s (the C-sum was split by n instead); (5) cannot use
the c = 2.2 run of §19.4, which measured C-sums, not the head shares from which the cut was fitted, so the head
experiment was rerun at c = 1.6 and 2.4. (4) is covered by the tail part of the split C-sum, which contains the
mixed and the pure-tail relations together. Scripts rs_headfix.py (+ _merge), rs_pern.py (+ _merge),
rs_multhead.py (options c, seed, raw output; + rs_multhead_merge.py); outputs headfix_399_*.npz, headfix_599_*.npz,
pern_399_c20_*.npz, pern_399_c22_*.npz, multhead_199_c16_*.npz, multhead_199_c24_*.npz (their stored c reads 3.0
through a name clash, fixed since; λ in them is right). Four processes × 2 threads.

21.1 Fixed heads [Numerics]. Independent phases; 8 random heads (n ≤ 16) × 40 random tails at each K:

| | K = 399, α = 1.06 / 1.5 | K = 599, α = 1.06 / 1.5 |
|---|---|---|
| ρ_E, all configurations | 1.44 / 0.98 | 1.10 / 1.05 |
| ρ_E with the head fixed (± 0.1) | 1.29 / 0.87 | 1.09 / 1.03 |
| part that varies with the head | 0.165 / 0.122 | 0.005 / 0.033 |
| E[PE | h]/E PE over the 8 heads (min … max) | 0.980 … 1.044 / 0.975 … 1.037 | 0.988 … 1.014 / 0.986 … 1.017 |
| C-sum, total | +0.047 ± 0.014 / +0.018 ± 0.012 | +0.076 ± 0.016 / +0.044 ± 0.013 |
| C-sum from n ≤ 16 | +0.047 / +0.015 | +0.076 / +0.042 |
| C-sum from 16 < n ≤ K/7, K/7 < n ≤ K − 10, n > K − 10 | +0.001, −0.001, 0.000 (± 0.002) | +0.001, −0.000, −0.000 (± 0.002) |

The cross-piece sum of the gradient form lives entirely in the head components: the tail, mixed and pure-tail
relations together, gives at most 0.003 at both K. With the head fixed (Lemma 2.0), Herbst sees only tail
gradients, so at K = 399 and 599 there is nothing left to control across pieces. The conditional mean E[PE | h]
moves by about ± 2% (K = 399) and ± 1% (K = 599) between random heads.
Correction to §20.2: at K = 599 these 320 configurations give ρ_E = 1.10 ± 0.09, against 1.48 ± 0.15 from the 200
of §20.2 (2.2 standard errors apart); together ≈ 1.20. So ρ_E − 1 does not grow from K = 399 to 599 in the data,
and "ρ_E − 1 ∝ K" is withdrawn.

21.2 The split by n [Numerics]. Independent phases, K = 399, 120 configurations per window, α = 1.06: with c = 2 the
C-sum is +0.072 ± 0.027, of which n = 1 alone gives +0.068 ± 0.021; with c = 2.2 it is +0.050 ± 0.024, of which
n = 1 gives +0.034 ± 0.019 and n = 2 +0.010 ± 0.007. Every other n is within noise, in particular the
near-resonant ones (n = 9 at c = 2, detuning 0.16 per piece: +0.001 ± 0.002; n = 13 at c = 2.2, detuning 0.04:
+0.001 ± 0.001); n > 20 together give +0.000. So the λ-resonances are not the source (this replaces the weaker
argument of §19.4, and the difference between c = 2 and 2.2 there was noise). The source is the constant term
a_1 of f: in F = 2 Re(e^{iθ} f) + C0 it is the pure Gram term 2 Re(a_1 e^{iθ}), whose phase sets where the zeros sit
relative to the Gram points θ = kπ in every piece at once, and α = 1.06 probes close to the Gram frequency α = 1.
Fixing the head removes it from Herbst.

21.3 Does the cut move with λ? [Numerics]. Head experiment (rs_multhead.py), K = 199, 160 paired draws per window:

| M/K | 0.1 | 0.2 | 0.3 | 0.4 | 0.5 | best N_min |
|---|---|---|---|---|---|---|
| c = 1.6 (λ = 4.0), α = 1.06 | +0.02 | +0.22 | +0.37 | +0.50 | +0.60 | 20 |
| c = 2.4 (λ = 6.0), α = 1.06 | +0.02 | +0.21 | +0.36 | +0.45 | +0.58 | 24 |
| c = 1.6, α = 1.5 | −0.01 | +0.09 | +0.20 | +0.34 | +0.49 | 96 |
| c = 2.4, α = 1.5 | −0.01 | +0.06 | +0.18 | +0.35 | +0.49 | 96 |

(errors 0.02–0.04.) A cut set by the piece window would move like 1/λ in ω, i.e. from about K/11 to K/5 between
these two windows, and shift the shares by 0.1 or more; they agree within errors. The cut does not come from the
window. It depends on α instead: N_min ≈ K/8 at α = 1.06 and ≈ K/2 at α = 1.5, so the suppression is a property of
the response of the zeros at the probe frequency L = 2αθ′. That is where the kernel 𝒦 of step2_lemma.md Lemma 2.3
has to be looked for.

21.4 What it means [Argument].
- Lemma 2.0 has its numerical basis: with the head fixed, the cross-piece sum of the tail gradient is zero within
  ± 0.003 at K = 399 and 599, mixed relations included; the shared parts sit in n ≤ 16 (the C-sum in n = 1, the
  energy partly in the head at K = 399).
- n₀ = 16 is enough at these K. Whether it stays enough is Lemma 2.3: the mixed relations with tail numbers above
  K/7 have weights ≲ 7/K and squares summing to O(1/K) per pair of head numbers; below K/7 the measured cut removes
  them. The cut does not depend on λ and does depend on α, which is the first thing a formula for 𝒦 must show.
- The first task of Lemma 2.0, E[Φ | h] ≤ C n₀ over the heads with χ > 0, is mild at random heads (± 2%); the hard
  heads are the template-like ones, which χ removes. [Round 64: searched heads reach +8%, not template-like; §22.1.]
- ρ_E with the head fixed, 1.29 ± 0.10 at K = 399 and 1.09 ± 0.09 at K = 599, differ by 0.20 ± 0.13: not a
  K-dependence (pasted reminder, Round 64).

## 22. Round 64: the worst head, and the cut at more α

Pasted note (三点意见): (1) Lemma 2.0 needs the bound for the worst head with χ > 0, not for 8 random ones: sweep the
Gram phase φ₁ with the other head phases fixed, and climb E[Φ | h] in the 16-dimensional head space, checking
whether the high points lie near templates; perhaps treat φ₁ apart from the other head phases; (2) a model for 𝒦:
four exact modes plus a Gaussian background, the coefficient being (abcd)^{−1/2} R₄(ω_a, ω_b, −ω_c, −ω_d) with R₄ the
fourth-order response of the piece energy (now in step2_lemma.md, Lemma 2.3, with two numerical checks); (3) measure
the cut at one or two more α as a target for the formula; plus a reminder to give the fixed-head ρ_E values error
bars. Scripts rs_headclimb.py (scan and climb modes), rs_multhead.py (alpha option); outputs headscan_199_*.npz/.txt,
headclimb_199_*.npz/.txt, multhead_199_a125_2.npz/.txt. K = 199, independent tails, four processes.

22.1 The worst head [Numerics]. Objective E[PE | h]/n₀ at α = 1.06 on 16 fixed random tails (common random numbers).
- φ₁ swept over 16 values with the other 15 head phases fixed (three random heads): the conditional mean moves by
  −5.4 … +6.6%, −3.7 … +2.9%, −3.9 … +3.5% around its average. The Gram phase alone accounts for several percent.
- Coordinate ascent over the 16 head phases (step π/2, π/4, π/8, one sweep each, ≈ 100 evaluations), three starts:
  0.611 → 0.682, 0.620 → 0.686, 0.622 → 0.700 on the training tails. On 32 fresh tails the climbed heads give
  0.641, 0.661, 0.655 against 0.595, 0.613, 0.602 for six random heads on the same tails (sd 0.021, 0.018, 0.014):
  +7.7%, +7.8%, +8.7%. Half of the training gain was over-fitting of the fixed tails (a smoke test with one tail
  climbed 17% and kept nothing). At α = 1.5 the climbed heads are +4–5% on fresh tails.
- Template overlap max_{τ0} abs(Σ_{n≤16} e^{i(φ_n − τ0 log n)})/16 over the needle range τ0 ∈ [t − 5K, t − 0.5K]:
  0.63, 0.66, 0.60 for the climbed heads, against a median 0.64 and a 95% point 0.71–0.74 for random heads. The high
  points are not template-like.
So the largest conditional mean found is about 1.08 times the random-head level, not at templates; a bounded
constant, which Lemma 2.0 can carry without a head-level cutoff. The search is a short coordinate ascent and does
not prove that nothing higher exists; the head's weight in f, Σ_{n≤16} 1/n over H_K (0.58 at K = 199, 0.48 at
K = 599), shrinks slowly with K. Following the note, φ₁ is the natural coordinate to treat apart: it sets the
Gram phase and carries both the cross-piece sum (§21.2) and a good part of the head dependence.

22.2 The cut at more α [Numerics]. Head experiment at K = 199, c = 2, 160 paired draws, independent tails:

| α | shares at M/K = 0.1, 0.2, 0.3, 0.4, 0.5 | best N_min |
|---|---|---|
| 1.06 (§21.3, c = 1.6 / 2.4) | +0.02, +0.21, +0.36, +0.45 … 0.50, +0.58 … 0.60 | 20 … 24 |
| 1.25 | +0.00, +0.26, +0.38, +0.49, +0.60 | 16 |
| 1.5 (§21.3) | −0.01, +0.06 … 0.09, +0.18 … 0.20, +0.34, +0.49 | 96 |
| 2.0 | −0.15, −0.03, +0.10, +0.22, +0.37 | ≥ 96 (fit poor) |

(errors 0.02–0.04.) The cut is not monotone in α (K/8, K/12, K/2, beyond K/2), and at α = 2, twice the Gram
frequency, the small and middle relations carry negative weight. A positive 1/N weight with a cut describes
α ≤ 1.25 only; in general 𝒦 changes sign with the frequencies, and how the sign pattern moves with α is what a
formula for R₄ has to reproduce.

## 23. Round 65: the single-relation response R₄, measured; a prediction that failed

Pasted plan (一点想法): two lines in parallel. Line 1 for 𝒦: measure R₄ in the four-modes-plus-background model with
several amplifications (coefficient/ε⁴ must be stable), at α = 1.0, 1.25, 1.5, 2.0, 2.5, 3.0, to see where 𝒦
changes sign and whether the cut is periodic in α (Gram harmonics); then a Kac–Rice formula; then the count of
Lemma 2.3. Line 2: write Lemmas 2.0–2.2 now (done in step2_lemma.md: 2.0 as a full reduction with constants,
2.1 with its error bound, 2.2 in spectral form for the partition-averaged energy, conditional on a density bound),
and test the head bound at K = 399. Changes: the full model with four coefficients amplified (background = the
other coefficients, independent uniform phases) instead of a synthetic Gaussian background; amplifications chosen
per relation so that the four modes stay at or below half the background (ε levels √2 apart); at K = 399 only the
φ₁ sweep (the climbs cost ≈ 45 min each, and the predicted change from K = 199 is within their noise). Script
rs_r4.py; outputs r4_199_x10_e*.{txt,npz}, r4_199_x42_e*.*, r4_199_x150_e*.*, headscan_399_93*.*.

23.1 A prediction, written down before the data (step2_lemma.md, Lemma 2.3). From the Kac–Rice expansion, the
response should read the background's zero structure at L shifted by combinations of the mode frequencies, so a
relation with numbers near n should respond most at α ≈ k ± ω_n/θ′ (Gram peaks at α = k), with either sign:
150·182 = 156·175 near α = 1, 2, 3; 42·60 = 45·56 near 1.25, 1.75, 2.25; 10·21 = 14·15 near 1.5, 2.5.

23.2 The measurement [Numerics]. K = 199, 100 backgrounds per amplification, four values of Θ per background;
κ = (c₁/E PE) divided by ε⁴ (abcd)^{−1/2}/H_K² (the bare weight):

| relation, ε | α = 1.0 | 1.25 | 1.5 | 2.0 | 2.5 | 3.0 |
|---|---|---|---|---|---|---|
| 150·182 = 156·175, ε = 10.5 (± 0.2) | −0.38 | +0.05 | +0.17 | +0.37 | +0.49 | +0.34 |
| ε = 14.8 (± 0.055) | +0.01 | −0.00 | +0.04 | +0.24 | +0.21 | +0.29 |
| ε = 21.0 (± 0.015) | +0.07 | +0.13 | +0.16 | +0.21 | +0.22 | +0.19 |
| 42·60 = 45·56, ε = 5.55 (± 0.24) | +0.04 | +0.19 | +0.17 | +0.67 | +0.10 | +0.20 |
| ε = 7.85 (± 0.065) | +0.13 | +0.07 | +0.16 | +0.11 | +0.18 | +0.29 |
| ε = 11.1 (± 0.016) | +0.07 | +0.12 | +0.16 | +0.15 | +0.19 | +0.20 |
| 10·21 = 14·15, ε = 2.71 (± 0.35) | +1.33 | −0.06 | +0.31 | −0.00 | −0.37 | +0.35 |
| ε = 3.83 (± 0.09) | +0.49 | +0.32 | +0.18 | +0.15 | +0.25 | +0.33 |
| ε = 5.42 (± 0.022) | +0.32 | +0.17 | +0.16 | +0.12 | +0.13 | +0.15 |

Imaginary parts are within about two standard errors of zero, as the reality lemma (18.2) requires.
- The prediction fails. The responses are smooth in α, without peaks at α ≈ k ± ω/θ′, and nearly all positive:
  the largest relation is weak up to α = 1.5 and stronger from α = 2 on, the middle one grows slowly with α, the
  smallest one is strongest at α = 1. The only negative value, −0.38 ± 0.20 (150·182, α = 1, smallest ε), is
  1.9 standard errors.
- Not in the fourth-order regime: κ falls as ε grows (10·21 at α = 1: 1.33, 0.49, 0.32), i.e. the response grows
  slower than ε⁴ at amplitudes a quarter to a half of the background. The fourth-order coefficient is larger than
  the top-ε values (a fit c₁ = Aε⁴(1 − βε²) gives about 0.7 for 10·21 at α = 1), and the smallest ε, where the
  regime is right, is too noisy (independent backgrounds per ε).
- Relation to the head experiment: a single relation's first harmonic and the cumulative offset with all
  relations of [1, M] aligned at once are different quantities; a positive κ for 10·21 does not contradict a
  near-zero share for M ≈ K/10 if other small relations weigh negatively, or if the joint alignment is nonlinear.
Next design: the same backgrounds for all ε (common random numbers, so c₁(ε) is fitted per background), more
backgrounds at small ε, and a formula that explains a smooth, mostly positive α-dependence.

23.3 The Gram phase at K = 399 [Numerics]. φ₁ sweep (16 values, 16 tails, independent tails), three random heads:
−4.1 … +2.5%, −7.5 … +5.0%, −3.0 … +3.8% around the mean at α = 1.06 (K = 199: −5.4 … +6.6, −3.7 … +2.9,
−3.9 … +3.5). No shrinkage visible from K = 199 to 399; the expected 1/log K change (≈ 12%) is within the noise of
three heads. The Gram phase moves the conditional mean by a few percent at both heights. (Pasted remark, Round 66:
the proof of (B) needs only a bound uniform in h; a constant ≈ 1.1 is enough, shrinking with K is not required.)

## 24. Round 66: single relations cannot be measured; the response is mostly the zero count

Pasted note (四点): (1) the constant of Lemma 2.0 fixes what step 3 must deliver: a stability radius, root mean
square per coordinate, independent of K (written into step2_lemma.md as the interface condition, with the ball
volume constant c₀ = √(2π/e)); (2) split the spectral measure of Lemma 2.2 into atoms (exact relations, Lemma 2.3)
and a continuous part near 0 (approximate relations), whose density is a short-interval divisor count (Shiu's
theorem) and needs only a bounded kernel (written in); (3) measure the relation coefficient at true amplitude by a
4-dimensional DFT over a phase grid instead of amplifying; (4) the smooth, mostly positive response may be the
response of the number of zeros counted in the band to the envelope; compare the coefficient of the count
N(L) = Σ_ρ w(L Im ρ) with that of the energy. Scripts rs_r4dft.py (DFT on a 3⁴ grid, energy and count), rs_band.py
(+ _merge; multiplicative only on a band [x, 2x]), rs_multcompare.py (alpha option); output
multcompare_126_alphas.txt.

24.1 The DFT [Numerics, negative]. 3 points per phase (aliasing from abs(k_n) = 2, order ε⁵ at true amplitude),
81 evaluations per background, K = 126, 42·60 = 45·56: the relation coefficient fluctuates from background to
background with a standard deviation of ≈ 2·10⁻³ of the mean energy, against an expected mean of ≈ 4·10⁻⁶ (bare
weight 1.35·10⁻⁵ times κ ≈ 0.3): a factor ≈ 500, so ≈ 10⁵ backgrounds would be needed. The DFT does remove what
dominated rs_r4.py's noise (there only φ_d moved, so the one-phase harmonic of φ_d, of order ε, leaked into the
e^{iΘ} coefficient with a random phase); what is left is the background-specific fourth-order response, large and of
changing sign, dominated by nearly merging zeros. The mean coefficient of one relation is a small residual of it and
has to be computed (Kac–Rice), not measured.

24.2 Bands [Numerics, negative]. Multiplicative only on n ∈ [x, 2x] aligns exactly the relations inside the band,
but those are few: at K = 126 their weights Σ (abcd)^{−1/2}/H_K² are 0, 5.2·10⁻⁴, 5.3·10⁻⁴, 8.8·10⁻⁴, 1.3·10⁻³ for
[4, 8], [8, 16], [16, 32], [32, 64], [63, 126], against ≈ 0.5 for all relations ab = cd ≤ K; most relations spread
their numbers (2·30 = 5·12). The band offsets would be ≈ 10⁻⁴ of the energy, below the noise; not run at scale.

24.3 Count against energy [Numerics]. K = 126, 300 configurations per class, completely multiplicative (the
subtorus) over independent (T^K); n_z = zeros with abs(Im ρ) < 2/L:

| α | 1.0 | 1.06 (§17) | 1.25 | 1.5 (§17) | 2.0 | 2.5 | 3.0 |
|---|---|---|---|---|---|---|---|
| energy PE/n₀ ratio | 1.324 | 1.40 | 1.293 | 1.24 | 1.237 | 1.185 | 1.204 |
| count n_z/n₀ ratio | 1.217 | 1.21 | 1.208 | 1.20 | 1.185 | 1.177 | 1.172 |
| energy per zero ratio | 1.088 | 1.15 | 1.071 | 1.03 | 1.044 | 1.007 | 1.027 |
| count share of log(energy ratio) | 0.70 | 0.58 | 0.73 | 0.86 | 0.80 | 0.96 | 0.86 |

The aggregate offset is mostly the count of zeros near the line (58–96%), smooth in α; the per-zero part is largest
just above the Gram frequency (α = 1.06) and small from α = 2.5 on. So the note's mechanism carries most of 𝒦: the
response of the number of counted zeros to the envelope abs(f), which Kac–Rice gives without the phases e^{iLγ};
the rest, concentrated near α ≈ 1, is the part that depends on L. This fits the smooth, mostly positive
single-relation responses of §23.2 better than the Gram-peak picture did.

## 25. Round 67: the count response from the expected log-modulus

Pasted note (三点意见): (1) compute the count of zeros in the band, real and complex together, from the expected
Poincaré–Lelong formula E Σ δ_ρ = (1/2π) Δ E log abs(F), with the closed form of E log abs(Z) for a non-circular
complex Gaussian, (1/2) log((σ² + √(σ⁴ − abs(p)²))/2) − γ/2 (to be checked), and the four modes as a deterministic mean,
expanded to fourth order; taking the expectation removes the background-by-background fluctuation that made §24.1
hopeless; (2) the log³ of Shiu's bound is likely absorbed by the 1/H_K⁴ of the squared coefficients; (3) the
stability radius may shrink like 1/α (r ≈ 0.25/α gives log(6α), a source of the (1 + log α) factor), only not with K.
(2) and (3) are in step2_lemma.md. Scripts rs_plcount.py, rs_kcount.py.

25.1 The formula checked [Lemma, elementary]. With Z = s₁U + i s₂V in principal axes (s₁² = (σ² + abs(p))/2,
s₂² = (σ² − abs(p))/2), E log abs(Z)² = E log R² + (1/2π) ∫ log(s₁² cos²t + s₂² sin²t) dt = (log 2 − γ) + 2 log((s₁ + s₂)/2),
which is the note's formula; the limits p = 0 and abs(p) = σ² are right. For the local model with independent phases,
F(v) = Σ_n (c_n e^{iω_n v} + c̄_n e^{−iω_n v}) has at v = x + iy the variance σ²(y) = Σ (2/n) cosh(2ω_n y) and the
pseudo-variance p = Σ 2/n, constant and real; ℓ(y) = E log abs(F(iy)) is even with a kink at y = 0 whose jump
(1/π)ℓ′(0+) is the Rice density of real zeros; the zeros with abs(Im) < Y are a share ℓ′(Y)/θ′ of all, since
ℓ′(∞) = θ′ (the n = 1 term dominates far from the axis).

25.2 Against the measured counts [Numerics]. Independent phases, share of zeros with abs(Im) < 2/L (L = 2αθ′):

| | real share | α = 1.0 | 1.06 | 1.25 | 1.5 | 2.0 | 2.5 |
|---|---|---|---|---|---|---|---|
| K = 126, formula | 0.640 | 0.723 | 0.716 | 0.697 | 0.681 | 0.664 | 0.656 |
| K = 126, measured | 0.657 | 0.750 | 0.741 | 0.720 | 0.702 | 0.683 | 0.674 |
| K = 69, formula / measured | 0.648 / 0.668 | | 0.725 / 0.755 | | 0.690 / 0.715 | | |
| K = 399, formula / measured | 0.629 / 0.635 | | 0.702 / 0.713 | | 0.669 / 0.676 | | |

The Gaussian formula is 1–4% low, by a near-constant amount in α, and the gap shrinks with K (≈ 3%, 2.5%, 1% at
K = 69, 126, 399) like the non-Gaussian correction of unit-modulus coefficients, ≍ ζ(2)/H_K².

25.3 Fourth order [Argument + Numerics]. With the mean m(v) of the four modes, Λ(m) = E log abs(m + Z) is smooth in
m; its fourth-order part is Σ_{p+q=4} D_pq m_r^p m_i^q/(p! q!), D_pq = ½ s₁^{−p} s₂^{−q} E[log(s₁²U² + s₂²V²) He_p(U) He_q(V)],
nonzero only for (4,0), (2,2), (0,4); in polar coordinates the radial parts are −1.5, −0.5, −1.5 and the angular parts
one-dimensional integrals (check: the circular case gives −abs(m)⁴/(8σ⁴), the known E₁ expansion). At v = iy,
m_r = Σ_s cosh(ω_s y)(c_s + c̄_s), m_i = Σ_s i sinh(ω_s y)(c_s − c̄_s); the coefficient C(y) of c_a c_b c̄_c c̄_d is the sum over
the 8 ways of giving the four symbols to m_r or m_i (halved for a repeated number), independent of x because
ω_a + ω_b = ω_c + ω_d. The count with abs(Im) < Y then changes by (1/π) C′(Y) per unit length, the kink at y = 0
included automatically.
- Single relations, K = 199, κ_count = 2H_K² Re C′(Y)/ℓ′(Y): 10·21 = 14·15: 0.66, 0.71, 0.72, 0.71 at α = 1, 1.5, 2, 3;
  42·60 = 45·56: 0.69, 0.99, 1.12, 1.23; 150·182 = 156·175: 0.66, 1.04, 1.22, 1.37. The amplified measurement of
  §23.2, extrapolated to fourth order, gave ≈ 0.7 for 10·21; for the two larger relations it rose with α, as here.
- All 6973 relations ab = cd ≤ 126 summed at first order: predicted log(count ratio) on the subtorus 0.259, 0.263,
  0.272, 0.277, 0.280, 0.280, 0.280 at α = 1, 1.06, 1.25, 1.5, 2, 2.5, 3; measured 0.196, 0.195, 0.189, 0.182, 0.170,
  0.163, 0.159 (§24.3). Right order of magnitude, ≈ 40% high, and the α-trend of the total is the wrong way.
- Cumulative shares (relations with all numbers ≤ M), α = 1.06, predicted −0.05, +0.04, +0.24, +0.43, +0.72 at
  M/K = 0.1, 0.2, 0.35, 0.5, 0.75; the head experiment (energy) gave +0.04, +0.17, +0.37, +0.56, +0.82. The formula
  produces the negative weight of the smallest relations, a cut near K/7 … K/5, and small relations that turn more
  negative as α grows (α = 2: −0.10 at M/K = 0.1, measured −0.15); the negative part comes from relations with very
  small numbers (n = 1, 2, …), whose frequencies are near θ′.
So the bulk of 𝒦 is the response of the number of zeros counted in the band to the fourth-order envelope structure,
now with an explicit formula. Left over: the factor ≈ 1.4 and the α-trend of the total; candidates are the
saturation when all relations align at once (the measured quantity is not first order), the sixth-order relations
abc = def, the non-Gaussian correction of 25.2, and C0. Next: a bound on κ_count uniform in the four frequencies
(for Lemma 2.3 and for the density of Lemma 2.2), and the L-dependent remainder near α ≈ 1.

## 26. Round 68: the kernel does not decay for small numbers; the head computed exactly

Pasted note (三点意见): (1) Lemma 2.3 needs more than a uniform bound on κ: mixed relations such as 1·(2m) = 2·m
weigh Σ_{m≥17} 1/(4m²) ≈ 0.015 and pure tail ones ≈ 1/n₀, neither falling with K, so the 1/K must come from a bound
that falls with the frequencies or from cancellation; compute Σ κ²/(abcd) over relations with a tail number at
K = 69 … 399 and see whether it falls like 1/K; (2) in the band ω_n y ≤ 1/α, so the hyperbolic factors are bounded;
write the formula in u = Ly; (3) for the excess and the α-trend of the total check whether a² = bc is in the sum, and
whether the higher lattice points matter (the subtorus average is the sum over all of Λ); compute the head n ≤ M
exactly (multiplicative phases, Monte Carlo over the prime phases) with only the tail Gaussian, and compare with the
measured head curve. Scripts rs_ksum.py, rs_klimit.py, rs_ksup.py, rs_headexact.py, rs_kfirst.py, rs_wpern.py;
outputs ksum_a.txt, klimit.txt, headexact_69/126/199/1000/10000.txt.

26.1 Correction to §25.3. The subtorus count offset is Σ_{k ∈ Λ∖0} N̂_k / N̂_0 = (count ratio) − 1, not its logarithm.
Measured at K = 126 (§24.3): ratio − 1 = 0.217, 0.208, 0.185, 0.178, 0.172 at α = 1, 1.25, 2, 2.5, 3. The first-order
sum (0.259 … 0.280) is 19% high at α = 1 and 63% high at α = 3, not "≈ 40%".

26.2 a² = bc [Numerics]. These relations were in the sum from the start (the enumeration of factorizations includes
a = b; the coefficient of c_a² c̄_c c̄_d is half the distinct-number formula, rechecked by counting the assignments).
Their part of the first-order total is −0.0001, −0.0027, −0.0043, −0.0063, −0.0079 at K = 69, 126, 199, 399, 1000
(α = 1.06), i.e. −1 to −2%. They are not the explanation.

26.3 The first-order total grows like H_K² [Numerics]. α = 1.06: 0.204, 0.263, 0.307, 0.384, 0.495 at K = 69, 126,
199, 399, 1000, i.e. 0.0089 H_K² within 1% at every K (the relation weights Σ (abcd)^{−1/2} grow like (log K)⁴ and κ
carries 1/H²). The measured ratio is flat: 1.209, 1.215, 1.218 at K = 69, 126, 199. So the expansion in lattice
points does not converge usefully; its first term alone grows without bound.

26.4 The head computed exactly [Numerics]. Local model at x = 0 (stationary in x), head n ≤ M with phases
φ_n = ψ₀ + Σ_p v_p(n) φ_p (ψ₀, φ_p uniform; ψ₀ stands for the window average) or independent, tail n > M Gaussian with
Re/Im variances Σ_{n>M} (cosh(2ω_n y) ± 1)/n; E over the tail of log abs(m + Z)² as the one-dimensional integral
∫₀^∞ (e^{−t} − g(t)) dt/t, g = Π_{j=1,2} (1 + 2t s_j²)^{−1/2} exp(−t μ_j²/(1 + 2t s_j²)) (trapezoid in log t, error
10⁻⁹ against the closed forms), E over the head by Monte Carlo (4·10⁵ draws, the same draws for all M and y). There is
no closed form for the non-centred non-circular case; this integral replaces it. Band share with abs(Im) < 2/L,
K = 126, α = 1.06 (α = 1.5 in brackets):

| M | 0 | 6 | 13 | 25 | 44 | 63 | 94 | 126 |
|---|---|---|---|---|---|---|---|---|
| measured, multiplicative head (multhead_126) | 0.741 | 0.723 | 0.724 | 0.744 | 0.776 | 0.808 | 0.854 | 0.900 |
| exact head | 0.741 (indep) | 0.725 | 0.726 | 0.745 | 0.777 | 0.807 | 0.854 | 0.891 at M = 120 |
| measured [α = 1.5] | 0.703 | 0.682 | 0.676 | 0.687 | 0.715 | 0.743 | 0.790 | 0.842 |
| exact head [α = 1.5] | 0.702 | 0.682 | 0.677 | 0.687 | 0.714 | 0.741 | 0.789 | 0.830 at M = 120 |

K = 69 and 199 agree as closely (all M, both α, within 0.005); the real-zero shares too (e.g. K = 126: 0.633, 0.621,
0.623, 0.642, 0.667, 0.711 measured, 0.635, 0.624, 0.624, 0.643, 0.665, 0.710 exact). At M = 120 and α = 1 … 3 the
exact head gives 0.903, 0.859, 0.797, 0.781, 0.772 (multiplicative) and 0.751, 0.721, 0.683, 0.674, 0.669 (independent),
against 0.912, 0.870, 0.809, 0.793, 0.784 and 0.750, 0.720, 0.683, 0.674, 0.669 measured with all K multiplicative;
the step M = 110 → 120 extrapolated to 126 closes the rest. So the measured ratio and its α-trend
(1.217 → 1.172) come out right. Consequences:
- The 1–4% gap of §25.2 is the unit modulus of the first coefficients: with n ≤ 6 exact and independent, the share is
  0.7416 against 0.741 measured (Gaussian formula 0.7156). The Gaussian tail itself is accurate to ≈ 0.3%.
- The excess of the first-order sum and its wrong α-trend are the truncation of the lattice sum (the note's first
  case): first order against exact, multiplicative/independent at the same M, K = 126, α = 1.06: 0.988/0.977 (M = 6),
  0.987/0.980 (13), 1.011/1.005 (25), 1.063/1.049 (44), 1.114/1.089 (63), 1.190/1.152 (94), 1.252/1.201 (120). At
  K = 69 the two agree within 0.006 at every M; at K = 199 first order reaches 1.296 at M = 190 against 1.209.
- Larger K, exact head (α = 1.06): K = 1000: 0.975, 0.949, 0.969, 1.042, 1.100, 1.166, 1.204, 1.217 at M = 6, 16, 100,
  300, 500, 750, 900, 950; K = 10⁴: 0.978, 0.947, 0.912, 0.962, 1.102, 1.210, 1.224 at M = 6, 16, 100, 1000, 5000,
  9000, 9500. The full ratio stays near 1.22–1.24 while first order would be ≈ 1.50 and ≈ 1.85. For the small heads
  first order agrees with the exact head at K = 10⁴ within 1% (M = 6: 0.987/0.978, 16: 0.959/0.947, 100: 0.916/0.912):
  the large negative coefficients of relations among small numbers are real, and the dip below 1 deepens with K
  (minimum 0.98 at K = 126, 0.95 at 10³, 0.91 at 10⁴).

26.5 The squares do not fall [Numerics]. T = Σ over relations with a number > n₀ = 16 of abs(k_ξ)² κ²/(abcd)
(abs(k_ξ)² = Σ_{n>n₀} k_n², 4 for a doubled tail number), α = 1.06: 0.043, 0.049, 0.048, 0.045, 0.049 at K = 69,
126, 199, 399, 1000 (α = 1.5: 0.045, 0.049, 0.048, 0.048, 0.065), of which mixed relations 93–97%; with κ = 1 the same
sum is 0.12, 0.16, 0.19, 0.21, 0.23. The relations with all numbers ≤ K/10 have weighted mean κ −0.47, −0.51, −0.60,
−0.71, −0.91 and an rms of about the same size: they are individually large, mostly of one sign, and their sum is small
only because their total weight is small. The family 1·(2m) = 2·m at m = 9 has κ = +0.32, +0.09, −0.12, −0.44, −0.88
at K = 69 … 1000, turning negative and growing as K grows; at m ≈ K/4 it is ≈ +0.5.
Larger K (rs_klimit.py; background sums exact to 2·10⁵, Euler–Maclaurin beyond; relations with all numbers ≤ 1200 and
an estimate beyond): T = 0.17, 1.0, 2.3, 3.8, 5.1, 7.5 at K = 10⁴, 10⁶, 10⁸, 10¹⁰, 10¹², 10¹⁶; κ(1·6 = 2·3) = −2.2,
−3.3, −4.9, −5.9, −6.6, −7.1, −7.7 at K = 10³ … 10¹⁶.
The coherent tail C-sum predicted from these, if the energy coefficients follow the count ones (X̂_k/X̂₀ = κ/(2H²√abcd)
for k and −k; the total does, 58–96%, §24.3), C_tail = K T/(360 α² H⁴ f_tail) with E abs(∇X_J)² ≈ 180 α² X̂₀²
(§18.6, §20.3) and f_tail the tail share of the within-piece form: 1.4·10⁻⁵ … 2.4·10⁻⁵ at K = 69 … 399 (measured
0 ± 0.003, §21.1), 0.06 at K = 10⁶, ≈ 6 at 10⁸. It reaches the self-bounding limit ≈ 1.8 near K ≈ 3·10⁷
(t ≈ 6·10¹⁵), as the 1/N model with a fixed cut predicted in §18.7. So Lemma 2.3 with a fixed head fails for large K.
f_tail measured (rs_wpern.py, K = 399, 16 configurations): the within-piece form per coefficient is ≈ 1/n (relative
weight 1.17 at n = 1, 0.99 at 5–16, 0.87–0.91 above K/8), f_tail = 0.44 at n₀ = 16 (0.485 with weights 1/n).

26.6 Dimensionless form and the limit K → ∞ [Argument + Numerics]. With s = θ′y (band edge s = 1/α; the note's
u = Ly = 2αs) and ν_n = ω_n/θ′ ∈ [0, 1] the mode factors are cosh(ν_n s), sinh(ν_n s) ≤ cosh 1, and κ = 2H² (dC/ds)/(dℓ/ds).
Since Σ_n (1/n) f(ν_n) = θ′ ∫₀¹ f + O(sup f), σ²/θ′ → sinh(2s)/s and p/θ′ → 2, so κ → κ_∞(ν_a, ν_b, ν_c, ν_d; α), a
continuous function on the simplex ν_a + ν_b = ν_c + ν_d (the singular factor 1/l₂² of D₀₄ is harmless for s bounded
below, i.e. α bounded). The limiting band share is ½ S′/√(S² − 4), S = sinh(2s)/s: 0.638, 0.610, 0.596 at α = 1.06,
1.5, 2 (the real share tends to 1/√3), slowly approached (0.716 at K = 126, 0.694 at 10³, 0.660 at 10⁸). On a grid of
6181 points: κ_∞ ∈ [−10.5, +0.78] at α = 1, [−10.1, +0.82] at 1.06, [−8.1, +1.1] at 1.5, [−7.2, +1.3] at 2,
[−6.5, +1.4] at 3; the minimum is always at ν = (1, 1, 1, 1), the maximum near ν = 0, and κ_∞ < 0 on 20–29% of the
simplex. A relation among fixed numbers has all ν → 1, so its κ tends to the minimum. So the uniform bound is
immediate (abs(κ) ≤ 10.6 for α ≥ 1), and the frequency dependence runs against the note's hope: the smallest numbers,
i.e. the highest frequencies, carry the largest coefficients. In the merged limit the four modes are one mode at the
top frequency θ′ and the coefficient is the second derivative of the band count in the spectral mass at θ′; that mass
moves the imaginary-part variance l₂ about 3.4 times more than average, which gives the size.

26.7 What it means for step 2 [Argument].
- With n₀ fixed, the coherent part of the tail gradient grows like K T/H⁴ with T tending to κ_∞(1,1,1,1)² W(n₀)
  (W(16) ≈ 0.25 the bare weight), and passes the self-bounding allowance near K ≈ 3·10⁷. The statement of Lemma 2.3
  is false for large K, and no bound on 𝒦, uniform or falling with the frequencies, can rescue it.
- The inference of §18.7, §21.4 and step2_lemma.md (the cut in the signed profile makes the squares O(1/K), so a fixed
  n₀ suffices) was wrong: the cut is in a signed sum; the small relations are individually large.
- Enlarging the head: the bare tail weight is W(n₀) ≈ 1.2 log n₀/n₀ (computed for n₀ = 8 … 128), and the tail share of
  the within-piece gradient is f_tail ≈ (H − H_{n₀})/H. For n₀ = K/H^c this gives C_tail ≈ 1.2 κ_eff² H^{c−2}/(324 α² c log H),
  bounded only for c ≤ 2: the head must hold all but a (log K)^{−2} part of the range in log scale, and the tail has
  variance only 2c log log K. Then (B), the conditional mean bound uniform in the head, is close to the original
  problem [Heuristic, not computed]: a head with a₁ = −1 and a completely multiplicative rest makes the local function 2 Re(e^{iθ}(D − 2)), D the
  Euler-product sum; where abs(D) < 1 (half of the window) the Gram term dominates, the zeros sit at Gram points, and
  at α ≈ 1 the energy per piece is of the order of its squared zero count, ≈ log K times the mean. The template
  cutoff χ, defined by the head's overlap with the template family, does not see such heads.
- Projecting the atoms out (PE = P_Λ PE + R, P_Λ the average over the translates of Λ^⊥, which commutes with ∇): R has
  no coherent atoms, and Herbst for R + sup P_Λ PE closes with E_λ abs(∇R)² ≤ b E_λ PE. The price is sup over the
  cosets of the coset mean, and the D − 2 coset is one of them. With a fixed small head only the tail-involving atoms
  need to go; their first-order L¹ size is O(1)·E PE (the mixed atoms 1·(cd) = c·d dominate), but the sup over the
  tail cosets has not been computed.
- What any fix must do: relations among numbers ≪ K must not stay in the random part of Herbst; they have to be fixed
  or projected out, and what is projected out must be bounded in sup norm over a family (heads or cosets) that
  contains Gram-dominated members. The exact-head computation of 26.4 is the instrument for such conditional means of
  the count (all orders, accurate to 0.005); the energy needs its two-point analogue.

## 27. Round 69: configurations with a defect at a small number, and the Bragg windows

Pasted note (认错 + 一点想法): the frequency-decaying bound proposed in Round 68 does not exist (the cut was read the
wrong way round). Reading of D − 2: ζ is D = 1 + Σ_{n≥2}; where abs(D) is small, Σ_{n≥2} ≈ −1 cancels the constant
term, f is small and its phase turns, nothing locks. D − 2 = −1 + Σ_{n≥2} adds the constant instead (f ≈ −2), and the
zeros fall on Gram points. A defect at any small n (a_n off its multiplicative value) dominates where abs(D) is small
and the zeros follow its own lattice (frequency θ′ − log n). The dangerous family: nearly completely multiplicative
with defects at a few small n; ζ has none. Proposal: widen the step-0 cutoff to this family with invariants
A₁ = weighted mean of cos(φ₁ + φ_{mn} − φ_m − φ_n) (1 on the subtorus, −1 on the D − 2 coset, ≈ 0 at random), A₂, …,
cutting near A₁ = −1 (a large deviation of measure e^{−cK}); it must be cut because its excess ≈ log K · n₀ beats the
volume e^{−cK} under the tilt, as for the needle; step 3 is not affected (with ζ's head fixed the whole tail would
have to turn by π). Tests asked for: the two planned ones, a scan of φ₁ from 0 to π with the rest completely
multiplicative, and defects at a₂, a₃. Scripts rs_defect.py (+ rs_defect_merge.py, rs_defect_table.py),
rs_dsmall.py, rs_headexact.py (defect option); outputs defect_126_*.npz, defectK_69/199/399*.npz, defectC_126_*.npz,
hexdef_126_*.txt.

27.1 The picture [Argument + Numerics].
- D − 2 is the constant-flipped ζ by definition (a₁ = −1 against f(1) = 1). A defect c = (e^{iδ} − 1) f(n) at n
  dominates where abs(D) < abs(c) n^{−1/2} (2/√n for δ = π); the zeros then follow θ(t) − t log n, a lattice of
  frequency θ′ − log n, coherent at L = 2j(θ′ − log n): for n = 1 at α = j, for n ≥ 2 first at α = 1 − log n/θ′ < 1.
- How often abs(D) is small (rs_dsmall.py, D = Σ_{n≤K} f(n) n^{−1/2}, f random completely multiplicative, 2·10⁴
  draws): P(abs D < 1) = 0.393, 0.383, 0.375 and P(abs D < 0.5) = 0.137, 0.138, 0.139 at K = 126, 10³, 10⁴; log abs D
  has mean 0.20 … 0.29 and variance 0.72 … 0.89. The locked share does not shrink with K. Most of the variance comes
  from the first primes (Σ_{p≤7} 1/p = 1.18), which vary on a scale ≈ 1 in t: a locked stretch holds ≈ θ′/π zeros.
- The count does not show it. Along the φ₁ path (exact head M = 120 of K = 126) the band share at α = 1 falls,
  0.903, 0.865, 0.835, 0.829, 0.828 at φ₁ = 0, π/4, π/2, 3π/4, π, while the real share rises a little (0.754 → 0.775);
  the zero finder gives the same (n_z/n0 0.911 → 0.827). The excess is in the coherence of the zeros, which only
  the energy sees.

27.2 Energies at K = 126 [Numerics] (rs_defect.py: 200 configurations; one random completely multiplicative f per
configuration shared by all variants, so the differences are paired; smooth pieces, C0 included). PE/n0 of the
subtorus 0.886, 0.878, 0.871, 0.864, 0.844, 0.785, 0.725, 0.688, 0.657, 0.610 at α = 1.0, 1.02, 1.04, 1.06, 1.1, 1.25,
1.5, 1.713, 2, 3; below, the paired excess of each variant over it (standard errors 0.005–0.007):

| variant | α = 1.0 | 1.02 | 1.04 | 1.06 | 1.1 | 1.25 | 1.5 | 1.713 | 2.0 | 3.0 |
|---|---|---|---|---|---|---|---|---|---|---|
| a₁ = e^{iπ/8} | +0.043 | +0.036 | +0.022 | +0.007 | −0.017 | −0.038 | −0.022 | −0.009 | −0.008 | −0.005 |
| a₁ = e^{iπ/4} | +0.140 | +0.108 | +0.050 | −0.009 | −0.077 | −0.117 | −0.034 | −0.043 | −0.012 | −0.008 |
| a₁ = e^{iπ/2} | +0.342 | +0.246 | +0.083 | −0.080 | −0.240 | −0.235 | −0.046 | −0.096 | +0.011 | −0.006 |
| a₁ = e^{3iπ/4} | +0.469 | +0.329 | +0.100 | −0.128 | −0.344 | −0.287 | −0.070 | −0.115 | +0.019 | −0.012 |
| a₁ = −1 (D − 2) | +0.510 | +0.355 | +0.105 | −0.143 | −0.375 | −0.301 | −0.089 | −0.118 | +0.026 | −0.016 |
| a₂ flipped | −0.125 | −0.232 | −0.294 | −0.335 | −0.373 | −0.307 | −0.201 | −0.105 | −0.117 | −0.071 |
| a₂ turned by π/2 | +0.001 | −0.078 | −0.137 | −0.184 | −0.235 | −0.237 | −0.101 | −0.097 | −0.048 | −0.035 |
| a₃ flipped | −0.226 | −0.250 | −0.269 | −0.282 | −0.287 | −0.183 | −0.153 | −0.066 | −0.098 | −0.056 |
| a₅ flipped | −0.141 | −0.157 | −0.171 | −0.181 | −0.184 | −0.143 | −0.096 | −0.069 | −0.071 | −0.049 |
| a₁₇ flipped | −0.012 | −0.022 | −0.034 | −0.045 | −0.053 | −0.043 | −0.036 | −0.027 | −0.023 | −0.014 |
| n > 16 turned by π | −0.152 | −0.175 | −0.205 | −0.231 | −0.232 | −0.152 | −0.128 | −0.104 | −0.098 | −0.076 |
| independent | −0.217 | −0.229 | −0.241 | −0.250 | −0.243 | −0.183 | −0.139 | −0.128 | −0.119 | −0.098 |

- The a₁ excess is a narrow resonance at the Gram frequency: it lives at α ≤ 1.04 (within 0.4 of L = 2θ′) and is
  paid for by a deficit at α = 1.06 … 1.5. Per zero at α = 1: 0.972 (subtorus) against 1.686 (D − 2); the gradient
  ratio R falls from 171 to 33: the locked energy is robust.
- Along the path it starts quadratically (≈ 0.28 abs(e^{iφ₁} − 1)² for small φ₁) and saturates; no threshold near π.
- Defects at n = 2, 3, 5 give no excess anywhere in α ≥ 1 and lower the energy (the multiplicative count excess
  goes); a defect at a tail number (a₁₇) and turning the whole tail do nothing at α ≥ 1.
Partial structures (100 configurations, variants hm:M:x and tm:n₀): flipping a₁ over a head multiplicative only on
[1, M] (independent above) adds +0.110, +0.283, +0.379, +0.498 (± 0.010) at α = 1 for M = 25, 63, 94, 126, against the
same head unflipped: about ∝ M/K. A random a₁ over a multiplicative rest adds +0.28 (the circle average of the path).
Random a₁ … a₄ over a multiplicative rest move the coherent energy below the Gram frequency (+0.17 at α = 0.9, −0.10
at α = 1); random a₁ … a₁₆ give nothing anywhere measured (−0.06 at α = 0.84, the T^K level above).

27.3 Growth with K [Numerics] (variants a₁ turned by π/2 and π, a₂ flipped; α also below 1; 100, 200, 100, 60
configurations at K = 69, 126, 199, 399):

| K | θ′ | D − 2 at α = 1 | per zero | upper half-width in L | below 1 (L − 2θ′ ≈ −0.5) | α = 2 | a₂ flipped, peak below α = 1 |
|---|---|---|---|---|---|---|---|
| 69 | 4.24 | +0.392 | +0.58 | ≈ 0.25 | +0.387 | +0.002 | +0.445 at L − 2θ′ = −0.93 |
| 126 | 4.84 | +0.510 | +0.71 | ≈ 0.26 | +0.434 | +0.026 | (not measured) |
| 199 | 5.29 | +0.611 | +0.82 | ≈ 0.31 | +0.498 | +0.048 | +0.548 at −1.16 |
| 399 | 5.99 | +0.751 | +0.98 | ≈ 0.27 | +0.581 | +0.095 | +0.629 at −0.60 |

The excess at α = 1 is 0.205 (θ′ − 2.33) within the errors: it grows like log K, as the note said, though at
≈ 0.2 θ′ n₀ rather than the "≈ log K times the mean" of §26.7 [that heuristic had the growth right and the size
about five times too large]. The spike keeps a fixed width in L (half-width ≈ 0.3 above 2θ′, ≈ 1 below), so in α it
narrows like 1/θ′; beyond L ≈ 2θ′ + 0.7 the D − 2 coset is below the subtorus at every K (−0.21 … −0.37 at K = 399
for α = 1.06 … 1.25). The a₂ spike stays below α = 1, growing too; the second Gram harmonic at α = 2 grows from 0.
Structure [Argument]: a locked stretch is a jittered lattice; its structure factor has Bragg peaks at
L = 2j(θ′ − log n_eff), width ≈ 1/(length of the stretch) ≈ 1, and lies below the incoherent level between them
(1 − abs(E e^{iLδ})² for jitter δ), which is the deficit seen beside every spike.

27.4 The note's proposal [Argument].
- Right: the family exists, ζ is its defect-free point, the excess grows with K, and in an asymptotic proof it
  cannot be left inside the Herbst part (with the §17.4 criterion the tilt captures it once the per-zero excess
  reaches ≈ 800, i.e. θ′ ≈ 3500: absurdly far, but finite).
- Refinements. (a) Only the defect at n = 1 puts its first resonance into α ≥ 1, at α = 1 exactly; defects at
  n ≥ 2 resonate below α = 1, and above 1 only through harmonics just below α = 2, 3, …. (b) The excess rises
  quadratically from φ₁ = 0 and builds up with the multiplicative range (∝ M/K), so a cut near A₁ = −1 is not enough
  asymptotically: the cut would have to take every coherent defect and every partial structure. (c) The invariant
  must be the complex mean Ã = mean of e^{i(…)} (modulus: how multiplicative the rest is; argument: the defect): on
  ζ's stability ball the relation phases are scattered, A₁ ≈ e^{−2r²}, not shifted. (d) Weights: a tail number j is in
  ≈ K/j of the pairs, so abs(∇_ξ A₁)² ≈ c/(log K)² with any weights, far above the ≈ 300 α²/K that a transition of χ
  could afford in (A); the transition region must therefore carry negligible tilted mass, which needs weights spread
  over all pairs (codimension ≈ K), not 1/(mn) (then A₁ ≈ −1 constrains only the first few numbers).
  (e) Step 3: the note's reason is right for defects in the head; a defect at a tail number (ζ with a₁₇ flipped) is
  at RMS distance π/√K from ζ, inside the stability ball, but (C) asks only for a lower bound on the ball, so it does
  no harm there.
- A cheaper alternative: concede the Bragg windows. For the shell T the probe is L ≈ log N, and L = 2jθ′(T) means
  T ≈ 2π N^{1/j}. A window of half-width W in L around 2jθ′ covers ≈ 2W/(j log 2) dyadic shells, each worth
  N (log₂ N/j)² under the Selberg–Montgomery bound already available, so all windows together cost
  O(W N log² N Σ_j j^{−3}) = O(W N log² N), inside the target. Defects at n ≤ N_def need W ≈ j log N_def + O(1)
  (their harmonics sit below 2jθ′), cost O(N log² N log N_def). Which n matter [Heuristic]: the defect at n locks
  where abs D < 2/√n, probability ≈ exp(−(log n)²/(4 log log K)) with Var log abs D ≈ ½ log log K, so its excess
  ≈ 0.2 θ′ times that reaches the capture level only for log n ≲ 2 log log K: N_def ≈ (log K)², and the windows cost
  O(N log² N log log N). Outside the windows every locked configuration measured is below the subtorus, so the
  family drops out of the Herbst part with no new cutoff. Conditions [Open]: the smoothing in L used by NA_loc
  (kernel e^{−2abs(τ)}) must not reach into the windows, or must enter only through averages that Montgomery's bound
  controls; and the deficit beside the spikes must persist (the structure-factor argument says it does).
- Consequence for Round 68: at the remaining L the obstacle of both routes (Gram-dominated members in the family over
  which a uniform conditional mean is needed) is gone in the data: at α = 1.25 and 1.5 every defect coset measured is
  below the untwisted subtorus, and random twists sit at the T^K level. Route (ii) then needs sup over cosets of the
  coset mean at non-Bragg L, and the measured maximum is the subtorus itself, ≈ 1.4 × T^K (flat in K, §18.6).

## 28. Round 70: where the chain needs the energy bound, and whether any coset beats the subtorus

User: 开始吧 (the two next steps of §27: how the NA_loc smoothing enters near the Bragg windows; a climb over
twisted cosets at non-Bragg α). Scripts rs_cosetclimb.py, rs_cosetdir.py; outputs cclimb_126_*.npz/txt,
cdir_126_*.npz/txt.

28.1 Where NA_loc is used [Argument]. The chain is energy bound ⟹ NA_loc (rs_local_global.md §1) ⟹ NA (§2 there)
⟹ task (conditional_theorem.md). NA is asked for x ≥ x₀, T ≤ x²; for x ≤ T ≤ x² it is Montgomery's theorem, so NA_loc
enters only in the content range T < x, and there only through the windows j inside (0, T] (§2 (c)). Such a window
has t_j < T < x, so its probe L = log x satisfies L − 2θ′(t_j) = log(2πx/t_j) > log 2π ≈ 1.84. The Gram resonance of
§27 sits at L − 2θ′ ∈ [−1.5, +0.5] and the first-harmonic spikes of defects at n ≥ 2 lower still: none is asked for.
They leak in only through the weight e^{−2abs(τ)} of NA_loc, by ≲ e^{−2(1.84 − 0.5)} ≈ 0.07 of a spike's area
(≈ 0.2 θ′ n_j for D − 2): nothing at the computed K, but growing like θ′.
Removing the leak: replace w(u) = 4/(4 + u²) (transform e^{−2abs(τ)}) by k̂ with k ≥ 0 smooth, k ≥ 1 on [0, log 2],
supported in [−δ, log 2 + δ], δ < 0.3. Each use survives: Lemma 1 of conditional_theorem.md needs only k ≥ 1 on
[0, log 2] (constant 1 instead of 4); 𝓕_k = ∫ k abs(S)² ≥ 0 keeps the positivity and the Cauchy–Schwarz step of
NA_loc ⟹ NA; abs(k̂(u)) ≪ (1 + u²)^{−1} serves its error term E and the trivial bound for the cut window; and
k ≤ C e^{−2abs(τ)} gives 𝓕_k ≤ C 𝓕, so Montgomery's range transfers (the shift inequality 𝓕(xe^s) ≤ e^{2abs(s)} 𝓕(x)
was only a convenience for checking dyadic x). With k, NA_loc at a content-range window reads the energy only at
L + τ ≥ 2θ′(t_j) + 1.5: the Gram spike and every first-harmonic defect spike are out of reach, with no cutoff and no
concession. So the case α ≈ 1 that dominates §27 never enters the chain.
28.2 The harmonics m ≥ 2 [Argument]. Windows with abs(L − 2mθ′(t_j)) ≤ W (heights t_j ≈ 2π x^{1/m}, and up to n² times
higher for defects at n) are conceded: trivial bound instead of NA_loc. In 𝓕(x, T) they add ≈ (W/m³) x^{1/m} log²x
when T ≥ x^{1/m}, a factor (W log x/m³)(x^{1/m}/T) over the NA level, decaying geometrically in T above the m-th Bragg
height. Through Lemma 3 (low part 𝓕(X, X/H); high blocks 𝓕(Y, T_j) weighted 2^{−j/2}), Lemma 6 (dyadic X ≤ 2N: the
extra is ≈ (W log N/m³)(H/N^{1−1/m}) for H ≤ N^{1−1/m}), Lemma 5 (shells H = h/2^{k+2} weighted 2^{−k}: extra
≈ (W log N/m³) min(h/N^{1−1/m}, N^{1−1/m}/h)) and the layer sum of §7, the total is O(W N log² N Σ_m m^{−3}). The
D − 2 second harmonic is weak but growing (+0.002 … +0.095 at α = 2, K = 69 … 399), so it is conceded with W fixed;
defects at n ≤ N_def need W ≈ m log N_def, cost O(N log² N log N_def). [The bookkeeping is a sketch; Lemma 3 has to
be rewritten with "NA except near the Bragg heights" to make it a proof.]

28.3 The coset climb [Numerics] (rs_cosetclimb.py, K = 126, 32 common draws for the climb, gradient ascent in the
twist projected off span{1, v_p}, then 80 fresh draws paired against the subtorus).

| start, α | climbing draws: start → end | fresh draws: coset − subtorus at α = 1.0 / 1.25 / 1.5 / 2.0 | relation mean at the end |
|---|---|---|---|
| subtorus + RMS 0.1, 1.25 | 0.774 → 0.829 | +0.006 / −0.025 / −0.012 / −0.018 (± 0.008) | +0.979 |
| subtorus + RMS 0.1, 1.5 | 0.710 → 0.768 | +0.012 / −0.026 / −0.035 / −0.017 (± 0.009) | +0.971 |
| random twist, 1.25 | 0.598 → 0.669 | −0.184 / −0.160 / −0.123 / −0.125 (± 0.010) | +0.004 |
| random twist, 1.5 | 0.589 → 0.638 | −0.185 / −0.162 / −0.124 / −0.103 (± 0.010) | −0.012 |

The gains on the climbing draws are fitting their noise (a 32-draw mean has an error of ≈ 0.015, and the ascent works in
≈ 100 directions): on fresh draws both climbs from the subtorus end below it at the non-Bragg α, and the random twists
stay at the T^K level. No coset above the subtorus was found. The step size collapsed to ≈ 0.005 per coordinate in
every lane, so this is a local test only.

28.4 Random twist directions, paired [Numerics] (rs_cosetdir.py, K = 126, 12 random directions orthogonal to the
subtorus directions, RMS 1 per coordinate, 30 common draws in each of two lanes; PE/n0 at twist ε v minus the
subtorus, same draws):

| ε | α = 1.0 | α = 1.25 | α = 1.5 | α = 2.0 |
|---|---|---|---|---|
| 0.1 | −0.003 ± 0.006 | −0.026 ± 0.007 | −0.007 ± 0.006 | −0.029 ± 0.008 |
| 0.2 | −0.020 ± 0.008 | −0.057 ± 0.008 (all 12 ≤ −0.040) | −0.033 ± 0.007 | −0.039 ± 0.008 |
| 0.4 | −0.093 ± 0.010 | −0.122 ± 0.009 (all 12 ≤ −0.107) | −0.070 ± 0.008 | −0.074 ± 0.008 |

The coset energy falls away from the subtorus in every direction tried, at every α; at α = 1.5 the size matches the
perturbation decay of §18.3 (offset kept 0.80 at r = 0.2: −0.027 predicted, −0.033 measured), at α = 1.25 it is
steeper. Together with the defect scans of §27 (single coordinates) and the climbs of 28.3: the untwisted subtorus is
a local maximum of the coset energy at non-Bragg α, and nothing above it has been found. This supports route (ii)
of Lemma 2.3 (sup over cosets of the coset mean ≈ the subtorus, ≈ 1.4 × T^K) but proves nothing global: the coset
space has ≈ K − π(K) dimensions and was probed along a few dozen directions.

## 29. Round 71: structured twists, the coefficient table, and the harmonics

Pasted note (four points): (1) the paired test fits G(1 − e^{−cδ²}) with G ≈ 0.14, the level where the random-start
climbs stopped: the subtorus is a narrow ridge; random directions miss structured ones, so test Euler-factor twists
a_n = e^{iφ[p|n]} b_n, whose series is (1 − (1 − e^{iφ}) b_p p^{−s}) L_b(s): the η twist (p = 2, φ = π; factor without
zeros on the line, expected a second ridge of height ≈ G) and the two points with zeros of the factor on the line
(p = 2, φ = π/2; p = 3, φ = 2π/3; expected slightly higher). (2) the coset mean is Σ_j Ê(j) g^j, so its sup is at most
the subtorus value plus Σ (abs(Ê) − Re Ê): tabulate the low-order coefficients and their negative part. (3) which
harmonics to concede, and what W is: measure the second and third harmonics over K, and the second defect
harmonic near L = 4θ′ − 2.77. (4) measure with the compactly supported kernel and also at the lowest probe the chain
uses (1.84 minus the kernel's left support); at K = 399, α = 1.06 is L − 2θ′ ≈ 0.72, near the spike's edge, so the
Round 63 signal may be its tail. Scripts: rs_defect.py (tw variant, dense probe grid), rs_kavg.py, rs_ktable.py,
rs_harm_table.py, rs_pern2.py, rs_headexact.py (twp option); outputs twist_126_*.npz, ktable_126.txt,
ktable_399_1000.txt, harm_69/126/199/399.npz, pern2_399_*.npz.

29.1 The fit and the factorization [Argument]. G(1 − e^{−cδ²}) through −0.057 (δ = 0.2) and −0.122 (δ = 0.4) gives
e^{−0.04c} = 0.59, c ≈ 13, G ≈ 0.139 (−0.017 predicted at δ = 0.1, −0.026 ± 0.007 measured): agreed. The
factorization holds for f, not for F = 2 Re(e^{iθ} f): for the η twist the factor 1 − √2 b₂ 2^{−it} winds once per
period 2π/log 2 (its zeros are at Re s = 1, right of the line), so by §18.5 the number of zeros of f right of the line
grows and the real share of F should fall, by up to log 2/θ′ ≈ 0.14 at K = 126. For p = 2, φ = π/2 the factor's zeros
are on the line; its phase drifts by −(log 2)/2 per unit t and jumps by π once per period, so the real count is
unchanged on average and one real zero per period sits on the column.

29.2 Structured twists measured [Numerics] (K = 126, 200 configurations, the same f for all variants, energies averaged
over the kernel k of §28.1 at the chain's probes d₀ = L − 2θ′; subtorus 0.792, 0.777, 0.720 at d₀ = 1.54, 2, 4):

| twist | d₀ = 1.54 | 2 | 3 | 4 | n_z/n0 at α = 1 | real share |
|---|---|---|---|---|---|---|
| subtorus | 0 | 0 | 0 | 0 | 0.911 | 0.760 |
| η (p = 2, φ = π) | −0.113 | −0.109 | −0.096 | −0.073 | 0.814 | 0.722 |
| p = 2, φ = π/2 | −0.045 | −0.047 | −0.038 | −0.029 | 0.865 | 0.725 |
| p = 3, φ = 2π/3 | −0.033 | −0.033 | −0.017 | −0.007 | 0.884 | 0.734 |
| p = 3, φ = π | −0.055 | −0.055 | −0.047 | −0.035 | 0.866 | 0.723 |
| p = 5, φ = π | −0.006 | −0.007 | −0.006 | +0.007 | 0.904 | 0.752 |
| D − 2 (a₁ flipped) | −0.328 | −0.284 | −0.150 | −0.036 | 0.828 | 0.780 |
| independent | −0.193 | −0.180 | −0.162 | −0.137 | 0.748 | 0.654 |

(standard errors 0.005–0.007.) No second ridge: the η coset sits about 60% of the way down to T^K, the special
points p = 2, φ = π/2 and p = 3, φ = 2π/3 are lower than the subtorus, not higher, and p = 5 is level with it. The
real share of the η coset falls by 0.04, less than the 0.14 bound (extra crossings make up part). D − 2 is far below
at every probe the chain uses: the deficit beside its Gram spike.

29.3 The coefficient table at first order [Numerics] (rs_ktable.py, the count kernel κ of §25). K = 126: the
first-order offset is 0.26–0.28 at α = 1 … 1.41, of which the negative part is −0.016 … −0.026, held by a handful of
relations with the number 1: 1·4 = 2·2 (−0.007), 1·6 = 2·3 (−0.006), 1·8 = 2·4, 1·10 = 2·5, 1·9 = 3·3, 1·12 = 2·6,
1·12 = 3·4, 2·6 = 3·4 (≈ −0.001 each). The negative part grows with K: −0.032 … −0.048 (K = 399), −0.047 … −0.069
(K = 1000), about 10% of a total that itself grows like H² (§26.3). First-order change of the count for the twists:
η −0.19, −0.26, −0.33 at K = 126, 399, 1000 (the relations it moves have a positive subtorus share +0.10, +0.13,
+0.17; only those with all numbers ≤ 20 move the other way, +0.006 … +0.045); p = 3, φ = π −0.10, −0.15, −0.19;
p = 5 −0.03 (K = 126). The measured energy changes of 29.2 have the same signs and about half the size. So the
bound sup ≤ subtorus + 2 × (negative part) is small at K = 126 but grows with K at first order; as a global argument
it needs the all-order coefficients, which the first-order expansion does not give (§26.3). [A finer version would
pay each negative coefficient with positive ones through 1 − cos(a + b) ≤ 2(1 − cos a) + 2(1 − cos b), since every
relation splits into two through any m (1·4 = 2·2 is (1·2m = 2·m) + (4·m = 2·2m)); at first order the families that
would pay are themselves negative in the merged limit (κ_∞(1, ν, 1, ν) runs from +0.3 at ν = 0.1 to −10 at ν = 1).]

29.4 The harmonics [Numerics] (dense grids around L = 2θ′, 4θ′, 6θ′; 100, 100, 100, 60 configurations; peak of the
paired excess over the subtorus, its position, and the ratio to the first harmonic):

| K | θ′ | D − 2: first (L − 2θ′) | second (L − 4θ′), ratio | third (L − 6θ′), ratio | a₂ flipped: first | second (L − 4θ′), ratio |
|---|---|---|---|---|---|---|
| 69 | 4.24 | +0.408 (−0.2) | +0.069 (−0.8), 0.17 | +0.002, 0.004 | +0.460 (−0.9) | +0.003, 0.007 |
| 126 | 4.84 | +0.545 (−0.2) | +0.116 (−0.7), 0.21 | +0.010 (−0.7), 0.018 | +0.566 (−0.9) | +0.054 (−1.9), 0.095 |
| 199 | 5.29 | +0.640 (−0.1) | +0.129 (−0.8), 0.20 | +0.041 (−1.5), 0.065 | +0.627 (−0.9) | +0.062 (−1.9), 0.098 |
| 399 | 5.99 | +0.785 (−0.1) | +0.175 (−0.8), 0.22 | +0.060 (−1.0), 0.076 | +0.754 (−0.9) | +0.124 (−2.0), 0.165 |

(standard errors 0.006–0.015.) The second-to-first ratio of D − 2 is saturated at ≈ 0.21 from K = 126 on; the third
is still rising but slowly (0.065, 0.076). In the note's reading the jitter of the locked zeros is fixed, not
shrinking, and the harmonics decay at a fixed rate (uniform jitter in ±π/6, the share abs D < 1, gives 0.25 for the
second; the third is larger than that model's 0, since the true jitter is peaked at 0). The earlier single values at
α = 2 (§27.3) sat on the edge of the second peak, which lies at L − 4θ′ ≈ −0.8, and underestimated it. The a₂
defect has a second harmonic too, growing (0.007 → 0.165), at L − 4θ′ ≈ −1.9 … −2.0; both its peaks sit at about
0.65–0.7 of the predicted distance from the Gram lattice (−0.9 for −2 log 2, −1.9 for −4 log 2).
What W is [Argument]: per unit width in L the window around the m-th harmonic costs ∝ m^{−3} (it covers 2W/(m log 2)
dyadic shells, each worth ≈ N (log₂ N/m)²). So all harmonics can be conceded, with windows [2mθ′ − m w_def − w₀,
2mθ′ + w₀] that grow like m for the defects, for a total O((w₀ + w_def) N log² N): no extra logarithm, and the decay
of the heights decides only which windows are needed, not the cost. The windows have to include the kernel's support
(the note's last remark).

29.5 The C-sum at the chain's probes [Numerics] (rs_pern2.py, merged by rs_pern2_merge.py into pern2_399_merged.txt;
K = 399, c = 2, independent phases, 2 × 60 configurations; each probe d₀ = L − 2θ′ read at the single L and through
the kernel k of §28.1 on 7 points; cross part over the total within part, as in §21.2):

| d₀ (α) | form | C-sum | n = 1 | n = 2 | 3 ≤ n ≤ 16 | n > 16 |
|---|---|---|---|---|---|---|
| 0.72 (1.06) | single L | +0.053 ± 0.024 | +0.045 ± 0.017 | +0.001 ± 0.008 | +0.008 ± 0.008 | −0.001 ± 0.003 |
| | kernel k | +0.056 ± 0.025 | +0.042 ± 0.019 | +0.001 ± 0.009 | +0.012 ± 0.008 | +0.001 ± 0.003 |
| 1.54 (1.13) | single L | +0.051 ± 0.025 | +0.034 ± 0.020 | +0.005 ± 0.008 | +0.012 ± 0.008 | +0.000 ± 0.003 |
| | kernel k | +0.036 ± 0.023 | +0.025 ± 0.017 | +0.006 ± 0.008 | +0.004 ± 0.007 | +0.000 ± 0.003 |
| 2 (1.17) | single L | +0.018 ± 0.021 | +0.014 ± 0.015 | +0.005 ± 0.008 | −0.001 ± 0.007 | −0.000 ± 0.003 |
| | kernel k | +0.024 ± 0.022 | +0.020 ± 0.018 | +0.003 ± 0.007 | −0.001 ± 0.008 | +0.001 ± 0.003 |
| 4 (1.33) | single L | +0.023 ± 0.020 | +0.015 ± 0.014 | +0.005 ± 0.008 | +0.001 ± 0.008 | +0.001 ± 0.003 |
| | kernel k | +0.005 ± 0.019 | −0.011 ± 0.013 | +0.002 ± 0.008 | +0.013 ± 0.008 | +0.001 ± 0.003 |

- At α = 1.06 the Round 63 value comes back (§21.2: +0.072 ± 0.027, n = 1 +0.068 ± 0.021; the two sets together give
  n = 1 +0.054 ± 0.013).
- Paired on the same configurations and zeros, the n = 1 part drops from d₀ = 0.72 to the chain's probes: −0.017 ±
  0.016, −0.022 ± 0.022, −0.053 ± 0.020 with the kernel at d₀ = 1.54, 2, 4 (single L: −0.011 ± 0.023, −0.031 ± 0.021,
  −0.030 ± 0.021).
- The kernel and the single L agree at every probe (differences at most 0.018 ± 0.015).
- Averaged over the chain's three probes with the kernel (per configuration): C-sum +0.021 ± 0.016, n = 1 +0.012 ±
  0.012, n ≥ 2 +0.010 ± 0.009.
- n > 16 is zero within ± 0.003 at every probe, in both forms, as in §21.1.

29.6 What it means [Argument].
- Point 4 of the note holds for the n = 1 part: the Gram term of §21.2 sits at the edge of the spike. It is largest at
  d₀ = 0.72, about half of it is left at the lowest probe the chain uses (no longer significant there), and none at
  d₀ = 4. Through the kernel k the chain reads at most a few per cent of the within part (below 0.08 at two standard
  errors at d₀ = 1.54), all of it in n ≤ 16, the head that Lemma 2.0 fixes.
- A small part does not go away with the distance from the spike. At α = 1.5 (d₀ = 6.0) Round 63 had +0.044 ± 0.019
  (n = 1 +0.017 ± 0.014, n = 2 +0.013 ± 0.008, n = 4 +0.009 ± 0.004) and the head experiment +0.018 ± 0.013 (§21.1);
  with the chain's probes here, three independent sets at K = 399 give about +0.025 ± 0.009 away from the spike,
  spread over the small n. (The head design's errors stand: recomputed over the 8 head means they are 0.013–0.016,
  the between-head variance being under 1% of the within.) From K = 399 to 599 the pooled values change by
  +0.023 ± 0.018 at α = 1.06 and +0.018 ± 0.017 at α = 1.5, so no growth is seen, but none is excluded either.
- This residual lives in the head, so it enters through the conditional mean of Lemma 2.0 (±2% between random heads
  at K = 399, +8% at the climbed heads at K = 199, §21.1, §22.1), not through Herbst's tail gradient. The tail part, which Lemma 2.3 is about,
  is zero at every probe the chain uses; what remains open there is the count kernel of §26, not the gradient form.
  A K = 599 run of rs_pern2.py at d₀ = 1.54, 2, 4 would be the next point for the K-dependence of the head residual.

## 30. Round 72: Lemma 3 with the Bragg band, the count cap, tail defects, and the split of the energy

Pasted note (一些建议，你可以改): (1) rewrite Lemma 3 with the Bragg set taken as the whole band
[2m(θ′ − log 16), 2mθ′ + m/2] (m ≥ 2) plus the kernel's support, width ≈ 6m, cost 6 Σ m^{−2} < 4, no log log;
lower edge log 16 because n ≤ 16 belongs to the head of Lemma 2.0 and tail defects are only π/√K from ζ; check that
a₁₇ or a₂₀ flipped show no peak at m = 1, 2; overlapping bands at small K "only finitely many K"; (2) the W
disagreement is none; corrections: the factorization was applied to f, and the Debye–Waller reading (0.21 and 0.07
are not Gaussian, more like j^{−2.2}); (3) split the energy E = E_diag + E_off, E_diag depending only on the number of
real zeros in the band, capped for every configuration by the argument principle (n₀ + O(log t)); the subtorus is
said to have almost all zeros real, at the cap; checks: the split at the chain's probes, the coefficient table of
E_off only, exact coefficients by Monte Carlo; (4) the worst head "≈ 8% at K = 399": look at its K-dependence in
existing data. User, during the round: 我的很多说法你都注意到了，有些判断有问题，请你保持思考能力不要盲信.
Scripts: rs_split.py, rs_split_big.py (sparse pieces, model function built from the primes; checked against
rs_split.py to 1e−10), rs_split_coef.py, rs_tail_table.py, rs_headsplit.py, rs_defect.py (grid lo:hi:step);
outputs tail_126/399.npz/txt, split_126_*.npz/txt, split_399_*.npz/txt, headsplit_*.npz/txt.

30.1 The band and Lemma 3 [Proved; conditional_theorem.md §11]. With the band of the note, widened by the kernel's
support, the conceded heights for each m ≥ 2 form one interval [c_m⁻ x^{1/m}, c_m⁺ x^{1/m}] whose ends have the fixed
ratio ≤ 806 (9.7 dyadic lengths), whatever x and m. Lemma 3′ carries the conceded windows through the low- and
high-zero parts as a tent β_m in log(X/H); summed over the layers this costs ≤ 182 N log²(4N) (corrected after the review, 30.9): the note's count is
right (no log log N). Two points where the note's reasoning was not:
- Overlap is not a matter of finitely many K. For given x, bands m and m+1 overlap when log x ≤ 6.3 m(m+1), so all
  bands with m ≥ √(log x/6) overlap and every window below t_c(x) = e^{(1+o(1))√(6 log x)} is conceded, for every x.
  It is harmless because there the trivial bound is already of NA size (log²t ≤ 7 log x), as in §0 of the theorem.
- The consequence the note did not draw: at a height t the non-conceded probes are L − 2θ′ ∈ [log 2π,
  2θ′ − 4 log 16 − log 2 − δ] and the gaps between bands; the first set is empty for θ′ < 6.96 (K < 1050), the gap
  between bands 2 and 3 opens at K ≈ 1.3·10⁴. So with this band every probe computed so far (K ≤ 399, all of §21–§29)
  lies inside the conceded set; the energy bound is first used at K ≈ 1050, at L − 2θ′ ≈ 1.54 … 2θ′ − 11.1.
The band holds the measured peaks with room (harm_*.npz): the D − 2 excess ends at L − 2mθ′ = +0.5, +0.4, +0.1 for
m = 1, 2, 3 (band edge +0.5m), and starts at −2.3 (m = 2), −2.0 or lower (m = 3), against −2m log 16 = −11.1, −16.6.
The W "disagreement" is none, agreed: m^{−3} decays faster than 1/j².

30.2 The count cap [Proved; step2_lemma.md, Round 72 paragraph]. For the RS model on a window, with abs(a₁) = 1 and
abs(a_n) ≤ 1, the strip abs(Im ρ) ≤ 3/2 holds n₀ + O(log t) zeros, uniformly in the coefficients (argument principle
on [t, t + l] × [−3/2, 3/2]: on Im = +3/2 the term e^{−iθ}f* dominates, on Im = −3/2 the term e^{+iθ}f, by a factor
≈ 0.71 K; the dominant
Dirichlet polynomial stays in the disc of radius Σ_{n≥2} n^{−2} = 0.645 around its first coefficient, the vertical
sides give O(log t) by Backlund's argument). The note's idea is right; two of its statements are not:
- "E_diag depends only on the number of real zeros." With the weight w of the energy, the diagonal is
  D = Σ_ρ g2(ρ) e^{−2L Im ρ} w(L Im ρ)², and a conjugate pair at L abs(Im ρ) = u weighs 2 cosh(2u) w(u)², which is
  7.5 at u = 1 and at most 9.1 (u ≈ 1.2), i.e. up to 4.55 per zero against g2 ≤ 1 for a real zero. The cap survives
  with this constant: D ≤ 4.55 n_b ≤ 4.55 (n₀ + O(log t)) for every configuration (cross terms of conjugate pairs
  counted in O; the O(log t) is ≈ 10 log(t/2π) with crude constants, 10% of n₀ at K = 126).
- "The subtorus has almost all zeros real, at the cap, which explains why the structured points are lower." At
  K = 126 the subtorus has 0.76 n₀ real zeros and 0.88 n₀ zeros in the band at L − 2θ′ = 1.54 (T^K: 0.66 and 0.72),
  and D = 0.76 n₀; it is not at the cap, and the cap does not explain the twists of §29.2.
What the cap does give: every coset mean of D and every conditional mean E[D | h] is ≤ 4.55 (n₀ + O(log t)), so
route (ii) of Lemma 2.3 and input (B) of Lemma 2.0 need a sup only for the off-diagonal part O = PE − D.
Also: the first-order table of §29.3 is already the table of the count (it was computed from the count kernel κ),
so the note's check 2 ("which coefficients belong to E_diag") is answered by construction, and since the count is
capped its negative part no longer matters. There is no first-order formula for O; its coefficients need the Monte
Carlo of check 3 (30.5).

30.3 Tail defects [Numerics] (rs_defect.py, energy only: tail_126.npz, 400 configurations, tail_399.npz, 200; with the
split: split_1500_d.npz, rs_split_big.py, 60; tables tail_399_table.txt, split_1500_d_pair.txt). The note's test
(a₁₇, a₂₀ flipped) cannot test the lower edge: with c ≈ 0.7 their second peaks lie inside the band, whose edge
c log n = log 16 is n ≈ 52 at c = 0.7; so n = 32, 64, 100 were added. Nor is the stated reason right: Lemma 2.0
averages over uniform tails, where a head defect alone gives only a weak peak (∝ M/K, §27); the band has to hold the
defect cosets of route (ii), head or tail alike; and the distance π/√K on T^K is not what controls locking
(abs(rest) < 2/√n is).
- First harmonics of tail defects, a clean family at K = 399: peaks at L − 2θ′ = −2c log n with c = 0.43–0.48,
  +0.130 ± 0.005 (n = 17, at −2.7), +0.109 (20, −2.6), +0.072 (32, −3.2), +0.031 (64, −3.7), +0.023 (100, ≈ −4.0),
  heights falling roughly like n^{−0.8}. Tail defects lock at c ≈ 0.45, head defects at 0.65–0.7. All of this is far
  below the chain's range.
- No second harmonic is visible. With c ≈ 0.45 it would sit at L − 2θ′ = 2θ′ − 1.8 log n (K = 399: 6.9, 6.6, 5.7,
  4.5, 3.7 for n = 17 … 100); at 4.5 and 3.7 the excess is −0.010 and −0.008 (± 0.003). With the second/first ratio
  ≈ 0.2 of D − 2 it would be ≤ 0.006, at the noise.
- At the chain's probes every tail defect lies below the subtorus: K = 399 (L − 2θ′ = 1.5 … 3) −0.05, −0.06, −0.04,
  −0.01, −0.006; K = 1500, with the kernel at d₀ = 1.54 … 3, the stretch the chain uses there: PE −0.072 … −0.011,
  O −0.027 … −0.003 (± 0.003); D − 2: PE −0.36 … −0.29, O −0.27 … −0.22. The only positive O excess on the K = 1500
  grid is at L − 2θ′ ≈ −1 … −0.5 (+0.010 … +0.017 for n = 32 … 100), beside the Gram resonance, outside the range.
- At K = 126 the first-harmonic region sits on a steep structure of the subtorus itself (PE/n₀ from 0.19 at
  L − 2θ′ = −7 to 1.56 at −4); the paired differences there (+0.17, −0.22) are shifts of that structure, not clean
  peaks, and what looked like second-harmonic lobes at −3 … −1 are the c ≈ 0.45 first harmonics. The structure is at
  −5.5 at K = 399 (PE/n₀ = 1.99, α ≈ 0.54), also below the range; not examined further.
- For the band: the tail defects that could put a second peak into the first non-conceded stretch at K = 1500
  (c log n ∈ [2.77, 3.27], n ≈ 470 … 1400 at c = 0.45) have first peaks ≈ 0.13 (17/n)^{0.8} ≈ 0.01 and second peaks
  ≈ 0.002, invisible. Open: whether the tail-defect heights grow with K like the D − 2 peak (∝ θ′). From K = 126 to
  399 they grew by about 1.7× for n = 17 and 32 (the K = 126 values may be affected by the structure at −4). If they
  keep growing like log K, the band must in the end reach below log 16, and the cost of Theorem B follows the band
  (O(N log²N log N_def), §27).

30.4 The split at the chain's probes [Numerics] (rs_split.py, rs_split_big.py; subtorus 400 / 300 / 40 and T^K
4400 / 1500 / 40 configurations at K = 126 / 399 / 1500; kernel k; split_126_coef.txt, split_399_coef.txt):

| K | L − 2θ′ | subtorus − T^K: PE | D | O | share of O |
|---|---|---|---|---|---|
| 126 | 1.54 | +0.197 ± 0.004 | +0.157 | +0.040 ± 0.003 | 0.20 |
| 399 | 1.54 | +0.204 ± 0.002 | +0.165 | +0.039 ± 0.002 | 0.19 |
| 1500 | 1.54 | +0.212 ± 0.005 | +0.173 | +0.038 ± 0.004 | 0.18 |
| 126 | 2 | +0.182 | +0.152 | +0.030 ± 0.003 | 0.16 |
| 399 | 2 | +0.192 | +0.161 | +0.031 ± 0.002 | 0.16 |
| 1500 | 2 | +0.200 | +0.169 | +0.031 ± 0.003 | 0.15 |
| 1500 | 3 | +0.181 | +0.161 | +0.021 ± 0.003 | 0.12 |
| 126 | 4 | +0.141 | +0.135 | +0.006 ± 0.003 | 0.04 |
| 399 | 4 | +0.153 | +0.144 | +0.009 ± 0.002 | 0.06 |
| 126 / 399 | α = 1.06 | +0.234 / +0.238 | +0.168 / +0.175 | +0.065 / +0.063 | 0.28 / 0.27 |

The off-diagonal excess of the subtorus is flat in K from 126 to 1500 at every probe; D grows slowly (it is capped).
Diagonal per band zero 0.83–0.89; in no configuration did D exceed 0.21 × 4.55 n_b, so the cap of 30.2 holds with a
factor ≈ 5 to spare. T^K has O ≈ 0 (−0.005 … +0.016).

30.5 Fourier coefficients by Monte Carlo [Numerics] (T^K, 4400 configurations at K = 126, 1500 at K = 399; relative
contributions 2E[(Q − EQ) cos(φ_a + φ_b − φ_c − φ_d)] in units of 10⁻³ of E PE for D and O and of the mean count for
n_b; L − 2θ′ = 1.54; first order from §29.3):

| relation | D, K = 126 | D, 399 | O, 126 | O, 399 | n_b, 126 | n_b, 399 | n_b first order, 126 |
|---|---|---|---|---|---|---|---|
| 1·4 = 2·2 | −15.4 ± 0.8 | −15.5 ± 0.9 | −2.8 ± 1.6 | −2.0 ± 1.5 | −15.3 ± 0.5 | −13.2 ± 0.7 | −6.7 |
| 1·6 = 2·3 | −11.1 | −13.5 | −3.2 ± 1.5 | −0.2 ± 1.5 | −13.5 | −13.6 | −5.6 |
| 1·8 = 2·4 | −3.9 | −8.2 | −0.0 | −2.8 ± 1.5 | −6.8 | −8.0 | −2.7 |
| 1·12 = 2·6 | −1.0 | −5.9 | −1.0 | −3.3 ± 1.5 | −2.5 | −5.3 | −0.8 |
| 2·6 = 3·4 | +7.6 | +4.2 | +2.0 | −1.5 | +4.1 | +1.2 | −0.7 |
| all 46 with numbers ≤ 16 | +16 ± 6 | −28 ± 7 | +34 ± 10 | −8 ± 10 | −21 ± 3 | −50 ± 5 | ≈ −20 |

- The large negative coefficients, all on relations with the number 1, sit in D, as the note guessed; D is capped, so
  they do not matter for the sup. The note's check 2 is answered this way, not by a first-order table of O (there is
  none).
- O's coefficients on the small relations are at most ≈ 3·10⁻³ at both K and do not grow; their sum goes from
  +0.034 ± 0.010 to −0.008 ± 0.010, while O's subtorus offset stays +0.066 of E PE: at K = 399 it is carried by
  relations with larger numbers (also the M scan, 30.6).
- Exact against first order for the count: the coefficients with the number 1 are ≈ 2.2 times the first-order ones,
  2·6 = 3·4 has the other sign, and the sum over the 46 agrees (−21 against ≈ −20): higher orders move weight between
  the small relations without changing their total.
- What Monte Carlo cannot give: the triangle-inequality bound needs Σ abs(Ô_k) over all relations. O's offset lives
  on many relations, each below the noise (± 1.5·10⁻³ per relation here), so the absolute sum is not measurable this
  way; only the signed total (small, flat in K) is.

30.6 Head size M [Numerics] (rs_split.py classes hm:M (n ≤ M multiplicative, unimodular tail) and gt:M (the same head,
Gaussian tail); K = 126, 600 configurations, split_126_mscan.txt; K = 399 and 1500 below). Share of the subtorus
offset reached, s(M) = (Q(hm:M) − Q(T^K))/(Q(subtorus) − Q(T^K)), at L − 2θ′ = 1.54 / 2:

| M (M/K) | PE | D | O |
|---|---|---|---|
| 16 (0.13) | 0.02 / 0.02 | 0.01 / −0.01 | 0.09 ± 0.07 / 0.17 ± 0.08 |
| 32 (0.25) | 0.26 / 0.27 | 0.20 / 0.18 | 0.51 ± 0.06 / 0.73 ± 0.09 |
| 64 (0.51) | 0.60 / 0.60 | 0.53 / 0.51 | 0.89 ± 0.08 / 1.06 ± 0.11 |

Gaussian against unimodular tail with the same head: all differences ≤ 0.002 ± 0.003 (M = 16 and 64), so the
"tail ≈ Gaussian" step of the two-point plan holds at the 0.003 level at K = 126. O's excess builds up faster in M
than PE and D and is complete by M ≈ K/2; whether the scale is M/K or a fixed M decides whether a head-exact two-point
computation with M ≤ 64 can see it (K = 399, 1500 pending).

K = 399 (200 configurations, split_399_mscan.txt) and K = 1500 (40, split_1500_mscan.txt), share of O's
offset at L − 2θ′ = 1.54:

| K | M (M/K) and share of O |
|---|---|
| 126 | 16 (0.13) 0.09; 32 (0.25) 0.51; 64 (0.51) 0.89 |
| 399 | 16 (0.04) −0.08; 32 (0.08) 0.04; 64 (0.16) 0.30; 128 (0.32) 0.58; 200 (0.50) 0.72 (± 0.05 … 0.06) |
| 1500 | 16 (0.011) −0.12; 64 (0.043) 0.12; 256 (0.17) 0.46; 750 (0.50) 0.98 (± 0.05 … 0.09) |

At a fixed M = 64 the share falls from 0.89 to 0.30 to 0.12; at a fixed M/K = 0.5 it is 0.7–1.0 at all three K. So
O's excess is carried by relations spread over the whole range [1, K], in proportion to M/K: the note's second case.
A head-exact, tail-Gaussian computation with M ≤ 64 sees only a few per cent of it at large K, so the two-point plan
cannot address the coset sup of route (ii) (at M ≈ K the method is direct simulation); it can serve only input (B) of
Lemma 2.0. This corrects my proposal at the end of Round 71 ("head exact, tail Gaussian, compute O's coset mean"),
which mixed up the head conditional mean with the coset mean. Side effect: with only n ≤ 16 multiplicative, PE and D
fall below T^K at K = 399 and 1500 (PE shares −0.11 and −0.18): the negative count coefficients of the relations with
the number 1 (30.5), which grow with K as in §26; harmless, since D is capped.

30.7 The Gram phase with the split [Numerics] (rs_headsplit.py, K = 399, 3 random heads × 16 values of φ₁ × 16
common tails; headsplit_399.txt). Over heads and φ₁ the conditional mean moves by −3.7 … +4.6% of E PE at
L − 2θ′ = 1.54 (−4.5 … +4.1% at 2); of this the D part −2.2 … +3.2% and the O part −2.0 … +2.3%. Per head the φ₁
range is 6–8% for PE, 3–5% for D and 3–4% for O, D and O positively correlated (+0.3 … +0.75). The head dependence
splits roughly 60:40 between the capped D and O; what input (B) of Lemma 2.0 still needs is a bound on E[O | h],
which moves by ±2–3% of E PE here. The note's "≈ 8% at K = 399" is the climbed heads at K = 199 (§22.1; §29.6 had
dropped the K); at K = 399 there are only φ₁ sweeps (−7.5 … +5% for PE at α = 1.06, §23.3) and random heads, and no
head-grouped data at K = 126. Point 4 of the note: the dimension count is right to leading order. The window energy
is a sum over K pieces, and a head character that is not a relation turns its phase from piece to piece and cancels
to O(1/K) (λ-resonances measured nothing, §21.2), so E[PE | h] depends mainly on the 9-dimensional twist for M = 16.
A rigorous grid-plus-Lipschitz bound is out of reach (about 0.1 rad spacing for 1% at the measured gradients, ~60⁹
points, and the values come from Monte Carlo or an approximate formula); a heuristic global search in 9 dimensions is
possible with cheap evaluations, and a Fourier bound over the finitely many head relations would be the rigorous
form. Since D is capped, only O needs it.

30.8 Debye–Waller [Argument]. Recorded as the note corrected it: the second/first ratio 0.21 gives (2π)²σ² ≈ 0.52
for a Gaussian jitter and a third/first ratio e^{−8·0.52} ≈ 0.016, against 0.065–0.076 measured; the decay is slower
than Gaussian, closer to j^{−2.2…2.3}. Two caveats: the third ratio was still rising with K (0.004, 0.018, 0.065,
0.076 at K = 69 … 399), and the heights of a paired excess at shifting positions (−0.1, −0.8, −1.0 below 2mθ′) are
not the structure factor at 2mθ′ itself. "The jitter does not shrink with K" stands, and the cost of the concession
does not depend on the shape of the decay.

30.9 Independent review [Argument] (a subagent given only the text of conditional_theorem.md §11 and the count cap).
No error that breaks either result. Corrected after it: in Theorem B the sum above T_m⁺ is < 2, not ≤ 1, so
Σβ < 20 (the direct supremum over the position of the dyadic grid is 17.6 at m = 2; constant 182 instead of 197);
the m = 3 range in 11.2 ends at the grid's edge; the constant in 11.3 is 10 for log x ≥ 100 ((log t_c)²/log x
reaches 9.4 at log x = 150; the 7 needed log x ≳ 1350); Lemma 7 allows T₁ = 0, uses Riemann–von Mangoldt for the
1/2π and t_c + l; the split at Y in Lemma 3′ is written out and its unexplained constant 9 replaced by O(·); the
sampling tails of 11.8 are noted. For the count cap: the reflection F(ū) = conj F(u), the Jensen radius > 3 and the
shift of the sides are added, with the size of the O(log t) (≈ 10 log(t/2π): 10% of n₀ at K = 126, 3% at K = 399),
g2 ∈ [¼, 1] at the window's ends, and the convention that cross terms of conjugate pairs are in O (5.40 per zero if
counted in D).

30.10 What it means [Argument].
- Proved this round, and checked by an independent read: Theorem B (conceding the Bragg band costs O(N log²N), with
  a constant independent of N, K and m) and the count cap (D ≤ 4.55 (n₀ + O(log t)) for every configuration).
- With the note's band the chain needs the energy bound from K ≈ 1050 on. At K = 1500, in that stretch, the
  subtorus' off-diagonal excess is +0.038 … +0.021 n₀ (L − 2θ′ = 1.54 … 3), the same as at K = 126 and 399, and every
  defect coset measured (n = 17 … 100, D − 2) lies below the subtorus in PE and in O.
- What step 2 needs is now one quantity: the sup over cosets of the coset mean of O at non-conceded L. Evidence: small
  (≈ 0.04 n₀, 6% of E PE, at the subtorus), flat in K up to 1500, carried by relations spread over all of [1, K]
  (∝ M/K), low-order coefficients ≤ 3·10⁻³ and not growing. No argument for the sup yet; the triangle inequality would
  need Σ abs(Ô_k) over ≈ K² log K relations, which neither Monte Carlo nor first order gives.
- Not worth building: the head-exact two-point computation for route (ii) (it sees ≲ 10% of O's excess for M ≤ 64 at
  K = 1500). Worth it only for input (B) of Lemma 2.0, where E[O | h] moves by ±2–3% at K = 399.
- Open from this round: the tail-defect first harmonics (c ≈ 0.45, heights ∝ n^{−0.8}) and whether they grow with
  K; if they grow like log K, the band's lower edge has to move below log 16.

30.11 Where the coset sup comes from [Argument; after the round, the user: 先测增长，再把主要力气转到证明].
Direct attempts at sup over cosets of P_Λ O ≤ C n₀:
- Triangle inequality over the relation coefficients: at first order Σ abs(coefficients) grows like H² while the
  signed sum is flat (the Round 68 pattern, now for O as for the count); Monte Carlo cannot measure Σ abs(Ô_k)
  (30.5). Dead as it stands.
- Nonnegative coefficients would make the subtorus the global maximum of the coset mean at once (sup ≤ Σ Ô_k =
  value at 0). Every coset measured is below the subtorus, but there is no structural reason, and the Monte Carlo
  hints at small negative ones (1·4 = 2·2: −2.4 ± 1.1 combining K = 126 and 399, in 10⁻³ of E PE).
- A sup over twists near the subtorus only (Herbst for R = PE − P_Λ PE, which has no atoms, then the volume lemma
  at a point φ* of Λ^⊥, where PE = R + g(0)): the volume step needs g ≤ C n₀ on the stability ball around φ*, i.e.
  on the cosets within root-mean-square distance r of Λ^⊥. That excludes the far generic cosets (which sit at the T^K
  level anyway) but keeps the sparse large twists (a single flipped coefficient has RMS distance π/√K), which are the
  hard ones. Not a real simplification.
Where it comes from: the sup over cosets is the price of proving the energy bound on all of T^K. The chain needs it
only at ζ's windows, and every local configuration of ζ lies on Λ^⊥ (φ′_n = θ(u) − u log n: a global phase times
the completely multiplicative n^{−iu}). On Λ^⊥, in the coordinates (ψ, φ_p), every nonconstant character oscillates
along the window (frequency k₀θ′ − log r, r = Π p^{k_p}), so Herbst there meets no shared modes: Lemma 2.3 and the
coset sup disappear, and what remains is one mean, E over Λ^⊥ of O (measured flat in K, 30.4), plus the near-atoms of
Lemma 2.2 (rationals r near 1, Shiu-type counts). This is option (3) of §17.4, set aside in Round 59 for two
reasons that still stand:
- the probabilistic inputs C1–C3 of step 1 (local limit theorem for (F, F′, F″), Kac–Rice for count, slopes and
  phases, clusters) are statements about independent uniform phases; under the Steinhaus measure the coefficients are
  dependent and far from Gaussian (real-zero fraction +0.105 at the same covariance), so they would have to be
  proved anew for random multiplicative coefficients;
- the templates a_n = n^{iτ₀} lie inside Λ^⊥ with codimension π(K), so the needle cutoff χ has real work from
  log K ≈ 80 α^{1.5} on (on T^K from log K ≈ 10⁴ α³).
Gains besides the disappearance of Lemma 2.3: the dimension is π(K) + 1, so the entropy term of Lemma 2.0 is
6 · 0.6 · 270 α² (π(K)/K) log(c₀/r) ≈ 970 α² log(c₀/r)/log K instead of ≈ 1600 α² log(c₀/r); the gradient in prime coordinates is about half the full one
(R_× ≈ 0.6 R, §17.3), and its cross-piece share at subtorus points is +0.04 ± 0.05, +0.06 ± 0.05, −0.03 ± 0.05 at
L − 2θ′ = 1.54, 2, 4 (K = 126, 200 points, rs_primecsum.py; in T^K coordinates +0.01, −0.03, +0.02 ± 0.03), with
no sign of the small primes adding coherently. The stability lemma would need radii per prime coordinate that
shrink for small primes (a flip of f(2) changes half of the coefficients), which costs Σ_p log(c₀/r_p), still
o(π(K)) if r_p is constant for p above a fixed bound.
So the choice is between a hard sup over a large family of cosets on T^K and non-Gaussian probability (random
multiplicative functions) for step 1 on Λ^⊥. The second moves the difficulty to a better-studied object; the first
has no handle yet.

30.12 Tail defects grow with K [Numerics] (split_1500_t1.npz, rs_split_big.py, K = 1500, 40 configurations, grid
L − 2θ′ ∈ [−6, −1]; tail_growth.txt). First-harmonic peaks at c = 0.46–0.49, at the same L − 2θ′ as at K = 399:
+0.162, +0.116, +0.091, +0.044, +0.024 for n = 17, 20, 32, 64, 100, against +0.130, +0.109, +0.072, +0.031, +0.023
at K = 399: ratios 1.25, 1.06, 1.26, 1.42, 1.04, about the θ′ ratio 1.22. The excess is coherence: its O part is
larger than the PE excess (+0.217 for n = 17; D falls). So single tail defects behave like D − 2, with heights
∝ θ′ n^{−0.8} at positions fixed in L − 2θ′. Their first harmonics stay below the chain's range; second harmonics
(≈ 0.2 of the first, if the D − 2 ratio holds) reach the first non-conceded stretch for n ≥ 470 (c ≈ 0.45), where
they are ≈ 3·10⁻⁴ θ′ n₀: negligible at any K one could compute, but growing without bound, so on T^K a band
with a fixed lower edge cannot hold every defect coset for all K.

30.13 What the subtorus route would have to prove [Argument]. On Λ^⊥ with coordinates (ψ, φ_p) and its Haar measure
(Steinhaus phases at the primes and a global phase), in the order of the present steps:
- S0, cutoff: the template family a_n = n^{iτ₀} lies in Λ^⊥; χ as before, with real work from log K ≈ 80 α^{1.5} on.
- S1, within piece, in prime coordinates: E_λ Σ_J abs(∇_× X_J)² ≤ b_× E_λ PE. (a) The deterministic part of step 1
  (A1–A6, coefficient-free) holds as it is, but for the gradient in T^K coordinates g. (b) The prime gradient is
  V g with V_pn = v_p(n); the operator norm of V is of order √K, so a pointwise transfer loses a factor K. The
  measured cancellation (abs(Vg)² ≈ 0.5 abs(g)², a factor 4–6 below the uncorrelated value and improving with K,
  §17.3) has a structural reason: turning f(p) by ε multiplies the sum, up to the truncation at K, by the smooth
  factor (1 − f(p)p^{−s})/(1 − f(p)e^{iε}p^{−s}), which moves the zeros by a slowly varying amount (frequency
  log p) and barely changes the energy at non-resonant L; what is left is the truncation boundary, n near K,
  which behaves like the coordinates of T^K. This has to become a lemma. (c) The probabilistic inputs (C1–C3 of
  step 1) under the Steinhaus measure: by conditioning on the small primes, as in Harper's work on random
  multiplicative functions, the large primes give conditional independence, F = Σ_{p > P₀} f(p) p^{−s} f_{K/p}(s)
  + (the part smooth in the small primes), and a conditional local limit theorem with a random conditional
  variance (multiplicative chaos), whose small values need tail bounds.
- S2, across pieces: on Λ^⊥ every mode oscillates (frequency −log r, r ≠ 1 a ratio of products of primes), so only
  the density bound of Lemma 2.2 remains (rationals near 1, Shiu-type counts); no Lemma 2.3, no coset sup.
- S3, stability: radii per prime coordinate; by the same smooth-factor picture the small primes should allow
  rotations of size O(1), the large ones behave like the coordinates of T^K; entropy (π(K) + 1) log(c₀/r).
- S4, the mean: E over Λ^⊥ of Φ̃ ≤ C n₀. D is capped (30.2); O is measured flat in K (+0.04 n₀ over T^K, 30.4);
  a proof needs a two-point estimate under the Steinhaus measure, by the same conditioning.
- Not needed on Λ^⊥: the defect cosets (a₁ flipped, single or block defects) are off Λ^⊥, so neither the Bragg
  windows of §27–§29 nor Theorem B are needed for them; the subtorus mean itself has no peak in the chain's range
  (smooth from L − 2θ′ = −0.5 to 5.5 at K = 399). Theorem B stays available if single points near templates show
  Bragg-like structure.
The new work is S1(b), S1(c), S3 and S4, all about random multiplicative coefficients.

30.14 Block defects [Numerics] (rs_split_big.py variant blk:n₁:ε, a_n → −a_n for n₁ ≤ n ≤ n₁(1 + ε); K = 1500,
40 configurations, grid L − 2θ′ ∈ [−7, 5]; split_1500_blk_pair.txt). The worry: a block of relative width ε adds
−2 Σ_block f(n) n^{−s}, of size ≈ 2√ε and coherent over 1/ε, i.e. a strong small-n defect that can be placed at any
log n₁. Measured: first harmonics at c ≈ 0.48 (L − 2θ′ = −4.0, −5.2, −6.1 for n₁ = 60, 200, 600), heights +0.106,
+0.068, +0.040 (ε = 0.1; +0.041 for n₁ = 600, ε = 0.3), i.e. 2.4–4.4 times a single defect at n₁, roughly
√(number of terms) times; the O part is larger (+0.177 for n₁ = 60). In the first non-conceded stretch
(L − 2θ′ ∈ [1.54, 3.54]), where n₁ = 600 puts its second harmonic, every block lies below the subtorus in PE
(−0.035 … −0.072) and has O within ± 0.004 of it. So no peak at K = 1500; the expected second harmonic (≈ 0.2 of the
first, ≈ 0.008) is below the noise.

30.15 Conclusion of the round [Argument].
- On T^K the coset sup has no handle (30.11), and it is probably not even bounded: single tail defects and blocks
  have first harmonics growing like θ′ at positions fixed in L − 2θ′ (30.12, 30.14), and blocks with n₁ ≳ 320 put
  their second harmonics into the non-conceded stretches at every height. If second harmonics follow first ones
  (≈ 0.2, as for D − 2; invisible so far, ≲ 0.01 n₀ at K = 1500), the sup over cosets exceeds the subtorus by
  ≈ 10⁻³ θ′ n₀ there: unbounded, though tiny for any computable K. A band whose lower edge moves with K
  (log N_def ≈ 3.3 log log K for blocks) repairs it at the price of a factor log log N in Theorem B: the T^K route
  could at best give N log²N log log N, the fallback range, not the target.
- On Λ^⊥ none of this exists: defects and blocks are other cosets, the shared modes are constants, the subtorus mean
  has no Bragg peak in the chain's range, and the cross-piece share of the gradient in prime coordinates is ≈ 0
  (K = 126 and 399; in T^K coordinates at the same points +0.06 … +0.14 at K = 399). The price is S1(b), S1(c), S3,
  S4 of 30.13, all about random multiplicative coefficients.
- Recommendation: move steps 1–3 to Λ^⊥ and start with S1(b), the transfer from the T^K gradient to the prime
  gradient through the Euler-factor structure, without which nothing else on Λ^⊥ works; it can be tested first by
  splitting the measured prime gradient into its smooth-factor part and its truncation part.

## 31. Round 73: the subtorus route; turning a small prime is a frequency modulation of the zeros

User: 允许换 (move steps 1–3 to Λ^⊥), with a pasted note (下面是我的一些不严谨的想法): (1) turning b_p → b_p e^{iφ} multiplies
the untruncated sum by E_p = (1 − b_p p^{−s})/(1 − b_p e^{iφ} p^{−s}); every zero on the line moves by
δγ ≈ −Δarg E_p/θ′, whose first harmonic is 2p^{−1/2} sin(φ/2) cos(φ/2 − γ log p): a frequency modulation of e^{iLγ}
with index β = 4α p^{−1/2} sin(φ/2) (higher harmonics β_k = 4α p^{−k/2} sin(kφ/2)/k at k log p), so the smoothed
energy is E_φ(L) ≈ Σ_m J_m(β)² S(L + m log p); consequences: the first-order derivative along a small prime has no
main term (J_m² is second order in φ), only cross-term fluctuations (≈ √n₀) and the truncation boundary; stability
is set by the sidebands (Σ J_m² = 1), but at the lowest probe the low sidebands of p ≤ 11 land near 2θ′
(0.15, 0.44, −0.07, −0.41, −0.86, weights 0.24–0.33), so the tolerance should depend on the distance to the nearest
peak; consistency check: a growing spike at 2θ′ on the subtorus would leak a quarter to a third into the lowest
probe, so measure S on L − 2θ′ ∈ [−1, 1]; (2) the cheap test: turn b₂, b₃, b₅ by 0.5, 1, 2, π at K = 399, 1500 and
compare with the formula; (3) implications: fix the small primes whose sidebands stay flat (Harper's conditioning),
expect no log log in item 4 (zeros ignore the log-normal amplitude), but check Σ_p (∂_p E)² against the T^K
gradient for a log log K from Σ 1/p. Scripts rs_fmtest.py (+ rs_fmtable.py), rs_primegrad.py (option: kernel
average), rs_fastF.py; outputs fmtest_399/1500.npz/txt, fmtest_*_table.txt, primegrad_126/399/799/1500.npz/txt,
primegradk_126/399/799.npz/txt.

31.1 The formula [Argument]. Checked: δγ, the indices β_k, the Bessel expansion with the harmonics combined,
c_M = Σ_{m₁ + 2m₂ + 3m₃ = M} Π_k (−i)^{m_k} J_{m_k}(β_k), and the averaging of the cross terms over the pieces; the
note's numbers at the lowest probe check (sidebands 0.15, 0.44, −0.07, −0.41, −0.86; J_m² 0.23, 0.22, 0.33, 0.33,
0.29 at φ = π). Four things it leaves out:
- The truncation. For the sum cut at K, turning f(p) gives E_p f_K minus the terms that E_p f_K puts beyond K,
  B_p = c₁ f(p) p^{−s} (f_K − f_{K/p}) + …, c₁ = 1 − e^{iφ}: of size ≈ abs(c₁) p^{−1/2} √(log p), against
  ≈ abs(c₁) p^{−1/2} for the multiplier part (0.59 against 0.71 at p = 2, and larger than it from p = 3 on). It is not a
  small remainder, but it is low-frequency (local frequencies θ′ − log(np) ∈ (−log p, 0)): a slowly varying additive
  perturbation, whose zero shifts (smooth)/F′(γ) alternate in sign between neighbouring zeros and so couple L to
  L ± θ′ rather than to L ± log p.
- The term (arg f)′ next to θ′ in the denominator of δγ (small slopes amplify the shift, as in step 1).
- The amplitude: turning f(p) also changes abs(f), which moves complex zeros and the count.
- An exact constraint: f ↦ f χ_{p,φ} preserves the Haar measure of Λ^⊥, so E E_φ(L) = E S(L) for every φ. The
  formula's mean shift Σ_M w_M S̄(L + M log p) − S̄(L) (from the curvature of the smooth mean S̄) has to be cancelled by
  what it leaves out; it is ≤ 0.03 n₀ here.

31.2 No Gram spike on the subtorus [Numerics] (existing data, harm_126/399.npz, split_1500_d.npz). Largest bump of
a single configuration above a straight line on L − 2θ′ ∈ [−1.5, 1]: median 0.065, 0.037, 0.015 at K = 126, 399,
1500 (90% points 0.110, 0.070, 0.030), the same as on T^K (0.050, 0.033) and falling like K^{−1/2}; the a₁-flipped
coset has 0.30 and 0.39. The note's consistency check passes: the spike lives on the a₁-flipped coset only. So on
Λ^⊥ the small-prime sidebands at the lowest probe meet a smooth background, and the stability lemma needs no
distance-to-peak rule near 2θ′.

31.3 Turning b₂, b₃, b₅ [Numerics] (rs_fmtest.py; K = 399, 12 points; K = 1500, 6 points; energies averaged over the
kernel k; fmtest_399_table.txt, fmtest_1500_table.txt). Change E_φ − S across configurations against the predicted
change:
- K = 399: correlation +0.2 … +0.87 (typically +0.5), explained share of the variance 0.1 … 0.75 for φ = 1, 2, π;
  the residual is about as large as the explained part (sd 0.02–0.045 n₀ against 0.03–0.05).
- K = 1500: for p = 2 correlation +0.5 … +0.7, explained 0.2 … 0.45 (L − 2θ′ = 1.54, 2); for p = 3, 5 no useful
  correlation in 6 points (the single-configuration fluctuations are smaller there, sd 0.007–0.013).
- First order (φ = ± 0.5, odd part): mean 0 within the errors at both K, spread 0.03–0.06 n₀ per radian at K = 399 and
  0.012–0.029 at K = 1500, i.e. of order n₀/√K: no coherent response of size n₀, as the note said.
- Means of the changes are not informative here: the base samples sit 0.02 above the ensemble means (a long low tail
  of the per-configuration energy), and a turned point regresses towards the mean (Haar invariance).
So the modulation formula is the right smooth part, but a remainder of the same size is not in it.

31.4 The prime gradient against the T^K gradient [Numerics] (rs_primegrad.py, subtorus points; 100, 40, 15, 8
points at K = 126, 399, 799, 1500 for single probes; 60, 20, 8 for the kernel average):

| K (log log K) | single probe, L − 2θ′ = 1.54 / 2 / 4 | kernel k, 1.54 / 2 / 4 | share of p = 2 | p > 13 |
|---|---|---|---|---|
| 126 (1.58) | 0.58 / 0.55 / 0.52 | 0.53 / 0.52 / 0.45 | 0.47–0.53 | 0.14–0.16 |
| 399 (1.79) | 0.38 / 0.40 / 0.40 | 0.40 / 0.42 / 0.56 | 0.42–0.50 | 0.22–0.25 |
| 799 (1.90) | 0.40 / 0.48 / 0.44 | 0.25 / 0.25 / 0.27 | 0.27–0.43 | 0.18–0.38 |
| 1500 (1.99) | 0.45 / 0.42 / 0.42 | | 0.48–0.55 | 0.21–0.23 |

No log log K growth: the ratio falls from K = 126 to 399 and is flat at ≈ 0.4–0.45 from there. The note's Σ 1/p
estimate gives the cross-term part a coefficient ≈ 0.03 per unit of log log K relative to b (8α² n_J Σ_{p≤√K} 1/p
against 270 α² n_J), too small to see; the truncation parts add Σ_p (log p)/p ≈ log K, the same order as the T^K
gradient's Σ_n 1/n, which is why the ratio is flat. p = 2 carries about half of the prime gradient at every K, far
more than the cross terms alone would give (≈ 0.01 of abs(g)²): the rest of its first-order response comes from the
parts the formula leaves out (31.1).

31.5 Room on Λ^⊥ [Argument]. Lemma 2.0's entropy term on a torus of dimension d is 6 (b/n_z) d log(c₀/r). On Λ^⊥,
d = π(K) + 1 ≈ K/log K, so with b_× in place of b it is ≈ 6 · 270 α² (b_×/b) log(c₀/r)/log K: bounded as long as
b_×/b ≲ log K. A log log K in the self-bounding constant is harmless on Λ^⊥ (it would not be on T^K). So S1(b) needs
only that the first-order response of Φ to every prime is fluctuation-sized and that the total is ≲ log K times the
T^K-type bound; measured it is ≈ 0.4 times, flat.

31.6 What S1(b) looks like now [Argument]. For a prime p and a point of Λ^⊥,
∂_{φ_p} Φ = (modulation main term, zero) + Cross_p + Bound_p + Err_p, with Cross_p the cross terms between the
sidebands (≈ α p^{−1/2}, random over the pieces), Bound_p the response to the low-frequency truncation term B_p, and
Err_p the slope and amplitude corrections. What has to be proved: E_λ Σ_p abs(∂_{φ_p}Φ)² ≤ C log K · b E_λ Φ. The main
term is exact algebra (the multiplier E_p and the zero condition); Cross_p and Bound_p need decorrelation across
pieces (Lemma 2.2's density argument, on Λ^⊥ where every mode oscillates), Err_p needs the step-1 control of small
slopes and close pairs. The measured factor 0.4 leaves a margin of log K.

31.7 The needle on Λ^⊥, the thickened subtorus, and a correction to 30.15 [Argument + Numerics] (user: the needle
a_n = n^{iτ₀} is completely multiplicative, so it lives on Λ^⊥, where it is relatively large; later pasted notes:
also the L-function templates χ(n) n^{iτ}; a route map with decision rules before more numerics; route_map.md).
- The needle on Λ^⊥: Lemma 2.0's bound there is ≈ (4 + 1170 α²/log K) n₀, against the needle's (1 + 0.15 log K/α) n₀,
  so the premises must fail near the needle from log K ≈ 80–100 α^{1.5} on (Round 59: 80 α^{1.5}; my "20α" of the
  last reply dropped the entropy term). The cutoff needs a transition of Euclidean length ≥ 4√(Φ/b_×) ≈ 0.4 √K/α,
  more than the diameter π√(π(K) + 1) of Λ^⊥ from log K ≈ 60 α² on; a cutoff through the template overlap fails at
  once, since the overlap has an O(1) gradient in prime coordinates. So step 0 does not carry over to Λ^⊥.
- The thickened subtorus (Λ^⊥ times twists of size ≤ σ) does not help: ζ and the templates both have twist 0 and are
  separated only inside Λ^⊥, so the cutoff has to rise from 0 to 1 inside Λ^⊥ again.
- Correction to 30.15: the statement that the coset sup on T^K is "probably unbounded" counted the growing peaks but
  not the deficits beside them. Measured: the tail-defect profiles grow as a whole with θ′ from K = 399 to 1500
  (paired excess ratios 1.1–1.4 at the peaks and at the deficits, θ′ ratio 1.22; n = 17, 20, 32), and in the chain's
  stretch every defect and block coset is below the subtorus. If the shape stays fixed, defects never push the coset
  mean above the subtorus there; no known family does. The T^K route is not blocked by a known family; its core,
  the coset sup of O, has no proof idea.

## 32. Round 73 (continued): the decision rules of route_map.md, rules 1 and 2, the D/O split of Round 68, rule 4

User, after route_map.md: run rules 1 and 2 as written, with four additions: more templates (q = 3, 4, 5, 8, even
and odd, real and complex characters); the sensitivity of rule 2 written into the rule (paired design, the
excludable growth, shrinking gaps flagged); the K ≈ 3·10⁷ prediction of Round 68 split into D and O; rule 4 made
concrete (Conjecture D placed in the map, candidate tools for the coset sup with feasibility notes, Bochner first,
a definition of "no handle").

32.1 The needle is a moving peak [Numerics] (rs_ltemplate.py, rs_ltemplate2.py; K = 126, 399, 1500; templates are
single configurations, the reference is the mean of 10 / 10 / 6 random points of Λ^⊥). The excess of PE/n₀ over the
reference, as a function of d = L − 2θ′, is a peak with deficits on both sides. Its place moves right as c falls
(τ₀ = t − cK): d ≈ 0.45–0.55 at c = 3, 0.6–0.75 at c = 2, 0.75–0.95 at c = 1, 0.85–1.0 at c = 0.5, 1.0–1.25 at
c = 0.125. Peak heights at K = 399 → 1500: +0.47 → +0.64 (c = 0.125), +0.59 → +0.73 (0.5), +0.55 → +0.83 (1),
+0.73 → +0.99 (2), +0.86 → +1.12 (3). Kernel excess at d₀ = 1.54, K = 1500: +0.35 to +0.46 for every c in
[0.125, 2], −0.04 at c = 3 (its peak lies left of the stretch). The template family of step 0 is defined by
collapse to a Hardy-Z function at a height u = O(K) (§9.4), so it already contains these c; the range
[t − 5K, t − 0.5K] of §22 was only the range of one overlap measurement (I first took it for the family's range).

32.2 L-function templates [Numerics]. Round 48 (§9.1) had tested real characters with Euler factor 1 at p | q
(D = −3, −4, 5) at K = 126 and 399: weaker needles (max PE/n_z over α ∈ [1, 3] 1.15–1.43 against 1.65–1.86 for the
needle and 1.10–1.29 random), and §9.4 put them into the template family of R′; route_map.md's first version called
them untested, which was wrong. New here: all non-principal characters mod 3, 4, 5, 7, 8 (12 characters), at c = c′/q with
c′ ∈ {0.25, 0.5, 1, 1.5, 2, 3}: the zero density of L(s, χ) at height T is that of ζ at height qT, and the first run
with c ∈ {0.5, …, 5} for every q had missed the analogue of the needle range for q ≥ 5. Two forms:
- χ₀-form, χ(n) = 0 at gcd(n, q) > 1 (not a point of T^K): peaks of the needle's shape, +0.2 to +0.6 at
  d ≈ 0.1–0.4 at K = 1500 (+0.1 to +0.45 at K = 399), kernel excess at d₀ = 1.54 mostly ≤ +0.11.
- χ̃-form, completely multiplicative with χ̃(p) = 1 for p | q (on T^K and on Λ^⊥): peaks only +0.05 to +0.26, but
  the kernel excess at d₀ = 1.54 is positive for almost all of them at K = 1500, +0.02 to +0.12 (mod 3 highest,
  +0.09 to +0.125; mod 7 about +0.03; mod 8 about +0.01 to +0.06), against a reference spread of 0.012; from K = 399
  most rose by 0.03–0.04 (mod 3 flat). The needle there is +0.35 to +0.46.
- Principal characters are the needle with Euler factors removed and are as high as the needle.
- Single templates of other kinds: the needle times e(n/q), q = 3, 4, 5, has no peak and kernel excess −0.10 to
  −0.22; the needle times e^{iβ log² n} has a small peak at d ≈ 0 for β = 0.1 (+0.1 to +0.2) and is low in the
  stretch (−0.10 to −0.19), and is low everywhere for β = 0.5.
Complex characters behave like real ones, and no systematic parity effect shows: mean kernel excess of the χ̃-templates at
K = 1500 is +0.034 (even complex), +0.049 (even real), +0.048 (odd complex), +0.049 (odd real); by modulus it falls
with q, +0.105, +0.054, +0.070, +0.031, +0.015 for q = 3, 4, 5, 7, 8 (K = 399: +0.096, +0.018, +0.035, +0.017, −0.023). Rule 1: needle-like but weaker, as
Round 48 found for the real characters, so the template family of R′ is extended from real to all characters, the
χ̃-templates with ψ = (χ̃(p))_{p|q} free:
1 + ω(q) dimensions per character, polynomially many characters even for q up to K, so the cut measure stays of
order e^{−cK}. The direction does not change. Remark: judging by the kernel at d₀ = 1.54 alone would have called the
χ₀-templates "not needle-like" and missed that the needle at c = 3 has the highest peak.
Why the χ₀-template is a needle (Argument): if the K-term sum is L(s, χ) on the window (true for qT/2π < K), the
functional equation gives f*/f = ε̄ e^{2iθ_χ}, so F = 2 Z_χ(T) cos(θ(v) − θ_χ(T) + arg ε/2) + C0, a product of two
real-zeroed factors, as for the needle. The same argument covers χ̃ with a smooth non-vanishing Euler factor, so it
does not explain why the χ̃ peaks are lower; open.

32.3 Uncovered families, rule 2 with the sensitivity [Numerics] (rs_split_big.py classes add:q:a, chirp:β, dd:n₁:n₂,
dblk:n:n₁:ε; rs_gapgrowth.py; K = 399 with 100 configurations, K = 1500 with 40; all classes built from the same
multiplicative f). Gaps coset − Λ^⊥ in units of n₀ at d₀ = 1.54 (K = 399 → 1500), errors 0.003–0.005:
| class | PE | O |
|---|---|---|
| f·e(n/3) | −0.161 → −0.150 | −0.034 → −0.032 |
| f·e(n/4) | −0.171 → −0.166 | −0.034 → −0.035 |
| f·e(n/5) | −0.196 → −0.190 | −0.044 → −0.043 |
| f·e^{0.1 i log² n} | −0.104 → −0.152 | −0.047 → −0.069 |
| f·e^{0.5 i log² n} | −0.295 → −0.292 | −0.138 → −0.124 |
| defects at 17 and 64 | −0.069 → −0.069 | −0.028 → −0.021 |
| defects at 20 and 100 | −0.059 → −0.069 | −0.021 → −0.024 |
No coset is above Λ^⊥ at any probe d₀ ∈ {1.54, 2, 2.5, 3}. The change per unit θ′ has error 0.0035–0.0048, so a
growth below about 0.01 n₀ per unit θ′ (2σ) cannot be excluded by this pair of runs. Shrinking by more than 2σ:
only O of the β = 0.5 chirp at d₀ = 1.54 (+0.011 ± 0.0035 per unit θ′); a linear extrapolation closes the gap near
K ≈ 10⁸ (above 1.5·10⁶ within 2σ), and at d₀ ≥ 2.5 the same gap widens. Marked pending, as the rule says.
The first defect-plus-block class (block at [600, 660]) is void as a pair: at K = 399 the block does not exist, so the
two K compare different cosets. Rerun with blocks [200, 220] and [300, 390] (32.4).

32.4 Blocks inside both ranges [Numerics] (split_399_blk2.npz, split_1500_blk2.npz). K = 399, O gaps at d₀ = 1.54, 2,
2.5, 3: single defect at 20: −0.022, −0.022, −0.015, −0.009; block [200, 220]: −0.004, +0.003, +0.007, +0.002
(± 0.004); defect + block [200, 220]: −0.017, −0.013, −0.007, −0.005; block [300, 390]: −0.001, +0.004, +0.003,
−0.001; defect + block [300, 390]: −0.015, −0.012, −0.009, −0.007. PE gaps all negative (−0.02 to −0.10).
K = 1500 (40 configurations), O gaps at the same probes: single defect at 20: −0.016, −0.019, −0.021, −0.021;
block [200, 220]: −0.014, −0.011, −0.008, −0.006; defect + block [200, 220]: −0.019, −0.014, −0.011, −0.010;
block [300, 390]: −0.019, −0.016, −0.012, −0.010; defect + block [300, 390]: −0.021, −0.018, −0.013, −0.011
(± 0.003–0.004); PE gaps −0.057 to −0.133. No gap shrinks by more than 2σ; the block gaps in O widen from ≈ 0 to
−0.006 … −0.019 (−0.006 to −0.015 per unit θ′). Defect plus block is covered. Round 72's "O ± 0.004" for blocks was O
at the place of the largest PE in the stretch (d ≈ 2.5–3.5); its profile gives −0.01 to −0.02 at d ≈ 1.5–2, as here.

32.5 Round 68 split into D and O [Numerics] (rs_tailcoef.py; independent-phase samples of rs_split.py, 4400 at
K = 126 and 1500 at K = 399; relations ab = cd with numbers ≤ 96 and one number > n₀ = 16: 3646). For Q = n_b, D, O
the Monte Carlo coefficient c_Q = 2 E[(Q − EQ) cos(φ_a + φ_b − φ_c − φ_d)] (over E n_b for n_b, over E PE for D and
O) is projected on the first-order count pattern κ (abcd)^{−1/2}/H² of Round 68; Round 68 assumed slope 1 for the
whole energy. Slopes (d₀ = 1.54 / 2.0):
| | K = 126 | K = 399 |
|---|---|---|
| n_b | 1.32 ± 0.09 / 1.32 ± 0.09 | 1.65 ± 0.26 / 1.67 ± 0.26 |
| D | 1.72 ± 0.16 / 1.69 ± 0.16 | 1.87 ± 0.37 / 1.81 ± 0.36 |
| O | 0.98 ± 0.29 / 1.02 ± 0.29 | 0.92 ± 0.58 / 0.70 ± 0.57 |
With numbers ≤ 48 only, K = 399 gave −0.66 ± 0.76 / 0.09 ± 0.73 for O: the estimate is not stable at that size. With
numbers ≤ 128 (7091 tail relations) K = 399 gives n_b 1.40 / 1.43, D 1.61 / 1.56, O 1.22 ± 0.53 / 0.97 ± 0.52,
within the errors of the ≤ 96 values, so those are the ones quoted. Reading: D carries about two thirds of the coherent pattern, but O alone carries
what Round 68 assumed for the whole energy (s_O ≈ 1). The failure point of an entropy argument run on O with a fixed
head therefore stays: C_tail scales as s_O², K_fail ≈ 3·10⁷/s_O², i.e. 2·10⁷–6·10⁷ at the K = 126 value. It is a T^K
failure point, and the way out is the one of §26.7 (project the atoms out, pay with the coset sup). Not measurable:
the part of O's coefficients not aligned with the pattern; the noise floor of the noise-corrected sum of squares is
10 (K = 126) to 40 (K = 399) times the pattern's own sum of squares, and a large unaligned part would bring the failure
earlier. The first-order κ also underestimates the count itself (slope 1.3–1.7, rising with K).

32.6 Bochner, first test [Numerics] (rs_bochner.py, same samples, numbers ≤ 64, 1395 relations). On T^K/Λ^⊥ the
coordinates are the defects δ_n at composite n; the single-defect modes at n = pq or p² are the relations
1·n = p·q. Family sums of O's coefficients (10⁻³ of E PE, K = 126 / K = 399, d₀ = 1.54): single-defect modes (22)
+9.1 ± 7.2 / +3.1 ± 7.4; relations 1·ab = a·b with a or b composite (58) +43.1 ± 11.7 / +24.3 ± 11.9; relations
without 1 (1315) +12.5 ± 53.8 / +80.4 ± 60.0; the family 1·2m = 2·m +7.7 ± 8.5 / +5.0 ± 8.3. No family is
negative; the single negative coefficients seen with numbers ≤ 48 were noise at the family level. One mode is
negative at both K and both probes: n = 4 (a₁a₄ = a₂²), −2.7, −3.3 (K = 126), −2.0, −2.7 (K = 399), ± 1.5 each,
combined −2.65 ± 1.1 (2.4σ), about 10⁻³ n₀. D's coefficients on relations with 1 are strongly negative and grow:
single-defect modes −22 → −35, family 1·2m = 2·m −22 → −50 (×10⁻³ E PE); D is far from positive definite, which is
where the a₁-flip excess lives; D is capped.

32.7 A heuristic for PE beyond the Gram line [Argument]. Where F has only real zeros and f is not small, the zeros
are the points Φ(v) = θ(v) + arg f(v) ≡ π/2 (mod π); Poisson summation, Σ_k δ(v − v_k) = (Φ′/π) Σ_j (−1)^j e^{2ijΦ},
and the term j = −1 at L = 2θ′ + d give Σ_k e^{iLv_k} ≈ −∫ e^{idv} (Φ′/π)(f̄/f)(v) dv locally. So PE(2θ′ + d) is
approximately the local power spectrum of the unit-modulus phase field Φ′·f̄/f at frequency d. Turning f(p)
multiplies the field by a factor of period 2π/log p, and the spectrum is shifted by multiples of log p: the
frequency-modulation formula of §31.1 is a special case. On Λ^⊥ the field is nearly a product over primes of
independent periodic factors (Euler product), and its spectrum is a convolution of positive measures. The needle is
outside this picture: its f vanishes on the real line, arg f jumps by π, and the zero set is the union of the zeros
of f and the cos-lattice.

32.8 Rule 4 written out (route_map.md §6, §7). Candidate tools for sup_g A(g): T1 Bochner (not rejected; the first
test passes at the family level, n = 4 pending; no structural reason, and the obstruction is that O is a spectral
functional of a phase field, not a moment), T2 Gaussian comparison by cumulants (rejected: the absolute 4th-order
sum grows like (log K)²), T3 domination by D (rejected: loses log K by construction), T4 variational (rejected as a
sup tool; the Hessian condition kept as a test), T5 reduction to explicit families (rejected: no mechanism), T6
avoiding the sup (level sets need e^{−cK}, which with stability is the sup again; the ζ-only version is a change of
strategy). "No handle" is defined as: every tool has a note and each note ends in one of (a) the quantity it needs
fails in the data, (b) it loses at least log K by construction, (c) it reduces to the coset sup itself. Not yet
triggered. Why the sup and not a level set: stability turns a measure bound into a pointwise one only if the
measure is ≤ e^{−cK}, and the 4th-order chaos tail of A gives about K^{−1/2} at the level n₀. Conjecture D is placed
as the weakest link of the chain (task ⟸ D ⟸ NA_B ⟸ NA_loc ⟸ energy bound); it would replace steps 0–4 and
Theorem B's input; it needs a non-alignment mechanism valid for every N; the fake worlds same/alt of Rounds 16 and
25 satisfy RH and violate it, so any proof must use the arithmetic origin of the zeros.

32.9 How far the needle family reaches, and its distance from ζ against the cutoff [Numerics + Argument] (user: how
far does the needle family extend towards small c, and how does its distance from ζ compare with the length the
cutoff transition needs?; rs_ltemplate.py at small and negative c, rs_needlejit.py, rs_needledist.py).
- Reach. By definition (§9.4) the family is every collapse at a height u = O(K); Round 47 used
  τ₀ ∈ [t − 10K, t + l + 10K], i.e. c ∈ [−15, 10]. Energies at K = 399 (kernel excess at d₀ = 1.54 / largest excess
  and place; reference of 4 points, about 0.02 low): c = 0.0625: +0.47 / +0.48 at d = 1.35; 0.03125: +0.32 / +0.52 at
  1.10; 0: +0.35 / +0.45 at 1.10; −0.5: +0.38 / +0.39 at 1.50; −2: +0.35 (+0.61 at d₀ = 2) / +0.73 at 2.70; −5: +0.46 /
  +0.56 at 1.25. Every tested c from 3 down to −5 is a needle; for c ≤ 0 the window contains u = 0, where the K-term
  sum aligns to ≈ 2√K, and the needle survives; at c = −2 the peak sits in the middle of the chain's stretch.
- Core radius. Gaussian phase jitter of sd η per coordinate (Euclidean distance ≈ η√K), K = 399, two draws: c = 0.5,
  kernel excess at 1.54 +0.28 (η = 0), +0.06 / +0.17 (0.2), +0.03 / −0.07 (0.35), +0.01 / −0.04 (0.5), −0.15 / −0.20
  (0.8); c = −2: +0.30 (0; +0.57 at d₀ = 2), +0.09 / +0.05 (0.2; +0.15 / +0.13 at d₀ = 2), −0.06 / −0.04 (0.35),
  −0.13 / −0.14 (0.5). The excess is gone by η ≈ 0.35: core radius 0.2–0.35√K for both (§9.2 with uniform jitter:
  0.12–0.29√K; §14.3 took 0.5√K for safety).
- Distance. ζ's window is the point a_n = 1; on the template curve it is τ₀ = 0 (c ≈ 2πK), a parameter distance ≈ t
  from the needle arc, so extending c within O(1) does not move the family towards ζ. Minimum geodesic distance on the
  flat torus (random points: π√(K/3) = 1.81√K), over the whole Round 47 range: ζ-template 1.23, 1.37, 1.50√K at
  K = 126, 399, 1500; χ̃-templates mod 3, 4, 5 1.04–1.17√K (126), 1.24–1.39√K (399) and 1.45–1.51√K (1500). The minimum is below the random
  level because at some τ₀ the phases of the small primes are all near 0 together; going from the arc [0.125, 3] to the
  whole range lowers it by 3–5%. On a head of M coordinates the distance shrinks like √M: M = 0.5K: 0.71, 0.84, 0.99√K;
  M = 0.1K: 0.11, 0.23, 0.32√K (K = 126, 399, 1500).
- Against the cutoff. Needed: core plus transition, 0.2–0.35√K + 4√(Φ/b) ≈ 0.24–0.34√K/α, i.e. 0.44–0.69√K at α = 1
  (0.74–0.84√K with §14.3's 0.5√K core). On the full torus it fits with a factor ≈ 1.8–2.5 at K = 399–1500, growing
  with K and α. route_map.md's "8% of the diameter, fits" left out the core and used a typical point instead of the
  closest one. With the head-overlap cutoff of §15.1 the transition length does not shrink with M while the distance
  does: M = 0.5K fits (0.84–0.99√K against 0.49–0.59√K, core 0.35√M), M = 0.1K does not at K ≤ 1500 (0.23–0.32√K
  against 0.35–0.45√K); asymptotically (d → 1.81√M) M = 0.1K fits by a factor 1.3–1.6. So the lower end M = 0.1K of
  §15.1 is not usable at accessible K; the head should be at least about K/3.

32.10 Bochner, second round [Numerics + Argument] (user: 可以，你做吧 — fix the sign of the n = 4 mode with more samples,
test 6-term relations, think about comparing the phase-field spectrum across cosets).
- Head relations follow the first-order pattern (rs_tailcoef.py, head projection added). On the 46 relations with all
  numbers ≤ 16, slopes on κ (abcd)^{−1/2}/H² (K = 126 / 399, d₀ = 1.54 and 2.0): n_b 2.34, 2.30 / 1.96, 1.94;
  D 2.07, 2.03 / 1.97, 1.93; O 0.43 ± 0.16, 0.29 ± 0.16 / 0.27 ± 0.14, 0.45 ± 0.13 (combined about 0.35 ± 0.07,
  ≈ 5σ). The pattern is negative on 13 of the 46 at K = 126 and on 26 at K = 399 (pattern sum −11.6 → −31.0, 10⁻³), as
  κ → κ_∞(1, 1, 1, 1) ≈ −10 for fixed small relations (§26.6); O's measured head sum goes from +34 ± 10 to −8 / −19
  ± 10. So the first-order theory predicts negative O coefficients on relations among small numbers, more of them as K
  grows, each shrinking like κ/H²; the n = 4 mode is one (pattern −6.7, times 0.35 ≈ −2.3; measured −2.65 ± 1.1).
  Exact positive-definiteness of the coset mean is expected to fail.
- Quadrature over the defect's own phase (rs_quadmode.py, 40 samples at K = 126): per-sample variance down by about
  4, three extra evaluations per mode, so no net gain (O's first harmonic in φ₄ carries about a tenth of O's
  variance). More plain samples instead (split_126_c/d/e, 3 × 7000, running).
- Degree 6 (rs_bochner6.py, 24861 relations abc = def with numbers ≤ 48): no negative family for O. Single-defect
  modes of Ω(n) = 3 (1·1·n = p·q·r, n = 8, 12, 18, 20, 27, 28, 30, 42, 44, 45): O sum −3.6 ± 4.9 (K = 126), +7.0 ± 4.7
  (K = 399), single modes within 2.2σ; other relations with 1: +179 ± 87 / −82 ± 79; without 1: +2 ± 208 / −259 ± 197;
  counts beyond ±2 se as expected from noise. D is positive on these modes (+8.2 ± 2.7 → +15.7 ± 3.0), unlike degree 4.
- Phase-field proxy (rs_phasefield.py, rs_phasefield_check.py; the j = −1 Poisson term after one integration by parts,
  PE_ph(L) = Σ_J |(L/2π) ∫ g_J e^{iLv − 2iθ} (f̄/f) dv|²; 1000 samples at K = 126). Mean 0.12–0.20 n₀ against PE 0.60;
  correlation across samples with PE +0.15 … +0.25, with O +0.14 … +0.28; correlation of its 46 head coefficients with
  O's +0.10 / +0.14 at the chain's probes (+0.47 at d₀ = 0.5). The proxy is not a model of the energy there: with random
  coefficients arg f has content near frequency 2θ′, the zeros sample it discretely, and the higher Poisson terms
  (aliasing) are not small. The proxy itself has negative coefficients on small relations: n = 4 mode −5.9 ± 1.1
  (d₀ = 1.54), head sum −34 ± 8. So the statement proposed in route_map.md §6 ("the Euler product makes the phase-field
  spectrum largest on [1.54, 3.54]") is false already for the proxy; that line of attack is closed.
- How to compare cosets [Argument]. Exact and usable: (i) for every g the process f_g is stationary in v; (ii) its
  covariance does not depend on g; (iii) A(g) = Σ_{k∈Λ} Ô_k e^{ik·g} with the T^K coefficients, so cosets differ only
  through relations. The working comparison is the relation expansion with the measured or first-order coefficients:
  A(g) − A(0) = E PE Σ_{k∈Λ⁺} c_k (cos k·g − 1), c_k ≈ s κ(k)/(H² √(abcd)) at degree 4. Negative c_k alone do not
  make a coset higher, because relations are tied (1·4 = 2·2, 1·16 = 4·4, 2·8 = 4·4 and 1·16 = 2·8 cannot all have phase
  π); the question is the sup of this quartic trigonometric polynomial in the defects. First quantity to compute: the
  total negative mass Σ_{c_k<0} |c_k| as a function of K (a crude upper bound for the gain), then a climb of the
  first-order form over the defects (a first-order coset climb).
- T1 status: the exact form is now in category (a) of route_map.md §6 (the first-order theory and the K-trend contradict
  the sign it needs, and so does its proposed mechanism). Replaced by T1′: the sup over cosets of the first-order form is
  attained at Λ^⊥ up to O(1) n₀, plus control of higher orders. Not rejected.

32.11 The model function compiled; the finder checked by the argument principle [Numerics] (user: 可以改, with an
equivalence test that includes needles, defects, near-double zeros and an independent count; rs_numbaF.py,
rs_zerotest.py, rs_zerolocate.py).
- rs_numbaF.make_numba_F: the same algorithm as make_fast_F (an exponential per prime, a product per composite, for
  n^{−iτ} and n^{+iτ}), the four sums accumulated per point in a compiled loop. 3000 points: 9.5 against 33.5 ms
  (K = 126, against Model.F), 22 against 130 ms (K = 399), 79 against 126 ms (K = 1500, against make_fast_F); a whole
  configuration at K = 1500: 2.8 against 4.35 s (the scan, 0.75 s, is unchanged). Values agree to 2·10⁻¹⁰ (K = 126),
  4·10⁻⁹ (K = 399; the composite phases are products instead of direct exponentials), 5·10⁻¹⁴ (K = 1500, same algorithm).
- Equivalence at K = 126, 29 configurations (8 random T^K, 8 multiplicative, needles at c = −2, 0, 0.5, 2, χ̃ mod 3,
  a₁ flipped, powers of 2 flipped, and constructed near-double zeros: real pairs and complex pairs at separations
  2·10⁻³, 5·10⁻⁴, 10⁻⁴, below the 0.004 scan grid): same number of zeros everywhere; largest position difference
  8·10⁻⁸ (the 10⁻⁴ pair), otherwise 10⁻¹⁰–10⁻⁹; largest relative difference of PE, D, N, n_b 7·10⁻⁹.
- The argument principle (winding number of F around (t, t + l) × (−Y, Y)) finds what both versions miss: two of the
  8 random T^K points lack a complex pair each (192.284 ± 0.174i and 45.994 ± 0.157i, against Y = 0.183): pairs near the
  edge of the search band whose real-axis signature is too weak to seed Newton; their weight in D is below 0.03 each
  (D ≈ 600 per window), so the energies are not affected, but zero counts near the band edge are. The constructed real
  pair 10⁻⁴ apart lost one of its zeros; pairs that close are rare in the ensembles. All other configurations,
  needles and defects included, have winding number = zeros found.
- K = 399, 26 configurations: the same picture. Random T^K points miss 2–4 zeros each in 3 of 6 (band-edge complex
  pairs, both versions alike). One multiplicative point differs: the numpy version found 3306, the compiled one 3307,
  the winding number is 3307. The extra zero is one of a real pair 0.0033 apart; with numpy F, Newton left the other
  one with Im = −1.9·10⁻⁹, above the 10⁻⁹ that zeros() uses to call a root real, so it was kept as a 'complex' root
  (its conjugate merged with it in the rounding), and the partner search, which starts only from real roots, never
  ran. At the constructed pairs 5·10⁻⁴ and 10⁻⁴ apart both versions are off by 1–3 against the winding number and
  differ from each other. A fix (call roots with |Im| < 10⁻⁷ real when F changes sign there, then search partners;
  a per-piece winding check for the band edge) changes the shared finder and is left for the user to decide.
- rs_split.py and rs_split_big.py now use the compiled F by default; RS_F=numpy restores the old one.

32.12 Prime-power flips: the whole family 1·2m = 2·m at phase π [Numerics + Argument] (user's point 1: flip a_n at
n = 2^k, k ≥ 1, only; then every relation 1·2m = 2·m has phase π, the m not a power of 2 through g₂ = π, the m = 2^j
through g_{2m} − g_m = 0; also flip the powers of 3; compare with η; class pow:p:x of rs_split_big.py,
rs_firstorder_coset.py).
- Measured, K = 399 (100 configurations, paired against Λ^⊥; d₀ = 1.54, 2, 2.5, 3): powers of 2 flipped PE −0.250,
  −0.261, −0.255, −0.240, O −0.147, −0.165, −0.167, −0.160 (± 0.004); powers of 3 flipped O −0.116, −0.122, −0.121,
  −0.102; η (every even n flipped) O −0.019, −0.021, −0.016, −0.010; powers of 2 turned by π/2 O −0.071, −0.093,
  −0.108, −0.108. The point that cashes in the whole negative family at once is far below the subtorus, much lower
  than η. K = 1500 (40 configurations; d₀ = 1.54, 2, 3): powers of 2 O −0.135, −0.159, −0.178, PE −0.226,
  −0.242, −0.247; powers of 3 O −0.116, −0.124, −0.133; η O −0.016, −0.014, −0.016; powers of 2 by π/2 O −0.058,
  −0.082, −0.109 (± 0.003–0.004). The gaps do not shrink from K = 399 to 1500. Covered.
- n = 4 mode with all 16325 samples at K = 126: O −2.5 ± 0.8 (d₀ = 1.54), −2.1 ± 0.8 (d₀ = 2); with K = 399,
  −2.4 ± 0.7 and −2.2 ± 0.7 (3.1–3.4σ), as first order predicts (pattern −6.7 × slope 0.35 ≈ −2.3). n = 6: −2.1,
  −2.2 ± 0.8; n = 9: +1.8, +1.3 ± 0.8. Head slope of O at K = 126 with all samples: 0.31 ± 0.09, 0.22 ± 0.08.
- First order (rs_firstorder_coset.py, κ at α = 1.129 for K ≤ 399, 1.105 beyond; (A(g) − A(0))/(s E PE), s the slope of
  §32.10): powers of 2 −0.147, −0.156, −0.155, −0.148 at K = 126, 399, 1500, 3000 (head part +0.03 … +0.06, the rest
  −0.13 … −0.21); powers of 3 −0.117, −0.114 (K = 126, 399); η −0.19, −0.27, −0.37, −0.44; π/2 version −0.074, −0.078.
  With s ≈ 0.35 on the head and ≈ 1 elsewhere this gives O ≈ −0.11 n₀ for the powers of 2 at K = 399 (measured −0.15)
  and −0.08 for the powers of 3 (measured −0.12): right sign and size. For η it gives O ≈ −0.17 against −0.02 measured
  and PE ≈ −0.45 against −0.09: far off. η keeps coprime multiplicativity (it only changes the Euler factor at 2, as do
  the Euler-factor twists of §29.2, all slightly below the subtorus at K = 126), the power flips do not; the degree-4
  expansion cannot tell these apart, and the true coset mean rewards the Euler-product structure far more than it does.
- Negative mass by family, first order (Σ |pred| over pred < 0, K = 126, 399, 1500, 3000): head 0.020, 0.032, 0.040,
  0.042 (saturating; it must fall like κ_∞/H² eventually); 1·2m = 2·m with 2m > 16: 0, 0.002, 0.007, 0.010; other
  relations with 1: 0, 0.003, 0.011, 0.016; the rest: 0, 0.0001, 0.004, 0.009; total 0.020, 0.038, 0.062, 0.077. The head
  is bounded as the user said; what grows is not one family but the whole region of relations among numbers ≤ K^ε
  (all ν near 1, where κ → κ_∞ < 0), about like (log K)². The crude bound sup A − A(0) ≤ 2 E PE Σ s |c_k| over c_k < 0
  is about 0.06–0.09 n₀ at K = 3000 and fails only at very large K.
- T1′ restated (user's point 2): the first-order form is a proxy with errors of its own, and they are not small: the
  count coefficients are 1.3–2.3 times first order, some head signs differ, and η is mispredicted by +0.15 n₀ (O) and
  +0.36 n₀ (PE). So T1′ must carry the first-order error, and any high point found on the first-order form must be
  measured with real zeros. The η case shows in which direction the proxy errs: it underrates Euler-product cosets.
  Reformulation suggested by the data: cosets that keep an Euler product (coprime-multiplicative coefficients,
  a_n = f(n) Π_p ε_p(v_p(n)), local factors changed at a few primes) are slightly below Λ^⊥, cosets that break it are
  far below; if that holds, the coset sup is a sup over local factors at small primes, a low-dimensional question.

32.13 T7, the multiplicative twists, and the dichotomy for the rest [Numerics + Argument] (user: record T1′ as (c) on
all cosets and write T7's note in two halves; first the decay of the prime-square contributions with p, then a
mechanism for the cosets that break the Euler product; class mt:p:k:x of rs_split_big.py, rs_multdist.py,
rs_firstorder_coset.py with point and general twists).
- T7: g a unimodular multiplicative function; modulo Λ^⊥ one local factor per prime, F_p(z) = 1 + z +
  Σ_{k≥2} g(p^k) z^k, the standard one 1/(1 − z).
- Per-prime contributions, measured (K = 399, 100 configurations, paired; the z² coefficient of F_p turned by π, i.e.
  every n with v_p(n) = 2; d₀ = 1.54 / 2 / 3): p = 2: PE −0.111 / −0.102 / −0.085, O −0.021 / −0.016 / −0.005;
  p = 3: PE −0.043 / −0.039 / −0.030, O −0.007 / −0.003 / +0.005; p = 5: PE −0.005 / −0.004 / +0.002, O −0.001 /
  +0.001 / +0.006; p = 7: PE −0.003 / +0.001 / +0.005, O −0.002 / +0.002 / +0.007 (± 0.003–0.005); p = 2 turned by
  π/2: O −0.015 / −0.011 / +0.002. The decay is faster than p^{−2} and compatible with p^{−3}; p^{−1} is excluded
  (p = 5, 7 would be −0.026 and −0.018 in PE). The single point n = p² turned instead (not multiplicative): O −0.095,
  −0.035, −0.019 for p = 2, 3, 5 (d₀ = 1.54): changing one eighth of all coefficients consistently with the Euler
  product costs a fifth of what changing a₄ alone costs. To watch: O at d₀ = 3 for p = 3, 5, 7 is +0.005, +0.006,
  +0.007, each 1–2σ (K = 1500 running).
- First order on the same twists (s E PE units, K = 399 / 1500 / 3000): p = 2 −0.226 / −0.311 / −0.362, 3 −0.142 /
  −0.200 / −0.235, 5 −0.049 / −0.079 / −0.096, 7 −0.020 / −0.036 / −0.045, 11 −0.005 / −0.011 / −0.014, 13, 17, 19, 23
  −0.009 … −0.0015 at K = 3000: all negative, decay about p^{−3}. Against the measured deficits it is 3–10 times too
  large on this family, as for η.
- Distances (rs_multdist.py, K = 399; weighted squared distance over H to the nearest completely multiplicative
  twist, d_M², and to the nearest multiplicative one, d_T7²; a random point has about 2): Euler-factor twists and the
  mt twists d_T7² = 0 (d_M² 0.03–0.55); powers of 2, 3 flipped 0.59, 0.30, by π/2 0.17; a₁ flipped 0.61; single defects
  4/(nH) (0.02–0.15); two defects 0.04; blocks 0.06–0.16; additive twists 0.56–0.76; chirps 0.08 (β = 0.1), 0.81 (0.5).
  Measured O deficits at d₀ = 1.54 against d_T7²: not monotone. Blocks (0.06–0.13) lose 0 to 0.004; additive twists
  (0.56–0.76) lose 0.03–0.04, i.e. sit at the T^K plateau (O ≈ 0); the power flips (0.17–0.59) lose 0.07–0.15, i.e.
  go below the plateau; the β = 0.5 chirp (0.81) loses 0.14. Changes at small n cost far more than changes of the same
  weighted size at large n. No coset far from the multiplicative family is above the plateau; every coset near it is
  just below Λ^⊥.
- First order as a distance (rs_firstorder_coset.py on all measured cosets, ratio measured O / first-order prediction
  with s E PE, E PE = 0.587): powers of 2, 3, powers of 2 by π/2, β = 0.1 chirp 0.82–1.02; single and double defects
  0.4–0.8; blocks 0.006–0.06; additive twists 0.10–0.13; η 0.07. So the degree-4 form describes twists that act on
  small numbers, and overrates by an order of magnitude the deficits of twists that are spread over many large numbers
  (those saturate at the plateau) and of multiplicative twists.
- Reading for the note: the target form of half 2 is a dichotomy, not monotonicity: near the multiplicative family,
  A(g) ≤ A(nearest multiplicative twist) + a stability term; far from it, A(g) ≤ plateau + small. Half 1 has a
  computable target (local factors at p = 2, 3, maybe 5, with large primes perturbative); both ends of half 2 lack
  tools (a stability constant for coset means; a Halász-type decorrelation for zero energies).

32.14 T7: the topological and the smooth part; the relation-weighted distance; K = 1500 [Theorem (elementary) +
Numerics] (user: (1) a flipped z² coefficient gives F_p = (1 − 2z² + 2z³)/(1 − z) with a zero inside the critical
disc for p = 2, 3 only, and Rouché keeps p ≥ 7 zero-free; (2) a Halász-style distance weighting small numbers, with a
saturation curve; (3) if the small positive values at d₀ = 3 persist, compare maxima over the probes).
- Zero-free local factors [elementary, proved here]. For F(z) = 1 + z + Σ_{k≥2} c_k z^k with |c_k| = 1 (any
  Euler-product-preserving local factor, normalised by absorbing g(p) into f(p)), |F(z)| ≥ 1 − |z| − |z|²/(1 − |z|)
  = (1 − 2|z|)/(1 − |z|) > 0 for |z| < 1/2. The critical disc has radius p^{−1/2}, below 1/2 exactly for p ≥ 5. So for
  p ≥ 5 no choice of local factor puts a zero of the Dirichlet series to the right of the critical line through that
  prime; this covers p = 5, where the user's Rouché estimate was not enough. A topological part exists only at p = 2, 3.
- The flipped z²: roots of 2z³ − 2z² + 1 are −0.5652 and 0.7826 ± 0.5217i (modulus 0.9406); z₀ = −0.5652 gives zeros of
  the series on Re s = 0.823 (p = 2) and 0.519 (p = 3), outside the disc for p = 5 (Re s = 0.354). Each such zero, at
  1/2 + y₀, gives a conjugate pair of zeros of F at Im = ±y₀ (f* vanishes there and e^{iθ} f is smaller by e^{−2θ′y₀}),
  i.e. two real zeros less. Counted over the window (l log p / 2π local zeros, weight e^{−2L y₀} w_cut² kept per moved
  zero): predicted D change at K = 399 −0.087 for p = 2 (measured −0.090), −0.057 for p = 3 (measured −0.036). The
  number of zeros inside the disc is ≥ 0 and is 0 for the standard factor, so the topological part only lowers D.
- K = 1500 (rs_split_big.py, 40 configurations; d₀ = 1.54 / 3): z² of F_p turned by π, PE p = 2, 3, 5, 7 −0.090,
  −0.052, −0.019, −0.009 / −0.076, −0.040, −0.011, −0.002; O −0.017, −0.017, −0.010, −0.007 / −0.009, −0.006, −0.002,
  +0.000 (± 0.003–0.005): every prime and every probe ≤ 0 within the errors; the K = 399 values +0.005, +0.006, +0.007 at
  d₀ = 3 are not reproduced. Decay at K = 1500 fits p^{−2} (p = 5, 7 predicted from p = 3: −0.0187, −0.0096, measured
  −0.0188, −0.0088), excludes p^{−1} (3.3σ, 4.3σ),
  is less steep than at K = 399 (there p² close to K leaves few n with v_p(n) = 2). The contributions of p ≥ 5 grow with
  K (PE p = 5: −0.005 → −0.016), as first order does (about like log K); all are deficits. Single point n = p² at
  K = 1500: O −0.117, −0.062, −0.019 (p = 2, 3, 5): again far larger than the multiplicative change.
- Relation-weighted distance (rs_reldist.py; Δ = Σ (abcd)^{−1/2} (1 − cos k·g) / Σ (abcd)^{−1/2}, K = 399): the
  fit O = −G (1 − e^{−Δ/Δ₀}) over the 18 cosets that break the Euler product gives G = 0.081, Δ₀ = 0.28 with rms
  residual 0.038 (PE: G = 0.23, Δ₀ = 0.32, rms 0.046), as large as the signals. Two groups: saturating (blocks, double
  defects, additive twists: near Λ^⊥ or at the plateau; blk:300:0.3 at Δ = 0.29 loses 0.001 in O) and overshooting
  (a₄ alone, powers of 2 and 3, the β = 0.5 chirp: 0.05–0.11 below the plateau; a₄ alone at Δ = 0.30 loses 0.095). Even
  (abcd)^{−1/2} gives large numbers too much weight. The two groups have opposite mechanisms (real-zero share at K = 399:
  Λ^⊥ 0.745, T^K about 0.66): the overshooting group has more real zeros than the subtorus (powers of 2 flipped
  0.797, by π/2 0.766, powers of 3 0.754): the zero set becomes more regular, Gram-locked as for a₁ flipped, and O
  falls below the plateau; the saturating group moves towards the T^K share (additive twists 0.66–0.69, blocks
  0.66–0.71); the topological part of T7 lowers it (powers of p² turned at p = 2, 3: 0.699, 0.712). My first reading
  (the overshooting group works like the topological part) was wrong. Both groups are below Λ^⊥: the upper-bound form of
  the dichotomy holds in the data, a single deficit-versus-distance law does not.
- Probes: the max-over-probes form of T7 (each multiplicative coset's largest value over the chain's probes ≤ the
  subtorus' largest + small) is kept as the statement; the data no longer require it.

32.15 Scanning the local factors at p = 2, 3 [Numerics] (split_399_lfscan_a/b.npz, K = 399, 100 configurations, paired;
class mt:p:k:x with x a fraction of π, and sums of two twists; zero counts in the critical disc from the truncated local
factor). d₀ = 1.54, differences to Λ^⊥ (PE / D / O, ± 0.002–0.005):
- p = 2, z² turned by π/8, π/4, 3π/8 (no zero in the disc), π/2, 3π/4, π (one zero): PE −0.002, −0.016, −0.045, −0.072,
  −0.106, −0.110; D −0.002, −0.013, −0.033, −0.056, −0.089, −0.090; O +0.000, −0.003, −0.012, −0.016, −0.017, −0.020.
- p = 2, z³ turned by π/2 (no zero), 3π/4, π (two zeros): PE −0.038, −0.062, −0.075; O −0.011, −0.012, −0.014.
- p = 3, z² turned by π/2, 3π/4 (no zero), π (one zero): PE −0.026, −0.039, −0.051; O −0.009, −0.010, −0.015.
- Both z² turned by π (p = 2 and 3): PE −0.144 against −0.161 for the sum of the single changes, D −0.123 against −0.126,
  O −0.022 against −0.035; p = 2 by π/4 with p = 3 by π/2: PE −0.039 against −0.042, O −0.007 against −0.012.
- d₀ = 3: every difference ≤ 0 within the errors (largest +0.002 ± 0.004).
Reading: (1) in every scanned direction the standard factor 1/(1 − z) is highest. (2) No jump where a zero enters the
disc: D goes smoothly from −0.033 to −0.056 between 3π/8 and π/2. A zero just inside the disc sits just right of the line,
its pair of zeros of F is almost on the axis and keeps nearly all its weight (e^{−2L y₀} ≈ 1); the loss grows with y₀.
So the energy is a continuous function of the local factor, and the topological classes are a classification, not a
separate discrete term; what a limit functional has to see is the position of the local zeros, not their number. The
zero-free statement for p ≥ 5 (§32.14) is unaffected. (3) Changes at different primes are additive in D; in O the two
deficits add to about 60% of their sum (interaction +0.013 ± 0.006), and the combination is still below Λ^⊥.

32.16 Depth and smooth amplitude of the local factors; a semi-multiplicative background [Numerics] (user: (a) fix the
local factors at 2 and 3, treat p ≥ 5 as a background, Gaussian by Harper's heuristic; the real zeros of 2 Re(e^{iθ} m g)
depend on m only through its phase, so a limit functional E[PE of 2 Re(e^{i(θ+φ)} G)] with an exact two-point Kac–Rice
form; test it by simulating with such a background; (b) describe each local factor by the depth of its zeros inside
the critical disc and by the size of its smooth part, and fit O; rs_lfdesc.py; RS_BASE=semi23 / gauss23 in
rs_split_big.py).
- A caveat on (a): independence of |m| holds for the real zeros only. The complex zeros near the axis, which D and O
  weigh, depend on m's analytic continuation; the local zeros (depth) enter exactly there. A Kac–Rice treatment has to
  be done for the whole analytic function, not for the real process; the simulation below includes all zeros.
- Descriptors (truncated local factor, r = p^{−1/2}): depths y_m = log(r/|z_m|)/log p of the zeros inside, Jensen sum
  J = Σ y_m; smooth part h = F_p / B (B the Blaschke product of the inside zeros), S2 = mean square over the circle of
  arg(h/F_std) (no winding left), and the same for log|F_p/F_std|. For the 12 single-prime cases of §32.15 (d₀ = 1.54):
  O = −0.034 S2 − 0.032 J (rms residual 0.0026; S2 alone: −0.042 S2, rms 0.0043), D = −0.104 S2 − 0.209 J (rms 0.0046;
  S2 alone rms 0.023), PE = −0.138 S2 − 0.241 J (rms 0.0060), against measurement errors about 0.004. Out of sample:
  p = 2 by π/4 with p = 3 by π/2 predicted O −0.010, D −0.030, PE −0.040, measured −0.007, −0.032, −0.039; both z² by π
  predicted O −0.031, D −0.134, PE −0.166, measured −0.022, −0.123, −0.144 (the interaction, about +0.01 in O). S2 and J
  vanish only for the standard factor, so in this form the standard factor is the unique maximum, D carries the depth
  and O mostly the smooth phase.
- Larger primes: S2 for the flipped z² falls like p^{−2} (0.29, 0.10, 0.048, 0.018, 0.013 for p = 3, 5, 7, 11, 13). At
  K = 399 the predictions for p = 5, 7 (O −0.0036, −0.0016) agree with the measured −0.0010, −0.0019. At K = 1500 p = 2, 3
  agree, but O for p = 5, 7 is measured −0.010 ± 0.003, −0.0065 ± 0.0025 against −0.0035, −0.0016 predicted: O's
  per-prime decay from p = 3 to 7 at K = 1500 is about p^{−1.2 ± 0.5}, while PE and D still go like p^{−2}. If O went
  like p^{−1}, the sum over primes would be a log log K; harmless for the upper bound (every term is a deficit), but then
  p ≥ 5 is not a summable perturbation for O at these K, and the interactions between primes have to be bounded
  separately.
- The background test (K = 399, 100 configurations each; f multiplicative at 2 and 3 only, the part prime to 6
  independent: unimodular phases (semi23) or complex Gaussian (gauss23); same classes, paired). Base levels at
  d₀ = 1.54: full Λ^⊥ D 0.758, O +0.040; semi23 D 0.710, O +0.021; gauss23 D 0.713, O +0.025 (real-zero share 0.745
  against 0.707, 0.707). Changes (D / O), full | semi23 | gauss23:
  | twist | full | semi23 | gauss23 |
  |---|---|---|---|
  | p = 2, z² by π/4 | −0.013 / −0.003 | −0.009 / +0.004 | −0.010 / −0.003 |
  | p = 2, z² by π/2 | −0.056 / −0.016 | −0.050 / −0.002 | −0.050 / −0.009 |
  | p = 2, z² by π | −0.090 / −0.020 | −0.081 / −0.010 | −0.083 / −0.014 |
  | p = 2, z³ by π | −0.061 / −0.014 | −0.049 / −0.003 | −0.052 / −0.010 |
  | p = 3, z² by π/2 | −0.017 / −0.009 | −0.012 / −0.005 | −0.015 / −0.002 |
  | p = 3, z² by π | −0.036 / −0.015 | −0.033 / −0.013 | −0.034 / −0.009 |
  | both z² by π | −0.123 / −0.022 | −0.109 / −0.006 | −0.109 / −0.019 |
  At d₀ = 3 the Gaussian background gives O +0.008 ± 0.004 (p = 2, z³ by π) and +0.007 ± 0.003 (p = 3, z² by π), where
  the full ensemble gives −0.006 and −0.005.
  Reading: D's response is a local-factor effect (80–95 % of it survives either background), so a Gaussian background
  with a Kac–Rice computation for the whole analytic function should reproduce it. O's response does not: an
  independent unimodular background keeps 30–90 % of it, a Gaussian one 55–75 % at d₀ = 1.54 and the wrong sign at
  d₀ = 3; and half of the subtorus' own O excess (0.040 against 0.021–0.025) needs the multiplicative structure of
  p ≥ 5. So the limit functional for O cannot be built on a Gaussian background; it has to keep the Euler product of
  the other primes (a log-Gaussian background in Harper's sense is the next thing to try, not a Gaussian one). This
  fits §32.16's large-prime tail: at K = 1500, O for p = 5, 7 is larger than the local factor alone predicts.

32.17 Which primes the p = 5 response and the subtorus' O excess come from [Numerics] (user: fix p, measure δO_p in the
full ensemble, with the primes q ≤ Q made independent and with the primes q > Q′ made independent; small primes would
keep the interaction finite-dimensional, all primes would make it a collective effect; decompose the subtorus' own O
excess the same way. RS_BASE=sel of rs_split_big.py: the selected primes multiplicative, the rest of each n carried by
an independent phase; 5 always selected; K = 1500, 120 configurations per ensemble, paired; rs_x5table.py; T^K plateau
from split_1500_a/m.npz: O −0.0067, −0.0024, +0.0050 at d₀ = 1.54, 2, 3).
| ensemble | base O above the plateau (d₀ = 1.54 / 2 / 3) | δO₅, z² of F₅ by π (d₀ = 1.54 / 2 / 3) |
|---|---|---|
| full | +0.048 / +0.039 / +0.025 | −0.0043 / −0.0034 / −0.0027 |
| primes > 50 independent | +0.046 / +0.036 / +0.024 | −0.0033 / −0.0012 / +0.0006 |
| primes > 13 independent | +0.045 / +0.037 / +0.024 | −0.0035 / −0.0015 / −0.0009 |
| 2, 3 independent | +0.028 / +0.024 / +0.016 | −0.0013 / −0.0023 / −0.0013 |
| 2, 3, 7, 11, 13 independent | +0.024 / +0.019 / +0.013 | +0.0005 / +0.0019 / −0.0007 |
| only 5 multiplicative | +0.005 / +0.000 / −0.000 | +0.0048 / +0.0085 / +0.0057 |
(errors 0.0011–0.0016 for the base levels, 0.0015–0.0022 for δ; δD₅ is −0.008 … −0.010 in every ensemble except
"only 5", −0.003 … −0.004.)
- First a correction: with 120 configurations the full-ensemble δO₅ is −0.0043 ± 0.0020, against −0.0103 ± 0.0031 from
  40 configurations in §32.14; together −0.0061 ± 0.0017, against −0.0035 from the local model of §32.16: the excess over
  the local model that motivated this test is about 1.5σ, not the factor 2–4 read before.
- With every other prime random, turning F₅ raises O (3σ, 6σ, 4σ at the three probes): the sign that makes the standard
  factor highest is not a property of the local factor alone.
- The small primes S = {2, 3, 7, 11, 13} with the large ones random restore 80 % of the full δO₅ at d₀ = 1.54 and about
  half at d₀ = 2, 3; the large primes with S random bring δO₅ only back to about 0. In the base level, S alone (large
  primes random) gives 0.045 − 0.005 = 0.040 of the 0.048 above "only 5", the large primes alone 0.019, together 0.043:
  the two sets overlap and saturate, they do not add.
- Reading for T7: the interaction is mostly with the small primes, so a low-dimensional problem over the local factors
  at primes up to about 13 is the right core; but the large primes are not negligible at these K (20 % of δO₅ at
  d₀ = 1.54, half at d₀ = 2, 3, and a collective 40 % of the base excess when the small primes are absent). So the low-
  dimensional problem has to be posed with the large primes present as a multiplicative background, not with a random
  or Gaussian one; their marginal effect, given the small primes, is the quantity to bound.

32.18 Two-step form of T7's first half; the share E_13 recovers as K grows; Gaussian rough parts [Numerics] (user: step 1,
in E_Q (primes q ≤ Q multiplicative, the rest independent, Q = 13) prove the standard local factors at q ≤ Q optimal for O,
the background being near-Gaussian given the small primes so that Kac–Rice applies; step 2, compare E_Q with the full
ensemble: the large primes' multiplicativity only deepens the advantage or changes it by a bounded amount; and measure how
the share recovered by Q = 13 changes with K, at K = 399 as well.)
Setup. M_Q ⊃ M is the subtorus "q ≤ Q multiplicative, the Q-rough part of n free"; E_Q averages over it, so A_{M_Q}(g) is
the mean of A_M(g + h) over h ∈ M_Q/M, and for a twist g of the local factors at q ≤ Q,
A_M(g) − A_M(0) = [A_{M_Q}(g) − A_{M_Q}(0)] (step 1) + remainder (step 2). A twist of a local factor at p > Q is invisible
in E_Q (the independent uniform phases absorb it), so that part of T7 lies entirely in step 2. Runs: rs_split_big.py with
RS_BASE=sel RS_SEL=le=13 (RS_XI=gauss: complex Gaussian rough parts, E|ξ|² = 1), responses mt:p:2:π (z² of F_p by π),
p = 2, 3, 5, paired; K = 399 (t = 1000400): full 300 + 100 (split_399_mt), E_13 300, Gaussian E_13 300; K = 799
(t = 4012200): 200 each; K = 1500: full 240, E_13 240 (the first 120 of each on the configurations of §32.17), Gaussian
E_13 120 (p = 2, 3); plateau from 'indep'; rs_kqtable.py.
Responses δO_p averaged over the probes d₀ = 1.54, 2, 2.5, 3 (per configuration, so the correlation of the probes is kept):
| K | p = 2: full / E_13 / step 2 | p = 3: full / E_13 / step 2 | p = 5: full / E_13 / step 2 |
|---|---|---|---|
| 399 | −0.0146 / −0.0172 / +0.0026 ± 0.0025 | −0.0057 / −0.0098 / +0.0041 ± 0.0026 | −0.0025 / −0.0022 / −0.0003 ± 0.0025 |
| 799 | −0.0116 / −0.0121 / +0.0005 ± 0.0023 | −0.0081 / −0.0088 / +0.0007 ± 0.0023 | −0.0022 / −0.0027 / +0.0005 ± 0.0023 |
| 1500 | −0.0129 / −0.0111 / −0.0017 ± 0.0016 | −0.0085 / −0.0070 / −0.0015 ± 0.0016 | −0.0039 / −0.0017 / −0.0023 ± 0.0014 |
Base O above the T^K plateau, share E_13 / full at d₀ = 1.54 / 2 / 2.5 / 3: K = 399 0.98 / 1.00 / 1.06 / 1.13
(± 0.06–0.11); K = 799 0.93 / 0.98 / 1.03 / 1.02 (± 0.06–0.14); K = 1500 0.94 / 0.92 / 0.91 / 0.90 (± 0.04–0.07). D for
p = 2, step-2 term +0.0005, −0.0014, −0.0024 (± 0.0013, 0.0012, 0.0008), share 1.01, 0.98, 0.97.
Gaussian minus unimodular rough parts in E_13 (probe-averaged δO): K = 399 p = 2 +0.0070 ± 0.0027, p = 3 +0.0017 ± 0.0026;
K = 799 −0.0013 ± 0.0023, +0.0010 ± 0.0023; K = 1500 −0.0023 ± 0.0020, −0.0021 ± 0.0018; base levels within 0.003 at
K = 799, 1500 (at K = 399 the Gaussian one is 0.005 lower at d₀ = 3).
rs_roughlaw.py: (1) given the small primes, the random rough part of f in E_13 carries 26 / 32 / 36 % of Σ 1/n at
K = 399 / 799 / 1500, with 19 / 24 / 31 effective terms, the largest (m = 17 with its smooth multiples) 12 / 10 / 9 % of
it; 47 % and 57 terms at K = 10⁴, 64 % and 188 at 10⁶. (2) One-point law at random v of the 13-rough part
R(v) = Σ_{m ≤ K rough} c(m) m^{−1/2−iv}, c(1) = 1, c completely multiplicative (the full ensemble) against independent
(E_13): var log|R| 0.30 / 0.29 at K = 399, 0.35 / 0.35 at 1500, 0.46 / 0.36 at 10⁴, 0.53 / 0.38 at 10⁵; P(|R| < 0.2)
0.013 / 0.013, 0.013 / 0.015, 0.024 / 0.013, 0.025 / 0.007.
- Where the two ensembles differ: E_13 is the full ensemble with every coefficient whose 13-rough part has two or more
  prime factors (with multiplicity) replaced by χ(n_S) times a fresh phase; on all other coefficients the joint law is
  the same (rough part 1 or a prime: ξ(p) and f(p) are both independent uniform). These coefficients number 4 / 22 / 79
  at K = 399 / 799 / 1500 (smallest 289 = 17²), with 0.2 / 0.6 / 1.1 % of Σ 1/n; 4.3 % at K = 10⁴, 9.7 % at 10⁵,
  15.6 % at 10⁶. So the step-2 term is exactly the effect of the multiplicative relations among 13-rough numbers
  (relations whose rough parts are rearranged, r₁r₂ = r₃r₄ with {r₁, r₂} ≠ {r₃, r₄}). At K = 399 it is close to 0 by
  construction: the +0.0026 and +0.0041 there are fluctuations (1–1.6σ), not evidence against "only deepens" (I first
  read them that way; withdrawn).
- The data then say: the step-2 term is about 0 at K = 399 and 799, and −0.0017, −0.0015, −0.0023 for p = 2, 3, 5 at
  K = 1500 (each 1–1.6σ, the same sign for all three; D for p = 2 −0.0024 ± 0.0008): the first effect of the
  composite-rough coefficients, in the deepening direction; they also raise the base O excess (full − E_13 about +0.003
  at K = 1500). The share recovered by Q = 13 is 1 by construction at small K and starts to fall at K = 1500 (δO₂ 0.86,
  δO₃ 0.82). For the bound only an upper bound on the step-2 term matters, and nothing positive is seen.
- The narrowness of step 2 is a finite-K effect: for fixed Q the weight of the coefficients with two prime factors above
  Q keeps growing with K (Q = 13: 4.3, 9.7, 15.6 % at K = 10⁴, 10⁵, 10⁶), toward all of Σ 1/n. It stays at a fixed small
  share only if Q is a power of K (Q = K^{1/3}: 2.1, 2.3, 2.3 % at the same K), and then step 1 has π(K^{1/3}) local
  factors, not a fixed low dimension; Q growing like a power of log K also lets the share grow, only more slowly. So as
  K → ∞ step 2 contains a growing part of the multiplicative relations of the rough part: the same kind of object as
  the slow growth of the subtorus' own O, not a narrower one.
- The one-point law of the rough part (rs_roughlaw.py) is the same for Euler product and independent sum up to
  K = 1500 for the same reason (few composite rough m), and separates beyond 10⁴.
- At K = 1500 and d₀ ≥ 2.5 most of the advantage of p = 3, 5 comes from step 2 (p = 3 at d₀ = 3: full −0.0074, E_13
  −0.0020; p = 5: −0.0037 against −0.0005): step 1 alone has almost no margin there. Harmless while step 2 ≤ 0.
- Premise of step 1: Gaussian rough parts reproduce E_13 within 0.002–0.003 at K = 799, 1500, not at K = 399 (p = 2,
  2.6σ). The random part is a third of the variance with 20–30 effective terms, so a proof using the Gaussian
  approximation needs an explicit error term. An exact alternative: given the small primes, the characteristic function
  of (F(v₁), F(v₂), F′(v₁), F′(v₂)) is e^{i⟨η, x₀⟩} times a product over the rough m of J₀(|⟨η, b_m⟩|) (uniform phases),
  so the two-point Kac–Rice density of E_13 can be computed without approximation.

32.19 Before the K = 10⁴ run: a faster finder, its equivalence test, the paired E_Q design, the pre-registered rules
[Numerics] (user: speed up first, test equivalence on needles, near-double zeros and defects with an independent count
by the argument principle; write the decision rules before the run; add Q ≈ K^{1/3} at the same K).
- rs_fastfinder.py. Same algorithm as rs_piecestate (sign scan on the 0.004 grid, extrema as complex candidates,
  active-set Newton, partner search), three changes: (1) f computed directly only on a grid 10 times coarser (two-level
  product in row chunks, rows by a recurrence) and carried to the 0.004 nodes by 12-point Lagrange interpolation of
  f e^{icv} (c = log K/2 centres the spectrum); ChunkModel stores the whole scan matrix (15.7 GB at K = 10⁴); (2) F and
  F′ at real points from 8-point interpolation of Z on the nodes (error ~1e-14, below the rounding floor); Newton
  started on the real axis stays on it; complex points use the compiled F; (3) energies in a compiled loop; and
  zeros_fast: a Newton result with 1e-9 ≤ |Im| < 1e-6 whose real part has a sign change of F within ±1e-5 is polished
  on the real axis and counted as real, real copies closer than 1e-6 are merged, then the partner search.
  Speed (K = 1500, steady state): 0.33 s per configuration against 1.8 s; the scan 0.07 s; expected ≈ 15 s at K = 10⁴.
- rs_fasttest.py: reference = the old path (K ≤ 1500) or the same grid with the compiled F everywhere (K = 10⁴);
  every place where the zero sets differ (an unmatched zero, or two entries within 1e-6) is adjudicated by the
  argument principle in [x − 0.01, x + 0.01] × (−Y, Y). K = 399 (20 configurations: random, multiplicative, four
  needles, χ̃ mod 3, a₁ flipped, powers of 2, a block, F₂ twist, paired E₁₃ point, near-double real and complex pairs at
  s = 2e-3, 5e-4, 1e-4): equal everywhere except at close real pairs, and there every adjudication goes against the
  old path (a missed partner, a duplicate, a real zero kept as complex with Im ~ 1e-8 whose conjugate the rounding
  merged). Both share the known misses: complex pairs at the band edge, a real zero between the last grid node and
  t + l, and (before the snap) the s = 1e-4 pair. A first K = 1500 run found two places where the fast path lost the
  same lottery (Im ~ 1e-8 left complex, no partner search); the snap above was added for that and the K = 399 test
  rerun: no place where the fast path is wrong. K = 1500 with the snap (36 configurations, fasttest_1500.txt and
  fasttest_1500_tail.txt; the near-double construction was made robust after it failed to find a phase for one case):
  the fast path is wrong at no adjudicated place; the old path at 13; 3 more places differ only in positions or
  classification; the old path leaves 181 real zeros as near-real complex entries (1e-9 ≤ |Im| < 1e-6), the fast path
  none; both are short of the global argument principle by the same band-edge complex pairs (8–22 zeros on random
  T^K points, 2–10 on defect cosets, 0 on most multiplicative, needle and near-double cases). K = 10⁴ (t = 628337400,
  reference = the same grid with the compiled F everywhere; one configuration each of random T^K, multiplicative and
  the needle c = −2, with the global winding at step 0.02; the rest stopped, a configuration took ≈ 40 min): the fast
  path is wrong at no adjudicated place (356, 522, 2827 places differ, nearly all positions only: at t ≈ 6e8 a
  position is known to ~1e-7); the old algorithm is wrong at 29, 21, 428 of them, and over-counts: zeros old / fast /
  argument principle 101687 / 101651 / 101743, 125291 / 125261 / 125267, 147076 / 146563 / 146567 (energy difference
  3.6 % on the needle). Its partner search accepts a 'new' zero more than 1e-7 from the known ones, and at this height
  the same zero found twice can differ by 1e-7–1e-6; the fast path merges within 1e-6. So the old finder must not be
  used at K ≳ 3000. Near-double cases at K = 10⁴ (local checks only, matching tolerance 1e-5): real pair s = 5e-4:
  34 places, old wrong 32, fast wrong 0; complex pair s = 5e-4: 25 places, old wrong 24, fast wrong 0. At
  K = 10⁴ the interpolated grid against the compiled F at 20000 nodes: max difference 1.6e-5 for median |Z| 1.5, from
  the absolute coordinate's rounding (1.2e-7 at t ≈ 6e8) in the direct evaluation, not from the interpolation.
- Where the full ensemble and E_Q differ: only on the coefficients whose Q-rough part has two or more prime factors
  (§32.18). Paired construction (class eq:Q of rs_split_big.py): those coefficients get f(smooth part) times a fresh
  phase per rough part; E_Q's law exactly, on the same configuration as the full one. Gain at K = 1500: the responses in
  the two versions are correlated 0.66 only, so the paired step-2 term has per-configuration sd 0.019 against 0.025
  unpaired (variance 1.7 times smaller): re-randomizing 1 % of the weight already moves the zero energies a lot.
- Shares of Σ 1/n on the differing coefficients: K = 1500: Q = 7, 11, 13 → 3.84, 2.18, 1.15 %; K = 10⁴: Q = 13, 17, 19,
  23 → 4.26, 3.05, 2.13, 1.52 %. So K = 1500 with Q = 7, 11 matches K = 10⁴ with Q = 13, 19 in share.
- Paired pilot, K = 1500, 120 configurations, fast finder (split_1500_eq_a.npz, rs_eqtable.py): step-2 term averaged
  over d₀ = 1.54, 2, 2.5, 3, for p = 2, 3, 5: Q = 7: −0.0026, −0.0024, −0.0029 (± 0.002); Q = 11: −0.0029, −0.0018,
  +0.0002; Q = 13: −0.0011, −0.0003, −0.0007; no single probe above +1.0σ; per 1 % of share about −0.0007 (deepening).
  Base level: O(mult) − O(eq:Q) = +0.0067 ± 0.0015, +0.0033 ± 0.0014, +0.0015 ± 0.0012 for Q = 7, 11, 13, about +0.0015
  per 1 % of share; D: +0.020, +0.013, +0.007 (about +0.0055 per 1 %). The multiplicative relations among the rough
  numbers raise the subtorus' own O excess in proportion to their share; the share is bounded by 1, so this is a slow,
  bounded rise of the M level with K (prediction for K = 10⁴, Q = 13: +0.006).
- Decision rules written into route_map.md §6 before the run (user's two rules with changes): main statistics the
  four-probe average and the two halves (d₀ ≤ 2, d₀ ≥ 2.5) for each (p, Q); B if an average ≥ +2σ, a half ≥ +2.5σ, or a
  single probe ≥ +3σ with its half positive; C (double the configurations) for an average in [+1.5, +2)σ or a half in
  [+2, +2.5)σ; A otherwise, with the share checks S(13) − r S(19) at K = 10⁴ (paired) and the effect per 1 % against
  K = 1500 at matched shares. Reasons: 24 single-probe tests at 2σ give a false alarm with probability ~10–20 %; the
  K = 1500, Q = 13 value alone is too noisy for a cross-K ratio test; the energy bound needs the maximum over probes,
  so the halves are added. rs_kdecide.py prints the verdict.
- Written while the tests ran (user's list): blueprint.md (statements, proofs, dependencies of B1–B12), fallback_TK.md
  (F1 wider Bragg band, F2 a factor λ in the energy bound, F3 (log)^{3−ε}, with what each asks of the core),
  step1_J0.md (exact two-point Kac–Rice for E_Q by products of J₀ with J₁, J₂ moments; every two-point type needs at
  most a 4-dimensional integral; the earlier "8 dimensions" was an overcount), steps34_interface.md, b_half_tools.md.
- B-half toy test (user: try the fourth-moment comparison on a small model; K = 40, 300 configurations, 24 cosets,
  split_40_toy.npz, rs_toy4.py): with ρ₄ = m₄(g)/m₄(0) = 1 − Δ, no coset with ρ₄ ≤ 0.06 is above the plateau by more
  than 2σ (far side consistent), but the block n ∈ [20, 30] (ρ₄ = 0.23) is above the subtorus at d₀ = 2.5, 3 by
  +0.019, +0.023 (paired, 2.8σ, 3.5σ; below it at d₀ = 1.54), where the subtorus itself is at the plateau. So the
  one-sided form A − A_G ≤ C (A(0) − A_G) ρ₄ fails (C ≥ 5 at d₀ = 2, no C at d₀ ≥ 2.5): the single-point fourth moment
  is blind to frequency; a frequency-resolved fourth cumulant is the next candidate. At K = 1500 the measured blocks
  were below the subtorus, and the chain uses the energy bound only from K ≈ 1050 on.

32.20 The K = 10⁴ test of the two-step T7 half 1: verdict A [Numerics] (user: run K = 10⁴ with the rules written first
and Q ≈ K^{1/3} at the same K; rules in route_map.md §6, written before the run).
Run: t = 628337400 (K = 10⁴, θ′ = 9.21; the chain's first piece is [1.54, 7.33]), paired classes mult, mt:p:2:π
(p = 2, 3, 5), eq:Q and eq:Q + mt:p:2:π for Q = 13 (share 4.26 %) and Q = 19 (2.13 %), fast finder; 48 configurations
(split_10000_eq_a/b/c.npz; a fourth process with 16 more stopped once for memory — the Claude app itself held ~4–5 GB — and
restarted, split_10000_eq_d.npz, below when done); one configuration ≈ 5 min of three threads. kdecide_10000_48.txt
(rs_kdecide.py), eqtable_10000_48.txt (rs_eqtable.py); K = 1500 comparison from split_1500_eq_a2.npz (the pilot rerun
with the snap-fixed finder on the same configurations: 98 of 120 configurations moved, by at most 0.2 %, the table to
the fourth decimal).
Step-2 term S_p(Q) of O, averaged over d₀ = 1.54, 2, 2.5, 3:
| Q | p = 2 | p = 3 | p = 5 |
|---|---|---|---|
| 13 | −0.0021 ± 0.0012 | −0.0012 ± 0.0012 | −0.0000 ± 0.0012 |
| 19 | −0.0025 ± 0.0011 | −0.0017 ± 0.0011 | −0.0007 ± 0.0010 |
Every half and every single probe is at most +0.6σ. Verdict by the rules: A.
- Share check at K = 10⁴ (paired): S(13) − 2 S(19) = +0.0030 ± 0.0019, +0.0023 ± 0.0020, +0.0013 ± 0.0020 (p = 2, 3, 5),
  within 2σ. Matched shares across K, effect per 1 % of share: K = 10⁴ Q = 13 −0.00048, −0.00029, −0.00000 against
  K = 1500 Q = 7 −0.00068, −0.00062, −0.00075; K = 10⁴ Q = 19 −0.00119, −0.00082, −0.00031 against K = 1500 Q = 11
  −0.00131, −0.00083, +0.00009; all within 2σ.
- But the central values do not look proportional to the share: S(13)/S(19) = 0.81, 0.70 at K = 10⁴ (share ratio 2), and
  at K = 1500 S(Q = 7) ≈ S(Q = 11) (−0.0026 against −0.0028 for p = 2) while S(Q = 13, share 1.15 %) = −0.0011. This looks
  like an effect that grows with the share and then saturates near −0.0025 (p = 2), the same at both K for the same share.
  The proportionality test has power only ~1.6σ, so the form of the lemma (additive in the share or saturating) is not
  settled; the sign (deepening) is.
- Base level: O(mult) − O(eq:Q) = +0.0081 ± 0.0008 (Q = 13), +0.0052 ± 0.0008 (Q = 19), i.e. +0.0019 and +0.0024 per 1 %
  of share (K = 1500: +0.0013 to +0.0017); D: +0.0238, +0.0139. The multiplicative relations among the rough numbers raise
  the subtorus' own O excess at K = 10⁴ by about +0.008 (Q = 13) and deepen the small-prime local-factor deficits: both in
  the direction of "the standard factor is highest".
- What the result means for the route: by rule A, the two-step form continues, with the target lemma (route_map.md §6)
  that the large-prime multiplicative relations only deepen the standard factor's advantage. Caveat of §32.18 stands: the
  differing share grows toward 1 as K grows, so step 2 is not narrow asymptotically; the data say its sign is right at
  shares up to 4 %.
- Update with all 64 configurations (split_10000_eq_d.npz added; kdecide_10000_64.txt, eqtable_10000_64.txt): verdict A.
  S_p(Q) averaged: Q = 13: −0.0025 ± 0.0010, −0.0015 ± 0.0010, −0.0000 ± 0.0010; Q = 19: −0.0022 ± 0.0010,
  −0.0011 ± 0.0010, −0.0004 ± 0.0008 (p = 2, 3, 5); the largest half or probe is +0.3σ; p = 2 is now deepening at 2.6σ and
  2.3σ. S(13) − 2S(19) = +0.0019 ± 0.0016, +0.0007 ± 0.0018, +0.0007 ± 0.0017; S(13)/S(19) = 1.14, 1.36 for p = 2, 3, between
  saturation (1) and proportionality (2): the 48-configuration hint of saturation is weaker, the form stays open. Matched
  shares across K within 2σ. Base O(mult) − O(eq:Q) = +0.0084 ± 0.0007 (Q = 13), +0.0051 ± 0.0007 (Q = 19); D +0.0242,
  +0.0144.

32.21 Audit of the old finder's errors against earlier conclusions; large blocks at K = 1500 [Numerics] (user, first
priority: did the old finder move earlier numbers?).
- Where the old finder errs (from the adjudicated tests of §32.19): (i) at every K, at close real pairs below the 0.004
  grid (missed partner, duplicate, real zero kept as complex with Im ~ 1e-8): none in ordinary configurations at K = 399,
  13 places in 36 configurations at K = 1500, energy change ≤ 1.6e-3 relative in a configuration; it also biases the real
  share down by ~0.05 %; (ii) systematic duplicates once a position is resolved only to ≳ 1e-7 (doubles near t have
  spacing ulp(t); 1.2e-7 for t ∈ [5.4e8, 1.1e9], i.e. from K ≈ 9000; 1.9e-9 at K = 1500): absent from all earlier data,
  which are at K ≤ 1500 (every zero-based data file has K ∈ {40, 69, 126, 199, 399, 599, 799, 1500}, except the fast-finder
  K = 10⁴ runs).
- Reruns with the fast finder on the same configurations (seeds recovered from the stored phases: split_1500_a 7207, unc
  7230, mt 7311, blk2 7251, m 7212, pow 7291, d 7208; rs_audit.py): split_1500_a (subtorus against T^K): 15 of 40
  configurations moved by > 1e-6, none by > 1e-3; the subtorus' O excess at d₀ = 1.54, 2, 3 is 0.0384, 0.0310, 0.0209 in
  both runs (change ≤ 2e-5, se 0.003). split_1500_unc (additive twists, chirps, two defects, defect + block): 35 of 40
  moved by > 1e-6, 6 by > 1e-3 (largest 1.6e-3); every class-minus-mult difference changed by ≤ 4e-5 (se 0.003): all eight
  families stay below the subtorus by the same amounts. split_1500_mt (local-factor z² flips at p = 2, 3, 5, 7, the
  π/2 turn, single coefficients a₄, a₉, a₂₅): 37 of 40 moved by > 1e-6, 5 by > 1e-3 (largest 2.3e-3); every response
  changed by ≤ 5e-5 (se 0.0024–0.0040), e.g. the z² flips at d₀ = 1.54 stay −0.0166, −0.0172, −0.0103, −0.0064.
  ltemplate2_1500 (149 deterministic templates: ζ needles, χ₀ and χ̃ for q = 3, 4, 5, 7, 8, additive, chirp; rerun with
  RS_FINDER=fast): largest relative change of any curve value 3.3e-3, 12 templates above 1e-3; the kernel excess of PE
  (same reference) changes by at most 0.0024 (χ₀ mod 5 at c = 0.1: +0.058 → +0.056); the needles' +0.35 … +0.46 at
  d₀ = 1.54 agree to the third decimal. split_1500_blk2 (a single defect a₂₀, blocks [200, 220], [300, 390], and
  defect + block): 33 of 40 moved by > 1e-6, 6 by > 1e-3 (largest 1.4e-3); every class-minus-mult difference changed
  by ≤ 7e-5 (se 0.003–0.004). Audit verdict: at K ≤ 1500 the old finder's errors move no conclusion; the largest change
  of any paired difference is 7e-5, against standard errors ≥ 0.0024; the K = 10⁴ data were taken with the fast finder
  from the start.
- Large blocks at K = 1500 (60 configurations, fast finder, split_1500_bigblk.npz), at the relative position of the K = 40
  toy's anomalous block (n/K ∈ [0.5, 0.75]): blk:750:0.5 ([750, 1125]) O against the subtorus −0.0109 (−3.9σ), −0.0030,
  +0.0021, +0.0025, +0.0030 (≈ 1σ) at d₀ = 1.54, 2, 2.5, 3, 3.5, PE −0.077 … −0.089 (−23 … −29σ); blk:1000:0.5 O −0.009 at
  1.54, within ±1σ of the subtorus at d₀ ≥ 2; blk:500:0.5 below everywhere (O −0.018 … −0.002). So the toy's +0.02 (3σ)
  excess of a block over the subtorus at large d₀ shrinks at K = 1500 to ≤ +0.003 (≈ 1σ, same direction), with PE far below.
  Harmless for a bounded coset sup; but "the subtorus is highest at every probe" stays a claim to test, not a fact.

32.22 First check of the J₀ program for step 1 [Numerics] (user, third priority). rs_j0.py: in E_Q (Q = 13, K = 399,
fixed small-prime phases, seed 5), the one-point density of real zeros from the exact characteristic function
φ(u, s) = e^{i(uA₀ + sA₀′)} Π_m J₀(2|uA_m + sA_m′|) over the 76 rough m > 1, with |y| = π^{−1}∫(1 − cos sy)s^{−2}ds; expected
number of real zeros in [t + 500, t + 510]: 14.038 (u, s grids 241 × 161) and 14.058 (401 × 281), against direct
simulation of the rough phases 14.071 ± 0.020 (20000 draws) and 14.070 ± 0.014 (40000): agreement within 0.9σ, the
remaining difference was the integration grid. K = 1500 (t = 14140000, 300 smooth numbers, 286 rough m > 1, same
sub-window): 17.424 (241 × 161) and 17.436 (401 × 281) against 17.484 ± 0.021 (20000 draws) and 17.451 ± 0.015
(40000): 1.0σ on the fine grid; the coarse grid is 0.012 low at K = 1500 and 0.020 low at K = 399. Next: the two-point real–real density (a 4-dimensional integral), then the
real–complex and complex–complex parts and the conjugate-pair term of step1_J0.md (5.1).

32.23 Shape of L2 at K = 10⁴: four Q on the same configurations [Numerics] (user: one more Q with a share near 1 %,
three points with 4.26 % and 2.13 %). split_10000_eqb_{a,b,c,d}.npz rerun seeds 7390–7393 with eq:29, eq:37 and their
z² flips at p = 2, 3, 5 (shares 1.14 %, 0.63 %); the stored phases match the eq files, so all four Q are paired on the
same 64 configurations (rs_l2mono.py, l2mono_10000.txt; four-probe averages over d₀ = 1.54, 2, 2.5, 3).
- Step-2 term S(Q) (L2 in monotone form: S ≤ 0, non-decreasing in Q, 0 at Q = √K): p = 2: −0.0025, −0.0022, −0.0015,
  −0.0012 at Q = 13, 19, 29, 37 (± 0.0008–0.0010); p = 3: −0.0015, −0.0011, −0.0003, −0.0011; p = 5: −0.0000, −0.0004,
  +0.0009, +0.0002. Paired steps S(Q′) − S(Q): nine values between −1.1σ and +1.5σ (se 0.0008–0.0011), halves alike.
  No significant decrease: monotonicity is not contradicted at this resolution, and not confirmed either.
- Against the share (bootstrap over configurations): p = 2 through the origin −0.00072 ± 0.00026 per %; a line gives
  intercept −0.0011 ± 0.0008 and slope −0.00034 ± 0.00022, so the data do not decide between "proportional to the
  share" and "a part that stays as the share → 0". p = 3: −0.00040 ± 0.00025 per %; p = 5: +0.00001 ± 0.00024.
- Multiplicativity bonus B(Q) = O(mult) − O(eq:Q): +0.0084, +0.0051, +0.0029, +0.0029 (± 0.0006–0.0007). By band
  (B_{Q,Q′}(0) = B(Q) − B(Q′)): (13, 19] +0.0032 ± 0.0008, (19, 29] +0.0022 ± 0.0006, (29, 37] +0.0000 ± 0.0006,
  (37, 100] = B(37) = +0.0029 with share 0.63 %. Through the origin +0.00212 ± 0.00019 per %; a line has intercept
  +0.0015 ± 0.0006 (2.5σ): at the large primes the bonus is not proportional to the share (between the end points
  B ∝ share^{0.56}). After the p = 2 flip the band increments are lower by 0.0003, 0.0007, 0.0003 (each ≤ 0.9σ), which
  is the direction L2 asks for.

32.24 Amplified twist at K = 10⁴: design and rules, written before the run [Design] (user: run a larger twist in the
background; choose it by the local formula O ≈ −0.034 S2 − 0.032 J, keep the Euler product, test linearity with two
strengths, fix the criteria first).
- Direction (descriptors of rs_lfdesc.py at the K = 10⁴ truncation): T_x turns c₂ and c₃ at p = 2 and c₂ at p = 3 by x.
  x = π: S2 0.875, J 0.017 (one zero of F_3 at depth 0.017 inside its disc), S2 + J 0.892; x = π/2: S2 0.475, J 0,
  S2 + J 0.475; the reference single flip (p = 2, c₂ by π) has S2 0.286, J 0.323, S2 + J 0.609. Other Euler-product
  twists tried give at most 1.08 (p = 2, 3, 5 each c₂ by π, with J 0.34), so S2 + J can be raised by about 1.5–1.8× over
  the reference and no more. Adding p ≥ 5 does not help the step-2 term: at K = 10⁴ (Q = 13) S/R, the step-2 term over
  the step-1 response R = O(twist) − O(mult), is 0.21 for p = 2, 0.20 for p = 3 and 0.01 for p = 5 (R = −0.0120,
  −0.0074, −0.0030 ± 0.0008); a twist at p acts on the large-prime relations only through relations that also contain
  twisted coefficients, and for p = 5 those are heavy. Expected: S_π(13) ≈ 1.5 × (−0.0025) if S/R stays near 0.2.
- Classes (seeds 7390–7393, 16 configurations each, split_10000_amp_{a,b,c,d}.npz): T_x, eq:Q + T_x for Q = 13, 19, 29,
  37, at x = π/2 and π. mult and eq:Q come from the eq and eqb files; the stored phases must match (64 configurations).
  S_x(Q) = [O(T_x) − O(mult)] − [O(eq:Q + T_x) − O(eq:Q)], four-probe average over d₀ = 1.54, 2, 2.5, 3; S(√K) = 0
  exactly. Errors by bootstrap over configurations (4000 resamples), all comparisons paired.
- R1, linearity (decides whether the strong twist may be used): ρ = 0.892/0.475 = 1.878; Λ = S̄_π − ρ S̄_{π/2}, S̄ the
  mean over the four Q; linear if |Λ| ≤ 2σ_Λ. Reported with it, not deciding: R_π/R_{π/2} against ρ, and S/R at both
  strengths. If R1 fails, R2–R5 are not applied to the strong twist and the run is recorded as a change of mechanism.
- R2, monotone: on the strong twist, steps Δ₁ = S(19) − S(13), Δ₂ = S(29) − S(19), Δ₃ = S(37) − S(29), Δ₄ = 0 − S(37);
  monotone if every Δᵢ ≥ −1σᵢ and the slope b of S against the share (4.26, 2.13, 1.14, 0.63 %), fitted through the
  exact point at share 0, has b + 3σ_b < 0. Sign: S rises with Q, i.e. falls with the share, so the paste's "combined
  slope over Q ≤ 0 at 3σ" is read as the slope against the share being below 0 by more than 3σ.
- R3, non-monotone: some Δᵢ ≤ −2σᵢ (Δ₄ ≤ −2σ means S(37) ≥ +2σ). With four steps and no true effect, a false alarm at
  2σ has probability about 9 %.
- R4: otherwise undecided.
- R5, the form of L2: under R3, or R4 with a step below −1σ, test "S(Q) ≤ 0 for every Q": every S(Q) ≤ +1σ and
  S̄ + 3σ_S̄ < 0. If it holds, L2 is written as S(Q) ≤ 0 for every Q, not stepwise; if not, L2 stays open in both forms.
- Power, stated before the run: with steps ≈ 1.5 × (0.0003, 0.0007, 0.0003) and σ ≈ 0.0009 per step, each step is about
  0.5–1σ, so R2 rests on the slope (through-origin slope expected near 4σ); R3 is a real test of a 2σ step down.
- Correction (written after the start, before any amp data were read): the p = 5 ratio quoted above is S/R = 0.01 ± 0.37
  (bootstrap), consistent with the 0.2 of p = 2 and 3, so "a twist at p = 5 does not reach the large-prime relations" was
  read off noise and is withdrawn. With errors: p = 2, S(Q)/R = 0.21, 0.18, 0.12, 0.10 (± 0.07) for Q = 13 … 37; p = 3,
  0.20, 0.15, 0.04, 0.14 (± 0.12). The choice of direction does not change (p = 5 adds only 0.10 to S2 + J), and R1–R5
  stand as written.

32.25 J₀ programme: two-point real density and the complex one-point density [Numerics] (user: push the J₀ two-point
density alongside the amplified run). K = 399, t = 1000400, Q = 13, seed 5 (the χ of §32.22), against direct draws of ξ.
- rs_j0pair.py, ρ₂^{ℝℝ}(x₁, x₂) by the 4-dimensional integral of step1_J0.md §4 (u whitened with the covariance of
  (F(x₁), F(x₂)), trapezoid; s by the midpoint rule; tails |s_i| > S_i in closed form). Boxes of width 0.2 at
  x₁ = t + 500.37 and x₁ + d; E[n₁n₂] against 200000 draws: d = 0.7, 1.0, 1.5 at +0.8, −0.6, +0.4 se with 2 × 2 Gauss
  points per box pair; d = 0.4 and 2.5 at −7.0 and +3.1 se with 2 × 2, −1.0 and +1.0 se with 4 × 4 (0.28237 against
  0.28339 ± 0.00101; 0.03673 against 0.03625 ± 0.00048). The 2-point box average of ρ₁ was off by 1.7–3 % in the same
  boxes, so the misses were the box quadrature, not the formula. Grids 61² × 40² → 81² × 56² change the values by 1e-5.
  Ratio to independence (simulated / formula): 1.342/1.343, 1.083/1.078, 0.969/0.971, 1.019/1.025, 0.966/0.978.
- rs_j0cplx.py, ρ₁^ℂ(z) by (3.1) (2-dimensional integral, u whitened with the covariance of (Re F, Im F)): expected
  number of complex zeros in [t + 500, t + 502] × [0.02, 0.3] 0.4985 (x step 0.01, 8 Gauss nodes in y) against 0.4983 ±
  0.0043 from 20000 draws counted by the winding number of F around the box; x step 0.005, 12 nodes in y and a 41² u-grid
  give 0.4985 again. ρ₁^ℂ is sharply peaked in x (the
  y-integrated profile reaches 2.44 at x = 500.55 and is near 0 elsewhere): 8 Gauss nodes in x gave 0.65, 30 % high.
- Cost of (5.1) by direct quadrature over a window: about 10⁸ four-dimensional integrals at K = 399 (window 2000,
  structure on the scale 0.02 in position and separation), out of reach; the workable split is the non-centred Gaussian
  Rice formula for the main part and the J₀ expansion of step1_J0.md §8 for the correction (step1_J0.md §11).

32.26 Background split and the second-harmonic risk: design and rules, written before the run [Design] (user's paste,
marked as not necessarily rigorous: move from L2 to the mechanism of T7; test mechanism (a) of L2_monotone.md §5 with a
split by background value, in M, in E_Q and for their difference; control for the local factor; do the same for
Euler-product-breaking cosets; find where the Round 70-71 growth with θ′ comes from).
- Where the growth came from (records, §30.12, §30.14, §30.15): from non-standard cosets. Tail defects and blocks have
  first harmonics growing like θ′ at fixed L − 2θ′ (−4 … −6, below the chain's range); their second harmonics, assumed
  at 0.2 of the first as for D − 2, would fall into the non-conceded stretch, but were never observed (≲ 0.01 n₀ at
  K = 1500; there every block is below the subtorus in PE and within ± 0.004 of it in O). The subtorus' own O excess is
  flat from K = 126. So it is a possible counterexample to T7 at large θ′, not a loss of the standard coset.
- Changes to the paste's plan: the stored data hold window totals only, so the split needs a new run with per-piece
  output (rs_split_pieces.py); S2 and J describe a twist and are constant within one twist, so they cannot confound a
  split by piece; the local confound is the size of the smooth part P, which carries the twist, so the control is a split
  by |P| inside the split by the background; for blocks and defects, which do not act through P, the split is also done
  by |f|; the K = 40 toy has too few pieces and its block anomaly is gone at K = 1500, so K = 1500 is used for both halves.
- Run (K = 1500, t = 14140000, seeds 7400–7403, 30 configurations each, dgrid −7 … 4.5 by 0.05): classes mult, the
  reference flip mt:2:2:π, T_π of §32.24, eq:13, eq:13 + mt:2:2:π, eq:13 + T_π, d:20:π, blk:300:0.3, blk:600:0.3,
  blk:500:1.0. Per configuration and class: window totals as before, and per piece J the energies PE_J and D_J averaged
  with the probe kernels at d₀ = 1.54, 2, 2.5, 3. Per configuration, for the bases mult and eq:13, per piece and
  partition-weighted over a grid of step 0.1: the fraction of the piece where |R| < 0.3 rms(R) (R the 13-rough part of
  f, m = 1 included, rms² = Σ|b_m|²), the same for |P| (the 13-smooth part) and |f|, and the means of log|R|, log|P|,
  log|f|. Changed before the run: in a two-configuration test the piece means of log|R| had sd 0.07 over pieces, too
  flat to separate pieces; the small-value fractions have sd 0.029 around 0.073 (R), 0.12 around 0.34 (P), 0.11 around
  0.31 (f), and corr(R, P) ≈ 0.03.
- Deficits: Δ_J = O_J(class) − O_J(base), four-probe average, paired; base mult for mt, T_π and the half-2 classes, base
  eq:13 for the eq classes. Split: terciles of r_J = small-value fraction of R inside each configuration. s_low = share
  of the total deficit carried by the tercile with the most small values (the smallest background; null 1/3); bootstrap over configurations; a share is read only when the total
  deficit is below 0 by more than 3σ.
- B1, mechanism (a) in M (primary: T_π; also the reference flip): concentrated if s_low − 2σ > 0.40; not concentrated if
  s_low + 2σ < 0.40; otherwise unclear.
- B2, beyond the smooth part: inside each tercile of p_J = small-value fraction of P (per configuration), take the third
  of that stratum with the most small values of R; B2 is the share of the total deficit carried by these pieces
  together (null 1/3), judged as in B1. (Changed before the run: a test on three configurations of another seed showed
  that a share taken inside each stratum separately is unstable when a stratum's deficit is near 0.) If B1 holds and B2 fails, the concentration is carried by |P| (the local factor,
  Jensen-type), not by the background.
- B3, the L2 difference: S_J = Δ_J(T_π in M) − Δ_J(T_π in E_13) split by r_J of M; reported only if the total S is below 0
  by more than 2σ (at K = 1500 the reference S(13) was −0.0011 ± 0.0016, so probably not readable here).
- B4, one mechanism for both halves: d:20, blk:300:0.3 split by r_J and by g_J = small-value fraction of f, judged as in
  B1. Both
  halves concentrated in the low-r tercile: consistent with one mechanism; half 1 concentrated and half 2 not: the two
  halves do not share it.
- H, the second harmonic (blk:600:0.3, blk:500:1.0): the first harmonic located in L − 2θ′ ∈ [−7, −3] (height h₁ against
  mult) at d₁ = L₁ − 2θ′; the second at L = 2L₁, i.e. L − 2θ′ = 2d₁ + 2θ′ (2.42 for d₁ = −6.1 at θ′ = 7.31), searched
  within ± 0.4 of that point. Seen if O(block) − O(mult) there exceeds its mean over the rest of the
  stretch [1.54, 3.54] by 3σ; its ratio to h₁ is then compared with 0.2. Above the subtorus at that probe at 3σ: T7 fails
  per probe already at K = 1500. Not seen with the 2σ upper bound below 0.05 h₁: the Round 70-71 extrapolation is not
  supported at K = 1500.
- Additions before the run (user's three questions):
  (1) H at two K. Run B at K = 10⁴ on the seeds of the amplified run (7390–7393, 16 configurations each; rs_split_pieces.py
  with RS_BGF=0; dgrid −9 … 7.5 by 0.05; classes mult, T_π, eq:13, eq:13 + T_π, blk:600:0.3, blk:3000:0.3), after
  run A. Positions: the first harmonics sit at L − 2θ′ = −2c log n₁ (c ≈ 0.46–0.49, the same at K = 399 and 1500,
  §30.12, §30.14): they do not move with K and are always below 0, so they never reach the chain's range, which starts
  at 1.54. The second harmonic, at 2d₁ + 2θ′, moves right with 2θ′ like the stretch's upper end 2θ′ − 11.09 and stays
  2d₁ + 11.09 below it; it enters the stretch at θ′ = 0.77 − d₁ (blk:600, d₁ ≈ −6.1: θ′ = 6.9, K ≈ 1000; blk:3000,
  d₁ ≈ −7.7: θ′ = 8.5, K ≈ 4800) and stays in it for all larger K. What the runs can measure: h₁ at both K (to about
  10 %), and at each K whether the second harmonic is there and its ratio to h₁; the growth of h₂ itself (expected ×1.26
  from K = 1500 to 10⁴) is below their resolution (errors near 40 % of h₂). Rule: seen at both K with ratios h₂/h₁
  within 2σ of each other and h₁ growing: the second harmonic grows with h₁, i.e. like θ′, and T7 per probe is at risk at
  large θ′; seen at neither K with the 2σ upper bounds below 0.05 h₁: the Round 70-71 extrapolation is not supported;
  otherwise unclear.
  (2) The 0.3 threshold was set after the test: kept as primary; the shares at 0.2 and 0.5 rms are reported as secondary
  results; a verdict counts as stable if neither secondary threshold gives the opposite verdict.
  (3) Run B also carries B3 at K = 10⁴, where the step-2 term was 2.5σ for the single flip; B1 and B2 for T_π at K = 10⁴
  are reported as secondary to K = 1500.

32.27 The amplified twist at K = 10⁴: results, judged by the rules of §32.24 [Numerics] (split_10000_amp_{a,b,c,d}.npz,
rs_l2amp.py, l2amp_10000.txt; 64 configurations, phases matched with the eq and eqb files).
- Step-1 responses R = O(T) − O(mult): reference flip −0.0120 ± 0.0008, T_π/2 −0.0070 ± 0.0008, T_π −0.0098 ± 0.0007.
- S(Q) for Q = 13, 19, 29, 37: T_π/2 −0.0055, −0.0036, −0.0016, −0.0030 (± 0.0010–0.0011), mean −0.0034 ± 0.0009;
  T_π −0.0067, −0.0036, −0.0023, −0.0028 (± 0.0009–0.0011), mean −0.0039 ± 0.0008; reference −0.0025, −0.0022, −0.0015,
  −0.0012, mean −0.0018 ± 0.0007. Steps (incl. 0 − S(37)): T_π +3.3σ, +1.4σ, −0.5σ, +3.1σ; T_π/2 +1.8σ, +2.3σ, −1.7σ,
  +2.9σ. Slope against the share: T_π −0.00166 ± 0.00031 per % (−5.4σ), T_π/2 −4.6σ, reference −2.8σ.
- R1: Λ = S̄_π − 1.878 S̄_π/2 = +0.0026 ± 0.0014 (1.9σ): linear by the rule, narrowly. Reported with it: R_π/R_π/2 =
  1.40 ± 0.14 against the 1.88 of S2 + J (3.4σ below), S̄_π/S̄_π/2 = 1.13 ± 0.36; S/R = 0.49 and 0.40 at the two
  strengths. So the local formula does not predict how this combined twist scales (the response saturates), while the
  step-2 term follows the measured response.
- R2: monotone (all steps ≥ −1σ, slope below 0 by 5.4σ). The amplification over the reference was 2.2 in S̄ (S2 + J
  predicted 1.46), although R is smaller than the reference's: S/R is 0.15 for the reference flip, 0.40–0.49 for T.
- Found in these data (not in the rules, so a hypothesis): S_g(Q) ≈ −κ_g B(Q), B(Q) = O(mult) − O(eq:Q) the untwisted
  bonus, κ_g independent of Q. Fitted at K = 10⁴: reference κ = 0.35 ± 0.11 (χ² 1.7, 3 dof), T_π/2 0.69 ± 0.12 (6.3),
  T_π 0.79 ± 0.12 (2.3); S ∝ share for T_π gives χ² 4.8. Out-of-sample check on the K = 1500 data (240
  configurations, Q = 7, 11, 13; set before looking): χ² below the 95 % point and 0 ≤ κ ≤ 1 for the flips at p = 2, 3:
  κ = 0.49 ± 0.19 (χ² 3.3), 0.39 ± 0.22 (0.7), and p = 5 0.34 ± 0.20 (4.2), 2 dof (95 % point 6.0); passed, with S/N
  only 1–2 per point. Read: the twist removes a fixed fraction of the large-prime bonus, B_g(Q) = (1 − κ_g) B(Q).
- Checks of the factorization (user's notes): the errors above already come from a bootstrap over configurations in
  which S and B are resampled together and κ is refitted, and the χ² uses the bootstrap covariance of the residuals, so
  the noise of B and its correlation with S are in (p = 0.64, 0.10, 0.51 at K = 10⁴ with four Q, 3 dof; 0.19, 0.70,
  0.12 at K = 1500 with three Q, 2 dof). Caveat: with κ near 1 the test is weak, because S = B_T − B and a small twisted
  bonus B_T makes S ≈ −B almost by itself; the informative case is the reference flip (κ = 0.35). A test without B: if
  S_g = −κ_g B then S_g/S_g′ does not depend on Q. K = 10⁴: S_π = c S_ref, c = 2.15 ± 0.89, χ² 2.9 (p = 0.40);
  S_π/2 = c S_ref, c = 1.88 ± 0.75, χ² 3.8 (0.28); S_π = c S_π/2, c = 1.13 ± 0.25, χ² 2.8 (0.43). K = 1500, flips:
  p = 3 against 2, c = 0.73 ± 0.57, χ² 0.6 (0.75); p = 5 against 2, c = 0.48 ± 0.63, χ² 6.2 (0.04); p = 5 against 3,
  χ² 4.9 (0.09). One of six pairs below 5 %, the p = 5 profile at K = 1500 (S(11) = +0.0002 where p = 2 has −0.0029);
  not significant after six tests, but p = 5 is where the factorization is weakest.
- Which checks carry information (user's note): with κ near 1 both a fit S = −κB and a ratio between two such twists
  pass almost by themselves (S ≈ −B for each). Nearly automatic: S = −κB for T_π/2 and T_π, and the ratio T_π against
  T_π/2. Informative: everything that involves a single flip: at K = 10⁴ S_ref = −κB (κ = 0.35, p = 0.63) and the ratios
  T_π and T_π/2 against the reference flip (p = 0.40, 0.28), which test the same thing, S_ref ∝ B; at K = 1500 the three
  flips (κ = 0.3–0.5, S/N 1–2 per point). So the evidence for the factorization is about one profile at K = 10⁴ plus a
  weak one at K = 1500, thinner than the number of tests suggests.
- The p = 5 flip at K = 10⁴ (data already in the eq and eqb files, 64 configurations): κ = −0.01 ± 0.12 (χ² 3.3, p =
  0.35), against p = 2 0.35 ± 0.11 and p = 3 0.20 ± 0.12; κ₂ − κ₅ = 0.36 ± 0.12 paired. But κ₂/|R₂| = 29 and κ₃/|R₃| =
  27, and the same ratio would give κ₅ = 0.08, which −0.01 ± 0.12 does not exclude: the data fit "small effect, low S/N"
  as well as "p = 5 is different" (the user's two readings: noise from the p⁻² decay, or the only zero-free flip of the
  three). Separating them needs a larger p = 5 effect, which is not available: every local factor at p ≥ 5 is zero-free
  (B11), and among the twists tried the single c₂ flip has the largest S2 at p = 5 (0.103; c₂, c₃ by π 0.080, c₂ … c₅
  by π 0.083; at p = 7 the flip has 0.048). To bring σ(κ₅) to 0.03 would take about 20 times the configurations; not
  added to run B. p ≥ 5 stays to be treated separately: zero-free, small, so a second-order expansion in the twist
  around the standard factor is the natural cruder tool.

32.28 Background split at K = 1500: results, judged by the rules of §32.26 [Numerics] (split_1500_bg_{a,b,c,d}.npz,
seeds 7400–7403, 120 configurations; rs_bgsplit.py, bgsplit_1500.txt). Shares are of the total deficit, in the tercile
of pieces with the most small values of the quantity named; null 1/3; thresholds 0.3 rms (primary), 0.2 and 0.5.
- B1, mechanism (a): reference flip (total −0.0095 ± 0.0015): by R 0.023 ± 0.101, not concentrated (0.2: 0.156 ± 0.082,
  not concentrated; 0.5: 0.394 ± 0.080, unclear; stable). T_π (−0.0067 ± 0.0017): by R −0.008 ± 0.232, unclear. The
  deficit does not sit where the background R is small; for the flip it is almost absent there.
- B2: by R inside the P-terciles, reference 0.034 ± 0.101, not concentrated. Reported with it: by P 0.887 ± 0.120 (the
  deficit sits where the smooth part P, which the twist changes, is small; 0.2: 0.674, 0.5: 0.806), by f 1.227 ± 0.179
  (concentrated at every threshold). T_π: by P 0.84 ± 0.31.
- Reading: a twist of the small primes changes f = P R by δf/f = δP/P, which is large where P is small and does not
  depend on R; small values of R do not make f more sensitive to it. So mechanism (a) as written (small values of the
  background amplify the deficit) is not what happens; the deficit follows the relative size of the change.
- B3: S = −0.0014 ± 0.0018 (−0.8σ), not read, as expected at this K.
- B4, half 2: d:20 (−0.0186 ± 0.0014): by R 0.079 ± 0.040, not concentrated (0.2 not, 0.5 unclear); by f 0.688 ± 0.041,
  concentrated at all three thresholds. blk:300:0.3 (−0.0102 ± 0.0015): by R 0.267 ± 0.075, unclear (0.2 not
  concentrated, 0.5 concentrated: unstable); by f 0.888 ± 0.102 concentrated (0.2 concentrated, 0.5 not: unstable).
  Both halves agree in where the deficit sits: not at small R, at small f (stable for the flip and the defect). That is
  the same "relative size of the change" reading (for a defect δf/f = −2 a₂₀ 20^{−s}/f), a property of any perturbation,
  so it says where deficits are, not why the standard factor is the maximum.
- H by the rule: blk:600:0.3 unclear (+1.8σ, ratio 0.07); blk:500:1.0 "seen" (+8.1σ, ratio 0.20). Not taken as a
  second harmonic: block − mult rises smoothly across the whole stretch (blk:500:1.0: −0.043 at 1.2, −0.033 at 2.0,
  −0.012 at 3.0, −0.005 at 3.4, +0.005 at 4.4), and the statistic (window maximum minus the mean of the rest) reads any
  trend as an excess. Against a straight line fitted outside the window the excess is −0.0030 ± 0.0025 and +0.0026 ±
  0.0022. The first harmonics sit at −5.50 (FWHM 1.1 and 1.3), so the second ones are predicted at 3.63, just past the
  top of the stretch (3.54), in the conceded band; a second harmonic about twice as wide as the first would show only its
  flank inside, which cannot be told from a trend here. H at K = 1500: undecided. Inside the stretch both blocks stay
  below the subtorus (blk:500:1.0 −0.0036 ± 0.0025 at 3.5).
- Positions: d₂ − (2θ′ − 11.09) = 2d₁ + 11.09 does not depend on K, so a block with d₁ > −5.55 keeps its second harmonic
  in the conceded band at every K; only blocks further out (here n₁ above about 700) bring it inside the stretch.
- H′, replacing the H statistic for run B (written after run A, before any run-B data): fit block − mult on the stretch
  [1.54, 2θ′ − 11.09] by a straight line plus a Gaussian centred at d₂ = 2d₁ + 2θ′ with width σ₂ = 2 × FWHM₁/2.355
  (twice the first harmonic's); amplitude a with a bootstrap error. Applied where d₂ lies at least 0.5 inside the
  stretch (blk:3000:0.3 at K = 10⁴); otherwise reported only. Seen if a > 3σ; a/h₁ compared with 0.2; above the subtorus
  if line + bump at d₂ is above 0 by 3σ.
32.29 Plan for K = 10⁸ and checks on the K = 1500 pieces [Design + Numerics] (user: what equipment K = 10⁸ needs;
then five points on the plan). Full text in bigK_plan.md; rs_piecevar.py, rs_piecestrat.py; piecevar_1500.txt,
piecestrat_1500.txt.
- The present program cannot go there on any machine: cost ∝ K² per configuration and class (≈ 22 s per class per
  3-thread process at K = 10⁴), a 1.25·10¹¹-node scan grid, phases t log n ≈ 10¹⁸ beyond double precision. Three
  changes: coefficients absorb n^{−it} (the law of every class unchanged, the pairing kept) with θ to second order at
  the window start; f on the coarse grid by a non-uniform FFT, segment by segment; pieces sampled for piece-local
  quantities.
- K = 1500 pieces (run A, 120 configurations): Var(window total)/(K × piece variance) 0.95 … 1.49 (median ≈ 1.2),
  lag-1 correlation +0.03; excess kurtosis 2.6 … 5.4, the top 1% of pieces carry 16 … 21% of the variance;
  stratifying by log|P|, log|f| gains 1–3% of variance (the deficit's concentration is in the mean, about 1/50 of the
  per-piece sd). So sampled pieces work at this K; errors by bootstrap over configurations; no stratification.
- The user's five points, agreed with changes (bigK_plan.md §4): second order matters for pointwise equality only (in
  law the window statistics depend on neither θ(t) mod 2π nor the quadratic term); the equivalence test gets K = 10⁸
  spot checks against direct sums; a block bootstrap over pieces would miss the configuration part; coefficients
  generated by chunks rather than shared tables; Round 68's failure point is a cross-piece gradient quantity on T^K
  and needs long contiguous segments, not sampled pieces (prediction C_tail ≈ 0.06, 0.6, 6 at K = 10⁶, 10⁷, 10⁸,
  limit 1.8); the flat O excess has no K = 10⁴ point yet, which the present program can supply.
32.30 Background split and the second harmonic at K = 10⁴ (run B): results, judged by the rules of §32.26 and
§32.28 [Numerics] (split_10000_bgk_{a,b,c,d}.npz/txt, bgsplit_10000.txt; seeds 7390–7393, the 64 configurations of the
amplified run, phases checked equal; dgrid −9 … 7.5 by 0.05; no f rows).
- B1, B2 for T_π (secondary to K = 1500): total −0.0098 ± 0.0008 (−13σ). Share of the small-|R| tercile 0.114 ± 0.043
  (0.3 rms, primary), 0.031 ± 0.051 (0.2), 0.462 ± 0.033 (0.5): not concentrated, stable (0.5 is unclear, not the
  opposite verdict); B2 inside the |P| terciles 0.118 ± 0.042, 0.029 ± 0.052, 0.463 ± 0.033: not concentrated. By |P|:
  0.539 ± 0.035, 0.606 ± 0.038, 0.365 ± 0.036 (concentrated at 0.3 and 0.2; K = 1500: 0.887 ± 0.120). Mechanism (a)
  is not supported at K = 10⁴ either; the deficit sits at small |P|, less markedly than at K = 1500. T_π inside E_13:
  total −0.0032 ± 0.0007, shares by R −0.75 ± 0.35 (the small-R tercile gains), by P 1.36 ± 0.31.
- B3, readable at this K: S = deficit in M − deficit in E_13 = −0.0067 ± 0.0011 (−6.1σ). By R: 0.356 ± 0.076
  (primary, unclear), 0.132 ± 0.086 (0.2, not concentrated), 0.737 ± 0.111 (0.5, concentrated): unclear, and the two
  secondary thresholds give opposite verdicts. By |P|: 0.152 ± 0.086, 0.208 ± 0.067, 0.316 ± 0.074: the step-2 term
  does not sit at small |P| (not concentrated at 0.3 and 0.2), unlike the step-1 deficit. The two parts of T_π's
  deficit live in different pieces; where the step-2 part lives the R split does not settle.
- B4: not computable (run B has no f rows).
- H′ (both blocks have d₂ inside the stretch [1.54, 7.33]): blk:600:0.3, h₁ = +0.196 ± 0.002 at d₁ = −6.45 (FWHM
  1.00), d₂ = 5.52: bump +0.0044 ± 0.0015 (+2.9σ) with the 2σ upper bound below 0.05 h₁: not seen (ratio 0.02).
  blk:3000:0.3, the decisive one: h₁ = +0.036 ± 0.002 at −6.95 (FWHM 0.90), d₂ = 4.52: bump +0.0034 ± 0.0013 (+2.5σ):
  unclear; ratio 0.10 ± 0.04 against 0.2. Fitted block − mult at d₂: −0.0031 ± 0.0009 and −0.0006 ± 0.0010, not above
  the subtorus. The superseded H statistic reads +6.6σ and +1.5σ (a trend, as at K = 1500).
- H at two K (rule (1) of §32.26): "not supported" needs both K with upper bounds below 0.05 h₁, and K = 1500 was
  reported only, so the verdict is unclear. What holds at both K: in the chain stretch every block stays at or below
  the subtorus (largest fitted excess at d₂: −0.0006 ± 0.0010).
- First harmonic of blk:600:0.3: at −5.50 (K = 1500) and −6.45 (K = 10⁴), against −2c log n₁ ≈ −6.1 (c ≈ 0.48), so it
  moved by −0.95 between the two K, which §32.26 ("they do not move with K") did not expect; height 0.059 → 0.196
  (× 3.3; θ′ grows × 1.26). Not explained yet.
- Zero sets on the wide d-grid (found while testing the new program, §32.31): the finder misses complex zeros far from
  the axis, which only the d values below about 1.2 see (|Im| above 2/(2θ′ + 1.24)). At K = 1500 and Y = 0.26:
  random T^K points miss 300–420 of ≈ 14,500 zeros, multiplicative points 4–10 of ≈ 17,400. The classes of runs A
  and B are multiplicative apart from twists, blocks and E_13's fresh phases; their misses are to be read off the
  structured cases of the K = 1500 and K = 10⁴ tests before the first-harmonic inputs of H′ are taken as exact.
32.31 B3 follow-up: rules written before computing [Design] (user's paste on run B, point (2): the difference
between M and E_Q is the exact relations among numbers with at least two Q-rough prime factors (a₁₇a₁₉ = a₃₂₃); exact
relations have k·ω = 0, so their part is the same in every piece; test whether S spreads uniformly over the pieces and
whether it varies with a configuration's coherent relation sum; the same for B itself).
- Agreed: E_Q breaks exactly the relations that involve a coefficient whose 13-rough part has two or more prime factors,
  and the expectation of S_J over configurations is Σ over those relations of Ô_k(1 − e^{ik·g}) (the dual form of L2,
  L2_monotone.md §7), the same for every piece J.
- Changed: (i) a split by |R| can be non-uniform for local reasons, since R differs between M and E_Q (E_Q's rough
  parts carry fresh phases) and the background is that of M; |P| is the same in M and E_Q, so the uniformity test uses
  |P|; |R| is reported as secondary and a non-uniform |R| split does not count against the mechanism. (ii) On M every
  exact relation holds identically (k·φ = 0), so the relation part does not vary between configurations of M, and the
  C-sum measures squared coherent gradients, not the signed relation sum that enters S; a correlation of S with the
  C-sum is therefore not a test of the mechanism. What does vary is E_Q's part: the broken relations carry E_Q's fresh
  phases, which add a term that is random between configurations and the same in every piece of one configuration. The
  test is that window coherence.
- Quantities per piece (four-probe average of O_J, as B1–B3): B_J = O_J(mult) − O_J(eq:13); S_J =
  [O_J(T_π) − O_J(mult)] − [O_J(eq:13 + T_π) − O_J(eq:13)]; control C_J = O_J(T_π) − O_J(mult) (no fresh phases).
- P1, uniform split by |P|: terciles of the small-value fraction of |P| (0.3 rms, M's background) inside each
  configuration; shares of the window total in the three terciles; bootstrap covariance over configurations; read only
  if the total is away from 0 by more than 3σ. Uniform if the χ² of (s_low − 1/3, s_high − 1/3) has p > 0.05,
  non-uniform if p < 0.01, otherwise unclear. Thresholds 0.2 and 0.5 secondary (as §32.26 (2)).
- P2, window coherence: r_X = Var over configurations of the window total of X / (K × the mean within-configuration
  variance over pieces), for X = B, S, C (rs_piecevar.py's ratio), bootstrap over configurations. A coherent part beyond
  the control if the 95% interval of r_X − r_C lies above 0; none if r_X − r_C < 0.5 (r_C − 1) at the upper end of the
  interval; otherwise unclear.
- Data: run B (K = 10⁴) first; P2 has not been looked at there, P1 partly (the small-P share of S was printed in
  §32.30: 0.15 ± 0.09), so P1 on run B is not independent of what was seen. The independent test is a new run C at
  K = 10⁴ (new seeds, 64 configurations, classes mult, T_π, eq:13, eq:13 + T_π, per-piece output), judged by the same
  rules.
- First harmonic, what the data show (user's paste, point (1); rs_harm1.py, rs_trough.py): H′ at K = 10⁴ used
  K = 10⁴'s own d₁ (the code takes the argmax of the same data; d₂ = 2(−6.45) + 18.42 = 5.52; K = 1500's value would
  have given 7.42). Every perturbation class (blocks, the single flip, T_π, d:20) has a deep trough in O − O(mult) at
  d ≈ −θ′ + 0.4 (K = 1500: −6.85 … −7.00, depth −0.44 … −0.98; K = 10⁴: −8.75 … −8.85, −0.64 … −0.91), where mult
  itself has O ≈ +1.0 n₀: a feature at L ≈ θ′ shared by all perturbations. It is not the finder: with extra Newton
  starts from minima of |F| on the lines Im = 0.3, 0.55, 0.8 Y the zero sets of run A's configurations become complete
  (counts equal to the argument principle for all five classes tried) and the curves move by less than 0.02. The
  blocks' positive bump sits on the trough's right flank: at K = 1500 the bumps of n₁ = 300, 600 and 500 (ε = 1) are
  at −5.59, −5.50, −5.48, i.e. independent of n₁, against −2c log n₁ = −5.5 … −6.1; at K = 10⁴ blk:600 at −6.42 and
  blk:3000 at −6.92. Neither d₁ = −2c log n₁ nor a function of n₁/K fits (from blk:600's two points the n₁/K law
  predicts −5.64 for blk:3000 at K = 10⁴, measured −6.95). Reading: the argmax is pulled toward the trough edge, which
  moves like −θ′, so the measured d₁ moves with K for reasons that need not be the harmonic's own. Consequence: the
  second-harmonic centres of H′ may be off (with −2c log n₁, blk:3000's d₂ at K = 10⁴ would be ≈ 2.8, not 4.52), and
  the statement that blocks with d₁ > −5.55 never bring their second harmonic into the stretch held for a fixed d₁
  only; it is withdrawn until the scan below.
- Block scan, rules before the run: classes mult, mt:2:2:π (the trough without a large-n frequency, as template) and
  blk:n₁:0.3 for n₁ = 150, 300, 600, 1200, 2400, 4800 (those with 1.3 n₁ ≤ K), at K = 1500, 10⁴ and 10⁵ (new program),
  30 configurations each, window totals on d ∈ [−θ′ − 2, 2θ′ − 10] by 0.05. d₁ three ways: the argmax right of the
  trough; after subtracting the template scaled to the block's value at the trough minimum; a Gaussian fit to the
  corrected curve; bootstrap errors. Fits over (n₁, K): A, d₁ = −2c log n₁; B, d₁ = a + b log(n₁/K); C, d₁ = −2c log n₁
  + e θ′; a model is kept if χ²/dof < 2. With the kept model, the second harmonic is inside the stretch for
  d₁ ≥ 0.77 − θ′; the set of n₁ inside at K = 10⁶ … 10⁸ follows. Direct test at every K: the largest block − mult over
  the stretch [1.54, 2θ′ − 11.09] with its bootstrap error; above the subtorus at 3σ means T7 per probe fails at that K.
- P1, P2 on run B (rs_b3coh.py, b3coh_10000.txt): B = +0.0084 ± 0.0007 (11.5σ), S = −0.0067 ± 0.0011 (6.1σ).
  P1 by |P|: S uniform at all three thresholds (shares 0.15 ± 0.08, 0.40 ± 0.08, 0.45 ± 0.08 at 0.3, p = 0.10; p =
  0.08 and 0.38 at 0.2 and 0.5), but not independent of what §32.30 printed; B non-uniform at 0.3 (0.16 ± 0.05,
  0.36 ± 0.04, 0.48 ± 0.05, p < 0.001) and 0.2, uniform at 0.5, so not stable; by |R| both are non-uniform everywhere
  (secondary). P2: r_B = 0.87 (0.61 … 1.12), r_S = 1.09 (0.77 … 1.40), r_C = 0.85 (0.60 … 1.08); r_B − r_C = +0.02
  (−0.28 … +0.32), r_S − r_C = +0.24 (−0.08 … +0.57): unclear, the intervals are too wide at 64 configurations; r_C < 1
  here (at K = 1500 the same ratio was 1.17–1.32). A limit of P1 seen only now: the expectation of S_J and B_J over
  configurations is the same in every piece, but their conditional mean given a local background also carries the
  terms with k·ω ≠ 0, which a background split selects on; so a uniform P1 is consistent with the relation picture and
  a non-uniform one does not refute it. P2 is the sharper test and needs about four times the configurations.
- The user's paste after these results (before the block scan and run C). The user withdrew two of their earlier
  points: d₁ following 0.5 log(n₁/K) was a coincidence, and a correlation of S with the C-sum does not test the
  mechanism (as above). Three points, adopted as follows.
- Block scan, the fit (user: the trough's depth differs by more than a factor 2 between perturbations, K = 1500
  −0.44 … −0.98, so fit a × template + bump with a free, a small shift if needed): D_b(d) = a T(d − δ) + h exp(−(d −
  d₁)²/2w²) on d ∈ [−θ′ − 1.5, −θ′ + 4.5], T the mean of mt:2:2:π − mult over the same configurations, |δ| ≤ 0.3,
  reported with and without δ; δ at its bound means the template does not describe that class, and its d₁ is unclear.
  Errors by bootstrap over configurations, T resampled together with the block. This replaces the three d₁ readings.
- Block scan, the test in the stretch (user: a maximum over hundreds of correlated points across blocks and K inflates
  the false alarms of a 3σ rule; calibrate by a bootstrap null or a twist known not to exceed): z_b(d) = D̂_b(d) /
  σ̂_b(d) on [1.54, 2θ′ − 11.09]; M = max over blocks, d and K; null distribution from the centred bootstrap process
  (D*_b(d) − D̂_b(d)) / σ̂_b(d) with the same resamples for every block and K (3000 replicates), which keeps the
  correlations; T7 per probe fails if M exceeds the 99% point of that maximum; the maxima per K are reported against
  the 99% point per K. Calibration check: the same statistic on mt:2:2:π and on an unpaired placebo (mult against mult
  with new seeds, expectation 0) must stay below the 99% point.
- P2 made quantitative (user: predict the excess of the variance ratio from the dual-form sum and the number of
  configurations it needs), with one change, rs_p2pred.py, p2pred.txt. The dual form fixes the mean only: E T_B = Σ
  over the broken relations of Re Ô_k (T the window total). The part that is the same in every piece has variance
  K²σ_c² = Σ over rough-content classes m of |Σ_{k∈m} Ô_k|², since two relations share their fresh phases only when
  their rough content agrees; that is a different sum and depends on how the mean is spread over the classes. With
  N_eff equal real classes K²σ_c² = (E T)²/(2N_eff), so r_B − r_C = u/N_eff, u = (E T)²/(2K s_p²), s_p² the piece
  variance. Measured: u = 0.024 at K = 1500 (signal/noise of B per configuration 0.19), u = 0.89 at K = 10⁴ (1.43;
  the window total grew × 2.8 and its noise fell × 2.7). Run B's upper end (+0.34) gives N_eff > 2.7; a 3σ excess at
  K = 10⁴ needs about 18 N_eff² configurations (130 at N_eff = 2.7, 1800 at 10). The excess exists whenever E T ≠ 0
  (some class sum is then nonzero) and the relation picture does not predict N_eff, so P2 cannot refute the picture;
  it measures N_eff, i.e. whether B rests on a few relation classes or many, which matters for how L2 could be proved.
  Near-relations (|k·ln| below 2π/(λK_s)) are coherent over the whole stretch and count as classes here; the control
  carries its own. Cross-check without the control's r₀: Cov(T_A, T_B) = K_A K_B σ_c² for the two halves of the
  window (plus the near-relation part).
- Pieces per configuration (user: the coherent term grows like K_s², the noise like K_s, so power grows with the pieces
  per configuration and K = 10⁵, 10⁶ windows may beat four times the configurations at K = 10⁴): at fixed K the excess
  is linear in K_s, and K = 10⁴ already uses the whole window; across K what counts is u(K), which grew × 37 from
  K = 1500 to 10⁴. If that continues, run C at K = 10⁵ needs far fewer configurations than four times run B, at 10–15
  times the cost per configuration. Two values of K only: first measure u at K = 10⁵ (16 configurations of mult and
  eq:13, whole window, new program), then set run C's size from 9 se² N u⁻² N_eff² with N_eff's lower bound. The new
  program needs the eq:Q class (fresh phases keyed by the composite rough part), the mt:p:j:φ twists, blk, and the
  per-piece backgrounds |P|, |R|.
- The trough (user: d ≈ −θ′ + 0.4 is L ≈ θ′ + 0.4, probe scale e^L ≈ 1.5K, the length of the coefficient sum; an
  analytic account of why the subtorus has its largest O there and every perturbation lowers it may be the cleanest way
  into T7's mechanism, half 2 in particular): agreed, after the speed tests and the block scan. d + θ′ at the minimum is
  0.31 … 0.46 at K = 1500 and 0.36 … 0.46 at K = 10⁴, so e^L/K ≈ e^0.4 at both. First handle: by the explicit formula
  the probe at L sees the log-derivative coefficients of F at n ≈ e^L; for completely multiplicative f these are
  Λ(n) a_n exactly up to n = K and truncation terms beyond, so e^L ≈ K is where the multiplicative structure leaves the
  probe's view. O there counts zeros with |Im| < 2/L, so the complex zeros enter (the finder is excluded: completed sets
  move the curves by less than 0.02).
32.32 The new program: completed zero sets and their effect [Numerics] (rs_bigk.py Unit._complete, rs_complete_check.py,
rs_csum_complete.py; csum_complete_1500.txt, csum_complete_10000.txt).
- Completion: after the old candidate set, boxes of 50 pieces are counted by the argument principle (top line Im = Y on
  the coarse nodes with the rotation Re(θ(z) − cz) divided out, fine nodes and 128 sub-steps only where a step still
  turns by more than 0.5 rad; vertical sides by the continuation); short boxes are halved down to half a piece, and in
  those Newton runs on F divided by the known zeros (Maehly). On run A's configurations (K = 1500, Y = 0.262, mult,
  blk:500:1.0, mt:2:2:π, 2 configurations) the counts equal the box counts and brute-force line starts exactly, every
  count is an integer to 3·10⁻⁹, energies agree to 10⁻¹³. Cost at K = 10⁴ per unit of 2000 pieces: about the old
  candidate set's own (0.23 s against 0.21 s wall).
- Misses in the band of the C-sum (|Im| < 2/L, α = 1.06), per window: K = 1500 (≈ 12,000–15,000 zeros) mult 0–6,
  T^K 8–18, blk:500:1.0 4–10, mt:2:2:π 0–2; K = 10⁴ (100,000–125,000 zeros, units of 2000) mult 4–6, T^K 122–132,
  blk:3333:1.0 32–40, mt:2:2:π 4–10.
- Effect, largest change by class: C_tail 1.4·10⁻³ (mult), 1.3·10⁻² (T^K), 5.9·10⁻³ (blk), 1.7·10⁻³ (mt) at
  K = 1500 (sd over configurations 0.023); 1.0·10⁻³, 6.3·10⁻³, 2.6·10⁻³, 6.7·10⁻³ at K = 10⁴; C_all up to 0.07 and
  0.33. O at d₀ = 1.54, 2: at most 1.0·10⁻³ (T^K, K = 1500), 4.3·10⁻⁴ (T^K, K = 10⁴), 2.6·10⁻⁴ (blk, K = 10⁴, negative
  in all four readings), 6·10⁻⁵ or less for mult and mt. A single missing member of a near-triple carries a large
  1/F′ in the C-sum's weights, which is why the C-sum moves much more than the energies.
- Consequences: goal (a) uses completed sets only; the earlier C_tail values (old finder) carry this error. For run B
  the classes are multiplicative apart from twists and E_13's fresh phases, whose misses are like mult's (shift below
  0.1σ of B and S); the blocks' O may be high by about 2·10⁻⁴ (0.2σ of the H′ bumps). Run C and the block scan use
  completed sets.
- Program changes made during the speed tests, results unchanged: completion batched (box counts by binary search,
  all leaves' deflated Newton in one pass, the top line on the coarse nodes with Re(θ − cz) divided out, sides at 31
  points); the old candidate set's complex candidates and partner search vectorised (zero sets identical in all 32
  cases tried at K = 1500, 10⁴, 10⁶, partners included); the C-sum's diagonal in one pass over unordered pairs for
  both tables (equal to 3·10⁻¹⁴); the T tables row by row with tail = all − (n ≤ 16), equal to 6·10⁻¹⁴ (the earlier
  build held 22 length-K rows, 3.5 GB at K = 10⁷); FINUFFT's achievable tolerance accepted in the C-sum's type-3
  (8·10⁻¹² over a whole K = 10⁴ window). Completion against brute-force line starts on production units
  (rs_complete_check2.py, complete_check2.txt): 20 units at K = 10⁴ and 10⁶, counts and positions identical (to
  2·10⁻¹⁰), box counts integers to 2·10⁻⁶; zeros within one coarse step of a unit's ends are outside the boxes.
- Speed and memory (rs_bigk_speed.py; speed_10000_{S,Lfull,L2000}.txt, speed_1e6_{S,L1e5,L1e5_u5e4}.txt,
  speed_1e7_{S,L5e4}.txt): one process, 2 threads, below-normal priority, two equivalence processes (2 threads each)
  alongside; CPU is process time over both threads; completion on. S = sampled blocks, mult and indep; L = one
  stretch of T^K with the C-sum (α = 1.06, head n ≤ 16), units of 2·10⁴ pieces unless said.
  K = 10⁴: S, 5 blocks of 1000: 4.5–4.8 s CPU a configuration (0.0013 core-hours), peak 0.21 GB; L, whole window
  (units of 2000): 5.4–5.6 s, 0.25 GB; L, 2000 pieces: 1.1–1.2 s.
  K = 10⁶: S, 3 blocks of 5000: 21.4–21.6 s (0.0060), 0.50 GB; L, 10⁵ pieces: 68.5–69.8 s (0.019), 1.38 GB (zeros
  40 s of which completion 19, C-sum 14.7 of which diagonal 10.5, fine grid 9.1, sides 2.4, NUFFT 1.2); units of
  5·10⁴: the same CPU, 2.92 GB.
  K = 10⁷: S, 2 blocks of 5000: 24.7–24.8 s (0.0069), 1.92 GB; L, 5·10⁴ pieces: 59.5–60.5 s (0.017), 3.1–3.3 GB
  (C-sum 20–21 s, of it type-3 13–14 s, most of which is the 14 executions over the K targets).
- NUFFT at M = 10⁷ points (rs_nufft_bench.py, nufft_bench.txt): 62 ns CPU a point and transform for units of 2·10⁴
  pieces, 108–123 ns for 5·10⁴ (the grid leaves the cache); ten chunks with their own plans cost four times as much
  (the FFT repeats).
- Cost model (rs_bigk_cost.py, bigk_cost.txt): K-proportional parts written out (one coarse-grid transform per unit
  and class plus two for the completion's top line, the phase factors e^{−i h_ref ln n} per unit and class, the C-sum's
  14 executions over K targets at 85 ns, 0.85 μs a source point), the rest per piece linear in ln K through K = 10⁴,
  10⁶, 10⁷ (L: 0.50, 0.64, 0.78 ms a piece; S: 0.46, 0.65, 0.83); it reproduces the six measured points within 6%.
  CPU per configuration: C_tail on 3·10⁵ / 10⁶ pieces 0.06 / 0.20 core-hours at K = 10⁶, 0.08 / 0.25 at 10⁷,
  0.21 / 0.61 at 10⁸ (transforms 43% at 10⁸); goal (b) with 1.5·10⁴ pieces a class (bigK_plan.md §4 (5): 3·10⁵ a
  class over 20 configurations) 0.010 core-hours at 10⁷, 0.044 at 10⁸, with 2·10⁵ a class 0.10 and 0.23.
- Memory at K = 10⁸ (from the arrays of length K, measured 0.25, 1.4, 3.3 GB for L at K = 10⁴, 10⁶, 10⁷): with the
  present code about 7 GB in the unit phase (ln n, coefficients, unit strengths and phase factors, the NUFFT plan) and
  more in the C-sum (its K-target arrays took 1.5 GB at 10⁷), so 15–20 GB for L and about 15 GB for S (two classes).
  Chunks of n everywhere (coefficients by the counter-based generator and a segmented sieve, transforms summed over
  chunks, the C-sum's targets in ranges of n) bring it to 2–4 GB; not written yet, and it costs extra transform time
  (×1.5–2 on the transform part with cached chunk plans, ×4 without).
- Not done: the K = 10⁸ spot check (needs the chunked version: 5–6 GB for one unit now, about 4 GB free here).
- C_tail from the speed runs (T^K, α = 1.06, head n ≤ 16, completed zero sets; first values beyond K = 10⁴; the §26.5
  prediction for the whole window is 3·10⁻⁴, 0.06, 0.6 at K = 10⁴, 10⁶, 10⁷, and its exact-relation part on a stretch
  is that times K_s/K): K = 10⁴, K_s = 2000: −0.011 ± 0.011 (sd 0.026, 6 configurations); whole window −0.000 ± 0.015
  (0.036, 6). K = 10⁶, K_s = 3·10⁴: +0.001 ± 0.010 (0.021, 4; scaled prediction 0.002); 10⁵: +0.040 ± 0.007 (0.015, 5;
  0.006); 3·10⁵: +0.092 ± 0.021 (0.037, 3; 0.018); a line through the three K = 10⁶ points has slope ≈ 3·10⁻⁷ a piece,
  about five times the scaled prediction's 6·10⁻⁸, which would put the whole window near 0.3 against the predicted
  0.06 (the whole window at K = 10⁶ needs about 7 GB with the present C-sum, not run). Cost of these runs: 3·10⁴
  pieces (units of 10⁴) 22.2–22.5 s, 0.78 GB; 3·10⁵ pieces 204–213 s (model 214 s), 2.42 GB. K = 10⁷, K_s = 5·10⁴:
  +0.037 ± 0.016 (0.022, 2; 0.003). Few configurations, read as a first look: C_tail on long stretches is several
  times the scaled prediction and grows with K_s at K = 10⁶.
32.33 O's C-sum, the threshold, the block scan at K = 1500, the new classes [Numerics + Design] (user: write O's
C-sum first (D's gradient subtracted), a dozen configurations at K = 10⁶ and a long stretch at K = 10⁷; block scans at
K = 1500 and 10⁴ in the background; then eq:Q, mt, blk and the backgrounds; chunks last; confirm that 1.8 is the
failure threshold).
- The threshold. In the notes 1.8 is the C-sum level b/(R α² m) at which condition (A) of Lemma 2.0 (tail
  self-bounding with a b independent of K, step2_lemma.md) fails with the constants measured in Rounds 52–60 (§18.6,
  §20.3); Round 68's 3·10⁷ is the K at which the predicted C_tail reaches it (§26.5), so the two are one estimate, not
  two. What fails is the growth: C_tail ∝ K with a fixed head exhausts any fixed allowance, and 1.8 says where with the
  present constants. For O the same level holds only if its allowance stands in the same proportion to its
  within-piece part; O is not positive (on T^K the stretch's O is −2% of PE), so an O-based (A) bounds |∇O|² by PE or
  n₀, and O's within-piece part is 0.67 (K = 10⁴) to 0.76 (K = 10⁶) of PE's. With PE on the right-hand side and the
  same b, O's threshold in its own C-sum units is higher by about diag_PE/diag_O ≈ 1.3–1.5; with an allowance
  proportional to its own within part it stays 1.8. The route map's 2·10⁷–6·10⁷ for O assumed the latter.
- O's C-sum (rs_bigk_grad.csum; csum_v1 kept): D = Σ_J Σ_ρ G_J² e^{−2L Im ρ} w² (the diagonal part, as
  _pieces_energy); its weights from the Wirtinger derivative ∂D/∂ρ = e^{−2Ly} Σ_J [G_J G_J′ w² + iL G_J² w (w − w′)]
  divided by F′(ρ), O = PE − D; one type-3 transform for the three weight rows, targets in chunks of 2·10⁶ n (memory),
  the pair sums of the three rows in one pass (_diag6). Checks (rs_bigk_ocheck.py, ocheck.txt): PE equal to csum_v1 to
  10⁻¹⁵ (K = 10⁴ window, K = 10⁶ stretch); gradients of PE, D, O against central differences for 13 values of n at
  K = 1500 and 10⁴: at ε = 10⁻⁵ all within 2·10⁻⁷ … 1.2·10⁻⁶ (at ε = 10⁻⁴ the small n of K = 1500 showed curvature, up
  to 6.5·10⁻² for D at n = 1; at ε = 10⁻⁶ rounding).
- New classes in the program (rs_bigk.class_turns, gen_class): eq:Q (the turn of the Q-smooth part plus a fresh turn
  keyed by the rough part, for rough parts with two or more prime factors), mt:p:j:x, blk:n₁:ε, combinations with '+';
  turns stay exact 32-bit integers. Checked at K = 10⁴ against rs_split_pieces' eq_tables (1721 changed coefficients,
  693 rough parts; unchanged coefficients identical; the fresh factor depends on the rough part only), the twists and
  the block against direct sign changes, eq:13 + T_π against eq:13 times the signs.
- Block scan at K = 1500 (rs_bigk_blockscan.py, blockscan_1500.npz/txt, rs_blockscan_fit.py, blockscan_fit_1500.txt;
  30 configurations, seed 7500, classes mult, mt:2:2:pi, blk:150/300/600:0.3, unpaired placebo; d-grid −9.30 … 4.60,
  band |Im| < 0.375; completed zero sets, checked against brute-force line starts at this band (12 cases at K = 1500
  and 10⁴, identical sets). Test in the stretch [1.54, 3.54]: max-t over the three blocks +0.75 at blk:600, d = 2.35,
  null 99% point 3.19, below; calibration mt:2:2:pi −1.80 (99% point 2.89) and placebo +0.86 (2.99), both below. So no
  block exceeds the subtorus in the stretch at K = 1500.
- The fit a T(d − δ) + Gaussian (rule of §32.31) does not describe the curves: chi2 13,500–51,000 for 115 dof. The
  grid now reaches d = −9.3 (run A stopped at −7.0) and shows why: every perturbation has, besides the trough at
  −6.9 (−0.45 … −0.80), a positive lobe at d ≈ −8.0 … −8.5 (+0.44 for mt:2:2:pi, +0.75 blk:300, +0.84 blk:600), where
  O(mult) rises steeply from −0.75 (d < −8.3) to its peak +1.08 at −θ′ + 0.4. Lobe and trough together look like the
  peak moved to smaller d and lowered, with a lobe-to-trough ratio that differs between classes (0.65 for mt, 1.9 for
  blk:600), so no single template fits; the scaled and shifted mult curve fails as well (chi2/dof 50–250), and on the
  right flank alone the fits are mixed (chi2/dof 0.15–9).
- Bump positions on the right flank: blk:150 is clear (argmax −4.95 ± 0.01, a local Gaussian + line fit −5.14 ±
  0.007, height +0.15); blk:300 and blk:600 have bumps of about +0.05 on the steep flank, where the argmax is −5.60 ±
  0.67 and −5.50 ± 0.05 and a local fit slides into the flank (−6.4, −6.3 with w ≈ 1.1): not determined at this K.
- The new program against run B at K = 10⁴ (rs_bigk_u.py, u_10000.npz/txt, rs_p2pred.py; 16 configurations, seed 90,
  classes mult, eq:13, T_π, eq:13 + T_π, whole window, completed zero sets): B = +0.0072 ± 0.0014 (run B +0.0084 ±
  0.0007), S = −0.0053 ± 0.0019 (−0.0067 ± 0.0011), per-piece variances K s_p² 3.91·10⁻⁵ and 7.10·10⁻⁵ (3.93·10⁻⁵,
  7.12·10⁻⁵): the same statistics.
- User's reply on the block scan: T7 is judged by the model-free max-t only; bump positions are reported only when
  clear, written before K = 10⁵: for each of the three estimators (argmax of D_b on the right flank; argmax of D_b − sT
  with s fixed at the trough minimum; a local Gaussian + line on argmax ± 0.8) the bootstrap sd is below 0.2, and the
  three differ by less than 0.2. Max-t also at K = 10⁵ and 10⁶ with a few blocks, the same bootstrap calibration.
- Block scan at K = 10⁴ (blockscan_10000.npz/txt; 30 configurations, seed 7600, blocks n₁ = 150 … 4800, band
  |Im| < 0.277): max-t over the six blocks +2.85 (blk:4800, d = 4.45), 99% point 3.70, below; mt:2:2:pi −2.48 (3.13),
  placebo +2.03 (3.23); both K together 2.85 against 3.73 (rs_blockscan_fit.py, blockscan_fit.txt). No block is above
  the subtorus in the stretch at K = 1500 or 10⁴. The template fit fails here too.
- The peak (rs_blockscan_checks.py, blockscan_checks.txt). O(mult) peaks at d = −6.85 (+1.08 n₀) and −8.75 (+1.28),
  i.e. −θ′ + 0.45 at both K. The perturbed classes peak at the same d (within 0.1; at K = 1500 blk:150 and 300 have
  their highest point at their own bump) and lower (mt 0.42 and 0.55, blk:600 0.66 and 0.39 at K = 1500 and 10⁴).
  What moves to smaller d is the steep wall left of the peak, and there the perturbed O exceeds the subtorus: largest
  O − O(mult) +0.44 … +0.84 at K = 1500 (d = −8.1 … −9.3), +0.36 … +1.06 at K = 10⁴ (d = −9.85 … −11.2). So the
  standard local factor is not highest at every d, and T7 is a statement about the chain-stretch probes only. The
  multiplicative structure makes a sharp peak at e^L ≈ 1.5K; perturbations lower it in place and widen it toward
  small L (not a shift of the peak, as first described).
- First harmonics by the criterion: clear at K = 1500 blk:150 (−4.95, −5.10, −5.14) and at K = 10⁴ blk:150, 300, 600,
  1200 (spreads 0.10–0.19, bootstrap sd ≤ 0.02); not clear K = 1500 blk:300, 600 (spread 0.80) and K = 10⁴ blk:2400
  (0.44), 4800 (0.21), exactly those on the trough's flank. Every clear bump has d₁ + log n₁ = −0.05 … −0.08, so
  d₁ = −log n₁ − 0.07 at both K: model A of §32.31 with c = 1/2; B fails (n₁ = 150 sits at −5.06 at both K), C reduces
  to A. The move of blk:600 from −5.50 to −6.45 was the trough pulling the argmax at K = 1500; the withdrawal of
  §32.31 is lifted for clear bumps (applied to K = 1500 and 10⁴ after the fact; K = 10⁵ will test it).
- Second harmonics read at the law's d₂ = 2θ′ − 2 log n₁ − 0.14 (post hoc, one point per block, mean over d₂ ± 0.1;
  rs_harm2_law.py, harm2_law.txt): at or below the subtorus everywhere. K = 10⁴, all in the stretch: blk:300 −0.0049
  ± 0.0014, 600 −0.0009 ± 0.0016, 1200 −0.0030 ± 0.0016, 2400 −0.0042 ± 0.0017; K = 1500 blk:300 −0.0063 ± 0.0046,
  600 −0.0038 ± 0.0042; run B (old finder) blk:600 −0.0038 ± 0.0009 and blk:3000 at d₂ = 2.27 −0.0081 ± 0.0011 (run
  B's H′ had read blk:3000 at 4.52, from a d₁ pulled by the trough). No positive second harmonic at the predicted
  positions. With the law, the blocks whose second harmonic falls in the stretch are those with e^5.5 ≈ 240 ≲ n₁ ≲
  0.43 K, at every K.
- The C-sums in one normalization (rs_ctail_mixed.py): each C is divided by its own within part (diag_D/diag_PE
  0.21–0.29, diag_O/diag_PE 0.68–0.76), so C_PE < C_D + C_O is no sign of anticorrelation (user's reading). In PE's
  units the cross parts add as cross_PE = cross_D + cross_O + 2 Re cross_DO, with the mixed term +0.0046 ± 0.0034
  (K = 10⁶, 10⁵ pieces), +0.0062 ± 0.0024 (3·10⁴), +0.0047 ± 0.0061 (K = 10⁴ window): small, positive. In PE's units
  O's C_tail is 0.009 ± 0.004 and 0.008 ± 0.004 at 3·10⁴ and 10⁵ pieces, against 0.002, 0.006, 0.018 for the slope-1
  prediction at 3·10⁴, 10⁵, 3·10⁵; in O's own units 0.012 ± 0.005 and 0.010 ± 0.006 (K = 10⁴ window: −0.007 ± 0.010).
- O's C_tail at K = 10⁶ on 3·10⁵ pieces, stopping rule (user; written after the first 12 configurations had finished
  but before their values were read): everything in PE's units (c_O = C_O diag_O / diag_PE). Configurations are added
  in batches of 12 (new seeds) until the standard error of the mean of c_O is at most 0.003, or at most 120
  configurations (about 8 core-hours); whether to continue depends on the standard error only, never on the mean.
  Verdict at the stop, against flat (0.0085, the mean of the 3·10⁴ and 10⁵ points) and the slope-1 prediction
  (0.018): "follows the prediction" if c_O − 0.0085 > 3 se and |c_O − 0.018| < 2 se; "flat" if 0.018 − c_O > 3 se and
  |c_O − 0.0085| < 2 se; otherwise unclear. Secondary: the fit a + b K_s over the three lengths, b in units of the
  prediction's 6·10⁻⁸ a piece. Checks on the user's estimate: the cost per configuration is 0.06 core-hours; the
  per-configuration sd is to be taken from the run itself (0.037 × 0.76 mixes PE's sd with O's unit change; O's own sd
  in PE's units was 0.012 and 0.015 at 3·10⁴ and 10⁵).
- What sits at d = 4.45 for blk:4800 (K = 10⁴, the largest max-t, user's point): a broad low hump over d ≈ 3 … 6.5,
  +0.0053 ± 0.0019 at its top (z = +2.85), not at a harmonic position (at the law's d₂ = 1.33 the block is −4.9 se);
  blk:2400 has a weaker hump at the same place (z ≈ +1 … +1.5), the placebo wanders up to +2.0 with a similar width.
  Max-t's use of the margin grew from 24% (K = 1500) to 77% (K = 10⁴) of the 99% point; K = 10⁵ takes blk:48000 (0.48K)
  and blk:600 (the block closest to the subtorus at its d₂, −0.6 se), K = 10⁶ sampled pieces with blk:600 (a whole
  window for it if the sampling is too noisy; 30 configurations with the paired mult cost about 12 core-hours, two
  classes, not 5.5).
- O's C_tail, first batch at 3·10⁵ pieces (K = 10⁶, 12 configurations, seed 43, ocsum_1e6_3e5.txt; read after the
  rule above was written): PE 0.068 ± 0.006; D 0.186 ± 0.016 in its own units, 0.039 ± 0.003 in PE's; O 0.026 ± 0.005
  in its own units, c_O = 0.0199 ± 0.0041 in PE's (sd 0.014 a configuration), +2.8 se above flat and +0.5 se from the
  prediction; mixed D–O term +0.0091 ± 0.0029. The error is above 0.003, so by the rule a second batch of 12 runs (24
  configurations give about 0.0029); no verdict before it. Fits a + b K_s over the three lengths (12 configurations
  each): O's b 0.96 ± 0.43 times the prediction in its own units (about 0.73 ± 0.33 in PE's), PE's 3.1 ± 0.5, D's 10.6
  ± 1.0 in its own units. Peak memory 3.44 GB.
- Runs started (user agreed: K = 10⁵ whole windows, K = 10⁶ sampled pieces): K = 10⁵ block scan on the design grid
  (blockscan_1e5.npz; mult, mt:2:2:pi, blk 150 … 4800 and 48000 = 0.48 K, placebo; 30 configurations, seed 7700);
  its cost is about 10 core-hours, not the 3.5 first quoted, because the wide band's complex zeros double the cost
  of a class. K = 10⁶ sampled (blockscan_1e6s.npz; 4 blocks of 5000 pieces per class and configuration, blk 300, 600,
  3000, 30000, 480000, d from 1.0 only, 30 configurations, seed 7800) after the K = 10⁷ C-sums and O's second batch.
- The first K = 10⁵ block scan was stopped before its first configuration: rs_bigk_blockscan.py kept every unit's per-piece arrays for all 530 d values until the end of a configuration (about 8 GB at K = 10⁵; 0.6 GB at 10⁴). It now sums them unit by unit; on K = 1500 it reproduces the stored scan to 2·10⁻¹¹. Restarted with the same seed and classes.
- K = 10⁷ C-sums (rs_bigk_speed.py L mode, ocsum_1e7_1e5.txt, ocsum_1e7_3e5.txt; seeds 45, 46; 6 and 4
  configurations; rs_ctail_mixed.py), in PE's units: 10⁵ pieces c_PE 0.0114 ± 0.0063, c_D 0.0129 ± 0.0028, c_O 0.0082
  ± 0.0037; 3·10⁵ pieces 0.0590 ± 0.0122, 0.0411 ± 0.0027, 0.0168 ± 0.0089. Against K = 10⁶ at the same length every
  difference is within 1.5 se (O +0.1 and −0.3 se, D +0.2 and +0.5, PE −1.5 and −0.6), so between 10⁶ and 10⁷ the
  stretch C-sums depend on the stretch length only, as the prediction's per-piece form has it. Lines a + b K_s through
  the five points (b in units of the prediction's 6·10⁻⁸ a piece, PE's units): O 0.73 ± 0.30 (χ² 0.9, 3 dof), D 2.29
  ± 0.14, PE 3.17 ± 0.44 (χ² 7.1). With O's b, O reaches its threshold (1.37–1.8 in PE's units: 1.8 in its own units
  times diag_O/diag_PE ≈ 0.76, or 1.8 with PE on the right-hand side) at K ≈ 2.3–3.0·10⁷/b, i.e. 3–4·10⁷. O at K = 10⁷
  alone separates neither reading (sd 0.018 a configuration at 3·10⁵ pieces). Cost 304–320 s CPU a configuration at
  3·10⁵ pieces, 4.64 GB. Correction: at K = 10⁶ the 3·10⁵-piece runs with the three C-sums take 300–310 s CPU (0.085
  core-hours), not the 0.06 of the PE-only runs, so the stopping rule's 120 configurations are about 10 core-hours.
- Consequence for the test of O (mine): with no K-dependence at fixed length, "O's C_tail grows like K" is the
  statement that it keeps growing with K_s up to the whole window. The two readings differ by 0.0095 at 3·10⁵ pieces
  and by 0.05 on the whole window of K = 10⁶ (flat 0.0085, slope 1 0.060), and the per-configuration sd did not grow
  with K_s (0.012, 0.015, 0.014 at 3·10⁴, 10⁵, 3·10⁵), so a few whole windows decide what 3·10⁵ pieces need 20–40
  configurations for. The whole window at once takes about 10 GB; the C-sum can be accumulated instead
  (rs_bigk_grad.run_stretch_chunked; rs_bigk_speed.py RS_CHUNK=n): Q needs A_n summed over all points and A_n is linear
  in them, so each chunk of n units adds the A_n of the points whose real part lies in its bins (type-3 NUFFT about the
  chunk's middle, then a phase per n); diag pairs points within one bin, and ownership is by bins; a point's weights
  need W of the two pieces it touches (support [(J − 0.5)λ, (J + 1.5)λ)), so each chunk takes the zeros 1.5 pieces
  beyond its bins from the neighbouring units and discards the weights computed there; PE splits by pieces, D by owned
  points. Checks (rs_chunk_check.py, chunk_check.txt): K = 10⁴ whole window in 5 chunks and a K = 10⁶ stretch of
  3·10⁴ pieces in 3 chunks of 2 units: zero and point counts identical, diag to 2·10⁻¹⁶, Q to 6·10⁻¹², every C-sum to
  1.2·10⁻¹¹. Memory: one chunk plus 3K complex sums. This is not the chunking in n of §32.32 (for K = 10⁸), which this
  question does not need.
- Proposed rule for the whole window at K = 10⁶ (written before any whole-window value exists; for the user to agree
  before the run): T^K, α = 1.06, head n ≤ 16, completed sets, chunks of 10 units of 2·10⁴ pieces, new seeds; c_O in
  PE's units; batches of 4 configurations until se ≤ 0.006, at most 16, continuing on the error only. Verdict: follows
  the prediction if c_O − 0.0085 > 3 se and |c_O − 0.060| < 2 se; flat if 0.060 − c_O > 3 se and |c_O − 0.0085| < 2 se;
  otherwise the slope b of a + b K_s over the four lengths and the K where O reaches its threshold, 2.3–3.0·10⁷/b. The
  3·10⁵ rule runs on unchanged. Cost about 1000 s CPU a configuration, about 2.5 GB.
- u at K = 10⁵ (rs_bigk_u.py, u_1e5.npz/txt; 16 configurations, seed 91, whole window, completed sets; rs_p2pred.py,
  p2pred_1e5.txt): B = +0.0147 ± 0.0009 (K = 10⁴: +0.0072 ± 0.0014 new program, +0.0084 ± 0.0007 run B), S = −0.0061
  ± 0.0009 (−0.0053 ± 0.0019, −0.0067 ± 0.0011): the step-2 term still deepens and is about as large as at 10⁴;
  K s_p² 4.34·10⁻⁶ (B) and 7.86·10⁻⁶ (S). u = 25.0 for B (0.66 from the new program's 16 configurations at 10⁴, 0.89
  run B), 2.35 for S. P2 by its rule: r_B − r_C = +1.71 (95% +0.28 … +3.09), a part that is the same in every piece
  beyond the control; N_eff = u/(r_B − r_C) ≈ 15 (8 … 89). S: +0.73 (−0.14 … +1.72), unclear. These are the 16 sizing
  configurations, not the independent run C. Without the control's r₀ (rs_p2halves.py, p2halves.txt; 4 Cov of the
  halves and 16 times the mean Cov of the non-adjacent quarters, in units of K s_p²): B +1.50 (−0.43 … +3.52) and
  +1.35 (−0.67 … +3.37), S +0.74 and +0.73, the control C −0.32 and −0.14; the same size as the ratio's excess, not
  significant alone; at K = 10⁴ all within ±1.4 of 0, as u = 0.66 allows. Run C at K = 10⁵ by 9 se² N u⁻² N_eff² =
  0.12 N_eff²: 8 configurations at N_eff = 8, 27 at 15; N_eff to about ±20% needs about 70 (0.065 core-hours each at
  one thread).
- The trough, first look (mine; the stored block scans, no new run). (i) Every block whose left lobe falls on the grid
  has it at d = log(1.15 n₁) − 2θ′ within 0.1, i.e. at e^L equal to the block's centre: K = 1500 blk:300 −8.70
  against −8.78, blk:600 −8.10 against −8.09; K = 10⁴ blk:1200 −11.10 / −11.19, 2400 −10.45 / −10.50, 4800 −9.85 /
  −9.80; for the other blocks the predicted place is below the grid and their maximum sits at its edge. So the lobe is
  the block itself, seen by the probe through the log-derivative coefficients at n ≈ e^L, and the first harmonic
  d₁ = −log n₁ − 0.07 is the same block at L = 2θ′ − log n₁; for blocks, "the peak widened toward small L" is this
  image. mt:2:2:π's lobe is at e^L ≈ 0.44K at both K. (ii) For completely multiplicative f, and for f times any fixed
  twist, the log-derivative coefficients of F are f(n) c(n) with c deterministic (induction on n, f(d) f(n/d) = f(n)):
  c(n) = Λ(n) for n ≤ K and c(n) = Λ(n) − log n · e(n), e(n) = Σ_{m|n, m<n/K} μ(m), for K < n < K² (checked to 10⁻¹⁴
  up to 6K at K = 1500). Mean c²: 7.1 on (K/2, K], 51.6 on (K, 2K] (= log² n − log n), 25.6 on (2K, 3K] (mean e² =
  1/2), 28.1 on (3K, 4K], 36.3 on (4K, 6K]. So the power the probe sees jumps by about log K at n = K and is largest on
  (K, 2K], where O(mult) peaks (e^L ≈ 1.57K). With Steinhaus f the mean power of the linear term is Σ c(n)²/n
  |Ĝ(log n − L)|²; a rough normalisation gives power/diagonal ≈ (mean c² near e^L)/(2θ′), which is α = L/(2θ′) below
  K (Montgomery's F(α) = α, the correlation hole where O(mult) ≈ −0.75) and about θ′/2 on (K, 2K]. Not yet a
  computation of O: next, the windowed profile for each class against the measured curves, then the k = 1 term and the
  complex zeros' weights.
- User's reply: the whole window first (before the sampled K = 10⁶ block run, in parallel if memory allows), rule
  unchanged; report a + b K_s over the four lengths and the failure K; κ = −S/B fell from about 0.75 to 0.41, so test
  κ's independence of Q at K = 10⁵ in run C; extend the power profile to the chain stretch (e^L = K² e^d, 4.7K² …
  K⁴/6.6·10⁴, at K = 1500 1.05·10⁷ … 7.7·10⁷). Done as follows.
- Whole window started at 17:35 (K = 10⁶, seeds 60–63 in batches of 4, chunks of 5 units: about 1.4 GB, the chunk size
  does not change the result; rs_win_stop.py decides on the error only; ocsum_1e6_win_*.txt), in parallel with the
  sampled block run, memory guard memguard3 (equivalence processes first, block scans second, never the C-sum run).
  3·10⁵ pieces: 24 configurations give se 0.0034 > 0.003, so by the rule a third batch of 12 (seed 70 on, up to 120,
  rs_ctail_stop.py), queued after the whole window; the mean of the 24 not read. The intercept (user's 0.007): the line
  through the five points has a = 0.0054 ± 0.0030 (0.0062 ± 0.0035 at K = 10⁶ alone), so slope 1 with the intercept is
  about 0.065–0.066 on the whole window; a is about 0.9 se at se 0.006 and can decide between "follows" and "unclear";
  the rule stays, and the report gives a + b K_s over the four lengths at K = 10⁶ (and with the K = 10⁷ points) and
  K_fail = (c* − a)/(6·10⁻⁸ b), c* = 1.37–1.8, over b's 1σ range.
- κ (rs_kappa.py, kappa.txt; window totals per configuration, bootstrap over configurations): run B (K = 10⁴, 64)
  0.797 (95% 0.597 … 0.980), new program at 10⁴ (16) 0.737 (0.298 … 1.104), K = 10⁵ (16) 0.412 (0.323 … 0.490); 10⁵
  minus run B −0.388 (−0.585 … −0.178, 0.1% of resamples above 0): the fall is real. S = B_T − B identically, B_T =
  O(T_π) − O(eq:13 + T_π) the same increment in the twisted ensemble, so κ = 1 − B_T/B; B_T went from 0.0017 ± 0.0008
  to 0.0087 ± 0.0004 while B rose 1.75 times and S stayed (−0.0067 ± 0.0011, −0.0061 ± 0.0009). With B > 0, κ ≥ 0 is
  S ≤ 0, so κ's fall is B's growth at constant S and says nothing new about L2's sign; the number to watch is S. It
  does say S = −κB with a K-independent κ is not the form; S looks K-independent instead. Across configurations
  −dS/dB is 1.06 and 0.96, which only says B_T's fluctuations are nearly uncorrelated with B's.
- Run C, proposal (for the user's agreement; rules before the run): K = 10⁵, whole window, completed sets, new seeds;
  classes mult, eq:Q, T_π and eq:Q + T_π for Q = 13, 19, 29 (shares of Σ 1/n 9.69, 6.23, 4.27%; rs_bigk_u.py RS_QS,
  default unchanged); 64 configurations in two processes. P2 by the rule of §32.31 on B(13) (B(19), B(29) secondary),
  N_eff = u/(r_B − r_C) with its interval; κ(Q) = −S(Q)/B(Q) with the bootstrap covariance of the three: constant in Q
  if the χ² for a common κ (2 dof) has p > 0.05, varying if p < 0.01, otherwise unclear; S(13) against run B:
  K-independent if within 2σ. Cost about 0.12 core-hours a configuration (eight classes), about 8 core-hours; to start
  when the equivalence processes are done (threads).
- Power profile into the chain stretch (rs_logderiv_power.py, logderiv_power_1500/10000.npz/txt; c(n) exactly by the
  recursion in float32, to 4·10⁸ at K = 1500 and 2·10⁶ at 10⁴; PE_lin/n₀ = Σ c(n)²/n Ĝ(log n − L)²/(4πθ′λ), Ĝ the
  closed form, equal to quadrature to 10⁻¹²; c = Λ on n ≤ K to 3·10⁻⁶). mult: the hole to 3–4% (predicted/measured
  1.044 and 1.030 for d < −θ′ − 1.2), the peak at the measured place (−6.85 against −6.85; −8.70 against −8.75) with
  height 2.05 against 2.15 (K = 1500) and 2.59 against 2.36 (10⁴), no free parameter; past e^L ≈ 5K (K = 1500) and
  3.7K (10⁴) the series runs away, and in the chain stretch it gives 14.7–35 against 0.76–0.81 measured. The perturbed
  classes: lobe positions right, lobe heights 1.8–2.4 times the measured (blocks) and 6–9 times (mt:2:2:π); at the peak the
  series gives ΔPE = +0.9 … +6.1 where the measurement has −0.40 … −0.83; in the stretch +75 … +15,000 against −0.07 …
  −0.13. Reading: the series gives the line spectrum of Re F′/F only as long as it represents F′/F on the line. A zero
  of F at β > 1/2 makes b_n n^{−1/2} grow like n^{β−1/2} on the series side while its effect on the line decays like
  e^{−(β−1/2)L}. T7's twists put such zeros there by construction (mt:2:2:π: the p = 2 factor's zeros at Re s = 0.823,
  series terms growing like e^{0.65L}; the computed excess grows like e^{0.73L}), and for mult the truncation does past
  a few K. So the series cannot test T7 in the chain stretch; the closed form's range n < K² is not the obstacle (the
  recursion is exact for every n), the series is. What the k = 0 picture does give: the subtorus's peak (position and
  height) and the blocks' lobes; not the lowering of the peak.
- Next for the trough (mine): split the measured PE per configuration exactly into the line part (1/π) ∫ G_J e^{iLt} φ′
  dt, φ = θ + arg F unwrapped on the fine grid (by parts, so the near-poles of F′/F do not matter), and the rest (the
  sawtooth S = N − φ/π, whose first harmonic is the carrier at 2θ′ that the chain stretch sits on, with sidebands
  log(m/n) from the phase field), on the block scan's 30 configurations at K = 1500. Complex zeros enter PE with the
  weights e^{−2L Im ρ} and are kept as a third part.
- User's reply: Run C after the equivalence tests, the whole window still first; three points: (1) before run C, a model
  comparison S(Q) = −κB(Q) against S(Q) = constant at K = 10⁵ (by χ² or AIC), which decides L2's final shape; (2) the
  zeros right of the line may be the Jensen depth J of the local formula; track them in the PE split and see whether
  they carry the lowering of the peak; (3) a cheap check: by B11 the local factors at p ≥ 5 have no zeros in the
  critical disc, so for single flips at p = 5, 7 the k = 0 series should be accurate, at least in the peak's sign.
- (1) checked on existing data first (rs_l2models.py, l2models_10000.txt; the K = 10⁴ amplified run, 64 configurations,
  T_π, Q = 13, 19, 29, 37, B's errors in the fit by the effective variance C_SS + κ(C_SB + C_BS) + κ²C_BB from the
  bootstrap covariance of the means): S(Q) −0.0067, −0.0036, −0.0024, −0.0028 (± 0.0009–0.0011), B(Q) +0.0084, +0.0052,
  +0.0029, +0.0029; M1 S = −κB χ² 2.39 (3 dof, p = 0.50), κ 0.82 (1σ 0.73 … 0.91); M2 S = s₀ χ² 23.0 (p = 4·10⁻⁵);
  M3 S = s₀ − κB χ² 1.89 (2 dof), s₀ −0.0006. At K = 10⁴ S follows B across Q. M1 and M2 both have one parameter, so
  AIC (χ² + 2k) compares them by χ² alone; M3 is the nesting check.
- Run C rule, added before the run: on Q = 13, 19, 29 at K = 10⁵ the same three fits (rs_l2models.py u files). M1
  preferred if χ²(M2) − χ²(M1) ≥ 4 and p(M1) ≥ 0.05; M2 preferred if χ²(M1) − χ²(M2) ≥ 4 and p(M2) ≥ 0.05; both fit,
  not separated, if both p ≥ 0.05 and |Δχ²| < 4; neither if both p < 0.01 (M3's s₀ and κ reported). Power: if
  B(29)/B(13) ≤ 0.7 at 10⁵ (0.35 at 10⁴) the two models differ at Q = 29 by ≥ 0.3|S(13)| ≈ 0.0018, about 4 se with 64
  configurations. What it decides (mine): M1 at both K means κ depends on K only (0.82 → 0.41); together with S(13)
  unchanged from 10⁴ to 10⁵ that needs κ(K) B(13, K) ≈ constant, i.e. the twist removes a K-independent amount at
  Q = 13; M2 at 10⁵ means the Q-dependence changed between the two K. The two readings of the K-trend (κ falling by
  about 0.4 a decade, or S constant) differ at the next decade: S(13) near 0 at K = 10⁶ against −0.006 with κ ≈ 0.25.
  A K = 10⁶ measurement of S(13) on sampled pieces decides that; proposed, not started.
- (3) prediction, written before the run (logderiv_power_1500_mt.npz; the series as above, n ≤ 2·10⁶): ΔPE/n₀ against
  mult at the measured peak d = −6.85: mt:2:2:π +6.07, mt:3:2:π +0.103, mt:5:2:π +0.0086, mt:7:2:π +0.0096; on
  d ∈ [−9.3, −5.5] p = 5 and 7 stay between +0.002 and +0.11. Why so small (mine): for a multiplicative ±1 twist the
  coefficient of the truncation term at N ∈ (K, 2K) is σ(N) f(N) (the inverse series contributes only m = 1 there), so
  c^σ(N) = Λ_σ(N) − σ(N) log N and c^σ(N)² differs from c(N)² only at prime powers: the series sees no first-order
  change of the peak for any such twist unless the local factor has zeros in the disc. Run: rs_bigk_blockscan.py at
  K = 1500, RS_MT = 2:2,3:2,5:2,7:2, RS_N1 = none, 60 configurations, seed 7510, whole window, completed sets, d-grid
  −9.30 … 4.60 (blockscan_1500_mt.npz). Statistic: ΔPE averaged over d ∈ [−θ′ + 0.30, −θ′ + 0.60] (the top of the peak)
  with its bootstrap se; ΔD and ΔO reported there too. For p = 5 and p = 7 each: magnitude "consistent with the series"
  if |meas − pred| < max(3 se, 0.03), "lowered beyond the series" if meas < pred − max(3 se, 0.03), "raised beyond" if
  meas > pred + max(3 se, 0.03); sign "wrong" if meas < 0 by more than 3 se (the prediction is positive). p = 3 (zero at
  Re s = 0.519, just right of the line) reported without verdict. Reading: p = 5, 7 consistent while p = 2 is lowered
  would make the zeros in the disc (J) the cause of both the series' failure and the lowering, with p ≥ 5 a clean
  region for the series; p = 5 or 7 lowered beyond the series would mean the lowering is not only J.
- (2), mine: for multiplicative twists the zeros right of the line are J's zeros: an inside zero z₀ of F_p gives a
  vertical line of zeros of the series at Re s = −log|z₀|/log p, one each 2π/log p, and along the critical line arg F
  loses 2π per period (argument principle on one period of the strip), i.e. two real zeros of Z per zero, the
  topological part. For blocks there is no local factor and no J; their zeros of F right of the line, if any, have to
  be found from F itself (argument principle for the Dirichlet polynomial on boxes right of the line). In the PE split
  the J part of the phase is arg of Π (z(t) − z_j) over the inside zeros of the twisted factor, exact for the infinite
  series and up to the truncation for F; it can be subtracted from φ before the line part is formed.
- (3), the result (blockscan_1500_mt.npz/txt, rs_mt_peak.py, mt_peak_1500.txt; 60 configurations, seed 7510). Check of
  the claim behind the prediction (exact recursion, K = 1500): for each of the four twists c^σ(N) = −σ(N) log N at
  every non-prime-power N in (K, 2K], to 7·10⁻¹⁴. Peak top d ∈ [−7.00, −6.75], ΔPE against mult (bootstrap se):
  mt:2:2:π −0.822 ± 0.008 (series +5.95), mt:3:2:π −0.398 ± 0.007 (+0.101), mt:5:2:π −0.081 ± 0.005 (+0.008),
  mt:7:2:π −0.027 ± 0.004 (+0.009); ΔD there −0.161, −0.001, +0.008, +0.005, so the change is in O. Verdicts as
  written: p = 5 and p = 7 both "lowered beyond the series", sign "wrong". In the hole the series holds for the
  zero-free and nearly zero-free twists: d = −9.3 p = 5 +0.0233 against +0.0231, p = 7 +0.0095 / +0.0118, p = 3 +0.086 /
  +0.110; d = −8.1 +0.0089 / +0.0106, +0.0043 / +0.0052, +0.071 / +0.066; p = 2 is off by six to nine times there
  (+0.19 / +1.15, +0.29 / +2.49). Reading: the zeros in the disc (J) are what breaks the series where the class
  difference sits on the prime powers below K, and p ≥ 5 is clean there; but the lowering of the peak is common to all
  four twists, including the two with J = 0 (B11), and is absent from the k = 0 series for every multiplicative twist
  (c² changes only at prime powers on (K, 2K]). So the lowering is not J and not a k = 0 effect. Its size falls like
  p^{−3.1} from p = 3 to 5 and p^{−3.3} from 5 to 7 (p^{−1.8} from 2 to 3). Candidate: the k = 1 term at the peak sees
  the ratios n/m ≈ e^{θ′ − 0.45} ≈ 0.63K, the same term that gives the blocks' first harmonics; the PE split will
  show which part carries it. In the chain stretch all four stay below the subtorus (d = 1.55: −0.102, −0.049, −0.022,
  −0.009, ± 0.003–0.004). The series values printed for d > −0.1 in this file are cut off by N = 2·10⁶ and mean
  nothing.
- Consequence for the user's (2): for multiplicative twists the zeros right of the line are J's zeros (the p = 2 power
  coefficients grow like 1.77^k, from z₀ = −0.565; p = 3, 5, 7 follow the series below K), so J is the series' failure;
  the peak's lowering is something else. In the PE split, J's phase part (the Blaschke factor of the inside zeros)
  is to be subtracted for p = 2, 3, and the lowering looked for in the line part beyond the series and in the
  sawtooth part, for all p.
- User's reply: measure S(13) at K = 10⁶ first, rule before the run (within 2σ of −0.006 unchanged; above −0.006 by 3σ
  and within 2σ of 0 tends to 0; stop on the error), with B(13) on the same configurations; and two notes: the whole
  window's sd a configuration is about 0.021 (so about 12 configurations), and the peak's lowering goes like p^{−3.2}
  while the deficits at d = 1.55 look like p^{−2}, so measure the p exponent at both places in the PE split.
- S(13) at K = 10⁶, rule (written before the run; the user's draft with three changes). Run: rs_bigk_s13.py, classes
  mult, eq:13, T_π, eq:13 + T_π as rs_bigk_u.py, 20 blocks of 5000 pieces a configuration (10% of the window, random
  places, the same for the four classes), four-probe average, completed sets; batches of 8 configurations, seeds 95–98,
  stop when se(S) ≤ 0.001 or 32 configurations (rs_s13_stop.py, error only). Reference S₅ = S(13) at K = 10⁵ =
  −0.0061 ± 0.0009 (u_1e5); σ = √(se₆² + se₅²). Unchanged: |S₆ − S₅| < 2σ. Tends to 0: S₆ − S₅ > 3σ and |S₆| < 2 se₆.
  Positive: S₆ > 3 se₆ (the step-2 term has the wrong sign at K = 10⁶: L2 needs S ≤ o(1) n₀). Otherwise intermediate:
  S₆ and the change per decade reported. Changes and why: (i) the reference has an error as large as the one aimed at
  K = 10⁶, so the comparison uses the difference with both errors, not a fixed −0.006; (ii) a positive S, the case
  that would break L2, gets its own branch; (iii) the verdict is repeated with S₅ from u_1e5 and run C together (80
  configurations) once run C is done, both reported. Also reported: B(13) at 10⁶, κ = −S/B with its bootstrap
  interval, B's growth per decade, and the spread between blocks within configurations as a check of the sampling.
  Power: with se₆ ≈ se₅ ≈ 0.001 the two readings, −0.006 and 0, differ by about 4.5σ. Cost about 360 s CPU a
  configuration. While it runs, the K = 10⁵ block scan is suspended (threads at about half), resumed after.
- S(13) at K = 10⁶ started 18:20 (s13_driver.py: the K = 10⁵ block scan suspended for the run; it also suspended the
  three bash wrappers whose command lines name that file, harmless, all resumed at the end). Run C still waits for the
  equivalence processes.
- The whole window's sd (user's (1)): 4 configurations give se 0.0104, so s ≈ 0.021 a configuration and about 12
  configurations for 0.006 if that holds; but s from 3 degrees of freedom has a 95% range for σ of about 0.57s … 3.7s
  (0.012 … 0.078), so the count can be anything from a few to past the cap of 16, where the rule stops anyway.
- p exponents (user's (2); rs_mt_exponent.py, mt_exponent_1500.txt; K = 1500, the 60 configurations of
  blockscan_1500_mt.npz; Δ = −A p^{−a} by weighted least squares over p = 3, 5, 7, bootstrap over configurations, the
  same resamples at every place so the differences are paired; p = 2 left out of the fits). PE: peak top a = 3.13 (95%
  2.95 … 3.34), d = 1.55 1.80 (1.42 … 2.36), chain stretch [1.54, 3.54] 2.15 (1.69 … 2.90); peak minus d = 1.55 +1.34
  (+0.72 … +1.77). O: peak top 2.94 (2.80 … 3.10), d = 1.55 0.82 (0.16 … 1.62), stretch 1.16 (0.36 … 3.23); peak minus
  d = 1.55 +2.13 (+1.29 … +2.78). D: d = 1.55 2.77 (2.44 … 3.19), stretch 2.69; at the peak D hardly moves for p ≥ 3
  (−0.001, +0.008, +0.005). So the exponents differ between the two places, and more so per part than in PE: at
  d = 1.55 PE's p^{−1.8} is a steep D part (p^{−2.8}) plus a shallow O part (p^{−0.8}, as the earlier p^{−1.2 ± 0.5} for
  O at the chain probes), while at the peak the change is all O, p^{−2.9}. The lowering of the peak and the
  chain-stretch deficit are then probably different mechanisms, and what explains the peak need not reach the chain
  stretch. The PE split will measure the exponent per part (line, sawtooth, complex zeros) at the peak top and at
  d = 1.55. A shallow O exponent in the stretch means the per-prime O deficits are not summable over p (Σ p^{−0.8});
  they are deficits, so harmless for an upper bound, but the interaction between primes has to be controlled
  separately, as noted in §32.16.
- S(13) at K = 10⁶, the verdict by the rule above (s13_1e6_95.npz/txt, s13_1e6_stop.txt): one batch of 8 reached
  se 0.00086 ≤ 0.001. S₆ = −0.0041 ± 0.0009 (sd 0.0024), S₅ = −0.0061 ± 0.0009, S₆ − S₅ = +0.0019 ± 0.0013 (+1.5σ):
  unchanged; S₆ is 4.8 se below 0. B(13) = +0.0195 ± 0.0008 (×1.32 from 10⁵, against ×1.76 from 10⁴ to 10⁵), κ = 0.21
  (95% 0.14 … 0.28), corr(S, B) −0.76; the spread between the 20 sampled blocks, scaled to a window, 0.0025 against
  the configuration sd 0.0024 (sampling noise dominates, as planned). L2's margin does not vanish at K = 10⁶. To be
  repeated with run C's S(13) as the reference.
- K = 10⁶ sampled block run, by the rule of §32.31 (rs_blockscan_fit.py, part (1) skipped when the grid does not reach
  the fit window; blockscan_fit_3K.txt): max-t over the blocks in the stretch [1.54, 16.54] M = +20.94 at blk:600,
  d = 8.20, null 99% point 3.83: exceeds; mt:2:2:π −0.17 (3.50) and placebo +2.05 (3.50) below; all three K together
  20.94 against 3.96. So T7 per probe fails at K = 10⁶ as written. The excess: blk:600 +0.0213 ± 0.0010 at d = 8.25
  (30 of 30 configurations positive; a hump from d ≈ 7.7 to 9.7 after a dip of −0.03 at 6.5–7.3), blk:300 +0.0177 ±
  0.0013 at d = 10.40 (30/30); blk:3000, 30000, 480000 not above (max z −1.9, −0.8, +1.9); O(mult) on the stretch
  0.027. It is the difference of two larger drops (blk:600: ΔPE −0.061, ΔD −0.082; every block lowers D by 0.06–0.085,
  the real-zero fraction going toward T^K's). Positions: d = 2θ′ − 3 log n₁ gives 10.52 (blk:300) and 8.44 (blk:600),
  and only the blocks with n₁² ≤ K show it. Out of sample, the five K = 10⁵ configurations done so far (whole
  windows): blk:150 (n₁² ≤ K) +0.0205 ± 0.0003 at d = 8.10 against the law's 7.99 (z 60, 5/5), blk:300 (n₁² ≤ K)
  +0.0084 ± 0.0016 at the law's 5.91 (and +0.0042 ± 0.0002 at d = 11.25), blk:600, 1200, 2400 (n₁² > K) negative at
  their law points. The plain reading "a_n a_{n²} changes sign" is ruled out by blk:480000 at K = 10⁶, which flips
  a_{m²} for m ∈ [693, 790], nearly the same pairs (m, m²) as blk:600, and is flat at the law's d (+0.002, z ≤ 1.8); the
  small coefficient a_{n₁}, n₁ ≤ √K, must be the flipped one. Why K ≤ 10⁴ showed nothing: no block of the scans had
  n₁ ≤ √K (√K = 39, 100); in the stretch the law needs n₁ ∈ [e^{(2θ′ − 2θ′ + 11.09)/3}, √K] = [40, √K], empty at
  K = 1500, [40, 100] at 10⁴. Meaning for T7: the strict form (no coset above the subtorus on the chain probes) fails;
  the bounded form (at most the multiplicative family's sup plus O(1) n₀) is not contradicted by +0.02 n₀; what decides
  is whether the excess grows with K, with the block's width, or by adding blocks, and for every d in the stretch's
  upper part (d ≥ θ′/2) some n₁ ∈ [40, √K] puts its excess there.
- PE split (rs_pe_split.py; rs_pe_split_an.py): the first version took φ′ for the line part; on the test
  configuration Δφ/π = 9985 against 12808 real zeros and 4700 complex ones (n₀ = 17508), so φ is far from monotone:
  about 3760 zeros of the Dirichlet polynomial lie right of the critical line in the window (−Δarg f/2π), 43% of its
  ≈ 8750, each taking 2π from the phase. For the real zeros the m = 0 term is |φ′|/π (Kac–Rice for the crossings of
  π/2 + kπ); with |Δφ| summed over the fine steps TV(φ)/π = 12828 against 12808 real zeros. The split's PE equals the
  block scan's on the same configurations to 6·10⁻¹³. First look (9 of 60 configurations, K = 1500): the line part is
  small everywhere (0.04–0.09); at the peak top PE 2.12 = real-zero part 0.39 + complex-zero part 1.73 (|W_cplx|² 1.28,
  cross terms 0.45: the energy weights a complex zero below the axis by e^{2L|Im ρ|}, up to e⁴ at the cutoff); the
  peak's lowering is in the complex part (Δ −0.77, −0.36, −0.057, −0.020 for p = 2, 3, 5, 7, exponent 3.6), the
  chain stretch's deficit in the real part, mostly the harmonics (exponent 2.0–2.3), while there the complex part
  rises for p = 3, 5, 7 (+0.01). Two mechanisms, in different parts. The full 60 configurations are running.
- User's reply: the K = 10⁴ small-block test first, before run C; three additions: (1) an angle test (turn the block
  by π/2 instead of π; a flip keeps a_m² = a_{m²}, a quarter turn breaks it); (2) on the existing K = 10⁶ data, look
  for an excess at d₄ = 2θ′ − 4 ln n₁ (blk:300 4.82, blk:600 2.04), prediction first; (3) if, with run C's reference,
  S(13)'s difference is still positive near 2σ, one more point at K = 10⁷.
- Changes (mine): (1) four angles instead of one, π/4, π/2, 3π/4, π: the square relations a_m a_m = a_{m²} (m in the
  block) break as 1 − cos 2α (0 at π, largest at π/2), the one-factor relations a_m a_k = a_{mk} (k, mk outside) as
  1 − cos α (largest at π), so the angle profile separates the two; −α is the same in law (the ensemble is invariant
  under conjugating every coefficient), so it is not added. (2) d₂, d₃, d₄ all sit on the k = 2 carrier 4θ′
  (L = 4θ′ − j ln n₁, j = 2, 3, 4), so they are offsets on one harmonic rather than successive harmonics; the frequency
  −3 ln n₁ on (f/f*)² comes from a_{n₁} a_{n₁²} (f²) and from a_{n₁²}² ā_{n₁} (f² times (f*)^{−2}), which a flip of a_{n₁}
  turns both and a flip of a_{n₁²} (blk:480000) only the first: one candidate for the asymmetry seen, to be tested,
  not assumed. (3) adopted as a conditional: if S(13) at K = 10⁶ minus the K = 10⁵ value from u_1e5 and run C together
  is positive by more than 1.5σ, S(13) at K = 10⁷ on sampled pieces (same design and three-branch rule, against S₆).
- K = 10⁴ small-block test, rule written before the run: rs_bigk_blockscan.py at t = 628337400 (K = 10⁴), whole window,
  completed sets, 30 configurations, seed 7610; classes mult, mt:2:2:π, blk:50:0.3, blk:70:0.3, blk:90:0.3,
  blk:50:1.0, blkr:50:0.3:0.25, blkr:50:0.3:0.5, blkr:50:0.3:0.75, placebo (blk:50:0.3 is the angle-π member).
  P1, the law: for each of blk:50, 70, 90 (all with n₁² ≤ K), D_b = O(blk) − O(mult) at the grid point nearest
  d₃ = 2θ′ − 3 ln n₁ = 6.68, 5.68, 4.92 exceeds 3 se and its maximum over d₃ ± 0.3 exceeds 3.5 se; the law holds at
  K = 10⁴ if all three pass, fails if none does, mixed otherwise. P2: the max-t rule of §32.31 over this run's blocks
  in the stretch [1.54, 7.33]. Width, reported: blk:50:1.0 ([50, 100]) over its band [2θ′ − 3 ln 100 − 0.3,
  2θ′ − 3 ln 50 + 0.3] = [4.30, 6.98] against blk:50:0.3. Angle, reported: the maximum of D_b over 6.68 ± 0.3 for
  α = π/4, π/2, 3π/4, π, and which of the shapes 1 − cos α and 1 − cos 2α (scaled by least squares) fits it better by
  χ². Cost about 0.9 core-hours.
- d₄ rule, written before reading any value there: at d₄ = 2θ′ − 4 ln n₁ (K = 10⁶ blk:300 4.82, blk:600 2.04; K = 10⁵
  blk:150 2.99; K = 10⁴ new run blk:50 2.77), "present" if D_b at the nearest grid point exceeds 3 se and its maximum
  over d₄ ± 0.3 exceeds 3.5 se; "absent" if that maximum is below 2 se; otherwise unclear. Present at both K = 10⁶
  blocks: the offsets j = 2, 3, 4 on the k = 2 carrier form one family that a bounded T7 has to control together;
  absent: j = 3 is a specific relation.
- d_j read by the rule above (rs_dj_check.py, dj_check.txt; blocks with n₁² ≤ K only). K = 10⁶: blk:300 j = 2 (16.08)
  −0.0143 absent, j = 3 (10.52) +0.0173 present, j = 4 (4.82) −0.0087 (z −9.6) absent; blk:600 j = 2 (14.70) −0.0056
  absent, j = 3 (8.44) +0.0222 present, j = 4 (2.04) −0.0095 (z −7.2) at the point, unclear only because a separate
  positive feature at 1.75 (+0.006, z 4.5) falls inside ±0.3. K = 10⁵ (5 configurations): blk:150 j = 3 present, j = 4
  (2.98) −0.017 absent; blk:300 j = 2 (11.48) +0.0055 (z 5.4; +0.0042, z 20, at 11.25) present, j = 3 (5.91) +0.0084
  present. So the excess is at j = 3 for every block with n₁ ≤ √K tried, not at j = 4: by the user's reading a
  specific relation rather than a whole family on the k = 2 carrier. j = 2 is not uniform: present for blk:300 at
  K = 10⁵ (n₁ = 0.95√K), absent (deficits) for both blocks at K = 10⁶ (n₁ = 0.3√K, 0.6√K).
- Started 19:01 (k4_driver.py): the K = 10⁴ small-block test as written above, the PE split suspended meanwhile;
  run C queued after the equivalence processes and this test (runc_queue2.py).
- User's reply: the width test right after the K = 10⁴ verdict, before run C; (1) separate count from log-width ε (same
  K, same ε, different n₁; both laws' predictions first); (2) report the largest block [40, √K] at several d against
  single blocks about one resolution wide; (3) the flip is the worst angle, so the bounded form needs ±1 twists only,
  and the two-source guess can be tested on the n₁² segment by angles; (4) list blk:300's j = 2 excess at K = 10⁵ as a
  strict-T7 violation and put j = 2 into the width test.
- Checks (mine). (1) The fixed-K pair blk:50:0.3 → blk:50:1.0 changed ε together with the count (3.3 and 3.2 times),
  so it does not separate them; only the cross-K pairs at ε = 0.3 hold ε fixed, and they say count does not matter
  (11 times the count, the same excess): no contradiction. What can contribute are the members with n² ≤ K: blk:90 at
  K = 10⁴ has 11 of 28 such members, blk:300 at K = 10⁵ 17 of 91, which may be why both are smaller. (3) The two-source
  guess is already refuted: the (n, n²) part of the frequency −3 ln n on (f/f*)² is X = 2 a_n a_{n²} − 2 a_{n²}² ā_n,
  zero in mult (a_{n²} = a_n²); turning the small block by α gives X = 4i a_n³ sin α, so a change through X goes like
  sin² α, zero at the flip and largest at π/2, against the measured 1 − cos α; turning the squares by β gives X ∝
  1 − e^{iβ}, largest at the flip, against blk:480000's null at K = 10⁶. The squares segment is still run, at two
  angles only, as a description. "The flip is worst" stands for uniform turns of one block; that the ±1 twists are the
  worst among all phase patterns is not shown, and the T7 note says so. (4) j = 2 is inside the stretch only for
  d₂ = 2θ′ − 2 ln n₁ − 0.14 ≤ 2θ′ − 11.09, i.e. n₁ ≥ 239, so for the small blocks of K = 10⁴ and 10⁵ it is off the
  grid; its width dependence needs n₁ = 240 blocks at K = 10⁶. blk:300's j = 2 value at K = 10⁵ rests on 5
  configurations (the se itself is poor) and the block straddles √K: listed as a candidate, to be confirmed by the
  scan's 30 configurations and the max-t rule.
- Width test, rule written before the run (three parts, one after the other, after the K = 10⁴ small-block test and
  before run C; completed sets; blocks blk:n₁:ε = n₁ ≤ n ≤ n₁(1 + ε) flipped, N_eff = members with n² ≤ K).
  Part A, K = 10⁴, whole window, 30 configurations, seed 7620: mult, mt:2:2:π, blk:40:0.1 (N_eff 5), blk:40:0.3 (13),
  blk:60:0.3 (19), blk:40:1.0 (41), blk:40:1.5 ([40, 100], 61, the largest with every n² ≤ K), blk:2500:0.69 and
  blkr:2500:0.69:0.5 (the squares of [50, 65], flipped and turned by π/2), placebo.
  Part B, K = 10⁵, 4 sampled blocks of 5000 pieces (20%), 30 configurations, seed 7720: mult, blk:40:0.3 (13),
  blk:80:0.3 (25), blk:160:0.3 (49), blk:40:1.0 (41), blk:40:3.0 (121), blk:40:6.9 ([40, 316], 277), placebo.
  Part C, K = 10⁶, 4 sampled blocks of 5000 pieces, d from 1.0, 30 configurations, seed 7820: mult, blk:240:0.3,
  blk:240:1.0, blk:240:3.17 ([240, 1000]), placebo.
  E(block) = the maximum of D_b over the block's j = 3 band [2θ′ − 3 ln(n₁(1 + ε)), 2θ′ − 3 ln n₁] widened by 0.3 on
  both sides, with its bootstrap se (the maximum taken inside every resample).
  S2, count against ε at ε = 0.3: count law E ∝ √N_eff predicts E(80)/E(40) = 1.39 and E(160)/E(40) = 1.94 (part B),
  E(60)/E(40) = 1.21 (part A); ε law predicts 1. Verdict on R = E(160)/E(40) (part B): count law if within 2σ of 1.94
  and more than 3σ above 1; ε law if within 2σ of 1 and more than 3σ below 1.94; else unclear (R reported).
  S3, width at n₁ = 40: count law predicts E ∝ √N_eff: part A ε = 0.1, 0.3, 1.0, 1.5 → 1 : 1.61 : 2.86 : 3.49, part B
  ε = 0.3, 1.0, 3.0, 6.9 → 1 : 1.78 : 3.05 : 4.62; saturation predicts E(ε) for ε ≥ 1 within 30% of E(0.3). Verdict for
  each part: saturation if E(largest)/E(0.3) < 1.3 + 2σ and below the count law's ratio by more than 3σ; count law if
  within 2σ of its ratio and above 1.3 by more than 3σ; else unclear.
  S4, resolution: the full width at half maximum in d of blk:40:0.1's excess (part A; its j = 3 band is only 0.29
  wide).
  S5, the largest block at several d (part B): blk:40:6.9's D_b at d = 2θ′ − 3 ln n for n = 46, 91, 182 (the centres of
  blk:40, 80, 160 at ε = 0.3) against those blocks' E: "saturated" if within 30% each.
  S6, j = 2 (part C): for blk:240 at ε = 0.3, 1.0, 3.17, the maximum of D_b over the j = 2 band [2θ′ − 2 ln(n₁(1 + ε))
  − 0.14, 2θ′ − 2 ln n₁ − 0.14] ± 0.3 (clipped to the stretch) and E over the j = 3 band; reported with the same
  count-or-saturation reading.
  S7, squares (part A): D_b of blk:2500:0.69 and blkr:2500:0.69:0.5 over the roots' j = 3 band [2θ′ − 3 ln 65,
  2θ′ − 3 ln 50] ± 0.3, reported.
  And the max-t rule of §32.31 for each part. Cost about 0.9 (A), 1.6 (B) and 1.3 (C) core-hours.
- Whole window at K = 10⁶, the verdict (ocsum_1e6_win_60/61/62.txt, ocsum_1e6_win_stop.txt, rs_ctail_fit.py,
  ctail_fit_win.txt): three batches, 12 configurations, se 0.0046 ≤ 0.006, stop. c_O = +0.0714 ± 0.0046 (sd 0.016 a
  configuration, like the short stretches; the 0.021 from the first four was high, within its wide range): against
  flat +13.6 se, against slope 1 without intercept (0.060) +2.5 se, so by the rule "unclear, report the slope" — the
  boundary the user pointed at (with the fitted intercept the slope-1 value is 0.0635, within 2 se). The line over
  the four lengths at K = 10⁶: O a = +0.0035 ± 0.0026, b = 1.11 ± 0.09 times the prediction's 6·10⁻⁸ a piece (χ² 1.8,
  2 dof; with the K = 10⁷ points 1.12 ± 0.09); PE 3.51 ± 0.24, D 2.32 ± 0.11. So O's tail C-sum grows with the
  stretch up to the whole window at the slope Round 68 predicted (1.2σ from 1, 12σ from 0), and condition (A) of
  Lemma 2.0 for O reaches its threshold (1.37–1.8 in PE's units) at K = 1.9–3.0·10⁷ over b ± 1σ (central 2.1–2.7·10⁷).
  The 3·10⁵-piece point, 24 configurations so far, +0.0208 ± 0.0034; its third batch runs (rule unchanged).
  Consequence (Round 68, route map row 26): Lemma 2.3 as stated fails for O near K ≈ 2–3·10⁷; the way out written
  there, projecting out the atoms, costs the coset supremum, whose strict form (T7) failed at K = 10⁶ above.
- K = 10⁴ small-block test, the verdict (blockscan_1e4_small.npz/txt, 30 configurations, seed 7610; rs_k4_small.py,
  rs_blockscan_fit.py, rs_dj_check.py). P1: blk:50:0.3 at d₃ = 6.68 +0.0142 ± 0.0017 (z 8.5, largest z 8.7 at 6.80);
  blk:70:0.3 at 5.68 +0.0120 ± 0.0018 (z 6.5; 7.3 at 5.45); blk:90:0.3 at 4.92 +0.0103 ± 0.0015 (z 6.7; 8.5 at 4.70):
  all three pass, the j = 3 law holds at K = 10⁴. P2 (max-t of §32.31): M = 22.8 at blk:50:1.0, d = 6.60, against the
  99% point 3.72; calibrations mt:2:2:π −2.2 (3.12) and placebo +1.2 (3.08) below, so strict T7 fails at K = 10⁴ as at
  10⁵ and 10⁶. d₄ (prediction written first: absent, as at K = 10⁶): blk:50:0.3 at d₄ = 2.77 −0.0228 ± 0.0018, absent.
  Width (reported): blk:50:1.0 +0.0312 ± 0.0014 at 6.45 against blk:50:0.3 +0.0142 ± 0.0016 at 6.75, ratio 2.19 (2.41
  at 26 configurations). Angle (reported): π/4 +0.0005 ± 0.0014, π/2 +0.0048 ± 0.0015, 3π/4 +0.0111 ± 0.0016, π
  +0.0142 ± 0.0016; 1 − cos α χ² 2.9 (3 dof), 1 − cos 2α χ² 108.5: the flip is the worst turn.
- Profiles of the same run (read after the verdict, not pre-registered; rs_k4_profiles.py): the j = 3 excesses of the
  ε = 0.3 blocks are 1.10, 1.05, 0.65 wide at half maximum (blk:50, 70, 90) and centred at 6.85, 5.68, 4.83, that is at
  d₃(n₁) = 6.68, 5.68, 4.92 or above, not at the centres of the blocks' own j = 3 bands (members up to √K: [5.90, 6.68],
  [4.89, 5.68], [4.61, 4.92]). blk:50:1.0 has a second and larger excess at the low end of the stretch: +0.0426 ±
  0.0020 at d = 1.55 (z 21), +0.0455 at 1.40 below the stretch, crossing 0 near d = 2.0; there blk:50:0.3, blk:70:0.3
  and blk:90:0.3 are −0.015, −0.025, −0.042. No member of [50, 100] has its j = 3 point there (band [4.61, 6.68]);
  d ≈ 1.5 is 2θ′ − log N with N ≈ 2.2·10⁷, the size of fourfold products of members (n²m², n³m). Additivity would
  need the 13 members 66–69 and 92–100 to add +0.083 there between them, twice the wide block's own excess, while
  blk:90:0.3, which contains 92–100, is −0.042 (it also holds 101–117, so this is unlikely, not excluded); the
  interaction run's C = [66, 100] splits W exactly. (max-t picked d = 6.60 by z; the
  largest value of the wide block's excess in the stretch is the one at 1.55.)
- User's point (1) (blk:50, 70, 90 at ε = 0.3 hold 16, 22, 28 members and their excesses fall, so the count is not the
  variable; the wide block's 2.41 comes from pairs of members, all ≤ √K, whose products stay ≤ K), checked on the 30
  configurations (rs_count_law_boot.py: paired bootstrap over configurations, the prediction's own error included):
  the three excesses 0.0142, 0.0120, 0.0103 fit a constant (GLS mean 0.0121, χ² 2.6, 2 dof); the fall from 50 to 90 is
  0.0039 ± 0.0024 (1.6σ), so "constant at fixed ε" is what the data say, not "falling". Of blk:90's 28 members 17 lie
  above √K = 100. The count law fitted to the wide pair (2.19 ± 0.25 = (51/16)^γ, γ = 0.68 ± 0.10) misses blk:70 by
  −0.0056 ± 0.0022 (−2.5σ) and blk:90 counted with 28 members by −0.0104 ± 0.0024 (−4.3σ); with its 11 members up to
  √K by −0.0007 ± 0.0024. So counting all members is out, counting the members up to √K is 2.5σ low at blk:70
  (disfavoured, not excluded), and the user's reading, that the number is not the variable, is the favoured one. (A
  first pass with the measured errors alone gave −3.1σ and −6.8σ, too strong.) The ratio 2.19 alone does not separate
  the readings (a log-width law gives 2.64 for an integrated excess, 1.8σ above); the shape does: the wide block's excess at 6.45 is 2.2 times the
  narrow one's at nearly the same d, while the members it adds have their j = 3 points at 4.61–5.85, a half-width or
  more away, and its low-d excess has no counterpart in any part. On the mechanism: at the flip a relation
  a_{nm} = a_n a_m with n and m both turned is unchanged ((−1)² = 1); a narrow block breaks the pairs it shares with the
  rest of [50, 100] and the wide block keeps them, so super-additivity at the flip would mean that those pairs lower O
  when broken. The user's direct test measures this; rule below.
- Equivalence test of the new program at K = 10⁴ (rs_bigk_test.py, two parts, bigk_test_10000_p0/p1.txt; 22 cases,
  those of §32.19 with the near-double pairs at s = 2·10⁻³, 5·10⁻⁴, 10⁻⁴): the two models differ at no adjudicated
  place; the production path is wrong at 23 places, the new one at 4 (random T^K 1 and 2, the paired E₁₃ point twice).
  At all 4 the argument principle counts 3 zeros in [x − 0.01, x + 0.01] × (−Y, Y) and both paths return 1: a close
  triple both miss, in each of those cases the production path errs at as many places. In production runs the
  completion of §32.32 searches every box whose count exceeds the found set. Largest relative energy difference
  2.8·10⁻⁴; global count skipped (RS_NOWIND); time 398 s old, 69 s new.
- O's C_tail at 3·10⁵ pieces, the verdict at the stop (rs_ctail_stop.py: 36 configurations, se 0.0029 ≤ 0.003):
  c_O = +0.0206 ± 0.0029; against flat (0.0085) +4.2 se, against slope 1 (0.018) +0.9 se: follows the prediction. Four
  lengths at K = 10⁶ (rs_ctail_fit.py): O a = +0.0031 ± 0.0025, b = 1.11 ± 0.09 (χ² 2.2, 2 dof), with the K = 10⁷
  points b = 1.11 ± 0.09; failure K for c* = 1.37 … 1.8 still 1.9–3.0·10⁷ (central 2.1–2.7·10⁷).
- Interaction test at K = 10⁴ (user's suggestion; rule written before the run, rs_inter_an.py): one run, 30
  configurations, seed 7630, RS_DMIN = 1.0, every class paired with mult in each configuration (classes rng:a-b+c-d:x
  added to rs_bigk_blockscan.py; rng:50-65:1 equals blk:50:0.3 bit for bit). Sets A = [50, 65], B = [80, 100] (the
  user's), C = [66, 100] so that W = A ∪ C = [50, 100] is the wide block, and B′ = [210, 260], above √K with a
  log-width like B's (log 1.24 against log 1.25) and A·B′ ≥ 10,500 > K, so no product of a member of A and one of B′ is
  a coefficient; all turned by π, and A, B, A ∪ B also by π/2. E_S = O(S) − O(mult), I_{X,Y} = E_{X∪Y} − E_X − E_Y per
  configuration. Points: d = 6.40 (the user's, the top of the wide block's j = 3 excess) and d = 1.55 (the wide block's
  largest excess in the stretch), both from seed 7610.
  Q1 (verdict) I_{A,B}: super-additive if I > 3 se, sub-additive if I < −3 se, additive if |I| < 2 se and |I| + 2 se <
  0.005 (a third of a narrow block's excess), else unclear. Q2 (reported, same thresholds) I_{A,C}: the part of the
  wide block that is not the sum of its halves. Q3 (verdict, the product-≤-K mechanism), judged only if B′ moves O
  about as much as B (|mean of E_{B′} over the stretch| ≥ ½ |mean of E_B|), else "control not comparable":
  product-specific if Q1 is super-additive, |I_{A,B′}| < 2 se and I_{A,B} − I_{A,B′} > 3 se; generic if I_{A,B′} > 3 se
  and |I_{A,B} − I_{A,B′}| < 2 se; else unclear. Q4 (reported) R = I_{A,B}(π/2)/I_{A,B}(π): to lowest order in each set,
  couplings through products a_n a_m (n ∈ A, m ∈ B) give R = 0 (their part of I is 2w cos α (1 − cos α)), couplings
  through a_n ā_m give R = ½. Also a two-sided max-t over the stretch for I_{A,B}, I_{A,C}, I_{A,B′} against the centred
  bootstrap null (99% point), and the curves. What follows: product-specific → the bounded form has to count the pairs
  of twisted members with nm ≤ K (user's proposal); generic → the coupling is O's nonlinearity and the worst case is
  the largest block (part A's blk:40:1.5, part B's blk:40:6.9); additive at both d → the wide block grows locally and
  its low-d excess needs another source. Cost about 0.4 core-hours; runs beside part A.
- Interaction test at K = 10⁴, the verdict (blockscan_1e4_inter.npz/txt, 30 configurations, seed 7630; rs_inter_an.py).
  The wide block replicates: E_W +0.0441 at d = 1.55 (seed 7610: +0.0426), +0.0301 at 6.40. Q1: I(A,B) = +0.0103 ±
  0.0022 at 6.40 (z 4.7) and +0.0591 ± 0.0025 at 1.55 (z 23.6): super-additive at both points. Q2: I(A,C) = +0.0168 ±
  0.0027 at 6.40 and +0.0806 ± 0.0022 at 1.55; at 1.55 the halves sum to −0.036 and the whole is +0.044, so the wide
  block's low-d excess is all interaction, at 6.40 about half of E_W is. Q3 (B′ comparable: mean over the stretch
  −0.0109 against −0.0170): product-specific at 1.55 (I(A,B′) = +0.0014 ± 0.0023, difference +0.0577 ± 0.0021),
  unclear at 6.40 (I(A,B′) = −0.0143 ± 0.0025). Q4: R = 0.33 (68%: 0.30–0.36) at 1.55 and 0.71 (0.50–0.95) at 6.40,
  neither 0 nor ½: higher harmonics matter, the lowest-order reading does not apply and the angle does not single out
  the products. Two-sided max-t over the stretch (99% points 4.11, 4.05, 3.94): I(A,B) 23.6 at 1.55, I(A,C) 36.4 at
  1.55, I(A,B′) 19.5 at d = 4.65 (+0.038).
- Reading (after the verdict, not pre-registered): A and B′ interact about as strongly as A and B, at other d. Every
  hump of the interaction curves sits where the mixed products of members of the two sets sit, d = 2θ′ − log(n^a m^b)
  with n in one set, m in the other, a + b = 3 or 4. For A, B′ the bands A²B′ [4.51, 5.25] and AB′² [3.13, 3.82] carry
  the hump +0.02 … +0.038 over 3.25–5.5, A³B′ [0.34, 1.34] the rise to +0.047 at d = 1.0; for A, B the bands A²B
  [5.47, 6.22] and AB² [5.04, 5.75] carry +0.013 … +0.015 at 5.5–6.0, and A³B, A²B², AB³ [0.43, 2.30] carry +0.05 …
  +0.07 at 1.0–1.75. At 1.55 A and B′ have no mixed product (their fourfold ones lie below 1.34), which is why the
  control is flat there. So what couples two sets is where their mixed threefold and fourfold products fall, not
  whether nm ≤ K: the formal Q3 verdict at 1.55 stands, the reading "count the pairs with nm ≤ K" does not. Negative
  interactions sit on the sets' own j = 3 bands (A, B′: −0.016 at 6.5–6.75 on A's band, −0.019 at 2.0–2.25 on B′'s
  [1.74, 2.38]).
- Consequence for T7′ (route_map.md §6): the excess of a union is not the sum of its blocks'; at each probe it collects
  the mixed products of twisted members of size about K² e^{−d}, so the worst case is a count of multiplicative
  representations inside the twisted set (a multiplicative-energy kind of quantity), and T7′ needs that bounded
  uniformly in K. The width test's largest blocks (blk:40:1.5 at 10⁴, blk:40:6.9 at 10⁵, blk:240:3.17 at 10⁶) measure
  the contiguous worst case; sets built to have many mixed products at one d would be the next worst-case candidates.
- PE split at K = 1500, all 60 configurations (pe_split_1500_mt.npz/txt, rs_pe_split_an.py; the z² flips of p = 2, 3,
  5, 7). Peak top (d = −7.00 … −6.75): ΔPE −0.822, −0.398, −0.081, −0.027 (± 0.004 … 0.008), p^−3.13 (95% 2.97 … 3.31),
  carried by the complex-zero part (Δcplx −0.803, −0.367, −0.070, −0.023, 85–98% of ΔPE, p^−3.25, 3.02 … 3.50); the
  real-zero part −0.019, −0.031, −0.011, −0.004 (p^−2.2). Chain stretch (1.55 … 3.50): ΔPE −0.090, −0.044, −0.015,
  −0.007, p^−2.15 (1.68 … 2.77), carried by the real zeros' harmonics (−0.025, −0.029, −0.011, −0.006, p^−1.91; the line
  part small, p^−2.2); the complex part only at p = 2 (−0.057) and p = 3 (−0.009), nothing at p ≥ 5, where the local
  factor has no zero in the disc (B11). So the two exponents are two mechanisms in two parts, as the first 9
  configurations showed; together with the p = 5, 7 test (peak lowered without any J) the peak lowering is not J.
- Run C runs locally from 20:29 (runC_local.py in the scratchpad: two rs_bigk_u.py processes, RS_QS = 13,19,29, seeds
  92 and 93, 32 configurations each, as pre-registered; runC_1e5_a/b.npz/txt; memory guard as before). The friend's
  compute server (112 cores) could not run it: no numpy/numba, no pip, no network, and its gateway refuses scripts that
  load native libraries, which the friend does not allow; lease 20:22–20:27, nothing computed. rs_bigk_u.py gained
  RS_C0 (first configuration; unset, the loop is the original one) for splitting a run into parallel chunks.
- The user's predictor (pasted note after the interaction test): for a turned set S, count at each probe the products of
  a + b = 3, 4 members of S (with repetition) near K²e^{−d}, weighted by (∏n)^{−1/2} and the probe's width; if one set of
  constants explains every measured excess, T7′'s worst case becomes the largest value of this weighted count over
  subsets of [1, K], and then (2) search candidate sets on it and measure one or two. Points corrected:
  (i) the weight (∏n)^{−1/2} = N^{−1/2} is the same for every factorisation of one N, so it ranks no representation
  against another; it is an envelope in d (e^{−x/2}, x = 2θ′ − d), a factor of about 18 across the stretch.
  (ii) At the probes' resolution (about 0.5 in d; log n is spaced 0.01 near n = 100) a count of representations is a
  volume in log-space, not a divisor function; divisor-type bounds enter only if exact multiplicative relations matter
  beyond the log-density, which would itself need a test (sets of equal log-density with and without multiplicative
  structure).
  (iii) The literal count, each product of turned members contributing by its own sign change, is excluded by two
  existing facts (rs_pair_parity_check.py): the j = 3 bump of blk:50:0.3 would go like 1 − cos 3α, which is
  ruled out (χ² 66.5, 3 dof; 1 − cos α 3.3, (1 − cos α)² 0.4); and in such a model the products A²B′ and AB′², even in
  one of the two sets, give exactly no interaction (g(−1) − g(+1) − g(−1) = 0), while I(A,B′) is +0.038 where they sit.
  Correction to the reading above ("what couples two sets is where their mixed products fall"): the positions match,
  but the mechanism is at least second order in the members, not a sign count of products.
- First fits on existing data (exploratory; rs_pair_model.py, rs_pair_model2.py, rs_pair_model3.py): a pair model over
  the cross pairs (n ∈ X, m ∈ Y) with terms at a log n + b log m for (a, b) = (2,1), (3,1), (2,2) and at the members'
  own 3 log n, a flat term, kernels Gaussian, Mexican hat or difference of Gaussians (width 0.25–0.7), pair weights 1,
  (nm)^{−1/2}, (nm)^{−1}, and an envelope e^{g x} (g from −1 to 1, including the user's −1/2). Fitted on I(A,B) and
  I(A,B′) and used to predict I(A,C): the best prediction misses by up to 0.02 (6.3–6.8 and 7.0–7.3; 1.8–2.5 too high
  by 0.01–0.02), and all three fitted together leave χ² 1069, 1204, 1649 on 116 correlated points each, residuals of
  3–4 se; g = −1/2 makes the prediction worse (χ² 3884 against 1854). The large low-d interaction (A, C at 1.55:
  predicted +0.069 … +0.088, measured +0.081) and the A, B′ hump come out; their shapes do not. So no one set of
  constants explains the existing excesses in this form, and the predictor cannot be fixed from three interaction
  curves; it needs a measured pair kernel.
- Pair-kernel map (user agreed to measure the pair kernel; their three additions, with changes; rule written before the
  runs, analysis rs_kernel_map_an.py). Blocks with boundaries round(20·1.3^i): B1 [20, 25], B2 [26, 33], B3 [34, 43],
  B4 [44, 56], B5 [57, 73], B6 [74, 96], B7 [97, 125], disjoint and contiguous, log-widths 0.258–0.271; B7 straddles
  √K at K = 10⁴. Run M (K = 10⁴, 30 configurations, seed 7640, RS_DMIN = 1.0, whole window): the 7 single blocks, all 21
  pairwise unions, the union of all seven (= [20, 125], user's (1)), and four triples (B3∪B4∪B5, B4∪B5∪B6, B2∪B4∪B6,
  B1∪B4∪B7), each turned by π, with mult, mt:2:2:π and placebo. Run M5 (K = 10⁵, 30 configurations, seed 7740,
  RS_DMIN = 1.0, sampled 2 × 5000 pieces as width part B, whose se is 0.0016 a class): singles B3, B4, B5, B6 and the
  unions B4∪B5, B5∪B6, B4∪B6, B3∪B6 (user's (3); chosen so that both bands stay in the stretch at both K).
  Bands of a pair (i < j): threefold x ∈ [2 log lo_i + log lo_j, log hi_i + 2 log hi_j], fourfold x ∈ [3 log lo_i +
  log lo_j, log hi_i + 3 log hi_j], x = 2θ′ − d, each widened by 0.2 on both sides and clipped to the grid; a band is
  used if at least 60% of it lies on the grid. Band mean = mean of I_ij over the band, per configuration.
  T1 (verdict, higher-order terms): for each triple T, D_T = E_T − (E_ab + E_ac + E_bc) + (E_a + E_b + E_c) per
  configuration (8 classes, se about 2.8 times a single class's): "pairs suffice" if the two-sided max-t of D_T over the
  stretch stays below the centred-bootstrap 99% point for all four triples; "higher order" if it exceeds the point for
  at least two triples and |D_T| > 0.25 |E_T| at the exceedance; else unclear. Reported, not judged: the seven-union
  E_U (the contiguous worst case on [20, 125]: maximum over the stretch and its d) and E_U − (Σ_{i<j} E_ij − 5 Σ_i E_i),
  whose se is about 15 times a single class's (29 classes), so it is a weak check; the user's "strongest test" holds
  only against a fitted kernel, which smooths the pairs' noise.
  T2 (verdict, translation invariance; user's (2), changed): moving a pair up one block shifts its threefold band by
  3 log 1.3 = 0.79 and its fourfold band by 4 log 1.3 = 1.05 in d, so the curves do not translate rigidly; the test is
  per band. For each spacing k = j − i with at least three usable pairs among B1–B6 (B7 judged apart), the band means
  of the pairs are compared by a χ² against one common value with the covariance over configurations: "invariant" if
  p > 0.01 for every such k and band; "not invariant" if p < 0.001 for some k and band and the spread of the band means
  exceeds 30% of their mean; else unclear. Reported: band means against k (the decay with spacing): at a fixed probe the
  contributing pairs lie on a line whose length in log grows with log K, so boundedness needs the band means to fall
  with k fast enough; A, B′ (spacing about 5.4 steps) coupled more strongly than A, B (about 1.75), so decay is not
  evident yet.
  T3 (verdict, K; user's (3)): band means of the four M5 pairs against the same pairs in M (same x windows): "stable" if
  every band is within 2σ or within 30% of its K = 10⁴ value; "grows" if for at least two pairs a band is larger at
  K = 10⁵ by more than 3σ and 30%; "shrinks" the same the other way; else unclear.
  Reading fixed in advance: pairs suffice and invariant → the worst case is a translation-invariant quadratic form in
  the log-density of the turned set; its maximum over sets on [n₀, √K] and the growth with log K follow from the band
  means against k, and with T3 "stable" that is the K-extrapolation T7′ needs. Higher order → the worst case is
  searched directly (largest blocks, structured sets). T3 "grows" → T7′'s uniform bound is in doubt; measure more K.
  Cost: M about 36 classes, 70 minutes of one process; M5 11 classes, about 30 minutes.
- Run M moved to the friend's compute server at the user's request (handled by the user's forked session): the local
  run was stopped after configuration 0, kept as blockscan_1e4_kmap_local_ref.npz to check the server's numbers and
  its split by configurations (whole-window runs depend on (seed, c) only; the generator is used only for sampled
  pieces). M5 stays local. The rule above is unchanged.
- Width test, the verdict (blockscan_1e4/1e5/1e6_width.npz/txt, 30 configurations each; rs_width_an.py,
  rs_blockscan_fit.py). Part A (K = 10⁴): E(blk:40:0.1) +0.0081 ± 0.0013, (40:0.3) +0.0208, (60:0.3) +0.0165, (40:1.0)
  +0.0513, (40:1.5) +0.0353 (± 0.0015–0.0017). S2 E(60)/E(40) 0.79 ± 0.09 (reported); S3 0.39 ± 0.07, 2.47 ± 0.19,
  1.70 ± 0.15 → unclear; S4: blk:40:0.1's excess is 0.95 wide at half maximum (its band 0.29), so the kernel is about
  0.9 wide; S7: the squares of [50, 65] give nothing over the roots' j = 3 band (+0.0004 ± 0.0014; turned by π/2
  +0.0011 ± 0.0014), so the two-source guess finds no squares part. Part B (K = 10⁵): E(40:0.3) +0.0259 ± 0.0018,
  (80:0.3) +0.0179, (160:0.3) +0.0177, (40:1.0) +0.0287, (40:3.0) +0.0323, (40:6.9) +0.0310. S2 R = E(160)/E(40) =
  0.68 ± 0.09 → unclear (3.6σ below the ε law's 1, far below the count law's 1.94); S3 1.11, 1.25, 1.20 (± 0.10–0.12)
  → saturation; S5: the largest block at the centres of blk:40, 80, 160 is +0.0010, −0.0042, −0.0287 against their
  +0.026, +0.018, +0.018 → not saturated (it lowers them). Part C (K = 10⁶): E(240:0.3) +0.0199 ± 0.0012, (240:1.0)
  +0.0333, (240:3.17) +0.0386; S6: the j = 2 band is negative for all three (−0.011, −0.026, −0.011); j = 3 ratios
  1.67 ± 0.12, 1.94 ± 0.13 (reported). Max-t 30.7, 48.0, 65.7 against 3.64, 3.79, 3.89; calibrations below.
  Reported, not pre-registered: the largest value over the whole stretch, which for wide blocks lies outside the j = 3
  band, at the mixed-product positions: ε = 1.0 blocks +0.051 (10⁴, d = 7.10), +0.088 (10⁵, d = 6.90), +0.089 (10⁶,
  d = 4.35); the largest blocks up to √K +0.043 (10⁴, d = 1.80), +0.061 (10⁵, [40, 160], d = 5.50), +0.067 (10⁶,
  d = 2.85); narrow blocks 0.02–0.026. The worst measured excess grows from 10⁴ to 10⁵ and is flat from 10⁵ to 10⁶
  (about 0.09 n₀, twice the subtorus' own O excess). Run M5 (K = 10⁵ pairs) is done; it is judged with run M.
- A stronger bridge (user: the simplest form fails at K ≈ 2–3·10⁷ and any wall needs a bridge that holds to the end;
  written out as Lemma 2.0* in step2_lemma.md, to be reviewed). Herbst is run on the whole torus, with no head fixed,
  for Ψ = (Φ̃ − P_ΛΦ̃ + S′)₊: the projection P_Λ on the exact relations removes every coherent part (head-internal,
  mixed and tail atoms), so (A*) only sees the near-atom density of Lemma 2.2; the positive part replaces the sup over
  cosets that route (ii) used only to make Ψ nonnegative; and the volume set is weighted, r_n = r √(n/K), which costs
  only K/2 more entropy but nearly freezes the small numbers. Result: Φ̃(ζ) ≤ 4 sup_{g ∈ E} P_ΛΦ̃(g) + 3 E_μΦ̃ + 6bV.
  Evidence: the atom-free parts of the C-sum (intercepts against the stretch length) are 0.003 ± 0.003 (tail O) and
  about 0 ± 0.1 (head O; the head's 0.39, 1.47, 4.65 at 10⁵, 3·10⁵ pieces and the window are atoms) against the
  allowance 1.37–1.8; at first order the weighted local wall is 1–2·10⁻⁴ and falling from K = 100 to 1600, while the
  global sup (2 |negative part|, 0.035 → 0.126) and the unweighted set (0.008 → 0.029) grow (rs_bridge_wall.py). Open:
  the near-atom density (Shiu-type), the tilts, (C*) for the weighted set, the two means (T^K, subtorus), and the local
  wall beyond first order (weighted twists g_n = ±r √(n/K), cheap at K = 10⁴, 10⁵). If it stands, T7′ (flips of
  small-number blocks, far outside E) is not an input of the bridge.
- Run C, the verdict (64 configurations, seeds 92 and 93, computed on the friend's server; checks against the local
  configuration 0 of each seed 5.3·10⁻⁹ and 6.3·10⁻⁹ relative in OJ, against u_1e5's OJ[1] 3.4·10⁻⁹;
  runC_1e5_summary.npz holds the window totals and second moments per configuration; rs_runC_summary.py, and rs_kappa.py,
  rs_l2models.py on runC_T_a/b.npz). Model comparison: M1 S = −κB χ² 0.33 (2 dof, p = 0.85), M2 S = s₀ χ² 54.45,
  Δχ² = 54.1 → M1 preferred; −S/B = 0.430, 0.438, 0.447 at Q = 13, 19, 29, common κ 0.431 (1σ 0.414–0.447) → κ constant
  in Q; M3 s₀ −0.0003, κ 0.408. S(13) = −0.00615 ± 0.00032 against run B's −0.0067 ± 0.0011: +0.5σ → K-independent from
  10⁴ to 10⁵. P2 on B(13): r_B − r_C = +0.29 (95% −0.04 … +0.62) → unclear, N_eff > 38 (95%); B(19), B(29), S(13)
  unclear too; u_1e5's +1.71 is not reproduced. κ(13) = 0.430 (95% 0.394–0.463); u_1e5's 0.412 is within 0.02.
  S(13) at K = 10⁶ re-judged against u_1e5 and run C together (80 configurations, S₅ = −0.00614 ± 0.00031):
  S₆ − S₅ = +0.00204 ± 0.00095 (+2.14σ) → intermediate (against u_1e5 alone it was "unchanged"). The conditional
  K = 10⁷ run is triggered (more than 1.5σ): rs_bigk_s13.py at t = 628318630717958.6 (2π·10¹⁴ + 10⁸, K = 10⁷), 20 blocks
  of 5000 pieces, batches of 8 (seeds 195–198), the error-only stop of rs_s13_stop.py applied in batch order, judged
  against S₆ = −0.0041 ± 0.0009 by the three-branch rule; on the server, after one K = 10⁶ configuration is checked
  against s13_1e6_95.npz.
- User's review of Lemma 2.0* (derivation checked step by step; the main body holds; three points). (1) The lemma needs
  Φ̃ ≥ 0, so it is for PE. In PE's own terms (fit over 10⁵, 3·10⁵ pieces and the window at K = 10⁶): C_all intercept
  +0.24 ± 0.51 (head +0.24 ± 0.51, tail +0.005 ± 0.006; the head's 4.35, 12.0, 40.8 lie on a line, χ² 0.4) against
  PE's own limit 1.8 (b/(Rα²m) of Rounds 52–60 was set for PE; 1.37 was O's conversion): central 13%, 2σ upper 1.26.
  The earlier "≲ 10%" used O's head and was too optimistic; shorter stretches (10⁴, 3·10⁴ pieces) would pin the
  intercept. (2) The tilt reweights cosets: with Ψ ≈ R + S′, E[e^{λR} | c] ≈ exp(Kλ² v(c)/2), v(c) the per-piece
  variance within the coset, so near λ ≈ 2/b the tilted measure sits, exponentially in K, on the cosets with the
  largest cumulant of R; there the cross terms between modes k and k + μ (μ ∈ Λ, same frequency) survive, and the
  near-atom density of Lemma 2.2 is needed per coset, for abs(Σ_{μ∈Λ} X̂_{k+μ} e^{iμ·c})², not for Σ abs(X̂_k)². The same
  holds for the fixed-head Lemma 2.0 (tail cosets); Lemma 2.4's piece-by-piece argument missed it. An ℓ¹ bound over
  Λ-orbits loses the first-order growth (∝ H²) unless the orbit sums saturate as the subtorus offset does (ratio
  1.21–1.24 up to K = 10⁴). Herbst inside ζ's coset M for R avoids the reweighting (and its entropy is π(K)/K of the
  full one), but that is the M route, stopped by separating ζ from the templates on M (route map rule 3). This is the
  weakest link of 2.0*. Measurable: v(c) and the atom-free C-sum on structured cosets (M, block flips) against T^K.
  (3) 2.0* bounds points of M; the chain needs exactly ζ's window configurations (n^{−it}, the origin in the absorbed
  coordinates, on M). blueprint.md's "NA_B 等价于…对所有配置的能量界" corrected: NA_B needs the bound at ζ's points;
  a bound for all points of M with χ > 0, or for all configurations, is sufficient, not equivalent. B4 and B6 use only
  ζ's windows and zeros (B4: NA_loc for the windows with t_j + l_j ≤ e^L; B6: which probes the chain reaches), no
  configuration outside M.
- Local wall of Lemma 2.0*, rule written before the runs (user agreed; energy, not the count response). New classes
  wtw:r:mode:seed:pw in rs_bigk_blockscan.py: a_n turned by r (n/K)^pw s_n, pw = 0.5 the weighted set of 2.0*, pw = 0 the
  unweighted one (Lemma 2.0's), s_n = +1 (plus), (−1)^n (alt) or random ±1 (rand, with a seed); each class's mean over
  configurations is the coset mean P(g) of M + g. Run W4 (K = 10⁴, whole window, 30 configurations, seed 7650,
  RS_DMIN = 1.0) and W5 (K = 10⁵, sampled 2 × 5000 pieces, 30 configurations, seed 7750): mult, mt:2:2:π, placebo,
  weighted r = 0.25 plus, alt, rand (seeds 11, 12), weighted r = 0.5 rand (seed 11), unweighted r = 0.25 rand (seed 11)
  and plus. E_g(d) = PE(g) − PE(mult) (primary; O reported) over the chain stretch. W1 (verdict per K): one-sided max-t of
  E_g over the weighted classes and the stretch against the centred-bootstrap 99% point: "no increase" if below,
  "increase" if above (where and how large reported). W2 (reported): the largest E_g of each class over the stretch, in
  n₀ units and relative to PE(mult), weighted against unweighted (first order: weighted ≈ 10⁻⁴, unweighted about the
  first-order negative share). W3 (verdict, K): the largest weighted E_g at K = 10⁵ against 10⁴: "not growing" if within
  2σ or smaller, "growing" if larger by more than 3σ and 30%, else unclear. Reading: W1 "no increase" at both K and W3
  not growing → the local wall holds as far as measured; otherwise 2.0* carries the measured wall. Cost about 30
  minutes for each run, both local, beside the K = 10⁵ block scan.
- Pair-kernel map, the verdict (run M on the server: 30 configurations, sha256 337b06bf…, configuration 0 equal to
  the local reference to 1.5·10⁻¹⁰; M5 local; rs_kernel_map_an.py). T1: every triple has a large negative higher-order
  term, D_T = −0.039 (B3B4B5, d = 2.00), −0.039 (B4B5B6, 2.50), −0.061 (B2B4B6, 1.85), −0.043 (B1B4B7, 1.55), max |t|
  15.6–31.3 against 99% points near 4, each larger than a quarter of E_T → "higher order": pairs do not suffice. The
  seven-union [20, 125] reaches only +0.0082 ± 0.0021 over the stretch (d = 2.90); the pairwise sum is 0.37 ± 0.02
  higher there. T2: unclear (fourfold band means 0.032–0.046 with spreads of 10–21% of the mean across positions, p down
  to 2·10⁻⁴; threefold 0.002–0.029, spreads 33–105%, p ≥ 0.013). Reported: the pair kernel does not fall with the
  spacing — fourfold bands 0.035–0.045 at every spacing 1–6, threefold rising from about 0.005 (spacing 1) to 0.02–0.03
  (4–6). T3: unclear (6 of 8 bands within 2σ or 30% between K = 10⁴ and 10⁵; none larger beyond 3σ and 30%; the
  threefold bands smaller at 10⁵: B4B5 0.0049 → 0.0013, B5B6 0.0075 → 0.0024, B4B6 0.0103 → 0.0031 (−3.2σ, −70%),
  B3B6 0.0181 → 0.0169; fourfold B4B5 +27% (+5σ), the others within 14%). Reading fixed in advance, "higher order":
  the worst case is searched directly. What the data add: the coset mean is far from a quadratic form in the turned set;
  pairs couple without decay in spacing, but triples and the full union cancel most of it, and the largest contiguous
  union measured here is small. The measured worst cases remain the wide single blocks (ε = 1.0: 0.051, 0.088, 0.089 n₀
  at K = 10⁴, 10⁵, 10⁶) and the pair unions near +0.04–0.05; T7′'s growth question is a direct one about such sets.
- K = 10⁷ S(13), correction: the t I gave (2π·10¹⁴ + 10⁸) makes the window cross N = 10⁷ + 1 (rs_bigk.Window asserts);
  the server session used 2π·10¹⁴ + 10⁷ = 628318540717958.6 (offset K, as the K = 10⁶ run's 2π·10¹² + 10⁶), 1.16·10⁸
  from the next N. Checks on the server: one K = 10⁶ configuration pair of rs_bigk_s13.py against s13_1e6_95.npz
  (same sampled places, block sums 1.4·10⁻⁹, 1.6·10⁻⁹), K = 10⁵ block scan configuration 0 against blockscan_1e5.npz
  (O 4.8·10⁻¹²). Run C's data of record is runC_1e5_summary.npz (window totals and second moments per configuration;
  the user decided not to download the per-piece arrays, the server's traffic being paid); 21 per-piece configurations
  are in server/dl/. The server also runs configurations 15–29 of the K = 10⁵ block scan (seed 7700), to be merged with
  the local 0–14.
- Local-wall runs W4, W5 moved to the friend's server at the user's request (rule above unchanged): the local runs
  were stopped after 9 and 6 configurations, kept as blockscan_1e4_wall_local_ref.npz and blockscan_1e5_wall_local_ref.npz
  to check the server's numbers. User's rule for server work: bring back the summaries the analysis reads (per
  configuration window totals, curves in d, block sums), not per-piece arrays; the server's traffic is paid.
- The friend's server ended at 21:55 (its admin lowered the memory cap after the host counted 195 GB for our
  processes; nothing of S(13) at K = 10⁷ was finished, W4/W5 only their check configurations). User's rule: whatever is
  expected to take more than 20 minutes runs on a server the user rented (16 cores, 240 GB), handled by a new forked
  session: S(13) at K = 10⁷ (t = 628318540717958.6, rule unchanged) and the K = 10⁵ block scan's configurations 18–29
  (the local run stopped at 18; configurations 0–17 kept as blockscan_1e5_local_0_17.npz). W4 and W5 finish locally
  (23 and 17 of 30 done when the rule came, a few and about 25 minutes left).
- Local wall of Lemma 2.0*, the verdict (rule above; W4 and W5 local, 30 configurations each, seeds 7650 and 7750;
  their first 9 and 6 configurations equal blockscan_1e4/1e5_wall_local_ref.npz exactly). W1: max-t +0.50 at
  K = 10⁴ (wtw:0.25:plus:0:0.5, d = 5.00) against the 99% point 4.35, +2.79 at K = 10⁵ (same class, d = 4.30)
  against 4.90 → "no increase" at both K. W3: the largest weighted increase +0.0006 ± 0.0012 n₀ (d = 5.00) at 10⁴
  and +0.0032 ± 0.0012 (d = 4.15) at 10⁵, difference +0.0026 ± 0.0017 → "not growing". Reading fixed in advance:
  the local wall holds as far as measured. W2 (reported; largest mean increase over the stretch and its share of
  PE(mult) there, K = 10⁴ then 10⁵): weighted plus +0.0006 (+0.1%), +0.0032 (+0.4%; the placebo reaches
  +0.0036 ± 0.0022 at 10⁵); weighted alt and random −0.0003 … −0.0052; weighted random r = 0.5 −0.0205, −0.0220
  (−2.9%); unweighted random −0.057, −0.052 (−8%, below M everywhere); unweighted plus +0.0020, +0.0032 (+0.3%,
  +0.5%). As at first order, the weighted set hardly moves the small numbers and dephasing lowers the coset mean;
  first order's 10⁻⁴ is below the resolution (± 0.0012).
- The tilt of Lemma 2.0*, worked further (step2_lemma.md (vi‴); estimates rough, the energy's order-2 kernel κ₂ is
  not tabulated). The tilt weights a coset by about exp(λ² Var(R | c)/2), at λ = 2/b about 1.6·10⁻⁵ K/α⁴ times
  Var(R | c)/Var(R | M) (piece-level relative sd 1.1 on M). Against a coset torus of dimension K − π(K) − 1 it can
  only pin coordinates that every piece feels: the defects of relations among the smallest numbers (log-weight
  about 5·10⁻⁵ K κ₂²/(α⁴ √(abcd) H²)). So the per-coset near-atom density is needed with those defects pinned, not
  for every coset. Exploratory, not pre-registered (rs_cosetvar_an.py on W4/W5, bootstrap 95%): Var(PE | M + g)/
  Var(PE | M) over the stretch is 0.86–1.23 for every class at K = 10⁴ (intervals contain 1); at K = 10⁵ 0.73
  [0.63, 0.95] (mt:2:2:π), 0.72 [0.62, 0.96] (unweighted random), 0.78 [0.69, 0.97] (weighted random, seed 12),
  0.84–1.00 the rest; O alike. M has the largest coset variance, so the pinned values are probably ζ's own (0). The
  unpinned relations add a linear response growing like K/H⁴ with a constant about (λm)²κ₂² times Round 68's. A
  fiber version (2.0* on F = {defects of the relations among numbers ≤ n₁ are 0}, the head's prime phases free,
  n₁ ≳ 5·10⁻⁵ κ₂² K/(α⁴ H²)) leaves the tilt nothing to pin and cuts the linear response to relations above n₁; its
  new inputs are E_FΦ̃ (the mean over head-multiplicative configurations) and (A*) on F. Test proposed, rule to be
  written first: the C-sum split on configurations multiplicative for n ≤ n₁ and independent above, against T^K,
  at K = 10⁴, 10⁵, 10⁶.
- User's three points on the C-sum rule (pasted, checked; user: 有错误想法你修改). (1) Taken: the rule below tests
  the K-dependence of the atom-free part, not only each K against 1.8 (the old bridge failed by growth with K, and
  the linear response of (vi‴) is K/H⁴-type). (2) Taken with a correction. W4/W5 measured P at five points of E and
  a placebo, so they bound sup_E P from below only; step2_lemma.md (iv′) said "sup_E P ≈ P(0) as far as measured",
  too strong, now "at the measured points". The upper bound is (iv), not a first-order Taylor term: conjugating every
  phase reflects each piece, so P is even at M up to the window's asymmetry and has no linear term Σ abs(∂_nP) r_n at
  ζ; (iv) bounds the whole box for the tabulated relations with the exact cos form (2·10⁻⁴). Open there: the energy's
  own relation coefficients (the table is the count's), relations beyond the table, and the odd part from the
  asymmetry, which O1 below measures. The table's worst corner gives at most 2·10⁻⁴, below the resolution (± 0.0012),
  so measuring P there would show nothing. (3) Taken with two corrections. W4 (K = 10⁴) has been looked at already
  (exploratory: no difference), so the registered test runs on fresh configurations. And the dependence needs one
  more case: the main route needs (A*) at the pinned values whether or not the variant holds. If the variant fails
  only through its own metric (H3 fails, H1–H2 pass), the main route rests on the pinning being at 0, as the user
  says. If the head-multiplicative C-sum fails in T^K's metric too (H1–H2), a pinning at 0 sinks the main route as
  well, and it survives only if the pinning is elsewhere (first written "the dependence runs the other way", too
  strong).
- C-sum on head-multiplicative configurations, rule written before the runs (user agreed; K = 10⁴ local first, 10⁵
  and 10⁶ on the rented server). Program rs_hmcsum.py (rs_bigk_grad.csum at α = 1.06, completion on): bases indep
  (T^K), hm:16 and hm:128 (a_n = e^{iθ₀} f(n) for n ≤ n₁, f completely multiplicative Steinhaus, indep's phases
  above n₁; one seed gives indep's tail and prime phases) and mult (M); lengths K/10, 3K/10 and the whole window,
  one random position per configuration and length, shared by the bases. K = 10⁴: t = 628337400, 60 configurations
  (seeds 8100, 8101 × 30). Check, passed before the runs (one hm:16 configuration, 1000 pieces): the head part
  n ≤ 16 from per-piece amplitudes equals the program's split to 3·10⁻¹¹ (cross) and 7·10⁻¹⁵ (within), the
  amplitudes A_n(h) to 1.6·10⁻¹⁰. Per base and K, c(K_s) = a + b K_s by weighted least squares over the three
  lengths (weights n/var, as rs_ctail_fit.py); a is the atom-free part, PE primary (O, D reported). Fiber metric (hm
  only): the head coordinates replaced by θ₀ (u_n = 1) and ψ_p (u_n = v_p(n)); C_F = cross/within in that metric,
  its intercept a_F; reported: within_F/within and the real-gradient version. H1 (per K, main route): for hm:16,
  hm:128 and mult, a against 1.8: "within" if a + 2σ < 1.8, "beyond" if a − 2σ > 1.8, else unclear; the paired
  difference Δa against indep (same seeds and positions, per-configuration differences fitted the same way): "same"
  if abs(Δa) ≤ 2σ, "larger" or "smaller" beyond 3σ, else unclear. H2 (K trend, judged when 10⁴, 10⁵ and 10⁶ are
  in): per base the line a(K) = a₀ + s log₁₀K by weighted least squares: "growing" if s > 3σ_s and the line reaches
  1.8 by K = 10¹²; "not growing" if the line with slope s + 2σ_s stays below 1.8 up to K = 10¹²; else unclear.
  Reported: the fit a₀ + βK/H⁴ (the old failure's law) and the K where it reaches 1.8 over β ± 1σ. H3 (variant): H1
  and H2 for a_F of hm:16 and hm:128. Reading: H1 within and same at every K and H2 not growing → (A*) where the
  small defects are 0 holds as far as measured, and the main route rests on where the tilt pins them (V below) and
  on the linear response (analytic, open); H3 likewise for the variant, which also needs step 1 in its own metric.
  H2 growing for hm or mult → the cosets with the small defects at 0 carry the growth: the variant fails, and the
  main route holds only if the pinning is away from 0.
- Coset-variance test V and odd-part test O1, rule written before the runs (user's point (3); fresh configurations):
  rs_bigk_blockscan.py, K = 10⁴ whole window (t = 628337400, RS_DMIN = 1.0), 60 configurations (seeds 7660, 7661 ×
  30), local; K = 10⁵ sampled 2 × 5000 pieces, 60 configurations, seed 7760, and K = 10⁶ on the server. Classes:
  mult, mt:2:2:π, wtw:0.25:rand:11:0 (unweighted random), rng:6-6:0.5 and rng:6-6:1 (a_6 alone turned by π/2 and π:
  the defects of every relation containing 6), wtw:0.25:plus:0:0.5 and wtw:−0.25:plus:0:0.5, placebo. R_c = mean
  over the stretch of Var(PE | c)/Var(PE | mult), paired bootstrap 95% (2000 resamples of configurations). V1 (per
  K) over the four defect classes (mt:2:2:π, unweighted random, rng:6-6:0.5, rng:6-6:1): "M largest" if every
  upper end is below 1; "M not largest" if some lower end is above 1; "no difference" if every interval contains 1;
  else "mixed"; void if the placebo's interval does not contain 1. V2 (reported): the smallest R_c of the defect
  classes against K. O1 (per K): E_± = PE(r = +0.25 plus) − PE(r = −0.25 plus), paired; max abs(t) over the stretch
  against the centred-bootstrap 99% point: "odd part seen" (where, how large) or "not seen". Reading: V1 "M
  largest" at 10⁴ and 10⁵ → the tilt pins the small defects at ζ's values and H1–H2 cover the main route; "M not
  largest" → the main route needs the C-sum at the defect values found; O1 "not seen" → P is even at M within the
  resolution, as (iv) assumes.
- Rule H, a clarification written before any K but 10⁴ was in: in H2 "the line with slope s + 2σ_s" is pivoted at the
  data's weighted centre in log₁₀K (where the fitted level and the slope are uncorrelated), not at K = 1. Analysis
  scripts written while the K = 10⁴ runs went: rs_hmcsum_an.py (H1–H3), rs_cosetvar_test.py (V1, V2, O1).
- S(13) at K = 10⁷, the verdict (rented server: seeds 195–198, 32 configurations; check first, one K = 10⁶
  configuration pair of rs_bigk_s13.py against s13_1e6_95.npz, block sums 1.4·10⁻⁹ and 1.6·10⁻⁹; sha256 195
  839cba95…, 196 43d3cf38…, 197 7ad41d2e…, 198 7451cba1…, checked here; rs_s13_an.py, which reproduces the K = 10⁶
  bullet: −0.00413 ± 0.00086, κ 0.212, block spread 0.00249). The error-only stop in batch order stops at batch 195
  (8 configurations, se 0.00068); 196–198 were run ahead on free cores and are reported, not judged.
  S₇ = −0.00690 ± 0.00068 (sd 0.0019), 10 se below 0; against S₆ = −0.0041 ± 0.0009 the difference is
  −0.0028 ± 0.0011 (−2.5σ) → intermediate by the rule, and the change is away from 0 (−0.0028 for the decade). All
  32: −0.00671 ± 0.00054 (−2.5σ). Reported: against S₅ = −0.00614 ± 0.00031 (u_1e5 and run C) −0.0008 ± 0.0007
  (−1.0σ); B(13) = +0.0258 ± 0.0007 (×1.32 from 10⁶, as from 10⁵ to 10⁶), κ = 0.27 (95% 0.22 … 0.31), corr(S, B)
  −0.63; the spread between the 20 blocks scaled to a window 0.0031 against the configuration sd 0.0019 (sampling
  noise dominates, as planned). Reading: S(13) sits at about −0.006 to −0.007 from K = 10⁴ to 10⁷, the K = 10⁶
  point 2σ above; L2's margin does not shrink with K, and κ (0.80, 0.43, 0.21, 0.27 at 10⁴ … 10⁷) is not going
  to 0 as the 10⁶ point suggested.
- K = 10⁵ block scan, all 30 configurations (local 0–17, rented server 18–29; check: the server's configuration 0
  against the local file, O 7.1·10⁻¹², NZ identical; merged as blockscan_1e5_all.npz), by the rule of §32.31
  (rs_blockscan_fit.py): max-t over the blocks in the stretch [1.55, 11.90] M = +35.8 at blk:150, d = 7.90, null
  99% point 3.91 → exceeds (T7 per probe fails at K = 10⁵, as with the first 18); calibration mt:2:2:π −4.8
  (3.26) and placebo +1.0 (3.36), below. The j = 3 law: blk:150 +0.0191 ± 0.0005 at d = 7.90 in its j = 3 window
  [7.21, 7.99] (30/30 positive), blk:300 +0.0100 ± 0.0006 at d = 5.75 in [5.13, 5.91] (30/30); no j = 4 excess
  (blk:150, z −0.7). The candidate is confirmed: blk:300 in its j = 2 window [11.09, 11.62] +0.0040 ± 0.0003 at
  d = 11.35, z 12.2 against 3.91, 30/30 positive; the block straddles √K = 316, and its members up to 316 have
  their squares inside the range. Blocks above √K (600 … 4800) sit below the subtorus in their j = 2 and j = 3
  windows (down to −0.015 at blk:1200, j = 3); blk:48000 +0.0019 ± 0.0006 at d = 7.05 (z 3.1, below 3.91).
- Rules H and V, settings for the server runs, fixed before any of them (one seed per job instead of splitting one
  run, so no sampled positions repeat across jobs): H at K = 10⁵ (t = 62831865638.1671, lengths 10⁴, 3·10⁴ and the
  window) 64 configurations, seeds 8200–8215 × 4; V at K = 10⁵ (RS_SAMPLE = 2:5000) 64 configurations, seeds
  7760–7775 × 4 (in place of "60, seed 7760"); H at K = 10⁶ (t = 6283186307180.0, lengths 10⁵, 3·10⁵ and the
  window) 32 configurations. The server first reproduces configuration 0 of the local K = 10⁴ files (1e-6) and
  measures one configuration's time and memory; production waits for the user's decision on the server.
- Atom check, a diagnostic of rule H's reading, written before the run. H reads the slope against stretch length as
  the exact atoms, which the projection removes. On M that cannot be: each piece's coset mean is even (conjugating the
  phases reflects the piece, and ψ_J ∈ M is absorbed piece by piece), so ∇P(0) = 0; yet at K = 10⁴ mult has the
  largest slope, 3.36 ± 0.18 per 10⁴ pieces against indep's 0.67 ± 0.08, all of it in n ≤ 16 (n > 16: 0.009 ±
  0.005), and the slope grows with the multiplicative range (hm:16 1.16, hm:128 2.46). Measured directly
  (rs_atomcheck.py): for 4 configurations of each base (rule H's seed 8100, k = 0 … 3), the whole window at K = 10⁴
  and 32 random translates within the configuration's own M-coset (φ + v, v ∈ M with random θ₀ and prime phases);
  ḡ = the mean over the translates of the real gradient of the window energy (all n), from two halves of 16; atom
  part A = ḡ₁·ḡ₂/(2 diag) in the program's convention, against C̄ = the mean of the translates' window C-sums (the
  coset's C-sum); ρ = A/(C̄ − a) with a rule H's intercept of the base. Per base: "atoms" if ρ is in [0.7, 1.3],
  "not atoms" if ρ < 0.3, else "partly"; A split into n ≤ 16 and n > 16 reported. Reading: where the slope is not
  atoms, H1's intercept does not measure (A*) on those cosets; the window C-sum itself does (at K = 10⁴: hm:16 1.14,
  hm:128 2.50, mult 3.29 against 1.8).
- Test V at K = 10⁴, by the rule (60 fresh configurations, seeds 7660, 7661; rs_cosetvar_test.py): R = Var(PE | c)/
  Var(PE | M) over the stretch: mt:2:2:π 0.90 [0.76, 1.12], unweighted random 0.83 [0.70, 1.02], a_6 by π/2 0.80
  [0.67, 1.01], a_6 by π 0.74 [0.63, 0.93]; weighted plus ±0.25: 1.01, 1.04; placebo 1.14 [0.95, 1.45] (contains 1,
  so the verdict stands). V1: mixed (every defect class below M, one interval below 1). V2: 0.74. O1: max |t| 1.91
  at d = 4.20 against 3.46 → odd part not seen (P even at M within ± 0.0011, as (iv) assumes).
- Rule H at K = 10⁴, by the rule (60 configurations; rs_hmcsum_an.py): PE intercepts a: indep +0.015 ± 0.030, hm:16
  −0.019 ± 0.028, hm:128 +0.030 ± 0.048, mult −0.042 ± 0.060 → H1 within for all; paired against indep −0.035 ± 0.040,
  +0.015 ± 0.054, −0.060 ± 0.066 → same. Fiber metric a_F: hm:16 −0.011 ± 0.034, hm:128 +0.013 ± 0.045 → H3 within;
  within_F/within 1.07 and 0.86. Slopes per 10⁴ pieces: indep 0.67, hm:16 1.16, hm:128 2.47, mult 3.37 (PE); O's
  slope falls in the head-multiplicative bases (0.14 → 0.04) and rises on M (0.65). H2, H3's trend wait for 10⁵, 10⁶.
  The reading depends on the atom check above.
- The atom check, revised before its run; a smoke run (one mult configuration, 2 translates) showed why. The program's
  C-sum (rs_bigk_grad: Re M_JJ′, M = Σ_n A_n^J conj(A_n^J′)/n) is the C-sum of the complex amplitudes c_n A_n, i.e.
  of the phase derivative 2 Im(c_n A_n) and the modulus derivative 2 Re(c_n A_n) together, a quarter weight each.
  Herbst on T^K needs the phase derivative only. On that configuration of M the program's window C-sum is +4.24, the
  phase-only one about +0.03. From the per-piece head amplitudes rs_hmcsum.py stored for the hm bases (it keeps the
  real-gradient form too), with the head n ≤ n₁ in phase-only form the head's slope vanishes: hm:16 PE 1.16 ± 0.08
  → 0.008 ± 0.037 per 10⁴ pieces (window 1.14 → −0.012), hm:128 2.47 ± 0.13 → 0.05 ± 0.05 (window 2.50 → 0.08), D
  5.3 → 0.005 and 8.6 → −0.03; the fiber metric in phase form: hm:16 window +0.03 (slope 0.03 ± 0.06), hm:128 −0.03
  (−0.003 ± 0.07). The per-piece head part is isotropic within 3–5% (phase/program 0.95–0.97), so the normalization
  holds. So the head's slopes are modulus derivatives (the coset mean's response to the size of a_n, the same in every
  piece), which are not part of the torus gradient. Revised check, replacing the translate design (which set a
  phase-only atom part against the program's form): rerun indep and mult at K = 10⁴ with H's seeds, the head parts
  n ≤ 128 now kept for those bases too (rs_hmcsum.py, env RS_HEADN = 128); the program's numbers must reproduce H's
  run to 10⁻⁹; per base the phase-only (head n ≤ 128) intercept and slope; "the slope is modulus" if the phase-only
  slope is within 2σ of 0 or below 10% of the program's. To check afterwards: the K = 10⁶ head part read as
  head-internal atoms (4.35, 12.0, 40.8; the PE intercept 0.24 ± 0.51) may be modulus derivatives as well, in which
  case a phase-only measurement fixes PE's intercept far more precisely.
- Rule H amended before any K = 10⁵ data (from the finding above): the primary quantity is the phase-only form, the
  head n ≤ 128 from per-piece amplitudes in phase-only form and the tail n > 128 in the program's form (per-piece
  parts isotropic within 3–5% in the head; assumed in the tail). H1–H3 apply to its intercept and the K trend of that
  intercept; the program's form is reported. All four bases keep the head parts (RS_HEADN = 128 for indep and mult).
  At K = 10⁴ the switch changes no verdict (hm:16 intercept −0.025 ± 0.022 against −0.019 ± 0.027, hm:128
  +0.022 ± 0.025 against +0.030 ± 0.048); its slopes are 0.01 and 0.05 per 10⁴ pieces against the program's 1.16 and
  2.47. Server timing at K = 10⁵: one hm:128 whole window 60 s at one thread, 0.96 GB.
- Revised atom check, the verdict (rs_phasecheck_an.py; indep and mult rerun with H's seeds, the program's numbers
  reproduced exactly). PE with the head n ≤ 128 in phase-only form: indep a −0.057 ± 0.022, slope 0.097 ± 0.038
  per 10⁴ pieces against the program's 0.67 ± 0.08 (window +0.04 against +0.70) → a phase slope remains, the exact
  atoms of generic cosets, which the projection removes; mult a −0.037 ± 0.026, slope 0.020 ± 0.046 against
  3.37 ± 0.18 (window −0.007 against +3.29) → the slope is modulus. With the hm bases above: in phase form the head
  carries no cross-piece slope on the cosets with the small defects at 0 (hm:16 0.008 ± 0.037, hm:128 0.05 ± 0.05)
  or on M (0.02 ± 0.05), and a small one on T^K (0.10 ± 0.04). The program's head slopes (0.67 … 3.37) are modulus
  derivatives, more of them the more multiplicative the head. Phase-only intercepts at K = 10⁴: −0.057, −0.025,
  +0.022, −0.037 (± 0.022–0.026) for indep, hm:16, hm:128, mult. Consequences: (1) "slope = atoms removed by the
  projection" holds on T^K only for the small phase part; (2) the K = 10⁶ head part (4.35, 12.0, 40.8, linear
  through 0) was read as head-internal atoms and left PE's intercept at 0.24 ± 0.51; if it is modulus as well, the
  phase-only intercept at 10⁶ is far more precise; the server's H run at K = 10⁶ (head kept, n ≤ 128) measures it;
  (3) earlier C-sums quoted in the program's form (§21, §29.5: the Gram n = 1 part, the head's +0.025) may contain
  modulus parts; re-read them before they are used again.
- Rule H at K = 10⁶, the user's decision (跑 32 个): 32 configurations, 32 jobs × 1 at one thread (seeds 8300–8331),
  t = 6283186307180.0, lengths 10⁵, 3·10⁵ and the window, the four bases with the head kept (RS_HEADN = 128), after
  the K = 10⁵ jobs; about 2.5 hours of server time, peak about 144 GB for 16 jobs at once.
- Test V at K = 10⁵, by the rule (64 configurations, seeds 7760–7775 on the rented server; the server first
  reproduced configuration 0 of blockscan_1e4_var_a.npz to 2·10⁻¹⁰; sha256 checked against server2/sha_1e5.txt): R:
  mt:2:2:π 0.88 [0.78, 1.05], unweighted random 0.89 [0.79, 1.06], a_6 by π/2 0.83 [0.74, 1.00], a_6 by π 0.77
  [0.70, 0.90]; weighted plus ±0.25: 1.04, 1.06; placebo 1.175 [1.05, 1.38] → V1 void (the placebo's interval does
  not contain 1). V2 0.77. O1: max |t| 1.72 against 3.72 → not seen. Reported (exploratory): the placebo comes from
  the same generator as mult with other seeds (seed·1000 + 500 + c); no heavy tails (excess kurtosis −0.3 … +0.1,
  largest |z| ≤ 2.9 at 10⁴ and 10⁵); an unpaired F-test of the stretch means finds no difference (p = 0.44 at 10⁴,
  0.51 at 10⁵). So the excursion is chance, or the bootstrap interval of the stretch-averaged ratio is narrow for an
  unpaired pair. The paired defect classes repeat K = 10⁴: all below M, a_6 by π clearly. Where the tilt pins the
  small defects stays open by the rule; with H's phase-only results below it matters less.
- Rule H in the amended form at K = 10⁴ and 10⁵ (rs_hmcsum_an.py; K = 10⁴ joins the first run's hm bases to the
  rerun's indep and mult, same seeds and positions; K = 10⁵ on the server, 64 configurations, seeds 8200–8215, after
  reproducing configuration 0 of hmcsum_1e4_a.npz to 4.6·10⁻⁹; sha256 checked). Phase-only intercepts (PE): K = 10⁴
  indep −0.057 ± 0.022, hm:16 −0.025 ± 0.022, hm:128 +0.022 ± 0.025, mult −0.037 ± 0.026; K = 10⁵ −0.026 ± 0.023,
  −0.009 ± 0.018, +0.001 ± 0.019, −0.010 ± 0.023 → H1 within for every base at both K; paired against indep: same,
  except hm:128 at 10⁴ (+0.079 ± 0.032, unclear). Fiber metric, phase only: hm:16 −0.012 ± 0.034 and −0.057 ±
  0.027, hm:128 −0.020 ± 0.045 and −0.002 ± 0.036 → H3 within. Phase-form slopes per 10⁴ pieces: T^K 0.097 ± 0.038
  (10⁴) and 0.045 ± 0.006 (10⁵), i.e. window C-sums 0.10 → 0.45, ×4.5 for the decade where K/H⁴ gives ×4.3: the
  exact atoms of Round 68, which the projection removes; hm:16, hm:128 and mult at most 0.003 ± 0.004 at 10⁵ (the
  head-internal atoms vanish where the small defects are 0). The program's form (reported) reaches window C-sums of
  5.3, 6.6, 14.4 and 24.7 at K = 10⁵ for indep, hm:16, hm:128, mult: modulus derivatives. H2 and H3 wait for 10⁶.
- Per-coset C-sum on structured cosets, rule written before the run (for Lemma 2.4*: the tilted measure is a ν-average
  of tilts inside the cosets, so (A*) follows from the self-bounding inside every coset with one b, whatever ν is;
  M, where every orbit is coherent, gave a phase-only C-sum of about 0; this asks whether other cosets do too).
  rs_hmcsum.py with bases on M's configurations turned as the block scan turns them: mult, cls:mt:2:2:pi (v₂(n) = 2
  by π), cls:rng:2-2:1 (a_2 alone by π: every relation containing 2 gets the defect π), cls:rng:6-6:1 (a_6 by π),
  cls:blk:50:1.0 (the block [50, 100] by π, the widest T7 excess type), cls:wtw:0.25:rand:11:0 (every a_n by ±0.25).
  K = 10⁴, t = 628337400, lengths 1000, 3000 and the window, 32 configurations (seeds 8150–8153 × 8), head kept
  n ≤ 128 (RS_HEADN = 128); local, 4 processes × 2 threads. Phase-only form as in the amended rule H. Per class the
  intercept a (atom-free part; the slope, atoms at a coset c ≠ 0 where ∇P(c) ≠ 0, reported) and the paired difference
  of a against mult (same M configurations): "no coset effect" if every turned class is within max(2σ, 0.05) of
  mult; "coset effect" if some class exceeds mult by more than 3σ and 0.1 (which, how large); else unclear. Each
  class's a against 1.8 as in H1. Analysis rs_cosetcsum_an.py.
- Review while K = 10⁶ runs (user: 回看一下之前的东西，推、修一下). Written into step2_lemma.md:
  (1) Lemma 2.4* [proved as a reduction]: the tilted measure is a ν-average of tilts inside the cosets, so (A*)
  follows from the self-bounding inside every coset with one b, whatever ν is; the user's point that Lemma 2.4 must
  be argued anew under 2.0* is answered by it, and (vi‴)'s pinning analysis is needed only where (A*_c) fails.
  (2) Correction of 2.0*'s remark (vii) ("T7′ carries no load"): on a coset c, Ψ's mean is S′ while its gradient
  grows with the coset's energy level (step 1: within-piece part about b₁P(c)), and the tilt prefers high-energy
  cosets (Var(R | c) ≈ 1.2 P(c)²/K); so (A*) needs P(c) ≲ (b/b₁)S′ on the cosets the tilt reaches, i.e. T7′'s
  bounded form with any constant (S′ can be raised at a linear cost). (3) Lemma 2.0** [argument], the ratio form
  Ψ₂ = P(0)(Φ̃/P − 1 + s)₊, s ≥ 1: Φ̃(ζ) ≤ (1 + w)(3(s + 1)P(0) + 6bV) − (s − 1)P(0) under (A**), (C*) and the local
  wall; every coset carries its own scale, the tilt weighs relative variances, the atoms remain only as (R/P)∇P
  (share about 1.2 C_atoms/K), E_μΦ̃ drops out, and in place of an upper bound on coset means it needs a lower bound
  on the cosets the tilt reaches. (4) Remark (v″) and a note at the top of the file: the C-sums of (v), (v′) and
  every earlier one are the program's form; their head and n = 1 parts may be mostly modulus.
- Per-coset C-sum on structured cosets, the verdict (32 configurations, rs_cosetcsum_an.py): phase-only intercepts
  mult −0.005 ± 0.037, v₂ = 2 turned by π −0.042 ± 0.034, a_2 by π −0.071 ± 0.033, a_6 by π −0.075 ± 0.034, the
  block [50, 100] by π +0.025 ± 0.036, every a_n by ±0.25 −0.023 ± 0.035; paired against mult within ± 0.065 →
  "no coset effect"; all within 1.8. Slopes (atoms at c ≠ 0): a_2 by π 0.19 ± 0.08, the ±0.25 twist 0.11 ± 0.06,
  the others about 0.
- Exploratory, the within-piece phase gradient per unit energy at the window, by coset (head n ≤ 128 in phase-only
  form, isotropic within 3–5%; tail in the program's form): relative to T^K ×1.2 (hm:16), ×1.6–1.7 (hm:128, 10⁴ and
  10⁵), ×1.2–2.9 on the structured cosets (a_2 by π 1.2, the block 1.6, a_6 by π 2.0, the ±0.25 twist 2.9, v₂ = 2
  by π 2.5), ×3.2 → ×4.6 on M (K = 10⁴ → 10⁵; T^K's own ratio grows ×1.2, like log K). The excess sits in the
  head and is phase, not modulus. Step 1 is established for uniform phases on T^K only (step1_lemma.md), so (A*_c)
  needs step 1 on the cosets the tilt reaches, with a constant that grows with the multiplicative range. Next
  measurement proposed: the ratio on hm:n₁, n₁ = 16 … 2048, at K = 10⁴ … 10⁶ (rule first).
- Step 1 per coset, the n₁ scan, rule written before the run (user agreed: 可以). rs_hmcsum.py at K = 10⁴
  (t = 628337400), whole window only, bases indep, hm:16, hm:64, hm:128, hm:256, hm:512, hm:1024, hm:2048 and mult;
  the head n ≤ 128 from per-piece amplitudes for every base (RS_HEADCAP = 128, phase-only), the tail in the program's
  form; 32 configurations (seeds 8160–8163 × 8); local, 4 processes × 2 threads. ρ = (within-piece gradient energy
  with the head phase-only)/PE per configuration; r(n₁) = mean ρ(hm:n₁)/mean ρ(indep) with a paired bootstrap 95%
  over configurations (one seed gives every base the same tail); the head part alone reported. Fit r = A + B ln n₁
  over n₁ = 16 … 2048 by weighted least squares. Verdict: "grows like log n₁" if B > 3σ_B, the fit's χ² has p ≥
  0.01, and mult (n₁ = K) lies within 3σ of the extrapolation; "saturates" if r(2048) − r(512) ≤ 2σ while
  r(512) − r(16) > 3σ; "flat" if abs(B) ≤ 2σ_B; else "another shape" (reported). Reading: growth like log n₁,
  together with a pinned range growing like K/H² ((vi‴)), would make step 1's constant on the reachable cosets grow
  like log K, a factor the target C N log²N cannot absorb; saturation or flatness leaves a constant. Reported too:
  each base's window PE against indep's (the coset energy level). Analysis rs_n1scan_an.py. (rs_hmcsum.py now also
  takes RS_HEADCAP and the cls: bases; the server's K = 10⁶ run uses the version with sha256 dbf4ae71…, without them.)
- The n₁ scan, the verdict (32 configurations, rs_n1scan_an.py). r(n₁) = 1.32, 1.55, 1.76, 1.95, 2.15, 2.35, 2.52
  for n₁ = 16, 64, 128, 256, 512, 1024, 2048 (bootstrap 95% about ± 0.05 … 0.1; the head part alone the same within
  0.03). Fit r = 0.43 ± 0.06 + (0.275 ± 0.011) ln n₁, χ² 3.7 for 5 dof (p 0.59). M (n₁ = K) 3.28, +0.32 ± 0.07
  (+4.9σ) above the extrapolation 2.96; r(2048) − r(512) = +0.36 ± 0.02 → by the rule "another shape":
  logarithmic in n₁ from 16 to 2048, steeper again where the tail too becomes multiplicative. Window PE against
  indep's: 0.94, 0.93, 0.95, 0.98, 1.02, 1.08, 1.16 and M 1.45 (at the C-sum probe, d = 0.12θ′ ≈ 1.1). Reading, not
  part of the rule: step 1's constant grows like 0.275 ln n₁ with the multiplicative range (multiplicative phases
  make small values of f more frequent; log|f| spreads like ½ ln ln n₁). Whether the bridge's b stays bounded
  depends on how far the tilt pins. From test V, turning a_6 by π lowers the window variance by 23–26%, which at the
  tilt's scale (1.6–3.3·10⁻⁵ K/α⁴ in log-weight) pins the relations of 6 from K ≈ 10⁶ on. If the drop for a_n falls
  like 1/n, the pinned range grows like K and b like log K: the target C N log²N would be lost by one log. Next:
  the drop for single numbers n = 2 … 1000 (the tilt's reach), rule first.
- User's four points before measuring δ(n) (pasted, checked). (1) Taken: the n₁ scan's slope steepens past 2048
  (about 0.48 per e-fold from 2048 to M at K = 10⁴; M from 10⁴ to 10⁵ about 0.59 per e-fold, i.e. like K^0.14), and two
  K cannot tell a log from a power. Already in hand: at fixed n₁ = 16 and 128 the ratio does not grow from K = 10⁴
  to 10⁵ (1.24 → 1.19, 1.72 → 1.59), where a pure n₁/K dependence would have lowered it by 0.63; so it depends
  mainly on n₁, and the steepening near M fits the independent tail vanishing (its variance share ln(K/n₁)/ln K).
  Test B below adds n₁ = 2048 and n₁ = K/5 at K = 3·10⁴ and 10⁵, and M at 3·10⁴. (2) Taken, and it corrects
  me: the tilt scale 2·10⁻⁵ K was computed with T^K's b; with b = r b_T the tilt range λ < 2/b shrinks and the
  scale falls by r², so n₁(K) must solve a(K) δ̄(n₁) = 1 with a(K) ∝ K/r(n₁)². With r = A + B ln n₁ and δ(n) ∝
  n^{−γ}, n₁ ∝ (K/ln²K)^{1/γ} and b ≈ (B/γ) ln K: a lost log for every power-law γ, not only γ = 1. My earlier
  sentence that a fast decay of δ (1/n² or faster) would cost only log log was wrong; only a decay faster than any
  power, or a saturating r, avoids the log. (3) Taken: 0.25 × 2·10⁻⁵ K > 1 gives K > 2·10⁵, not 10⁶ (my rounding
  was loose); δ is the drop of the absolute window variance relative to M's, as the log-weight (λ²/2)ΔVar needs;
  and the criterion is the mean drop over the defect's circle, half the drop at π for a 1 − cos curve, so the onset
  for 6 is about 4·10⁵ at the T^K scale (2.4–5·10⁵ over the scale's range), later once b grows. (4) Taken: the
  fiber needs H ≥ n₁(K), and then b = b₁(H); both routes hinge on the same n₁(K).
- The tilt's reach δ(n), test A, rule written before the run: rs_bigk_blockscan.py, K = 10⁴ whole window
  (t = 628337400, RS_DMIN = 1.0), 64 fresh configurations (seeds 7680–7683 × 16), local; classes mult, rng:n-n:1 (a_n
  alone turned by π) for n = 2, 3, 5, 6, 10, 30, 100, 300, 1000, rng:n-n:0.5 (by π/2) for n = 2, 6, 30, and placebo.
  δ(n, x) = 1 − R, R = mean over the stretch of Var(PE | c)/Var(PE | M) (absolute variances; paired bootstrap 95%,
  2000). Shape s(n) = δ(n, π/2)/δ(n, π) for n = 2, 6, 30 (a pure 1 − cos curve gives 0.5). Fit δ(n, π) = C n^{−γ} by
  weighted least squares in log δ over the n whose lower end is above 0. Void if the placebo's interval misses 1.
  Reported, from the fit: the self-consistent n₁(K): n is pinned when a(K) δ̄(n) ≥ 1, a(K) = s₀K/r(n₁)² (s₀ = 1.6 …
  3.3·10⁻⁵ at α = 1, the tilt scale at T^K's b), δ̄ = m̄ δ(n, π) with m̄ the circle mean of the measured shape (0.5
  for 1 − cos), r(n₁) = 0.43 + 0.275 ln n₁; n₁(K) and r(n₁(K)) at K = 10⁶, 10⁸, 10¹². Analysis rs_reach_an.py.
- Step 1's ratio at fixed n₁ and at fixed n₁/K, test B, rule written before the run (user's point (1)):
  rs_hmcsum.py, whole window, head n ≤ 128 phase-only (RS_HEADCAP = 128), 16 configurations per K (seeds 8170–8173 ×
  4 at K = 3·10⁴, t = 5654900000; seeds 8180–8183 × 4 at K = 10⁵, t = 62831865638.1671), bases indep, hm:2048,
  hm:K/5 (6144, 20480) and mult; local, 4 processes × 2 threads, after test A. r as in the n₁ scan (K = 10⁴:
  hm:2048 = K/5 gives 2.52, M 3.28; M at 10⁵ 4.58 from H's run). Verdicts: (i) fixed n₁ = 2048 over K = 10⁴, 3·10⁴,
  10⁵: "depends on n₁ only" if r at 3·10⁴ and at 10⁵ are within max(2σ, 5%) of 2.52; "grows at fixed n₁" if one
  exceeds it by more than 3σ and 10%; "falls at fixed n₁" the opposite; else unclear. (ii) fixed n₁/K = 0.2: the
  slope of r against ln K, reported against 0.275 (what a pure ln n₁ dependence gives). (iii) M over K = 10⁴, 3·10⁴,
  10⁵: fits r = a + c ln K and ln r = a′ + p ln K, χ² of each; "power" if the log fit's p < 0.01 and the power
  fit's ≥ 0.05, "log" the reverse, else undecided. Analysis rs_b1map_an.py.
- The tilt's reach, test A, the verdict (64 configurations, rs_reach_an.py → rs_reach_an_1e4.txt). Placebo −0.09
  [−0.43, +0.13]: valid. δ(n, π) = 0.61 [0.51, 0.68], 0.49 [0.36, 0.58], 0.41 [0.25, 0.51], 0.30 [0.11, 0.41],
  0.30 [0.13, 0.41] for n = 2, 3, 5, 6, 10; for n = 30, 100, 300, 1000 +0.08 [−0.15, +0.23], −0.08 [−0.30, +0.06],
  +0.05 [−0.12, +0.15], +0.00 [−0.11, +0.09], none told from 0. mt:2:2:π +0.26 [+0.05, +0.38] (W5 at 10⁵: 0.27).
  Shape s(2) = 0.78 [0.62, 0.92] (not 1 − cos), s(6) = 0.48 [−0.39, 0.94], s(30) no information. Fit over n = 2 … 10:
  δ(n, π) = 0.85 n^{−0.48 ± 0.12}, χ² 0.7 (3 dof); δ√n = 0.87, 0.85, 0.92, 0.74, 0.95, so δ follows the coefficient's
  own size n^{−1/2}. The line gives 0.09 at n = 100, above that point's interval; 30, 300 and 1000 contain it.
  Self-consistent n₁(K) over s₀ = 1.6 … 3.3·10⁻⁵ and γ ± 1σ (m̄ = 0.355 by the rule): K = 10⁶: 11 … 53 (r 1.1 … 1.5);
  10⁸: 1.5·10³ … 1.2·10⁵ (r 2.5 … 3.7); 10¹²: 4·10⁸ … K (r 5.9 … 8.0). Two fixes to the analysis, made after the run:
  (a) the fixed-point iteration for n₁ jumped back and forth at K = 10⁶ (it printed 0.85; the root is 14 at the
  central values), now bisection, other rows unchanged; (b) the rule's m̄ averages s(6) and s(30), and s(30) carries
  no information; from s(6) alone m̄ = 0.49, n₁ about doubles and r rises by 0.1 … 0.2 — same picture. Reading: if δ
  keeps falling like n^{−1/2}, the pinned range grows like a power of K and b like ln K (0.45 … 0.57 per e-fold): the
  first bad case, one log lost. Not decided: what fixes K ≥ 10⁸ is whether δ is still about 0.01 at n ~ 10³ … 10⁵,
  while the data at n ≥ 30 have ± 0.1 … 0.2, and only K = 10⁴ was measured.
- Step 1's ratio at fixed n₁ and n₁/K, test B, the verdict (16 configurations per K, rs_b1map_an.py →
  rs_b1map_an_B.txt). (i) n₁ = 2048: r = 2.52 ± 0.04, 2.56 ± 0.05, 2.39 ± 0.03 at K = 10⁴, 3·10⁴, 10⁵; at 10⁵
  −0.127 ± 0.054 (−5.0%, −2.3σ), just past the band max(2σ, 5%) = 0.126 → "unclear" by the rule. It does not grow
  at fixed n₁; it falls a little, as hm:16 and hm:128 did from 10⁴ to 10⁵. (ii) n₁/K = 0.2048 (hm:2048, 6144,
  20480): r = 2.52, 2.96, 3.24, slope against ln K +0.315 ± 0.026 against 0.275 for a pure ln n₁ dependence.
  (iii) M: 3.28, 3.95, 4.58 (this run's M at 10⁵ 4.51 ± 0.06 agrees); log fit slope +0.560 ± 0.025, χ² 0.46
  (p 0.50); power fit p = 0.142 ± 0.007, χ² 2.00 (p 0.16) → undecided. Fix to the analysis: it looked up hm:6000 and
  hm:20000 (K//5) instead of the rule's 6144 and 20480 and stopped at (ii); corrected, (i) unchanged. Reading: r
  depends on n₁, not on K at fixed n₁, so the worse case (growth at fixed n₁) is not seen. M − hm:K/5 = 0.76, 0.98,
  1.27 grows (a pure ln n₁ law gives 0.44): the multiplicative tail above K/5 adds more as K grows, so where the
  tilt pins up to K, b follows M's 0.56 per e-fold. With A: at face value b grows like ln K, and the bridge as
  designed gives N log³N, which RH already gives. What decides it: δ(n) for n from 30 to 10³ … 10⁵ at about 0.01,
  by more configurations or from its expectation (δ ∝ |a_n| suggests computing it as a covariance).
- User's two points after B (pasted, checked). Agreed: the δ(n) run can fix only the power p and whether δ is cut
  off; any power law gives n₁ ∝ K^{1/p} and b ≈ (0.275/p) ln K, one log; with p = ½ the pinned range reaches K and
  b becomes r_M (0.56 per e-fold, log or power undecided; a power would be worse than N log³N). Held, not run. The
  key is the tilt step itself; two local checks first. (1) Where r_M − r_indep comes from: near-collision pairs or
  isolated zeros in stretches where |f| is small. Checked against the code: PE = Σ_J |W_J|², W_J a sum over zeros
  of a smooth weight (cos² partition in x, C¹ cut in y), so PE is already a symmetric smooth function of the
  zeros and a colliding pair's ±1/(2√ε) cancels in its full gradient; it can enter r only through the C-sum's
  hard bins, a pair split by a bin edge putting +1/ε into the within part and −1/ε into the cross part. (2) If it
  is the second kind: cede the stretches where |f| is small (NA_B needs only the windows not ceded). Budget, from
  Lemma 7: a ceded window costs the trivial A n_j log t_j against C₁ n_j, so at generic heights the ceded share
  must be O(1/log x) per layer (the Bragg bands of B5 pass because they sit in O(1) dyadic layers around x^{1/m}).
- Where r_M − r_indep comes from, test Z, rule written before the run: rs_zsplit.py, whole window, bases indep and
  mult, 16 configurations per K (seeds 8500–8503 × 4 at K = 10⁴, t = 628337400; 8504–8507 × 4 at 3·10⁴,
  t = 5654900000; 8508–8511 × 4 at 10⁵, t = 62831865638.1671), local, 4 processes × 2 threads. The within-piece
  energy of r (as test B: all n in program form, the head n ≤ 128 in phase form) is split exactly over the points
  ρ and conj ρ (row sums of each bin's pair matrix, minus the point's program head part, plus its phase head part);
  a zero's share c is the sum over its two points, Σ c = the within energy (checked against csum and the head
  kernel on the first configuration). Per zero: d = distance to the nearest other zero over the mean spacing;
  λ = |F′(ρ)| over the median |F′| of the same configuration's indep. Classes: (a1) d < 0.25, nearest zero in the
  same bin; (a2) d < 0.25, in another bin; (b) d ≥ 0.25 and λ below the 10th percentile of indep's λ over its zeros
  with d ≥ 0.25; (c) the rest. Excess of class X: Δ_X = (mean_M Σ_X c/PE − mean_indep Σ_X c/PE)/mean_indep ρ, so
  Σ_X Δ_X = r_M − 1; shares Δ_X/(r_M − 1), paired bootstrap over configurations (2000). Verdict (1) per K:
  "near-collision" if the share of a1 + a2 ≥ ½ and of b ≤ ¼; "isolated small slope" if b ≥ ½ and a1 + a2 ≤ ¼;
  "bulk" if c ≥ ½; else "mixed"; and which class's Δ grows from 10⁴ to 10⁵. Reported too: Δ over bins of log₂λ,
  Var(ln λ) over zeros and Var(ln ℓ) over bins for M and indep, ℓ_J = exp(median ln λ over the zeros of bin J).
  (2) Ceding: per configuration the bins with the lowest ℓ_J are ceded, fraction φ = φ_B, 2φ_B, 0.1, 0.25 with
  φ_B = 1/log t (0.049, 0.044, 0.040: Lemma 7's budget at constant 1): W_J = 0 there, the weights Y recomputed,
  ρ′ = within′/PE′ over what is left, r′ = mean ρ′(M)/mean ρ′(indep), indep ceded by the same rule. Verdict (2):
  the growth of r′_M at φ_B from 10⁴ to 10⁵ against the unceded r_M's: "removed" below a quarter, "kept" above a
  half, else "partly"; any growth left keeps the lost log, at a smaller constant. The hard mask leaves out the
  selection's own derivative, which a smooth weight would add. Prediction written now, not part of the verdicts:
  the excess is mostly (b)/(c) at small λ, not (a1); if it comes from the spread of ln|f| (on M about ½ Σ_{p≤K} 1/p),
  the part that grows with K comes from primes near K, which vary on the scale of one or two zero spacings, so
  window-wide ceding targets it poorly; even perfect targeting of a log-normal excess within φ_B removes about half
  of it asymptotically (more at these K), so r′_M keeps growing. Analysis rs_zsplit_an.py.
- Test Z, the verdict (16 configurations per K, rs_zsplit_an.py → rs_zsplit_an.txt; the split reproduces the
  program's within sum exactly and the head parts to 2·10⁻¹⁴). r = 3.36, 4.03, 4.55 at K = 10⁴, 3·10⁴, 10⁵.
  (1) Shares of r_M − 1: a1 (near pairs in one bin) +0.21, +0.24, +0.24; a2 (pairs split by a bin edge) +0.00 at
  each K; b (isolated, small slope) +0.80, +0.77, +0.76; c −0.01 → "isolated small slope" at every K. Growth from
  10⁴ to 10⁵: r +1.19 [1.00, 1.39], of it b +0.84, a1 +0.36, a2 and c 0. The excess sits at λ from 1/16 to 1/2;
  below λ = 1/8 it goes 0.79 → 1.65 (72% of the growth) while the share of M's zeros there goes 5.6% → 7.4%. M's
  zeros below indep's 10th percentile: 37%, 39%, 40%. Var ln λ over zeros: M 0.80, 0.84, 0.88, indep 0.48 flat;
  Var ln ℓ over bins: M 0.18 flat, indep 0.09 — the spread widens from zero to zero, not from window to window.
  (2) Ceding φ_B (4.9%, 4.5%, 4.0% of the bins): r′ = 3.64, 4.26, 4.81, growth 0.98 [0.92, 1.05] of r's → "kept";
  2φ_B, 0.1 and 0.25 the same (1.02, 1.04, 1.01). r′ > r, because the ceded bins hold more of indep's within
  energy (15–19%) than of M's (10–12%). Descriptive, same files: M's mean energy against indep's 1.43, 1.44, 1.44
  (flat; M has 23% more zeros in the strip and 17% more PE per zero), its within energy 4.8, 5.8, 6.6. Reading: not
  a collision effect — the singular route (a2) is empty, and a1's pairs are ordinary pairs whose slopes are lowered
  too. It is the level effect: |f| is low more often on M, and a zero moves by 1/|F′| per unit of phase; the growth
  comes from the far tail of ln λ, which varies from zero to zero, so window-wide ceding cannot see it, and ceding
  around single zeros does not fit the budget (λ < 1/8 is already 7.4% of the zeros, spread over most windows).
  As predicted, with no gain at all from window-wide ceding. In the ratio form b on coset c is b₁(c) P(0)/P(c),
  and P(M)/P(0) stays at 1.44, so b on M still grows. So b grows like ln K on M-like cosets in either form; the
  bridge keeps its target only if the tilt does not reach them. Next, without a run: the ratio form's tilt from
  test A's files (whether Var/mean² drops when one coefficient is turned).
- User's points after Z (pasted, checked). Agreed with Z's reading; why the window level stays flat: the variance
  added from 10⁴ to 10⁵ comes from the primes in (10⁴, 10⁵], whose p^{−it} has period 2π/ln p, about one zero
  spacing, so it acts zero by zero and averages out over a window. The user's rough estimate for the ratio form:
  far cosets have 0.72–0.78 of M's absolute variance; if their means were near indep's (M's 1/1.44), their
  relative variance would be 1.5–1.6 × M's and the ratio form's tilt would leave M — so compute the means. Three
  points for the rule. (a) Three outcomes; a rise is not safe by itself: the tilt goes to the cosets of largest
  relative variance, so b = r/mean is needed there (the block flips n₁ ≤ √K that broke strict T7 are candidates).
  (b) "Zero within error" is undecided, not safe: the scale s ∝ K pins any positive δ_rel once
  K > 1/(s₀ δ_rel), so state the threshold for the upper end; a conclusion needs a clear negative sign or a
  structural reason (e.g. the energy on every coset is its mean times one common random variable). (c) In the
  ratio form ∇(Φ̃/P) = ∇Φ̃/P − (Φ̃/P)∇log P; the second term puts Ψ²|∇log P|² into |∇Ψ|², quadratic in Ψ, outside
  |∇Ψ|² ≤ bΨ; estimate |∇log P|² = Σ_n (∂_n log P)² from the mean shifts of single flips; if it falls like n^{−1/2}
  the sum grows like ln K. Checked against step2_lemma.md: 2.0** remark (i) wrote the term as (R/P)∇P/P and sized
  it with E(R/P)² ≈ 1.2/K, the untilted coset. Herbst needs (A**) up to λ near 2/b, where the tilted mean of Ψ₂ is
  of order y ≈ 6bV, so R/P is in the hundreds, not 1/√K; there the term is 2Ψ₂²|∇log P|², and it stays below bΨ₂
  only if |∇log P|² ≲ b/(2y) ≈ 1/(12V) ≈ 1/(36K) (V ≈ 3K at r = 0.25). Remark (i) is wrong as written. 2.0* has
  no such term: its gradient is (I − P_Λ)∇Φ̃, and step 1 is linear in Φ̃ at every level.
- The ratio form's tilt, test RT, rule written before the computation (existing files only): every block-scan file
  with a placebo at K = 10⁴ (test A's four, V's a and b, wall, width, small, inter, kmap), 10⁵ (wall, width, all,
  kmap) and 10⁶ (width); stretch [1.54, 2θ′ − 11.09] as tests A and V. Per class c, paired with M over the
  configurations of its file: m(c) = mean over the stretch of E(PE | c)/E(PE | M); R_abs = mean of
  Var(PE | c)/Var(PE | M); R_rel = mean of [Var/E²] (c)/[Var/E²] (M); δ_rel = 1 − R_rel; paired bootstrap 95%
  (2000). A file is void if its placebo's δ_rel interval misses 0. Outcome per class: "pins toward M" if δ_rel's
  lower end > 0; "pushes away" if its upper end < 0; else "undecided", with the threshold K* = 1/(s₀ m̄ δ_up),
  δ_up the upper end, s₀ = 1.6·10⁻⁵ and 3.3·10⁻⁵ (the tilt scale at T^K's b), m̄ = ½ for a single coefficient
  turned by π and 1 for the other classes. Single flips: δ_rel(n, π) fitted as C n^{−γ} as in test A. (a) Per K the
  class of largest R_rel among the "pushes away" ones is named; for the classes with C-sums (the cls files,
  K = 10⁴: mt:2:2:π, a_2 and a_6 turned by π, blk:50:1.0, the unweighted random twist) b(c)/b(M) =
  [ρ(c)/ρ(M)]·[P(M)/P(c)], ρ as test B, with their relative variance at the C-sum probe. (c) a_n = −ln m(a_n turned
  by π)/2 (the 1 − cos model, checked against the π/2 turns of n = 2, 6, 30); |a_n| fitted as C′n^{−γ′} over the n
  whose ln m is significant; G = Σ_{2≤n≤K} a_n²/2 (the circle mean of a_n² sin²x), bootstrap; reported as 36K·G
  against 1 (below 1 the quadratic term is negligible under the tilts Herbst uses). n = 1 (the Gram-locked a_1) is
  not in the files and is left out. Caveat written now: the tilt weights exp(λ² Var/2) are the small-λ form;
  near λ = 2/b each coset is weighted by its own large-deviation rate at level y. Analysis rs_ratiotilt_an.py.
- Test RT, the verdict (rs_ratiotilt_an.py → rs_ratiotilt_an.txt; 124 class comparisons in 12 files, every
  placebo ok). Means: every coset mean measured is at or below M's. Single flips at K = 10⁴: m = 0.670, 0.759,
  0.828, 0.846, 0.880, 0.947, 0.985, 0.996, 0.999 for n = 2, 3, 5, 6, 10, 30, 100, 300, 1000 (intervals ± 0.001 …
  0.002); blocks 0.80–0.87; the unweighted random twist 0.90; weighted twists 0.96–1.00; mt:2:2:π 0.919, 0.940,
  0.954 at 10⁴, 10⁵, 10⁶. The far cosets of W4/W5 are not near indep's mean (0.69 of M's), so the user's estimate
  of 1.5–1.6 × M's relative variance does not arise. Relative variance: R_rel lies within about ± 0.2 of 1 almost
  everywhere while R_abs runs from 0.39 to 1.16; the absolute drops are the means' (R_abs ≈ m² R_rel): on every
  coset measured the energy is about its mean times one common random variable. Outcomes: K = 10⁴ 83 undecided,
  5 "pushes away" (blk:70:0.3 and blkr:50:0.3:0.25 in small, blk:50:1.0 in inter, two block pairs in kmap); 10⁵
  31 undecided, 1 "pins toward M" (wtw:0.25:rand:12:0.5); 10⁶ 4 undecided. Six of 124 at the 95% level is what
  chance gives, and none repeats across files (blk:50:1.0 +0.09 [−0.17, +0.21] in small, −0.28 [−0.77, −0.03] in
  inter; mt:2:2:π between −0.20 and +0.18 over the files). Thresholds K* for the upper ends mostly 2·10⁵ … 10⁶, up
  to 10⁷. Single flips: no fit (no lower end above 0). By the rule: undecided, no sign either way, and the errors
  still allow pinning from K ≈ 10⁵–10⁶. (a) b(c)/b(M) on the five cls cosets (K = 10⁴): 0.86 (mt:2:2:π), 0.55
  (a_2), 0.78 (a_6), 0.59 (blk:50:1.0), 1.01 (unweighted random twist): none above M's. (c) The mean shifts of
  single flips follow |a_n| = 0.48 n^{−0.96} over n = 2 … 1000 (all significant; ln m(π/2)/ln m(π) = 0.64, 0.71,
  0.53 for n = 2, 6, 30 against 0.5); G = Σ a_n²/2 = 0.084 [0.080, 0.116], a convergent sum dominated by n ≤ 10;
  36K·G = 3.0·10⁴ at K = 10⁴, growing like K. So 2.0** as written fails: under the tilts Herbst needs, the
  quadratic term is 10⁴–10⁵ times what (A**) allows. Side result for test A: its absolute drops are mostly the
  mean's, 1 − m² ≈ 1.93 n^{−0.96} (precise), not 0.85 n^{−0.48}; with that law the self-consistent n₁ of 2.0* is
  13–22, 440–800 and 1.4–2.7·10⁶ at K = 10⁶, 10⁸, 10¹² (s₀ = 1.6–3.3·10⁻⁵, m̄ = ½), r ≈ 1.1–1.3, 2.1–2.3,
  4.3–4.5: still a power of K, b still like ln K, about 0.24 per e-fold instead of 0.57. Reading: both forms lose
  one log. 2.0* loses it through the energy-level tilt (coset means fall from M like 1/n per coefficient, so the
  tilt pins defects up to n₁ ~ K/log²K) together with step 1's Selberg-type growth on those cosets (test Z); 2.0**
  loses it through ∇log P, which is O(1) because small coefficients move the coset mean by tens of percent.
  Caveat (rule): the variance form of the tilt is the small-λ one; near λ = 2/b each coset is weighted by its
  large-deviation rate at level y, which affects 2.0*'s pinning but neither (c) nor test Z.
- Rule H at K = 10⁶, the verdict (server, 32 configurations, seeds 8300–8331; all 64 files sha256-checked against
  server2/sha_1e6.txt; rs_hmcsum_an.py over 10⁴, 10⁵, 10⁶ → rs_hmcsum_an_H6.txt). Phase-only intercepts at 10⁶:
  hm:16 −0.011 ± 0.035, hm:128 +0.014 ± 0.026, mult −0.001 ± 0.027 → H1 within; paired against indep +0.086 ±
  0.077, +0.105 ± 0.077, +0.100 ± 0.072 → same (indep's own −0.100 ± 0.068). Fiber metric: hm:16 −0.027 ± 0.044,
  hm:128 −0.011 ± 0.040 → H3 within. H2 over the three K: slopes per decade hm:16 +0.009 ± 0.020, hm:128 −0.005 ±
  0.018, mult +0.018 ± 0.019 → not growing; H3's trend hm:16 −0.012 ± 0.027, hm:128 +0.004 ± 0.030 → not growing.
  The K/H⁴ fits have β consistent with 0 (reported). Phase-form slopes per 10⁴ pieces at 10⁶: T^K 0.029 ± 0.003
  (window 2.7: the exact atoms, 0.10 → 0.45 → 2.7 from 10⁴ to 10⁶), hm:16 0.0065, hm:128 0.0008, M 0.0007 ±
  0.0006. The program-form head at 10⁶ for T^K is 4.11, 11.6, 39.2 at 10⁵, 3·10⁵ pieces and the window, against
  0.18, 0.89, 2.69 in phase form: 2.0*'s (v′) numbers (4.35, 12.0, 40.8) were modulus derivatives, and the
  phase-only intercept is known to ± 0.07, not ± 0.51. So the atom-free cross-piece part of (A*) is about 0 on T^K,
  the head-multiplicative cosets and M, flat from 10⁴ to 10⁶. This part of the bridge holds; what loses the log
  is the within-piece part on the cosets the tilt reaches (tests Z, RT).
- Rule 4 review: route_map.md §8 (user agreed to trigger it). New testable point there: in M's prime coordinates
  the local Euler-product amplitude may cancel from a zero's sensitivity (a prime move is Σ_j f(p)^j p^{−js}
  F_{K/p^j}(s), which scales with |P| at a zero; a single-coefficient move i a_n n^{−s} does not).
- User's two points for that test (pasted, checked against Lemma 2.0). (1) Judge b·V, not r alone. Lemma 2.0's
  second term is 6(b/n_z)·d·log(c₀/r): LSI constant 1 per circle, tensorized, the same in any coordinates of a
  torus; d the dimension, r the RMS radius per coordinate. On M in prime coordinates d = π(K) + 1 ≈ K/ln K, so
  the quantity is r_F·d/K (times log(c₀/r_M)/log(c₀/r)): a b growing like ln K is absorbed by the dimension.
  E_MΦ̃ = P(0) is 0.96 per zero against indep's 0.82, flat from 10⁴ to 10⁵ (test Z's files), so (B) holds on M
  with a constant. The radius per prime coordinate is open (a prime move turns 1 + ω₂(n) coefficients per n, but
  small-prime moves barely move zeros); it enters only through log(c₀/r). Toy (incoherent parts): Σ_p |∂_{ψ_p}Φ|²
  ≈ Σ_n g_n² Σ_{p|n} v_p(n)², a factor of about log log K over single coordinates, against a dimension about
  ln K smaller. (2) Expect log log growth: for p = K^{1−u}, F_{K/p} carries only P_{≤K^u}; the missing part has
  log-variance about ½ log(1/u), so E[1/|P_miss|²] ≈ 1/u, weighted by du/(1 − u): ∫ du/u ≈ log log K. So fit flat,
  ∝ ln ln n₁ and ∝ ln n₁ (at K = 10⁴ ln ln n₁ runs 1.02 … 2.22), and bin the prime-direction energy by
  u = log(n₁/p)/log n₁ to look for a 1/u end.
- Step 1's ratio in multiplicative coordinates, test F, rule written before the run: rs_fibscan.py, K = 10⁴ whole
  window (t = 628337400), 32 configurations (seeds 8520–8523 × 8), local, 4 processes × 2 threads; bases indep,
  hm:16, hm:64, hm:256, hm:1024, hm:2048, hm:4096, mult. Head n ≤ n_h (n_h = n₁ for hm:n₁; K for mult, and for
  indep as the control): per-piece amplitudes Z_n^J = c_n A_n^J as in rs_hmcsum.head_parts; single-coordinate
  head energy in program form |Z_n|² and phase form 2(Im Z_n)²; fiber head energy in phase form over the
  directions θ₀ (u_n = 1) and ψ_p (u_n = v_p(n), p ≤ n_h), summed sparsely over multiples, kept per prime; the
  incoherent toy Σ_n (1 + ω₂(n))·2(Im Z_n)², ω₂(n) = Σ_{p|n} v_p(n)², kept per prime. Within energies:
  single = diag_all − head_prog + head_phase, fiber = diag_all − head_prog + fiber_phase (the tail n > n_h in the
  program's form, as rule H); ρ = within/PE; r_X(base) = mean ρ_X(base)/mean ρ_single(indep), paired bootstrap
  95% (2000). Judged and reported: (F1) the shape of r_F over n₁ = 16, 64, 256, 1024, 2048, 4096 and K (M):
  weighted fits flat, a + c ln ln n₁ and a + c ln n₁, χ² and p of each; "flat" if the flat fit has p ≥ 0.05;
  "log log" if flat has p < 0.05, the ln ln fit p ≥ 0.05 and the ln fit p < 0.05; "log" the reverse; "log log
  or log" if both fit and flat does not; else "none"; the same without M. (F2) r_single over the same n₁ (check
  against the old scan's 0.43 + 0.275 ln n₁, head 128). (F3) R_bV = r_F·d/K, d = 1 + π(n₁) + K − n₁ (M:
  1 + π(K)), against T^K's own 1; the radius factor left out. (F4) The toy: measured fiber head over the toy per
  base; indep's should be near 1. (F5) For M: the prime-direction energy in bins of u = log(K/p)/log K (width
  0.05) per unit u, and the slope of log E(u) against log u over u ≤ 0.3 (about −1 for a 1/u end). Prediction
  written now: r_F(M) well below r_single(M) ≈ 3.3 if the amplitude cancels; F1 flat or log log; the toy ratio for
  M well below 1. Analysis rs_fibscan_an.py.
- Test F, the verdict (rs_fibscan_an.py → rs_fibscan_an.txt; 32 configurations, no errors; unit = indep's mean
  ρ_single, 1112.8). r_single / r_F / r_toy: indep 1.000 / 3.730 / 4.962; hm:16 1.271 / 1.304 / 2.157; hm:64
  1.585 / 1.440 / 3.722; hm:256 1.929 / 1.484 / 5.881; hm:1024 2.342 / 1.453 / 8.863; hm:2048 2.536 / 1.396 /
  10.565; hm:4096 2.751 / 1.306 / 12.516; M 3.263 [3.170, 3.364] / 1.155 [1.115, 1.198] / 16.401. (F1) r_F over
  n₁: flat, ln ln and ln all rejected (p ≤ 4·10⁻²⁵ with M, ≤ 6·10⁻¹⁰ without): "none" both ways. The shape is a
  hump, 1.30 at n₁ = 16, 1.48 at 256, 1.155 at M; with M both slopes are negative (−0.094 ± 0.023 per ln ln n₁,
  −0.025 ± 0.004 per ln n₁). (F2) r_single without M: "log", (0.512 ± 0.039) + (0.264 ± 0.007) ln n₁, p 0.31
  (the old scan: 0.43 + 0.275 ln n₁); with M "none", M above that line (3.26 against 2.94). (F3) R_bV = r_F·d/K:
  M 0.142 [0.137, 0.147] (d = 1230); hm:16 … hm:4096 1.30, 1.43, 1.46, 1.33, 1.15, 0.85 (the independent tail's
  coordinates dominate d). (F4) fiber head over toy: indep 0.752 [0.737, 0.767], not near 1 as the rule expected;
  hm:16 … hm:4096 0.380, 0.234, 0.160, 0.116, 0.101, 0.088; M 0.070 [0.069, 0.072], 0.093 of the control's. (F5)
  M's prime-direction energy per unit u: 0.28–0.33 for u < 0.35, flat (slope +0.008 [+0.004, +0.012] over
  u ≤ 0.3, against −1 for a 1/u end); it rises toward small primes (0.44 at u ≈ 0.47, 0.90 at 0.72, 7.5 at p = 2).
  Sum over u 0.967, θ₀ 0.187. Prediction: r_F(M) well below r_single(M) — yes; F1 flat or log log — no ("none",
  a hump); M's toy ratio well below 1 — yes.
- Test F, post-hoc (not in the rule; rs_fibscan_post.py → rs_fibscan_post.txt). (1) The hump is hm's independent
  tail: r_F = tail (n > n₁, single coordinates, the same as in r_single) + θ₀ + primes, with tail 0.78, 0.74, 0.65,
  0.48, 0.37, 0.23, 0 and fiber head 0.52, 0.70, 0.84, 0.97, 1.03, 1.08, 1.155 for n₁ = 16 … 4096, M (single head
  0.49 … 3.26). So F1 does not isolate M's K-trend. (2) The control's deficit is θ₀ (measured/toy 0.233; primes
  0.882). Every direction u has zero shift (Σ u_n Im_n)/D with the common slope D = Σ_m ln(K/m) Im_m, and the
  energy is dominated by small |D|, so a direction keeps its part orthogonal to ln(K/n); for u = 1 that is
  1 − 3/4 (weights 1/n). Together about 0.74 expected. (3) In M, θ₀'s shift is 1/v (v the phase velocity, |F|
  cancels), and the prime-direction energy sits at small primes: p = 2 holds 39%, p ≤ 7 67%, p ≤ 100 83%; per prime
  E_p/θ₀ = 2.01, 0.83, 0.37, 0.23, 0.13, 0.11 for p = 2 … 13, i.e. κ_p/(p − 1) with κ_p = 2.0 → 1.3. That is the
  Euler-factor picture: turning ψ_p multiplies F by 1 + i g_p δ, g_p = f(p)p^{−s}/(1 − f(p)p^{−s}), E|g_p|² =
  1/(p − 1), so the shift is about Im(g_p)/v and |F| drops out (for p near K the short F_{K/p} has no such link:
  ratio 1 at u < 0.05). Large-prime end: E(u → 0) ≈ r_single(M)/ln K ≈ 0.275 + 0.43/ln K (0.32 at 10⁴, measured
  0.31), stable in K. Then r_F(M) ≈ θ₀ (1 + κ Σ_{p≤K} 1/(p − 1)), κ = 1.6 at 10⁴: if θ₀ and κ stay, +3% at
  3·10⁴ and +6% at 10⁵ (∝ ln K would be +25%); R_bV falls like ln ln K/ln K. (4) Tilt proxy across the 32
  configurations of M: corr(ln ρ, ln PE) +0.27 single, +0.05 fiber (PE's cv 1%: weak). Open: M's K-trend, the
  radius factor in V, the ratio where the tilt puts its mass.
- User (pasted, with "可能不严谨"): agreed to rule, kernel, then the K-trend; F5 shows the 1/u worry used "F ≈ the
  Euler product over all primes" too far (primes near K do not enter F as factors) — agreed. Three points, checked:
  (1) compute the power first; the decisive quantity is R_bV with the radius factor, the r_F models secondary —
  agreed, with two corrections below (the radius factor is a known function of K; Q decides only when it moves).
  (2) tilt: top 5% by PE from a cheap pool — the scale fits at 10⁴ (below) but not at 10⁵. (3) tolerance instead
  of bitwise — agreed, but 1e-12 is too tight: the kernel's phase x ln n reaches 4.6·10⁵ at K = 10⁴ (5.8·10⁶ at
  10⁵), so either method carries about 1e-10 (1.3e-9) of rounding in the phase, far above log₂K·ε ≈ 3e-15.
- Rule FK, written before the run: M's within-piece ratio in prime coordinates against K, and the tilt.
  Kernel: rs_fibcore.fib_bins_rec, n^{y−ix} = (n/q)^{y−ix} q^{y−ix} over the smallest prime factor q (exp for
  primes only); driver rs_fibK.py (same outputs as rs_fibscan.py). Check (rs_fibK_check.py, not registered): seed
  8520's configuration 0, all eight bases at K = 10⁴, against the exp kernel and the saved F values, relative
  tolerance 1e-7 on every total and on the per-prime arrays (relative to their sums); mpmath (30 digits) spot check
  of Z_n in three bins of M, both kernels expected within 1e-9.
  Runs (bases indep and mult, configuration seed·1000 + k, local 4 processes × 2 threads, a run over 20 min goes
  to the server after asking): K = 10⁴ 32 more (seeds 8524–8527 × 8; with 8520–8523 64 in all); K = 3·10⁴
  (t = 5654900000) 16 (8530–8533 × 4); K = 10⁵ (t = 6.283186564·10¹⁰) stage 1 4 (8540–8543 × 1), stage 2 4 more
  (8544–8547) if stage 1's spreads alone (not its means; rs_fibK_power.py) project ln(1.25/1.06)/SE(g) < 3.61.
  Power (test F's spreads; zsplit for the K-scaling): per configuration 5.6% for M's ρ_F and 8.9% for indep's
  ρ_single at 10⁴ (the unit dominates); zsplit's spreads fall about ×0.35–0.4 per decade (indep 10.9, 5.0, 3.8%;
  M 2.1, 1.3, 0.8% at 10⁴, 3·10⁴, 10⁵). With g = ln(r_F(10⁵)/r_F(10⁴)), separating +6% from +25% at 95% with 95%
  power needs SE(g) ≤ 0.0457. With 64 configurations at 10⁴ (SE 0.013), 4 at 10⁵ give 3.1 SE if the spread does
  not shrink (not enough), 5.6 SE if it halves; 8 give 4.2 SE without shrinking.
  (D), decisive: Q = R(10⁵)/R(10⁴) with R(K) = r_F(K)·(n_z,T/n_z,M)·V_M/V_T, the second term of Lemma 2.0*'s C
  on M against T^K's (6bV/n_z). V_T: T^K's weighted box r_n = r√(n/K) (remark (iii)); V_M: M's box
  r_p = 0.66 r√(p/K), r_θ₀ = 0.02 r/√K, whose image lies in T^K's box for every n ≤ K (max ratio 0.9971,
  rs_fib_volume.py), so T^K's (C*) gives M's at every target on M; r = 0.25/α. V_M/V_T = 0.14295, 0.12531, 0.11073
  at 10⁴, 3·10⁴, 10⁵; the radius factor over d_M/K is 1.162, 1.158, 1.154, nearly constant, so R's trend is r_F's
  times a known fall: R rises only if r_F grows by more than 29% from 10⁴ to 10⁵ (14% to 3·10⁴). Bootstrap 95%
  (2000, configurations resampled within each K and base). Outcomes: "falls" (upper end < 1): b·V on M shrinks
  with K in this proxy, the "不涨" branch of route_map.md §8 in its b·V form; "grows" (lower end > 1): veto,
  prime coordinates do not save the log; else "flat or undecided". Caveat written now: Q decides only when it
  moves; with r_F ∝ ln K, Q ≈ 0.97, and no finite run decides boundedness (ln K and K^{0.1} differ by 1% over the
  decade). Also Q(3·10⁴).
  (S), secondary: r_F(K) at the three K; weighted fits flat, a + c ln ln K, a + c ln K; g with its interval
  against ln 1.06 (the Euler-factor picture with κ and θ₀ fixed) and ln 1.25 (∝ ln K); θ₀(K), κ(K) =
  Σ_p E_p/(θ₀ Σ_{p≤K} 1/(p − 1)), E_p/θ₀ for p ≤ 13, the u-profile; r_single(M) for reference; n_z,T/n_z,M.
  Analysis rs_fibK_an.py.
  (T), tilt, at 10⁴ only: λ_max σ_PE = 2σ_PE/b is 1.97 for M (σ_PE = 1264, b = ρ_F = 1285; indep 3.84), so near
  λ = 2/b Herbst's tilt moves PE by about 2σ and the top 5% (mean +2.06σ) sits where it puts its mass; at 10⁵ the
  same estimate gives about 4.5 (σ_PE grows like √n_z, b like m), beyond a sample's top 5%, so (T) checks one K.
  Pool: 1000 M configurations, zeros and PE only (seeds 8600–8603 × 250); then the top 50 by PE and 50 uniformly
  random from the pool (numpy default_rng(1706)), fiber quantities for both. T = (Σ within/Σ PE)(top) / (the same)
  (random), bootstrap 95%; also the top group's PE and n_z excess. "No rise" if T's upper end < 1.05; "rise" if
  its lower end > 1; else undecided. Analysis rs_fibK_tilt_an.py.
  Predictions written now: r_F +3% at 3·10⁴ and +6% at 10⁵; Q(3·10⁴) ≈ 0.90, Q(10⁵) ≈ 0.82, "falls"; κ and
  θ₀/unit within 5% of 10⁴'s (1.59, 0.187); E(u → 0) ≈ 0.275 + 0.43/ln K (0.317, 0.312); T ≈ 1, "no rise".
- Rule FK, the kernel check (rs_fibK_check.py → rs_fibK_check.txt): the exp copy equals test F's saved values
  exactly (all eight bases, seed 8520's configuration 0); the recurrence kernel differs by ≤ 2.9e-12 on the totals
  and ≤ 1.1e-12 per prime: pass at 1e-7 (the user's 1e-12 would have flagged the totals). mpmath (30 digits) in
  three bins of M: both kernels within 6e-13, 3e-11, 3e-11 of Z_n (relative to the bin's max |Z|), growing with x
  as the phase budget says. Speed: rec 1.9 × exp; a vectorized form (rs_fibcore.fib_bins_vec, the same recurrence
  with the points of a bin as the inner index, fastmath) equals rec within 1.9e-16 and runs 3.7 × exp; rs_fibK.py
  with it reproduces F's configuration within 2.9e-12 (per prime 4.2e-13). Used for all FK runs. One
  configuration at 10⁵ (indep and M) would take about 22 min alone, so the 10⁵ runs go to the server if the user
  agrees; there stages 1 and 2 run together (fixed n = 8, which the power calculation covers without the shrink
  assumption). Written before any 10⁵ data exists.
- Rule FK, addendum before any 3·10⁴ verdict or 10⁵ data (written after the 10⁴ extra run): the user's server budget
  is short, so 10⁵ (seeds 8540–8547 × 1, both stages at once) runs locally overnight, 4 processes × 2 threads (user:
  run while asleep); the tilt check runs before it. Concurrent timings: 10⁴ 30 s per configuration (indep and M),
  3·10⁴ about 390 s (indep 172 s), so 3·10⁴ takes about 26 min and 10⁵ several hours. Driver fix (smoke test): an
  empty configuration list now leaves a done = 0 file. Found in the 10⁴ extra run: indep sd 8526002 has
  ρ_single = 4916 (median 1124); 79% of it is one piece (bin 3634) holding a three-zero cluster — a complex pair at
  y = ±0.0755 and a real zero 0.051 away (mean spacing 0.55), slopes 0.23 and 0.14 against a median of 30 — whose
  X_J is only 6.3 × the median piece while its within energy is 9·10⁶ X_J (median 260 X_J). This is step 1's open
  case (c) (clusters of three or more zeros, within_piece.md §5), not a kernel effect (the fiber energy of that
  configuration is 7 × typical too). With it the 10⁴ unit moved from 1113 (32) to 1171 (64) and r_F's interval
  widened to [0.97, 1.16]; M's 64 configurations have no such event (max 1.2 × median). So one cluster in eight
  configurations can swing Q. Added (D′), secondary: Q with each base's configurations above 2 × that base's
  median at that K dropped (count reported), and the medians' Q; D stays decisive, D′ says whether a verdict rests
  on cluster events.
- The cluster of indep sd 8526002 (user: test whether case (c) is the energy's definition; if a holomorphic weight
  — the residue form W_J = (1/2πi)∮ w(z − c_J) F′/F dz — removes the 9·10⁶ X_J, fix it in the definition and check
  B5; if not, a rare-event argument is needed). rs_cluster_an.py → rs_cluster_an.txt. The current weight is
  G_J(Re ρ)·w_cut(L Im ρ)·e^{iLρ} (rs_bigk_grad._W_pieces), not holomorphic, and the cluster's complex pair sits in
  the taper (L|Im ρ| = 1.47, taper 1 … 2). The cluster is four zeros: real zeros at 18221.037 and 18221.228 and the
  pair 18221.177 ± 0.0755i between them, slopes 0.65, 0.14, 0.23 (median 30). Holomorphic variant (the cos² piece
  weight continued to complex z, no taper inside the band |Im| < 2/L): the piece's within energy falls only 46%
  (3.2·10⁸ → 1.7·10⁸); X_J rises 3.4 × (the pair no longer tapered), so within/X_J goes 9.1·10⁶ → 1.5·10⁶, still
  3900 × the median piece (378; 260 before). Inside the cluster the per-zero terms now partly cancel (|Σ|/Σ|·|
  0.07–0.36, against 0.76–0.93 with the taper), but the net is still 800–3800 times a typical zero's term: the
  integrand al(z) e^{±iθ(z)} n^{∓iz} changes on the scale 1/(L + θ′ ∓ ln n) ≈ 0.035–0.1, the cluster spans
  0.07–0.19, so the residue sum is not small. The merger bound (Lemma C) needs a cluster well inside 1/L; this one
  is at 2–6/L with Z small around it. Verdict by the user's criterion: not removed, so case (c) needs a rare-event
  argument; the holomorphic form cures only the coalescence limit. Its cost here: without the taper, complex zeros
  below the line weigh up to e² ≈ 7.4; PE rose 85% in this configuration and 5% of the pieces changed their within
  energy by more than 45 ×. B5 itself sees only ζ's real zeros with the windows φ_j, where both forms agree, so the
  choice is internal to the model.
- Rule FK, interim at 3·10⁴ (rs_fibK_an.py on 10⁴ 64 + 3·10⁴ 16 configurations, no errors; the verdict waits for
  10⁵): r_F 1.084 [0.972, 1.165] at 10⁴ (unit 1170.6, carrying the cluster configuration) and 1.216 [1.180, 1.252]
  at 3·10⁴; R 0.1255 → 0.1232; Q(3·10⁴) = 0.98 [0.90, 1.10], "flat or undecided" (predicted 0.90). (D′): the
  cluster configuration is the only one dropped (indep at 10⁴, 4.41 × its median); Q trimmed 0.932 [0.898, 0.966]
  and Q of the medians 0.934 [0.887, 0.991], both "falls". With the unit trimmed, r_F grows +6.4% (lnln predicted
  +3%, ∝ ln K +11.9%); the registered g, +12.1% [+3.4%, +26%], carries the 10⁴ outlier. Split: θ₀/unit 0.186
  (trimmed) → 0.197, κ 1.579 → 1.534 while Σ 1/(p − 1) 3.256 → 3.368, so the prime part κΣ stays (5.14 → 5.17) and
  the growth is θ₀'s; E_p/θ₀ for p = 2 … 13 within 3%; E(u < 0.05) 0.323 (predicted 0.317). Unit-free: M's b V/n_z
  44.7 → 41.5 (−7%), T^K's 338 (trimmed) → 337.
- Rule FK, run note (written before any 10⁵ analysis): Windows Update restarted the PC at 07:01 (MoUsoCoreWorker,
  event 1074 at 06:59:28, "Service Pack (planned)"); it came back at 14:14 and restarted once more at 14:15
  (TrustedInstaller). The tilt check had finished at 04:28 and five 10⁵ configurations were saved (8540–8543 at
  05:45–05:47, 8545 at 06:58). 8544, 8546 and 8547 had finished indep at 06:23 (printed; the file is written per
  configuration, so not saved) and were about 2300 s into M, which takes 2440–2500 s. They are re-run with the same
  seeds, code and settings; their indep lines must reproduce the printed values. n = 8 stays fixed: the verdict waits
  for all eight, and an interim on the five is reported as an interim and changes nothing in the plan.
- Rule FK, tilt check (rs_fibK_tilt_an.txt; the rule's verdict): pool of 1000 M configurations at 10⁴ (PE only; PE
  mean 120279, sd 1249, cv 1.0%); top 50 by PE at +2.04 sd, random 50 (default_rng(1706)), union 96. T = (Σ within /
  Σ PE)(top) / (same)(random) = 1.010 [0.995, 1.025], "no rise" (upper end < 1.05), as predicted (T ≈ 1); the
  single-coordinate ratio 1.009 [1.001, 1.018] for reference. The top group's within energy is 3.0% higher and its PE
  1.9% higher, n_z equal (1.0007). λ_max σ_PE = 2 sd/b = 1.98 (b = ρ_F of the random group, 1262): the top group sits
  at the tilt's full scale at 10⁴; at 10⁵ that scale is about 4.5 σ, which this check does not reach.
- Rule FK, interim at 10⁵ (five of eight configurations; rs_fibK_an.py → rs_fibK_an_1e5i.txt, no errors): r_F 1.295
  [1.253, 1.339], R 0.1160 [0.1113, 0.1207] (V_M/V_T 0.11073, n_z ratio 0.8084). D: Q(10⁵) = 0.924 [0.846, 1.042],
  "flat or undecided" (predicted 0.82). Most of the interval is the 10⁴ denominator: R(10⁴) = 0.1255 [0.1124, 0.1350]
  carries the cluster configuration, and with R(10⁵) held at 0.1160 Q would still span [0.859, 1.032]; for D to read
  "falls" the three missing configurations would have to pull R(10⁵) below about 0.112. (D′): nothing dropped at
  10⁵ (max/median indep 1.06, M 1.03); Q trimmed 0.877 [0.841, 0.914] and Q of the medians 0.891 [0.828, 0.941], both
  "falls". Trimmed R 0.1322 → 0.1232 → 0.1160; unit-free, M's b V/n_z 44.7 → 41.5 → 38.9 against T^K's 338
  (trimmed) → 337 → 335. S: g = +19.4% [+9.4%, +34.6%] as registered (+13% against the trimmed 10⁴ unit); flat
  rejected (χ² 16.0, 2 dof, p 3·10⁻⁴), lnln and ln both fit (p 0.47, 0.39). Split: θ₀/unit 0.186 (trimmed) → 0.197
  → 0.209, κ 1.579 → 1.534 → 1.496 while Σ 1/(p − 1) 3.256 → 3.368 → 3.478, so κΣ 5.14 → 5.17 → 5.20 and the growth
  is θ₀'s; the prediction (κ and θ₀/unit within 5% of 10⁴'s) fails at 10⁵ (κ −5.9% from 1.59, θ₀ +12%). E_p/θ₀ for
  p ≤ 13 is 3.5–5.3% below 10⁴'s; shares p ≤ 7 0.663 → 0.642 → 0.625. E(u < 0.05) 0.343 (predicted 0.312).
  measured/toy 0.073 → 0.063 → 0.054.
- Rule FK-M and diagnostics P, G (the user's reviewer, three suggestions; written after the interim on five 10⁵
  configurations, before the other three — 8544, 8546, 8547, re-run on the rented server — and before any per-piece
  data exist). D, D′ and S stay as registered; these are added tests, not replacements.
  (M) M-only decisive quantity, a separate test: X(K) = b_M V_M / n̄_z,M, b_M = mean ρ_F(M) over M's configurations
  at K, V_M from rs_fib_volume, n̄_z,M the mean zero count. It is Lemma 2.0's own term (C = 3C_B + 6 (b/n_z) V, so
  the bound needs 6X ≲ C); T^K enters R only as the old route's unit, and that unit carries indep's case (c) tail
  (the 10⁴ cluster configuration). Q_M(K) = X(K)/X(10⁴), bootstrap 95% (2000, M configurations resampled within
  K): "falls" if the upper end < 1, "grows" if the lower end > 1, else "flat or undecided"; decided at 10⁵ on
  all eight. Secondary: X′ = b_M V_M / mean PE (against (B)'s mean). Not blind: X = 44.7, 41.5 and 38.9 (five of
  eight) are known; only the three configurations and the interval are new. Prediction: Q_M(10⁵) ≈ 0.87, "falls".
  Limit: M's 64 + 16 + 5 configurations hold no cluster event (max/median ≤ 1.21), which bounds how often one
  occurs, not whether; case (c) needs its own argument for M as for T^K.
  (P) θ₀ per piece (suggestion 2), after two corrections. (i) The 0.186 → 0.197 → 0.209 that fit √ln K are
  θ₀/unit, divided by T^K's unit, which itself grows 1111 (trimmed) → 1226 → 1351. In M's own units, mean FTH/PE
  is 207 → 242 → 282 (+36% over the decade) and its share of M's fiber energy is flat, 0.163 → 0.162 → 0.161: the
  whole fiber energy grows (ρ_F(M) 1269 → 1491 → 1750, +38%) and θ₀ with it, as E_p ≈ κθ₀/(p − 1) with κΣ flat
  says. (ii) θ₀ moves an isolated zero by −δ/v (v the phase velocity there), but the one-point Kac–Rice mean of 1/v²
  over zeros diverges logarithmically (crossings with velocity v have density ∝ |v| as v → 0). The measured θ₀
  energy is finite because inside a piece the smooth weight cancels the 1/v terms of a near-collision pair (no
  singular term for pairs, found before), so the Kac–Rice quantity is the pair-corrected (two-point) one, and what
  the pair correction leaves is clusters of three or more: case (c). Run: M only, the stored configurations
  10⁴ 8524 c0–c3, 3·10⁴ 8530 c0–c1, 10⁵ 8540 c0 and 8541 c0, with a per-bin output (rs_fibpc.py: fib_bins_vec with
  the five accumulators indexed by bin; per-bin sums must equal the stored totals within 1e-7). Per bin b: n_b zeros
  (points/2), X_b = |W̃_b|² (the cluster script's convention, piece J = b), θ₀_b, fiber F_b = θ₀_b + FPR_b
  (+ DIAG_b − HPROG_b). Per K: the global Σθ₀_b/Σn_b; over bins, the median and the 90/99/99.9% quantiles of
  θ₀_b/n_b; the share of Σθ₀_b in the top 1% and 0.1% bins; the same for θ₀_b/X_b (median also X-weighted) and
  for F_b; and the reviewer's share θ₀_b/F_b (mean, median). Reading on θ₀_b/n_b, G = global log growth and m =
  median log growth from 10⁴ to 10⁵: "bulk" if m ≥ (2/3) G, "tail-driven" if |m| < ln 1.05 while G > ln 1.2,
  else "mixed". Prediction: bulk; the share θ₀_b/F_b flat in mean and median.
  (G) Tilt by regression (suggestion 3): at 10⁴ every M configuration with a fiber energy (64 base + 96 tilt =
  160), ρ_F,k/ρ̄_F against z_k = (PE_k − pool mean)/pool sd (the pool of 1000); OLS slope β per σ, bootstrap 95%
  (2000, configurations), T(λσ) = 1 + β λσ at λσ = 1.98 (10⁴'s scale, against the direct T = 1.010) and at
  10⁵'s scale (about 4.5, recomputed as 2 sd(PE)/b from the eight 10⁵ configurations); a quadratic term as a
  curvature check; the same fit on 3·10⁴ (16) and 10⁵ (8) for the sign of β only. At 10⁵'s scale: "no rise" if
  the upper end < 1.05, "rise" if the lower end > 1, else "undecided". A model extrapolation: it assumes
  E[ρ_F | z] linear out to 4.5σ (the data reach about 3σ) and 10⁴'s slope per σ at 10⁵; it does not replace a
  direct check. Prediction: β ≈ +0.005 per σ, T(4.5σ) ≈ 1.02 with the upper end near 1.05, so "undecided".
  Long runs (suggestion 4): the driver writes a configuration only when both bases are done. The next long run
  writes after each base and, if a base takes more than about an hour, keeps a checkpoint inside it; not before
  the three server runs, which use the registered code unchanged.
- Rules FK and FK-M, verdicts (all eight 10⁵ configurations; 8544, 8546, 8547 re-run on the rented server with the
  registered code, sha256 checked: the server's 10⁴ validation against fibK_1e4_8524.npz[0] within 7.2e-10, and the
  three indep lines equal last night's prints — zeros exact, ρ_single, fiber and toy to the printed decimals; files
  in server2/dl/, sha256 in server2/sha_fibK.txt, last night's partial logs kept as fibK_1e5_<seed>_killed.txt).
  rs_fibK_an.txt, rs_fibK_M.txt, rs_fibK_tiltreg.txt, rs_fibK_pcan.txt, no errors.
  D: Q(10⁵) = 0.923 [0.847, 1.041], "flat or undecided" (predicted 0.82, "falls"); Q(3·10⁴) 0.98 [0.90, 1.10]; R
  0.1255 → 0.1232 → 0.1159. (D′): nothing dropped at 10⁵ (max/median indep 1.09, M 1.02); Q trimmed 0.876 [0.844,
  0.909] and Q of the medians 0.899 [0.834, 0.937], both "falls". So D's verdict rests on the one cluster
  configuration of indep at 10⁴ — the case D′ was added to show.
  S: g(10⁵) = +19.2% [+9.4%, +34.3%] (+13% against the trimmed unit): the predicted +6% outside, ln K's +25% inside;
  flat rejected (χ² 17.9, 2 dof, p 1.3·10⁻⁴), lnln and ln both fit (p 0.44, 0.36). θ₀/unit 0.209 [0.203, 0.215], κ
  1.492 [1.482, 1.503]: the prediction (both within 5% of 10⁴'s 0.187, 1.59) fails (+12%, −6%); E_p/θ₀ for p ≤ 13
  is 3.6–5.4% below 10⁴'s; E(u < 0.05) 0.343 against the predicted 0.312. In M's own units ρ_F(M) 1269 → 1491 →
  1750 (+38%), mean FTH/PE 207 → 242 → 282 (+36%), θ₀'s share 0.163 → 0.162 → 0.161.
  (M) X = b_M V_M/n̄_z,M: 44.71 [44.25, 45.25], 41.50 [41.15, 41.87], 38.88 [38.64, 39.16] (6X 268, 249, 233);
  Q_M(3·10⁴) 0.928 [0.914, 0.941]; Q_M(10⁵) = 0.870 [0.858, 0.881], "falls" (predicted 0.87); X′ 0.874 [0.862,
  0.885]. Lemma 2.0's second term on M falls over the measured decade: b_M rises 38% while V_M/n_z falls to 0.63
  (about 1/ln²K, as n_z ∝ K ln K and V_M ∝ π(K)).
  (G) β/a = +0.0051 [−0.0003, +0.0103] per σ over the 160 configurations (z −2.56 … +2.75), quadratic γ/a −0.0009
  [−0.0054, +0.0036]; at 10⁴'s scale (1.98) T = 1.010 [0.9995, 1.020], the direct check's value. 10⁵'s scale from
  the eight configurations is λσ = 5.88 (4.80 from five: the scale itself is uncertain by about a quarter, not in
  the interval); there T = 1.030 [0.9985, 1.060], "undecided" (predicted "undecided", T ≈ 1.02 at 4.5). β's sign
  at 3·10⁴ and 10⁵: +0.007, +0.004, both intervals across 0.
  (P) θ₀ per piece (M; 10⁴ 8524 c0–c3, 3·10⁴ 8530 c0–c1, 10⁵ 8540 c0 and 8541 c0, rs_fibK_pc.py; the per-bin sums
  equal the stored totals within 2.1e-11): θ₀ per zero, global 192.6 → 232.2 → 267.0 (+38.7%), median 23.2 → 28.0 →
  32.9 (+41.8%): "bulk" (predicted bulk). The tail keeps its shape: the top 1% of bins hold 0.324, 0.334, 0.334 of
  Σθ₀, the top 0.1% 0.096, 0.098, 0.107; q99.9/median 453, 477, 469. Per X_b the same (global +38.5%, median +39.1%,
  X-weighted +43%); the fiber energy F_b per zero, global +40.9%, median +46.3%. The reviewer's share θ₀_b/F_b: mean
  0.156 → 0.153 → 0.151, median 0.101 → 0.099 → 0.097, flat as predicted. So b_M's growth is the typical piece's, not
  a tail's: per zero, the median piece's gradient energy in M's coordinates grows about 40% over the decade (zeros per
  bin 12.5 → 13.9 → 15.4). Within a configuration the energy is heavy-tailed across pieces (mean/median ≈ 8) at
  every K; that is a different thing from the configuration-level tail of case (c).
  Predictions: hit Q_M (0.870 against 0.87), β (+0.0051 against +0.005) and G's "undecided", P's "bulk" and the flat
  share; missed Q (0.92 against 0.82), r_F's growth (+19% against +6%: the Euler-factor picture's ln ln K is wrong),
  κ and θ₀/unit within 5%, and E(u → 0) (0.343 against 0.312).
- b_M by Kac–Rice (user and reviewer agree: first b_M, case (c) only if the route stands). The reviewer's three
  points, checked before any Kac–Rice code exists:
  (3) V_M/n_z in closed form. V_M = π(K) c₁ + ½ Σ_{p≤K} log(K/p) + log(π√K/(b r)) exactly, c₁ = log(π/(0.66 r)) =
  3.0048 (the radius factor), so V_M/π(K) → c₁ + ½ = 3.505 (measured 3.593, 3.579, 3.566). n_z = K m, m the zeros
  per piece: the piece length λ = 2√(2π) is fixed in x and θ′ = ln K, so Riemann–von Mangoldt gives λθ′/π =
  1.596 ln K per piece, of which the band |Im| < 2/L holds κ = 0.853, 0.845, 0.838 (M; T^K 0.691, 0.684, 0.678).
  Hence V_M/n_z = (V_M/π(K))(π(K) ln K/K) π/(λκ) / ln²K; measured V_M/n_z · ln²K = 2.99, 2.96, 2.94, limit 2.196/κ_∞.
  (1) b ∝ m, not b → constant. The scaling (v/θ′ with a limit law, L/θ′ fixed) is plausible, but the within energy
  is quadratic in a piece's zero sums and m grows as ln K (12.5 → 13.9 → 15.4), so even with a converged local law
  b ∝ m (Lemma 2.0 already writes b ≈ 270 α² m). Measured: T^K's unit/m_T = 109.5, 109.0, 108.6, flat to 1%;
  β_M = b_M/m_M = 101.3, 107.2, 113.7 (+12% over the decade, local exponent about 0.5 in ln K), θ₀/m_M 16.5, 17.4,
  18.4. In these terms X = β_M V_M/K ≈ (c₁ + ½) β_M/ln K: bounded iff β_M = O(ln K), the same margin of about 0.5
  in the exponent. Two corrections to the heuristic: ½ Σ_{p≤K} (log p)²/p counts primes near K multiplicatively,
  which the truncated F does not (the reviewer's own earlier correction); and an O(1/ln K) correction of 10% cannot
  give +40% (b(10⁴) would be a third of its limit), but after the factor m only +12% is left to explain, and a
  pre-asymptotic correction of that size is plausible.
  (2) Exact moments do not see M. M fixes a₁ = 1 and has E c_n c̄_m = δ_nm, E c_n = 0 for n ≥ 2: its mean and
  covariance are those of T^K with a₁ = 1 (Z gets the deterministic 2 cos θ(x)). A Gaussian Kac–Rice with the exact
  finite-K moments therefore computes that Gaussian model, not M; M's further differences from T^K (band fraction
  0.84 against 0.68, PE per zero 0.956 against 0.818, fiber per PE 1742 against 5169 at 10⁵) come from a₁ = 1 and
  from the multiplicative structure beyond second order. Also the within energy is four-point (|W_J|² times the
  squared θ₀ derivative of W_J); a two-point Kac–Rice needs a decoupling — (W_J, D_J = ∂W_J/∂θ₀) treated as jointly
  circular Gaussian, Isserlis, so that only second moments enter, i.e. two-point functions of zeros with the mark
  1/v — which can be tested on measured pieces first.
  Plan (each step with its rule and prediction written before it runs): (a) measure on the existing zero code, M,
  T^K and T^K with a₁ = 1 at the three K: the law of v/θ′ at real zeros (above all near v = 0), the band density of
  complex zeros, and the decoupling; (b) Gaussian Kac–Rice with the exact moments, which must reproduce T^K's flat
  β ≈ 109 and the a₁ = 1 model's β; (c) M's local law (Euler factors for small primes, near-Gaussian large primes;
  finite K by Monte Carlo of (F, F′, F″) at points, no zero finding) in the same formulas, which must reproduce
  101 → 107 → 114, then the K → ∞ law for the extrapolation. Later the same frame (three- and four-point
  near-coincidences) for case (c)'s tail index.
- Rule KR (b_M by Kac–Rice; the user agreed to the three steps and asked for two additions, both written here, the
  first amended). Written before any step runs.
  Decisive output of the programme: the class of β_M = b_M/m at large K given by step 3's model — "bounded or
  (ln K)^γ with γ < 1" (X = β_M V_M/K → 0: bounded with margin) or "γ ≥ 1" (not established) — read only if it
  is the same for y = K^0.1, K^0.2 and K^0.3 (the split between Euler factors and the Gaussian part); otherwise
  "unreliable". γ comes from the model's β_M over K = 10⁴ … 10¹² (or its limit if it converges).
  Gates. Step 3's model counts only if at the three measured K it gives (i) the trend: β(3·10⁴)/β(10⁴) and
  β(10⁵)/β(10⁴) inside the measured 95% intervals 1.059 [1.042, 1.073] and 1.122 [1.108, 1.137], and (ii) the level
  within ±15% at each K (a decoupling bias measured in step 1 may be divided out if it is K-independent). Step 2's
  Gaussian model counts only if it passes the same two gates for T^K's θ₀ energy per zero per m (measured from the
  stored indep runs, 64, 16, 8 configurations) and for T^K with a₁ = 1 (measured in step 1).
  Step 1 (measurement; no verdict on b). Bases M, T^K and T^K with a₁ = 1 (indep with c₁ = 1), K = 10⁴ (seed 8524
  c0–c3), 3·10⁴ (8530 c0–c1), 10⁵ (8540 c0); for M these are the configurations whose per-bin θ₀ is stored, so the
  decomposition below is checked against them (relative 1e-6 on the sum over bins, 1e-4 per bin). Per real zero
  v = −Z′/Z̃ with Z̃ = 2 Im(e^{iθ}G), G(w) = Σ c_n n^{−iw} (the θ₀ rotation leaves the Riemann–Siegel remainder
  alone); reported: the law of v/θ′ (0.05 bins), P(|v|/θ′ < 0.05, 0.1, 0.2) and P(v < 0); per complex zero in the
  band, L|Im ρ| (0.1 bins) and the count per piece. Decoupling: from _Y's linear form, per bin b
  S_b = Σ_{J=b−1}^{b+1} (W̄_J T_{J,b} + W_J T′_{J,b}), and 2(Im S_b)² must equal θ₀_b. Gaussian model: the 18 real
  components of (W, T, T′) of a bin, zero-mean Gaussian with their empirical second moments (pooled over bins and
  configurations at each K and base). Measured over Gaussian for the mean of θ₀_b; for the tail without selecting
  on the outcome, the top-1% share and q99, q99.9 of θ₀_b; and the mean in two classes by a covariate, bins with and
  without a real zero of |v|/θ′ < 0.1. "Decoupling holds in the bulk" if the ratio for bins without such a zero is
  within ±15% at every K and K-independent within ±5%; the near-collision class and the tail are reported apart.
  Amendment to the reviewer's first addition (separate tests for ordinary bins and the top 1%, and the tail handed to
  case (c)): the top 1% of bins hold a third of θ₀ in every configuration at every K (0.32, 0.33, 0.33), so they are
  part of β_M, not a rare event. If the Gaussian decoupling fails there, those bins get their own treatment
  (conditioning on a near-coincident pair or triple, the same near-coincidence analysis that case (c) needs), but
  they stay in β_M and in the decisive output. Selecting the top 1% by θ₀_b itself would make any model fail there
  by construction, hence the tail test by share, quantiles and the covariate.
  On the second addition: at finite K, M's law is sampled exactly (Monte Carlo of M itself), so y enters only the
  K → ∞ model; at each y the split model must first pass the gates against the exact Monte Carlo at the three K.
  Predictions for step 1: T^K's law of v/θ′ is K-independent within 3% per bin (−1 … 2); M's P(|v|/θ′ < 0.1)
  grows with K (+5 to +15% over the decade), T^K with a₁ = 1 between M and T^K; the band's complex zeros per piece
  grow as ln K for all three; the Gaussian model is within ±15% of the measured mean without near-collisions and
  underestimates the top-1% share (measured/Gaussian > 1.2).
- Rule KR, step 1 (rs_kr1.py, rs_kr1_an.py → rs_kr1_an.txt; M, T^K and T^K with a₁ = 1 at 10⁴ (4 configurations),
  3·10⁴ (2), 10⁵ (1); no errors). The decomposition S_b = Σ_J (W̄_J T_{J,b} + W_J T′_{J,b}) reproduces the stored
  per-bin θ₀ of M within 2e-11 (10⁴) and 6e-11 (10⁵) per bin, 3e-16 on the sums; the main part 2 Re(e^{iθ}G) at a
  zero is 4e-4 … 2e-3 of Z̃ (the remainder), so v = −Z′/Z̃ is the θ₀ velocity.
  Law of v/θ′. M: P(|v|/θ′ < 0.1) 0.00299 → 0.00318 → 0.00338, < 0.2 0.01295 → 0.01406 → 0.01467 (+13% over the
  decade; every 0.05 bin with |v|/θ′ < 0.2 rises 11–18% at 10⁵), P(v < 0) 0.116 → 0.118 → 0.120, the 1% … 99%
  quantiles unchanged (−12.6 … 13.6). T^K: < 0.2 0.0169 → 0.0152 → 0.0170, near 0 no trend (per-configuration
  spread at 10⁴ 8%), but the per-bin prediction (within 3%) fails: up to 11% at v/θ′ = 1.85, 8 of 55 bins beyond 3
  Poisson se (one configuration at 10⁵). T^K with a₁ = 1: < 0.2 0.0159 → 0.0156 → 0.0170 (+7%), indistinguishable
  from T^K within the spread; a₁ = 1 changes nothing measurable (m, band fraction, θ₀ per zero per m). Complex zeros
  in the band per piece ∝ ln K: M 2.04 → 2.31 → 2.56, T^K 1.02 → 1.21 → 1.27, a₁ = 1 1.06 → 1.20 → 1.30 (+23–26%,
  ln K +25%), as predicted. θ₀ per zero per m: M 15.4 → 16.7 → 17.3, T^K 20.6 → 20.1 → 21.0 (stored runs: M 15.84
  → 16.64 → 17.56, ratio 1.109 [1.088, 1.130]; T^K 21.56 → 20.62 → 20.37, 0.945 [0.881, 0.995]).
  Decoupling (measured over Gaussian, bins without a real zero of |v|/θ′ < 0.1): M 1.204, 1.210, 1.180; T^K 1.387,
  1.423, 1.340; a₁ = 1 1.438, 1.361, 1.365. By the rule it does not hold in the bulk (level outside ±15% for all
  three), but the bias is K-independent within ±5% for all three (M within ±1.3%), so the gate's clause applies:
  steps 2–3 divide by it (M 1.198, T^K 1.38). Near-collision bins (2–2.6% of bins): M 0.95, 1.01, 1.10 of Gaussian,
  holding 7.4%, 9.1%, 10.9% of θ₀ (growing); T^K 17–20%. Tail: top-1% share measured/Gaussian M 2.09, 2.16, 2.14,
  T^K 2.6 (predicted > 1.2). So of M's +12.5% in θ₀ per zero per m, about 40% comes from the near-collision bins and
  60% from the others (+8%), and the small-v density moves with β_M (+13% against +12%) while T^K's does not.
  Exploratory (not in the rule): W is nearly Gaussian, E|W|⁴/(E|W|²)² = 2.04–2.10 (2 for complex Gaussian), and W
  taken as measured with (T, T′) | W by linear regression gives the same ratios: the excess of 18–44% is a W-dependent
  variance of T, a four-point effect.
  Predictions: T^K's law within 3% per bin — no (no trend near 0, but bins move up to 11%); M's small-v density +5 to
  +15% — yes (+13%); a₁ = 1 between — not resolved; complex zeros ∝ ln K — yes; Gaussian within ±15% in the bulk —
  no (−17% for M, −28% for T^K); top-1% share underestimated — yes.
- Rule KR step 2a (one point first, then two; the user's three additions, the first kept, the second and third
  amended; the user also withdraws v/θ′ ≈ 1 + N(0, ¼): on T^K the mean velocity is θ′ − ½ ln K). Written before
  any of its runs.
  (1) Decisive: whether β_M's growth per decade falls, not whether it is positive. A fixed +12.2% per decade is
  β_M ∝ K^0.050; then β_M/ln K has its minimum at ln K ≈ 20 (K ≈ 5·10⁸) and X grows after it. Two predictions
  for 10⁵ → 10⁶ and 10⁶ → 10⁷: ∝ √(ln K) gives +9.5% and +8.0% (√1.2, √(7/6)); a fixed rate gives the 10⁴ → 10⁵
  rate twice (β_M: +12.2%). Over 10⁴ → 10⁵ they give +11.8% and +12.2%, so the present data cannot tell them
  apart. Precision needed: SE ≤ 0.6% on each per-decade growth (95% interval ±1.2 points, half the 2.5-point gap
  at 10⁶), i.e. SE ≤ 0.4% on the quantity at each K.
  (2) The one-point quantity. Per zero the θ₀ sensitivity is (∂_θ₀Z/Z′)² = 1/v², and its one-point mean is
  infinite: crossings with velocity v have density ∝ |v| as v → 0, so ∫ |v| v⁻² dv diverges logarithmically; the
  θ₀ energy is finite only through the cancellation inside near-collision pairs. So the output is the law of v at
  zeros, not E[1/v²]: P_zeros(|v|/θ′ < ε) for ε = 0.05, 0.1, 0.2, 0.5, quantiles, P(v < 0), and the truncated
  means E[(θ′/v)²; |v|/θ′ > ε] for ε = 0.1, 0.2. The proxy for β_M is fixed now: P_zeros(|v|/θ′ < 0.2), with 0.1
  secondary. Not blind: on step 1's zeros it grew +13% over 10⁴ → 10⁵, and β_M/proxy moved −2.5%, +1.6% (0.1:
  within ±0.7%), with a per-configuration spread of 6–8%.
  Main tool, in place of the |Z| < ε window (which keeps about 1% of the points and so needs some 10⁸ points for
  the small-v class at 0.4%): the model's own zeros on short stretches — 500 pieces per configuration at a random
  place in the window, 20 pieces at each end dropped, real and complex zeros by Unit.zeros(complete), G at the real
  zeros by a type-3 NUFFT, v = −Z′/Z̃ — at K = 10⁴, 10⁵, 10⁶, 10⁷ for M (enough configurations for SE ≤ 0.4%),
  T^K at 10⁴ and 10⁶ as control. It needs neither the phase assumption nor ε, and it contains the Riemann–Siegel
  remainder and the places where |G| is small; its cost is per stretch, not per window. Alongside, at random points
  of the same stretches: the phase version (weight |v| at every point, v = θ′ + Im(G′/G)) and the user's Z version
  (weight |Z′| on |Z| < η rms Z, η = 0.01 and 0.02, Z and Z′ from the unit's interpolant, so with the remainder),
  both reported as laws of v and compared with the stretches' zeros; they are needed only beyond 10⁷.
  (3) Gate kept: β_M/proxy (β_M from the stored runs, proxy from the stretches) within ±3% at 10⁵ against 10⁴;
  if it fails, the proxy speaks only for the part of β_M outside near-collision bins. Passing is necessary, not
  sufficient: the near-collision bins' share of θ₀ grows (7.4% → 10.9%), so the pair part's weight changes.
  Decisive output: the proxy's growth per decade g₅ (10⁴ → 10⁵), g₆, g₇ from the stretches, SE by configuration
  bootstrap. "Falling" if g₆ and g₇ are both more than 2 SE below g₅ and g₇ is not above g₆ by more than 2 SE;
  "fixed rate" if both are within 2 SE of g₅; otherwise "unclear". Prediction (mine): falling, g₆ ≈ +8%,
  g₇ ≈ +6%; T^K's proxy flat within ±2% from 10⁴ to 10⁶.
- Rule KR step 2a, verdict (rs_kr2.py on the rented server, 60 jobs, 1000 configurations of 460 inner pieces per
  base and K; validation against the local run exact; sha256 in server2/sha_kr2.txt; rs_kr2.py 87cca59e for
  K ≤ 10⁶ and 3c2c97a7 for 10⁷ — the latter only adds allow_tol_too_small to the type-3 NUFFT, whose 1e-12 sits
  at FINUFFT's conditioning limit there, and gives bit-identical output at 10⁴; rs_kr2_an.py → rs_kr2_an.txt).
  M, proxy P_zeros(|v|/θ′ < 0.2): 0.01284 [0.01270, 0.01299], 0.01462 [0.01448, 0.01477], 0.01604 [0.01590,
  0.01619], 0.01727 [0.01712, 0.01741] at 10⁴ … 10⁷ (10⁴ full windows of step 1: 0.01295). Per decade g₅ +13.9% ±
  0.9, g₆ +9.7% ± 0.8, g₇ +7.7% ± 0.7; g₅ − g₆ = 4.2 (2 SE 2.8), g₅ − g₇ = 6.2 (2 SE 2.2), g₇ − g₆ = −2.0 (2 SE
  2.5): "falling". The √(ln K) predictions +9.5%, +8.0% are within one SE of g₆, g₇; the fixed rate is out. In
  powers of ln K the local exponent is 0.58, 0.51, 0.48. Secondary 0.1: 0.00292, 0.00337, 0.00374, 0.00408
  (+15.4%, +11.0%, +9.1%). The SE reached 0.55–0.6% per K, not the 0.4% aimed at; the decision clears 2 SE anyway.
  Gate: β_M's 10⁴ → 10⁵ ratio 1.1224 over the proxy's 1.1385 [1.1221, 1.1562] = −1.4%, pass (±3%).
  T^K: 0.01606 → 0.01704 (+6.0% over two decades, +3.0% ± 0.3 per decade); the prediction (flat within ±2%)
  fails. Mine for M (falling, +8%, +6%): right in direction, 1.7 points low on both.
  One-point estimators against the zeros: the phase version (weight |v| at random points) within 1% at every K
  for both bases (M 0.01297, 0.01466, 0.01606, 0.01726; T^K 0.01600, 0.01698), the Z version (η = 0.01, 0.02)
  within its SE of about 1%; so "φ mod π uniform and independent of v" holds to 1% and the remainder does not
  matter, and the phase version is a safe tool beyond 10⁷.
  Also on M: real zeros per piece 10.48, 12.83, 15.17, 17.46, complex 2.06, 2.57, 3.06, 3.57 (∝ ln K); P(v < 0)
  0.116 → 0.120 → 0.123 → 0.125; median v/θ′ 0.709 → 0.692; E[(θ′/v)²; |v|/θ′ > 0.1] 2.670, 2.785, 2.881, 2.957
  (+4.3%, +3.4%, +2.6% per decade).
  Reading: if β_M follows its proxy, β_M grows like (ln K)^0.5 with a falling exponent and X ≈ (c₁ + ½) β_M/ln K
  falls like (ln K)^(−1/2). Not shown: β_M itself beyond 10⁵, and the pair part (near-collision bins, about 40% of
  the growth at 10⁴ → 10⁵, share rising), which a one-point law cannot see.
- Rule KR step 2b (β_M measured directly at 10⁶ on short stretches; the user agreed, with three additions, all
  kept). Written before the run.
  Method (rs_kr3.py): per configuration 500 pieces at a random place, the inner 460 used — 20 pieces of buffer at
  each end, so no piece support and no near-collision pair is cut; zeros by Unit.zeros(complete), W_J on the
  stretch's pieces, Y by _Y, per inner bin the fiber energy F_b = DIAG_b − HPROG_b + FTH_b + FPR_b and θ₀_b by
  rs_fibpc.fib_bins_vec_pb, X_b = |W_b|², v at the real zeros by a type-3 NUFFT; near-collision bins hold a real
  zero with |v|/θ′ < 0.1. β = (Σ F_b / Σ X_b)/m over the pooled inner bins, m the zeros per inner piece; bootstrap
  over stretches. Checks: on a stored configuration (10⁴, sd 8524000) the inner bins of a stretch must equal the
  full-window per-bin values (relative 1e-8); at 10⁵, 400 stretches against the stored β_M = 113.65 (the
  difference within 2 combined SE).
  Sample: 800 stretches at 10⁶ — a block bootstrap of the 10⁵ window (sd 8540000, blocks of 460 bins) gives SE
  0.54% for β, 0.51% for β without near-collision bins, 0.27 and 0.39 points for their shares of F and of θ₀.
  (1) Predictions: β_M(10⁶) = 113.65 × 1.0968 = 124.7 (the proxy's g₆); 6X = 6 β V_M/K = 208.6, with V_M(10⁶) =
  278887.8 exactly (V_M/π(K) = 3.5528, V_M/K = 0.27889). "Follows the proxy" if the measured β is within ±3% of
  124.7 (121.0 … 128.4, the gate's tolerance); otherwise the deviation and its sign are the result.
  (2) Near-collision bins apart: β with and without them (removed from both sums, m unchanged) and their share
  of F and of θ₀ (θ₀: 7.4%, 9.1%, 10.9% at 10⁴, 3·10⁴, 10⁵). Predicted: the θ₀ share keeps rising, 13–15% at
  10⁶; β without them +6% over 10⁵ → 10⁶ (+8% over 10⁴ → 10⁵). The per-bin data also feed case (c): the tail of
  F_b/n_b over bins (Hill estimates on the top 1% and 0.1%) at 10⁵ and 10⁶.
  (3) The user's lemma, checked: on M with θ₀ free (the lemma's torus in θ₀ and ψ_p with Haar measure), θ₀ is
  uniform and independent of the ψ_p; it shifts arg f and leaves v = θ′ + (arg f)′ unchanged, so at every fixed
  point φ mod π is uniform given v, and the one-point crossing law (1/π)|v| p(v) is exact for the main part (the
  remainder is controlled by the Z version, within 1%). Our samples fix a₁ = 1 (θ₀ = 0), so their 1% agreement
  comes from averaging over x — consistent with the lemma, not an instance of it. For ζ the step needs the joint
  equidistribution of θ(t) with the prime phases, part of "ζ covers M".
- Rule KR step 2b, amendment before the run (cost): the 10⁶ kernel costs about 12 × the 10⁵ one per stretch
  (measured locally: 12 CPU-s per stretch at 10⁵), so the sample is 400 stretches at 10⁶ (block-bootstrap SE
  0.79% for β, 0.74% without near-collision bins, 0.38 and 0.54 points for their shares of F and θ₀), still well
  inside the ±3% test; 400 more only if the result falls within 1.6% of a boundary of 121.0 … 128.4. The
  stretch-against-window check (10⁴, sd 8524000, pieces 3000..3500, float64): zeros per bin identical; F per bin
  within 8.8e-9, X within 7.3e-9 (pass); θ₀ per bin up to 1.6e-7 (median 7e-10) in bins where Im S_b nearly
  cancels, sums within 3e-9; β of the stretch 101.39.
- Rule KR step 2b, the user's two additions (written after the 10⁵ files arrived and before any look at them;
  the 10⁶ jobs still running).
  (1) The 1% agreement with a₁ = 1 and averaging over x supports the transfer step: ζ has no free θ₀, its
  phase is θ(t). In the model the prime phases at x are ψ_p − x log p with random ψ_p, so what was tested is θ(x)
  taking θ₀'s role against equidistributed prime phases; for ζ (ψ_p = 0) the joint equidistribution of θ(t) with
  t log p mod 2π is still its own step. Noted in step2_lemma.md.
  (2) Heavy tails: the largest share of one stretch in the pooled θ₀ total and in F; if a stretch holds more than
  5%, β with and without it. If the bin-level tail index of F_b/n_b is below 2, the mean converges more slowly
  than n^(−1/2) and the bootstrap SE is too small: the Hill estimates at bin and at stretch level are reported,
  and β with the top 0.1% of bins removed as a robust check (not decisive). The registered verdict (β against
  121.0 … 128.4) stays on the full sample.
- Rule KR step 2b, verdict (rs_kr3.py 4dbafc8c with rs_fibpc.py efb778de on the rented server: the check, 4 × 100
  stretches at 10⁵ and 4 × 100 at 10⁶, all rc 0; sha256 in server2/sha_kr3.txt; rs_kr3_an.py → rs_kr3_an.txt, the
  10⁵ part alone in rs_kr3_an_1e5.txt, written before the 10⁶ files arrived).
  Check on the stored configuration (10⁴, sd 8524000, pieces 3000..3500) on the server: identical to the local run
  (zeros 6327, β 101.39). 10⁵ against the stored full windows: β 115.06 [112.84, 117.58], difference +1.41 (2
  combined SE 2.49), pass. Its SE over stretches is 1.03%, not the 0.79% the block bootstrap of one window gave:
  blocks cut from one configuration miss the spread between configurations (the user's point). At 10⁶ it is 0.81%.
  (1) β_M(10⁶) = 122.46 [120.66, 124.41], −1.8% against 124.65: inside 120.9 … 128.4, so "follows the proxy" by
  the registered band. It is 1.3% above the lower edge, inside the amendment's 1.6% margin, so the verdict is
  provisional until 400 more stretches (server time; the user decides). Zeros per inner piece 18.22 (kr2: real
  15.17 + complex 3.06). 6X = 204.9 on stretches (predicted 208.6; at 10⁵ 236.2 on stretches, 233.3 on full
  windows): with 268, 249, 233 at 10⁴, 3·10⁴, 10⁵ it falls 12–13% over the decade, and β_M/ln K is 11.0, 9.87, 8.86
  at 10⁴, 10⁵, 10⁶.
  Growth 10⁵ → 10⁶: ×1.0775 over the stored full windows, ×1.0643 [1.0380, 1.0915] stretch over stretch; the proxy
  ×1.0968 (± 0.0075), √(ln K) ×1.0954. Local exponent in ln K 0.41 and 0.34, after 0.52 over 10⁴ → 10⁵. β_M/proxy
  moved −1.4% over 10⁴ → 10⁵ and −1.8% over 10⁵ → 10⁶: both inside ±3%, both negative. Against the proxy's growth
  the shortfall is 1.7 combined SE on the full-window base and 2.1 on the stretch base; the stretch ratio applied to
  the stored 10⁵ value gives 120.96, on the edge. The two bases straddle the boundary, which the 400 more settle.
  (2) Near-collision bins (a real zero with |v|/θ′ < 0.1): 2.40% → 3.16% of bins (×1.317; kr2's zeros per piece
  times P(|v|/θ′ < 0.1) gives ×1.312), share of F 7.74% → 8.77%, of θ₀ 10.89% → 12.36% [11.40, 13.39] — still
  rising, but below the predicted 13–15% (that prediction fails, low). β without them 108.93 → 115.52, ×1.0605
  [1.0361, 1.0863], predicted ×1.06: hit. So this decade the pair part adds 0.4 points to the 6.4-point growth of
  β; the rest is the bulk.
  (3) Heavy tails (the user's addition): no stretch holds more than 5% — the largest holds 0.66% (10⁵) and 0.49%
  (10⁶) of θ₀, 0.83% and 0.49% of F, and the stretch-level Hill α (top 10 of 400 in F per zero) is 5.9 and 13.3,
  so the bootstrap over stretches stands. Per bin the tail of F_b/n_b sits at the edge of finite variance: Hill α
  1.67, 1.97 (top 1%, 0.1%) at 10⁵ and 1.73, 2.21 at 10⁶, lighter at the larger K. Robust check, not decisive: with
  the top 0.1% of bins removed β is 105.36 and 113.79 (×1.080); those bins hold 8.7% and 7.4% of F.
  Predictions: β_M 124.7 ± 3% — inside, 1.8% low; 6X 208.6 — 204.9; θ₀ share of the near-collision bins 13–15% —
  no, 12.4%; β without them +6% — yes, +6.05%.
  Reading: through 10⁶ the term 6X falls and β_M grows like (ln K)^0.34–0.41, no faster than its proxy. Beyond 10⁶
  the evidence is the proxy (+7.7% over 10⁶ → 10⁷); a proof still needs the pair part's law (two-point Kac–Rice)
  and case (c).
- Rule KR step 2b, second amendment (written after the verdict above and before any extra run; the user agreed
  to the amendment's trigger, kept the server, and asked for one addition).
  (a) 400 more stretches at 10⁶: seeds 8764–8767, 100 configurations each, the same program and arguments as
  8760–8763 (rs_kr3.py 4dbafc8c, rs_fibpc.py efb778de, t = 6283186307180, 500 pieces at a random place). The
  verdict is then taken once, on the pooled 800, by the registered band: below 120.9 "below the proxy", 120.9 …
  128.4 "follows the proxy", above 128.4 "above". It is final whatever it gives — no third extension — and the
  95% interval is reported beside it; if the interval straddles an edge, that is said. Extending after a look at
  the first 400 is a sequential step and widens the true error a little; noted, not corrected.
  (b) The user's addition: 400 more at 10⁵, seeds 8774–8777 (t = 62831865640), for the stretch base — the
  stretch-over-stretch ratio, and the 10⁵ check against the stored windows reported again on 800 (a report, not
  a gate). They do not enter the decision, whose base stays the stored 113.65. The +1.41 at 10⁵ is 1.1 combined
  SE with the measured SE (the user's "about 1.5" used the planned 0.79%); the per-bin check at 10⁴ matched
  within 1e-8, so no per-bin offset is expected, only sampling. Expected SE with 800: about 0.73% at 10⁵, 0.57%
  at 10⁶, 0.93% on the ratio. The tail diagnostics get bootstrap SEs (Hill at the top 1% and 0.1%, the top-0.1%
  share), so that a change between 10⁵ and 10⁶ can be called a trend or not.
  Predictions (mine): β(10⁶, 800) between 121.5 and 123.5, so "follows the proxy" in the lower part of the band;
  the 10⁵ stretch β within 1 combined SE of 113.65; the stretch ratio below the proxy's ×1.097 by 1.5–3.5 points.
- The user's three points after the KR 2b verdict, checked. (1) Proof split "β_M ≤ C × proxy (a comparison
  lemma), then the proxy's growth by one-point Kac–Rice and the θ₀ symmetry lemma": kept as a candidate (route_map
  §8), with two corrections. Its support is the bounded ratio β_M/proxy (7889, 7774, 7635 at 10⁴, 10⁵, 10⁶), which
  "follows" supports as much as "below"; only "above" would contradict it, so the split does not wait for "below",
  and three K values show no bound for all K. And the comparison lemma is not one-point: the one-point mean of
  (θ′/v)² diverges logarithmically at v → 0 and β is finite through the near-collision pairs' cancellation
  (two-point), and the bulk's level carries the decoupling factor (four-point, M 1.18–1.21, K-independent within
  ±5%). The split moves those parts into the comparison; what it needs is that they do not grow against the
  one-point density — this decade the pair part added 0.4 of 6.4 points, consistent with it. (2) 400 more at 10⁵:
  registered above; the +1.41 is 1.1 combined SE, not 1.5. (3) Tail, first 400 per K (rs_kr3_tail.py →
  rs_kr3_tail.txt, 400 bootstrap resamples over stretches): Hill α of F_b/n_b at the top 1% 1.667 ± 0.038 (10⁵),
  1.732 ± 0.039 (10⁶); at the top 0.1% 1.967 ± 0.137, 2.211 ± 0.175; the top-0.1% share of F 8.73% ± 0.61, 7.37%
  ± 0.37. Toward lighter by +1.2, +1.1 and −1.9 SE: lighter in direction, none by 2 SE. With the zeros per bin
  held to 15–18 (15.4 per bin at 10⁵, 18.2 at 10⁶, so bin averages dilute differently): +1.3, −0.1, −1.2 SE. At
  the top 1% the index is below 2 at both K (by 7–9 SE); toward the far tail it rises to about 2. Case (c) needs
  the first moment under the tilted measures uniformly in K, so α > 1 is necessary but not sufficient (the tilt
  reweights configurations); α > 2 only where a step uses a variance. Repeated on the 800 with the verdict.
- Inventory of what the proof still lacks: open_items.md (Round 73 end, the user's request). One correction
  found there: "ζ covers M" (rule KR step 2b (3), step2_lemma.md) is not a step of the pointwise line — Lemma
  2.0's conclusion holds at every point with χ > 0 and (C), and ζ's window is a point of M; only a route that
  averages over heights (candidate (i)) needs the joint equidistribution of θ(t) with t log p.
- Rule M1-P (M1 of open_items.md in M's prime coordinates; the user agreed and asked for scaling laws, a
  large-deviation comparison instead of a cutoff, and a pinning analysis). Written after a timing smoke test
  (K = 399, one draw: θ = 0.5 gave −0.03 against the full needle's +0.30 at d₀ = 1.54) and before the runs.
  Analytic part (m1_prime.md): one small prime's phase cannot be pinned by the tilt — a shift of the window by
  u ≪ l moves every ψ_p by −u log p, so the law of Ψ given a few ψ_p is nearly independent of their values; the
  threat is the joint alignment of all p ≤ P with a needle (a configuration pretending to n^{iτ₀} on the small
  primes), whose entropy cost with Gaussian precision η per prime is π(P)(0.42 − ln η) nats, against the tilt's
  gain λ R Δ, λ < 2/b_M, Δ the full needle's excess, R the fraction a partial needle keeps.
  Measurement (rs_m1partial.py): g(p) = p^{iτ₀} e^{iηξ_p} for p ≤ K^θ, uniform for p > K^θ, completely
  multiplicative, a₁ = 1; τ₀ = t − cK, c ∈ {−2, 0.5, 2}; θ ∈ {0.3, 0.4, …, 1} at η = 0 and θ ∈ {0.6, …, 1} at
  η = 0.1, 0.2; 4 draws each; reference 40 random M configurations; K = 399 and 1500. Output: kernel excess
  at d₀ = 1.54, 2, 3 and the peak over d ∈ [−1, 4] (PE/n₀); R = excess / full needle's, per c and probe. Also,
  at θ = 0.8, the excess against a shift h of ψ₂, ψ₃, ψ₅ (h = 0 … π), for the gradient there.
  Decision: ρ(K) = max over θ, η > 0 of (2/b_M) R Δ / (π(K^θ)(0.42 − ln η)), at K = 10⁴, 10⁵, 10⁶ with b_M = β_M m
  measured (1268, 1750, 2231), Δ from a + b ln K fitted to the full needles at 399 and 1500, R from K = 1500.
  If R at 1500 is below R at 399 at every θ < 1 by more than the draw spread, the result is "falling with K" and
  no crossover is extrapolated. Otherwise: "reached at accessible K" if ρ(10⁵) > 1, "reached later" if ρ grows
  with K but ρ(10⁶) ≤ 1. With R fixed, ρ grows like K^{1−θ} for every θ < 1 with R(θ) > 0, so only a falling R
  keeps the tilt away from partial needles for all K.
  Prediction (mine, after the smoke test): R < 0.1 for θ ≤ 0.6, rising steeply toward θ = 1; at 1500 R is at
  least as large as at 399 for θ ≥ 0.8; verdict "reached later".
- Rule KR step 2b, final verdict on 800 stretches per K (second amendment; server2/sha_kr3b.txt, all 16 OK, same
  programs; rs_kr3_an.py → rs_kr3_an_800.txt, rs_kr3_tail.py → rs_kr3_tail_800.txt).
  β_M(10⁶) = 122.95 [121.46, 124.47] (SE 0.62%), −1.4% against 124.65: "follows the proxy". The whole 95% interval
  is inside 120.9 … 128.4 (its lower end 0.5% above the edge), so nothing straddles. 10⁵: 114.23 [112.72, 115.75]
  (SE 0.68%), +0.58 against the stored 113.65 (2 combined SE 1.73), pass. 6X = 234.4 (10⁵) and 205.7 (10⁶);
  with the full windows 268, 249, 233 it falls 12% over the decade; β_M/ln K 11.0, 9.87, 8.90 at 10⁴, 10⁵, 10⁶.
  Growth 10⁵ → 10⁶: ×1.0818 over the stored windows, ×1.0763 [1.0559, 1.0960] stretch over stretch, against the
  proxy's ×1.0968 and √(ln K)'s ×1.0954; local exponent in ln K 0.43 and 0.40 (10⁴ → 10⁵: 0.52). β_M/proxy moved
  −1.4% in each of the two decades. Near-collision bins: 2.44% → 3.14% of bins, share of F 7.50% → 9.26%, of θ₀
  10.98% → 13.21% [12.37, 14.10] (inside the predicted 13–15% now; at 400 stretches it was below); β without them
  ×1.0638 [1.0450, 1.0819], predicted ×1.06. Heavy tails: the largest stretch holds 0.33% of θ₀ (10⁵) and 0.27%
  (10⁶); stretch-level Hill 4.8 and 9.2; bin-level Hill 1.71 and 1.71 (top 1%), 2.03 and 2.13 (top 0.1%); the
  top-0.1% share 8.42% ± 0.35 → 7.88% ± 0.31 (−1.2 SE), Hill changes +0.0 and +0.6 SE: no trend in the tail on
  800 (on 400 the direction looked lighter). Trimmed β (top 0.1% removed) 104.97 → 113.64.
  Predictions (second amendment): β(10⁶, 800) in 121.5 … 123.5 — yes (122.95); the 10⁵ stretch β within 1
  combined SE of 113.65 — yes (0.67); the stretch ratio below ×1.097 by 1.5–3.5 points — yes (2.05).
- Rule M1-P, verdict (rs_m1partial.py sha 34492a63 for the data, later 79e131fa with progress prints only;
  rs_m1partial_an.py → rs_m1partial_an.txt; m1p_{399,1500}_{a,b}.npz/txt; distances rs_m1dist.py → rs_m1dist.txt;
  write-up m1_prime.md). The first K = 1500 attempt stopped at the model's t-range check before computing; rerun
  at t = 14140000 with the same seeds.
  R at each c's own probe: θ ≤ 0.6 about 0; θ = 0.7 0.07–0.20; 0.8 0.21–0.63; 0.9 0.50–0.87; η = 0.2 keeps most.
  399 → 1500 mixed (c = 0.5, θ = 0.8: 0.63 → 0.37; c = −2, θ = 0.9: 0.50 → 0.61): not "falling with K". Full
  needle 0.568 → 0.668 n₀, e_x = 0.116 + 0.075 ln K. ρ = 0.12, 0.33, 0.87 at 10⁴, 10⁵, 10⁶ (max at c = −2,
  θ = 0.7, η = 0.2, R 0.14 ± 0.03): "reached later"; ×2.7 per decade, past 1 near 1.4·10⁶ by extrapolation;
  with R fixed ρ grows like K^{1−θ}. Shifts at θ = 0.8: turning ψ₂, ψ₃ or ψ₅ by about 0.5 halves the excess, so
  on partial needles |∂Ψ|²/(bΨ) ≈ 0.06 n₀/b (about 1 at 1500, about 600 at 10⁶). Distances: ζ to the needle family
  over M's diameter, flat 0.49, 0.54, 0.57 (10³, 10⁴, 10⁵; random 0.577), weighted 0.27, 0.34, 0.41 (random 0.71).
  Predictions: R < 0.1 for θ ≤ 0.6 — yes; R at 1500 ≥ R at 399 for θ ≥ 0.8 — no (mixed); "reached later" — yes.
  Reading: the global Herbst on M in prime coordinates fails from about K ≈ 10⁶–10⁷, by a power of K; a cutoff
  does not help (its transition region meets the same comparison). Candidate, untested (m1_prime.md §5): fix the
  small primes at ζ's values and run Herbst on the rest; the needle family is far from ζ in the weighted metric.
- Run note (the user's request, via the server session): rs_kr3.py and rs_kr2.py now print one line per
  configuration ("conf N … wall so far X s", flush) instead of every 25th / 100th; nothing else changed. New
  sha256: rs_kr3.py d53fe53a…, rs_kr2.py fdc4f453… (the registered runs used 4dbafc8c… and 87cca59e…/3c2c97a7…).
  Check rerun locally (10⁴, sd 8524000, pieces 3000..3500, 2 threads): zeros 6327, β 101.39 as on the server;
  per bin F within 6.6e-9, X 8.0e-9, θ₀ 2.0e-7 of the server's 8-thread file, sums within 1e-10 — the thread
  count's rounding, the same level as the registered stretch check. rs_m1partial.py prints [done/total] too.
- Rule M1-C (the user's frame: Herbst with an alignment constraint, hard on S_a = {A ≤ a} or soft on Ψ − cA,
  A(x) = sup over templates of Σ_{p≤K^θ} w_p cos(ψ_p − ψ_p^T)). Checked before any run:
  (a) the hard form needs a log-Sobolev inequality for μ conditioned on S_a, which a non-convex subset of the torus
  does not give for free; the soft form keeps μ. (b) The linear soft form pays c²|∇A|² everywhere, about ½c²Σw_p² at
  typical points; with c large enough to cancel the partial needles' gain this is of order 0.1 ρ of bΨ (0.07 at 10⁶
  for θ = 0.7), so no fixed c works once ρ ≫ 1. A thresholded penalty f(A) — zero below the bulk, rising only where
  the tilt would otherwise reach — pays its gradient only where the tilted measure is exponentially small. (c) With
  w_p = 1/p, A is carried by 2, 3, 5, which the sup over templates matches for any point: ζ's A is 0.81, 0.71 of the
  maximum at K = 10³, 10⁴ (w = p^{−1/2}: 0.57, 0.40; w = 1: 0.50, 0.30; θ = 0.7, 2·10⁵ templates). The partial-needle
  data suggest the measure is the weighted misalignment to the nearest template, noise² = Σ_p w_p(2 − 2cos(ψ_p −
  ψ_p^T)), w_p = ln(K/p)/p, which covers every θ at once. (d) A hole must be met by the template the tilt would pick:
  the one that best matches ζ on the hole primes; with a fixed template a hole at 2 kills R trivially.
  Measurements: (1) rs_m1hole.py, K = 399, 1500: the first k primes at ζ's values (k = 1, 2, 3, 4, 6, 8, 12),
  template τ₀*(k) the best match on them over c ∈ [−5, 3], (p_k, K^θ] aligned, θ = 0.9 and 1; control: the hole
  primes random; 4 draws; R against the full needle at τ₀*(k), own probe; exact noise² per configuration.
  (2) Collapse: R against s = noise²/ln K for all M1-P (expected noise²) and M1-C (exact) configurations.
  (3) rs_m1align.py: s_ζ(t) = min over templates of noise²/ln K for ζ's window along t at K = 10³, 10⁴, 10⁵, against
  random points; and A/max for w = 1/p, p^{−1/2}, 1 (θ = 0.7) at 10³, 10⁴.
  Decision: y_min = the smallest p_k with R(hole, best template, θ = 1) ≤ 0.05 at both K; "collapse holds" if every
  configuration's R is within ±0.1 of one curve G(s); "ζ typical" if s_ζ's quantiles match random points' within
  sampling error and its frequency below s = 0.3 is at most 1/log t.
  Predictions (mine): R stays near full for k ≤ 3 and falls below 0.05 by k = 8 (p = 19) at both K, so y_min ≈ 19,
  far below √K; collapse within ±0.1; ζ typical, s_ζ mostly 0.4–1.2.
- Rule M1-C, run note (before any production run): the user moved the runs to the server. Sizes: rs_m1hole.py as
  registered (K = 399, 1500); rs_m1align.py at K = 10³ (400 t), 10⁴ (200 t; and 30 t with the A part), 10⁵ (4 × 25 t,
  seeds 9224–9227). rs_m1align.py got an output-path argument first (sha256 c6cfdd39…); rs_m1hole.py 51795738….
  Timing smoke tests only (K = 399 hole, 3 curves; align 10⁴ 2 t, 10⁵ 1 t), not used.
- Kernel speed-up (the server session's two ideas; the user said to write them now; not yet used in any run):
  rs_fibpc2.fib_bins_vec_pb2 (sha256 b5160408…) keeps the table m^{−iρ} only for u = 1 and the u coprime to 6 up
  to nh/5 (about nh/15 rows) and reaches every m = u 2^a 3^b by walking from u, in the old kernel's order of
  products. rs_fibpc2_check.py (2d7c05c6…) runs both kernels on rs_kr3.py's inputs: 10⁴ (sd 8524000, pieces
  3000..3500), 10⁵ (sd 8770000) and 10⁶ (sd 8760000), 2 threads. Per bin F within 7e-15, 1.4e-14, 1.4e-14 and θ₀
  within 3.8e-12, 2.1e-12, 1.1e-12 (cancelling bins); eP, eT within 1e-15. Kernel time old/new 0.34/0.35 s, 3.82/2.03 s
  (×1.9), 58.2/26.8 s (×2.2) (fibpc2_check_1e5.txt, fibpc2_check_1e6.txt). The thread test on the server stays with
  the old kernel for now (the user).
- Rule M1-C, addendum (the reviewer's three points of 12-12). Written before any M1-C production output was seen
  (only the run note's timing smoke tests) and after one smoke test of each new program at K = 200 and K = 126,
  neither used. (A) Collapse across K: the registered test already pools K = 399 and 1500 into one curve G(s) and
  needs every (K, kind) cell within ±0.1. Added: the per-K curves G₃₉₉, G₁₅₀₀ and their largest difference over
  bins with ≥ 3 points at both K; s* := the upper edge of the highest s-bin whose pooled G is ≥ 0.05; if the pooled
  test fails, one fallback variable, noise² itself (not divided by ln K), by the same criterion, and no other.
  (B) ζ's side through ζ on the 1-line [Argument]. For the needle at τ₀ and ζ's window (ψ = 0),
  noise² = 2Σ_p w_p − 2Σ_p w_p cos(τ₀ log p), and the Riesz mean of log ζ with the contour moved to
  Re w = −1/2 + δ (RH) gives Σ_{p≤K} ln(K/p) p^{−1−iτ} = ln K · log ζ(1+iτ) + (ζ′/ζ)(1+iτ) − P_K(τ) + O(K^{−1/2+δ}),
  P_K the prime powers p^k ≤ K, k ≥ 2 (|P_K| ≤ (γ − M) ln K). So ζ comes near a needle exactly where |ζ(1+iτ₀)| is
  large for a τ₀ in the family's range; no zeros and no sampling in t are needed. Consequences for every t:
  (i) with Littlewood's bound under RH, s_ζ(t) ≥ 2(ln ln K − ln ln ln t − 2.33) − o(1): unbounded, but positive only
  from ln K ≈ 57; (ii) keeping only the primes above √K, s_ζ(t) ≥ 2Σ_{p>√K} w_p/ln K − 2|T|/ln K with
  T = Σ_{√K<p≤K} ln(K/p) p^{−1−iτ₀}, and RH gives |T| ≪ K^{−1/4} log² t, so s_ζ ≥ 2(ln 2 − ½) − o(1) = 0.386 − o(1)
  for all t, and the same for χ-templates under GRH; the K from which (ii) holds depends on the explicit constant
  (roughly 10⁷ to 10¹⁴). So the large-K sampling of s_ζ proposed by the reviewer is replaced by a check of the
  identity, and the number that decides is s* from (A) against 0.386.
  Check (rs_m1riesz.py): K = 10³ and 10⁴; ζ and ζ′ from mpmath (Riemann–Siegel), checked once against
  Euler–Maclaurin; 10 τ uniform in [2πK², 2π(K+1)²) and the best template τ₀* of 5 random t (rs_m1align.py's
  search); also Tbig = Σ_{√K<p≤K} w_p cos(τ log p). Decision: the identity holds if max |LHS − RHS| ≤ 0.15 at 10³
  and ≤ 0.05 at 10⁴. Prediction: errors 0.01–0.03 and 0.005–0.01; at τ₀*, log|ζ(1+iτ₀*)| about 1.2–1.8 and s near
  M1-P's distances (0.4, 0.7); |Tbig|/ln K ≤ 0.05 everywhere.
- Rule M1-L (the reviewer's point (3): L-function templates in M; before the runs, after the K = 126 smoke test).
  Known (§32.2, T^K, χ̃(p) = 1 at p | q, c = c′/q with c′ ∈ {0.25, …, 3}, kernel at d₀ = 1.54 only): χ̃-templates
  are weaker needles, and their mean falls with q at K = 1500 (+0.105, +0.054, +0.070, +0.031, +0.015 for
  q = 3, 4, 5, 7, 8). Not covered there: negative c′ (M1-P's needle has its largest ρ at c = −2), the largest of the
  three probes (M1-P's Δ), the free phases at p | q, q > 8.
  Measurement (rs_m1chi.py): t = 1000400 (K = 399) and 14140000 (K = 1500) with the references stored in
  m1p_399_a.npz and m1p_1500_a.npz; full χ̃-needles g(p) = p^{iτ₀}χ(p) (p ∤ q), p^{iτ₀}e^{iφ} (p | q),
  τ₀ = t − (c′/q)K, for all 33 primitive characters mod q ∈ {3, 4, 5, 7, 8, 11, 12, 13}, c′ ∈ {−3, −2, −1, 0.5, 1, 2,
  3}, φ = 0, and also φ = π for q ∈ {3, 4, 8, 12}; q = 1 at the same c′ (at c′ = −2, 0.5, 2 it must reproduce
  M1-P's full needles to rounding).
  Fit (registered): (c′*, d₀*) := the c′ and probe of the needle's (q = 1) largest kernel excess e₁ at that K. Per
  character, x_χ := its kernel excess at (c′*/q, d₀*), the larger of the two φ where both exist; e_q := the mean of
  x_χ over the characters mod q, SE from their spread. Fit e_q/e₁ = A q^{−α} by weighted least squares over the 8
  moduli at each K (no logs, so e_q ≤ 0 is allowed); 95% interval of α by bootstrap over characters within moduli.
  Cutoff: ρ_q(K) = ρ₁(K) · A q^{−α}, ρ₁(K) = 0.12 · 2.7^{log₁₀(K/10⁴)} (M1-P's ρ and its growth per decade), with
  1500's A and α; Q(K) := the largest q with ρ_q ≥ 1, at K = 10⁶, 10⁷, 10⁸. Template count
  N_T(Q) = Σ_{q≤Q} φ*(q) 6^{ω(q)} · 8K ln K/q (c-range 8K/q at resolution 1/ln K; 6 phase values per p | q). Report
  N_T^{1/4} (the Chebyshev factor with the fourth moment, my earlier remark) and ln N_T (the union bound when the
  tails are exponential: independent phases on M; RH/GRH pointwise on ζ's side as in (B)). Descriptive: the largest
  excess per modulus over characters, c′, φ and probes, next to the expected maximum of the same number of
  reference deviations (the noise floor).
  Decision: "falls with q" if α's interval lies above 0 at both K; "no conductor cutoff" if it contains 0 at either.
  Predictions (mine): α between 0.5 and 3 at both K; φ = π changes x_χ by more than 0.03 for q = 3 or 4; Q(10⁶) none
  (ρ₁ < 1), Q(10⁸) ≤ 3; the largest excess per modulus is above the noise floor for q ≤ 5 at K = 1500. Against
  the fall: L(s, χ)'s Euler factor at q tends to 1 as q grows, so for prime q the χ̃-needle should approach the
  χ₀-form, which §32.2 found needle-like in its peaks.
- Rule M1-C addendum (B), check (rs_m1riesz.py sha256 59756606…; rs_m1riesz_1000.txt, rs_m1riesz_10000.txt).
  mpmath against Euler–Maclaurin at τ = 2π·10⁶ + 0.37: ζ within 2e-9, ζ′/ζ within 1e-8. Max |LHS − RHS| 0.0100 at
  10³ and 0.0036 at 10⁴ (rms 0.0059, 0.0019, about a third of K^{−1/2}): the identity holds. At τ₀*:
  log|ζ(1+iτ₀*)| 1.63 (10³), 1.77 and 1.77 (10⁴); Re ζ′/ζ −2.47, −2.97, −2.90; Re P_K +1.17, +1.78, +1.96; s 0.575,
  0.736, 0.773. The ranges of the 5 random t overlap, so the searches found 1 distinct τ₀* at 10³ and 2 at 10⁴.
  |Tbig|/ln K ≤ 0.029 and 0.019. Predictions: errors 0.01–0.03 and 0.005–0.01 — 10³ yes, 10⁴ smaller (0.0036);
  log|ζ| 1.2–1.8 — yes; s near 0.4 and 0.7 — 10⁴ yes, 10³ no (0.575 against M1-P's 0.42); |Tbig|/ln K ≤ 0.05 — yes.
  Reading: ζ's side of M1-C is a statement about ζ(1 + iτ) on the family's range. (ii) of the addendum
  (s_ζ ≥ 0.386 − o(1) for every t under RH, GRH for χ-templates) still needs its explicit constant. The large-K
  sampling is not run.
- Rule M1-C addendum (A), code, before any M1-C data: rs_m1hole_an.py prints the per-K curves, their largest
  difference, s* and the noise² fallback (sha256 01ac3ec6…); tried on synthetic files only.
- Rule M1-L, verdict (rs_m1chi.py cacf90a2…; m1chi_399.npz/txt; m1chi_1500_{a,b,c}.npz/txt, three processes split by
  modulus; rs_m1chi_an.py 9cad4ec8… → rs_m1chi_an.txt). The q = 1 rows reproduce M1-P's full needles at
  c = −2, 0.5, 2 exactly (399) and at c = −2 (1500, 0.668). The needle's largest kernel excess is at c′ = −2, probe
  2.0, at both K (0.568, 0.668). e_q/e₁ at (−2/q, 2.0), K = 1500: +0.156, +0.116, +0.140, +0.074, +0.033, +0.015,
  +0.006, −0.005 for q = 3, 4, 5, 7, 8, 11, 12, 13 (SE 0.007–0.027 in these units). At K = 399 every value is within
  about 2 SE of 0 (the references' spread is 0.04 there, 0.018 at 1500). Fit at 1500: 1.34 q^{−1.60}, α 95%
  [1.38, 1.81], χ² 41 on 6 dof (q = 11–13 are at 0, faster than the power law). At 399 α is undetermined (the
  bootstrap fills the whole grid [−2, 6]). Registered decision: the interval contains 0 at K = 399, so "no
  conductor cutoff". That comes from 399's noise; a flat q-dependence is excluded at 1500.
  Free phase at p | q: φ = π minus φ = 0 at (c′*, d₀*) is −0.007, −0.010, −0.004 and −0.022, −0.023 for
  q = 3, 4, 8, 12 at 1500 (+0.001 … +0.109 at 399): nothing beyond noise. By c′ the χ̃ excess is largest at
  c′ = −3 and −2 for every q ≤ 8 at 1500, like the needle, and rose from 399 to 1500 for q ≤ 7 (q = 3 at −2:
  +0.016 → +0.104). Largest excess per modulus over characters, c′, φ and probes against the noise floor, at 1500:
  0.188/0.040 (q = 3), 0.133/0.040, 0.135/0.043, 0.108/0.046, 0.074/0.045, 0.052/0.050, 0.032/0.040, 0.075/0.051.
  Cutoff by the registered formula: Q = 1, 2, 3 at 10⁶, 10⁷, 10⁸. There is no primitive character mod 2, so 10⁷
  adds nothing to the needle. The formula is not anchored at q = 1 (A = 1.34); with the needle's own ρ(10⁶) = 0.87
  nothing is reached at 10⁶. ρ_q assumes the χ̃-templates' R(θ) equals the needle's (not measured).
  N_T = 1.1·10⁸, 1.3·10⁹, 4.4·10¹⁰; N_T^{1/4} = 103, 189, 459; ln N_T = 18.5, 21.0, 24.5. The Chebyshev threshold
  with the fourth moment over the family, against full alignment at θ = 0.7, is 29, 51, 117 with w = ln(K/p)/p and
  2.2, 2.0, 2.3 with w = 1 (needles alone: 29, 51, 89 and 2.2, 2.0, 1.8). It is above 1 at every Q, so the
  fourth-moment route fails, and ζ's side has to go through (B)(ii), where the template count does not enter.
  Predictions: α in 0.5–3 at both K — 1500 yes, 399 undetermined; φ = π changes x by > 0.03 for q = 3 or 4 — no;
  Q(10⁶) none — by the needle's ρ yes, by the formula 1; Q(10⁸) ≤ 3 — yes; above the floor for q ≤ 5 at 1500 — yes.
  The argument against the fall (the Euler factor at q tends to 1) does not show for q ≤ 13: the χ̃ excess falls.
- Correction (my remark in chat when M1-C was set up). I had said the supremum over the template family multiplies
  the Chebyshev threshold by (template count)^{1/4}, and that with the needles alone (about K ln K templates) and
  θ > ½ the threshold stays far below full alignment. That was the asymptotic exponent K^{1/4 − θ/2}, and it is
  wrong at reachable K: at θ = 0.7 and K = 10⁶–10⁸ the ratio is 1.8–2.2 with equal weights and 29–89 with the
  weighted measure, for the needles alone. The weighted measure carries most of its weight on 2, 3 and 5, so its
  fourth moment is close to the fourth power of its maximum.
- The reviewer's multi-scale idea for M2 (add primes layer by layer, a flow equation conditioned on p ≤ y, as in
  Arguin–Belius–Bourgade–Radziwiłł–Soundararajan) is recorded in route_map.md §8 with four reservations: the K-scan
  is not a layer measurement; the primes above √K enter additively; it needs a barrier, which is M1-C's penalty;
  rule H measured pieces in t in single-coefficient coordinates, not layers of primes.
- The reviewer's follow-up (12-12). (1) Hypothesis set: the χ-template step of addendum (B)(ii) uses GRH for
  Dirichlet L-functions. The Lean development that proves RH proves it too (grh_show_term, src/Statements.lean:
  DirichletLNonvanishingRightOfHalf, all moduli and characters, the same three axioms), so nothing new is assumed;
  the task says "under RH", and with GRH the result reads "RH and GRH ⟹", both from one proof. With ζ's RH alone,
  a fixed q is unconditional through the Vinogradov–Korobov zero-free region (the block above √K decays like
  exp(−c(log t)^{1/3−ε})), but q growing to Q(K) ≈ K^{0.27} (α = 1.6, ρ ×2.7 per decade) is out of reach without
  GRH. The model-side alternative (templates with q > Q₀ unreachable) cannot come from a power law in q: for fixed q,
  ρ_q ∝ ρ₁(K) is unbounded. It needs the χ̃ excess ≤ 0 beyond Q₀ for all K, or R_q falling with K (open_items.md
  M12). (2) Heights: NA_B is asked only for x ≥ e^{L₀}, and conditional_theorem.md §11.3 concedes every window
  below t_c(x) = e^{(1+o(1))√(6 log x)} at the cost of the trivial bound, which is of NA size there. So any fixed T₀
  is absorbed by L₀ ≈ (log T₀)²/6, and the chain's "K ≥ 1050" can be any fixed K₀ (route_map.md §8).
- Rule M1-C, verdict. Server run: 9 jobs, rc 0; server2/sha_m1c.txt, all 18 files match here; rs_m1hole.py 51795738…,
  rs_m1align.py c6cfdd39…; analysis rs_m1hole_an.py c2633c6b… → rs_m1hole_an.txt. After the data only the A/max
  median was changed, to skip the 10⁴ rows run without A (a descriptive column).
  (1) Holed partial needles. R(ζ hole, θ = 1) for k = 1, 2, 3, 4, 6, 8, 12 (p_k up to 37): 1.00, 1.00, 1.01, 1.02,
  0.80, 0.33, 0.07 at K = 399 and 1.00, 1.00, 1.01, 1.20, 0.63, 0.33, 0.36 at 1500 (s 0.00–0.28, the same at both
  K); θ = 0.9: 0.74 … 0.13 and 0.55 … 0.21. Controls with random hole primes: about 0.3 for k = 1, 0.1 for k = 2, 3,
  0 from k = 4. y_min: none up to 37 at either K. So the candidate of m1_prime.md §5 (fix the small primes at ζ's
  values) has no threshold in the measured range, and at k = 12 R is larger at 1500 than at 399.
  (2) Collapse: largest cell deviation 0.314, fallback noise² 0.411: no collapse. The two K agree (per-K curves
  within 0.061 over 12 bins); the kinds do not. At equal s, holes keep more than partial needles: s in
  [0.10, 0.15) 0.49/0.45 against 0.12/0.15, [0.20, 0.30) 0.16/0.24 against 0.02/0.01, [0.30, 0.45) 0.37/0.25 against
  −0.03/0.02. A misalignment on 2 and 3 costs much s and keeps part of the excess; one spread over the many large
  primes costs little s and removes it. s* (registered definition) = 1.5, carried by random holes on 2, 3, 5.
  (3) ζ's alignment: below s = 0.3 never (0 of 400, 230, 100 t; 1/log t = 0.064, 0.049, 0.040). Medians ζ/random
  0.555/0.568, 0.775/0.788, 0.981/0.987 at 10³, 10⁴, 10⁵. ζ's t share their template ranges, so its values hold only
  2–4 distinct optima per K, all inside the random distribution; its tails cannot be compared at face value.
  Verdict: ζ typical. A/max medians ζ/random (1/p, p^{−1/2}, 1): 0.760/0.759, 0.576/0.592, 0.504/0.528 at 10³ and
  0.703/0.696, 0.409/0.404, 0.381/0.315 at 10⁴ (30 t). The 10⁴ values 0.736 and 0.775 are rs_m1riesz.py's τ₀*.
  Predictions: y_min ≈ 19 — no (none up to 37); collapse within ±0.1 — no; ζ typical, s mostly 0.4–1.2 — yes.
  Reading: the weighted misalignment s is not a sufficient statistic for R, and fixing up to 12 small primes does not
  stop the excess. What holds: R against s is the same at 399 and 1500; R > 0.05 occurs only below s ≈ 1.5 in every
  kind measured; and both the bulk and ζ leave every fixed s-region as K grows. The bulk's best-template s is 0.57,
  0.79, 0.99 at 10³–10⁵, and with independent phases a union bound over the templates and Hoeffding on the primes
  above (ln K)² give s ≥ 2(ln ln K − ln ln ln K) − O(1). For ζ, addendum (B)(ii) with the split at K^v, v = 6 ln ln K/
  ln K, gives the same under RH. With B5 absorbing any finite height, a penalty on s below a fixed s_cut above R's
  support separates the tilt from both from some K on. Open: whether R's support in s stays fixed as K grows (two K so
  far), and whether the cheap configurations the tilt prefers (θ ≈ 0.7–0.8 with a few small primes off) stay inside.
- Thread test on the rented server (requested by me, approved by the user): rs_kr3.py 4dbafc8c…, t = 6283186307180,
  seed 8798, RS_JA = 666425, one configuration, idle machine; server2/sha_kr3thr.txt, kr3thr_*.npz/txt in
  server2/dl, all 10 files match. Kernel 96.4, 52.7, 27.7, 17.1, 10.2 s at 1, 2, 4, 8, 16 threads (efficiency 91%,
  87%, 70%; 8 → 16 hyperthreads still ×1.68), peak memory 1.2 → 12.5 GB. Zero counts and β (118.70) identical;
  relative differences against 1 thread up to 3.6e-7 (T), 2.1e-7 (F), so a kernel equivalence check must compare at
  the same thread count (rs_fibpc2_check.py did, 2 threads). The server session reads the scaling as latency-bound
  (misses on the quo rows), not bandwidth-bound. rs_m1align.py ran 5–6 times slower per t on the server than my local
  timing (126 s per t at 10⁵), one core per process, cause unknown; split over more processes next time.
- Rule TC (the user's diagnostic of 12-12: what drives the tilted gradient energy at first order). Written before
  these arrays were looked at in this form; the same files gave β, the near-collision shares and the Hill indices
  before (rs_kr3_an_800.txt, rs_kr3_tail_800.txt).
  Data: the KR step 2b stretches, 800 per K (10⁵: kr3_1e5_8770–8777; 10⁶: kr3_1e6_8760–8767; server2/dl, checked
  against sha_kr3.txt and sha_kr3b.txt), each the 460 inner pieces of one random M configuration.
  Per stretch i: Φ_i = Σ_b X_b (its share of PE = Σ_J |W_J|²), G_i = Σ_b F_b (its gradient energy, θ₀ included),
  G_i^nc the sum over near-collision bins (minv_b < 0.1, KR's definition), G_i^ok the rest; T_i = Σ_b θ₀_b likewise.
  Lemma 2.0's Herbst is the self-bounding form (b = ΣF/ΣX, λ < 2/b), so the tilted quantity is b_λ = E_λG/E_λΦ:
  b_λ/b₀ = 1 + λκ + O(λ²), κ = Cov(G, Φ)/EG − Var(Φ)/EΦ; the user's E_λG enters through the first term. κ is the same
  for a stretch and for a window of independent stretches. Report δ = 2κ/b (the first-order change at λ_max = 2/b)
  and its split δ = δ_nc + δ_ok − δ_Φ, δ_nc = (2/b) Cov(G^nc, Φ)/EG etc.; the share s_nc = Cov(G^nc, Φ)/Cov(G, Φ);
  the same for θ₀ as a check. Bootstrap over stretches (2000), percentile intervals, reported but not used for the
  decision (G's bin-level tail index is 1.7–2.1).
  (i) Needles: the stretches come from random configurations. On the primes above √K every configuration of M sits
  at s_mid ≈ 2(ln 2 − ½) = 0.386 against every template, up to fluctuations of order K^{−1/4} (Hoeffding with a
  union bound over the templates), while R > 0.05 needs s_mid ≲ 0.2 (partial needles with θ ≥ 0.7; θ = 0.6 at
  s_mid = 0.22 already has R ≈ 0). So no stretch of a random sample is near a template and (i) is zero by
  construction: needles act on b_λ through the tilt's weight on exponentially rare configurations, a large-deviation
  effect that a first-order covariance cannot see. (ii) is split at the bin level, because every stretch holds
  near-collision bins (2.4–3.1% of 460, about 11–14 each).
  Reading on point estimates: near-collisions "carry" the first-order term if s_nc ≥ 0.5, "considerable" if
  0.25 ≤ s_nc < 0.5, "minor" below; compared with their share of G itself (7.5% at 10⁵, 9.3% at 10⁶).
  Prediction (mine): minor at both K, near their share of G; |δ| ≤ 0.05 (the whole-window regression at 10⁴, test G,
  gave about +0.01 to +0.02 at λ_max).
- Rule TC, verdict (rs_tiltcov.py ba717c76… → rs_tiltcov.txt). b = 1759 and 2240 per stretch pool (the stored b_M
  1750, 2231). δ = +0.0082 [0.0036, 0.0130] at 10⁵ and +0.0069 [0.0026, 0.0109] at 10⁶: the first-order change of
  b at λ_max is below 1%. Split: δ_nc +0.0027 and +0.0032, δ_ok +0.0251 and +0.0219, δ_Φ (the denominator) −0.0196 and
  −0.0182. Share of Cov(G, Φ) in near-collision bins s_nc = 0.097 [0.017, 0.180] and 0.127 [0.042, 0.205], against
  their share of G 0.075 and 0.093; for θ₀ 0.160 and 0.173 against 0.110 and 0.132. corr(G, Φ) 0.35, 0.37;
  corr(G_nc, Φ) 0.08, 0.09; the top 1% of stretches by G_nc hold 3–5% of the covariance sum. Reweighting the 800
  stretches exactly by e^{λΦ} (no expansion) gives b_λ/b₀ = 1.0077 and 1.0070 at λ_max, the near-collision part
  alone 1.014 and 1.016: the sample is in the linear regime (λ_max sd(Φ) = 0.39 and 0.36 per stretch).
  Verdict: near-collisions "minor" at both K. Predictions: minor, near their share of G — yes (1.3–1.4 times it);
  |δ| ≤ 0.05 — yes. Reading: in the bulk the tilt hardly moves b, and near-collisions supply a third (10⁵) to a half
  (10⁶) of that small net change, 0.3% in absolute terms. They are nearly uncorrelated with the energy the tilt acts
  on, so tilting does not select them. What a random sample cannot show stays open: the needles (large deviations)
  and clusters of three or more zeros (case (c), M3), whose first moment under the tilt is still needed.
- Rule M1-S (the user's s_mid; K = 4000 approved, "K = 4000 的运行照常进行"). Written before the runs, after smoke
  tests at K = 126 (5 jobs) and one K = 4000 reference curve (timing, 27 s with 2 threads), neither used.
  s_mid := Σ_{√K<p≤K} w_p (2 − 2cos(ψ_p − ψ_p^T))/ln K against the configuration's own template: the misalignment on
  the primes above √K, where addendum (B)(ii) bounds ζ, s_mid,ζ ≥ 2(ln 2 − ½) − o(1) = 0.386 − o(1) for every t.
  Random configurations sit at 2Σ_{p>√K} w_p/ln K = 0.317, 0.366, 0.366 (K = 399, 1500, 4000; 0.378, 0.383 at
  10⁵, 10⁶); a partial needle aligned up to K^θ at about 0.21, 0.11, 0.045, 0.011 for θ = 0.6, 0.7, 0.8, 0.9; holes
  on small primes leave it unchanged.
  Measurement (rs_m1mid.py sha256 70505f63…): K = 399 (t = 1000400, references of m1p_399_a.npz), 1500
  (t = 14140000, m1p_1500_a.npz), 4000 (t = 100540000, 40 fresh references). Per K the configurations of the
  program: full needles at c = ±2; partial needles θ ∈ {0.5, …, 0.9}, η ∈ {0, 0.2}, 4 draws; partial needles
  θ ∈ {0.7, 0.8}, η = 0, with random phases on the first k = 1, 2, 3 primes, 4 draws (130 jobs, 170 at 4000).
  399 locally; 1500 and 4000 on the server, split by job index.
  Analysis (rs_m1mid_an.py, written and tried on a K = 126 run before the data): excess against the mean of the
  references; R = excess at the own probe of the full needle at that c (the probe of its largest kernel excess) over
  the full needle's excess there; cell = (kind, c, θ, η, k), mean R and mean s_mid over its draws;
  s_mid*(K) := the largest cell-mean s_mid among cells with mean R ≥ 0.05.
  Decision: "support fixed" if s_mid*(4000) ≤ s_mid*(1500) + 0.03; "separated" if s_mid*(K) ≤ 0.25 at all three K
  and the smallest reference s_mid (against c = ±2) is above 0.30 at K = 4000. Both → a fixed-threshold penalty on
  s_mid separates the tilt from the bulk and from ζ at these K. Also reported: R against the full s (does R > 0.05
  stay below s = 1.5) and the references' s_mid spread.
  Predictions (mine): s_mid* = 0.11–0.13 (θ = 0.7) at all three K, so support fixed and separated; R(θ = 0.6) below
  0.05 at every K; at fixed s_mid, holes lower R (k = 1 by about a third, k ≥ 2 to near 0); the smallest reference
  s_mid at 4000 within 0.03 of 0.366.
- Rule M1-S, amendment before any production data: the K = 126 code test (6 references) showed single cells passing
  R ≥ 0.05 by noise. A cell now counts toward s_mid* only if its mean R is ≥ 0.05 and at least 2 SE (SE over its
  4 draws); everything else unchanged.
- Rule M1-S, amendment 2 (the reviewer's points of 12-12). Written before the K = 1500 and 4000 data were seen and
  after K = 399's, so the 399 classification is post hoc.
  (a) Template. The penalty has to use s_mid^min, the minimum over the template family; the measured own-template
  s_mid is conservative on the R side (s_mid^own ≥ s_mid^min) but not on the bulk side. New program rs_m1midmin.py:
  for 100 random configurations per K (fresh phases) and ζ's window at 20 random t per K, s_mid^min = min over
  τ₀ ∈ t + [−3K, 5K] (grid 0.05, the best 20 refined at 0.005) of Σ_{√K<p≤K} w_p(2 − 2cos(ψ_p − τ₀ log p))/ln K.
  A Gaussian union-bound estimate (written before running it) puts the bulk's s_mid^min near 0.10, 0.18, 0.22 at
  399, 1500, 4000 (0.31, 0.34 at 10⁵, 10⁶), against fixed-template values 0.32–0.37: at reachable K the bulk side is
  the tighter one. The references' s_mid against c = ±2 is dropped from the decision. Reported: the quantiles at the
  three K and the margin m(K) = (smallest random s_mid^min) − s_mid*(K); "separated at K" now means m(K) > 0. ζ's
  values are reported next to the random ones.
  (b) Cells. Each cell is "positive" (R ≥ 0.05 and R ≥ 2 SE), "null" (R + 2 SE < 0.05) or "undecided" (the rest),
  with SE now including the reference-mean error (the references' sd at that probe over √n_ref, over Δ) besides
  the draws. s_mid* is as before (positive cells); s_mid*_u is the largest s_mid over positive and undecided cells;
  θ_c(K) is the smallest θ of a positive partial-needle cell, θ_c^u the same with undecided cells. Every cell is
  printed with R ± SE and its class. A decision that holds for s_mid* but not for s_mid*_u is reported as undecided,
  and its cells get more draws.
  (c) Grid. θ = 0.55 and 0.65 added; 8 more draws for θ ∈ {0.5, 0.55, 0.6, 0.65} (12 in all for 0.5 and 0.6, 8 for
  0.55 and 0.65), c = ±2, η ∈ {0, 0.2}; 40 more references per K. This is rs_m1mid.py's extension list (flag "ext",
  job indices from 1000, the main list unchanged). K = 399 locally; 1500 and 4000 on the server.
  (d) The reading that decides is θ_c(K) across 399, 1500, 4000: the test fails if θ_c moves toward ½. "Support
  fixed" now means θ_c(4000) ≥ θ_c(1500) and the same for θ_c^u; s_mid* ≤ 0.25 at every K as before.
  Predictions (mine): θ_c = 0.7 at all three K; θ = 0.65 positive nowhere, or only at 4000 with R < 0.08; θ ≤ 0.6
  null at 1500 and 4000, and at 399 undecided for c = +2 (weak needle there, references' spread 0.04); the random
  s_mid^min medians about 0.1, 0.2, 0.2 at 399, 1500, 4000 with m(4000) > 0 but m(399) < 0; ζ's values at the level
  of the random ones.
- Rule M1-S, amendment 3 (the reviewer's comment, relayed 12-12). Written before the K = 1500 and 4000 cell data
  were seen; all of K = 399, and the first 20 or so random s_mid^min values at 1500 and 4000 (0.18–0.23), were seen.
  (a) Template family for s_mid^min: q = 1, τ₀ = t − cK. It has to hold every needle that P must block, and ζ's
  lower bound has to hold on it. The second is automatic: (B)(ii) holds uniformly in τ₀, and under GRH for χ-templates
  with q ≤ K, so on any family. The first fixes the range of c. The measured full-needle kernel excess is positive for
  c from −3 to 2 and negative at every probe at c = 3 (399 and 1500, rule M1-L's q = 1 rows), so the upper end 3 holds
  every needle; but c = −3 is still among the strongest, and −4, −5 are unmeasured, so the lower end −5 of the runs
  so far is not established. Added before the decision: the full needle at c = −4, −5, −6 at K = 399 and 1500
  (rs_m1chi.py, q = 1, M1-P references). If any has a positive excess at a probe, the family becomes c ∈ [−2π, 3]
  (−2π is where Σ_{n≤K} n^{−1/2−icK} stops being ζ-like), and the random and ζ s_mid^min are recomputed on it for
  20 configurations and 10 t per K to measure the shift; the margin m(K) then uses the shifted values. A larger
  family can only lower the random side, and the shift grows only like the logarithm of its length (expected about
  0.005). χ̃-templates stay out: none is reachable before K ≈ 10⁸ (rule M1-L), and adding q ≤ 3 later multiplies the
  count by a bounded factor.
  (b) The analysis prints the absolute excess R·Δ_c (in units of n₀) of every cell next to R ± SE; the rule is
  unchanged.
  (c) The reviewer's prediction, registered: if θ_c stays 0.65 at 1500 and 4000, s_mid* ≈ 0.15, and if the smallest
  random s_mid^min at 4000 exceeds it, the separation shows directly at K = 4000; if θ_c drops to 0.6 or below,
  s_mid* ≥ 0.22 and the two sides overlap at computable K. The random side is the 100 fresh configurations of
  rs_m1midmin.py (the references' phases are not stored; same law). Mine for 1500 and 4000, now: θ_c = 0.65 at both
  (my earlier 0.7 already failed at 399), m(4000) > 0 with the random minimum near 0.19; the needle at c = −4 still
  positive, at −6 not.
- Rule M1-S, amendment 4 (the user's points of 12-12). Written before the extension batch's results arrived; the
  main batch's 32 files were checked against sha_m1s.txt but not analysed.
  (1) The user's registration: with θ_c = 0.65, s_mid*(K) tends to 2(θ − 1 − ln θ) = 0.162 at θ = 0.65, while the
  random side at 4000 is about 0.19 less the family shift of up to 0.025, so about 0.165; the difference is at the
  noise level. So if θ_c = 0.65, "not separated at 4000" does not count against the s_mid separation. It counts
  against it if θ_c ≤ 0.6 at 4000 (s_mid* ≥ 0.21, above the random side's typical level) or if θ_c falls from
  1500 to 4000.
  (2) Scan of the family's lower end: the full needle at c = −16, −15.5, …, −8 at K = 399 and 1500 (rs_m1chi.py,
  q = 1, M1-P references), and at K = 4000 at c = −7, −7.5, −8, −8.5 (references: the 40 reference curves of the
  M1-S main batch at 4000, written into an npz in rs_m1partial.py's format, m1p_4000_refs.npz). If any c in
  [−16, −8] has a positive excess at a probe, the lower end moves to the lowest such c (rounded down to 0.5), the
  shift check is repeated on that family, and the margin uses the larger shift.
  Predictions (mine): negative at every probe from −8 to −16 at both K (the needle there peaks at d ≈ 0.2–0.6,
  outside the probe kernels); at 4000 the sign change again between −7.5 and −8.
- Rule M1-S, note on amendment 4 (1), before the K = 1500 and 4000 cell data were looked at: that clause was written
  knowing θ_c(399) = 0.65 and the two sides at about 0.165 and 0.162, so it sits at the landing point and is not a
  test. A result θ_c = 0.65 with m(4000) ≤ 0 is reported as undecided, not as support for the separation.
  Order of the rule's parts against the data: the rule and amendment 1 (2 SE) before any production data;
  amendment 2 after K = 399's main grid; amendment 3 after all of 399 and about 20 random s_mid^min values per K at
  1500 and 4000 (its predictions are not blind); amendment 4 after the same. Amendments 2 and 3 made the test
  stricter (min over the family, undecided cells kept, a wider family). Amendment 1 excluded two c = +2, θ = 0.6
  cells at 399 (R 0.07 ± 0.05, 0.10 ± 0.07), which without it would have made s_mid*(399) = 0.229 instead of 0.109.
- Rule M1-T (the reviewer's request of 12-12 for K ≈ 10⁴, supported in the paste; the server has 240 GB, so the
  existing model code is used; one process needs about 30 GB). Written before any K = 10⁴ data.
  Measurement (rs_m1mid.py with the new flag "t4", job indices from 3000): K = 10⁴ at t = 628340000 (make_model's
  range checked); 40 references; the full needle at c = −2 and at the edge c = −9, −8.5, −8, −7.5; partial needles
  at c = −2, η ∈ {0, 0.2}, θ ∈ {0.55, 0.575, 0.6} with 12 draws and θ ∈ {0.5, 0.65, 0.7} with 8 draws. Random and
  ζ s_mid^min at 10⁴ on the family c ∈ [−15, 3] (M1-S's literal family; a superset, conservative for separation):
  rs_m1midmin.py, 32 random configurations and 8 t.
  Analysis: rs_m1mid_an.py as amended (classes, s_mid*, θ_c, margin) and rs_m1mid_fit.py: R ± SE and, for η = 0.2,
  ρ = 2.38 R e_full θ ln K K^{1−θ}/(β_M (0.42 − ln η)) per cell (β_M below 10⁴ carried along the KR slope in ln ln K,
  an assumption; 101.3 at 10⁴); e(θ) = slope of ln ρ against ln K over the K at which R > 2 SE, with its error.
  Two readings of the support, both reported: θ_c as registered (positive: R ≥ 0.05 and ≥ 2 SE), and θ_c^sig
  (positive: R ≥ 2 SE, no floor), since the 4000 verdict hung on the floor.
  Decisions: the support moves toward ½ if θ_c^sig(10⁴) < θ_c^sig(4000) = 0.60, i.e. if θ = 0.575 or lower is
  significantly positive; "separated at 10⁴" if m(10⁴) > 0, reported for both readings; e(θ) and the edge are
  reported without a decision (the asymptotic question is for theory; the c-range in the proof has to be a
  function of K).
  Predictions. From the weighted linear fits in ln K over 399–4000: R(0.6) = 0.054 ± 0.010 (η = 0; the fit is poor,
  χ² 17.6 on 1, and 1500 → 4000 alone points to about 0.02), 0.037 ± 0.010 (η = 0.2); R(0.55) = 0.002 ± 0.011 and
  0.018 ± 0.008; R(0.5) about 0.01; R(0.65) = 0.075 ± 0.009; R(0.7) = 0.175 ± 0.013; ρ at η = 0.2: 0.07 (θ = 0.6),
  0.09 (0.65), 0.10 (0.7). Mine: R(0.6) between 0.02 and 0.06, most likely 0.03–0.04, so below the 0.05 floor but
  above 2 SE (θ_c = 0.65, θ_c^sig = 0.60); R(0.575) 0.01–0.03; R(0.55) and R(0.5) null; e(θ) about 0.5 at θ = 0.65
  and 0.7 on four points; random s_mid^min median about 0.26, minimum about 0.23; m(10⁴) about +0.06 with θ_c = 0.65
  and about +0.01 with θ_c^sig = 0.60; the needle positive at −7.5 and −8 at a probe, the sign change between −8
  and −9.
- Rule M1-S, verdict (with amendments 1–4 and the note). Data: K = 399 locally (main, ext, and the "ext2" top-up of
  32 draws for θ ∈ {0.5, …, 0.7}, c = ±2, required by amendment 2 for undecided cells); K = 1500 and 4000 on the
  server (main 70505f63…, ext 8187fe2e…; sha_m1s.txt, sha_m1s_ext.txt, all 64 files match). s_mid^min:
  rs_m1midmin.py (b29f8f82… after the range arguments were added; the c ∈ [−5, 3] runs used the earlier a78e8511…
  with the same default), 100 random + 20 ζ per K, and paired shift checks on [−8, 3] and, by amendment 4's literal
  rule, [−15, 3]. Analysis rs_m1mid_an.py 4732f418… → rs_m1mid_an.txt; fits rs_m1mid_fit.py eaa4a0b2….
  c = −2 partial needles, R ± SE (draws and reference-mean error), K = 399 / 1500 / 4000:
    θ = 0.70: 0.130 ± 0.014 / 0.139 ± 0.026 / 0.162 ± 0.008
    θ = 0.65: 0.083 ± 0.014 / 0.093 ± 0.011 / 0.078 ± 0.005
    θ = 0.60: −0.000 ± 0.011 / 0.061 ± 0.008 / 0.034 ± 0.007
    θ = 0.55: 0.018 ± 0.014 / 0.007 ± 0.014 / 0.006 ± 0.006
    θ = 0.50: −0.005 ± 0.011 / 0.012 ± 0.010 / 0.008 ± 0.006
  c = +2 (weaker needle, Δ 0.31, 0.36, 0.49): positive only at θ = 0.7 at 1500 and 4000 (0.081, 0.080).
  θ_c = 0.65, 0.60, 0.65; θ_c^u = 0.55, 0.60, 0.65; s_mid* = 0.144, 0.194, 0.167; s_mid*_u = 0.279, 0.204, 0.167.
  Random s_mid^min on c ∈ [−5, 3], min/median: 0.083/0.130, 0.169/0.197, 0.216/0.230; ζ 0.136, 0.18–0.20,
  0.227–0.239. Largest paired downward shift on [−15, 3]: 0.025, 0.026, 0.022 (on [−8, 3]: 0.025, 0.020, 0.022).
  Margin m: −0.085, −0.052, +0.027.
  Decisions: support fixed — yes (θ_c and θ_c^u 0.60 → 0.65 from 1500 to 4000); s_mid* ≤ 0.25 at every K —
  undecided (yes on positive cells; at 399 the c = +2 cells stay undecided at R ≈ 0.00 ± 0.02, absolute excess
  ≤ 0.003 n₀, limited by the reference-mean error); separated — 399 no, 1500 no, 4000 yes.
  Scan of the family's end (amendment 4): 399 negative at every probe from −16 to −8; 1500 one value +0.0004
  (c = −15, probe 1.54; 0.02 of the references' spread), so the family became [−15, 3] by the literal rule; 4000
  positive at −7.5 (+0.196) and −8 nearly zero (−0.007). The needle's lower end is near −8 and may move with K.
  Predictions: the reviewer's (θ_c 0.65 → separation visible at 4000; θ_c ≤ 0.6 → overlap) both came true; they were
  conditional arithmetic and are not evidence. Mine: θ_c = 0.7 everywhere — no; θ = 0.65 positive nowhere or only at
  4000 — no; θ ≤ 0.6 null at 1500 and 4000 — no at 1500; random medians 0.1, 0.2, 0.2 — about right; m(4000) > 0 and
  m(399) < 0 — yes; θ_c = 0.65 at 1500 and 4000 — 4000 yes, 1500 no; random minimum near 0.19 — yes after the shift;
  c = −6 negative — no; −8 to −16 negative — 399 yes, 1500 one noise-level exception; the 4000 edge between −7.5
  and −8 — yes.
  Reading: the registered verdict rests on the 0.05 floor. At 4000, θ = 0.6 has R = 0.034 ± 0.007, five SE above 0,
  classed null only because R + 2 SE < 0.05. With "R ≥ 2 SE" as the support (θ_c^sig), θ_c^sig = 0.65, 0.60, 0.60,
  s_mid of the θ = 0.6 cell about 0.20–0.22, and the margin is −0.061 at 1500 and −0.028 at 4000: not separated.
  Robust: θ ≤ 0.55 carries no excess at any K (s_mid ≥ 0.27); the support's edge did not move toward ½ between 1500
  and 4000; the random side rises (medians 0.13, 0.20, 0.23; about 0.31 at 10⁵ by the union-bound estimate).
  Growth exponents of ρ (η = 0.2, 399–4000, β_M below 10⁴ carried along the KR slope): e(0.65) = 0.54 ± 0.15,
  e(0.7) = 0.52 ± 0.11, e(0.8) = 0.52 ± 0.07, e(0.9) = 0.31 ± 0.07; above 1 − θ because R itself grows; not
  measurable at θ ≤ 0.55.
- Addendum to rule M1-T: the Debye–Waller (DW) form of the review of 12-12. Written about 16:05 UTC on 12-12,
  before any K = 10⁴ data. Programs: scratchpad fit of the M1-S cells, and rs_m1dw.py (new).
  Check on the existing cells (c = ±2, η = 0, partial needles). Variable: the mean square of the misaligned part,
  V(θ, K) = E|δf|² = 2 Σ_{K^θ<p≤K} H(⌊K/p⌋)/p, H the harmonic sum; V = s_mid ln K + 2γ ln(1/θ) + …, and the O(1)
  term is larger than the s_mid part at θ = 0.9. ln R = a − bV fits every cell with R ≥ 2 SE. At c = −2,
  K = 399, 1500, 4000: a = −0.36 ± 0.04, −0.24 ± 0.03, −0.16 ± 0.02; b = 1.58 ± 0.09, 1.32 ± 0.05, 1.28 ± 0.03;
  χ² 1.6 on 2, 8.7 on 3, 5.2 on 3. At c = +2: b = 1.68 ± 0.17 (1500) and 1.72 ± 0.09 (4000). At 4000 the fit gives
  R(0.55) = 0.016 and R(0.5) = 0.006 against the measured 0.006 ± 0.006 and 0.008 ± 0.006. So there is no
  threshold between θ = 0.6 and 0.55; the exponential falls under the noise floor. The verdict's θ_c and "support
  fixed" are readings of that floor.
  The needle amplitude Z = |f₀| at the regular points of the window has mean square 5.63, 6.95, 7.94, 8.86 at
  K = 399, 1500, 4000, 10⁴ (rs_m1dw.py; median 1.35 at every K). So β = b·⟨Z²⟩ = 8.9 ± 0.5, 9.2 ± 0.4, 10.2 ± 0.2
  at c = −2 (13.3 and 15.3 at c = +2). The homogeneous DW factor for the j = 2 resonance gives 2j² = 8.
  Prediction at K = 10⁴, c = −2, η = 0. Central: a = −0.08 (the linear trend of a in ln K), b = 1.15 (β = 10.2
  held). Band: b ∈ [1.07, 1.25], a ∈ [−0.16, 0]. R(0.7) 0.17 [0.14, 0.21]; R(0.65) 0.10 [0.073, 0.12];
  R(0.6) 0.048 [0.034, 0.064]; R(0.575) 0.034 [0.024, 0.046]; R(0.55) 0.020 [0.013, 0.029]; R(0.5) 0.007
  [0.004, 0.010].
  Readings (reported, no decision attached). The form holds at 10⁴ if every η = 0 cell is within 2 SE of its
  band. β(10⁴) = b(10⁴)·8.86: 10.7 or more says β keeps rising, so R → 0 at fixed θ; 10.2 or less says flat, so R
  tends to a positive constant at every θ (the failing branch of the dichotomy, slowly). The expected error of β
  is about ± 0.5, so this is probably undecided.
  First-principles versions (rs_m1dw.py; regular points of the full needle, the pieces and probe kernel of
  rs_fastF.energies): (a) first-order displacement u = −δF/F₀′ with drawn phases; (d) the exact phase factor
  e^{−4i arg(1 + y/Z)}, y = e^{iθ(w)}δf; (e) its Rice average ρ₄(Z²/V(w)); (b) the Gaussian average
  exp(−L²V(w)/(4Z²Θ′²)); (c) the homogeneous one. At K = 4000, c = −2, θ = 0.9 / 0.7 / 0.6: measured
  0.639 / 0.162 / 0.034; (a) 0.342 / 0.082 / 0.020; (d) 0.334 / 0.095 / 0.048; (e) 0.236 / 0.050 / 0.021;
  (c) 0.794 / 0.250 / 0.084. None reproduces R. The homogeneous version is too high. The inhomogeneous versions
  are too low at moderate V and convex in V, a heavy tail the data do not show. (a) is negative at c = +2, where R
  is positive. (d) has a floor of 0.03–0.05 at θ ≤ 0.55, probably from sampling at the full needle's regular
  points. So the DW integral cannot yet give e(θ).
- Rule M1-H (the user's request of 12-13: test the head-only cutoff of m1_prime.md §16 at K = 399 and 1500, locally).
  Written at 16:40 UTC on 12-12, before any production data. One validation run of part 2 came first (K = 399,
  t = 1001500, 3 steps from ζ's head with the aligned tail): R rose from 0.198 to 0.513. So the predictions for
  part 2 below are not blind.
  Head = the primes p ≤ √K (8 at 399, 12 at 1500); tail = the primes above. ζ's head at height t is ψ_p = 0. Its
  template is τ₀* = t − c*K, with c* ∈ [−7.5, 2] (where the needle is positive at a probe) chosen as the best match
  on the head (min of Σ w_p (1 − cos(τ₀ log p)), w_p = ln(K/p)/p, τ₀ step 0.01). R is the kernel excess at the full
  needle's own probe (argmax over d0 ∈ [−3.7, 5.0], kernel of rs_m1mid_an.py) over the full needle's excess there.
  The excess is taken against the mean of the 80 M1-S reference curves at t_base; 16 fresh references at two other
  heights check that mean. One curve has R noise σ_R = (reference spread at the probe)/(full needle's excess).
  Part 1 (rs_m1head.py ab68c8a4…): 24 heights spread over make_model's range. At each: the full needle at τ₀*, ζ's
  head with the aligned tail, and ζ's head with a uniform tail (fibre mean). Synthetic heads at t_base, template
  c = −2, tail aligned: Gaussian noise η ∈ {0.3, 0.6, 1.0, 1.5} on every head prime, and holes (the first k primes
  uniform, k = 1–4), 4 draws each. Per configuration: s_head = Σ_{p ≤ √K} w_p (2 − 2 cos Δψ_p)/ln K,
  s1 = Σ (2 − 2 cos Δψ_p)/p, and V_head = Σ_n |e^{iΦ_n} − 1|²/n.
  Fit: ln R = a − c_h s_head, weighted, on configurations with R ≥ 2σ_R. Done for ζ heads, for the synthetic heads,
  and for all together; the same with s1 and V_head reported.
  Decision 1: supports the head-only cutoff if c_h (all) − 2 SE > ½ at both K; against if c_h + 2 SE < ½ at
  either K; otherwise undecided. The collapse (one line for ζ, noise and holes) is reported, not decided.
  Part 2 (rs_m1headasc.py 8c7fac50…): at each K, the 3 ζ heights with the largest aligned R in part 1. Gradient
  ascent of PE(L*) over the tail phases (L* the middle of the own probe kernel). Starts: the full needle (head
  aligned too, which measures the tail's headroom), ζ's head with the aligned tail, and ζ's head with 2 uniform
  tails. Steps: 60 at 399, 40 at 1500. The analytic gradient was checked against central differences (agreement
  to 1e-5 relative at three of four primes, 2e-3 at the fourth).
  Decision 2: with R_al the aligned value, R_A the value after ascent from it, R_U the largest after ascent from the
  uniform tails, and R_N after ascent from the needle. Supports if R_A ≤ 1.5 R_al and R_U ≤ R_al + 2σ_R at every
  height; against if R_A > 1.5 R_al or R_U > R_al + 2σ_R at any height. R_N is reported.
  Predictions (mine). Part 1: ζ heads have s_head between 0.1 and 1.0 and R between 0.05 and 0.6; c_h is between 1
  and 3 at both K, so decision 1 supports; noise and holes give slopes within a factor 2 of each other; c_h(1500)
  is within 30% of c_h(399). Part 2 (after the validation run): R_A ≥ 2 R_al at most heights, so decision 2 is
  against; R_N > 1, i.e. the needle itself has headroom; uniform starts end between 0.1 and 0.3.
  Amendment to M1-H, before any part 2 production data (16:58 UTC): at K = 1500 the ascent takes 30 steps, not 40,
  to keep the local run under 20 minutes. Part 1 note: the 24 heights give only 2 or 3 distinct ζ heads per K (the
  best τ₀* is an absolute frequency and the same τ₀* wins at many heights of one K's range), so part 1's slope
  comes from the synthetic heads; the ζ rows vary the window's geometry c* at a fixed head.
- Addendum to M1-H, part 2b (post hoc). Written at 17:06 UTC on 12-12, after part 2's results and before this check.
  Part 2's ascents from uniform tails end at weighted distance 0.25-0.43 from tau0*. Question: are they other
  templates of the family? Rerun of part 2 at K = 399, the same 3 heights and seed (rs_m1headasc.py with only a save
  of the final phases added; the computation is unchanged and its R values must reproduce part 2's). For each tail
  before and after the ascent: s_tail^min = min over tau0 = t - cK, c in [-15, 3] (tau0 step 0.01) of
  sum_{p > sqrt K} w_p (2 - 2 cos(psi_p - tau0 ln p)) / ln K, and the head match of that best tau0. Baseline: the same
  minimum for the uniform tail before its ascent. Reading per start: "another template" if s_tail^min after <= 0.05;
  "not a template" if after >= 0.7 x its baseline; otherwise "partly". Also the unweighted mean of 2 - 2 cos(delta psi)
  over the tail primes from tau0*, for the needle and aligned starts, to see whether their gains came from the large
  primes the weighted distance barely counts. L-function templates (psi_p = tau0 ln p + arg chi(p)) are not checked.
  Prediction: "not a template" at all 6 uniform starts; the needle and aligned starts moved mostly the large primes
  (unweighted distance above 0.3 while the weighted one is about 0.01).
- Rule M1-T, verdict (with the DW addendum). Data: server, rs_m1mid.py 28e5194f... (named rs_m1mid3.py there),
  7 parts, 165 jobs, all done; rs_m1midmin.py b29f8f82..., 2 x (16 random + 4 zeta heights) on c in [-15, 3]. The
  sha256 list server2/sha_m1t.txt (18 files) matches locally. Analysis rs_m1mid_an.py 4732f418... -> rs_m1mid_an_1e4.txt;
  fits rs_m1mid_fit.py eaa4a0b2... -> rs_m1mid_fit_1e4.txt; the DW fit rs_m1t_dw.py (new; the scratchpad fit of
  12-12 reading the npz files) -> rs_m1t_dw.txt. rs_m1mid_an.py files its 10^4 s_mid^min files under "wide" only and
  prints no margin for 10^4; the margin below is computed from the same files by hand.
  K = 10^4: 40 references (spread at the probes 0.008, 0.008, 0.006); full needle c = -2 excess 0.782 at probe 2.0.
  c = -2 partial needles, R +- SE, eta = 0 / eta = 0.2:
    theta = 0.70: 0.133 +- 0.004 / 0.106 +- 0.005
    theta = 0.65: 0.082 +- 0.007 / 0.054 +- 0.004
    theta = 0.60: 0.034 +- 0.004 / 0.024 +- 0.003
    theta = 0.575: 0.027 +- 0.004 / 0.014 +- 0.002
    theta = 0.55: 0.0115 +- 0.0031 / 0.006 +- 0.003
    theta = 0.50: -0.004 +- 0.004 / 0.001 +- 0.004
  At eta = 0 over K = 399, 1500, 4000, 10^4: theta = 0.7: 0.130, 0.139, 0.162, 0.133; 0.65: 0.083, 0.093, 0.078,
  0.082; 0.6: 0.000, 0.061, 0.034, 0.034. No fall from 1500 on, except theta = 0.7 from 4000 to 10^4 (3 SE).
  theta_c = 0.65 (registered class); theta_c^sig = 0.55 (theta = 0.575 at 7.5 SE, 0.55 at 3.7 SE). s_mid* = 0.168;
  with the sig reading 0.292. s_mid^min on [-15, 3]: random (32) min 0.244, 10% 0.250, median 0.259, 90% 0.265;
  zeta (8 heights, two distinct values) 0.252 and 0.266. Margin m = 0.244 - 0.168 = +0.076; with theta_c^sig
  0.244 - 0.292 = -0.048. Edge (full needle, largest over the three probes): c = -7.5 +0.262, -8 -0.007, -8.5
  -0.148, -9 -0.171; as at 4000, positive at -7.5 and about zero at -8.
  Decisions: the support moves toward 1/2 by the rule (theta_c^sig 0.60 -> 0.55). Separated at 10^4: yes with
  theta_c (m = +0.076), no with theta_c^sig (m = -0.048).
  e(theta) (eta = 0.2, four K): 0.445 +- 0.072 (0.65), 0.491 +- 0.044 (0.7). rho at 10^4 (eta = 0.2): 0.048 (0.6),
  0.073 (0.65), 0.098 (0.7).
  DW addendum: the six eta = 0 cells are all within 2 SE of their bands (0.575 and 0.65 inside; 0.7, 0.6, 0.55, 0.5 at
  or just below the lower edge), so the form holds by the registered reading. Fit at 10^4 (theta 0.55-0.7, 5 cells):
  a = -0.30 +- 0.11 (predicted -0.08, band [-0.16, 0]: below), b = 1.175 +- 0.063 (predicted 1.15: inside), chi2 3.2
  on 3. beta(10^4) = 8.86 b = 10.4 +- 0.6: between the two readings (<= 10.2 flat, >= 10.7 rising), undecided as
  expected. beta over K: 8.9 +- 0.5, 9.1 +- 0.4, 10.2 +- 0.25, 10.4 +- 0.6. The product bV at fixed theta is flat:
  theta = 0.6: 3.00, 2.75, 3.06, 3.02; theta = 0.7: 1.73, 1.58, 1.73, 1.71; the fall of b offsets the rise of V. The
  10^4 fit has no theta >= 0.8 cell, so its a is an extrapolation; on the common theta set the fits at 1500 and 4000
  are too poor to compare (b = 0.89 +- 0.23 and 1.49 +- 0.14).
  Predictions. Mine: R(0.6) 0.03-0.04 yes (0.034); theta_c = 0.65 yes; theta_c^sig = 0.60 no (0.55); R(0.575)
  0.01-0.03 yes (0.027); R(0.55) and R(0.5) null: 0.5 yes, 0.55 null by the registered class but 3.7 SE positive;
  e(theta) about 0.5 yes; random median about 0.26 yes, minimum about 0.23: 0.244; m about +0.06 with theta_c: +0.076,
  yes; about +0.01 with theta_c^sig = 0.6: no (-0.048, with 0.55); the needle positive at -8 and the sign change
  between -8 and -9: no (-8 is zero; the change is between -7.5 and -8). Reviewer's (linear in ln K): R(0.6) 0.054 +-
  0.010 -> 0.034 (2 SE low), eta = 0.2 0.037 +- 0.010 -> 0.024; R(0.55) 0.002 +- 0.011 and 0.018 +- 0.008 -> 0.0115
  and 0.006; R(0.65) 0.075 +- 0.009 -> 0.082; R(0.7) 0.175 +- 0.013 -> 0.133 (3 SE low); rho 0.07, 0.09, 0.10 -> 0.048,
  0.073, 0.098.
  Reading: theta_c^sig moved because the floor dropped (SE 0.003-0.004 here, 0.006 at 4000), not the support:
  R(0.55) is 0.006 +- 0.006 at 4000 and 0.0115 +- 0.0031 at 10^4, compatible. The DW form (no threshold) holds at
  10^4. So "separated" depends on where the floor is put; it has no asymptotic meaning without the law of R at fixed
  theta, and that law is flat over 1500-10^4 for theta <= 0.65. The 8 zeta heights of rs_m1midmin give two values
  only, as in M1-H part 1 (the same absolute template wins at many heights of one K).
- Rule M1-H, verdict (parts 1, 2 and 2b). Programs: rs_m1head.py ab68c8a4..., rs_m1head_an.py 356a2c63...,
  rs_m1headasc.py (part 2 with the registered version; 026fcc28... for part 2b, which only adds the save of the
  phases and reproduced part 2's R values exactly), rs_m1head2b_an.py ed23c30b.... Outputs: m1head_399, m1head_1500_0-2,
  rs_m1head_an_399.txt, rs_m1head_an_1500.txt, m1headasc_{399,1500}_<t>, m1headasc2b_399_<t>, rs_m1head2b_an.txt.
  Reference check: fresh references at two other heights agree with the t_base mean within about 1 SE at every probe
  (K = 1500, probe 2.0: 0.7864 +- 0.0042 against 0.7815).
  Part 1. zeta heads: s_head 0.125-0.199 (399) and 0.153-0.282 (1500); aligned tail R up to 0.58 and 0.42 (absolute
  excess at most 0.18 and 0.27 n0); uniform tail (fibre mean) R median 0.00 and -0.01. The 24 heights
  give 2-3 distinct heads per K (amendment), so the slope comes from the synthetic heads. c_h against s_head
  (399 / 1500): noise 3.65 +- 0.41 / 4.40 +- 0.22; holes 0.49 +- 0.49 / 1.15 +- 0.04; synthetic 1.19 +- 0.11 /
  1.27 +- 0.04; all 1.09 +- 0.11 / 1.51 +- 0.04 with chi2 189.7 on 34 and 2106 on 44: no collapse. At 1500 the hole
  of p = 2 alone keeps R = 0.80 +- 0.19.
  Decision 1: supports at both K (c_h(all) - 2 SE = 0.87 and 1.43 > 1/2). The damping rate depends on which head
  primes carry the misalignment (spread noise steep, holes on the smallest primes shallow); no single c_h.
  Part 2 (R_al = aligned start, R_A after its ascent, R_U the larger of the two uniform starts after, R_N the needle
  after; sigma_R from part 1):
    399, t = 1003232: R_al 0.594, R_A 1.740, R_U 1.385 (sigma_R 0.126), R_N 2.646
    399, t = 1003107: R_al 0.429, R_A 2.305, R_U 1.970 (0.147), R_N 3.334
    399, t = 1002981: R_al 0.364, R_A 1.762, R_U 1.571 (0.135), R_N 3.113
    1500, t = 14147780: R_al 0.448, R_A 1.334, R_U 0.839 (0.054), R_N 2.536
    1500, t = 14148252: R_al 0.422, R_A 1.214, R_U 0.898 (0.055), R_N 2.276
    1500, t = 14143535: R_al 0.402, R_A 1.015, R_U 0.839 (0.050), R_N 2.173
  Absolute after the ascent: zeta's head up to 0.56 n0 (399) and 0.45 n0 (1500); from uniform tails up to 0.48 and
  0.34 n0; the needle 0.77-0.89 n0 at both K. At 399 the needle runs stopped on the step rule (46-60 steps); every
  1500 run used all 30 steps, so the 1500 values are lower bounds. The gradient check failed at t = 14148252 for two of
  four primes (central difference 20-50 times the analytic value): the energy is not smooth there, probably two
  zeros near a collision (not checked); steps are accepted on the actual PE values, so the reported values are
  real energies.
  Decision 2: against at every height (R_A / R_al = 2.3-5.4; R_U above R_al + 2 sigma_R everywhere).
  Part 2b (post hoc, registered above): the uniform tails after the ascent are no closer to the zeta template family
  than before: s_tail^min after / before = 1.07, 1.05, 0.93, 0.83, 1.10, 0.99 (all "not a template"; best tau0 head
  matches 1.1-3.5). Each ascent moved the tail phases by 0.20-0.46 rad RMS (unweighted mean of 2 - 2 cos 0.04-0.19,
  weighted 0.008-0.056). The needle and aligned starts moved 0.23-0.33 rad RMS, evenly over small and large tail
  primes (p <= K/4: 0.03-0.11, p > K/4: 0.05-0.10).
  Predictions. Part 1: zeta s_head 0.1-1.0 yes (0.125-0.28); R 0.05-0.6 yes; c_h(all) 1-3 yes; noise and holes within
  a factor 2 no (7 and 4); 1500 within 30% of 399 no (+39%). Part 2: R_A >= 2 R_al at most heights yes (all six);
  R_N > 1 yes; uniform starts end at 0.1-0.3 no (0.7-2.0). Part 2b: not a template at all six yes; gains mostly from
  the large primes no.
  Along each straight segment from start to end, self-bounding |grad PE|^2 <= b PE needs b >= 4 (delta sqrt(PE) /
  distance)^2 = 86-308 at 399 (distances 1.7-3.8 rad in the flat metric); b at 399 is not on record, so this is not
  compared.
  Reading: decision 2 is against, but it measured height. A climb of 0.2-0.5 rad per tail coordinate reaches high
  values from every start tried, and the end points are not templates. Every start had a head near the template,
  though (zeta's head has s_head 0.125-0.15 at these K; the needle's is the template's), and the old record says
  climbs from fully random starts never reached the needle (LEDGER 3.5, Round 44: free coefficients, piece energy). So the climbs may use the
  head. The needle was dangerous for its volume (a few small primes aligned with coarse precision), not its height.
  Height cannot tell a new structure from ordinary fluctuation within a small ball, which (A) prices through b.
  So decision 2 does not decide the head-only cutoff. The missing half: the volume of the peaks found (keep a peak's
  phases on the tail primes up to K^theta and randomize the rest, or jitter all tail phases by eta; compare with the
  needle's partial-alignment R at the same theta and eta), and climbs with a random head as the control.
- Rule M1-V (the user's requests of 12-13 after the M1-H verdict, plus the half of M1-H I proposed). Written at
  17:35 UTC on 12-12, before any data of this rule. K = 399, local. The user's points: (0) check whether the climbed
  high points are too high and whether their zeros are on the line; if not, the conversion to the energy may add
  weight. (1) Their absolute energies (units n0) and condition (C) of Lemma 2.0: its conclusion is pointwise (every
  point outside the cut with (C) has Phi <= C n_z, derived from concentration through the ball's volume), so a
  volume test cannot answer whether high (C)-points grow with K; the maximum is to be compared at 1500 later.
  (2) The decay per single prime (only 2, only 3, ...) and with several primes together (superadditive?), since the
  single c_h law fails; the threshold has to be re-derived for zeta's pattern (many primes of small weight v
  randomized at once), and the v -> 0 behaviour needs theory from two mechanisms (the phase change inside the window;
  the terms with p | n turning as a whole and losing coherence), compared with data.
  Programs: rs_m1peak.py (V1-V4, one height per process) and rs_m1single.py (V5), both new.
  Configurations for V1-V4 at the three part-2 heights: the 2b starts and ends (needle, aligned, two uniform tails with
  zeta's head), the needle, zeta itself (psi = 0), 12 fresh uniform references per height, and new random-head
  climbs (4 per height; head and tail uniform, head kept fixed, tail ascent with part 2's rule, 60 steps).
  V1, zeros and weighting. Per configuration: real zeros and complex members in the window, the latter counted where
  they carry weight (L|Im rho| < 2 at L*); kernel energy at the own probe (absolute, / n0) in three weightings: as
  used (a complex member e^{iL rho} w(L Im rho), so a conjugate pair weighs up to 4.55 times two real zeros in D),
  "flat" (e^{iL Re rho} w(L Im rho)) and "real only"; excess in each against the 36 fresh references in the same
  weighting; PE(L*)/n0 and D's complex share. Decision V1a: "on the line" if every end has no more complex members
  than the most of any reference; "off the line" if 7 or more of the 12 ends have more; otherwise mixed. Decision
  V1b: "the excess does not come from the extra weight" if the flat excess is >= 0.75 of the used one at every end;
  "it does" if < 0.5 at 7 or more ends; otherwise mixed.
  V2, condition (C). For each end, each random-head end and the needle: in the ball of RMS radius r per tail
  coordinate (r = 0.1, 0.2, 0.3), the smallest PE(L*) found by 15 steps of projected gradient descent and by 4
  random points on the sphere; (C) holds at r (as far as found) if it is >= y/2, y = PE(L*) at the point. Reported;
  the largest PE/n0 among points with (C) at r = 0.2 is the number for the 1500 comparison.
  V3, head control. "The climbs do not need zeta's head" if the median R after the 12 random-head climbs is >= 1.16
  (0.75 x 1.54, the median of the six zeta-head uniform climbs); "they need it" if <= 0.77; otherwise partly.
  Template check of the ends as in 2b; the random heads' best head match on the family c in [-15, 3].
  V4, volume. For the ends, the random-head ends, the needle and the aligned start: phases kept on primes <= K^theta,
  uniform above, theta = 0.7, 0.8, 0.9, 4 draws; R at the own probe. "Peaks expensive" if every uniform-start end
  (zeta head and random head) has R(0.9) <= max(0.25 R_end, 2 SE); "cheap" if any has R(0.9) >= 0.5 R_end; otherwise
  partly.
  V5, single primes (t_base, template c = -2, every other prime aligned; R at the full needle's own probe as in M1-H
  part 1; deterministic configurations, so the only error is the reference mean's, about 0.006).
  (a) One prime p off by dpsi in {+-pi/16, +-pi/8, +-pi/4, +-pi/2, +-3pi/4, pi}, p in {2, 3, 5, 7, 11, 13, 17, 19, 23, 29,
  37, 47, 61, 79, 97, 127, 163, 199, 251, 307, 397}. Uniform average Rbar_p from the eight angles k pi/4; small-angle
  rate c_p = -ln R_p(dpsi)/s_p at +-pi/16 and +-pi/8, s_p = w_p (2 - 2 cos dpsi)/ln K; the uniform-average rate
  -ln Rbar_p/(2 w_p/ln K). Also R in the real-only weighting.
  (b) Pairs at matched angles (pi/2, pi/2) and (pi, pi): (2,3), (2,5), (3,5), (5,7), (7,11), (11,13), (13,17), (17,19),
  (23,29), (47,61). Interaction I = ln R_pq - ln R_p - ln R_q (when all three exceed 2 SE).
  (c) Sets with uniform phases, 16 draws: the head (8 primes), the head without 2 and 3, {11..19}, {23..61},
  {23..97}, {11..97}; I = ln E R_set - sum ln Rbar_p. Gaussian eta = 0.1, 0.2, 0.3 on all head primes, 8 draws,
  against the sum of the single-prime small-angle terms.
  Decision V5: "superadditive" if I < -0.3 in the majority of the usable pairs and sets; "additive" if |I| <= 0.3
  in the majority; "subadditive" if I > 0.3 in the majority.
  (d) Theory. Mechanism (i): a misaligned prime multiplies the needle's f by the Euler factor E_p(u) =
  (1 - p^{-1/2-iu})/(1 - e^{i dpsi} p^{-1/2-iu}), u = tau - tau0; this turns the regular family's phase by
  eps = arg E_p, which varies inside a piece (length 5.01) at frequency ln p; the piece energy keeps
  |<e^{-4i eps}>_piece|^2 (j = 2). Computed exactly: real zeros of 2 Re(e^{i theta} f E_p) + C0 on the model grid,
  energy in the real-only weighting, R_i, for every (p, dpsi) of (a); small-v form ln R_i ~ -(16/p) kappa(lambda ln p)
  (1 - cos dpsi)... with kappa the piece's window factor. Mechanism (ii): the rest f_mis - f E_p (the rotated terms
  near the cutoff, which E_p does not see), mean square over the window against 2(1 - cos dpsi) ln p / p.
  Reading: "mechanism (i) carries the small primes" if |R_i - R| <= 0.1 (real-only weighting) at >= 80% of the
  (p <= 19, dpsi) points.
  Predictions (mine). V1a off the line (the ascent gains from the cosh weight of complex pairs); V1b mixed (flat
  excess 0.4-0.8 of the used one at most ends; the needle itself >= 0.9). V2: (C) holds at r = 0.1 and 0.2 at every
  point (y/2 is near the reference mean), fails at r = 0.3 at about half. V3: the climbs do not need zeta's head.
  V4: expensive. V5: Rbar_2 between 0.1 and 0.3 (so the 80% at 1500 came from four draws with small angles; their
  mean 2 - 2 cos was 0.68, not 2); Rbar_p rises with p; small-angle rates 5-16 per unit s for the head primes, and
  much larger for primes near K (w_p -> 0 there while the damage stays near 16/p); uniform-average rates 1-2;
  interaction additive, the noise-versus-holes gap of M1-H coming from the angle nonlinearity; mechanism (i) carries
  the small primes.
- Rule M1-V, verdict. Programs: rs_m1peak.py d7eb77d9... (three heights, one process each), rs_m1single.py
  4d7a50cb..., analysis rs_m1v_an.py f89f9163... -> rs_m1v_an_399.txt; post hoc rs_m1v_theory.py 8b264532... ->
  rs_m1v_theory.txt. Outputs m1peak_399_<t>.npz/txt, m1single_399.npz/txt. No validation run; the registration came
  before any code ran.
  V1. zeta (psi = 0) has no complex zeros at any of the three heights and an energy at the reference level (used
  excess -0.02 to 0.00 n0). References: 400-490 weighted complex members (max 448-526), D's complex share 0.24-0.27.
  The needle: 170-190 weighted complex members, D share 0.06-0.07; its excess is on real zeros (used +0.24 to +0.30,
  flat +0.39 to +0.43, real only +0.35 to +0.44). The 12 ends: 504-644 weighted complex members, more than every
  reference at 11 of 12; D share 0.35-0.40; flat excess 0.42-0.60 of the used one, real-only 0.00-0.30. The 12
  random-head ends alike (flat 0.42-0.64, real 0.04-0.33). Absolute PE(L*)/n0: ends 1.12-1.76, random-head ends
  1.15-1.29, needle 1.07-1.11, zeta 0.75-0.80, references 0.71-0.84.
  Decisions: V1a off the line (11 of 12); V1b mixed (flat < 0.5 at 2 of 12, >= 0.75 at none).
  V2 ((C), smallest PE(L*) found in the ball): r = 0.1 holds at all 27 points; r = 0.2 at 25 (not aligned.end at
  1003107, needle.end at 1002981); r = 0.3 at 4 (the three needles and one random-head end). Largest y with (C):
  1.76 (r = 0.1), 1.71 (r = 0.2), 1.22 (r = 0.3).
  V3: median R after 1.45 (1.13-1.72) over the 12 random-head climbs: the climbs do not need zeta's head. The random
  heads match some template head at 399 anyway (best s_head 0.09-0.20); tails moved 0.24-0.38 rad RMS and are no
  closer to the family (s_tail^min 0.10-0.13 before and after).
  V4: every uniform-start end keeps R(0.9)/R_end between -0.02 and +0.19: expensive. The needle keeps R(0.9) = 0.70-1.04,
  R(0.8) 0.28-0.64, R(0.7) 0.24-0.37; the needle's ends keep 0.79-1.02 at 0.9 (the template part; the climb's gain goes).
  V5 (t_base, c = -2; full needle excess 0.644, real-only 0.426). Uniform averages Rbar_p: 2: 0.32, 3: 0.28, 5: 0.26,
  7: 0.29, 11: 0.36, 13: 0.44, 17: 0.51, 19: 0.46, 23: 0.61, 29: 0.58, 37: 0.67, 47: 0.72, 61: 0.80, 79: 0.85, 97: 0.90,
  199: 0.99. Rate per unit s at pi/8 (mean of +-): 12.0, 10.2, 14.3, 6.9, 5.3 for 2, 3, 5, 7, 11; at pi/16 negative
  for p >= 7 (R slightly above 1: the needle is not a maximum along those primes). Uniform-average rate: 1.3 (p = 2),
  2.3, 4.6, 6.5, 9.3 (11), 14.4 (19), 12-30 for 23-89. The 80% of M1-H at 1500 (hole of p = 2): its four draws had mean
  2 - 2 cos = 0.68, not 2.
  Interaction: pairs (2,5) and (3,5) at pi/2: I = -0.81, -0.50 (superadditive); (5,7), (7,11), (11,13), (13,17), (17,19)
  at one or both angles: +0.3 to +2.1; sets 11-19, 23-61, 23-97: I = +1.10, +1.38, +2.33 (joint damage 2.19, 2.50,
  2.88 against summed 3.29, 3.88, 5.20); head noise eta = 0.1, 0.2, 0.3: E R 0.90, 0.60, 0.39 against the product of
  single small-angle terms 0.94, 0.75, 0.47. Decision V5: subadditive (12 of 17 usable). Per unit s, sets of mid primes
  still fall at 7-12.
  (d) The construction (real zeros of 2 Re(e^{i theta} f E_p) + C0, real-only weighting) is within 0.1 of the data at
  18 of 88 points with p <= 19: by the registered reading, mechanism (i) as constructed does not carry the small
  primes. The rest f_mis - f E_p has mean square 2(1 - cos dpsi) ln p / p within 1-3% at every p (e.g. 1.2845 against
  1.2876 at p = 5, 0.1834 against 0.1886 at p = 97), not the local AFE form.
  Post hoc (after the data, no fitted constant): mechanism (i) as the full-cycle average |<e^{-4i eps}>_phi|^2,
  eps = arg E_p, against the used-weighting data: within 0.1 at 68 of 88 points (p <= 19, rms 0.09), 162 of 176
  (23-89, rms 0.06), 67 of 77 (>= 97, rms 0.06, data 0.03 above: a little less damage); uniform averages rms 0.06, 0.03,
  0.05 (p = 2: 0.324 against 0.321). Small-amplitude limit: -ln R = 16 (1 - cos dpsi)/p per prime, uniform 16/p,
  i.e. 16 ln K/ln(K/p) per unit v_p = ln(K/p)/(p ln K) and 8 ln K/ln(K/p) per unit s: linear in v, at least 16 per
  unit v; it does not weaken as v -> 0. Mechanism (ii) (the rest, of size 2(1 - cos) ln p/p) adds no visible damage
  for p <= 89.
  Predictions (mine): V1a off the line yes; V1b mixed with flat 0.4-0.8 and the needle >= 0.9 yes; V2 (C) at 0.1 and
  0.2 everywhere no (two fail at 0.2), fails at 0.3 at about half no (23 of 27); V3 yes; V4 yes; V5: Rbar_2 0.1-0.3 no
  (0.32); the 80% from small draws yes; Rbar_p rising yes from p = 7; small-angle rates 5-16 for the head yes at pi/8,
  not at pi/16 for p >= 7; uniform-average rates 1-2 no (only p = 2); additive no; mechanism (i) as constructed no.
  Reading. (0) The climbed points are off the line, and their height comes mostly from the weight of complex pairs:
  with real zeros only, 0-30% of their excess remains, while the needle's excess is on real zeros and zeta has no
  complex zeros. A conjugate pair at L|Im rho| = 1.19 weighs up to 4.55 times two real zeros in D; the climbs make
  such pairs. So the user's suspicion holds: the conversion to the energy adds weight to off-line zeros. zeta's window
  has none (Riemann theorem), so the bridge does not depend on that weight; the torus does. Even the flat weighting
  keeps half the excess (a pair counts as two coincident zeros). (1) With the used weighting the climbed points
  satisfy (C) at r = 0.1-0.2 with y up to 1.71-1.76 n0, so for Lemma 2.0's pointwise conclusion they count, and their
  maximum against K is the right question (the user's correction of my M1-H reading, which said height cannot matter);
  at 1500 it should be measured in all three weightings. (2) The decay per prime is mechanism (i); the single-c_h law
  fails through the angle (steep at small angles, saturating at large ones), not through superadditivity; for many
  mid primes the combination is subadditive but still 7-12 per unit s. Next: an energy that does not reward off-line
  zeros (continuous through collisions, a complex pair never above two coincident real zeros), and the climbs redone
  on it.
- Analysis (the user, 12-13: "something must have gone wrong somewhere; analyze first"), 18:05 UTC on 12-12. Where the
  extra weight on off-line zeros came from, and what it affects. Post-hoc check rs_m1v_check.py fa23cb26... ->
  rs_m1v_check.txt (K = 399, t = 1002981).
  History. Round 39 (rs_stability.md §4) designed W~ = sum e^{iL Re rho} phi(Im rho): continuous through mergers, equal
  to the true zero sum for zeta under RH, and no amplification of off-line zeros; Round 50 planned steps 1-3 with it.
  Round 51 (§11 above) did step 4 (model -> zeta) by a contour at distance 1/L with Rouche; a contour integral gives
  sum e^{iL rho}, so the energy became sum e^{iL rho} w(L Im rho). On the torus this multiplies an off-line zero by
  e^{L |Im rho|}, as the explicit formula does for a zero off the line. Without the cutoff the family's energy blew up
  (10 to 10^8); with it the record says "close to the real-zero energy", but §11.4's own table has the cutoff energy
  53% and 66% above the real-zero energy for multiplicative phases at alpha = 1 (independent phases about 10%);
  "close" held at alpha = 2, 3. The probes of M1 sit at alpha about 1.2. At 399 a random configuration has 0.80 n0
  used against 0.55 n0 with real zeros only.
  Why it breaks the constraint. Step 4 needs zeta's point only; under RH (a theorem) zeta's model zeros are all real
  (0 complex at the three heights), so the weight is irrelevant there. Lemma 2.0 must control every (C)-point of the
  torus, where a random point has about 900 zeros off the line (24%) and 110-122 members weighted above twice a real
  zero. The torus statement thus has to bound points whose energy is raised by off-line zeros, the effect RH removes
  for zeta. In means it is a constant factor; maxima, climbs and the tilt seek it out.
  Check. Real zeros counted by sign changes on a grid 8 times finer agree with the finder at all 9 configurations
  (zeta 3820, needle 3611, references 2794 / 2834 / 2825, ends 3145 / 2982 / 2824 / 2762): no counting error. Complex
  members by u = L* |Im rho| in [0, .5), [.5, 1), [1, 1.5), [1.5, 2), >= 2 (weight e^u w(u) peaks near u = 1.2 at
  about 3): references 24-40 / 88-118 / 140-152 / 172-180 / 452, members weighted above 2: 110-122; needle
  174 / 18 / 0 / 0 / 6, 6; ends 22-58 / 80-184 / 280-354 / 48-156 / 20-374, 194-237. The climbs move pairs into
  [1, 1.5) (twice the references) and out of the cut band (the needle's end keeps 20 of 452).
  Affected. The needle is genuine (its complex members hug the axis; flat excess about +65% of the reference mean
  against +35% used), so M1 does not go away. The climbed peaks are artefacts of the weight. Every torus quantity
  since Round 51 carries it: (B) (about 30% of the mean from complex zeros), b (Rounds 52-56 include pairs in the taper
  band with sinh/cosh weights), beta_M, the needles' R and the DW fits; mean-level statements shift by a constant,
  statements about maxima, tilts and stability radii need re-measuring. Also zeta has all n0 zeros real against about
  76% for a random point, so under the flat weight zeta sits about 20% above the random mean.
  Options (not started; the user decides). (a) Back to the flat weight of Round 39, plus one lemma for step 4: at
  zeta's point the model's zeros in the strip lie within t^{-c} of the axis (RH lower bound, more Riemann-Siegel
  terms, Rouche, as in §11), so flat and analytic agree there up to a negligible term. The flat weight still counts a
  complex pair as two coincident zeros and keeps about half of the climbed excess (any continuous weight does at a
  merger), so the climbs must be redone on it. (b) Keep the analytic weight and run the concentration only over
  configurations with all zeros real: not a product set; Herbst on the uniform measure does not apply.
- Correction to the analysis above (18:14 UTC on 12-12): in W_J the two members of a conjugate pair share Re rho
  and the piece weights, so the pair enters as 2 e^{iL Re rho} cosh(u) w(u), u = L |Im rho|: at most 1.64 times two
  real zeros in amplitude (2.7 in energy), at u = 1.2. The "about 3" of the reply was one member's weight e^u w(u);
  D counts members separately (4.55). The flat weight removes the factor cosh(u). The conclusions stand.
- Rule M1-W (the user's go-ahead of 12-13 for the order: new weight, step-4 lemma, remeasure at 399; with the pasted
  additions: report the off-line fraction and the mean amplification at 399 and later at 1500 and 4000, since a
  K-dependence would touch the trends (beta_M's growth, R(theta, K) flat), not only a constant; take the lemma's
  target as |Im rho| <= delta/L, the near-coincident zeros treated separately; recheck mechanism (i)'s window premise
  and the single- and multi-prime decay under the new weight). Written at 18:14 UTC on 12-12, before any data.
  New energy E_delta: a zero's weight e^{iL Re rho} h(L Im rho), h(u) = cosh(u) w_cut(u/delta), delta = 0.5; so a
  pair counts 2 e^{iLx} cosh(u) w_cut(u/delta) <= 1.13 times two real zeros, nothing beyond u = 2 delta, and E_delta
  equals the used energy at every configuration whose zeros all have u <= delta (at zeta's point: none complex at
  399). Smooth through mergers (cosh of a square root is analytic in the discriminant). Programs: rs_newE.py (energy
  and gradient; the gradient checked against central differences before use), rs_m1w.py (one height per process),
  rs_m1woff.py, rs_m1wsingle.py, analysis rs_m1w_an.py.
  W1, off-line zeros. Random configurations: 24 at 399 (8 per part-2 height), 8 at K = 126 and 6 at 1500 (t_base of
  each). Per configuration, at L = 2 theta' + 2.0: fraction of zeros off the line (complex members over all zeros
  with |Im| < Y_CUT, and over those with u < 2); mean pair factor cosh(u) w(u) over pairs with u < 2; mean weight
  e^u w(u) of the amplified members; energy ratios used/flat and used/E_delta. Reading: "K-dependent" if the
  off-line fraction (u < 2) or the mean pair factor moves by more than 10% between 126 and 1500 beyond 2 SE; then
  beta_M's growth and R(theta, K) are flagged for re-measurement in E_delta.
  W2, means: 24 fresh references per height in E_delta; zeta and the needle in E_delta.
  W3, climbs on E_delta at the three heights (objective E_delta's PE at the same L*, part 2's step rule, 60 steps):
  starts needle, aligned, zeta head with 2 uniform tails, 2 random heads. R_new = kernel excess at the own probe
  (against the E_delta references) over the needle's. Pass = R_new > 1 + 2 sigma_R (sigma_R = the references' spread
  at the probe over the needle's excess). Decision W3: "the high points were the weight's artefact" if none of the 12
  uniform-start climbs passes; "not only the weight" if 3 or more pass; otherwise mixed. Reported: R_N, absolute
  PE/n0, complex fraction and real-only share at the ends.
  W4, (C) in E_delta at every end and the needle, r = 0.1, 0.2, 0.3 (15 descent steps and 4 random points); the
  largest y among (C)-points.
  W5, single and multi primes as V5 (t_base, c = -2) in E_delta; mechanism (i) as a full-cycle average and as the
  piece-windowed average (the cos^2 window of half-width lambda = 5.01 on the phase; the full-cycle form assumes the
  window spans whole cycles), against the data. Decision W5: "mechanism (i) holds in E_delta" if within 0.1 at >= 80%
  of the per-angle points for 23 <= p <= 89 and >= 70% for p <= 19; interaction decided as in V5.
  W6, the step-4 lemma (|Im rho| <= delta/L at zeta's point), written separately (bridge_lemma.md).
  Predictions (mine). W1: off-line fraction about 24% (all) and 12% (u < 2) at 399, mean pair factor about 1.3;
  roughly K-independent between 126 and 1500. W2: references 0.55-0.62 n0, zeta unchanged (0.75-0.79), needle excess
  about +0.40. W3: artefact (no uniform-start climb passes; ends at R_new 0.3-0.8); the needle-start climbs gain less
  (R_N 1.2-1.8). W4: (C) at r = 0.1 everywhere; the largest (C)-point y near the needle's level. W5: mechanism (i)
  holds; the windowed form differs from the full-cycle form only at p = 2 (by <= 0.05) and p = 3 (<= 0.02); mid
  primes still subadditive.

## Rule M1-W paused; the main line returns to the task under RH alone (2026-12-13, user)

The user (12-13): the torus problem is too hard; record the state, then attack "under RH only, |S(N)| = O(N log² N)"
directly. State of M1-W at the pause:
- Registered: rule M1-W (18:14 UTC), W1–W6 with predictions (above).
- Written: rs_newE.py (E_delta: weight e^{iL Re rho} h(L Im rho), h(u) = cosh(u) w_cut(u/delta), delta = 0.5;
  pe_grad_new, the analytic phase gradient in the tail primes; per-L variants used / flat / real-only / E_delta;
  offline_stats). rs_newE_check.py at K = 399, t = 1002981 (output rs_newE_check.txt): the used variant reproduces
  rs_fastF.energies to 4e-16; analytic gradient against central differences (step 1e-4) at p = 23, 131, 257, 397
  agrees to about 1e-4 relative on a random configuration and on uniform0.end (p = 131 there: 2e-3); the needle
  disagrees at p = 23 (-1.117e3 analytic, +4.368e3 difference), its other three primes agree. Not investigated;
  suspected a zero merger inside the difference step (as at K = 1500, t = 14148252 earlier).
- Not done: W1 (rs_m1woff.py), W2–W5 (rs_m1w.py, rs_m1wsingle.py, rs_m1w_an.py), W6 (bridge_lemma.md). No run was
  started; no M1-W data exist, and none of the predictions above has been tested.
- To resume: first the needle's p = 23 check (steps 1e-5 and 1e-3, the zero sets at psi +- h), then W1.
Same day: OpenAI's manuscripts of 12-12 (abc, ERH for Dedekind zeta) checked for usable tools at the user's request;
verdict in openai_tensor_route.md (RH-strength output, no help for the task). The RH-only line: rh_only.md.

## Rule M1-W resumed for W2–W4 at 399, with a registered overlap measure (2026-12-12, 19:18 UTC, before any W2–W4 data)

The user (12-13 local): run W3 and W4 at 399 first, keep (b) of rh_only.md as the fallback; R′ (rh_only.md §3 (a))
must be quantitative, otherwise M1's difficulty hides inside it: an overlap O with (i) energy > C n0 ⟹ the best
template overlaps by at least δ(C), δ(C) independent of K, and (ii) under RH/GRH zeta's best overlap stays below δ(C)
for large K. With the 1/p-weighted relative overlap zeta's best overlap falls only like lnlnln K / lnln K (small primes
can be matched by a template), so δ(C) must really not depend on K. Partial needles and holed configurations are not
counterexamples to R′ but fix how large δ(C) can be. Register O first; record (excess factor, best overlap) for every
end, the partial-needle family θ ∈ [0.5, 0.7] and the holed family. The user wrote min_T O in (i); with O an overlap the
condition has to be on the best template, so it is registered as max_T O (equivalently min_T of a distance).

(1) Validation done before the run (rs_newE_diag.py, rs_zcount.py, rs_zcount_test.py; K = 399, t = 1002981). The
analytic gradient at the needle, p = 23, is right: -1.1169e3 against central differences -1.1168e3, -1.1169e3,
-1.1171e3, -1.1178e3 at h = 1e-3, 3e-5, 3e-6, 1e-6. The failing steps (3e-4, 1e-4, 1e-5) are zero-finder errors near
near-double zeros (a real pair 6.9e-4 apart, complex pairs with |Im| 5e-4 and 9e-4): the found count with |Im| < 0.12
was 3804 or 3802 where the argument principle gives 3803 (3803 at psi itself). The argument-principle count costs
1.6–5 s. Rule for every state in W2–W4: count the found zeros with |Im| < 0.12; if the count differs from the last
verified count, recount by the argument principle; if the two disagree the state is discarded (a failed step in a
climb or descent, a skipped point in a ball, a redraw for a reference). Starts, ends and references are always
recounted. Discards are counted and reported.

(2) Templates T: completely multiplicative g(p) = χ(p) p^{iτ0} for p not dividing q, free values at p | q (counted as
matched). (A) q = 1, τ0 = t − cK, c ∈ [−15, 3]; (B) every primitive χ mod q, q ∈ {3, 4, 5, 7, 8, 11, 12, 13}, τ0 = t −
(c′/q)K, c′ ∈ [−15, 3]. τ0 grid step 0.02, then the best grid point refined on a 0.002 grid over ± 0.02.
For prime phases ψ (head included):
  O_1(ψ, T) = Σ_{p≤K} cos(ψ_p − arg g(p))/p / Σ_{p≤K} 1/p,
  D²(ψ, T) = Σ_{p≤K} (1 − cos(ψ_p − arg g(p)))/p (the pretentious distance, unnormalized),
  O_w(ψ, T) = as O_1 with weights w_p = ln(K/p)/p.
Reported: max_T O_1, min_T D² (the same maximizer), max_T O_w, and the maximizing template (q, χ, c) for each.

(3) Excess factor. The E_δ references (W2: 24 fresh uniform configurations per height) give the mean curve; the needle
(c* of the 2b file) in E_δ gives its own probe d0_new (largest kernel excess over d0). For a configuration:
C_obs = its kernel E_δ energy at d0_new over the references' mean there; y = its kernel excess there / n0;
R_new = its kernel excess over the needle's. Also the 2b probe values (W3's objective is E_δ's PE at the 2b L*).

(4) Configurations per height: the references; zeta (ψ = 0); the needle; W3's starts and ends (needle, aligned,
uniform0, uniform1 from the 2b file, two random heads with uniform tails, fresh); partial needles θ ∈ {0.5, 0.55, 0.6,
0.65, 0.7}, c = −2, η = 0, four tail draws each; the holed family of M1-C: the first k primes at zeta's values, the
template τ0*(k) best on the hole (c ∈ [−5, 3], weights w_p), primes up to K^θ aligned with it, the rest uniform,
k ∈ {1, 2, 3, 4, 6, 8, 12}, θ = 1 (one draw) and θ = 0.9 (two draws).

(5) Readings, besides W3 and W4 as registered (W4 reported in both forms: absolute PE ≥ y/2 as in V2, and the excess
over the reference mean at L* keeping at least half).
  R′-1 (qualitative): an end is a non-template high point if it passes W3 (R_new > 1 + 2σ_R), satisfies (C) at r = 0.1
  in the excess form, and its max_T O_1 is at most zeta's + 0.05. One or more at any height: "R′ in O_1 fails at
  K = 399 up to that end's C_obs". None: consistent.
  R′-2 (the threshold curve): for C ∈ {1.5, 2.0, 2.5}, δ̂(C) = the smallest max_T O over all measured configurations
  with C_obs ≥ C, and the gap δ̂(C) − (zeta's max_T O), in O_1 and O_w; in D², the largest min_T D² over those
  configurations against zeta's min_T D². A positive gap at some C at or below the needle's C_obs is what (i) and (ii)
  need at this K; 1500 and 4000 later give the trend.
Predictions (mine): W3 as registered (artefact; uniform-start ends at R_new 0.3–0.8). Zeta: C_obs 1.2–1.4, max_T O_1
0.45–0.6 (2, 3, 5 matchable). Needle: C_obs 1.8–2.1. Partial needles: C_obs at most 1.2, max_T O_1 0.6–0.75. Holed,
θ = 1, k ≤ 4: C_obs near the needle's, max_T O_1 at least 0.85. Ends: max_T O_1 within 0.05 of their starts'.
R′-1: none. R′-2: in O_1 a positive gap at C = 2.0 (at least 0.25), at C = 1.5 positive unless an end reaches 1.5;
O_w's gaps smaller than O_1's (its weight sits on 2, 3, 5).
Program: rs_m1w.py (one height per process, 2 threads), analysis rs_m1w_an.py.
- Procedure notes (19:45 UTC, no W2–W4 data looked at except the smoke test below). Three local runs were started at
  19:3x UTC and stopped after a few minutes at the user's instruction (run on the server); their partial logs were
  deleted unread. A smoke test (nref 2, nsteps 3, seed 99, scratchpad) showed one fresh random-head start whose found
  count disagreed with the argument principle, so before the server run: the check band was narrowed from |Im| < 0.12 to
  |Im| < 0.10 (above 1/L at every probe used; E_delta weighs only L|Im| < 1), random-head starts are redrawn on a
  mismatch and fixed starts retried with a 1e-7 jitter (up to 10 tries). Definitions, families and readings unchanged.
  Server run: rs_m1w.py sha256 3d68e72e158dc3e3…, seed 74, nref 24, nsteps 60, three heights.
- Local run (the user's decision, 19:38 UTC): the same three jobs (rs_m1w.py 3d68e72e…, seed 74, nref 24, nsteps 60) on this
  machine, outputs m1w_399_<t>_local.npz/.txt so the server copies (same program, same seed) cannot overwrite them.
- Server copies stopped at 19:38:44 UTC on the user's instruction (13.5 min in, W3 at the second or third start), no files
  returned. The local run is the only W2–W4 run.
- Speed change before any W2–W4 data (19:43 UTC, the user agreed after the local estimate came to about an hour per
  height): the argument-principle count samples the box at step Y/4 instead of Y/8 (the refinement keeps it exact;
  rs_zcount_test.py gives the same counts, 3803 at the needle and its three -h neighbours, 3212 at the random point,
  in 0.9 s instead of 1.7 s and 2.7 s instead of 5.1 s); inside climbs and balls the recount is triggered only by an
  odd change of the found count (the finder's misses seen so far are single zeros; a complex pair crossing the band
  edge moves the count by two), while starts, ends, references and measured configurations are always recounted.
  This check is weaker than the registered one; even-numbered misses would pass. Restarted: rs_m1w.py edd0bf13b5f48656…,
  rs_zcount.py c2917ad51fb97e27…, seed 74, nref 24, nsteps 60, outputs m1w_399_<t>_local; the earlier local start (about 6 min,
  inside W2) was stopped and its logs deleted unread. A families-only smoke test (W4 skipped by a test switch, nref 2,
  nsteps 0, seed 99) runs alongside to catch errors in the last section early.

## Rule M1-W at 399: results (local run, analysed 2026-12-12, about 20:10 UTC)

Runs: rs_m1w.py edd0bf13b5f48656…, rs_zcount.py c2917ad51fb97e27…, seed 74, nref 24, nsteps 60; t = 1002981, 1003107,
1003232 (the windows overlap by about 94%, so zeta's three values are one observation; references, climbs and families are
fresh draws at each height). 1116–1258 s per height; argument-principle counts 111–148, discarded states 9–21.
Outputs m1w_399_<t>_local.npz/.txt, analysis m1w_399_local_an.txt.
Procedure notes. (1) At t = 1003107 the exact needle failed the count check (near-double zeros) and was not measured; its
W3 start (the same template after one 1e-7 jitter) was measured and stands in for it in the per-height table. rs_m1w_an.py
got a display-only fallback for this case; no decision reads that row. (2) The families-only smoke test (seed 99) ran
without errors.

Registered readings.
- References (24 per height): C_obs 1 ± 0.041–0.045 (σ_R 0.042–0.045); max_T O_1 0.734–0.744, min_T D² 0.535 ± 0.035
  (mean ± sd over 72; range 0.442–0.593), max_T O_w 0.879–0.881; 23.7–24.0% of the zeros complex.
- Zeta: C_obs 0.944, 0.935, 0.934 (y −0.032 … −0.038 n0), no complex zeros; O_1 0.732–0.734, D² 0.547–0.553, O_w 0.877.
- Needle: C_obs 1.975, 1.993 (2.010 for the jittered start at 1003107); excess +0.550 … +0.575 n0 at d0_new = −3.70.
- W3: 0 of 12 uniform-start ends pass; ends at R_new −0.014 … +0.045, C_obs 0.986–1.045; climbs of 23–44 steps.
  Decision as registered: the high points were the weight's artefact. Ends keep their starts' overlaps (|ΔO_1| ≤ 0.025).
- W4: the absolute form of (C) holds at r = 0.1 for all 20 points (needle and needle ends fail at r = 0.3, the needle at
  1002981 already at 0.2). The excess form fails at r = 0.1 for every point, the needle included: there is no largest y
  with excess-form (C).
- R′-1: no non-template high point (consistent).
- R′-2: C = 1.5: 15 configurations (the needles with their W3 starts and ends, holes k = 4 and 6 at θ = 1, hole k = 2 at
  θ = 1 at 1003232); δ̂ in O_1 0.979, gap +0.245 over zeta's 0.733; in O_w 0.974, gap +0.097; largest min_T D² 0.044
  against zeta's 0.549. C = 2.0: two configurations (the needle's start and end at 1003107), δ̂ O_1 1.000, gap +0.266,
  O_w gap +0.122, D² 0.001. C = 2.5: none.

Predictions (19:18 UTC on 12-12) against the data.
- W3 artefact: right. Uniform-start ends at R_new 0.3–0.8: wrong (−0.01 … +0.05; see the 2b probe below).
- Zeta C_obs 1.2–1.4: wrong (0.93–0.94). Zeta max_T O_1 0.45–0.6: wrong (0.73, the references' level).
- Needle C_obs 1.8–2.1: right.
- Partial needles C_obs at most 1.2: right (largest single value 1.143). Their max_T O_1 0.6–0.75: right for θ ≤ 0.55
  (0.74–0.75), above for θ ≥ 0.6 (0.76–0.83).
- Holed, θ = 1, k ≤ 4, C_obs near the needle's: wrong for k = 1, 3 (0.63–0.78) and for k = 2 at two heights (0.69, 0.71;
  1.92 at 1003232); k = 4 at 1.67–1.70. Their max_T O_1 at least 0.85: right (0.98–1.00). For k ≤ 3 the template chosen on
  the hole matches it exactly (D² ≤ 0.001): these configurations are needles at another τ0.
- Ends' O_1 within 0.05 of their starts': right. R′-1 none: right. R′-2 gaps in O_1 (+0.266 at C = 2.0, +0.245 at
  C = 1.5) and O_w smaller: right.
- m1_prime.md §21 (19:35 UTC): partial retention well below θ^6, closer to θ^16: half right. R_new means over the three
  heights (11–12 draws, se 0.010–0.019): 0.015, 0.010, 0.012, 0.061, 0.053 at θ = 0.5, 0.55, 0.6, 0.65, 0.7, against
  θ^6 = 0.016, 0.028, 0.047, 0.075, 0.118 and θ^16 ≤ 0.003. ln R / ln θ = 6.5 at θ = 0.65 and 8.3 at θ = 0.7; for θ ≤ 0.6
  R is within about one se of 0.

Not registered (descriptive, written after the analysis).
- W3's objective and its reading sit at different probes. The climbs maximized E_δ at the 2b probe (d0 = +1.35, +1.50,
  +2.75), while R_new and C_obs are read at the needle's E_δ probe d0_new = −3.70. At the 2b probe the 12 ends gained
  kernel excess +0.123 … +0.267 n0 (starts −0.033 … +0.035), i.e. 0.25–0.54 (mean 0.40) of the needle's kernel excess
  there (+0.456 … +0.498 n0), with overlaps unchanged. Zeta itself has +0.195 … +0.208 n0 there (0.42 of the needle). At
  the probe they climbed, the ends reach about zeta's level, about half the needle's; at d0_new they gain nothing.
- B6: the chain uses only d = L′ − 2θ′ ≥ log 2π − δ = 1.54 (at K = 1500 the stretch [1.54, 3.54]); d0_new = −3.70 is never
  used. The 2b probes sit at or just below the lower end of that stretch. So the registered readings test the template
  mechanism at the needle's strongest probe, not where the chain needs the bound; near the stretch the separation at
  K = 399 is about a factor 2 in excess (needle 0.46–0.50 n0, best non-template end 0.27 n0, zeta 0.20 n0). The needle's
  peak moves with c (Round 73), so other members of the template family peak inside the stretch.
- Exponent against the registered min_T D²: c_D = −ln R / D² = 7.3 and 8.4 for partial needles θ = 0.65, 0.7; 8.3–10.7 for
  the holed points with k ≥ 4 (θ = 0.9 and 1). At this one K this is far above c > 1 (GRH) and c > 3 (RH only, characters
  through Vinogradov–Korobov) that the argument R′ ∧ (Z) ⟹ U* needs.

POST HOC (rs_m1w_post.py, not registered; m1w_399_<t>_post.txt): D²_{>P0} = Σ_{P0<p≤K} (1 − cos Δψ_p)/p, minimized over
the registered template family, P0 = 7 and 13.
- References: D²_{>7} 0.379 ± 0.018 (range 0.328–0.410), D²_{>13} 0.346 ± 0.017 (0.293–0.375). Zeta 0.400 and 0.361.
  W3 ends 0.365–0.387 and 0.334–0.351 (family means).
- Partial needles θ = 0.5 … 0.7: D²_{>7} 0.34–0.39, D²_{>13} 0.33–0.35, inside the references' range. Minimizing over the
  family (q ≤ 13, τ0 over 18K/q) aligns a random point's medium primes about as well as the partial needle's own template
  aligns its tail (θ = 0.7: Σ over K^0.7 < p ≤ K of 1/p = 0.357). At K = 399 the large-prime distance does not separate
  partial needles with θ ≤ 0.7 from random points; their energies are also within 0.07 of the needle-relative zero.
- Each of the 39 configurations with R_new ≥ 0.15 (excess ≥ 0.087 n0) has D² ≤ 0.213, D²_{>7} ≤ 0.173, D²_{>13} ≤ 0.169,
  against ≥ 0.442, ≥ 0.328, ≥ 0.293 for every reference. Between R_new 0.10 and 0.15 random-level distances appear
  (partial-needle draws, 2–3 σ_R above 0). Holes at p ≤ 7 have D²_{>7} = 0 and R_new from −0.34 to +0.92 (where the template's
  peak falls), so D²_{>7} misses damage at small primes; R′ is one-sided and this does not contradict it.
- −ln R / D²_{>7}: 7.6 and 8.5 (partial θ = 0.65, 0.7), 10.4–12.1 (holes θ = 0.9, k ≥ 4), 12.5 and 17.1 (holes θ = 1,
  k = 12 and 8).

Reading. At K = 399, in the kernel form of E_δ: (a) no uniform-start climb reaches the needle's level at either probe;
(b) everything with R_new ≥ 0.15 at d0_new is template-near in every distance used; (c) zeta sits among the random
points in every distance (O_1, D², D²_{>7}, D²_{>13}); (d) near the chain's probes, tuned non-template points reach
about zeta's level, half the needle's. What decides R′ is how (d) moves with K: the needle's excess should grow like
log K, the tuned non-template excess like the dimension count (≈ 1/log K of the T^K plateau, heuristic). Proposal (not
registered): W3′ at K = 1500 with one probe d* in [1.54, 3.54] for both the objective and the reading, the needle's c
re-optimized for d*, zeta and the families read at d*.

## Rule W3′ registered (2026-12-12, 20:33 UTC, before any W3′ data)

Source: the user's three points (pasted on 12-13, after the M1-W results): (1) test U* directly on zeta's own windows,
without climbing, first; (2) write the dimension-count prediction for ρ as an explicit formula and fix in advance the
criterion for ρ(1500) against ρ(399); (3) keep the search strength comparable across K and report convergence curves,
so that "ρ falls" can be told from "the search was too weak".

Notation. d := L − 2θ′ (θ′ at the window centre). Kernel at position d0: the kernel of rs_m1w.py (flat on
[d0, d0 + log 2], cos² tapers of width 0.3, weights summing to 1); E_k(x; d0) := Σ_d k_{d0}(d) PE_x(2θ′ + d)/n0 (E_δ,
δ = 0.5). m_K(d0) := the mean of E_k over uniform random configurations at the same K0; ex(x; d0) := E_k(x; d0) − m_K(d0).
d* := 2.20. D* := {1.85, 1.90, …, 2.50}: the kernel positions NA_B allows at K = 1500 (log 2π < d0 < 2θ′ − 4 log 16 −
log 2 − δ = 2.54); B6's stretch [1.54, 3.54] is what these kernels cover. The same d*, D* are used at every K.

Part (1): U* on zeta's windows (rs_ustar.py 566a3a01feb81d8e…, analysis rs_ustar_an.py 2a1f85bd7d27443e…).
- Windows. A window [t, t + 2√t] must lie in one cell [2πK², 2π(K + 1)²) (make_model), and a cell admits about 7.55 K
  starting points, less than two window lengths: disjoint windows come from different K. For K0 ∈ {126, 399, 800, 1500}:
  K_i = K0 − 12 + i, i = 0, …, 23, t_i = 2πK_i² + (0.02 + 0.96 u_i) R_i, R_i the cell's allowed range, u_i uniform from
  the generator seeded (74, K0, i, 0). In each window: zeta's model zeros with the count check (found zeros with
  |Im| < 0.10 against the argument principle) and the absolute E_δ curve on d ∈ [−4, 6]; at even i one uniform random
  reference at the same t (seed (74, K0, i), redrawn on a mismatch, at most 6 draws). 24 windows and 12 references per K0.
- Per window: A := E_k(x_ζ; d*), ex := A − m_K(d*), and the maxima over D*, A_D and ex_D. Per K0: median, q90 and max
  over the windows that pass the count check, with bootstrap SE (2000 resamples of windows; for ex the references are
  resampled jointly). A window failing the count check is reported and left out (zeta cannot be jittered).
- Trend. Weighted least-squares slope b of each statistic on θ′ (mean over the K0's windows) across the four K0, SE_b
  from the bootstrap; s_log := statistic(399)/θ′(399), the slope of a statistic proportional to log K. Bounded-compatible:
  b ≤ 2 SE_b. Log-compatible: b ≥ s_log − 2 SE_b. Also the ratio statistic(1500)/statistic(399) with a 95% bootstrap
  interval, against θ′(1500)/θ′(399) ≈ 1.22.
- Primary statistics: max_i A and max_i ex (the user's max_i ex_{d*}(x_ζ(t_i))/n0; U* bounds the absolute energy, so A
  is read as well). Verdict: "against U* at these K" if both primaries are log-compatible and not bounded-compatible;
  "no sign against U*" if both are bounded-compatible and not log-compatible; otherwise "undecided". This verdict is about
  U* and does not depend on R′.
- Predictions (mine). At most 2 windows per K0 fail the count check. At 399: median A in [0.6, 0.9], median ex in
  [0.1, 0.3] (zeta had +0.20 n0 at the 2b probes). m_K(d*) within ±0.1 across the four K0. Medians of A and ex constant
  across K within ±0.05; max − median shrinking with K (a sum over K pieces); verdict "no sign against U*". Reason
  (heuristic): the kernel at d* covers α = 1 + d/(2θ′) ∈ (1.13, 1.33), where the GUE form factor of zeta's zeros is 1,
  a K-independent level per zero.

Part (2): ρ at one probe, prediction and criterion.
- Objective and reading at the same kernel position d*. Needle N_K: the q = 1 template n^{iτ0}, τ0 = t − cK, c
  maximizing ex(·; d*) over c ∈ [−6, 3] (grid 0.25, then 0.05 around the best). ρ_K := max over the climb ends of
  ex(end; d*)/ex(N_K; d*); ρ̄_K := the mean over the ends. σ_K := bootstrap SE of ρ_K (resampling ends), σ := (σ_399² +
  σ_1500²)^{1/2}; the same for ρ̄.
- Dimension count, explicit (heuristic; rs_maier.md §5.2 "degrees-of-freedom law", Rounds 47–48). The non-template excess
  that local ascent over the D_K tail phases reaches from generic starts is
    T_K(d*) ≈ β (D_K / K) m_K(d*),   D_K = π(K) − π(√K),
  β the ratio of tuned excess to mean on T^K (β ≈ 1 under the old weight). D_K/K = 25/126 = 0.1984, 70/399 = 0.1754,
  130/800 = 0.1625, 227/1500 = 0.1513. Calibrated at 399 (β not assumed): T_1500/m_1500 = 0.8626 · T_399/m_399, with T
  read as the mean excess over the 12 ends (ρ̄ m-normalized). At 399 under M1-W's reading the count gave 0.10 n0 where
  the ends reached 0.12–0.27 n0 (β_eff ≈ 1.9); the calibration removes β. Needle (old-weight data, §5.2 and the α = 1
  table, excess ≈ 0.205(θ′ − 2.33) n0, both read as heuristics for E_δ): ex(N_1500)/ex(N_399) ∈ [1.22, 1.36]. Hence
    ρ_1500/ρ_399 ≈ 0.8626 · (m_1500/m_399) / (ex(N_1500)/ex(N_399)) ≈ 0.63–0.71 for m_1500/m_399 = 1.
- Criterion (the user's, made exhaustive): (A) ρ_1500 ≤ 0.819 ρ_399 + 2σ (0.819 = log 399/log 1500): compatible with
  ρ ≍ 1/log K. (B) ρ_1500 ≥ ρ_399 − 2σ: compatible with "ρ does not fall". A only: falling. B only: not falling; R′'s
  constant C0 would have to grow with K. Both: undecided at this precision. Neither: falling more slowly than 1/log K.
  The same criterion is applied to ρ̄; if ρ and ρ̄ give different outcomes the result is undecided.
- Prediction (mine): A only, ρ_1500 ≈ 0.67 ρ_399; ex(N_1500)/ex(N_399) in [1.22, 1.36]; T_1500/m_1500 within ±30% of
  0.8626 T_399/m_399.

Part (3): search strength.
- 12 starts per K at three heights (at each: two with zeta's head and a uniform tail, two with uniform head and tail),
  at 399 and at 1500. The 399 climbs are rerun under this protocol (M1-W's climbs had another objective).
- Climbed coordinates: the tail prime phases (p > √K). Step: per-coordinate RMS s, s0 = 0.1, ×1.3 up to 0.6 after a
  gain, ×0.5 after no gain or a count mismatch; the same at both K, so the total perturbation per step is s √D_K
  (reported). Budget: at most 120 steps, stop when s < 0.004.
- Objective = reading: E_k(·; d*), gradient = kernel-weighted sum of the single-L gradients (the K × n0 products once).
- Convergence: the objective after every step is stored and plotted per end. An end counts as converged if its last 20
  steps gained less than 5% of its total gain. If fewer than 9 of 12 ends converge at either K, the comparison is
  labelled search-limited and the outcome undecided whatever ρ says.
- Zeta's values at d* come from part (1).
Order: part (1) now, local (4 processes × 2 threads: 1500 in two halves, 800, then 399 and 126). Parts (2)–(3): program
written and hashed before its run; 399 local; 1500 needs the server, the user decides on the cost.
- Addendum (20:36 UTC, before any part (2) data; part (1) running): programs for parts (2)–(3) are rs_w3p.py
  900b4faf8696213f… and rs_w3p_an.py 8adf1234bd253477…. The three heights at each K0 are part (1)'s windows i = 4, 12, 20
  (K0 − 8, K0, K0 + 8). During the needle's c scan the zeros are found without the count check; the chosen template is
  checked (1e-7 jitter retries). The kernel gradient was checked against central differences at K0 = 60 (outside the
  registered set): relative agreement about 1e-6 on three tail coordinates; the objective equals the kernel of the
  curve. Run layout: 399 locally (three processes, one per window); 1500 on the server only after the user decides.
- Procedure note (part (1) running): the wrapper's wait loop used pgrep, which Git Bash lacks, so the wrapper ended
  after the 399 and 126 jobs while the 1500 and 800 jobs kept running; a second waiter (ps) was started. The jobs
  themselves were not touched. Started 20:33:40 UTC.
- Part (1) results (run 20:33:40–20:51 UTC; ustar_<K0>_<i0>.npz/.txt; analysis ustar_an.txt).
  Count check: all windows passed except one at K0 = 800 (K = 792), left out as registered (23/24 there). References:
  12 per K0 (12, 12, 14, 17 draws); kernel mean m_K(d*) = 0.5676, 0.5690, 0.5730, 0.5647 at K0 = 126, 399, 800, 1500
  (sd over references 0.071, 0.022, 0.018, 0.010).
  Zeta, per K0 (126, 399, 800, 1500; bootstrap SE in brackets):
    A    median 0.752, 0.768, 0.755, 0.759; q90 0.819, 0.806, 0.777, 0.788; max 0.842, 0.819, 0.784, 0.801 (≤ 0.010)
    ex   median 0.184, 0.199, 0.182, 0.195; q90 0.251, 0.237, 0.204, 0.223; max 0.275, 0.250, 0.211, 0.236 (≤ 0.026)
    A_D  max 0.887, 0.847, 0.803, 0.815; ex_D max 0.301, 0.270, 0.221, 0.240.
  Trends in θ′ (slope ± SE against s_log): A.max −0.018 ± 0.004 (s_log 0.137); ex.max −0.009 ± 0.006 (0.042); every one
  of the twelve statistics is bounded-compatible and none log-compatible. Ratios 1500/399: A.max 0.978 [0.964, 1.002],
  ex.max 0.946 [0.874, 1.027], against θ′ ratio 1.221. Verdict as registered: no sign against U* (K ≤ 1500).
  Predictions: all right (count failures ≤ 2 per K0; 399 medians A 0.768 in [0.6, 0.9] and ex 0.199 in [0.1, 0.3]; m_K
  within ±0.1 across K0, in fact ±0.005; medians constant within ±0.05; max − median 0.090, 0.051, 0.029, 0.041, shrinking
  except the last step).
  Reading. At d* zeta's kernel energy is 0.76 n0 at every K from 126 to 1500, a constant 0.19 n0 above the torus mean,
  which is itself constant; the spread over windows shrinks. U* is asymptotic and the chain uses these probes only from
  K ≈ 1050, so this is evidence, not proof; but there is no trend to extrapolate. The 0.19 n0 is also the level the
  M1-W climbs reached at the 2b probes (0.12–0.27 n0).
- Addendum 2 (20:56 UTC; the user: 多跑点东西，没问题的. Before any part (2) result was looked at and before any data
  at the new K0; the 399 climbs have finished, their energies not yet read):
  (a) Part (2) at K0 = 800 as a third point, locally, windows i = 4, 12, 20, the same program and protocol. It does not
      enter the 399-against-1500 decision. Prediction: ρ_800/ρ_399 ≈ (D_800/800)/(D_399/399) · (m ratio)/(needle ratio)
      = 0.926/[1.116, 1.190] = 0.78–0.83 (needle ratio from θ′ or θ′ − 2.33). Reported with two fits over K0 = 399, 800,
      1500: ρ_K = const and ρ_K = κ/θ′, χ² of each with the bootstrap σ.
  (b) Part (1) at K0 = 4000 on the server (rs_ustar.py 566a3a01…, 24 windows K = 3988–4011, 12 references, seed 74).
      Analysis: rs_ustar_an.py over the five K0, rules unchanged (s_log anchored at 399). Prediction: medians A in
      [0.74, 0.78] and ex in [0.16, 0.22]; max A ≤ 0.82; verdict still "no sign against U*".
  (c) Part (2) at K0 = 1500 on the server as registered: 12 processes, one per (window, start); outputs
      w3p_1500_<i>_<s>.npz.
- Part (3) revised (20:59 UTC, before any data of the revised search). What happened under the registered search
  (rs_w3p.py, K0 = 399, w3p_399_<i>.npz/.txt, analysis w3p_399_an.txt): 0 of 12 ends converged by the registered
  criterion. The climbs stopped after 20–38 steps by the step floor while the objective was still rising: gains and
  failures alternate (+.+.+.), and ×1.3 after a gain with ×0.5 after a failure shrinks s by 0.65 per pair down to 0.004;
  the last 20 steps carried 25–100% of each climb's total gain. By the registered rule this comparison is search-limited
  (undecided). Old-rule readings, descriptive: ρ_399 = 0.298 ± 0.014, ρ̄_399 = 0.212 ± 0.015, needle ex 0.80 n0 (c −2.25
  … −2.55), zeta ex 0.19–0.23 n0 at the three windows. The same step rule ran the M1-W climbs (23–44 steps), so their
  ends are probably not converged either. The old-rule 800 run was stopped after about 2 minutes, logs deleted unread;
  the old-rule 1500 task on the server was withdrawn (stop requested before any result was returned).
  Revised search (rs_w3p2.py f1fe4899625dfe94…, analysis rs_w3p2_an.py 983fd5ca937f856d…): ×1.2 (cap 0.6) after a gain,
  ×0.7 after no gain or a count mismatch; when s < 0.004 it restarts at 0.02 (restarts counted). Stop after at least 60
  steps when the last 30 steps gained less than 2% of the total gain (the end is then converged), or at 200 steps (not
  converged). Search-limited: fewer than 9 of 12 converged at either K. Everything else unchanged: d*, the needle's c
  scan, starts and seeds, the definitions of ρ and ρ̄, the criterion (A)/(B), and the prediction ρ_1500/ρ_399 ≈ 0.63–0.71.
  New predictions: at 399 at least 9 of 12 ends converge within 200 steps; ρ_399 (revised) in [0.30, 0.60] and
  ρ̄_399 > 0.212 (the old-rule ends were still rising). Order: 399 locally first; if it is not search-limited, 1500 on
  the server and 800 locally with the same program; if it is, the budget is raised and registered again before 1500.
- Procedure note (21:00 UTC): both servers are unreachable tonight (the rented one was shut down by the user; the
  friend's gateway is not serving); nothing was uploaded. Everything runs locally instead, at most 4 processes × 2
  threads, from the queue w3p_jobs.txt: part (2) at 1500 as twelve (window, start) jobs, part (1) at 4000 as twelve
  two-window jobs, part (2) at 800 as three window jobs. The 1500 and 800 jobs start only if the revised 399 run is not
  search-limited (as registered).
- Revised search at 399 (w3p2_399_<i>.npz/.txt, 21:00–21:04 UTC, analysis w3p2_399_an.txt): 12 of 12 ends converged
  (64–96 steps, 5–6 restarts each). ρ_399 = 0.376 ± 0.023, ρ̄_399 = 0.254 ± 0.021; needle ex at d* 0.76–0.83 n0 (c −2.25
  … −2.55); zeta ex 0.19–0.23 n0; mean end ex / m (T/m) = 0.357. End ex 0.107–0.312 n0: the mean end sits at zeta's
  level, the best at about 1.5 times it. Predictions of the revision: ≥ 9/12 converged right (12/12); ρ_399 in
  [0.30, 0.60] right (0.376); ρ̄_399 > 0.212 right (0.254). Not search-limited, so 1500 and 800 run with rs_w3p2.py
  (queue w3p_jobs.txt, three processes, from 21:06 UTC), part (1) at 4000 in the fourth slot since 21:00 UTC.
- Parts (2)–(3) results with the revised search (1500 and 800: 21:04–01:26 UTC, w3p2_<K0>_<i>[_<s>].npz/.txt;
  analysis w3p2_an.txt; curves w3p2_convergence.png).
  Counts: 399 12/12 ends converged; 800 12/12; 1500 10/10 after two ends (window 12, starts 1 and 3) failed the end count
  check and were left out as registered (those two climbs also had 28 and 19 discarded steps; at 1500 every climb had
  9–28 discarded steps of 65–86, against 0–3 per climb at 399). Climbs 64–96 steps, 5–7 restarts.
  Needle at d* (c re-optimized, c −2.25 … −2.65 at every K): ex 0.798, 0.885, 1.013 n0 at K0 = 399, 800, 1500.
  Zeta at d*: ex 0.19–0.23, 0.16–0.21, 0.19–0.22 n0 at the climb windows.
  ρ (max over ends): 0.376 ± 0.023, 0.260 ± 0.005, 0.195 ± 0.005. ρ̄ (mean): 0.254 ± 0.021, 0.219 ± 0.009, 0.161 ± 0.010.
  Best end ex: 0.312, 0.229, 0.199 n0; mean end ex: 0.203, 0.194, 0.162 n0 (T/m 0.357, 0.338, 0.288).
  Registered decision, 399 against 1500: σ = 0.024 (ρ), 0.023 (ρ̄); (A) holds and (B) fails for both: falling; not
  search-limited. Outcome: ρ falls, compatible with ρ ≍ 1/log K or faster, not compatible with "ρ does not fall".
  Predictions: needle ratio 1.269, inside [1.22, 1.36] (right); T/m at 1500 0.288 against 0.8626 × 0.357 = 0.308 (±30%:
  right); ρ_1500/ρ_399 = 0.517 against 0.63–0.71 (falls faster than predicted), ρ̄ ratio 0.633 (inside); "A only" right.
  800 (addendum, not in the decision): ρ_800/ρ_399 = 0.69 against the predicted 0.78–0.83 (faster), ρ̄ ratio 0.86 (slower).
  Fits over 399, 800, 1500 (registered for the addendum): ρ = const χ² 125, ρ = κ/θ′ χ² 62 (2 dof each): both rejected,
  ρ falls faster than 1/log K. Descriptive: a power law ρ ∝ K^b gives b = −0.48 ± 0.04 (χ² 0.4, 1 dof); ρ̄: b = −0.36 ±
  0.08 (χ² 1.9).
  Reading. The highest non-template point that local ascent finds at d* is 1.5 times zeta's excess at 399, 1.2 times
  at 800 and equal to it at 1500 (0.199 against 0.19–0.22 n0), while the needle's excess grows by 27%. Zeta's own excess
  is constant in K (part (1)). So at the probe the chain needs from K ≈ 1050, the non-template ceiling found by search
  approaches zeta's level and the template's lead grows: what R′ asserts, at K ≤ 1500 and for this search. Caveats: a
  local ascent from 12 starts bounds the supremum only from below; the convergence criterion is about the climbs, not
  about the landscape; the K^{−1/2} shape over a factor 3.8 in K is descriptive.
- Addendum 3 (01:30 UTC, before its run): retention of partial needles at the chain probe d*, the quantitative core
  of R′ (the exponent c of R ≈ e^{−c D²}, which must exceed 1, or 3 without GRH). Program rs_w3p_fam.py 2452afbf01555d12…,
  analysis rs_w3p_fam_an.py 8e1e269d5e341805…. K0 ∈ {399, 800, 1500}, windows i = 4, 12, 20, seed 74. Needle as in
  rs_w3p.py (c optimized for d*). Partial needles θ ∈ {0.5, 0.6, 0.7, 0.8, 0.9}: the needle's prime phases for p ≤ K^θ,
  uniform above, four draws per window (12 per θ and K0), redrawn on a count mismatch (at most 6). R = ex(d*)/ex(needle;
  d*); D2_own = Σ_{K^θ<p≤K} (1 − cos Δψ_p)/p, the distance to the generating template (≥ the distance to the family, so
  exponents computed with it are lower bounds for those with the family distance). Readings: per K0 and θ the mean R
  with SE, c_θ = ln R/ln θ and c_D = −ln R/D2_own where R > 2 SE; pooled c_D per K0 (slope of −ln R on D2_own through
  the origin). Registered checks: (i) c > 3 at every K0, for every θ with R > 2 SE and both exponents; (ii) pooled c_D at
  1500 within ±30% of that at 399. Predictions: R(0.9) at 399 in [0.3, 0.6]; R ≤ 2 SE for θ ≤ 0.6 at every K0; exponents
  between 5 and 12 wherever defined; (i) yes; (ii) yes. Runs locally in one slot after the K0 = 4000 job 8 finishes,
  399 first, then 800, then 1500.
- Addendum 4 (02:40 UTC): a robustness run of the ρ decision, and a rerun of K0 = 4000. Diagnostics behind it (zero
  counts only, no energies): (a) at K0 = 4000, 9 of the 14 zeta windows computed failed the count check with found − AP =
  +1 … +4; in window 8, dropping zeros within 1e-6 of a neighbour gives exactly the AP count (52888): duplicates from
  floating-point limits at t ≈ 1e8. Five 4000 jobs also crashed for memory (three in parallel, a 39169 × 4000 complex
  array in grid_f). (b) At 1500 the two left-out ends have found = AP − 2 in |Im| < 0.10 but found = AP in |Im| < 0.04,
  0.06, 0.08: the missed zeros lie at 0.08 < |Im| < 0.10, outside E_δ's support at d* (|Im| < 1/L ≤ 0.0605). The count
  band 0.10 is wider than the energy needs, and at 1500 each climb lost 9–28 steps to the check (0–3 at 399), which may
  have restricted the 1500 search and biased ρ_1500 down.
  v3 (rs_w3p3.py 480fbdcba55e25e4…): count band |Im| < 1.1/(2θ′ + d* − 0.3) (0.079 at 399, 0.067 at 1500) and duplicate
  removal at 1e-6; otherwise as rs_w3p2.py; analysis rs_w3p2_an.py unchanged. Runs at 399 and 1500 with the same 12
  starts. Reading: the registered criterion applied to v3. If v3 gives the outcome of rs_w3p2 ("falling"), the decision
  stands; otherwise it is reported as not robust to the count band (undecided). Predictions: at 1500 at most 5 discarded
  steps per climb on average; ρ_1500(v3) in [0.17, 0.26]; ρ_399(v3) within ±0.05 of 0.376; outcome "falling".
  4000 rerun (rs_ustar2.py 7a66026f458f2b3f…): duplicate removal at 1e-6; 24 zeta windows as before, references only at
  i = 0, 4, 8, 12, 16, 20 (at most 3 draws each); one process at a time (memory). The first 4000 run (rs_ustar.py) stays
  on file and is not used. Analysis rs_ustar_an.py over the five K0. Predictions as in addendum 2(b), plus: at most 2
  windows fail the count check.
- Procedure note (04:11 UTC): the user is back and asked for the server (开服务器跑). The local queue for the 4000 rerun was
  stopped before any job started; the 4000 rerun (rs_ustar2.py 7a66026f…, the same 12 jobs) goes to the rented server
  through the server session. The partial-needle jobs and v3 keep running locally.
- v3 stopped (04:15 UTC; the user, after the next three points, below: 停掉 v3). Done before the stop: 399, all 12 ends
  (ρ_399 = 0.403 ± 0.032, ρ̄_399 = 0.260 ± 0.021, close to rs_w3p2's 0.376 and 0.254); 1500 window 4, starts 0–2 (two ends
  passed the end check; the needle failed v3's narrower count check in all ten jitter tries, so ρ is undefined there).
  The three running jobs were killed, their partial logs moved to w3p3_stopped/; nine 1500 jobs never ran. Summary in
  w3p3_partial_an.txt. The registered v3 reading is void; the question it was for (do the discarded steps bias ρ_1500
  down?) moves to the diagnosis below. v3's 1500 climbs still lost 6–19 steps each, so the wide count band was not the
  whole cause.
- The user's next three points (pasted 2026-12-13 UTC, after the three results above):
  (1) The tail of U*: in a dyadic height range the disjoint windows number ≍ K; 24 windows describe only the bulk. Estimate
      the upper tail of ex_{d*}(x_ζ(t)) at K = 399, 800 with N_h ≍ K windows, report high quantiles against max_i over K;
      if σ_K √(2 log K) = O(1), a bounded max matches the negative slope; a heavy tail (e.g. from near-coincident zeros)
      needs separate treatment.
  (2) Diagnose the discarded steps at 1500: record each failure's type (duplicate zero, missing real zero, a complex pair
      forming), compute E_δ of those steps with a reliable zero set; if they concentrate in directions where zeros nearly
      coincide or pairs leave the line and E_δ rises there, the 1500 search is confined to near-real configurations,
      ρ_1500 is biased down and the decision "falling" must be corrected.
  (3) c depends on D²: −ln R/D² ≈ 12.1, 8.1, 7.0, 7.6 at θ = 0.9, 0.8, 0.7, 0.6, falling to a plateau. R′ uses
      D² ≍ c^{−1} lnln K + C0, about D² ≲ 0.45 for K ≤ 1e10 (inside the measured range), beyond it for larger K. Report c as
      a function c(D²) and state R′'s condition as inf_{D² ≥ D0} c(D²) > 1.
  Correction to part (1)'s registration: a cell [2πK², 2π(K+1)²) has length ≈ 4πK ≈ 12.6 K and holds two disjoint windows
  of length 5.01 K, not one. The 24-window samples are unaffected (they are disjoint); the tail study below uses two per cell.
- Point (3) registered (04:17 UTC, before its run): c as a function of D². Program rs_w3p_fam2.py 4190513f24078de1…
  (rs_w3p_fam.py with the θ list and draw count on the command line, draw indices 100–115), analysis rs_cD2_an.py
  33b116d14a862e1b…. K0 ∈ {399, 800}, windows i = 4, 12, 20, θ ∈ {0.5, 0.55, 0.6, 0.65}, 16 draws per window (48 per θ
  and K0), pooled with the rs_w3p_fam.py data (12 per cell at θ = 0.5 … 0.9; K0 = 1500 from that run only). Per cell:
  R ± SE, mean D2_own, c = −ln R/D2, c_lo with R + 2 SE. Readings: (a) per K0 the smallest c_lo over the cells with
  D2 ≥ 0.2 and R > 2 SE, against 3 and 1; (b) c(800)/c(399) on the cells with D2 in [0.45, 0.70], against ±30%.
  Predictions: c(D²) has a plateau between 6 and 9 for D² in [0.3, 0.65] at both K0; (a) above 3 at both; (b) within ±30%.
  R′'s condition, restated as the user proposed: there is D0 with inf_{D² ≥ D0} c(D²) > 1 (> 3 without GRH for the
  character templates); D2_own bounds the family distance from above, so these c are lower bounds. The measurable range
  ends near D² ≈ 0.65 (R ≈ e^{−7 · 0.65} ≈ 0.01 is then at the noise level).
- Points (1) and (2) registered (04:24 UTC, before their runs).
  Repair tool rs_repair.py 952f8f49cb773b0d…: duplicates (zeros within 1e-6) removed; if the found count in the box
  (t, t + l) × (−Y, Y) still differs from the argument principle, the window is bisected (argument principle on each
  part, cuts midway between found zeros) down to parts with at most 8 found zeros or width below 1.5, and Newton is run
  from grids of complex points in each disagreeing part (30, then 120, 480 per unit length; seven |Im| levels, both
  signs) until the part's count agrees; the record gives duplicates removed, real and complex zeros added (|Im|), and
  success. Check before the runs: the K = 792 zeta window of part (1) (found 8437, AP 8438) is repaired by adding one
  real zero, a near-coincident real pair the finder had kept once; the counts then agree.
  (1) The tail (rs_ustar3.py f8eb5dd67c49308b…, analysis rs_ustar_tail_an.py f46b43788b839ef3…): every cell K in
      [399, 564) and [800, 1132), two disjoint windows per cell (offsets from the generator seeded (74, K, 7)), 330 and
      664 windows. Zeta's zeros with duplicate removal; a window whose count disagrees is repaired, not dropped; a window
      whose repair fails is listed and left out. m = the mean of all part (1) references. Per group: N, quantiles 50/90/
      99%, max, sd, z_max = (max − median)/sd against g_N (the expected standardized maximum of N Gaussians),
      sd·√(2 ln N), and the smallest normalized real gap per window. Readings: (i) max ex of the 800 group ≤ max ex of
      the 399 group + 2 SE: bounded-compatible; (ii) z_max ≤ g_N + 1: Gaussian-like tail, otherwise heavy; (iii)
      Spearman(ex, smallest gap) and a one-sided rank test of the top 1% windows' smallest gaps (p < 0.01: the tail is
      associated with near-coincident zeros). Predictions: sd about 0.02 and 0.015; Gaussian-like in both groups; (i)
      bounded-compatible; (iii) not associated; at most 1% of windows need repair and none fails.
  (2) Repair climbs (rs_w3p4.py 8ed43d2ad65011e5…: rs_w3p2.py with repair instead of discard, every failure logged with
      its type and, for a step, the objective change; analysis rs_w3p4_an.py 9d684d3ba989d83b…, ρ by rs_w3p2_an.py).
      K0 = 399 and 1500, the windows, starts and seeds of rs_w3p2. Readings: (a) failure types at 1500 (duplicates, real
      zeros added, complex zeros added with |Im| against the energy support 1/L at the kernel's lowest L); (b) the
      fraction of repaired steps with a positive objective change; (c) ρ_1500(v4) against ρ_1500(v2) = 0.195 ± 0.005: if
      ρ_1500(v4) > 0.195 + 2σ the discards biased ρ_1500 down, and the registered criterion (A)/(B) is applied again with
      the v4 values at both K, its outcome replacing the v2 decision; otherwise the v2 decision stands. Predictions: at
      1500 most failures add complex zeros outside the support, few duplicates; more than half of the repaired steps gain;
      ρ_1500(v4) in [0.19, 0.26]; the outcome stays "falling".
- Placement (04:25 UTC; the user: 放服务器): the twelve 1500 repair climbs of point (2) go to the rented server with the
  4000 rerun (job list w3p4_1500_jobs.txt); 399 repair climbs, the tail windows and c(D²) run locally.
- The user's interface for R′ and the (b1)/(b2) split (pasted 2026-12-13 UTC): a crystal piece contributes about ν² − ν
  (ν ≈ (λ/π) log K zeros per piece), so 𝓔 ≥ (C0 + y)n0 only gives about y n0/ν² ≈ yK/ν crystal pieces, a fraction
  η ≈ y/ν ≍ y/log K, while the dimension count allows D/(νK) ≍ 1/log² K for non-template configurations (at K = 1500
  about 141 against 23 pieces; the latter is about 0.16 n0, as measured). So (R′-a) should output a set S of pieces,
  |S| ≥ c1 yK/ν, on each of which e^{iωτ}F_x(τ) ≈ e^{iφ_J}·(positive function), with φ_J free and S possibly
  disconnected; (R′-b) splits into (b1) incoherent or scattered crystal pieces number ≲ D/ν (inverse large sieve, the
  dimension count made rigorous) and (b2) coherent long runs ⟹ pretending to a template (approximate d = 1 classification,
  Kaczorowski–Perelli). Test with the data: run structure of S and coherence of {φ_J} for templates and non-template ends.
  My addition: energy can also be spread over partially coherent pieces, so the rigorous (R′-a) output is a level set:
  with e_J = |W_J|² − (diagonal), Σ e_J ≥ y n0 gives a level r with #{J : |W_J| ≥ r A_J} ≳ yK/(r² ν log ν); the
  crystal case is r near 1, and (b1) has to hold at every level.
- Test registered (04:31 UTC, before its run): rs_crystal_S.py a5c104c5066217f8…. For K0 ∈ {399, 800, 1500}, windows
  i = 4, 12, 20: zeta, the needle at d*, the non-template climb ends of rs_w3p2, two fresh partial needles each at
  θ = 0.7 and 0.9, two fresh uniform references. At L* (the L in the kernel's flat part maximizing the energy):
  r_J = |W_J|/A_J with A_J the fully aligned value, φ_J = arg W_J, S = {r_J ≥ 0.7} (second level 0.5), runs of
  consecutive pieces in S, C(S) = |mean of e^{iφ_J} over S|. Consistent with the split if at every K0 the needles have at
  least half of S in runs of length ≥ 3 and C(S) ≥ 0.5, and the non-template ends at most 0.2 of S in such runs and
  C(S)·√|S| ≤ 2.5 (independent phases give about 0.9). Predictions: needles |S|/K ≥ 0.15, long runs, C ≥ 0.6; partial
  needles θ = 0.9 like a weaker needle, θ = 0.7 mostly short runs; ends |S|/K 0.02–0.06, short runs, C·√|S| about 1;
  zeta and random |S|/K ≤ 0.02; the split consistent at all three K0.
- The user's follow-up on Lemma A (pasted 2026-12-13 UTC): r_min = (y/(2κ²ν))^{1/2} is at the random level (r ≍ ν^{−1/2}) once
  y ≲ 2κ², so Lemma A allows the excess to sit on ≍ K/log(1/r_min) pieces, each only a constant times the random level.
  There (B2) gives sub-intervals of length ≍ λν^{−1/2} (two or three zero spacings) and a tolerance ≍ ν^{1/2}/(mλ), of the
  size of Φ′ itself: no structure. And the dimension count "ν − 1 conditions per crystal piece" does not apply: partial
  coherence needs far fewer conditions, and the phases of small primes (low frequencies log p) vary slowly inside a piece,
  so one parameter can act on ≍ K pieces at once. So (b1) needs a low-level version: diffuse coherence r ≍ ν^{−1/2} gives
  non-template configurations a total excess o(n0), which means controlling small primes acting on many pieces. Templates
  reach full coherence with O(1) parameters; the question is whether non-template configurations can buy diffuse weak
  coherence with small primes.
- Addendum to the S test (before its run; criteria unchanged): rs_crystal_S.py cb6383c5c6deb870… also reports the excess
  e_J = |W_J|² − D_J (D_J = Σ G_J² h²) split by dyadic levels of r_J (2^{−(k+1)/2} ≤ r_J < 2^{−k/2}, k = 0 … 6, then
  below), in n0 units and as shares. Reading (descriptive): if the non-template ends' excess comes mainly from r ≥ 0.5,
  the main part of (b1) is the dimension count made rigorous; if mainly from r ≲ 0.4, the diffuse layer is the bulk of
  (b1) and needs another argument. Prediction: for the ends, more than half of the excess from r ≥ 0.5; for the needles,
  almost all.
- Corrections (04:43 UTC, 2026-12-13). (1) Dates: entries of this session with UTC times between 19:00 and 23:59 belong
  to 2026-12-12 UTC (several said 12-13), and the entries labelled 12-14 belong to 2026-12-13 UTC (04:00–05:00); the
  headers in rs_maier.md, m1_prime.md §23, r_prime.md and open_items.md are corrected. Program docstrings keep their
  wrong dates (rs_w3p*.py "20:33 UTC on 12-13", and "12-14" in rs_repair.py, rs_ustar3.py, rs_w3p4.py, rs_w3p_fam2.py,
  rs_cD2_an.py, rs_crystal_S.py) so that the registered hashes stay valid. (2) The new head-climb program was first saved
  as rs_headclimb.py, which overwrote Round 64's script of that name (LEDGER §6, rs_maier.md §22). The old script was
  restored from the session transcript of 2026-12-10 (its only write; no later edits recorded), 4554 bytes; the new
  program is rs_headclimb2.py.
- Head-only climbs registered (04:46 UTC, before their runs; the user agreed and added four points: a search good enough
  to approach the supremum over the head (≳ 10² starts or a global method such as CMA-ES); a registered scale
  expectation; template-type against non-template ends; two tails). Program rs_headclimb2.py affea14fc5610a7b…, analysis
  rs_headclimb2_an.py 158e059ae2f320ac…. K0 ∈ {399, 800, 1500}, windows i = 4, 12, 20; tails: zeta's (psi_p = 0 for
  p > √K; U* directly) and uniform random (R′ at a general point). Coordinates: the head primes p ≤ √K, d = 8, 9, 12.
  Search: uniform random heads (512 at 399 and 800, 256 at 1500); CMA-ES from the best one (λ = 4 + ⌊3 ln d⌋, σ0 = 0.5,
  at most 80 generations at 399, 60 at 800 and 1500); gradient ascents with the revised rule from the best sampled heads
  (12 at 399 and 800, 6 at 1500), fresh random heads (4; 2 at 1500) and, for zeta's tail, zeta's own head; gradient with
  the prime-power multiplicity v_p(n); count checks repaired as in rs_w3p4.py.
  Scale expectation (the user's): with |W_J|² nearly independent across pieces, sd/n0 ≍ K^{−1/2}, and a d-parameter
  supremum gives sup ex ≲ s_u := √(2d ln K/K) n0 = 0.490, 0.388, 0.342 n0 at K = 399 (d = 8), 800 (9), 1500 (12); since
  d ≍ 2√K/log K this is ≍ 2K^{−1/4} n0. Calibrated with the measured reference sd at d* (0.0220, 0.0176, 0.0099):
  s_c := sd_K √(2d ln K) = 0.215, 0.193, 0.131 n0.
  Readings: random tail M_K = the largest ex over all ends; zeta tail G_K = the largest gain over x_zeta in a window;
  σ = bootstrap SE of the maximum. Obstacle (b1-low) if at some K the value exceeds s_u + 2σ, or if it does not fall
  from 399 to 1500 (value at 1500 ≥ value at 399 − 2σ, with the 399 value > 2σ); otherwise no sign of a low-frequency
  obstacle at K ≤ 1500. Also: the sampled, CMA-ES and ascent bests side by side (search adequacy); ends whose min_T D2_head
  is below the 10th percentile of random heads count as head-aligned and are reported with D2_tail at that template;
  the best end's excess by r-level.
  Predictions: M_K about 0.05–0.15, below s_c and far below s_u, falling from 399 to 1500; G_K ≤ 0.1, falling; CMA-ES and
  ascents agree within 0.02; the best ends' excess mostly below r = 0.5 (diffuse); verdict: no obstacle.
  Placement: 399 and 800 locally after the current queue; 1500 on the server.
- Addendum 3 results (partial-needle retention at d*; rs_w3p_fam.py, all nine jobs done 05:0x UTC; w3pf_an.txt).
  R(θ) for θ = 0.6, 0.7, 0.8, 0.9 (12 draws each): 399: 0.021, 0.082, 0.164, 0.279; 800: 0.017, 0.082, 0.178, 0.275;
  1500: 0.015, 0.082, 0.169, 0.289; θ = 0.5 within 2 SE of 0 at every K0. c_D = −ln R/D2_own: 12.8, 12.6, 11.9 at
  D2 ≈ 0.10; 8.0–8.3 at 0.22; 7.3–7.8 at 0.32–0.34; 8.2–8.8 at 0.47–0.48. Pooled c_D 8.11, 8.49, 8.38.
  Registered readings: (i) c > 3 at every K0: yes (smallest 7.02 at all three); (ii) pooled c_D 1500/399 = 1.034, within
  ±30%: yes. Predictions: (i), (ii) right; R(0.9) at 399 in [0.3, 0.6] wrong (0.279); "R ≤ 2 SE for θ ≤ 0.6" wrong for
  θ = 0.6 (2.2, 2.9, 3.7 SE above 0), right for θ = 0.5; "exponents between 5 and 12" wrong at θ = 0.9 (11.9–12.8).
  Reading: R ≈ e^{−c(D²)D²} with c(D²) falling from about 12.5 at D² = 0.1 to a plateau of 7–8.5 on [0.2, 0.5], the
  same at K = 399, 800, 1500. The c(D²) extension (point (3)) adds draws at θ = 0.5–0.65 (running).
- Point (3) results, c(D²) (rs_w3p_fam2.py done 05:1x UTC; analysis cD2_an.txt, plot cD2.png). Cells with R > 2 SE:
  D² ≈ 0.10: c = 12.8, 12.6, 11.9 (K0 = 399, 800, 1500); 0.22: 8.3, 8.0, 8.0; 0.32–0.34: 7.4, 7.8, 7.3; 0.40–0.42: 7.3
  (399), 7.4 (800); 0.48–0.49: 7.9 (399), 8.8 (1500). At 800 the 60 draws at θ = 0.6 give R = 0.0064 ± 0.0032 (2.0 SE),
  so c there is only bounded below (c ≥ 8.9 with R + 2 SE); θ ≤ 0.55 (D² ≥ 0.57) is within 2 SE of 0 at every K0.
  Registered readings: (a) smallest c_lo over cells with D² ≥ 0.2: 6.82, 7.09, 7.09, above 3 and 1 at every K0; (b) the
  ratio c(800)/c(399) on D² ∈ [0.45, 0.70] is not available (only one-sided at 800: c ≥ 8.9 against 7.9 [7.0, 9.3] at
  399). Predictions: plateau between 6 and 9 on [0.3, 0.65] right where measurable (7.3–8.8 up to D² ≈ 0.49); (a)
  right; (b) undecided at this precision.
  Reading: c(D²) falls from about 12.5 at D² = 0.1 to a plateau of 7–8 on [0.2, 0.5], the same at the three K. R′'s
  condition inf_{D² ≥ D0} c(D²) > 1 (> 3 without GRH) holds on the measurable range with a wide margin; the range ends
  near D² ≈ 0.5, which covers what R′ needs for K up to about 1e10 (D² ≲ c^{−1} lnln K + C0 ≈ 0.45 with c ≈ 7); beyond
  that the numerics cannot follow.
- K0 = 4000 rerun results (rs_ustar2.py on the rented server, 04:13–05:09 UTC, 12 jobs, 8 at a time; 24 files checked
  against server2/sha_ustar2.txt; analysis ustar_an5.txt over the five K0). Windows: 23/24 passed the count check (window
  4: found 52827, AP 52828; left out as registered). References: 4 (windows 0 and 12: no draw of three passed; 8, 16, 20
  on the second draw, 4 on the third); m_4000(d*) = 0.5614 ± 0.0083 (sd). Zeta at d*: A median 0.758, q90 0.766, max
  0.780; ex median 0.196, q90 0.204, max 0.218. Trends over K0 = 126 … 4000: A.max slope −0.014 ± 0.003 (s_log 0.137),
  ex.max −0.008 ± 0.004 (0.042); all twelve statistics bounded-compatible, none log-compatible; verdict as registered:
  no sign against U* (K ≤ 4000). Predictions (addendum 2(b) and 4): medians A in [0.74, 0.78] and ex in [0.16, 0.22]
  right (0.758, 0.196); max A ≤ 0.82 right (0.780); at most 2 windows failing right (1).
- Spread perturbation families registered (05:36 UTC, before their runs). The user's concern (2026-12-13): the tail of
  c(D²) may overtake its head and end as a flat line, most likely logarithmic (−ln R growing like ln D²), which would
  break R′'s condition inf_{D² ≥ D0} c(D²) > 1; the user agreed to add a test and asked for the design to be thought
  through. Program rs_spread_fam.py 6738660690f680f1…, analysis rs_spread_an.py 6178a1da948ff892…, repair rs_repair.py
  952f8f49cb773b0d… (unchanged).
  Families. The partial needles move the distance onto the primes above K^θ, along one path. Two other kinds of
  direction spread it over all primes with the 1/p profile (head share ≈ 0.71): T, the constant twist ψ_p ↦ ψ_p + sφ
  (Halász's extremal case: by Selberg–Delange |Σ_{n≤x} e^{iφΩ(n)}| ≍ x(log x)^{cos φ − 1} = x e^{−D²} with
  D² = (1 − cos φ) lnln x, so for mean values c = 1 exactly along this family), and G, a Gaussian spread η g_p (a generic
  direction with the same profile).
  Distance axis. A constant twist is mostly a template shift in disguise: min_δ Σ_p (1 − cos(φ + δ log p))/p is 0.33–0.41
  of (1 − cos φ) S1 (computed before registration for K = 391, 792, 1500; φ = 1.5: 1.91 → 0.67 at 391, 2.10 → 0.79 at
  1500). The readings therefore use D² := D²_s, the distance to the nearest shifted needle n^{−i(τ_N + δ)}, |δ| ≤ 6 (its
  resonance moves by δ, negligible against the window). Since min_T D² ≤ D²_s ≤ D²_own, c = −ln R/D²_s is a lower bound
  for the c of R′ wherever R < 1; c_own = −ln R/D²_own (weaker) is reported alongside. To reach D²_s ≈ 1.5 the twist runs
  to φ = 2.8.
  Design. Window i of part (1)'s design, seed 74. T: φ ∈ {0.3, 0.5, 0.7, 0.8, 0.9, 1.0, 1.2, 1.4, 1.7, 2.0, 2.4, 2.8},
  both signs. G: target E D²_own ∈ {0.1, 0.2, 0.35, 0.5, 0.75, 1.0, 1.5, 1.8}, η = √(−2 ln(1 − D²/S1)), two draws. 40
  configurations per window, each with the count check and repair (no redraws). Windows: K0 = 399 and 800, i ∈ {0, 2, 4,
  8, 12, 16, 20, 22} (contains the partial-needle windows 4, 12, 20); K0 = 1500, i ∈ {0, 4, 8, 12, 16, 20}. Per window
  the pair (±φ, or the two draws) gives its mean (cells T, G) and its larger R (cells T*, G*: the worse direction, which
  is what R′ is about; biased upward by noise, so conservative); cells pool the windows, SE over windows (n = 8, 8, 6).
  Beyond the resolved range (R > 2 SE) every cell still bounds c from below: c_lo = −ln(max(R, 0) + 2 SE)/D², at most
  cap = −ln(2 SE)/D² (about 2.5 at D² ≈ 1.5 for the expected SE ≈ 0.01). So the far cells decide either way: if R stays
  measurable, c is measured there; if not, c is bounded below.
  Readings (rs_spread_an.py docstring): (A1) min c_lo on 0.2 ≤ D² < 1, against 3 and 1; (A2) min c_lo on D² ≥ 1, against 1,
  cells with c_hi < 1 listed; (B) WLS slope of c on ln D² over resolved cells with D² ≥ 0.2, declining if below −2 SE;
  (E) form of −ln R over resolved cells with D² ≥ 0.2: power exponent γ (γ = 1 is c constant, γ → 0 the log-like case),
  log fit α ln(1 + βD²), the c both imply at D² = lnlnK, and the unresolved far cells contradicting each; marginal slopes;
  (C) against the partial needles at matched D²; (D) T at equal φ across K0, ±30%. Verdict per K0: against the worry if
  every cell with D² ≥ 1 in T, G, T*, G* has c_lo > 1; for it if some such cell has c_hi < 1; undecided otherwise.
  Heuristic stated before the runs: along T the coherent part of F_x has relative size about e^{−D²_own}
  (Selberg–Delange); once it is small against the random background, the excess is quadratic in it if the references'
  W_J have mean ≈ 0 at d*, so R ≈ C e^{−2 D²_own}: c falls from the strong-regime values (7–12) toward 2 in D²_own
  units, i.e. about 2 D²_own/D²_s ≈ 5–6 in D²_s units for T and about 2 for G; a linear cross term (nonzero mean of the
  references' W_J at d*) would halve these (the Halász borderline); neither mechanism gives a log-like fall.
  Predictions: (A1) c_lo > 3 for T and G at every K0 (> 1 for T*, G*); (A2) c_lo > 1 in all four families, verdict
  against the worry at every K0; (B) G not declining; T may decline but stays ≥ 3 where resolved; (E) γ ≥ 0.6 and the
  log fit's c(lnlnK) > 1 wherever a fit exists, and the log fit contradicted by at least one unresolved far cell at some
  K0; (C) c_G within ±30% of c_P, c_T not above c_P + 30%; (D) within ±30%; repairs succeed for all but at most one
  configuration per K0.
  Smoke tests at K0 = 60 (outside the registered set; windows 5 and 9, n = 2 per cell; values seen, no inference).
  Placement: 399 and 800 locally, ahead of the head climbs; 1500 on the server.
- Repair tool tests (rs_repair.py on stored failures; done 05:31 UTC). 1500 end s1: found 14423, AP 14425; repaired
  (two complex zeros added at |Im| = 0.0891, one part). 1500 end s3: found 14361, AP 14363; not repaired (3 parts, 2
  zeros left). Zeta window at K = 3996 (the 4000 duplicate case): found 52892, AP 52888; 4 duplicates removed, count
  matches. The tool fixes duplicates and isolated complex pairs; a failure like end s3 stays a failure (left out).
- Repair climbs at 399 (rs_w3p4.py, 3 jobs done 05:15 UTC; preview, the registered readings (a)–(c) concern 1500, which
  runs on the server). 12/12 converged. Count-check failures: 19 in 945 steps, 18 repaired: 11 with real zeros added,
  7 with complex zeros added, all 7 inside the energy support (|Im| < 0.072), no duplicates; 5 of the 18 repaired steps
  gain (median change −0.0025 n0). ρ_399(v4) = 0.405 ± 0.032, ρ̄ = 0.266 ± 0.021 (v2 with discards: 0.376); the
  difference is within 1σ. If reading (c) triggers at 1500, criterion (A)/(B) uses these v4 values at 399.
- Tail windows (rs_ustar3.py): the 399 group finished (K 399–563, 330 windows, 3 repaired, none failed). The 800 group
  ran out of memory: ustar3_800, 856, 912, 968, 1024 stopped with ArrayMemoryError (allocations of 38–132 MiB, the
  system's commit limit reached), and ustar3_1080 was stopped by hand at 05:41 UTC with 8.1 GB private memory, to keep
  the other jobs alive. Cause (tested, scratchpad gc_leak_test.py at K = 1000): each window's model holds a reference
  cycle (M.F = make_fast_F(M)), so its arrays wait for the cyclic collector, which counts objects, not bytes; private
  memory grew by about 180 MB per window and gc.collect() returned all of it (1044 → 142 MB after five windows).
  Programs with one model per process (rs_spread_fam.py, rs_w3p4.py, rs_headclimb2.py) are not affected. The six
  800-group ranges are rerun unchanged through rs_gcwrap.py 5867555c2fa73522… (a background gc.collect() every 5 s;
  collection timing does not change results); the failed logs are kept in oom_logs/.
  Preview of the 399 group (readings (ii), (iii); (i) needs the 800 group): ex median 0.191, q90 0.227, q99 0.252, max
  0.271 (bootstrap SE 0.007), sd 0.026; z_max 3.08 against g_N 2.78: Gaussian-like; near-coincidence not associated
  (Spearman −0.03, p 0.56; top-1% rank test p 0.27). Predictions for this group: sd about 0.02 (0.026), Gaussian-like
  right, not associated right, at most 1% repaired and none failed right (3 of 330, 0 failed).

## D: conditional covariance of the piece excesses (registered 2026-12-13 08:30 UTC, before any run)

Context (r_prime.md §4.7 and §5 item 6): the main line for R′ is now the entropy route, volume lemma + (S) + (T1) + (T2).
(T2) asks that, given the phases s of the small primes, the energy concentrates around its conditional mean with a rate
beyond π(K) log(1/η). Its second-order premise is tested here: given s, the piece excesses are weakly dependent and the
conditional variance of Σ_J e_J is O(K ν²). This checks second-order information only; it cannot give the exponential tail.

Program: scratchpad dcov.py, sha256 33d6b64636269297…, usage python dcov.py K0 N_U N_C P0 SEED OUT.
- Window at t = 2π(K0 + ½)², so K = K0. e_J = |W_J|² − D_J at L_J = 2θ′(c_J) + 2.20, E_δ weights, all zeros,
  J = 2…K − 3.
- Groups: U = all prime phases uniform, N_U configurations. C_zeta, C_needle, C_rand = phases of p ≤ P0 fixed (x_ζ: 0;
  needle: τ0 log p with τ0 = t + 2.45K; one fixed random draw), larger primes uniform, N_C configurations each.
- Per group: C_K(Δ) = average over J of the sample covariance of (e_J, e_{J+Δ}) across configurations, Δ ≤ H_max =
  min(40, K/3); S_K(H) = C_K(0) + 2 Σ_{Δ=1}^{H} C_K(Δ); Var(Σ_J e_J) across configurations; mean of Σ_J e_J / n0.
  Everything is reported over ν².
Runs: K0 = 126 and 251 with N_U = 60, N_C = 30, P0 = 13, seed 2026 (local, short, one process with one thread);
K0 = 399 with the same settings appended to the local queue (sched_jobs.txt) as a confirmation run.

Predictions (written before any run):
(P1) Window overlap makes C_K(1)/C_K(0) between 0.05 and 0.5. For Δ ≥ 3, |C_K(Δ)|/C_K(0) ≤ 0.1.
(P2) S_K(H) is flat for H ≥ 3: S_K(H_max) − S_K(3) lies within 2 standard errors. S_K(H_max)/ν² lies in [0.3, 1.5].
(P3) Var(Σ_J e_J)/(n_pieces ν²) agrees with S_K(H_max)/ν² within a factor 2. It also changes by a factor in
     [0.7, 1.4] from K = 126 to 251, so it shows no growth like log K.
(P4) Fixing p ≤ 13 changes S_K(H_max) by less than 30% against U. The group means of Σ e_J / n0 all lie within ±0.05:
     the needle's primes up to 13 are θ = log 13/log K ≈ 0.53 (K = 126) and 0.46 (K = 251) of the needle, and the
     template term θ^8 ≤ 0.007 is invisible.
Rules:
- Premise supported: (P1)–(P3) hold at both K.
- Premise contradicted: S_K(H) grows with H beyond 2 SE at H ≥ 10 and S_K(H_max) > 1.5 S_K(3), or S_K/ν² grows by
  more than a factor 1.4 from 126 to 251 together with growth in H.
- Undecided: anything else.
The K = 399 run is read with the same rules when it finishes.
Standard errors come from a bootstrap over configurations, done after the runs and stated as such.

### D results (2026-12-13, about 08:45 UTC; dcov.py 33d6b646…)

Runs: K0 = 126 and 251 as registered. K0 = 399 was registered as a queued confirmation run; each run took only
36–67 s, so it ran locally instead and the queue line was removed. K0 = 800 was added after registration and is read with
the same rules.

U group (N = 60), K0 = 126, 251, 399, 800:
- C_K(0)/ν² = 0.320, 0.318, 0.324, 0.316.
- C(1)/C(0) = 0.030, 0.025, 0.014, 0.027.
- max_{Δ≥3} |C(Δ)|/C(0) = 0.042, 0.018, 0.012, 0.010.
- S_K(3)/ν² = 0.335, 0.330, 0.339, 0.335; S_K(40)/ν² = 0.327, 0.310, 0.332, 0.357 (flat in H).
- Var(Σ e_J)/(n_pieces ν²) = 0.327, 0.327, 0.337, 0.366.
- Mean Σ e_J/n0 = +0.001, +0.003, +0.008, +0.007 (se 0.007, 0.005, 0.004, 0.003).

Conditional groups (N = 30 each, phases of p ≤ 13 fixed):
- C(0)/ν² 0.28–0.35; max_{Δ≥3} |C(Δ)|/C(0) 0.014–0.055.
- S(H_max)/ν² 0.29–0.40; Var/(n_pieces ν²) 0.23–0.47.
- Means −0.015 to +0.014 (all |z| ≤ 3.3).

Registered readings:
- (P1): the second clause holds at both K (≤ 0.042). The first clause fails: C(1)/C(0) = 0.030 and 0.025 < 0.05, so
  the neighbour correlation is smaller than predicted.
- (P2) holds.
- (P3) holds: Var/S ratios 0.6–1.6; U ratios 251/126 are Var 1.00 and S 0.95.
- (P4) holds: S changes by −6% to +29%; means lie within ±0.02.
- The contradiction criteria are not met.
- Verdict by the registered rule: undecided, because (P1) fails in its first clause. That clause is about the size of the
  overlap correlation, not about decay.
- The 399 run and the added 800 run look the same.

Reading: at second order the piece excesses behave like independent pieces with variance about 0.33 ν² each. The
conditional variance is O(K ν²), with no visible log K growth up to K = 800, and fixing p ≤ 13 changes little. With this
variance, a Gaussian tail would give rate ≈ 1.5 y² K. The entropy cost is π(K) A log log K ≈ (K/log K) A log log K, so at
K = 800 and A = 2 the argument needs y ≳ 0.6, and less as K grows. This is second-order evidence only; it says nothing
about the exponential tail.

## A, stage 1: harmonic matrix in the true model (registered 2026-12-13 08:36 UTC, before any run)

Question (external review, user 12-13): the template-term exponent c = 2m² = 8 came from the m = m' = 2 harmonic of the
Kac–Rice expansion alone. Do the other entries of the harmonic matrix carry a main term, in particular m = 1? Under GRH
(user: allowed) the criterion is c > 1, so this is a mechanism check, not a pass/fail test of R′.
Program: scratchpad harm_matrix.py, sha256 88ab32344f9b3e69…, K = 391 window 4 (sp_399_4.npz), grid step 0.005. It uses
Phi = theta + arg F (R = 0) and real crossings only. Per piece W_J^(m) = ((-1)^m/π) ∫ G_J |Phi'| e^{iL_J τ} e^{-2imPhi} dτ
for |m| ≤ 4, W_J^real over the real crossings, D_J^real = Σ G_J(γ)². Per configuration M_{m,m'} = Σ_J W^(m) conj W^(m')/n0
for |m|, |m'| ≤ 2. Configurations: x_ζ, two random, the needle, partial needles θ = 0.9, 0.8, 0.7, 0.6 (one draw each).
Predictions:
(A1) Identity check: the remainder Σ_J |W^real − Σ_{|m|≤4} W^(m)|²/n0 is at most 5% of Σ_J |W^real|²/n0 for the random
     configurations.
(A2) Needle: M_{2,2}(needle) − M_{2,2}(random mean) ≥ 0.8 × the needle's excess (E_real − ΣD)/n0, and M_{1,1}(needle) lies
     within ±30% of M_{1,1}(random mean).
(A3) Partial needles: M_{2,2} − M_{2,2}(random) falls with D² at an exponent c₂ in [5, 11]. M_{1,1} − M_{1,1}(random) shows
     no trend in θ beyond ±0.05. |M_{1,2}| ≤ 0.2 √(M_{1,1} M_{2,2}).
(A4) x_ζ: every diagonal M_{m,m} lies within ±30% of the random mean.
Two random draws give only a crude noise level; the readings are descriptive beyond the predictions above.

### A, stage 1 results (2026-12-13; harm_matrix.py 048c5cca2abee07b…)

Program note: the registered version (hash in the registration) crashed at once on (-1)**m with a negative numpy integer,
before printing anything. That was fixed to (1 if m % 2 == 0 else -1) (new hash 048c5cca2abee07b…) and nothing else was
changed. Output: harm_399_4.txt in the project folder.

All quantities are per real crossing n0 (K = 391; n0 = 3713 for x_ζ, 2768–2800 for random and partial needles, 3452
for the needle):

| config | D² | excess = (E_real − ΣD)/n0 | M_{1,1} | M_{2,2} | M_{0,0} | max |M_{m,m'}|, m ≠ m' | remainder |
|---|---|---|---|---|---|---|---|
| random 1, 2 | — | −0.011, +0.007 | 0.327, 0.334 | 0.244, 0.243 | 0.071, 0.061 | 0.024 | 0.166, 0.051 |
| x_ζ | — | +0.025 | 0.255 | 0.202 | 0.051 | 0.020 | 0.059 |
| needle | 0 | +0.555 | 0.072 | 0.944 | 0.173 | 0.021 | 0.197 |
| θ = 0.9 | 0.099 | +0.205 | 0.335 | 0.462 | 0.090 | 0.011 | 0.046 |
| θ = 0.8 | 0.226 | +0.197 | 0.373 | 0.362 | 0.066 | 0.013 | 0.047 |
| θ = 0.7 | 0.342 | +0.053 | 0.333 | 0.322 | 0.068 | 0.011 | 0.044 |
| θ = 0.6 | 0.433 | −0.010 | 0.333 | 0.301 | 0.072 | 0.016 | 0.042 |

For the needle, M_{m,m} with |m| = 3, 4 and m = −1, −2 rise from 0.01–0.04 to 0.05–0.06 each.

Registered readings:
- (A1) fails. The remainder is 7% (random 2) and 22% (random 1) of E_real, above the predicted 5%. It contains the
  harmonics |m| > 4 and grid effects where Phi' spikes or changes sign.
- (A2) half holds. M_{2,2}(needle) − 0.2435 = +0.70 ≥ 0.8 × 0.555. But M_{1,1}(needle) = 0.072, which is −78% of the
  random mean, not within ±30%. The failure is in the opposite direction to a main term: the needle's m = 1 harmonic is
  suppressed.
- (A3) holds. A least-squares fit of ln(M_{2,2} − 0.2435) against D² over the needle and the four partial needles gives
  c₂ = 5.4. The decay is not a single exponential: about 12 from the needle to θ = 0.9, about 4 from θ = 0.9 to 0.6.
  M_{1,1} − 0.33 = +0.005, +0.043, +0.003, +0.003 (no trend beyond ±0.05). |M_{1,2}| ≤ 0.016 ≤ 0.2 √(M_{1,1} M_{2,2}).
- (A4) fails for the small harmonics (m = −1, −2, −3, −4, 3: −31% to −45%). It holds for m = 0, 1, 2, 4.

Post hoc (not registered): x_ζ has no complex zeros, so its real crossings are 3713, against 2770–2800 for random x.
Normalising by n0 therefore lowers x_ζ's entries by about a factor 0.75 relative to random x. This accounts for most of
the (A4) shortfall.

Reading:
- In the true model at K = 391, the template excess is carried by the m = 2 harmonic.
- The m = 1 harmonic carries no template excess: it is suppressed for the needle and flat for the partial needles.
- Every cross term is at most 0.024 n0.
- The m = 2 exponent fitted over D² ≤ 0.43 is about 5.4. This is below the Gaussian-model value 2m² = 8 but far above the
  GRH criterion c > 1 and the RH-only criterion c > 3.
- The remainder (up to 0.2 n0) limits how precisely the excess can be split between harmonics.

## D2: higher cumulants of the piece-excess sum (registered 2026-12-13 08:42 UTC, before any run)

Why (external review): covariance decay is only second-order evidence for (T2). The next check is whether the higher
cumulants of S := Σ_J e_J add over pieces the way they would for independent pieces. Long-range dependence would make
κ_q(S) grow faster than n_pieces · κ_q(piece).
Program: scratchpad dcum.py, sha256 470f2103f5d77590…, usage python dcum.py K0 N SEED OUT. It uses the same window,
L_J and e_J as D, with all prime phases uniform. K0 = 126, 251, 399; N = 200; seed 4040.
Quantities: k-statistics κ₂, κ₃, κ₄ of S across configurations. The per-piece κ_q(piece) is the J-average of the
k-statistic of e_J across configurations. r_q := κ_q(S)/(n_pieces κ_q(piece)). Also κ_q(S)/(n_pieces ν^q), the skewness
and the excess kurtosis of S.
Predictions:
(Q1) r₂, r₃, r₄ lie in [0.5, 2] at every K.
(Q2) κ₃(S)/(n_pieces ν³) and κ₄(S)/(n_pieces ν⁴) each change by a factor in [0.6, 1.6] from K = 126 to 399.
(Q3) The skewness of S is positive and shrinks roughly like n_pieces^{−1/2}.
Rules: supported if (Q1) and (Q2) hold; contradicted if r₃ > 3 or r₄ > 3 at K = 399 and larger than at K = 126;
otherwise undecided. κ₄ from N = 200 has a relative error of roughly 50%, so (Q1) at q = 4 is weak evidence.

## TD: tower detectors on the real primes (registered 2026-12-13 13:14 UTC, before any run)

Why (user, 12-13: use the real primes as the constraint; r_prime.md §5 item 21): a tower at x0 = N/2 in the band [T, 2T]
means x0^{iγ} is nearly constant on the zeros of the band. Measure directly, on the real primes, how far each band is from that.
Program: scratchpad tower_detect.py, sha256 036cdcfa41bc77b6…, usage python tower_detect.py XMAX LOGM X1 X2 OUT [ZEROS].
Method: A_T(u) := Σ_γ k(γ/T) e^{iγu}, k(s) = (8/3) sin⁴(π(s−1)) on (1, 2), computed from the prime side by the Guinand–Weil
explicit formula: the measure Σ_{p^k} log p · p^{−k/2} δ_{k log p} on a uniform grid in u = log n (cloud-in-cell, M = 2^LOGM),
FFT, band filter, inverse FFT. No zeros are used except in the validation.
Detectors (a full tower gives 1 for each):
  ρ_T(u) = |A_T(u)|/n_eff(T), n_eff = (T/2π)∫k(s) log(sT/2π) ds;
  r_δ(u) = |Σ_q log q · q^{−1/2} A_T(u − log q)| / |Σ_q log q · q^{−1/2} conj A_T(log q)|, q prime ≤ T/8 (the bilinear quantity C);
  E(u) = Σ_k k² ρ_{2^k}(u)² / Σ_k k² over the bands with T² ≤ e^u; Θ(u) = |Σ_k k² (A_k/n_k)²|/Σ_k k².
Runs: validation XMAX = 4·10⁶, LOGM = 22, X1 = 10⁵, X2 = 10⁶; main XMAX = 1.9·10⁸, LOGM = 24, X1 = 5·10⁶, X2 = 5·10⁷
(N = 2x0 from 10⁷ to 10⁸), bands T = 64, …, 4096. Zeros for the validation: zeros_rs_10000.npy.
Validation (if it fails the run is void):
(V1) A_T(log 2) = −(T/2π) log 2/√2 within 1% for every band.
(V2) at 23 test points per band the prime-side value agrees with the direct sum over the true zeros within 0.02 √n₂,
     n₂ = (T/2π)∫k² log(sT/2π) ds.
Predictions:
(R1) mean of |A_T|²/n₂ over each α-bin with α = u/log T ≥ 2 lies in [0.8, 1.25] (pair-correlation level).
(R2) headline window (N from 10⁷ to 10⁸): max ρ_T lies within a factor [0.7, 1.4] of the Rayleigh value
     √((ln S + 0.58) n₂)/n_eff, S = (u-range)·T·β/2π; max ρ ≤ 0.08 at T = 4096 and max ρ ≤ 1/√(log T) for every T ≥ 512.
(R3) max r_δ ≤ 0.15 for T ≥ 1024.
(R4) max E(u) ≤ 0.05 on the headline window.
Rules: "no tower-like alignment of the real primes up to 10⁸" is supported if (R2)–(R4) hold. A max ρ above twice the
Rayleigh value is an anomaly to examine before any conclusion (first suspects: a bug, a prime-power artifact).
This is evidence at small height only; it proves nothing about large N.

### TD results (2026-12-13 13:25 UTC; td_main.txt, td_main.npz, tower_detect.py copied into the project folder)

Both runs took under 7 s on one thread (the local queue held 4 processes at the time; this was a fifth, short one).
Validation, main run: (V1) ratio 1.0000–1.0002 in every band; (V2) 0.0147, 0.0058, 0.0050, 0.0023, 0.0023, 0.0006, 0.0005
for T = 64, …, 4096 (limit 0.02). The smooth zero count from the true zeros equals n_eff to 0.1 in every band. Valid.
Headline window N = 2x0 from 10⁷ to 10⁸ (a full tower gives 1 in each detector column):

| T | n_eff | rms ρ (random-phase value) | max ρ | Rayleigh | max/Rayleigh | 1/√log T | rms r_δ | max r_δ |
|---|---|---|---|---|---|---|---|---|
| 64 | 27.7 | 0.264 (0.265) | 0.462 | 0.441 | 1.05 | 0.490 | 0.638 | 1.048 |
| 128 | 69.6 | 0.169 (0.167) | 0.355 | 0.311 | 1.14 | 0.454 | 0.327 | 0.853 |
| 256 | 167.4 | 0.112 (0.108) | 0.231 | 0.220 | 1.05 | 0.425 | 0.239 | 0.440 |
| 512 | 391.3 | 0.072 (0.071) | 0.176 | 0.155 | 1.13 | 0.400 | 0.136 | 0.299 |
| 1024 | 895.5 | 0.048 (0.047) | 0.133 | 0.110 | 1.21 | 0.380 | 0.079 | 0.225 |
| 2048 | 2016.9 | 0.032 (0.031) | 0.086 | 0.078 | 1.10 | 0.362 | 0.055 | 0.176 |
| 4096 | 4485.6 | 0.021 (0.021) | 0.061 | 0.052 | 1.17 | 0.347 | 0.036 | 0.092 |

(rms ρ is over all x0 ≥ T² up to 5·10⁷.) Mean of |A_T|²/n₂ by α-bin: α in [1, 2): 1.022, 1.010, 0.989, 0.969, 1.013, 1.018,
1.009; [2, 3): 1.010, 0.942, 1.085, 1.034, 1.038, 1.058, 1.019; [3, 4): 0.991, 1.147, 1.066 (T ≤ 256); [4, 6): 0.959 (T = 64).
Multi-band: max E = 0.0221 at N = 5.002·10⁷, mean E = 0.0090, random-phase value 0.0091; max Θ = 0.0186.
Against the registration:
- (R1) holds: every bin with α ≥ 2 lies in [0.94, 1.15].
- (R2) holds: max/Rayleigh between 1.05 and 1.21; max ρ = 0.061 at T = 4096; max ρ ≤ 1/√log T for every T ≥ 512.
- (R3) fails at T = 1024 (0.225) and T = 2048 (0.176); it holds at T = 4096 (0.092). The threshold was mis-set: the
  random-phase level of r_δ is (2π/T)√(n₂/G), G = Σ_{q≤T/8} log²q/q, which is 0.075, 0.052, 0.033 for T = 1024, 2048, 4096;
  the measured rms values 0.079, 0.055, 0.036 match it and the maxima are 2.6 to 3.2 times the rms. No anomaly.
- (R4) holds: max E = 0.022 ≤ 0.05.
By the registered rule the statement is not fully supported because (R3) failed; the failure is in the prediction, not in
the data. What the data say: every detector sits at the random-phase level. The band energies are at the pair-correlation
level (F ≈ 1 within 15% for 1 ≤ α < 6), the largest alignment is 5% to 21% above the Rayleigh extreme, and the multi-band
index has mean equal to the random-phase value and maximum 0.022 (tower: 1). At T = 4096 the real primes are a factor 16
below a full tower and a factor 5.7 below the 1/√log T level in ρ. Small height only; nothing follows for large N.

## LM: mirror correlation of window surpluses, layer by layer (registered 2026-12-13 13:32 UTC, before any run)

Why (user, 12-13: write the weakest left-right independence statement; r_prime.md §5 item 24): put numbers on it.
Quantities, for window length h: D_h(x) := E(x) − E(x−h); M_h(N) := Σ_{x=1}^{N−1} D_h(x) D_h(N−x); V_h(N) := Σ_{x=1}^{N−1} D_h(x)²;
κ_h := M_h/V_h in [−1, 1]. The layer of edge_layers.md §4 is Λ_h = M_h/(2h), so S(N) = a_H(N) + Σ_{h=2^i<H} M_h/(2h).
Program: scratchpad layers_mirror.py, sha256 0ea4b67b4fcca40a…, usage python layers_mirror.py E.npy N K. Data: E.npy (real
primes, n ≤ 10⁷). Runs: N = 10⁷ and N = 9999998, H = 2^15.
Predictions:
(L1) the identity holds to 10⁻⁹ N, and M_h equals C(N) − 2C(N−h) + C(N−2h) to 10⁻⁹ V_h; otherwise the run is void.
(L2) V_h/(hN) is within 15% of log(N/h) − 1 − γ − log 2π for 64 ≤ h ≤ 2^14 (Montgomery–Soundararajan level).
(L3) |κ_h| ≤ 0.2 for every h ≥ 64.
(L4) |M_h|/(hN log N) ≤ 0.1 for every h (the statement LR with C = 0.1).

### LM results (2026-12-13 13:36 UTC; lm_out.txt and layers_mirror.py copied into the project folder)

Two runs, about 2 s each, one thread. Identity error 1.1·10⁻¹² N and 9.1·10⁻¹³ N; |M_h − (C(N) − 2C(N−h) + C(N−2h))| ≤ 7.4·10⁻¹² V_h.
N = 10⁷: S/N = 0.522, a_H/N = 0.211 (H = 32768), E(N/2)E(N−1)/N = −0.142. N = 9999998: S/N = 0.760, a_H/N = 0.211.

| h | 1 | 8 | 64 | 512 | 1024 | 4096 | 16384 |
|---|---|---|---|---|---|---|---|
| V_h/(hN) | 14.11 | 11.74 | 9.58 | 7.44 | 6.73 | 5.29 | 3.72 |
| log(N/h) − γ − log 2π | 13.70 | 11.62 | 9.54 | 7.46 | 6.77 | 5.39 | 4.00 |
| κ_h, N = 10⁷ | +0.054 | +0.058 | −0.015 | −0.016 | −0.008 | −0.041 | −0.016 |
| κ_h, N = 9999998 | +0.022 | +0.124 | −0.017 | −0.016 | −0.008 | −0.041 | −0.016 |
| \|M_h\|/(hN log N), N = 10⁷ | 0.047 | 0.042 | 0.009 | 0.007 | 0.003 | 0.014 | 0.004 |

Largest values over all 15 window lengths: |κ_h| = 0.066 (N = 10⁷, h = 16) and 0.124 (N = 9999998, h = 8); for h ≥ 64, |κ_h| ≤ 0.041;
|M_h|/(hN log N) ≤ 0.047 (N = 10⁷) and ≤ 0.091 (N = 9999998, h = 8, singular-series noise).
Against the registration: (L1), (L3), (L4) hold. (L2) fails as registered: V_h/(hN) exceeds log(N/h) − 1 − γ − log 2π by 12% to 24%.
The registered formula carried a spurious −1 (the Montgomery–Soundararajan value for the sum over x ≤ N is log(N/h) − γ − log 2π);
against that value the data agree within 0.4% (h = 64) to 7% (h = 16384). No anomaly.

## GU: the self-resonance of the zeros as a prime sum (registered 2026-12-13 13:53 UTC, before any run)

Why (user, 12-13: analyse all the zeros together, a self-resonance may be hidden there; r_prime.md §5 item 25). The Gram
resonance of Round 10 and the (log T)^{−2} law of Round 46 are the same object. Claim, from Gonek's lemma
((1/2πi)∫_{a+i}^{a+iT} χ(1−s) r^{−s} ds = e(−r)·1[r ≤ T/2π] + error) and χ(1−ρ) = e^{2iθ(γ)}:
  Σ_γ w(γ/T) e^{2iθ(γ)} y^{−iγ} = −√y Σ_n Λ(n) e(−ny) w(2πny/T),
  Σ_γ w(γ/T) e^{4iθ(γ)} = −2^{−1/2} e^{−iπ/4} Σ_n Λ(n) n^{−1/4} e(−2√n) w(2π√n/T).
So the mean of e^{2iθ(γ)} over zeros near T is −1/log(T/2π) (prime density over zero density), with rational sidebands
y = a/b of relative size μ(b)²/φ(b), because e(−n) = 1 at integers.
Program: scratchpad gram_unify.py, sha256 4bdbcd4f6827594f…, usage python gram_unify.py zeros_rs_10000.npy hiary_zeros.
Part A: zeros below 10⁴, smooth cutoff w (1 up to 0.6, cos² to 0 at 1), T = 9990. Part B: the 17 Hiary windows (about
1.7·10⁵ consecutive zeros at T = 10¹², …, 10²⁸), W := Σ e^{2i(θ′(T)x + x²/4T)}, ρ₁ := 2π|W|/span.
Predictions:
(G1) Part A, y = 1: zero side and prime side agree within 3% of the prime side.
(G2) Part A, y = 1/2, 2, 1/3, 3, 2/3, 3/2, 1/4, 1/5, 1/6: |difference| ≤ 60 (sum of weights about 7700); controls
     y = 1/√2, 1.3, 1/π: both sides ≤ 150 in modulus.
(G3) Part A, m = 2: |difference| ≤ 0.6·√(Σw²).
(G4) Part B: mean ρ₁ over the 17 heights in [0.93, 1.07]; rms of z := (ρ₁ − 1)/(σ/√2), σ = √(2π log(T/2π)/span), at most 2.
(G5) Part B sidebands, normalised to 1: means over the 17 heights in [0.9, 1.1] for y = 1/2, 1/3, 2; control y = 1/√2
     below 0.25.
(G6) Part B phase: e^{2iθ(T)} W is negative real within 0.3 rad at 14 or more heights, if the offsets are relative to
     exactly T = 10^k; if the phases look uniform, the reference is not exact and (G6) is void.

### GU results (2026-12-13 13:58 UTC; gu_out.txt and gram_unify.py copied into the project folder)

Part A (10142 zeros below 10⁴, smooth cutoff, sum of weights 7828.9). Zero side against prime side:

| y | 1 | 1/2 | 2 | 1/3 | 3 | 2/3 | 3/2 | 1/4 | 1/5 | 1/6 | 1/√2 | 1.3 | 1/π | m = 2 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| zeros | −1268.9 | +1788.4 | −896.6 | +1094.8 | −730.1 | +769.7 | +1019.3 | −3.6−6.8i | +709.5 | −1548.3 | 13.7+78.3i | −272.0 | 30.4+98.6i | 49.7+19.3i |
| primes | −1269.0 | +1788.3 | −897.5 | +1094.7 | −732.3 | +769.8 | +1019.7 | −3.5−7.1i | +709.8 | −1548.0 | 13.7+78.5i | −272.0 | 30.3+98.3i | 49.6+19.1i |

(imaginary parts below 12 omitted where the real part is large). |difference| ≤ 0.8 except y = 3 (2.2). Block means of
e^{2iθ(γ)}: −0.2032, −0.1830, −0.1630, −0.1444 on (500, 1000], …, (4000, 8000]; −(ψ increment)/count: −0.2034, −0.1906,
−0.1593, −0.1431; −1/log(mid/2π): −0.2117, −0.1846, −0.1637, −0.1470.
Part B (Hiary windows, 171 522 to 176 188 zeros each): ρ₁ = 2π|W|/span between 0.791 and 1.104, mean 0.992 over the 17
heights, rms z = 1.04; the phase of e^{2iθ(10^k)} W is within 0.101 rad of π at every height. Sidebands normalised to 1:
y = 1/2 mean 1.012 (0.949–1.104), y = 1/3 mean 0.975 (0.800–1.145), y = 2 mean 0.997 (0.676–1.287); control y = 1/√2 mean
0.090. Second harmonic |W₂|²/n_z between 0.02 and 5.55, as in Round 46 (noise).
Against the registration: (G1), (G3), (G4), (G5), (G6) hold. (G2) holds for the nine rational y; its control clause fails
at y = 1.3 (modulus 272 > 150) because 1.3 = 13/10 is itself a sideband (μ(10)²/φ(10) = 1/4; the two sides agree to 0.3).
The controls 1/√2 and 1/π are 79 and 103.
What this settles:
- The Gram resonance of Round 10 and the (log T)^{−2} law of Round 46 are one identity: the mean of e^{2iθ(γ)} over zeros
  near T is −1/log(T/2π), prime density over zero density, with relative fluctuation √(2π log(T/2π)/span) from the primes
  near T/2π. In Round 46's normalisation the constant is (log T/log(T/2π))², which is 1.86 at 10³, 1.56 at 10⁴, 1.33 at
  10⁶ and 1.06–1.15 at 10¹²–10²⁸: the drift noted there.
- The offsets in Hiary's files are relative to exactly T = 10^k (the absolute phase comes out right at all 17 heights).
- Twisting by y^{−iγ} turns the Gram sum into the prime exponential sum at frequency y: the rational sidebands are the
  major arcs of the circle method, the irrational twists the minor arcs. The resonance exists because e(−n) = 1 at integers.

## ZC: zeros on the cylinder (registered 2026-12-13 15:44 UTC, before any run)

Why (user, 12-13: put the zeros into 3D regions of non-fixed size and look again; r_prime.md §5 item 28): give each zero three
coordinates, its height γ and the point x^{iγ} on the unit circle, x = N/2. The zeros then sit on a cylinder: height γ, angle
γ·u mod 2π, u = log x. A region is a height band I times a sector; counting in sectors is a combination of the band sums
B_I(ju) = Σ_{γ∈I} e^{ijγu}, j = 1, 2, …, so it is enough to look at B_I(u) over a range of u.
Program: zero_cylinder.py, sha256 5217c8fb4b7463d9…, usage python zero_cylinder.py ZEROS.npy OUT.txt.
Zeros: zeros_ref_10000.npy = zeros_rs_10000.npy (10142 zeros below 10⁴, errors up to 7.5·10⁻³ at the bottom, ~10⁻⁴ at height
10²–10³) refined by secant steps on mpmath.siegelz (refine_zeros.py).
Bands: [64·r^j, 64·r^{j+1}) up to 8192 for r = 2, √2, 2^{1/4}. Positions: dense scans of u = log(N/2) for N in [10^a, 10^{a+1}],
a = 12, 20, 30, 39, step π/(4·8192) (24013 positions per decade). Every band has α = u/log T ≥ 2.9: this is the range where
neither Montgomery's theorem (α ≤ 1) nor Landau–Gonek (α < 2) says anything, and where the prime tables do not reach.
Quantities: q_I(u) = |B_I(u)|²/n_I (crowding; full alignment gives n_I); R(u) = |Σ_I B_I(u)²/n_I|/Σ_I q_I(u) (same direction
across bands; a tower gives 1); Hk(u) = Σ_I Im(B_I(u)²)/n_I (signed Hankel proxy; a tower gives Σ n_I); K3(u) = #{I: q_I(u) > 3}.
Cross-band statistics use the bands with n_I ≥ 60 (r = 2) or n_I ≥ 30 (r = √2, 2^{1/4}).
Surrogate: each band's series shifted circularly by its own random offset in [L/4, 3L/4], 20 realizations (keeps every band's
own statistics, breaks simultaneity).
Validation (if it fails the run is void):
(ZV1) double precision against 30-digit arithmetic at three (u, band) pairs with u in [60, 92]: |difference|/n ≤ 10⁻⁶.
(ZV2) Landau's formula at x = 2: Re Σ_{γ<8192} 2^{iγ} = −(8192/2π) log 2/√2 = −639.0 within ±30.
Predictions:
(ZC1) r = 2 bands with n ≥ 60: the mean of q_I over each decade is within 3/√(n_ind) + 0.05 of 1, n_ind = ln 10 · T/(2π).
(ZC2) for each decade and each r: mean R within 15% of the surrogate mean; max R ≤ largest surrogate max + 0.10.
(ZC3) r = 2: P(K3 ≥ 2) within a factor [0.5, 2] of the surrogate value.
(ZC4) max q_I ≤ 25 over all decades and all r = 2 bands with n ≥ 60 (a tower would give n_I, between 69 and about 4700).
(ZC5) std of Hk within a factor [0.7, 1.4] of the surrogate std; max |Hk| ≤ 1.5 × the largest surrogate max.
Rules: if (ZC1)–(ZC5) hold, "at N = 10¹² … 10⁴⁰ the zeros of height 128–8192 are at the random level in crowding, in direction
and in simultaneity". A failure is examined before any conclusion (first suspects: a bug, zero accuracy, too few independent
samples in the low bands). Limits: only the diagonal blocks at x = N/2 (cross-band pairs meet at other mirror points); only
the lowest 13 of the log₂√N ≈ 20–66 dyadic bands; evidence, not proof.
- ZC amendment (16:05 UTC, after the fake-tower check, before any run on real zeros). Fake tower: scratchpad make_tower_zeros.py,
  γ = (2πm/u0)(k + 1/64), m = 8, u0 = log(5·10¹⁹), 7380 points (e^{iγu0} = e^{iπ/4} on every band; a lattice also aligns at
  u0 + (u0/m)ℤ, so it lights up in the decades 12, 20 and 39). Results (zc_tower.txt): (ZV1) worst |diff|/n = 5.5·10⁻¹³; at
  a = 20 every band has q = n and Hk = 7277 = the tower value (surrogate largest 3704); P(K3 ≥ 3) 0.027 against 0.0016
  (a = 12). But max R = 1.0000 in the surrogates as well: R is dominated by the single most crowded band, so (ZC2) cannot
  tell a tower from one crowded band. Replaced, in zero_cylinder.py (now sha256 e0d12c9e1dcb14cc…), by equal-weight detectors
  over the m bands: Th(u) = |Σ_I (B_I/n_I)²|/m (tower 1, one fully crowded band 1/m) and He(u) = Σ_I Im((B_I/n_I)²)/m (signed
  S proxy, tower with S-phase 0: 1). Fake tower (zc_tower2.txt): max Th = 0.986–1.000 against surrogate largest 0.14–0.32;
  at a = 20 max |He| = 1.000 against 0.14–0.24. R and Hk are still printed; the readings below use Th and He.
  (ZC2′) replaces (ZC2): for each decade and each r, max Th ≤ 0.05 and within a factor [0.5, 2] of the largest surrogate max.
  (ZC6) max |He| ≤ 0.05 and ≤ 2 × the largest surrogate max |He|.
  Random-level reasoning behind 0.05: q_I is about Exp(1), so a band contributes |B_I/n_I|² = q_I/n_I; the maximum over a
  decade is set by the lowest band (q up to about 10, n ≈ 115 for r = 2, ≈ 30 otherwise), divided by m = 6, 13, 22.
  Other predictions and rules unchanged.

### ZC results (2026-12-13 16:00 UTC; zc_real.txt, zero_cylinder.py e0d12c9e1dcb14cc…, zeros_ref_10000.npy, refine_zeros.py)

Zeros refined: 10142 zeros, largest change 7.5·10⁻³ (the first zero), spot checks against mpmath.findroot at 8 heights
within 8·10⁻⁸; smallest gap 0.0377. 8035 zeros in [64, 8192). Wall 33 s for the four decades.
Validation: (ZV1) worst |diff|/n = 1.2·10⁻¹²; (ZV2) Re Σ 2^{iγ} = −639.86 against −639.03. Both pass.
Predictions:
(ZC1) right: 24/24 bands (r = 2, n = 69 … 4476, four decades) have mean q within the allowed band; largest |deviation|/allowed
      = 0.40. P(q > 3) 0.015–0.086 (Exp(1): 0.050).
(ZC2′) right: max Th 0.0097–0.0175 over the 12 (decade, r) cells, against the largest surrogate max 0.0150–0.0193
      (ratio 0.64–0.92); the fake tower gives 1.
(ZC3) right: P(K3 ≥ 2) / surrogate = 0.88–1.13 for r = 2. Not registered: P(K3 ≥ 3) for r = 2 is 0.0077 against 0.0028 at
      a = 12 and 0.0048 against 0.0025 at a = 30, lower than the surrogate at a = 20 and 39; at this step one event of the
      lowest band spans about 50 positions, so these are a few independent events.
(ZC4) right: max q = 10.12 (a = 30, band [4096, 8192), n = 4476, ρ = 0.048); a tower would give q = n.
(ZC5) right: std Hk equal to the surrogate's to 0.3% in every cell; max |Hk| 11.8–22.9 against the largest surrogate max
      15.4–26.3 (tower value 7909–8007).
(ZC6) right: max |He| 0.0095–0.0156 against the largest surrogate max 0.0143–0.0184.
Reading (as registered): at N = 10¹² … 10⁴⁰ the zeros of height 128–8192 (α ≥ 2.9) are at the random level in crowding,
in the direction of the doubled centres of mass across bands, and in simultaneity, for regions of three sizes (band ratios
2, √2, 2^{1/4}). R behaves the same as in the surrogate (means agree to 1%), but it is no longer a reading (amendment).
Limits as registered: diagonal blocks at x = N/2 only; the lowest 13 of 20–66 dyadic bands; evidence, not proof.

## U* tail, spread families, head climbs: registered analyses (2026-12-13 16:30 UTC)

Scripts checked against the registrations before the analyses: rs_ustar3.py f8eb5dd67c49308b, rs_ustar_tail_an.py
f46b43788b839ef3, rs_spread_fam.py 6738660690f680f1, rs_spread_an.py 6178a1da948ff892, rs_headclimb2.py affea14fc5610a7b,
rs_headclimb2_an.py 158e059ae2f320ac, rs_repair.py 952f8f49cb773b0d, rs_gcwrap.py 5867555c2fa73522 (all match).
Outputs: ustar_tail_an.txt, ustar_tail.png, spread_an.txt, spread_an.png, hc_an_preview.txt.

### Tail windows (rs_ustar3.py; both groups complete)
- Reference mean m(d*) = 0.5686. 399 group: K 399–563, 330 windows, 3 repaired, 0 failed; ex median 0.191, q90 0.227,
  q99 0.252, max 0.271 (SE 0.007), sd 0.026; z_max 3.08 against g_N 2.78. 800 group: K 800–1131, 664 windows, 4 repaired,
  0 failed; ex median 0.191, q90 0.215, q99 0.237, max 0.249 (SE 0.002), sd 0.019; z_max 3.10 against g_N 2.99.
- Readings: (i) max ex 0.249 (800) ≤ 0.271 + 0.014 (399): bounded-compatible; (ii) Gaussian-like in both groups;
  (iii) near-coincidence not associated (Spearman −0.032, p 0.56 and −0.076, p 0.050; top-1% rank tests p 0.27, 0.60).
- Predictions: sd about 0.02 and 0.015: observed 0.026 and 0.019, about 30% higher in both; Gaussian-like right;
  (i) right; (iii) right; at most 1% repaired and none failed right (7 of 994 repaired, 0 failed).
- Reading: on zeta's own windows up to K = 1131 the upper tail of the energy at d* is bounded-compatible and shrinks with
  height (max 0.271 → 0.249; Round 74: 0.218 at K0 = 4000). No sign against U*.

### Spread families (rs_spread_fam.py; 399 and 800 local, 1500 from the server, all complete)
- Configurations: 320, 320, 240; repair failed (left out) 4, 12, 40; at 1500 one window's needle failed its count check
  and the window is left out (as registered). 43 pairs have one member only.
- Verdict (registered rule): against the worry at K0 = 399, 800 and 1500: every cell with D² ≥ 1 in T, G, T*, G* has
  c_lo > 1 (smallest 2.08, 399 T*, D² 1.42).
- (A1) min c_lo on 0.2 ≤ D² < 1: T 3.40, 4.59, 3.14; G 4.14, 4.77, 5.49; T* 3.02, 4.12, 3.09; G* 3.66, 4.44, 4.19.
- (A2) min c_lo on D² ≥ 1: T 2.37, 2.81, 2.58; G 2.50, 3.41, 3.66; T* 2.08, 2.66, 2.55; G* 2.22, 3.31, 3.21.
  The caps of these cells are 2.7–4.2: beyond D² ≈ 1 the runs cannot show c above about 3.
- (B) every family with enough resolved cells is DECLINING (slopes −3.8 to −6.8 per unit ln D²); 800 G has too few cells.
- (E) power exponent γ = 0.14–0.44 (−ln R is strongly concave in D² over the resolved range); the log fit's c(lnlnK) is
  1.87–2.93; the log fit is contradicted by unresolved far cells at 399 T (1/1), 800 T* (3/3), 1500 T and T* (3/3): at the
  far end R falls to zero or below (−0.030 to +0.035), faster than the log fit.
- (C) c − c_P: G +1.82, +1.91, −0.05; T +1.93, +3.62, +1.32 (means over matched cells).
- (D) c(800)/c(399) for T: 0.87–1.20, and 1.40 at φ = 1.7; c(1500)/c(399): 0.78–0.96.
- Predictions: (A1) right; (A2) right; (B) "G not declining" wrong, "T stays ≥ 3 where resolved" wrong (399 T: 2.79 at
  D² 1.42); (E) γ ≥ 0.6 wrong everywhere, c(lnlnK) > 1 right, log fit contradicted at some K0 right; (C) c_G within ±30%
  of c_P mostly right (one 399 cell +37%), c_T not above c_P + 30% wrong (up to +54% at 399 and +69% at 800; the twist
  decays faster per unit D²_s than the partial needles); (D) one cell out at 800 (1.40), right at 1500; repairs "at most
  one failure per K0" wrong (4, 12, 40).
- Reading: R′'s condition (c > 1 beyond some D0) holds on everything measured, up to D²_s ≈ 1.2–1.7 (lnlnK = 1.8–2.0),
  with c_lo ≥ 2.08. The shape of the fall inside the resolved range is close to the log-like form the user worried about
  (γ ≈ 0.2), and the verdict rests on the far cells, where R has reached the noise floor and only lower bounds exist.
  The registered heuristic (c falling toward about 5–6 for T and about 2 for G in D²_s units, no log-like fall) is only
  partly right. Caveat: 40 of 240 configurations at 1500 failed repair and are left out; whether failures correlate with
  R is not checked.

### Head-only climbs (rs_headclimb2.py; preview: 800 lacks window 20, both tails still running)
- Random tail: M_K = 0.155 ± 0.007 (399), 0.111 ± 0.014 (800, two windows), 0.097 ± 0.021 (1500); scales s_u 0.490, 0.388,
  0.342, s_c 0.215, 0.193, 0.131. Zeta tail: G_K = 0.054 ± 0.030, 0.056 ± 0.049, 0.040 ± 0.034.
- Readings: every value below s_u; 1500 against 399 falls or is within noise; verdict (preview): no sign of a
  low-frequency obstacle at K ≤ 1500.
- Predictions (preview): M_K in 0.05–0.15: 399 slightly above (0.155), others inside; below s_c right; falling right;
  G_K ≤ 0.1 and falling right (within noise); CMA-ES and ascents within 0.02: right for the random tail at 399 and 800
  (the CMA point is the best end; at 1500 the CMA point has no value), wrong for the zeta tail (CMA 0.209, 0.156, 0.135
  against ends 0.284, 0.271, 0.258: the best ends start from zeta's own head, which the random-start search does not
  reach); best end's excess mostly below r = 0.5 wrong (the largest positive part sits at r ≥ 0.5).
- The final analysis is run when hc_800_20_zeta and hc_800_20_rand finish.

## FE: does the functional equation constrain towers? (registered 2026-12-13 16:40 UTC, before any run)

Why (user, 12-14 local: "先做这一步", the first step of r_prime.md §5 item 30: test whether towers survive the
functional-equation constraints). Plan of item 30: impose the Gonek identities (one per y, T) as constraints and ask
whether a tower world can satisfy them.
Derivation done before the run [argument]: for any world whose prime measure obeys the explicit formula
dψ = (1 − Σ_ρ u^{ρ−1})du on the range u ∈ [x_c, 2x_c], x_c := T/(2πy), the identity
    Σ_γ e^{2iθ(γ)} y^{−iγ} w(γ/T) = −√y ∫ e(−uy) w(2πuy/T) dψ(u)
holds automatically: ∫ u^{ρ−1} e(−uy) du = Γ(ρ)(2πiy)^{−ρ}, and for ρ = ½ + iγ its size is y^{−1/2} and its phase is
2θ(γ) − γ log y (arg Γ(½ + iγ) = 2θ(γ) + γ log 2π + π/4 + O(1/γ)); the conjugate zeros give e^{−πγ}, the term "1"
gives (T/2πy)ŵ(T). So the Gram phase in the identity is the Gamma phase of the Mellin transform of e(−uy), not new
information. In the Weil form the functional equation enters only through the archimedean term, whose Fourier
transform sits at u ≈ 1 (zero density). Expected consequence: towers satisfy every such identity wherever their
explicit formula holds; violations of the barrier world can only sit where its explicit formula is cut (below 2 and
in the patch [2, L²]).
Program: fe_identity.py, sha256 908afeea972854cc…, usage python fe_identity.py zeros_ref_10000.npy fe_out.txt.
Barrier world: Theorem B's construction at N = 10⁸ (M = 2144 zeros in [100, 860], δ = 2π/L, c = 1/8), prime density
0 on [1, 2), 1 on [2, L²), explicit formula beyond. Bands [128, 256] and [256, 512], w = sin⁴ bump, x_c on a grid
from 0.6 to 10⁹ including the tower window [N/4, N/2] (where the stationary point γ* = (T/x_c)(N/2) lies in the band).
Validation (if it fails the run is void):
(ZV) θ asymptotic within 10⁻⁸ of mpmath.siegeltheta; (Z1) zeta, T = 1000, y ∈ {1, ½, ⅓, 2, 0.37, 0.0123, 0.0031}:
     |LHS − RHS| ≤ 3 + 0.01 |LHS| (item 25 found ≤ 2.2).
Predictions:
(Z2) barrier, x_c ≥ x0 = L² (whole u-range in the explicit-formula region): |LHS − RHS| ≤ 1 + 0.02 |LHS|.
(Z3) barrier, tower window: max |LHS| within a factor [0.7, 1.3] of (1/δ)√(3πT) (98 for T = 128, 139 for T = 256):
     the tower is visible through the Gram twist, and (Z2) says the identity still holds there.
(Z4) barrier, x_c ∈ [0.6, 1] (u below 2, no primes): RHS = 0 and |LHS| ≥ 30 near x_c = 2/3 (the m = 0 alias of the
     constant-spacing lattice): the identity fails there.
(Z5) barrier, 2 ≤ x_c and 2x_c ≤ L² (patch): |LHS| and |RHS| ≤ 5: no visible violation.
Reading: if (Z2) and (Z3) hold, "the functional-equation identities are satisfied automatically at the tower scale,
including at the tower itself". (Z4) would locate the barrier world's only violation at x ≈ 1, i.e. in the density /
"no primes below the first prime" part of the functional equation, far from the tower scale.
Not tested here: the functional equation as a global condition. Literature (to be checked, not part of the readings):
Beurling 1951 (Ark. Mat. 1, 295–300, as quoted in Dixit, arXiv 1905.04193, Thm 1.1): F(s) = Σ λ_n^{−s} (unit
coefficients, general frequencies), continuation with a simple pole at 1 (residue 1), F(−2n) = 0 and ζ's growth
(2), (3) ⟹ F = ζ or (2^s − 1)ζ.

### FE results, first run (2026-12-13 16:38 UTC; fe_out.txt; the registration stamp above should read 16:38, it was appended right before the run)

- (ZV) θ asymptotic within 3.6·10⁻¹² of mpmath. (Z1) zeta, T = 1000: |LHS − RHS| = 0.06–0.43 at all seven y (|LHS| 10–82). Valid.
- (Z3) right: max |LHS| in the tower window 94.2 (T = 128, predicted 98.0) and 137.3 (T = 256, predicted 138.6).
- (Z2) wrong in the tower window: |LHS| and |RHS| agree in size (94.2 against 98.0, 137.3 against 138.7 at the peak)
  but |LHS − RHS| reaches 22.0 (T = 128) and 15.9 (T = 256), above 1 + 0.02|LHS|. Outside the window (x_c from 10³
  to 10⁹, x_c ≥ x0) |LHS − RHS| ≤ 0.02. The relative error E = max|LHS − RHS|/max|LHS| is 0.233 and 0.116: halves when
  T doubles.
- (Z4) right: x_c = 2/3 (u in [2/3, 4/3], no primes): RHS = 0, |LHS| = 94.2 and 137.2 (the m = 0 alias of the lattice).
- (Z5) right: in the patch both sides ≤ 0.03.
- Proposed explanation, registered before the follow-up run: the window error is the coherent sum of the per-zero
  stationary-phase corrections (each of relative size ≍ (w″/w)/γ; in a tower all zeros add in phase), so E(T) ≍ c/T
  with c ≈ 30, independent of N. Not a functional-equation effect.

## FE follow-up: E(T) against T (registered 2026-12-13 16:40 UTC, before the run)

Program: fe_scaling.py, sha256 b9fccca0f76e2542…, usage python fe_scaling.py 1e9 256 512 1024 fe_scaling_1e9.txt.
Barrier world at N = 10⁹ (6781 zeros in [178, 2305], δ = 2π/log(5·10⁸)); bands [256, 512], [512, 1024], [1024, 2048];
x_c = (N/2)·r, r ∈ {0.5, 0.56, 0.6, 0.64, 0.667, 0.7, 0.75, 0.8, 0.9, 1.0}.
Prediction (F1): E(T)·T within [15, 45] for all three bands (E ≈ 0.116, 0.058, 0.029); in particular E(256) at N = 10⁹
within ±50% of E(256) at N = 10⁸ (0.116). (F2): max |LHS| within ±30% of (1/δ)√(3πT).
Reading: if (F1) holds, the window error is the stationary-phase correction (shrinks like 1/T, does not depend on N),
and the identity holds asymptotically at the tower scale; if E(T)·T grows with T, the explanation is wrong and the
mismatch is examined before any conclusion.

### FE follow-up results (2026-12-13 16:45 UTC; fe_scaling_1e9.txt)

- Barrier world N = 10⁹: 6781 zeros in [177.9, 2304.7], δ = 0.31369, x0 = 401.2.
- E(T) = 0.1158, 0.0578, 0.0289 for T = 256, 512, 1024; E·T = 29.64, 29.59, 29.58 (N = 10⁸: 29.8, 29.7).
- max |LHS| = 155.0, 220.8, 312.9 against (1/δ)√(3πT) = 156.6, 221.4, 313.2.
- (F1) right: E·T in [15, 45] for all bands, and E(256) at N = 10⁹ equals E(256) at N = 10⁸ (0.116). (F2) right.
- Derivation after the run: the first stationary-phase correction from the window's curvature is
  (g″/g)/(2φ″) = (w″(s*)/w(s*))·s*²/(2γ) with s* = γ/T; at the peak s* = 1.5, γ = 1.5T, w″/w = −4π², which gives 3π²/T = 29.61/T.
  So E·T = 29.6 is that correction, summed coherently over the aligned zeros.
- Reading (as registered): the window error is the stationary-phase correction, shrinks like 1/T and does not depend
  on N. The functional-equation identity holds asymptotically at the tower scale, including at the tower itself.
  Together with the first run: the barrier world violates the identities only at x_c ≈ 2/3 (below the first prime).

## GA: Gram self-resonance against lattice alignment (registered 2026-12-13 17:18 UTC, before any run)

Why (user, 12-14 local: "不是构造特殊函数，以制约自振吗"): use the Gram twist as the special function and the zeros' own
self-resonance (r_prime.md item 25) as the constraint on towers.
Derivation before the run [argument]: Tw_Z(y; T) := Σ_{γ∈Z, T<γ<2T} e^{i(2θ(γ) − γ log y)} w(γ/T), w = sin⁴ bump on [1, 2].
(i) If every γ ∈ Z lies in (2π/log x0)(ℤ + c), then x0^{−iγ} = e^{−2πic} for all of them, so Tw_Z(y·x0) = e^{−2πic} Tw_Z(y)
    for every y (exact).
(ii) Zeta (functional equation + integer support; Gonek): Tw(y) ≈ −√y Σ_n Λ(n) e(−ny) w(2πny/T) + archimedean term; the sum is
    empty for y > T/π and the archimedean stationary point γ* = 2πy then lies outside the band, so Tw(y) has no main term there;
    at y = 1 the sum gives the self-resonance Tw(1) ≈ −(3/8) T/(2π).
(iii) So a band fully aligned at x0 ≥ T/π carries |Tw(1)| (the resonance) to y = x0, where zeta has no main term.
Program: gram_alias.py, sha256 2057bb007e31ad42…, usage python gram_alias.py zeros_ref_10000.npy ga_out.txt.
Bands [1000, 2000] and [4000, 8000] of zeta's zeros; x0 ∈ {10⁴, 10⁶, 10⁸, 10¹⁰, 10¹²}; full snap (every zero to the nearest
point of (2π/log x0)(ℤ + 1/8), collisions pushed up) and partial snap (random fraction η ∈ {0.1, 0.3, 0.6}, 20 draws, seed
20261214). Random level ρ := (Σ w(γ/T)²)^{1/2} (≈ 15 and ≈ 34).
Predictions:
(GA1) zeta: |Tw(x0)| ≤ 3ρ for all x0 (no main term).
(GA2) full snap: ||Tw(x0)| − |Tw(1)|| ≤ 10⁻⁹ |Tw(1)| (the identity).
(GA3) full snap, T = 4000, x0 ≥ 10⁶: |Tw(x0)| = |Tw(1)| ≥ 3ρ (the snapped band keeps a fraction ≈ sin(π/α)/(π/α) of the
      resonance 239 and carries it to x0).
(GA4) partial snap, T = 4000: mean |Tw(x0)| increases with η, roughly like ((η s_α · 239)² + ρ²)^{1/2}, s_α = sin(π/α)/(π/α);
      at η = 0.1 within 1.5ρ of zeta's level.
Reading: (GA2) + (GA3) mean a band of zeta's zeros cannot be fully aligned at x0 ≥ T/π: the alignment would move the
self-resonance to a place where the functional equation and integer support forbid a main term. (GA4) measures how much of
this survives for partial alignment when the aligned zeros are chosen without regard to their Gram phase. Not tested: aligned
subsets chosen to be Gram-neutral (these would evade the constraint).

### GA results (2026-12-13 17:19 UTC; ga_out.txt, gram_alias.py 2057bb007e31ad42…)

- Band [1000, 2000]: 868 zeros, ρ = 15.4, zeta Tw(1) = −61.07 (predicted −59.7). Band [4000, 8000]: 4356 zeros, ρ = 34.6,
  zeta Tw(1) = −243.47 (predicted −238.7).
- (GA1) right: zeta |Tw(x0)| = 8.5, 3.5, 5.6, 5.2, 11.7 (T = 1000) and 24.8, 28.9, 25.6, 44.0, 31.1 (T = 4000) for
  x0 = 10⁴, 10⁶, 10⁸, 10¹⁰, 10¹²; all ≤ 3ρ (46, 104).
- (GA2) right: relative difference ||Tw(x0)| − |Tw(1)||/|Tw(1)| ≤ 1.6·10⁻¹² for every full snap.
- (GA3) right: full snap, T = 4000: |Tw(x0)| = |Tw(1)| = 133.8, 170.1, 204.4, 212.0, 232.0 (x0 = 10⁴ … 10¹²), against zeta's
  25–44 at the same x0; for x0 ≥ 10⁶ all ≥ 3ρ = 104. (T = 1000: 39.6–58.8 against 3.5–11.7.)
- (GA4) right in direction, low in size: mean |Tw(x0)| over 20 partial snaps, T = 4000, η = 0.1/0.3/0.6:
  36.1/54.4/87.9 (10⁴), 24.7/47.4/96.7 (10⁶), 40.0/79.0/132.7 (10⁸), 58.1/89.6/143.3 (10¹⁰), 50.5/90.6/156.2 (10¹²);
  at η = 0.1 within 1.5ρ of zeta's level everywhere. The formula ((η s_α·239)² + ρ²)^{1/2} is 12–45% below the measured
  means (at 10¹⁰: 40, 71, 128 against 58, 90, 143): the unsnapped part's own |Tw(x0)| (zeta's 25–44) adds to it.
- Reading (as registered): a band of zeta's zeros cannot be fully aligned at x0 ≥ T/π; the alignment carries the
  self-resonance (|Tw(1)| ≈ 0.38 T/2π·(…)) to y = x0, where zeta's level is the random level. For aligned subsets chosen
  without regard to Gram phase the excess at x0 is ≈ η s_α |Tw(1)|, detectable at T = 4000 from η ≈ 0.3 on.

## GH: can a partial tower satisfy a family of Gram-harmonic special functions? (registered 2026-12-13 17:25 UTC, before the runs)

Why (user, 12-14 local: "接着做", the next step of r_prime.md §5 item 35): item 35 showed that one special function
(the Gram twist at y = 1 with its alias at y·x0) forbids full alignment of a band and forces a partial tower into either a
Gram-neutral aligned subset or a compensating coherence of the other zeros. Question: does a larger family close this?
Setup [definition]: Tw_m(y; Z) := Σ_{γ∈Z, T<γ<2T} e^{i(2mθ(γ) − γ log y)} w(γ/T). Family, in this order: for y = a/q
(q ≤ 12, (a, q) = 1, 1/12 ≤ y ≤ 4, by q then a) the triple (m, y) = (1, y), (1, y·x0), (1, y·x0²); then m = 1, 2, 3
interleaved, y log-uniform on [2(T/π)^m, 10⁶(T/π)^m] (no main term), van der Corput order. Only points whose value zeta
fixes by arithmetic; the tower's own window is excluded (a smoke test at T = 500 had included it by mistake: there zeta's
value is the unknown itself). Targets: zeta's actual values (stronger than the arithmetic constraints, so feasibility here
implies feasibility under them; infeasibility here would be inconclusive).
Partial tower: random subset A (fraction η, seed 20261214) of zeta's band moved to (2π/log x0)(ℤ + 1/8), x0 = 10¹⁰, then
fixed; the rest F moves inside order-preserving boxes (0.45 × the smaller gap); minimise Σ_K |Tw − V|² + μ0 ρ² Σ_F (ε_j/s_j)²,
μ0 ∈ {0, 10⁻²} (Levenberg–Marquardt, ≤ 60 iterations).
Program: gram_harmonics.py, sha256 9cde3442101d7b12…; runs: T = 1000, η = 0.3, K ∈ {8, 32, 64, 150, 300, 900};
T = 1000, η = 0.1, K ∈ {8, 64, 195, 1170}; T = 4000, η = 0.3, K ∈ {8, 64, 256, 760}.
Smoke tests at T = 500 (outside the registered set; seen, no inference beyond the design fix above).
Predictions:
(H0) derivative check: relative error ≤ 10⁻⁵.
(H1) μ0 = 10⁻², K ≤ |F|/4: rms residual ≤ 0.01ρ, rms ε/s ≤ 0.05, alignment |Σ x0^{iγ} w|/Σ w within ±0.05 of the snapped value.
(H2) K ≥ 1.5|F| (T = 1000 runs): rms residual ≥ 0.05ρ for both μ0.
(H3) for μ0 = 10⁻² the final residual is nondecreasing in K within each run.
Reading: if (H1) holds in all three runs, no family of at most |F|/4 such special functions excludes a partial tower: the
other zeros absorb the transported resonance by moving a few percent of a spacing. (H2) is the control: the family does
see the change once it has more real equations than F has degrees of freedom, i.e. once it pins the zeros one by one.

### GH results (2026-12-14; outputs gh_1000_03.txt, gh_1000_01.txt, gh_4000_03.txt; runs exactly as registered)

|F| = 602, 768, 3083 for (T, η) = (1000, 0.3), (1000, 0.1), (4000, 0.3). Band alignment α := |Σ x0^{iγ} w|/Σ w after the
snap: 0.291, 0.126, 0.295 (zeta 0.059, 0.059, 0.002).
- (H0) right: 2.8·10⁻⁷, 2.8·10⁻⁷, 2.2·10⁻⁶.
- (H1) wrong. μ0 = 10⁻², K ≤ |F|/4; rms residual/ρ, rms ε/s, α:
  (1000, 0.3): K = 8: 9.1·10⁻⁵, 0.010, 0.256 (right); K = 32: 2.3·10⁻⁴, 0.020, 0.201 (α out by 0.090);
  K = 64: 1.7·10⁻², 0.056, 0.143 (all three out); K = 150: 0.24, 0.15, 0.189 (all three out).
  (1000, 0.1): K = 8: 8.1·10⁻⁵, 0.0045, 0.113; K = 64: 1.2·10⁻⁴, 0.013, 0.094 (both right).
  (4000, 0.3): K = 8: 2.1·10⁻⁴, 0.0062, 0.283 (right); K = 64: 2.6·10⁻⁴, 0.017, 0.229 (α out by 0.066);
  K = 256: 5.7·10⁻⁴, 0.034, 0.195 (α out by 0.100); K = 760: 0.14, 0.14, 0.219 (all three out).
  Residual and moves stay inside the bounds up to K = 32 (|F|/19), 64 (|F|/12), 256 (|F|/12) in the three runs. The alignment
  bound fails at η = 0.3 from K = 32 (T = 1000) and K = 64 (T = 4000) on: the fitted F gives up 0.07–0.15 of the 0.29.
- (H2) (1000, 0.1), K = 1170 = 1.52|F|: 0.217ρ for both μ0 (right). (1000, 0.3): the registered K = 900 is 1.495|F|, just
  under 1.5|F| = 903, so that run has no case under (H2); its residuals are 0.40ρ and 0.41ρ.
- (H3) right in all three runs.
- μ0 = 0: some runs stop early far from zero (K = 64 at (1000, 0.3): 0.204ρ after 16 iterations; K = 760 at (4000, 0.3):
  0.366ρ after 16) with max ε/s at the box; clipping stalls the step. Infeasibility verdicts of this optimizer are not reliable.
- Post-hoc reading (not registered; the registered reading assumed (H1)). A random A carries zeta's main terms,
  Tw_A(a/q) ≈ η M(a/q), M(a/q) = M(1) μ(q)/(φ(q)√(a/q)); aligned, A moves them to the alias, Tw_A(y·x0) = e^{−2πic} Tw_A(y).
  Treat F's x0-phases as free amplitudes; the least-squares change that cancels the demands −e^{−2πic} η M(y) at the aliases
  present in the first K constraints changes Σ_F x0^{iγ} w against the tower: Δα ≈ −η Σ_{y: (1, y·x0) ∈ K} (M(y)/Σ w)²
  (gh_erosion_posthoc.py, sha256 39c5a1cdf0f641ef…). Predicted/measured: (1000, 0.3) K = 8, 32, 64, 150: −0.019/−0.035,
  −0.071/−0.090, −0.076/−0.148, −0.116/−0.102; (1000, 0.1) K = 8, 64: −0.006/−0.013, −0.025/−0.032; (4000, 0.3) K = 8, 64,
  256, 760: −0.012/−0.012, −0.048/−0.066, −0.076/−0.100, −0.088/−0.076. Ratio measured/predicted 0.86–2.03.
  So the cheapest way to meet the family gives up part of the tower. Whether that is forced was not tested.

## DP: are zeta's alias values the dual prime sums of the explicit formula? (registered 2026-12-14, before the run)

Why: item 35 (r_prime.md §5, fact 2(b)) and GH treat Tw(y) for y > T/π as fixed by arithmetic because "the prime sum is
empty". Weil's explicit formula for h(u) = e(−uy) w(2πuy/T) also has the term Σ_n Λ(n) h(1/n)/n (it comes from the functional
equation), and for y > T/π that term is not empty: h(1/n) ≠ 0 for n ∈ [πy/T, 2πy/T].
Claim [derivation]: Tw(y) = P(y) + D(y) + (window and small terms), P(y) := −√y Σ_n Λ(n) e(−ny) w(2πny/T) (empty for y > T/π),
D(y) := −√y Σ_n (Λ(n)/n) e(−y/n) w(2πy/(nT)) (empty for y < T/(2π)).
Check: band [1000, 2000] of zeros_ref_10000.npy; y ∈ {1, 2, 0.5} (P side, control) and y ∈ {10⁴, 10⁶, 10⁸, 10¹⁰} (D side);
Λ by a sieve, prime powers included. Program dual_prime.py, sha256 a78a459d1fbf88f2…;
`python dual_prime.py zeros_ref_10000.npy 1000 1,2,0.5,1e4,1e6,1e8,1e10 dp_1000.txt`.
Predictions: (DP0) y ∈ {1, 2, 0.5}: |Tw − P| ≤ 0.05 |Tw| (the window term is about 3π²/T = 3% of a main term).
(DP1) y ≥ 10⁴: |Tw − D| ≤ 0.1 |Tw| + 1, while |Tw − P| = |Tw| (P is empty).
Reading: if (DP1) holds, the alias values are prime sums over n ≈ 2πy/T with a slowly turning phase e(−y/n). Under RH their
size is bounded only trivially: by parts against ψ(u) − u = O(√u log²u) the bound is ≍ T^{3/2} log² T, larger than the trivial
Σ w ≍ T log T, and expanding ψ(u) − u in zeros gives back Tw(y) itself. Then fact 2(b) and corollary 3 of item 35 (no full
alignment at x0) are numerical facts about zeta's primes near 2πx0/T, not consequences of RH or GRH, and the alias
constraints of GH are not provable inputs.

### DP results (2026-12-14; output dp_1000.txt; run as registered)

Band [1000, 2000]: 868 zeros, ρ = 15.43; sieve to 6.28·10⁷.
- (DP0) right: y = 1, 2, 0.5: Tw = −61.066, −41.297, +81.970; |Tw − P| = 0.076, 0.108, 0.059 (0.1–0.3% of |Tw|).
- (DP1) right: y = 10⁴, 10⁶, 10⁸, 10¹⁰: |Tw| = 8.504, 3.484, 5.610, 5.220; |D| = 8.540, 3.514, 5.706, 5.447;
  |Tw − D| = 0.218, 0.122, 0.286, 0.238 (2.6–5.1% of |Tw|); P is empty there, so |Tw − P| = |Tw|.
- Reading (as registered): zeta's alias value at y = x0 is the dual prime sum over n ∈ [πx0/T, 2πx0/T] (for x0 = 10¹⁰,
  T = 1000: primes in [3.1·10⁷, 6.3·10⁷]). Fact 2(b) of item 35 had the wrong reason (it kept only the Λ(n)h(n) side);
  its conclusion "no main term" stands (the phase e(−y/n) turns slowly, the smooth part integrates to ≈ 0), but the value
  is not known from RH: it is a short-interval statement about primes near 2πx0/T. Corollary 3 of item 35 and the alias
  constraints of GH (and GA) are therefore numerical facts about zeta's primes, not provable inputs.
- Erratum (2026-12-14, after the run): in the DP registration the RH bound should read ≍ T^{3/2} log²(x0/T) (the sum runs over n ≈ 2πy/T), not log² T; the reading is unchanged. Item 36 of r_prime.md has the corrected form.

## RT: where does a tower sit in Montgomery's pair correlation? (registered 2026-12-14, before the run)

Why (user, 12-14 local: "先做 Rodgers–Tao"). Rodgers–Tao (arXiv 1801.05914 v5, §9, read 12-14): from Λ < 0 the zero dynamics
∂_t x_k = 2 Σ′_{j≠k} 1/(x_k − x_j) on Λ < t ≤ 0 gives (their Prop. 8.43, eq. (93)) x_{j+1}(0) − x_j(0) = (4π + o(1))/log T
for a fraction 1 − o(1) of j ∈ [T log T, 2T log T] (x_j = 2γ_j): a crystal at the mean spacing. This contradicts Conrey,
Ghosh, Goldston, Gonek, Heath-Brown (their ref. [7], RH): for every λ > 0.77 a proportion c(λ) > 0 of gaps is ≤ λ times the
mean spacing. A crystal at the mean spacing is visible to pair correlation in |α| < 1. Question: where does a tower sit?
Claim [derivation]: let F_B(α) := (1/n_B) Σ_{γ,γ'∈B} e^{iαL(γ−γ')} w(γ − γ'), w(u) = 4/(4+u²), L := log(T_c/2π) (band
centre T_c). A subset A of density η on δ(ℤ + c), δ = 2π/log x0, adds at α_0 := log x0/L the excess
  ΔF(α) ≈ η² [L e^{−2|β|} − (1 − |β|/L)₊],  β := (α − α_0) L,
so ΔF(α_0) ≈ η²(L − 1) (the −1 is the GUE hole at short distances) with full width at half maximum ≈ 0.08–0.10 in α; the
same at 2α_0 (A is aligned at x0² too); nothing at α_0/2 (at √x0 the signs (−1)^{k−k′} cancel); and on 0 < α < 1 only
the small change caused by moving A by ≤ δ/2.
Check: band (5000, 9998] of zeros_ref_10000.npy, x0 = 10¹⁰ (α_0 ≈ 3.25), η ∈ {0.2, 0.4}, snap rule and seed as in GH.
Program rt_paircorr.py, sha256 26be630bfdca91c3…; `python rt_paircorr.py zeros_ref_10000.npy 5000 9998 1e10 0.2,0.4 rt_out.txt`.
Predictions:
(RT0) zeta: F_B ∈ [0.8, 1.2] on [1.3, 7] away from α_0 and 2α_0 (±0.3); |F_B − (α + L e^{−2αL})| ≤ 0.15 on [0.3, 0.9].
(RT1) ΔF(α_0) = η_A²(L − 1)(1 ± 0.3), η_A the realised fraction.
(RT2) the FWHM of ΔF around α_0 lies in [0.045, 0.135].
(RT3) ΔF(2α_0)/ΔF(α_0) ∈ [0.6, 1.4]; |ΔF(α_0/2)| ≤ 0.1.
(RT4) max |ΔF| on [0.3, 0.95] ≤ 0.08.
Reading: if (RT1)–(RT4) hold, a tower is a spike of height ≈ η² log T and width ≍ 1/log T in F at α_0 = log x0/log T,
which is in [2, 4] for the tower range T ∈ [x0^{1/4}, x0^{1/2}], and is invisible where pair correlation is proven (|α| < 1).
A pointwise bound F(α_0) ≤ C would force η ≲ (C/log T)^{1/2}, the critical size; averaged bounds (Montgomery 1973:
∫_b^{b+1} F(α) dα ≪ 1) do not see it, since the spike carries mass ≈ η².

### RT results (2026-12-14; output rt_out.txt, arrays rt_F_zeta.npz, rt_F_eta0.2.npz, rt_F_eta0.4.npz; run as registered)

Band (5000, 9998]: 5620 zeros, L = 7.0846, α_0 = 3.2501.
- (RT0) right: zeta, F_B on [1.3, 7] away from α_0, 2α_0: min 0.945, max 1.074, mean 1.007; on [0.3, 0.9]
  max |F_B − (α + L e^{−2αL})| = 0.046. F_B(α_0) = 1.000, F_B(2α_0) = 0.995, F_B(α_0/2) = 1.025.
- (RT1) right: η_A = 0.196: ΔF(α_0) = 0.269 (predicted η_A²(L − 1) = 0.234, ratio 1.15); η_A = 0.391: 0.959 (0.930, 1.03).
- (RT2) right: FWHM 0.0895 and 0.0865 (refined estimate 0.082, plain ln 2/L = 0.098).
- (RT3) right: ΔF(2α_0) = 0.236 and 0.956 (ratios 0.88, 1.00); ΔF(α_0/2) = −0.007 and −0.012.
- (RT4) right: max |ΔF| on [0.3, 0.95] = 0.011 and 0.021. Largest ΔF on [1.3, 7] away from α_0, 2α_0: +0.050, +0.063.
- Reading (as registered): a tower is a spike of F at α_0 = log x0/L of height ≈ η²(L − 1) and width ≈ 0.09 ≍ 1/L, repeated
  at 2α_0; it leaves |α| < 1 untouched to 0.02. Rodgers–Tao's contradiction works because their bad structure (a crystal at
  the mean spacing) lives in |α| < 1; a tower does not.

## FP: can linear statistics at x0 see the inter-band S-phase? (registered 2026-12-14, before the run)

Why (user, 12-14 local: "先查带间相位"). converse.md (Round 25): S(N)/N ≈ 2 Re Σ_m e^{−iπ/2} w_m B_m(N/2)², B_m(x) :=
Σ_{γ ∈ band m} x^{iγ}; the task needs the S-phases 2θ_m − π/2 (θ_m := arg B_m(x0)) not to agree across many bands. Question:
which provable statements involving zeros of different heights constrain θ_m − θ_{m′}? Every such statement found is either
linear in the zero measure at a point (explicit formula, positivity of the prime measure, Landau–Gonek, prime counts near x0)
or an average (mean values, pair correlation, moments). Claim [derivation]: a linear statistic at x0 sees Σ_m c_m B_m(x0); with
θ_m ∈ {θ, θ + π} the S-phases agree while the linear sum can cancel; with θ_m ∈ {θ, θ + π/2} (alt) the S-phases alternate while
the linear sum stays large. For aligned bands the S-phase coherence is the linear sum at x0² (Σ x0^{2iγ}): an alias.
Check: three full-lattice worlds (Theorem B's lattice, bands of ratio √2 as in alt_phase_world.py): same (c = 1/8), alt
(1/8, 3/8 alternating), flip (1/8, 5/8 alternating). Program flip_phase_world.py, sha256 e0a4acfd1881d876… (uses spectrum()
of alt_phase_world.py, sha256 a684acc2d4b9eacc…); `python flip_phase_world.py 1e8 1e9 > fp_out.txt`.
Reported: S(N0)/N0 (exact pair formula), Λ1 = |Σ x0^{iγ}|/M, Λ2 = |Σ x0^{2iγ}|/M, D(h) = ψ(x0+h) − ψ(x0−h) − 2h for
h = x0/τ, τ = T_a, √(T_a T_b), T_b/2 (units √x0 log x0).
Predictions:
(FP0) identities (code check): Λ1 = Λ2 = 1 in same; Λ2 = 1 in flip; Λ1(flip) = Λ2(alt) = |E − O|/M ≤ 0.1, E, O the zero counts
of even and odd bands (from the band split: ≈ 0.080 at 10⁸, ≈ 0.039 at 10⁹); Λ1(alt) = √(E² + O²)/M ∈ [0.69, 0.73].
(FP1) S_flip/S_same ∈ [0.7, 1.3] at N0 = 10⁸ and 10⁹ (converse.md: S_alt/S_same = −0.126, −0.014).
(FP2) |D_flip| ≤ 0.6 |D_same| at each of the three τ.
Reading: if (FP1) and (FP2) hold, the inter-band S-phase is invisible to linear statistics at x0: flip keeps S and cuts the linear
sum at x0 by an order of magnitude; alt keeps the linear sum and kills S. Then no linear cross-height statement at x0 can
constrain the S-phases, and for aligned bands their coherence is the linear alias tower at x0², from zeros of height ≤ x0^{1/2}.

### FP results (2026-12-14; output fp_out.txt; run as registered)

| N0 | world | S(N0)/N0 | Λ1 | Λ2 | D at τ = T_a, √(T_a T_b), T_b/2 (units √x0 log x0) |
|---|---|---|---|---|---|
| 10⁸ | same | 104.87 | 1.000 | 1.000 | −0.312, −0.678, −0.619 |
| 10⁸ | alt | −13.25 | 0.709 | 0.081 | +0.036, +0.001, +0.030 |
| 10⁸ | flip | 77.07 | 0.081 | 1.000 | +0.040, +0.002, +0.031 |
| 10⁹ | same | 161.18 | 1.000 | 1.000 | −0.247, −0.696, −0.654 |
| 10⁹ | alt | −2.24 | 0.708 | 0.039 | +0.053, −0.039, −0.033 |
| 10⁹ | flip | 131.93 | 0.039 | 1.000 | +0.054, −0.039, −0.033 |
- (FP0) right: the identities hold; Λ1(flip) = Λ2(alt) = 0.081 and 0.039; Λ1(alt) = 0.709, 0.708.
- (FP1) right: S_flip/S_same = 0.735 and 0.819 (the boundary terms shrink with N0); S_alt/S_same = −0.126, −0.014 (as in
  converse.md).
- (FP2) right: |D_flip|/|D_same| = 0.13, 0.003, 0.05 (10⁸) and 0.22, 0.06, 0.05 (10⁹).
- Reading (as registered): linear statistics at x0, including prime counts in intervals centred at x0, do not see the
  inter-band S-phase: alt and flip have nearly the same D, while S keeps 74–82% of "same" in flip and vanishes in alt.
  What follows S is Λ2, the linear sum at x0². In prime terms the "same" world lacks ≈ 0.68 √x0 log x0 of prime weight in
  [x0 − h, x0 + h] at every scale h = x0/τ, a hole centred at x0 across scales; flip and alt cancel it scale by scale.

### Head-only climbs: final analysis (2026-12-14; hc_800_20_zeta and hc_800_20_rand finished 18:44; output hc_final_an.txt)
- Random tail: M_K = 0.1546 ± 0.0068 (399), 0.1109 ± 0.0094 (800, now with all windows), 0.0968 ± 0.0207 (1500; the CMA-ES
  point has no value there); scales s_u 0.490, 0.388, 0.342, s_c 0.215, 0.193, 0.131.
- Zeta tail: G_K = 0.0542 ± 0.0304, 0.0564 ± 0.0440, 0.0399 ± 0.0293; best ends 0.284, 0.271, 0.258 against CMA-ES 0.209,
  0.156, 0.135.
- Readings (registered rule): every value below s_u; 1500 against 399 falls or is within noise in both tails; verdict: no
  sign of a low-frequency obstacle at K ≤ 1500. Same as the preview.
- Predictions (as in the preview, now final): M_K in 0.05–0.15: 399 slightly above (0.155), 800 and 1500 inside; below s_c:
  right; falling: right; G_K ≤ 0.1 and falling: right within noise; CMA-ES and ascents within 0.02: right for the random
  tail at 399 and 800, no CMA value at 1500, wrong for the zeta tail; best end's excess mostly below r = 0.5: wrong.

### 注册：满格子 W_N 的 Montgomery 函数（2026-12-14，先于运行；脚本 fwn_check.py；用户清单第 (2) 条）
- 对象：barrier_theorem.md §3 的 Π_N：γ_k = δ(k + 1/8)，δ = 2π/L，L = log(N/2)，k = k₀, …, k₀ + M − 1，T_a = N^{1/4}。
  取 T ∈ {√(T_a T_b), T_b}，K = #{γ_k ≤ T}。零点到 T 是一段连续格点，所以
  𝓕(x,T) = Σ_{|m|<K} (K − |m|) cos(mδ log x) · 4/(4 + δ²m²) 是精确值；F(α) := 𝓕(T^α, T) / ((T/2π) log T)。
  N = 10⁸, 10¹⁰, 10¹²；α ∈ {0.05, 0.1, 0.25, 0.5, 0.75, 0.9, 0.95}。
- 对照：ζ 的前 10142 个零点（zeros_ref_10000.npy，T = 9998.85），同一 F(α)，全部零点对直接求和。
- 预测（Poisson 求和 Σ_m w(δm) e^{imθ} = L Σ_j e^{−2|jL − log x|}，w(u) = 4/(4+u²)）：
  (FW1) F_{W_N}(α) 与 pred(α) := (1 − T_a/T) β² log T · [T^{−2α} + 4T^{2α}/N²]（β = L/log T）在 pred ≥ 0.01 处相对误差
  ≤ 5%，其余处 |F − pred| ≤ 0.01。
  (FW2) α ∈ [0.5, 0.95] 上 F_{W_N}(α) ≤ 0.05（三个 N 都如此）；α ≥ 0.25 时 |F − pred| ≤ 0.02，即没有 α 项。
  (FW3) ζ：F(α) − T^{−2α} log T 在 α ∈ [0.25, 0.95] 上递增，α = 0.5 处 ≥ 0.15（T ≈ 10⁴ 的有限高度修正大，不和 α 逐点比）。
- 判读规则：FW1、FW2 都对 ⟹ 第 (2) 条对满格子成立（数值）；FW2 错 ⟹ 第 (2) 条不成立，先查原因再往下做。

### 注册：lattice-GUE 带的正性门槛与集中（2026-12-14，先于运行；由 fork 2 执行；用户关于障碍定理的补充 (3)）
- 对象：NOTES.md Round 7 的 lattice-GUE 零点（discrete_world.py 的生成方式），N = 10⁶, 10⁷，n = M 个零点，T = 最高零点。
- 预测（用户给的量级）：
  (LG1) 在 x ∈ [x₀, N] 且 dist(log x, L·ℤ) ≥ 1 的范围内，max |Σ_γ x^{iγ}|² / (n log n) ∈ [0.3, 3]；
  (LG2) Y ∈ [N − x₀, N] 上 |Σ_ρ Y^ρ/ρ| / √N ∈ [0.1, 3]（满格子在这里只有 O(N^{1/4} L)）；
  (LG3) 使 2x^{−1/2}|Σ_γ x^{iγ}| ≤ 1 在 dist(log x, L·ℤ) ≥ 1 的 x ≥ x₀ 上都成立的最小 x₀ 满足 x₀/(n log n) ∈ [0.5, 5]
  （Round 7 记录的 x0：10⁷ 时 3.0，10⁸ 时 2.8）。
- 判读规则：LG1–LG3 都对 ⟹ 用户的量级对；任一项偏出一个数量级 ⟹ 在报告里写明实际值，§6 的修订按实际值写。

### FW 结果（2026-12-14；输出 fwn_out.txt；fwn_check.py sha 72bff7cd5af17bd4；按注册运行，10.6 s）

| N | T | β | F(0.25) | F(0.5) | F(0.75) | F(0.95) | max_{α≥0.25} (F − pred) |
|---|---|---|---|---|---|---|---|
| 10⁸ | 293 | 3.12 | 2.158 | 0.134 | 0.0117 | 0.0037 | +0.029 |
| 10⁸ | 860 = T_b | 2.62 | 1.409 | 0.0498 | 0.0026 | 0.0008 | +0.0071 |
| 10¹⁰ | 1417 | 3.08 | 1.424 | 0.0392 | 0.0017 | 0.0005 | +0.0059 |
| 10¹⁰ | 6349 = T_b | 2.55 | 0.680 | 0.0087 | 0.0002 | 0.00007 | +0.0008 |
| 10¹² | 7143 | 3.04 | 0.833 | 0.0101 | 0.0002 | 0.00008 | +0.0009 |
| 10¹² | 51018 = T_b | 2.49 | 0.291 | 0.0013 | 0.00001 | 0.000007 | +0.00007 |
| ζ（10142 个零点） | 9999 | — | 0.261 | 0.478 | 0.695 | 0.722 | F − T^{−2α} log T = 0.169, 0.477, 0.695, 0.722 |

- (FW1) pred ≥ 0.01 的 21 处里 20 处相对误差 ≤ 5%（最大 4.2%）；N = 10⁸、T = 293、α = 0.5 处 +7.9%（绝对 +0.0098）：错一处。
  绝对误差部分（其余处 ≤ 0.01）对，最大 0.0044。
- (FW2) N = 10⁸、T = 293 处错两条：F(0.5) = 0.134 > 0.05（其中 β²T^{−2α} log T 项本身是 0.124，定阈值时没算 β² ≈ 9.7）；
  α = 0.25 处 F − pred = 0.029 > 0.02。其余五组 (N, T) 都对。
- (FW3) α = 0.5 处 0.477 ≥ 0.15 对；递增到 α = 0.9，0.9 → 0.95 持平（0.7229 → 0.7224），按字面错一处。
- 两处偏差的来源：F − pred 全为正，N = 10⁸ 时 ≤ 0.03，N = 10¹² 时 ≤ 7·10⁻⁵。这是有限格点段的端点项，预测里漏了。
  [定理] 记 θ = δ log x = 2πα/β，则 |𝓕(x,T) − K L Σ_j e^{−2|jL − log x|}| ≤ 2L²/π² + 3L/(π |sin(πα/β)|)。
  证明：𝓕 = K Σ_{m∈ℤ} w(δm)e^{imθ} − K Σ_{|m|≥K} w(δm)e^{imθ} − Σ_{|m|<K} |m| w(δm) e^{imθ}。第一项用 Poisson；
  第二项 ≤ 2K Σ_{m≥K} 4/(δ²m²) ≤ 8/δ² = 2L²/π²；第三项中 a_m = m w(δm) 在 m = 2/δ 处取最大 1/δ，变差 ≤ 2/δ，
  Abel 求和配 |Σ_{m≤M} e^{imθ}| ≤ 1/|sin(θ/2)|，得 ≤ 2·3/(δ|sin(θ/2)|)。∎ 归一化后 |F − pred| ≪ L/T + 1/(αT)。
- 判读（按注册规则）：FW2 错，所以先查原因。原因已查明：一是 pred 本身里的 β²T^{−2α} log T，它对固定 α > 0 趋于 0；
  二是上面的端点项，它 ≪ L/T + 1/(αT)。二者都不是 α 项。满格子上 F − pred ≤ 0.03，而 ζ 的 F − T^{−2α} log T 为 0.17–0.72，
  且前者随 N 下降三个数量级以上。第 (2) 条对满格子成立，依据是上面的定理（见 r_prime.md 第 43 条），不是 FW2。
- 更正（同日）：上面定理第二项的界应为 2K Σ_{m≥K} 4/(δ²m²) ≤ 8K/(δ²(K−1)) ≤ 16/δ² = 4L²/π²（K ≥ 2），
  所以定理右端是 4L²/π² + 3L/(π |sin(πα/β)|)；结论 |F − pred| ≪ L/T + 1/(αT) 不变。
- 更正（同日）：LG3 里的"Round 7 记录的 x0（3.0、2.8）"应为 NOTES.md Round 6 表（Wigner 间隔吸附到格点的连续世界）的 x0；
  Round 7 的 lattice-GUE 没有单独列 x0。预测区间不变。

### LG 结果（2026-12-14；fork 2 按注册运行；脚本 lg_check.py，已复制到项目，sha ab95cb9dd5e69c7f；seed 1，与 Round 7 同一世界）
- 连续模型 S/N = 4.706（10⁶）、8.391（10⁷），与 Round 7 记录一致，说明零点就是 Round 7 那一组。

| N | n | T | x₀（去掉 dist(log x, Lℤ) < 1 的窗口） | LG3: x₀/(n log n) | LG1: max |Σ|²/(n log n) | LG2: max |Σ_ρ Y^ρ/ρ|/√N |
|---|---|---|---|---|---|---|
| 10⁶ | 318 | 571 | 4367 | 2.38 | 1.16 | 0.268 |
| 10⁷ | 1006 | 1423 | 1.712·10⁴ | 2.46 | 1.06 | 0.284 |

- (LG1) [0.3, 3]：对。(LG2) [0.1, 3]：对。(LG3) [0.5, 5]：对。三条都对，按判读规则：用户的量级对。
- 不去窗口时 x₀ = 4366、1.711·10⁴，几乎不变：正性的约束来自小 x，不来自对齐窗口。
- 登记外的诊断量（未预先登记，只作核对）：窗口均值 |Σ|² 与离散 sine 核的精确方差 Σ_k min(ρ_k, ‖log x/L‖) 之比 0.76–1.51（10⁶）、
  0.90–1.31（10⁷）；用户的式子 n·min(1, log x/log T) 在 θ = log x/L > ½ 一侧只有实测的 0.17–0.45 倍之外（偏大），θ ≤ ½ 一侧偏小；
  S₀₁/N = 0.0012、−0.0042，与分部积分的边界项一致到三位；主项公式 (1/6π)[log³(t/2π)]_{T_a}^{T_b} 与精确 S/N 之比 0.97、0.99。
- 更正（同日，主会话）：上一行"只有实测的 0.17–0.45 倍之外（偏大）"措辞有误，应为"实测只有用户式子的 0.17–0.45 倍（用户式子偏大）"。

### 注册：看不见的倾斜（2026-12-14，先于运行；脚本 hidden_lean.py；用户问"直塔会不会其实有歪但注意不到"）
- 对象：barrier_theorem.md §3 的满格子 W_N，N = 10⁸（L = 17.73，T_a = 100，T_b = 860，M = 2144）。倾斜：第 k 个零点改为
  γ_k = 2π(k + 1/8)/(L + u_k)，u_k = ε·log(γ_k⁰/T_a)/ℓ，γ_k⁰ = δ(k + 1/8)，ℓ = log(T_b/T_a)；于是高度 γ 附近的一段在 x0·e^{u(γ)} 处对齐，
  对齐点随 log 高度线性移动，总移动 ε。ε ∈ {0, 0.05, 0.15, 0.5}。
- 量：(a) F(x0 e^u, T_b) 的剖面（|γ − γ′| ≤ 120 的对精确求和），峰顶、10% 高度处底座中心、峰值；(b) S(N′)/N′ 在 N′ = N e^v、v ∈ [−0.01, ε + 0.02] 上的
  扫描（model_world.s_over_n 同一公式：2 Re Σ_{j,k} Γ(ρ_j)Γ(ρ_k)/Γ(ρ_j + ρ_k + 1) N′^{i(γ_j+γ_k)}；按 γ_j + γ_k 分箱，箱宽 0.01，再对 v 直接求和）。
- 预测（驻相估计：相干的 log 高度窗口 ≈ √(π ℓ/(γ ε))，故 S_max(ε)/S_max(0) ≈ min(1, √(π/(T_a ε ℓ)))）：
  (LT1) ε = 0：max S/N = 104.9 ± 0.5，位于 v = 0（与 barrier_theorem.md §5 的 104.87 一致）。
  (LT2) S_max(ε)/S_max(0) 预言 0.54、0.31、0.17（ε = 0.05、0.15、0.5），各落在预言值的 [1/1.6, 1.6] 倍内。
  (LT3) F：峰值相对 ε = 0 的变化 ≤ 5%（0.05）、≤ 15%（0.15）；倾斜 |峰顶 − 底座中心| ≤ 0.02（0.05）、≤ 0.06（0.15）；ε = 0.5 时倾斜 ≥ 0.05。
  (LT4) S 的峰位 v* ∈ [0, ε + 0.01]。
- 判读规则：LT1–LT3 都对 ⟹ 在 W_N（10⁸）上，F 几乎看不出的倾斜已把 S 压到驻相估计的比例；所需倾斜 ≈ 6.5ℓ/T_a 随 N 增大而趋于 0（论证），
  即越往高处，F 越看不见、S 越在乎。LT2 偏出 ⟹ 驻相估计的系数不对，如实记，结论只按实测比例写。

### 看不见的倾斜：结果（2026-12-14；输出 hidden_lean_out.txt、hidden_lean.png；hidden_lean.py sha 2176d751c527a48d；按注册运行，41 s）
- 校验：ε = 0 时分箱求和在 v = 0 给 104.875，与 model_world.s_over_n（104.875）和 barrier_theorem.md §5 的 104.87 一致。

| ε | F 峰值 / ε=0 | F 峰顶 u | 底座中心 | 倾斜 | max S(N′)/N′ | 峰位 v* | 比值 | 驻相预言 |
|---|---|---|---|---|---|---|---|---|
| 0 | 1.000 | 0.000 | 0.000 | 0.000 | 104.87 | 0.0000 | 1.000 | 1 |
| 0.05 | 0.994 | +0.060 | +0.060 | 0.000 | 37.45 | +0.0480 | 0.357 | 0.540 |
| 0.15 | 0.964 | +0.180 | +0.170 | +0.010 | 29.42 | +0.1132 | 0.281 | 0.312 |
| 0.5 | 0.862 | +0.610 | +0.570 | +0.040 | 20.31 | +0.3060 | 0.194 | 0.171 |

- (LT1) 对。(LT2) 三个比值都在预言值的 [1/1.6, 1.6] 倍内：对；ε = 0.05 的 0.357 贴近下限 0.338，实际比估计降得快。
  (LT3) ε = 0.05、0.15 两项对；ε = 0.5 时倾斜 0.040 < 0.05：错一处，倾斜比预言更小。(LT4) 对。
- 判读：LT3 错的是"ε = 0.5 时看得出倾斜"那一项，不是核心项。核心结论成立：ε = 0.05（对齐点在整段带上移动 5%）时，F 峰值只变 0.6%、
  倾斜为 0，剖面只是整体平移 0.06；S 在任何单个 N 上的峰从 104.9 降到 37.5，约等于一个二进带的量（(L²/2π) log 2 ≈ 35）。
  F 把对齐点的移动看成一座平移了的直塔，看不出歪；S 看到的是各带叠不起来。

### 注册：小倾斜（2026-12-14，先于运行；脚本 hidden_lean2.py；用户提出 ε ∈ {0.005, 0.01, 0.02, 0.03} 与两条预测）
- 对象同"看不见的倾斜"（W_N，N = 10⁸，u_k = ε log(γ_k⁰/T_a)/ℓ）。ε ∈ {0, 0.005, 0.01, 0.02, 0.03, 0.05}；0.05 用来复核上一轮的 F 峰高。
- F 的算法改正：上一轮 F 只算到 |γ − γ′| ≤ 120，峰位在 0.01 的网格上取，F 的峰是尖点，所以峰高有约 1% 的网格误差；ε = 0.05 的"只变 0.6%"
  不可靠。本轮用全部零点对（按 d = γ − γ′ 分箱，箱宽 10⁻³），先在 0.01 网格上找峰，再在峰两侧 ±0.02 内用 5·10⁻⁵ 的网格取最大值。
  S 的扫描步长改为 5·10⁻⁵。
- 两组预测（并列登记，数据定对错）：
  (U，用户) S：ε = 0.005、0.01（在 ε* ≈ log(T_b/T_a)/T_a ≈ 0.02–0.03 以下）max S/N 接近 105，在 0.02–0.03 开始下降。F：四个 ε 的峰高变化都 < 10⁻³。
  (M，主会话) S：模型 S_max(ε)/S_max(0) = max_v ℓ⁻¹ ∫_0^ℓ cos(2T_a e^λ (v − ελ/ℓ)) dλ（各 log 高度均匀贡献，对齐点随 log 高度线性移动），
  它对上一轮 ε = 0.05、0.15、0.5 给 0.352、0.263、0.177，实测 0.357、0.281、0.194。本轮预言 0.69、0.43、0.59、0.56（ε = 0.005、0.01、0.02、0.03），
  各 ±0.08；即下降从 ε ≈ ℓ/T_b ≈ 0.004 就开始（最高带的相干宽度 1/(2T_b) 最窄，最先失相），ε* ≈ ℓ/(T_a log 2) ≈ 0.031 是最低带也失相、
  叠加完全破坏的位置，不是起点。F：w 有 4/d² 的长尾，F 的峰是尖点，峰高变化对 ε 是一次的，≈ cε，c ∈ [0.12, 0.5]
  （上一轮 ε = 0.15、0.5 实测 c ≈ 0.24、0.28），故 ε ≥ 0.01 时变化 ≥ 1.2·10⁻³，与 (U) 的 < 10⁻³ 相反；ε = 0.005 时 [6·10⁻⁴, 2.5·10⁻³]，未必能分。
- 判读规则：S 的四个比值落在 (M) 的 ±0.08 内且 ε = 0.005、0.01 的比值 ≤ 0.8 ⟹ (M) 对、(U) 的"ε* 以下接近 105"错；若 ε = 0.005、0.01 的比值都 ≥ 0.95
  ⟹ (U) 对、(M) 错。F：ε = 0.01、0.02、0.03 的变化都 ≥ 10⁻³ ⟹ (M) 对；都 < 10⁻³ ⟹ (U) 对；其余为混合，如实写。

### 小倾斜：结果（2026-12-14；输出 hidden_lean2_out.txt、hidden_lean2.png；202 s）
- 脚本：登记后首次运行 sha f722fd304ef102f2；之后只加算 ε = 0.15、0.5 的复核并改图例字形（sha a151bc315b985eb9），ε ≤ 0.05 的数两次逐位相同。
- 校验：ε = 0 时分箱的 F(x0) = 37566.0331，与逐对精确求和相同。

| ε | F 峰高下降 | F 峰位 u | max S(N′)/N′ | 比值 | (M) |
|---|---|---|---|---|---|
| 0 | 0 | 0 | 104.875 | 1.000 | 1.000 |
| 0.005 | −1.4·10⁻⁴ | 0.0058 | 74.02 | 0.706 | 0.692 |
| 0.01 | 8.0·10⁻⁵ | 0.0116 | 46.48 | 0.443 | 0.428 |
| 0.02 | 1.48·10⁻³ | 0.0232 | 63.60 | 0.606 | 0.594 |
| 0.03 | 3.90·10⁻³ | 0.0349 | 57.93 | 0.552 | 0.560 |
| 0.05 | 1.02·10⁻² | 0.0594 | 37.45 | 0.357 | 0.352 |
| 0.15（复核） | 4.24·10⁻² | 0.1796 | 29.42 | 0.281 | 0.263 |
| 0.5（复核） | 0.143 | 0.6122 | 20.31 | 0.194 | 0.177 |

- S：四个登记比值都在 (M) 的 ±0.08 内（最大偏差 0.015），ε = 0.005、0.01 的比值 0.706、0.443 ≤ 0.8 ⟹ 按规则 (M) 对，(U) 的"ε* 以下接近 105"错。
  比值随 ε 不单调（0.01 处低，0.02 处回升），模型同样给出。
- F：(U) 的 < 10⁻³ 在 ε = 0.005、0.01 对，在 0.02、0.03 错；(M) 的一次律 cε（c ∈ [0.12, 0.5]）在 0.005、0.01、0.02 错（实测在带下方），
  只在 0.03 落在带内。按规则判混合。实测是二阶：ε = 0.02–0.05 时下降 ≈ 4ε²，ε ≳ 0.1 转为 ≈ 0.28ε；ε ≤ 0.01 时 |变化| ≤ 1.4·10⁻⁴。
- 更正上一轮"看不见的倾斜"：那里 F 只算 |d| ≤ 120 的零点对、峰位取在 0.01 的网格上，ε = 0.05、0.15、0.5 记的下降 0.56%、3.64%、13.8% 不准，
  精确值 1.02%、4.24%、14.3%。上一轮 LT3 的前两项（≤ 5%、≤ 15%）按精确值仍然对。
- 判读：S 的起点由最高带决定（ε_on ≍ ℓ/T_b = 0.0025），ε* ≍ ℓ/(T_a log 2) = 0.031 是最低带也失相、叠加完全破坏的位置。F 要 O(1) 的变化需 ε ≍ 1。
  两种分辨率之比在起点上约 400（≍ T_b/log N），在完成阈值上约 30（≍ T_a/log N）。

### 注册：只有中段偏移的塔（2026-12-14，先于运行；脚本 mid_offset.py；用户问"塔自己中间部分会有偏移吗"）
- 对象：W_N，N = 10⁸。λ := log(γ⁰/T_a) ∈ [0, ℓ]。只让中间三分之一（λ ∈ [ℓ/3, 2ℓ/3]）的对齐点移动：u(λ) = Δ sin²(π(λ − ℓ/3)/(ℓ/3))，
  其余 u = 0；γ_k = 2π(k + 1/8)/(L + u_k)。Δ ∈ {0.02, 0.6}。
- 量：F(x0 e^u, T_b)（全部零点对，分箱 10⁻³ 带一阶修正，u 网格 0.005），截面中点 s(h)（h = 0.10 … 0.95，含峰的连通段的中点），峰高相对 Δ = 0
  的变化；S(N′)/N′ 在 v ∈ [−0.01, Δ + 0.02]、步长 5·10⁻⁵ 上的最大值与位置。
- 预测：
  (MO1) S：模型 max_v ℓ⁻¹ ∫ cos(2T_a e^λ (v − u(λ))) dλ 给比值 0.710（Δ = 0.02）、0.665（Δ = 0.6），峰位都在 v ≈ 0；实测各在 ±0.05 内，|v*| ≤ 0.002。
  （模型在 Δ ≥ 0.005 时都在 0.66–0.75：中段三分之一退出叠加，上下两段仍在 x0 处叠合。）
  (MO2) F，Δ = 0.02：峰高变化 < 10⁻³；截面中点的弯曲 max_h |s(h) − s(0.95)| < 0.005（看不出）。
  (MO3) F，Δ = 0.6：峰顶仍在 |u| ≤ 0.05（最重的上段对齐在 0）；中段水平 h ∈ [0.2, 0.7] 上 s(h) − s(0.95) 的最大值 ≥ 0.08，偏向 +Δ（看得出）。
- 判读规则：MO1–MO3 都对 ⟹ 中段偏移可以只在 S 里出现（Δ = 0.02）或也在 F 的截面中点上出现（Δ = 0.6），S 的损失都约为中段的份额；
  任一项错，如实记，按实测改写结论。

### 只有中段偏移的塔：结果（2026-12-14；输出 mid_offset_out.txt、mid_offset.png；mid_offset.py sha 75de1b95971d2a7b；按注册运行，108 s）

| Δ | F 峰高下降 | 峰顶 u | 截面中点：中段最大偏移（h） | 底座（h = 0.1） | max S/N′ | v* | 比值 | 模型 |
|---|---|---|---|---|---|---|---|---|
| 0 | 0 | 0 | 0 | 0 | 104.87 | 0 | 1.000 | 1.000 |
| 0.02 | 0.030 | −0.0001 | +0.005（0.70） | +0.002 | 74.79 | +0.00005 | 0.713 | 0.710 |
| 0.6 | 0.251 | −0.0001 | −0.055（0.20） | −0.040 | 67.92 | +0.00005 | 0.648 | 0.665 |

- (MO1) 对：两个比值都在模型 ±0.05 内，峰位 |v*| ≤ 0.002。
- (MO2) 错：峰高降了 3.0%（预言 < 10⁻³）；截面中点弯曲 0.005，等于网格步长，按字面不满足 < 0.005。
- (MO3) 一半对：峰顶在 −0.0001（|u| ≤ 0.05，对）；中段偏移是 −0.055，方向与预言相反、大小不到 0.08，错。
- 错因（事后分析，下一条记录里核过）：一段零点在 F、S 里表现出来的对齐点，不是放置位置 u(λ)，而是相邻零点同相相加的位置 u_eff = u + du/dλ
  （局部间距 2π/(L + u + du/dλ)；相位 γ(v − u(γ)) 在 γ 上驻定于 v = u + du/dλ）。线性漂移 u = ελ/ℓ 时 u_eff = ε(λ + 1)/ℓ，按 e^λ 加权给整带峰位 ≈ 1.13ε，
  与"小倾斜"里实测的 1.16–1.19ε 相符（只用 u 是 0.67ε）。本例 u = Δ sin²(πμ)，du/dλ = Δ·(π/(ℓ/3)) sin 2πμ，|du/dλ| 可到 4.4Δ，中段的 u_eff 摊在
  [−3.9Δ, 4.9Δ] 上，偏上的一半更重且 du/dλ < 0。所以 Δ = 0.6 时中段在 F 里成了一层很宽的低台，峰高约少掉中段的份额（权重 28%，实测 25%），
  中点向负方向偏；Δ = 0.02 时摊开 ±0.1，把尖顶削掉 3%。登记时只按 u 估，漏了 du/dλ。

### 注册：带勘测 BS，第 0 步，零点到 10⁵（2026-12-14，先于运行；脚本 bs_zeros.py；用户选了"带分得更细、每带存完整剖面、带内统计、零点算更高"四项）
- 方法：Riemann–Siegel 公式带 C0、C1、C2 三个修正项（Ψ 的 2、3、6 阶导数由 mpmath 40 位在切比雪夫节点上算，60 次拟合）；
  步长 0.01 找变号，二分到 10⁻¹¹；同号且 |Z| 局部极小 < 0.1 的格点在两侧格点之间以 2·10⁻⁴ 重扫（藏在一格里的近零点对）；
  t < 100 的零点换成 mpmath.zetazero 的值。线程 2。
- 校验（任一不过，零点作废，修好重算）：
  (ZV1) [300, 10⁵] 上随机 300 点，|Z_RS − mpmath.siegelz| ≤ 10⁻⁶。
  (ZV2) 下标检查点 n ∈ {1, 10, 100, 10³, 2·10³, 5·10³, 10⁴, 2·10⁴, …, 1.3·10⁵, 最后一个}：|γ_n − Im zetazero(n)| ≤ 10⁻⁶。
        下标对得上，就说明检查点以下没有漏掉或多出零点。
  (ZV3) 个数与 θ(10⁵)/π + 1 之差的绝对值 < 1.5。
  (ZV4) 前 10142 个与 zeros_ref_10000.npy（siegelz 割线细化，约 10⁻⁷）逐个相差 ≤ 10⁻⁶，10⁴ 以下个数相同。
- 预测：个数 138070 ± 2（θ(10⁵)/π + 1 = 138070.3）；第 10⁵ 个零点 74920.827499（Odlyzko 表）；最小间距 0.0377（t ≈ 7005 的
  Lehmer 对，ZC 已见）不变，即 10⁴ 到 10⁵ 之间没有更近的对（这一条是猜测，错了照记）。

### BS 第 0 步：结果（2026-12-14；输出 bs_zeros_out.txt、zeros_bs_1e5.npy；bs_zeros.py sha 9efa7293a03aa65f；按注册运行，27 s）
- 138069 个零点，10 ≤ t ≤ 10⁵。重扫的同号极小 0 个，藏在一格里的零点 0 个。C0 拟合与闭式差 1.2·10⁻¹⁴；max|C1| = 0.031，max|C2| = 0.0052。
- (ZV1) 过：max|Z_RS − siegelz| = 4.5·10⁻⁸（t = 617.7），中位数 7.7·10⁻¹¹。
- (ZV2) 过：20 个下标检查点（1 到 138069）全部对上，最大差 5.1·10⁻⁹。
- (ZV3) 过：个数 138069，θ(10⁵)/π + 1 = 138068.558，差 +0.44。预测"138070 ± 2"成立，但我写的 θ(10⁵)/π + 1 = 138070.3 是手算错了，实际 138068.56。
- (ZV4) 按注册不过：前 10142 个里有 49 个与 zeros_ref_10000.npy 相差超过 10⁻⁶（最大 6.2·10⁻⁶，下标 4088）。查最差的 8 个：
  mpmath.zetazero 与新零点差 2.4·10⁻¹⁰ 到 5.0·10⁻⁸，与 ref 差 4.0·10⁻⁶ 到 6.2·10⁻⁶。错在参照文件：refine_zeros.py 在 t > 300 只走一步割线
  （步长 2·10⁻³），在近零点对旁边精度只有 10⁻⁵ 量级，不是它文档里说的 10⁻⁷。新零点不作废。
  对 ZC 的影响（更正记录）：zeros_ref_10000.npy 的误差到 6·10⁻⁶ 而不是 10⁻⁷；ZC 的位置 u ≤ log(10⁴⁰/2) = 91.4，相位误差 ≤ 6·10⁻⁴，结论不变。
- 最小间距 0.01470（t = 71732.901 与 71732.916，第 95248、95249 个），其次 0.0195（t ≈ 66678）、0.0209（t ≈ 63137）。
  我猜"10⁴ 到 10⁵ 之间没有比 0.0377 更近的对"错了：有 5 对更近。0.01 的网格仍分开了它们（检查点下标全对）。

### 注册：带勘测 BS，第一期（本地，零点到 10⁵；2026-12-14，先于任何真实零点上的运行；定义和算法见 band_survey.md §1–§3）
- 对象：Z(y) := 2 Re Σ_{j,k} G_jk e^{iu_jk y}（S(N)/N 的零点对部分，Round 30），y = log N ∈ Y := [log 10⁵, log 10¹¹]，十进段 D_5 … D_10。
  61 带按对的平均高度 h = u/2 分：13.81 到 1562.5 每半个八度一带，1562.5 到 10⁵ 每 1/8 八度一带；h ≤ 5·10⁴ 的 53 带完整，上面 8 带缺对，只描述。
  C_m、Z_m = 2 Re C_m、s_m（Z_m 在 Y 上的标准差）、q_m = |C_m|²/⟨|C_m|²⟩、单零点带 b_m(v)（v = y − log 2）见 band_survey.md §1。
- 世界：真实零点（zeros_bs_1e5.npy）；GUE 世界 G1–G4（种子 101–104）；洗牌零假设 40 次（每带 Z_m 独立循环平移）；注入塔（BS7）。
- 方法上的一条更正（先记下，结果条目里再落到 LEDGER 3.2）：Round 30 的"带间相关 ≤ 0.012"对频率不相交的带几乎是自动的。两带频率集合不交，
  在长度 Y 的区间上 ∫ Z_m Z_m′ dy 只剩 O(Σ|c_u||d_u′|/|u − u′|)，相关系数是 ±1/√(Y·频宽/2π) 量级的噪声，满格子的塔世界也是这样。
  它不是"带彼此独立"的证据；Round 30 里真正有分量的是最大值与洗牌零假设相比（1.039 对 1.037 ± 0.074）。本次用包络相关、同时高包络计数和事件结构。
- 校验（不过则作废，修好重跑）：
  (V1) 零点 ≤ 10³（649 个），全部对精确求和：Y 上随机 200 点，|Z_分箱 − Z_精确| ≤ 10⁻⁴，且每带误差 ≤ 10⁻³ s_m。
  (V2) 全部零点，最低完整带、h ≈ 5000 的带、最高完整带，各随机 5 点：|C_m,分箱 − C_m,精确| ≤ 10⁻³ s_m。
  (V3) 零点 ≤ 10⁴，[log 10⁵, log 10⁷]：max|Z| 在 Round 30 的 1.039 ± 0.02 内；corr(R/N, Z) 在 0.970 ± 0.01 内。
  (V4) 每个世界累计的对数等于 n(n + 1)/2。
- 预测：
  (BS1) R(N)/N 与 Z(log N)（整数 N，每十进段 2·10⁵ 个对数均匀随机的 N，用 S.npy 与 Round 30 的奇异级数部分 A）：
        [10⁶, 10⁷] 上 corr ≥ 0.985，斜率 ∈ [0.97, 1.02]，解释方差 ≥ 97%（Round 30 用 10⁴ 以下零点是 0.970、0.966、94.0%）。
        [10⁵, 10⁶] 上解释方差低于 [10⁶, 10⁷] 上（猜测：10⁵ 以下的零点在 N ≈ 10⁵ 已能分辨模 q ≥ 7 的奇异级数结构，A 里已有，算了两遍）。
  (BS2) (a) h ≥ 200 的完整带，s_m 与 log s_m 对 log h 的二次拟合相差 ≤ 15%。
        (b) h ∈ [2.5·10⁴, 5·10⁴] 的 8 带合起来 √(Σ s_m²) = 0.029 ± 0.008（由 Round 30 每倍高 0.85 的趋势外推）。
        (c) h ≥ 1000 的完整带，GUE 四个世界 s_m 的平均与真实相差 ≤ 15%。
        (d) h ≥ 1000 的完整带，D_7 … D_10 各段的 s_m 与全 Y 的相差 ≤ 20%（D_5、D_6 只报告：那里 N/u 小，带开始分辨整数尺度的算术结构）。
  (BS3) 塔的问题，主项。(a) M_Y := max_Y |Z| ∈ [0.95, 1.45]。
        (b) M_Y 在 {M_Y} ∪ {40 次洗牌} 41 个值里的秩在 2 到 40 之间；六个十进段各自的最大值同样检验，至多一段出界。
        (c) M_Y ∈ [GUE 四世界最小值 − 0.15, 最大值 + 0.15]。
        (d) D_7 … D_10 上 Z 的偏度绝对值 ≤ 0.1，超额峰度绝对值 ≤ 0.3。
  (BS4) 包络同时高。(a) 53 个完整带两两之间 q_m 的相关（1378 个）：均值与洗牌零假设的均值相差 ≤ 0.01，标准差相差 ≤ 20%。
        (b) K(y) := #{完整带 m: q_m(y) > 4.6}（单带约 1% 的时间超过）：Y 上 P(K ≥ 3) 与 max K 都在洗牌零假设的 95% 区间内；
        D_7 … D_10 分段检验，至多一段出界。D_5、D_6 只报告。
  (BS5) 事件的样子。Y 上 |Z| 最大的 20 个局部极大（相距 ≥ 0.01）。σ_e := sign Z(y_e)。高带组 hi := h ≥ 5000 的完整带（27 带）。
        P_hi := σ_e Σ_{hi} Z_m(y_e)/√(Σ_{hi} s_m²)；F_hi := hi 中 σ_e cos arg C_m(y_e) > 0 的比例。
        (a) 20 个事件的平均 P_hi、平均 F_hi 在零假设（每次洗牌各取前 20 个事件）的 95% 区间内。
        (b) 按高度分 6 组（h < 56、56–224、224–1562.5、1562.5–5000、5000–2·10⁴、2·10⁴–5·10⁴），各组在事件值里的平均有符号份额
            σ_e Σ_{m∈组} Z_m(y_e)/|Z(y_e)| 与该组方差份额 Σ_{组} s_m²/Σ s_m² 相差 ≤ 0.05（"随机和的最大值"的样子：低带扛起事件，高带随机）。
        (c) 完整带中"离事件最近的包络极大在 1/W_m 以内"（W_m 为带的频宽）的比例，平均值在零假设的 95% 区间内。
  (BS6) 带内统计（文献已知，这里是复核；单零点按八度合并，h ≥ 1562.5 共 6 个八度；用 N₀(T) = θ(T)/π + 1 展开）。
        (a) 最近邻间距密度（箱宽 0.05，[0, 3]）与 Gaudin 分布之差的最大绝对值 ≤ 0.05；GUE 世界 ≤ 0.03。
        (b) 真实减 Gaudin 的差在 6 个八度里形状一致（两两相关 ≥ 0.5），且最大值从最低八度到最高八度变小
            （Bogomolny–Bohigas–Leboeuf–Monastra 2006，有限高度修正 ∝ N_eff^{−2}，N_eff = log(h/2π)/√(12Λ)，Λ = 1.57314）。
        (c) 对关联 R₂（箱宽 0.05，[0, 3]）与 1 − (sin πx/πx)² 之差 ≤ 0.06。
        (d) 八度内的 F(α)（L = log(h_c/2π)）：α ∈ [1.1, 3] 上的平均在 1 ± 0.05 内；α ∈ [0.2, 0.9] 上 |F − α − L e^{−2αL}| 的平均 ≤ 0.05；GUE 世界同样。
        (e) 数方差 Σ²(ℓ)：ℓ ≤ 2 时与 GUE 相差 ≤ 10%；每个八度 Σ²(20) 都低于 GUE 值（Berry 饱和）。
  (BS7) 灵敏度（正对照）。在真实世界的各完整带上，于 y₀ = log 10⁸ 注入 η s_m Re K_m(y − y₀)，K_m 是由光滑对密度算出的全对齐带剖面，
        K_m(0) = 1；η ∈ {0.25, 0.5, 1}。(a) η = 0.5、1 时注入点成为 Y 上 |Z| 最大的事件。
        (b) 注入点的 P_hi 与零假设单事件 P_hi 的分布（40 × 20 个）比：η = 0.25 在 95% 区间内（看不出），η = 0.5 超过 95% 分位，η = 1 超过 99% 分位。
- 判读：BS3–BS5 成立，且 BS7 给出灵敏度 ⟹ 记为"10⁵ 以下的零点在 N ∈ [10⁵, 10¹¹] 上不产生超出带间独立的对齐，灵敏度约为每带同时半个标准差"；
  这是有限高度上的证据，对原题什么也不证明。任何一项朝"更对齐"出界：先查程序（V 项、GUE 世界是否同样出界），再看是不是 D_5、D_6 的算术结构，
  再报告那个事件的逐带结构。朝"更不对齐"出界（真实带比洗牌更互相回避）：照记，这本身是新现象。BS1 不成立只削弱"Z 就是 S 的零点部分"
  这一认定，不作废 BS2–BS7。BS6 不成立：先用 GUE 世界查展开和统计程序。
- 程序：bs_core.py、bs_world.py、bs_gue.py、bs_validate.py、bs_within.py、bs_analysis.py；sha256 在结果条目里记。线程：每进程 2，至多 4 个进程。

### 注册：BS 限段重做 BSR（2026-12-14，先于运行；脚本 bs_analysis2.py；原因见 BS 第一期结果：N ≤ 10⁶ 段的奇异级数结构污染了全程的归一化和洗牌零假设）
- 范围：Y′ := [log 10⁸, log 10¹¹]（D_8 … D_10）。理由：T = 10⁵ 时零点在 N 处能分辨的最小模约 q* = πN/T；N ≥ 10⁸ 时 q* ≥ 3142，奇异级数在这些模上的分量可以忽略；
  D_7 的最高带仍比 GUE 高约 20%，所以不放进来。
- 已经看过的数（不再当预测）：D_8 … D_10 的段最大值（真实 1.097、0.970、1.127；GUE 世界 0.93–1.29）、几条带在各段的 s_m（与 GUE 相差约 2% 以内）、
  N ≥ 10⁷ 前 20 个事件的平均 F_hi（0.654，GUE 0.630–0.659）。
- 量（全部只用 Y′ 上的数据）：s′_m := Z_m 在 Y′ 上的标准差；q′_m := |C_m|²/⟨|C_m|²⟩_{Y′}；洗牌零假设 40 次，每带在 Y′ 内独立循环平移；
  事件 = Y′ 上 |Z| 最大的 20 个局部极大（相距 ≥ 0.01）；P_hi、F_hi、组份额按 BS5 的定义，但用 s′_m；GUE 四个世界同样只取 Y′、用各自的 s′_m。
  注入：y₀ = log(3·10⁹)（Y′ 中部），各完整带加 η s′_m Re K_m(y − y₀)，η ∈ {0.25, 0.5, 1}。
- 预测：
  (R1) 53 个完整带两两的 q′ 相关：均值与零假设均值相差 ≤ 0.005，标准差相差 ≤ 15%；GUE 世界同样。
  (R2) K′(y) := #{完整带: q′_m(y) > 4.6}：P(K′ ≥ 3) 与 max K′ 都在零假设 95% 区间内。
  (R3) 前 20 个事件的平均 P_hi、平均 F_hi 在零假设 95% 区间内，且在 GUE 四个世界的最小值 − 0.5 到最大值 + 0.5 之间（F_hi 用 ± 0.05）。
  (R4) 6 个高度组在事件里的平均份额与 Y′ 上的方差份额相差 ≤ 0.05。
  (R5) max_{Y′}|Z| 在 41 个值（真实 + 40 次洗牌）里的秩在 2 到 40 之间。
  (R6) 注入：η = 0.25 时注入点的 P_hi 在零假设单事件分布的 95% 分位以下；η = 0.5 时超过 95% 分位；η = 1 时超过 99% 分位且注入点是 Y′ 上的最大事件。
- 判读：R1–R5 成立、R6 给出灵敏度 ⟹ 记为"N ∈ [10⁸, 10¹¹] 上，10⁵ 以下零点的零点对部分与带间独立、与 GUE 世界都分不开，看得见每带约半个标准差同时对齐的塔"。
  有限高度的证据，不证明原题。任何一项朝"更对齐"出界：先查程序，再看那个事件的逐带结构和 N 的因子。

### BS 第一期：结果（2026-12-14；输出 bs_validate_out.txt、bs_real.npz、bs_g101–104.npz、bs_main.txt/.npz、bs_within_out.txt/.npz、bs_sing_out.txt）
- 程序 sha256：bs_core.py c3902838e9686c96，bs_world.py fbc51798790dcc22，bs_gue.py da1ab49913b62a9e，bs_validate.py 12675cc7af2ecb68，
  bs_arith.py 4020c21f8f966314，bs_within.py 5c576a781c775daa，bs_analysis.py 38346f5849a62a13，bs_sing.py f9ac56e60ef07ea8。
  每个世界 9.53·10⁹ 对，实测 630–780 s（2 线程，同时 3–4 个进程）。输出共 3.4 GB，其中 bs_*_bands.npy 可随时删掉重算。
- 与注册不同之处（都在看到数据之前改的）：(i) 注册里写的最低边界 13.81 是我算错，1562.5·2^{−6.5} = 17.26，最低的对 h = 14.13 会落在边界外；
  改成最低一带 [12.21, 24.41)（一个八度），其上 12 个半八度带。带数 61、完整带数 53 不变。V1 第一次运行报错才发现。
  (ii) finufft 容差 10⁻¹² 改为 10⁻⁹（finufft 拒绝低于条件数允许值的容差）。V1、V2 实测误差 ≤ 2·10⁻⁵ s_m。
  (iii) "完整"按扫描上限 10⁵ 判断，不按最后一个零点 99999.70。
- 校验：(V1) 过，max|Z_分箱 − Z_精确| = 8.8·10⁻⁶，每带 ≤ 5.0·10⁻⁵ s_m。(V2) 过，4.6·10⁻⁶、1.9·10⁻⁵、7.1·10⁻⁶ s_m（最高完整带 7.44·10⁸ 对逐对精确求和）。
  (V3) 过，max|Z| = 1.0369，corr(R/N, Z) = 0.9720。(V4) 过，真实与四个 GUE 世界的对数都等于 n(n+1)/2（真实 9531593415）。
- 主要现象。[论证 + 数值] 零点 ≤ T 时，Z(log N) 能分辨 N 上周期 q ≳ πN/T 的结构（频率 u = 2πN/q ≤ 2T）。奇异级数按 Ramanujan 展开
  𝔖(n) = Σ_q μ²(q) φ(q)⁻² c_q(n) 分到各个模上，T = 10⁵、N ≤ 10⁶ 时 q* = πN/T ≤ 31，大模部分就进了 Z，而且在高带里跨带相干：
  这一段的真实事件是真正的跨带对齐塔。全程前 20 个事件全在 N ∈ [1.00·10⁵, 5.73·10⁵]，|Z| = 1.38–1.70，平均 P_hi = +7.35（洗牌 95% 区间 [2.08, 3.15]），
  F_hi 0.59–0.93，最高组（h ∈ [2·10⁴, 5·10⁴]）撑起事件值的 16–48%（该组方差份额 6%）。
  h ≥ 10⁴ 的带，s_m 在 D_5 是 GUE 的 3–7 倍，D_6 是 1.2–2.9 倍，D_7 最高几带约 1.2 倍，D_8 起与 GUE 相差约 2% 以内。
  台阶在 h = 7432、10511、21022 的带边，正是 N = 10⁵ 时模 42、30、15 的频率 2πN/q（14960、20944、41888）。
  额外检验（未注册，bs_sing.py）：从 S 里只扣奇异级数模 q < Q 的部分，把 q ≥ Q 的部分留在比较对象里：Q = 2πN/T 时 corr 在 [10⁶, 10⁷] 从 0.966 升到 0.990，
  在 [10⁵, 10⁶] 从 0.763 升到 0.925（Q = πN/T 时 0.980、0.889）。截断的 Ramanujan 展开做累积和收敛慢（q < 3000 时与 A 差约 −0.5N 的平移），所以只看相关系数。
  这一段的结构还污染了全程的归一化（s_m、q_m 用全程平均）和洗牌零假设（循环平移把 D_5 放大的高带搬到别的段），注册的 BS3b、BS4、BS5、BS7 在 D_6 以上的比较因此失真；
  限段重做见 BSR。
- 逐条：
  (BS1) 错：[10⁶, 10⁷] 上 corr 0.9656、斜率 0.936、解释 93.3%（预测 ≥ 0.985、[0.97, 1.02]、≥ 97%）。原因如上：Z 里有奇异级数的大模部分，R 已经扣掉全部 A，
        这一部分算了两遍；Round 30 只用 10⁴ 以下零点，这部分小得多。(BS1′) 方向对：[10⁵, 10⁶] 上 corr 0.760、解释 57.8%，低于 [10⁶, 10⁷]。
  (BS2) (a) 错：二次拟合最大偏差 0.70。一半是注册时没想到的平凡原因：带宽在 1562.5 处从半八度变成 1/8 八度，s_m 随之跳（0.0457 → 0.0210）；另一半是上面的台阶。
        (b) 错：0.059（预测 0.029 ± 0.008）。只用 D_8–D_10 也只有约 0.019：我从 Round 30 外推时用到了不完整的带。
        (c) 错：GUE/真实 最小 0.30（D_5 的放大）。(d) 错：D_7–D_10 的 s_m 只有全程值的 0.30–1.10，因为全程值被 D_5 抬高；D_8–D_10 各段之间一致，也与 GUE 一致。
  (BS3) (a) 错：M_Y = 1.704，在 N = 1.043·10⁵。(b) 错：秩 41（洗牌最大 1.650）；各段秩 D_5 41、D_6 14、D_7 5、D_8 5、D_9 1、D_10 12，两段出界。
        D_7–D_10 的洗牌最大值（1.20 ± 0.1）比真实和 GUE 世界（约 1.0–1.1）都高，就是上面的污染。(c) 错：1.704 > 1.441。(d) 对：偏度 +0.044，超额峰度 −0.039。
  (BS4) (a) 错：包络相关均值 +0.071（零假设 0.000），标准差 0.115（0.055），最大 0.65，来自高带共同的 D_5 放大。
        (b) 全程 P(K ≥ 3) = 0.134 在 [0.110, 0.139] 内，max K = 17 出界（[6, 9]）；D_5 的 P(K ≥ 3) = 0.79（零假设 [0.04, 0.22]），D_6–D_10 都远低于零假设（同一污染）。
  (BS5) 错（三项）：P_hi、F_hi 见上；组份额最大差 0.245；包络极大偏移比例 0.253（[0.194, 0.238]）。这些事件是算术塔，探测量看见了它。
  (BS6) (a) 错：真实 max|p − Gaudin| 六个八度 0.42、0.24、0.13、0.13、0.087、0.085，GUE 世界 0.26、0.20、0.11、0.088、0.048、0.052。门槛没算抽样噪声
        （每箱噪声标准差 0.11 到 0.016），GUE 世界也超。真实的偏离仍是实在的：最高八度 5.3 个噪声标准差；间距方差 0.153–0.163（GUE 世界 0.180），随高度升高：
        零点比 GUE 规整，方向与 Bogomolny–Bohigas–Leboeuf–Monastra 2006 的有限高度修正一致。
        (b) 差的形状两两相关最小 0.22（预测 ≥ 0.5），平均 0.58；最大差总体随高度变小（第 3 八度 0.130 略高于第 2 的 0.126）。
        (c) 错：R₂ 偏差 0.41 → 0.070（GUE 0.34 → 0.054），同样有噪声的原因。
        (d) 对：F 在 [1.1, 3] 上平均 1.006–1.023（GUE 1.000），[0.2, 0.9] 上平均偏差 0.020–0.042（GUE 0.003–0.016）。
        (e) ℓ ≤ 1 对；ℓ = 2 有五个八度低 11–14%（错）；Σ²(20) 全部低于 GUE（对：0.28–0.45 对 0.65，Berry 饱和）。
  (BS7) (a) 错一半：η = 1 时注入点是最大事件（1.91）；η = 0.5 不是（窗内 1.146，全程最大仍是 D_5 的 1.70）。
        (b) η = 0.25 在 95% 分位以下（对）；η = 0.5 的 P_hi = 1.71 没过 95% 分位 4.55（错）；η = 1 的 5.16 在 95% 与 99%（5.53）之间（错）。零假设的单事件 P_hi 被 D_5 抬高。
- 判读（按注册规则）：BS3–BS5 朝"更对齐"出界。程序：V 项都过，GUE 世界都不出界；出界全部来自 N ≤ 10⁶ 的算术结构，bs_sing 已指认为奇异级数的大模部分。
  对原题：这种塔的高度受奇异级数限制（A(N) ≪ N），不威胁 N log²N；但它说明"各高度带彼此独立"对全部零点不成立：高度 γ ≳ N/q 的零点在 N 附近被奇异级数锁定相位。
  LEDGER 3.2 的"随机带"说法要限定在 γ ≪ N 的零点。另记方法上的更正（注册里已写）：带间相关 ≈ 0 对频率不相交的带是自动的，不是独立性的证据。

### BSR：结果（2026-12-14；输出 bs_bsr.txt、bs_bsr.npz；bs_analysis2.py sha 10732caefac3ab74；按注册运行，10 s）
- Y′ = [log 10⁸, log 10¹¹]，细网格 690776 点，包络网格 138155 点。真实 max_{Y′}|Z| = 1.127（N = 9.46·10¹⁰），标准差 0.253。
- (R1) 对：包络相关（1378 对）真实均值 −0.0007、标准差 0.0343、最大 0.249；零假设均值 95% 区间 [−0.0016, +0.0016]，标准差 95% 区间 [0.0297, 0.0363]（平均 0.0325）。
  GUE 四个世界均值 −0.0005 到 +0.0009，标准差 0.029–0.032。
- (R2) 对：P(K′ ≥ 3) 真实 0.0190，零假设 [0.0173, 0.0264]；max K′ 真实 5，零假设 [5, 7]（在边上）。GUE 0.019–0.030、5–6。
- (R3) 对：平均 P_hi 真实 +1.900，零假设 [+1.553, +2.136]，GUE +1.508 到 +1.950；平均 F_hi 真实 0.656，零假设 [0.626, 0.678]，GUE 0.628–0.652。
- (R4) 错：组份额与方差份额最大差 0.066 > 0.05。但零假设事件同样偏离方差份额（最大差约 0.06），真实与零假设的事件份额只差 ≤ 0.008：
  "事件份额 = 方差份额"这个期望本身不对（局部极大偏向频率高的分量），不是数据的问题。
- (R5) 对：秩 21/41（洗牌 1.137 ± 0.073）。
- (R6) η = 0.25 对（P_hi 0.46，在 95% 分位 3.10 以下）；η = 1 对（注入点 |Z| = 1.481 是 Y′ 上最大事件，P_hi 4.14 > 99% 分位 3.69，F_hi 0.85）；
  η = 0.5 错（P_hi 1.72，没过 95% 分位）。我高估了灵敏度：η = 0.5 时注入部分给 P_hi 约 +2.5，加上 N(0, 1) 的背景，单次过 3.10 的机会约三成。
  灵敏度应记为：每个完整带同时抬约一个 s′_m（总高约 1.36，约 5.4 个 Z 的标准差）看得见，半个看不出。
- GUE 与真实的 s′_m 之比（h ≥ 1000 的完整带）0.947–1.083。
- 判读（按注册规则）：R1、R2、R3、R5 成立，R6 给出灵敏度（每带约一个标准差，不是注册时说的半个），R4 的失败在期望公式。记为：
  "N ∈ [10⁸, 10¹¹] 上，10⁵ 以下零点的零点对部分与带间独立、与 GUE 世界都分不开；每带同时约一个标准差的对齐塔会被看见，这里没有。"
  与 BS 第一期合起来：同一批零点在 N ≤ 10⁶ 产生由奇异级数决定的跨带对齐塔（高度约 1.4–1.7），在 N ≥ 10⁸ 不产生任何超出独立的对齐。有限高度的证据，不证明原题。

### 注册：带勘测第二期 BS2（服务器，零点到 10⁶；2026-12-14，先于任何第二期运行；规格 bs2_spec.md sha 5b36fc94c25c8103，由服务器会话执行）
- 对象（与第一期不同的地方）：T₂ = 10⁶；79 带（13 个低带同第一期，1/8 八度带到 e₇₉ = 475682.85），全部完整；只算 u < 2e₇₉ 的对，没有不完整带；Z₂ := Σ 79 带。
  范围：十进段 D_5…D_10、四分之一十进段；Y″ := [log 10⁹, log 10¹¹]；Y‴ := [log(2·10¹⁰), log 10¹¹]。
  高带组 hi5k := {h_c ≥ 5000}（53 带），hi50k := {h_c ≥ 5·10⁴}（26 带），h_c = 带两端的算术平均（同 bs_analysis2.py）。
- 世界：真实零点；GUE G1–G4（bs_gue.py，T1 = 10⁶，种子 101–104）；洗牌零假设 40 次（每带独立循环平移）；注入塔。
- 从第一期数据里看出的标度律，这里登记为预测（第一期上是事后拟合，不算检验）：
  [启发] 带 m 在 N 附近的奇异级数成分，来自 a/q ≈ θ := h/(πN) 的分数：A(N)/N 里这类项的系数约 μ²(q)φ(q)⁻²/(2πθ)，带内的 rms ∝ √(h/N)；
  零点对的随机部分 s_m ∝ log(h/2π)/√h。两者之比 r ≈ c·x，x := h_c/(√N log(h_c/2π))；放大倍数 A := s_m(真实)/s_m(GUE 四世界的均方根) 满足 A² − 1 = (cx)²。
  [数值] 第一期 h_c ≥ 1000 的完整带、各十进段（x 取段的对数中点 N = 10^{a+1/2}），在 x ∈ [0.1, 3] 的格子上对 A² − 1 = c²x² 做最小二乘：c_old = 0.901（[0.2, 2] 上 0.817）。
  预测/实测例，D_6 的 h_c = 16928、23940、33856、47880：1.48/1.43、1.78/1.69、2.23/2.14、2.89/2.85；D_8 的同样四带预测 1.01–1.04，实测 0.99–1.03。
  推论：零点到 10⁶ 时，最高带（h_c = 455943）在 N = 10⁹ 放大约 1.5 倍，到 2·10¹⁰ 才降到约 1.03。所以第二期的干净范围是 Y‴（79 带），前 61 带在 Y″ 上也干净（A − 1 ≤ 0.01）。
- 校验（不过则作废，修好重跑）：
  (Z1) 零点个数与 θ(10⁶)/π + 1 = 1747145.51 之差的绝对值 < 1.5；20 个下标检查点 |γ_n − Im zetazero(n)| ≤ 10⁻⁶（本地核）；
       300 个随机 t 上 |Z_RS − siegelz| ≤ 10⁻⁶（本地核）；前 138069 个与 zeros_bs_1e5.npy 个数相同，最大差 ≤ 10⁻⁹。
  (V1) 每个世界各带对数之和 = #{j ≤ k: u_jk < 2e₇₉}。
  (V2) m = 53、66（可加 78）各 2 点：|C_分箱 − C_精确| ≤ 10⁻³ s_m。
  (V3) 第一期 53 带的复现：50 个点上 |ΔC_m| ≤ 10⁻⁵ s_m，真实和 G1–G4 都核。
  (V4) GUE 世界的前 138069 个点与第一期相同，最大差 ≤ 10⁻⁹。
- 预测：
  (Z2) 零点个数 1747146（N(10⁶) 的通常值，凭记忆）；γ_{10⁶} = 600269.677 ± 0.001（Odlyzko 表，凭记忆）；
       (10⁵, 10⁶] 里的最小间距 ∈ [0.002, 0.010]（GUE 小间距 p(s) ≈ π²s²/3，1.6·10⁶ 个间距的最小值约 0.0083 个平均间距，即约 0.005）；
       重扫至少找到 1 对藏在同一格里的零点。
  (Z3) 每个世界的对数 = 6.21·10¹¹ ± 0.5%（光滑密度积分 6.2098·10¹¹）。
  (L1) 标度律。新带（m ≥ 53）在各十进段的 A，在 x ∈ [0.1, 3] 的格子上用同样的最小二乘：c_new ∈ [0.70, 1.00]，c_new/c_old ∈ [0.85, 1.15]。
       对立假设"没有 log 因子"（r ∝ h/√N）给 c_new/c_old ≈ 1.20–1.37。另外，x ∈ [0.2, 3] 的格子上 log r 对 log x 的斜率 ∈ [0.8, 1.25]。
  (L2) 具体格子（区间由 c ∈ [0.75, 0.95] 的预测值再放宽噪声）：
       最高带 m = 78：D_8 的 A ∈ [1.94, 2.45]，D_9 ∈ [1.09, 1.26]，D_10 ∈ [0.98, 1.06]；
       m = 66：D_7 ∈ [2.29, 2.91]，D_8 ∈ [1.15, 1.36]；m = 53：D_7 ∈ [1.21, 1.45]，D_9、D_10 ∈ [0.96, 1.05]。
  (L3) Y‴ 上最高 4 带（m = 75–78）的 A − 1 平均 ∈ [0.000, +0.025]（律给 0.009–0.015）；Y″ 上前 61 带的 A 都在 GUE 四世界散布的 3 倍标准差内。
  (P1) Y‴、79 带（BSR 的 R1–R6，用 s‴、q‴）：
       (a) 79 带两两 q‴ 相关（3081 对）的均值和标准差，都在洗牌零假设的 95% 区间内；GUE 世界同样。
       (b) P(K‴ ≥ 3)、max K‴ 在零假设 95% 区间内。
       (c) 前 20 事件的平均 P_hi、平均 F_hi（两组各一套）在零假设 95% 区间内，且在 GUE 四世界的最小值 − 0.5 到最大值 + 0.5 之间（F_hi 用 ± 0.05）。
       (d) 8 个高度组的事件份额，与洗牌事件的份额（不是方差份额，见 BSR R4）相差 ≤ 0.02。
       (e) max_{Y‴}|Z₂| 在 41 个值（真实 + 40 次洗牌）里的秩在 2 到 40 之间。
       (f) 注入：η = 1 时注入点是 Y‴ 上的最大事件，两组 P_hi 都超过零假设单事件 P_hi 的 99% 分位；η = 0.25 时两组都在 95% 分位以下；η = 0.5、0.75 只报告。
  (P2) Y″、前 61 带、部分和 Z_{<61}：(a)–(f) 同 P1，hi 只有 h_c ≥ 5000 的 35 带，高度组用前 7 个，注入 y₀ = log 10¹⁰。
  (E) 十进段上的塔（每段用本段的 s_m、q_m，前 5 个事件，hi50k）：D_5、D_6、D_7 上的平均 P_hi 超过本段洗牌 95% 区间的上端（算术塔：律给最高带 A ≥ 5）；
      D_10 在区间内；D_8、D_9 只报告。另报每段 hi50k 组内 q 相关的均值，真实对 GUE。
  (W) 带内统计，八度 k = 6…9（[10⁵, 2·10⁵) … [8·10⁵, 10⁶]），L := log(h_c/2π)，h_c 为八度的几何中心：
      (a) 间距方差 = 0.1800 − 0.1615/L ± 0.0015，即 0.1639、0.1649、0.1658、0.1664。第一期六个八度用这个式子拟合，残差 ≤ 0.0007；
          亏损 ∝ 1/L 而不是 BBLM 2006 主项的 1/L²（第一期的数按 1/L² 拟合不了：最低八度会预测 0.137，实测 0.153）。GUE 世界 0.1800 ± 0.002。
      (b) 每个八度的 Σ²(20) 都低于 GUE（Berry 饱和）。
      (c) α ∈ [1.1, 3] 上 F 的平均 ∈ [1.000, 1.010]（第一期六个八度从 1.023 降到 1.006）；GUE 世界 1.000 ± 0.005。
  (A) 算术对照（本地，用 bs2_ZN 与 S.npy，办法同 bs_sing.py，Q = 2πN/T₂）：[10⁶, 10⁷) 上 corr(Z₂, (S − cN − A_{<Q})/N) ∈ [0.90, 0.97]
      （第一期 [10⁵, 10⁶) 的 Q 范围和 N/T 都相同，0.925）；corr(Z₂, R/N) ∈ [0.65, 0.85]（同样的对应，0.763）；[10⁵, 10⁶) 只报告。
- 判读：
  - Z1、V1–V4 不过：作废，修好重跑。
  - L1–L3 成立 ⟹ 记为"零点对和里的奇异级数成分按 r ≈ c·h/(√N log(h/2π)) 随高度和 N 变化，c ≈ 0.8–0.9"，并据此给每带的干净范围。
    c_new/c_old 落在 1.2 以上：log 因子不对，改用对立假设重算干净范围；P1 的范围要相应收缩，在结果条目里说明。
  - P1、P2 成立且注入看得见 ⟹ 记为"零点到 10⁶ 时，79 带在 Y‴、61 带在 Y″ 上与带间独立、与 GUE 世界都分不开"。
    任何一项朝"更对齐"出界：先查程序和 GUE 世界，再按 L 的律逐带看 A，是不是残留的奇异级数成分，再报告那个事件的逐带结构和 N 的因子。
  - W 不成立：先用 GUE 世界查统计程序。A 不成立只说明对照方式有问题，不影响 P。
  - 有限高度的证据，不证明原题。
- 程序：服务器会话按 bs2_spec.md 写，sha256 记在结果条目里。

### 补充注册：BS2 标度律的无参数版本（2026-12-14；第二期已开跑，还没看到任何第二期结果；bs_law.py sha 9cbbaf7069216a0d，拟合 bs_law_fit.py sha da92b42f59f1b946）
- [论证] 带 m 在 N 附近的算术部分，来自 θ = a/q ∈ I(N) := [e_m, e_{m+1}]/(πN) 的分数（只看 θ < 1/2）。
  A(N)/N = Σ_{n≤N}(n−1)(𝔖(n) − 1)/N，代入 Ramanujan 展开 𝔖(n) − 1 = Σ_{q≥2} μ²(q)φ(q)⁻² c_q(n)，再用 Σ_{n≤N} n e(nθ) = −N e((N+1)θ)/(1 − e(θ)) + O(θ⁻²)：
  a/q 与 (q − a)/q 合起来，是一个振幅为 μ²(q)/(φ(q)² sin πθ) 的实振荡。分数按密度计（分子 a 的分数，在 θ 处的分母密度是 a/θ²），得
      MS_arith(m, N) = (K′/2) ∫_{I(N)} θ²/sin²(πθ) dθ ≈ K′ Δh/(2π³N)，
      K′ := κ₄ ∏_p (1 + λ_p/(p³ − 1))，κ₄ := ∏_p (1 − 1/p)(1 + f_p/p)，f_p := (p/(p−1))⁴，λ_p := 1/(1 + f_p/p)。
  零点对相位独立时，随机部分 Var_rand(m) = Δh (L² − 0.645)/(πh²)，L := log(h/(πe))。这里用了 |G|² ≈ 2π u⁻³，
  对密度 ρ_pair(u) = (u/4π²)[(log(u/2π) − 1)² + 1 − π²/6]。
  两式相除：A² − 1 = (K′/2π²)·h²/(N L²)，即 c = √(K′/2)/π，没有自由参数。
- [数值] K′ = 12.006（κ₄ = 11.543），c = 0.7799（逐点，L = log(h/(πe))）。第一期上逐格对照，不做拟合：
  - 随机部分：√(Var_GUE/公式) 在 h_c ≥ 1000 的完整带、D_8–D_10 上为 0.981–1.025。
  - 按注册约定（段中点 x、log(h/2π)、x ∈ [0.1, 3]）做最小二乘：由预测得 c = 0.910，由数据得 0.900。
  - D_6 最高四带，预测/实测：1.48/1.43、1.78/1.69、2.23/2.14、2.87/2.85。
  - D_6–D_10 中预测 A ≥ 1.05 的 43 格，实测 (A² − 1) 与预测之比：中位数 0.688，四分位 0.476–0.862。
    中等格子系统性偏低约三成，原因未明；可能是 R 与 A_{≥Q} 负相关，或者分数密度近似在这些格子里不够好。
  - D_5 在最高带处 θ 到 0.15，每带只有约两个分母，比值 −1.1 到 1.4，不进比较。
- 预测（补充 L1、L2；与原登记的区间并列，各自判读）：
  (L1′) 注册约定下新带的 c_new = 0.895 ± 0.08（由上面的式子算出，随机部分用公式乘第一期的 GUE 校准 1.003）。
  (L2′) 新带在 D_6–D_10、预测 A ≥ 1.05 的格子上，实测与预测的 (A² − 1) 之比，中位数 ∈ [0.45, 1.05]（第一期 0.688）。
        最高带 m = 78 的预测：D_8 2.275、D_9 1.191、D_10 1.021；m = 66：D_7 2.718、D_8 1.280；m = 53：D_7 1.363。
  (L4) 用第二期 GUE 世界的 s_m 代替公式重算 (L2′) 的比值，中位数与 (L2′) 相差 ≤ 0.1。

### BS2 律的核查：算术部分与余项（2026-12-14，未注册的分析，用户同意后做；第二期结果还没回来；bs_arithsplit.py sha 49d97e624719ab59，输出 bs_arithsplit_out.txt、bs_arithsplit.npz）
- 问题：补充注册里的无参数律，在中等格子上实测超出量只有预测的约七成（中位数 0.688）。差距来自公式、来自 A 与余项相关，还是来自余项本身？
- 做法：在 D_5、D_6 上（S(N) 已知到 10⁷），对 S/N、A/N、R/N := (S − A − cN)/N、零点带 Z_m 和四个 GUE 世界的同一带 G_m，用同一个 Hann 窗在 y = log N 上做带通，比较每带的方差和协方差。
  整数 N 上的量当作 [N, N+1) 上的常数：取区间中点，权 log(1 + 1/N)，用 finufft 第三型。vG := 四个 GUE 世界加窗后的平均带方差。
- [数值]
  (i) 每一带、两个十进段上，corr(Z_m, (S/N)_m) 都在 0.994–1.000 之间：零点带就是 S/N 的带通，零点和带都没问题。
  (ii) 算术部分：Var(A_m) 与公式之比，在 D_6 里 law/vG ≥ 0.05 的 34 带上中位数 0.961，h_c ≥ 8000 的带在 0.92–1.04；D_5 上中位数 0.967，最高几带 0.84–1.36（θ 到 0.16，分母少）。
       D_6 里 h_c < 4000 的带（law/vG < 0.1）实测只有公式的 0.2–0.8。算术部分大的地方，公式是对的。
  (iii) corr(A_m, R_m)：中位数 −0.018（D_5）、+0.011（D_6），各带 |corr| ≤ 0.09。奇异级数部分和余项不相关；A 的幅度和相位都与 S 里的算术成分一致（否则 corr 会明显为负）。
  (iv) 余项 R_m 的方差低于 GUE：D_6 中 h_c ≥ 1.6·10⁴ 的带为 0.58–0.79 vG，D_5 的高带为 0.38–0.50 vG。
       第一期干净段（D_8–D_10，A ≈ 0）上，真实与 GUE 的带方差之比约为 1。
       因此 (Var Z_m − vG)/Var A_m 的中位数是 0.85（D_6）、0.86（D_5）。
  (v) 同样的 r² := law/vG，D_5 的余项比 D_6 更小：r² ≈ 1 时，D_5 为 0.63，D_6 为 0.69–0.79；r² ≈ 5 时，0.55 对 0.65。所以余项的压低不只由 r² 决定。
  (vi) 各十进段的 A/N 与 R/N：A/N 的标准差在 [10³, 10⁷) 的四个十进段都是 0.71，范围从 [−2.53, +1.57] 慢慢扩到 [−2.91, +1.95]；R/N 的标准差 0.22–0.26，max|R/N| 为 0.70–1.10。
- 判读：律在中等格子上差三成，不是公式错，也不是 A 与 R 相关，而是在算术部分强的地方，余项的带方差只有 GUE 的 0.4–0.8。
  零点对和 = 奇异级数部分（幅度、相位都对）+ 与之不相关、比 GUE 更小的余项。干净段上余项回到 GUE 水平。压低的来源未明，可能与有限高度的刚性（Berry 饱和）有关，这一条是猜测。
  对原题：S = A + R + cN；要证 |S| ≪ N log²N，需要 |R| ≪ N log²N 和 A 的界（A 的界要查文献，这里不引）。在 N ≤ 10⁷ 上，R 的每带方差都不超过 GUE 世界的。这是有限高度的证据，不是证明。

### BS2 律的核查（续）：余项压低跟什么走，以及"记账"解释的检验（2026-12-14，未注册；bs_arithsplit2.py sha a96632a11acb4591，输出 bs_arithsplit2_out.txt/_log.txt、bs_arithsplit2.npz）
- 用户的意见（12-14，原意）：若 Corr(A_m, R_m) ≈ 0，记 ρ_m := Var S_m/vG、r_S² := Var A_m/Var S_m，恒有 Var R_m/vG = (1 − r_S²)ρ_m。
  若 ρ_m ≈ 1，R 的压低只是 A 从总方差里分走的份额（"记账"），不是额外抵消；D_5 与 D_6 的差别应来自 ρ_m < 1（有限高度的刚性，α = log N/log γ 越接近 1 越强）。
  θ 与 q₀ 互为倒数，是同一个变量（我上一条把它们列成两个，错了）。A 的界的文献：Friedlander–Goldston（Illinois J. Math. 39, 1995）、
  Montgomery–Soundararajan（Beyond pair correlation, 2002）、Goldston–Suriajaya（arXiv 2007.16099、2007.14616）。这几篇我还没读。
- 做法：格子 = 四分之一十进段（N ∈ [10³, 10⁷)，16 段）× 第一期的带（h_c ∈ [50, 5·10⁴]，θ_max ≤ 0.25），每格一个 Hann 窗；
  vG 取四个 GUE 世界在 D_8–D_10 的 12 个四分之一十进段上同样加窗的平均（GUE 剖面在 y 上平稳），相对标准误中位数 0.022。
  共 605 格，有效独立样本 ≥ 30 的 465 格进入统计；按每格样本数估计的噪声底约 0.08（R/vG 的均方根）。
- [数值]
  (i) 恒等式：残差中位数 +0.007，成立的程度就是 Cov ≈ 0 的程度（corr(A, R) 中位数 −0.007，5%–95% 为 −0.19 到 +0.17）。A/law 的中位数 0.950（r² ≥ 0.3）。
  (ii) ρ 和两个模型，按 Var A/vG 分组。"记账"模型给 (ρ − 1)/(Var A/vG) = 0，"GUE + A"模型给 1；实测：
       [0.1, 0.5) 72 格：0.264，ρ 中位数 1.033，R/vG 0.789（记账预测 0.767）；
       [0.5, 1) 41 格：0.584，ρ 1.452，R/vG 0.691（记账预测 0.248）；
       [1, 3) 81 格：0.787，ρ 2.391，R/vG 0.613（记账预测为负）；
       ≥ 3 的 205 格：0.951，ρ 12.1，R/vG 0.387。
       算术部分弱的格子接近记账，强的接近 GUE + A；两个模型都不能通用。算术部分强的地方 ρ ≫ 1，不是 ≈ 1。
  (iii) 决定性的一组：固定 θ 时，R/vG 几乎不随算术强度 r² := law/vG 变。θ ∈ [3·10⁻³, 10⁻²) 时，r² 从 [0.3, 1) 到 ≥ 10，R/vG 依次是 0.63、0.60、0.58、0.53；
        θ ∈ [10⁻³, 3·10⁻³) 时是 0.73、0.75、0.75。记账模型在固定 θ 下要求 R/vG = 1 − Var A/vG，随 r² 很快降到负值，数据不是这样。
        所以余项的水平主要由 θ = h/(πN) 决定，不由 A 分走多少方差决定。按 θ 分组的中位数：
        [10⁻⁴, 3·10⁻⁴) 1.03，[3·10⁻⁴, 10⁻³) 0.86，[10⁻³, 3·10⁻³) 0.75，[3·10⁻³, 10⁻²) 0.60，[10⁻², 3·10⁻²) 0.48，[3·10⁻², 0.3) 0.32。
  (iv) 第二个变量：固定 θ，R/vG 随 α 增大而升高（即随 N 增大而降低），斜率在每单位 α +0.3 到 +0.8；固定 α，随 θ 每十倍降 0.17–0.28。
       分组后残差的均方根：θ 0.1225、α 0.128、r² 0.140、x 0.141、N 0.176、h_c 0.259（总的 0.267）；θ·log N、θ·log²N、θ·L 为 0.120–0.122，都没有把 α 的依赖去掉。
       噪声底约 0.08，所以还有约 0.09 的结构没有被任何单一变量解释。
- 判读：余项的压低不是记账效应：它在固定 θ 时与 A 的大小无关。它是余项本身在 N 方向的短周期（周期 1/θ ≲ 10³）上功率低于 GUE 零点模型，
  θ 是主变量，另有随 N 的次要依赖。来源未明；用户提出的有限高度刚性（α 接近 1）解释了次要依赖的方向，但解释不了在固定 α 时随 θ 的变化。
  对原题（同意用户第 (2) 点的实质）：随机部分的带方差 86% 在 h_c < 1000 的带里、96% 在 h_c < 5000 的带里（GUE 世界，完整带）。
  这些带在 N ≥ 10⁶ 时 θ ≤ 3·10⁻⁴，R 与 GUE 持平；N ≈ 10⁵ 时 θ 约 10⁻³，R 约为 0.75–0.9 vG。压低主要发生在方差本来就小的高带。所以"R < GUE"不是对界有用的证据；对界有意义的是 R 在主导的低带上处于随机水平，以及 A 的界（待读上面的文献）。

### BS 第二期：结果（2026-12-14；服务器会话在按小时计费的 4090 机器上运行，结果在 bs2/，sha256 见 bs2/sha_bs2.txt，本机 sha256sum -c 全部 OK；主会话核对脚本 bs2_eval.py sha 1e965a45b4328c47，输出 bs2_eval_out.txt）
- 运行：朋友的服务器连不上，用户定了改用按小时计费的那台（10 核 20 线程、90 GB、RTX 4090）。正式运行 05:14–05:36 UTC：real 422 s，四个 GUE 世界各 178–194 s，带内统计 132 s，内存峰值 9.1 GB。
  程序（服务器会话写）：bs2_zeros.py 5519469a77280f33，bs2_core.py 34cde551351d819c，bs2_gpu.py ea03b573b798fa4d，bs2_world.py fdac9fc04a958175，bs2_within.py beefad8c8f87b4f2。运行笔记见 bs2/run_notes.md。
  流量：上传约 15 MB（其中 14 MB 是本机算的零点，只用来对照），下载约 5.6 MB。
- 与规格不同的地方（服务器会话定的，看结果之前）：
  - 对循环改在显卡上算（CuPy）：分箱和带的归属不变，只有箱内加法的顺序不同。显卡版对 CPU 版相对差 6.1·10⁻¹⁵，CPU 版对第一期程序 7.9·10⁻¹⁶。
  - 事件取细网格上全部局部极大，再在 ±10 × 2·10⁻⁷ 上加密。
  - 洗牌种子：5.4 用 54，P1 用 4048，P2 用 4049；P1、P2 的平移取 25 个细格步的整数倍，让包络和带一起移动。
  - 注入 y₀ 取 log(4.47·10¹⁰)；注入点取 y₀ ± 0.01 内 |Z| 最大的点。
  - (6.2) 只做了第 53、66 带。
- 校验，全部通过：
  - (Z1) 零点 1747146 个，N₀(10⁶) = 1747145.509。
    - 23 个下标检查点与 mpmath.zetazero 最大差 5.1·10⁻⁹。
    - 300 个随机 t 上 |Z_RS − siegelz| 最大 8.9·10⁻⁹。
    - 前 138069 个与第一期最大差 7.3·10⁻¹²；与本机 Windows 上同一程序的结果最大差 2.3·10⁻¹⁰。
  - (V1) 五个世界的对数都与直接计数相同。
  - (V2) 第 53 带 3.5·10⁻⁷ s_m，第 66 带 1.8·10⁻⁶ s_m。
  - (V3) 第一期 53 带在 50 个点上 |ΔC_m|/s_m ≤ 1.7·10⁻⁷，五个世界都是。
  - (V4) GUE 世界 10⁵ 以下的点与第一期最大差 4.4·10⁻¹¹。
- 预测逐条：
  (Z2) 对：
       - 个数 1747146；γ_{10⁶} = 600269.677012445。
       - (10⁵, 10⁶] 里最小间距 0.00296（t = 663318.51），接下来的是 0.0057、0.0064、0.0068、0.0074。
       - 重扫找到 2 对藏在同一格里的零点：t ≈ 273193.663/273193.669，712004.0005/712004.0069。
  (Z3) 对：对数 620983067139，与光滑密度积分 6.2098·10¹¹ 的相对差小于 5·10⁻⁶。
  (L1) 对：c_new = 0.863（[0.70, 1.00]），c_new/c_old = 0.958（[0.85, 1.15]）。对立假设"没有 log 因子"预测 1.20–1.37，被排除。
       斜率错：1.290，注册区间 [0.8, 1.25]。原因是中等 x 处余项随 θ 被压低（见"BS2 律的核查（续）"），超出量小的格子被压得多，log-log 斜率变陡。
  (L1′) 对：0.863 在 0.895 ± 0.08 内。
  (L2) 对：8 个格子全在区间内。
       - m = 78：D_8 2.215，D_9 1.134，D_10 0.999。
       - m = 66：D_7 2.744，D_8 1.217。
       - m = 53：D_7 1.261，D_9 1.004，D_10 0.996。
  (L2′) 对：85 格，实测/预测的 (A² − 1) 中位数 0.900（四分位 0.744–0.978）。
  (L4) 对：改用第二期 GUE 方差，中位数 0.896。
  (L3) 两条都错：
       - Y‴ 上最高 4 带的 A − 1 平均 −0.0032（注册 [0, +0.025]，律给 +0.009 到 +0.015），噪声约 0.003。
         x ≈ 0.2 时实测没有超出；这与 D_6 低带的情形一致：分母大时，实际的算术部分只有逐项公式的 0.2–0.8。律在小 x 处高估。
       - Y″ 上前 61 带有 5 条超出 GUE 的 3 倍标准差，都是偏低：m = 30、31、41、44、47，h_c = 7·10³–3·10⁴，比 GUE 低 2–3%。
         这条门槛用 4 个世界估标准差（自由度 3），定得不对。前 61 带的中位数比值是 0.994。
  (P1) Y‴，79 带，12 项过 6 项：
       (a) 真实世界的 q‴ 相关均值 −0.0002、标准差 0.0468，都在洗牌区间 [−0.0012, +0.0012]、[0.0427, 0.0475] 内；
           但 GUE 世界 g103 的均值、g103 和 g104 的标准差落在区间外（GUE 的标准差 0.040–0.043，系统地偏低）。按注册的"GUE 世界同样"，判错。
       (b) P(K‴ ≥ 3) 对（0.0507，区间 [0.0443, 0.0554]）；max K‴ = 8 错（区间 [5, 7.025]，40 次洗牌里有 1 次到 8）。
       (c) hi5k 错：平均 P_hi +2.662（区间 [2.115, 2.651]），F_hi 0.670（[0.623, 0.662]），GUE 2.23–2.56。hi50k 对：+1.934、0.662。
       (d) 对：份额最大差 0.018。
       (e) 对：max|Z₂| = 1.1788，在 N = 9.458·10¹⁰（第一期 BSR 的最大值也在这里，当时 1.127），秩 40/41。
       (f) η = 1 对：是 Y‴ 上最大事件，P_hi 6.53、4.19，99% 分位为 4.05、3.59。η = 0.75 也是最大事件，P_hi 4.90（hi5k 过 99%）。
           η = 0.25 错：hi50k P_hi 4.47，超过 95% 分位 3.11。这次取到的点离 y₀ 1.7·10⁻⁴，高带上的注入已经散掉，取到的是 |Z| 最大处的背景。hi5k 3.22 在 95% 以下。
       按注册的判读规则，朝"更对齐"出界的几项都查了：
       - 程序校验都过，GUE 世界没有这种偏差；
       - 按律，Y‴ 上没有残留的算术部分（见 L3）；
       - 第一大事件主要由低带、中带撑起，各组份额与洗牌的头号事件相近：h < 1562.5 的三组占 0.78，新加的 26 带只占 5%；
       - hi5k 的偏高分散在 20 个事件上：去掉第一大事件后平均 2.657，只有 2 个事件超过单事件 95% 分位（期望 1 个）。
       记为：Y‴ 上没有塔；hi5k 的符号一致性有约 2.1σ 的分散偏高，另有 max K‴ 在洗牌分布的边上。P1、P2 共 22 项、彼此相关，这个程度可以是偶然，留着看。
  (P2) Y″，61 带，10 项过 7 项：
       (a) 真实世界都在区间内，GUE 世界 g104 的均值、g103 的标准差在区间外，判错。
       (d) 份额最大差 0.021，超过 0.02，判错。
       其余都对：P(K ≥ 3) 0.0276，max K 6，P_hi +2.120（区间 [1.872, 2.496]），F_hi 0.651，秩 27/41，η = 1 看得见（6.07 > 3.96），η = 0.25 看不出。
  (E) 每段用本段归一，前 5 事件，hi50k：
       - D_6 对：+5.368，高于洗牌区间 [3.085, 4.320]；hi5k 同样。
       - D_10 对：+1.918，在 [1.442, 2.449] 内。
       - D_5 错：+4.243，在 [3.834, 5.721] 内。这里高带的算术部分是 GUE 的 10–48 倍，洗牌后的头号事件同样由它们撑起，这个检验分辨不出。
       - D_7 错，而且方向相反：+1.634，低于区间 [2.030, 3.024]；hi5k +2.388，也低于 [2.480, 3.354]。
         同时 D_7 的 hi50k 包络强烈正相关：q 相关均值 +0.178，GUE 约 0。也就是说，算术部分在各带同时变大，但符号不一致，头号事件在别处。
       - D_8、D_9 只报告，都在区间内。
  (W) 全对：
       - 间距方差：八度 6–9 实测 0.1643、0.1656、0.1666、0.1672，预测 0.1639、0.1649、0.1658、0.1664，差 0.0004–0.0008，都偏高一点；GUE 0.1795–0.1801。
       - Σ²(20) 每个八度都低于 GUE：0.384、0.369、0.357、0.350，GUE 约 0.65。
       - α ∈ [1.1, 3] 上 F 的平均 1.0052、1.0044、1.0036、1.0030；GUE 0.9994–1.0010。
  (A) 对：[10⁶, 10⁷) 上 corr(Z₂, (S − cN − A_{<Q})/N) = 0.9683（斜率 0.986，解释 93.7%），corr(Z₂, R/N) = 0.8032。
      [10⁵, 10⁶) 只报告：0.737、0.497。
- 其他数：
  - 各十进段 Z₂ 的标准差 0.619、0.316、0.261、0.252、0.248、0.261；max|Z₂| 3.073（N = 1.39·10⁵）、1.763、1.133、1.125、0.978、1.179。
  - 全程前 10 个事件都在 N ∈ [1.04·10⁵, 2.4·10⁵]，|Z₂| = 2.82–3.07。
- 对第一期的复核（未注册，bs_d5check.py sha 87a7a7d5818ee74f，输出 bs_d5check_out.txt）：第一期的零点（≤ 10⁵）、hi = h_c ≥ 5000 的 27 带、前 20 事件，按本段的 s_m 归一、在本段内洗牌。
  - D_5：P_hi +3.684，洗牌区间 [2.262, 3.113]（均值 2.636），GUE 1.89–1.97。照第一期的全程 s_m 算是 +7.347，同样的本段洗牌给 [4.51, 6.21]。
  - D_6：+2.499，区间 [1.870, 2.434]。
  - D_7–D_10 都在区间内。
  所以第一期 D_5 的跨带对齐在正确的零假设下仍然成立，但"P_hi 7.35 对零假设 2.1–3.1"是全程归一和全程洗牌放大的：本段归一下超出约 1.0（均值 2.64 → 3.68）。
  第一期结果条目和 band_survey.md §5 里的这句话以此为准。
- 判读（按注册规则）：
  - 校验全过。
  - 标度律的主体成立：c ≈ 0.86–0.90，log 因子在；在 x ≈ 0.2 以下高估。
  - 带内统计的 1/L 律延续到 10⁶。
  - P1、P2 的真实世界没有塔，几项边缘偏差记为待看。
  - 算术区的跨带对齐不是一律的：D_6 有，D_5 分辨不出，D_7 包络一致但符号不一致。
  - 有限高度的证据，不证明原题。

### BS2 律的后续：换算核对、有限高度项、论文用的表述（2026-12-14，未注册的分析，回应用户的四点；bs2_lawfit.py，输出 bs2_lawfit_out.txt）
- (1) 用户问 0.895 怎么来：由 c₀ := √(K′/2π²) = 0.7799 出发，登记约定下的 c 还要乘四个因子。
  - 十进段平均：x 取段的对数中点，而 𝒜² − 1 ∝ 1/N 是在段上平均的，⟨N_mid/N⟩^{1/2} = (0.9·√10/ln 10)^{1/2} = 1.1118；
  - log(h/2π)/L：1.028–1.035；
  - (L²/(L² − 0.645))^{1/2}：1.003–1.004；
  - GUE 校准 1/1.003。
  乘起来是 0.8947，与对无参数预测做最小二乘得到的 0.8946 一致。
  用户算的 0.80–0.81 少了十进段因子（去掉它得 0.8047）。所以实测 0.8633 比预测低 3.5%，不是高 6%；这 3.5% 与余项压低给的 (A² − 1) 比值中位数 0.90 一致（√0.90 ≈ 0.95）。
- (2) 有限高度项：𝒜² − 1 = κP − b/L_b，P 是格子的无参数算术份额，L_b = log(h_c/2π)，权重取自 GUE 散布。
  - κ = 1，用 Y‴ 上 m = 75–78 加上十进段里 x ≤ 0.2 的 178 格拟合：b = 0.121 ± 0.016（约化 χ² 2.74）；
  - 只用新带的 37 格：b = 0.145 ± 0.022；
  - 只用 Y‴ 的 4 格：b = 0.27 ± 0.04（这 4 格的噪声和 b/L 同量级）。
  - 加上 −b/L 后，x ≤ 0.05 与 0.05 < x ≤ 0.2 两组的加权平均残差从 −0.005、−0.015 变为 +0.009、−0.002；但 0.2 < x ≤ 0.6、0.6 < x ≤ 3 两组仍为 −0.046、−0.173。
  - 全部 300 格联合拟合 κ 和 b：κ = 0.876 ± 0.007，b = 0.28 ± 0.02，约化 χ² 8.4，拟合差。
  - L1 的斜率去掉 b/L 后从 1.290 降到 1.213，回到登记区间 [0.8, 1.25] 内。
  判读：小 x 处的高估可以用一个 −b/L 项吸收，b ≈ 0.12，量级与间距方差的 0.1615/L 相同（同源的说法是启发，未证）；中等 x 处的缺口不是 1/L 形式，它就是"BS2 律的核查（续）"里由 θ 决定的余项压低，要用 θ 的函数描述。
- (3) 用户指出 Y‴ 的边缘偏差不宜视为显著：秩 40/41 相当于 p ≈ 0.05；95% 区间由 40 次洗牌估计，端点误差与超出量 0.011 同量级；且 max|Z₂|、hi5k、hi50k 三项同时检验。同意。复检的登记见下一条。
- (4) 论文用的定量表述（用户提出，这里写明各部分的性质）：记 T_b := 1.35√N/log N（障碍世界零点区间的上端）。
  - [命题，初等] 对 h ≤ T_b：x = h/(√N log(h/2π)) ≤ 1.35/(log N · log(T_b/2π)) = (2.7/log²N)(1 + O(log log N/log N))。
  - [启发 + 数值] 由放大律，这些带里算术部分占方差的份额 𝒜² − 1 ≤ c²x² = O(log⁻⁴N)；算术相干只在 x ≳ 1，即 h ≳ ½√N log N 时显著。两个高度区间相隔 ≍ log²N 倍。
  - 成立的范围与缺口：
    - 律只在 h ≤ 4.76·10⁵、N ∈ [10⁵, 10¹¹]、x ∈ [0.1, 3] 上检验过；
    - 它说的是窗口上的二阶矩，不是逐点对齐；
    - 其中算术一侧（奇异级数带通的均方上界）是关于显式算术函数的命题，有希望写成引理，未证；
    - 随机一侧的 Δh L²/(πh²) 依赖零点对相位独立，即零点的四点关联，黎曼定理推不出。

### 注册：Y‴ 复检 BS2R（2026-12-14，先于运行；运行要用服务器上的带系数，等用户定）
- 背景：BS2 的 P1 里，max|Z₂| 在 41 个值中秩 40，hi5k 平均 P_hi 超出洗牌 95% 区间 0.011。区间只由 40 次洗牌估计，且三项同时检验（用户的意见）。
- 做法：
  (a) 同一个 Y‴、同样的事件和归一，洗牌 2000 次。三个统计量 T₁ = max|Z₂|、T₂ = hi5k 的 20 事件平均 P_hi、T₃ = hi50k 的同一量；
      单侧 p_i := (1 + #{洗牌 ≥ 真实})/2001，对 (p₁, p₂, p₃) 做 Holm 校正。
  (b) 独立区间 Y⁗ := [log 10¹¹, log 10¹²]，79 带，用 Y⁗ 自己的 s_m、q_m，同样三个统计量，洗牌 2000 次，Holm 校正；GUE 四个世界算同样的统计量作对照。
  (c) 校验：Y⁗ 离展开中心 YC 更远，第 53、66 带各取 Y⁗ 里 2 个随机 y，|C_分箱 − C_精确| ≤ 10⁻³ s_m。
- 预测：
  (R-a) Y‴：p₁ ∈ [0.01, 0.10]，p₂ ∈ [0.005, 0.08]，p₃ ≥ 0.2；Holm 校正后三项都 ≥ 0.05。
  (R-b) Y⁗：Holm 校正后三项都 ≥ 0.05；GUE 四个世界的三项都在真实世界洗牌分布的 2.5%–97.5% 分位之间。
  (R-c) 校验通过。
- 判读：
  - (R-a)、(R-b) 都成立 ⟹ 记为"Y‴ 上的偏差是零假设下的波动"。
  - (R-a) 校正后仍 < 0.05，而 (R-b) 成立 ⟹ 记为 Y‴ 上一处孤立的偏差，不推广。
  - (R-b) 校正后 < 0.05 ⟹ 先查程序和 GUE 世界，再看事件的逐带结构和放大律在 Y⁗ 上的 x（应约为 0）。

### BS 探索：原始结构的四项检查（2026-12-14，用户提出，不预设假设；未注册的探索，看到的结构在下一条登记，换独立数据检验）
脚本：bs_explore_resid.py、bs_explore_field.py、bs_explore_phasor.py、bs_explore_cluster.py；图 bs_fig_resid.png、bs_fig_field.png、bs_fig_phase.png、bs_fig_phasor.png。
- (4) 拟合后的残差。
  - 第二期，格子 = 带 × 四分之一十进段，残差 := 实测 𝒜² − 1 − (P − 0.121/L_b)；噪声用汇总模型：一个带方差的相对标准差 = k/√(窗口 × 2Δh/2π)，k = 1.14。只看 θ ≤ 0.05 的格子。
    - x ≈ 1 线与 θ = 10⁻³ 线之间有一条清楚的负残差带，就是由 θ 决定的余项压低；放大律加 −b/L 没有包含它。
    - θ < 10⁻⁴ 的 1082 格：平均 z = −0.41，平均 z² = 2.29。
    - Y‴ 的 237 格：平均 z = +0.03，平均 z² = 1.15；Y‴ 上的边缘信号在带方差里看不到。
  - 第一期细格子，减掉 θ 的滑动中位数后：残差均方根 0.119；用 GUE 单窗方差的离散程度预测的噪声是 0.131，χ²/n = 1.22。按带平均的残差均方根 0.032，纯噪声给 0.035。
    更正"BS2 律的核查（续）"里的说法：所谓"约 0.09 的、没有被任何单一变量解释的结构"，是把噪声底估低了（当时用 0.08）。剩下的超出约两成，与随 N 的次要依赖相符。
- (1) 单零点带的二维场，A_B(s) := Σ_{γ∈B} e^{iγs}，88 带到 10⁶，s ∈ [0, 30]，真实零点与 GUE 世界 101 并排。
  - 真实零点有、GUE 没有的结构：一是 s = k log p 处的竖线（素数幂，Landau–Gonek 的峰）；二是 m = 1 线右侧的一条细亮线。
  - 沿 α := s/log(γ_c/2π) 归并，取 γ_c ∈ [3·10³, 9·10⁵] 的各带，真实减 GUE：
    - α ∈ [1.05, 1.10)：+0.218 ± 0.021；
    - α ∈ [1.00, 1.05)：−0.046 ± 0.014；
    - α ∈ [1.10, 1.30) 各箱：+0.04 到 +0.07；
    - α ≥ 1.6：平均 +0.001，最大偏差 2.8σ。α = 2、3、4 处没有 Bragg 特征。
  - [启发] α_h := 1 + log h/log(γ/2π) 对应移位 h 的素数对：
    - h = 2 在 γ ≈ 10⁵ 时落在 α ≈ 1.07，对应孪生素数，𝔖(2) = 1.32；
    - h = 1 处的凹陷对应 𝔖(1) = 0；
    - h = 6 的 𝔖(6) = 2.64 落在 α ≈ 1.19。
    换成 (log γ, s) 平面，那条亮线就是 s = log(γ/π)。第一期、第二期 F(α) 在 α ≈ 1.1 的鼓包就是它。这应是文献中 F(α) 与 Hardy–Littlewood 的联系，出处未核对。
  - 相位图：真实与 GUE 都像噪声，只有低带有可见的结构。
- (2) 单零点带在 s₀ = log(N/2) 处，N 取各段事件和同样多的随机 N：
  - 跨带相位相干 c(Δ) := 对各带平均 |按 N 平均的 e^{i(φ_B − φ_{B+Δ})}|。对事件、随机 N、同一位置的 GUE 世界和洗牌，Δ = 1..8 都在随机水平 0.198 附近，在 0.175–0.221 之间。
  - 各带功率和局部峰偏移（群延迟），事件与随机 N 没有系统差别。
- (3) 第一期 61 带在事件处的相量图：
  - D_5 的事件里，高带连成一段方向一致的长链；D_8、D_10 和第二期 Y‴ 最大事件的位置，主要由几支大的低带箭头撑起，高带是短的随机折线。
  - 局部成簇 e(Δ) := 相邻 Δ 带相位一致性减去远距离的基线，以洗牌后头号事件作零假设（每段 30 次）：
    - D_5：e(1) = +0.217，零假设 +0.007，5 事件平均的标准差 0.033；
    - D_8：+0.023 对 −0.031 ± 0.039；
    - D_10：+0.002 对 −0.029 ± 0.048。
    相干比都在零假设内。局部成簇只在算术区出现。

### 注册：探索中看到的结构，换独立数据检验（2026-12-14，先于运行；探索见上一条）
- (X1) 单零点 F(α) 的素数对结构。数据：零点 γ ∈ [10⁶, 2·10⁶]（本地新算，此前没有用过），1/8 八度带中心在其中的 8 带，做法同 bs_explore_field.py；参照值 1（GUE 的 F(α) 在 α > 1 时为 1，GUE 世界 101 在已看过的高度给出 0.998）。
  记 L := log(γ_c/2π)，α_2 := 1 + log 2/L，约 1.056。预测：
  (X1a) α ∈ [α_2 − 0.015, α_2 + 0.015] 上 8 带合并的平均功率 ≥ 1.08。
  (X1b) α ∈ [1.000, 1 + log 1.5/L] 上的平均功率 < 0.98。
  (X1c) α ∈ [1.0, 1.2] 上，按 0.005 分箱后功率最大的箱，中心离 α_2 不超过 0.01。
  (X1d) α ∈ [1.6, 4.0] 上的平均功率在 1 ± 0.02 内，没有 Bragg 特征。
  另检：新零点的个数与 N₀(2·10⁶) 之差 < 1.5；10⁶ 以下与已有零点表一致到 10⁻⁹。
- (X2) 事件处的局部成簇。数据：第一期 61 带，十进段 D_6、D_7、D_9（此前没有做这项），做法同 bs_explore_cluster.py，换新种子。预测：
  (X2a) D_6：e(1) 的真实均值减零假设均值 > 1.5 个零假设标准差（D_6 的高带仍有算术成分）。
  (X2b) D_7、D_9：|e(1) 真实 − 零假设| < 2 个零假设标准差。
- (X3) 有限高度项，并入 BS2R 的 Y⁗ 运行：对 m ≥ 13 的带，(𝒜² − 1)·L_b 的加权平均 ∈ [−0.18, −0.06]，即 b = 0.12 ± 0.06。
- 判读：X1 成立 ⟹ 记为"单零点 F(α) 在 α_2 = 1 + log 2/L 处的峰和 α = 1 处的凹陷，在独立高度上复现，与素数对 h = 2、h = 1 对应"（启发层面的解释，不是证明）。
  X1 不成立，就照记，并检查探索中的峰是否来自分带或平滑的方式。X2、X3 同样照记。

### 探索结构的独立检验：X2 结果（2026-12-14；bs_explore_cluster_X2.py，种子 41，输出 bs_explore_cluster_X2_out.txt）
- (X2a) 错：D_6 的 e(1) 真实 −0.011，零假设 −0.013，5 事件平均的标准差 0.048，差 0.04 个标准差（预测 > 1.5）。相干比真实 2.29，零假设 2.61 ± 0.27。
- (X2b) 对：D_7 差 +0.059，即 1.26 个标准差；D_9 差 +0.005，即 0.12 个标准差。
- 判读：事件处的局部成簇只在第一期的 D_5 出现，那里最高带 x ≈ 9.5；到 D_6（x ≈ 3）已经没有。它是深算术区的现象。
- X1 在算新零点（[10⁶, 2·10⁶]），X3 并入 BS2R，等用户定服务器。

### 注册：X1 的补充，素数对结构的位置和强弱（2026-12-14，先于 X1 运行；两种模型并列登记，由数据定）
- 数据：零点 γ ∈ [1.0377·10⁶, 1.9028·10⁶]，切成 1/64 八度的窄带，共 56 带。窄带是为了把结构分开：h 求和的有效长度 W ≈ H/(2π·Δγ/γ) ≈ 14.6H；
  八分之一八度时只有 W ≈ 1.76H，结构会被抹平。
- 量：K_B(s) := |A_B(s)|²/n_B，在宽 0.004 的格子里平均 16 个随机点；σ := s − log(γ_c/2π)，即 e^σ = H；K(σ) 为 56 带的平均。
  D(σ*) := |σ − σ*| ≤ 0.02 上 K 的平均减去基线，基线取 σ ∈ [0.1, 3.0] 上 K 的中位数。
- 用户的模型（文献：Bogomolny–Keating 的 Hardy–Littlewood 修正）：σ = log h 处的结构随 𝔖(h) − 1 而变。
  (X1e-i) 偶数 h = 2, 4, 6, 8, 10, 12 处 D > 0，奇数 h = 3, 5, 7, 9, 11 处 D < 0。
  (X1e-ii) 强弱次序：min(D(log 6), D(log 12)) > max(D(log 2), D(log 4), D(log 8))，D(log 10) 居中。
- 我的模型（启发）：K_B(s) − α ≈ (1/L) Σ_{h≠0} (𝔖(h) − 1) e(h/H) w(h/W) 是 𝔖(h) − 1 对 h 的 Fourier 变换，取值点是 1/H。
  由 𝔖(h) − 1 = Σ_{q≥2} μ²(q) φ(q)⁻² c_q(h)，峰在 H = q/a（a/q 既约），峰高 ∝ μ²(q) φ(q)⁻² · q/a，σ 方向的宽度约 1/14.6 ≈ 0.07。
  (X1f-i) σ = log 3、log 5、log 6、log 10 处 D > 0；σ = log 7 处 D ≥ 0。
  (X1f-ii) σ = log 4、log 8、log 9、log 12 处 |D| < D(log 2)/3，因为 μ(4) = μ(8) = μ(9) = μ(12) = 0。
  (X1f-iii) 相对高度：D(log 6)/D(log 2) ∈ [0.4, 1.1]（模型 0.75），D(log 3)/D(log 2) ∈ [0.15, 0.6]（0.375），D(log 10)/D(log 2) ∈ [0.1, 0.5]（0.31）。
- 判别：两模型在 σ = log 3、log 4、log 5、log 7、log 8、log 12 这 6 处方向相反或一个有一个无。哪个模型在这 6 处对上至少 5 处，就记为它被支持；都不到，照记。

### 探索结构的独立检验：X1 结果（2026-12-14；新零点到 2·10⁶，bs2/t3/zeros_bs2_2e6.npy；bs_explore_X1.py、bs_explore_X1ef.py，输出 bs_explore_X1_out.txt、bs_explore_X1ef_out.txt，图 bs_fig_X1ef.png）
- 校验：零点 3714926 个，N₀(2·10⁶) = 3714925.742，差 0.258；10⁶ 以下与已有表一致，最大差 0；第 2·10⁶、3·10⁶ 号和最后一个零点与 mpmath.zetazero 相差 ≤ 2.3·10⁻¹⁰。
- (X1a) 对：8 带在 α₂ ± 0.015 上的平均功率 1.170（判据 ≥ 1.08），单带 1.13–1.22。
- (X1b) 对：[1, 1 + log 1.5/L] 上 0.962（< 0.98）。
- (X1c) 对：功率最大的 0.005 箱在 α = 1.0575，α₂ 的平均 1.0561，差 0.0014。
- (X1d) 对：α ∈ [1.6, 4.0] 上 0.9978。也就是说，γ ∈ [10⁶, 2·10⁶] 上 m = 2, 3, 4 的 Bragg 线都没有超出。
- (X1e) 用户的模型，错：
  - 符号对 4/12；
  - D(log 12) = −0.022，不强于 D(log 2) = +3.77；
  - 在 log 4、log 8、log 9、log 12 处都没有结构，log 3、log 5、log 7 处是峰，不是谷。
- (X1f) Farey 模型，三项都对：
  - D(log 3) = +1.36，D(log 5) = +0.54，D(log 6) = +2.89，D(log 10) = +1.17，D(log 7) = +0.34；
  - |D(log 4, 8, 9, 12)| ≤ 0.12，判据 < 1.26；
  - D₆/D₂ = 0.767（模型 0.75），D₃/D₂ = 0.361（0.375），D₁₀/D₂ = 0.311（0.31）。
  - 6 个判别点：Farey 模型 6/6，用户的模型 0/6。
- 自动找到的峰（高出基线 4 个噪声以上），e^σ 与对应的 q/a：
  1.197 ≈ 6/5，1.504 ≈ 3/2，2.006 ≈ 2，2.992 ≈ 3，3.333 = 10/3，5.013 ≈ 5，6.001 ≈ 6，7.015 ≈ 7，9.974 ≈ 10，14.01 ≈ 14，15.00 = 15，
  另有 1.000（q = 1）和 0.856 ≈ 6/7（1/H = 7/6 ≡ 1/6 mod 1）。q 全是无平方因子数。
  峰高与 μ²(q)φ(q)⁻²·q/a 的比，取 H = 2 为 1：
  | H    | 实测 | 模型  |
  |------|------|-------|
  | 6    | 0.73 | 0.75  |
  | 3    | 0.37 | 0.375 |
  | 10   | 0.31 | 0.31  |
  | 14   | 0.19 | 0.19  |
  | 3/2  | 0.18 | 0.19  |
  | 5    | 0.15 | 0.16  |
  | 6/5  | 0.14 | 0.15  |
  | 15   | 0.10 | 0.12  |
  | 7    | 0.098| 0.097 |
  | 10/3 | 0.092| 0.104 |
- 判读：
  - [数值 + 启发] γ ∈ [10⁶, 2·10⁶] 上，单零点形状因子在 α 略大于 1 处的细结构，是 Hardy–Littlewood 奇异级数的 Farey 谱：
    K_B(s) − α ≈ (1/L) Σ_h (𝔖(h) − 1) e(h/H) w(h/W)，峰在 H = e^{s − log(γ/2π)} = q/a，高 ∝ μ²(q)φ(q)⁻²·q/a。
  - 用户提的 σ = log h、强度随 𝔖(h) − 1 的对应不成立：Bogomolny–Keating 的修正写在 h 空间，我们量的是它的 Fourier 对偶。
  - 和放大律的关系：两处用到的是同一组系数 μ²(q)φ(q)⁻²（Ramanujan 展开），一个出现在零点对和的带方差里，一个出现在单零点的对关联里。
  - 文献里是否已有这个 Farey 形式，未核对。

### X1 结果的更正（2026-12-14，用户的意见，经服务器会话转来；bs_bragg_lines.py，输出 bs_bragg_lines_out.txt）
- 出处（用户提供，式号以原文为准，未核对）：Farey 形式见 Bogomolny, Spectral statistics and periodic orbits，arXiv nlin/0011023，§3.1 式 (95)：
      K^off(t) = (1/4π²) Σ_{(p,q)=1} (μ(q)/φ(q))² (q/p) δ(t − d̄ − (1/2π) log(q/p))。
  Keating–Smith，arXiv 1903.07057，式 (4.10)–(4.16) 用同一表示反推 Hardy–Littlewood。所以 X1f 是对已知启发式公式的逐峰数值检验，不是新结构。
  "X1 结果"里"文献里是否已有这个 Farey 形式，未核对"一句以此为准；"用户提的对应不成立"仍然成立，但要说明那是对 h 空间修正的一种误读，公式本身是已知的。
- 公式更正：我写的 K_B − α ≈ (1/L) Σ_h (𝔖(h) − 1) e(h/H) w(h/W)，配上 𝔖(h) − 1 = Σ_{q≥2}，不会在 H = 1 处出峰。
  但实测 D(0)/D(log 2) = 7.30/15.17 = 0.48，与上式 q = p = 1 一项给出的 1/2 一致。H = 6/7 处的峰是 p > q 的项：实测 0.099，公式 (1/4)(6/7)/2 = 0.107。
  H = 3/4 在扫描范围的边上，实测约 0.07，公式 0.094。所以求和应取 q ≥ 1，减掉的那一项应理解为连续平均。
  我原先把 H = 6/7 解释为 1/H ≡ 1/6 mod 1，这和 p > q 的项是同一组点，写法以 Bogomolny 的为准。
- Bragg 线的同口径数值（用户的第 3 点）。蓝图 B5 原来那两行口径不一致：γ ≤ 10⁶ 一行是 α ≥ 1.6 上真实减 GUE 的平均，另一行是 [1.6, 4] 上的全区间平均。
  现在只取 α ∈ [m − w, m + w]：
  | 范围 | m | w = 0.025 | w = 0.01 |
  |------|---|-----------|----------|
  | γ_c ∈ [3·10³, 9·10⁵]，真实减 GUE | 2 | −0.008 ± 0.012 | −0.054 ± 0.020 |
  | 同上，只到 γ ≈ 1.4·10⁵ | 3 | +0.003 ± 0.020 | +0.075 ± 0.031 |
  | 同上，只到 γ ≈ 1.1·10⁴ | 4 | +0.037 ± 0.053 | −0.006 ± 0.083 |
  | γ ∈ [1.04·10⁶, 2·10⁶]，真实减 1 | 2 | −0.006 ± 0.011 | −0.023 ± 0.017 |
  | 同上 | 3 | +0.008 ± 0.012 | +0.005 ± 0.017 |
  | 同上 | 4 | −0.005 ± 0.011 | −0.005 ± 0.019 |
  第二段高度没有 GUE 世界，所以用 1（α > 1 时 GUE 的值）作参照。12 个值里没有超过 3σ 的，最大的一个偏低。蓝图 B5 的说明已换成这张表的数。

### BS2R 核对细则与补充登记（2026-12-14，先于任何 BS2R 结果；核对脚本 bs2r_eval.py、bs2r_datacheck.py，已用服务器会话的本地小测试 bs2/t5 和第二期 P1 的重放测过）
- p 值与 Holm（R-a、R-b）：
  - 单侧 p_j := (1 + #{t ≤ N : T_j^(t) ≥ T_j^real})/(N + 1)，N = 2000，j = 1, 2, 3；
  - Holm：p_(1) ≤ p_(2) ≤ p_(3)，校正后 p̃_(i) := max_{k ≤ i} min(1, (4 − k)·p_(k))。"三项都 ≥ 0.05"等价于 3·min_j p_j ≥ 0.05。
  - 重放第二期 P1（40 次洗牌）得 p₁ = 2/41 = 0.0488、p₂ = 1/41 = 0.0244，与当时的秩 40/41、hi5k 2.662 > 97.5% 分位 2.651 一致。
- R-b 的 GUE 条件：分位用 numpy 线性插值，区间含端点；4 个世界 × 3 个统计量共 12 项全在 [q_{2.5%}, q_{97.5%}] 内才算成立。
- X3 的权重：登记时没有写明，这里在看到数据前定下。
  - 主统计量 S := Σ_{m=13}^{78} w_m (𝒜_m² − 1) L_b,m / Σ_{m=13}^{78} w_m，其中 𝒜_m² := s_real,m²/⟨s_GUE,m²⟩，L_b,m := log(h_c,m/2π)。
  - w_m := σ_m⁻²，σ_m := 𝒜_m² · k/√n_m · √1.25 · L_b,m，n_m := log 10 · 2Δh_m/2π，k = 1.140。这是残差图用的汇总噪声模型，k 取自第二期四分之一十进段，√1.25 来自真实世界加四个 GUE 世界的平均。
  - 按登记原文，S 不扣算术份额。
- 先于数据算出的数（只依赖带和第二期）：
  - σ(S) = 0.0218；权重 83.6% 在 m ≥ 53，42.8% 在最高一个八度 m ≥ 71。
  - 无参数算术份额 P_m（"BS2 律的后续"(2) 的 P）：P₇₈·L_b,78 = 0.0467，加权平均 E[P·L_b] = +0.0151。
  - 所以 𝒜² − 1 = P − b/L_b 时 E[S] = 0.0151 − b；b = 0.121 给 −0.106。登记区间 [−0.18, −0.06] 相当于 b ∈ [0.075, 0.195]。
  - 另报，不作判读：GUE 散布权重、不加权、扣掉 P 后的 b̂ := −Σ w_m (𝒜_m² − 1 − P_m) L_b,m / Σ w_m、只用 m ≥ 53、逐八度。
- 补充登记 (R-d)，Y‴ 事件处的局部成簇：
  - 数据：bs2r_phasor.npz，79 带复数值 C_m(y)。真实世界 Y‴ 上按 |Z| 排前 5 的事件；零假设为 30 次洗牌各自的头号事件，做法同 X2。
  - 记 e(Δ) := k(Δ) − (1/12)Σ_{Δ'=9}^{20} k(Δ')，k(Δ) := 对 m ≥ 13 平均 cos(arg C_m − arg C_{m+Δ})；ē₅ 为前 5 个事件 e(1) 的均值，μ、σ 为 30 个头号事件 e(1) 的均值和标准差。
  - 预测：|z| < 2，z := (ē₅ − μ)/(σ/√5)。
  - 依据：X2 里 D_6、D_7、D_9 都没有局部成簇；Y‴ 上 x ≲ 0.05。
  - 探索时看过第二期 Y‴ 最大事件的位置在第一期 61 带上的相量图，高带是短的随机折线。79 带的这批数据还没有看过。
- 下载数据的核对：
  - 已到的 GUE 零点表 101–104 与第二期日志一致：点数 1747137、1747141、1747134、1747150；前三个点差 ≤ 4.9·10⁻⁹，日志只印 8 位小数；严格递增；展开间距均值 1.00000–1.00001，方差 0.1798–0.1803。
  - 101 与本机旧副本 t2/zeros_gue_101.npy 最大差 4.7·10⁻¹⁰。
  - sha256 等服务器的清单。
  - 复包络到后用 bs2r_datacheck.py 核对：网格起点和点数、edges、ū；由包络重算的 q 统计量对第二期 P1 和 bs2r_Y4；包络网格上的带标准差对 s‴_m、s⁗_m；相量图 40 个位置上的 C_m 对窗函数 sinc 插值。在缩小的本地测试上（零点到 2·10⁴，34 带）：q 统计量对 bs2r_Y4 一致到印出的全部位数，对 P1 的比较在缩小测试里不适用；带标准差相对差 ≤ 2.3·10⁻⁵；C_m 相对差 ≤ 2.2·10⁻⁵。

### 侧聊的四个想法与用户的审阅（2026-12-14，经侧聊会话转来，用户的原意；没有新计算）
- 背景：侧聊为找"漏掉的突破口"提了四个想法，用户逐条审阅。侧聊同时转来的三点修正此前已经记下：本文件"X1 结果的更正"、r_prime.md 第 52 条、LEDGER 3.2 (h)、blueprint B5 的同口径表。
- 四个想法：
  (1) 用本地零点（到 2·10⁶）直接测 NA′ 和 NA_B 的原量 𝓕_k。
  (2) 用 Farey 结果把 NA′ 拆成三项：对角项、奇异级数均值、HL 误差的加权平均；再看 MRT、Mikawa、GRH 下的 BDH 能覆盖 H 的哪一段。
  (3) 障碍世界没有 Farey 谱，以此区分真实世界和障碍世界。
  (4) 证明算术一侧的引理，即奇异级数带通的均方上界，并做素数侧的短区间方差检验。
- 用户的审阅：
  - 想法 (2) 就是 Goldston–Montgomery 等价在 HL 误差下的写法。记
      E(X;k) := Σ_{n≤X} Λ(n)Λ(n+k) − 𝔖(k)X，T := X/h，J(X,h) := ∫_0^X (ψ(x+h) − ψ(x) − h)² dx。
    由 Σ_{k<h}(h − k)(𝔖(k) − 1) = −½ h log h + O(h) 得
      J(X,h) = hX log(X/h) + O(hX) + 2 Σ_{k<h}(h − k)E(X;k)。
    所以 J ≪ hX log X 等价于"按 h − k 加权的 E 的均值 ≪ T log X"。第三项与 GS 的式 (30) 恒等，这一步不是约化。
  - MRT（Proc. London Math. Soc. 118 (2019)，范围 X^{8/33+ε} ≤ H ≤ X^{1−ε}）和 Mikawa（H ≥ X^{1/3+ε}）界的是 Σ_k |E(X;k)|，丢掉了 k 方向的抵消。
    与所需的界相差 ≍ h(log X)^{−A−1} 倍，而 h 是 X 的幂。
  - 按圆法，J = ∫|S − T|² K_h：主要贡献来自 q = 1 的弧，由高度 ≲ X/h 的零点决定，又回到 𝓕。GRH 下的 BDH 只作用于 q ≥ 2 的弧，对应第二项。
    结论：想法 (2) 只得到等价关系的精确记录，覆盖不了 NA′ 的范围。
  - 想法 (3) 不成立。障碍系统的 ζ_N 与它的素数测度之间同样满足显式公式，"对关联由素数对关联控制"在两个世界里都成立，不是区分性质。
    能起区分作用的只能是 Λ 在整数上的算术输入，而且要强到能控制 q = 1 的弧。Farey 谱属于主弧，即第二项；小 N 处的算术塔就是它产生的，它的存在排除不了塔。
  - 想法 (1) 和素数侧检验都只是有限高度的测量。x ≤ 4·10⁶ 时 NA′ 的范围只到 α ≤ (log x)^{1/3} ≈ 2.5，测出的 sup 𝓕_k/(T log x) 检验不到 α 无界的部分，也检验不了想法 (2) 的方向。
    素数侧在 X = 10¹⁰、h = 10⁵ 的方差数值，Montgomery–Soundararajan arXiv math/0003234 里已经有了。
  - 出处由用户提供，未核对原文：Goldston–Montgomery 1987；Montgomery–Soundararajan，Beyond pair correlation，arXiv math/0003234；同二人，Primes in short intervals，Comm. Math. Phys. 252 (2004)；Matomäki–Radziwiłł–Tao，Proc. London Math. Soc. 118 (2019)；Mikawa；GS 的式 (30)。
- 我的核对：
  - [初等] 把 J 展开成 ∫Δψ² − 2h∫Δψ + h²X，其中 Δψ := ψ(x+h) − ψ(x)。
    对角项为 h Σ_{n≤X} Λ(n)² = hX log X + O(hX)；非对角项为 2Σ_{k<h}(h − k)(𝔖(k)X + E(X;k))。代入上面的 𝔖 和式，即得审阅里的恒等式。
  - [边界条件] 展开时还有一阶矩项
      −2h ∫_0^X (Δψ − h) dx = −2h [∫_X^{X+h}(ψ(t) − t) dt − ∫_0^h (ψ(t) − t) dt]。
    黎曼定理下它是 O(h²X^{1/2} log²X)，按均方是 h²X^{1/2} 量级。所以写成 O(hX) 至少要 h ≤ X^{1/2}/log²X；边界附近的项也在这个范围内才可略去。
    NA′ 里 h = X/T 可以大到 X e^{−(log X)^{2/3}}，那一段要把这些项单列。审阅的结论不受影响。
- 状态：
  - 关闭：想法 (2) 作为通往 NA′ 的路线；想法 (3)。已写进 LEDGER §2。
  - 只能作有限高度的测量：想法 (1)，以及想法 (4) 的素数侧检验。
  - 仍可做的独立小结果：想法 (4) 的前半，奇异级数带通的均方上界，也就是"BS2 律的后续"(4) 里说的那条引理。它只管算术一侧，补不上下面的缺口。
  - 缺口不变：q = 1 的弧上，也就是零点在 α > 1 处的上界。

### BS2R：结果（2026-12-14；服务器会话在按小时计费的 4090 机器上运行，bs2r.py 1126 s、bs2r_save.py 606 s；结果在 bs2/，sha256 见 bs2/sha_bs2r.txt、bs2/data/sha_data.txt，本机 sha256sum -c 全部 OK；核对 bs2r_eval.py sha 0ba74375dae32dd5，输出 bs2r_eval_out.txt，图 bs2r_fig_phasor.png；数据核对 bs2r_datacheck.py sha 1d944824c1de3808，输出 bs2r_datacheck_out.txt；查因 bs2r_diag.py sha 1d1245e9560f373a，输出 bs2r_diag_out.txt）
- 数据：
  - 带系数在显卡上用同一套程序重算，因为第二期的系数只在内存里。与第二期一致：
    - 五个世界 Y‴ 上的 s‴_m 相对差 ≤ 4.8·10⁻¹¹；
    - 各世界的事件位置完全相同；
    - T_real = (1.1788, 2.6621, 1.9341)，与第二期 P1 相同到 5·10⁻¹⁰。
  - 包络：网格、edges、ū 与第二期相同。由包络重算的 q 统计量，在 Y‴ 上与第二期 P1、在 Y⁗ 上与 bs2r_Y4，五个世界逐位相同。40 个相量位置上的 C_m 与包络插值相差 ≤ 2.2·10⁻⁵。
  - GUE 零点表 101–104 与第二期日志一致，见"BS2R 核对细则与补充登记"。data/ 里 9 个文件的 sha256 与服务器清单一致。
  - 带系数留在服务器 [path omitted]：每个世界 95134288 箱，complex64，合计 11 GB。清单的本地副本是 data/coef_sha256_server.txt。
- (R-a) Y‴ = [log(2·10¹⁰), log 10¹¹]，真实世界对自己的 2000 次洗牌：
  - T₁ = max|Z| = 1.1788；零假设均值 1.0603，标准差 0.0843，97.5% 分位 1.2549；p₁ = 0.0920。
  - T₂ = hi5k 的平均 P_hi = 2.6621；零假设 2.3800 ± 0.1510，97.5% 分位 2.6805；p₂ = 0.0345。
  - T₃ = hi50k 的平均 P_hi = 1.9341；零假设 1.8758 ± 0.1577；p₃ = 0.3523。
  - Holm 校正后为 (0.184, 0.103, 0.352)。p 的 Monte Carlo 标准差 ≤ 0.011。
  - 对照登记：p₁ ∈ [0.01, 0.10] 对；p₂ ∈ [0.005, 0.08] 对；p₃ ≥ 0.2 对；Holm 后都 ≥ 0.05 对。R-a 成立。
  - 第二期由 40 次洗牌估出的 97.5% 分位偏低：T₁ 为 1.1748，2000 次给 1.2549；T₂ 为 2.6507，2000 次给 2.6805。
- (R-b) Y⁗ = [log 10¹¹, log 10¹²]：
  - 真实世界：T = (1.0377, 2.2085, 1.8328)，p = (0.924, 0.866, 0.597)，Holm 后都是 1，没有任何偏高。登记的 Holm 部分成立。
  - GUE 对照：12 项里 11 项落在真实世界洗牌分布的 [2.5%, 97.5%] 内。G3（世界 103）的 T₁ = 0.9473，比 2000 个洗牌值都低，而 2.5% 分位是 1.0116。
    登记要求 12 项全在区间内，所以 R-b 不成立。
  - 查因（未登记，结果出来后做，bs2r_diag.py）：
    - T₁ 带量纲。各世界在 Y⁗ 上的 σ_sum := (Σ_m s_m²)^{1/2} 从 0.2404（G3）到 0.2820（G2），真实世界 0.2710。
      其中 86%–90% 来自 m ≤ 12 的低带，那里有限窗口内的方差起伏大，例如第 0 带在 Y⁗ 上只有约 9 个有效样本。
    - 带间协方差可以忽略：不洗牌时的总方差与 Σ_m s_m² 相差 ≤ 2.5%。
    - 按各自的 σ_sum 归一后：G3 的 T₁/σ_sum = 3.94，落在洗牌分布的 17.4% 处；但 G2 的 3.67 落在 1.0% 处。
      Y‴、Y⁗ 两段上 5 个世界共 10 个归一化 T₁，它们在洗牌分布中的位置在 0.010 到 0.908 之间，与均匀分布相容（KS 统计量 0.226，p = 0.61）。
    - 所以 G3 出界来自尺度：洗牌只保留真实世界自己的带方差，代表不了各世界之间 σ_sum 的差别。
    - 登记条件本身也过严：12 项各按 95% 区间判，要求全部在内；各项独立时，零假设下成立的概率只有 0.95¹² ≈ 0.54。这是登记时的设计失误，照记。
- (R-c) 第 53 带误差 1.42·10⁻⁷ s_m，第 66 带 9.54·10⁻⁷ s_m，上限 10⁻³。成立。
- (X3) S = −0.0738 ± 0.0217，约化 χ² 0.92，落在 [−0.18, −0.06] 内，成立。
  - 先于数据算的预期是 E[S] = 0.0151 − b，b = 0.121 时为 −0.106；实测比它高 1.5σ。
  - 扣掉 P 后 b̂ = 0.089 ± 0.022。第二期拟合是 0.121 ± 0.016，两者差 1.2σ。
  - 另报：只用 m ≥ 53 为 −0.083 ± 0.024；不加权 +0.060 ± 0.048，低带噪声大；用 GUE 散布作权重 −0.096 ± 0.009，约化 χ² 3.26，说明 4 个世界估出的散布偏小。
  - 逐八度：m ≥ 45 的五组都为负，在 −0.06 到 −0.15 之间；m ≤ 36 的三组为正，但误差 0.14–0.24。
- (R-d) Y‴ 前 5 个事件的 e(1) 均值为 +0.042；30 个洗牌头号事件为 −0.028，单个标准差 0.094，5 事件均值的标准差 0.042。z = +1.69，|z| < 2，成立。
  - 相干比：前 5 个事件 2.62，头号事件 2.58 ± 0.29，随机位置 0.93。e(Δ) 在 Δ = 1..8 上全部落在零假设带内。
  - 相量图：最大事件由几支低带的长箭头撑起，高带是短的随机折线，与洗牌的头号事件相同。
- （描述，未登记）Y⁗ 上的 q 统计量：
  - 真实世界 q 相关的标准差 0.0396，GUE 世界 0.0352–0.0390；P(K ≥ 3) 0.057 对 0.041–0.057；max K 7 对 6–7。
  - q 相关的标准差在 Y‴（0.047 对 0.040–0.043）和 Y⁗ 上都是真实世界最大。
- 判读：
  - 登记的三条判读规则，要么要求 (R-b) 成立，要么要求 Holm 校正后显著。这次 R-b 只在 GUE 对照的 T₁ 一项上不成立，原因已经查明，是尺度加上登记条件过严；Holm 部分成立。
  - 如实记为：Y‴ 上的边缘偏差在 2000 次洗牌和 Holm 校正下不显著（R-a）；独立区间 Y⁗ 上真实世界没有任何偏高（p ≥ 0.60）。
    没有证据表明 N ∈ [2·10¹⁰, 10¹²] 上有超出零假设的跨带对齐。
  - 有限高度项在独立区间上复现：b̂ = 0.089 ± 0.022，与第二期一致，量级与间距方差的 1/L 修正相同。说两者同源仍是启发。
  - 以后再用"GUE 世界落在真实世界的零假设内"这类对照，只用无量纲的统计量，或者按各世界自己的尺度归一，并对多项比较做校正。

### 算术一侧的引理：奇异级数在频带里的能量（2026-12-14，用户说"开始写引理"；文件 arith_lemma.md；数值 arith_lemma_check.py，输出 arith_lemma_check_out.txt、arith_lemma_check.npz）
- 对象：
  - 加窗变换 F_N(x) := Σ_n Φ(n/N)(𝔖(n) − 1)e(nx)，Φ 是光滑紧支的实窗；
  - 带能量 ℰ_N(θ) := ∫|F_N|² w_θ，w_θ(x) := W(x/θ) 是相对宽 δ 的光滑带权；
  - 对角和 𝒟_N(θ) := N‖Φ‖₂² ∫w_θ dν，ν := Σ_{q≥2} μ²(q)φ(q)⁻⁴ Σ_{(a,q)=1} δ_{a/q}；
  - 分辨参数 z := θ√N = h/(π√N)。
  放大律的 MS_arith 就是带权换成 w_θ/sin²(πx) 后的这个量。
- [引理 1，已证] ν((0, β]) = (K′/3)β³ + O_ε(β^{7/2−ε})：K′ 是权重 μ²(q)φ(q)⁻⁴ 在 0 附近的密度常数。证明是对分子 a 求和，再用积性函数 μ²(q)(q/φ(q))⁴1_{(q,a)=1} 的均值和分部求和。
- [引理 2，已证] θ ≥ N^{−1/2+3ε}，即 h ≥ πN^{1/2+3ε} 时：ℰ_N(θ) = 𝒟_N(θ) + O(N^{1−ε}θ³)，相对误差 O(N^{−ε})。
  - 证明：q ≤ N^{1/2−ε} 的分数两两相距 ≥ N^{−1+2ε}，近似正交；q 更大的尾部按二进块用正性和点的间隔估计。
  - 推论：在这些带里，放大律的算术部分严格等于 (K′/2)∫θ²/sin²(πθ)dθ。这一段正是算术部分大的一段。
- [命题 3，已证，弱] 一切带：ℰ_N(θ) ≪ (log N)(log log N)²(Nθ³ + θ log N)。z ≤ 1、h = N^c 时，这只给出 𝒜² − 1 ≪ (log log N)²/δ。
- [数值] 带能量与对角和之比 ℰ/𝒟：N₀ = 10⁵、10⁶、10⁷，n ∈ [N₀, 2N₀]，1/8 八度锐带，ν(I) 精确枚举，只用带内 ≥ 20 个网格点的带。
  - z > 2 的 123 带：(1 − ℰ/𝒟)z² 的中位数 0.198，四分位 0.10–0.47；z ≥ 20 时 ℰ/𝒟 ≥ 0.998。
  - z < 0.5 的 66 带（N₀ = 10⁶、10⁷）：log(ℰ/𝒟) = 0.335 + 1.001 log z，斜率标准差 0.076；ℰ/(𝒟z) 的几何平均 1.40，中位数 1.29，四分位 0.87–2.02。单带散布约 1.8 倍。
  - 与第二期一致：bs_arithsplit 的 D_6 上，h_c = 1334、1633、1781 三带的实测/公式为 0.231、0.287、0.317，对应的 z 为 0.24、0.29、0.32。
- [启发] 分辨不开时为什么是 z：
  - 固定分子 a，宽 1/N 的窗口里有约 a/z² 个连续分母。权重常数部分的贡献正比于 Φ(0) = 0，消失。
  - 剩下的是 μ²(q)(q/φ(q))² 的起伏在长 a/z² 的短区间里的窗口和。无平方因子数的短区间方差按 H^{1/2} 增长（Hall 1982，未核对原文），所以比值 ∝ (z²/a)^{1/2}。
- 对"BS2 律的后续"(4) 的更正：那里的 𝒜² − 1 ≤ c²x² = O(log⁻⁴N)（h ≤ T_b）是高估。
  - 这些带的 z ≲ 0.43/log N，启发值是 c²x²·c_*z = O(log⁻⁵N)；
  - 严格的只有命题 3；
  - 要证明，需要加权、光滑核版本的 Hall 型短区间方差定理。按记忆中的范围 H ≤ x^{2/9−ε}（未核对），它覆盖 h ∈ [πN^{7/16+ε}, π√N]；T_b 在这一段里。
- 随机一侧（四点关联）不在此列，缺口不变。

### 注册：带能量标度的独立检验（2026-12-14，先于运行；脚本 arith_lemma_check2.py）
- 数据：N₀ = 2·10⁷，n ∈ [2·10⁷, 4·10⁷]。窗 Φ 在 n = N₀ 处为 0，所以与上一条用过的 n ≤ 2·10⁷ 不重叠。原想用 3·10⁷，本机空闲内存只有 4.8 GB，改小。窗 Φ、1/8 八度锐带、ν(I) 的枚举方式、"带内 ≥ 20 个网格点"的筛选都与上一条相同。
- 预测：
  (L-a) z ∈ [0.02, 0.5) 的带：log(ℰ/𝒟) 对 log z 的最小二乘斜率 ∈ [0.75, 1.25]；ℰ/(𝒟z) 的几何平均 ∈ [0.9, 2.2]。
  (L-b) z ∈ [2, 50) 的带：(1 − ℰ/𝒟)z² 的中位数 ∈ [0.08, 0.5]；z ≥ 20 的带，ℰ/𝒟 全部在 [0.995, 1.005] 内。
  (L-c) z ∈ [0.7, 1.5) 的带：ℰ/𝒟 的中位数 ∈ [0.7, 1.0]。
- 判读：
  - 三条都成立 ⟹ 记为"带能量 ≈ 对角和 × min(1, c_*z) 的形状在独立区段上复现"。这是有限范围的数值证据，不是证明。
  - (L-a) 不成立 ⟹ 查 FFT 精度、带内点数和 ν 的截断，再看斜率是否随 N₀ 变化。

### 带能量标度的独立检验：结果（2026-12-14；arith_lemma_check2.py sha 818e5de81ed473e7，输出 arith_lemma_check2_out.txt、arith_lemma_check2.npz；26 s；上一条的数值脚本 arith_lemma_check.py sha 6e2e8b126866d9dc）
- (L-a) z ∈ [0.02, 0.5) 的 37 带：斜率 1.075 ± 0.098，截距 +0.458；ℰ/(𝒟z) 的几何平均 1.329。对。
- (L-b) z ∈ [2, 50) 的 37 带：(1 − ℰ/𝒟)z² 的中位数 0.216；z ≥ 20 的 45 带，ℰ/𝒟 ∈ [0.99875, 1.00089]。对。
- (L-c) z ∈ [0.7, 1.5) 的 9 带：ℰ/𝒟 的中位数 0.889。对。
- 判读：按登记，记为"带能量 ≈ 对角和 × min(1, c_*z) 的形状在独立区段上复现"。这是有限范围的数值证据，不是证明。
  两次合起来：斜率 1.00 ± 0.08（N₀ = 10⁶、10⁷）与 1.08 ± 0.10（N₀ = 2·10⁷），c_* ≈ 1.3–1.4。

### F(α) 在 α > 1 的峰：图像、可证的比较、推不到逐点的原因（2026-12-14，用户在分叉会话里问"α > 1 时 F(α) 长什么样，能否证明 α > 1 的峰不超过 α < 1"；笔记 fork_falpha/F_alpha_peaks.md，脚本和数据在同一文件夹；主会话逐条核过论证）
- 三种读法：
  (A) sup_α F ≤ F(0)；
  (B) α ∈ [1, A] 上 limsup F ≤ 1，即 Montgomery 猜想的上半部分；
  (C) F(α)/α 有界，即 NA，其中 α ≤ (log x)^{1/3} 一段就是 NA′。
- [定理，初等] 0 ≤ F ≤ F(0)。理由：𝓕(e^s, T) = ∫ e^{−2|v|}|A_T(s+v)|² dv ≥ 0，且 𝓕 是以 w ≥ 0 为系数的指数和。
- [定理，Montgomery 定理 + 正定性] 对偶核 K，若 K̂ ≥ 0，则 (F∗K)(b) ≤ (F∗K)(0)。
  取 Fejér 核 (1 − |a|)_+，对一切 b 有 (F∗K₁)(b) ≤ 4/3 + o(1)，从而 ∫_{b−1/2}^{b+1/2}F ≤ 8/3 + o(1)。
  这是"α > 1 不超过 α < 1"能严格成立的形式，分辨率是 α 方向的单位窗口。这类平均界文献里已有，常数有改进（Carneiro–Chandee–Chirre–Milinovich 等，未核对原文）。
- [命题，初等] 𝓕(e^{s+δ}) ≥ e^{−2|δ|}𝓕(e^s)。所以逐点界与 α 方向宽 1/log T 窗口上的平均界等价；从单位窗口到这个分辨率恰好丢一个 log T，也就是 log³ 与 log² 之差。
- [命题] 把 Montgomery 主项 G(α) = |α| + T^{−2|α|}log T 以 2 为周期延拓，得到 G̃。
  - G̃ 正定：系数 c_n = 2L²(1 − (−1)ⁿT⁻²)/(4L² + π²n²) + ((−1)ⁿ − 1)/(π²n²) > 0，T ≥ 4。
  - (4 − ∂_s²)G̃ ≥ 0，均值 1 + o(1)，与 GGOS 的下界相容。
  - G̃(2) = log T。
  所以只用"Montgomery 定理 + 正定 + F ≥ 0 + (4 − ∂_s²)𝓕 ≥ 0 + 均值 1"的论证，推不出 F(2) = o(log T)，也就推不出 (B) 或 (C)。主会话重算了系数公式、奇数 n 的正性条件和接缝处的 δ 质量，都对。
- [数值，分叉会话的测量，未登记] 真实零点到 10⁶，按窗口 (T/2, T] 归一：
  - β = 1.076 处有峰 1.055，β ∈ [0.5, 1] 上斜坡最大 0.991；GUE 世界 101 最大 1.003，峰高出约 25 个标准差。
  - 位置与 Farey 谱 h = 2 的 β = 1.060 相符，与 X1 的峰同源。
  - 所以 (B) 的有限高度形式不成立；超出量按启发随 1/log T 减小。
- 与已有结论一致：缺的是 Λ 在整数上的算术输入。命题 4 是 LEDGER §1.1 障碍定理在 F(α) 层面的一个显式例子。

### 算术一侧的引理：文献核对（2026-12-14，用户同意去查 Hall 1982 和黎曼定理下的推广；定理陈述读自 arXiv HTML 版，由取网页的子代理引原式；结果写进 arith_lemma.md §5.3）
- Hall，Mathematika 29 (1982)，no. 1，7–17，doi:10.1112/S0025579300012110。原文在付费墙后，没有读到。按 GMRR 的转述，他证明了无平方因子数短区间方差 ∼ C√H，范围 H ≤ X^{2/9−ε}。
- [文献] Gorodetsky–Matomäki–Radziwiłł–Rodgers，GAFA 31 (2021) 111–149，arXiv:2006.04060。
  - 定理 1：ε ∈ (0, 1/100)，1 ≤ H ≤ X^{6/11−ε} 时，
      (1/X)∫_X^{2X} |Σ_{x<m≤x+H} μ²(m) − 6H/π²|² dx = C√H + O(H^{1/2−ε/16})，C = (ζ(3/2)/π)Π_p(1 − 3/p² + 2/p³)。
    Lindelöf 下范围到 X^{2/3−ε}。
  - 定理 3：黎曼假设 ⟺ 对一切 1 ≤ H ≤ X^{1−ε}，上式 ≪ H^{1/2+δ}（每个 δ > 0）。两个方向都证了。
  - 文中没有光滑窗或乘性权重的短区间版本。
- [文献] Darbar–Das，arXiv:2208.13238（v2，未列期刊）：一般积性函数类，含 μ²，黎曼假设下给出全范围上界；但 μ²(q)(q/φ(q))² 不在其函数类里。
- 换到本问题：方差的 H ↔ M_a = a/z²，X ↔ Q_a = a√N/z。
  - 6/11 范围对应 h ≥ πN^{5/16+ε}；Hall 的 2/9 对应 h ≥ πN^{7/16+ε}；
  - 黎曼定理下的全范围 H ≤ X^{1−ε} 对应 h ≥ N^{ε}，即所有带。
- 判读：
  - 分辨不开那一段的算术上界，归结为 GMRR 定理 3 的加权推广。我们的序列的 Dirichlet 级数是 ζ(s)/ζ(2s) 乘一个在 Re s > 0 绝对收敛的 Euler 积（p | a 处另有有限个因子），而他们证明里的关键正是 1/ζ(2s)，所以有希望照搬。
  - 这一步加上三步初等的处理（锐窗方差 → 光滑带通能量、对分子 a 求和、线性化），可在黎曼定理下得到一切 h ≥ N^ε 的带上 ℰ ≪ z^{1−δ}𝒟。论文表述里 h ≤ T_b 的算术部分随之为 O(log^{−5+δ}N)。
  - 这些还没做。算术一侧因此有一条明确、看来可行的路；原题的缺口仍在随机一侧，即零点在 α > 1 处的上界。
- 更正：之前几处写的"Hall 1982，未核对；范围 H ≤ x^{2/9−ε} 凭记忆"，范围已由 GMRR 的转述确认，原文仍未读。

### Farey 峰簇两端的探索（2026-12-14，用户在分叉会话里问"塔的起始和结束的区域，在一定精度下有没有别的东西"；笔记 fork_falpha/edge_scan.md，输出 edge_scan2_out.txt–edge_scan4_out.txt；未登记的探索，主会话核过输出）
- 对象：
  - K_B(s) := |Σ_{γ∈B} e^{iγs}|²/n_B，B 是 [5·10⁵, 10⁶) 的 64 条 1/64 八度带；σ := s − log(γ_c/2π)，H := e^σ。
  - 格宽 0.004，每格 16 个随机点，对 64 带平均。
  - D := K_real − (GUE 101–104 的平均)；一格的噪声 0.066，用 GUE 留一法估计。
- [数值]
  - 位置：D 中超过 5 倍噪声的局部极大共 73 个，范围 σ ∈ [−2.6, 5.6]，即 H ∈ [0.08, 245]。
    它们全部落在相对权重 r ≥ 0.02 的 Farey 棒 σ = log(q/p) 的 0.012 以内，各段偏移标准差 0.0015–0.0022。r ≥ 0.05 的棒处，D 的最大值都 ≥ 7 倍噪声。
  - 强度：以 H = 2 峰的面积定标做模板拟合，比例 ρ 在 σ ∈ [−1, 4) 的各区间为 0.965–1.036。
    两端偏弱：[−2.5, −2) 为 0.928 ± 0.017，[−2, −1.5) 为 0.950 ± 0.008，[4, 5.5) 为 0.905 ± 0.023。
  - 峰脚：H = 6/7、2、6 三个孤立峰归一后叠加，偏移 0.02–0.05 处的平均是峰值的 −0.5%。没有卫星峰，也没有凹陷。
  - 峰与峰之间：σ ∈ [−1, 1.5) 上真实零点比 GUE 低约 0.24。按宽 0.5 的区间平均，这部分与峰的面积抵消，区间均值的绝对值 ≤ 0.024。
    例外是 σ ∈ [0.5, 1) 和 [1, 2)，均值为 +0.140 和 +0.077，平滑后 F 在 α ≈ 1.08 处的鼓包就是它。
- 主会话的核对：匹配用的候选集是 r ≥ 0.02 的棒，不是稠密集合；偏移标准差约 0.002，远小于随机落点该有的约 0.007。峰脚的 −0.5% 按输出重算相符。
- [启发] 形式与 Bogomolny 公式"Farey 棒减去连续平均"一致。两端偏弱、α ≈ 1 附近的净正面积，来源未查明。

### 注册：Farey 峰簇两端的独立检验（2026-12-14，先于运行；由分叉会话执行，主会话定稿）
- 数据：
  - 真实零点 γ ∈ [10⁶, 2·10⁶]，文件 bs2/t3/zeros_bs2_2e6.npy。
  - 只用 σ ∈ [−2.6, −0.3) 和 (3, 5.6] 两段；X1 只看过 [−0.3, 3]。
  - 64 条 1/64 八度带，格宽 0.004，每格 16 个随机点，与探索相同。
- 参照与噪声：
  - 本地新生成 GUE 世界 201、202 到 2·10⁶，用 bs_gue.py，种子 201、202。D := K_real − (两者的平均)。
  - 一格的噪声 σ_D := sd_格(K₂₀₁ − K₂₀₂)/√2 × √1.5。
- 定标：H = 2 峰的面积。它在看过的区段里，只用于定标。
- 预测：
  (E1) 两段里超过 5σ_D 的 D 局部极大，全部落在 r ≥ 0.02 的 Farey 棒 0.012 以内，各段偏移的标准差 ≤ 0.004。
       反过来，两段里 r ≥ 0.05 的每根棒，±0.012 内 D 的最大值都 ≥ 5σ_D。
  (E2) 模板比例 ρ（同 edge_scan4 的做法）：[−1.5, −1)、[−1, −0.5)、[3, 4) 各在 [0.93, 1.07] 内；[−2.5, −2)、[−2, −1.5)、[4, 5.5) 各在 [0.85, 0.99] 内。
  (E3) 上面六个区间内 D 的平均，绝对值都 < 0.04。
  (E4) 选峰规则事先定好：两段里 r ≥ 0.1、且 ±0.06 内没有别的 r ≥ 0.03 的棒。这些峰归一后叠加，偏移 0.02–0.05 处的平均在峰值的 ±3% 以内。没有这样的峰，E4 记为无法检验。
- 判读：
  - E1–E4 都成立 ⟹ 记为"γ ∈ [10⁶, 2·10⁶] 的两端区段只有 Farey 棒处的峰，峰脚平，两端的峰比公式弱 1%–15%"。这是有限高度的数值证据。
  - E2 的两端或 E3 不成立 ⟹ 照记，查峰形模型和参照。
- 与分叉会话草案的不同：
  - (1) 草案 E3 的"σ ∈ [0.5, 2) 两区间 > +0.04"在 X1 看过的区段里，不算独立检验，删去。
  - (2) 草案 E4 用的 H = 6/7、2、6 都在看过的区段；按原规则（±0.12 内无 r ≥ 0.03 的棒），两段里没有合格的峰。所以改用上面的规则，隔离窗缩到 ±0.06。
  - (3) E1 加了偏移标准差的上限和反向检查，否则只看"都在 0.012 以内"区分不了巧合。
  - (4) [−1.5, −1) 补进 E2 的第一组。
  - (5) 参照定为两个新的 GUE 世界，并写明噪声的估计方法。

### 注册修订：E4 的峰脚算法（2026-12-14，先于检验运行；检验数据未看，GUE 201、202 尚在生成）
- 缘由：分叉会话在探索数据上试跑登记的脚本（γ ∈ [5·10⁵, 10⁶)，GUE 101、102；fork_falpha/edge_test.py dry，输出 edge_test_dry_out.txt）。
  - E1–E3 复现探索结果：ρ = 0.923、0.954、0.986、0.973、1.023、0.922，各区间 |mean D| ≤ 0.021，E1 正反两向都通过。
  - E4 按登记原文（edge_scan2 的做法：D 在偏移 0.08–0.12 处拟合线性基线）判为失败：6 个窗口完整的峰，峰脚平均为峰值的 −10.0%。
- 原因：定稿时我把隔离窗从 ±0.12 缩到 ±0.06，基线窗 0.08–0.12 没有跟着改。峰密的区段里基线窗压着相邻的峰，基线被抬高；H = 0.2、2/9 的峰脚分别为 −26%、−21%。这是登记方法的缺陷，不是数据的性质。
- 主会话在探索数据上比较了三种算法（scratchpad 的 e4_methods_h2.py；只读 edge_scan4.npz 和 edge_test_dry.npz）。记 x 为棒的位置，偏移 := σ − x：
  - M0：登记原文。
  - M1：分叉会话的提议。(ρ, c) 取 D 对 P 在 x 所在区间的最小二乘回归（ρ 即 E2 的值），峰脚 := D − ρP − c 在 0.02 ≤ |偏移| ≤ 0.05 上的平均。
  - M2：R := D − ρP，在 0.08 ≤ |偏移| ≤ 0.12 上对 R 拟合线性基线 b；峰脚 := R − b 在 0.02 ≤ |偏移| ≤ 0.05 上的平均，除以 h := max_{|偏移| ≤ 0.006} (D − b)。
- [数值]
  - 有效性：X1 段里 ±0.12 隔离的峰 H = 6/7、2、6（M0 在那里有效；参照为 GUE 101–104 的平均），三种算法的平均为 −0.51%、−0.46%、−0.32%，逐峰相差 ≤ 0.8%。
  - 试跑的 6 个峰（dry）：M0 −10.0%，M1 −0.30%，M2 −0.57%；M2 逐峰在 −1.7% 到 +0.8% 之间。分叉会话报告的 M1 为 −0.37%，差别来自它除以 M0 的峰高。
  - 检出力：在偏移 0.02–0.05 处加 δ × 模板峰高 A₂ r S(0)，δ = ±0.05。
    - (a) 只加在 6 个选中的峰：M1 读数 +3.6%、−4.1%；M2 读数 +4.1%、−5.2%。
    - (b) 加在所有 r ≥ 0.02 的棒：M1 读数 +2.9%、−3.4%；M2 读数 +3.35%、−4.4%。
  - M1 用整个区间的常数作背景。峰处处带峰脚时，常数吸收掉一部分，(b) 里 +5% 的肩读成 +2.9%，落在 ±3% 内，检不出。M2 的背景取在窗口内，吸收得少。
- 修订后的 E4（判定用）：
  - 选峰：r ≥ 0.1；±0.06 内没有别的 r ≥ 0.03 的棒；[x − 0.12, x + 0.12] 落在区段内；x 在 E2 的六个区间之一。
  - 统计量：M2。ρ 取 x 所在区间的 E2 值，整个窗口用同一个 ρ。
  - 判据不变：各峰 峰脚/h 的平均在 ±3% 以内。没有合格的峰，记为无法检验。
  - 含义：按注入试验，E4 成立说明峰脚不超过峰高的约 5%；3%–4% 的峰脚可能检不出。
- M0、M1 照算，作为附带结果报告，不用于判定。E1–E3 和判读规则不变。

### Farey 峰簇两端的独立检验：结果（2026-12-14；登记见第 8053 行，E4 的修订见第 8078 行；分叉会话执行，只跑一次；主会话从原始零点独立重算）
- 数据与文件：
  - 真实零点 bs2/t3/zeros_bs2_2e6.npy，3714926 个（sha256 a9ff4cc6…），γ ∈ [10⁶, 2·10⁶) 内 1967780 个。
  - GUE 201、202：fork_falpha/zeros_gue_201_2e6.npy、zeros_gue_202_2e6.npy。由 bs_gue.py 用种子 201、202 生成，分别 3714933、3714909 点，展开间距方差 0.1800、0.1801；N₀(2·10⁶) = 3714925.7。
  - 脚本 fork_falpha/edge_test.py（sha256 4fec1a18…）。文件时间：脚本 16:21 定稿，GUE 文件 16:23 写完。改成 M2 后的试跑与第 8078 行给的核对值逐位一致。
  - 输出 edge_test_test_out.txt（f534a525…）、edge_test_test.npz（136d8d9f…）。
- 主会话的独立重算（scratchpad 的 edge_verify.py：自写的带和，筛法生成的 Farey 棒，解析的梯形模板）：
  - K 与分叉会话的差 ≤ 4.3·10⁻⁹，D 的差 ≤ 1.4·10⁻⁹；直接求和抽查 6 处，与 NUFFT 相差 ≤ 10⁻¹⁰。
  - σ_D = 0.0561、A₂ = 0.15612，两边相同；模板 P 相差 ≤ 0.25%，来自离散卷积和解析梯形之别。E1–E4 的各个数与分叉会话的报告一致，至多差末位 1。
- [数值] 对象：γ ∈ [10⁶, 2·10⁶) 的 64 条 1/64 八度带，σ ∈ [−2.6, −0.3) ∪ (3, 5.6]，即 H ∈ [0.074, 0.74) ∪ (20, 270]。
  - (E1) 成立。
    - 超过 5σ_D 的极大：段 1 有 29 个，段 2 有 26 个，离最近的 r ≥ 0.02 的棒都不超过 0.0036（登记容差 0.012）。偏移的标准差 0.0020、0.0022（上限 0.004）。
    - 对照：均匀落点落在 0.012 以内的概率为 0.46、0.33，落进去的偏移标准差约 0.007。
    - 反向：32 根 r ≥ 0.05 的棒，±0.012 内 D 的最大值都 ≥ 8.0σ_D。
  - (E2) 成立。ρ ± sd，其中 sd := σ_D/‖P̃‖，按格子独立估计：
    - [−1.5, −1)：0.967 ± 0.011；[−1, −0.5)：0.985 ± 0.008；[3, 4)：0.992 ± 0.008。登记区间 [0.93, 1.07]。
    - [−2.5, −2)：0.947 ± 0.020；[−2, −1.5)：0.942 ± 0.014；[4, 5.5)：0.934 ± 0.015。登记区间 [0.85, 0.99]。
  - (E3) 成立。六个区间 D 的平均依次为 −0.0011、−0.0049、−0.0220、−0.0032、+0.0183、−0.0016，sd 依次为 0.0050（前四个）、0.0036、0.0029。都在 ±0.04 内；[−1.5, −1) 和 [3, 4) 偏离 0 分别为 4.4 sd 和 5.2 sd。
  - (E4，M2) 成立。合格的峰 6 个：H = 0.2、2/9、0.4、0.5、30、42。峰脚/h 逐峰为 −0.0010、−0.0144、−0.0014、−0.0018、+0.0030、+0.0021，平均 −0.0022 ± 0.0038（白噪声下的 sd，已计入窗口重叠）。
    - 附带：M0 平均 −0.1002，是已知的方法缺陷；M1 平均 −0.0032。
- 判读（按登记）：E1–E4 都成立。记为：γ ∈ [10⁶, 2·10⁶] 的两端区段只有 Farey 棒处的峰，峰脚平，两端的峰比公式弱 5%–7%（登记的范围是 1%–15%）。这是有限高度的数值证据。
  - 峰脚平的含义受检出力限制：只能说峰脚不超过峰高的约 5%（见第 8078 行的注入试验）。
- 未登记的观察：
  - 六个区间的 ρ 都 < 1。两端三个区间偏离 1 有 2.6–4.3 sd，内侧的 [−1.5, −1) 也有 3.1 sd。比例以 H = 2 的峰定标，所以这里的"弱"是相对 H = 2 而言。
  - 两端与探索数据（γ ∈ [5·10⁵, 10⁶)）对比：0.928 ± 0.017 → 0.947 ± 0.020，0.950 ± 0.008 → 0.942 ± 0.014，0.905 ± 0.023 → 0.934 ± 0.015，差都在 1.1 sd 以内。高度翻倍，看不出变化。
  - [3, 4) 的区间均值在探索（GUE 101、102 作参照）和检验里分别为 +0.020、+0.018，峰与峰之间的抵消在这里差一点。
  - [启发] 若两端偏弱是 1/log(γ/2π) 量级的有限高度修正，这里 log(γ/2π) 从 11.7 到 12.4，修正只变约 0.5 个百分点，远小于 ρ 的噪声，本检验分不出。

### 分叉会话结论汇总的核对（2026-12-14；来源 fork_falpha/peak_bound.md、edge_scan.md §6、tail_check*、peak_identity*；主会话核数学、独立重算数值、查文献，脚本在 hgap/）
- 缘由：分叉会话把此前没报过的结论汇总发来，说用户要求交主会话核验、判读和记录。
- 命题 A（显式公式）：[命题，已核] 推导与 Weil 显式公式一致（Wikipedia 给的归一化；Iwaniec–Kowalski 定理 5.12 原文未读）。
  - [数值] 主会话独立重算（hgap/zero_identity.py）：γ_c = 7.5·10⁵，ε = 0.01，251140 个零点，σ ∈ [−2.6, 5.5] 步长 2·10⁻⁴，共 40501 点。max|A_z − A_p| = 1.6·10⁻⁶（max|A| = 658），相对误差中位数 2.8·10⁻⁹；在分叉的前 200 个点上与它的 A_z 相差 ≤ 3·10⁻⁶。
- 推论 A′：[命题，已核] |A_p| ≤ B 精确成立（数值 ≤ 6·10⁻¹⁴）；|A_z| − B ≤ 8.3·10⁻⁷，是数值误差。分叉输出里"88 次违反"是容差 10⁻⁹ 下的同一误差。
- 命题 B：[命题，形式已核] 逐格用区间形式的 Brun–Titchmarsh 再求和，形式对。
  - π(x+y) − π(x) ≤ 2y/log y 归于 Montgomery–Vaughan 1973：原文未读（出版社 403）。二手来源（Yamada arXiv:2312.16090）转述的区间形式要求 y > ck，c 未给出。
  - [数值] |A|/B 中位数 0.851、0.217、0.055，与分叉相符。
- 定理 C：[命题，证明梗概，已核，一处更正] Montgomery 显式公式的原式见 Goldston 笔记 arXiv math/0412313 命题 1，式 (3.11)。按 L(x,t) = Σ_γ x^{iγ}·2/(1 + (t − γ)²) 的归一，极点贡献是 2x^{1/2}/((1/2 + it)(3/2 − it))，余项是 O(x^{−5/2}τ^{−1})。分叉写成 O(x^{−1/2}τ^{−1})，漏了极点项。极点项对 ∫_0^T|L|² 贡献 (4π/3)x，相对主项为 (4π/3)H/log x，并入 c₀H；结论 F(α) ≤ (1 + o(1))α(1 + c₀T^{α−1}) 不变。
- 命题 D：[命题，证明梗概，主会话复核后修正] 结论的形状成立，三处要改：
  - Φ̂(y) = (π²/2)(1 − |y|/π)_+ 的支撑是 |T log(m/n)| < π，即 |m − n| < πn/T，不是 2πn/T。计入三角权重后非对角项的界是 (2π³/3)C·x²；原写法 (8π³/3)C·x² 松了 4 倍。
  - 极点项与 D 的素数定理平均部分同阶，照原写法用 Cauchy–Schwarz，交叉项会是 √(H/log x)。改为对 f = Λ − 1 展开，极点项正好抵掉平均部分，筛法上界变成 Σ_n f(n)f(n+k)W(n)² ≤ (C_S𝔖(k) − 1)∫W²·(1 + o(1))。
  - 筛法常数（相对 Hardy–Littlewood 预测）：Selberg 筛法为 8，Bombieri–Davenport 1966 借 Bombieri–Vinogradov 得 4（Lichtman arXiv:2109.02851 的表，只核到 k = 2）。对 k 一致的版本未核对，Halberstam–Richert 定理 3.11 原文未读。分叉写的"Selberg 筛法 C_S = 4"把两者混了。
  - 修正后：T ≤ x ≤ T(log T)^A，H = x/T 时 F(α) ≤ (π²/4)α(1 + (4π/3)(C_S − 1)H/log x)(1 + o(1))。H ≤ log x 时 F ≪ 1 不变。常数的完整推导还没写。
  - 文献：Goldston 笔记里没有这条。它在式 (4.11) 用孪生素数筛法上界把 Montgomery 定理推到 α = 1，思路相近。不当作新结果。
- §7.0 的 (b) ⟺ (c)：[命题，已核] J(X,h) = hX(log(X/h) − γ₀ − log 2π) + Σ_{0<|k|<h}(h − |k|)E_f(X;k) + 边界项。
  - 这里 E_f(X;k) := Σ_{n≤X}f(n)f(n+k) − (𝔖(k) − 1)X。
  - 用了 Montgomery–Soundararajan 式 (47)：2Σ_{m≤h}(h − m)𝔖(m) = h² − h log h + Bh + O(h^{1/2+ε})，B = 1 − γ₀ − log 2π。
  - 数值验证见下一条。
- §7.3：Goldston 笔记引理 1（式 (6.12)）给出 ∫_B^{B+1}F ≤ 3，证明末行是 8/3 + ε。分叉的 4/3 是 Fejér 加权平均，另一回事，之前已核。
- §7.4：[文献，已核] Goldston 笔记第 9 节：Hardy–Littlewood 带 O(N^{1/2+ε}) 误差 ⟹ 1 ≤ α ≤ 2 − ε 上 F = 1 + o(1)。Montgomery–Soundararajan 定理 3（K = 2）要求 H ≤ N^{1/2}。分叉的条件性结论与此一致。
- §8.2 的精确形式，两处更正：
  - R 的分母应为 log T（= log x/α），不是 log x。
  - E 要用 f = Λ − 1 的相关来定义，即上面的 E_f。分叉的 E(x;k) = ΣΛ(n)Λ(n+k) − 𝔖(k)x 比 E_f 多一个与 k 无关的公共项，约 2(ψ(x) − x)。它在 H ≥ √x/log²x 时不能忽略，这正是分叉自己加条件 H ≤ x^{1/2}/log²x 的原因（LEDGER §2 记为一阶矩项）。
- §8.4 的启发：[启发，与数值一致] 见下一条的 k 方向抵消。
- 尾部（edge_scan.md §6）：
  - [数值] 主会话独立重算（hgap/tail_recheck.py；当地平均自己算：64 带全分辨率平均，再做宽 0.004 的盒平滑）：⟨u²⟩ = 1.856、1.895、1.936（GUE 1.990–2.004）；P(u > 8) = 9.5·10⁻⁵、1.9·10⁻⁴、2.5·10⁻⁴；最大 u 为 10.99、11.15、13.70。与分叉相符。
  - [数值，新] 按位置分开。Farey 峰上（离 r ≥ 0.02 的棒 0.008 以内，占格点 24.7%）：⟨u²⟩ = 1.723、1.662、1.798，GUE 同位置 1.990–2.013。离所有 r ≥ 0.01 的棒 0.03 以外（占 4.6%）：⟨u²⟩ = 2.042、2.008、1.973，落在 GUE 同位置的范围（1.907–2.047、1.990–2.019、1.973–2.011）里。
  - 判读：二阶矩的亏损集中在 Farey 峰上。分叉的启发式（少数几项、亚泊松计数，含更正后的 2 − (log h/log x)/K₄）预测的亏损随 σ 增大而消失，σ > 2 时比实测小 10 到 50 倍，形状也不对（hgap/fig_tail_onoff.png）。不采用。
  - 亏损的来源未查明。峰上有确定的相干部分（类似 Rician 统计）是一个候选，未检验。
  - (T1) 的登记建议：未登记，未跑。
- GGOS（Proc. LMS 80, 2000）：不在 arXiv，原文未读；分叉引用的 F ≥ 3/2 − α 未核对。

### 素数侧：方差的对角/非对角分解与 k 方向的抵消（2026-12-14，主会话探索，未登记；hgap/prime_variance.py，输出 prime_variance_out.txt，图 hgap/fig_h_split.png、fig_k_cancel.png、fig_Ek.png）
- 用户："把更多真实的最精确最完整的函数图或者其他各种图给我看看，或者你拿出来分析看看，想办法证明上界、弥补H"。
- 对象：X = 3·10⁷，f(n) := Λ(n) − 1。
  - J(h) := Σ_{0≤y<X}(ψ(y+h) − ψ(y) − h)²，直接算，精确。
  - diag(h) := Σ_n f(n)²·#{0 ≤ y < X : n − h ≤ y < n}，精确；off := J − diag。
  - HL(h) := 2XΣ_{k<h}(h − k)(𝔖(k) − 1)。对 0 < k < h，计数权重之和恰为 X(h − k)，所以 HL 是"f(n)f(n+k) 的均值处处为 𝔖(k) − 1"时 off 的精确值。res := off − HL。
  - MS(h) := hX(log(X/h) − γ₀ − log 2π)，N(h) := hX log(X/h)，α := log X/log(X/h)。
  - c(k) := Σ_{n≤X}f(n)f(n+k) 用 FFT 算到 k = 3·10⁶，与直接求和差 ≤ 3·10⁻⁷；E(k) := c(k) − (𝔖(k) − 1)X。
- [数值]
  - 奇异级数的检查：2Σ_{m≤h}(h − m)𝔖(m) − (h² − h log h + Bh) 在 h = 10² 到 10⁶ 为 +3.7 到 +26，远小于 √h。
  - J/MS：h ≤ 8510（α ≤ 2.11）时在 [0.988, 1.029]；h ≤ 4.75·10⁵（α ≤ 4.15）时在 [0.959, 1.039]。h ≥ 7.9·10⁵（h ≥ X/40）后偏离变大；h ≥ X/11 时 MS 主项变负，不可比。
  - 对角项按 α 近似线性增长：diag/N 在 α = 2 时为 1.76，α = 4.15 时为 3.68。
  - 非对角项与 HL 一致：off/N 对 HL/N，α = 2.11 时 −1.1618 对 −1.1587，α = 4.15 时 −3.2515 对 −3.2528。
  - |res|/N：α ≤ 2.11 时 ≤ 0.0057；2.11 < α ≤ 4.2 时 ≤ 0.026；h ≥ X/40 时为 0.03–0.15。
  - 逐个 k：E(k)/(√X log X) 的均方根，偶数 k 为 0.68，奇数 k 为 0.025。E 对 𝔖(k) − 1 的回归斜率 ≤ 0.03√X log X；相邻偶数 k 的相关系数绝对值 ≤ 0.023。看不出 E 对 k 的系统结构。
  - 抵消有多强：
    - 若 E(k) 全同号：2Σ(h − k)|E(k)| 在 h ≈ √X 时为 0.49N，α = 4.15 时为 100N。
    - 若符号独立随机：2(Σ(h − k)²E(k)²)^{1/2} 在 α = 3 时为 0.098N，α = 4.15 时为 0.29N。
    - 实测：1.4·10⁴ ≤ h ≤ 7.9·10⁵ 的 25 个 h 上，|res| 为随机尺度的 0.002–0.48 倍，中位数 0.15；符号独立随机时这个比值的中位数约 0.67。
    - 部分和：|Σ_{k≤K}E(k)|/(√K σ_E) 在 K 从 2·10³ 到 4.5·10⁶ 的各段，中位数为 0.10–0.40，最大 ≤ 0.86；独立随机时中位数约 0.67。
- 判读：
  - 这就是量子混沌里的图景（见"量子混沌与 H 的补回"一条）。对角项按 α 线性增长，对应对角近似 K(τ) = τ；Hardy–Littlewood 的素数对把它几乎全部抵消，合计饱和在 MS 主项。丢 H 就是只算对角项，或者对非对角项逐项取绝对值。
  - [启发] 大 h 时实测的抵消强于独立随机符号。一个原因是恒等式 Σ_{1≤n,m≤X}f(n)f(m) = (ψ(X) − X)²：窗口内全部相关之和被素数定理的余项卡住，所以 E(k) 在 k 方向的低频部分被压低。这只管最长的尺度 k ~ X；中间尺度 √X ≪ h ≪ X 的抵消等价于相应 α 处的对关联，仍是缺口。
  - 这是有限 X、α ≤ 4 范围内的数值，不是证明；LEDGER §2 已记，素数侧方差测不到无界的 α。

### 量子混沌与 H 的补回：文献与对应（2026-12-14；用户："有人指点你，这个方法可能不局限在数论，可能和物理接驳，需要你学习混沌效应"；通过 ar5iv 阅读）
- 读了什么（[文献]；没读全的注明）：
  - Heusler–Müller–Altland–Braun–Haake，PRL 98 (2007) 044103，arXiv nlin/0610053：全文。
  - Keating–Müller，Proc. R. Soc. A 463 (2007) 3241，arXiv 0708.2375：全文。
  - Müller–Heusler–Braun–Haake–Altland，PRE 72 (2005) 046207，arXiv nlin/0503052：只读了前部。
  - Bogomolny，arXiv nlin/0011023：第 1–3 节原文，后面只有转述。arXiv nlin/0312061：第 1 章、第 2 章开头和 Hardy–Littlewood 一节。
  - Conrey–Snaith，arXiv math/0509480：到第 4 节。Goldston，arXiv math/0412313：到第 9 节。Montgomery–Soundararajan，arXiv math/0409258：全文。
- 对应表：
  - 零点 γ ↔ 能级；素数幂 n ↔ 周期轨道，周期 log n，振幅 Λ(n)/√n；显式公式 ↔ Gutzwiller 迹公式。
  - F(α) ↔ 形状因子 K(τ)，τ = α；α = 1 ↔ Heisenberg 时间。
  - Montgomery–Vaughan 的对角项 ↔ Hannay–Ozorio de Almeida 和规则（Müller et al. 式 (10)）。
- 物理里 τ > 1 的饱和怎么来：
  - 对角近似给 K = τ，越过 Heisenberg 时间后无界增长，而精确的 K 趋于 1（Bogomolny nlin/0011023 式 (53)–(55)）。这就是我们丢的 H。
  - 途径一（Bogomolny–Keating）：非对角的轨道对就是素数对 (n, n + d)。把 Λ(n)Λ(n + d) 换成 Hardy–Littlewood 的平均 α(d)（式 (82)，作者只说这样做"很自然"），得到 R₂^{off}(ε) = (1/4π²)|ζ(1 + iε)|²e^{2πi d̄ε}Φ^{off}(ε) + c.c.（式 (92)）；在形状因子里是 Farey δ 峰（式 (95)）。我们看到的 Farey 谱就是这一项。
  - 途径二（Heusler et al.；Keating–Müller）：生成函数 Z = ⟨Δ(E+γ)Δ(E−δ)/(Δ(E+α)Δ(E−β))⟩（KM 式 (4.15)）。
    - 幺正类里 encounter 不贡献，τ < 1 时对角项已穷尽随机矩阵结果。
    - τ > 1 的内容全部来自交换能量项 {γ → −δ, δ → −γ}，即 KM 式 (4.22) 的 Z₂。它要靠 Riemann–Siegel 式的重求和才出现：长于 T_H/2 的伪轨道是短伪轨道的复共轭（KM 式 (2.6)）。
    - 分子可以重求和；分母不行（有极点），分母与分子之间只取恒同配对。
  - 数论里的对应：Conrey–Snaith 从 ratios 猜想推出对关联（定理 4.1，对 f̂ 的支撑没有限制）。τ > 1 的部分由 swap 项给出，swap 项来自近似函数方程的 χ 因子（式 (2.9)–(2.10)）。
- 严格性（作者自述：KM 第 1、4 节；Bogomolny nlin/0011023 引言）：两条途径都是启发式。对 ζ 要证的是带误差项、对 d 一致的 Hardy–Littlewood，或者 ratios 猜想。读到的文献里没有一篇说单靠函数方程就能得到 τ > 1 的饱和。
- 对原题的判读：
  - [启发] 补回 H 在物理里就是 τ > 1 的饱和问题，物理里也只有启发式解答。两条途径落到数论都是已知的开放问题：途径一是 Hardy–Littlewood，即 LEDGER §2 记过的 NA′ 形式；途径二是 ratios 猜想的 swap 项。
  - [启发] 途径二有一点新东西：τ > 1 的信息放在 swap 项里，swap 项来自函数方程，只用到长度 ≤ √(T/2π) 的短 Dirichlet 多项式，而短多项式的均值由 Montgomery–Vaughan 均值定理严格控制。难点在分母 1/ζ（Möbius）：它不能重求和；在 α = γ 处求导又把 μ 变回 Λ，分母与分子的非恒同配对要消失，等价于 Λ 的相关，又回到 Hardy–Littlewood。
  - 可以做的数值（未做）：用 Riemann–Siegel 主和 Z_N(t) = 2Σ_{n≤√(t/2π)}n^{−1/2}cos(θ(t) − t log n) 的零点算 F，看 τ > 1 的饱和与 Farey 峰是不是全由短和产生；再把 n^{−it} 换成随机相位，分开函数方程和整数算术各自的贡献。用户 2026-12-14 认为不值得做，不做。

### 筛子：真实世界、GUE 世界与障碍世界（2026-12-14；用户："先搭筛子"，"我感觉工具也需要描述数据精度"；代码 screen/worlds.py、screen/screen.py，说明 screen/screen.md，输出 screen/screen_1e+07_out.txt，图 screen/fig_screen_1e+07.png）
- 用途：候选性质 P 若在障碍世界也成立，按障碍定理就不能单独推出原题。值得去证的 P 必须在真实世界成立、在每个障碍世界都不成立。
- 世界（N = 10⁷）：
  - R：真实素数与真实零点；G101、G102：GUE 零点。
  - B1：定理 B 的满格点系统（L = 15.425，678 个零点在 [56.2, 332.0]，x₀ = 237.9），按引理 D 取单位质量分位点，再取整到整数；B2、B3 改为挪到与 210、30030 互素的最近整数。计数函数与 Π_N 之差的最大值 0.84、2.47、3.96，有界，所以零点仍是格点零点。
  - BR：真实素数乘满格点障碍密度，Λ_BR(n) = Λ(n)f(n)，f ≥ 0.419，最小值在 n ≈ N/2（共振点）。它的对数导数在真实零点、格点零点和 Re s = 0 上有极点，Re s > 1/2 上没有。
  - BD、BRD：discrete_world.py 的 DPP 格点障碍（1006 个零点到 1423，占位概率给出 Riemann–von Mangoldt 密度，α < 1 时满足 Montgomery 定理；x₀ = 1.8·10⁴），BD 为分位点挪到与 30030 互素的整数，BRD 为真实素数乘它的密度（f ≥ 0.152）。
- [数值] 取整只改变 S 很少：S(N)/N 连续版 64.540，B1、B2、B3 为 64.546、64.776、64.654；DPP 连续版 8.391，BD 8.510。
- 数值精度：S(n) 的 FFT 与直接求和之差 ≤ 6·10⁻¹²·n log²n（n = N、N/2、N/10）；c(k) 的 FFT 与直接点积之差 ≤ 3·10⁻¹³·√X log X；F_n 的截断（|γ − γ′| ≤ 60 对 120）在 R、G 上 ≤ 2·10⁻⁴。
- [数值] 第一版（判据先写定，screen.md §3）：
  - target：真实世界 σ_S（|S(n)|/(n log²n) 在 [N/10, N] 的 99% 分位数）= 0.0077。S(N)/(N log²N)：R 0.0020（0.3σ_S）；B1–B3、BR 0.242–0.249（31–32σ_S），不通过；BD、BRD 0.033、0.031（4.3、4.0σ_S），按绝对阈值 0.05 算通过。DPP 障碍在 N = 10⁷ 还弱。
  - variance（σ 取被检世界自己 40 个块）：R |z| = 1.0 通过；B1–B3、BR |z| ≈ 30 不通过；BD 5.5、BRD 4.4 判成分不清。
  - hl（斜率 ± 标准误，残差均方根）：R 斜率 0.99999 ± 0.00005，通过；其余都不通过：B1 斜率 −0.002；B2、B3、BD 均方根 47–63；BR 斜率 1.00254（49.6 个标准误），BRD 1.00117（23 个标准误）。
  - kcancel（零假设：E(k) 符号独立随机，200 次）：零分布中位数 0.62–0.68，5%–95% 约 [0.2, 1.6]。R 为 0.223，单侧 p = 0.05；BR、BRD 为 42、8，p = 0.005（同向叠加）；B1、BD 为 0.14、0.08（E 是确定性的偏差，不是抵消）；B2、B3 与零分布相容。
  - zeroF：σ_F = 0.0087（GUE 在 α ∈ [1.5, 3] 上的标准差）。R、G101、G102 的 z ≤ 2.7，通过；障碍世界 z ≥ 197，不通过（满格点在 α = 2.65 处 F_n = 14.1，DPP 在 α = 2.13 处 4.4，BRD 2.7）。
- 第二版（看过第一版之后改的方法，理由写在 screen.md §3a）：
  - 方差用真实世界的 σ_J(h)：R |z| = 1.0；BD 34.5、BRD 42.8（α = 2.50 处 J/MS − 1 = +2.43），B1–B3、BR 约 240，全部不通过。第一版的分不清是 σ 被局部的共振撑大所致。
  - Hardy–Littlewood 拆成形状和幅度。形状（自由线性拟合后的残差均方根，以 √X log X/X 为单位）：R 0.454，BR 0.462，BRD 0.461；B1–B3、BD 34–49。幅度 b − 1：R −0.00001；BR +0.00254，BRD +0.00117。
- 判读：
  - 真实素数乘障碍密度（BR、BRD）在 k ≤ 2000 的局部 Hardy–Littlewood 结构上与真实世界分不开（形状 0.461 对 0.454），却违反目标。所以局部的素数对算术（素数是整数、奇异级数的形状）不足以排除障碍；BR 与真实世界只差权重 Λ(n)f(n) 对 log p，这与 LEDGER §2 记的"Λ(p) = log p 恰好成立（Euler 积）"一致。
  - 把它们分开的是同一类信息：幅度 b − 1 = ⟨(f − 1)²⟩（大尺度密度的方差，BR 为 0.0025）、α ≈ 2.5–2.9 处的方差、k 方向加权和的同向叠加、零点在某个 α 处的对齐。候选工具必须控制这一类量。
  - BR 的密度最小值 0.419 在 n ≈ N/2：障碍就是共振点附近宽约 ±2% 的窗口里素数被压掉约 40%。在 N = 10⁷，这样的亏损仍在黎曼定理允许的涨落之内。
  - 更正"素数侧：方差的对角/非对角分解与 k 方向的抵消"一条的判读：那里拿中位数 0.15 与 0.67 比，没有计零分布的宽度。按正确的零分布，N = 10⁷ 时真实世界为 p = 0.05，"抵消强于随机"只是弱证据。

### 筛子第三版：三个 N、BN 世界、刀切误差与精度需求表（2026-12-14；用户："这一轮的问题呢，而且工具必须描述数据精度，现有的工具都缺少这个"，"现有的精度和需要的精度差了一个数量级，所以必须高精度"；代码 screen/worlds.py（nudged_world）、screen/screen.py、screen/window_stat.py、screen/precision_table.py；说明 screen/screen.md §3b、§3c、§6；输出 screen/screen_<N>_out.txt、screen/window_out.txt、screen/precision_table_out.txt；图 screen/fig_precision.png）
- 登记（运行前写定，screen.md §3b）的八条问题与结果：
  1. 只有一个 N：改为 N = 3·10⁶、10⁷、3·10⁷。
  2. 第二版是看过 10⁷ 后改的：冻结，3·10⁶、3·10⁷ 作样本外检验，结果见下。
  3. 零点一侧高度不对等：在每个障碍世界自己的 T_b 上同样算 R 与 GUE。
  4. kcancel 的零假设：加 E(k) 在偶、奇类内循环平移的零假设。
  5. 方差的系统误差下限 0.02：样本外真实世界 |z| = 0.92、1.00、1.02，仍在 4 以内。
  6. 目标量的绝对阈值：只报随 N 的变化。
  7. 盲区：这一条写错了，见下面"更正"。
  8. 内存：逐个世界算完即释放，3·10⁷ 跑通（404 s）。
- [数值] 第二版的样本外检验（真实世界；10⁷ 是调参点）：
  - 方差：|z| = 0.92、1.00、1.02，通过。z 在 21–23 个 h 上的均方根为 0.66、0.42、0.57，σ_J 偏保守。
  - HL 形状：0.437、0.454、0.455。
  - HL 幅度：b − 1 = −0.00001、−0.00001、−0.00013。3·10⁷ 上是 4.2 个最小二乘标准误，按第二版判据为分不清，这是样本外失败。原因是最小二乘标准误假定各 k 的残差独立，没算 E(k) 在 k 方向的相关。按 n 分 20 块的刀切标准误是它的 16、13、11 倍；按刀切误差，三个 N 上分别偏 0.0、0.0、0.4 个。
  - kcancel：真实世界的中位数 0.200、0.223、0.077。单侧 p 值（随机符号 / 循环平移）为 0.045/0.035、0.050/0.025、0.005/0.005；3·10⁷ 上两种零假设都到了 200 次抽样的下限 1/201。
- 事后改动（screen.md §3c，看过三个 N 的结果之后）：加 BN 世界；HL 幅度改用刀切误差；零点一侧的已知界改用精确的 F(0)；每个障碍世界单列 δ，并注明不靠统计量就能排除它的定理；加局部的窗口量。
- [数值] BN（第 32 轮的世界）。三个 N 上 M = 551、1006、1742 个最低真实零点挪到格点，最大挪动 0.308、0.401、0.340，零点到 T_b = 877、1427、2243，个数与真实零点相同；δ ∈ [−0.970, 1.137]、[−0.998, 1.354]、[−0.997, 1.202]。
  - 目标量：S(N)/(N log²N) = 0.0326、0.0335、0.0410。真实世界为 0.0054、0.0020、0.0042，σ_S = 0.0091、0.0077、0.0066。强度 c = S/(N log³N) = 0.0022、0.0021、0.0024。
  - 方差（同一 h，α ≈ 2.5）：J/MS − 1 = +1.51、+1.68、+2.05，真实世界 +0.05、−0.05、−0.03；δ/σ = 9.6、15.3、18.4。
  - HL：形状 0.442、0.458、0.458，真实世界 0.437、0.454、0.455（σ = 0.007），δ/σ = 0.3、0.3、0.2。幅度 b − 1 = +0.00097、+0.00061、+0.00031，按真实世界的刀切误差 δ/σ = 0.4、0.5、0.6。两项都分不开。
  - kcancel：3.95、5.46、8.51。随机符号零假设下 p_high = 0.005；循环平移下 p_high = 0.025、0.015、0.010。同向叠加。
  - 零点（BN 自己的 T_b）：max F_n = 3.796、4.338、4.523，在 α = 2.09、2.13、2.15。真实世界 1.125、1.086、1.056，σ_F = 0.044、0.033、0.026；δ/σ = 30、49、67。BN 的峰达到它自己 F(0) 的 0.90、0.92、0.88。
- [数值] 精度需求表（对 BN）。所需精度 δ = |s_BN − s_R|/2：一个把 s 证到 s_R ± δ 以内的定理，能在这个 N 上排除 BN。已知精度 = 已知定理给的界与真实值之差。
  - 窗口量 D(x, h) = (ψ(x + h/2) − ψ(x − h/2) − h)/h，x 在 N/2 附近，h = 2π(N/2)/T_b = 0.62、0.64、0.66·√x log x：
    - BN 的 D = −0.426、−0.428、−0.441；同一处真实世界 −0.001、+0.005、+0.001。
    - 真实 D 在 [N/4, N] 上的标准差 0.019、0.013、0.011（Cramér 型 √(log(x/h)/h) = 0.021、0.016、0.012）。
    - δ = 0.213、0.217、0.221，δ/σ = 11、17、21。
    - 黎曼定理下的显式界（Lee–Nosal 两端相减，是三个界中最小的）|D| ≤ 1.491、1.581、1.663，等于 7.0、7.3、7.5 δ。
  - 零点 max F_n：δ = 1.34、1.63、1.73。正性给 F(α) ≤ F(0)；真实零点的 F_n(0) = 4.225、4.688、5.124。已知精度 F(0) − F_real = 3.10、3.60、4.07，等于 2.3、2.2、2.3 δ。
  - 方差：已知的是黎曼定理下 J/MS ≪ α log X（Selberg），手头文献没有显式常数，算不出倍数。
  - 目标量：已知 S ≪ N log³N（只读过摘要，常数未核对），算不出倍数。
  - HL 幅度与形状：数据本身分不开（δ/σ ≤ 0.6）。
- [数值] 整体量被稀释。(b − 1)·T_b 在三个 N 上近似不变：BR 为 0.75、0.84、0.81，BRD 为 1.74、1.67、1.52，BN 为 0.85、0.88、0.70。障碍世界的整体幅度按 1/T_b 变小，与真实世界刀切误差（约按 N^{−0.6} 变小）同步，所以一直分不开。局部量（窗口、零点）的 δ 不随 N 变小，δ/σ 随 N 增大。
- 判读：
  - [数值] 数据精度不是瓶颈。分得开的量 δ/σ 在 10 到 67 之间，并随 N 增大。分不开的是整体平均量（HL 幅度与形状），原因是障碍集中在 N/2 附近、相对宽度 ∝ 1/T_b 的窗口里。
  - [数值] 用户说的差一个数量级，在素数侧窗口量上量到了：黎曼定理下最好的显式界是所需精度的 7.0–7.5 倍，并随 N 增大。[启发] h ≍ √x log x 时 Lee–Nosal 的界约为 (log x − log log x)/(4π·h/(√x log x))，按 log x 增长；BN 的 D 和所需 δ 不随 N 变，所以这个倍数按 log x 增长。
  - [数值 + 构造] 倍数的分解（N = 10⁷）：已知 1.58，BN 的亏损 0.43，所需 0.22。按第 32 轮的构造，BN 的零点都在临界线上、个数与真实零点相同，素数测度非负，支撑是素数幂；所以只用这些性质的论证，在这个 N、这个尺度上证不出 |D| < 0.43。1.58 到 0.43 的 3.7 倍，是这些性质内部至多能挤出的余量；0.43 到 0.22 的 2 倍，必须来自这些性质之外，而 BN 与真实世界只差 Λ(p) = log p。
  - [数值] 零点一侧：BD、BN 在共振处达到 F(0) 的 0.88–0.92，正性界几乎被达到，已知精度只是所需精度的 2.2–2.3 倍。[启发] 这是满强度障碍下的倍数。要到 N log²N，还要排除更弱的障碍，在这些 α 上需要 F = O(1)；而按公式 F(0) − 1 在 T = 10³、10⁶、10⁹ 为 3.3、10.1、16.9，差一个 log。
  - 现有工具缺精度描述，具体是：Selberg 的方差界、Goldston–Yang 的 N log³N 只有 ≪，没有可用的常数；正性界写成 (1 + o(1)) log T 时，o(1) 在 T ≈ 10³ 约为 −35%（T = 1427：F(0) = 4.69，log T = 7.26）。上一条记录和精度表第一稿都用了 log T，夸大了零点一侧已知界与所需精度的差距。
- 更正上一条（"筛子：真实世界、GUE 世界与障碍世界"）：
  - "幅度 b − 1 = ⟨(f − 1)²⟩（BR 为 0.0025）"列为能分开真实世界与障碍的量，依据是最小二乘标准误（49.6 个）。按真实世界的刀切误差，10⁷ 上 BR 只有 2.0 个，BRD 0.9 个，BN 0.5 个。幅度分不开真实世界与有真实算术的障碍世界。
  - screen.md §3b 第 7 条说"三者兼备的世界还没有"，这是错的：第 32 轮的 reweighted_world.py 就是。登记盲区之前应先查 LEDGER §2。
- 对原题：一个能用的工具至少要满足三条。
  1. 局部：在 N/2 附近 h ≍ √x log x 的尺度上起作用。整体平均量会把障碍按 1/T_b 稀释掉。
  2. 用到 Λ(p) = log p。BN 与真实世界只差这一点。
  3. 带显式常数。在 N = 10⁷ 上要把窗口偏差证到 ≤ 0.22（已知 1.58），而且要跟得上随 log x 增长的倍数。

### 审阅三条的核对：BN 的显式公式、BN 族的增长、单边精度（2026-12-14；用户转来三条审阅；代码 screen/bn_check.py，输出 screen/bn_check_<N>.json；精度表第 8 节；图 screen/fig_precision.png 已按单边改画）
1. BN 的显式公式与零点集。
  - [命题，已核] 记 G(w) = −ζ′/ζ(w)。Re s > 1 时
    Σ_n Λ_BN(n)n^{−s} = G(s) − Σ_{j≤M}[G(s+½−iγ′_j) + G(s+½+iγ′_j) − G(s+½−iγ_j) − G(s+½+iγ_j)] + Σ_{j≤M}[2G(s+1) − G(s+1−iν_j) − G(s+1+iν_j)] − P(s)，
    其中 P 是 n < x₀ 的有限 Dirichlet 多项式。右边在 ℂ 上亚纯，所有留数都是整数，所以 ζ_BN := exp(−∫Σ_n Λ_BN(n)n^{−s}ds) 是 ℂ 上的亚纯函数。
  - [命题，已核；用到黎曼定理，以及这 M 个零点是单零点（数值上已知）] Re s > 0 内只有这些奇点：s = 1（留数 1）；未挪动的真实零点，以及挪到格点的 ½ ± iγ′_j（留数都是 −1）。原位置 ½ ± iγ_j 的极点被 G(s+½∓iγ_j) 的极点恰好抵消。所以 Re s > 0 内 BN 的零点侧是真正的零点集，重数都是 1，个数与真实零点相同，Riemann–von Mangoldt 精确成立；显式公式按留数精确成立。
  - [命题，已核] Re s = 0 上另有奇点：ζ_BN 在 i(±γ_k + γ_j)（k ≠ j）处有零点，在 i(±γ_k + γ′_j)（k ≠ j）处有极点，来自交叉项 (Λ − 1)δ。k = j 的那一簇（s = 0 处 2M 阶零点，±iν_j 处的极点）被 β 项恰好抵消。所以 Re s = 0 上的零点侧是带号的。真实 ζ 在 Re s = 0 上既无零点也无极点（函数方程加 Re s = 1 上无零点）。
  - [数值] 把 ψ_BN − ψ 精确拆成两部分：shift(x) = Σ_{x₀≤n≤x} δ_osc(n)（对全部整数求和，即挪动零点的那一项）；cross(x) = 其余部分（Re s ≤ 0 的贡献）。
    - BN 窗口里 D_shift = −0.4365、−0.4401、−0.4409（N = 3·10⁶、10⁷、3·10⁷），与挪动零点的留数和之差 < 3·10⁻⁷。
    - D_cross = +0.011、+0.007、−0.0003；[0.45N, 0.55N] 上 |D_cross| ≤ 0.026、0.010、0.006。
    - [1.1x₀, N] 上 |cross(x)| ≤ 2.3·x^{1/4} log x，而 shift 到 4.5√x。
  - [数值] 正性：δ ≥ −1 在 [x₀, N] 的素数幂上逐个检查过。最小值 −0.970、−0.998、−0.997 出现在 x₀ 刚上方；N/2 附近为 −0.809、−0.834、−0.855。n > 16M² ≈ 1.62N 时由 |δ| ≤ 4M/√n < 1 自动成立；(N, 1.62N] 没有检查。
  - 结论：上一条"BN 满足黎曼定理、Riemann–von Mangoldt、正性、支撑是素数幂"在 Re s > 0 上精确成立，但它不满足的性质有两条：Λ(p) = log p；Re s = 0 上没有奇点（函数方程）。记 P = {Re s > 0 内的黎曼定理与 Riemann–von Mangoldt，Λ ≥ 0，支撑是素数幂，显式公式允许 Re s ≤ 0 上带任意整数留数的奇点}。[数值 + 构造] 只用 P 证不出 D > −0.43（N = 10⁷，h = 0.64√x log x，x 在 N/2 附近）。这是单边陈述。
2. BN 族对目标的地位。
  - 审阅说得对：单个 N 上 S_BN/(N log²N) = 0.033–0.041 与 |S| ≤ CN log²N 相容，BN 本身不是反例。成为障碍要看 N → ∞ 时的族。
  - [数值] 族 BN_N（最低 M = 0.45√(N/2) 个真实零点挪到 2π/log(N/2) 格点）：
    - (S_BN − S_R)/N = 6.03、8.19、10.92。
    - 公式 (1/6π)[log³(T_b/2π) − log³(γ₁/2π)] = 6.36、8.44、10.74，比值 0.948、0.970、1.017。
    - 公式由定理 B 的 S/N = (L²/2π)log(T_b/T_a) 改写为 S/N ≈ 2π∫ρ(t)² d log t 得到，ρ 是对齐零点的密度，这里取 Riemann–von Mangoldt 密度 log(t/2π)/2π。DPP 版连续系统的 S/N = 6.359、8.391、10.767，与同一公式相差 1% 以内。
  - [启发] T_b 由 N(T_b) = 0.45√(N/2) 定出，log(T_b/2π) = ½ log N − log log N + O(1)，所以 S_BN/N ≈ log³N/(48π)·(1 + O(log log N/log N))，S_BN/(N log²N) → ∞。这是比障碍定理强的陈述：在 P 下推不出 N log²N。它目前是数值加启发，不是定理。要写成定理，需要：定理 B §4.7–4.10 的 Riemann–von Mangoldt 密度版（§8 的 DPP 版也缺这一步）；交叉项 cross 的界；正性在全部 n 上的证明。
  - [数值] N/2 附近 δ 的最小值 −0.81、−0.83、−0.86，在向 −2·0.45 = −0.9 靠近，正性余量随 N 变小。若在更大的 N 上碰到 −1，可取 M = c√(N/2)、c < 0.45：常数变小，log³ 不变。
  - 障碍定理的记录里补注了 Riemann–von Mangoldt：Π_N 的零点密度 L/2π 在 [N^{1/4}, √N] 上渐近地是 Riemann–von Mangoldt 密度的 2–4 倍；N = 3·10⁶、10⁷、3·10⁷ 时零点总数是主项的 4.5、4.3、4.1 倍；BR 为 5.5、5.3、5.1 倍，BRD 为 2.0 倍。所以定理 B 的推论只排除只用局部密度上界的论证。已补在 LEDGER §1.1 与 barrier_theorem.md §6。
3. 窗口量与单边精度。
  - 审阅说得对，撤回两处：
    - (a) "把 RH 显式界磨得再细，最多也只到 0.43"没有证明。BN 只给出由 P 不可证的阈值 θ*(P) 的下界：亏损一侧 θ* ≥ 0.43。亏损一侧又有 θ* ≤ 1，因为 Λ ≥ 0 给出 D ≥ −1。盈余一侧，[启发] 在 T_b 以上再对齐更多八度可能把阈值推到 log x 的量级（审阅的判断，未计算）。所以"3.7 倍是这些性质内部的余量、2 倍来自外部"的拆分也撤回。
    - (b) 排除 BN 只需单边界 D > D_BN；δ = |D_BN − D_R|/2 里的因子 2 来自对称定义。
  - [数值] 按单边重算（精度表第 8 节）：
    - 窗口：要证 D > −0.426、−0.428、−0.441。平凡的单边界 D ≥ −1 只差 2.35、2.33、2.27 倍；用 Lee–Nosal 的双边界是 3.50、3.69、3.77 倍。上一条的 7.0–7.5 倍同时用了对称 δ（多出 2 倍）和双边界（比平凡单边界多 1.6 倍），作废。
    - 零点：在共振 α 处要证 F < 3.796、4.338、4.523。正性给 F ≤ F(0) = 4.225、4.688、5.124；按高出真实值的量算，只差 1.16、1.11、1.17 倍。
  - 判读：
    - [数值] 对固定 N 的满强度障碍，已知界与所需界相差不到一个数量级：零点一侧约 10%–17%，窗口约 2.3 倍。BN 在这两个量上都几乎顶到正性给的界，因为它本来就是按正性的极限构造的。
    - [启发] 数量级在渐近要求里。按 S/N ≈ 2π∫ρ_al² d log t，若第 m 个八度里对齐零点的比例为 θ_m，则 S 多出的部分约为 N Σ_m θ_m² log²(T_m)/(2π)·log 2，而该八度的 F 峰高出 1 的量约为 θ_m²(F(0; T_m) − 1)。正性只给 θ_m ≤ 1，即 Σ_m θ_m² 最多等于八度数（∝ log N），这就是 log³。要 N log²N，需要在约 ½ log₂ N 个八度上同时有 Σ_m θ_m² = O(1)；例如每个八度 θ_m² ≲ 1/log N，即 F 峰 = O(1)，比正性给的 F(0) − 1 ≈ log(T/2πe) − 1 小一个 log。N = 10⁷ 时 BN 只覆盖 log(1427/14.1) = 4.6 个 e 倍的高度区间，log³ 与 log² 的差还小；这个 log 在 T ≳ 10⁶ 时才到 10 倍。
    - 用户说的"差一个数量级、必须高精度"，对应的是：在全部约 ½ log₂ N 个尺度上同时把对齐压到平均 θ_m² ≲ 1/log N。在单个尺度上，排除满强度的 BN 只需比正性好 10% 到 2.3 倍，但必须用到 P 之外的信息（Λ(p) = log p 或函数方程）。

### 审阅第二轮的核对：重数、正性与 c(N)、八度条件与 Gonek 阈值（2026-12-14；用户的三条；代码 screen/margin_check.py，输出 screen/margin_check.json）
1. 重数。
  - 同意。定理版不依赖"挪动的 M 个零点是单零点"（对一切 N 这等价于简单零点猜想的一部分）。按重数整体挪动：设高度 ≤ T_b 的零点有不同纵坐标 γ_j，重数 m_j，Σm_j = M。令 δ_osc(n) = −2n^{−1/2} Re Σ_j m_j(n^{iγ′_j} − n^{iγ_j})。
  - [命题，已核] Dirichlet 级数中对应的项为 −Σ_j m_j[G(s+½∓iγ′_j) − G(s+½∓iγ_j)]，所有留数仍是整数：
    - ½ ± iγ′_j 处是 m_j 重零点；
    - ½ ± iγ_j 处 G(s) 的留数 −m_j 被恰好抵消；
    - Riemann–von Mangoldt 计数（按重数）不变。
  - 补一点：要恰好抵消 s = 0 与 ±iν_j 那一簇，β 的权要取 m_j²，即 β(n) = (2/n)Σ_j m_j²(1 − cos(ν_j log n))。原因是 s = 0 处的留数为 −2Σm_j²，±iν_j 处为 +m_j²。取 m_j 时留数仍是整数，只是那一簇不完全抵消，与 Re s > 0 无关。
  - 本轮数值用到的零点高度 ≤ 6.04·10⁵（N ≤ 10¹³）。[文献，未核对原文] 黎曼假设已验证到 3·10¹²（Platt–Trudgian，arXiv 2004.09765），验证方法同时给出零点为单零点，所以数值部分不受影响。
2. 正性与 c。
  - [数值] 直接算 N/2 附近的余量。方法：e^{iγ′_jL} 用格点精确相位，u = log n − L 取 [−12/T_b, 12/T_b]，步长 0.002/T_b，连续变量。c = 0.45 时：
    - N = 3·10⁶、10⁷、3·10⁷：余量 0.1905、0.1657、0.1448，与上一条逐个素数幂检查的 0.191、0.166、0.145 一致。
    - N = 10⁸、10⁹、10¹⁰、10¹¹、10¹²、10¹³：余量 0.158、0.155、0.167、0.159、0.162、0.161。
    - 单看对齐部分，效率 max_u Re(e^{iπ/4}Σe^{iγ′u})/M 从 0.944 慢慢降到 0.932，它给出的确定部分的余量从 0.151 升到 0.161。
    - 3·10⁶–3·10⁷ 的下降来自真实零点那一项的涨落：与对齐部分之差为 +0.040、+0.013、−0.009，到 10¹⁰ 以上 ≤ 0.009，在缩小。
    - 所以按 log N 线性外推、约 10¹¹ 归零的判断，数值不支持。
  - [启发] 若 γ′/T_b 的分布趋于 [0, 1] 上均匀，效率 → max_v (sin(π/4) − sin(π/4 − v))/v ≈ 0.925（v ≈ 1.2；实测最小值在 v = uT_b ≈ −1.15），c = 0.45 的余量 → 1 − 0.9·0.925 ≈ 0.17。
  - [数值] 其他 c：N = 10¹⁰ 和 10¹² 时，c = 0.3、0.4、0.5 的余量为 0.44、0.26、0.07。
  - 定理版仍应写 c = c(N)，但理由与外推不同，在于严格证明正性：
    - N/2 附近只能用平凡界 |Σ| ≤ M，这要 4c < 1。
    - 在 [x₀, 16M²] 上，真实零点的和 Σ_{γ≤T_b} n^{iγ} 没有比平凡界更好的逐点界：Gonek 一致 Landau 公式的误差项 √n log(nT) log log n 在 √n ≤ 4M 时大于平凡界 M。所以要么把补丁放到 x₀ ≍ M² ≍ c²N，并重新估计补丁对 S 的贡献（定理 B 的 x₀ = L²，这一项是 O(N^{3/4}L²)；补丁变大后要重算），要么另找逐点界。
  - 同意把 log(c(N)√N) ≍ log N 写入定理条件，它保证 log³。c(N) = 1/log N 时 log(T_b/2π) = ½ log N − O(log log N)，首项常数 1/(48π) 不变；代价是 N/2 处的深度只有约 2c(N)·0.93，窗口亏损约 0.95c(N)。
3. 八度条件与 Gonek 阈值。
  - 同意。[启发] S/(N log²N) ≈ (log 2/2π) Σ_m θ_m² (log(T_m/2π)/log N)²，即在 K ≍ ½ log₂ N 个八度上要求 Σ_m θ_m²(log T_m/log N)² = O(1)，等价于加权平均意义下 θ_m ≪ K^{−1/2}。每个八度 θ_m ≤ 1 − ε 只改进 log³ 的常数。
  - 更正上一条的说法"单个尺度上只需比正性好一点"：这句只对固定 N 的满强度 BN 成立。对目标，每个八度的 F 峰高出 1 的量 ≈ θ_m²(F(0; T_m) − 1)，平均要比正性小一个 log。上面 c(N) = 1/log N 的 BN 族仍是 log³，而窗口亏损只有约 0.95/log N，所以窗口量在单个尺度上的所需精度也是一个 log。
  - [文献；表述经用户对照 arXiv 2601.18025 定理 2 核对，见下一条] Gonek（1993）一致 Landau 公式：Σ_{0<γ≤T} x^{iγ} = −(T/2π)Λ(x)x^{−1/2} + O(√x log(2xT) log log 3x) + ⋯（RH 下）。
  - [数值] x = 5·10⁶ 时，误差项（常数取 1）直到 T ≈ 1.25·10⁵ ≈ 56√x 才小于平凡界 N(T)。渐近地，阈值为 T* ≈ 6π√x log log x。BN 对齐到 T_b = 1427 ≈ 0.64√x。
  - [启发] 正性把完全对齐的范围限制在 T ≲ π√x/log x（对齐零点总数 ≤ √x/2）。Gonek 在 T ≳ T* 以上给出 θ(T) ≲ √x log x log log x/N(T)，这些八度对 S 的贡献合计 O(N log²N)。所以 log³ 与 log² 之差全部来自 [N^ε, √N/log N] 这一段：那里正性只给 θ_m ≤ 1，Landau–Gonek 不给信息。一个 log² 的证明，必须在这一段上做到 Σ_m θ_m²(log T_m/log N)² = O(1)。

### Gonek 公式的核对与 α ≥ 2 区域的对应（2026-12-14；用户）
- [文献；表述经用户对照 arXiv 2601.18025 Theorem 2 核对，Gonek 原文未读] 一致地对 x, T > 1：
  Σ_{0<γ≤T} x^ρ = −(T/2π)Λ(x) + O(x log(2xT) log log 3x) + O(log x·min(T, x/⟨x⟩)) + O(log(2T)·min(T, 1/log x))。
  RH 下除以 √x，就是上一条所用的形式；阈值 T* ≈ 6π√x log log x 的推导成立。
- 对应（用户指出）：T ≤ √x 等价于 α = log x/log T ≥ 2。
  - 零点侧：上一条说"log³ 与 log² 之差全部来自 [N^ε, √N/log N]"，那里正性只给 θ_m ≤ 1，Landau–Gonek 不给信息。
  - 素数侧：r_prime.md 第 54 条说"α ≥ 2 时任何逐个 k 的上界都不够，要靠 E 在 k 方向的符号抵消"。
  - 两者是同一区域。
- 筛子里的 kcancel 统计量取 √X ≤ h ≤ X/10，即 α ∈ [2, log X/log 10]，正落在这个区域。真实世界在 N = 3·10⁷ 上 p ≤ 0.005（抵消强于两种零假设），BN 为同向叠加（p_high = 0.005）。

### 八度精度表：在 x = N/2 处逐个八度比较对齐比例（2026-12-14；用户："继续做"，并给出 Gonek 公式的核对与 α ≥ 2 的对应；代码 screen/octave_table.py，输出 screen/octave_out.txt、screen/octave_table.json，图 screen/fig_octaves.png）
- 作废说明（2026-12-14，用户："八度表不必重做，在旧表上注明作废原因"）：本条的数值没有错，作废的是其中的工具规格（对每个 x、每个 α ≥ 2 的八度给 θ_m(x) 的逐点界，加权平方和 O(1)）以及"所需是加权平均 θ_m² ≲ C/K"。原因：θ_m 是一次和，而 S 是 v_γ = (N/2)^{iγ} 的全纯二次型，核只耦合 |γ − γ′| ≲ √γ；在长于 √γ 的窗口上改号，S 不变，θ_m 却被抵消（N = 10⁸：八度和是 BN 的 13%–15%，S 是 BN 的 0.92–1.20 倍；下面"θ 版定理′的检验"）。所以八度条件不是 S 小的必要条件，S/(N log²N) ≈ Σ_m w_m θ_m² 也只对符号一致的对齐成立。规格改按局部能量写，见下面"规格改写：按局部能量"。
- 定义：x = N/2，八度 [T_m, 2T_m)，T_m = 14·2^m，m = 0, …, 15（真实零点到 10⁶）。
  - θ_m = |Σ_{γ∈八度} x^{iγ}|/N_m：对齐比例。
  - 独立随机相位的期望 0.886/√N_m。
  - 正性上界 min(1, √x/(2N_m))（单个八度单独对齐时；预算是各八度共用的）。
  - Landau–Gonek 上界 2√x log(4xT_m) log log 3x/N_m：误差项常数取 1，取八度两端；x = N/2 不是素数幂。
  - 权重 w_m = (log 2/2π)(log(√2T_m/2π)/log N)²，使对齐的八度给出 S/(N log²N) ≈ Σ_m w_m θ_m²。
  - 所需：加权平均 θ_m² ≲ C/K，K = ½ log₂ N。
- [数值] N = 10⁷、3·10⁷、10¹⁰、10¹³（K = 11.6、12.4、16.6、21.6）：
  - 真实零点：每个八度的 θ_m 与随机期望之比在 0.13–2.46，包括 α ≥ 2 的全部八度，与独立随机相位相容。Σ_m w_m θ_m² = 7.0·10⁻⁴、2.9·10⁻⁴、1.4·10⁻⁴、2.0·10⁻⁴。
  - BN：T_b 以下的八度 θ_m = 1，Σ_m w_m θ_m² = 0.029、0.033、0.057、0.085，随 log N 增长。实测 S/(N log²N) 为 0.0335、0.0410（10⁷、3·10⁷），八度和是主阶预测，低 14%–20%。
  - Landau–Gonek（常数取 1）在 α ≥ 2 的每个八度上都 ≥ 1，不给信息。这样的八度（从 T = 14 数起）有 7、8、12、16 个。正性在这些八度上只给 θ_m ≤ 1。N = 10⁷ 时 Landau–Gonek 只在最高的八度 [4.6·10⁵, 9.2·10⁵)（α = 1.15）降到 0.44。
- [数值] 素数侧，同一 α（h = X^{1−1/α}）上的 |RK(h)|/RS(h)（随机符号零假设下逐个 h 的中位数约 0.67）：
  - BN：0.5–27，在 α ≈ 2.3–2.6 处最大（14–27），同向叠加。
  - 真实世界：α ≥ 2.5 时为 0.01–0.35，强于随机；α ≈ 2.1–2.4 时为 0.72、0.82、1.46，与随机同级。
- 判读：
  - [数值] α ≥ 2 的每个八度上，数据精度远超所需：真实 θ_m² ~ 1/N_m，比所需的 C/K 小几个数量级（除了 T ≤ 56 的最低几个八度，那里 N_m ≤ 24、权重 ≤ 0.003）。
  - [启发] 用户说的"差一个数量级"，按八度量就是：已知（正性）θ_m² ≤ 1，所需加权平均 θ_m² ≲ C/K，差 K/C；K = ½ log₂ N 在 N = 10⁷ 为 11.6，在 10¹³ 为 21.6，随 log N 增长。θ_m² 正是 S 与 F 峰超出量所看的量。
  - 现有工具在这一段能给的只有 θ_m ≤ 1：正性只管对齐零点的总数（压住的是 T_b 以上），Landau–Gonek 在 T ≲ 50√x 以下不给信息，平均型的对关联结果（对 x 平均、或对 α 平均）看不到单个 x 处的对齐。所以工具的规格是：对每个 x、每个 α ≥ 2 的八度给出 θ_m(x) 的逐点界，加权平方和为 O(1)，并且要用到 P 之外的信息（Λ(p) = log p 或函数方程）。
  - 素数侧 α ≈ 2.1–2.4 的真实 k 向和只与随机同级，强于随机的抵消从 α ≈ 2.5 起；排除 BN 不需要强于随机，随机级（≈ 0.7）对 BN 的 14–27 已经差了 20 倍以上。

### θ 版定理′的检验：S 是 v 的全纯二次型，八度一次和管不住它（2026-12-14；用户的两条：规格需要 θ 版定理′；Vaughan 拆分只会是描述性的；代码 screen/meso_test.py、screen/meso_test2.py，输出 screen/meso_test_1e+07.json、screen/meso_test2_<N>.json）
1. 机制。
  - [推导，依据 barrier_theorem.md §4.7–4.9] 零点双和的主项是 S₁₁ = 2N Re[i Σ_{γ,γ′>0} G(½+iγ, ½+iγ′) 2^{i(γ+γ′)} v_γ v_γ′]，其中 v_γ = (N/2)^{iγ}。
  - 这是 v 的全纯二次型：用的是 v_γ v_γ′，不是 v_γ v̄_γ′。
  - 核按 Stirling 为 √(2π) e^{−3πi/4} u^{−3/2} e^{iuD(p)}，且 uD(p) ≈ (γ − γ′)²/(2u)。v 在 √γ 尺度上相干时，只耦合 |γ − γ′| ≲ √γ。
  - 所以在比 √γ 长得多的窗口上整体改号 v → −v，S 的主阶不变；八度一次和 θ_m 却被抵消掉。
2. [数值] 最低 M = 0.45√(N/2) 个（或 r 倍）真实零点挪到格点 δ(k + c)，c = 1/8 或 5/8 按窗口选（窗口长 κ√t），改号即 c 换成 5/8。S/N 用精确零点双和计算。"八度和"指 Σ_m w_m θ_m(x)²，取 x = (N/2)e^u、|u| ≤ 0.05 上的上确界。"凹陷"指 2x^{−1/2} max Re Σ v e^{iγ′u}，正性要求它 < 1。
  - N = 10⁷，BN：S/N = 8.43，八度和 0.0367，凹陷 0.847。
    - 交替改号，κ = 4：S/N = 5.97，八度和 0.0084，凹陷 0.34。
    - 随机改号，κ = 4：S/N = 7.23，八度和 0.0222，凹陷 0.39。
    - 零点数 ×2：交替 S/N = 7.97（凹陷 0.63）；随机 9.34（凹陷 0.72）。
    - 零点数 ×4（到 T = 4529）：交替 10.65（凹陷 1.11，正性破）；随机 12.48（凹陷 0.92）。
  - N = 10⁸，BN：S/N = 13.75，八度和 0.0543，凹陷 0.845。
    - 交替 κ = 4，×1：S/N = 9.80，八度和 0.016。
    - 交替 ×2：S/N = 12.69，八度和 0.0069，凹陷 0.53。
    - 交替 ×4（到 T = 12169 ≈ 1.7√x，α 低到 1.88）：S/N = 16.45，八度和 0.0079，凹陷 0.89。
    - 随机 ×4：S/N = 18.68，八度和 0.0133，凹陷 0.89。
  - 对照（每个窗口相位均匀随机，e^{2iψ} 不相干）：N = 10⁷ 上 S/N = −0.3 到 −1.8，S 抵消。这验证了机制。
  - 窗口与核同尺度（κ = 1, 2）时窗口之间也耦合：交替改号得 S/N = −4.4、−5.6，|S| 仍有 BN 的 53%–66%，八度和只有 BN 的 0.5%–0.8%。
3. 判读：
  - [数值] 用一次和 θ_m 写的 θ 版定理′（即便对 |u| ≤ 0.05 取上确界）不成立。N = 10⁸ 时，八度和只有 BN 的 13%–15%，S 却是 BN 的 0.92–1.20 倍。[启发] 随机改号时每个八度的窗口数 ≍ √T/κ，八度和 → 0，S 保持 ≍ N log³N。
  - [启发] 控制 S 的量必须是二次的、对 √γ 尺度以上的改号不敏感，也就是局部能量。NA 的 𝓕（单位尺度能量，对 x 在宽度 O(1) 的对数窗口上平均）从上方控制 √γ 尺度上的能量，所以定理′本来就是正确形式的"θ 版"。LEDGER §2 的 NA_loc（多频能量形式）是它的局部版本。θ 版要重写，应当用局部能量，不用八度一次和。上一条"八度精度表"里的工具规格作废，改按局部能量重写。
  - 更正"log³ 与 log² 之差全部来自 [N^ε, √N/log N]（α ≥ 2）"：这只对符号一致的对齐（BN 型）成立。
    - 正性与 Landau–Gonek 管的都是一次和，对随机符号是盲的。
    - [数值] N = 10⁸ 上，交替或随机改号的对齐可以用到 T ≈ 1.7√x（α 到 1.88），凹陷 0.89，S 比 BN 大 20%–36%。
    - [启发] 一次和是随机游走，总量 ≍ √(Tℓ) log T，ℓ ≥ √T。它不超过 √x/2，给出 T ≲ x^{2/3}/polylog，即 α ≥ 3/2。
    - 所以对 S 真正依赖的二次对齐，没有已知逐点信息的区域是 α ≥ 3/2。r_prime.md 第 54 条（α ≥ 2 要靠 k 向抵消）与第 55 条的对应，只对符号一致的对齐成立；α ∈ [3/2, 2) 要靠第 54 条里逐个 k 的 HL 误差（猜想）。
4. 第二条（Vaughan）同意，不做。
  - [文献，用户给出，未核对原文] Gallagher–Mueller：黎曼定理加对关联猜想只给出 ψ(x) − x = o(√x log²x)。
  - [启发] 第 m 个八度在长 x/T_m 的窗口里贡献约 √x log T_m θ_m/2π，θ_m ≲ K^{−1/2} 等于逐点节省 √K。没有方法能逐点改进 RH 界的 log 幂；I/II 型估计在这些尺度上逐点弱于 RH。
  - 由第 1 条，一次窗口和本来也不是 S 所依赖的量。

### 规格改写：按局部能量（NA′/NA_loc）（2026-12-14；用户："规格按局部能量（NA′/NA_loc）重写即可，八度表不必重做，在旧表上注明作废原因"；替代"八度精度表"一条里的工具规格）
1. 对象。
  - 𝓕(x,T) = Σ_{0<γ,γ′≤T} x^{i(γ−γ′)} w(γ−γ′)，w(u) = 4/(4+u²)，零点按重数计。
  - 由 w(u) = ∫ e^{−2|τ|} e^{iuτ} dτ，𝓕(x,T) = ∫ e^{−2|τ|} |Σ_{0<γ≤T} (x e^τ)^{iγ}|² dτ ≥ 0：对 log x 在宽 O(1) 的窗口上平均的二次能量。
  - [推导] 对改号不敏感。设 ε_γ ∈ {±1} 在长 ℓ_i ≥ κ√t_i 的窗口上为常数。改号只改变跨窗口边界的对；由零点计数 N(t+1) − N(t) ≪ log t，每个边界的改变量 ≤ 4 Σ_{γ<b<γ′} w(γ−γ′) ≪ log²T · log T。T 以下的边界数 ≪ √T/κ，所以 |𝓕_ε(x,T) − 𝓕(x,T)| ≪ √T log³T/κ。对齐构型的 𝓕 ≍ T log²T，相对变化 ≪ log T/(κ√T)。八度一次和 θ_m 在同样的改号下按窗口数的 −1/2 次方变小（上一条第 2 点）。
2. 所需（定理′，conditional_theorem.md §9）。
  - NA′：𝓕(x,T) ≤ C₀ T log x，x ≥ x₀，e^{(log x)^{2/3}} ≤ T ≤ x²。证明只在 x ∈ {X, 2X}、T ∈ [X/H, X) 上用到它（X 是覆盖 [2H, 2N] 的二进点，且 X/H ≥ e^{(log 2X)^{2/3}}），即 α = log x/log T ∈ (1, (log x)^{1/3}]。
  - 损失线性传递：𝓕 ≤ λ C₀ T log x 给出 |S(N)| ≪ λ N log²N（LEDGER 1.3）。
  - 局部版：NA_loc（rs_local_global.md §1，窗口 [t_j, t_j + c√t_j]）在 L = log x 处成立，就有 𝓕(x,T) ≤ C₂ T log T + C₃（同文 §2，证明只用 L = log x 这一个值）。所以够用的是 NA_loc 在 L ∈ {log X, log 2X}、t_j < X 的窗口上成立。
  - 用 F_n := 𝓕/N(T) 写（随机相位水平为 1）：NA′ 即 F_n ≲ α，因为 T log x ≍ N(T)·α。对关联猜想预测 F_n → 1。
3. 已知。
  - [引理] 平凡界：w ≥ 0，所以 𝓕(x,T) ≤ 𝓕(1,T) ≤ N(T)·max_γ Σ_{γ′} w(γ−γ′) ≪ T log²T。所需与已知之比是 log²T/log x = log x/α²：x = 10⁷、α = 2 时约 4，渐近 ≍ log x。
  - [定理，Montgomery 1973，黎曼定理下] T ≥ x（α ≤ 1）时 𝓕(x,T) = (T/2π)(log x + x^{−2} log²T (1 + o(1)) + o(log T))。定理′在 T ∈ [X, X²] 上用的就是它。
  - [推导，依据 Montgomery 定理与 w ≥ 0] 对 α 的平均有界：F(α) := 𝓕(T^α, T)/((T/2π) log T)，取 r̂(α) = (1 − |α|)₊，其逆变换 r ≥ 0，于是对任意 b，|∫ F(α) r̂(α − b) dα| ≤ ∫ F r̂ = 4/3 + o(1)；又 F ≥ 0，得 ∫_{b−1/2}^{b+1/2} F(α) dα ≤ 8/3 + o(1)。即在长 log T 的 log x 窗口上平均，𝓕 ≪ T log T。NA′ 要的是宽 O(1) 的窗口。
  - [定理，记录内] Theorem AA（LEDGER 1.4）：只用黎曼定理，对数密度意义下几乎所有 N 有 |S(N)| ≤ ω(N) N log²N。对 N 平均后所需成立，缺的是逐点。
4. 障碍在这个规格下的位置。
  - [推导] BN：x = N/2 处格点零点的相位全是 e^{2πic}，所以 T ≤ T_b 时 𝓕_BN(N/2, T) = 𝓕_BN(1, T)，恰好等于平凡界。x = (N/2)e^u 时，由 ∫ w(v) e^{iuv} dv = 2π e^{−2|u|}，𝓕 ≈ e^{−2|u|}(𝓕(N/2, T) − N(T)) + N(T)。离 N/2 的对数距离为 O(1) 的二进点都违反 NA′，倍数 ≍ e^{−2|u|} log x/α²。
  - [推导] 改号的 BN（窗口 κ√t）：由第 1 点，𝓕 只差相对 O(log T/(κ√T))，同样饱和平凡界，八度一次和却被抵消。按局部能量写的规格不区分这两类。
  - 随机改号的对齐可以延伸到 T ≍ x^{2/3}（启发，上一条第 3 点）。NA′ 覆盖全部 α ∈ (1, (log x)^{1/3}]，所以规格不用按 α ≥ 2 或 α ≥ 3/2 分段。
5. 规格。在 x ∈ {X, 2X}、T ∈ [X/H, X) 上证 𝓕(x,T) ≤ C₀ T log x；或者逐窗口证 L = log x 处的 NA_loc。已知的逐点界是平凡界，差 log x/α²；对 log x 平均的界只在长 log T 的窗口上成立。工具要做的是：在宽 O(1) 的 log x 窗口里，把零点相位的二次能量压到平凡界以下一个 log。"差一个数量级"的确切形式是倍数 log x/α²，它随 log x 增长。
6. 登记（运行前，2026-12-14）：能量核对 screen/energy_spec.py。N = 10⁷、10⁸；x ∈ {N/2, N}；T ∈ {T_b/4, T_b/2, T_b, 2T_b, 4T_b}；世界：真实、BN、交替改号 alt(4)、随机改号 signs(4)（κ = 4，挪动的零点数 = M，构造同 meso_test2.py，T_b 以上为真实零点）。统计量 F_n = 𝓕(x,T)/n(T)，n(T) 为实际零点数，𝓕 用精确双重和。
  - 预测 (a)：x = N/2、T = T_b 处 F_n(改号)/F_n(BN) ≥ 0.8（交替）、≥ 0.9（随机），并随 T 增大趋于 1。
  - 预测 (b)：BN 在 x = N/2、T ≤ T_b 处 𝓕(N/2,T)/𝓕(1,T) = 1，误差 ≤ 10⁻⁹。
  - 预测 (c)：x = N 处 BN 的 F_n 与 1 + (F_n(N/2) − 1)/4 相差 ≤ 20%。
  - 预测 (d)：真实零点各处 F_n ∈ [0.5, 2]。
  - 判读：(a) 不成立，则"改号不改局部能量"的推导有错，第 4 点要改；(c) 不成立只影响 x = N 处倍数的估计。
7. 结果（screen/energy_spec.py；输出 screen/energy_spec_1e7_log.txt、screen/energy_spec_1e8_log.txt、screen/energy_spec_<N>.json）[数值]。
  - (a) 成立。x = N/2、T = T_b 处 F_n(改号)/F_n(BN)：交替 0.890（N = 10⁷）、0.926（10⁸）；随机 0.964、0.965。T 从 T_b/4 到 4T_b，交替从 0.820、0.873 升到 0.942、0.957。第 1 点的边界估计手算为 1 − 2.5 log T/(κ√T)（常数未登记），10⁷、T_b 处给 0.88。
  - (b) 成立。BN 在 T ≤ T_b 上 𝓕(N/2,T)/𝓕(1,T) = 1.0000000000。
  - (c) 不成立。x = N 处 BN 的 F_n 只有 1 + (F_n(N/2) − 1)/4 的 0.66–0.71 倍（T ≤ T_b）。原因：挪到格点的零点保留了真实零点的排斥，配对密度在短距离有一个质量为 1 的洞。洞在 u 方向的贡献约为 −(1 − |u|/log(T/2π))₊，不按 e^{−2|u|} 衰减。[事后，未登记] 改用 F_n(x e^u) ≈ 1 + e^{−2|u|} F_n(x) − (1 − |u|/F_n(x))₊（x 为对齐点，F_n(x) ≈ log(T/2π) 起局部密度的作用），T ≤ T_b 的六个值（10⁷、10⁸ 各三个）相差 ≤ 1.2%。T > T_b 时对齐零点与真实零点混合，这个公式不适用（偏 24%–34%）。所以第 4 点第一小点里的 𝓕 ≈ e^{−2|u|}(𝓕(N/2,T) − N(T)) + N(T) 作废，改用这里的式子。
  - (d) 成立。真实零点各处 F_n ∈ [0.845, 1.088]。
  - 平凡界的余量：真实零点 𝓕(N/2,T)/𝓕(1,T) = 0.16–0.30（T 从 T_b/4 到 4T_b）。x = N 处 BN 的 F_n 为 1.33（10⁷）、1.52（10⁸），真实为 0.90、0.99；渐近倍数仍 ≍ e^{−2|u|} log T。
  - 判读：第 1 点和第 4 点的结论（改号不改局部能量；BN 与改号版都在 x = N/2 处饱和平凡界）在 10⁷、10⁸ 上得到支持。

### BN 族定理的数值前置：对格点偏移 c 取第二个傅里叶系数（2026-12-14，登记先于运行；用户："之后转去把 BN 族写成定理，把翻转符号的构造一起纳入"；代码 screen/bn_harmonic.py，输出 screen/bn_harmonic_<N>.json、screen/bn_harmonic_<N>_log.txt）
- 想法。S(N) 未知，所以定理不直接断言 |S_W| 大，而是用 c 的第二个傅里叶系数 F₂ := ∫_0^1 (S_{W(c)}(N) − S(N)) e^{−4πic} dc。真实世界自己的项与 c 无关，在 F₂ 里精确消掉；格点 × 格点的主项按 e^{4πic} 变化；格点 × 真实的交叉项主要按 e^{2πic} 变化，只通过锯齿函数的高次谐波漏进 F₂。若 |F₂| ≥ κ N log³N，则 sup_c |S_{W(c)} − S| ≥ κ N log³N，于是 |S(N)| 与某个 |S_{W(c)}(N)| 中至少一个 ≥ (κ/2) N log³N。翻转符号（窗口上 c ↦ c + ½）不改 e^{4πic}，所以同一个提取对翻转版也成立。
- [推导] 主项的形状：零点双和里格点对的相位是 N^{i(s+s′)} = e^{4πic} 2^{i(s+s′)}，由 barrier_theorem.md (D)、4.10，S_{W(c)} − S ≈ A sin(4πc) + （与 c 无关的项）+（一次谐波），A = N(1/6π)[log³(T_b/2π) − log³(T_a/2π)]。所以 F₂ ≈ A/(2i) = −iA/2。
- 计算：S_W(N) = Σ_{a=1}^{N−1} f_W(a) E_W(N − a)，f_W = Λ_W − 1，E_W 为其部分和，精确到浮点；c = k/16，k = 0, …, 15，用离散傅里叶系数代替积分（谐波 ±14、18 的混叠按 1/m 衰减）。三种构造，N = 10⁷、3·10⁷：
  - V1：BN(c)，最低 M = 0.45√(N/2) 个零点，补丁 x₀ = 1 + 使 δ < −1 的最大素数幂（同 screen/worlds.py）。T_a = γ₁。
  - V3：V1 加交替翻转，窗口 t ↦ t + 4√t，奇数窗口用 c + ½。
  - V2（定理版参数）：x₀ = (N/2)(1 − η)，η = 0.1；挪动 [T_a, T_b] 里的 M′ = ⌊√x₀/4⌋ 个零点，T_a = N^{1/4}；正性由平凡界 4M′/√n ≤ 1 保证。
- 预测：
  - (a) V1：|F₂|/(A/2) ∈ [0.85, 1.1]，arg F₂ ∈ −π/2 ± 0.2（依据：c = 1/8 时 (S_BN − S)/公式 = 0.95–1.02）。
  - (b) V3：|F₂(V3)|/|F₂(V1)| ∈ [0.6, 0.85]（依据：meso_test 里交替 κ = 4 的 S/N 是 BN 的 0.71）。
  - (c) V2：arg F₂ ∈ −π/2 ± 0.3；|F₂|/(A_{V2}/2) 只报告，不预测（带宽 ηN 与核的耦合宽度 N/√u 在 10⁷ 上同级）。
  - (d) 三种构造都有 max_c |S_{W(c)}(N)| ≥ |F₂|。这一条由 |F₂| ≤ sup_c |S_{W(c)} − S| 和 |S| ≪ |F₂| 推出，用来核对程序。
- 判读：(a) 成立说明格点 × 真实的交叉项漏进 F₂ 的部分在这两个 N 上小于主项的 15%；不成立就要先查漏进来的是哪一项，再写定理的误差估计。
- 结果（screen/bn_harmonic_1e7_log.txt、screen/bn_harmonic_3e7_log.txt、screen/bn_harmonic_<N>.json）[数值]。记号：F_k/N，A/N = (1/6π)[log³(T_b/2π) − log³(T_a/2π)]。
  - 真实世界 S/N = 0.522（N = 10⁷）、1.242（3·10⁷）。
  - V1：F₂/N = −0.083 − 4.103i、−0.016 − 5.365i；|F₂|/(A/2) = 0.972、0.999；arg F₂ = −1.591、−1.574。|F₁|/N = 0.023、0.034；F₀/N = −0.097、+0.258。预测 (a) 成立。
  - V3（交替翻转 κ = 4）：|F₂|/(A/2) = 0.856、0.851，arg F₂ = −2.171、−2.160。|F₂(V3)|/|F₂(V1)| = 0.881、0.852，预测 (b) 的区间 [0.6, 0.85] 不成立（偏高）。原因：登记时依据的 0.71 是固定 c = 1/8 处的 S，即 F₂ 在 −i 方向上的投影；翻转把 F₂ 转了约 −0.6 rad，0.85 × cos 0.6 ≈ 0.70，与 0.71 一致。[推导] 转角来自截断的 Fresnel 积分：同窗口的对按 ∫_{|v|≤d} e^{iv²/2u} dv 求和，其相位不是 π/4；跨边界的对被改号，去掉的那部分相位与整体不同。
  - V2（定理参数：x₀ = 0.45N，M′ = 530、918，T_a = N^{1/4}）：|F₂|/(A_{V2}/2) = 0.981、0.982，arg F₂ = −1.591、−1.575，预测 (c) 成立。正性：n ≥ x₀ 上 min δ = −0.42 到 −0.46（平凡界保证 ≥ −1）。
  - (d) 成立：max_c |S_W|/N 为 8.71、7.66、6.47（10⁷）和 12.30、10.36、8.73（3·10⁷），都大于 |F₂|/N。
  - 判读：S_{W(c)} − S ≈ (A_e) sin(4πc + φ_e) + F₀ 在两个 N 上成立，一次谐波 |F₁| ≤ 0.07N，即格点 × 真实的交叉项在 F₂ 和 F₁ 里都只有主项的约 1%。定理里要证的就是这两件事（bn_theorem.md 引理 M、E）。

### BN 族写成定理（2026-12-14；用户："之后转去把 BN 族写成定理，把翻转符号的构造一起纳入"；bn_theorem.md）
- 构造：J 里的零点按重数挪到 δ(ℤ + c_j) 的最近点，允许同一格点放多个零点（|ν_j| ≤ δ/2，引理 H 对每个 j 精确成立）；β 的权取 m_j²；Λ_W = Λ(1 + δ) 只在 n ≥ x₀ 上。定理参数：x₀ = (N/2)(1 − η)，η = N^{−1/10}，T_a = N^{1/4}，M ≤ √x₀/4。翻转：c_j = c + e_j/2，e_j 在长 κ√t 的窗口上为常数。
- [定理] BN-1：ζ_W 在 ℂ 上亚纯；Re s > 0 内唯一极点 s = 1，零点恰为未挪动的零点与 ½ ± is_j；s = 0 和 ±iν_j 处的零点簇精确相消；N_W(T) = N(T) + O(log T)；x₀ ≥ 16M² 时 Λ_W ≥ 0。
- [引理] H：x^{is_j} = Σ_m a_m(δ log x) e^{−2πimc_j}(x(N/2)^m)^{iγ_j}，a_m(θ) = sinc((θ + 2πm)/2)。[引理] F：S_W − S = 2X₁ + X₂ 精确成立，F₂ 里真实世界自身的项精确消失。
- [条件性结论] BN-2：若主项引理 M（M₂ = −(i/2)A(1 + o(1))）与误差引理 E 成立，则对每个大 N，真实系统与 {W(c)} 中至少一个有 |S| ≥ (7/(1536π) − o(1)) N log³N。翻转版同样成立，且八度一次和可以很小。
- 缺口：引理 M 要把驻相引理 4.9 搬到被真实零点部分占据的格点上（占据涨落由 Σ e^{iξγ}、ξ ∈ (0, log 2] 控制，Landau–Gonek 在这里有信息；ξ → log 2 处有 p = 2 的回声）；引理 E 的 E2 里 (Λ − 1)(Λ − 1) 部分对 (j, k) 平凡求和与主项同阶，要用 φ(a) = −a^{−1/2}a_{−1}(θ_a)Z(2a/N) 的结构；E1 需要关于 t 一致的扭曲三角和界 Σ_a f(a)a^{−1/2+it}E(N − a) ≪ √N log³N（未证，未核对文献）。
- 数值见上一条：|F₂|/(A/2) = 0.97–1.00，F₁ 与 F₂ 里的误差合计不到主项的 3%。

### E1 的核对：平凡界与所需界之比、求和形式与均值定理路线（2026-12-14；用户："关于 E1：请先给出 Σ_a f(a)a^{−1/2+it}E(N−a) 的平凡界与所需界 √N log³N 之比……若 E1 在 F₂ 中只以对 t 求和的形式出现……可考虑以格点上的离散均值定理（大筛型不等式）代替'对 t 一致'的逐点界"）
1. 比值。记 Σ(t) := Σ_{x₀≤a<N} f(a) a^{−1/2+it} E(N − a)。
  - [命题，黎曼定理下] 对一切实 t，|Σ(t)| ≤ ((4 − 2√2)/(8√2π) + o(1)) N log²N ≈ 0.033 N log²N。依据：Schoenfeld 的 |ψ(y) − y| < √y log²y/(8π)（y ≥ 73.2），以及 Σ_{x₀≤a<N}(Λ(a) + 1)a^{−1/2} = (4 − 2√2 + o(1))√N。全范围 a < N 时常数为 1/(2π)。
  - 与 √N log³N 之比为 (0.033 + o(1))√N/log N：N = 10⁷ 时 6.5，10⁸ 时 17.9，10¹² 时 1.2·10³。利用第 5 点的窗口抵消，E1 = o(A) 只要 sup_t |Σ(t)| = o(√N log⁴N)，比值 ≍ √N/log²N。两种算法都是幂次节省。
2. 定位。[比较] 不扭曲的同型和 Σ_{a<N} f(a)E(N − a) = S(N)：平凡的黎曼定理界是 (1/(4π) + o(1)) N^{3/2} log²N，已知的界是 ≪ N log³N，节省同样 ≍ √N/log N。所以 E1 要的是已知 log³ 定理的扭曲版，不是原题的最后一个 log。[推导，未写全] 层分解只经过短区间方差；扭曲后显式公式的分母为 ρ + it，Saffari–Vaughan 型的方差界变为 hX log²(2X/h + |t|)，层求和对 |t| ≤ √N 仍给 N log³N（顶层 J₀ 那段要改写）。
3. [引理，精确] E1 的求和形式。记 T(t) := Σ_{x₀≤a<N} Λ(a) a^{−1/2+it} E(N − a)。c 走过 [0, 1) 时 s_j(c) 恰好扫过 I_j := (γ_j − δ/2, γ_j + δ/2] 一次，ds_j = δ dc，e^{−4πic} = e^{−2iLs_j}（4π/δ = 2L，翻转标记 e_j 给出 e^{2πie_j} = 1）。所以
  E1 = −2 ∫_ℝ [T(t) + T(−t)] e^{−2iLt} w(t) dt + E1_β，w(t) := δ^{−1} Σ_j m_j 𝟙_{I_j}(t)，
  并且 E1 与翻转方式无关。固定 c 时它是格点上的和 −Σ_j m_j [T(s_j(c)) + T(−s_j(c))]（用户的形式，点距 δ）；对 c 积分后是以真实零点为中心的窗口平均。∫w² ≤ δ^{−1} Σ_j m_j (N(γ_j + δ) − N(γ_j − δ)) ≪ M/δ：Montgomery 定理给出尺度 δ ≍ 1/log T 上的零点对个数 ≪ N(T)。
4. 单用大筛不够。[命题] 把系数当作任意：Σ_s |T(s)|² ≤ δ^{−1}∫|T|² + ∫|TT′| ≪ (N + T_b)(δ^{−1} + log N) Σ_a |b_a|²，其中 b_a = Λ(a)a^{−1/2}E(N − a)，Σ|b_a|² ≪ N log⁵N；所以 |X₁(c)| ≪ M^{1/2} N log³N ≍ N^{5/4} log³N，差 N^{1/4}。原因：多项式长 N 远大于 t 的范围 T_b ≍ √N/log N，Montgomery–Vaughan 均值定理的主项是 Σ|b_a|²·a；大筛只给出 M ≍ √N 个点之间的正交性，节省 √M = N^{1/4}，需要的是 √N/log N。
5. 均值定理加算术的路线 [推导，未写全]。
  - 窗口抵消：e^{−2iLt} T(t) = e^{−iLt} g(t)，g(t) = Σ_a b_a (2a/N)^{it}。∫_{I_j} e^{−iLt} dt = 0，所以 |∫_{I_j} e^{−iLt} g| ≤ δ ∫_{I_j} |g′|，而 g′ 的系数多一个因子 log(2a/N) ∈ [log(1 − η), log 2]。于是 |E1_T| ≤ 2δ (∫|g′|²)^{1/2} (∫w²)^{1/2}。T(−t) 那一项的频率约为 −3L，窗口长恰为三个周期，同样处理。
  - f 部分（Λ 换成 f）：Gallagher 引理把 ∫_{|t|≤T} |g_f′|² 化为 T² ∫ |Σ_{y<a≤ye^{π/T}} …|² dy/y，短和长 h ≍ N/T_b ≍ √N log N。写 E(N − a) = E(N − y) − D_y(a)，D_y(a) 为长 ≤ h 的短区间和，短和约为 y^{−1/2} ω_y [E(N − y) Δ_h(y) − Σ_{y<a≤y+h} f(a) D_y(a)]。第一项用 sup|E| 与 Saffari–Vaughan（(L5)），第二项（边长 h 的小三角）用 Cauchy–Schwarz、Brun–Titchmarsh 与 Saffari–Vaughan。得 ∫|g_f′|² ≪ N^{3/2} log⁵N，于是 E1_f ≪ δ · N^{3/4} log^{5/2}N · (M/δ)^{1/2} ≍ N log²N。
  - 光滑部分（Λ 换成 1）：T_sm(0) ≍ N，均方集中在 t ≲ 1，落在 w 的支撑之外，Cauchy–Schwarz 只给出 N^{9/8}。要保持双线性：对 E 用显式公式再做驻相，化为挪动零点与全部零点之间、以 Stirling 核为核的双线性型。相位 φ(γ, γ′) = γ log 2γ + γ′ log 2γ′ − u log u（u = γ + γ′），∂²φ/∂γ∂γ′ = −1/u 精确成立，所以每个二进块上核的 L² 算子范数 ≍ 1/u（Hörmander 型；离散化用 TT*，内层和是零点在 x = e^v ≈ 1 处的和，Landau–Gonek 在那里有信息，v = log 2 处有 p = 2 的回声）。用平凡的局部能量 𝓕 ≤ 𝓕(1,T) ≪ T log²T，每块 ≪ log²T，合计 ≪ log³N；乘上 a_{−2} = O(1/L)，E1_sm ≪ N log²N。主项 A 正是同一个界在对齐构型下取到、不带 1/L 的情形。
  - E1_β ≪ N log N（平凡界）。
  - 结论：E1 ≪ N log²N = o(A)。用到黎曼定理（Schoenfeld、Saffari–Vaughan）、Montgomery 定理、零点计数和 x 接近 1、2 处的 Landau–Gonek；不需要对 t 一致的逐点界，也不需要真实零点在 N/2 附近的信息。常数大，只在渐近意义下小于 A ≈ 0.0058 N log³N；10⁷–10⁸ 上这个上界远大于实测（E1 至 E4 合计不到主项的 3%）。
  - 待写：离散的 Hörmander 型界（TT* 与 Landau–Gonek 的误差项）、显式公式的截断、a → N 一端（p → 1 的零点对，靠 E(N − a) 在 N − a 小时小）。

### 反向定理第 1–3 步：均方形式与拆解实验的登记（2026-12-14，登记先于运行；用户："从反向定理开始"，并提出两点：第 3 步直接写成关于真实 μ 的命题，BN 满足 Λ_W = μ*log + Λδ，亏损全在修正项里，在第 2 步用 Λ = μ*log 时就已排除；第 1–3 步一律用均方形式，拆解实验同时跑翻转版 BN，检验第 3 步排除的是均方偏差而不只是同向偏差；代码 screen/inverse_decomp.py）
1. 对两点的核对。
  - 第一点成立。全局有 Λ_W = μ*log + Λδ𝟙[n ≥ x₀]，第 2 步的恒等式只对 μ*log 部分成立，BN 的修正项不进入第 3 步。[注] 第 3 步的证明只会用到 μ 的某些性质（例如 |μ| ≤ 1、积性、黎曼定理下的部分和界）。满足同样性质的伪 μ（例如随机积性函数）构成第 3 步自己的障碍类，证明定稿时要在这一层另做障碍检验。
  - 第二点成立。局部能量是二次的；翻转版 BN 的局部能量是 BN 的 0.82–0.97 倍（energy_spec），一次统计量却很小。
2. 记号。k(w) := (1 − |w|)₊，k̂(r) = (sin(r/2)/(r/2))²。f_W := Λ_W − 1。
  - 素数侧：P_T(y) := −T Σ_n f_W(n) n^{−1/2} k(T log(n/y))，只含 |log(n/y)| ≤ 1/T 的 n，即长约 2y/T 的窗口。
  - 零点侧：Z_T(y) := Σ_{γ>0} k̂(γ/T) y^{iγ}，用各世界自己的零点。
3. 第 1 步，均方形式。[推导：Guinand–Weil 显式公式，取 g(u) = T k(T(u − log y))] P_T(y) = 2 Re Z_T(y) + R_T(y)。R_T 由三部分组成：Euler–Maclaurin 误差、Γ 因子项（≍ π/log y）、y^{−1/2} k̂(i/2T)；BN 世界另有 Re s = 0 上奇点的项，带因子 y^{−1/2}。于是 ∫ e^{−2|τ|} |P_T(x e^τ)|² dτ = 2𝓕_k(x,T)(1 + 小)，其中 𝓕_k 是以 k̂ 加权的局部能量。第 1 步在均方形式下是恒等式。
4. 第 2 步（恒等式）。由 Λ = μ*log，−T Σ_n Λ(n) n^{−1/2} k(T log(n/y)) = Σ_m m^{−1/2} log m · M_T(y/m)，其中 M_T(z) := −T Σ_d μ(d) d^{−1/2} k(T log(d/z)) 是 μ 在 z 附近、相对宽 1/T 的伸缩窗口上的光滑和。按 d ≤ D 与 d > D 拆开，P_T = P^I + Σ_b P^{II}_b：P^{II}_b 是 d > D、m ∈ [2^b, 2^{b+1}) 的部分；P^I 是 d ≤ D 的部分减去光滑项，实验里用相减得到。实验取 D = 300（h/D ≥ 5.8）。
5. 第 3 步（目标命题，形式待定）。关于真实 μ，证明 x ∈ {X, 2X}、T ∈ [X/H, X) 上 P^I + Σ_b P^{II}_b 的局部均方 ≤ C T log x。拆解实验先回答各块能不能分开估计。
6. 拆解实验。N = 10⁷；x ∈ {N/2, N}；T ∈ {T_b/2, T_b, 2T_b}；τ ∈ [−1, 1]，步长 0.1/T。世界：真实 R、BN、交替翻转 alt(4)、随机翻转 signs(4)（构造同 energy_spec.py）。统计量：
  - 恒等式精度：ε := ‖P_T − 2 Re Z_T‖/‖2 Re Z_T‖，在 e^{−2|τ|} 加权的 L² 中计算。
  - 集中度：以对齐点为原点，u := τ + log(2x/N)。把能量超额 ∫_bin e^{−2|τ|}(|P^W|² − |P^R|²) dτ 分到 |u| < 10/T、10/T ≤ |u| < 0.3、|u| ≥ 0.3 三档，报各档占比。
  - 同号程度：Φ := max_I |∫_I P^W du|² / (|I| ∫_I |P^W|² du)，I 取遍超额最大那一档内长 4/T 的 u 窗口。
  - 第 2 步分块（只做 R）：Hann 窗 W(τ) = cos²(πτ/2) 下 |ω| ≥ 10 频带的能量 𝓔(·)。这样去掉分块带来的光滑趋势；P_T 在 |ω| < 14 没有成分。抵消比 κ_c := (𝓔(P^I) + Σ_b 𝓔(P^{II}_b))/𝓔(P_T)，另报块间相关矩阵。
7. 预测：
  - (a) ε ≤ 0.02（R），ε ≤ 0.05（BN 与翻转版）。
  - (b) BN：|u| < 10/T 档占超额 ≥ 70%。alt(4)：|u| < 10/T 档 ≤ 20%，10/T ≤ |u| < 0.3 档 ≥ 60%。依据：交替窗口长 ℓ = 4√t，相干点在 u ≈ π/ℓ，t ∈ [14, T_b] 给出 u ∈ [0.02, 0.21]。signs(4) 只报告。
  - (c) Φ_BN ≥ 0.3，Φ_alt ≤ 0.1。
  - (d) κ_c ≥ 5：各伸缩块单独的均方远大于总和，块间大量抵消。[启发] 依据：块 b 在零点 ρ 处的谱线幅度约为 L_b(ρ)/ζ′(ρ)，L_b(s) = Σ_{m∈[2^b,2^{b+1})} log m · m^{−s}，各块合起来恰为 −1；单块的幅度是 O(1) 或更大。
8. 判读：
  - (a) 不成立先查程序。
  - (b)(c) 成立，说明翻转版的能量超额由分散、正负交替的偏差承载，第 3 步必须是均方命题。
  - (d) 成立，说明第 3 步不能逐块估计，要控制不同伸缩尺度之间的相关，是双线性的；若 κ_c ≈ 1，则可以逐块估计。
- 补登记（2026-12-14，在 N = 10⁶ 的程序试跑之后、N = 10⁷ 正式运行之前）。试跑显示登记的两个统计量设计有问题：
  - Φ 的窗口长 4/T 短于载频周期 2π/T，对所有世界（包括真实世界）都接近 1，分不出同号与交替。
  - 超额占比的分母很小：BN 在对齐点以外去掉了真实零点的那部分能量，远处的超额为负，占比因此超过 100%。
  这两个统计量在 10⁷ 上照登记报告，另加三个事后统计量：
  - r_bin：各档内世界 W 与真实世界的加权能量之比。
  - peak：max_τ |P^W| 与真实世界加权均方根之比。
  - n_lobes：正超额密度 e^{−2|τ|} max(|P^W|² − |P^R|², 0) 的参与数，以瓣宽 π/T 为单位。
  预测（N = 10⁷，全部 x、T）：
  - (e) BN 的 r(|u| < 10/T) ≥ 10；alt(4) 的 r(|u| < 10/T) ≤ 3，r(10/T ≤ |u| < 0.3) ≥ 3。
  - (f) n_lobes：BN ≤ 10，alt(4) ≥ 30。
  - (g) peak(BN)/peak(alt(4)) ≥ 3。
  试跑里的 ε、κ_c 不作为预测的依据（预测 (a)、(d) 在试跑前已登记）。
- 补登记二（2026-12-14，看过 N = 10⁷ 的登记结果之后、光滑分块运行之前）。登记的硬分块（m ∈ [2^b, 2^{b+1})）把单个 d 的 m 窗口切成两半。d 稍大于 D 时，m 窗口长约 2y/(dT) ≈ 10–20，窗口和是光滑的大量，每个 d 约为 y^{1/2} log(y/d)/d。切开后在相邻两块里各产生一个大的边界项，两者相消，κ_c 可能主要是这个假象。改用光滑单位分解 φ_b(m) = cos²(π(log₂ m − b)/2)（|log₂ m − b| < 1，Σ_b φ_b ≡ 1）重做，其余不变。
  预测（N = 10⁷，全部 x、T）：
  - (h) 光滑分块的抵消比 κ_c^φ ∈ [1.5, 10]。依据：块 b 在零点处的谱线幅度约为 L^φ_b(ρ)/ζ′(ρ)，L^φ_b(s) = Σ_m φ_b(m) log m · m^{−s}；光滑权重下 2^b ≫ γ 的块很小，小块受 1/|ζ′(ρ)| 放大。
  - (i) 最大的光滑块的能量 ≤ 总能量的 3 倍。
  - (j) 2^b ≥ 4T 的光滑块能量合计 ≤ 各块能量总和的 10%。
  - 判读：κ_c^φ 接近 1，则第 3 步可以逐块估计，每块的均方等价于 Σ_γ k̂(γ/T)² |L^φ_b(ρ)|² / |ζ′(ρ)|²，要用到 ζ′(ρ) 的负矩；κ_c^φ ≫ 1，则真实的抵消发生在伸缩尺度之间，第 3 步必须是双线性的。
- 结果 [数值]。
  - 文件：程序 screen/inverse_decomp.py；输出 screen/inverse_decomp_1e7_log.txt（含光滑分块）、inverse_decomp_1e7.json、inverse_decomp_1e7.npz；硬分块那次运行另存为 inverse_decomp_1e7_log_sharp.txt，两次运行除光滑分块一节外完全相同；10⁶ 的试跑在 inverse_decomp_1e6_log.txt。
  - (a) 成立。ε：R ≤ 2·10⁻⁴；BN 0.027–0.043，alt(4) 0.024–0.036，signs(4) 0.024–0.039，差额来自 Re s = 0 上的奇点。第 1 步在均方形式下是恒等式，数值上也对上。
  - (b) 按登记的写法成立：BN 的中心档 1.09–2.26；alt(4) 的中心档 −0.003–0.011，中档 1.08–1.81。但这个占比的分母很小，见补登记一。
  - (c) 不成立：Φ_alt = 0.976–0.996。原因在设计：窗口 4/T 短于载频周期 2π/T，真实世界在同一区域也有 0.60–0.97。
  - (d) 成立：硬分块 κ_c = 23.8–181。最大的块在 m ≈ 6T–20T（b = 13、14），是硬切口的假象，见光滑分块。
  - 事后统计量（补登记一）：
    - r_bin：BN 的 r(|u| < 10/T) = 94–162，alt(4) 的 r(|u| < 10/T) = 0.82–1.89。alt(4) 的 r(中档) 在 T ≤ T_b 时为 3.6–7.7，T = 2T_b 时为 2.2、2.5，(e) 在 T = 2T_b 处不成立。
    - n_lobes：BN 为 1.0–5.7（x = N/2）、1.4–13.7（x = N）；alt(4) 为 10–116。(f) 在三处不成立：alt 的 T = T_b/2；alt 的 x = N/2、T = T_b；BN 的 x = N、T = 2T_b。不过每个 (x, T) 上 alt/BN 都是 8.5–10.9 倍。
    - peak：BN 18–37，alt(4) 8–14，真实世界 3.6–4.3；BN/alt 为 2.2–2.6，(g)（≥ 3）不成立。
    - alt(4) 超额所在的 |u| 加权平均为 0.045–0.060，落在登记依据给的 [0.02, 0.21] 内。
  - 光滑分块（补登记二）：
    - κ_c^φ = 4.96、5.88、7.43（x = N/2；T = T_b/2、T_b、2T_b），5.25、6.19、7.68（x = N），(h) 成立。
    - 最大块为总能量的 1.04–1.44 倍，(i) 成立。
    - 2^b ≥ 4T 的块合计占 0.1%–3.1%，(j) 成立。
    - 块能量随 b 上升，到 2^b ≈ T/6 时每块约等于总能量；2^b > T 之后陡降。
    - [事后] κ_c^φ/log²T = 0.111–0.122，六个点几乎不变；T 只跨 4 倍，分不清 log² 和其他慢增长。
  - P^I（d ≤ 300）在 |ω| ≥ 10 频带的能量 ≤ 总能量的 0.1%，它只有光滑趋势。
- 判读。
  - 第二点（均方形式）得到支持。
    - 翻转版的能量超额分布在约为 BN 10 倍的瓣数上，位置在 |u| ≈ 0.05。对齐点所在的中心档，翻转版的能量与真实世界相同（r ≈ 1），BN 约为 100 倍。
    - 但翻转版单个瓣仍是真实均方根的 8–14 倍：它是多个大的、正负交替的偏差，不是许多小偏差。
    - 只看对齐点附近一个窗口的一次量会漏掉它，均方量不会。
  - 第 2 步的谱线结构。[推导]
    - 块 b 的 Dirichlet 级数是 L^φ_b(s) μ_{>D}(s)，其中 μ_{>D}(s) := 1/ζ(s) − Σ_{d≤D} μ(d) d^{−s} 在 ρ 处的留数为 1/ζ′(ρ)。所以块 b 在零点 γ 处的谱线幅度是 −L^φ_b(ρ)/ζ′(ρ)，各块相加为 1。
    - d ≤ D 的部分是整函数乘以 −ζ′，没有谱线，与 P^I 的频带能量 ≈ 0 相符。
    - 因此逐块的均方是以 |L^φ_b(ρ)/ζ′(ρ)|² 加权的局部能量。
    - [文献，未核对原文] Gonek（Mathematika 1989）在黎曼定理和零点单重的假设下证明 J_{−1}(T) := Σ_{0<γ≤T} |ζ′(ρ)|^{−2} ≥ (3/(2π³) − ε)T。[启发] 由此各块均方之和应比总和大约 log²T 倍，与 κ_c^φ ≈ 0.12 log²T 一致。
  - 对第 3 步的含义。
    - 逐块估计不可行：要用 ζ′(ρ) 的负矩，而负矩的下界使各块之和大 log² 倍。
    - 整体的均方就是 NA′ 本身。所以第 3 步写成关于真实 μ 的命题以后，有用的只能是不经过零点的 μ 的算术性质（积性：Ramaré 恒等式、Halász 型估计），而且要在均方中达到平方根精度。已知的这类方法（Matomäki–Radziwiłł）只省 log 的幂。
    - 难点所在的范围是 m ≲ T 的各个伸缩尺度，即 μ 在 y/m 附近、长 h/m 的窗口上，h/T ≤ h/m ≤ h。

### 反向定理收尾；剩下两个候选按三条标准的核对（2026-12-14；用户："反向定理按现写法到此收尾，(a)(b) 都不做……下一个候选的选择条件：额外的算术信息须在 RH 可控的零点表示内进入，不引入 1/ζ 或 1/ζ′(ρ)，并作用于二次局部能量。按此从剩下两个候选（针形定理的高度下降、√x 处的 Hooley 换元）中选一个"）
1. 反向定理收尾（用户的结论，照录）：第 3 步化为 μ 在长 h/m 的窗口上均方的平方根精度；各块谱幅 −L_b(ρ)/ζ′(ρ) 依赖 1/ζ′(ρ)，黎曼定理不能控制；逐块估计损失 ≍ log²T，整体估计即 NA′。核对谱线图、Ramaré 双线性形式两项都不做。
2. 三条标准：(C1) 额外的算术信息在黎曼定理可控的零点表示（显式公式；GRH 下的 L 函数零点）内进入；(C2) 不引入 1/ζ 或 1/ζ′(ρ)；(C3) 作用于二次局部能量 𝓕(x,T)，x 固定。
3. 针形定理的高度下降：不满足 (C2)，而且给不出上界。
  - needle_theorem.md 里已证的部分（引理 1、2，命题 1）不用 1/ζ。把针多项式 F 的零点集 A 换成 R ∪ Q 的引理 P_N 要控制零点位移 δρ = −E(ρ)/P′(ρ)，即 1/|ζ′(ρ)|（Gonek 的负离散矩）。改用条带上的辐角原理或 Jensen 公式，会落到 1/|ζ| 在离临界线 ≍ 1/log K 处的均值（同文 §5）。三种写法都引入 1/ζ 或 1/ζ′(ρ)。
  - 针多项式自己的正则点在共振处有 E_R ≍ log K · n₀（命题 1），即它本身违反 NA_loc。这条路是反例构造（环面猜想为假），不能给出 ζ 局部能量的上界。
4. √x 处的 Hooley 换元：两种写法各违反一条。
  - 换 Λ = μ*log 的互补因子：引入 μ，违反 (C2)。
  - 换模（BDH 型，q > √x 换成互补模 j < √x，用 GRH 控制模 j 的 L 函数零点）：满足 (C1)(C2)，但只作用在 q ≥ 2 的弧上。局部能量 𝓕(x,T) 只在 q = 1 的弧上，只含 ζ 自己的零点；GRH 的信息只能经过平均恒等式（弧上的 Parseval、Montgomery–Hooley 方差）到达 ζ 的零点统计，只给平均或下界（GGOS：[1, 3/2] 上 F(α) ≥ 3/2 − α），x 固定时到不了。这一入口 2026-12-09 已关（NOTES.md "Entrance 1"）。违反 (C3) 的"x 固定"这一要求。
5. [判断] 满足 (C1)–(C3) 的已知工具只有 Montgomery–Vaughan 均值定理（整数间距）和筛法上界，最远到 α = 1 + O(log log T/log T)（r_prime.md 第 54 条：筛法只补回一个 log）。其余已知的算术输入：
  - 筛法是单边的：上界（Brun–Titchmarsh 型）管不住亏损，下界受奇偶性限制。BN 的反常正是一个亏损窗口（素数少 43%），翻转版是正负交替的大瓣，单边信息两者都排除不了。
  - 带第二类信息的筛（Vaughan、Heath-Brown 恒等式）引入 μ，违反 (C2)；Harman 筛的信息不在零点表示里，违反 (C1)，精度也远低于黎曼定理。
  - GRH 只到 q ≥ 2 的弧，见第 4 点。
  所以在三条标准下，剩下两个候选都不合格，也没有已知的第三种算术输入能把 α = 1 的前沿推过去。要求的"不等式、推出 NA′、上筛子"这次给不出；没有为了交差而勉强选一个。
6. 弱版 BN：记录里没有定义。若以后需要，提议的定义是 BN_θ：最低 M 个零点里每个以概率 θ 挪到格点（固定种子），θ = 1/2；其局部能量的超额约为 BN 的 θ²，θ² ≍ 1/log T 时恰在 NA′ 的门槛上。未运行。
- 补充（2026-12-14；用户："工具呢？不能造了？"）：整数结构进入零点世界的通道。BN 与真实世界的差别归结为"欧拉积等于以 1 为系数的整数 Dirichlet 级数"，即 ζ = Σ n^{−s}。[判断] 已知它进入零点统计的通道有四条：
  - (a) 显式公式（零点 ↔ Λ）。满足三条标准。但在 α ≥ 2 处，它要的正是素数对关联误差在 k 方向的抵消（r_prime.md 第 54 条），也就是原题的核心；已知的筛法、Brun–Titchmarsh 只到 α = 1 附近，而且是单边的。
  - (b) 函数方程与近似函数方程（ζ ≈ Σ_{m≤T} m^{−s} − T^{1−s}/(1−s)，误差 O(T^{−1/2})，这是有限的整数对象）。要把这个多项式的零点搬到 ζ 的零点上，位移是 O(T^{−1/2})/|ζ′(ρ)|，要控制 ζ′(ρ) 的小值。这正是针形定理的引理 P_N，违反 (C2)。
  - (c) Möbius（Λ = μ*log，Ramaré 恒等式）：引入 1/ζ，谱幅带 1/ζ′(ρ)，违反 (C2)（反向定理的结论）。
  - (d) GRH 与 L 函数：只在 q ≥ 2 的弧上，经平均恒等式才到 ζ 的零点，违反 (C3) 的"x 固定"。
  - 另：Chebyshev 恒等式 Λ*1 = log 不含 μ。它在窗口上给出精确的伸缩恒等式 Σ_{m≥1} m^{−1/2} P_T(y/m) = （光滑项），零点一侧的权是 ζ 在零点处的部分和 Σ_{m≤M} m^{−ρ}。但它只是 ζ(ρ) = 0 的改写，平方后回到同一个能量；要得到不等式，还需要对伸缩场之间相关性的独立估计。
  结论：三条标准下只剩通道 (a)，工具的目标就是 α ≥ 2 处素数对关联的 k 向抵消本身，目前没有新的抓手。要继续造工具，要么在 (a) 里发明新东西，要么放宽 (C2)，接受零点搬运所需的小值控制（通道 (b)），把它作为一条明确的待证引理。

### 通道 (a)：Chebyshev–Voronoi 伸缩系统的登记（2026-12-14，登记先于运行；用户："守标准，走 (a)"，"想办法优化计算精度，并且引入额外的量"；代码 screen/dilation_system.py）
1. 文献（检索 2026-12-14，未逐篇读原文）：α > 1 处 F(α) 的点态上界仍然没有。已知的是平均界（Carneiro–Milinovich–Ramos，Math. Comp. 2025，arXiv 2310.01913：长区间上 F 的平均在 [0.9303, 1.3208] 内，黎曼定理下），以及 GGOS 的下界（GRH 下 [1, 3/2] 上 F ≥ 3/2 − α）。黎曼定理下短区间方差的最好界仍是 Selberg 的 log²（Cully-Hugill–Dudek，arXiv 2206.00433，带显式常数）。arXiv 2502.20569 对和 γ₁ + γ₂ 的 G_μ(α) 给出在 α ≥ 1 上一致的上界，在部分范围弱于平凡界。
2. (a) 通道的精确目标。[推导] 把 𝓟(x,T) = ∫ e^{−2|τ|} |P_T(x e^τ)|² dτ 按 Σ_{n,n′} 展开，得到 D + A + H + R：
  - D 是对角项（Λ² 项），约为 (T/2π) log x 的常数倍；
  - A 是奇异级数的平均，显式，约为 −T log h 量级（Montgomery–Soundararajan 型，LEDGER 1.8 的引理）；
  - H = Σ_{k≠0} K_T(k) E_w(x;k) 是以核加权的 Hardy–Littlewood 误差和；
  - R 是单个素数误差的交叉项，黎曼定理下很小。
  所以在黎曼定理下 NA′ ⟺ H ≪ T log x，而黎曼定理（Selberg）给的是 H ≪ T log²x，差一个 log。
3. 引入的新量。[恒等式，已证] 由 Λ*1 = log 与 1*1 = τ，(Λ − 1)*1 = log − τ，所以对一切 y 精确地有
  Σ_{m≥1} m^{−1/2} P_T(y/m) = Q_T(y) := T Σ_N (τ(N) − log N) N^{−1/2} k(T log(N/y))。
  即各伸缩点 y/m 上素数场的加权和等于除数函数的窗口偏差场。这里没有 μ，也没有 1/ζ。
  - [推导] 零点一侧：每条谱线的系数是 Σ_m m^{−1/2−iγ}，即 ζ(½ + iγ) 的部分和。按近似函数方程，伸缩范围 m ≤ h = y/T 超过 γ/2π 时对偶和为空，系数 ≈ 0。
  - [推导，依据 Voronoi 公式] Q_T 的涨落来自 n ≲ T²/(4π²y) 的 Voronoi 项，T < 2π√y 时被窗口压掉。所以 α 略大于 2 时 Q_T ≈ 0：在 √x 处翻转，且不含 μ。
  - BN 类世界违反 Λ*1 = log（在 x₀ 以上），它们的伸缩和等于 Q_T 加上缺陷场 Δ_W；真实世界里 Δ ≡ 0。
  - 平方后：Σ_{m,m′} (mm′)^{−1/2} C_x(m,m′) = ‖Q_T‖²，C_x(m,m′) 为伸缩场之间的相关。C 拆成零点对角部分 L(m,m′) = 2·(3/4)·Σ_γ k̂(γ/T)² cos(γ log(m′/m))（显式，黎曼定理下由 Landau–Gonek 在小有理数比处给出）与非对角部分 U(m,m′)。目标 U(1,1) = 𝓔(x) − N_k 由 Ξ = ‖Q‖² − Σ(mm′)^{−1/2}L 与其他 U 决定。
4. 实验。
  - 范围：N = 10⁷，x = N/2；T ∈ {T_b, 4T_b, 10T_b, 20T_b}（α = 2.13、1.78、1.61、1.50；2π√x = 14050 在 4T_b 与 10T_b 之间）。
  - 世界：R、BN、alt(4)，以及弱版 BN_{1/2}（最低 M 个零点各以概率 1/2 挪到格点，种子 11，c = 1/8）。
  - 精度：
    - 能量取 Hann 窗、|ω| ≥ 10 的频带能量，去掉光滑趋势；
    - 伸缩取 m ≤ h，h 之后的尾巴记为闭合误差；
    - Q_T 用除数函数直接算，与伸缩和独立比较；
    - 前缀和与直接求和抽查；
    - 零点一侧与素数一侧的相关矩阵互相核对。
5. 预测：
  - (i) 闭合：真实世界中 Σ_{m≤h} m^{−1/2} P(y/m) − Q 的频带能量 ≤ 𝓔(x) 的 5%（α ≥ 2），≤ 20%（α < 2）。
  - (ii) 翻转：‖Q‖²/𝓔(x) ≤ 0.02（T_b），≤ 0.1（4T_b），≥ 0.1（20T_b），并随 T 单调增大。
  - (iii) 真实世界的相关：r = m′/m 为素数幂时 C(m,m′) 以 L(m,m′) 为主（|U| ≤ 0.3|L|）；其余比值下 |C| ≤ 0.2√(𝓔(x/m)𝓔(x/m′))；m ≠ m′ 时 |U(m,m′)| ≤ 0.2√(𝓔(x/m)𝓔(x/m′))。
  - (iv) 缺陷：BN、alt(4) 的伸缩和减 Q 的频带能量 ≥ 该世界 𝓔(x) 的 50%；BN_{1/2} 为 ≥ 30%。
  - (v) BN_{1/2} 的能量超额是 BN 的 0.25 倍，允许 ±50%。
6. 判读：
  - (i)(ii) 成立，说明这是一条精确、不含 μ、无条件的额外关系，并且在 α > 2 时迫使伸缩和 ≈ 0。
  - (iii) 成立，说明相关由显式的 Landau 项主导，扭曲非对角项很小；这时工具的形式是"𝓔(x) − N_k ≤ |Ξ| + Σ |U|"，缺的是扭曲非对角项随比值衰减的引理。
  - (iii) 不成立，则这组关系没有用。
- 补登记（N = 10⁶ 的程序试跑之后、N = 10⁷ 正式运行之前）。试跑显示：截断到 m ≤ xe/T 的伸缩和与 Q 的差，在 α < 2 时大于 𝓔(x)。原因是 z = y/m < T 那一段尾巴，它是物理量，不是精度误差。所以另加精度检查：在每个 T 的三个格点上对全部 m ≤ y e^{1/T} 求和，直接核对恒等式。预测 (vi)：全和与 Q 的差 ≤ 10⁻⁶·max(|Q|, 1)。试跑里的其他数值不作为预测依据；(i)–(v) 照原登记。
- 补登记二（N = 10⁷ 主运行进行中，BN 类世界的结果未出）：
  - 试跑里筛子 BN 的缺陷只有随机水平。[推导] 筛子 BN 的补丁 x₀ 只有几万，它在全部 n ≥ x₀ 上改了权重，所以伸缩点 y/m 上的场也被改了，对齐沿各伸缩点传下去。缺陷场是格点谱线乘上 ζ(½ + is_j) 的部分和，相位被打散，只剩随机水平。
  - 定理参数版 V2（x₀ = 0.45N，挪动 T_a = N^{1/4} 以上的 M′ = ⌊√x₀/4⌋ 个零点）的伸缩点 y/m（m ≥ 2）基本都在 x₀ 以下、未被修改，缺陷应约等于整个修正场 C = P^{V2} − P^R。
  - 预测 (vii)：V2 在 x = N/2、T = T_b′（其最高挪动零点）处，缺陷的频带能量 ≥ 其能量超额 𝓔^{V2}(x) − 𝓔^R(x) 的 50%。程序 screen/dilation_v2.py（由 dilation_system.py 改世界与 T 得到）。
- 结果 [数值]。
  - 文件：screen/dilation_system.py、dilation_v2.py；输出 screen/dilation_system_1e7_log.txt、dilation_system_1e+07.json、dilation_v2_1e7_log.txt、dilation_v2_1e+07.json。N = 10⁷，x = N/2；分析脚本输出见本条。
  - 精度：
    - 分块前缀和与直接求和一致到 6·10⁻⁸。
    - 零点一侧与素数一侧的相关矩阵一致到 5·10⁻⁶–7·10⁻⁵（相对）。
    - (vi) 成立：全 m 求和与 Q 的差 ≤ 4·10⁻⁴，而 |Q| = 1400–4100，相对 ≤ 1.1·10⁻⁷。
  - (i) 闭合，多处不成立。截断到 m ≤ xe/T 的伸缩和与 Q 之差的频带能量 / 𝓔(x)，在 α = 2.12、1.78、1.61、1.50 处为 0.105、0.113、1.32、2.65。原因：z = y/m < T 那一段尾巴是恒等式的真实组成部分；精度由 (vi) 保证。
  - (ii) 翻转。‖Q‖²/𝓔(x) = 0.0203、0.0816、0.532、1.306，单调上升。T_b 处登记的是 ≤ 0.02，实测略超；4T_b 与 20T_b 处成立。翻转发生在 T ≈ 2π√x = 14050 附近，与 Voronoi 的预期一致。
  - (iii) 真实世界的伸缩相关，部分不成立。
    - 对角：L(m,m)/𝓔(x/m) = 0.94–1.03，伸缩点上的能量都在随机水平。
    - 素数幂比值下 C ≈ L（例如 T_b 处，比值 2：C −0.082、L −0.090；比值 3：−0.089、−0.117；比值 5：−0.100、−0.134；比值 7：−0.145、−0.137；以 √(𝓔𝓔′) 归一）。但最坏的 |U|/|L| = 1.01、0.59、0.46、0.43（都出现在 m = 1、m′ = 8 或 16），超过登记的 0.3。
    - 非素数幂比值：|C|/√ 的最大值 0.090、0.031、0.022、0.014，中位数 ≤ 0.015，成立。
    - m ≠ m′ 的扭曲非对角项：|U|/√(𝓔𝓔′) ≤ 0.090、0.031、0.022、0.014，成立，且随 T 增大而变小。
  - (iv) 缺陷，不成立。T_b 处（S − Q）的频带能量 / 𝓔_W：BN 0.159、alt(4) 0.134、BN_{1/2} 0.200。扣掉真实世界的尾巴后，占各自能量超额的 0.186、0.148、0.373。更大的 T 处尾巴占主导，这个量没有意义。
  - (v) 成立。BN_{1/2} 的超额 2002，是 BN 超额 7098 的 0.28 倍。
  - (vii) 成立。定理参数版 V2（x₀ = 0.45N）的缺陷扣掉真实尾巴后，是其超额的 1.22 倍（T = 864）和 1.21 倍（T = 1729）。
  - 另：筛子 BN 在伸缩点 x/m（m = 2..4）上的能量是真实世界的 0.71–0.78 倍（T_b），alt(4) 0.72–0.83，BN_{1/2} 0.87–0.92。
- 判读：
  - 新量本身成立。Chebyshev–Voronoi 恒等式精确（10⁻⁷）、不含 μ、无条件；除数场在 T ≈ 2π√x 处翻转，即 √x 处的换元有了不含 μ 的形式。真实世界里，伸缩相关由显式的 Landau 项主导，扭曲部分小且随 T 变小。
  - 但它排除不了低补丁的 BN。筛子 BN 的补丁 x₀ 只有几万，它在 [x₀, ∞) 上处处改了权重，对齐被传到各伸缩点（那里的能量反而降到 0.7 倍左右，伸缩和却仍能凑出对齐场），所以恒等式只被破坏到随机水平。高补丁的 V2 会被它强烈排除（缺陷 1.2 倍于超额）。
  - [判断] 近似成立的伸缩恒等式容得下 BN；只有逐条谱线精确抵消（Σ_{m≤h} m^{−1/2−iγ} ≈ 0，即 γ 是 ζ 的零点）才区分得开，而这等于知道零点本身。所以这组新量给不出工具。
  - 唯一的实际收获：伸缩恒等式迫使障碍世界在远低于 N/2 的地方就修改 Λ。低补丁 BN 在 [x₀, N/2] 上的正性只靠真实零点和 Σ_j n^{iγ_j} 的随机性，用平凡界证不出（4M/√n 在 n ≈ 3·10⁴ 处约为 23）。也就是说，在"正性可由黎曼定理级信息证明"的障碍类里，这个关系确实有排除力；但工具要排除的是所有存在的世界。
- [事后，数值] 四个障碍世界的能量超额与缺陷（扣掉真实尾巴）之比：BN 7098/1322 = 5.4，alt(4) 7058/1047 = 6.7，BN_{1/2} 2002/747 = 2.7，V2 3796/4649 = 0.82（T = T_b 或 T_b′）。即都满足"超额 ≤ 7 × 缺陷"。由此得到一个工具候选（稳定性不等式）：对一切满足黎曼定理、正性与零点个数的世界 W，𝓔_W(x) − N_k ≤ A·‖Δ_W‖²_x + C·N_k。对 ζ 有 Δ ≡ 0，就得到 NA′。[推导] 低补丁 BN 的缺陷谱线幅度约为 |ζ(½ + is_j)| ≈ |ζ′(ρ_j)|·|ν_j|，所以证明稳定性要控制 ζ 在离零点 ≤ δ/2 的格点处的小值，属于 (C2) 排除的那一类。

### 注册：塔区叠加 TS（2026-12-14，先于运行；脚本 tower_stack.py；用户问"塔的顶部会不会不是尖的""把塔的起始点和终点之间的区域全部单独放在一起能看出什么""得完整高精度的才可能有东西"）
- 数据：BS2R 的五个世界（真实、G101–G104），Y‴ = [log 2·10¹⁰, log 10¹¹]、Y⁗ = [log 10¹¹, log 10¹²]，79 个完整带（h ≤ 4.76·10⁵，零点 ≤ 10⁶）的解调包络
  bs2/data/bs2r_env_*.npz（网格 Δ = 2.5·10⁻⁵）。Z_m(y) = 2 Re C_m(y)，C_m(y) = env_m(y) e^{iū_m(y − YC)}；网格外用 Kaiser 窗 sinc（半宽 32 点，β = 8，同 bs2r_datacheck.py）。
  s_m 用记录的细网格标准差（bs2r_Y3.npz 的 s3、bs2r_Y4.npz 的 s4）。两个区间分开找塔，统计时合并（各自用本区间的 s_m）。
- 塔，两个尺度：
  - A：D_A := Σ_{m=0}^{11} Z_m（h < 1104.85，用到的零点 ≤ 2209.71）；测试带 H_A := {17, …, 78}（下沿 ≥ 2209.71，62 带）。
  - B：D_B := Σ_{m=13}^{28} Z_m（h ∈ [1562.5, 6250)，零点 ≤ 12500）；测试带 H_B := {37, …, 78}（下沿 ≥ 12500，42 带）。
  - 一座塔：D 的一个零水平游程 (y_s, y_e)（D 的相邻两个零点，即塔的起点和终点）里 |D| 的最大点 y_p，要求 |D(y_p)| ≥ 2σ_D（σ_D：该世界该区间 D 的标准差）。
    游程离区间端点不到 6·10⁻³（A）、10⁻³（B）的不要。sgn_p := sign D(y_p)，K := 塔数。y_p、y_s、y_e 用插值定位到 10⁻⁸ 以内。
  - 按 s_m 估计（不看塔）：A 每世界约 50 座、游程平均长 4.7–5.2·10⁻³；B 约 500 座、游程平均长 4.75·10⁻⁴。
- [推导] 零假设下的精确结论。设零点纵坐标在 ℚ 上线性无关（LI），相位 γ_j y 在长区间上等分布。塔和符号只由 ≤ 2209.71（B：≤ 12500）的零点的相位决定。
  H 里每个对至少含一个更高的零点。把所有更高零点的相位加 π，塔不变；含一个高零点的对变号；两个都高的对与塔独立，均值为 0。
  所以对 m ∈ H，E[sgn_p Z_m(y_p + τ)] = 0 对每个 τ 精确成立，与怎样选塔无关。GUE 世界的零点也满足 LI（概率 1）。
  真实世界若出现非零的参与，只能来自零点之间的算术关系。功率（TS4）和塔身（TS5、TS6）没有这样的精确零值，对照用 GUE 世界。
- 统计量：
  (TS1) 峰处同号参与：P_m := Σ_p sgn_p Z_m(y_p)/(s_m √K)，P̄ := |H|^{−1/2} Σ_{m∈H} P_m，X² := Σ_{m∈H} P_m²。零假设下 P̄ ≈ N(0, 1)，X² ≈ χ²_{|H|}。
  (TS2) 峰处相位成簇（允许每带有固定相位差）：R_m := |Σ_p sgn_p C_m(y_p)|² / Σ_p |C_m(y_p)|²，R := Σ_{m∈H} R_m ≈ Gamma(|H|, 1)。
  (TS3) 从起点到终点的滞后扫描：z_p(τ) := Σ_{m∈H} Z_m(y_p + τ)/s_m，τ 取 [−τ_max, τ_max] 上 401 个等距点，τ_max = 4·10⁻³（A）、4·10⁻⁴（B）。
        T3 := max_τ |Σ_p sgn_p z_p(τ)| / √(K|H|)。零分布：把 sgn_p 换成独立的 ±1，1000 次（塔之间相距超过高带的相关长度，近似独立）。
  (TS4) 塔区内的功率：Q_m := 塔区 ∪_p [y_s, y_e] 上 |env_m|² 的平均 ÷ 本区间上的平均；H 按 8 带一组（A：17–24, …, 73–78，共 8 组；B：37–44, …, 61–68, 69–78，共 5 组），组内平均为 Q_g。
  (TS5) 塔身（检测带自身）：符号归一的平均剖面 sgn_p D(y_p + τ)/|D(y_p)|（τ 网格同 TS3）；峰顶曲率比 κ_p := −D″(y_p)/D(y_p) ÷ (λ₂/λ₀)
        （λ₀ = Σ s_m²，λ₂ = Σ s_m²(ū_m² + W_m²/12)，W_m 为带宽）；不对称 a_p := ((y_e − y_p) − (y_p − y_s))/(y_e − y_s)；塔长 ℓ_p := y_e − y_s；90% 高度处的截面宽 w_p。
  (TS6) 全分辨率的塔顶（只做 A）：在 [y_p − ℓ_p/8, y_p + ℓ_p/8] 上以步长 2·10⁻⁷ 重建全部 79 带的 Z，取 sgn_p Z 的最大点 y*_p。
        记增高 g_p := (sgn_p Z(y*_p) − |D_A(y_p)|)/σ_R（σ_R：带 12–78 的总标准差），偏移 o_p := (y*_p − y_p)/ℓ_p，曲率比 c_p := Z″(y*_p)/D_A″(y_p)。
- 校验（先过，再看统计量）：(V1) 包络网格上重建的各带标准差与 bs2r_datacheck_out.txt 同法所得一致；(V2) bs2r_phasor.npz 的 40 个位置上，插值的 C_m 与精确值的
  最大相对差 ≤ 10⁻⁴（真实、G101）；(V3) 第二期 P1 在 Y‴ 的 20 个事件位置（bs2r_Y3.npz 的 ev_y）上，用 79 带重算 Z，与记录的 ev_Z 之差 ≤ 10⁻⁴（五个世界）。
- 预测：
  (T1) 20 格（5 个世界 × 2 区间 × 2 个尺度）都有 |P̄| ≤ 2.5；真实世界两区间合并的 P̄ 落在四个 GUE 世界合并值的 [min − 1, max + 1] 内（两个尺度）。
  (T2) 20 格里 X² 和 R 都落在 χ²_{|H|}、Gamma(|H|, 1) 的 [0.5%, 99.5%] 分位之间，40 个数里最多一个出界。
  (T3) 真实世界两个尺度（两区间合并）的 T3 都低于自己的 ±1 零分布的 99% 分位。
  (T4) 两区间合并，真实世界每组的 Q_g 落在四个 GUE 世界的 [min − 2SE, max + 2SE] 内（SE：真实世界对塔做 1000 次自助法），13 组里最多一组出界。
  (T5) 真实对四个 GUE 世界合并：平均剖面在 401 个 τ 上的最大差 ≤ 3.5 个合并标准误；κ、a、ℓ、w 的均值差都 ≤ 3 个标准误（两个尺度）。
  (T6) 真实对 GUE 合并：g、|o|、log₁₀|c| 的均值差都 ≤ 3 个标准误。[推导] 塔顶在全分辨率下落在高带波纹的一个波峰上：g 的中位数在 [0.5, 3] 内；
       c 的中位数 ≥ 10³（Z″ 由 λ₄ 主导，λ₄ 几乎全在最高的几十个带里）。
- 判读规则：T1–T4 都对 ⟹ 记为"N ∈ [2·10¹⁰, 10¹²]、零点到 10⁶ 的完整 79 带上，把全部塔区放在一起，塔外的带不参与（检测下限：每带平均同号参与
  ε_min := 2.5/√(K|H|) 个 s_m），塔区功率与 GUE 相同"。T5、T6 对 ⟹ 塔身和塔顶与 GUE 相同。只有真实世界出界而 GUE 不出界 ⟹ 记为候选结构，
  不下结论，先在 BS 第一期数据（N ∈ [10⁸, 10¹¹]，零点 ≤ 10⁵）上复检。GUE 世界也出界 ⟹ 先查方法和零假设。
- 补登记（同日，第一次运行之前，未看任何结果）：B 尺度的端点余量从 10⁻³ 改为 1.3·10⁻³。原因：滞后扫描到 ±4·10⁻⁴，插值还要两侧各 32 个网格点（8·10⁻⁴），合计 1.2·10⁻³，
  按原余量离端点最近的塔会越出包络网格。按 s_m 估计，受影响的塔期望不到 0.2 座。另外 V3 跳过离 Y‴ 端点不到 40 个网格点的事件（插值取不到），跳过几个照实报。

### 注册：塔区连接 TC（2026-12-14，先于运行，也先于看 TS 的任何结果；脚本 tower_concat.py；用户澄清"我说的不算叠在一起是连在一起，不过叠在一起看一下也行"）
- 塔：同 TS（A、B 两个尺度，五个世界，Y‴ ∪ Y⁗），每座塔的起点 y_s、终点 y_e、峰 y_p 取 tower_stack.npz 里的值。
- 连接：每个区间内按 y_p 从小到大，把各塔 [y_s, y_e] 上的信号首尾相接（Y‴ 接在 Y⁗ 前面）。
  分析用包络网格上的各带复包络（网格 2.5·10⁻⁵ 对每个带至少 3 倍过采样，带内信息完整），每带先除以本区间上 |env_m|² 平均的平方根；图用 79 带完整的 Z（步长 2·10⁻⁷）。
- [推导] 预期。检测带部分：每段从 0 起、到 0 止，连起来是一串驼峰，这是选塔造成的，不含零点的信息。
  测试带部分：在 LI 下与选塔独立（TS 注册里的翻相位论证），连起来的信号与"同样长度、随机位置的段"连起来的信号同分布。塔的先后顺序（符号、高度、间隔）由检测带的谱决定，真实与 GUE 的谱相同。所以预期看不到东西。
- 量：
  (TC1) 塔区内的谱。测试带 m 的连接包络做 FFT（补零到 2 的幂），把带的频率范围 ū_m + ω，ω ∈ [−W_m/2, W_m/2] 等分 8 段，求周期图的段平均 P_{m,b}。
        零分布：每座塔换成同区间里同长度、起点均匀随机的段（两端各留 32 个网格点），同样连接，100 次。
        z_{m,b} := (P_{m,b} − 零分布均值)/零分布标准差；统计量 Zmax := max|z|，Q := z² 的平均（8|H| 段）。零分布的 Zmax、Q 用 100 次里留一的办法得到。
  (TC2) 塔的序列：每个区间内相邻两塔符号的相关 r_s、高度 |D(y_p)|/σ_D 的相关 r_h，以及平均间隔与平均塔长之比 g/ℓ（间隔 = 下一座的 y_s − 这一座的 y_e）。
  (TC3) 接缝：同一区间内相邻两塔，测试带的相位跳 Δφ_{m,p} := arg C_m(y_s(p+1)) − arg C_m(y_e(p))（C_m 含载波，插值取值）。
        R_m := |Σ_p e^{iΔφ_{m,p}}|²/n_p，R_seam := Σ_{m∈H} R_m；零假设（接缝相位均匀）下 ≈ Gamma(|H|, 1)。
- 预测：
  (TC1) 真实世界两个尺度的 Zmax、Q 都低于各自零分布的 99% 分位。
  (TC2) 真实世界两个尺度的 r_s、r_h、g/ℓ 都落在四个 GUE 世界的 [min − 2SE, max + 2SE] 内（相关的 SE 取 1/√(对数)，g/ℓ 的 SE 取对塔的自助法），6 个数里最多一个出界。
  (TC3) 10 格（5 个世界 × 2 个尺度）的 R_seam 都在 Gamma(|H|, 1) 的 [0.5%, 99.5%] 内，最多一格出界。
- 判读规则：TC1–TC3 都对 ⟹ 记为"把全部塔区首尾连起来，检测带只剩选塔造成的驼峰串，测试带的谱、塔的先后顺序、接缝都与随机段和 GUE 一样"。
  只有真实世界出界 ⟹ 候选结构，先在 BS 第一期数据上复检；GUE 也出界 ⟹ 先查方法。

### 塔区叠加 TS：结果（2026-12-14；输出 tower_stack_out.txt、tower_stack.npz、tower_stack.png、tower_stack_top.png；tower_stack.py sha 3f54b8c3f404b9f0；按注册（含 B 余量的补登记）运行，300 s；图由 tower_stack_fig.py 从 npz 重画，只改了坐标标注）
- 校验全过：(V1) 五个世界、两个区间的带标准差比值与 bs2r_datacheck_out.txt 逐字相同；(V2) 40 个相量位置上最大相对差 2.2·10⁻⁵（真实）、2.1·10⁻⁵（G101）；
  (V3) 第二期 20 个事件上 |Z − ev_Z| ≤ 2.3·10⁻⁵（五个世界）。TS6 里细网格上的 D_A 与峰处插值值之差 ≤ 3.2·10⁻⁹。
- 塔数（两区间合并）：A 真实 74、GUE 74–104；B 真实 1132、GUE 1096–1105。注册里"A 约 50、B 约 500"的估计只数了正塔，漏了因子 2（|D| ≥ 2σ 含负塔）。
- 逐条：
  (T1) 对。20 格 |P̄| 最大 2.475（G101 A Y‴）。两区间合并：真实 A +1.131（GUE −0.096 到 +1.624），B −0.446（GUE −0.369 到 +1.008）。
  (T2) 对。40 个分位数在 0.057–0.964 之间，没有出界。
  (T3) 对。真实 A：T3 = 3.835，在 τ = −2.0·10⁻³，零分布 99% 分位 4.109，p = 0.036；B：3.079，99% 分位 4.227，p = 0.45。GUE 世界 A 的 p 为 0.07–0.69，B 为 0.42–0.94。
  (T4) 对。13 组全在区间内：真实 Q_g 在 A 为 0.990–1.034，在 B 为 0.999–1.011。
  (T5) 对。平均剖面对 GUE 的最大差 1.49 个标准误（A）、1.69（B）。κ：A 2.15 ± 0.08 对 2.19 ± 0.04，B 1.114 ± 0.010 对 1.120 ± 0.005。
       不对称 a：A +0.074 ± 0.045 对 +0.007 ± 0.022（z = +1.37），B −0.0097 ± 0.0066 对 +0.0041 ± 0.0034（z = −1.86）。塔长 ℓ：A 1.48·10⁻²，B 5.70·10⁻⁴。
       90% 截面宽：A 1.35·10⁻³，B 1.35·10⁻⁴；z 都 ≤ 1.3。
  (T6) 对。增高 g 中位数 2.07（真实）、1.98（GUE）；|偏移|/ℓ 中位数 0.021、0.024；曲率比 |c| 中位数 1.42·10⁴、1.52·10⁴；三项均值差的 z ≤ 0.74。
       推导的两条（g 中位数在 [0.5, 3]，c 中位数 ≥ 10³）对。
- 灵敏度：ε_min = 2.5/√(K|H|) = 0.037 s_m（A，K = 74，|H| = 62），0.0115 s_m（B，K = 1132，|H| = 42）。
- 判读（按规则）：T1–T4 对 ⟹ N ∈ [2·10¹⁰, 10¹²]、零点到 10⁶ 的完整 79 带上，把全部塔区叠在一起，塔外的带不参与。若有同号参与，A 塔上每带平均不到 0.037 s_m，B 塔上不到 0.012 s_m。
  塔区内功率与 GUE 相同。T5、T6 对 ⟹ 塔身和塔顶与 GUE 相同。
- 塔顶（用户问"顶部会不会不是尖的"）：塔身由检测带组成，顶是光滑的圆顶。曲率是 λ₂/λ₀ 的 2.1 倍（A）、1.11 倍（B）；90% 截面宽约为塔长的 9%（A）、24%（B）。
  全分辨率下，最高点落在高带波纹的一个波峰上：比塔身峰高约 2σ_R（σ_R ≈ 0.10），离塔身峰约 0.02ℓ，曲率是塔身的约 1.4·10⁴ 倍。
  再放大到 10⁻⁶，这个波峰自己也是圆的（最高频 9.5·10⁵，周期 6.6·10⁻⁶）。例图是真实世界最高的 A 塔（N ≈ 9.45·10¹⁰，ℓ = 1.02·10⁻²）：
  全分辨率最高点在 y_p + 7.1·10⁻⁴，比塔身峰高 0.25。这些量真实与 GUE 分不开。

### 塔区连接 TC：结果（2026-12-14；输出 tower_concat_out.txt、tower_concat.npz、tower_concat.png；tower_concat.py sha 3a8f28bff18c1f2a；按注册运行，87 s）
- 连接长度：A 真实 43916 个网格点（y 上 1.098），GUE 47600–50620；B 真实 25794（0.645），GUE 24952–25271。
- (TC1) 错。A 五个世界都在零分布内（真实 Zmax 2.97，99% 分位 4.91，p = 0.91；Q 0.880，p = 0.99）。B 五个世界全部远超：Zmax 8.3–9.4，99% 分位 4.3–4.8；Q 7.3–8.3，99% 分位 1.2。真实与 GUE 一样。
- (TC2) 对。符号相关 r_s：A 真实 −0.31（GUE −0.32 到 −0.20），B −0.273（GUE −0.312 到 −0.293）。高度相关 r_h：A −0.017（−0.119 到 −0.055），B +0.067（+0.029 到 +0.081）。
  间隔/塔长：A 2.50 ± 0.38（1.99–2.14），B 5.05 ± 0.21（5.16–5.26）。6 个数都在 [min − 2SE, max + 2SE] 内。
- (TC3) 错。10 格里 9 格出界，真实与 GUE 一样。
- 原因（已查明）：相邻两座塔可以占相邻的两个游程，共用一个零点，间隔 g = 0。这样的接缝在 B 占 33–34%（五个世界 358–378 个），在 A 占 8–13%。
  这些接缝上测试带的相位跳精确为 0，Rayleigh 量按 n f² 抬高：B 的预期约 42 × (1 + 1130 × 0.335²) ≈ 5.4·10³，实测 5.0–5.4·10³；A 真实世界预期约 62 × (1 + 72 × 0.125²) ≈ 132，实测 115。
  TC1 是同一个原因。这些接缝在真实连接里是连续的，而随机位置的零分布每个接缝都断开，断口的泄漏把带内功率摊到带外。B 的段短（平均约 23 个网格点）、接缝多，所以出界；A 的段长（约 600 点），看不出。
  注册时漏了一条：零分布要保留相邻塔之间的连续性。
- 核对：前 40 座真实 B 塔，每段内 D_B 不变号，两端 |D_B| ≤ 10⁻¹¹；图用的细网格重建与插值相差 ≤ 3·10⁻¹⁴。图里 B 的连接看上去像一条连续的波，因为三分之一的相邻塔是背靠背、符号相反的。
- 判读：按规则"GUE 也出界 ⟹ 先查方法"，TC1、TC3 不作为关于零点的结论。改法见下一条补登记。TC2 对。

### 补登记：TC′（2026-12-14，在看到 TC 结果之后，属于事后修正；脚本 tower_concat2.py）
- 改动：同一区间里间隔为 0 的相邻塔并成一块（块 = [第一座的 y_s, 最后一座的 y_e]），连接和零分布都以块为单位：零分布把每一块按原长度放到随机位置（两端各留 32 个网格点），100 次。其余同 TC1。
- 接缝只取块与块之间、而且对带 m 已经去相关的：g·W_m ≥ 40π（这时带包络的相关系数 ≤ 2/(gW_m) ≤ 0.016）。每带至少 30 个这样的接缝才算入；R′_seam := 算入各带的 R_m 之和 ≈ Gamma(算入的带数, 1)。
- 预测：(TC1′) 真实世界两个尺度的 Zmax、Q 都低于零分布的 99% 分位；(TC3′) 10 格里至少 9 格的 R′_seam 在 [0.5%, 99.5%] 内。
  GUE 世界的 TC1′ 也应在零分布内，这一条只用来检验改法，不作判读条件。
- 判读：TC1′、TC3′ 都对 ⟹ TC 的出界全是相邻塔造成的，之后按 TC 原来的判读规则写结论。

### TC′：结果（2026-12-14；输出 tower_concat2_out.txt、tower_concat2.npz、tower_concat.png（重画，标注改用 mathtext，内容同 TC）；tower_concat2.py sha ced3748d8c113d83；按补登记运行，84 s）
- 块：真实 A 的 74 座塔并成 65 块，B 的 1132 座并成 754 块；GUE A 68–91 块，B 721–742 块。
- (TC1′) 对。真实 A：Zmax 2.54（零分布 99% 分位 5.00），Q 0.814（1.228）；B：Zmax 3.19（4.19，p = 0.59），Q 1.056（1.203，p = 0.38）。GUE 四个世界也都在零分布内（Zmax 的 p 为 0.19–0.82）。
  A 的 Q 在五个世界都是 0.80–0.86，p ≥ 0.97。A 的塔区占全程约 28%，随机放的块常互相重叠，零分布的方差偏大，这一项偏保守。
- (TC3′) 对。10 格都在区间内：A 的分位数 0.65–0.93（真实 0.667），B 为 0.10–0.48（真实 0.480）。每格用到 25–35 个带；每带的接缝数中位数为 47–72（A）、237–271（B）。
- 判读（按补登记和 TC 的规则）：TC 的出界全是相邻塔造成的。记为：把全部塔区首尾连起来，检测带只剩选塔造成的驼峰串；测试带的谱、塔的先后顺序、接缝都与随机段和 GUE 一样。
  范围是 N ∈ [2·10¹⁰, 10¹²]、零点到 10⁶，属于有限高度的证据。

### 注册：随机波模型 RW（2026-12-14，先于运行；脚本 tower_wave.py；用户看连接图 tower_concat.png 问"会有说法吗"）
- 说法（[推导]）：D_B（带 13–28，u ∈ [3125, 12500]，两个八度）近似窄带的高斯随机波。零点之间的平均间隔是 π/ū_rms = 4.75·10⁻⁴（Rice），每个游程是载波的半个周期。
  超过 2σ 的游程成群出现（波群）。游程本身正负交替，所以同一群里相邻的两座塔符号必然相反，连起来像一条规则的波（图里的点线接缝）；虚线接缝换到另一个波群。
  精确关系：两座相邻的塔之间隔 j 个游程时，符号之积为 (−1)^j，所以 E[s_p s_{p+1}] = Σ_j (−1)^j P(j)。
- 模型：高斯过程，单边谱在带 m（13–28）的频率区间 [2e_m, 2e_{m+1}] 上均匀，总方差取真实世界 Y‴、Y⁗ 两区间 s_m² 的平均。
  周期域 n = 2²⁰ 点，步长 5·10⁻⁶（长 5.24），16 次独立实现，种子 7001。
  塔的定义同 TS：游程内 |D| 的最大值 ≥ 2σ，σ 取该实现自己的标准差；不要首尾不完整的游程；零点位置用线性插值。
- 数据侧：五个世界的 B 塔取 tower_stack.npz。用包络网格上的 D_B 数出相邻两塔之间的游程数 j（只在同一区间内配对）。
- 量：每单位 y 的塔数 κ；P(1)、P(2)、P(3)；r_s（相邻塔符号的 Pearson 相关）；r_h（高度 |D|/σ 的相关）；g/ℓ；平均塔长 ℓ̄。
- 预测：
  (RW1) 五个世界里，|r_s − Σ_j (−1)^j P̂(j)| ≤ 0.01。
  (RW2) 对 κ、P(1)、r_s、g/ℓ、ℓ̄ 五个量，令 z := (四个 GUE 世界合并的值 − 模型均值)/σ_mod。
        σ_mod 由模型 16 次实现的标准差换到数据的长度得到：乘 √(5.24/3.91)，再除以 √4（四个世界合并）。预测 |z| ≤ 3，五个里最多一个超出。
  (RW3) 真实世界的这五个量与 GUE 合并值之差 ≤ 3 σ_mod·√(1 + 1/4)，五个里最多一个超出。
- 判读：RW1–RW3 都对 ⟹ 连接图的样子（规则的波、点线处符号相反、塔的先后顺序）就是高斯随机波的波群，由 D_B 的谱决定，与零点之间的算术无关。
  RW2 不对 ⟹ 写明哪一项偏、偏多少。首先要查的原因：零点对和是二次混沌，不是严格的高斯过程。

### 随机波模型 RW：结果（2026-12-14；输出 tower_wave_out.txt；tower_wave.py sha d4d807cc6306c1cb；按注册运行，2 s）
- 模型：Σ s_m² = 0.00512，一次实现的方差 0.00515；均方根频率 6617（由数据的 s_m 算得 6621）。
- (RW1) 对。五个世界 |r_s − Σ_j (−1)^j P̂(j)| ≤ 0.0025。P(1) = 0.326–0.343，P(2) = 0.058–0.084，P(3) = 0.068–0.079。
- (RW2) 对。模型（16 次实现的均值 ± 单次标准差）对 GUE 合并：
  每单位 y 的塔数 286.2 ± 5.1 对 281.0（z = −1.75）；P(1) 0.333 ± 0.010 对 0.335（+0.31）；r_s −0.298 ± 0.023 对 −0.300（−0.14）；
  g/ℓ 5.17 ± 0.10 对 5.22（+0.90）；ℓ̄ 5.66·10⁻⁴ ± 3.2·10⁻⁶ 对 5.71·10⁻⁴（+2.37）。
- (RW3) 对。真实对 GUE 合并的 z 依次为 +1.26、−0.05、+0.88、−1.35、−0.22。
- 未登记：P(2)、P(3)、r_h 的模型值 0.068、0.077、0.082，GUE 0.071、0.075、0.051，真实 0.074、0.078、0.067。
- 判读（按规则）：连接图的样子（规则的波、点线处符号相反、塔的先后顺序）就是高斯随机波的波群，由 D_B 的谱定量决定，与零点之间的算术无关。
  五项里最大的偏差是平均塔长：模型短 0.8%（z = +2.37），在登记范围内。可能来自带内谱形（模型在带内取平），没有追查。

### 伸缩恒等式的闭合分析：零点部分与整数部分分开，扭曲非对角项由求和法则定死（2026-12-15；用户给出闭合方案：Jutila 给右边、正性加 GGOS 给伸缩点下界，第一个目标取扭曲非对角项的界）
- 记号：P_T(y) = −T Σ_n f(n) n^{−1/2} k(T log(n/y))，f = Λ − 1；Z_T(y) := Σ_γ c_γ y^{iγ}，c_γ 为 Fejér 权；ρ = ½ + iγ；E(x/m) 为伸缩点的局部能量，OD := E − N_k 为其零点非对角部分；
  𝒯 := Σ_{m≠m′}(mm′)^{−1/2} U_{mm′}，U_{mm′} 为 P_T(·/m) 与 P_T(·/m′) 相关中零点非对角（γ ≠ γ′）的部分。
- [推导] 分开。P_T(z) = 2 Re Z_T(z) + R(z)，R 是 f 中 "−1" 的整数离散部分（Σ_n n^{−1/2} k(T log(n/z)) 与积分之差）：z ≥ T 时可忽略，z < T 时窗口里不到一个整数，R 不小。
  零点部分：Σ_m m^{−1/2} Z_T(y/m) = Σ_γ c_γ y^{iγ} Σ_{m≤y} m^{−ρ}。y ≥ T、ρ 为零点时 Σ_{m≤y} m^{−ρ} = −y^{1−ρ}/(1−ρ) + O(y^{−1/2})（近似函数方程，对偶长度 γ/2πy < 1），
  所以零点部分逐点等于一个与 y 无关的主项乘 √y，加 O(N(T) y^{−1/2})，对每个 α > 1 都成立（逐条谱线抵消）。
  整数部分：Σ_m m^{−1/2} R(y/m) = Q_T(y)（除数场由 −1 的狄利克雷卷积给出）。所以 ‖Q_T‖²（Jutila 型渐近）完全是整数部分的能量，不含零点对齐的信息；
  能量恒等式展开后，所有含 Z 的项一起约等于 0，剩下 ‖Σ R‖² = ‖Q‖²，是平凡的。这与第 58 条"低补丁 BN 只在随机水平上违反恒等式"一致：恒等式只检验每个 γ 是不是 ζ 的零点。
- [推导] 求和法则。把 ‖Σ_m m^{−1/2} Z_T(·/m)‖² ≈ 0 按 m = m′、m ≠ m′ 和 γ = γ′、γ ≠ γ′ 展开：
  γ = γ′ 部分：Σ_γ c_γ² |Σ_{m≤y} m^{−ρ}|² ≈ 0，即对角 N_k log y 与 Landau 交叉项相消；
  γ ≠ γ′ 部分：Σ_{m≤y} m^{−1} OD(x/m) + 𝒯 ≈ 0。α′ < 1 的伸缩点用 Montgomery 定理：∫_0^1 (α′ + T^{−2α′} log T − 1) dα′ = 0，于是对每个 α > 1，
      𝒯(x) = −N_k log T ∫_1^α (F(α′) − 1) dα′ + O(N_k)。
- 结论：
  (a) 扭曲非对角项不能单独去界。𝒯 = o(N_k log T) 等价于 ∫_1^α F = α − 1 + o(1)；𝒯 = O(N_k) 等价于精确到 O(1/log T) 的平均对关联。
  (b) 有了这个平均，正性直接给出 E(x) ≤ (α − 1 + o(1)) N_k log T（用户的因子），加 GGOS 下界给 α − 9/8；完全闭合还要 (1, α) 上的平均下界 F ≥ 1 − O(1/log T)。
      所以这条路把 α > 1 上的 NA′ 化成 (1, α) 上的平均对关联（比逐点弱，仍开放），Jutila 的输入不进入。
  (c) 单独界 𝒯 只能走两时刻相关：素数一侧 U_{mm′} 是 Σ Λ(n)Λ(n′) 沿 mn − m′n′ = h（|h| ≲ nm/T，对 h 短平均）的二元相关的非对角部分。
      MRT 型结果每对只省 (log x)^{−A}，而 Σ_{m≠m′}(mm′)^{−1/2} ≍ M，需要幂次节省。
- 用户第 1 点的确认：J_{−1} 只用于 W 的稳定性表述；对 ζ 本身，上面的零点部分里只有 Σ m^{−ρ}，不出现 1/ζ′(ρ)。

### 伸缩恒等式路线收尾（2026-12-15；用户："伸缩恒等式路线到此收尾，两个选项都不做"）
- 更正上一条结论 (b)："化成 (1, α) 上的平均对关联（比逐点弱，仍开放）"一句错。精确到 o(1) 的平均才比逐点弱。精确到 O(1/log T) 时：
  若 ∫_1^α (F − 1) = O(1/log T) 对所有 α 成立，相减得任一宽 1/log T 的窗口上 ∫F = O(1/log T)；𝓕 在这一尺度上光滑且非负，于是逐点 F = O(1)，即蕴含 NA′。
  在素数一侧，它等价于短区间方差精确到 O(hX) 的渐近式（Montgomery–Soundararajan 级别）。
- 选项 2（单独界扭曲项）：每对 (m, m′) 都要幂次节省，MRT 型结果只给 (log x)^{−A}。不做。
- 结论（用户）：伸缩恒等式的零点部分只编码 ζ(ρ) = 0，最终归到"逐点值 ≤ log T × 局部平均"这一标准机制，不提供新信息。路线关闭。

### 注册：荷 2 片统计量与荷 2 爬坡 C2（2026-12-15；讨论中对方猜想"荷 2 需要的逆定理比荷 0 弱"，引理 (D)；用户批准小测试）
- 对象：模型类 M（rs_w3p4.py 的设置），K0 = 399 第 4、12 窗口（t 与起点由同一组种子生成），d* = 2.20 的倍频核 k_{d*}（与能量爬坡相同，n_eff = 1/Σk_j² = 21.5）。
  比较对象：同窗口的 zeta、needle（存档 cN）、能量爬坡的 4 个终点（存档 psiE）、4 个起点（按原种子重生成）、4 个随机 a（全部素数相位均匀，种子 [74, K0, i, 99, r]）。
- 定义：W_J(L) 为 cos² 片和（rs_newE.pieces / wsum，复零点按 h 加权，δ = 0.5），PE(L) = Σ_J |W_J|²，C2(L) = Σ_J W_J(L)²。
  偶片、奇片各自互不重叠：C2_e = Σ_{J 偶} W_J²，R4_e = Σ_{J 偶} |W_J|⁴（奇片同）。
  Z2 := ½ Σ_j k_j ( |C2_e(L_j)|²/R4_e(L_j) + |C2_o(L_j)|²/R4_o(L_j) )。零假设"片相位独立均匀"下每项 ~ Exp(1)，Z2 ≈ Gamma(43, 1/43)。
  读数：E_k = Σ k_j PE(L_j)/n0，C_k = Σ k_j |C2(L_j)|/n0，Z2；近乎实片比例与最长串（固定 w = θ′(t_mid)/2 − d*/4、m = 2、阈值 0.95，同 runs_check.py）；
  D²_min = min_τ D²(a, n^{iτ}; K)（τ ∈ t + K·[−6, 10]，只含 q = 1），D²_own = D²(a, needle 的模板)。
- B 部分（荷 2 爬坡）：目标 O2 = Σ_j k_j |C2(L_j)|²/n0²，只动尾部素数 p > √K 的相位；起点、步长规则、停机规则、计数检查与修复全同 rs_w3p4.py（nsteps = 200）。
  梯度：dO2 = 2 Re Σ_J U_J dW_J，U_J = 2 conj(C2) W_J，其余与能量梯度相同。脚本 rs_c2climb.py。
- 检验：V1 存档能量终点与重生成起点的 E_k 与存档 eE、eS 相对差 ≤ 1e−6；V2 第一个爬坡起点上两个坐标的 O2 梯度与中心差分（h = 1e−6）相对差 ≤ 1e−3；
  V3 第 4 窗口 needle 的近乎实比例 0.34 ± 0.02、最长串 43–49（r_prime §4.2：0.34，串 0–44 与 333–378）。
- 预测：
  C2-A1：每窗 zeta、4 个随机 a、4 个起点、4 个能量终点共 26 个构型的 Z2 落在 Gamma(43, 1/43) 的中央 99% 区间，至多 1 个例外。
         依据：能量爬坡只奖励片内对齐，不奖励片间相位。
  C2-A2：两窗 needle 的 Z2 都高于 99.9% 分位，C_k 都高于同窗口 13 个非模板构型。依据：串内相位连续（重叠引理）。
  C2-B1：8 次荷 2 爬坡 O2 都上升，终点 Z2 都高于 99.9% 分位（爬坡能造出片间相位同步）。
  C2-B2：终点都不是模板：近乎实比例 ≤ 0.05，最长串 ≤ 4，D²_min ≥ 0.5（needle 约 0.03）。
  C2-B3：终点 C_k ≤ 0.35。依据：自由维数启发，同步约 D_K 片、每片随机水平约 ν，|C2| ≲ D_K ν ≈ 0.2 n0，加随机水平约 0.07 n0。
- 判读：B1 与 B2 同时成立 ⟹ M 里存在不经模板的片间相位同步，大小由 B3 给出；那么 (D) 不能靠"非模板不同步"，只能靠大小（与 (b1′) 同类的维数计数），
  它要的 ≤ C n0 在单个 K 上不被否定。B2 不成立（终点成串、D² 变小）⟹ 支持"荷 2 同步只经模板"。B1 不成立 ⟹ 非模板同步在 M 里爬不出来，支持 (D)。
  若 B1 与 B2 同时成立，再按对方的拆分做同步归属（S_y 因子还是余项），另行登记。

### 补登记：C2-chirp（C2 的 A 部分已出、B 部分未完时登记，2026-12-15）
- 观察：两窗 needle 的 Z2 = 1.025、0.971，落在零假设区间内；近乎实比例 0.338、0.323，最长串 46、48（V3 通过）。所以 C2-A2 已不成立。
- [启发，事后] m = 2 的近乎实片上零点落在间距 4π/L 的格子上，W_J ∝ e^{−4iφ_J}，W_J² ∝ e^{−8iφ_J}。模板相位是啁啾 θ(τ − τ₀)，簇中心附近 φ_J 是 J 的二次函数，
  W_J² 按 e^{∓iκ_p(J − J_c)²} 转，κ_p = λ²/(πN₀)（N₀ = e^{2w}；第 4 窗口 0.0615，第 12 窗口约 0.060），两簇符号相反（θ″ 随 τ − τ₀ 变号）。
  所以串内的荷 2 相位只在约 ±7 片的 Fresnel 区内一致，不加啁啾补偿的 C2 看不出来。重叠引理的 |Δφ| 中位数 0.165 乘 8 约 1.3 rad，与此一致。
- 检验：rs_c2chirp.py。对 needle 两条最长串 S，ρ(κ) := max_{β, L∈带} |Σ_{J∈S} e^{−i(κ(J−J_m)² + β(J−J_m))} W_J(L)²| / Σ_{J∈S} |W_J(L)|²（β 取 720 个值，J_m 为串中点）。
  对照：zeta 与 4 个能量终点，各取 8 段与最长串同长的片（起点 10 + 45k），记 max_± ρ(±κ_p)，两窗共 80 个值。
- 预测：P1 每条串的 max_± ρ(±κ_p) 高于对照 80 个值的 95% 分位；P2 该值 ≥ 1.5 ρ(0)；P3 同一窗口两条串胜出的符号相反；
  P4 κ 在 [−0.15, 0.15]（步长 0.0025）上扫描的极大点满足 |κ| ∈ [0.7, 1.3] κ_p。
- 判读：P1、P2、P4 成立 ⟹ 模板的荷 2 同相只在自身啁啾的 Fresnel 区内，A2 的失败由模板啁啾解释。

### 补登记：C2 的 V2 步长扫描（2026-12-15，C2 第 12 窗口跑完后）
- V2 未达登记容差：h = 1e−6 时解析梯度与中心差分的相对差为 1.5e−3、9.5e−3（第 12 窗口），1.3e−2、2.1e−2（第 4 窗口），登记要求 ≤ 1e−3。
- 疑因：零点牛顿迭代停在 max(1e−9, 1e−15 t) ≈ 1e−9，h = 1e−6 时差分信号只比它大约三个量级。
- 检验（rs_c2fd.py）：同两个坐标、两个窗口，h = 1e−3、1e−4、1e−5、1e−6。预测：若梯度公式正确，h = 1e−4 时相对差 ≤ 1e−3，且相对差随 h 从 1e−4 减到 1e−6 而增大（噪声主导）。
- 爬坡只接受目标值上升的步，终点读数直接由零点计算，不经过梯度；所以 V2 只影响爬坡效率，不影响 B 部分读数的有效性。

### C2 结果（2026-12-15；rs_c2climb.py → c2_399_4.npz/.txt、c2_399_12.npz/.txt；rs_c2chirp.py → c2chirp_399_4/12.npz/.txt；rs_c2fd.py → c2fd_399_4/12.txt）
- 运行：两窗各一个进程（2 线程），459 s、311 s；强制计数检查全部通过（第 4 窗口修复 3 次、丢弃 5 步；第 12 窗口修复 1 次、丢弃 1 步）。
  零假设分位：Gamma 99% [0.651, 1.436]，99.9% 1.538；蒙特卡罗 [0.651, 1.439]，1.543。
- V1 对：zeta、needle、存档能量终点、重生成起点的 E_k 与存档相对差 ≤ 2e−16。
- V2 按登记不对：h = 1e−6 时相对差 1.5e−3、9.5e−3（第 12 窗口），1.3e−2、2.1e−2（第 4 窗口）。补登记的步长扫描：h = 1e−4 时 9.1e−5、4.6e−5、3.1e−5、8.3e−4，
  全部 ≤ 1e−3；h 从 1e−4 减到 1e−6，相对差增大到 1e−3–2e−2。梯度公式对，登记的 h 太小，差分被零点牛顿停机误差淹没。爬坡只接受上升步、读数不经梯度，B 部分有效。
- V3 对：第 4 窗口 needle 近乎实 0.338、最长串 46（第 12 窗口 0.323、48）。
- C2-A1 对：两窗 26 个构型 Z2 ∈ [0.780, 1.326]，0 个出界。能量终点 Z2 0.840–1.216、C_k/E_k 0.064–0.081，与起点、随机 a、zeta（C_k/E_k 0.056–0.072）相同：
  能量爬坡不产生片间相位同步。
- C2-A2 不对：needle Z2 = 1.025、0.971，在随机水平。C_k 0.090、0.090 高于同窗口全部非模板构型（≤ 0.071），但 C_k/E_k = 0.068、0.064 与它们相同，只是能量大。
- C2-chirp（补登记）四项全对：
  第 4 窗口：串 333–378（τ₀ + 2πN₀ 侧）ρ(0) 0.454、ρ(+κ_p) 0.856，扫描极大 +1.02 κ_p；串 0–44（− 侧）ρ(0) 0.450、ρ(−κ_p) 0.896，极大 −0.98 κ_p。
  第 12 窗口：串 11–58（− 侧）ρ(0) 0.518、ρ(−κ_p) 0.896，极大 −1.00 κ_p；串 349–392（+ 侧）ρ(0) 0.483、ρ(+κ_p) 0.884，极大 +1.00 κ_p。
  对照（两窗各 40 个值）：中位数 0.512、0.543，95% 分位 0.585、0.589，最大 0.666。P1（0.856–0.896）、P2（比值 1.73–1.99）、P3（+ 侧为 +，− 侧为 −）、P4（0.98–1.02 κ_p）成立。
- C2-B1 对：8 次荷 2 爬坡全部收敛，O2 ×2.59–×6.94；终点 Z2 1.731–2.495，都高于 99.9% 分位。同步只在目标带内：带内逐 L 的 z 平均 1.60–2.27，带外 0.91–1.02。
- C2-B2 对：终点近乎实比例 0.008–0.023，最长串 1–2，D²_min 0.601–0.725（随机 a 为 0.616–0.695）。
- C2-B3 对：终点 C_k 0.063–0.098（C_k/E_k 0.101–0.138），E_k 0.59–0.71（起点 0.56–0.61）。
- 判读（按登记）：B1、B2 同时成立 ⟹ M 里存在不经模板的片间相位同步。它的大小有限：从同样的起点出发，荷 2 爬坡把相干部分 C_k 从约 0.035 n0 提到 0.06–0.10 n0，
  能量几乎不涨；能量爬坡把 E_k 提高 0.1–0.3，相干部分不变。两种目标由不同的改动实现。
  模板在固定 L 下的荷 2 相干只在自身啁啾的 Fresnel 区内（κ_p = λ²/(πN₀)，约 ±7 片），所以不补偿啁啾时 Z2 在随机水平。
  所以在 M 里，(D) 不能靠"非模板不同步"，只能靠大小：每片同步花一个实条件，|C2| ≲ D_K ν ≍ n0/log K（本次约 0.18 n0，实测 ≤ 0.10 n0），与 (b1′) 同类；
  (D) 要的 ≤ C n0 在单个 K 上不被否定。同步归属（S_y 因子还是余项）的检验按登记另行登记，尚未做。

### 注册：荷 2 同步随 K 的变化 C2K，与 F 近实零点的比例 C2-Fz（2026-12-15；用户同意跑 K0 = 1500；对方指出单换一个 K 分辨力不足）
- C2K 设置：rs_c2climb.py 不变（只加了按起点分文件的存档读取）。K0 = 1500 第 4、12、20 窗口各 4 个起点（12 次），K0 = 399 补第 20 窗口 4 个起点，
  使两边各 12 次。读数同 C2；每次爬坡记 ΔC_k := C_k(终点) − C_k(起点)。
- 假设：H_dim（每个自由相位买到的相干量固定，|C2| ≲ D_K ν，相干部分 ∝ D_K/K）给 R := 均值 ΔC_k(1500)/均值 ΔC_k(399) ≈ 0.151/0.176 = 0.86；
  H_const（同步片的比例固定）给 R ≈ 1。随机水平 C_k(起点) ∝ K^{−1/2}，预计从约 0.035 降到约 0.018。
- 分辨力（登记时的估计）：399 处单次 ΔC_k 的变异系数约 0.3，12 对 12 时 log R 的标准误约 0.12，两个假设只差约 1.2 个标准误，预计多半分不开。
- 预测：
  C2K-1：1500 的 12 个终点 Z2 都高于零假设 99.9% 分位，且不是模板（近乎实比例 ≤ 0.05，最长串 ≤ 4，D²_min ≥ 0.5）。
  C2K-2：1500 起点的 C_k 平均在 0.012–0.025。
  C2K-3：R ∈ [0.6, 1.1]，点估计 0.86。
- 判读：对两组爬坡分别重抽样，求 R 的 90% 自助区间。区间在 1 以下且含 0.86 ⟹ 支持 H_dim；区间不含 0.86 且含 1 ⟹ 支持 H_const；否则记"分不开"。
- C2-Fz（rs_c2fz.py）：RS 主和 F(t) = Σ_{n≤K} a_n n^{−1/2−it} 在实轴附近的零点（Im t = 1/2 − σ）。从 |F| 在实网格上的每个局部极小出发做复牛顿迭代，
  用矩形 [t + 2, t + l − 2] × [−V, V]（V = c/L*，L* = 2θ′(t_mid) + 2.20，c = 0.5、1、2、3）上的辐角原理核对完整性。
  构型：zeta、needle、4 个随机 a、能量终点、起点（首次抽样）、荷 2 终点（若有）。K0 = 399 第 4、12 窗口，K0 = 1500 第 12 窗口。
  份额 = 个数 / ((l − 4) log K / 2π)。高斯模型（随机 a）：份额(c) = coth(u/2) − 2/u，u = 2c log K / L*。
- 预测：
  Fz-1：牛顿计数与辐角原理计数在每个 V 上相差 ≤ 2。
  Fz-2：随机 a 的份额与高斯模型相差 ≤ 30%（K0 = 399 时 c = 1 约 0.13）。
  Fz-3：zeta、能量终点、起点的 c = 1 份额在 0.05–0.30 之间（正比例）。
  Fz-4：K0 = 1500 的 c = 1 份额与 K0 = 399 相差 ≤ 30%（不按 1/log K 减小；按 1/log K 应降约 18%，所以这一条只能排除更快的衰减）。
  荷 2 终点与起点的 c = 1 计数之比只作描述，不预测。

### C2-Fz 结果（2026-12-15；rs_c2fz.py → c2fz_399_4.txt/.npz、c2fz_399_12.txt/.npz、c2fz_1500_12.txt/.npz）
- Fz-1 部分不对：K0 = 399 两窗口，c = 0.5、1 时牛顿计数与辐角原理计数逐个一致；c = 2 时差 0–3，c = 3 时差 2–11（牛顿只从实轴上的极小点出发，漏掉离实轴较远的零点）。
  K0 = 1500 时牛顿的收敛阈 |F| < 1e−8 对这个 K 太严（每个构型失败 1438–1753 次），牛顿计数作废。下面一律用辐角原理计数；它在 K0 = 399、c ≤ 1 上与牛顿逐个一致。
- Fz-2 不对：登记的高斯模型（独立系数）给随机 a 的 c = 1 份额 0.139，实测 0.316–0.332，约 2.4 倍。原因：这里的随机 a 是完全乘性的，不是独立系数，乘性让零点更集中在临界线附近。
  模型选错，错在登记。
- Fz-3 不对（略超上界）：zeta、能量终点、起点的 c = 1 份额 0.302–0.349，登记上界 0.30。
- Fz-4 对（辐角原理计数）：K0 = 1500 第 12 窗口 zeta 的 c = 1 份额 3028/8749.7 = 0.346；K0 = 399 为 0.349、0.334。
- 描述（辐角原理）：第 4 窗口 zeta 在 c = 0.5、1、2、3 的份额 0.189、0.349、0.592、0.737；needle 0.633、0.668、0.692、0.708。
  荷 2 终点与对应起点的 c = 1 计数之比 0.93–1.12，没有一致方向。近实零点（|Im| ≤ 1/L*）落在 σ > 1/2 一侧的比例：zeta 0.49、0.50，随机 a 0.49–0.56，能量终点与起点 0.53–0.58。
- 判读：RS 主和 F 的零点约三分之一落在 |σ − 1/2| ≤ 1/log x 内，约四分之三在 3/log x 内，是正比例，K0 从 399 到 1500 不变；两侧几乎对称（zeta 恰为一半）。
  所以临界线附近 σ > 1/2 一侧的零点并不更少；"F 在那一侧接近欧拉积"只在 σ − 1/2 ≫ 1/log K 时成立。

### 注册：Θ 的下穿与 F 的右侧零点 TD（2026-12-15；用户同意跑；推导来自与对方讨论的这一轮）
- 推导（待写入 r_prime 第 62 条）。
  - 模型 A(t) = e^{iθ(t)} f(t) + e^{−iθ(t)} f*(t)，f = Σ_{n≤K} b_n n^{−it}，b_n = a_n n^{−1/2}，不含 C0 项；复 t，Im t = 1/2 − σ。
  - g := e^{−2iθ} f*/f；线上 g = e^{−2iΘ}，Θ = θ + arg f。
  - 辐角原理给 N_↓ = N_F^+ − N_A^{+,off} + O(边界)。N_↓ 是 A 的实零点中 Θ′ < 0 的个数，N_F^+ 是 f 在 Im t < 0（σ > 1/2）的零点数，N_A^{+,off} 是 A 在 Im t < 0 的非实零点数。
  - Koebe：若 {Im t < 0, |g| > 1} 中含右侧零点 t₁ 的分支单连通，且只含这一个单极点，则 |Res_{t₁} g| ≤ 4|Im t₁|。
- 设置（rs_thdown.py）：K0 = 399 第 4、12 窗口（窗口取法同 C2-Fz），区间 [t + 2, t + l − 2]。
  构型：zeta 与 4 个随机 a，种子 [74, K0, I, 99, r]，与 C2-Fz 相同。
  - 实零点：A 在 0.004 网格上的变号，两步牛顿；Θ′(γ) = θ′(γ) + Im(f′/f)(γ)。
  - N_F^+：f 在矩形 [t + 2, t + l − 2] × [−1.35, −0.002] 上的辐角原理，相位步长超过 π/4 处细分；再加上从 |f| 实网格局部极小出发的牛顿零点中 −0.002 ≤ Im < 0 的个数。
  - N_tot：A 在同一区间 × [−1.3, 1.3] 上的辐角原理；N_A^{+,off} := (N_tot − N_line)/2。
  - D := N_↓ − N_F^+ + N_A^{+,off}。
  - Koebe：取右侧零点 0 < −Im t₁ ≤ 3/L*。牛顿起点为 |f| 在 Im t = 0、−1/L*、−2/L*、−3/L* 四条线上的局部极小。
    Res_{t₁} g = e^{−2iθ(t₁)} f*(t₁)/f′(t₁)，比值 κ := |Res|/(4|Im t₁|)。完整性用同一带上的辐角原理计数核对。
- 预测：
  - TD-1：zeta 两窗的占比 N_↓/N_line 都在 0.20–0.30。
    依据：占比 = (N_F^+ − N_A^{+,off})/N_line，约等于右侧比例的一半；近实零点的右侧比例 0.49–0.50，外推到全部零点。
  - TD-2：每个构型每窗 |D| ≤ 6。
  - TD-3：每个构型每窗，找到的右侧零点（3/L* 以内）中 κ ≤ 1 的比例 ≥ 0.95。
  - 只作描述：随机 a 的占比、全部零点的右侧比例 N_F^+/((l − 4) log K/2π)、N_A^{+,off}。
- 判读：
  - TD-2 失败：计数恒等式的推导或实现有错，先查。
  - TD-1 失败而 TD-2 成立：远处零点两侧不对称，或模型线外零点较多，按 N_A^{+,off} 与右侧比例分解。
  - TD-3 失败：看反例是否都在含多个极点的分支里。
- 运行时另有 K0 = 1500 的三个 C2K 进程在跑，本测试为一个进程 × 2 线程。

### TD 结果（2026-12-15；rs_thdown.py → thdown_399_4.txt/.npz、thdown_399_12.txt/.npz；每个构型约 3 s）
- 窗口参数：
  - 第 4 窗：t = 962763.6，K = 391，L* = 14.141，区间长 1958.4，NF_REF = 1860.4，θ 计数 3721.8。
  - 第 12 窗：t = 1001293.2，K = 399，L* = 14.180，区间长 1997.3，NF_REF = 1903.8，θ 计数 3808.2。
- TD-1 不对（略低于下界）：zeta 的占比 N_↓/N_line = 699/3706 = 0.1886（第 4 窗）、718/3798 = 0.1890（第 12 窗），登记区间 0.20–0.30。
  - 错在外推：F 全部零点的右侧比例两窗都是 0.380，不是一半。
  - 3/L* 以内两侧约各半：第 4 窗右侧 667 个；按 C2-Fz 的 c = 3 份额 0.737 估，左侧约 704 个。
  - 3/L* 以外右侧 40 个，左侧约 449 个：远处的零点几乎都在左侧。
  - 恒等式本身成立：占比 = (N_F^+ − N_A^{+,off})/N_line = (707 − 8)/3706。线上 Θ′ 的均值 θ′ − 2π n_F^+ ≈ 0.62 θ′，不是 θ′/2。
- TD-2 对：10 个（构型, 窗口）上 D ∈ {−1, 0}。
- TD-3 对：
  - 10 个上，找到的右侧零点个数都等于同一带上的辐角原理计数（667–773 个）。
  - κ ≤ 1 的比例都是 1.000。
  - κ 的最大值 0.497–0.500；|Res|/(2δ) 的中位数 0.571–0.612。
- 补登记（运行后的观察与推导）：κ 的最大值都贴着 1/2，说明真正的常数是 2，不是 4。
  - 推导：设 t₁ 所在的分支 U 只含这一个极点。1/g 把 U 共形映到单位圆盘，|Res| 等于 U 在 t₁ 处的共形半径。
  - U 含在半平面 {Im t < 0} 里；共形半径随区域单调，半平面在 t₁ 处的共形半径是 2δ。所以 |Res| ≤ 2δ；U 在局部接近整个半平面时取到等号。
  - 用 Koebe 得到的常数 4 不紧。
- 描述：
  - zeta：线外零点对 8、5。不含 C0 项的主和模型几乎满足 RH。
  - 随机 a：线外零点对 434–489，占每窗 θ 计数的 12–13%；实零点 2780–2903；下穿占比 0.106–0.121；右侧比例 0.397–0.424。
  - 所以随机 a 下约 60% 的右侧零点由线外零点对抵账，不产生回退；zeta 几乎全部由回退抵账。
- 判读：
  - 计数恒等式和留数上界（常数 2）都成立，可以作为后面推导的基础。
  - "约四分之一的零点下穿"改为约 19%；"远处零点两侧对称"不成立。
  - zeta 与随机 a 的区别在于模型是否满足 RH：随机 a 的模型每窗约有 450 对线外零点。所以在 M 里取平均，平均的是一个大多不满足模型 RH 的类。

### 注册：带模型 RH 约束的荷 2 爬坡 C2RH（2026-12-15；用户同意，对方赞成）
- 问题：TD 显示 zeta 的主和模型几乎满足 RH（线外零点对 8、5），随机 a 每窗约 450 对。C2 的荷 2 同步都是从随机起点爬出来的，起点本身就不满足模型 RH。
  这里检验：把构型限定在满足模型 RH 的范围里，荷 2 同步还能不能爬出来。
- 设置（rs_c2rh.py，由 rs_c2climb.py 改）：K0 = 399 第 4、12 窗口；模型、读数、步长规则与停止规则都同 C2（含 C0 项，只动尾部素数 p > √K 的相位）。
  - N_off(ψ) := (N_tot − N_line)/2。N_tot 是矩形 (t, t + l) × (−1.3, 1.3) 上的辐角原理计数（rs_zcount.ap_count，细分 6 轮）；N_line 是找到的实零点数。
  - A 部分：计算以下构型的 N_off：zeta、needle、4 个能量终点、4 个起点、4 个荷 2 终点、4 个随机 a；
    以及 zeta 的尾部相位加随机扰动后的 N_off（RMS ε = 0.01、0.03、0.1、0.3、1.0，各抽 2 次）。
  - B 部分：从 zeta 出发做两次 O2 爬坡，每次最多 300 步。
    (U) 不加约束，每接受 10 步记一次 N_off。
    (R) 试探步只有同时满足三条才接受：O2 上升、计数检查通过、N_off ≤ N_off(zeta)。
    终点读数同 C2，另加 N_off 和尾部相位离 zeta 的 RMS 距离（相位差取到 (−π, π]）。
- 预测：
  - RH-A1：两窗 zeta 的 N_off ≤ 8。
  - RH-A2：随机 a、起点、能量终点、荷 2 终点的 N_off 都 ≥ 300。
  - RH-B1：(U) 两窗终点 Z2 都高于 99.9% 分位 1.538，且终点 N_off ≥ 100。
  - RH-B2（主预测，把握低）：(R) 两窗终点 Z2 都 ≤ 1.538，且 O2 增益（终点/起点）不超过 (U) 增益的三分之一。
  - needle 和扰动构型的 N_off 只作描述。
- 判读：
  - RH-B1、RH-B2 都成立：在这个起点附近，荷 2 同步需要离开模型 RH 的类，支持"模型 RH 压制同步"。
    还要用 A 部分的扰动曲线区分两种情形：若 ε = 0.01–0.03 的随机扰动就产生大量线外零点，说明可行集很薄；否则可能只是搜索方法卡住。
  - (R) 有一窗终点 Z2 > 1.538：模型 RH 不压制同步，(D) 在 RH 类里仍要靠大小。
  - RH-B1 不成立（不加约束从 zeta 也爬不起来）：zeta 这个起点本身特殊，B 部分记为"分不开"。
- 补登记（试跑之后、正式运行之前）：
  - 试跑：第 4 窗，3 步，不跑 A 部分。
    - zeta（含 C0 项）的 N_off = 0，N_tot = N_line = 3729。
    - (U) 3 步内 O2 ×2.26，尾部相位离 zeta 的 RMS 为 0.24，此时 N_off = 132。
    - (R) 三个试探步（RMS 0.1、0.07、0.049）都因 N_off 增加被拒。
  - 据此加一种爬坡 (Rf)：规则同 (R)，但步长可以缩到 1e−5 才重启，重启步长 0.003（C2 的规则是低于 0.004 就以 0.02 重启）。
    这样可以分开两种情形："可行集在梯度方向上薄于 C2 的最小步长"和"根本走不动"。
  - A 部分的扰动幅度另加 ε = 0.001、0.003。
  - RH-B3：(Rf) 两窗终点 Z2 都 ≤ 1.538，且 O2 增益不超过 (U) 增益的三分之一。判读同 RH-B2。

### 注册：ζ 的右侧比例偏低是结构性的还是涨落 RHO（2026-12-15；用户同意，约束爬坡跑完后接着跑）
- 问题：TD 里 ζ 两窗的右侧比例 ρ_+ = N_F^+/NF_REF 都是 0.380，随机 a 为 0.397–0.424。
  - 对方指出：Haar 意义下 ρ_+ 不依赖 a，因为 z_p ↦ a_p z_p 保测度；并且 ρ_+ = −φ′(1/2)/log K，其中 φ(σ) = E_Haar log|Σ_{n≤K} n^{−σ} z^{(n)}|。
  - 我的推导：ζ 的主和满足近似函数方程，落在模型 RH 这个薄集里；在 RH 类中，每个右侧零点都要由一次回退抵账，所以 ρ_+ 偏低是结构性的。
- 设置（rs_rho.py）：受进程数上限限制，在约束爬坡结束后自动开始。
  - (i) Haar 值：K = 391、399，环面抽样 N = 200000 次。用同一组随机数在 σ = 1/2 ± h（h = 0.005、0.01、0.02）处求 log|P_σ|，ρ_+ = −(对称差分均值)/(2h log K)，同时给出标准误。
  - (ii) zeta 在 K0 = 399 全部 24 个窗口上（窗口取法同 C2-Fz）的 ρ_+、下穿占比、N_off。N_off 用主和模型，不含 C0；算法同 TD。
  - (iii) 第 4 窗 zeta 加尾部随机扰动，与 C2RH 的 A 部分同种子，ε = 0.001、0.003、0.01、0.03、0.1、0.3、1.0，各 2 次；测 ρ_+、N_off、下穿占比。
  - (iv) 去趋势相位矩。s_k(u) := (f/|f|)^{2k} e^{4πik n_F^+ (u − lo)}，其中 n_F^+ = N_F^+/区间长；M_k := max_{|ω|≤2.5} |窗内平均 s_k(u) e^{iωu}|，用 FFT 计算，k = 1、2、3、4。
    ω 的范围覆盖荷 2 的 L 带上的失谐 2(L − 4⟨Θ′⟩)。
    构型：zeta、needle、能量终点、起点（首次抽样）、荷 2 终点、随机 a、C2RH 的三个终点；第 4、12 窗。
- 预测：
  - RHO-1：两个 K 的 Haar ρ_+ 都在 0.40–0.43，三个 h 之间相差不超过 2 个标准误。
  - RHO-2：zeta 在 24 个窗口上的 ρ_+ 都在 0.36–0.40，并且都比 Haar 值至少低 0.01（结构性）。若 zeta 各窗散布在 Haar 值两侧，RHO-2 失败，记为涨落。
  - RHO-3：扰动构型的 ρ_+ 随 ε 上升。ε ≤ 0.01 时与 zeta 相差 ≤ 0.005；ε = 1 时两次的平均在 0.39–0.43；14 个构型上 ρ_+ 与 N_off 的 Spearman 相关 ≥ 0.7。
  - RHO-4（对方的机制，把握低）：两窗荷 2 终点的 M_4 中位数，都至少是随机 a 中位数的 1.5 倍。
  - RHO-5（把握低）：zeta 和 C2RH 的 rh、rhfine 终点的 M_4，都不超过随机 a 中位数的 1.5 倍。
  - M_1–M_3 只作描述。
- 判读：
  - RHO-1、2、3 都成立：ζ 的 ρ_+ 偏低是结构性的，由模型 RH 类决定。
  - RHO-2 失败：是涨落，对方 (a) 的"ρ_+ 与 a 无关"对 ζ 也成立。
  - RHO-4、5 都成立：支持"模型 RH 让共振谐波保持 Haar 水平"。
  - RHO-4 失败：荷 2 同步不体现在去趋势相位的 8 次谐波上，对方 (b) 的机制要改。

### 注册：C2RH 的两项加跑 C2CP（2026-12-15；用户同意，接在 RHO 之后跑）
- 起因：
  - C2RH 第 4 窗两种约束爬坡几乎走不动：O2 增益 ×1.06，60 步里只接受 1 步和 4 步，最小被接受步长 1.6e−5；不加约束则为 ×5.53。
  - 第 12 窗 A 部分里，ε = 0.001 的随机扰动已经出现过 1 对线外零点。
  - 对方给出线性响应的解释：零点位移 δγ = −δZ(γ)/Z′(γ)，|Z′(γ)| = 2|f(γ)||Θ′(γ)|，所以梯度由浅的零点对主导，梯度方向就是"让最浅的那对零点相撞"的方向。
- 设置（rs_c2cp.py；模型、窗口同 C2RH，含 C0 项，K0 = 399 第 4、12 窗）：
  - CP（在 zeta 处）：方向取 O2 梯度（按尾部素数 RMS 归一，同爬坡的步长）和 4 个随机方向（RMS 1）。
    - 速度：dZ/ds = −2 Im(e^{iθ} f_{b′})，b′_n = b_n c_n，c_n = Σ_{p|n, p 属尾部} d_p。
    - 驼峰：相邻实零点之间 |Z| 在 0.004 网格上的极值 m_k。一阶相撞步长 s_k = −m_k / (dZ/ds)(极值点)，只取正值；极值的一阶变化就是该点的 dZ/ds。
    - 报告：最小相撞步长 s_c^min、它所在驼峰的浅度排名、最浅 1% 驼峰中被推向相撞的比例。
    - 核对：沿梯度走 0.5 s_c^min 和 2 s_c^min 两步，各算一次 N_off。
  - TOL：C2RH 的爬坡，约束放宽为 N_off ≤ N_off(zeta) + 2，用细步长规则（缩到 1e−5 才重启，重启步长 0.003），最多 300 步。
- 预测：
  - CP-1：两窗沿梯度的 s_c^min ≤ 1e−4。
  - CP-2：两窗里，梯度方向上取到 s_c^min 的驼峰都在最浅的 1% 之内。
  - CP-3：两窗最浅 1% 的驼峰中，被梯度推向相撞的比例 ≥ 0.7；随机方向在 0.3–0.7（零假设 0.5）。
  - CP-4：两窗里，4 个随机方向 s_c^min 的中位数至少是梯度方向的 30 倍。
  - CP-V：走 0.5 s_c^min 时 N_off = 0，走 2 s_c^min 时 N_off ≥ 1（核对一阶估计）。
  - TOL-1：两窗 TOL 终点 Z2 ≤ 1.538，并且 O2 增益不超过不加约束时增益的三分之一。
- 判读：
  - CP-1 至 CP-4 成立：梯度专门把最浅的零点对推向相撞，约束爬坡走不动是这个机制造成的，不是搜索方法的问题。
  - CP-4 失败而 CP-1 成立：窗内有任何方向都会撞上的极浅零点对，第 12 窗的 ε = 0.001 已有迹象，约束爬坡的结论要打折扣。
  - TOL-1 失败（放宽到 2 对就能爬起来）：同上，约束爬坡的结论主要来自个别极浅零点对。

### C2RH 结果（2026-12-15；rs_c2rh.py → c2rh_399_4.txt/.npz、c2rh_399_12.txt/.npz；第 4 窗 1054 s，第 12 窗 1161 s）
- RH-A1 对：zeta（含 C0 项）的 N_off 两窗都是 0（N_tot = N_line = 3729、3815）。
- RH-A2 对：
  - 第 4 窗：能量终点、起点、荷 2 终点、随机 a 为 435–513 对。
  - 第 12 窗：同四类为 452–532 对。
  - 描述：needle 为 156、223 对。
- 扰动曲线（描述；ε 为尾部相位扰动的 RMS，每个 ε 两次）：

  | ε | 0.001 | 0.003 | 0.01 | 0.03 | 0.1 | 0.3 | 1.0 |
  |---|---|---|---|---|---|---|---|
  | 第 4 窗 N_off | 0, 0 | 0, 0 | 0, 0 | 5, 13 | 39, 22 | 121, 128 | 371, 357 |
  | 第 12 窗 N_off | 1, 0 | 0, 1 | 1, 1 | 7, 5 | 41, 27 | 126, 148 | 356, 425 |

  第 12 窗有一个极浅的零点对，ε = 0.001 的一次抽样就把它推离实轴。
- RH-B1 对（不加约束）：
  - 第 4 窗：O2 ×5.53，终点 Z2 2.150，C_k 0.114，N_off 192，尾部离 zeta 的 RMS 0.405。
  - 第 12 窗：O2 ×5.32，终点 Z2 2.357，C_k 0.107，N_off 182，RMS 0.351。
  - 两窗都在前 15–16 步内 N_off 就到 166–176。终点近乎实比例 0.015–0.018，不是模板。
- RH-B2 形式上对（约束，C2 步长规则）：
  - 第 4 窗：O2 ×1.06，60 步只接受 1 步（4.0e−3），终点 Z2 1.086。
  - 第 12 窗：O2 ×1.00，60 步全部因 N_off 被拒，终点 Z2 0.868。
- RH-B3 形式上对（约束，细步长）：
  - 第 4 窗：O2 ×1.06，接受 4 步（1.6e−5..4.0e−3），Z2 1.087。
  - 第 12 窗：O2 ×1.01，接受 3 步（8.0e−5..6.8e−4），Z2 0.872。两窗终点离 zeta 的 RMS 都 ≤ 0.004。
- 判读（按登记的规则）：
  - RH-B1、RH-B2 都成立时，登记要求用扰动曲线区分"可行集很薄"和"搜索方法卡住"。
  - ε = 0.01 时第 4 窗 N_off = 0，第 12 窗只有 1 对；ε = 0.03 时只有 5–13 对，谈不上"大量"。按规则归为"搜索方法可能卡住"。
  - C2CP 的试跑也指向同一点（在 zeta 处是确定性计算，正式运行的第 4 窗结果相同）：
    - 第 4 窗沿 O2 梯度的一阶相撞步长是 4.3e−3，随机方向是 6.5–9.3e−3，只差约 1.7 倍。
    - 约束爬坡接受的第一步 4.0e−3 离相撞只差约 5%。
    - 之后拒绝式搜索贴着墙一直缩步长，不会沿边界滑动。
  - 所以 RH-B2、RH-B3 虽然形式上成立，不能当作"模型 RH 压制同步"的证据；讨论里已收回"约束爬坡是最干净的正面结果"。
  - 公平的检验是投影梯度的约束爬坡，尚未登记。
  - 不受影响的事实：zeta 在模型 RH 类里，其余构型都远离它；RH 类在随机方向上厚约 0.01–0.03；不加约束的同步总伴随离开 RH 类（相关，不是因果）。

### RHO 结果（2026-12-15；rs_rho.py → rho_399.txt/.npz，290 s；判读用 rho_analysis.py）
- RHO-1 对：Haar ρ_+ 在 h = 0.005、0.01、0.02 三处一致。
  - K = 391：0.4202、0.4211、0.4202，标准误 0.0020、0.0018、0.0016。
  - K = 399：0.4205、0.4199、0.4199，标准误同量级。
- RHO-2 部分不对：
  - zeta 在 24 个窗口（K = 387–410）上 ρ_+ ∈ [0.3652, 0.4071]，均值 0.3831，标准差 0.0114。
  - 实质部分成立：24 个全部比 Haar 值 0.4203 低至少 0.0132。
  - 区间部分不对：3 个窗口（0.4040、0.4003、0.4071）超出登记区间 0.36–0.40。
  - 下穿占比 0.181–0.203；主和模型 N_off 1–8；D 全为 0。
- RHO-3 部分不对：
  - 对：ε ≤ 0.01 时与 zeta 相差 ≤ 0.0011；ε = 1 两次的平均 0.4029。
  - 不对：14 个构型上 ρ_+ 与 N_off 的 Spearman 相关 0.681（p = 0.007），略低于登记门槛 0.7。
  - 各 ε 的 ρ_+：≤ 0.01 为 0.380–0.381；0.03 为 0.376、0.383；0.1 为 0.383、0.384；0.3 为 0.386、0.389；1.0 为 0.402、0.404。
- RHO-4 不对：荷 2 终点 M_4 的中位数与随机 a 的中位数之比，第 4 窗 1.02、第 12 窗 0.90，登记要求 ≥ 1.5。荷 2 同步没有体现在去趋势辐角的 8 次谐波上。
- RHO-5 对：zeta 以及 C2RH 的 rh、rhfine 终点，M_4 与随机 a 中位数之比为 0.95–0.98。
- 描述：
  - needle 的 M_1–M_4 明显偏高：0.083–0.084、0.066、0.052–0.058、0.049–0.050；其余构型在 0.027–0.062。needle 的 ρ_+ 为 0.375、0.368，也低于 Haar 值。
  - 随机 a、起点、能量终点、荷 2 终点的 ρ_+ 为 0.397–0.439，与 Haar 值相符。
  - C2RH 不加约束的终点 ρ_+ 为 0.382、0.400（N_off 191、180）。
- 判读：
  - ζ 的 ρ_+ 偏低是结构性的：24 窗全部低于 Haar 值，平均低 0.037，约 3 个窗间标准差；构型离开 RH 类时 ρ_+ 往 Haar 值回升，ε = 1 时仍未到达。
  - needle 同样偏低（约 0.37），但它的窗口不在 K 与 t 耦合的区域。[推导] needle 的 F 是 zeta 主和在高度 u = t − τ₀ ∈ [c_N K, c_N K + l] 处的值，|u| < 2πK，所以 F ≈ ζ(1/2 + iu) − K^{1/2−iu}/(1/2 − iu) + O(K^{−1/2})（Euler–Maclaurin）。
  - 所以"偏差只能来自 K 与 t 的耦合"不完全对。[判断] 更一般的说法：窗口里的 F 接近一个满足 RH 的 L 函数时，右侧零点偏少；接近的方式可以是直接接近（needle），也可以是经近似函数方程接近（ζ）。
  - 对方 (b) 的机制，即荷 2 同步体现在去趋势辐角的共振谐波上，在 M_4 这个统计量上没有得到支持。

### 注册：逐驼峰检验 PH（2026-12-15；对方提出的机制检验；小程序，用户说小程序直接跑）
- 机制（对方的推导）：设 a_γ := ∂O2/∂γ，即 O2 对实零点位置的偏导。驼峰 k 夹在相邻实零点 γ_k < γ_{k+1} 之间。只保留这两个零点时，沿 O2 梯度方向驼峰合拢当且仅当
  a_k/|Z′(γ_k)| > a_{k+1}/|Z′(γ_{k+1})|，两种符号的驼峰判据相同。
- 设置（rs_c2ph.py，共享代码同 C2RH；zeta，含 C0 项；K0 = 399 第 4、12 窗）：
  - a_γ 由 obj_grad2 的同一套中间量求出：a_γ = Σ_j κ_j · 2Re(conj(C₂) ∂C₂/∂x)，实零点处 y = 0。
  - 实际方向：沿 O2 梯度（尾部 RMS 归一），看 dZ/ds 在驼峰极值点的符号，与 C2CP 相同（合拢 ⟺ −m_k · dZ/ds > 0）。
  - 预言一：两零点判据。预言二（只作描述）：a_k > a_{k+1}，即忽略 |Z′| 的不对称、相当于 V″ < 0。
- 预测：
  - PH-1（对方给的门槛）：两窗最浅 1% 的驼峰上，两零点判据与实际方向的符合率 ≥ 0.8。
  - PH-2：两窗全部驼峰上的符合率 ≥ 0.65。
- 判读：
  - PH-1 成立：对方的线性响应机制在最浅驼峰上成立。
  - 只有 PH-2 成立：机制大体对，但浅驼峰处还有别的贡献。
  - 都不成立：非相邻零点的贡献占主导，两零点近似不够。

### PH 结果（2026-12-15；rs_c2ph.py → c2ph_399_4.txt/.npz、c2ph_399_12.txt/.npz；各 3 s）
- 核对：两窗实零点与网格变号一一对应（3729、3815 个，最大位移 7.8e−5、2.1e−4）。
- 沿 O2 梯度实际合拢的比例：
  - 第 4 窗：全部驼峰 0.502，最浅 1%（37 个）0.649；与 C2CP 一致。
  - 第 12 窗：全部驼峰 0.489，最浅 1%（38 个）0.447。
- PH-1 不对：最浅 1% 上两零点判据的符合率，第 4 窗 0.541、第 12 窗 0.579，登记门槛 0.8。
- PH-2 不对：全部驼峰上的符合率 0.545、0.538，登记门槛 0.65。
- 描述：
  - 预言二（a_k > a_{k+1}）的符合率：第 4 窗最浅 1% 0.541、全部 0.546；第 12 窗 0.553、0.528。
  - 按相邻零点间距分组，间距 ≤ 25%、50%、75% 分位的驼峰，符合率：第 4 窗 0.570、0.550、0.544；第 12 窗 0.541、0.531、0.544。
- 判读（按登记）：两条都不成立，归为"非相邻零点的贡献占主导，两零点近似不够"。
  - 全部驼峰上的符合率略高于 0.5，约高 5 个标准误，但离"机制正确"差得远。
  - 核 K(t, t′) = Σ_p ∂_pZ(t) ∂_pZ(t′) 的宽度与零点间距同量级，而 a_γ 在相邻零点之间变化剧烈（V_J 以频率 L ≈ 2θ′ 振荡），所以一个驼峰处的 dZ/ds 由好几个零点共同决定。
  - 第 12 窗最浅驼峰的实际合拢比例只有 0.447：梯度没有系统地偏向合拢浅驼峰；第 4 窗的 0.649 在 37 个样本的涨落之内（标准差约 0.08）。

### 注册：投影梯度的约束爬坡 PROJ（2026-12-15；设计含对方的六处修改；排在 C2CP 之后自动跑）
- 问题：C2RH 的约束爬坡用的是拒绝式搜索，贴墙后只会缩步长。C2CP 和 PH 都显示，那次的停滞主要是搜索方法造成的。这里换成贴着 RH 类边界滑动的投影梯度，检验模型 RH 是否压制荷 2 同步。
- 设置（rs_c2proj.py，共享代码同 C2RH；从 zeta 出发；K0 = 399 第 4、12 窗；最多 300 步）：
  - 目标步 Δ₀ = s·ĝ，ĝ 为尾部相位上按 RMS 归一的 O2 梯度。
  - 驼峰 k：相邻实零点之间 |Z| 在网格上的极值 m_k。深度梯度 ∇m_k = (−2 Im(e^{iθ} f_p)(t_k))_p，f_p = Σ_{p|n} b_n n^{−it}。
  - 活动集 A 由三部分组成，反复补充直到不变（至多 6 轮）：
    - 最浅的 5 个驼峰，作为固定约束，其中包括第 12 窗那个极浅的零点对；
    - 沿当前方向按一阶估计、κ = 3 步之内会相撞的驼峰；
    - 按投影后的方向重新检查时新增的受威胁驼峰。
  - 约束：sign(m_k)(m_k + ∇m_k·Δ) ≥ η|m_k|，η = 1/2。二次规划 min ‖Δ − Δ₀‖² 用对偶形式求解（非负约束的二次问题，L-BFGS-B）。
  - 接受条件：计数检查通过、O2 上升、N_off ≤ N_off(zeta)（严格）。
  - 被拒时的处理：
    - 因 N_off 被拒：把这一步里相对变浅最多的 10 个驼峰补进活动集，重新投影，最多重试 2 次；仍被拒才把 s 乘 0.7。
    - O2 不升：s 乘 0.7。
  - 步长：接受后 s 乘 1.2，上限 0.6；s < 1e−5 时以 0.003 重启。停止规则同 C2。
  - 记录：每 10 步记一次 |A|、O2、N_off。终点记录 KKT 量：|A|、正乘子个数、投影后步长与目标步长之比、投影方向与 ĝ 的夹角余弦。终点读数同 C2RH。
- 预测：
  - PROJ-A（对方在跑之前写下的预测）：活动集保持很小，几个到十来个驼峰；两窗终点 Z2 都高于 99.9% 分位 1.538，并且 N_off = N_off(zeta)。
  - PROJ-B（我的预测，把握低）：两窗终点活动集都 ≥ 20，并且至少有一窗终点 Z2 ≤ 1.538。
  - 两者在终点 Z2 的条件上互斥。
- 判读：
  - 两窗 Z2 都爬过 1.538，且始终保持 N_off：模型 RH 在 M 里不压制荷 2 同步，(D) 在 RH 类里仍只能靠大小。
  - 爬不过 1.538，并且终点 KKT 显示活动集大、投影后步长接近 0：RH 类在同步方向上确实窄。之后再做 κ = 2、5 的敏感性检查。

### C2CP 结果（2026-12-15；rs_c2cp.py → c2cp_399_4.txt/.npz、c2cp_399_12.txt/.npz；299 s、322 s；第 4 窗的 CP 部分与试跑完全相同）
- CP，在 zeta 处，沿 O2 梯度与 4 个随机方向：
  - 第 4 窗：
    - 梯度方向 s_c^min = 4.26e−3，撞的是第 3 浅的驼峰，|m| = 9.9e−3。
    - 随机方向 6.5e−3、6.5e−3、8.0e−3、9.3e−3，中位数 7.3e−3。
    - 最浅 1% 中被推向相撞的比例：梯度 0.649，随机 0.30–0.54。
  - 第 12 窗：
    - 窗内最浅的驼峰 |m| = 4.7e−4，就是 ε = 0.001 时被推离的那个极浅零点对。
    - 梯度方向 s_c^min = 1.0e−3，撞的就是它。
    - 随机方向 3.5e−4、5.3e−4、4.9e−3、1.5e−2，中位数 2.7e−3。
    - 最浅 1% 中被推向相撞的比例：梯度 0.447，随机 0.37–0.55。
- 对照登记：
  - CP-1 不对：两窗分别为 4.3e−3、1.0e−3，登记门槛 ≤ 1e−4。
  - CP-2 对：撞上的驼峰排名为第 3 浅和最浅。
  - CP-3 不对：0.649、0.447，登记门槛 ≥ 0.7。
  - CP-4 不对：随机方向的中位数只是梯度方向的 1.7 倍、2.7 倍，登记门槛 30 倍。
  - CP-V 对：走 0.5 倍时 N_off = 0；走 2 倍时 N_off 为 3、1。
- TOL-1 对（放宽到 N_off ≤ 2，细步长）：
  - 第 4 窗：O2 ×1.11，60 步接受 5 步，终点 Z2 1.097；第 9 步就用完了 2 对余量。
  - 第 12 窗：O2 ×1.11，接受 7 步，终点 Z2 0.912；第 8 步用完余量。
- 判读：
  - 梯度并不专门推最浅的零点对相撞：相撞步长只比随机方向小 1.7–2.7 倍，这部分可以由梯度方向整体上 |dZ/ds| 更大解释（第 4 窗驼峰处中位数 1.11 对随机 0.73–0.85）。合拢比例也没有一致的偏向。
  - 约束爬坡（严格或放宽到 2 对）的停滞，来自拒绝式搜索贴墙后只会缩步长。所以 C2RH 的 RH-B2、RH-B3 不能当作"模型 RH 压制同步"的证据。
  - 公平的检验是 PROJ（投影梯度），已登记，正在运行。

### 注册：右侧零点的深度、Θ mod π 直方图、Kac–Rice、Littlewood 恒等式 DEP（2026-12-15；小程序，直接跑）
- 来源：对方两条消息里可以直接检验的几项。
  - H_depth（对方）：RH 对右侧零点的作用是在 δω ≈ 1 处截断深度分布的尾部。ω_j 是局部背景斜率，浅层的密度不变。
  - 回退相位（对方）：在 ζ 上，回退区间的 Θ mod π 集中在 π/2 附近。
  - Kac–Rice（对方）：在"Haar 分布的 (F, F′) 加上与之独立、均匀的 Θ mod π"这个模型下，n_↓ = (1/π) E_H[(θ′ + Re F′/F)_−]。
  - Littlewood（对方）：对任意构型有 (1/2π)∫ log|f(1/2+it)| dt = Σ_{右侧} δ_j。在 RH 类里又有 Σ_{右侧} δ_j = −(1/2π)∫ log|2cos Θ| dt，两者都差边界项。
- 设置（rs_depth.py，窗口与算法同 TD、RHO，主和模型，不含 C0）：
  - 构型：K0 = 399 第 4、12 窗的 zeta、needle、4 个随机 a。
  - 右侧零点：在 Im t = 0、−0.05、…、−1.3 各条线上，从 |f| 的局部极小出发做牛顿迭代，去重后用辐角原理的 N_F^+ 核对完整性。
  - 对每个右侧零点：δ_j = −Im t_j；ω_j = θ′(Re t_j) + Im(f″/(2f′))(t_j)，即去掉这个零点以后 arg E 的背景斜率；统计 δ log K 与 δω 的分布。
  - Θ 直方图：网格上取 Θ mod π，以 (Θ′)_− 加权，16 格。R := 落在 |Θ mod π − π/2| < π/8 内的权重占比，均匀时为 1/4。
  - Kac–Rice：在环面上抽 200000 次 Haar 样本，算 (1/π) E[(θ′ + Re P′/P)_−] 乘以区间长，与随机 a 实测的 N_↓ 比较。
  - Littlewood：L₁ := (1/2π)∫ log|f|，L₂ := −(1/2π)∫ log|2cos Θ|，都在网格上积分，与 Σ δ_j 比较。
- 预测：
  - DEP-1（Littlewood 第一式，精确恒等式，用来核对找零点的完整性）：每个构型 |L₁ − Σδ_j| ≤ 3% · Σδ_j，并且找到的右侧零点数等于 N_F^+。
  - DEP-2（RH 类里的第二式）：zeta 两窗 |L₂ − Σδ_j| ≤ 5% · Σδ_j。随机 a 的差 Σδ_j − L₂ 是线外零点的深度和，只作描述。
  - DEP-3（对方的 P1）：δ log K ≤ 0.5 的右侧零点占 NF_REF 的比例，zeta 落在随机 a 的均值 ± 2 个标准差之内。
  - DEP-4（对方的 P2）：每窗 δω > 1 的右侧零点数，随机 a 的均值减 zeta 约 69，在 40–100 之间；并且 zeta 中 δω > 1 的不超过其右侧零点的 10%。
  - DEP-5（对方）：zeta 的 R ≥ 0.35；随机 a 的 R 在 0.20–0.30。
  - DEP-6（对方的 Kac–Rice）：Haar 预测的每窗下穿数，与随机 a 实测的均值相差不超过 15%。随机 a 的实测：第 4 窗 295–321，第 12 窗 312–351。
- 判读：
  - DEP-3、DEP-4 成立：支持 H_depth，即 RH 只截掉深层尾部。
  - DEP-5 成立、DEP-6 成立：ζ 的不典型主要在回退落在水平线附近这一点上，Kac–Rice 的独立性假设对 ζ 失效。
  - DEP-1 不成立：找零点不完整，DEP-3、DEP-4 作废。

### DEP 结果（2026-12-15；rs_depth.py → depth_399.txt/.npz，154 s，单线程）
- DEP-1 对：
  - 12 个构型找到的右侧零点数都等于 N_F^+（zeta 707、723；needle 698、700；随机 a 739–807）。
  - Σδ_j 与 L₁ 的相对差都 ≤ 0.5%。例如 zeta 第 4 窗 65.466 对 65.366，第 12 窗 68.480 对 68.716。
- DEP-2 对：zeta 的 L₂ 与 Σδ_j 相差 0.3%（第 4 窗 65.286 对 65.466，第 12 窗 68.268 对 68.480）。
  - 也就是说，在 RH 类里恒等式 Σ_{右侧} δ_j = −(1/2π)∫ log|2cos Θ| dt 精确到边界项。
  - 随机 a 的 L₂ 只有 −2.2 到 5.5，与 Σδ_j ≈ 69–75 的差就是线外零点的深度和。needle 的 L₂ 为 7.0、−3.9，Σδ_j 为 17.0、17.5。
- DEP-3 部分不对（δ log K ≤ 0.5 的右侧零点占 NF_REF 的比例）：
  - 第 4 窗对：zeta 0.1994；随机 a 0.1908–0.1989，均值 0.1951，标准差 0.0037。
  - 第 12 窗不对：zeta 0.1938；随机 a 0.2059–0.2211，均值 0.2123，标准差 0.0077；zeta 低约 2.4 个标准差。
- DEP-4 不对：δω > 1 的右侧零点数，zeta 为 8、6，随机 a 为 3–9（两窗均值 5.75、5.5）。
  - 差额不在 δω > 1 的尾部：两类构型中都只有约 1% 的右侧零点满足 δω > 1。
  - 后半句成立：zeta 的 δω > 1 比例是 1.1%、0.8%。
  - 差额实际落在中间深度。第 4 窗按 δ log K 分格，[0.5, 0.75) 中 zeta 132、随机 a 均值 169；[0.75, 1) 中 zeta 91、随机 a 均值 123；合计少约 69，正好等于总差额（707 对约 760）。
  - 第 12 窗的差额落在 [0.25, 0.75)，约少 76；而 [1, 1.5) 中 zeta 反而多（116 对 97.5）。
  - 按 δω 看，第 4 窗 zeta 在 [0.25, 0.5) 少约 44、在 [0.5, 0.75) 少约 27，在 [0, 0.25) 多约 12。
- DEP-5 对，而且很强：(Θ′)_− 加权的 Θ mod π 分布，zeta 的 R = 0.507、0.506（均匀时为 0.25）。
  - 中间两格各占约 0.14，两端各约 0.015。
  - 随机 a 的 R 在 0.242–0.267，needle 为 0.284、0.258。
- DEP-6 对：
  - Haar 下 Kac–Rice 预测每窗下穿数：第 4 窗 301.5 ± 5.6，第 12 窗 308.8 ± 5.8；随机 a 实测均值 304.5、324（差 1%、5%）。
  - Haar 预测的全部线上零点数 2772、2828，与随机 a 实测的 2780–2903 相符。
  - zeta 的下穿数 699、718，约为 Haar 预测的 2.3 倍。
- 判读：
  - H_depth 不成立。局部回退条件 δω < 1 对约 99% 的右侧零点成立，zeta、随机 a、needle 都一样，所以它不是 RH 特有的约束。
  - [判断] RH 的逐零点作用在相位上，不在深度上：在 RH 类里，每个右侧零点引起的回退都必须跨过一条水平线 π/2 (mod π)。
    - DEP-5 显示 zeta 的回退几乎都以水平线为中心。
    - 随机 a 的回退相对水平线是随机放置的，跨不过去的那些右侧零点改由线外零点对抵账，因此下穿数只有 Kac–Rice 的独立值。
  - 单零点局部模型中，回退的 Θ 跌幅 D(ωδ) = 2[arccos √(ωδ) − √(ωδ(1 − ωδ))] 随 ωδ 增大而减小。ωδ 在 0.25–0.75 时跌幅只有 1.2 到 0.2 弧度，必须精确对准才跨得过水平线。zeta 正是在这一段右侧零点偏少，与这个图像一致。
  - 由 DEP-2，在 RH 类里右侧零点的深度和等于 −(1/2π)∫ log|2cos Θ|。它为正，正好对应 Θ 在水平线附近停留得更多。

### 注册：回退跨线检验 ST（2026-12-15；H_phase 的逐零点检验，对方加了两项；小程序，直接跑）
- 假设 H_phase：在 RH 类里，每个右侧零点引起的回退都跨过一条水平线 π/2 (mod π)；随机 a 的回退相对水平线随机放置。
- 先补一个已算的数（用 DEP 存的逐零点数据，跑前已知，只作背景）：
  - 单零点局部模型的 Σ_j D(x_j)/π：随机 a 为 270–302；实测下穿数 295–351；Kac–Rice 为 301.5、308.8。
  - ζ 为 265.5、267.3，实测下穿数 699、718。
- 设置（rs_straddle.py；数据取自 depth_399.npz 的右侧零点 t_j 与 ω_j；构型为第 4、12 窗的 zeta、needle、4 个随机 a）：
  - 对每个右侧零点，在 Re t_j ± max(10δ_j, 0.02) 上取 401 点的细网格，直接求和算 f、f′，得到 Θ′ = θ′ + Im(f′/f)。
  - 取离 Re t_j 最近的 {Θ′ < 0} 连通段作为它的回退区间 [τ_a, τ_b]；沿细网格连续地求 Θ = θ + arg f。
  - 记 Θ_max = Θ(τ_a)、Θ_min = Θ(τ_b)、D_obs = Θ_max − Θ_min。
  - 跨线：ℓ := 不超过 Θ_max 的最大水平线（π/2 + kπ），若 ℓ > Θ_min 则算跨线；相对位置 u := (Θ_max − ℓ)/D_obs。
  - 共用同一回退区间的右侧零点记为多极点组。
- 预测：
  - ST-1：
    - zeta 两窗有回退区间的右侧零点中，跨线的比例 ≥ 0.95。
    - 随机 a 的跨线比例与 ⟨D_obs/π⟩ 相差 ≤ 0.05（随机放置）。
  - ST-2（对方）：zeta 的 u 集中在 1/2 附近，u ∈ [0.25, 0.75] 的比例 ≥ 0.7（随机放置时为 0.5）。
  - ST-3（对方）：随机 a 的 Σ_j D_obs/π 与实测下穿数相差 ≤ 10%。
  - ST-4（对方的 P-a）：δ log K < 0.25 的浅层右侧零点，zeta 的平均 D_obs/π ≥ 0.9，并且不低于随机 a 同一格的平均值。
  - ST-5（对方的 P-b）：第 12 窗 δ log K ∈ [1, 1.5) 一格中，zeta 落在多极点组里的比例高于随机 a。
- 判读：
  - ST-1、ST-2 成立：H_phase 在逐零点的层面成立，RH 的作用是让回退对准水平线。
  - ST-3 不成立：单零点局部模型不足以给出下穿数，多极点修正不小。
  - ST-4、ST-5 用来检验对方的"重新分配"图像。

### ST 结果（2026-12-15；rs_straddle.py → straddle_399.txt/.npz，115 s，单线程）
- 完整性：
  - zeta 和随机 a 的右侧零点几乎都找到了回退区间（只有两个随机 a 构型各缺 1 个），只有 1 个区间碰到细网格边界。
  - 共用同一回退区间的多极点组，12 个构型里一个都没有。
- ST-1 对：
  - zeta 跨线的比例为 0.989、0.993，按 δ log K 分格各格都是 0.97–1.00（[1.5, 2) 格为 0.90，n = 10）。
  - 随机 a 的跨线比例 0.387–0.437，与各自的 ⟨D_obs/π⟩（0.381–0.396）相差 0.001–0.041，符合随机放置。
- ST-2 不对（但方向对）：
  - zeta 的 u 落在 [0.25, 0.75] 的比例为 0.680、0.632，登记门槛 0.7。
  - 随机 a 为 0.428–0.496。zeta 的 u 直方图呈钟形，中心在 1/2，但较宽：第 4 窗为 34, 48, 86, 86, 91, 106, 98, 80, 45, 25。
- ST-3 对：随机 a 的 Σ_组 D_obs/π 与实测下穿数相差 −9.3% 到 +0.5%，例如 297.3 对 298、292.9 对 321、319.6 对 318。
- ST-4 不对（对方的 P-a）：
  - δ log K < 0.25 的浅层右侧零点，zeta 的平均 D_obs/π 为 0.676、0.690，随机 a 为 0.666–0.695，两者一样，都远低于 0.9。
  - 浅层零点跨线的比例：zeta 0.99、1.00，随机 a 0.69–0.75。
- ST-5 不对（对方的 P-b）：一个多极点组都没有，zeta 第 12 窗 [1, 1.5) 一格里的 116 个零点各有自己的回退区间。
- 描述：
  - zeta 回退的平均跌幅 D_obs/π 为 0.400、0.393，与随机 a（0.381–0.396）几乎相同；单零点模型的 D(x)/π 比实测低约 0.02。
  - 随机 a 跨线的比例随深度下降：浅层约 0.72，中层约 0.46、0.31、0.2，到 [1, 1.5) 一格只有约 0.1。zeta 在每一格都约为 1。
  - needle 跨线的比例为 0.80、0.68：浅层 0.84、0.75，深层为 0。
- 判读：
  - H_phase 在逐零点层面成立：zeta 的回退跌幅分布与随机 a 相同，差别只在对准，几乎每个回退都跨过一条水平线，深层那些跌幅只有约 0.1π 的回退也不例外。
  - 随机 a 的回退相对水平线随机放置，它的下穿数就是 Σ D_obs/π。
  - 对方的"重新分配"图像（P-a、P-b）不成立。中间深度少零点的原因仍未找到。

### PROJ 结果（2026-12-15；rs_c2proj.py → c2proj_399_{4,12}.txt/.npz；第 4 窗 1414 s，第 12 窗 841 s，串行，2 线程）
- 第 4 窗：O2 0.00285 → 0.00703（×2.47）。60 步只接受 8 步，157 次因 N_off 被拒，重启 2 次，按停止规则收敛。
  - 终点 Z2 1.513，N_off 0，计数对。
  - 终点 KKT（s = 1e−3）：活动集 30，正乘子 19，|D|/|D₀| = 0.621，cos(D, D₀) = 0.767。
- 第 12 窗：O2 0.00275 → 0.00558（×2.03）。只接受 4 步，全在前 10 步；168 次因 N_off 被拒。
  - 终点 Z2 1.171，N_off 0，计数对。
  - 终点 KKT：活动集 12，正乘子 3，|D|/|D₀| = 0.831，cos(D, D₀) = 0.910。
- 对照登记：
  - PROJ-A（对方）不对：两窗终点 Z2 都低于 99.9% 分位 1.538。
  - PROJ-B（我）不对：Z2 的条件成立（两窗都 ≤ 1.538），活动集的条件在第 12 窗不成立（终点 12 < 20）。
- 判读：
  - 两条登记的判读都用不上。终点的投影步长还有目标步长的 62%、83%，方向与梯度的夹角余弦 0.77、0.91，所以终点不是约束最优点。
  - 爬坡停下的原因是每一步都因 N_off 被拒，连 s ≈ 2e−5 的步也被拒。
  - [判断] 原因在约束设计：下限 η|m_k| 每步按当前深度重设，n 步之后一个驼峰可以缩到起点深度的 ηⁿ。最浅的驼峰缩到网格分辨不出时，任何一步都会让计数看到一对线外零点。这个诊断在 PROJ2 开头用上一轮终点直接检查。
  - 结论：和 C2RH 一样，这是搜索停滞，不是"RH 类在同步方向上窄"的证据。PROJ 回答不了模型 RH 是否压制荷 2 同步。改成钉在起点深度的下限后重跑（PROJ2，双方已同意）。

### 登记：三零点间距检验 GUE（2026-12-15；对方的 H_GUE；用户睡前说可以先自己看，所以只做小检验）
- 问题：DEP-4 里 zeta 的右侧零点在中间深度偏少（第 4 窗按 δω：[0.25, 0.5) 少约 44，[0.5, 0.75) 少约 27，[0, 0.25) 多约 12）。对方提出原因是 zeta 零点的能级排斥：每个跨线回退带来三个相邻线上零点（上穿、下穿、上穿），两个间距同时很小的构型被压制。
- 对象：K0 = 399 第 4、12 窗，zeta、needle、随机 a 各 4 个，与 DEP、ST 同一批构型；主和模型，不含 C0。
- 数据：右侧零点 (Re t_j, Im t_j, ω_j) 取自 depth_399.npz；线上零点从网格变号加 Newton 重新求出。
- 归一化：平均间距 s̄ = π/θ′(t)，取窗中心的 θ′。
- 量（rs_gue.py）：
  - 局部细网格：每个右侧零点取 [τ_a − 0.8, τ_b + 0.8]，加上零点两侧 ±12δ 和 ±0.05 的两层加密；Θ = θ + arg f 沿网格连续延拓，回退区间按 ST 的办法重新定位。
  - 实际三零点：对跨线的回退，在实际水平线 ℓ = π/2 + kπ 上求 Θ = ℓ 的三个交点：τ_a 之前最近的一个、回退区间内的一个、τ_b 之后最近的一个。记 s₁ = (z₂ − z₁)/s̄，s₂ = (z₃ − z₂)/s̄。
  - 规范三零点：对每个右侧零点（跨不跨线都算），把水平线放在回退正中，ℓ_c = (Θ_max + Θ_min)/2，同样求三个交点，记 σ₁、σ₂。它只取决于零点附近 Θ 的形状，zeta 与随机 a 可以直接比较。
  - [推导] 单零点局部模型 Θ = ω(t − a) − arctan((t − a)/δ) + 常数 里，σ₁ = σ₂ = (arctan v₀/π)(θ′/ω)，v₀ > 0 满足 x v₀ = arctan v₀，x = ωδ。它随 x 单调减：x → 0 时趋于 θ′/(2ω)，x → 1 时趋于 0。
- 预测（对方的 G1、G2，判读阈值是我加的）：
  - G1：按规范间距分成 R_small = {σ₁ < 0.5 且 σ₂ < 0.5} 和其余部分。
    - (i) zeta 相对随机 a 均值的相对缺额 1 − zeta/随机，在 R_small 里至少是其余部分的 2 倍。如果其余部分的缺额 ≤ 0，就要求 R_small 的缺额超过随机 a 的 2 个标准差。
    - (ii) 在 R_small 内按 x = δω 分格（[0, 0.25)、[0.25, 0.5)、[0.5, 0.75)、[0.75, 1)），zeta/随机 的比值不再呈现原来的非单调形状：随机 a 均值 ≥ 20 的格里，比值的极差 ≤ 0.15。
    - 两窗都满足 (i)、(ii) 算 G1 成立。
  - G2：在 x ∈ [0.75, 1) 一格里，zeta 右侧零点的 ω/θ′ 中位数低于 8 个随机 a 构型中每一个的同格中位数。两窗都满足算成立。
- 预测（我的，把握低）：
  - G1 (i) 成立，(ii) 不成立，所以 G1 整体不成立。理由：按上面的推导，规范间距主要由 x 和 ω/θ′ 决定，x 越大间距越小。如果缺额只由间距决定，最紧的 [0.75, 1) 应该缺得最多，而 DEP-4 里它几乎不缺。
  - G2 不成立：两窗里至少有一窗，zeta 的同格中位数落在 8 个随机 a 的范围之内。
- 附带读数：
  - 全部线上零点的最近邻间距分布（各构型用自己的平均间距归一），s < 0.25、s < 0.5 的比例，以及相邻两个间距都 < 0.5 的比例；对照 CUE（N = 100，400 个矩阵）的模拟值和 GUE surmise p(s) = (32/π²)s²e^{−4s²/π}。
  - zeta 实际三零点与规范三零点的差，即 u 偏离 1/2 的影响。
  - 每个 x 格的 zeta/随机 比值，以及 x 格 × 规范间距格的二维表。

### 登记：内函数表示的核对 BL（2026-12-15；对方第一节的分解和局部化检验）
- 对象：K0 = 399 第 4 窗 zeta，主和模型。子窗口取窗中心两侧各 100（长 L_w = 200），权 w 为 C^∞ 鼓包 exp(−1/(1 − v²))，v = 2(t − c)/L_w。
- 零点：
  - 右侧零点取自 depth_399.npz。
  - 左侧零点在 Im t = 0.05, 0.10, …, 4.0 各条线上从 |f| 的局部极小出发做 Newton，按相对残差收敛判据接受，去重。
  - 横向范围是子窗口两侧各加 30。在同一个盒子里用辐角原理数一遍左、右零点，核对找全。
- 网格：步长 0.002。arg f 沿网格连续延拓时，δ < 0.01 的零点的辐角先解析地扣掉再加回，避免跳 2π。
- BL-1（恒等式）：
  - [命题，待核对] 对线上的 t，(arg f)′(t) = −½ log K + Σ_左 y_l/((t − a_l)² + y_l²) − Σ_右 δ_r/((t − a_r)² + δ_r²)，所以 Θ′ = θ′ − ½ log K + Σ_左 洛伦兹峰 − Σ_右 洛伦兹峰。
  - 检验：Θ′ 的直接值减去用找到的全部零点算出的右边。残差应当光滑，残差均值是盒外零点（主要是深度 > 4 的左侧零点）的贡献，量级 0.1 以下。
  - 判读：残差均值的绝对值 < 0.15，标准差 < 0.05，并且左侧零点只用到深度 2 时残差均值明显更大，算成立。
- BL-2（对方原样的截断检验）：
  - G_m = ∫ X^{2it} e^{−2imΘ(t)} w(t) dt，取 J₀ = log X/log K = 2 和 4.7，m = 1, …, ⌈2J₀⌉ + 2。
  - 重建：保留显式因子 e^{−2imθ}K^{imt}（即 Θ_c = θ − ½t log K + Σ_保留 arg(t − w_j)），只保留离线 ≤ c/log K 的零点，c = 1, 2, 3，其余丢掉；常数相位取最优。
  - 对方的判读：c = 2 时 |G_m − G_m^{(c)}| ≤ 0.1|G_m| 就说明开放部分只由近线零点决定。
- BL-3（我的改法）：丢掉的零点换成子窗口上加权最小二乘拟合的线性相位 α + βt。报告残差相位的加权标准差 σ_c，以及 |G_m − G_m^{(c)}|/∫w。c = 1, 2, 3, 5, 8 以及全部找到的零点。
- 预测（我的）：
  - BL-1 成立。
  - BL-2 不成立：c = 1, 2, 3 时，在共振谐波附近 |G_m − G_m^{(c)}| 与 |G_m| 同量级或更大。
    - [推导] 线上 B_z、B_p 的辐角平均斜率是 −2πn_L、−2πn_R，n 是对应一侧全部零点的密度。所以积的谱集中在漂移频率附近，不在 0 附近。截断丢掉的漂移是 π(n_L^丢 − n_R^丢)；在 G_m 里乘上 2m，远大于 1/L_w，积分离开共振。
    - [推导] 共振谐波不在 m = 2J₀，而在 m* = log X/⟨Θ′⟩ = J₀/(1 − ρ₊)；zeta 的 ρ₊ ≈ 0.38，所以 m* ≈ 1.6J₀。
  - BL-3：c ≤ 3 时 σ_c ≥ 0.3 rad，所以对 m ≈ 7 的谐波 2mσ_c ≫ 1，|G − G^{(c)}| 仍与 |G| 同量级；要到 c ≥ 8 左右才能让误差降到 10% 以下。把握中等。
  - 附带读数：各 c 下拟合斜率 β_c 与 π(n_L^丢 − n_R^丢) 的比较；|G_m|/∫w 随 m 的变化，看峰在 m* 还是 2J₀。

### 登记：PROJ2，钉在起点深度的下限（2026-12-15；我提出，对方同意，并建议 η 取 0.5 和 0.2）
- 改动（rs_c2proj2.py，由 make_c2proj2.py 从 rs_c2proj.py 生成，其余不变）：
  - 约束改为 sign(m_k)(m_k + ∇m_k·Δ) ≥ η|m_k(ζ)|，m_k(ζ) 是起点 zeta 处第 k 个驼峰的值。RH 类里驼峰个数和符号不变，按序号对应。
  - "受威胁"的判据也改成相对这个下限：一阶估计下 κ = 3 步之内会低于 η|m_k(ζ)| 的驼峰进活动集。
  - 因 N_off 被拒时，补进活动集的是离下限最近的 10 个驼峰，按 sign(m_k(ζ))·Z/|m_k(ζ)| 排序。
  - 试探步的网格驼峰个数与起点不同时，按计数不符丢弃。
  - η = 0.5 和 0.2，各跑两窗，最多 300 步，停止规则不变。单进程 2 线程串行，顺序是 η = 0.5 的第 4、12 窗，再 η = 0.2 的第 4、12 窗。
  - 开头附带诊断：读上一轮 PROJ 的终点，报告 min_k sign(m_k)m_k/|m_k(ζ)|，以及比值 < 0.1、< 0.01 的驼峰个数。
  - 终点另记：全部驼峰的最小比值，以及低于 η 的驼峰个数。
- 判读（沿用 PROJ，对方建议不变）：
  - 两窗终点 Z2 都 > 1.538，且 N_off 不变：模型 RH 在 M 里不压制荷 2 同步。钉住的下限是 RH 类的保守内近似，所以这时结论更强。
  - 爬不过 1.538，且终点 KKT 的 |D|/|D₀| < 0.2、活动集大：在这个内近似里同步方向窄。但可能只是近似太保守（对方的提醒），要看 η = 0.2 是否明显更高。
  - 又是因 N_off 拒绝而停（|D|/|D₀| > 0.5）：搜索仍有问题，不作判读。
- 预测：
  - PROJ2-D（我，诊断）：上一轮两窗终点都有驼峰比值 < 0.1。
  - PROJ2-1（我，把握中等）：不再出现持续拒绝的停滞，第 20 步以后 N_off 拒绝次数少于步数的 30%。
  - PROJ2-2（我，把握低）：η = 0.2 时两窗终点 Z2 都 > 1.538；η = 0.5 时至少第 4 窗 > 1.538。
  - 对方没有写数值预测，只写了判读：爬过则结论更强，卡住可能只是近似太保守。

### PROJ2 结果（2026-12-15；rs_c2proj2.py → c2proj2_399_{4,12}_e{50,20}.txt/.npz；每次 175–238 s，单进程 2 线程串行）
- 诊断（PROJ2-D）：
  - 第 4 窗上一轮终点：3728 个驼峰里，113 个低于 zeta 处深度的一半，52 个低于 0.1 倍，10 个低于 0.01 倍。最浅的是第 416 个，只剩 2.3e−3 倍（zeta 处 |m| = 3.8e−2）。
  - 第 12 窗上一轮终点：网格上的驼峰少了两个（3812 个，zeta 处 3814 个），即至少有一对相邻实零点靠得比网格步长 0.004 还近，比值无法逐个计算。
  - PROJ2-D 成立，相对下限逐步累积缩小的诊断得到确认。
- 四次爬坡都在 60 步内按停止规则收敛，N_off 拒绝依次为 0、0、0、1 次，计数都对，终点 N_off = 0：

| η | 窗 | O2 倍数 | 终点 Z2 | KKT 活动集 | 正乘子 | \|D\|/\|D₀\| | 终点最小比值 m/m(ζ) |
|---|---|---|---|---|---|---|---|
| 0.5 | 4 | ×1.70 | 1.307 | 73 | 67 | 0.000 | 0.500 |
| 0.5 | 12 | ×1.58 | 1.112 | 76 | 67 | 0.007 | 0.500 |
| 0.2 | 4 | ×2.34 | 1.448 | 71 | 62 | 0.029 | 0.199 |
| 0.2 | 12 | ×2.06 | 1.225 | 70 | 66 | 0.000 | 0.200 |

  - 参照：
    - 上一轮相对下限的 PROJ（驼峰可以缩到接近 0）：第 4 窗 ×2.47、Z2 1.513，第 12 窗 ×2.03、Z2 1.171。
    - 起点 zeta 的 Z2 为 1.073、0.868。
    - 自由爬坡（C2RH，终点 N_off 192、182）的 Z2 为 2.150、2.357。
- 对照登记：
  - PROJ2-1 成立：停滞消失，没有持续的拒绝。
  - PROJ2-2 不成立：四次都没有越过 1.538，最高的是 η = 0.2 第 4 窗的 1.448。
- 判读（按登记的规则）：
  - 四个终点都是真正的一阶约束最优点：投影步长只有目标步长的 0–3%，约 70 个驼峰同时卡在下限上，其中 62–67 个乘子为正。这是第一次在 RH 类里得到干净的约束最优点。
  - 按规则：在这个内近似里，同步方向窄。
  - 关于对方"内近似可能太保守"的提醒：放宽 η 确实更高（第 4 窗 Z2 1.307 → 1.448，第 12 窗 1.112 → 1.225）。但下限几乎为 0 的上一轮也只到 1.513、1.171。三种越来越松的约束，两窗都停在 99.9% 分位之下；第 4 窗已经很接近分位（1.448–1.513 对 1.538）。
  - [判断] 在"从 zeta 出发、局部上升"这个范围里，模型 RH 把荷 2 同步限制在 Haar 尾部分位之下；不限制时，自由爬坡能到 Z2 ≈ 2.2–2.4。这支持"RH 类在同步方向上窄"，但只是弱形式：它限制的是从 zeta 出发能走多远，不是全局上界；第 4 窗的余量也很小。
  - 没做的：换起点（例如从 PROJ2 终点加随机扰动再爬），以及 PROJ 登记里写过的 κ = 2、5 敏感性检查。

### GUE 结果（2026-12-15；rs_gue.py → gue_399.txt/.npz，876 s，单线程；判读脚本 gue_analysis.py 在 scratchpad）
- 参照：GUE surmise 给出 P(s < 0.25) = 0.0161，P(s < 0.5) = 0.1120。CUE(100) × 400 给出 0.0168、0.1130，相邻两个间距都 < 0.5 的概率 0.0041。
- 全部线上零点的最近邻间距（各构型用自己的平均间距归一）：
  - zeta：P(s < 0.25) = 0.0119、0.0142；P(s < 0.5) = 0.101、0.106；相邻两个都 < 0.5 的比例 0.0043、0.0018。与 CUE 同量级，小间距端还要少一些。
  - 随机 a（留在线上的零点）：P(s < 0.25) = 0.034–0.043，P(s < 0.5) = 0.174–0.183，排斥弱得多。
  - needle：0.080–0.094、0.214–0.215。
- 按 x = δω 分格重现 DEP-4（zeta/随机 a 均值，格为 [0, 0.25)、[0.25, 0.5)、[0.5, 0.75)、[0.75, 1)）：第 4 窗 1.04、0.83、0.81、1.07；第 12 窗 0.93、0.79、0.96、1.25。
- 规范三零点：
  - R_small（σ₁、σ₂ 都 < 0.5）只占右侧零点的 3%：第 4 窗 zeta 20 个、随机 a 20.5 ± 2.9 个；第 12 窗 25、24.0 ± 2.9。zeta 在这里不缺。
  - 缺额都在其余部分：第 4 窗 650 对 678.8 ± 4.6，第 12 窗 652 对 720.8 ± 7.6。
  - 同一 x 格里，zeta 和随机 a 的规范跨度 σ₁ + σ₂ 中位数相同。例如 [0.25, 0.5) 格：第 4 窗 1.521 对 1.515–1.547，第 12 窗 1.520 对 1.519–1.542。
  - 按 σ_max 细分格时，两窗的缺额落在不同的格（第 4 窗 [0.6, 0.7)，第 12 窗 [0.7, 0.85)）。
  - [推导更正] 登记时我用局部模型估 σ ≈ 0.37θ′/ω（x = 0.5），默认了 ω ≈ θ′。实测 ω/θ′ 的中位数只有 0.57–0.65，所以规范间距多在 0.6–1.0 之间，R_small 很小。
- ω/θ′ 的中位数：每个 x 格里 zeta 与随机 a 都相同，相差 ≤ 0.016。[0.75, 1) 格：第 4 窗 zeta 0.641，随机 a 0.635–0.649；第 12 窗 zeta 0.627，随机 a 0.631–0.643。
- 对照登记：
  - G1 不成立。(i) R_small 的相对缺额（+0.024、−0.042）不比其余部分（+0.042、+0.095）大；(ii) R_small 太小，没有一格的随机 a 均值 ≥ 20，无法按 x 分格判读。
  - G2 不成立：第 12 窗成立，第 4 窗 zeta 的中位数落在随机 a 的范围之内。
  - 我的预测：G1 (i) 成立这半句错了，(ii) 无法判读；G2 不成立这条对了。
- 附带发现：
  - zeta 的实际三零点里很少有极小间距：P(s < 0.25) = 0.029、0.033，而随机 a 跨线回退的三零点是 0.056–0.085。两个间距都 < 0.5 的比例，zeta 为 0.015、0.009，随机 a 为 0–0.008。
  - 这来自水平线的位置。zeta 的 |u − 1/2| 平均为 0.19、0.20，随机 a 跨线回退为 0.24–0.26。
  - 也就是说，ST-2 看到的 u 集中在 1/2 附近，就是零点排斥在三零点上的表现。zeta 与随机 a 的回退形状（规范三零点）相同，差别只在水平线放在哪里。
- 判读：
  - H_GUE（缺额来自紧凑三零点被排斥）不成立。紧凑三零点只占 3%，zeta 在那里不缺；按 x 分格后，zeta 回退的形状和背景斜率 ω 都与随机 a 相同。
  - [判断] 中间深度的缺额不在单个回退的局部几何里，只能来自右侧零点的个数和排列这类非局部约束。
  - 零点排斥在局部的表现是对准的精度（u 集中在 1/2）。这在 ST 已经看到，这里把它和间距对上了。

### BL 结果（2026-12-15；rs_blaschke.py → blaschke_399.txt/.npz，22 s，单线程）
- 零点：盒子 [c₀ − 130, c₀ + 130] 里找到左侧零点 151 个（深度 ≤ 4）、右侧 91 个。辐角原理数出 151.000 和 91.000，找全了。
  - 密度：左 0.581、右 0.350（每单位 t），合计 0.931；log K/2π = 0.950，差的约 5 个应在深度 4 以下。右侧占全部的 0.368，与 ρ₊ 一致。
  - 子窗口上 ⟨Θ′⟩ = 3.593 = 0.602 log K。
- BL-1 成立：Θ′ 减去 θ′ − ½ log K + Σ_左 洛伦兹峰 − Σ_右 洛伦兹峰，残差均值 +0.052、标准差 0.042、最大 0.20。左侧只用到深度 2 时，均值 +0.079、标准差 0.064。残差均值与深度 4 以下约 5 个零点的平均贡献 π × 5/260 ≈ 0.06 相符。
- BL-2、BL-3 无法判读，检验无效：
  - 用找到的全部零点重建，去掉线性拟合后残差相位的加权标准差仍有 σ = 0.41 rad。它来自盒子外零点（横向 30 以外、深度 4 以下）的尾巴。
  - 于是基线本身就复现不了 G_m：|G − G^{(全部)}|/W 与 |G|/W 同量级，都在 0.01–0.05。c = 1、2、3 的误差也是这个量级，但这不能算证据。
  - 各截断的 σ_c：c = 1、2、3、5、8 依次为 4.95、2.48、2.12、1.41、0.93 rad。
  - 丢掉部分的拟合斜率减去基线斜率 0.059 后，与 π(n_L^丢 − n_R^丢) 大致相符：c = 1 为 0.606 对 0.568，c = 3 为 0.257 对 0.254，c = 5 为 0.134 对 0.121，c = 8 为 0.101 对 0.085。
- |G_m|/W 随 m 没有峰。J₀ = 4.7 时 m* = 7.81、2J₀ = 9.4，m = 1…12 的 |G_m|/W 都在 0.001–0.042；J₀ = 2 时 m* = 3.32，最大值 0.048 在 m = 4。都低于噪声量级 L_w^{−1/2} ≈ 0.07。
- [推导更正] 登记里"截断丢掉一个线性漂移"的说法要改。
  - 展开后的辐角里，每个零点是一个高度 π、宽约 |Im w| 的台阶。在 e^{−2imΘ} 里，走完的台阶是 2mπ，看不见。
  - 所以丢掉一个深零点，影响的是它附近宽约 |Im w| 的一段：被积函数在那里多转 m 圈，外加量级为 2m|Im w|/距离 的尾巴。"漂移"只是这些台阶在展开辐角里的平均。
  - BL-3 用线性相位替代，等于把每个台阶摊到整个窗口上，反而处处出错。台阶减去线性拟合的标准差约为 π/(2√3) ≈ 0.91，与 c = 8 的 σ = 0.93 相符。
- 下一步：BL-4（下面登记），把基线做对再检验。

### 登记：BL-4（2026-12-15；BL-2、BL-3 的基线不过，修正后重做）
- 改动（rs_blaschke2.py）：
  - 左侧零点找到深度 12（Im t = 0, 0.05, …, 12），横向边距 60。辐角原理在 [c₀ − 160, c₀ + 160] × [0, 12] 和 × [−1.35, 0] 上核对。
  - 基线：Θ_全部，加上对 r = Θ_直接 − Θ_全部 的加权 10 次 Chebyshev 拟合（尺度约 20，吸收盒子外零点的光滑尾巴）。
    - 基线有效的条件：残差相位标准差 < 0.02 rad，并且在被检验的 m 上 |G − G_基线| < 0.2|G|。
  - 截断：盒子内离线 > c/log K 的零点丢掉，c = 1, 2, 3, 5, 8, 16。两种重建：
    - (a) 纯截断：Θ_c 加上基线的同一个光滑拟合；
    - (b) 光滑补偿：Θ_c 加上对 Θ_直接 − Θ_c 重新做的 10 次 Chebyshev 拟合。也就是允许丢掉的零点用尺度约 20 的光滑相位替代，这是最宽松的局部化。
  - X 取成让第 m₀ 个谐波正好共振：log X = m₀⟨Θ′⟩，m₀ = 4、8。报告 m = m₀ − 1, m₀, m₀ + 1 的 |G|/W 和 |G − G_c|/|G|。
- 预测（我的）：
  - 基线有效。
  - (a)：c ≤ 8 时，在 m₀ = 8 的共振谐波上 |G − G_c| ≥ |G|；在 m₀ = 4 上，c ≤ 5 时 ≥ 0.5|G|。
  - (b)：c ≤ 3 时，在 m₀ = 8 上 |G − G_c| ≥ 0.5|G|。
  - 对方的判读（c = 2 时差在 10% 以内，就算局部化成立）在 (a)、(b) 都不成立。
  - 理由：每个丢掉的零点让被积函数在宽约 |Im w| 的一段里多转 m 圈。c = 2 时丢掉的零点深度在 0.34 到 12 之间，这些段在子窗口里覆盖了不小的比例。
- 另看共振处 |G_{m₀}| 本身的大小。如果它仍在噪声量级，"开放部分"在单个窗口上就没有可检验的信号，局部化检验只能比较噪声被复现的程度。

### 登记：BIND，PROJ2 终点卡住的是哪些驼峰（2026-12-15；读现有终点，小诊断）
- 做法（rs_bind.py，共享代码取自 rs_c2proj2.py）：对四个 PROJ2 终点，算每个驼峰的比值 r_k = sign(m_k(ζ))m_k/|m_k(ζ)|，把 r_k < η + 0.01 的记为卡在下限上；报告它们的 |m_k(ζ)| 在 zeta 全部驼峰里的排名百分位（0 = 最浅），以及 zeta 最浅的 20、50、100 个驼峰里有几个卡住。
- 预测（我，把握中等）：卡住的驼峰集中在 zeta 最浅的那些，排名百分位的中位数 < 0.10。
- 判读：成立，则 RH 类在同步方向上的"窄"由 zeta 的浅驼峰（相邻零点靠得近的地方）决定；不成立（卡住的是一般深度的驼峰），则是同步方向本身推着许多普通驼峰变浅。

### BL-4 结果（2026-12-15；rs_blaschke2.py → blaschke2_399.txt/.npz，30 s，单线程）
- 零点：盒子 [c₀ − 160, c₀ + 160] 里找到左侧零点 192 个（深度 ≤ 12）、右侧 112 个，辐角原理数出 192.000、112.000，找全了。深度 4 到 12 之间的左侧零点密度约 0.02（每单位 t）。
- BL-1 更干净：残差均值 +0.0133、标准差 0.0023、最大 0.019（BL 里只到深度 4 时是 +0.052、0.042）。
- 基线有效：加 10 次 Chebyshev 拟合后，残差相位标准差 < 5e−5 rad（拟合前去均值是 0.470）；各 m 上 |G − G_基线|/|G| = 0.000。
- 截断后的残差相位标准差：
  - (a) 纯截断：c = 1、2、3、5、8、16 依次为 110.8、63.2、43.9、27.6、19.5、10.6 rad。主要是展开辐角里丢掉的台阶，e^{−2imΘ} 只看得见台阶附近那一段。
  - (b) 光滑补偿：3.22、1.13、1.13、0.62、0.38、0.22 rad。
  - c = 2 丢掉的是左侧 41 个（深度 > 0.335），c = 16 丢掉的是左侧最深的 7 个（深度 2.68–12）；c ≥ 2 时右侧零点一个都不丢（右侧最深 1.3）。
- 共振谐波（log X = m₀⟨Θ′⟩，即 J₀ = 2.408、4.816），相对误差 |G − G_c|/|G|，(a)/(b)：

| m | \|G\|/W | c = 1 | c = 2 | c = 3 | c = 5 | c = 8 | c = 16 |
|---|---|---|---|---|---|---|---|
| 3 | 0.044 | 1.22/1.23 | 1.01/1.00 | 0.99/1.02 | 1.56/0.88 | 1.63/0.98 | 1.11/0.07 |
| 4 (m₀) | 0.081 | 1.17/1.30 | 1.23/0.89 | 1.68/0.86 | 1.49/0.82 | 1.49/0.88 | 1.27/1.57 |
| 5 | 0.024 | 3.65/0.97 | 2.21/1.79 | 1.33/0.74 | 1.02/1.47 | 1.58/0.55 | 3.45/2.79 |
| 7 | 0.019 | 1.19/0.42 | 0.79/1.55 | 0.61/0.54 | 2.36/1.81 | 2.80/1.37 | 0.92/1.28 |
| 8 (m₀) | 0.026 | 1.32/1.80 | 1.97/2.05 | 2.74/0.57 | 0.77/0.98 | 0.58/0.48 | 1.38/0.61 |
| 9 | 0.013 | 2.18/2.34 | 3.72/0.87 | 4.08/1.34 | 4.61/1.15 | 1.75/1.09 | 2.29/3.62 |

- 对照登记：
  - 基线有效：成立。
  - (a)：m₀ = 4 上 c ≤ 5 都 ≥ 0.5|G|，成立；m₀ = 8 上 c ≤ 3 都 ≥ |G|，但 c = 5、8 只有 0.77、0.58 倍，"c ≤ 8 都 ≥ |G|" 这半句不对。
  - (b)：c ≤ 3 时 m₀ = 8 上为 1.80、2.05、0.57 倍，都 ≥ 0.5，成立。
  - 对方的局部化判读（c = 2 时差在 10% 以内）不成立：(a) 1.23、1.97 倍，(b) 0.89、2.05 倍。
- 共振处 |G_{m₀}|/W = 0.081、0.026，比相邻谐波大一些，但仍在单窗噪声量级。
- 判读：
  - 共振谐波不是由近线零点决定的。即使允许尺度约 20 的光滑补偿，丢掉盒子里最深的 7 个零点（深度 2.7–12）就让 G_{m₀} 变 61%–157%。
  - [推导] 原因：深度为 y 的零点在 Θ 里是一个宽约 y 的 π 台阶，在 e^{−2imΘ} 里是宽约 y 的一段里多转 m 圈。越深的零点影响的段越宽，深度和影响尺度之间没有间隔，所以没有"自动截断"。
  - Blaschke 形式本身（BL-1）是对的，而且精确；它给出的是 Θ′ 的洛伦兹峰分解，不是局部化。

### BIND 结果（2026-12-15；rs_bind.py → bind_399.txt；单线程，每窗约 1 分钟）
- 四个 PROJ2 终点都有 69–72 个驼峰卡在下限上（r_k < η + 0.01），沿整个窗口分散，相邻两个的中位距离 18–23。
- 它们的 |m_k(ζ)| 排名百分位的中位数为 0.030、0.033（第 4 窗 η = 0.5、0.2）和 0.026、0.025（第 12 窗），最大 0.14–0.20。zeta 最浅的 50 个驼峰里有 20 个卡住；卡住的驼峰有 68–71 个落在最浅的 500 个（13%）里。
- 卡住的驼峰在 zeta 处的 |m| 中位数为 0.11–0.14，全体驼峰的中位数为 1.47–1.56。
- 全体驼峰的比值：低于 0.9 的占 11%–18%，高于 1.1 的占 11%–17%。爬坡让差不多同样多的驼峰变深和变浅。
- 对照登记：预测成立（中位数 < 0.10）。
- 判读：RH 类在同步方向上的"窄"由 zeta 的浅驼峰决定，也就是相邻零点之间 |Z| 很小的地方。把同步推过 Haar 分位，就得在这些地方把零点推出线外。自由爬坡用了 182–192 对线外零点，与此一致。

### 注册：顶端相干的跨窗检验 HT、右侧零点对关联 PC、D_dual 的终点版本 DD（2026-12-15；对方提出，用现有窗口；小程序，直接跑）
- 来源：对方 H_top（中间深度缺额来自 F 顶端块的相干性）与 (D_dual)（O2 ≤ C n0 + Λ Σ_k Φ(s_k m_k/m_*)，Φ 单调减、Φ(1) = 0）。对方已收回"浅层零点与顶端块无关"一句，H_top 现在可检验的只剩跨窗口的 p 依赖。
- HT 设置（rs_htop.py；窗口、主和模型、找零点算法同 RHO、DEP，不含 C0）：
  - 构型：K0 = 399 全部 24 个窗口（K = 387–410），每窗 zeta 和 2 个随机 a（种子 [74, K0, I, 99, r]，r = 0、1；第 4、12 窗与 DEP 的 rand0、rand1 相同，用作复现核对）。
  - 每个构型：右侧零点全部求出并用 N_F^+ 核对；ρ_+ = N_F^+/NF_REF；按 u = δ log K 分格 [0, .25)、[.25, .5)、[.5, .75)、[.75, 1)、[1, 1.5)、[1.5, ∞)；N_R^mid := #{u ∈ [0.25, 1)}。
  - p(t) := √(t/2π) − K。一个窗口内 p 只走 0.399 个周期，24 窗的起点 p 在 0.074–0.582 之间。
  - C_top := 窗内网格上 |Σ_{K−√K<n≤K} b_n n^{−it}|² 的平均 ÷ Σ_{K−√K<n≤K} |b_n|²（Haar 值 1），b_n = a_n n^{−1/2}。
  - Ψ̄ := 窗内 |Ψ(p(t))| 的平均，Ψ(p) = cos(2π(p² − p − 1/16))/cos(2πp)。
  - 汇总：每个右侧零点按 p(Re t_j) 归入 10 个 p 格（宽 0.1）；暴露量 = 网格上落在该格的 t 长度；只用暴露量 ≥ 1000 的格。同时给出 C_top 按 p 的剖面。
- HT 预测：
  - HT-1（对方）：zeta 的 24 窗上 Spearman(C_top, ρ_+) < 0 且 Spearman(C_top, N_R^mid) < 0，两者 p < 0.05；随机 a 的 48 个构型上同两项都不显著。
  - HT-2（对方，顺带）：zeta 的 ρ_+ 与 Ψ̄ 有同样显著的相关。
  - HT-3（我的预测）：HT-1、HT-2 都不成立，zeta 的这几个 Spearman 相关都 |r_S| < 0.40（24 点时 p = 0.05 的门槛约为 0.40）。
    - 依据 [推导]：窗间 ρ_+ 的标准差 0.0114 与二项噪声 0.0112 相当，留给 p 依赖的空间很小。
    - 依据 [推导]：最后 √K 项的均方只占 f 的约 K^{−1/2}/log K ≈ 1%。按均方模型，即使完全相干，ρ_+ 也只变约 0.004·C_top，低于单窗噪声；若真有相关，均方模型给出的符号为正（顶端越相干，右侧零点越多）。
  - HT-4（我的预测，汇总）：在每个有效 p 格里，zeta 与随机 a 的右侧零点密度之比，都与全体比值相差不超过 3 个标准误，即缺额与 p 无关；N_R^mid 同。
  - HT-5（我的预测，核对顶端相干确实存在）：zeta 的 C_top 剖面在 10 个 p 格间的最大/最小比 ≥ 2，最大值落在含 0.25 或 0.75 的格里；随机 a 的剖面在 0.8–1.25 之间。
    - 依据 [推导]：n = K + j 的相位为 e((1/2 − 2p)j + pj²/K − j³/(3K) + …)。长 √K 的块里，相位导数正好扫过一个整数，所以总有一个驻相点；p ≈ 1/4、3/4 时驻相点退化，变成 Airy 型，块和最大。
- PC 设置（同一批数据）：r := Δ(Re t)·N_R/span（以该构型的平均右侧零点间距为单位）。同一窗口内的零点对，按 (span − Δ) 做边界修正，得到 g(r)，r ∈ [0, 3)，格宽 0.1；另给最近邻间距分布、N_R^mid 子集，以及以 t 为单位、格宽 0.05 的 g(Δ)。
- PC 预测：
  - PC-1（我的预测）：r ∈ [0.3, 3) 的每一格里，zeta 与随机 a 的 g(r) 相差不超过 3 个标准误；也就是说，缺额相当于独立稀释，不改变归一化后的对关联。
  - r < 0.3 的短程部分只作描述（ST 里 12 个构型都没有多极点组，短程排斥两类都有）。
- DD 设置（rs_ddual.py；模型 M，含 C0；K0 = 399 第 4、12 窗）：
  - 构型：zeta；PROJ 终点；PROJ2 的 η = 0.5、0.2 终点；C2RH 的 rh、rhfine、free 终点；C2 的 4 个荷 2 爬坡终点。
  - 只存了终点和每步的 O2，没存每步的相位，所以只能用终点，做不了"全部轨迹点"。
  - 驼峰数与 zeta 相同且符号全同，才算同一个 RH 连通分支；否则记 ΣΦ = ∞。
  - ΣΦ := Σ_k log^+(m_*/(s_k m_k))，m_* 取 zeta 的 |m| 的 3% 分位，另给 1%、10% 分位；同时给 O2、Z2、N_off。
  - 驼峰深度近似（对方 一.1）：在 zeta 上算 q_k := |m_k| / (√(|Z′(γ_k) Z′(γ_{k+1})|)·g_k/4)。
- DD 预测：
  - DD-1（对方 一.1，我也预测成立）：最浅 3% 的驼峰里，q_k ∈ [0.7, 1.4] 的 ≥ 90%；全体驼峰上 log|m_k| 与 log(√(|Z′_k Z′_{k+1}|) g_k/4) 的 Pearson 相关 ≥ 0.95。
    全体驼峰的 q 中位数预计在 1 到 4/π ≈ 1.27 之间：二次近似给 g/4，正弦形给 g/π。
  - DD-2（对方 三.3 的经验形式，只用终点）：
    - 同窗、同一分支的终点按 ΣΦ 排序后，O2 单调不减；
    - 两窗的斜率 Λ := (O2 − O2(zeta))/(ΣΦ − ΣΦ(zeta)) 相差不到 2 倍；
    - 两条都成立记为"相容"，否则"不相容"。我预测相容。
    - 但这一项检验力很弱：这些终点本来就是靠压浅驼峰爬上去的。
- 判读：
  - HT-1 成立：H_top 有了跨窗证据，接着做按 p 分格的深度分布。
  - HT-3、HT-4 成立：缺额与 p、与顶端相干都无关，H_top 排除；中间深度缺额回到"RH 类整体"的解释。
  - PC-1 成立：缺额是均匀稀释，非局部约束不体现在右侧零点之间的距离上。
  - DD-2 不相容：(D_dual) 的线性形式在现有终点上就不成立。

### DD 结果（2026-12-15；rs_ddual.py → ddual_399_4.txt/.npz、ddual_399_12.txt/.npz；83 s、179 s）
- DD-1 对（驼峰深度近似）。q_k = |m_k| / (√(|Z′(γ_k) Z′(γ_{k+1})|)·g_k/4)：
  - 全体驼峰：q 中位数 1.319、1.314，四分位 1.15–1.59；log|m_k| 与 log(√(|Z′Z′|) g_k/4) 的 Pearson 相关 0.981、0.980。
  - 中位数比 4/π ≈ 1.27 略高：多数驼峰比正弦形更"方"。
  - 最浅 3%（112、115 个）：q 中位数 1.034、1.029，q ∈ [0.7, 1.4] 的比例两窗都是 1.000。
  - 落在对方区间 [min|Z′|, max|Z′|]·g/4 内的只有 0.777、0.765：区间不含 q 略大于 1 的对称情形，不必当真。
- 补充描述（未登记）：最浅 3% 的驼峰几乎全是小间距。
  - 间距低于全体 10% 分位的：110/112、115/115。
  - 间距中位数是平均间距的 0.279、0.262 倍（全体 0.969、0.970）。
  - √|Z′Z′| 中位数 2.03、1.97（全体 8.44、8.47）。
  - [推导] 两个靠近的零点之间 Z ≈ c(t − γ_k)(t − γ_{k+1})，所以 |Z′(γ)| ≈ |c| g，深度 ≈ |c| g²/4：|ζ′(ρ)| 小是间距小的结果，不是另一个独立来源。
- ΣΦ 的大小（Φ = log^+，m_* 取 zeta 的 q 分位；单位：每个驼峰）：
  - 第 4 窗 q = 1%、3%、10%：0.0062、0.0191、0.0723；第 12 窗：0.0078、0.0244、0.0743。
  - [启发] 对照：若 log|m| 的下尾是指数型、速率 3/2，则 ΣΦ/驼峰数 = 2q/3 = 0.0067、0.020、0.067，两窗都在 ±25% 内。
    - 速率 3/2 的来源：GUE 小间距 P(s < ε) ≈ (32/3π²) ε³，加上深度 ∝ g²，得 P(m < δ) ∝ δ^{3/2}。
  - 若按正态（标准差取实测）估计，只给 0.0039、0.0134、0.0547，偏低：下尾比正态重。第 4 窗经验分位的 z 值：0.1% 处 −4.0（正态 −3.09），1% 处 −2.67（正态 −2.33）。
  - 小间距（以平均间距为单位）：P(s < 0.1) = 0.0011、0.0008（GUE surmise 0.0011）；P(s < 0.3) = 0.022、0.024；Σ log^+(1/s)/n = 0.225、0.227（GUE surmise 0.237）。
  - log|m| 的标准差 1.156、1.176；[启发] 对照 √(½ log log t) = 1.145、1.146，即 Selberg 型方差。
- DD-2 相容（只用终点；检验力弱）。
  - 与 zeta 同一分支的点：
    - 第 4 窗 5 个：zeta、rh、PROJ2 η = 0.5、PROJ2 η = 0.2、PROJ。
    - 第 12 窗 3 个：zeta、PROJ2 η = 0.5、PROJ2 η = 0.2；rh 终点与 zeta 相同。
  - 不在同一分支的点：
    - rhfine 和第 12 窗的 PROJ：驼峰数少 2，一对零点在网格上并成一个。
    - free：N_off 192、182。
    - C2 的 8 个荷 2 爬坡终点：N_off 467–532。
  - 按 ΣΦ(3%) 排序后 O2 单调上升：
    - 第 4 窗：71.2 → 0.00285，76.9 → 0.00300，82.2 → 0.00482，155.3 → 0.00667，271.8 → 0.00703；
    - 第 12 窗：93.2 → 0.00275，105.0 → 0.00434，175.7 → 0.00568。
  - 斜率 Λ = ΔO2/ΔΣΦ(3%)：
    - η = 0.5 终点：1.8e−4、1.35e−4；η = 0.2 终点：4.5e−5、3.6e−5；第 4 窗 PROJ：2.1e−5。
    - 同一种终点两窗相差 1.3 倍以内，但同一窗内相差 4–9 倍：前沿是凹的。
  - η = 0.5 的终点上，O2 升了 69%、58%，ΣΦ(3%) 只升了 15%、13%；低于 m_* 的驼峰数 112 → 111、115 → 128，几乎不变。
- 判读：
  - 驼峰深度由间距决定，(D_dual) 的右边在 zeta 上是一个小间距统计量，大小与 GUE 的三次律一致。
  - 终点在 (ΣΦ, O2) 平面上按单调方式排列，与 (D_dual) 的经验形式相容；但同步的头 60%–70% 几乎没有花 ΣΦ，"同步必须付出浅驼峰代价"在起步段不成立，代价只在后段出现。
  - 决定性的检验要直接约束 ΣΦ，例如带 log 障碍的上升或 ΣΦ ≤ ΣΦ(zeta) 的投影爬坡。这一步未做，待讨论。

### 补登记：右侧零点对关联的峰位 PC-2（2026-12-15；看到 PC 的粗格结果之后、细格计算之前写下）
- 已看到的（粗格，t 单位，格宽 0.05）：两类构型都在 Δt < 0.45 内没有右侧零点对；第一峰在 Δt ∈ [0.85, 0.9)，zeta 2.96、随机 a 2.46；其后的谷 zeta 更深。
- 两种解释给出不同的峰位：
  - (L) 水平线：在 RH 类里每个回退以一条水平线为中心，相邻右侧零点之间 Θ 约前进 kπ，峰应在 Δt ≈ π/⟨Θ′⟩，⟨Θ′⟩ = θ′ − 2π n_R。
    - 按两类各自的 ρ_+ 算，zeta 约 0.85，随机 a 约 0.90，比值约 0.95。
  - (Z) f 零点本身的二维排斥：峰位由 f 的零点密度 log K/2π 决定，与 ρ_+ 无关，两类峰位相同。
- 设置：同一批 HT 数据，Δt 格宽 0.01，在 [0.6, 1.2] 上对 g 做三点抛物线求峰位；用自助法（按窗口重抽）给 90% 区间；同时报 π/⟨Θ′⟩ 的两类数值。
- 预测：
  - PC-2（我的，把握低）：(L)，zeta 的峰位比随机 a 小，两者之比在 0.92–0.98。
  - 若峰位之比在 0.99–1.01，记为 (Z)。

### HT、PC 结果（2026-12-15；rs_htop.py → htop_399_a/b.txt/.npz，两个进程各约 10 分钟；判读用 htop_analysis.py、ctop_pred.py、pc2_peak.py）
- 核对：72 个构型找到的右侧零点数都等于 N_F^+；zeta 的 ρ_+ 与 RHO 逐窗完全相同；第 4 窗与 DEP 的 rand0、rand1 相同。
- 跨窗回归：
  - zeta 24 窗：ρ_+ 均值 0.3831、标准差 0.0114；N_R^mid 均值 419.5、标准差 21.3；C_top 均值 0.986、标准差 0.105，范围 0.754–1.104。
  - 随机 a 48 个构型：ρ_+ 0.4168 ± 0.0082；N_R^mid 486.3 ± 18.3；C_top 0.990 ± 0.101，范围 0.703–1.163。随机 a 的窗均 C_top 散布与 zeta 一样大：约 20 项、窗口只覆盖几个慢频率周期，涨落约 ±10%。
  - zeta 的 Spearman：(C_top, ρ_+) +0.084，p = 0.70；(C_top, N_R^mid) +0.052，p = 0.81；(Ψ̄, ρ_+) +0.132，p = 0.54；(Ψ̄, N_R^mid) +0.076，p = 0.72。
  - 描述：(p_mid, ρ_+) +0.334，p = 0.11。ρ_+ 对 p 的半周期谐波拟合，振幅 0.0048。
  - 随机 a：全部不显著，|r_S| ≤ 0.23。
- HT-1 不对，HT-2 不对，HT-3 对：四个相关都 |r_S| ≤ 0.13，符号都为正，与对方预言的负号相反，但都不显著。
- HT-4 对（按 p 汇总）：
  - 全部右侧零点：zeta/随机 a 的总比 0.919；9 个有效 p 格的比值在 0.907–0.939 之间，与总比的偏差都在 ±1.0 个标准误内。
  - 中间深度：总比 0.863；各格在 0.848–0.918 之间，偏差在 ±0.8 个标准误内。
  - zeta 的右侧零点密度（每单位 t）各格在 0.359–0.381 之间，中间深度在 0.207–0.224 之间。
- HT-5 对（顶端相干确实存在）：
  - zeta 的 C_top 剖面（p 格 1–9）：1.25、1.63、0.67、0.63、0.81、1.21、1.80、0.69、0.61。最大/最小 2.94，最大在 [0.7, 0.8) 格，次大在 [0.2, 0.3) 格。
  - 随机 a：0.88–1.12。
  - 驻相公式 C_top(p) ≈ 1/(2√α)，α = {1/2 − 2p}（在 α = ½K^{−1/3} 处截断）预测的剖面：1.16、1.19、0.56、0.65、0.80、1.16、1.19、0.56、0.65，形状一致；峰值偏低，因为截断去掉了 Airy 峰。
  - 逐窗的 C_top：公式与实测的 Pearson 相关 0.906。实测均值高 0.13，正好是截断去掉的那部分 √α_min/2。
- 判读：H_top 排除。顶端块的相干是 RS 驻相点带来的确定性调制：每个 p 周期平均正好是 Haar 值 1，按 p 有约 3 倍的起伏。右侧零点的密度对它完全不敏感：全体和中间深度的缺额在每个 p 格里都一样。缺额与 p 无关，回到"RH 类整体"的解释。
- PC-1 不对（我的预测）：缺额不是独立稀释。
  - 以各自平均间距为单位，r ∈ [0.3, 3) 的 27 格中，23 格（全体零点）、13 格（中间深度）差异超过 3 个标准误。
  - 以 t 为单位更清楚：两类构型在 Δt < 0.45 内都没有右侧零点对，第一峰都在 Δt ≈ 0.87。
    - 峰高：全体零点 zeta 2.96、随机 a 2.52；中间深度 3.34、2.41。
    - 峰后的谷（Δt ≈ 1.25–1.5）：全体零点 zeta 0.19–0.21、随机 a 0.35–0.38；中间深度 0.12–0.15、0.34–0.46。
  - 最近邻：P(s < 0.25) zeta 0.018、随机 a 0.008；P(s < 0.5) 0.393、0.375。
  - 也就是说，zeta 的右侧零点排得更规则：峰更尖、谷更深。
- PC-2 不对（补登记的峰位检验）：
  - 全体零点：峰位 zeta 0.879（90% 区间 0.847–0.918），随机 a 0.866（0.864–0.904）；比值 1.014（0.958–1.058）。登记的 (L) 要求 0.92–0.98，而 π/⟨Θ′⟩ 之比为 0.945。
  - 中间深度：比值 0.973（0.965–1.069）。
  - 峰位不随 π/⟨Θ′⟩ 移动，与"两类峰位相同"相容（自助区间较宽，没有严格达到 (Z) 的 0.99–1.01）。
- 判读：
  - 右侧零点的排列尺度（硬核约 0.45、第一峰约 0.87）两类相同，来自 f 零点本身。
  - zeta 的不同在于有序程度：峰更高、谷更深，中间深度尤其明显。
  - 中间深度的缺额伴随着更强的对关联，这是第一个找到的非局部特征。
  - 它为什么出现，以及与水平线对准有没有关系，还没有解释。

### 注册：预算形式 (D_cap) 的检验 CAP，对准与有序的分离 PC-3（2026-12-15；对方提出，双方同意；小程序）
- 来源：对方把 (D_dual) 改写成预算上限 (D_cap)：sup{C_k(ψ)：ψ 在 zeta 的 RH 分支内，ΣΦ(ψ) ≤ ΣΦ(zeta)} ≤ c0。对方并提议把 PC 的有序和逐零点对准分开。
- CAP 设置（rs_c2cap.py；模型 M，含 C0；K0 = 399 第 4、12 窗；从 zeta 出发，最多 300 步）：
  - m_* 取 zeta 的 |m| 的 q 分位：q = 3% 为主检验，10% 为对照。预算 B := ΣΦ(zeta)，ΣΦ = Σ_k log^+(m_*/(s_k m_k))。
  - 每步：目标步 Δ₀ = s·ĝ。若线性化后 ΣΦ 超过预算，就投影到线性化的预算面上（闭式解）。
  - 接受条件：计数检查通过；驼峰数与各驼峰符号都与 zeta 相同；实际 ΣΦ ≤ B（超出则加大余量重投影，最多 3 次）；O2 上升；N_off ≤ N_off(zeta)。
  - 步长规则、停机规则同 PROJ2。读数同 PROJ2，另报终点 ΣΦ、低于 m_* 的驼峰数，以及终点处 ∇O2 与 ∇ΣΦ 夹角的余弦。
  - 与 PROJ2 的区别：没有逐驼峰的下限，只有一个总预算；驼峰可以互相"借"预算。
- CAP 预测：
  - CAP-1（对方）：q = 3% 时，终点 Z2 第 4 窗 ≤ 1.45、第 12 窗 ≤ 1.20，两窗都不越过 1.538。
  - CAP-2（我的）：q = 3% 时，两窗终点 O2 都至少是 O2(zeta) 的 1.6 倍，即不低于 η = 0.5 终点的水平（×1.70、×1.58）。
  - 两条可以同时成立。第 4 窗 Z2 > 1.45 则 CAP-1 不成立；任一窗 Z2 > 1.538 则 (D_cap) 在 K0 = 399 上不成立。
  - q = 10% 只作对照描述。
- 判读：
  - 两窗都不越过 1.538：预算形式在局部得到支持，下一步做 K0 = 1500。
  - 越过：(D_cap) 不成立，同步不需要压浅驼峰。
- 带障碍的前沿扫描（对方的 (a)，Λ ∈ {0.3, 1, 3, 10}·Λ₀）放在 CAP 之后另行登记。
- PC-3 设置（现有数据，第 4、12 窗）：
  - 每个右侧零点的跨线与否和 u 取自 gue_399.npz，位置取自 depth_399.npz，逐行对应（行数必须相等）。
  - 随机 a 的 4 个构型取四个子集：全部；跨线的；跨线且 |u − ½| < 0.3；跨线且 |u − ½| < 0.2。
  - 每个子集按自身密度归一，算 t 单位的 g(Δt)，格宽 0.05。读第一峰高度（[0.75, 1.0) 内的最大值）和谷值（[1.25, 1.5) 内的平均）。zeta 同样算一遍作参照。
- PC-3 预测：
  - 对方的判别：若对准好的子集能复现 zeta 的尖峰和深谷，有序就是逐零点对准的推论；否则是整体性质。
  - 我的预测（把握低）：随机 a 的各个子集都复现不了，第一峰 ≤ 2.7、谷 ≥ 0.28。参照：HT 汇总数据中，zeta 为 2.96 和 0.19–0.21，随机 a 全部为 2.52 和 0.35–0.38。
- 对方的 (i) 恒等式检验和 (ii) F 零点数目方差检验没有跑，理由写在给对方的回复里：
  - (i) 由 BL-1 与 ST-1 直接推出；
  - (ii) 对任何构型，F 零点（按实部、两侧合计）的个数涨落都由竖边上的辐角决定，方差不随区间长度增长，所以区分不了 zeta 与随机 a。

### PC-3 结果（2026-12-15；pc3.py，数据 gue_399.npz 与 depth_399.npz，第 4、12 窗；12 个构型逐行对应）
- 第一峰取 [0.75, 1.0) 内的最大值，谷取 [1.25, 1.5) 内的平均；各子集按自身密度归一。

| 子集 | 个数 | 第一峰 | 谷 |
|---|---|---|---|
| zeta 全部 | 1430 | 2.97 ± 0.34 | 0.24 ± 0.04 |
| zeta 跨线 | 1417 | 3.03 ± 0.35 | 0.21 ± 0.04 |
| 随机 a 全部 | 6232 | 2.43 ± 0.14 | 0.38 ± 0.02 |
| 随机 a 跨线 | 2513 | 3.79 ± 0.44 | 0.25 ± 0.05 |
| 随机 a 跨线且 \|u − ½\| < 0.3 | 1480 | 5.74 ± 0.91 | 0.17 ± 0.08 |
| 随机 a 跨线且 \|u − ½\| < 0.2 | 946 | 8.07 ± 1.68 | 0.07 ± 0.16 |
| 随机 a 不跨线 | 3713 | 3.46 ± 0.28 | 0.27 ± 0.03 |

- 背景：跨线比例 zeta 0.991、随机 a 0.404；跨线者的平均 |u − ½|，zeta 0.199、随机 a 0.255。
- PC-3 不对（我的预测）。按对方的判别：随机 a 里对准的子集不但复现、而且超过了 zeta 的尖峰和深谷，有序是逐零点对准的推论。
- 补充描述：随机 a 的跨线和不跨线两个子集，各自都比全体更有序（3.79、3.46 对 2.43）。所以跨线与否在 t 上成片相关：相距 Δt ≈ 0.87（Θ 约前进 π）的两个右侧零点，相对水平线的相位相同，跨线与否也相同；跨线零点与不跨线零点之间的交叉对，在峰位处偏少。
- 判读：
  - PC 的有序来自逐零点对准加上相位在 t 上的连贯，不是对方 (i)(ii) 说的整体刚性。
  - [判断] 缺额和有序可能是同一个对准约束的两面：在 RH 类里，每个右侧零点都只能落在回退能跨线的相位上。这种按相位的选择一方面减少右侧零点（跌幅小、最难对准的中间深度减得最多，与 DEP 相符），一方面使相邻右侧零点之间 Θ 的前进集中在 π 的整数倍附近，于是对关联更有序。
  - PC-2 的峰位检验分辨力不够：π/⟨Θ′⟩ = 1/(2 n_L) 也是 f 自身的尺度（左侧零点平均间距的一半），两种解释的峰位重合，两类之间 5% 的差落在自助区间之内。

### CAP 结果（q = 3%，2026-12-15；rs_c2cap.py → c2cap_399_{4,12}_q03.txt/.npz；804 s、1305 s；q = 10% 对照另记）
- 第一次启动有错：sphi 在检查驼峰数之前就做了逐元素乘法，驼峰数改变的试探步报错退出。改成先查个数再乘，然后重跑。下面是重跑的结果。
- 第 4 窗：
  - O2 0.00285 → 0.00512（×1.80），137 步，接受 86 步，因预算被拒 228 次，因计数丢弃 12 次，因 N_off 被拒 0 次；收敛。
  - 终点 ΣΦ 71.161，预算 71.169；低于 m_* 的驼峰 113 个（zeta 112）；终点处 ∇O2 与 ∇ΣΦ 的余弦 0.972。
  - 终点 Z2 1.379，C_k 0.0655，N_off 0，近乎实比例 0.015，D2min 0.679。
- 第 12 窗：
  - O2 0.00275 → 0.00497（×1.81），230 步，接受 146 步，因预算被拒 362 次，因计数丢弃 17 次；收敛。
  - 终点 ΣΦ 93.248，预算 93.249；低于 m_* 的驼峰 136 个（zeta 115）；余弦 0.981。
  - 终点 Z2 1.206，C_k 0.0591，N_off 0，D2min 0.655。
- 对照登记：
  - CAP-1（对方）部分不对：第 4 窗 1.379 ≤ 1.45 对；第 12 窗 1.206 比 1.20 高 0.006，不对；两窗都没越过 1.538，对。
  - CAP-2（我的）对：两窗都 ≥ ×1.6。
- 判读：
  - 预算形式在 K0 = 399 上没有被否定：同样的 ΣΦ 预算下，两窗终点都在 99.9% 分位之下，第 4 窗余量 0.16。
  - 终点的同步程度约等于 PROJ2 η = 0.2 的终点（Z2 1.448、1.225），高于 η = 0.5 的终点：总预算允许驼峰之间互相借用。
  - 终点处 ∇O2 几乎与 ∇ΣΦ 平行（余弦 0.97–0.98），是单约束的 KKT 点，预算的边际价值 dO2/dB 就是这个乘子。

### 注册：预算分档 BS 与串继承检验 HTR（2026-12-15；对方提出；小程序）
- 来源：对方把一致版拆成两种情形：
  - (U1)：c0 与 β 无关，即在 RH 类上 C_k ≤ c0；
  - (U2)：c0(β) 随 β 增大。这时对 ζ 还需要 β(ζ) 有界，又回到小间距输入。
  - 其中 β := ΣΦ/n0。数值上先判断是哪一种。另外，对方提出用"串继承"（H_train）解释缺额的形状。
- BS 设置：
  - 用 rs_c2cap.py，q = 3%，预算 B ∈ {1.5, 2, 4} × ΣΦ(zeta)，第 4、12 窗；脚本增加一个预算倍数参数，并在终点打印乘子 λ = (∇O2·∇ΣΦ)/|∇ΣΦ|²。
  - B = 1 即已完成的 CAP。
  - B = ∞ 用 PROJ2 近似：η = 0.05 的锚定下限，能收敛到 KKT 点；终点也报 ΣΦ。
  - 读数：每档的终点 Z2、O2、ΣΦ、低于 m_* 的驼峰数、λ。
- BS 预测：
  - 对方的判读（跑前写下）：Z2 在 B = 2 到 4 之间饱和，且 B = ∞ 时仍低于 1.538，支持 (U1)；Z2 持续增长并在某一档越过 1.538，支持 (U2)。
  - 我的预测（把握低）：Z2 随 B 单调上升、不饱和。第 4 窗 B = 4 的终点比 B = 1（1.379）至少高 0.08；第 4 窗 η = 0.05 的终点在 1.48–1.65 之间，靠近分位，越不越过说不准。
  - 依据：PROJ2 从 η = 0.5 到 0.2，第 4 窗从 1.307 升到 1.448，没有饱和的迹象；PROJ（相对下限）停滞时已到 1.513。
- HTR 设置（现有数据：depth_399.npz 的位置和 ω，gue_399.npz 的 x；第 4、12 窗；zeta ×1、随机 a ×4）：
  - 成对：另有一个右侧零点与它相距 |Δt| ∈ [0.6, 1.1]；其余算孤立。
  - x = δω 分格：[0, .25)、[.25, .5)、[.5, .75)、[.75, 1)、[1, ∞)。
  - 对每一类、每一格，算 zeta 个数 ÷（随机 a 个数 / 4），两窗合计。
- HTR 预测：
  - H1（对方）：孤立零点在 [0.25, 0.75) 的比值 ≤ 0.85，缺额集中在这里。
  - H2（对方）：成对零点在 zeta 个数 ≥ 30 的每一格里比值都 ≥ 0.95，x 大时可能偏多。
  - H3（对方）：两类构型中，成对零点的比例都从 [0, .25) 到 [.75, 1) 上升。
  - 我的预测（把握低）：H2 不成立，成对零点在 [0.25, 0.75) 的比值也 ≤ 0.92，即缺额两类都有、孤立的更重。
- 记录：对方写"[0.75, 1) 不缺、第 12 窗 [1, 1.5) 反而多"，这两句说的是按 u = δ log K 分格（DEP），不是按 x 分格：
  - 按 u，第 4 窗的 [0.75, 1) 是缺的（91 对 123），第 12 窗的 [1, 1.5) 偏多（116 对 97.5）；
  - 按 x，缺额在 [0.25, 0.75)，[0, 0.25) 略多，x > 1 的零点只占约 1%。
- 两步法构造 zeta 以外的 RH 类起点（对方第四节第 1 点）：规模中等，这一轮不做，另行登记。

### HTR 结果（2026-12-15；htr.py，第 4、12 窗合计；zeta 个数 ÷（随机 a 个数 / 4））
- 按 x = δω 分格：

| x 格 | [0, .25) | [.25, .5) | [.5, .75) | [.75, 1) | [1, ∞) |
|---|---|---|---|---|---|
| 成对：zeta / 随机 a | 297 / 321.5 | 242 / 288.5 | 174 / 186.5 | 64 / 58.8 | 12 / 8.5 |
| 成对：比值 | 0.92 ± 0.06 | 0.84 ± 0.06 | 0.93 ± 0.08 | 1.09 ± 0.15 | 1.41 ± 0.47 |
| 孤立：zeta / 随机 a | 339 / 326.2 | 184 / 236.8 | 83 / 103.2 | 33 / 25.2 | 2 / 2.8 |
| 孤立：比值 | 1.04 ± 0.06 | 0.78 ± 0.06 | 0.80 ± 0.10 | 1.31 ± 0.26 | 0.73 ± 0.56 |
| 全部：比值 | 0.98 | 0.81 | 0.89 | 1.15 | 1.24 |
| 成对比例：zeta | 0.467 | 0.568 | 0.677 | 0.660 | 0.857 |
| 成对比例：随机 a | 0.496 | 0.549 | 0.644 | 0.699 | 0.756 |

- 总缺额 −128，其中成对 −74.8，孤立 −53.2。
- H1（对方）对：孤立零点在 [0.25, 0.5)、[0.5, 0.75) 的比值为 0.78、0.80，都 ≤ 0.85。
- H2（对方）不对：成对零点在 [0, .25)、[.25, .5)、[.5, .75) 的比值为 0.92、0.84、0.93，都低于 0.95。
- H3（对方）对：成对比例在两类构型中都随 x 上升，zeta 0.467 → 0.660，随机 a 0.496 → 0.699。
- 我的预测部分不对：成对零点 [0.25, 0.5) 为 0.84 ≤ 0.92，对；[0.5, 0.75) 为 0.93，略高于 0.92，不对。
- 更正我在 BS/HTR 登记里的记录：两窗合计按 x 分格，x ≥ 0.75 的两格 zeta 也偏多（1.15、1.24），成对、孤立两类都是。所以按 x 分格，缺额的形状同样不单调；对方说的形状按 x 也成立，只是他引用的数字出自按 u 的分格。
- 判读：
  - 缺额不集中在孤立零点上，成对零点贡献了 58%；孤立零点在中间 x 段缺得更多一些（0.78–0.80 对 0.84–0.93）。
  - x 大时偏多，两类都有。所以串继承解释不了不单调的形状：它预言成对零点没有缺额，实际成对零点也缺。

### CAP 对照结果（q = 10%，2026-12-15；c2cap_399_{4,12}_q10.txt/.npz；824 s、825 s）
- 第 4 窗：O2 ×1.73，157 步，接受 99 步，收敛；终点 ΣΦ 269.487，预算 269.496；低于 m_* 的驼峰 373 个（zeta 373）；余弦 0.985；Z2 1.337，N_off 0。
- 第 12 窗：O2 ×1.69，159 步，接受 99 步，收敛；终点 ΣΦ 283.263，预算 283.308；低于 m_* 的驼峰 373 个（zeta 382）；余弦 0.965；Z2 1.162，N_off 0。
- 描述：阈值取 10% 分位时，终点比 3% 分位略低（Z2 1.337 对 1.379，1.162 对 1.206），两窗都在 99.9% 分位之下。结论不依赖阈值取 3% 还是 10%。

### 注册：荷 2 的有号拆分 A1、下穿偏移的散布 A2、分担跌幅 HS（2026-12-15；对方提出；小程序）
- A1 设置（rs_c2split.py；模型 M，含 C0；K0 = 399 第 4、12 窗）：
  - 构型：zeta；随机 a 4 个；CAP 终点（q = 3%）；PROJ2 η = 0.2 终点；C2RH 自由爬坡终点。
  - 实零点按主和的 Θ′ = θ′ + Im(f′/f) 定符号。把 W_J 拆成 W_J = S_J + 2V_J + X_J：
    - S_J：实零点按 sgn Θ′ 加权的片和；
    - V_J：下穿点的片和；
    - X_J：复零点的片和（按 h 加权）。
  - 对 C2 = Σ_J W_J² 的各项，即 Σ S_J²、Σ 4 S_J V_J、Σ 4 V_J² 以及含 X 的项，报两个读数：
    - 大小：按核 k_{d*} 平均的 |Σ_J T_J|/n0；
    - 片间相干度：z_T = ½(|Σ_{偶} T_J|²/Σ_{偶} |T_J|² + |Σ_{奇} T_J|²/Σ_{奇} |T_J|²)，按核平均，片相位独立时约为 1，与 Z2 同口径。
  - 另按上穿/下穿拆分（W = U + V + X）再算一遍作对照。
- A1 预测：
  - 对方：在 RH 类的点上（zeta、CAP 终点、PROJ2 终点），同步的增量主要落在 S² 项和交叉项上，4V² 项的相干度保持在随机水平（0.65–1.44）；自由爬坡终点的 4V² 相干度明显升高（> 1.44）。
  - 我的（把握低）：4V² 项也参与同步，CAP 终点的 z_{VV} 比 zeta 的至少高 0.2。
- A2 设置：在现有数据（gue_399.npz，主和模型，第 4、12 窗）中，取跨线的右侧零点，按 x 分格比较 zeta 与随机 a 的 u 的标准差。
  - 理由 [推导]：在单零点局部模型里，下穿点相对 a_r 的偏移由 (δ, ω, u) 决定；给定 (δ, ω) 时，偏移的散布正比于 u 的散布，比例系数是回退宽 2τ_* = 2δ√(1/x − 1)。所以 A2 实际上就是按 x 分格的 ST-2。
  - 预测（对方，我同意）：各 x 格里 zeta 的 sd(u) 都小于随机 a。
- HS 设置（gue_399.npz 的 D_obs、x，depth_399.npz 的位置；第 4、12 窗；只用找到回退的右侧零点）：
  - 按 x 分格，比较 zeta 与随机 a 的 D_obs − D(x) 和 Δt_nn。D(x) = 2[arccos √x − √(x(1−x))]（x ≥ 1 时取 0）；Δt_nn 是到最近另一个右侧零点的距离。
- HS 预测：
  - 对方：
    - (1) x ≥ 0.75 时，zeta 的 D_obs − D(x) 明显大于随机 a，Δt_nn 更小；
    - (2) 中间 x 格里，zeta 的 D_obs − D(x) 也偏大；
    - (3) 全体平均的 D_obs/π 两类相同。
  - 我的：(1) 前半成立；Δt_nn 不一定更小，因为 HTR 中 [0.75, 1) 格 zeta 的成对比例反而略低（0.660 对 0.699）；(3) 成立。

### HS、A2 结果（2026-12-15；hs_a2.py，第 4、12 窗合计；只用找到回退的右侧零点）

| x 格 | [0, .25) | [.25, .5) | [.5, .75) | [.75, 1) | [1, ∞) |
|---|---|---|---|---|---|
| D_obs − D(x) 均值 zeta | 0.023（636） | 0.089（426） | 0.145（257） | 0.154 ± 0.005（97） | 0.113 ± 0.013（14） |
| 随机 a | 0.022（2588） | 0.083（2101） | 0.136（1159） | 0.156 ± 0.003（336） | 0.108 ± 0.008（42） |
| Δt_nn 中位数 zeta | 1.144 | 1.000 | 0.921 | 0.921 | 0.831 |
| 随机 a | 1.088 | 1.029 | 0.946 | 0.900 | 0.855 |
| sd(u)（跨线者）zeta | 0.224 | 0.246 | 0.252 | 0.234 | 0.264 |
| 随机 a | 0.291 | 0.293 | 0.284 | 0.315 | 0.342 |

- 全体 D_obs/π 的平均：zeta 0.396，随机 a 0.388。
- HS (1) 不对：x ≥ 0.75 时，zeta 的 D_obs − D(x) 与随机 a 相同（0.154 对 0.156，0.113 对 0.108），Δt_nn 也没有更小。
- HS (2) 很弱：中间 x 格里 zeta 只大 0.006–0.009。
- HS (3) 大体对：0.396 对 0.388。
- 我的预测：(1) 前半不对；Δt_nn 一句对；(3) 对。
- 描述：两类构型的 D_obs 都系统地大于单零点的 D(x)，超出量随 x 增大（0.02 → 0.15）：邻近零点分担跌幅是普遍现象，不是 zeta 特有的。
- A2 对：每个 x 格里，zeta 跨线者的 sd(u) 都小于随机 a（0.22–0.26 对 0.28–0.34）。按局部模型，这就是"给定 (δ, ω) 时下穿偏移的散布更小"。
- 判读：分担跌幅解释不了 x 大时 zeta 偏多：分担在两类构型里一样多。不单调形状的来源仍未找到。

### A1 结果（2026-12-15；rs_c2split.py → c2split_399_{4,12}.txt/.npz）
- 片间相干度 z（片相位独立时约为 1），第 4 窗 / 第 12 窗：

| 构型 | C2 | S² | 4SV | 4V² | X 项 | U² | 2UV |
|---|---|---|---|---|---|---|---|
| zeta | 1.073 / 0.868 | 1.196 / 0.863 | 0.935 / 0.716 | 0.992 / 1.040 | – | 1.145 / 0.848 | 0.888 / 0.867 |
| 随机 a（4 个） | 0.78–1.18 / 0.92–1.33 | 0.74–1.11 / 0.81–1.06 | 0.84–1.19 / 0.88–0.94 | 0.79–1.22 / 0.90–1.04 | 0.97–1.06 / 0.95–1.11 | 0.78–1.16 / 0.86–1.29 | 0.89–1.06 / 0.71–1.16 |
| CAP 终点 | 1.379 / 1.206 | 1.349 / 0.817 | 0.890 / 0.605 | 1.169 / 0.998 | – | 1.378 / 0.971 | 0.946 / 0.928 |
| PROJ2 η = 0.2 | 1.448 / 1.225 | 1.447 / 0.902 | 0.984 / 0.765 | 1.361 / 0.949 | – | 1.417 / 1.032 | 1.118 / 1.083 |
| 自由爬坡 | 2.150 / 2.357 | 1.107 / 0.872 | 0.941 / 1.013 | 1.139 / 1.202 | 1.196 / 1.845 | 1.597 / 1.247 | 1.443 / 1.281 |

- 大小 |Σ_J T_J|/n0（按核平均）。|C2| 与各分项大小之和的比，可以看作各分项之间同相叠加的程度：
  - 第 4 窗：zeta 0.30；随机 a 0.30–0.35；CAP 0.37；PROJ2 0.40；自由爬坡 0.70。
  - 第 12 窗：zeta 0.30；随机 a 0.30–0.37；CAP 0.43；PROJ2 0.43；自由爬坡 0.58。
  - 例：第 4 窗自由爬坡，|C2| 0.114，而 S²、4SV、4V²、X 四项各为 0.053、0.047、0.038、0.025。
- 下穿比例：RH 类的点都是 0.19；随机 a 0.106–0.121；自由爬坡 0.155、0.168。
- 对照登记：
  - 对方：
    - "RH 类的点上，4V² 的相干度保持在随机水平"成立，最大 1.361。
    - "自由爬坡的 4V² 相干度 > 1.44"不成立：1.139、1.202。
    - "增量主要在 S² 和交叉项"：第 4 窗 S² 从 1.196 升到 1.349、1.447，4V² 也升到 1.169、1.361；第 12 窗没有哪一项升高。只在第 4 窗部分成立。
  - 我的："CAP 终点的 z_{VV} 比 zeta 高至少 0.2"不成立：+0.177、−0.042。
- 判读：
  - 同步增量没有落在任何一个分项自身的片间相干上。在自由爬坡里，各分项的相干度都还在随机范围附近，|C2| 变大主要靠分项之间同相叠加（0.30 → 0.58–0.70）。RH 类里的约束爬坡也是这样，只是幅度小（0.30 → 0.37–0.43）。
  - 按上穿/下穿拆，自由爬坡的 U² 和 2UV 相干度升得最多（1.60、1.44；1.25、1.28）。
  - 对证明的含义：把 W_J 拆成有号部分和下穿部分，再分别控制各部分的片间相干，这样控制不住 C2；同步主要是各部分在每片内部的相对相位对齐。

### BS 部分结果：B = ∞ 的近似（PROJ2 η = 0.05），以及各终点用掉的预算（2026-12-15；c2proj2_399_{4,12}_e05.txt/.npz，777 s、1048 s；rs_sphi.py）
- 第 4 窗：
  - O2 ×2.77，84 步，接受 49 步，因 N_off 被拒 58 次；收敛。KKT：活动集 68，正乘子 59，|D|/|D0| 0.026。
  - 终点 Z2 1.550，N_off 0；33 个驼峰落在下限上，最小比 0.048。
- 第 12 窗：
  - O2 ×2.30，102 步，接受 67 步；收敛。KKT：活动集 71，正乘子 66，|D|/|D0| 0.011。
  - 终点 Z2 1.231，N_off 0。
- 各终点用掉的预算 ΣΦ（q = 3%）与 Z2：

| 终点 | 第 4 窗 ΣΦ（倍数） | 第 4 窗 Z2 | 第 12 窗 ΣΦ（倍数） | 第 12 窗 Z2 |
|---|---|---|---|---|
| zeta | 71.2（1） | 1.073 | 93.2（1） | 0.868 |
| CAP，B = 1 | 71.2（1.00） | 1.379 | 93.2（1.00） | 1.206 |
| PROJ2 η = 0.2 | 155.3（2.18） | 1.448 | 175.7（1.88） | 1.225 |
| PROJ2 η = 0.05 | 269.9（3.79） | 1.550 | 296.0（3.18） | 1.231 |

- q = 10% 时的倍数相近：η = 0.05 终点为 1.87、1.77 倍。
- 对照登记：
  - 我的预测"第 4 窗 η = 0.05 终点在 1.48–1.65"对。"B = 4 比 B = 1 至少高 0.08"要等 CAP 的 B = 4 跑完；不过 η = 0.05 终点用了 3.8 倍预算，Z2 已经比 B = 1 高 0.17。
  - 对方的判读：第 4 窗在 B ≈ 3.8 时越过 1.538，差 0.012，按登记算支持 (U2)；第 12 窗从 1.206 到 1.225 再到 1.231，基本饱和，按登记算支持 (U1)。两窗不一致。
- 判读：
  - 第 4 窗的上限随预算持续上升，到 3.8 倍预算时以很小的差距越过分位；第 12 窗在 1.2 附近饱和。
  - 越过的幅度（0.012）远小于自由爬坡（2.15），而且是在 RH 分支里优化 200 多个自由度得到的最大值，不是一次抽样。所以"越过 99.9% 分位"这个判读门槛对优化结果偏严，下结论之前要看 K 变大时的趋势。
  - CAP 的 B = 1.5、2、4 三档还在跑，用来画出第 4 窗的预算曲线。

### 注册：三零点组的对称性 T1–T3，24 窗按 x 汇总 X24（2026-12-15；对方提出；小程序）
- 来源：对方提出一个机制。对称组（u = ½）对片和的贡献是 e^{iLγ_↓}·R_t，R_t = 1 + cos(Lg⁻) + cos(Lg⁺) 为实数；不对称时多出一项 iA_t，A_t = sin(Lg⁺) − sin(Lg⁻)。在 RH 类里 u ∈ [0, 1]，不对称的代价是组内较浅的驼峰变浅，所以预算限制的正是 iA_t 这条同步通道。
- 设置（rs_c2sym.py；模型 M，含 C0；第 4、12 窗；构型：zeta、CAP 终点（B = 1）、PROJ2 η = 0.2、PROJ2 η = 0.05、自由爬坡终点）：
  - 实零点按主和的 Θ′ 定符号。每个下穿点 γ_↓ 和它前后相邻的两个实零点组成一个三零点组，g⁻、g⁺ 为两侧间距。
  - T1（只对 zeta）：组的不对称度 a_t := |g⁺ − g⁻|/(g⁺ + g⁻) 与组内较浅驼峰的深度，求 Spearman 相关。
  - T2：⟨|A_t|⟩，在 L = 2θ′ + d* 处取值；以及 ⟨a_t⟩。
  - T3：把每组的两个上穿点换成对称位置 γ_↓ ∓ (g⁻ + g⁺)/2，使 A_t = 0，其余零点（包括复零点）不动，重算 C_k 和 Z2。
- 预测：
  - T1：对方预测 zeta 的较浅驼峰深度是不对称度的减函数。我同意：按 u 的定义这几乎是必然的。门槛：Spearman ≤ −0.5。
  - T2：
    - 对方：沿 zeta → CAP → η = 0.2 → η = 0.05 → 自由爬坡，⟨|A_t|⟩ 单调上升，并与 |C2|/Σ 的上升同步。
    - 我的：zeta 到 CAP 几乎不变（±10% 以内），因为 CAP 的预算本身就限制了不对称；只有 η = 0.05 和自由爬坡明显上升。
  - T3：
    - 对方：对称化以后，RH 类终点的 Z2 回落到接近 zeta 的水平；自由爬坡回落得少。
    - 我的：CAP 终点对称化后的增益仍超过原增益的一半，即 Z2_sym(CAP) − Z2_sym(zeta) ≥ ½(Z2(CAP) − Z2(zeta))，两窗都如此。
- X24 设置：用 HT 的 24 窗数据（zeta、rand0、rand1），对每个右侧零点重算 ω = θ′ + Im(f″/(2f′))，算出 x = δω；按 x 分格汇总 zeta 个数 ÷（随机 a 个数 / 2），标准误按泊松计。
- X24 预测：
  - 对方：x ≥ 0.75 的"偏多"可能不显著，更稳妥的说法是"没有缺额"。
  - 我的：[0.75, 1) 的汇总比值在 0.95–1.15 之间，与 1 的差不超过 2 个标准误；中间段 [0.25, 0.75) 的缺额仍然显著（比值 < 0.9）。

### X24 结果（2026-12-15；rs_x24.py，24 窗，zeta 与 rand0、rand1；13 s）

| x 格 | [0, .25) | [.25, .5) | [.5, .75) | [.75, 1) | [1, ∞) |
|---|---|---|---|---|---|
| zeta 个数 | 7448 | 5455 | 3281 | 1177 | 123 |
| 随机 a 个数 / 2 | 7924.5 | 6422.5 | 3488.0 | 1065.0 | 126.0 |
| 比值 | 0.940 ± 0.013 | 0.849 ± 0.014 | 0.941 ± 0.020 | 1.105 ± 0.040 | 0.976 ± 0.107 |

- 我的预测部分不对：
  - [0.75, 1) 的比值 1.105 在 0.95–1.15 之内，但与 1 相差 2.6 个标准误，超过登记的 2 个；
  - 中间段只有 [0.25, 0.5) 低于 0.9，[0.5, 0.75) 是 0.941。
- 对方的"可能不显著"：按 24 窗汇总，[0.75, 1) 偏多约 2.6 个标准误，不能当作噪声；[1, ∞) 没有偏多。
- 描述：缺额在 [0.25, 0.5) 最大（−15%），两侧各约 −6%（[0, 0.25) 和 [0.5, 0.75)），[0.75, 1) 反而多 10%。
- 判读：不单调的形状在 24 窗汇总里仍然存在，峰值缺额在 x ≈ 0.25–0.5，跌幅 D(x) ≈ 1.2–0.5 弧度。来源未明。

### T1–T3 结果（2026-12-15；rs_c2sym.py → c2sym_399_{4,12}.txt/.npz，各约 30 s）
- T1 对：zeta 三零点组的不对称度与组内较浅驼峰深度的 Spearman 相关为 −0.596、−0.603（组数 706、723）。较浅驼峰深度的中位数：不对称度 < 0.1 的组 0.71、0.67，> 0.4 的组 0.17、0.17。
- T2、T3（第 4 窗 / 第 12 窗）：

| 构型 | 组数（共用零点的冲突） | ⟨\|A_t\|⟩ | ⟨不对称度⟩ | Z2 → 对称化后 |
|---|---|---|---|---|
| zeta | 706（270）/ 723（271） | 0.866 / 0.850 | 0.283 / 0.295 | 1.073 → 1.056 / 0.868 → 0.916 |
| CAP（B = 1） | 700（262）/ 730（284） | 0.889 / 0.878 | 0.293 / 0.300 | 1.379 → 1.313 / 1.206 → 0.953 |
| PROJ2 η = 0.2 | 703（264）/ 739（285） | 0.881 / 0.879 | 0.315 / 0.320 | 1.448 → 1.465 / 1.225 → 0.921 |
| PROJ2 η = 0.05 | 699（259）/ 737（282） | 0.872 / 0.848 | 0.335 / 0.336 | 1.550 → 1.459 / 1.231 → 0.977 |
| 自由爬坡 | 518（183）/ 579（191） | 0.900 / 0.880 | 0.316 / 0.321 | 2.150 → 1.670 / 2.357 → 1.568 |

- C_k 在对称化前后的变化与 Z2 不同步。例如第 12 窗 zeta 的 C_k 从 0.0433 变成 0.0600，Z2 只从 0.868 变成 0.916：对称化同时改变了大小和片间相干。
- 限制：约 37%–39% 的组与相邻组共用一个上穿零点（模式为上、下、上、下、上）。共用零点只按先到的组移动，所以对称化只做了一部分。
- 对照登记：
  - T2：
    - 对方"⟨|A_t|⟩ 沿序列单调上升"不对：⟨|A_t|⟩ 在 0.85–0.90 之间，基本不动。t 上的不对称度沿 RH 序列只温和上升（0.283 → 0.335，0.295 → 0.336）。
    - 我的"zeta 到 CAP 在 ±10% 以内"对（+2.7%、+3.3%）；"η = 0.05 和自由爬坡明显上升"：⟨|A_t|⟩ 不对，不对称度对 η = 0.05 成立（+18%、+14%）。
  - T3：
    - 对方"RH 类终点对称化后回落到接近 zeta、自由爬坡回落得少"：第 4 窗不对，CAP、η = 0.2、η = 0.05 保留了 84%–109% 的增益；第 12 窗对，只保留 2%–17%。"自由爬坡回落得少"两窗都不对：自由爬坡回落最多。
    - 我的"保留一半以上"：第 4 窗对，第 12 窗不对。
- 判读：
  - 结果依窗口而定。第 12 窗里，RH 类爬坡的增益几乎全靠三零点组的不对称；第 4 窗里不是。
  - 自由爬坡的增益两窗都有相当一部分来自组的不对称（Z2 回落 0.48、0.79），对称化后仍在分位以上（1.67、1.57），剩下的部分来自复零点和其余零点。
  - 所以"预算通过限制组的不对称来限制同步"在第 12 窗上成立，在第 4 窗上不是主要通道。这与预算分档两窗的差别（第 4 窗继续涨、第 12 窗饱和）方向一致。

### BS 前三档作废并重跑（2026-12-15）
- 第一次跑的 B = 4、2、1.5 都失败了：预算宽松时线性化的预算面不起作用，梯度方向直接把最浅的驼峰推到相撞，每步都被丢弃，60 步后几乎原地停下（O2 ×1.08）。
- 修正：每步的目标改为 min(B, ΣΦ_当前 + 2)，即每步 ΣΦ 最多增加 2；相撞的试探步不再直接丢弃，而是收紧余量后重投影。
- 预算绑紧时（B = 1）这个修正几乎不起作用，但第一次 B = 1 的计数丢弃里包含相撞，处理方式变了，所以 B = 1 也用新代码重跑一次作核对。
- 新结果写入 c2cap2_399_{4,12}_q03_b{4,2,1p5,1}。

### 描述：同一条水平线上的回退簇（2026-12-15；用户问"会不会是隔着几个零点就有几个不互斥的"；事后描述，没有事先登记；rs_chain.py，主和模型，第 4、12 窗）
- 背景：T3 里约 38% 的三零点组与相邻组共用零点。两个下穿点之间只隔一个上穿点时，两个回退跨的是同一条水平线：Θ 在 ℓ 附近来回，ℓ 被穿过 5 次或更多次。
- 定义：
  - 同线簇：相邻下穿点之间恰好隔一个零点的最长串。
  - 下穿点之间的零点间隔 k：k = 2 为同一条线；k = 3 为相邻一条线；以此类推，相隔 k − 2 条线。
  - 独立放置的参照：每条线上的回退数按泊松分布，均值 λ = 下穿数 / 被经过的线数；此时落在多回退线上的下穿点比例为 1 − e^{−λ}。

| 构型 | 下穿 | 线数 | λ | 簇内比例（独立放置） | 簇大小 1/2/3/4+ |
|---|---|---|---|---|---|
| zeta，第 4 窗 | 699 | 2308 | 0.303 | 0.617（0.261） | 268/96/45/23 |
| zeta，第 12 窗 | 718 | 2362 | 0.304 | 0.596（0.262） | 290/96/33/30 |
| 随机 a，4 个 | 298–351 | 2184–2242 | 0.136–0.159 | 0.389–0.461（0.128–0.147） | 例：182/40/8/3 |

- 间隔 k 的分布（zeta 第 4 窗，k = 1..11, 12+）：1, 267, 74, 80, 45, 36, 37, 33, 18, 20, 7, 80。最多的是同一条线（k = 2），其次是相隔一、两条线。
- 判读：
  - 回退明显扎堆在同一条水平线上：zeta 约 60% 的下穿点在同线簇里，是独立放置的 2.3 倍；随机 a 也扎堆（约 3 倍），但绝对比例低。
  - zeta 的 708 个回退只用了约 430 条不同的线。
  - 这说明 T3 按单个下穿点分组不合适，应按同线簇（2k + 1 个零点）分组；PC 的有序和缺额的形状也可能与同线簇有关。这一点未检验。

### 预算分档重跑仍失败；按同层串的 T3R、E1、E2、H_run 登记（2026-12-15）
- 预算分档重跑：每步 ΣΦ 增量设上限后，B = 4、2 仍然停滞（O2 ×1.10–1.11，步长缩到 1e−4 以下）。现在是零点对被推出线外、因 N_off 被拒；原因仍是预算宽松时投影不起作用，梯度只压少数几个最浅的驼峰。已停掉。
  - 要得到真正受预算约束的最大值（B > 1），需要把 PROJ2 的逐驼峰保护和总预算放进同一个投影，这是新算法，暂不做。
  - 预算曲线的下界先用已有终点：PROJ2 η = 0.5、0.2、0.05 分别用掉的预算（第 4 窗 1.15、2.18、3.79 倍，第 12 窗 1.13、1.88、3.18 倍），对应 Z2 为 1.307、1.448、1.550 和 1.112、1.225、1.231；加上 CAP 的 B = 1：1.379、1.206。
- 同层串：在 RH 类里，层号相同的相邻零点合成一串，形式为 上（下 上）*。两个相邻零点都是上穿时，就在它们之间分串。
- T3R 设置（rs_c2run.py；模型 M；第 4、12 窗；zeta、CAP、η = 0.2、η = 0.05、自由爬坡）：
  - 每串关于首尾中点 γ_c 反射对称化：第 i 个零点放到 γ_c + (z_i − z_{n−1−i})/2，中间那个放到 γ_c。然后重算 C_k、Z2，并报告串长分布。
  - 自由爬坡只对实零点分串，复零点不动。
- E1：zeta 与各终点实零点个数相同时，按零点序号对应，用 zeta 的上/下模式分串。比较长度 ≥ 3 的串在 L_c 处 R_u 的符号，报告变号比例。
- E2：同样对应。报告长度 ≥ 3 的串中，"有效相位变化 |Δ(L_c γ_c)| > π/2 且 |ΔA_u| < 0.1"的比例，作为集体模式的候选。对方说的"附近左侧零点同时移动"这一部分没有做。
- H_run 设置（rs_hrun.py；主和模型；24 窗；zeta、rand0、rand1）：
  - 每个右侧零点按 x 分格，再按其下穿点所在串的长度分成 3、≥ 5、"无"三类。"无"表示 0.3 以内没有可配的下穿点，即不跨线。
  - 配对方式：按距离由近到远，一对一贪心配对。
- 预测：
  - T3R：
    - 对方：按串对称化后，第 12 窗 RH 类终点的增益基本消失，第 4 窗靠 (α)、(γ) 通道保留。
    - 我的：与 T3 同一格局，第 4 窗保留 ≥ 一半，第 12 窗 < 30%。
  - 串长分布：长串（≥ 5）的比例 zeta 高于随机 a。这一点在同线簇描述里已经看到（约 60% 对 40%–46%），不算新预测。
  - E1：
    - 对方：第 4 窗终点上 R_u 变号的串明显多于第 12 窗。
    - 我的：两窗变号比例差不到 1.5 倍（把握低）。
  - E2：只作描述。
  - H_run：
    - 对方：
      - (1) x ∈ [0.75, 1) 的右侧零点，处在长度 ≥ 5 的串里的比例，zeta 明显高于随机 a；
      - (2) 长串更多；
      - (3) 中间 x 的缺额主要出现在长度为 3 的串里。
    - 我的：(1) 成立；(3) 不成立，长度为 3 和 ≥ 5 的两类在中间 x 都有缺额。

### T3R、E1、E2、H_run 结果（2026-12-15；rs_c2run.py → c2run_399_{4,12}.txt；rs_hrun.py，24 窗）
- 串长分布（模型 M，zeta 第 4 窗）：长度 1、3、5、7、≥9 的串各 1877、269、99、45、23 个；不规则的串 0–3 个。各 RH 类终点的分布几乎不变。自由爬坡的长串更少（65、33、16）。
- T3R（按串对称化）后的 Z2，以及保留下来的增益比例：
  - 第 4 窗：zeta 1.073 → 1.119。CAP 1.379 → 1.296（保留 58%）；η = 0.2 1.448 → 1.348（61%）；η = 0.05 1.550 → 1.318（42%）；自由爬坡 2.150 → 1.899（72%）。
  - 第 12 窗：zeta 0.868 → 0.955。CAP 1.206 → 1.047（27%）；η = 0.2 1.225 → 0.964（3%）；η = 0.05 1.231 → 0.995（11%）；自由爬坡 2.357 → 1.376（28%）。
  - 对照登记：
    - 我的"第 4 窗 ≥ 一半、第 12 窗 < 30%"：第 12 窗对；第 4 窗 CAP、η = 0.2 对，η = 0.05（42%）不对。
    - 对方"第 12 窗增益基本消失、第 4 窗保留"：大体对。
- E1（长度 ≥ 3 的串里 R_u 变号的比例）：第 4 窗 0.076、0.094、0.112；第 12 窗 0.108、0.108、0.113。
  - 对方"第 4 窗明显更多"不对；我的"差不到 1.5 倍"对。
- E2：两窗所有终点上，满足"|Δ(L_c γ_c)| > π/2 且 |ΔA_u| < 0.1"的串都是 0 个。这些爬坡里零点移动很小，单个串的有效相位变化都达不到 π/2：整串平移这条通道（γ）基本没用到。
- H_run（主和模型，24 窗；右侧零点按下穿点所在串的长度分为 3、≥ 5、"无"）：

| x 格 | zeta：3 / ≥5 / 无 | 随机 a（÷2）：3 / ≥5 / 无 | zeta 中 ≥5 的比例 | 随机 a 跨线者中 ≥5 的比例 |
|---|---|---|---|---|
| [0, .25) | 3185 / 4225 / 38 | 2962 / 1773.5 / 3189 | 0.567 | 0.375 |
| [.25, .5) | 2067 / 3357 / 31 | 1085 / 954 / 4383.5 | 0.615 | 0.468 |
| [.5, .75) | 1084 / 2171 / 26 | 235 / 314 / 2939 | 0.662 | 0.572 |
| [.75, 1) | 272 / 886 / 19 | 29.5 / 57 / 978.5 | 0.753 | 0.659 |
| [1, ∞) | 8 / 107 / 8 | 0 / 4.5 / 121.5 | 0.870 | 1.0 |

  - 全部串的长度分布（24 窗）：zeta 为 45730、6616、2319、977、691（长度 1、3、5、7、≥9）；随机 a 为 47633.5、4311.5、942.5、254.5、103（÷2）。长串 zeta 多 2.5–6.7 倍。
  - 对照登记：
    - (1) 对：x ∈ [0.75, 1) 中处在长串里的比例 zeta 0.753，随机 a 全体 0.054；只看跨线者，随机 a 为 0.659，zeta 仍更高。
    - (2) 对。
    - (3) 无法按原定方式判：随机 a 的右侧零点大多不跨线（"无"占 50%–90%），zeta 在 3 和 ≥ 5 两类里都比随机 a 多。总缺额完全来自"无"这一类：zeta 几乎没有不跨线的右侧零点。
  - 我的预测：(1) 对；(3) 不适用。
- 判读：
  - 跌幅小的右侧零点能跨线，主要是因为它处在长串里：Θ 本来就在那条线附近停留。在随机 a 的跨线者里也是这样，比例随 x 上升（0.375 → 0.659）。zeta 的长串多 2.5–6.7 倍，所以 zeta 能"容纳"更多跌幅小的右侧零点。这与 [0.75, 1) 偏多相容，但还没有定量地推出 +10%。
  - 第 12 窗的同步几乎全靠串内结构（按串对称化后只剩 3%–27%），第 4 窗约一半靠串内结构。两窗都没有用到整串平移。

### 注册：按串类别拆 W_J（CLS）、同线优势比逐级检验（HD）、DEP-2 按串段拆分（D2S）、第 20 窗（W20）（2026-12-15；对方提出；小程序）
- 背景：对方提出单个零点（长度 1 的串）是第四条通道 (δ)，在 RH 类里基本免费；(U1) 拆成 (U1-串) 与 (U1-单)。对方又提出 H_dens：同线聚集的规律是普适的，zeta 长串多完全来自它的跨线密度。
- CLS 设置（rs_c2cls.py；模型 M；第 4、12 窗；zeta、CAP（B = 1）、PROJ2 η = 0.2、PROJ2 η = 0.05、自由爬坡）：
  - 实零点按同层串分类：单点（长度 1）、长度 3、长度 ≥ 5；复零点另成一类 X。
  - W_J = W_1 + W_3 + W_5 + W_X。C2 = Σ_J W_J² 拆成 6 个平方/交叉项：11、33、55、2·13、2·15、2·35，另加含 X 的项。
  - 每项的贡献定义为它在总和方向上的投影：P_T := Σ_j k_j Re(T(L_j)·conj(C2(L_j)))/|C2(L_j)| / n0，所以 Σ_T P_T = C_k，增益 ΔC_k = Σ_T ΔP_T（zeta → 终点）。
  - 对原构型和按串对称化后的构型（T3R 的做法）各算一遍；同时报告每项的大小和片间相干度 z。
  - 注意：此前的增益是按 Z2 报的，这里按 C_k 拆，两者的归一化不同。
- CLS 预测：
  - 对方：第 4 窗对称化后剩下的增益主要落在单点项（11）和单点 × 串的交叉项（13、15）上；第 12 窗的增益主要落在串的类别（33、55、35）里。
  - 我的（把握低）：两窗原构型的 ΔC_k 中，单点 × 串的交叉项（13 + 15）都占 ≥ 40%，因为单点约占零点的一半，交叉项的项数与平方项同量级。
- HD 设置（rs_hd.py；主和模型；24 窗；zeta、rand0、rand1）：
  - 每条水平线上的回退个数 n（= 该层串的下穿点数），λ := 下穿数 / 层数。
  - 逐级延续概率 c_k := P(n ≥ k+1 | n ≥ k)，k = 1, 2, 3。在同一 λ 下，泊松分布的对应值为 c_k^P(λ)。
  - 逐级优势比 OR_k := [c_k/(1 − c_k)] / [c_k^P/(1 − c_k^P)]。
  - 随机 a 按窗汇总（48 个样本）给出 OR_k 的均值和标准误，zeta 24 窗汇总给出自己的 OR_k。
  - H_dens 的强形式：OR_k 与 λ 无关、对 zeta 与随机 a 相同。用随机 a 的 OR_k 和 zeta 的 λ，预测 zeta 长度 5、7、≥ 9 的串数，与实测比较。
- HD 预测：
  - 对方：zeta 的 OR_k 与随机 a 相同，预测的长串倍数复现 2.5、3.8、6.7。
  - 我的（把握低）：OR_1 相同（对方用现有数字已算出 4.27 对约 4.6）；OR_2、OR_3 zeta 更大，即长串有额外的聚集，预测会低估 zeta 的 ≥ 9 串。
- D2S 设置（主和模型，zeta 第 4、12 窗）：
  - 网格上 Θ = θ + arg f 连续展开。每个网格点按最近的水平线定层号，归到该层的串类别：单点、长度 3、长度 ≥ 5。
  - 分段累加 −(1/2π)∫ log|2cos Θ| dt，与各类串里右侧零点的 Σδ 比较。右侧零点按与下穿点的一对一配对（同 H_run）归类。
- D2S 预测：
  - 对方：两种份额按段大致对应，误差主要来自尺度为 δ 的泊松拖尾。
  - 我的：单点段的份额在全体的 ±10% 以内（接近 0）；长度 3 和 ≥ 5 两段的积分份额与各自 Σδ 的份额相差不超过 10 个百分点。
- W20 设置：第 20 窗跑 CAP（q = 3%，B = 1）和 PROJ2 η = 0.05，读数同前。
- W20 预测（只有我的）：CAP 终点 Z2 在 1.15–1.45；η = 0.05 终点 Z2 ≤ 1.60。
- 对方提的"单个零点位移与附近左、右侧零点位移的相关"需要先求出左侧零点并在 zeta 与终点之间配对，这一轮先不做。

### CLS、HD、D2S 结果（2026-12-15；rs_c2cls.py → c2cls_399_{4,12}.txt；rs_hd.py）
- CLS：ζ → 终点的 ΔC_k 按项分到的份额。11 是单点平方，33、55 是长度 3、≥ 5 串的平方，13、15、35 是交叉项，X 是复零点项。

| 窗、构型 | ΔC_k | 11 | 33 | 55 | 13 | 15 | 35 | X |
|---|---|---|---|---|---|---|---|---|
| 4，CAP | +0.0147 | +0.37 | +0.18 | +0.10 | −0.03 | +0.22 | +0.16 | 0 |
| 4，η = 0.2 | +0.0222 | +0.28 | +0.11 | −0.02 | +0.16 | +0.26 | +0.22 | 0 |
| 4，η = 0.05 | +0.0280 | +0.17 | +0.12 | +0.02 | +0.21 | +0.21 | +0.27 | 0 |
| 4，自由爬坡 | +0.0629 | +0.37 | +0.11 | −0.00 | +0.09 | +0.04 | +0.09 | +0.31 |
| 4，CAP，按串对称化后 | +0.0069 | +1.16 | +0.45 | −0.55 | −0.14 | −0.13 | +0.22 | 0 |
| 4，η = 0.2，对称化后 | +0.0116 | +1.04 | +0.26 | −0.27 | −0.30 | −0.31 | +0.58 | 0 |
| 4，η = 0.05，对称化后 | +0.0088 | +1.51 | +0.62 | −0.90 | −0.27 | −0.60 | +0.64 | 0 |
| 12，CAP | +0.0158 | −0.40 | +0.17 | +0.60 | +0.34 | +0.30 | −0.02 | 0 |
| 12，η = 0.2 | +0.0218 | −0.29 | +0.32 | +0.39 | +0.24 | +0.12 | +0.23 | 0 |
| 12，η = 0.05 | +0.0284 | −0.22 | +0.28 | +0.49 | +0.17 | +0.10 | +0.18 | 0 |
| 12，自由爬坡 | +0.0635 | +0.19 | +0.08 | +0.13 | +0.14 | +0.07 | +0.01 | +0.39 |

  - 第 12 窗对称化后的 ΔC_k 只有 +0.0020 到 +0.0035，分母太小，份额没有意义，不列。
  - 对照登记：
    - 对方"第 4 窗对称化后剩下的增益主要在单点项和单点 × 串交叉项"：单点项对（1.04–1.51），交叉项 13、15 不对（是负的）。
    - 对方"第 12 窗的增益主要在串的类别里"：对。33 + 55 + 35 合计 0.75、0.94、0.95，单点项为负（−0.40、−0.29、−0.22）。
    - 我的"两窗原构型中 13 + 15 都 ≥ 40%"不对：第 4 窗 0.19、0.42、0.42，第 12 窗 0.64、0.36、0.27。
  - 判读：第 4 窗约一半的增益在串内结构上，另一半落在单个零点之间（单点平方项）；第 12 窗的增益在串上，单个零点起反作用。两窗用的同步通道不同。
- HD（24 窗；每层回退数 n 的分布；c_k := P(n ≥ k+1 | n ≥ k)；OR_k := 相对同一 λ 下泊松分布的优势比；误差为按样本自助法）：
  - zeta：λ = 0.3061。n = 0、1、2、3、4、≥5 的层数为 45730、6624、2327、978、419、272。P(n ≥ 1) = 0.1885（泊松 0.2637）。c_1..3 = 0.376、0.418、0.414（泊松 0.145、0.099、0.075）。OR_1..3 = 3.55 ± 0.05、6.50 ± 0.17、8.67 ± 0.37。
  - 随机 a（48 个样本）：λ = 0.1391。层数为 95267、8624、1900、510、164、42。P(n ≥ 1) = 0.1055（泊松 0.1299）。c_1..3 = 0.233、0.274、0.288（泊松 0.068、0.046、0.035）。OR_1..3 = 4.16 ± 0.08、7.84 ± 0.35、11.29 ± 1.14。
  - 用随机 a 的 OR 和 zeta 的 λ 预测 zeta（24 窗合计）：

| 量 | 预测 | 实测 |
|---|---|---|
| P(n ≥ 1) | 0.174 | 0.1885 |
| n = 2 的层数 | 2177 | 2327 |
| n = 3 的层数 | 982 | 978 |
| n ≥ 4 的层数 | 903 | 691 |

  - 对照登记：
    - 对方（OR 相同、复现倍数）部分对：zeta 的 OR 每一级都显著小于随机 a（OR_1 相差约 6 个标准误）；但 n = 2、3 的预测在 7% 以内，n ≥ 4 高估 31%。
    - 我的"OR_2、OR_3 zeta 更大"不对：是更小。
  - 判读：zeta 长串多，主要可以由它的跨线密度更高（λ 约为 2.2 倍）加上近乎普适的聚集规律解释。zeta 本身的聚集（相对自己 λ 下的泊松）反而略弱于随机 a，最长的串更少。
- D2S（zeta，第 4、12 窗；DEP-2 积分按串段分，Σδ 按串类分）：

| 窗 | 积分份额：单点 / 3 / ≥5 / 未归类 | Σδ 份额：单点 / 3 / ≥5 / 未配对 | 积分总和对 Σδ |
|---|---|---|---|
| 4 | −0.025 / 0.322 / 0.703 / −0.000 | 0.000 / 0.299 / 0.686 / 0.016 | 65.29 对 65.47 |
| 12 | −0.038 / 0.365 / 0.673 / −0.000 | 0.000 / 0.339 / 0.652 / 0.009 | 68.27 对 68.48 |

  - 对照登记：对方的预测对；我的预测对：单点段 −2.5%、−3.8%；长度 3 和 ≥ 5 两段的差都在 3 个百分点以内。
  - 判读：在 RH 类里，右侧零点的深度和逐段等于 Θ 在该段水平线附近的停留。单点段（Θ 单调穿过）贡献约为 0，略负。长度 ≥ 5 的串承担约 70% 的深度。

### W20 结果（2026-12-15；c2cap_399_20_q03.txt/.npz，943 s；c2proj2_399_20_e05.txt/.npz，660 s；rs_sphi.py）
- 第 20 窗起点 zeta：Z2 1.207，C_k 0.0513，N_off 0；驼峰 ΣΦ(3%) = 73.9，低于 m_* 的驼峰 118 个。
- CAP（q = 3%，B = 1；代码是加了每步 ΣΦ 增量上限的新版，B = 1 时预算一直绑紧）：
  - O2 0.00301 → 0.00509（×1.69），151 步，接受 94 步；驼峰相撞后重投影 36 次，因预算被拒 250 次，因 N_off 被拒 0 次；收敛。
  - 终点 ΣΦ 73.912，预算 73.931；低于 m_* 的驼峰 121 个；∇O2 与 ∇ΣΦ 的余弦 0.985；乘子 λ = 2.76e−5。
  - 终点 Z2 1.435，C_k 0.0662，N_off 0。
- PROJ2 η = 0.05：
  - O2 ×2.41，60 步，接受 45 步，因 N_off 被拒 11 次；收敛。KKT：活动集 69，正乘子 62，|D|/|D0| 0.026。
  - 终点 Z2 1.588，N_off 0；31 个驼峰在下限上，最小比 0.044。
  - 用掉的预算 ΣΦ(3%) = 284.8，为 3.85 倍；按 10% 分位算为 1.79 倍。
- 对照登记（我的）：CAP 终点在 1.15–1.45，对（1.435）；η = 0.05 终点 ≤ 1.60，对（1.588）。
- 三窗汇总（起点 → CAP B = 1 → η = 0.05）：
  - 第 4 窗：1.073 → 1.379 → 1.550（3.79 倍预算）；
  - 第 12 窗：0.868 → 1.206 → 1.231（3.18 倍）；
  - 第 20 窗：1.207 → 1.435 → 1.588（3.85 倍）。
- 判读：
  - 预算等于 zeta 自己的 ΣΦ 时，三窗都在 99.9% 分位之下（余量 0.16、0.33、0.10）。
  - 不加预算（η = 0.05）时，三窗中两窗越过分位（+0.012、+0.050），一窗没有（−0.31）。第 20 窗是第二个"预算放开后继续上升"的例子；第 12 窗仍是唯一饱和的。

### 注册：起点处的一阶检验 G1、参照方向的转动分解 ROT、负二项检验 NB（2026-12-15；对方提出；小程序）
- 背景：
  - 对方认为第 12 窗单点项为负的原因不是间接的 RH 约束，而是两件事：(i) 参数只有 69 个尾部相位，起点处预算绑紧，第一步必须沿预算中性方向 v 走，哪一类被牺牲由一阶几何决定；(ii) P_T 投影在 u = C2/|C2| 上，u 转动时，P_11 即使不动也会下降。
  - 对方又提出 H_NB：每层回退数 n | 层 ~ Poisson(λG)，G ~ Gamma(r, 1/r)，r 近似普适（随机 a 拟合 r = 0.260，zeta 拟合 r = 0.282）；用随机 a 的 r 加 zeta 的 λ，预测 zeta 的 n 分布，只在 n ≥ 5 上高估（352 对 272）。
- G1 设置（rs_c2grad.py；模型 M；第 4、12、20 窗；在 zeta 处）：
  - v := ∇_ψO2 − (⟨∇O2, ∇ΣΦ⟩/|∇ΣΦ|²)∇ΣΦ（ψ 为尾部素数相位；ΣΦ 的 m_* 取 zeta 的 3% 分位；∇O2 用解析梯度，∇ΣΦ 用驼峰深度的解析梯度）。
  - dP_T(v)：沿 v/rms(v) 做中心差分，步长 1e−4，T ∈ {11，串 = 33 + 55 + 35，交叉 = 13 + 15}。
  - ∇P_11 和 ∇P_串：对 69 个尾部坐标逐个做中心差分（步长 1e−4），去掉 ∇ΣΦ 方向的分量后求余弦。零点分类在每个扰动点上重新计算。
- G1 预测：
  - 对方：第 12 窗 dP_11(v) < 0 < dP_串(v)；第 4 窗 dP_11(v) > 0；两窗的余弦都为负（相位竞争）。
  - 我的（把握低）：dP_11(v) 的符号在三窗里都与终点 ΔP_11 的符号一致（第 4、20 窗为正，第 12 窗为负）；余弦的绝对值 < 0.3，竞争不强。
- ROT 设置：
  - 在各终点（CAP、η = 0.2（只有第 4、12 窗）、η = 0.05）上，把 ΔP_T 拆成真实移动 (1/n0)Σ_j k_j Re((T_1 − T_0) ū_0) 和参照转动 (1/n0)Σ_j k_j Re(T_1 (ū_1 − ū_0))，T 取 11、串、交叉三类。
- ROT 预测：
  - 对方（隐含）：第 12 窗 ΔP_11 为负，主要来自参照转动。
  - 我的：第 12 窗 ΔP_11 的转动部分为负，且占 ΔP_11 的一半以上；第 4 窗 ΔP_11 的真实移动部分为正。
- NB 设置（rs_nb.py；主和模型 24 窗；以及模型 M 各终点）：
  - 负二项（Gamma 混合泊松）的似然：用 n = 0、1、2、3、4、≥ 5 六档计数，λ 取样本均值（≥ 5 档用实际 n 计入均值），对 r 做极大似然。
  - 报告 zeta、随机 a 的合并 r 和自助标准误（按样本重抽 400 次）；逐窗拟合的 r（zeta 每窗 1 个样本，随机 a 每窗 2 个样本合并），以及它与 λ 的 Spearman 相关；全部终点（第 4、12、20 窗的 CAP、η = 0.2、η = 0.05、自由爬坡）的 (λ, r)。
- NB 预测：
  - 对方：逐窗 r 与窗口和 λ 无关；RH 类终点的 (λ, r) 与 zeta 在误差内相同。
  - 我的：同意后一条（终点的串长分布几乎不变）；逐窗 r 与 λ 的 Spearman 相关 |ρ| < 0.4。
- 两步法按对方第四节改三处：代理改为 Σ_{线外} (Im γ)²；位移读数改成一阶分解份额 s_• = Cov(Δγ, ·)/Var(Δγ)；μ 取两个值。这一项在 G1、ROT、NB 之后另行登记。

### NB 结果（主和模型，24 窗；2026-12-15；rs_nb.py）
- 拟合方式：λ 取样本均值（n ≥ 5 按实际 n 计入），对 r 做六档计数的极大似然；误差为按样本重抽 400 次的自助标准误。
- zeta（24 个样本）：λ = 0.3081，r = 0.282 ± 0.004。
  - n = 0..4、≥ 5 的实测层数：45730、6624、2327、978、419、272；拟合值：45759、6735、2255、896、384、322。
  - 逐窗 r：均值 0.283，标准差 0.021（与自助法估计的单窗散布 0.021 相同），范围 0.246–0.321；Spearman(λ, r) = +0.259（p = 0.22）。
- 随机 a（48 个样本）：λ = 0.1392，r = 0.260 ± 0.007。
  - 实测层数：95267、8624、1900、510、164、42；拟合值：95270、8638、1898、499、142、61。
  - 逐窗 r（每窗 2 个样本合并）：均值 0.264，标准差 0.033（自助法估计 0.033），范围 0.208–0.332；Spearman(λ, r) = −0.035（p = 0.87）。
- 用随机 a 的 r = 0.260 和 zeta 的 λ = 0.3081 预测 zeta：45987、6484、2216、905、400、358，实测 45730、6624、2327、978、419、272。
- 对照登记：
  - 对方"逐窗 r 与窗口和 λ 无关"对：两类的逐窗散布都等于抽样误差，与 λ 无相关。
  - 我的"|ρ| < 0.4"对。
  - "RH 类终点的 (λ, r) 与 zeta 相同"要等 G1 脚本里各终点的计数，另记。
- 描述：
  - r 不完全普适：zeta 0.282 ± 0.004，随机 a 0.260 ± 0.007，相差约 2.7 个标准误。
  - n ≥ 5 档的尾部偏薄不是 zeta 独有的：随机 a 也比自己的拟合少（42 对 61，约 2.4 个标准误），zeta 是 272 对 322。负二项在 n ≥ 5 上对两类都略高估。

### G1、ROT 与终点 NB 结果（2026-12-15；rs_c2grad.py → c2grad_399_{4,12,20}.txt，各约 150 s）
- 起点 zeta 处的梯度：
  - 第 4 窗：|∇O2| = 4.66e−3，|∇ΣΦ| = 3.09e2，两者夹角余弦 0.215；
  - 第 12 窗：3.32e−3、2.17e3，余弦 0.041；
  - 第 20 窗：没有打印这一行。
- G1：沿预算中性方向 v 的一阶增益（每单位 rms 步长）：

| 窗 | dP_11(v) | dP_串(v) | dP_交叉(v) | 合计 | cos(∇P_11, ∇P_串)（预算中性子空间内 / 不投影） |
|---|---|---|---|---|---|
| 4 | +0.0650 | +0.1201 | +0.1659 | +0.3510 | +0.159 / +0.166 |
| 12 | +0.0241 | +0.1786 | +0.0266 | +0.2293 | −0.993 / −0.993 |
| 20 | +0.0170 | +0.1930 | +0.1423 | +0.3524 | −0.141 / −0.126 |

  - 对照登记：
    - 对方"第 12 窗 dP_11(v) < 0 < dP_串(v)"：不对，dP_11(v) 为 +0.024；"第 4 窗 dP_11(v) > 0"：对。
    - 对方"两窗余弦都为负"：第 12 窗对（−0.993），第 4 窗不对（+0.159）；第 20 窗为 −0.141。
    - 我的"dP_11(v) 的符号与终点 ΔP_11 一致"：第 12 窗不对；"|余弦| < 0.3"：第 4、20 窗对，第 12 窗不对。
  - 描述：第 12 窗的余弦 −0.993 几乎是 −1。在第 12 窗的 zeta 处，单点部分 T_11 和串部分 T_串 方向几乎相反、互相抵消（A1 中 zeta 的 |C2|/Σ 只有 0.30），所以任何改变参照方向 u 的移动，都会让 P_11 与 P_串 反向变化。这是相位竞争最直接的形式。
- ROT：ΔP_T 拆成真实移动和参照转动，两部分之和等于 ΔP_T；各项合计等于 ΔC_k。

| 窗、终点 | 11：移动 / 转动 | 串：移动 / 转动 | 交叉：移动 / 转动 | X：移动 / 转动 |
|---|---|---|---|---|
| 4，CAP | +0.0045 / +0.0009 | +0.0072 / −0.0006 | +0.0004 / +0.0024 | 0 / 0 |
| 4，η = 0.2 | +0.0052 / +0.0009 | +0.0064 / +0.0005 | +0.0024 / +0.0069 | 0 / 0 |
| 4，η = 0.05 | +0.0059 / −0.0011 | +0.0088 / +0.0025 | +0.0012 / +0.0107 | 0 / 0 |
| 4，自由爬坡 | +0.0190 / +0.0045 | +0.0052 / +0.0069 | +0.0024 / +0.0055 | +0.0133 / +0.0060 |
| 12，CAP | −0.0024 / −0.0039 | +0.0059 / +0.0060 | +0.0037 / +0.0064 | 0 / 0 |
| 12，η = 0.2 | −0.0036 / −0.0028 | +0.0115 / +0.0090 | +0.0051 / +0.0026 | 0 / 0 |
| 12，η = 0.05 | −0.0044 / −0.0019 | +0.0188 / +0.0082 | +0.0044 / +0.0033 | 0 / 0 |
| 12，自由爬坡 | +0.0094 / +0.0029 | +0.0056 / +0.0082 | +0.0065 / +0.0065 | +0.0178 / +0.0067 |
| 20，CAP | +0.0033 / +0.0003 | +0.0041 / +0.0024 | +0.0047 / +0.0000 | 0 / 0 |
| 20，η = 0.05 | +0.0049 / −0.0006 | +0.0060 / +0.0043 | +0.0082 / +0.0034 | 0 / 0 |

  - 对照登记：
    - 我的"第 12 窗 ΔP_11 的转动部分为负且占一半以上"：只有 CAP 对（62%）；η = 0.2 为 44%，η = 0.05 为 30%，不对。
    - 我的"第 4 窗 ΔP_11 的移动部分为正"：对（+0.0045、+0.0052、+0.0059）。
    - 对方隐含的"第 12 窗单点项为负主要来自参照转动"：只有 CAP 对。
  - 判读：第 12 窗的单个零点是真的往不利于同步的方向移动了（移动部分 −0.0024 到 −0.0044），不只是参照方向转开。起点处的一阶方向对单点是有利的（+0.024），负号是沿路径逐步出现的。
- 终点的 (λ, r)（模型 M，每窗一个构型；r 的误差为参数自助法，150 次）：
  - 第 4 窗：zeta λ 0.305、r 0.288 ± 0.029；CAP 0.301、0.298 ± 0.034；η = 0.2 0.303、0.298 ± 0.031；η = 0.05 0.302、0.308 ± 0.035；自由爬坡 0.224、0.232 ± 0.028。
  - 第 12 窗：zeta 0.305、0.301 ± 0.029；CAP 0.310、0.279 ± 0.029；η = 0.2 0.316、0.293 ± 0.031；η = 0.05 0.317、0.297 ± 0.033；自由爬坡 0.253、0.308 ± 0.039。
  - 第 20 窗：zeta 0.302、0.272 ± 0.028；CAP 0.295、0.261 ± 0.025；η = 0.05 0.300、0.262 ± 0.022。
  - 对照登记：对方"RH 类终点的 (λ, r) 与 zeta 在误差内相同"对：λ 相差不超过 0.012，r 相差都在 1 个标准误以内。

### 注册：梯度的移动/转动拆分与竞争指标 MR，按层计全部右侧零点 LAY（2026-12-15；对方提出；小程序）
- 背景：
  - 对方推导出：∇P_T = ∇P_T^mov + ∇P_T^rot，其中 ∇P_T^rot = (1/n0)Σ_j k_j T⊥_j ∇φ_j，T⊥_j := Im(T(L_j) ū_j)。由于 Σ_T T⊥_j ≡ 0，转动项在各类之间零和。当 ζ 处单点和串在垂直于 u 的方向上各有大分量、彼此抵消，而 |C2| 小时，∇P_11 ≈ −∇P_串，余弦趋于 −1。
  - 事先判断的指标：Q_T := Σ_j k_j |T⊥_j| / Σ_j k_j |C2(L_j)|。
  - 另外，对方用"非 RH 情形的选择让离散度变大"解释 r 的差（随机 a 0.260、ζ 0.282）。
- MR 设置（rs_c2q.py；模型 M）：
  - (i) 在第 4、12、20 窗的 ζ 处，重做逐坐标中心差分（步长 1e−4），每个扰动点上同时算 P_T（u 重算）和 P_T^mov（u 固定为 ζ 的 u_0），rot := 全梯度 − mov。报告：|∇P^rot|/|∇P|（11、串两类），以及 cos(∇P^mov_11, ∇P^mov_串)。
  - (ii) 对 24 窗的 ζ 都算 Q_11、Q_串、Q_交叉。从 Q_11 + Q_串 最高和最低的窗口中各挑两个（排除 4、12、20），用 (i) 的做法测余弦。
- MR 预测：
  - 对方：第 12 窗 rot 部分占 |∇P_11|、|∇P_串| 的 90% 以上，cos(∇P^mov_11, ∇P^mov_串) 远离 −1；Q_11、Q_串 的大小顺序为第 12 窗 > 第 20 窗 > 第 4 窗；第 12 窗的 Q_交叉 小。
  - 我的：同意 (i)。在已测余弦的 7 个窗口上，Q_11 + Q_串 与 −cos(∇P_11, ∇P_串) 的 Spearman 相关 ≥ 0.7。
- LAY 设置（rs_lay.py；主和模型；24 窗；ζ、rand0、rand1）：
  - 每个右侧零点（包括不跨线的）按 Θ(Re γ) 归到最近的一层，Θ 在网格上连续展开后插值。
  - 对跨线者，核对这样归的层与它实际所在串的层号是否相同。跨线者与下穿点的配对方式同 H_run。
  - 每层右侧零点数记为 m，拟合负二项（六档计数，λ_m 取均值，r_m 做极大似然）。
  - 再用随机 a 的 r_m 和 ζ 的 λ = 0.3081 预测 ζ 的六档计数。
- LAY 预测：
  - 对方：λ_m 接近 ζ 的 0.308；r_m ≈ 0.28，与 ζ 在误差内相同；用随机 a 的 m 分布能在误差内预测 ζ 的六档计数。
  - 我的：
    - λ_m ≈ 0.34，不是 0.308：随机 a 的右侧零点多约 8%，层数少约 5%。
    - r_m 在 0.26–0.30 之间。
    - 用随机 a 的 r_m 和 ζ 的 λ 预测的 n ≤ 3 各档在 5% 以内。
    - 跨线者的归层与实际层号相同的比例 ≥ 0.9。

### LAY 结果（主和模型，24 窗；2026-12-15；rs_lay.py）
- 方法：每个右侧零点（含不跨线的）按 Θ(Re γ) 归到最近的一层；m 为每层的右侧零点数；负二项拟合同 NB；r 的误差为按样本自助 300 次。
- zeta：m 的六档计数 45657、6664、2343、986、419、277；层数 56346；λ_m = 0.3103；r_m = 0.284 ± 0.004；负二项拟合 45688、6773、2271、903、387、325。跨线者的归层与其串的层号一致：17348/17362（0.999）。
- 随机 a：m 的六档计数 82603、15251、5196、2089、856、497；层数 106492；λ_m = 0.3573；r_m = 0.391 ± 0.005；负二项拟合 82625、15421、5122、1950、790、585。跨线者归层一致：14792/14829（0.998）。
- 用随机 a 的 r_m = 0.391 和 zeta 的 λ = 0.3081 预测 zeta 的六档：44896、7734、2371、833、311、201；实测 45730、6624、2327、978、419、272。n = 1 高估 17%，n = 3、4、≥5 低估 15%、26%、26%。
- 对照登记：
  - 对方三条都不对：λ_m 不是 0.308，而是 0.357；r_m 不是 ≈ 0.28，而是 0.391；用随机 a 的 m 分布预测不了 zeta。
  - 我的：
    - λ_m ≈ 0.34：实测 0.357，高 5%，大体对；
    - r_m 在 0.26–0.30：不对；
    - n ≤ 3 在 5% 以内：不对；
    - 归层一致率 ≥ 0.9：对。
- 判读：
  - 随机 a 的全部右侧零点在层上的聚集（r = 0.391，CV = 1.60）弱于它的跨线者（r = 0.260，CV = 1.96）。对方说的"非 RH 情形的选择让离散度变大"，方向是对的。
  - 但 zeta（r = 0.284，CV = 1.88）比随机 a 的全部右侧零点聚集得多。所以"RH 本身不塑造串，只去掉了选择"不成立：RH 类（或 zeta 的算术结构）让右侧零点在层上更聚集，介于无选择（0.391）和随机 a 的跨线选择（0.260）之间。
  - 注意：随机 a 的不跨线零点处 Θ 不在水平线上，按最近一层归层对它们只是记账，没有几何意义。

### MR 结果（2026-12-15；rs_c2q.py → c2q_399_{0..23}.txt、c2q_fd_399_{4,12,20}.txt、c2q_fd2_399_{12,4,8,11,14,6}.txt）
- 第一次跑 Q 扫描时，除第 4、12、20 窗外都出错：模型 M 的共享代码要读能量爬坡存档 w3p4_399_I.npz 取 cN，这个存档只有这三个窗口有。改为没有存档时 cN 记作 nan（cN 只用于 needle 读数，不影响 Q），重跑后 24 窗都有结果。
- 24 窗 zeta 处的竞争指标 Q_T := Σ_j k_j |Im(T(L_j) ū_j)| / Σ_j k_j |C2(L_j)|，按 Q_11 + Q_串 从小到大（窗：Z2、Q_11、Q_串、Q_交叉、Q_11 + Q_串）：
  - 20：1.207、0.182、0.190、0.264、0.371；8：1.147、0.200、0.221、0.271、0.420；11：0.912、0.230、0.196、0.229、0.426；15：1.094、0.207、0.276、0.304、0.482；
  - 23：1.111、0.283、0.221、0.304、0.504；19：1.118、0.259、0.251、0.327、0.510；7：1.048、0.252、0.261、0.316、0.513；22：0.847、0.241、0.280、0.346、0.521；
  - 2：0.989、0.258、0.267、0.232、0.525；4：1.073、0.216、0.332、0.364、0.548；1：1.137、0.275、0.295、0.278、0.570；21：1.002、0.254、0.320、0.263、0.575；
  - 10：0.899、0.261、0.318、0.334、0.579；0：0.961、0.294、0.299、0.332、0.592；12：0.868、0.273、0.320、0.306、0.593；16：0.912、0.305、0.318、0.366、0.624；
  - 5：1.077、0.400、0.247、0.344、0.647；17：0.799、0.309、0.388、0.288、0.697；9：0.955、0.347、0.359、0.422、0.706；3：0.994、0.342、0.410、0.423、0.751；
  - 13：0.952、0.274、0.485、0.485、0.759；18：0.849、0.343、0.452、0.367、0.795；6：0.996、0.365、0.438、0.396、0.804；14：0.807、0.350、0.567、0.493、0.917。
- 梯度的移动/转动拆分。mov 部分在每个扰动点上把 u 固定为 zeta 处的 u_0 再做差分，rot := 全梯度 − mov。另加诊断：± 扰动下零点分类的计数是否改变（换类）。

| 窗 | 换类坐标 | 余弦：全 / mov / rot | \|rot\|/\|全\|：11、串 |
|---|---|---|---|
| 12（含换类坐标） | 1/70 | −0.993 / −0.997 / −0.755 | 0.070、0.115 |
| 12（去掉换类坐标） | — | −0.471 / −0.039 / −0.755 | 0.911、0.836 |
| 4 | 0/69 | +0.166 / +0.359 / −0.247 | 0.653、0.732 |
| 20 | 未诊断（第一次跑） | −0.126 / +0.030 / −0.389 | 0.511、0.350 |
| 8 | 0/69 | +0.223 / +0.082 / +0.402 | 0.701、0.774 |
| 11 | 0/70 | −0.369 / −0.112 / −0.134 | 0.852、0.281 |
| 14 | 0/71 | +0.281 / +0.146 / +0.440 | 0.956、0.801 |
| 6 | 0/69 | −0.077 / +0.113 / −0.102 | 0.840、0.734 |

  - 第 12 窗那一个换类坐标承担了 |∇P_11|² 的 99.4%、|∇P_串|² 的 98.1%。这个窗口有一对几乎重合的零点（最浅驼峰 4.7e−4），扰动 ±1e−4 就让一个零点在单点与串之间换类，两类的差分各出现一个方向相反的大跳变。
  - 所以 G1 里第 12 窗的余弦 −0.993、以及这里含换类坐标的 −0.993 和 −0.997，都是分类不连续造成的假象，作废。
- 对照登记：
  - 对方"第 12 窗 rot 占 90% 以上，mov 余弦远离 −1"：去掉假象后，rot 占 0.911（11）、0.836（串），前者对、后者略低于 90%；mov 余弦 −0.039，对。
  - 对方"Q_11、Q_串 的顺序为第 12 窗 > 第 20 窗 > 第 4 窗，第 12 窗 Q_交叉 小"：不对，第 20 窗最小，第 12 窗的 Q_交叉（0.306）也不小。
  - 我的"7 窗上 Q_11 + Q_串 与 −余弦 的 Spearman ≥ 0.7"：不对。用去掉假象后的余弦，Spearman = −0.25。Q 最高的两窗（14、6）余弦为 +0.281、−0.077，最低的两窗（8、11）为 +0.223、−0.369。
- 判读：
  - 单点与串之间不存在稳定的相位竞争：去掉假象后，7 个窗口的余弦在 −0.47 到 +0.28 之间，与 Q 无关。
  - 多数窗口里 rot 部分占梯度大小的 0.3–0.96，参照方向的转动在按类投影的拆分里分量很重，所以按类投影的拆分（P_T）不宜用来判断"哪一类在同步"。
  - 对方建议改报与 u 无关的材料量 M_T 和对齐度 α，以后照此报告。

### 注册：t 段检验 TS，材料量与对齐度重算 MA（2026-12-15；对方提出；小程序）
- 背景：
  - 对方把 (U1) 写成材料与对齐两部分：C_k = α·Σ_T M_T，其中 M_T := (1/n0)Σ_j k_j |T(L_j)|，α := C_k/Σ_T M_T。
  - 对方推导：每层右侧零点的聚集由 F 的零点集决定，即右侧零点在 t 上扎堆、且没有被左侧零点补偿。
- TS 设置（rs_ts.py；主和模型；24 窗；zeta、rand0、rand1）：
  - 每窗切成长度 τ̄ := 窗长 / 层数 的 t 段。
  - 每段的右侧零点数 R 用尖锐计数（按 Re γ）。
  - 每段的左侧零点数 L 用洛伦兹恒等式给出的平滑计数：L̃ = [ΔΘ − Δθ + ½ log K·τ̄]/π + R̃，其中 R̃ 是右侧零点 arctan 台阶在该段走过的部分之和。深层左侧零点的拖尾使 L̃ 与尖锐计数相差边缘项，这一点在结果里注明。
  - 报告三项：
    - (i) R 的负二项 r_R；
    - (ii) Corr(R, L̃)；
    - (iii) Var(R − L̃)/E(R + L̃)。
- TS 预测：
  - 对方：差别主要在 (ii)，zeta 的 Corr(R, L) 比随机 a 更接近 0 或更正；r_R 两边相近。
  - 我的（把握低）：
    - (i) zeta 的 r_R 大于随机 a，即右侧零点在 t 上没那么扎堆，与 PC 的更有序一致；
    - (ii) zeta 的 Corr 更正；
    - (iii) zeta 的比值更小，即刚性更强。
- MA 设置（rs_c2ma.py；模型 M；第 4、12、20 窗）：
  - 在 zeta 和各终点（CAP、PROJ2 η = 0.2、η = 0.05、自由爬坡）上，按类（单点、串、交叉、X）算 M_T，再算 α 和 C_k。
  - 每个终点报告 Δlog C_k、Δlog Σ_T M_T、Δlog α，三者满足 Δlog C_k = Δlog α + Δlog Σ M_T。
- MA 预测：
  - 对方：RH 类终点上 |Δlog Σ_T M_T| < ⅓|Δlog C_k|，增益主要在对齐 α 上；自由爬坡出现 X 类，材料变化大。
  - 我的：同意前一条，三窗都成立。
- 两步法的读数按对方意见调整（第二步之后才读类别量并报告换类计数，以 α 为主要零分布统计量），另行登记。

### MA、TS 结果（2026-12-15；rs_c2ma.py；rs_ts.py）
- MA（模型 M；M_T := (1/n0)Σ_j k_j |T(L_j)|，T 取 11、串、交叉、X 四类；α := C_k/Σ_T M_T；Δ 相对 zeta）：

| 窗、构型 | C_k | M_11 / M_串 / M_交叉 / M_X | ΣM | α | Δlog C_k = Δlog α + Δlog ΣM |
|---|---|---|---|---|---|
| 4，zeta | 0.0508 | 0.0223 / 0.0296 / 0.0342 / 0 | 0.0861 | 0.590 | — |
| 4，CAP | 0.0655 | 0.0271 / 0.0347 / 0.0340 / 0 | 0.0958 | 0.684 | +0.255 = +0.148 + 0.107 |
| 4，η = 0.2 | 0.0730 | 0.0310 / 0.0358 / 0.0376 / 0 | 0.1044 | 0.699 | +0.363 = +0.170 + 0.193 |
| 4，η = 0.05 | 0.0788 | 0.0333 / 0.0401 / 0.0406 / 0 | 0.1140 | 0.691 | +0.439 = +0.159 + 0.281 |
| 4，自由爬坡 | 0.1136 | 0.0424 / 0.0391 / 0.0354 / 0.0245 | 0.1415 | 0.803 | +0.806 = +0.309 + 0.497 |
| 12，zeta | 0.0433 | 0.0233 / 0.0232 / 0.0305 / 0 | 0.0770 | 0.563 | — |
| 12，CAP | 0.0591 | 0.0231 / 0.0295 / 0.0322 / 0 | 0.0847 | 0.698 | +0.311 = +0.215 + 0.096 |
| 12，η = 0.2 | 0.0652 | 0.0218 / 0.0376 / 0.0332 / 0 | 0.0925 | 0.704 | +0.408 = +0.224 + 0.184 |
| 12，η = 0.05 | 0.0717 | 0.0208 / 0.0428 / 0.0315 / 0 | 0.0951 | 0.755 | +0.504 = +0.293 + 0.211 |
| 12，自由爬坡 | 0.1069 | 0.0359 / 0.0352 / 0.0368 / 0.0304 | 0.1383 | 0.773 | +0.903 = +0.316 + 0.586 |
| 20，zeta | 0.0513 | 0.0203 / 0.0276 / 0.0262 / 0 | 0.0740 | 0.693 | — |
| 20，CAP | 0.0662 | 0.0231 / 0.0331 / 0.0283 / 0 | 0.0845 | 0.783 | +0.255 = +0.123 + 0.133 |
| 20，η = 0.05 | 0.0775 | 0.0261 / 0.0393 / 0.0346 / 0 | 0.1000 | 0.775 | +0.414 = +0.113 + 0.301 |

  - 对照登记：对方"RH 类终点 |Δlog ΣM| < ⅓|Δlog C_k|"只有第 12 窗 CAP 对（31%），其余 42%–73%，不对；我同意的那条也不对。"自由爬坡出现 X 类、材料变化大"对（X 类 0.0245、0.0304，ΣM 的 Δlog 为 0.497、0.586）。
  - 判读：M_T = |Σ_J (类内乘积)| 本身含有每类内部跨片的相位对齐，不是零点个数意义上的材料，所以 ΣM 随同步上升，不能读作"材料变了"。和相位无关的材料应取片能量 E_k = Σ k_j PE(L_j)/n0。用已有读数核算 Δlog E_k 占 Δlog C_k 的比例：
    - 第 4 窗：CAP 0.027/0.255（11%），η = 0.2 0.082/0.363（23%），η = 0.05 0.110/0.439（25%）；
    - 第 20 窗：CAP 0.030/0.255（12%），η = 0.05 0.116/0.414（28%）。
    - E_k 的取值：第 4 窗 zeta 0.7987、CAP 0.8207、η = 0.2 0.8672、η = 0.05 0.8914；第 20 窗 zeta 0.7546、CAP 0.7776、η = 0.05 0.8470。第 12 窗 zeta 的 E_k 不在手边，未算。
    - 所以按片能量计，B = 1 时增益约 88%–89% 在对齐（C_k/E_k）上。
- TS（主和模型，24 窗；每窗切成长 τ̄ = 窗长 / 层数 的 t 段；R 为段内右侧零点的尖锐计数；L̃ 为洛伦兹恒等式给出的平滑左侧计数 [ΔΘ − Δθ + ½ log K·τ̄]/π + R̃，R̃ 为右侧零点 arctan 台阶在段内走过的部分之和）：
  - zeta：56350 段；R 均值 0.3103，L̃ 均值 0.4996；R 的计数 0、1、2、≥3 为 39102、17012、236、0；R 的方差/均值 0.717。
  - 随机 a：106507 段；R 均值 0.3573，L̃ 均值 0.4996；R 的计数 39102 对应位置为 69246、36470、791、0；方差/均值 0.684。
  - 两类的 R 都欠离散，负二项拟合的 r 都撞到上限 50（不适用）。
  - Corr(R, L̃)：zeta −0.545，随机 a −0.578；Corr(R̃, L̃)：−0.599、−0.631。
  - Var(R − L̃)/E(R + L̃)：zeta 0.736，随机 a 0.737。
  - 对照登记：
    - 对方：(ii) 方向对，zeta 的 Corr 更接近 0，但只差 0.033；"r_R 两边相近"对（两边都欠离散）。
    - 我的：(i) zeta 右侧零点更不扎堆，不对，方差/均值 zeta 0.717 略大于 0.684；(ii) zeta 更正，对；(iii) zeta 比值更小，不对（相同）。
  - 判读：在一层的长度尺度上，两类的右侧零点都不在 t 上扎堆（每段最多 2 个，欠离散）；左右计数强负相关且程度几乎相同；R − L̃ 的方差完全相同。zeta 在层上更聚集，不出现在单段计数里，只能来自更长尺度上 Θ 增量的相关（连续几段都走得慢）。下一步可看每段 ΔΘ（等价于 R − L̃）在滞后 1、2、3 段的自相关。

### 注册：显式公式换算核对 EF、κ(d) 扫描 DS、t 段滞后自相关 LAG（2026-12-15；对方提出；小程序）
- 背景：
  - 对方用 Weil 显式公式把片和写成素数多项式：W_J(L) = −(H/2π) e^{iL t_J} P_H(t_J)，P_H 是 X := e^L 附近的素数 Dirichlet 多项式。
  - 由此 κ := C_k/E_k 是素数多项式平方的荷 2 相干度；一阶近似下，C2 对应带扭曲 e(−e^{−d}s) 的居中二元哥德巴赫和。
  - 按 Hardy–Littlewood 启发，κ(d) 应在 e^{−d} 接近 c/q（q 无平方因子且小）处出现峰，高度约随 1/φ(q)² 下降；d* = 2.20（e^{−d*} ≈ 0.1108）落在小弧型的位置。
- EF 设置（rs_ef.py；模型 M 的 zeta，第 4 窗）：
  - 为让显式公式严格成立，片窗改用高斯：g_J(r) = exp(−(r − c_J)²/(2s²)) e^{iLr}，s = λ/2，c_J 为片中心，L = L_c = 2θ′(t_mid) + 2.20。
  - 零点一侧：对窗口内的实零点求 Σ_γ g_J(γ)，只用离窗口两端 5s 以上的片。
  - 素数一侧：−(1/2π)Σ_n Λ(n) n^{−1/2}[ĝ_J(log n) + ĝ_J(−log n)]，ĝ_J(u) = s√(2π) e^{−s²(u−L)²/2} e^{−i(u−L)c_J}；n 取 X e^{±5/s}，含素数幂。
  - 密度项和极点项在这里小到可以忽略（e^{−s²L²/2} 量级）。
  - 报告逐片的相对误差（中位数、90% 分位）、两边的 |W_J| 均值，以及两边算出的 κ = |Σ_J W_J²|/Σ_J |W_J|²。
- EF 预测：
  - 对方：两边吻合到模型近似的误差以内（几个百分点）。
  - 我的：同意；内部各片相对误差的中位数 ≤ 5%，两边的 κ 相差 ≤ 0.01。
- DS 设置（rs_ds.py；模型 M；第 4、12、20 窗；zeta 和 4 个随机 a）：
  - 片窗与 C2 相同（cos² 片），单个 L = 2θ′(t_mid) + d，d ∈ [0.30, 3.00]，步长 0.005；κ(d) := |Σ_J W_J(L)²| / Σ_J |W_J(L)|²。复零点按 h 加权，同 c2stats。
  - 随机 a 给出每个 d 上 κ 的均值和标准差，作为零分布。
  - 报告：zeta 在 d = log(q/c) 各点（log(3/2)、log(5/3)、log 2、log(5/2)、log 3、log(10/3)、log 5、log 6、log 7）和 d* 处的 κ，以及按随机 a 标准化后的 z 值；zeta 的 κ(d) 中最高的若干局部极大及其位置。
- DS 预测：
  - 对方：在 d = log(q/c)（q 无平方因子且小）处出现局部极大，高度大致随 1/φ(q)² 下降，宽度被 e^{−d}/H 抹开；d* 不在极大处。
  - 我的（把握中等）：
    - log 2 处有明显的峰，三窗都超出随机 a 零分布 3 个标准差以上。依据是奇素数全是奇数，频率 1/2 的扭曲不产生抵消。
    - log 3、log(3/2) 处的峰较弱。
    - d* 处在零分布之内（|z| < 2）。
- LAG 设置（rs_ts.py 加读数）：每窗按顺序排好各段的 R − L̃，在滞后 1、2、3 段处求自相关，按窗汇总；zeta 与随机 a 分开。
- LAG 预测：
  - 对方：zeta 在滞后 1 处的自相关比随机 a 更正，差别足以解释层上聚集的差（r 0.284 对 0.391），滞后 2、3 时差别递减。
  - 我的：滞后 1 处 zeta 比随机 a 至少高 0.02；滞后 2、3 的差别更小。

### EF、LAG、DS 结果（2026-12-15；rs_ef.py；rs_ts.py；rs_ds.py → ds_399_{4,12,20}.txt/.npz）
- EF（第 4 窗 zeta，模型 M；高斯片窗 s = λ/2 = 2.509；L_c = 14.1407，X = e^{L_c} = 1.3843e6；内部片 385 个；X e^{±5/s} 内的素数幂 657409 个）：
  - 逐片相对误差：中位数 0.0000，90% 分位 0.0000（打印精度为 1e−4）；两边 |W_J| 的均值都是 2.6351。按共轭约定算的对照组误差为 1.45，说明符号约定只有一种是对的。
  - κ：零点一侧 0.0847，素数一侧 0.0847。
  - 对照登记：对方"吻合到几个百分点"对；我的"中位数 ≤ 5%、κ 相差 ≤ 0.01"对。实际吻合到打印精度。
  - 判读：在高斯片窗下，W_J(L) = −(1/2π)Σ_n Λ(n) n^{−1/2} ĝ_J(log n) 对模型 M 的零点逐片成立。所以 κ 完全可以用 X ≈ e^{2.2}·t/2π 附近的素数算出来。
- LAG（主和模型 24 窗；每段 R − L̃ 在窗内的自相关，按窗汇总）：
  - zeta：滞后 1、2、3 为 +0.2113、+0.0794、+0.0426；
  - 随机 a：+0.1747、+0.0708、+0.0416。
  - 对照登记：
    - 对方"滞后 1 更正、滞后 2、3 差别递减"对（差 0.037、0.009、0.001）；"差别足以解释 r 的差"没有定量核算，不判。
    - 我的"滞后 1 至少高 0.02、滞后 2、3 差别更小"对。
- DS（模型 M；cos² 片同 C2；单个 L = 2θ′ + d，d ∈ [0.30, 3.00]，步长 0.005；κ(d) = |Σ_J W_J²|/Σ_J |W_J|²；随机 a 只有 4 个构型，逐 d 的标准差估计很粗）：
  - 随机 a 零分布：κ 的均值约 0.066、0.064、0.064（第 4、12、20 窗），典型标准差约 0.029。
  - zeta 在各标记点的 κ（第 4 / 12 / 20 窗）：
    - log(3/2) 0.083 / 0.068 / 0.082；log(5/3) 0.144 / 0.078 / 0.068；log 2 0.083 / 0.017 / 0.033；log(5/2) 0.033 / 0.056 / 0.046；
    - log 3 0.005 / 0.093 / 0.035；log(10/3) 0.070 / 0.066 / 0.057；log 5 0.028 / 0.005 / 0.146；log 6 0.035 / 0.112 / 0.074；
    - log 7 0.027 / 0.018 / 0.089；d* = 2.20 0.090 / 0.126 / 0.080。
    - 按 4 个随机 a 标准化的 z 值在 −3.1 到 +7.3 之间，同一个点在不同窗口的符号不一致（例如 log 2：+4.0、−1.6、−3.1）。
  - zeta 的最高局部极大：
    - 第 4 窗 d = 1.700（0.213）、0.900（0.178）、0.670（0.167）；
    - 第 12 窗 0.900（0.173）、1.145（0.167）、1.245（0.161）；
    - 第 20 窗 0.895（0.236）、1.575（0.186）、1.720（0.186）。
  - 三窗都在 d ≈ 0.90 处有局部峰（0.178、0.173、0.236），但随机 a 也在那里出峰（第 20 窗一个构型 0.229 在 0.920，第 12 窗一个 0.166 在 0.895）。
  - 对照登记：
    - 对方"在 d = log(q/c) 出现局部极大、高度随 1/φ(q)² 下降、d* 不在极大处"：前两条不对，没有跨窗一致的算术峰；最后一条大体对，d* 处 κ 为 0.090、0.126、0.080，第 12 窗 z = +2.7。
    - 我的"log 2 处三窗都超出零分布 3 个标准差"不对；"d* 在零分布内"第 4、20 窗对，第 12 窗 z = +2.7 略超。
  - 判读：
    - 在这个尺度（K ≈ 400，X ≈ 1.4e6，窗长约 1960）上，κ(d) 看不到 Hardy–Littlewood 型的算术峰，属于对方说的"频带抹平占主导"的情形。
    - d ≈ 0.90 处的峰在随机 a 里也有，是片的几何造成的，不是算术。
    - 随机 a 只有 4 个，零分布太粗；要更明确地判断，需要更多随机构型，或者把 d 的扫描换成频带平均。

### 注册：预算约束下最大化片能量 EM（2026-12-15；对方提出；小程序）
- 来源：对方提出命题 (E_β)：在 RH 类且 ΣΦ ≤ β n0 上，E_k ≤ (1 + c(β)) E_k^rand。若成立，就是用小间距预算换来的、α 略大于 1 处的对相关上界。
- 设置（rs_c2capE.py；与 CAP 相同的预算投影和全部检查，只把目标从 O2 换成片能量 E_k = Σ_j k_j PE(L_j)/n0；梯度取 U_J = conj(W_J)，其余同 obj_grad2）：
  - 第 4、12 窗，q = 3%，B = 1，从 zeta 出发。
  - 读数：E_k 的起点与终点、O2 和 Z2、ΣΦ、各项计数。
- 预测：
  - 对方：E_k 在 zeta 的值之上饱和，增幅 ≤ 10%。
  - 我的：增幅 ≤ 15%；两窗终点的 Z2 不越过 1.538。
- 判读：
  - 增幅小：预算约束下局部 F 被钉住，(E_β) 在 K0 = 399 上得到支持。
  - 增幅大：材料一侧也需要算术输入。
### EM 结果（2026-12-15；rs_c2capE.py → c2capE_399_{4,12}.txt；867 s、745 s）
- 设置回顾：目标是片能量 E_k = Σ_j k_j PE(L_j)/n0，PE(L) = Σ_J |W_J(L)|²；预算投影、计数检查、碰撞重试与 CAP 相同（q = 3%，B = 1，即 ΣΦ 不超过 zeta 自己的 ΣΦ）；只动尾部系数（第 4 窗 69 个尾部素数，第 12 窗 70 个）；从 zeta 出发。κ := C_k/E_k。
- 读数（括号内为相对 zeta 的比）：

| 窗、构型 | E_k | C_k | κ | Z2 | ΣΦ（预算） | 低于 m_* 的驼峰 | 尾部离 zeta 的 rms |
|---|---|---|---|---|---|---|---|
| 4，zeta | 0.7987 | 0.0508 | 0.0636 | 1.073 | 71.169（71.169） | 112 | 0 |
| 4，EM 终点 | 0.8678（×1.0865） | 0.0534（×1.051） | 0.0615 | 1.031 | 71.163 | 117 | 0.099 |
| 12，zeta | 0.7691 | 0.0433 | 0.0563 | 0.868 | 93.249（93.249） | 115 | 0 |
| 12，EM 终点 | 0.8355（×1.0863） | 0.0513（×1.185） | 0.0614 | 0.897 | 93.229 | 140 | 0.093 |

- 爬坡过程：
  - 第 4 窗：166 步，接受 105，驼峰碰撞 35，预算拒绝 257，N_off 拒绝 0，计数丢弃 0，重启 0，收敛。
  - 第 12 窗：135 步，接受 83，驼峰碰撞 37，预算拒绝 214，其余为 0，收敛。
  - 终点乘子 λ = (∇E_k·∇ΣΦ)/|∇ΣΦ|²：1.09e−3、9.29e−4。终点 cos(∇E_k, ∇ΣΦ)：0.985、0.980。
  - 两窗终点计数检查 ok，N_off = 0（N_tot = N_line = 3729、3815），near-real 0.010、0.028，D2min 0.681、0.654。
- 同一窗其他终点的 E_k（从已有输出读出，κ 同样定义）：

| 窗 | zeta | CAP（目标 O2，B = 1） | η = 0.05（目标 O2，用掉预算的倍数） | EM（目标 E_k，B = 1） |
|---|---|---|---|---|
| 4 | 0.7987，κ 0.0636 | 0.8207（×1.0275），κ 0.0798，Z2 1.379 | 0.8914（×1.1161，3.79 倍），κ 0.0884，Z2 1.550 | 0.8678（×1.0865），κ 0.0615，Z2 1.031 |
| 12 | 0.7691，κ 0.0563 | 0.7998（×1.0399），κ 0.0739，Z2 1.206 | 0.8632（×1.1224，3.18 倍），κ 0.0831，Z2 1.231 | 0.8355（×1.0863），κ 0.0614，Z2 0.897 |
| 20 | 0.7546，κ 0.0680 | 0.7776（×1.0305），κ 0.0851，Z2 1.435 | 0.8470（×1.1224，3.85 倍），κ 0.0915，Z2 1.588 | 未跑 |

- 对照登记：
  - 对方"在 zeta 的 E_k 之上饱和，增幅 ≤ 10%"：对（+8.65%、+8.63%）。
  - 我的"增幅 ≤ 15%，两窗终点 Z2 不越过 1.538"：对（Z2 1.031、0.897）。
- 判读：
  - 在 K0 = 399、偏移 d* 处，B = 1 的预算把片能量钉在 zeta 之上约 9%，两窗几乎相同。
  - 片能量方向和对齐方向基本无关：EM 终点的 κ 在噪声水平（κ_null ≈ √(π/(2N_J)) ≈ 0.063），Z2 第 4 窗降、第 12 窗略升；O2 目标的终点反过来，E_k 只涨 2.8%–4.0%，κ 涨到 0.074–0.085。
  - 终点 ∇E_k 和 ∇ΣΦ 几乎平行：在这一点上，要再加片能量只能多花预算。
- 限制：只动尾部系数；只在 d* 一个偏移、K0 = 399 的两个窗；比较对象是 zeta 自己，随机 a 的 E_k 没有在同一窗上算；另见下一节，d* 所在的这条带证明链可以让出去。
### 推导：顶带可以让出，回答对方的范围问题（2026-12-15；读 conditional_theorem.md §4、§6、§7、§9、§11；未写成文，待核）
- 对方的问题：NA′ 是对固定 x、高度 T 以下全部零点的陈述；t ≪ x 的那部分零点在链里由什么控制？如果那部分只需要平凡界，路线就只需要有界 x/t 上的 (E_β) 和 κ 界。
- 记号：偏移 d := log x − 2θ′(t) = log(2πx/t)；α := log x/log T；层 h = 2^i（i < K，H = 2^K ≈ N/log²N）。
- 各层的代价 [推导]：
  - §7：S(N) = a_H(N) + Σ_{i<K} Λ_{2^i}(N)。
  - Lemma 5：第 h 层由壳 H_k = h/2^{k+2}（k ≥ −1）组成，壳 k 花 (2c_G/h)·V(H_k)，在 NA 下为 ≪ 2^{−k} N log N。
  - Lemma 6：V(H) 是二进 X ≤ 2N 上 Lemma 3 的和，X ≈ N 主导，其余按 X/N 几何递减。
  - Lemma 3 在 (X, H) 处用 𝓕(Y, ·)，Y ∈ {X, 2X}：低零点部分只用 T₀ = X/H；高零点部分用块 T_j = 2^j T₀，权 2^{−j/2}（来自 |1/ρ|² 与 2^{∓j/2} 的 Cauchy–Schwarz）。
  - 所以第 h 层相当于在 x ≈ N、T ≈ N/h 处用一次 𝓕。若那里 𝓕 ≤ λ C₀ T log x，这一层花 ≪ λ N log N。在 NA 下各层 λ = O(1)，约 log₂N 层合计 N log²N。
  - 因此真正需要的是 Σ_层 λ_层 ≪ log N：约 log N 个二进层上的平均损失有界，不是每一层都有界。
- 推论 [推导]：任意有界个层可以只用平凡界，总代价仍是 O(N log²N)。
  - §11 的 Theorem B 就是这样让出 Bragg 带的：m ≥ 2，高度在 x^{1/m} 附近、高度比 ≤ 806 的带；带里每层按 RH 花 (log N/m)²·N，帐篷求和 Σβ < 20，Σ m^{−2} 收敛。
  - 把同一个帐篷求和用到 m = 1 的位置，即让出高度 t ∈ [x e^{−c}, x)（偏移 d ∈ [log 2π, log 2π + c]）：Lemma 7 多一项 ν_1 (log x)²；Lemma 3′ 多一项 HX (log 2X)² β_1(T₀)。β_1 带内的二进 T₀ 至多 1.44c + 3 个（T₀ = X/H ≤ X，取 T⁻ = X e^{−c}/4），带下 (T₀/T⁻)^{1/2} 的和 ≤ 3.42，带上没有。再乘 Σ_k 2^{−k} = 4、Σ_X X ≤ 4N，总代价 ≪ (c + 6) N log²N。
  - 直接看也一样：h ≤ e^c 的有界个层完全不用 NA′，只用 Saffari–Vaughan，每层 N log²N。更大的 h 只通过两条路碰到这条带，对 h 求和都是几何级数：小壳（权约 e^c/h）和高零点块（权约 (e^c/h)^{1/2}）。
- 回答：
  - 有界 x/t 的那一条可以整条让出去，链不需要那里的任何 E 或 κ 界。我们研究的同步共振 d* ≈ 2.2（x/t ≈ 1.44，K0 = 399 时 α ≈ 1.026）就在里面。
  - t ≪ x 的零点由 NA′ 本身控制，链里没有别的东西控制它们。那里用平凡界，第 h 层损失 log²T₀/log x = log x/α²，各层加起来正好是 RH 的 N log³N。
  - 平凡界的超出部分里，7/8 来自 α ∈ (1, 2]（T₀ ∈ [√x, x)，约一半的层），α ∈ (1, 1 + c/log x] 只占约 3c/log x。
  - 所以要证的是 x/t 从 e^c 到 x^{1 − (log x)^{−1/3}}（α 从 1 + c/log x 到 (log x)^{1/3}），大头在 x/t ∈ [e^c, √x]；对方"只需要有界 x/t"正好反过来。
  - 纠正我今天早些时候对用户的说法（"α 接近 1 的那一窄条正是最难的地方"）：单层的平凡损失在那里最大，但它只占有界个层。
- 对数值的含义 [推导]：
  - §11.2 里不让出的偏移是 [log 2π, 2θ′ − 12.08] 和各 Bragg 带之间的空隙。再让出顶带后，第一段变成 [log 2π + c, 2θ′ − 12.08]，2θ′ < 13.92 + c 时为空。
  - 要把 d* 连同核的支撑 [−δ, log 2 + δ] 和共振宽度一起让出，取 c ≈ 1.7。这样 K ≲ 2400（θ′ < 7.8）时，链在模型里哪一个偏移都不用能量界。K0 = 1500 的服务器运行也在可让出的集合里：d* 落在 §11 的第一段 [1.84, 2.55] 中，但这一段整个在顶带里。
  - 对方第三节大 H 检验里的偏移 d = log 2、log 3、log 5、log 6、log(3/2)、log(10/3) 都小于 log 2π，即 x < t（α < 1）。那是 Montgomery 定理的范围，链用不到；这项检验只检验 EF 加 HL 的机制。
- 状态：推导，没有写成文。需要像 Round 72 那样，对 Lemma 7、Lemma 3′、Theorem B 加上 m = 1 型的带逐项核对。
### K0 = 1500 中间状态：服务器第一批爬坡对上，本机三个进程停掉（2026-12-15）
- 服务器报告（同一份 rs_c2climb.py，加上 opt/rs_zcount.py、opt/rs_repair.py）：
  - 三窗 start0 行与本机第 11 行逐字相同（打印到 3–4 位有效数字；二进制没比）：第 4 窗 E_k 0.5673、C_k 0.0191、Z2 1.059；第 12 窗 0.5785、0.0207、1.193；第 20 窗 0.5715、0.0190、1.017。
  - Part A 其余行逐字相同，不同的只有两类：V1 有限差分自检的数值；第 4 窗 needle 行（本机 count MISMATCH、E_k 1.5630、Z2 0.994，服务器 count ok、1.5632、0.993；V1 needle 本机 1.5e−4，服务器 3.4e−8）。第 4 窗 rand1 两边都是 count MISMATCH。
  - 服务器已完成 3 次爬坡，都收敛、终点 count ok、runs≥5 为 0：
    - 第 12 窗 climb 0：O2 ×11.04，Z2 5.058，E_k 0.6523，κ 0.105，91 步，丢弃 4，重启 6；
    - 第 20 窗 climb 2：×11.83，Z2 4.772，E_k 0.6465，κ 0.100，96 步，丢弃 0，重启 5；
    - 第 20 窗 climb 3：×14.77，Z2 4.335，E_k 0.6531，κ 0.095，94 步，丢弃 1，重启 7。
- 本机停止前完成 6 次爬坡（txt 保留，npz 没写出），都收敛、终点 count ok：

| 窗、爬坡 | O2 倍数 | Z2 | E_k | κ = C_k/E_k | 步数 | 丢弃 | 重启 |
|---|---|---|---|---|---|---|---|
| 4，0 | ×8.79 | 3.741 | 0.6327 | 0.087 | 82 | 14 | 6 |
| 4，1 | ×10.87 | 4.451 | 0.6457 | 0.095 | 89 | 3 | 5 |
| 12，0 | ×9.91 | 4.567 | 0.6522 | 0.099 | 91 | 10 | 6 |
| 12，1 | ×5.71 | 4.121 | 0.6368 | 0.091 | 79 | 13 | 6 |
| 20，0 | ×7.05 | 3.732 | 0.6200 | 0.082 | 95 | 12 | 8 |
| 20，1 | ×9.68 | 3.731 | 0.6176 | 0.081 | 85 | 9 | 7 |

- 同起点能配对的只有第 12 窗 climb 0：起点 O2 两边都是 0.00054；终点本机 ×9.91、Z2 4.567，服务器 ×11.04、Z2 5.058；D2min 的位置相同（tau − t +6849.4）。按约定只比统计口径。
- 判断：统计口径对上（同一量级，都收敛，计数都通过）。服务器丢弃更少、Z2 略高，样本只有 3 次，原因没查；候选是 needle 行显示的服务器计数在近碰撞处更稳。
- 按原定办法停掉本机 PID 32696、26008、31728（本机已跑约 14.5 小时，每窗只到 climb 1）。以服务器交回的 c2_1500_{4,12,20}_srv.npz/.txt 为准。
- 顺带的数（数值）：zeta 起点的 κ 为 0.034、0.036、0.033。噪声公式 κ_null ≈ √(π/(2N_J))，N_J ≈ 窗长/λ ≈ K，K0 = 1500 时给 0.0324–0.0323；K0 = 399 时 zeta 为 0.056–0.068，公式给 0.063。两个高度上 zeta 都在噪声水平。
- 和"顶带"一节的关系：这批探针在 d* = 2.2，K0 = 1500 时落在 §11 的第一段 [1.84, 2.55] 里，按顶带推导整段可以让出。它仍可用来看同步强度随高度的变化，以及 d* 是否随 2θ′ 移动（尾部缺陷谐波的检验）。
### 注册：扩展 DS（DS2）、代理偏移上的 EM 与 CAP（EMP、CAPP）（2026-12-15；顺序按对方第三节；小程序）
- 先纠正 2026-12-15 给对方的补充：那里写的 K0 = 1500"ζ 起点"（κ 0.034、0.036、0.033，E_k 0.5673、0.5785、0.5715）其实是第 0 次爬坡的起点 start0，不是 ζ。ζ 本身（c2_1500_{4,12,20}.txt 第 3 行）为 E_k 0.7607、0.7519、0.7831，C_k 0.0247、0.0240、0.0247，κ 0.0325、0.0319、0.0315，与 κ_null（0.0325、0.0324、0.0323）之比 1.00、0.99、0.98。爬坡终点的 E_k"相对 ζ"那一列实际是相对 start0；相对各自起点为 ×1.085–1.157，相对 ζ 为 ×0.79–0.87。
- DS2 设置（rs_ds2.py = rs_ds.py 的前半段 + 新扫描）：
  - K0 = 399，第 4、12、20 窗；d ∈ [0.30, 13.0]，步长 0.02（636 点）；ζ 与 rand0–3（种子同 DS）；cos² 片，每个 d 取单个 L = 2θ′ + d，不做核平均。
  - 读数：E(d)/E_diag(d)，其中 E = Σ_J |W_J|²，E_diag = Σ_γ (g0² + g1²)|h(L Im γ)|²（独立相位水平）；κ(d) = |Σ_J W_J²|/Σ_J |W_J|²；κ_null(d) = √(π/(2N_eff))，N_eff = (Σ_J D_J)²/Σ_J D_J²，D_J 为片 J 的对角和；离线零点数 N_off。
  - 分带：A [0.30, log 2π)（x < t）；B [log 2π, 3.54]（顶带，c = 1.7）；C [3.54, 4.20]（K0 = 399 的干净代理区）；D [4.20, 2θ′ − 2.3)；E [2θ′ − 2.3, 2θ′ + 0.4]（m = 2、a₁ 翻转谐波所在）；F (2θ′ + 0.4, 13.0]。
- DS2 预测：
  - 对方：(i) 平台上 E(d)/E_diag = 1 ± 0.1，偏离只在 Bragg 和缺陷谐波处；(ii) κ(d) 在 √(π/(2N_eff)) 上下；(iii) 平台上 ζ 和随机 a 没有可分辨的差别。
  - 我：(i) ζ 在 d ∈ [0.30, 9.0] 上至少 90% 的格点 E/E_diag ∈ [0.9, 1.1]。理由：局部形状因子的拐点在 L = log(t/2π)，即 d = 0，d ≥ 0.3 已在平台上。(ii) ζ 的 κ/κ_null 在 d ≥ 3 上至少 95% 的格点 ≤ 2.5。(iii) 随机 a 在平台上也在 [0.85, 1.15]，C、D 带上与 ζ 的平均差 < 0.1。(iv)（把握低）随机 a 在 E 带至少两个窗出现 E/E_diag > 1.15 的峰，ζ 不出现。
- EMP、CAPP 设置：rs_c2capE.py、rs_c2cap.py 的逻辑不改，只把探针偏移 d* 改成环境变量 RS_DSTAR（默认 2.20）。K0 = 399 第 4、12 窗，d = 3.80（核支撑 [3.50, 4.79]），q = 3%，B = 1，从 ζ 出发。K0 = 1500 的 d ∈ {3.5, 5, 6.5} 等快机器；那时 dgrid 要扩到 7.5 以上。
- EMP、CAPP 预测：
  - 对方：EM 的 E_k 增幅 ≤ 10%，两个高度之间的差 ≤ 3 个百分点；CAP 的 κ 增幅与 d* 处同量级（+25% 到 +35%）；若 E_k 能被推高 20% 以上，(E_β^plat) 不成立。
  - 我：EM 增幅 ≤ 12%，与 d* 处（+8.6%）相差不到 4 个百分点；CAP 的 κ 增幅在 +15% 到 +45%；两窗终点 Z2 都不越过 1.538。
- 若 DS2 在 d = 3.8 附近有谐波峰，就改取 C 带里最干净的点，事后挑点在结果里写明。
### DS2 结果（2026-12-15；rs_ds2.py → ds2_399_{4,12,20}.txt/.npz；每窗约 30 s）
- 一致性：DS2 的 κ 与 DS 在公共格点 d = 0.40、1.00、2.20、2.60 上逐点相同（最大差 1e−14），种子和代码路径一致。
- 离线零点与对角水平：
  - ζ：N_off = 0，E_diag/n0 = 0.7498、0.7497、0.7498（cos⁴ + sin⁴ 的平均是 3/4）。
  - 随机 a：N_off = 780–934（占零点约 21%–24%），E_diag/n0 = 0.564–0.583。离线零点按 h(L Im γ) 被截掉，所以随机 a 的 E_k 低于 ζ，不是相位效应。
  - 按 E/E_diag 计，全程平均：随机 a 0.983–1.030，ζ 1.020、1.011、1.002。
- 分带读数。各列依次为：ζ 的 E/E_diag 平均、最小、最大；落在 [0.9, 1.1] 的比例；ζ 的 κ/κ_null 平均、最大；随机 a 的 E/E_diag 平均、最大；|ζ − 随机平均| 的平均。

| 窗 | 带 | ζ E/E_diag 平均、最小、最大 | [0.9,1.1] 比例 | ζ κ/κ_null 平均、最大 | 随机 E/E_diag 平均、最大 | 平均差 |
|---|---|---|---|---|---|---|
| 4 | A [0.30, 1.84) | 1.012、0.978、1.041 | 1.00 | 1.00、3.36 | 1.073、1.214 | 0.061 |
| 4 | B [1.84, 3.54] | 1.077、1.035、1.129 | 0.65 | 0.97、2.45 | 0.978、1.166 | 0.099 |
| 4 | C [3.54, 4.20] | 1.014、0.984、1.080 | 1.00 | 0.94、2.14 | 0.964、0.987 | 0.050 |
| 4 | D [4.20, 9.64) | 0.992、0.844、1.182 | 0.76 | 0.98、2.74 | 0.987、1.124 | 0.072 |
| 4 | E [9.64, 12.34] | 1.050、0.969、1.181 | 0.81 | 0.96、2.56 | 1.015、1.135 | 0.072 |
| 4 | F (12.34, 13.0] | 1.010、0.973、1.051 | 1.00 | 1.19、2.11 | 0.990、1.116 | 0.036 |
| 12 | A | 1.119、1.063、1.169 | 0.36 | 1.05、2.76 | 1.062、1.166 | 0.064 |
| 12 | B | 1.003、0.922、1.072 | 1.00 | 1.01、2.37 | 0.989、1.089 | 0.048 |
| 12 | C | 1.002、0.953、1.026 | 1.00 | 0.87、2.76 | 1.002、1.068 | 0.014 |
| 12 | D [4.20, 9.68) | 0.984、0.898、1.046 | 0.99 | 0.99、2.71 | 1.010、1.097 | 0.033 |
| 12 | E [9.68, 12.38] | 1.028、0.897、1.122 | 0.74 | 1.06、2.68 | 0.996、1.095 | 0.073 |
| 12 | F | 0.950、0.945、0.962 | 1.00 | 0.98、2.27 | 1.037、1.074 | 0.087 |
| 20 | A | 1.079、1.016、1.110 | 0.53 | 1.07、3.00 | 1.065、1.246 | 0.086 |
| 20 | B | 1.021、0.955、1.106 | 0.92 | 1.01、2.04 | 1.015、1.130 | 0.032 |
| 20 | C | 1.069、1.057、1.074 | 1.00 | 0.95、1.89 | 1.017、1.084 | 0.052 |
| 20 | D [4.20, 9.72) | 0.973、0.875、1.065 | 0.89 | 0.99、2.80 | 0.997、1.124 | 0.057 |
| 20 | E [9.72, 12.42] | 0.986、0.952、1.028 | 1.00 | 0.98、2.79 | 0.991、1.087 | 0.013 |
| 20 | F | 1.027、1.022、1.030 | 1.00 | 1.10、2.15 | 0.988、1.064 | 0.038 |

- 噪声：在 d ≥ log 2π 上，ζ 的 E/E_diag 标准差为 0.072、0.053、0.050；随机 a（4 个合并）为 0.051、0.043、0.055。沿 d 的自相关在 Δd = 0.3 处为 0.86、0.71、0.75（单个 L 的能量按 L 带限，相关长度约 0.5–1）。
- 对照登记：
  - 我 (i)"d ≤ 9.0 上至少 90% 的格点在 [0.9, 1.1]"：不对，实测 0.856、0.888、0.835。原因是没有算单个 L 的噪声：sd 约 0.05–0.07，±0.1 只有 1.4–2 个 sd。平均值在 1 附近这一半对。
  - 我 (ii)"d ≥ 3 上至少 95% 的格点 κ/κ_null ≤ 2.5"：对，0.990、0.994、0.996。
  - 我 (iii)"随机 a 在平台上落在 [0.85, 1.15]，C、D 带上与 ζ 的平均差 < 0.1"：
    - 前半：第 4 窗有 0.5% 的格点超出（最大 1.166），第 12、20 窗全在范围内；
    - 后半：对，C 带 0.050、0.014、0.052，D 带 0.072、0.033、0.057。
  - 我 (iv)（把握低）"随机 a 在 E 带至少两窗有 > 1.15 的峰，ζ 没有"：不对。随机 a 在 E 带的最大值为 1.135、1.095、1.087。反而 ζ 第 4 窗在 d ≈ 9.6 有 1.18，但第 12 窗同一处是 0.90（极小），第 20 窗是 1.03，位置不跨窗一致。
  - 对方 (i)"平台上 1 ± 0.1，偏离只在 Bragg 和缺陷谐波处"：均值对，逐点不对。ζ 在 d ≥ log 2π 上落在 [0.9, 1.1] 的比例为 0.784、0.932、0.936；偏离（最低 0.844，最高 1.182）不在跨窗一致的位置，按噪声读。
  - 对方 (ii)"κ 在 √(π/(2N_eff)) 上下"：对。ζ 全程 κ/κ_null 平均 0.988、1.011、1.002，随机 a 为 0.959–1.023。
  - 对方 (iii)"平台上 ζ 和随机 a 没有可分辨的差别"：在这个噪声水平上对。C–F 带的平均差 0.013–0.087，符号不跨窗一致。
- 其他读数：
  - 小 d（A 带，x < t）：随机 a 的 E/E_diag 偏高，d = 0.30–0.50 处三窗平均 1.11–1.15；ζ 为 1.01–1.11。局部形状因子的拐点在 d = 0（τ := L/log(t/2π) = 1），A 带是拐点右侧 0.3–1.8 的区间。
  - d = 3.8（EMP、CAPP 的探针）：ζ 的 E/E_diag 为 1.014、1.000、1.073，κ/κ_null 为 0.77、0.74、0.54。C 带没有谐波峰，探针照登记取 3.80。
  - d* = 2.2：ζ 的 κ/κ_null 为 1.42、2.01、1.28（κ 值与 DS 的 0.090、0.126、0.080 相同）。
  - 以 E_diag 为基准重算：
    - K0 = 399：ζ 在 d* 的核平均 E_k/E_diag = 1.065、1.026、1.006；EM 终点 1.157、1.114（用 ζ 的 E_diag；终点只有在线零点，E_diag 的变化可忽略）。
    - K0 = 1500：ζ 为 1.014、1.003、1.044（用 3/4 近似）。
- 判读：
  - 在 K0 = 399 的模型里，d ∈ [0.3, 13] 全程，ζ 的局部形状因子都在平台水平（平均 1.00–1.02，逐点噪声 5%–7%），κ 在噪声水平；没有看到 m = 2 的 Bragg 峰或缺陷谐波。
  - (E_β) 的比较对象应取每个构型自己的 E_diag，不取随机 a 的 E_k，因为随机 a 有约 22% 的离线零点。
### 自由爬坡的 κ/κ_null：K0 = 399 对 K0 = 1500（2026-12-15；对方第二节第 6 点；从已有输出读出）
- 设置：rs_c2climb.py 的 C2 自由爬坡，只要求计数通过，不加预算；每窗 4 次，起点 start0–3（随机起点，不是 ζ）。κ := C_k/E_k，κ_null = √(π/(2K))：K0 = 399 第 4、12、20 窗 K = 391、399、407，κ_null = 0.0634、0.0627、0.0621；K0 = 1500 的 K = 1492、1500、1508，κ_null = 0.0325、0.0324、0.0323。
- K0 = 399（c2_399_{4,12,20}.txt，12 次，全部收敛、计数通过）：

| 窗、爬坡 | O2 倍数 | Z2 | E_k | κ | κ/κ_null |
|---|---|---|---|---|---|
| 4，0 | ×2.77 | 1.745 | 0.6472 | 0.1062 | 1.67 |
| 4，1 | ×2.59 | 1.731 | 0.6419 | 0.1011 | 1.59 |
| 4，2 | ×6.94 | 2.273 | 0.6849 | 0.1178 | 1.86 |
| 4，3 | ×2.94 | 1.965 | 0.6203 | 0.1164 | 1.84 |
| 12，0 | ×4.56 | 2.495 | 0.7042 | 0.1385 | 2.21 |
| 12，1 | ×5.47 | 2.469 | 0.7060 | 0.1371 | 2.19 |
| 12，2 | ×3.33 | 1.802 | 0.5910 | 0.1073 | 1.71 |
| 12，3 | ×4.55 | 1.807 | 0.6601 | 0.1142 | 1.82 |
| 20，0 | ×4.08 | 1.643 | 0.6295 | 0.1014 | 1.63 |
| 20，1 | ×3.79 | 1.587 | 0.6648 | 0.1092 | 1.76 |
| 20，2 | ×5.30 | 2.167 | 0.6818 | 0.1266 | 2.04 |
| 20，3 | ×6.84 | 2.305 | 0.6688 | 0.1228 | 1.98 |

- K0 = 1500（9 次已完成，6 次本机、3 次服务器）：κ/κ_null 为 2.67、2.93（第 4 窗 c0、c1）；3.06（第 12 窗 c0 本机）、3.24（同一起点服务器）、2.81（c1）；2.54、2.52、3.08、2.96（第 20 窗 c0–c3）。
- 汇总：K0 = 399 为 1.59–2.21（平均 1.86）；K0 = 1500 为 2.52–3.24（平均 2.87）。κ 本身从平均约 0.116 降到约 0.093（×0.80），κ_null 降了 ×0.516。
- 判读：无约束时的最大同步不是噪声的常数倍，从 1.86 倍升到 2.87 倍（×1.54，K 增大 3.76 倍）。混杂因素：自由坐标数不同（尾部素数第 4 窗 69 对 225）；步数 60–92 对 79–96；K0 = 1500 还有 9 次没跑完；同一起点两台机器路径不同。只有两个高度，不能判断是否无界增长。
### EMP、CAPP 结果（K0 = 399，d = 3.80；2026-12-15；rs_c2capE.py、rs_c2cap.py，RS_DSTAR = 3.80 → c2capEP_399_{4,12}_d38、c2capP_399_{4,12}_d38 .txt/.npz；710 s、657 s、999 s、837 s）
- 读数。κ := C_k/E_k；括号内为相对 ζ 的比；E_k/E_diag 用 DS2 测得的 ζ 的 E_diag/n0 = 0.7498、0.7497。

| 窗、构型 | E_k | E_k/E_diag | C_k | κ | Z2 | 步数（接受） | 驼峰碰撞 | 预算拒绝 | 低于 m_* 的驼峰 | 尾部 rms | 终点 λ | 终点 cos |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 4，ζ | 0.7524 | 1.003 | 0.0461 | 0.0613 | 0.846 | — | — | — | 112 | 0 | — | — |
| 4，EM 终点 | 0.8323（×1.106） | 1.110 | 0.0454 | 0.0545 | 0.808 | 194（123） | 41 | 315 | 121 | 0.100 | 1.12e−3 | 0.977 |
| 4，CAP 终点 | 0.7691（×1.022） | 1.026 | 0.0623（×1.351） | 0.0810（+32.2%） | 1.196 | 279（179） | 53 | 455 | 125 | 0.133 | 3.0e−5 | 0.961 |
| 12，ζ | 0.7528 | 1.004 | 0.0568 | 0.0755 | 1.298 | — | — | — | 115 | 0 | — | — |
| 12，EM 终点 | 0.8212（×1.091） | 1.095 | 0.0613 | 0.0746 | 1.295 | 173（109） | 32 | 277 | 126 | 0.093 | 1.02e−3 | 0.959 |
| 12，CAP 终点 | 0.7761（×1.031） | 1.035 | 0.0771（×1.357） | 0.0993（+31.6%） | 1.789 | 241（153） | 38 | 408 | 131 | 0.124 | 4.4e−5 | 0.977 |

  - 四个终点都是：计数通过，N_off = 0，计数丢弃 0，N_off 拒绝 0，重启 0，收敛。
  - CAP 的 O2：×1.94（0.00254 → 0.00491）、×1.80（0.00414 → 0.00745）。终点 λ 是 (∇目标·∇ΣΦ)/|∇ΣΦ|²，cos 是 cos(∇目标, ∇ΣΦ)。
- 和 d* 的对照（同窗、同设置）：
  - EM：E_k 增幅从 +8.65%、+8.63% 变为 +10.6%、+9.1%；以 E_diag 计，终点从 1.157、1.114 变为 1.110、1.095。
  - CAP：O2 从 ×1.80、×1.81 变为 ×1.94、×1.80；κ 增幅从 +25.5%、+31.3% 变为 +32.2%、+31.6%；E_k 增幅从 +2.75%、+4.0% 变为 +2.2%、+3.1%；终点 Z2 从 1.379、1.206 变为 1.196、1.789。
- 对照登记：
  - 对方：
    - "EM 增幅 ≤ 10%"：第 12 窗对（+9.1%），第 4 窗不对（+10.6%）。
    - "两个高度之间的差 ≤ 3 个百分点"：K0 = 1500 未跑，待判。
    - "CAP 的 κ 增幅与 d* 同量级（+25% 到 +35%）"：对（+32.2%、+31.6%）。
    - "若 E_k 能被推高 20% 以上，(E_β^plat) 不成立"：没有触发，最高 +10.6%。
  - 我：
    - "EM ≤ 12%"：对。
    - "与 d* 相差不到 4 个百分点"：对（+2.0、+0.5 个百分点）。
    - "CAP 的 κ 增幅 +15% 到 +45%"：对。
    - "两窗终点 Z2 都不越过 1.538"：EM 终点对（0.808、1.295）；CAP 第 12 窗终点为 1.789，越过了（ζ 自己在这里已是 1.298）。按全部终点读，这一条不对。
- 判读：
  - 在 K0 = 399 的代理偏移 d = 3.8（过了顶带，C 带无谐波）上，B = 1 的预算把片能量钉在 ζ 之上 9%–11%，以 E_diag 计终点为 1.10–1.11，和 d* 处（1.11–1.16）同一水平。按这一个代理点，(E_β^plat) 在 K0 = 399 上得到支持，c(β(ζ)) 约 0.10–0.16（相对 E_diag）。
  - 片能量和对齐仍然基本正交：EM 终点的 κ 不升（0.0613 → 0.0545，0.0755 → 0.0746）；CAP 终点的 E_k 只涨 2%–3%。
  - 预算的相对边际价值：O2 的 λ/O2 为 6.1e−3、5.9e−3（每单位 ΣΦ），E 的 λ/E_k 为 1.3e−3、1.2e−3。对齐对预算的敏感度约是片能量的 4.6–4.7 倍。
- 限制：
  - 只有一个代理点、一个高度（K0 = 399）、两个窗。
  - E_diag 用的是 ζ 的值；终点只有在线零点，E_diag 的变化可以忽略。
  - K0 = 1500 的 d ∈ {3.5, 5, 6.5} 要等快机器，并且要把 dgrid 扩到 7.5 以上。
### 推导与判断：平台需求的素数侧写法，预算的代价（2026-12-15；回应对方第二节第 1、3 点）
- 层平均 = H^{1/2} 半范数 = Λ 加权的素数对数能量 [推导]：
  - Σ_层 λ ≈ (1/log 2)·(1/(X log X))·∫_1^{H_max} J(X,H) dH/H²。其中 J(X,H) = ∫_X^{2X} (ψ(y+H) − ψ(y) − H)² dy，H_max = X e^{−(log X)^{2/3}}；更大的 H 由 Saffari–Vaughan 层处理。
  - ∫∫ |E(y+H) − E(y)|² dy dH/H² 是 E = ψ − y 在 [X, 2X] 上的 Gagliardo H^{1/2} 半范数平方（尺度截断在 [1, H_max]）。对 E′ = μ := Σ Λ(n)δ_n − dy，它等于 μ 的对数能量 −∫∫ log|y − y′| dμ dμ，差常数 2π 和截断。
  - 对角部分，即素数跳跃自身：Σ_{X<n≤2X} Λ(n)² log H_max ≈ X log²X，正好是目标量级。RH（Saffari–Vaughan）给出 ∫ HX log²(X/H) dH/H² ≈ X log³X/3。
  - 所以按层平均，链在平台上需要的是：[X, 2X] 上 Λ 加权、减去均匀背景的素数对数能量，至多是对角部分的常数倍。
  - 按 Λ 的对相关写，这要求 HL 平均精确到二阶（Montgomery–Soundararajan 的 −½ log h 项）。筛法上界不够，例如 Σ Λ(n)Λ(n+h) ≤ (4 + o(1))𝔖(h)X（Bombieri–Davenport，文献，未核对），因为主项要和背景相消。
  - 零点一侧，这是 Σ_{γ,γ′≤X} X^{i(γ−γ′)} w(γ−γ′)/γ ≪ log²X，平凡界给 log³X。H^{1/2} 恰好是临界指数：s < 1/2 时 H^s 的零点和平凡收敛（由低零点主导）；s = 1/2 时平凡界正好多一个 log。
- 预算的代价 [判断]：
  - ΣΦ 有限蕴含窗内没有重零点：两个零点合并时驼峰深度 m_k → 0，Φ_k → ∞。所以"ζ 满足预算"至少包含"窗内全部零点单重"，还带对数矩意义下的定量分离。
  - RH 下已知的比例：至少 2/3 单重（Montgomery 1973），至少 19/27 单重（Bui–Heath-Brown 2013）（文献，未核对）。100% 单重未知。
  - Montgomery 定理（|α| < 1）推不出"间距 < ε 的比例随 ε → 0 趋于 0"：带宽 1 的优函数分辨不了平均间距以下的尺度，界停在一个不趋于 0 的常数上。正因为如此，它连正比例的重零点都排除不了，只得到 2/3。
  - 对数矩只要求深度 < ε 的驼峰比例 f(ε) 满足 ∫_0 f(ε) dε/ε < ∞（GUE 下 f ~ ε³，远够）。这一点在 RH 下也不知道。
  - 所以这是一次交换：一边是平台上的 F（需要二阶抵消），另一边是小驼峰的对数矩（需要平均间距以下的分辨率），加上模型类里 (E_β^plat) 的证明和模型误差的控制。两边都开放，困难的种类不同。
- 建议的数值检验（待登记）：把预算截断为 Σ min(Φ_k, Φ_max)，Φ_max 取 ζ 的驼峰代价的高分位或固定值，看 E 和 κ 是否仍被钉住。
  - 仍被钉住：路线只需"很深的小驼峰罕见"；
  - 一截断就失控：路线需要单零点那一级的输入。
### 注册：自由爬坡终点的 κ(d) 剖面，K0 = 399 对 1500（2026-12-15；对方顺序第 6 项；描述性，数据已在 npz 里）
- 数据：c2_399_{4,12,20}.npz 与 c2_1500_{4,12,20}_srv.npz 存有每个构型在 dgrid = [−4, 6]（步长 0.05）上单个 L 的 PE 和 C2，所以 κ(d) = |C2|/PE 不用重算零点。
- 读数：
  - 构型：终点 c2end0–3、ζ、start0–3。
  - 每个构型的 κ(d)/κ_null，κ_null = √(π/(2K))。
  - 终点剖面的极大位置；核内（[1.9, 3.19]）的加权质心 Σ d κ²/Σ κ²；核外是否有次峰（> 2 倍 κ_null）。
- 我的预测：两个高度上，终点 κ(d) 的极大位置都在 [2.0, 2.8]，两个高度的平均极大位置相差 < 0.3。若 K0 = 1500 的极大位置移到核的上沿（≥ 3.0）或核外，读作支持"随 2θ′ 移动"（尾部缺陷谐波）。
- 限制：爬坡的目标就是这个核上的平均，所以剖面在核内必然高，这只是一个弱检验。
### C2K 完成（K0 = 1500，12 次自由爬坡，服务器）与终点 κ(d) 剖面结果（2026-12-15）
- 交付：c2_1500_{4,12,20}_srv.npz/.txt，sha256sum -c 本机核对全部 OK（清单 sha_c2k_srv.txt）。12 次全部收敛、终点计数通过，runs≥5 全为 0。环境：服务器 Ubuntu 22.04.3、AMD EPYC 7B13、Python 3.12.16、numpy 2.4.4（OpenBLAS），每进程 1 线程，快版 opt/rs_zcount.py、opt/rs_repair.py，F 用原版。
- 12 次终点。核平均 κ/κ_null 由 npz 的 Ck/Ek 算，κ_null = √(π/(2K))；单点峰是 d ∈ [0, 6] 上单个 L 的 κ/κ_null 最大值及其位置。

| 窗、爬坡 | O2 倍数 | Z2 | E_k | 核平均 κ/κ_null | 单点峰（位置） | 步/丢弃/重启 |
|---|---|---|---|---|---|---|
| 4，0 | ×8.26 | 3.914 | 0.6224 | 2.52 | 7.38（2.35） | 79/5/6 |
| 4，1 | ×9.91 | 4.597 | 0.6301 | 2.90 | 6.74（2.25） | 77/15/6 |
| 4，2 | ×10.39 | 3.861 | 0.6332 | 2.66 | 6.96（2.90） | 80/9/6 |
| 4，3 | ×7.85 | 4.294 | 0.6084 | 2.73 | 7.19（2.25） | 77/3/6 |
| 12，0 | ×11.04 | 5.058 | 0.6523 | 3.25 | 6.89（2.45） | 91/4/6 |
| 12，1 | ×5.73 | 4.200 | 0.6223 | 2.89 | 7.83（2.45） | 74/12/6 |
| 12，2 | ×8.53 | 4.723 | 0.6476 | 2.72 | 10.14（2.25） | 86/2/5 |
| 12，3 | ×6.65 | 3.886 | 0.6296 | 2.63 | 6.98（2.35） | 80/2/6 |
| 20，0 | ×10.49 | 4.839 | 0.6452 | 3.02 | 7.27（2.25） | 92/2/5 |
| 20，1 | ×9.88 | 3.851 | 0.6240 | 2.55 | 6.41（2.55） | 77/14/6 |
| 20，2 | ×11.83 | 4.772 | 0.6465 | 3.08 | 6.60（2.75） | 96/0/5 |
| 20，3 | ×14.77 | 4.335 | 0.6531 | 2.96 | 6.21（2.65） | 94/1/7 |

  - 汇总：Z2 平均 4.361（3.851–5.058）；O2 倍数平均 9.61（5.73–14.77）；核平均 κ/κ_null 平均 2.83（2.52–3.25）。K0 = 399 的 12 次为 1.86（1.60–2.21）。
- 跨机器配对（同窗同起点，6 对；服务器 − 本机）：
  - ΔZ2 = +0.173、+0.146、+0.491、+0.079、+1.107、+0.120，6/6 为正，符号检验双侧 P = 0.031。这是事后比较，至少还有倍数、丢弃、步数三个量同时可比，所以只作参考。
  - 倍数差 4/6 为正（双侧 P = 0.69）。丢弃合计服务器 52、本机 61，并不一律更少，第一批"服务器丢弃少"的说法作废。
  - 服务器从程序和 replog 读出：丢弃全部是计数核对失败且修补没修好。
- 终点 κ(d) 剖面（按上一条注册；数据 = npz 里存的单个 L 的 PE、C2，dgrid [−4, 6]，步长 0.05）：
  - 终点单点峰的位置：K0 = 399 平均 2.596，sd 0.268（2.10–2.95）；K0 = 1500 平均 2.454，sd 0.218（2.25–2.90）。两个高度相差 −0.14。
  - 核内加权质心：K0 = 399 平均 2.557（2.46–2.68）；K0 = 1500 平均 2.517（2.46–2.59）。
  - 单点峰的高度：K0 = 399 为 3.0–5.2 倍 κ_null，K0 = 1500 为 6.2–10.1 倍。
  - 核外（[1.6, 3.5] 以外）的最大值：终点平均 2.60（K0 = 399）、2.86（K0 = 1500），多数在 d ≈ 0。ζ 和随机起点在 d ≈ 0 也同样高（K0 = 1500 的起点为 2.1–4.6），所以 d ≈ 0 那里的高值是 τ = 1（L = log(t/2π)）处共有的结构，不是爬坡造出来的。K0 = 1500 在 d ≈ 4.9 附近没有次峰。
- 对照登记：
  - 我"两个高度上终点 κ(d) 的极大位置都在 [2.0, 2.8]"：按逐个终点读不对，24 个里有 4 个在 2.85–2.95（K0 = 399 三个，K0 = 1500 一个）；两个高度的平均（2.60、2.45）在范围内。
  - "两个高度的平均极大位置相差 < 0.3"：对（0.14）。
  - "若 K0 = 1500 的极大位置移到核的上沿（≥ 3.0）或核外，读作支持随 2θ′ 移动"：没有发生。2θ′ 增加了 2.69，峰的位置没有跟着走。
- 判读：
  - 在爬坡核允许的范围内，共振位置停在 d ≈ 2.4–2.6，不随 2θ′ 移动；尾部缺陷谐波的解释（预测移动 +2.69）不被支持。
  - 限制：爬坡的目标就是核 [1.9, 3.19] 上的平均，终点不可能在 4.9 出峰。但若自然共振真移到了核外，K0 = 1500 的同步应当变弱；实测是变强（核平均 2.83 对 1.86），这是间接的反证。
### 注册：跨机器 ΔZ2 的补充配对（2026-12-15）
- 来源：K0 = 1500 的 6 对同起点爬坡里，ΔZ2（服务器 − 本机）6/6 为正，事后比较，双侧 P = 0.031。
- 补充数据：服务器合并测试里 K0 = 399、第 4 窗、nsteps 200 的整段，对本机 c2_399_4.txt（Z2 1.745、1.731、2.273、1.965）。
- 判据：4 对 ΔZ2 也全为正（合计 10/10，双侧 P ≈ 0.002），就当作系统差异去查；否则按偶然处理。
- 我的预测：不会 4 对全为正。
### ΔZ2 补充配对：部分数据（2026-12-15）
- 服务器 K0 = 399 第 4 窗（参数 399 4 74 200，起点 0–3，快版 opt 模块，每进程 1 线程）的 4 行 "c2 climb"，括号内是本机 c2_399_4.txt：
  - climb 0：O2 0.00212 → 0.00587（×2.77），71 步，丢 0，重启 6（本机 0.00588，×2.77，71 步，丢 0，重启 6）
  - climb 1：0.00214 → 0.00573（×2.67），72 步，丢 0，重启 6（本机 0.00556，×2.59，65 步，丢 0，重启 5）
  - climb 2：0.00132 → 0.00983（×7.45），84 步，丢 0，重启 5（本机 0.00917，×6.94，92 步，丢 0，重启 5）
  - climb 3：0.00208 → 0.00605（×2.91），82 步，丢 0，重启 6（本机 0.00610，×2.94，77 步，丢 5，重启 6）
- 终点 O2 差（服务器 − 本机）：−0.00001、+0.00017、+0.00066、−0.00005，正负各半。
- 登记的判据是 ΔZ2。c2endN 行在服务器上，服务器暂时连不上，判定待补。climb 0 两边路径几乎相同（终点 O2 只差 1e−5，步数、重启相同），所以 4/4 为正的可能已经很小。
### 注册：K0 = 1500 的 EM、CAP 批次（EMP15、CAPP15）（2026-12-15；用户同意上服务器）
- 设置：
  - rs_c2capE.py（目标 E_k）和 rs_c2cap.py（目标 O2），与 K0 = 399 的 EMP、CAPP 用同一份代码：探针偏移用环境变量 RS_DSTAR；dgrid 上限 = max(6.0, d* + 1.5)，d* ≤ 4.5 时与原来逐位相同。
  - K0 = 1500 第 4、12 窗；d ∈ {3.5, 3.8, 5.0, 6.5}；q = 3%，B = 1，从 ζ 出发，只动尾部系数；nsteps 上限 400。共 16 个进程。
  - 服务器每进程 1 线程，用快版 opt/rs_zcount.py、opt/rs_repair.py，F 用原版（与 C2K 相同）。
  - 本机先用 nsteps = 1 冒烟（EM 第 4 窗 d = 6.5，CAP 第 12 窗 d = 5.0），看能否走通。
- 读数：同 K0 = 399，即 E_k、C_k、κ、Z2、步数、驼峰碰撞、预算拒绝、低于 m_* 的驼峰、尾部 rms、终点 λ 和 cos。E_k/E_diag 用 3/4 近似（终点只有在线零点）。
- 预测：
  - 对方（已登记）：EM 的 E_k 增幅 ≤ 10%；两个高度之间的差 ≤ 3 个百分点（同一偏移 d = 3.8，K0 = 399 为 +10.6%、+9.1%）；CAP 的 κ 增幅 +25% 到 +35%；若 E_k 能被推高 20% 以上，(E_β^plat) 不成立。
  - 我：
    - (i) 四个偏移、两个窗的 EM 增幅都 ≤ 13%；
    - (ii) d = 3.8 处与 K0 = 399 同窗相差 ≤ 3 个百分点；
    - (iii) EM 终点 E_k/E_diag ≤ 1.15；
    - (iv) CAP 的 κ 增幅在 +15% 到 +60% 之间。理由：K0 = 1500 的自由爬坡同步更强，预算下的增幅也可能更大；
    - (v) EM 增幅不随 d 明显变化，d 从 3.5 到 6.5 的差 ≤ 4 个百分点。
- 判读：
  - EM 在任一偏移超过 +20%：(E_β^plat) 在这个高度不成立。
  - 两个高度差超过 3 个百分点：c(β) 随高度变，要看方向。
### ΔZ2 补充配对：结果（2026-12-15）
- 服务器 K0 = 399 第 4 窗（整段运行与拆开运行逐字相同）的终点 Z2：1.744、1.769、2.283、1.949。本机 c2_399_4.txt 为 1.745、1.731、2.273、1.965。
- ΔZ2（服务器 − 本机）：−0.001、+0.038、+0.010、−0.016，2/4 为正。与 K0 = 1500 的 6/6 合计 8/10，符号检验双侧 P = 0.109。
- 对照登记：判据"4 对也全为正才当系统差异"没有触发；我的预测"不会 4 对全为正"对。按偶然处理，不再追查。
- 附带：K0 = 399 上两台机器的终点差很小（|ΔZ2| ≤ 0.038，climb 0 几乎相同）；K0 = 1500 上差到 0.08–1.1。路径分叉随高度变大（更长的爬坡、更多坐标、更多修补）。
### 注册：p′ 与截断预算（2026-12-15；对方第一节、第三节第 3、4 点；小程序）
- 脚本：rs_c2capEv.py、rs_c2capv.py，由 rs_c2capE.py、rs_c2cap.py 加三个环境变量：
  - RS_PFREE：自由尾部素数个数，取随机嵌套子集，子集种子 RS_PSUB；0 表示全部。
  - RS_PHIMAX：每个驼峰代价的上限；inf 为原预算，0 为不设预算。
  - 默认值复现原脚本。
- 共同设置：K0 = 399，d = 3.80，q = 3%，B = 1（即 Σ min(Φ_k, Φ_max) 不超过 ζ 的同一量），从 ζ 出发，只动尾部系数，nsteps 300。
- 试验组：
  - T（截断）：第 4、12 窗；EM 和 CAP；Φ_max ∈ {4, 2, 0}；p′ 取全部。共 12 次。
  - P（维数）：第 4 窗；EM；p′ ∈ {20, 40}，各 2 个子集（RS_PSUB = 0、1）；B = 1 和 Φ_max = 0 两种预算。共 8 次。p′ 取全部（69）的对照：B = 1 已有（c2capEP_399_4_d38，+10.6%），Φ_max = 0 在 T 组里。
  - F（对方第一节的 p′ 自由爬坡）：rs_c2capv.py 的 O2 目标，Φ_max = 0（不设预算），从 ζ 出发；第 4 窗；p′ ∈ {20, 40, 69}，20、40 各 2 个子集。共 5 次。
    - 与原自由爬坡的差别：原来从随机起点出发，不限制 N_off；这里从 ζ 出发，要求 N_off ≤ N_off(ζ) = 0，驼峰不能变号。
- 读数：
  - E_k、C_k、κ/κ_null、Z2、增幅、步数、驼峰碰撞（变号）次数、N_off 拒绝、是否收敛；
  - 截断组另报深度低于 10⁻³ m_* 的驼峰个数，以及最小驼峰深度与 m_* 之比。
- 预测：
  - 对方：
    - 第一节：p′ = 20、40 的自由爬坡 κ/κ_null ≈ 1.29、1.53（±15%）。
    - 截断：
      - Φ_max = 4 时，EM 和 CAP 与不截断相差都 ≤ 2 个百分点；
      - Φ_max = 2 时，EM 不变，CAP 的 κ 增幅高于不截断，并出现 ≥ 5 个深度 < 10⁻³ m_* 的驼峰；
      - Φ_max = 0 时，EM 增幅在 10%–20%，近重零点个数不超过 p 的量级。
    - p′ 扫描：p′ = 20 时 +3% 到 +6%，p′ = 40 时 +6% 到 +9%（偏向维数限制）。
  - 我：
    - F：p′ = 20、40、69 的 κ/κ_null 分别落在 1.2–1.5、1.4–1.8、1.6–2.1。
    - T：
      - Φ_max = 4、2 与不截断的 EM 增幅相差 ≤ 2 个百分点；
      - Φ_max = 0 的 EM 增幅 ≤ 15%；
      - Φ_max = 0 时 CAP 的 κ 增幅比 B = 1 时高至少 10 个百分点。
    - P：增幅对 p′ 次线性，p′ = 20 的增幅 ≥ p′ = 69 增幅的 40%（维数不是唯一限制）。
- 技术提醒：之前 B > 1 的两次尝试失败过。预算松时，梯度把最浅的驼峰推向碰撞，被计数检查或 N_off 检查拒绝，爬坡停住（O2 只到 ×1.08–1.10）。Φ_max = 0 可能遇到同样的事。所以每次都报碰撞次数和是否收敛；如果停住，结果读作"被 RH 边界挡住"，不读作"被钉住"。
### 注册：分层，素数一侧（2026-12-15；对方第四节第 2 点；小程序）
- 设置：layers2.py。E.npy 为 ψ(n) − n（n ≤ 10⁷）；C(n) = Σ_b E(b)E(n−b)，用 FFT 算；取 N ∈ [2.5·10⁶, 10⁷] 的全部 N（7.5·10⁶ 个）；K = 15（H = 32768，与 Round 17 的 layers.py 相同）；各项都除以 N。
- 读数：
  - (i) 16 项（h = 1, …, 2¹⁴ 和 a_H）对 N 的相关矩阵；
  - (ii) max_N |S|/N、Σ_i max_N |项_i|/N、√(2 log M)·(Σ_i Var)^{1/2}，以及含相关的 √(2 log M)·sd(S/N)，M 为 N 的个数；
  - (iii) |S(N)|/Σ_i |项_i(N)| 的分位数（5% 抽样）。
- 已知部分（不是盲测）：Round 17（edge_layers.md §6）在 2·10⁴ 个随机 N 上已测得：相邻层相关 0.3–0.4，相隔两个八度以上 |corr| ≤ 0.07；N ≤ 10⁷ 上 max |S|/N = 2.98。
- 预测：
  - 对方：|i − j| ≥ 2 时 |ρ_ij| < 0.15；max_N |S| 与高斯最大值的预测相差在 1.5 倍以内。
  - 我：
    - (ii) max_N |S|/N 是 √(2 log M)·sd(S/N) 的 0.4–0.8 倍。理由：h = 1 那一层（奇偶、奇异级数噪声）有界且有结构，不是高斯尾。
    - (ii) Σ_i max_N |项_i| 是 max_N |S| 的 2–4 倍。
    - (iii) 中位数在 0.25–0.5。
### 分层（素数一侧）结果（2026-12-15；layers2.py → layers2_out.txt/.npz；12 s）
- 范围：N ∈ [2.5·10⁶, 10⁷] 的全部 7 500 001 个 N；K = 15，H = 32768；各项除以 N。恒等式 S = a_H + Σ Λ_{2^i} 的误差为 0。
- 各项的 RMS（sd）与 max|·|：

| h | 1 | 2 | 4 | 8 | 16 | 32 | 64 | 128 | 256 | 512 | 1024 | 2048 | 4096 | 8192 | 16384 | a_H |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| RMS | 0.570 | 0.310 | 0.206 | 0.143 | 0.113 | 0.068 | 0.051 | 0.039 | 0.035 | 0.038 | 0.046 | 0.056 | 0.068 | 0.077 | 0.085 | 0.196 |
| max | 2.40 | 1.90 | 1.57 | 1.24 | 0.95 | 0.60 | 0.37 | 0.27 | 0.21 | 0.19 | 0.22 | 0.25 | 0.26 | 0.28 | 0.31 | 0.68 |

  各项均值都在 ±0.002 以内。
- (i) 相关：
  - |i − j| ≥ 2 的 |ρ_ij|：最大 0.385，平均 0.037。
  - 大的几个都在小 h：h2–h8 +0.38，h2–h32 +0.25，h2–h16 −0.23，h1–h4 −0.14，h4–h64 +0.15。这是奇偶和奇异级数的结构。
  - h ≥ 64（含 a_H）里 |i − j| ≥ 2 的最大 |ρ| 为 0.13，是 a_H 与 h = 8192、4096 之间的 −0.13、−0.12。
  - h ≥ 128 的相邻层为 +0.15 到 +0.39。
- (ii) 最大值：
  - max_N |S|/N = 2.984（N = 9 161 880）；Σ_i max_N |项_i| = 11.694。
  - √(2 log M) = 5.627；√(2 log M)·(Σ_i Var)^{1/2} = 4.248；√(2 log M)·sd(S/N) = 4.249。sd(S/N) = 0.7552，(Σ_i Var)^{1/2} = 0.7550，正负相关在总方差里互相抵掉。
  - 比值：max|S| / 高斯最大值 = 0.702；Σ max|项| / max|S| = 3.92。
- (iii) |S|/Σ_i|项_i| 的分位数（375 246 个 N 的 5% 抽样）：5%、25%、50%、75%、95%、99% 分位为 0.031、0.160、0.339、0.539、0.773、0.896。
- 对照登记：
  - 对方"|i − j| ≥ 2 时 |ρ_ij| < 0.15"：按全部层读不对（0.385，在小 h）；只看 h ≥ 64 成立（0.13）。
  - 对方"max_N |S| 与高斯最大值的预测相差在 1.5 倍以内"：对，0.70。
  - 我"0.4–0.8 倍"：对（0.70）。"Σ max|项| 是 max|S| 的 2–4 倍"：对（3.92）。"(iii) 中位数 0.25–0.5"：对（0.339）。
- 判读：
  - 在 N ≤ 10⁷ 上，各层合起来像近似独立的项之和：总方差等于各项方差之和；max|S| 是高斯最大值的 0.70；看不到系统性的层间抵消（锁相），也看不到层层同号的堆积。
  - 唯一的负相关信号是 a_H 与最高两层的 −0.12、−0.13。
  - 限制：这个范围里各层由小 h 的 O(N) 奇偶和奇异级数噪声主导；零点决定的大 h 层只有 0.035–0.085 N，远低于理论上 N log N 的尺度（log N ≈ 16）。所以 log² 增长和渐近的层间关系在这里看不见。
### 登记修正：p′ 与截断预算（2026-12-15）
- 第一批 4 个 F 组（rs_c2capv.py，Φ_max = 0，从 ζ 出发，p′ = 20、40）在 30 步内步长掉到 1e−5，O2 只到 ×1.04–1.05，并有 N_off 拒绝。
  - 原因：不设预算时预算梯度为 0，没有东西把步子从驼峰碰撞上推开；碰撞的试步重试三次都一样，只能缩步长。这和之前 B > 1 的两次失败是同一回事。
  - 按登记里的技术提醒，这读作"被 RH 边界挡住"，不是结果。已经停掉，没有用作任何判读；输出移到草稿目录 stalled_F。
- 改法：凡是"不设预算"的地方，改用 PROJ2（锚定地板）η = 0.05，也就是之前用过的 B ≈ ∞ 近似：每个驼峰不得浅于它在 ζ 时深度的 5%，碰撞由投影挡住。
  - 脚本 rs_c2proj2v.py：由 rs_c2proj2.py 加 RS_DSTAR、RS_OBJ（O2 或 E）、RS_PFREE/RS_PSUB。驼峰梯度也乘掩码，步子留在自由子空间里。
- 新的试验组（K0 = 399，d = 3.80，从 ζ 出发，nsteps 300）：
  - F′（自由爬坡的 p′ 检验）：rs_c2proj2v.py，O2，η = 0.05，第 4 窗，p′ ∈ {20（子集 0、1），40（子集 0、1），全部 69}。5 次。
  - P（EM 维数，B = 1）：rs_c2capEv.py，第 4 窗，p′ ∈ {20, 40} × 子集 {0, 1}。4 次。
  - P0（EM 维数，不设预算）：rs_c2proj2v.py，E，η = 0.05，第 4 窗，p′ ∈ {20（子集 0、1），40（子集 0、1），全部}。5 次。
  - T（截断）：rs_c2capEv.py、rs_c2capv.py，Φ_max ∈ {4, 2}，第 4、12 窗。8 次。这几次仍可能被碰撞挡住，照实报。
  - T0（不设预算的端点，第 12 窗）：rs_c2proj2v.py，E 和 O2 各一次，η = 0.05，全部 p′。2 次。
- 预测不变，按新实现判：对方的 Φ_max = 0 预测对应 P0、T0 里"全部 p′"的那几次；对方第一节的 1.29、1.53 对应 F′。
### 判断：H^{1/2} 临界指数能否省下那一个 log（2026-12-15；用户经侧聊转来"真的没办法了吗"）
- 侧聊的判断：
  - 卡住的一步，在本质上等价于几个经典开放问题：α > 1 对相关的平均形式；短区间素数方差精确到 log（Montgomery–Soundararajan 级）；HL 平均精确到二阶。
  - 尚未排除的缝隙有两条：(a) 原题严格弱于 NA；(b) H^{1/2} 恰好是临界指数，或可借正性、对数凸性、插值省一个 log。
  - 建议转为理论攻关，数值实验不再加。
- 我的判断 [判断，附推导]：
  1. 临界指数不是那个 log 的来源。
     - 截断 H^{1/2} 范数是对尺度 h 求和 J(X,h)/h²，每个尺度的贡献非负。
     - RH 下每个尺度自己就差一个 log：Saffari–Vaughan 给 J ≪ hX log²(X/h)，需要 hX log(X/h)。
     - "临界"只说明约 log X 个尺度贡献同阶。插值、Littlewood–Paley、对数凸性作用于尺度之间的组合，或者需要一个比平凡更好的端点，这里都没有。
     - 核算：H^{1/2±ε} 的平凡界取 ε ~ 1/log X 插值，回到 X log³X。
  2. 正性：F ≥ 0 只给对 x 平均、T 固定的界（Montgomery 的 ∫_b^{b+1}F ≪ 1）。链要 x 固定、对 T 平均，而改变 T 是截断零点、不是调制，没有正性可用。块的 A 半范数三角不等式只能把块界回 𝓕(X,T)，T < X 时仍是未知区。
  3. 单调性：ψ 的 Brun–Titchmarsh 只给增量 O(h log X/log h) 的点态界，远大于典型的 √(h log X)，不带方差信息。
  4. 唯一能让"临界"起作用的是跨尺度的守恒关系（某尺度聚集迫使别的尺度反聚集）。
     - 对非负的方差项，这需要一个关于全部尺度对数能量的恒等式，相当于知道 Σ Λ(p)Λ(q) log|p − q| 的渐近；没有已知的这种恒等式。
     - 对带号的 S(N)，它就是 Conjecture D（层间锁相）；10⁷ 以内没有锁相（见"分层（素数一侧）结果"）。
- 下一步：请对方独立检查第 1、2 点；寻找"x 固定、对 T 平均"的正性或守恒机制；数值不再加新的，在跑的照常收尾。
### p′ 与截断预算：已完成部分的结果，以及停止（2026-12-15）
- 用户指出"仍然在原地打转"。模型实验全部停止。本机队列停在 P0 组中途：F′、P 两组和 P0 的 p′ = 20 已完成；P0 的 p′ = 40、69，T0、T 组没跑完，不报。
- 共同设置：K0 = 399，第 4 窗，d = 3.80，从 ζ 出发；ζ 的 E_k 0.7524，κ = 0.0613（0.97 κ_null，κ_null = 0.0634）。
- F′（O2，地板 η = 0.05，p′ 个自由尾部素数）：

| p′（子集） | O2 倍数 | E_k | C_k | κ/κ_null | 步数 | N_off 拒绝 |
|---|---|---|---|---|---|---|
| 20（0） | ×1.59 | 0.7766 | 0.0542 | 1.10 | 64 | 33 |
| 20（1） | ×1.33 | 0.7751 | 0.0512 | 1.04 | 60 | 9 |
| 40（0） | ×2.09 | 0.8022 | 0.0650 | 1.28 | 60 | 13 |
| 40（1） | ×1.71 | 0.8027 | 0.0598 | 1.18 | 60 | 86 |
| 69（全部） | ×3.23 | 0.8411 | 0.0777 | 1.46 | 72 | 39 |

  - 都收敛，计数通过，N_off = 0。
  - (κ/κ_null)² − 1：p′ = 20 平均 0.145，40 平均 0.515，69 为 1.13，增长快于线性。
- P（EM，B = 1）：E_k 增幅为 p′ = 20 的 +3.4%、+2.3%；p′ = 40 的 +6.2%、+4.9%；p′ = 69 的 +10.6%（已有的 EMP）。相对 p′ = 69 的比例为 27%（p′ = 20）和 52%（p′ = 40），线性比例应为 29%、58%：增幅基本正比于 p′，每个自由坐标约 +0.15%。
- P0（EM，不设预算，地板 η = 0.05）：p′ = 20 为 +7.7%、+6.0%，约为同 p′ 下 B = 1 的 2.4 倍。
- 对照登记：
  - 对方：
    - F′ 的 1.29、1.53（±15%）：p′ = 20 的两个为 1.10（在下沿）、1.04（低于），p′ = 40 的 1.28、1.18 都低于 [1.30, 1.76]。不对，偏高。
    - P 的"p′ = 20 为 +3% 到 +6%，p′ = 40 为 +6% 到 +9%"：每组一个在范围内，一个略低。方向对：偏向维数限制。
  - 我：
    - F′ 的 1.2–1.5、1.4–1.8、1.6–2.1：三组都不对，偏高。
    - "p′ = 20 的增幅 ≥ p′ = 69 增幅的 40%（次线性）"：不对，是 27%，基本线性。
- 判读：
  - 在 M 里，片能量的增益正比于自由坐标数（维数限制）；预算只把它压低约一半。
  - 前几轮 B = 1 时"E 被钉在 +9% 到 11%"主要是维数效应，不是预算或结构的效应。所以 M 类实验对 ζ 本身说明不了什么，这和"格点构造说明预算不是机制"一致。
  - 模型这条线到此关闭。
### 记录：K0 = 1500 批次开跑，以及 N_off 判据随机器变（2026-12-15）
- 服务器 10:39:57 UTC 开跑 16 个进程。30 分钟时，起点的 E_k、C_k、Z2、SumPhi、低于 m_* 的驼峰数都与本机冒烟逐字相同。
- 每步用时 30–155 s 以上。只走 60 步就停的进程估计 1.2–2.5 小时；走到 400 步上限的估计 8–17 小时。
- EM 的 4 个进程到第 10 步都还没有接受过一步。
- N_line（|Im ρ| < 1e-9 且在窗内的零点数）随机器变：第 4 窗服务器 17392、本机 17391；第 12 窗服务器 17498、本机 17493。所以 ζ 自己的 N_off 参考值也随机器变（5.0 对 5.5，5.5 对 8.0）。
  - 原因（服务器会话的猜测，未验证）：1e-9 的判据和 Newton 停止门限 max(1e-9, 1e-15 t) ≈ 1.4e-8 同量级，近实根落在阈值哪一边取决于末位。
  - 后果：约束 N_off ≤ N_off(ζ) 在不同机器上松紧不同。模型线已关闭，不处理，只记下这是模型代码的一个弱点。
- 这批属于已关闭的模型线，是否停掉等用户决定。
### 层内符号 (C2)：对方的分类补充、核对与文献（2026-12-15）
- 对方指出：我的分类（各尺度非负的荷 0、层间符号的 Conjecture D）漏了第三类，即每一层自己的符号。链在每一层用 Cauchy–Schwarz，正是在这一步丢掉了符号。层内带号量就是 N 附近、长 h、带三角权的哥德巴赫误差；零点一侧是荷 2 的乘积，相位 (N/2)^{i(γ+γ′)}，耦合窗是 Fresnel 宽 √(2s)。
- 核对（Lemma 4、5）：
  - 精确的带号层：Λ_h(N) = Σ_k R_z(k) t_h(N − k)/(2h)，R_z(k) = Σ_{a+b=k} (Λ(a) − 1)(Λ(b) − 1)，t_h 是底宽 2h、峰在 k = N − h + 1 的三角权。也就是 R_z 在中心 N − h、半宽 h 的三角加权和的一半（差边界项）。
  - 丢符号的位置只有一处：Lemma 5 的 Λ_h(N) = ∫ F(α)² Ĝ(α) dα ≤ ∫ |F|² |Ĝ|（分壳）。之后 Lemma 6、3 只处理非负的方差。
- 文献 [核对了 arXiv:1606.00869 v2 HTML 版的定理陈述]：Languasco–Zaccagnini（Proc. AMS 2017），在 RH 下，1 ≤ H ≤ N：
  - Thm 2：|Σ_{N−H≤n≤N+H} e^{−n/N}(R(n) − (2ψ(n) − n))(1 − |n − N|/H)| ≪ N log²(2N/H)。这正好是链在每一层的 RH 界。
  - Thm 1：三角加权和 = HN − (2/H)Σ_ρ[(N+H)^{ρ+2} − 2N^{ρ+2} + (N−H)^{ρ+2}]/(ρ(ρ+1)(ρ+2)) + O(N log²(2N/H) + H log²N log(2H))。H = N 时误差为 N log³N，与 LZ 2012 的平方和结果同阶。作者说方法只在 H ≪ N log log N/log³N 时有效。
  - RH 下的短间隔存在性结果（Languasco–Perelli 1994，间隔 C log²N；Chirre–Hagen 2025，(x, x + 123 log²x]）都用 Selberg 的均方，也就是同一个 Cauchy–Schwarz 机制 [只看了摘要]。
  - 结论：目前没有任何 RH 下的结果在某个 h 上胜过每层的 Cauchy–Schwarz 界。
- 范围更正：对方把 (C2) 写成只对 h ∈ [e^c, √N] 求和，不够。h ∈ [√N, 2N e^{−J₀}]（α ∈ [2, (log N)^{1/3}]）在 RH 下要花 Σ_{j ∈ [J₀, (log N)/2]} N j² ≈ N(log N)³/24，同样需要省一个 log。正确的范围是 e^c ≤ h ≤ 2N e^{−J₀}，J₀ 同 §9。
- 判读：(C2) 是"去掉层间抵消后的原题"，即墙检验里的 W2。它严格弱于 W1（NA′ ⟹ (C2)，反向未知），已经没有更弱的逐层改写可做；再往下只剩层间抵消（W4）。
### K0 = 1500 的 EM、CAP 批次已停（2026-12-15）
- 用户在服务器会话里直接说"现在停掉"。16 个进程于 11:17:59 UTC（北京 19:17:59）用 SIGTERM 停掉，运行约 38 分钟，最多到第 20 步，没有写出任何 npz。
- 日志保留：服务器 [path omitted] 下的 16 个 txt 和 cap_log.txt（末尾补了停止记录）；本地副本在 triangle/server2/cap/partial/，sha 已核对。
- 没有结果可报；登记的预测作废。服务器现在空闲，不开新任务。
### (C2) 的零点一侧与工具清单：双方的结论（2026-12-15）
- 对方：
  - 零点一侧（限一轮）：用 Beta 积分精确分解，层 h 的荷 2 部分是两个 Landau 和之积在 x + y = n 上的积分，T ≍ N/h。代入 Gonek 的一致 Landau 公式（对方凭记忆，未核对原文）后，主项 × 主项恰好就是 (C2) 本身，误差 × 误差约 hN log⁴N，比链更差。撞 W2，关闭。
  - 工具清单：Cauchy–Schwarz 加 Selberg、Saffari–Vaughan（就是链本身，W1）；筛法上界；色散法；Type I/II；Fourier 一致性（MRSTT）；短区间素数的大值估计和零点密度；例外集方法；显式公式 / Landau–Gonek。没有一项能过墙。
  - 结构性原因：Ĝ_h 集中在 |α| ≲ 1/h，(C2) 完全落在 q = 1 主弧上分辨率 1/h 的那一段，那里 Λ − 1 除了 ζ 的零点没有别的结构。
- 我的独立核对 [推导]：
  - Fresnel 权展开成 x± = (N/2)e^{±ξ} 处两个全局 Landau 和之积后，尖峰 × 尖峰项对应 pq ≈ x²、|log(p/q)| ≲ 1/√T 的半素数，控制它要短区间里的素数方差，即 W1。与对方第一节一致。
  - 筛法（Bombieri–Davenport）的单边界给出：对 log^C N ≤ h，|Λ_h(N)| ≤ (3 + ε)hN/2。它只在 h ≲ log²N 时胜过 RH 界，只覆盖约 2 log₂ log N 层，即 α ∈ (1, 1 + O(log log N/log N)]。这和 LEDGER 第 72 行"已知输入停在 α = 1 + O(log log T/log T)"一致，不是新东西。
  - 把 q ≥ 2 的 BDH/Hooley 换模数用到 q = 1 这条路，LEDGER 已在 2026-12-09 关闭（NOTES.md Entrance 1）。
- 结论 [判断]：原题现在卡在 (C2) 一个陈述上。它是 q = 1 主弧上关于 ζ 零点的荷 2 二阶陈述，已知工具都用不上，双方也都提不出能过墙的新想法。现状三行：
  - RH 下已知最好的是 N log³N（Languasco–Zaccagnini）；
  - RH 加对相关型假设可到 N log²N（Goldston–Suriajaya Thm 5(B)）；
  - 我们的链把需要的输入收窄到 (C2)：它严格弱于 NA′，也弱于 G–S 的假设，α 只要求到 (log x)^{1/3}。
### 用户的想法："反黎曼的单点零点是否存在必然性规律"（2026-12-15）
- 理解：单点上的塔，即许多条高度带在同一个 x 上以相同的荷 2 相位对齐（违反 (C2) 的构型），是否必然带有某种结构，而这种结构是 ζ 没有的。双方都认为这能过墙检验：它问的是反例必须长什么样，不是换成更强的陈述。
- 对应 r_prime.md 第 13 条（12-13）记下、一直没做的一步：屏障世界缺、ζ 有的三样，即 (a) 全高度零点加精确显式公式，(b) 函数方程，(c) 整数算术。
- 对方的推导（量级为粗估）：
  - 正性挡不住荷 2 塔。取 B_m(x₀) = |B_m| e^{5πi/4}，荷 2 全对齐，荷 1 实部全为负（素数偏多），x₀ 处正性自动满足。x₀ 附近正性只把相干带幅压在 O(√x)，加 Brun–Titchmarsh 也只管到 h ≲ log³x，即 α ∈ (1, 1 + O(log log x/log x)]，与 LEDGER 的筛法那一条一致。
  - 竖线上的大值机制行不通：塔是频率 log x₀ 上的相位结构，在 σ − ½ ≫ 1/log x₀ 的竖线上被 x₀^{−(σ−½)} 衰减掉；整数规则性在竖线上只给一阶增长。
  - (c) 应写成乘法恒等式：dN_Π = exp_*(dΠ)。θ < ¼ 时，[x₀², x₀²(1 + 1/T)] 里平衡半素数的随机涨落（约 √x₀/log x₀）超过整数规则性允许的 x₀^{2θ}，必须由其他成分补偿。
  - 对方登记的预测（把握中等偏低）：满足 RH、显式公式精确、素数测度非负、N_Π = x + O(x^θ)（即使 θ < ¼）的塔世界存在。
- 我的核对 [推导]：
  - 对方给的障碍（"乘法约束只看到第 h 层塔的 h^{−1/2}"）标度有误。第 h 层的零点高度 T ≍ N/h，所以 e^d ≍ h，不是常数。塔的质量落在 |a − N/2| ≲ √(Nh/2π)；令 a = N/2 + u、b = N/2 + v，加法窗 |u + v| ≲ h 与乘法窗 |ab − N²/4| ≲ Nh 的差是曲率 uv ≈ −u²，在整个 |u| ≲ √(Nh) 上都只有 O(1) 个窗宽。也就是说，乘法结构看得到每层塔质量的 O(1) 部分，不是 h^{−1/2}。
  - 但预测的结论我同意，理由换一个：补偿很便宜。同一区间里素数的随机涨落约为 √(x₀ h log x₀)，远大于平衡半素数需要被补偿的偏差（约 λ√x₀/log x₀，h ≳ λ²/log³x₀ 时）。所以只需在 Y = x₀² 处让零点做低于随机水平的微调。更一般地，可以先设计规则的整数测度 dN = dx + dE（E = O(x^θ)），在 Re s = ½ 上任意插值出带塔的零点（E 的 Mellin 变换在那里允许 ≲ |s| 的大小），剩下唯一的约束是 log_*(dN) ≥ 0。这是 BDV、DMV 那类概率构造处理的问题。
- 结论 [判断]：以规则性形式出现的 (c)（哪怕 θ < ¼），加上 (a) 和正性，都不是必然规律。用户的问题由此得到一个精确的回答：反例与 ζ 的区别，必须用到 (b) 函数方程，或 ℕ 的加法算术（素数嵌在整数里、唯一分解）。前者落到反向定理 R′（W3），后者落到 HL 二阶（W1、W2）。这是一个负面的结构性结果，不是新工具。
### 函数方程分支（Kronecker 直线）：关闭（2026-12-15）
- 对方的推导：在 M 里用环面函数 Φ 的谐波展开加驻相，带和精确写成 K-光滑有理数上的指数和：B_m(x₀) ≈ Σ_{|j|≥1} Σ_k A_{m,j,k} e(|j|(x₀/R_k)^{1/|j|}) e^{i⟨k, arg a⟩}，R_k = Π p^{k_p}，驻点 t* = 2π(x₀/R_k)^{1/|j|} ∈ [T_m, 2T_m]。
  - Kronecker 点被积掉：带和是整段 [T_m, 2T_m] 上的积分，不是某一点上的条件。
  - Baker 不适用：驻点方程直接解出 t*，不需要小的线性型。
  - Lindelöf 只控制大小，不约束系数 ψ_{j,k} 的相位。
  - 撞 W2（这是 (C2) 换了一组基）和 W3（函数方程特有的只剩 ψ_{j,k}，即 R′ 的系数刚性）。关闭。
- 我的补充：|j| = 1 的项 e(x₀n′/n) 是 Riemann–Siegel / Voronoi 对偶。它和 12-14 的 Chebyshev–Voronoi 伸缩系统（对偶一侧是平滑的 τ(N) − log N 场）是同一个对偶，那条线 12-15 已关闭（零点部分只编码 ζ(ρ) = 0，回到"逐点 ≤ log T × 局部平均"）。所以对方记下的"塔与 N 对光滑模数的余数相联系"不是新入口；何况 τ(N) 型的量本身可以很大，给不出有界的规律。
- 用户问题的回答：能排除反例的规律，只能来自函数方程（系数刚性，W3）或 ℕ 的加法算术（二阶 HL，W1/W2）。这一轮没有找到能过墙的新规律，但把需要什么样的规律定位清楚了。已记入 LEDGER。
### 造工具（2026-12-15；用户："做！工！具！"，并说明由两个 AI 商量，用户只传话）
- 规格：一个新不等式，对每个 N，把带号层 Λ_h(N) 压到逐层 Cauchy–Schwarz 界的 1/log 以下（对多数二进 h 平均）。它必须带进一样现有工具没用过的结构，并避开 W1–W4，以及 1/ζ′(ρ) 负矩（伸缩恒等式那一条的墙）和奇偶障碍。
- 设计一（仿除数问题）：除数问题之所以有好于均方的逐点界，是因为 Voronoi 对偶系数 τ(n) 显式，可以上指数和方法。带和在 Riemann–Siegel 谐波展开下的对偶是 Σ_k ψ_{j,k} e(x₀/R_k)（K-光滑有理数）。
- 死亡检验（tool_dual_psi.py）：
  - 设置：K = 40（12 个素数），在环面上做蒙特卡洛，样本 4·10⁵；算 Φ/Φ̄ 的 Fourier 系数 ψ_{1,k}（k = 0、单素数 ±1 和 +2、两素数 ±1 ±1）。
  - 对照：Euler 积预测 Π_p c_p(k_p)，其中 c_p(0) = 1 − a²，c_p(1) = a − a³，c_p(−1) = −a，c_p(k ≥ 2) = a^k(1 − a²)，c_p(k ≤ −2) = 0，a = p^{−1/2}。另查积性：ψ(k₁ + k₂) 对 ψ(k₁)ψ(k₂)/ψ(0)。
  - 我的预测：截断到 n ≤ K 破坏了 Euler 积，尾部素数上 ψ 与积预测不符；积性偏差的中位数 > 0.3；设计一死亡。
  - 判读：若 ψ 与积预测或积性在 MC 误差内相符，对偶系数是显式的，设计一可以往下做（上指数和方法）；否则死亡，换设计二。
- 设计一死亡检验结果（数值，K = 40，12 个素数，样本 4·10⁵，蒙特卡洛标准误约 1.6·10⁻³）：
  - ψ_{1,0}：MC 0.1445，Euler 积预测 0.1487。
  - 单素数 k：|ψ − pred| 的均值 0.0384，而 |ψ| 的均值只有 0.0498。小素数接近预测：2 是 0.1157 对 0.1052，3 是 0.0920 对 0.0859，5 是 0.0812 对 0.0665。大素数差得远：23 是 0.1034 对 0.0310，29 是 0.0899 对 0.0276，37 是 0.0801 对 0.0244。
  - 两素数 k：|ψ − pred| 的均值 0.0149，|ψ| 的均值 0.0140，偏差和值本身一样大。
  - 积性：|ψ(k₁+k₂) − ψ(k₁)ψ(k₂)/ψ(0)| / |ψ(k₁+k₂)| 的中位数 0.680，90% 分位 2.726。
  - 附带观察（数值）：对 n ∈ (K/2, K]，ψ_{1,v(n)} ≈ 0.5·n^{−1/2}。例：n = 23 是 0.1034，0.5·n^{−1/2} = 0.1043；n = 37 是 0.0801 对 0.0822；n = 22 是 0.1076 对 0.1066；n = 25 是 0.0981 对 0.1000。
  - 判读：我的预测（积性偏差中位数 > 0.3，设计一死亡）成立。截断和的对偶系数既不是 Euler 积，也不积性，没有 τ(n) 那样的显式公式可以喂给指数和方法。设计一死亡。
  - 局限：只看了 K = 40 的模型。
### 单点零点计数（2026-12-15，用户的想法）
- 用户原话："李曼函数经过某种投送造成了特征值，所以单点零点应该精准的和李曼函数的零点是相等个数，其势在高维应该是同势，也就是说这玩意实质是李曼函数的进一步映射，缺少了映射扭曲变化"；"确定一下单点零点是否和黎曼几乎等个数"。
- 理解：单点零点 = 塔世界的零点，即在同一个 x 上做出荷 2 同相对齐的零点构型（模型 M 里爬出来的终点）。
  - 作为集合，两边都是可数无穷，同势是平凡的（Cantor）。
  - 可检验的形式是窗口里的计数函数：塔世界的零点个数是否等于 ζ 的。
  - 映射扭曲 = 按顺序配对后，每个零点的位移场。
- 已有数据（登记前已读，不算预测）：K0 = 399 的 32 次爬升，ζ 起点和终点都有 N_tot = N_line = ⌊n0⌋（3729 / 3815 / 3905），N_off = 0。
  - 这是爬升时强制的：每一步都查零点个数和 N_off ≤ N_off(ζ)。
  - CAP 的 19 个文件里，N_off 拒绝次数全是 0；计数丢弃 0–17 次，只有三个失败的 b1p5/b2/b4 例外，是 57–58 次；预算拒绝 77–455 次。
  - 所以卡住爬升的是小驼峰预算，不是计数，也不是 RH。
- 新检验（sp_zeros.py，6 个文件：c2proj2_399_4_e05、c2proj2_399_20_e05、c2capP_399_12_d38、c2projF_399_4_p69、c2capEP_399_4_d38、c2cap_399_4_q03）：
  - 记号：γ_k 是 ζ 起点（ψ = 0）在 (t, t+l) 里的实零点，γ′_k 是终点的实零点，都按顺序排；平均间距 Δ = π/θ′(t_mid)；位移 δ_k = (γ′_k − γ_k)/Δ。
  - P1（核对，不是检验）：每个文件两边实零点个数相等。
  - P2（我）：|δ| 的中位数在 [0.03, 0.2] 内，max|δ| < 0.6（每个零点都留在自己的格子里）。
  - P3（我）：间距 < 0.3Δ 的比例，塔世界大于 ζ，6 个文件里至少 4 个如此。
  - P4（我）：δ 的一阶自相关 < −0.3，即位移交错。理由（推导）：尾部素数的改动只动 n = pm 的项，ΔZ 的频率是 log(K/n) ≤ 2.8，远低于零点频率 2θ′ ≈ 11.9，所以 ΔZ 在相邻零点上几乎不变；而 Z′ 在相邻零点上变号，所以 δ_k ≈ −ΔZ(γ_k)/Z′(γ_k) 交错。
  - 判读：
    - P1 和 P2 都成立：用户说的"个数相等、是 ζ 的进一步映射"在模型里字面成立，映射是格子内的位移。计数因此挡不住塔，塔世界和 ζ 的差别只剩位移场，也就是 W3（系数刚性）。
    - P4 成立：扭曲是交错的配对，不是光滑的重新参数化。
- 单点零点计数，结果（数值，sp_zeros_out.txt）。下面每个文件依次列：实零点数 ζ/塔；|δ| 的中位数、q90、q99、max；δ 的一阶自相关；间距 < 0.3Δ 的比例 ζ → 塔；最小间距 ζ → 塔。
  - c2proj2_399_4_e05：3729/3729；0.0237、0.0871、0.1876、0.3058；−0.783；0.0220 → 0.0386；0.0813 → 0.0190。
  - c2projF_399_4_p69：3729/3729；0.0286、0.0975、0.1937、0.3454；−0.785；0.0220 → 0.0410；0.0813 → 0.0189。
  - c2capEP_399_4_d38：3729/3729；0.0150、0.0512、0.1064、0.2113；−0.774；0.0220 → 0.0252；0.0813 → 0.1311。
  - c2cap_399_4_q03：3729/3729；0.0140、0.0440、0.1074、0.2192；−0.788；0.0220 → 0.0236；0.0813 → 0.0982。
  - c2capP_399_12_d38：3815/3815；0.0181、0.0539、0.1125、0.2414；−0.758；0.0241 → 0.0273；0.0257 → 0.0940。
  - c2proj2_399_20_e05：3905/3905；0.0273、0.0910、0.1833、0.3330；−0.760；0.0287 → 0.0412；0.0725 → 0.0186。
  - 所有文件：|δ| > 0.5 的比例为 0；δ 的均值为 0.0000；间距变化 g′ − g 的一阶自相关在 −0.83 到 −0.85 之间。
  - 逐条判读：
    - P1 成立（6/6 个数相等）。
    - P2 部分失败：中位数 0.014–0.029，全部低于我登记的下限 0.03；max 0.21–0.35 < 0.6，这一半成立。我高估了位移：Ck 涨 30–70% 只要每个零点相干地动约 1–3% 的间距，因为荷 2 相位对位移的放大倍数是 L* ≈ 2θ′ + d* ≈ 15.7。
    - P3 成立（6/6，塔世界的小间距都更多）。PROJ 类大约翻倍，CAP 类只多 7–24%，因为预算卡着。
    - P4 成立（−0.76 到 −0.79，强交错）。
  - 结论（数值，限 K0 = 399 的 6 个窗口）：用户说的"个数相等、是 ζ 的进一步映射"在模型里字面成立。塔世界的零点就是 ζ 的零点做一个格子内的小位移：个数、顺序、全部在线上都不变。
  - 映射扭曲是交错的：相邻零点反向移动，也就是配对调制。这正是一阶微扰 δγ_k = −ΔZ(γ_k)/Z′(γ_k)，即 Hellmann–Feynman 的形式：ΔZ 慢变，Z′ 交错变号。
  - 所以计数、RH 和次序都看不见塔。能排除塔的规律，必须在 1–3% 间距的尺度上控制零点位置的交错分量。这就是 W3（系数刚性），没有新墙。
### 侧聊转来：P1 屏障问题（2026-12-15）
- 用户在侧聊的原话："单点零点要确定和李曼函数无关，要确定是真实素数的映射"。
- 侧聊的分析（命题级的照录，未经本会话复核）：
  - 素数测度与 ζ 互相唯一决定：ζ(s) = exp Σ Λ(n) n^{−s}/log n，加上 Dirichlet 级数的唯一性和显式公式。所以"和 ζ 无关"与"是真实素数的像"不能同时成立；"单点零点不是真实素数的像"等价于"ζ 无塔"。
  - 要成为工具，需要一条性质 P：真实素数满足它并且可证，所有塔世界都违反它。
- 把"真实素数"拆成三档：
  - P1：素数落在整数上，即 P′ ⊂ ℤ_{≥2}，d′(n) 是分解方式数。
  - P2：唯一分解，即 d′ ≡ 1。在 P1 和增长条件下，它等价于函数方程（Hamburger 1921，未核对原文）。它的解析面是 W3，算术面是 Type I/II。
  - P3：加法相关，即 W1、W2。
  - P1 是唯一新的一档。
- 侧聊的启发：
  - 只看素数侧时，在整数上取 Cramér 型随机集，再加低于随机水平的偏置，应能造出塔。理由同 12-15 的补偿很便宜。
  - 带诚实零点的版本：Selberg 类次数 1 只有 ζ 和 L(s+iθ, χ)（Kaczorowski–Perelli, Acta Math. 182 (1999)，未核对）。
- 问题 Q_P1（屏障方向）：是否存在 P′ ⊂ ℤ_{≥2}，同时满足下面四条？
  - (a) ζ_{P′} 延拓到 Re s > θ，零点全在 Re s = 1/2，计数与 ζ 相同，显式公式精确；
  - (b) N′(x) = x + O(x^θ)，θ < 1/4；
  - (c) 素数测度非负；
  - (d) 存在 x_k → ∞，使 |S′(x_k)|/(x_k log²x_k) → ∞。
- Q_P1 的两种结果：
  - 存在：证明必须用唯一分解或加法相关。
  - 不存在：P1 加 (a)(b) 推出无塔。
  - 侧聊倾向：去掉 (a) 时塔世界存在；带 (a) 时不清楚。按墙规则，它的工具一面撞 W3。
- 侧聊更正了自己的一句：前提更弱，定理就更强，P1 不会更好证。
- 本会话：只记账，未转给对方。用户随后改做魔法阵可视化（triangle/magic，见 magic/AI_GUIDE.md）。
