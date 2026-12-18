> **镜野诗缇SiTsk.、小王123 · 研究手稿 v1**　[目录](../../attempts/2026-12-16-triangle-log-saving-v1.md) · [来源与 MIT 许可](../../attribution.d/2026-12-16-triangle-log-saving-v1.md)　文中结论及证明状态为原稿记录，未经本库认证。

# Round 25: is the task equivalent to a pair-correlation bound? (alt_phase_world.py, alt_phase_range.py)

2026-12-09. Prompt (a pasted summary): Goldston–Montgomery (1987) tied pair correlation of zeros to the size
of prime fluctuations in short intervals, so "how zeros are spaced" and "integer structure" may be one wall
seen from two sides; the task is reduced to a pair-correlation upper bound on α ∈ [1, (log x)^{1/3}];
suggested next step: prove the converse (task ⇒ that bound), which would make the task equivalent to a
known open problem.

Answer: the converse cannot be proved from RH-level information. A world with RH, positive prime measure,
local zero-density bounds and the explicit formula satisfies the task (|S(N)| ≤ 0.12 N log²N for all N,
numerically) while its zeros are as aligned as in Theorem B's world (NA, NA_avg and Goldston–Suriajaya's
(29) all fail, more and more as N grows). So the task sits strictly between: it needs less than a
pair-correlation bound, namely only that aligned height bands do not point the same way.

## 1. Literature check

- Goldston–Montgomery 1987 (Progr. Math. 70): under RH, the strong pair correlation conjecture is equivalent
  to second-moment asymptotics for primes in short intervals, ranges 1 ≤ h ≤ X^{1−ε} and X^ε ≤ T ≤ X^A
  (as stated by Chan, arXiv math/0206292, and Languasco–Perelli–Zaccagnini). Correct.
- Prime pairs: Montgomery–Soundararajan (2004) derive the variance formula from a uniform Hardy–Littlewood
  conjecture. The reverse (variance or pair correlation ⇒ prime pairs) is not known, so "mutually
  determine" is one-way as far as I know.
- von Koch analogue (Goldston–Suriajaya, arXiv 2205.06503): under RH ψ(x) = x + O(√x log²x) (von Koch 1901),
  never improved under RH alone; Gallagher–Mueller 1978: pair-correlation-type input gives o(√x log²x);
  Gallagher 1980: under RH alone the improvement holds outside a set of finite logarithmic measure.
  Same shape as here: NA ⇒ task (GS 2023; conditional_theorem.md), RH ⇒ task for almost all N
  (almost_all.md, Theorem AA).
- "To prove the task one must first prove the pair-correlation bound" is more than is known: Rounds 21–22
  prove sufficiency (NA, NA_avg ⇒ task), not necessity. This round shows necessity fails at the RH level.

## 2. Why the converse breaks: Hankel versus Toeplitz

With band sums B_m(x) = Σ_{γ ∈ band m} x^{iγ} (bands of zero heights), barrier_theorem.md (D)/(E) give

    S(N)/N ≈ 2 Re Σ_m e^{−iπ/2} w_m B_m(N/2)²  (+ cross-band and off-stationary terms),
    𝓕(x, T) ≈ Σ_{m: band m ≤ T} v_m |B_m(x)|²  (+ ...).

S pairs γ with γ' through γ + γ' and has no complex conjugate (a Hankel-type form); pair correlation pairs
them through γ − γ' with |·|² (Toeplitz). Cauchy–Schwarz turns Toeplitz bounds into Hankel bounds (the
transfer inequality, almost_all.md Theorem T). Nothing turns them back: if band m is aligned at x with
phase θ_m (x^{iγ} = e^{iθ_m} on the band), |B_m| is maximal whatever θ_m is, but its S-contribution has
phase 2θ_m − π/2. With θ_m = π/4 and 3π/4 in alternate bands every |B_m| stays maximal and the
S-contributions alternate in sign.

Near N = 2x e^δ each band contributes a wave packet a_m Re(±W_m(δ)) with W_m(0) = 1 and
|W_m(δ)| ≲ min(1, 1/(T_m|δ|)): bands with T_m|δ| ≪ 1 are nearly constant and alternate (partial sums
≤ max a_m), bands with T_m|δ| ≫ 1 are damped geometrically. So |S| ≲ C·max_m a_m·N ≍ N L², while
𝒮(x) ≍ Σ_m a_m ≍ L³ (L = log x).

## 3. The test world

Theorem B's full lattice (heights [N0^{1/4}, T_b], M = ⌊√(N0/2)/(2√e)⌋ zeros, γ = δ(k + c_k),
δ = 2π/L, L = log(N0/2)), with c_k = 1/8 (Theorem B, "same") or c_k = 1/8 and 3/8 in alternate bands of
height ratio √2 ("alt"). Exact computations: the pair spectrum P[q] (all ordered pairs, Stirling for
Γ(2 + iu)), S(N)/N for every N by one FFT in log N (all γ + γ' lie on (δ/8)Z, so S/N is periodic in log N
with period 8L), alignment 𝓕(x0, T_b) at x0 = N0/2, positivity by FFT of the linear sum on (δ/8)Z.

| N0 | world | NA ratio 𝓕(x0,T_b)/(T_b log x0) | S(N0)/N0 | max over N ∈ [N0^{1/2}, N0²] of abs S/(N log²N) | density ≥ 0 for x ≥ |
|---|---|---|---|---|---|
| 10⁸ | same | 2.46 | 104.87 | 0.307 (at N0) | 17 |
| 10⁸ | alt | 2.36 | −13.25 | 0.112 | 27 |
| 10⁹ | same | 2.93 | 161.18 | 0.375 (at N0) | 20 |
| 10⁹ | alt | 2.87 | −2.24 | 0.114 | 38 |
| 10¹⁰ | same | 3.37 | 235.95 | 0.442 (at N0) | 22 |
| 10¹⁰ | alt | 3.34 | 1.86 | 0.103 | 46 |

(NA asks the NA ratio to stay bounded; the task asks the last-but-one column to stay bounded. The
density thresholds are below L² = 314, 401, 499, i.e. inside the patch [2, L²] of Theorem B.)

All N, alt world (alt_phase_range.py): over a full period of log N the largest abs S/N is 75.4 (10⁸) and
103.3 (10⁹), at log N ≈ 0.035 log N0, i.e. N ≈ 2, inside the patch where the pair formula does not apply
(there S(N) = O(1)); by periodicity it recurs only at N ≈ (N0/2)⁸. Hence for N ≥ N0² the ratio is at
most sup abs(S/N)/(2 log N0)² ≤ 0.06; on [L², N0^{1/2}] it is below 0.0005; on [N0^{1/2}, N0²] it is the
table value. So in the alt world abs S(N) ≤ 0.12 N log²N for every N (pair-formula part; the patch terms
are small by Theorem B's estimates with the Dirichlet-kernel bound for ∫ abs g₀).

## 3b. The same world against the prime-side bound GS (30) (j_spike.py, Round 27)

GS (30): J(x,h) = ∫_0^x (ψ(t+h) − ψ(t) − h)² dt ≪ h x log x for all 1 ≤ h ≤ x (Selberg's bound with one
log saved); it implies the task (GS Cor. 1). In the fake world ψ(t+h) − ψ(t) − h = −2 Re Σ_k ((t+h)^ρ − t^ρ)/ρ
for t ≥ L². Integrating only over t ∈ [x0 e^{−0.05}, x0 e^{0.05}] (a lower bound for J(2x0, h)), divided by
h·2x0·log(2x0):

| N0 | world | h = x0/(2T_a) | h = x0/√(T_a T_b) | h = x0/(T_b/2) | same window at x0·e^{0.5} |
|---|---|---|---|---|---|
| 10⁸ | same | 6.00 | 5.34 | 4.17 | ≤ 0.001 |
| 10⁸ | alt | 5.17 | 4.69 | 3.69 | ≤ 0.009 |
| 10⁹ | same | 7.15 | 7.09 | 5.03 | ≤ 0.001 |
| 10⁹ | alt | 6.73 | 6.73 | 4.80 | ≤ 0.007 |
| 10¹⁰ | alt | | 8.56 | | |

Real primes give J/(h x log(x/h)) ≈ 0.5–0.75 (discussion #8289). In the alt world the ratio is about ten
times that and grows with N0 (4.7, 6.7, 8.6 for the middle h), while the task ratio stays at 0.11. J is a
square, so it sees the alignment and not its direction. Hence, at the RH level, task ⇏ GS (30): the task is
strictly weaker than "Selberg's bound with one log saved", and the equivalence suggested on 2026-12-09
("task ⟺ a known open problem") is not available. The only clean equivalent is the task itself in
Fujii's form (#8289).

## 4. What this says

- The converse "task ⇒ pair-correlation upper bound" cannot be proved from RH-level information (RH,
  local zero density, explicit formula, positive prime measure): the alt world has all of these and the
  task, but not NA, NA_avg (𝒮(x0) ≍ L³) or GS (29). A proof would have to use more of ζ (integer primes,
  the functional equation, Montgomery's α ≤ 1 theorem, ...). If the pair correlation conjecture is true,
  "task ⇒ it" is trivially true, but that is not the equivalence the suggestion asked for.
- The honest final form is a strict sandwich at the RH level:

      pair-correlation upper bound (NA / NA_avg / GS (29))  ⇒  task  ⇒  nothing about alignment beyond RH-level,
      RH-level information  ⇏  task  (Theorem B, Round 24),   task  ⇏  pair-correlation bound  (this round).

- What the task really needs: at each x, zeros in many height bands must not line up at x with the same
  S-phase 2θ − π/2. Lining up with alternating phases is harmless. This is the bilinear analogue of what
  an improvement of von Koch's bound needs (bands lining up at x with the same phase of x^{iγ}/(iγ)), which
  has stayed open since 1901 and, like the task, is known under pair correlation and for almost all x.
- Not a theorem yet. A proof would need, in the alt world: (a) the band version of the stationary-phase
  lemma of barrier_theorem.md 4.9 with a sharp end estimate. That lemma bounds the two ends of the height
  range crudely by O(L²) each, which summed over about L band boundaries would be O(L³) and swamp the
  result; the true end effect (truncated Fresnel sums, pairs within √T of a boundary) is about L²/√T per
  boundary, and the flat 0.11 in the table agrees with that. (b) The wave-packet bound for every N near
  N0. (c) The patch estimate with the Dirichlet-kernel bound for ∫ abs g₀. Same tools as Theorem B.
