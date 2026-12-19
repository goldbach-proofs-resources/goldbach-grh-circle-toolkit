> **镜野诗缇SiTsk.、小王123 · 研究手稿 v1**　[目录](../../attempts/2026-12-16-triangle-log-saving-v1.md) · [来源与 MIT 许可](../../attribution.d/2026-12-16-triangle-log-saving-v1.md)　文中结论及证明状态为原稿记录，未经本库认证。

# Round 22: a transfer inequality, the averaged hypothesis, and "almost all N" under RH alone

Notation as in conditional_theorem.md: z = Λ − 1, S(N) = Σ_{a+b≤N} z(a)z(b), w(u) = 4/(4+u²),
𝓕(x, t) = Σ_{0<γ,γ'≤t} x^{i(γ−γ')} w(γ−γ') ≥ 0 (zeros with multiplicity, RH assumed). Define the
alignment sum at x:

    𝒮(x) := Σ_{m ≥ 0, 2^m ≤ 2x²} [ 𝓕(x, 2^m)/2^m + ∫_{2^m}^{2^{m+1}} 𝓕(x, t) t^{−2} dt ].

Trivially (RH, (L1)) 𝓕(x,t) ≤ 𝓕(1,t) ≪ t log²t, so 𝒮(x) ≪ log³x.

## 1. Transfer inequality

**Theorem T.** Assume RH. There is an absolute C with, for all N ≥ 2,

    |S(N)| ≤ C N log²N + C Σ_{r≥0, N/2^r ≥ 2} (N/2^r) [ 𝒮(N/2^r) + 𝒮(2N/2^r) ].

Proof. Lemma numbers refer to conditional_theorem.md; nothing below uses NA. Constants c₁, c₂, … are
absolute. Let N ≥ N₀, choose K with 2^K ≤ N/log²N < 2^{K+1}, H := 2^K, and v, F, V(·) as in §6 there.

Step 1 (Lemma 4, Lemma 2). S(N) = a_H(N) + Σ_{i<K} Λ_{2^i}(N) and |a_H(N)| ≤ 2AN²/H ≤ 4A N log²N.

Step 2 (one layer). The proof of Lemma 5 uses only (L3) and |Ĝ| ≤ (1/2h) min(h², (2‖α‖)^{−2}); it gives,
for 1 ≤ h ≤ N/2 and H_k := h/2^{k+2},

    |Λ_h(N)| ≤ c₁ Σ_{k≥−1, H_k≥1} 2^{−k} V(H_k)/H_k + c₁ N log N / h.

Step 3 (V on a grid tied to N). Put X_r := N/2^r (r ≥ 0). For 1 ≤ H ≤ N cover [2H, 2N] by the [X_r, 2X_r]
with X_r ≥ 2H and the rest of [−H, 2N] by [−H, 4H]. As in Lemma 6 (Stieltjes, (L4) for the v-terms,
Lemma 2 on [−H, 4H], E(x+H) − E(x) = ψ(x+H) − ψ(x) − H + O(1)):

    V(H) ≤ 2 Σ_{r: X_r ≥ 2H} J(X_r, H) + 4 Σ_r X_r + c₂ H² log⁴N,   J(X,H) := ∫_X^{2X} (ψ(y+H) − ψ(y) − H)² dy.

Step 4 (J through Montgomery sums). Let X ≥ 2, 1 ≤ H ≤ X, T₀ the power of two with X/(2H) < T₀ ≤ X/H, and
Z the power of two in [X², 2X²). Run the proof of Lemma 3 with this T₀ and Z, without NA:
- low zeros (|γ| ≤ T₀): ∫|M_low|² ≤ 16 H² (𝓕(X,T₀) + 𝓕(2X,T₀)) ≤ 16 H X (𝓕(X,T₀) + 𝓕(2X,T₀))/T₀,
  since H/X ≤ 1/T₀;
- high zeros: blocks (T_j, 2T_j], T_j = 2^j T₀, up to Z. The partial-summation step gives
  ∫_Y^{2Y} |b_j|² du/u ≤ (16/T_j) Ψ(Y, T_j) with

      Ψ(Y, T) := (𝓕(Y, 2T) + 𝓕(Y, T))/T + ∫_T^{2T} (𝓕(Y, t) + 𝓕(Y, T)) t^{−2} dt,

  so ∫_Y^{2Y} |Bv|² du/u ≤ (64/T₀) Σ_j 2^{−j/2} Ψ(Y, T_j), ∫_Y^{2Y} |A|² ≤ 16Y²(64/T₀) Σ_j 2^{−j/2} Ψ(Y, T_j),
  and ∫|M_high|² ≤ 4(∫_X^{2X} + ∫_{2X}^{4X})|A|² ≤ c₃ (X²/T₀) Σ_{Y∈{X,2X}} Σ_j 2^{−j/2} Ψ(Y, T_j),
  with X²/T₀ < 2HX.
With the remainder r(y) as before (∫|r|² ≪ log²X):

    J(X, H) ≤ c₄ H X 𝒬(X, T₀) + c₄ log²X,   𝒬(X, T₀) := Σ_{Y∈{X,2X}} [ 𝓕(Y,T₀)/T₀ + Σ_{j≥0} 2^{−j/2} Ψ(Y, 2^jT₀) ].

Step 5 (assembly). Insert Steps 3–4 into Step 2 and sum over the layers h = 2^i, i < K:
- Σ_h Σ_k 2^{−k} (4 Σ_r X_r)/H_k ≤ Σ_h Σ_k 2^{−k} 16N·2^{k+2}/h ≪ N Σ_h (log h + 1)/h ≪ N;
- Σ_h Σ_k 2^{−k} c₂ H_k log⁴N ≪ Σ_h h log⁴N ≪ H log⁴N ≤ N log²N;
- Σ_h Σ_k 2^{−k} Σ_r c₄ log²N / H_k ≪ log³N Σ_h (log h + 1)/h ≪ log⁴N;
- Σ_h c₁ N log N / h ≤ 2c₁ N log N;
- main term: Σ_h Σ_k 2^{−k} Σ_r 2c₄ X_r 𝒬(X_r, T₀(X_r, H_k)). For fixed r and a power of two 2^m, the
  condition T₀(X_r, H_k) = 2^m pins H_k = 2^{i−k−2} to the unique power of two in (X_r/2^{m+1}, X_r/2^m],
  so each layer i has at most one k and Σ 2^{−k} ≤ Σ_{k≥−1} 2^{−k} = 4. Hence the main term is
  ≤ 8c₄ Σ_r X_r Σ_m 𝒬(X_r, 2^m).
Finally, for Y ∈ {X, 2X}: Σ_m Σ_{j≥0} 2^{−j/2} Ψ(Y, 2^{m+j}) ≤ (Σ_j 2^{−j/2}) Σ_{m'} Ψ(Y, 2^{m'}) ≤ 3.5 Σ_{m'} Ψ(Y, 2^{m'}),
and in Σ_{m'} Ψ(Y, 2^{m'}) each 𝓕(Y, 2^n)/2^n occurs with total coefficient ≤ 2 + 1 + ½ and each block
integral ∫_{2^n}^{2^{n+1}} 𝓕(Y,t) t^{−2} dt once. The last block ends at Z, so every height used satisfies
2^n ≤ Z < 2X² ≤ 2Y², which is inside the range of 𝒮(Y). Hence Σ_m 𝒬(X, 2^m) ≤ 17 (𝒮(X) + 𝒮(2X)).
With X_r = N/2^r this is the claim; r with X_r < 2 give O(1). ∎

Consistency: with the trivial bound 𝒮 ≪ log³ the right side is ≪ N log³N (Goldston–Yang /
Languasco–Zaccagnini). Terms with N/2^r < N/log N contribute ≪ Σ (N/2^r) log³N ≪ N log²N, so only
the O(log log N) points x ∈ [N/log N, 2N] matter at full weight.

## 2. The averaged hypothesis is enough

**Hypothesis NA_avg.** 𝒮(x) ≤ C₀ log²x for all large x.

**Corollary 1.** RH + NA_avg ⇒ |S(N)| ≪ N log²N for all N ≥ 2.  (Theorem T; Σ_r (N/2^r) log²N ≪ N log²N.)

Comparison with NA (conditional_theorem.md): NA asks 𝓕(x, T) ≤ C₀ T log x for every T in the range;
NA_avg asks this only on average over the ≈ 2 log₂x dyadic heights T ≤ 2x². Parts of the sum are free:
- T ≤ e^{(log x)^{2/3}}: trivial bound, total ≪ Σ_{m ≲ (log x)^{2/3}} m² ≪ log²x;
- x ≤ T ≤ 2x²: Montgomery's theorem (RH), 𝓕(x,T) ≈ (T/2π) log x, total ≪ log²x.
So NA_avg is a statement about the dyadic heights e^{(log x)^{2/3}} ≤ T ≤ x only, on average. A height
T at which the zeros sit fully on (2π/log x)Z has 𝓕(x,T)/T ≍ log²x (for the full lattice 𝓕 ≈ T (log x)²/2π),
so NA_avg allows a bounded number of fully aligned heights; the lattice worlds of the barrier align at
≍ log x heights and give 𝒮(N/2) ≍ log³N.

## 3. Almost all N under RH alone

**Lemma PC (pair counts; Montgomery).** Under RH, for t ≥ 2 and D > 0,
#{0<γ,γ'≤t : |γ−γ'| ≤ D} ≪ N(t)(1 + D log t)   (pairs counted with multiplicity).

Proof. For D > 2 this follows from (L1) alone: the count is ≤ N(t)·max_s (N(s+D) − N(s−D)) ≪ N(t) D log t.
Let D ≤ 2 and t ≥ t₀ (smaller t only change the constant). Montgomery's function
F(α) = (2π/(t log t)) Σ_{0<γ,γ'≤t} t^{iα(γ−γ')} w(γ−γ') is real, even, ≥ 0, and under RH
F(α) = (1 + o(1)) t^{−2|α|} log t + |α| + o(1) uniformly for |α| ≤ 1 (Montgomery 1973; in this form
Goldston–Suriajaya (23)). For r ∈ L¹ with r̂(α) = ∫ r(u) e(−αu) du in L¹ (Montgomery's convolution identity)

    Σ_{0<γ,γ'≤t} r((γ−γ') log t / 2π) w(γ−γ') = (t log t / 2π) ∫ F(α) r̂(α) dα.

Take K = max(1, D log t / π) and r(u) = (sin(πu/K)/(πu/K))², so r̂(α) = K max(0, 1 − K|α|) is supported in
[−1/K, 1/K] ⊂ [−1, 1]. Then ∫ F r̂ ≤ K log t (1+o(1)) ∫ t^{−2|α|} dα + ∫ K(1−K|α|)(|α| + o(1)) dα ≤ 2K + 2.
On the left, every pair with |γ−γ'| ≤ D has |u| = |γ−γ'| log t/2π ≤ K/2, hence r(u) ≥ 4/π², and
w(γ−γ') ≥ 4/(4+D²) ≥ 1/2. So the number of such pairs is ≤ (π²/2)(t log t/2π)(2K + 2) ≪ N(t)(1 + D log t). ∎

**Lemma Q (log-averaged Montgomery sums).** Let φ be smooth, supported in [1, 2], 0 ≤ φ ≤ 1. Under RH,
for Y ≥ 2, c ∈ (0, 2] and 2 ≤ t ≤ 16Y⁴,

    Σ_{N≥1} φ(log N / log Y) 𝓕(cN, t) / N ≪_φ N(t) log Y.

Proof. Replace the sum over N by ∫ φ(log u/log Y) 𝓕(cu, t) du/u; the difference is ≪ N(t) log²t / Y
(the u-derivative of 𝓕(cu,t) is ≤ u^{−1} Σ |γ−γ'| w(γ−γ') ≪ u^{−1} N(t) log²t). The integral equals
Σ_{γ,γ'} w(d) c^{id} Φ̂(d) with d = γ−γ' and |Φ̂(d)| = |∫ φ(v/log Y) e^{idv} dv| ≪ log Y min(1, (d log Y)^{−2}).
Split: |d| ≤ 1/log Y gives ≪ log Y · N(t)(1 + log t/log Y) ≪ N(t) log Y (Lemma PC, log t ≪ log Y);
dyadic 1/log Y < |d| ≤ D ≤ 1 gives ≪ Σ_D log Y (D log Y)^{−2} N(t)(1 + D log t) ≪ N(t) log Y;
|d| > 1 gives ≪ Σ_{D≥1} D^{−2} (log Y)^{−1} N(t)(1 + D log t) ≪ N(t). ∎

**Theorem AA.** Assume RH. For every smooth φ as above and Y ≥ 2,

    Σ_N φ(log N/log Y) |S(N)| / (N² log²N) ≪_φ log Y.

Consequently, for λ ≥ 1, the N with |S(N)| > λ N log²N have upper logarithmic density ≪ 1/λ; and for any
ω(N) → ∞, |S(N)| ≤ ω(N) N log²N for all N outside a set of logarithmic density 0.

Proof. Insert Theorem T. The first term gives ≪ Σ φ/N ≪ log Y. For the second, fix r and c = 1/2^r or
2/2^r; as N runs over supp φ(log N/log Y), x = cN ≤ 2Y², so every m with 2^m ≤ 2x² has 2^m ≤ 8Y⁴ and,
the terms being ≥ 0, we may sum over all m ≤ log₂(8Y⁴):

    Σ_N φ(·) 𝒮(cN)/(N log²N) ≤ (log Y)^{−2} Σ_{m ≤ log₂ 8Y⁴} [ Σ_N φ 𝓕(cN,2^m)/(N 2^m)
                                     + ∫_{2^m}^{2^{m+1}} Σ_N φ 𝓕(cN,t)/N · t^{−2} dt ]
                                 ≪ (log Y)^{−2} Σ_{m ≪ log Y} m log Y ≪ log Y,

by Lemma Q and N(t) ≪ t log t. Summing over r with weights 2^{−r}·(N/2^r)/N gives ≪ log Y. The density
statements follow by Markov's inequality on the dyadic-in-log blocks [Y, Y²]. ∎

So under RH alone, the target bound |S(N)| ≪ N log²N holds with the constant λ outside a set of N of upper
logarithmic density O(1/λ), and with any factor ω(N) → ∞ it holds outside a set of logarithmic density 0. The exceptional N,
if any, are those near which the zeros up to height ≈ √N line up with (2π/log x)Z for x ≍ N in many
height bands at once (NA_avg fails at some x ∈ [N/log N, 2N]).

## 4. Numbers (align_sum.py)

Per dyadic height, F(x, T)/T at x = N/2. Random level = N(T)/T ≈ log(T/2πe)/(2π) + 7/(8T) (the diagonal
term). An earlier version of this table used (log T)/(2π) instead, which is 31–80 % too high at these T and
made the real zeros look "below random"; corrected 2026-12-09 after the check in goldbach-084/03_numerics.md.

| T | 2^6 | 2^7 | 2^8 | 2^9 | 2^10 | 2^11 |
|---|---|---|---|---|---|---|
| random level N(T)/T | 0.22 | 0.33 | 0.43 | 0.54 | 0.65 | 0.76 |
| real zeros, N = 10^8 | 0.28 | 0.36 | 0.43 | 0.51 | 0.67 | 0.76 |
| fake world, N = 10^8 | 0.45 | 0.79 | 1.36 | 2.00 | 2.87 | 3.87 |

The real zeros sit at the random level (diagonal dominance, F ≈ 1 in the N(T) normalization); the fake world
is 1.5–5 times above it and the excess grows with the height.

Partial sums over 2^4 ≤ T ≤ 2^13 for real zeros: 5.08, 4.98, 5.06, 4.80 at x = 10^6, 10^8, 10^10, 10^12
(no growth with x); over the heights the fake worlds have: real 2.39 vs fake 7.80 (N = 10^7), real 3.18
vs fake 11.44 (N = 10^8). The fake per-height values grow roughly like m², as full alignment predicts.

## 5. Status of the pieces

- Theorem T, Corollary 1, Lemma PC, Lemma Q, Theorem AA: complete proofs above, from the lemmas of
  conditional_theorem.md (Gallagher, truncated explicit formula, Cramér, Fejér, von Koch) and Montgomery's
  pair correlation theorem in the uniform form for 0 ≤ α ≤ 1 (Montgomery 1973, Goldston–Montgomery 1987;
  quoted as eq. (23) of Goldston–Suriajaya). No other unproved input.
- Not done: the exceptional set is not shown to be empty; that is NA_avg, still open.
