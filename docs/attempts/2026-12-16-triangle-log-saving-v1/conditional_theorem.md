> **镜野诗缇SiTsk.、小王123 · 研究手稿 v1**　[目录](../../attempts/2026-12-16-triangle-log-saving-v1.md) · [来源与 MIT 许可](../../attribution.d/2026-12-16-triangle-log-saving-v1.md)　文中结论及证明状态为原稿记录，未经本库认证。

# Round 21: no lattice alignment of zeros ⇒ the triangle bound (complete proof)

## 0. Statement

Nontrivial zeros ρ = ½ + iγ are counted with multiplicity (RH is assumed throughout). Put
w(u) = 4/(4+u²) and Montgomery's (unnormalized) sum

    𝓕(x, T) := Σ_{0<γ,γ'≤T} x^{i(γ−γ')} w(γ−γ')          (x > 0, T ≥ 2).

**Hypothesis NA (no lattice alignment).** There are C₀, x₀ such that 𝓕(x, T) ≤ C₀ · T · log x for all
x ≥ x₀ and 2 ≤ T ≤ x².

**Theorem.** RH and NA imply: there is C > 0 with |S(N)| ≤ C N log² N for all N ≥ 2, where
S(N) = Σ_{a,b≥1, a+b≤N} (Λ(a)−1)(Λ(b)−1). This is the statement of L-goldbach-centered-triangle-log-saving
with NA added. Section 9 shows that the smaller range e^{(log x)^{2/3}} ≤ T ≤ x² (hypothesis NA') is
enough.

**What NA says.** Since ∫_R e^{−2|τ|} e^{iτu} dτ = w(u),

    𝓕(x, T) = ∫_R e^{−2|τ|} |Σ_{0<γ≤T} (x e^τ)^{iγ}|² dτ ≥ 0.

So 𝓕 measures how well the zeros up to T line up with the lattice (2π/log x)Z, averaged over windows of
length about 1. Random-looking zeros give about (T/2π) log T; zeros sitting on that lattice give about
T log²T (each unit window contributes (log T)² instead of log T). NA says that for every x the alignment
is at most a factor log x / log T above the random level.

- For T ≤ e^{√log x} NA holds trivially: 𝓕(x,T) ≤ 𝓕(1,T) ≪ T log²T ≤ T log x.
- For x ≤ T ≤ x² it follows from Montgomery's theorem under RH,
  𝓕(x,T) = (T/2π)(x^{−2} log²T + log x)(1 + o(1)) uniformly for 1 ≤ x ≤ T.
- The content is the range e^{√log x} ≤ T ≤ x (pair correlation at α = log x/log T ∈ [1, √log x]).
- 𝓕(x e^s, T) ≤ e^{2|s|} 𝓕(x, T) (because e^{−2|τ−s|} ≤ e^{2|s|} e^{−2|τ|}), so it suffices to check NA
  at x = 2^k.

**Relation to the literature.** NA is hypothesis (29) of Goldston–Suriajaya, "On an average Goldbach
representation formula of Fujii", Nagoya Math. J. 250 (2023) (arXiv 2110.14250), in the range
T ≤ x ≤ T^{log T}, extended by the trivial and Montgomery ranges above. Their Theorem 5(B) and Corollary 1
already give Fujii's formula with error O(N log²N) under RH + (29), and S(N) differs from that error by
O(N) (Section 7). They call (29) a new conjecture: Montgomery's pair correlation conjecture in the form
F(x,T) ~ (T/2π) log T for T ≤ x ≤ T^A gives it only for fixed A. The proof below is independent of
theirs: it runs through the identity S(N) = C(N) − C(N−1) and the hard-edge layers of edge_layers.md.

## 1. Standard inputs

(L1) N(t+1) − N(t) ≪ log(t+2) for the zero counting function (unconditional).
(L2) Truncated explicit formula (Montgomery–Vaughan, Multiplicative Number Theory I, Thm 12.5): for y ≥ 2,
     Z ≥ 2, ψ₀(y) = y − Σ_{|γ|≤Z} y^ρ/ρ − log 2π − ½ log(1 − y^{−2}) + R(y, Z) with
     R(y,Z) ≪ (y/Z) log²(yZ) + log y · min(1, y/(Z⟨y⟩)), ⟨y⟩ the distance to the nearest prime power ≠ y.
     ψ₀ = ψ except at prime powers, which does not matter inside integrals.
(L3) Gallagher's lemma (Gallagher 1970, Lemma 1; Montgomery, Topics, Lemma 1.9): for H ≥ 1 and
     absolutely summable c_n, ∫_{|α|≤1/(2H)} |Σ c_n e(nα)|² dα ≤ c_G H^{−2} ∫_R |Σ_{x<n≤x+H} c_n|² dx.
(L4) von Koch under RH: |ψ(x) − x| ≪ √x log²x.

## 2. Lemma 1 (log-scale mean values)

For finitely many real γ (with multiplicity), complex v_γ and Y > 0:

    ∫_Y^{2Y} |Σ_γ v_γ u^{iγ}|² du/u ≤ 4 Σ_{γ,γ'} v_γ v̄_{γ'} Y^{i(γ−γ')} w(γ−γ').

Proof. With u = Y e^τ the left side is ∫_0^{log 2} |Σ v_γ Y^{iγ} e^{iτγ}|² dτ. On [0, log 2] we have
e^{−2τ} ≥ 1/4, so it is at most 4 ∫_R e^{−2|τ|} |Σ v_γ Y^{iγ} e^{iτγ}|² dτ; expand the square and use
∫ e^{−2|τ|} e^{iτu} dτ = w(u). ∎

With v_γ = 1 on 0 < γ ≤ T: ∫_Y^{2Y} |Σ_{0<γ≤T} u^{iγ}|² du/u ≤ 4 𝓕(Y, T).

## 3. Lemma 2 (Cramér's mean square, RH)

There is an absolute A with Σ_{b≤n} Δ(b)² ≤ A n² for all n ≥ 1, where Δ(y) = ψ(y) − y. Consequently
|C(n)| ≤ A n² for C(n) = Σ_{b=0}^{n} E(b)E(n−b), E(b) = ψ(b) − b (Cauchy–Schwarz).

Proof. Take Z = X² in (L2) for y ∈ [X, 2X]. Then ∫_X^{2X} |Σ_{|γ|≤Z} y^ρ/ρ|² dy
≤ 4X² ∫_{log X}^{log 2X} |Σ_{|γ|≤Z} e^{iγu}/ρ|² du ≤ 4X² Σ_{γ,γ'} min(log 2, 2/|γ−γ'|)/|ρρ'|, and the
double sum is finite by (L1): for fixed γ the inner sum is ≪ log²(|γ|+2)/(|γ|+1). The error terms of
(L2) contribute O(X + log²X) to ∫_X^{2X} Δ² (the min-term is large only within X/Z of the ≤ 4X prime
powers). So ∫_X^{2X} Δ² ≪ X²; summing dyadically and using ∫_b^{b+1} Δ² = Δ(b)² − Δ(b) + 1/3 and
Σ_{b≤n} Δ(b) ≪ n^{3/2} gives the claim. ∎

## 4. Lemma 3 (NA gives the variance with one logarithm)

Assume RH and NA. There is B (depending on C₀, x₀) with

    ∫_X^{2X} (ψ(y+H) − ψ(y) − H)² dy ≤ B H X log 2X      for all X ≥ 2 and 1 ≤ H ≤ X.

Proof. For X < x₁ (a constant) the left side is bounded, so assume X ≥ x₁ ≥ x₀. Take Z = X² in (L2):
for almost all y ∈ [X, 2X], ψ(y+H) − ψ(y) − H = −M(y) + r(y) with M(y) = Σ_{|γ|≤Z} ((y+H)^ρ − y^ρ)/ρ
and ∫_X^{2X} |r|² ≪ log²X (as in Lemma 2; the constants log 2π cancel and the ½ log(1 − y^{−2}) terms
differ by O(H/y³)). Put T₀ = X/H ∈ [1, X] and split M = M_low + M_high at |γ| = T₀.

Low zeros. ((y+H)^ρ − y^ρ)/ρ = ∫_0^H (y+s)^{ρ−1} ds, so M_low(y) = ∫_0^H Σ_{|γ|≤T₀} (y+s)^{ρ−1} ds and,
by Cauchy–Schwarz in s and |(y+s)^{ρ−1}| = (y+s)^{−1/2},

    ∫_X^{2X} |M_low|² ≤ H² ∫_X^{3X} |Σ_{|γ|≤T₀} u^{iγ}|² du/u ≤ 4H² ∫_X^{3X} |Σ_{0<γ≤T₀} u^{iγ}|² du/u,

because Σ_{|γ|≤T₀} u^{iγ} = 2 Re Σ_{0<γ≤T₀} u^{iγ}. Split [X, 3X] ⊂ [X, 2X] ∪ [2X, 4X] and apply
Lemma 1 and NA at x = X and x = 2X (T₀ ≤ X ≤ x²): the result is ≤ 4H² · 4 · 2C₀ T₀ log 2X
= 32 C₀ H X log 2X.

High zeros. M_high(y) = A(y+H) − A(y) with A(u) = Σ_{T₀<|γ|≤Z} u^ρ/ρ, so
∫_X^{2X} |M_high|² ≤ 4 ∫_X^{3X} |A(u)|² du. Pairing γ with −γ, |A(u)|² ≤ 4u |Bv(u)|² with
Bv(u) = Σ_{T₀<γ≤Z} u^{iγ}/(½+iγ). Cut (T₀, Z] into blocks I_j = (T_j, T'_j], T_j = 2^j T₀,
T'_j = min(2T_j, Z), j = 0, …, J, and put b_j(u) = Σ_{γ∈I_j} u^{iγ}/(½+iγ). By Cauchy–Schwarz with
weights 2^{∓j/2}, |Bv|² ≤ 4 Σ_j 2^{j/2} |b_j|². Partial summation with N_u(t) = Σ_{T_j<γ≤t} u^{iγ}:

    b_j = N_u(T'_j)/(½+iT'_j) + i ∫_{T_j}^{T'_j} N_u(t)(½+it)^{−2} dt,
    |b_j|² ≤ (2/T_j) ( |N_u(T'_j)|²/T_j + ∫_{T_j}^{T'_j} |N_u(t)|² t^{−2} dt ).

For Y ≥ X and t ≤ Z ≤ Y², Lemma 1 and NA give ∫_Y^{2Y} |N_u(t)|² du/u ≤ 8(𝓕(Y,t) + 𝓕(Y,T_j))
≤ 24 C₀ T_j log Y. Hence ∫_Y^{2Y} |b_j|² du/u ≤ 72 C₀ log Y / T_j, then
∫_Y^{2Y} |Bv|² du/u ≤ 288 C₀ (log Y / T₀) Σ_j 2^{−j/2} ≤ 985 C₀ log Y / T₀, and
∫_Y^{2Y} |A|² du ≤ 16 Y² · 985 C₀ log Y / T₀. Using Y = X and Y = 2X:

    ∫_X^{2X} |M_high|² ≤ 4 · 16 · 985 · 5 · C₀ X² log 2X / T₀ ≤ 3.2·10^5 C₀ H X log 2X.

Collecting, ∫_X^{2X} (ψ(y+H) − ψ(y) − H)² ≤ 3(∫|M_low|² + ∫|M_high|² + ∫|r|²) ≤ B H X log 2X. ∎

(Where NA was used: x ∈ {X, 2X}, T ∈ [T₀, X²]. For T ∈ [X, X²] this is Montgomery's range, so under
RH only T₀ ≤ T ≤ X is new.)

## 5. Lemma 4 (identities; edge_layers.md §1, §4)

E(x) = ψ(x) − ⌊x⌋, C(n) = Σ_{b=0}^{n} E(b)E(n−b), R_z(k) = Σ_{a+b=k} z(a)z(b), z = Λ − 1. Then
S(N) = C(N) − C(N−1); Σ_{N−h<m≤N} S(m) = C(N) − C(N−h). With a_h(N) = (C(N) − C(N−h))/h and
Λ_h(N) = a_h(N) − a_{2h}(N) = (C(N) − 2C(N−h) + C(N−2h))/(2h), for H = 2^K ≤ N:

    S(N) = a_H(N) + Σ_{i=0}^{K−1} Λ_{2^i}(N),   Λ_h(N) = Σ_k R_z(k) g_h(k),   g_h(k) = t_h(N−k)/(2h),

where t_h(t) = #{(s,s') ∈ [0,h−1]²: s+s' = t}.

## 6. Lemma 5 (one layer) and Lemma 6 (smoothed variance)

Fix N ≥ 3 and v ∈ C¹ with 0 ≤ v ≤ 1, v = 1 on [0, N], v = 0 on [2N, ∞), |v'| ≤ 2/N. Put
F(α) = Σ_{n≥1} z(n)v(n)e(nα) and V(H) = ∫_R |Σ_{x<n≤x+H} z(n)v(n)|² dx.

**Lemma 6.** Under RH and NA, V(H) ≪ H N log N + H² log⁴N for 1 ≤ H ≤ N.

Proof. The integrand vanishes unless −H < x < 2N. For x ≥ 0, Stieltjes integration gives
Σ_{x<n≤x+H} z(n)v(n) = v(x)(E(x+H) − E(x)) + (v(x+H) − v(x))E(x+H) − ∫_x^{x+H} E v'. By (L4) the last two
terms are O((H/N)√N log²N); their squares integrate to O(H² log⁴N). For x ∈ (−H, 2H] use Lemma 2:
the contribution is ≪ ∫_0^{3H} E² ≪ H². For x ∈ [2H, 2N] cover by dyadic [X, 2X] with X ≥ 2H; there
E(x+H) − E(x) = ψ(x+H) − ψ(x) − H + O(1), so Lemma 3 gives ∫_X^{2X} ≤ 2BHX log 2X + 2X. Summing over
X ≤ 2N gives ≪ H N log N. ∎

**Lemma 5.** Under RH and NA, |Λ_h(N)| ≪ N log N + h log⁴N for 1 ≤ h ≤ N/2.

Proof. Every pair in R_z(k), k ≤ N, has a, b < N, so v(a) = v(b) = 1 and Λ_h(N) = ∫_0^1 F(α)² Ĝ(α) dα
with Ĝ(α) = Σ_k g_h(k)e(−kα), |Ĝ(α)| = (1/2h)|Σ_{s<h} e(sα)|² ≤ (1/2h) min(h², (2‖α‖)^{−2}).
On ‖α‖ ≤ 1/h (weight ≤ h/2) apply (L3) with H = h/2 (for h = 1 use ∫_0^1|F|² = Σ|z v|² ≪ N log N):
contribution ≤ (h/2) c_G (h/2)^{−2} V(h/2) ≪ N log N + h log⁴N. On the shell 2^k/h < ‖α‖ ≤ 2^{k+1}/h
the weight is ≤ h/(8·4^k); if H_k = h/2^{k+2} ≥ 1, (L3) gives ∫ ≤ c_G H_k^{−2} V(H_k), and the
contribution is ≪ 2^{−k} N log N + 4^{−k} h log⁴N; if H_k < 1 use ∫_0^1 |F|² ≪ N log N and
Σ_{4^k > h²/16} h/(8·4^k) ≤ 3/h. Summing over k gives the claim. ∎

## 7. Proof of the Theorem

Let N ≥ N₀ and choose K with 2^K ≤ N/log²N < 2^{K+1}, H = 2^K. By Lemma 4 and Lemma 2,

    |a_H(N)| ≤ (|C(N)| + |C(N−H)|)/H ≤ 2A N²/H ≤ 4A N log²N,

and by Lemma 5 (each h = 2^i ≤ H/2 ≤ N/2)

    Σ_{i<K} |Λ_{2^i}(N)| ≪ K N log N + 2^K log⁴N ≪ N log²N.

So |S(N)| ≪ N log²N for N ≥ N₀; for 2 ≤ N < N₀ the finitely many values are absorbed into C. ∎

Link to Fujii's formula: S(N) = Σ_{n≤N} ψ₂(n) − 2ψ₁(N) + N(N−1)/2 with ψ₁(N) = Σ_{a<N} Λ(a)(N−a), and the
explicit formula for ψ₁ (absolutely convergent) gives S(N) = [Σ_{n≤N} ψ₂(n) − N²/2 + 2Σ_ρ N^{ρ+1}/(ρ(ρ+1))]
+ O(N). So the Theorem is equivalent to Fujii's formula with error O(N log²N).

## 8. NA in numbers (na_check.py)

F/(T log x) for the 10142 real zeros below 10^4 (in brackets F/((T/2π) log T), Montgomery's normalization).
Correction 2026-12-09: at finite T the natural normalizer is N(T) ≈ (T/2π) log(T/2πe), about 31 % smaller
than (T/2π) log T at T = 10^4; with it the real zeros give F ≈ 1.00–1.03 for α ∈ [1, 3]
(goldbach-084/03_numerics.md), i.e. exactly the pair correlation prediction, not "below 1".

| x | T = 1000 | T = 3000 | T = 10^4 |
|---|---|---|---|
| 10^4 | 0.066 [0.55] | 0.091 [0.66] | 0.114 [0.71] |
| 10^6 | 0.047 [0.59] | 0.062 [0.67] | 0.075 [0.71] |
| 5·10^7 | 0.038 [0.61] | 0.048 [0.66] | 0.058 [0.70] |
| 10^10 | 0.029 [0.60] | 0.037 [0.66] | 0.044 [0.69] |

Fake worlds of Round 7 at x = N/2 with all their zeros (T = T_max):

| world | T | fake F/(T log x) | real zeros, same x, T |
|---|---|---|---|
| N = 10^7 | 1428 | 0.216 [2.88] | 0.042 [0.56] |
| N = 10^8 | 3712 | 0.273 [3.70] | 0.049 [0.67] |

The fake value grows with N (about like log T, as alignment predicts), the real one does not. At
x = 0.97 N/2 and 1.03 N/2 the fake values stay at 0.20–0.26, as the log-Lipschitz property says.

## 9. A smaller range is enough (sharpening of the hypothesis)

**NA'.** There are C₀, x₀ with 𝓕(x, T) ≤ C₀ T log x for x ≥ x₀ and e^{(log x)^{2/3}} ≤ T ≤ x².

In terms of α = log x / log T this asks for α ≤ (log x)^{1/3}, against α ≤ (log x)^{1/2} in NA and in
Goldston–Suriajaya's (29) (T ≤ x ≤ T^{log T}). The values T ∈ [e^{√log x}, e^{(log x)^{2/3}}) are no
longer needed, and they are not covered by the trivial bound.

**Theorem'.** RH and NA' imply |S(N)| ≤ C N log²N for all N ≥ 2.

Extra input (L5), Saffari–Vaughan under RH: ∫_X^{2X} (ψ(y+H) − ψ(y) − H)² dy ≪ H X log²(2X/H) for
1 ≤ H ≤ X. With it, the proof of Lemma 5 gives the RH bound |Λ_h(N)| ≪ N log²(2N/h) + h log⁴N for every
layer (edge_layers.md, Proposition 2).

Proof. Put J₀ = (log 2N)^{2/3} + log log N + c₁ with c₁ large. Write S(N) = a_H(N) + Σ_{i<K} Λ_{2^i}(N)
as in Section 7.

- Layers with log(2N/h) ≤ J₀. Here h ≤ H/2 ≤ N/(2 log²N), so 2 log log N + log 4 ≤ log(2N/h) ≤ J₀, and there are at
  most J₀/log 2 + 1 of them. The RH bound (constant from (L5) and Lemma 5's shell sum Σ_k 2^{−k}(j + (k+2) log 2)² ≤
  C(j² + 1), uniform in h) gives Σ [N log²(2N/h) + h log⁴N] ≤ N Σ_{m ≤ J₀/log 2 + 1} (m log 2)² + H log⁴N ≪ N J₀³ + N log²N
  ≪ N log²N. (The h log⁴N term was missing here before 2026-12-14; its sum is < H log⁴N ≤ N log²N by the choice of H.)
- Layers with log(2N/h) > J₀: rerun Lemma 6 for H ≤ h. Cover [2H, 2N] by dyadic [X, 2X].
  If X/H ≥ e^{(log 2X)^{2/3}}, Lemma 3 applies with NA' (it uses NA only at x ∈ {X, 2X} and
  T ∈ [X/H, X²]), giving ≪ H X log 2X. Otherwise use (L5): ≪ H X log²(2X/H) ≤ H X (log 2X)^{4/3}, and
  such X satisfy X < H e^{(log 4N)^{2/3}}, so together they give ≪ H² e^{(log 4N)^{2/3}} (log N)^{4/3}
  ≤ H N log N, because log(N/H) ≥ log(N/h) > J₀ − log 2 ≥ (log 4N)^{2/3} + ⅓ log log N + O(1) once c₁
  is large. So V(H) ≪ H N log N + H² log⁴N as before, Lemma 5 gives |Λ_h| ≪ N log N + h log⁴N, and the
  at most log₂N such layers contribute ≪ N log²N.
- a_H(N) = O(N log²N) by Lemma 2.  ∎

Where NA' is used: only at x ∈ {X, 2X} and T ∈ [X/H, X). T ∈ [X, X²] is Montgomery's theorem under RH (GS (23)),
T > X² enters only through the truncation error of (L2), and T < X/H is not used. c₁ ≥ log 2 + 1 suffices; the
log log N in J₀ leaves ⅔ log log N to spare. (Checked step by step 2026-12-14; r_prime.md item 44.)

Why the exponent 1/3 is the limit of this argument: layers where only RH is used cost N j² each,
j = log(2N/h), so they must stop at j ≈ (log N)^{2/3}; the variance at those scales is governed by α =
log N / j ≈ (log N)^{1/3}. Pair correlation in any fixed range α ≤ A (Montgomery's conjecture in the form
(24) of Goldston–Suriajaya) only improves the constant: the RH layers then cost ≍ N log³N / A³.

## 10. What this does and does not do

Done: a precise statement about the zeros alone (NA, and the weaker NA') that, with RH, implies the task;
a complete proof from standard lemmas; NA holds with a lot of room for the real zeros in the computed
range and fails in the barrier worlds. The implication from NA was already known (Goldston–Suriajaya 2023,
Theorem 5(B), Corollary 1); the proof here is a different route. Relation to their general Theorem 8 (checked
against arXiv 2110.14250v2, 2026-12-09 and again 2026-12-14): under RH, if log x ≤ ℒ(x) ≤ log²x and
𝓕(x, T) ≪ T ℒ(x) uniformly for e^{√ℒ(x)} ≤ T ≤ x, then J(x, h) ≪ h x ℒ(x) for 1 ≤ h ≤ 2x e^{−√ℒ(x)} and
E(N) ≪ N ℒ(N) log N. For h > 2x e^{−√ℒ} they use Saffari–Vaughan (17) layer by layer (their Lemma 1, (63) ⟹ (66)):
there log²(2x/h) ≤ ℒ(x), so each of the ≍ log N layers costs ≪ N ℒ(N). Theorem 5(B) is ℒ = log x. Theorem' is a
range improvement of Theorems 5(B) and 8 at ℒ = log x. It does not ask each top layer to cost ≪ N log N; it sums
the Saffari–Vaughan costs of the top J₀ ≍ (log N)^{2/3} layers, Σ_{j≤J₀} N j² ≪ N J₀³ ≪ N log²N, which moves the
lower end from e^{(log x)^{1/2}} to e^{(log x)^{2/3}} (α ≤ (log x)^{1/2} to α ≤ (log x)^{1/3}). No choice of ℒ in
Theorem 8 does this: the lower end e^{√ℒ} is tied to the size ℒ, and NA' fed into Theorem 8 (ℒ = (log x)^{4/3})
gives only E(N) ≪ N (log N)^{7/3}. The proof never uses GS (30) for √log x ≤ log(x/h) ≤ (log x)^{2/3}; whether
NA' implies (30) is not known.
Status of the hypotheses. RH + (29) ⟹ NA': on e^{(log x)^{2/3}} ≤ T ≤ x it is part of (29), on x ≤ T ≤ x² it is
Montgomery's theorem. The converse is not known. As statements about ζ both are open; a strict non-implication
would need a world that satisfies NA' and violates (29) (for example an aligned band at heights [x^{1/(2A)}, x^{1/A}]
with (log x)^{1/3} ≪ A ≪ (log x)^{1/2}), and none has been constructed. The barrier and alt worlds violate both.
Montgomery's conjecture in the form (24) (fixed A) implies neither NA' nor (29), since both need α-ranges unbounded
in x; through this argument (24) gives only |S(N)| ≪ N log²N + N log³N/A³.
Literature: Languasco–Perelli–Zaccagnini (J. Math. Anal. Appl. 394 (2012); Math. Res. Lett. 23 (2016), arXiv
1308.3934; Trans. AMS 369 (2017), arXiv 1311.0597) relate pair correlation to primes in short intervals. The 2016
and 2017 texts contain no Goldbach-average result (full-text search). Their short-interval statements use
polynomial ranges, while the ψ(x) bound of LPZ16 Theorem 3 has a free lower end U(x) ∈ [10, x^{1/2} log²x] of the
T-range (the range-for-log trade of GS arXiv 2205.06503, which GS say was already in LPZ16). LPZ12 was seen only
through its title and the descriptions in LPZ16 and GS. As far as checked; not exhaustive.
Theorem 8 with ℒ = (log x)^{2−ε} is also exactly the "weak version" reduction of Round 42 at the level of 𝓕 (rs_maier.md §1).

Not done: NA' itself. It is uniform pair correlation at α ∈ [1, (log x)^{1/3}] and it is open.

## 11. NA outside the Bragg heights (Round 72)

Pasted note (同意先改写引理 3). The energy bound of the RS chain (rs_maier.md, step2_lemma.md) cannot hold near the
Bragg resonances of defect cosets (rs_maier.md §27–§29). This section proves the Theorem from a hypothesis that asks
for NA_loc only away from them, and counts what the conceded windows cost. [Proved, from (L1)–(L4), Montgomery's
theorem and rs_local_global.md §2; open: NA_B itself, and whether the band holds every resonance the energy bound
cannot carry (tail defects, rs_maier.md §30).]

11.1 Kernel. Fix δ = 0.3 and a smooth k ≥ 0 with k ≥ 1 on [0, log 2] and supp k ⊂ [−δ, log 2 + δ];
k̂(u) = ∫ k(τ) e^{iτu} dτ. For 0 ≤ T₁ < T₂ put

    𝓕_k(x; T₁, T₂) = ∫ k(τ) |Σ_{T₁<γ≤T₂} (x e^τ)^{iγ}|² dτ = Σ_{T₁<γ,γ'≤T₂} x^{i(γ−γ')} k̂(γ−γ'),   𝓕_k(x, T) = 𝓕_k(x; 0, T).

(k1) Lemma 1 holds for 𝓕_k with the constant 1 in place of 4 (k ≥ 1 on [0, log 2]). (k2) 𝓕_k ≥ 0 for any
coefficients, so the Cauchy–Schwarz splittings work as for 𝓕. (k3) |k̂(u)| ≤ C_k (1 + u²)^{−1}. (k4) k(τ) ≤
‖k‖_∞ e^{2(log 2 + δ)} e^{−2|τ|}, so 𝓕_k ≤ C 𝓕, and Montgomery's theorem gives 𝓕_k(x, T) ≪ T log x for x ≤ T ≤ x².

11.2 The Bragg set. For m ≥ 2 and a height t, with θ'(t) = ½ log(t/2π),

    I_m(t) = [2m(θ'(t) − log 16) − log 2 − δ,  2mθ'(t) + m/2 + δ].

This is the note's band [2m(θ' − log 16), 2mθ' + m/2], enlarged so that L ∉ I_m(t) keeps all of L + supp k outside
the band. It holds every measured m-th harmonic with room: D − 2 (a₁ flipped) has its excess on L − 2mθ' ∈
[−2.3, +0.4] for m = 2 and from below −2.0 (the edge of the measured grid; at K = 399 the excess is still
+0.036 ± 0.006 there) to +0.1 for m = 3, a₂ flipped on [−2.7, −1.0] for m = 2 (K = 69 … 399, harm_*.npz),
and defects at n ≤ 16 sit at 2m(θ' − c log n) with c ≈ 0.65–0.7 < 1.
Solving log x ∈ I_m(t) for t gives t ∈ [c_m⁻ x^{1/m}, c_m⁺ x^{1/m}] with c_m⁻ = 2π e^{−1/2−δ/m} and
c_m⁺ = 512π e^{(log 2 + δ)/m}. The ratio c_m⁺/c_m⁻ = 256 e^{1/2 + (log 2 + 2δ)/m} is 806 at m = 2 and falls to 422:
for each m the conceded heights form one interval of at most 9.7 dyadic lengths, wherever x is. A window j
(rs_local_global.md §1) is conceded at x if log x ∈ I_m(t) for some m ≥ 2 and some t in it; all such windows lie in
B_m(x) = [c_m⁻ x^{1/m} − 2l, c_m⁺ x^{1/m} + 2l] (l the window length there).
m = 1 is not needed: NA_loc enters only through windows below T < x (for T ≥ x Montgomery's theorem is used), and
there L − 2θ'(t_j) > log 2π ≈ 1.84, above the end 2θ' + 1/2 + δ = 2θ' + 0.8 of the m = 1 band.

11.3 Overlapping bands. For given x, B_m(x) and B_{m+1}(x) overlap when log x ≤ m(m+1) log(c⁺_{m+1}/c⁻_m), and
log(c⁺_{m+1}/c⁻_m) ∈ [6.0, 6.6]. So with m₀(x) = ⌈√(log x/6)⌉ the bands m ≥ m₀ overlap and cover every height in
[4, t_c(x)], t_c(x) = c⁺_{m₀} x^{1/m₀} = e^{(1+o(1))√(6 log x)}. This is not a matter of finitely many K: for every x,
all windows below t_c(x) are conceded. It is harmless for another reason: below t_c the trivial bound is already of
NA size, log² t ≤ (log t_c)² ≤ 10 log x for log x ≥ 100 (the ratio is about 6(1 + 1.3/m₀)², at most 9.4 there, and
tends to 6; the remark of §0 that NA is trivial for T ≤ e^{√log x}, with a different constant).
Consequence for the numerics. At a height t the probes that are not conceded are L − 2θ' ∈ [log 2π,
2θ' − 4 log 16 − log 2 − δ] and the gaps between consecutive bands. The first set is empty for θ' < 6.96 (K < 1050);
the gap between bands 2 and 3 opens at θ' ≈ 9.5 (K ≈ 1.3·10⁴). With this band the chain uses the energy bound nowhere
below K ≈ 1050, and every probe computed so far (K ≤ 399) lies inside the conceded set.

**Hypothesis NA_B.** There are C₁, L₀ such that for every x ≥ e^{L₀} and every window j with t_j + l_j < x that is
not conceded at x,

    ∫ k(τ) |Σ_γ φ_j(γ) (x e^τ)^{iγ}|² dτ ≤ C₁ n_j.

11.4 Lemma 7 (local to global with conceded windows). Assume RH and NA_B. There is C₂ with, for x ≥ e^{L₀} and
0 ≤ T₁ < T₂ ≤ x (no zeros lie below 14),

    𝓕_k(x; T₁, T₂) ≤ C₂ [ N(T₂) − N(T₁) + √T₂ log³T₂ + Σ_{2≤m<m₀(x)} ν_m (log x/m)² + 1[T₁ < t_c(x) + l] min(T₂, t_c(x) + l) log x ],

where ν_m = |(T₁, T₂] ∩ B_m(x)|.
Proof. As rs_local_global.md §2 with w replaced by k̂ ((k2) for the splitting, (k3) for the error term and the
trivial bound), restricted to the windows meeting (T₁, T₂]: a window inside and not conceded gives C₁ n_j; a window
inside and conceded gives the trivial bound Σ_{γ,γ'} |k̂(γ−γ')| ≤ A n_j log t_j; the at most four windows cut at T₁
or T₂ give ≪ √T₂ log²T₂; the error term is ≪ √T₂ log³T₂. Conceded windows of a band m < m₀ have heights in B_m(x),
so log t_j ≤ log x/m + 8 ≤ 2 log x/m (since m < m₀ and x is large). By the Riemann–von Mangoldt formula
N(T + h) − N(T) = (h/2π) log(T/2π) + O(log T) (sharper than (L1)) they hold ≤ (ν_m/2π) · 2 log x/m + O(log x) zeros,
each in at most two windows; the O(log x) is absorbed because a conceded window inside (T₁, T₂] ∩ B_m forces
ν_m ≥ l_j ≥ 1. A window conceded for some m ≥ m₀ starts below t_c(x), so these meet (T₁, T₂] only if T₁ < t_c + l, and
the trivial bound gives ≤ A min(T₂, t_c + l) log²(t_c + l) ≤ 10A min(T₂, t_c + l) log x (11.3). ∎

11.5 Lemma 3'. Assume RH and NA_B. There is B with, for X ≥ 2, 1 ≤ H ≤ X and T₀ = X/H,

    ∫_X^{2X} (ψ(y+H) − ψ(y) − H)² dy ≤ B H X log 2X + B H X Σ_{2≤m<m₀(2X)} (log 2X/m)² β_m(T₀),
    β_m(T₀) = min{1, (T₀/T_m⁻)^{1/2}, T_m⁺/T₀},   T_m⁻ = c_m⁻ X^{1/m}/4,   T_m⁺ = 2c_m⁺ (2X)^{1/m}.

Proof. The proof of Lemma 3, changed at the two places where NA was used (x = Y ∈ {X, 2X}).
- Low zeros. ∫|M_low|² ≤ 4H² Σ_Y 𝓕_k(Y, T₀) by (k1). If T₀ ≥ Y use (k4). Otherwise Lemma 7 on (0, T₀] (zeros below
  2 are a constant): the first two terms and the t_c term give ≪ T₀ log Y as before, and band m adds
  ν_m ≤ min(T₀, T_m⁺) 1[T₀ ≥ T_m⁻]. As H² T₀ = HX, this is ≪ HX (log 2X/m)² min{1, T_m⁺/T₀} 1[T₀ ≥ T_m⁻].
- High zeros. For a block with T_j < Y the block bound becomes ∫_Y^{2Y} |N_u(t)|² du/u ≤ 𝓕_k(Y; T_j, t) ((k1) for the
  zeros of the block), and Lemma 7 gives ≤ C₂[O(T_j log Y) + Σ_m ν_m(Y; T_j, 2T_j)(log Y/m)²] with
  ν_m(Y; T_j, 2T_j) ≤ T_j · 1[(T_j, 2T_j] meets B_m(Y)] (the √T log³T term is ≤ 10.7 T, so it is of NA size too).
  For T_j ≥ Y use 𝓕_k(Y; T_j, t) ≤ 2𝓕_k(Y, t) + 2𝓕_k(Y, T_j) with (k4) and Montgomery's theorem alone. For the block
  that contains Y split at Y: 𝓕_k(Y; T_j, t) ≤ 2𝓕_k(Y; T_j, Y) + 2𝓕_k(Y; Y, t); Lemma 7 bounds the first part (its
  band terms are those of the blocks below Y, counted below), and the second is ≤ 2𝓕_k(Y, t) + 2𝓕_k(Y, Y) by (k2),
  ≪ T_j log Y by (k4) and Montgomery's theorem. The window cut at Y costs ≪ √Y log²Y, which with the block weight
  2^{j/2} T_j^{−2} X² (T_j ≈ Y) is ≪ X^{1/2} H^{1/2} log²X, negligible. The NA-size terms give the old bound. The
  band terms enter with the weights of Lemma 3, 2^{j/2} T_j^{−2} per block, times ν_m ≤ T_j:
  X² Σ_j 2^{j/2}/T_j over the blocks that meet B_m(Y), which is (X²/T₀) Σ_j 2^{−j/2} over j with 2^{j+1}T₀ ≥ 4T_m⁻
  and 2^j T₀ ≤ T_m⁺, so ≤ 3.42 HX min{1, (T₀/T_m⁻)^{1/2}} 1[T₀ ≤ T_m⁺].
Adding the two band contributions gives ≪ HX (log 2X/m)² β_m(T₀) per band (the implied constant contains C₂ and the
factors of Lemma 3). ∎

11.6 Lemmas 6' and 5'. With Lemma 3' in place of Lemma 3, the proofs of §6 give under RH and NA_B (X = 2^i,
2H ≤ X ≤ 2N, m < m₀(2X); β_m depends on X through T_m^±):

    V(H) ≪ H N log N + H² log⁴N + H Σ_X X Σ_m (log 2X/m)² β_m(X/H),
    |Λ_h(N)| ≪ N log N + h log⁴N + E_h,   E_h = Σ_{k≥−1, H_k≥1} 2^{−k} Σ_X X Σ_m (log 2X/m)² β_m(2^{k+2}X/h),

with H_k = h/2^{k+2}: shell k (k = −1 is the central part ‖α‖ ≤ 1/h, H = h/2) has weight ≤ h/(8·4^k) and costs
c_G H_k^{−2} V(H_k) = (2c_G/h) V(H_k), and the band part of V(H_k) is H_k Σ_X X(…).

11.7 **Theorem B.** RH and NA_B imply |S(N)| ≤ C N log²N for all N ≥ 2.
Proof. As in §7 it suffices that Σ_{i<K} E_{2^i} ≪ N log²N. Exchanging the sums,

    Σ_i E_{2^i} ≤ Σ_m Σ_X X (log 2X/m)² Σ_{k≥−1} 2^{−k} Σ_i β_m(2^{k+2−i} X).

For fixed m, X, k the inner sum runs over dyadic values T₀ = 2^{k+2−i}X, each once, and β_m is a tent in log T₀:
≤ 1 on the dyadic T₀ ∈ [T_m⁻, T_m⁺] (at most log₂(8 (c_m⁺/c_m⁻) 2^{1/m}) + 1 ≤ 14.2 of them), (T₀/T_m⁻)^{1/2} below
(sum ≤ 3.42) and T_m⁺/T₀ above (sum < 2: the first dyadic point may sit just above T_m⁺). So Σ_i β_m < 20 for every
m, X, N; computed directly, the supremum over the position of the dyadic grid is 17.6 at m = 2 and 16.3 at m = 20
(review, Round 72). With Σ_{k≥−1} 2^{−k} = 4 and Σ_{X≤2N} X ≤ 4N,

    Σ_i E_{2^i} ≤ 17.6 · 4 · 4N (log 4N)² Σ_{m≥2} m^{−2} ≤ 182 N log²(4N)

(E_h as defined in 11.6, i.e. with c_G and the constants of Lemma 3' left in the ≪). The concession costs
O(N log²N) with a constant independent of N, K and m: no log log N (as the note said). In one line: for every m the band is a fixed factor ≤ 806 in height, i.e. a bounded number of layers, and a
layer at the m-th Bragg height costs (log N/m)² under the RH bound. ∎

11.8 What NA_B asks of the energy bound. Through U* (rs_local_global.md §1) NA_B needs the RS-model energy bound at
L' = L + τ for non-conceded probes L and τ ∈ supp k, that is at L' − 2θ' ∈ [log 2π − δ, ∞) outside
∪_{m≥2} [2(m−1)θ' − 2m log 16, 2(m−1)θ' + m/2]. The first piece is [1.54, 2θ' − 11.09]; a probe uses it only from
θ' = 6.96 on. The probes worth measuring for the chain are therefore at K ≳ 1500 (θ' ≈ 7.3, offsets 1.54 … 3.5), and
for the gaps between harmonics at K ≳ 1.3·10⁴. (The step U* ⟹ NA_loc compares ∫ k abs(W)² with sums over frequency
cells of the band-limited window sum; that comparison has tails beyond L + supp k decaying on the scale 1/l_j, and
since the window energy has a polynomial trivial bound these tails are negligible. This needs one more line in
rs_local_global.md §1 when that step is written out.)
Review (Round 72, an independent subagent given only the text): no error that breaks Lemma 7, Lemma 3', Theorem B or
the band arithmetic; corrected after it: the sum above T_m⁺ (< 2, not ≤ 1; Σβ < 20, directly 17.6), the m = 3 range
in 11.2 (grid edge), the constant in 11.3 (10 for log x ≥ 100), Lemma 7's range T₁ ≥ 0, its use of Riemann–von
Mangoldt and its t_c + l, the split at Y in Lemma 3', the unexplained constant 9 there, and the tails in 11.8.
