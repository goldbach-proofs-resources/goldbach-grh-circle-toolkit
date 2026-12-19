> **镜野诗缇SiTsk.、小王123 · 研究手稿 v1**　[目录](../../attempts/2026-12-16-triangle-log-saving-v1.md) · [来源与 MIT 许可](../../attribution.d/2026-12-16-triangle-log-saving-v1.md)　文中结论及证明状态为原稿记录，未经本库认证。

# Round 17: the hard edge, layer by layer

Notation as in the task: z(n) = Λ(n) − 1, S(N) = Σ_{a,b≥1, a+b≤N} z(a)z(b).
E(x) := Σ_{n≤x} z(n) = ψ(x) − ⌊x⌋, so E(0) = 0 and E(b) = Δ(b) := ψ(b) − b at integers b.
R_z(m) := Σ_{a+b=m} z(a)z(b) (centered Goldbach count), so S(N) = Σ_{m≤N} R_z(m).

## 1. Exact identities

Define the additive autocorrelation of the prime error

    C(n) := Σ_{b=0}^{n} E(b) E(n−b)        (C(0) = C(1) = 0).

(I1) S(N) = C(N) − C(N−1) for N ≥ 1.

Proof. S(N) = Σ_{b=1}^{N−1} z(b) E(N−b) = Σ_b E(b)E(N−b) − Σ_b E(b−1)E(N−b). The first sum is C(N)
(end terms vanish since E(0) = 0); in the second put c = b−1 to get Σ_{c=0}^{N−1} E(c)E(N−1−c) = C(N−1). ∎

(I2) For 1 ≤ h ≤ N: Σ_{N−h<m≤N} S(m) = C(N) − C(N−h).

(I3) For w ∈ C²[0,∞) with support in [0,1], put S_w(N) := Σ_{a,b≥1} z(a)z(b) w((a+b)/N). Then

    S_w(N) = Σ_{m≥0} C(m) [w(m/N) − 2w((m+1)/N) + w((m+2)/N)].

Proof. S_w = Σ_m R_z(m) w(m/N) with R_z(m) = S(m) − S(m−1); sum by parts, then use (I1) and sum by
parts again (S(0) = C(0) = 0, w(m/N) = 0 for m ≥ N). ∎

So S is the discrete derivative of C, a soft edge is a second difference of C against a smooth
weight, and a window average of S is a first difference of C over a long step.

## 2. RH input: Cramér's mean square

Lemma 1 (Cramér 1922). Under RH there is an absolute constant A with Σ_{1≤b≤n} Δ(b)² ≤ A n² for all n ≥ 1.

Proof. Let X ≥ 2, x ∈ [X, 2X], T = X². The truncated explicit formula (Montgomery–Vaughan, Multiplicative
Number Theory I, Thm 12.5) gives Δ(x) = −Σ_{|γ|≤T} x^ρ/ρ + O(log X) for all such x. With x = e^u,

    ∫_X^{2X} |Σ_{|γ|≤T} x^ρ/ρ|² dx ≤ 4X² ∫_{log X}^{log 2X} |Σ_{|γ|≤T} e^{iγu}/ρ|² du
                                   ≤ 4X² Σ_{γ,γ'} min(log 2, 2/|γ−γ'|) / (|ρ||ρ'|).

The double sum is finite: for fixed γ, Σ_{γ'} min(1, 1/|γ−γ'|)/|ρ'| ≪ log²(|γ|+2)/(|γ|+1), and
Σ_γ log²|γ|/|γ|² < ∞. Hence ∫_X^{2X} Δ² ≪ X², and dyadic summation gives ∫_1^{n+1} Δ(t)² dt ≪ n².
On [b, b+1) one has Δ(t) = Δ(b) − (t − b), so ∫_b^{b+1} Δ² = Δ(b)² − Δ(b) + 1/3, and
Σ_{b≤n} Δ(b) ≪ n^{3/2} under RH. So Σ_{b≤n} Δ(b)² = ∫_1^{n+1} Δ² + O(n^{3/2}) ≪ n². ∎

Corollary. Under RH, |C(n)| ≤ A n² for all n (Cauchy–Schwarz: |C(n)| ≤ Σ_{b≤n} E(b)² = Σ_{b≤n} Δ(b)²).

## 3. Soft edge and window averages (rigorous)

Proposition 1. Assume RH. With A from Lemma 1:
(a) for 1 ≤ h ≤ N, |(1/h) Σ_{N−h<m≤N} S(m)| ≤ 2A N²/h;
(b) for w ∈ C²[0,∞) with support in [0,1], |S_w(N)| ≤ A N ∫_0^1 |w''(u)| du.

Proof. (a) is (I2) plus the Corollary. For (b), by Taylor,
w(m/N) − 2w((m+1)/N) + w((m+2)/N) = N^{-2} ∫ w''((m+v)/N) β(v) dv with β the triangle density of
s+t (s, t uniform on [0,1]). Since Σ_m β(x − m) = 1 for every x, Σ_m |second difference| ≤
N^{-2} ∫_0^∞ |w''(x/N)| dx = N^{-1} ∫_0^1 |w''|. Only m < N contribute, where |C(m)| ≤ A N². ∎

So a soft edge of relative width η costs O(N/η): with a fixed soft edge the triangle sum is O(N),
with no logarithm at all. Averaging S over a window of length N/log²N already gives O(N log² N).
The whole difficulty of the task is the step from window length N/log²N down to window length 1.

## 4. The hard edge as a sum of layers

Let a_h(N) := (C(N) − C(N−h))/h, the average of S over (N−h, N]; a_1(N) = S(N). For H = 2^K ≤ N,

    S(N) = a_H(N) + Σ_{i=0}^{K−1} Λ_{2^i}(N),     Λ_h(N) := a_h(N) − a_{2h}(N) = (C(N) − 2C(N−h) + C(N−2h)) / (2h).

In Goldbach terms (count, for each k, the m ∈ (N−h, N] with m−h < k ≤ m):

    Λ_h(N) = (1/2) Σ_k R_z(k) · t_h(N−k)/h,   t_h(t) = min(t+1, 2h−1−t)_+,

a triangle-weighted sum of centered Goldbach counts over k ∈ (N−2h+1, N], peak weight 1 at k = N−h+1.
Layer h answers: how differently does S behave on (N−h, N] than on (N−2h, N−h]?

Under RH, a_H(N) = O(N²/H) by Proposition 1(a). Taking H ≈ N/log²N:

    S(N) = O(N log² N) + Σ_{h = 2^i < N/log²N} Λ_h(N).

The task is equivalent to: the layer sum is O(N log² N) for every N.

## 5. Size of one layer (circle method)

Let v be smooth, v = 1 on [0, N], v = 0 on [2N, ∞), F(α) := Σ_n z(n)v(n)e(nα). Since every pair in
Λ_h(N) has a + b ≤ N, Λ_h(N) = ∫_0^1 F(α)² ĝ_h(α) dα with |ĝ_h(α)| = (1/2h)|Σ_{s<h} e(sα)|² ≤
(1/2h) min(h², 1/(4‖α‖²)) (the triangle t_h is a box convolved with itself, so ĝ_h is a Fejér kernel).
Gallagher's lemma: ∫_{‖α‖≤1/(2H)} |F|² ≪ H^{-2} V(H) + log⁴N, V(H) := ∫_0^{2N} |Σ_{x<n≤x+H} z(n)v(n)|² dx
(the smooth cutoff makes the boundary terms O(H² log⁴N)). Split α into ‖α‖ ≤ 1/h (weight ≤ h/2) and
shells 2^k/h < ‖α‖ ≤ 2^{k+1}/h (weight ≤ h/(8·4^k)), and apply Gallagher with H_k = h/2^{k+2}:
if V(H) ≤ H N Φ(N/H) with Φ increasing, then

    |Λ_h(N)| ≪ N Σ_{k≥0} 2^{-k} Φ(2^{k+2}N/h) + h log⁴N.

Proposition 2 (RH, per layer). Saffari–Vaughan under RH: V(H) ≪ H N log²(2N/H). Hence
|Λ_h(N)| ≪ N log²(2N/h) + h log⁴N for h ≤ N/log²N (the second term matters only near h = N/log²N;
it was missing here before 2026-12-14). Summing over dyadic h and adding a_H (Proposition 1):
S(N) ≪ N log² N + N Σ_{j ≤ log N} j² ≪ N log³ N. This is the Goldston–Yang / Languasco–Zaccagnini bound,
now visible as "about log N layers, the layer at h costs N log²(N/h)".

Proposition 3 (one log per layer suffices). Assume RH and

    (V)  ∫_X^{2X} (ψ(x+H) − ψ(x) − H)² dx ≤ B · H X log X   for all X ≥ 2, 1 ≤ H ≤ X.

Then |Λ_h(N)| ≪ N min(log N, log²(2N/h)) and S(N) ≪ N log² N for every N ≥ 2.
Proof. (V) gives V(H) ≪ H N log N. Layers with log(2N/h) ≤ √(log N) contribute ≪ N Σ_{j≤√log N} j²
= O(N log^{3/2} N); the other ≤ log N layers contribute ≪ N log N each; a_H = O(N log² N). ∎

Remarks.
1. The "for every N" part is not the obstacle: Parseval turns each layer into an average over all
   positions x, so (V), an averaged statement, controls every N at once.
2. (V) saves one logarithm over Saffari–Vaughan exactly in the range that matters
   (log(X/H) > √(log X)). By Goldston–Montgomery (1987) the variance is ~ H X log(X/H) under the pair
   correlation conjecture, which gives (V) for H ≤ X^{1−ε}; H = X^{1−1/α} corresponds to pair correlation
   at α, so the needed range H ≥ √X is α ≥ 2. (V) is the prime-side form of the F(x,T) ≪ T log x
   hypothesis of Goldston–Suriajaya. The fake worlds satisfy RH but, as a family with uniform constants,
   cannot satisfy (V) (otherwise Proposition 3 would bound their S).
3. Cancellation between layers alone is not enough: layers of the full RH size N j² with random signs
   still sum to ≍ N (Σ_j j⁴)^{1/2} ≍ N log^{5/2} N. A proof must make single layers smaller.

## 6. Measurements (layers.py)

Real primes, N ≤ 10^7 (E.npy): Lemma 1 constant max_{n≥10³} Σ_{b≤n} Δ(b)²/n² = 0.033 (0.020 at 10^7),
max |C(n)|/n² = 0.0081; max_{10³≤N≤10^7} |S(N)|/N = 2.98, |S(N)|/(N log²N) ≤ 0.034 (at N = 1122).
Layers over 20000 random N in [2.5·10^6, 10^7], divided by N (mean ≈ 0 in every layer):

| h | 1 | 4 | 16 | 64 | 256 | 1024 | 4096 | 16384 | a_H, H = 32768 |
|---|---|---|---|---|---|---|---|---|---|
| RMS | 0.57 | 0.21 | 0.11 | 0.051 | 0.035 | 0.046 | 0.067 | 0.085 | 0.197 |
| max | 1.95 | 1.17 | 0.69 | 0.28 | 0.18 | 0.20 | 0.25 | 0.31 | 0.68 |

Small h is the Goldbach parity / singular-series noise. For h ≥ 256 the RMS grows like h^{0.2}: the
layer at h sees zeros at height t ≈ N/h, and random-phase sums predict t^{-1/4}. Correlation between
layers: 0.3–0.4 for neighbours (they share data), |corr| ≤ 0.07 for layers two or more octaves apart.

Fake world (Round 7, N = 10^7, primes rounded up to integers: S/N = 8.377, unrounded 8.382), at the
tuned N, divided by N:

| h | ≤ 256 | 512 | 1024 | 2048 | 4096 | 8192 | 16384 | a_H |
|---|---|---|---|---|---|---|---|---|
| fake | ≤ 0.007 | 0.024 | 0.088 | 0.325 | 1.101 | 2.508 | 1.761 | 2.565 |
| real at N = 10^7 | | −0.060 | −0.028 | −0.026 | −0.110 | −0.068 | −0.029 | 0.211 |

All fake layers are positive and stack up; the largest are 15–30 times the real RMS. The resonance is
sharp in N: S/N = 2.94 at 0.999N, −0.13 at 0.97N.

## 7. Where route 1 ("edge layers") ends

Proved here: soft edge O(N/η) (Proposition 1), exact layer identity, per-layer RH bound (recovering
log³), and RH + (V) ⇒ the task (Proposition 3). Open: (V) itself, a one-log saving in Selberg's
variance of primes in short intervals for √X ≤ H ≤ X. That is pair correlation at α ≥ 2, i.e. the same
wall as route 1 of the paused route map, now stated with primes only.
