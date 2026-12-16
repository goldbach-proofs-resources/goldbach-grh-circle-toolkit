> **镜野诗缇SiTsk.、小王123 · 研究手稿 v1**　[目录](../../attempts/2026-12-16-triangle-log-saving-v1.md) · [来源与 MIT 许可](../../attribution.d/2026-12-16-triangle-log-saving-v1.md)　文中结论及证明状态为原稿记录，未经本库认证。

# Needle theorem (Round 49): the torus form of the Riemann–Siegel class conjecture fails — a dichotomy

2026-12-10, user: 可以 (write the near-template half as a rigorous theorem). Result: everything below is
proved except one estimate, Lemma P_N (§5), which reduces to small values of ζ near its zeros and is open.
Labels as in LEDGER.md. Numerics: rs_needle_check.py (real ζ zeros from zeros_rs_10000.npy).

## 0. Setting

- t large; c = 2; l = c√t; K = ⌊√((t + l)/2π)⌋; window I = [t, t + l]; n₀ = l log(t/2π)/(2π).
- Needle: a_n = n^{iτ0}, τ0 = t − K/2. For τ ∈ I put w = τ − τ0 ∈ [K/2, K/2 + l]; then
  K/2 + l = (½ + 2√(2π) + o(1))K = 5.51K < 2πK/1.1 = 5.71K.
- f(τ) = Σ_{n≤K} a_n n^{−1/2−iτ}, f*(τ) = Σ_{n≤K} ā_n n^{−1/2+iτ}, F(τ) = e^{iθ(τ)} f(τ) + e^{−iθ(τ)} f*(τ);
  F is entire in a strip around ℝ and equals Z_a(τ) = 2 Re(e^{iθ} f) on ℝ.
- Hardy's function Z(w) = e^{iθ(w)} ζ(½ + iw); Θ(τ) = θ(τ) − θ(τ − τ0).
- Zero sets: A = zeros of F with real part in I; R = {τ_k ∈ I : Θ(τ_k) ∈ π/2 + πℤ} (regular points);
  Q = {γ + τ0 ∈ I : ζ(½ + iγ) = 0}.
- For a finite set X: W_X(M) = Σ_{ρ∈X} e^{iMρ}, energy E_X(L) = ∫ e^{−2|s|} |W_X(L + s)|² ds
  (= Σ_{ρ,ρ'} e^{iL(ρ−ρ')} 4/(4 + (ρ − ρ')²) for real sets). NA_loc asks E ≤ C·(number of zeros).

## 1. Collapse and factorisation [Lemma, proved]

Lemma 1. Uniformly for Re w ∈ [K/2, 5.6K] and abs(Im w) ≤ 1/log K,
f(τ) = ζ(½ + iw) + ε₁(w), f*(τ) = ζ(½ − iw) + ε₂(w), with abs(ε₁), abs(ε₂) ≤ C K^{−1/2}.

Proof. Titchmarsh, Theorem 4.11: ζ(s) = Σ_{n≤x} n^{−s} − x^{1−s}/(1 − s) + O(x^{−σ}) uniformly for
σ ≥ σ₀ > 0 and abs(Im s) < 2πx/C, C > 1. Take x = K, s = ½ + iw (resp. ½ − iw, using
Σ ā_n n^{−1/2+iτ} = Σ n^{−1/2+iw}), C = 1.1. Here σ = ½ ± O(1/log K), so x^{−σ} ≤ e K^{−1/2}, and
abs(K^{1−s}/(1 − s)) ≤ e K^{1/2}/abs(w) ≤ 6 K^{−1/2}. ∎

Lemma 2. F = P + E with P(τ) = 2 Z(w) cos Θ(τ) and abs(E(τ)) ≤ C K^{−1/2} for abs(Im τ) ≤ 1/log K.

Proof. e^{iθ(τ)} ζ(½ + iw) = e^{iθ(τ) − iθ(w)} Z(w) = e^{iΘ} Z(w). The functional equation gives
ζ(½ − iw) = e^{2iθ(w)} ζ(½ + iw), so e^{−iθ(τ)} ζ(½ − iw) = e^{−iΘ} Z(w). Both identities are analytic in w.
Hence F − P = e^{iθ(τ)} ε₁ + e^{−iθ(τ)} ε₂, and abs(e^{±iθ(τ)}) = e^{O(abs(Im τ) log t)} = O(1). ∎

## 2. Zeros of P [Lemma, proved]

Θ'(τ) = θ'(τ) − θ'(w) = ½ log(τ/w) + O(w^{−2}) ∈ [½ log K + 0.07, ½ log K + 1.27] (τ/w runs over
[1.14K, 12.6K]), Θ'' = −1/(2w) + O(1/t).
- cos Θ(τ) = 0 in the strip abs(Im τ) ≤ 1/log K only at real τ with Θ(τ) ∈ π/2 + πℤ: writing τ = x + iy,
  Im Θ = yΘ'(x) + O(y³/K) vanishes only at y = 0. These zeros are simple, with spacing
  π/Θ'(τ_k)(1 + O(1/K)).
- Z(w) = 0 only at the ordinates γ (RH, a theorem). So the zeros of P in the strip are exactly R ∪ Q, with
  multiplicity.

## 3. Energy of the regular points [Proposition, proved by stationary phase]

Proposition 1. Let j ≥ 1, let L ∈ [2jΘ'_min + 1, 2jΘ'_max − 1] (the j-th resonance strictly inside I), and let
τ* ∈ I with 2jΘ'(τ*) = L, w* = τ* − τ0. Then

    E_R(L) = (2 Θ'(τ*)² / π) · (w*/j) · κ · (1 + O(1/log K)),   κ = ∫_{v_lo − L}^{v_hi − L} e^{−2|s| − s/j} ds,

where v_lo, v_hi are the values of 2jΘ' at the two ends of I (κ = 4/(4 − j^{−2}) when the whole line is
inside, and κ ≥ 0.86 when L is at distance ≥ 1 from both ends). In particular, for j = 2 and w* ≈ 3K,
E_R(L) ≥ c₁ log K · n₀ with c₁ = 0.13 + o(1).

Proof. Poisson summation over the regular points (smoothed at the ends of I, which changes W_R by O(1)):
W_R(M) = Σ_m (−1)^m ∫ e^{iMτ − 2imΘ(τ)} (Θ'/π) dτ + O(1). For M = L + s, the term m = j has the stationary
point τ_s with 2jΘ'(τ_s) = M and phase second derivative −2jΘ''(τ_s) = (j/w_s)(1 + O(w/τ)). The second
derivative test with a smooth amplitude gives abs(term)² = 2Θ'(τ_s)² w_s/(πj) · (1 + O(w_s^{−1/2})).
The terms m ≠ j have no stationary point in I (abs(M − 2mΘ') ≥ Θ'/2), and the first derivative test bounds
them by O(1) each; the smoothing makes their sum O(log K). So
abs(W_R(L + s))² = 2Θ'(τ_s)² w_s/(πj) + O(√K log² K) when τ_s ∈ I, and O(log² K) otherwise.
Integrate against e^{−2|s|}: v = 2jΘ'(τ_s) = L + s runs over [v_lo, v_hi]; since d(2jΘ')/dw = −j/w, the
stationary point moves to w_s = w* e^{−s/j}, while Θ'(τ_s) = Θ'(τ*)(1 + O(s/log K)). This gives the factor
κ. The ratio to n₀ is
(log(t/w*)² w* κ)/(j l log(t/2π)) = (w* κ/(2j l)) log K (1 + O(1/log K)). ∎

Numerics (t = 10⁶): E_R/n₀ = 0.97, 1.14, 1.08, 0.96, 0.83, 0.70 at α = 1.04, 1.08, …, 1.24 against the formula
1.08, 1.19, 1.09, 0.95, 0.81, 0.68.

## 4. The dichotomy [Theorem, conditional on Lemma P_N]

Lemma P_N (open, §5). For a suitable τ0 ∈ [t − K/2, t − K/2 + π/Θ'] the error set A − R − Q satisfies
E_{A−R−Q}(L) ≤ ε_K E_R(L) with ε_K → 0, where W_{A−R−Q} = W_A − W_R − W_Q.

Theorem N. Assume Lemma P_N. For large t and L as in Proposition 1 with j = 2 and w* ≈ 3K, one of the following
holds:
(i) E_A(L) ≥ (c₁/4) log K · n₀ (the needle violates NA_loc by a factor ≍ log K);
(ii) E_Q(L) ≥ (c₁/4)(1 − o(1)) log K · n₀, and then some window [U, U + 2√U] with U ∈ [K/2, 6K] violates
     NA_loc for ζ itself by a factor ≥ (c₁/3) log K.
In case (i) the torus form of the Riemann–Siegel class conjecture (LEDGER 3.5) fails for the needle at height
t. In case (ii) NA_loc fails for ζ's own zeros, which that conjecture was designed to imply (and which the data
at 10³–10²⁸ contradict). Either way the torus conjecture cannot be used.

Proof. Minkowski in L²(e^{−2|s|} ds): √E_A ≥ √E_R − √E_Q − √(ε_K E_R). If (i) fails, √E_A < ½√E_R, so
√E_Q ≥ (½ − √ε_K)√E_R and E_Q ≥ (¼ − o(1)) E_R ≥ (c₁/4 − o(1)) log K n₀. Since
abs(Q) = (½ + O(1/log K)) n₀, this is (c₁/2 − o(1)) log K per zero of Q. Split [K/2, K/2 + l] into windows
of length 2√U; in E_Q = Σ_{γ,γ'} e^{iL(γ−γ')} w(γ − γ') the pairs in different windows contribute
≪ log³ K per boundary (density log K on each side, ∬ 4/(4 + (x + y)²) over the two sides grows like log² of the
distance), hence ≪ √K log³ K = o(n₀) in all, so one window carries energy ≥ (c₁/3) log K per zero. ∎

## 5. Status of Lemma P_N

- Strong collisions (a regular point within about K^{−1/4}/log K of a point of Q): there F may have a complex
  pair instead of two real zeros. Averaging over τ0 in an interval of length π/Θ' slides R past Q at rate about
  2 in w-coordinates, so by Fubini the expected number of strong collisions is ≪ n₀ K^{−1/4}. Removing them
  costs √E_S ≤ √(abs(S) log K) = o(√E_R). [Sketch-level, complete.]
- First-order shifts of the other zeros, δρ = −E(ρ)/P'(ρ): at regular points abs(L δρ_k) ≍ j abs(E)/abs(Z(w_k)),
  at points of Q abs(L δρ) ≍ L abs(E)/(2 abs(Z'(γ)) abs(cos Θ)). In absolute value they sum to
  ≍ n₀ K^{−1/2} ⟨1/abs(Z)⟩ ≈ √K log K ⟨1/abs(Z)⟩, the same order as √E_R. To win one needs either
  cancellation among the shifts (their signs alternate along R and change with the sign of Z) or control of
  small values of abs(Z) near the zeros of ζ, i.e. of Σ_γ 1/abs(ζ'(½ + iγ)) (Gonek's negative discrete moments)
  — open. The argument-principle (strip) version leads to the same problem: the mean of 1/abs(ζ) at distance
  ≍ 1/log K from the line, where the weight e^{iLτ} is still bounded. [Open.]
- Numerics (rs_needle_check.py): E_{A−R−Q}/n₀ = 0.29 (t = 10⁵) and 0.16 (10⁶); the real zeros lost to complex
  pairs are 10 % and 7 % of n₀ (ratio 0.7, against (399/126)^{−1/4} = 0.75 for the K^{−1/4} law); R and Q are
  uncorrelated (2 Re E_RQ/n₀ between −0.07 and 0.05); E_Q/n_Q = 0.94–1.05, i.e. ζ's zeros at heights 200–2200
  are at the random level, so the data put ζ in case (i). The error shrinks while E_R/n₀ grows like log K.

## 6. What this changes

- The torus conjecture is false numerically (Round 44) and false in theory modulo Lemma P_N. No more work on it.
- The needle theorem is a side result: the task needs the far-from-template half of R′ (ζ's windows have no
  large alignment), and Lemma P_N plays no role there. Lemma P_N touches small values of ζ near its zeros, a known
  hard problem, so finishing the needle theorem is not worth more effort now.
