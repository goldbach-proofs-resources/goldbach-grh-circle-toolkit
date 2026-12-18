> **镜野诗缇SiTsk.、小王123 · 研究手稿 v1**　[目录](../../attempts/2026-12-16-triangle-log-saving-v1.md) · [来源与 MIT 许可](../../attribution.d/2026-12-16-triangle-log-saving-v1.md)　文中结论及证明状态为原稿记录，未经本库认证。

# Step 1: the within-piece inequality (Round 54)

2026-12-10, user: 可以，继续 (write step 1). Status labels as in LEDGER.md. Notation as in rs_maier.md §12–13:
window I = [t, t + l], K = ⌊√((t + l)/2π)⌋, θ' = θ'(t) = ½ log(t/2π) + O(t^{−2}), H_K = Σ_{n≤K} 1/n = θ' + γ_E + o(1),
L = 2αθ', coefficients a_n = e^{iφ_n}, F(τ) = e^{iθ(τ)} f(τ) + e^{−iθ(τ)} f*(τ) + g(τ), where
f = Σ_{n≤K} a_n n^{−1/2−iτ}, f* = Σ ā_n n^{−1/2+iτ}, and g (the Riemann–Siegel correction) does not depend on a.
Pieces: smooth real weights G_J (a partition of unity, G_J supported on J⁺ of length λ⁺ ≤ 2λ, abs(G_J') ≤ g₁,
abs(G_J'') ≤ g₂), λ = l/K ≈ 2√(2π) ≈ 5 as in rs_selfbound3. W̃_J = Σ_ρ G_J(Re ρ) e^{iLρ} w(L Im ρ) over the zeros ρ
of F. Hard pieces (indicator functions, the default of rs_selfbound3) are not differentiable when a zero crosses an
edge, and a close pair split by an edge loses the cancellation of §3; the lemmas use smooth G_J. The gradient splits as
Σ_n (∂_n PE)² = (within-piece part) + (cross-piece part), and the within-piece part is
Σ_n Σ_J (2 Re W̄_J ∂_n W̃_J)² ≤ 4 Σ_J abs(W̃_J)² V_J ≤ 4 PE · max_J V_J,   V_J := Σ_{n≤K} abs(∂W̃_J/∂φ_n)².
So step 1 is a bound V_J ≤ C α² m with m the number of zeros per piece.

## 1. A Hilbert inequality for the kernel of the coefficient sum [Lemma, proved]

Lemma H. Let γ₁, …, γ_m be real, pairwise separated by at least δ > 0, with diameter ≤ λ⁺. For complex x_k,

    Σ_{n≤K} n^{−1} abs(Σ_k x_k n^{−iγ_k})² ≤ (H_K + 3π/δ + (2 + λ⁺/2) m) Σ_k abs(x_k)².

Proof. Expanding, the left side is Σ_{k,k'} x_k x̄_{k'} S(γ_k − γ_{k'}) with S(Δ) = Σ_{n≤K} n^{−1−iΔ}, S(0) = H_K.
Euler–Maclaurin with f(x) = x^{−1−iΔ}: S(Δ) = ∫₁^K f + ½(f(1) + f(K)) + ∫₁^K B̄₁(x) f'(x) dx, and
∫₁^K f = (1 − K^{−iΔ})/(iΔ), abs(½(f(1) + f(K))) ≤ 1, abs(∫ B̄₁ f') ≤ ½(1 + abs(Δ)) ∫₁^∞ x^{−2} dx. So
S(Δ) = 1/(iΔ) − K^{−iΔ}/(iΔ) + B(Δ) with abs(B(Δ)) ≤ 2 + abs(Δ)/2 ≤ 2 + λ⁺/2 for 0 < abs(Δ) ≤ λ⁺.
The two Hilbert forms Σ_{k≠k'} x_k x̄_{k'}/(γ_k − γ_{k'}) and the same with x_k replaced by x_k K^{−iγ_k} are each
at most (3π/2) Σ abs(x_k)²/δ (Montgomery–Vaughan, "Hilbert's inequality", J. London Math. Soc. 8 (1974)), and
abs(Σ_{k≠k'} x_k x̄_{k'} B) ≤ (2 + λ⁺/2)(Σ abs(x_k))² ≤ (2 + λ⁺/2) m Σ abs(x_k)². ∎

The unimodular coefficients never enter: they appear in the gradient only as unit factors in front of n^{∓iγ},
which drop out of the moduli (§2). This is why the note's worry about coherent cells in log n (rs_maier.md
§13.2) does not apply: the sum over n is complete, and the inequality holds for every coefficient vector.

## 2. The within-piece bound for well-separated real zeros [Lemma, proved]

Lemma W. Suppose the zeros of F with real part in J⁺ and abs(Im) < 2/L are real and simple, pairwise separated
by ≥ δ. Then, with c_γ = (G_J'(γ) + iL G_J(γ)) e^{iLγ}/F'(γ),

    V_J ≤ 4 (H_K + 3π/δ + (2 + λ⁺/2) m_J) Σ_γ abs(c_γ)²,   abs(c_γ) ≤ (L + g₁)/abs(F'(γ)),

where m_J is the number of these zeros.

Proof. For a simple real zero γ, ∂_n γ = −∂_n F(γ)/F'(γ) (implicit function theorem), and
∂_n F(γ) = i a_n e^{iθ(γ)} n^{−1/2−iγ} − i ā_n e^{−iθ(γ)} n^{−1/2+iγ} (g does not depend on φ). Hence
∂_n W̃_J = Σ_γ (G_J' + iL G_J) e^{iLγ} ∂_n γ = −i n^{−1/2} Σ_γ c_γ (a_n e^{iθ_γ} n^{−iγ} − ā_n e^{−iθ_γ} n^{iγ}),
abs(∂_n W̃_J)² ≤ 2 n^{−1} (abs(Σ_γ c_γ e^{iθ_γ} n^{−iγ})² + abs(Σ_γ c_γ e^{−iθ_γ} n^{iγ})²), and Lemma H applied to
x_γ = c_γ e^{±iθ_γ} (the second with γ ↦ −γ) gives the claim. ∎

Corollary W. If in addition δ ≥ c₀ π/θ' (at least c₀ times the mean spacing), every slope satisfies
abs(F'(γ)) ≥ κ θ' √H_K (the typical size is 2θ'abs(f) with abs(f)² ≈ H_K), and m_J ≤ C_m λ⁺θ'/π, then

    V_J ≤ C(κ, c₀, λ⁺) α² m_J,   C = 16 (1 + 3/c₀ + (2 + λ⁺/2) C_m λ⁺/π)/κ² · (1 + o(1)),

so the within-piece part of abs(∇PE)² is ≤ 4 C α² m PE: the self-bounding inequality holds piece by piece, with
the α² of rs_maier.md §13 and nothing worse.

Proof. Insert L = 2αθ', H_K = θ'(1 + o(1)), 3π/δ ≤ 3θ'/c₀, (2 + λ⁺/2)m_J ≤ (2 + λ⁺/2)C_m λ⁺θ'/π and
abs(c_γ)² ≤ (2αθ' + g₁)²/(κ²θ'²H_K). ∎

## 3. Close pairs: the small slopes [Lemma C, Corollary C, Lemma W′ proved; Proposition K an argument]

Small slopes come from close pairs. If F(γ) = 0, abs(F'(γ)) = ε and F''(γ) = 2c, the quadratic
ε(τ − γ) + c(τ − γ)² has a second zero at distance ε/abs(c): a slope far below its typical size, with c of typical
size, means a second zero far closer than the mean spacing. The other source is a stretch where the amplitude
abs(f) is small: then F, F', F'' are small together, the spacing stays normal and the zeros are singles with small
slopes (pasted note of 2026-12-10). Lemma W′ below covers them through Lemma W in its Σ abs(c_γ)² form, not through
Corollary W, whose slope condition they violate; on average Kac–Rice needs F'' small as well, an extra factor abs(y),
so their mean is finite (the singles give 3.1–3.2 units in the numerics); pointwise they are a small-value question
for f on the family (rs_maier.md §13.2). So Lemma W is used only for real zeros with no other zero within
r₀ = c₀π/θ' ("singles"). Two real zeros closer than r₀ with no third zero within r₀ of either (an
"isolated pair"), and every complex zero of the strip together with its conjugate, are treated as one object.

Lemma C (two zeros as one object). Let ρ₁ ≠ ρ₂ be zeros of F, both real or ρ₂ = ρ̄₁, with
F(s) = (s − ρ₁)(s − ρ₂) Q(s), Q zero-free on the segment σ = [ρ₂, ρ₁] (holomorphic near σ). Let h be C² on σ
(real pair) or holomorphic near σ (complex pair), and P = h(ρ₁) + h(ρ₂). Then for every n

    ∂_n P = −∫₀¹ A_n'(ρ₂ + v(ρ₁ − ρ₂)) dv,   A_n := h' · ∂_n F / Q.

Proof. ∂_n ρ_k = −∂_n F(ρ_k)/F'(ρ_k), F'(ρ₁) = (ρ₁ − ρ₂) Q(ρ₁), F'(ρ₂) = (ρ₂ − ρ₁) Q(ρ₂). Hence
∂_n P = Σ_k h'(ρ_k) ∂_n ρ_k = −(A_n(ρ₁) − A_n(ρ₂))/(ρ₁ − ρ₂), a divided difference, which is the integral of A_n'
along σ. ∎

Each single term h'(ρ_k) ∂_n ρ_k has size L/abs(F'(ρ_k)) = L/(abs(ρ₁ − ρ₂) abs(Q(ρ_k))) and blows up at the
merger; their sum does not. This is the contour form of the pasted note, ∂_n P = −(1/2πi)∮ h' ∂_n F/F ds, on a
small circle around the pair, with the two residues evaluated exactly. Used directly on a circle of radius r the
contour form costs a factor e^{Lr} (h = e^{iLs} grows off the axis), so r ≍ 1/L is the most it can afford; the
divided difference needs no circle.

Weights. For a real pair take h = G_J e^{iLs} on ℝ. For a complex pair ρ₁,₂ = x ± iy the weight
G_J(Re ρ) w(L abs(Im ρ)) = G_J(x) w(Ly) is common to both zeros, so the pair contributes G_J(x) w(Ly) P with
P = e^{iLρ₁} + e^{iLρ₂} (Lemma C with h = e^{iLs}). The common factor has bounded derivatives: with B_n = ∂_n F/Q,
∂_n x = −½ (B_n(ρ₁) − B_n(ρ₂))/(ρ₁ − ρ₂) (a divided difference again) and ∂_n(y²) = ½ (B_n(ρ₁) + B_n(ρ₂)), so
abs(∂_n w(Ly)) = L abs(w') abs(∂_n y) ≤ (π/4) L² max_σ abs(B_n), which is non-zero only in the taper band
1 < Ly < 2, where y ≥ 1/L.

Corollary C. Let the pair lie in the strip abs(Im s) ≤ 2/L, let 0 ≤ G_J ≤ 1, abs(G_J') ≤ g₁, abs(G_J'') ≤ g₂, and
put q = min_σ abs(Q), q₁ = max_σ abs(Q'), Λ₂ = Σ_{n≤K} (θ' − log n)²/n, d = (ρ₁ − ρ₂)/2. With ε_α = 1 for a real
pair and ε_α = e^{4 + 4/α} for a complex one, and C_P = 12 for a real pair and C_P = 48 for a complex one, the
pair's contribution P_J to W̃_J satisfies

    Σ_n abs(∂_n P_J)² ≤ C_P ε_α [ ((L + g₁)² + g₂)² H_K + (L + g₁)² Λ₂ + (L + g₁)² H_K q₁²/q² ] / q²,
    Σ_n abs(∂_n P_J)² ≤ 4 ε_α (L + g₁)² H_K / (abs(d)² q²)   (real pairs; the sum of the two single-zero terms).

So Σ_n abs(∂_n P_J)² ≲ L⁴ H_K q^{−2} min(1, (L abs(d))^{−2}), uniformly through the merger. The terms with Λ₂ and
q₁ are smaller by factors ≍ 1/α² (Λ₂ ≈ θ'³/3, q₁/q ≍ θ'/3).

Proof. On the strip abs(e^{±iθ(s)} n^{∓is}) ≤ e^{abs(Im s)(θ' + log n)(1 + o(1))} ≤ e^{2/α}, so
abs(∂_n F) ≤ 2 e^{2/α} n^{−1/2} and abs(∂_n F') ≤ 2 e^{2/α} n^{−1/2} (abs(θ' − log n) + o(1)); on ℝ the factors
e^{2/α} drop. For h = G_J e^{iLs} on ℝ, abs(h') ≤ L + g₁, abs(h'') ≤ (L + g₁)² + g₂; for h = e^{iLs} on the strip
the same with a factor e². Write A_n' = (h'' ∂_n F + h' ∂_n F')/Q − h' ∂_n F Q'/Q², use
abs(∂_n P) ≤ max_σ abs(A_n') and (a + b + c)² ≤ 3(a² + b² + c²), and sum over n; this gives the constant 12. For a
complex pair add the derivatives of the common factor G_J(x) w(Ly) (bounded above, of the same size); the total is
at most 2 · 12 + 2 · (π/4)² · 16 < 44 in the same units ((a + b)² ≤ 2a² + 2b², abs(P) ≤ 2e², the g₁ ∂_n x
part being of lower order). The second bound uses abs(F'(ρ_k)) = 2 abs(d) abs(Q(ρ_k)) ≥ 2 abs(d) q in the single-zero terms. ∎

Lemma W′ (a piece with pairs). Split the zeros of the strip near J⁺ into singles γ, isolated pairs P_i (complex
zeros always with their conjugates) and the rest (clusters of three or more within r₀). Then

    V_J ≤ 3 · 4 (H_K + 3π/r₀ + (2 + λ⁺/2) m_J) Σ_singles abs(c_γ)² + 3 N_J Σ_i Σ_n abs(∂_n P_{i,J})² + 3 V_J^{cl},

where N_J is the number of pairs meeting J⁺ (Cauchy–Schwarz over the pairs; N_J is 0 or 1 in most pieces) and
V_J^{cl} is the clusters' part. Proof: split ∂_n W̃_J into the three groups; singles are r₀-separated, so Lemma W
applies to them with δ = r₀. ∎

Proposition K (the mean) [Argument]. Model F near a point by the centred stationary Gaussian process with the
covariance of the random model, r(u) = Σ_{n≤K} (2/n) cos((θ' − log n)u) (independent uniform phases, θ' frozen,
C0 dropped); its spectral moments are λ₀ = 2H_K, λ₂ = 2Λ₂, λ₄ = 2 Σ (θ' − log n)⁴/n.
- (i) Rice: real zeros have density √(Λ₂/H_K)/π, which tends to θ'/(π√3), while all zeros (counted by θ/π) have
  density θ'/π. So at these heights about a third of the zeros of a random sum lie off the line (1 − 1/√3 in the
  limit), the nearly real ones as conjugate pairs close to the axis.
- (ii) The single-zero sum has infinite mean: F(x) and F'(x) are independent, and Kac–Rice gives
  E Σ_{γ∈I} F'(γ)^{−2} = abs(I) p_F(0) ∫ abs(y)^{−1} p_{F'}(y) dy = ∞, a logarithmic divergence at small slopes.
- (iii) Close pairs. Parametrize a pair (real or complex) by the critical point x between its zeros: F'(x) = 0,
  F(x) = −c d², F''(x) = 2c. Kac–Rice for the zeros of F' gives, for small d, the density
  ½ E[F''² | F = F' = 0] p_{F,F'}(0, 0) per unit length and per unit of d² (linear repulsion: P(gap < s) ∝ s²).
  The expected total of the pair size L⁴ S_F sinc²(Ld)/c² (S_F = Σ_n abs(∂_n F(x))²; the numerics below show this
  is the actual size) over the isolated real pairs in I is
      abs(I) · 4 L² E[S_F] p_{F,F'}(0, 0) · J(0, L r₀/2),   J(0, b) = ∫₀^b sin²u/u du = ½(γ_E + log 2b − Ci(2b)).
  The 1/c² of the pair size is cancelled by the factor F''² of the Kac–Rice density, so small curvatures do not make
  the mean diverge. The same question returns one level up (three zeros within 1/L, small F'''), and the count
  closes there with room to spare: such a cluster costs ≍ L⁶ H_K/F'''² (a second divided difference), the Kac–Rice
  density carries abs(F''')³, and there are ≍ L^{−5} of them per unit length, against L^{−2} pairs with L abs(d) < 1.
- (iv) Per zero, with u₁ := L² H_K/(2Λ₂) ≈ 6α² (the typical single-zero value): the real pairs give
  4 J(0, Lr₀/2) u₁ = (2 log(2π c₀ α) + O(1)) u₁, the complex pairs and the singles O(u₁). So
  E V_J ≤ C α² (1 + log α) m_J. The log comes from the pairs with 1/L < abs(d) < r₀/2: their two zeros no longer
  cancel, but their slopes are still small.

To turn Proposition K into a lemma two things are needed.

(1) A density bound, uniform in K, for V = (F/√λ₀, F'/√λ₂, F''/√λ₄) at a point under the actual uniform phases
(a local limit theorem). Term n contributes 2n^{−1/2}(cos ψ_n, −ω_n sin ψ_n, −ω_n² cos ψ_n) before scaling,
ω_n = θ' − log n, with characteristic function J₀(abs(A_n ξ)), A_n ξ = 2n^{−1/2}(ξ₁/√λ₀ − ξ₃ω_n²/√λ₄, ξ₂ω_n/√λ₂).
An earlier version said abs(A_n ξ) ≍ abs(ξ) n^{−1/2} θ'^{−1/2} for all but three n; that is false (pasted note): in
the direction ξ ∝ (0, 0, 1) the factor is ω_n², and the n in (K/e, K], about 63% of them, have ω_n < 1. What holds:
with v_n = ω_n/θ' and u = ξ/abs(ξ), abs(A_n ξ)² = 4 n^{−1} θ'^{−1} g_u(v_n) abs(ξ)² (1 + o(1)) with g_u a
non-negative quartic in v whose integral over [0, 1] is at least the smallest eigenvalue of the correlation matrix of
V, which is bounded below uniformly (the correlation of F and F'' is −λ₂/√(λ₀λ₄) → −√5/3; −0.755 at t = 30200).
So in every direction the bad v (g_u < η) form a set of measure ≤ C η^{1/4}. Three ranges of ξ:
- (a) abs(ξ) ≤ ε√θ': every term is in the quadratic range of J₀, and φ is the Gaussian characteristic function up to
  a relative error O(abs(ξ)⁴/θ').
- (b) ε√θ' ≤ abs(ξ) ≤ c θ'^{1/2} K^{1/4}: the terms with n ≥ C abs(ξ)²/θ' are still in the quadratic range
  (abs(J₀(x)) ≤ e^{−x²/4} for x ≤ 2); they include all n in [√K, K], that is v in [0, ½], whose correlation matrix
  is non-degenerate uniformly, so abs(φ) ≤ e^{−c abs(ξ)²}.
- (c) beyond: every good n with abs(A_n ξ) ≥ 1 gives abs(J₀) ≤ 0.77, and in any direction there are
  ≳ min(K^{1/2}, abs(ξ)²/θ') of them, so abs(φ) ≤ 0.77^{c min(K^{1/2}, abs(ξ)²/θ')}. For integrability at infinity
  use the device of the pasted note: a fixed set of small n (say 2 ≤ n ≤ 20) has distinct ω_n, at most two are bad
  in any direction, and seven good factors abs(J₀) ≲ abs(A_n ξ)^{−1/2} give abs(ξ)^{−7/2}. In the scaled
  coordinates these small n are nearly coplanar for large θ' (their v_n are all close to 1), so on their own they
  give only a bound that degrades with θ'; ranges (a) and (b) are what make the density bound uniform.
Then sup abs(p_V − p_Gauss) = O(1/θ') + O(e^{−cθ'}), and the sub-Gaussian tails of V (bounded independent terms)
control the moments in the Kac–Rice integrals. [Argument; standard, not written in full.] The same for the pair
(F, F') and for (F, F', F'') at the critical points.

(2) The mean bound with the weight Herbst actually uses, and under the tilted measures. The within-piece part is
4 Σ_J abs(W̃_J)² V_J, so Herbst needs E_λ[Σ_J abs(W̃_J)² V_J] ≤ (b/4) E_λ[Σ_J abs(W̃_J)²], a mean weighted by the
piece energy, while Proposition K bounds E V_J (pasted note). They differ if V_J and abs(W̃_J)² are correlated, and
close pairs correlate them: a pair with L abs(d) ≪ 1 adds ≈ 2e^{iLx} to W̃_J and ≍ α⁴ to V_J. Heuristically the
pair raises E abs(W̃_J)² from about m to m + 2 (two aligned zeros instead of two with independent phases), so the
weighted mean is the unweighted one times 1 + O(1/m). The range of λ: Herbst uses λ ∈ [0, 2/(ρb)) whatever the
deviation (for deviation u the Chernoff optimum is λ = u/(ρb(EΦ + u/2)) < 2/(ρb)), with ρ = 1 for the uniform
measure on the torus. Measured in §3.5.

Numerics (rs_pairs.py, cutoff energy with C0, random phases; output in pairs_30200.txt, pairs_1e5.txt,
pairs_30200_alpha.txt, records in pairs_30200.npz (α = 1, 2, 4) and pairs_30200_5.npz (α = 1 to 16)):

- (i) Real zeros per unit length divided by θ'/π: 0.668 at t = 30200 (300 configurations; Rice 0.648) and 0.657 at
  t = 10⁵ (100 configurations; Rice 0.640).
- (iii) P(nearest-neighbour gap of a real zero < s), s in mean spacings π/θ', t = 30200: 6.9·10⁻⁴, 4.2·10⁻³,
  1.8·10⁻² at s = 0.05, 0.1, 0.2; the Gaussian Kac–Rice value 0.39 s² gives 9.8·10⁻⁴, 3.9·10⁻³, 1.6·10⁻².
- Lemma C. Gradient P2 of an isolated pair against the quadratic model, in units norm = L⁴ S_F/c², c = F''(x)/2;
  model sinc²u + cos²u/(12α²) for real pairs and ((sinh u · w(u) + cosh u · w'(u))/u)² for complex pairs
  (u = L abs(Im ρ)); N2 is the sum of the two single-zero terms. t = 30200, α = 4:

| pairs | u = L abs(d) | n | median P2/norm | model | median N2/norm | 1/(2u²) |
|---|---|---|---|---|---|---|
| real | 0.25–0.5 | 13 | 0.961 | 0.959 | 3.58 | 3.58 |
| real | 0.5–1 | 109 | 0.822 | 0.819 | 0.845 | 0.838 |
| real | 1–2 | 390 | 0.417 | 0.416 | 0.214 | 0.208 |
| real | 2–4 | 1564 | 0.029 | 0.024 | 0.056 | 0.050 |
| complex | 0–0.5 | 29 | 1.045 | 1.035 | | |
| complex | 0.5–1 | 105 | 1.254 | 1.231 | | |
| complex | 1–2 (taper) | 374 | 1.539 | 1.530 | | |

  At α = 1, where 1/L is a third of the spacing and the quadratic model is cruder, the real pairs with u < 0.25
  give 1.154 against 1.069, with N2/norm = 14.4 against 1/(2u²) = 14.2. The same holds at t = 10⁵. The pair
  gradient stays bounded; the naive sum blows up like 1/(2u²).
- Curvature of the close pairs: mean(1/F''²) · E[F''² | F = F' = 0] = 0.49–0.60 in every bin (Gaussian: 1), so
  small curvatures are rarer than in the Gaussian model; the five largest pairs carry 3–20% of a bin's total.
- (iv) Per-zero gradient with pairs merged, in units u₁ (4.8α² at t = 30200, 4.9α² at t = 10⁵):

| α | 1 | 2 | 4 | 8 | 16 |
|---|---|---|---|---|---|
| t = 30200, merged, mean | 13.1 | 15.3 | 17.9 | 19.3 | 15.8 |
| t = 30200, merged, median over configurations | 11.4 | 12.5 | 11.8 | 7.3 | 5.3 |
| t = 10⁵, merged, mean | 14.1 | 16.4 | 18.4 | | |
| t = 30200, not merged, mean | 21.4 | 22.4 | 23.5 | | |
| t = 10⁵, not merged, mean | 71.0 | 77.0 | 78.8 | | |

  The merged mean is the same at both heights and grows by about 2 units per doubling of α up to α = 8 (Kac–Rice:
  1.4–1.6 from the real pairs); the α = 16 value rests on about ten pairs with u < 1. The mean without merging
  changes with the sample (21 against 71): it is infinite. Isolated real zeros give 3.1–3.2 units for every α ≥ 2.
  (At α = 1 this run counted the complex zeros with r₀/2 < abs(Im) < 2/L as singles, which is why the singles give
  6.5 there; Lemma W′ pairs them with their conjugates.) For a power law α³ the merged mean would grow sixteenfold
  from α = 1 to 16.

So on average the within-piece inequality keeps its α², with a factor 1 + O(log α).

### 3.5 The weight abs(W̃_J)² and the tilts [Numerics] (Round 55; rs_weighted.py, weighted_30200*.txt)

Smooth cos² pieces (partition of unity, length l/K = 5.04, weight G_J(Re ρ) as in the lemmas), C0 included,
t = 30200, K = 69; the gradient was checked against finite differences (relative error about 10⁻⁵).
Γ = E[abs(W̃_J)² V_J]/(E abs(W̃_J)² · E V_J) over interior pieces; Hw = Σ abs(W̃_J)² V_J/(α² m Σ abs(W̃_J)²) is
the quantity Herbst uses, U = E V_J/(α² m) the one Proposition K bounds. Random phases, 200 configurations:

| α | 1 | 1.06 | 1.5 | 2 | 2.5 | 4 |
|---|---|---|---|---|---|---|
| Γ | 1.30 | 1.39 | 1.31 | 1.46 | 1.34 | 1.35 |
| Hw | 58.3 | 63.6 | 63.7 | 80.0 | 85.4 | 86.9 |
| U | 45.0 | 45.8 | 48.5 | 54.9 | 63.6 | 64.6 |
| pieces holding a pair with L abs(d) < 1 | 18.1% | 16.1% | 8.3% | 4.8% | 2.9% | 1.0% |
| in them abs(W̃_J)², V_J, relative to all pieces | 1.25, 1.9 | 1.41, 2.0 | 1.39, 2.8 | 1.46, 4.1 | 1.63, 4.8 | 1.76, 16.1 |
| their share of Σ abs(W̃_J)² V_J | 42% | 41% | 28% | 23% | 20% | 27% |
| b = 4 Σ abs(W̃_J)² V_J/Σ abs(W̃_J)²; b/(α² m) | 1209; 233 | 1466; 254 | 2794; 255 | 6066; 320 | 9961; 342 | 25516; 347 |
| λ* = 2/b, in units of 1/sd(PE) | 0.067 | 0.051 | 0.023 | 0.010 | 0.006 | 0.002 |

- The weight costs a constant factor Γ = 1.3–1.5 (sampling noise about ±0.1), the same at integer and non-integer
  α, not growing with α.
- Where Γ − 1 comes from. The split into pair pieces and the rest, Γ_split = f i_W i_V + (1 − f i_W)(1 − f i_V)/(1 − f),
  explains 0.05 (α = 1) to 0.12 (α = 4) of it; pair pieces have abs(W̃_J)² larger by 1.25–1.76 (the heuristic
  (m + 2)/m gives 1.39–1.44). In the pieces without pairs Γ = 1.18–1.27; with V_J replaced by its diagonal
  Σ_k G_J(x_k)² Σ_n abs(∂_n of the k-th term)², which does not see the phases e^{iLγ}, it is 1.15–1.25, so the phases
  are not the cause; after dividing both abs(W̃_J)² and V_J by the weighted count c_J = Σ_k G_J(x_k)² abs(e^{iLρ_k} w_k)²
  (the diagonal of abs(W̃_J)²) it is 0.89–0.94 (α = 1, 1.5, 2; weighted_30200_count.txt). So outside the pairs the
  coupling runs through the number of zeros in the piece: abs(W̃_J)² grows like c_J (correlation 1.13–1.19, equal to
  E c²/(E c)²), V_J a little faster (1.28–1.32), and given the count the two are uncorrelated. The relative variance
  of the count (0.13–0.19 here) should fall like 1/m with height (the number variance of zeros of a stationary
  Gaussian process grows like the length in mean spacings, and m ≍ log t at fixed piece length); a pair adds ≈ 2/m.

Tilted chains (target e^{λ PE}; Metropolis with an adaptive step, 400 steps of burn-in, 800 steps recorded every
fifth). At small λ the adapted step grows past 2π; that is harmless because the phases are periodic (the proposal
becomes a uniform redraw, still symmetric):

| α, λ·sd(PE) | λ/λ* | PE/n_z (random: 0.90, 0.80) | Γ | Hw | U | close pairs per zero (random: 0.037, 0.010) |
|---|---|---|---|---|---|---|
| 1, 0.5 | 8 | 0.98 | 1.36 | 63.0 | 46.4 | 0.040 |
| 1, 1 | 14 | 1.01 | 1.32 | 54.4 | 41.4 | 0.035 |
| 1, 2 | 29 | 1.11 | 1.35 | 55.6 | 41.1 | 0.039 |
| 1, 4 | 90 | 1.50 | 1.38 | 85.8 | 62.1 | 0.043 |
| 2, 0.5 | 46 | 0.84 | 1.38 | 74.8 | 54.1 | 0.012 |
| 2, 1 | 126 | 0.96 (drifting, 0.89 → 1.04) | 1.60 | 100.3 | 62.9 | 0.012 |
| 2, 2 | 292 | 1.10 | 1.94 | 116.0 | 59.9 | 0.011 |
| 2, 4 | 730 | 1.40 (drifting, 1.35 → 1.45) | 1.98 | 142.6 | 72.2 | 0.014 |

- Herbst uses λ < λ* = 2/b (§3, (2)). There the tilted measure raises PE/n_z by about λ* Var(PE)/E PE ≈ 0.9% at
  α = 1 and 0.1% at α = 2; per piece the tilt is λ* m ≈ 0.009/α², the same at every K as long as the pieces are
  weakly dependent. In units of 1/sd(PE) the same λ* is ≍ √K/(Cα²) and grows with K only because sd(PE) does.
- The weakest tested tilts already move PE/n_z by 5–9%, and Hw, Γ and the close-pair density do not change there.
  Only tilts that raise PE/n_z by 40–75% (90–730 λ*) raise Hw by a factor 1.5–1.8, Γ to about 2 at α = 2, and the
  close-pair density by at most 40%.

Round 56 (rs_maier.md §14.4, fixed zero finder): Γ = 1.22–1.44 at α ≤ 2 for every K = 40, 69, 126, 199, 399,
slightly falling with K; noisy at α ≥ 8. Statements of step 1 collected in step1_lemma.md.

So in the range Herbst uses, the weighted mean is the unweighted one times Γ ≈ 1.3–1.5, and the self-bounding
constant of step 1 is b ≈ 230–350 α² m at these heights. A proof needs Proposition K with the weight (Kac–Rice for
the joint law of the count, the slopes and the phases of a piece; the numbers say that given the count the weight
decouples) and weak dependence between pieces under tilts of size λ*, which is where step 2 enters: near templates
the pieces align together.

## 4. Numerics (rs_selfbound3.py, t = 30200, K = 69, 30 random configurations, cutoff energy with C0, hard pieces)

| α | R_d = within-piece part/(α² m PE): mean | median | full ratio R: mean |
|---|---|---|---|
| 1.0 | 156 | 150 | 163 |
| 1.5 | 210 | 179 | 183 |
| 2.0 | 228 | 168 | 220 |
| 3.0 | 209 | 109 | 213 |
| 4.0 | 264 | 147 | 241 |

After dividing by α² the ratio is flat in the median and drifts by a factor 1.7 in the mean from α = 1 to 4:
α² (1 + c log α), as in §3, not α³ (factor 4) or α⁴ (factor 16). The heavy tail seen in Round 52 is the close-pair
term: pairs with L abs(d) < 1 cost ≍ α⁴ each and become rare per configuration as α grows (their number per zero
falls like α^{−2}), so the mean keeps its size while the median falls; with hard pieces a pair split by an edge
adds to the tail. The contour form proposed in the pasted note (Σ_n abs(∂_n W̃_J)² ≲ ∫ abs(g')²/abs(F)² on a contour at height
≍ 1/L) is robust to small slopes but loses α: at height 1/L, abs(F) is only ≍ abs(f)/α above the zeros, so it gives
α³ m on average along the contour and α⁴ m in the worst case. Its natural use is the close pairs (§3).

## 5. What this gives and what is left

- Proved: the within-piece inequality V_J ≤ C α² m_J for every coefficient vector whose zeros near the piece are
  real, c₀-separated and have slopes ≥ κ times typical (Lemma H, Lemma W, Corollary W), with explicit C; and the
  treatment of the small slopes: a close pair, real or complex, in or out of the taper band, has gradient
  ≲ L⁴ H_K q^{−2} min(1, (L abs(d))^{−2}) uniformly through the merger (Lemma C, Corollary C), and a piece splits
  into singles, pairs and clusters (Lemma W′).
- Argument (Gaussian Kac–Rice, Proposition K), checked numerically: on average V_J ≤ C α² (1 + log α) m_J. The
  single-zero sum alone has infinite mean; merging the pairs makes it finite, and small curvatures cost nothing
  because the Kac–Rice density carries F''². By the way: about a third of the zeros of a random sum lie off the
  line (Rice; 0.67 real at t = 30200, 1/√3 in the limit), where ζ has none.
- Left for step 1: (a) a bounded density of (F, F', F'') for the actual uniform phases (local limit theorem);
  (b) the mean bound weighted by abs(W̃_J)² and under the tilted measures, which is what Herbst actually uses
  (E_λ Σ_J abs(W̃_J)² V_J ≤ (b/4) E_λ Σ_J abs(W̃_J)² for λ < 2/b); measured in §3.5: the weight costs Γ = 1.3–1.5,
  through close pairs and the zero count, and nothing changes in the range of λ Herbst uses;
  (c) clusters of three or more zeros within r₀ (0.2–0.3% of the zeros; the same count one level up).
  [Round 73, rs_maier.md §32.33 end: a four-zero cluster at the scale 2–6/L (indep, K = 10⁴) carried 79% of its
  configuration's within energy; a holomorphic piece weight cut that only by 46%, so (c) is a rare-event question,
  not one of the weight's form.]
  [Round 73, rule KR step 2b (rs_kr3_tail.py → rs_kr3_tail.txt; M, 400 short stretches of 460 bins per K): the
  per-bin tail of F_b/n_b has Hill α 1.67 ± 0.04 (K = 10⁵) and 1.73 ± 0.04 (10⁶) at the top 1% of bins, 1.97 ± 0.14
  and 2.21 ± 0.18 at the top 0.1%: the mean is finite, the variance at the edge, and the local index rises toward
  the far tail. From 10⁵ to 10⁶ every indicator moves toward a lighter tail (Hill +1.2 and +1.1 SE, the top-0.1%
  share of F 8.7% → 7.4%, −1.9 SE), none by 2 SE; with the zeros per bin held to 15–18 (bins hold 15.4 zeros at
  10⁵, 18.2 at 10⁶) the top-0.1% index does not move (−0.1 SE). Lighter in direction, not shown. (c) needs the
  first moment of the cluster energy under the tilted measures of (b), uniformly in K: α > 1 is necessary, not
  sufficient, since the tilt reweights configurations; α > 2 enters only where a step uses a variance. These are
  bins of 15–18 zeros, not clusters; the tail index of (c) itself needs the three- and four-point
  near-coincidence analysis.]
- Consequence for the bookkeeping of rs_maier.md §13: a NA_loc loss C α² (1 + log α) log(αm) gives NA layers of cost
  C N log²N log log N (1 + log(log N/j))/j, and |S(N)| ≪ N log²N (log log N)³ through conditional_theorem.md §9.
- Steps 2 (no cross-piece locking away from templates) and 3 (stability) are untouched.
