> **镜野诗缇SiTsk.、小王123 · 研究手稿 v1**　[目录](../../attempts/2026-12-16-triangle-log-saving-v1.md) · [来源与 MIT 许可](../../attribution.d/2026-12-16-triangle-log-saving-v1.md)　文中结论及证明状态为原稿记录，未经本库认证。

# Step 1: the within-piece inequality — statement file (Round 56)

2026-12-10, after a pasted note asking for step 1 as a standalone file. Statements only, each with its status:
[Proved] = complete proof in within_piece.md; [Argument + numerics] = reasoning without full proof, measured;
[Missing] = not done. Proofs, derivations and tables are in within_piece.md; scripts and outputs are cited.
Internal (先只给自己).

## 0. Setting

- Family: F_a(τ) = e^{iθ(τ)} f(τ) + e^{−iθ(τ)} f*(τ) + g(τ), f = Σ_{n≤K} a_n n^{−1/2−iτ}, f* = Σ ā_n n^{−1/2+iτ},
  a_n = e^{iφ_n}, g the first Riemann–Siegel correction C0 (the same for every a). Window [t, t + l], l = 2√t,
  K = ⌊√((t + l)/2π)⌋, t chosen so that N(τ) = K on the whole window. θ' = ½ log(t/2π), H_K = Σ_{n≤K} 1/n,
  Λ₂ = Σ_{n≤K} (θ' − log n)²/n, L = 2αθ'.
- Energy: W̃_J = Σ_ρ G_J(Re ρ) e^{iLρ} w(L Im ρ) over the zeros ρ of F_a, w = 1 on [−1, 1], cosine taper to 0 at 2;
  G_J a smooth partition of unity (cos² windows of length λ = l/K ≈ 2√(2π) ≈ 5, abs(G_J') ≤ g₁, abs(G_J'') ≤ g₂);
  PE = Σ_J abs(W̃_J)². By the theorem of Alpöge (RH), for a_n ≡ 1 this is the true zero sum of ζ (rs_maier.md §10–11).
- m = number of zeros per piece, ≍ log t. V_J = Σ_{n≤K} abs(∂W̃_J/∂φ_n)².
- The within-piece part of abs(∇PE)² is Σ_n Σ_J (2 Re W̄_J ∂_n W̃_J)² ≤ 4 Σ_J abs(W̃_J)² V_J.
- Purpose: the Herbst argument needs E_λ abs(∇PE)² ≤ b E_λ PE for 0 ≤ λ < 2/b (E_λ the measure tilted by e^{λ PE}).
  Step 1 is the within-piece half: E_λ Σ_J abs(W̃_J)² V_J ≤ (b₁/4) E_λ PE with b₁ ≍ α² (1 + log α) m. Steps 0
  (template cutoff, Round 56), 2 (cross-piece part), 3 (stability) and 4 (bridge to ζ) are separate.

## A. Proved [Proved; within_piece.md §1–3]

- A1 (Lemma H). For real points γ_k with separation ≥ δ and diameter ≤ λ⁺ and any complex x_k,
  Σ_{n≤K} n^{−1} abs(Σ_k x_k n^{−iγ_k})² ≤ (H_K + 3π/δ + (2 + λ⁺/2) m) Σ_k abs(x_k)².
- A2 (Lemma W). If the zeros of the strip abs(Im) < 2/L near piece J are real, simple and δ-separated, then for
  every coefficient vector V_J ≤ 4 (H_K + 3π/δ + (2 + λ⁺/2) m_J) Σ_γ abs(c_γ)², abs(c_γ) ≤ (L + g₁)/abs(F'(γ)).
  The phases a_n never enter: they stand in front of n^{∓iγ} as unit factors.
- A3 (Corollary W). If moreover δ ≥ c₀π/θ', abs(F'(γ)) ≥ κ θ' √H_K and m_J ≤ C_m λ⁺θ'/π, then V_J ≤ C α² m_J with
  C = 16 (1 + 3/c₀ + (2 + λ⁺/2) C_m λ⁺/π)/κ² · (1 + o(1)).
- A4 (Lemma C, Corollary C). Two zeros ρ₁, ρ₂ (a real pair, or a complex pair ρ₂ = ρ̄₁, in or out of the taper band),
  F = (s − ρ₁)(s − ρ₂) Q: their joint contribution P satisfies ∂_n P = −∫₀¹ A_n'(ρ₂ + v(ρ₁ − ρ₂)) dv with
  A_n = h' ∂_n F/Q (a divided difference), hence Σ_n abs(∂_n P)² ≤ C_P ε_α [((L + g₁)² + g₂)² H_K + (L + g₁)² Λ₂
  + (L + g₁)² H_K q₁²/q²]/q² and, for real pairs, ≤ 4 (L + g₁)² H_K/(abs(d)² q²); so ≲ L⁴ H_K q^{−2}
  min(1, (L abs(d))^{−2}) uniformly through the merger. C_P = 12 (real), 48 (complex); ε_α = 1 (real),
  e^{4 + 4/α} (complex); q = min abs(Q), q₁ = max abs(Q') on the segment, d = (ρ₁ − ρ₂)/2.
- A5 (Lemma W′). With singles (no other zero within r₀ = c₀π/θ'), isolated pairs (complex zeros always with their
  conjugates) and clusters, V_J ≤ 12 (H_K + 3π/r₀ + (2 + λ⁺/2) m_J) Σ_singles abs(c_γ)² + 3 N_J Σ_i Σ_n
  abs(∂_n P_{i,J})² + 3 V_J^{cl}.
- A6 (the whole gradient as one quadratic form; a step-2 tool, proved in Round 56, checked to 10⁻¹⁵ in
  rs_needlegrad.py). ∂_n PE = −2 Re(i a_n n^{−1/2} A_n), A_n = Σ_p Y_p n^{−iζ_p} over the points ζ_p ∈ {ρ_k} ∪ {ρ̄_k}
  with explicit coefficients Y_p; hence abs(∇PE)² ≤ 4Q, Q = Σ_n n^{−1} abs(A_n)². Q = Q_cont + Q_arith with
  Q_cont = ∫₀^{log K} abs(Ŷ(u))² du ≤ (log K + C/δ) Σ abs(Y_p)² (large sieve; whole window, cross-piece terms
  included) and Q_arith the form with kernel R(z) = ζ(1 + iz) − 1/(iz) + O(1/K) (Titchmarsh 4.11, valid because
  l = 2√t < 2πK/1.25).

## B. Argument + numerics

- B1 (Proposition K; Gaussian Kac–Rice). For random phases E V_J ≤ C α² (1 + log α) m_J. The single-zero sum
  E Σ F'(γ)^{−2} is infinite (logarithmically); merging close pairs (A4) makes the mean finite; small curvatures cost
  nothing because the Kac–Rice density of pairs carries F''²; clusters of three are lower order. Numerics
  (rs_pairs.py; t = 30200 and 10⁵): the pair gradient follows the quadratic model to 0.3–8% in the median; the merged
  per-zero mean is 13–18 units of L² H_K/(2Λ₂) at both heights for α = 1–8, growing by about 2 units per doubling of
  α; the unmerged mean depends on the sample (21 against 71).
- B2. Small slopes have a second source, stretches where abs(f) is small (normal spacing, singles). Covered by A2 in
  its Σ abs(c_γ)² form; finite on average (Kac–Rice needs F'' small too, an extra factor); pointwise a small-value
  question for f on the family.
- B3 (the weight). Herbst needs the abs(W̃_J)²-weighted mean. Γ = E[abs(W̃_J)² V_J]/(E abs(W̃_J)² E V_J)
  (rs_weighted2.py, gamma_scan.txt, fixed zero finder): 1.22–1.35 at α = 1 and 1.36–1.44 at α = 2 for every
  K = 40, 69, 126, 199, 399, slightly falling with K; 1.17–1.83 at α = 4 and 0.86–1.65 at α = 8, 16, where pieces
  holding a close pair are only 0.04–1.6% and the samples are noisy. Its sources: close pairs (they add ≈ 2e^{iLx} to W̃_J and ≍ α⁴ to V_J) and the number of zeros per piece;
  dividing both by the zero count removes it (≈ 0.9). So the weight changes only the constant.
- B4 (the tilts). Herbst uses λ < λ* = 2/b, which at t = 30200 raises PE/n_z by ≤ 1% (per piece λ* m ≈ 0.009/α²,
  the same at every K if the pieces are weakly dependent). Tilted chains up to 730 λ* (rs_weighted.py): nothing
  changes up to a PE shift of 25%; at shifts of 40–75% the weighted ratio grows by a factor 1.5–1.8 and the
  close-pair density by at most 40%.
- B5 (the constant). b₁ = 4 Σ abs(W̃_J)² V_J/Σ abs(W̃_J)², divided by α² m: 221, 229, 236, 262, 269 at α = 1 and
  266–389 at α = 2 for K = 40 … 399; up to 615 at α = 4 in one noisy sample. A slow upward drift (about 20% from
  K = 40 to 399 at α = 1, with shrinking steps), of the size of the finite-θ' corrections.

## C. Missing

- C1. A local limit theorem for (F, F', F'') under uniform phases, uniform in K (three ranges of ξ, within_piece.md
  §3; standard, not written in full). Turns B1 and B2 into lemmas.
- C2. B3 as a lemma: Kac–Rice for the joint law of the count, the slopes and the phases e^{iLγ} in a piece.
- C3. Clusters of three or more zeros within r₀ (0.2–0.3% of the zeros); the Kac–Rice count closes one level up.
- C4. Weak dependence of the pieces under tilts of size λ*. This is where step 2 enters: near templates the pieces
  align together.

## D. What it gives, whatever happens to step 2

- A1–A5 are deterministic statements about the zeros of any unimodular Riemann–Siegel-type sum (with the C0 term);
  A6 is an exact identity for the gradient of the zero energy.
- With C1–C3, step 1 holds on average over random phases with b₁ ≍ α² (1 + log α) m at every height; with C4 also
  under the tilts Herbst uses. Through the bookkeeping of rs_maier.md §13 and conditional_theorem.md §9, a NA_loc
  loss C α² (1 + log α) log(αm) gives |S(N)| ≪ N log²N (log log N)³ — if steps 2–4 hold.
- Near templates (the resonant needle a_n = n^{iτ0}) step 1 is not what fails, and neither is a large cross-piece
  gradient: at the needle centre the gradient ratio is 1–4.5 times random and total/within stays in the random
  range for K = 40 … 399, on the flanks R ≈ 2× random (rs_maier.md §14). Herbst plus the volume lemma would
  contradict a needle of fixed width only for log K ≳ 10⁴ α³, so the needles must be cut out by a cutoff χ (step 0,
  rs_maier.md §14.3), and step 1 (like step 2) is needed only where χ > 0. The needle needs nearly all K
  coefficients (head for the collapse, tail for the cancellation; rs_maier.md §15.1), and χ is defined by the
  overlap of the first M ≍ K coefficients with the template family. The proved parts A1–A6 hold everywhere.
- The multiplicative subtorus (completely multiplicative phases times a global phase, where all invariants
  Σ j = 0, Π m^{j_m} = 1 vanish) contains ζ, all its windows and the templates, and is not cut: χ removes only the
  needle arc. Its energy is 1.24–1.40 times the mean, flat in K, and ζ's windows sit at that level in n₀ units
  (rs_maier.md §17), so on T^K it costs a constant. C1 and C2 are statements about uniform phases on T^K; on the
  subtorus f is far from Gaussian (real-zero fraction +0.105 at the same covariance) and they do not apply there.
