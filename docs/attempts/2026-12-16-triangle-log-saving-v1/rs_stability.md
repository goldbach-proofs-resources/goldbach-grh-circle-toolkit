> **镜野诗缇SiTsk.、小王123 · 研究手稿 v1**　[目录](../../attempts/2026-12-16-triangle-log-saving-v1.md) · [来源与 MIT 许可](../../attribution.d/2026-12-16-triangle-log-saving-v1.md)　文中结论及证明状态为原稿记录，未经本库认证。

# Round 38: stability without counting fragile zeros (rs_stability.py)

2026-12-09, user: 继续 (attack the fragile-zero count). Result: the count is not needed. Fragile zeros are
pairs about to merge, and a smoothed alignment that also counts zeros just off the line moves continuously
through every merger. What is left of the stability step is a second-order condition, which the numerics meet
uniformly in t.

## 1. The volume lemma (rigorous)

Let μ be the uniform probability on the torus T^K of phases, F ≥ 0 measurable. Suppose
(T) μ(F > s) ≤ A e^{−s/σ²} for s ≤ s_max, and
(S) for every φ* with F(φ*) ≥ s₀, a uniform random δ ∈ [−η, η]^K gives F(φ* + δ) ≥ F(φ*)/4 with probability ≥ p.
Then every φ* has F(φ*) ≤ max(s₀, 4σ²(K log(π/η) + log(A/p))), as long as that is ≤ 4 s_max.
Proof: the cube has measure (η/π)^K, so (η/π)^K p ≤ μ(F ≥ F(φ*)/4) ≤ A e^{−F(φ*)/(4σ²)}.

With F = |W|² and σ² = E|W|² ≈ E n_z this is Lemma U for one frequency; for U* take F = |Σ_j v_j W(L_j)|²
(fixed v) or the energy Σ_j|W(L_j)|².

## 2. Stability measured (c = 2, L = 2.3 log t, maximiser from 3 starts, 200 perturbations per η)

| t | K | x* = \|W*\|²/E\|W\|² | η = 0.25/α: mean \|W\|/\|W*\|, P(≥ ½) | η = 0.5/α | η = 1/α |
|---|---|---|---|---|---|
| 10³ | 13 | 15.7 = 1.21 K | 0.76, 1.00 | 0.56, 0.68 | 0.35, 0.13 |
| 10⁴ | 40 | 54.3 = 1.36 K | 0.85, 1.00 | 0.66, 0.99 | 0.37, 0.09 |
| 3·10⁴ | 69 | 98.4 = 1.43 K | 0.82, 1.00 | 0.59, 0.92 | 0.29, 0.00 |

(α = L/2θ' ≈ 2.8–3.1.) With η = 0.25/α the maximiser keeps at least half of its alignment in every
perturbation, at all three heights; the lemma then gives x* ≤ 4(K log(π/η) + log(1/p)) ≈ 14 K, against the
observed 1.2–1.4 K. Nothing in the table degrades with t.

## 3. What fragile zeros are

Random phases (40 configurations per height): zeros with |Z'| < 0.1 × median are 0.5–0.9 % of all zeros and
their nearest other zero is 0.08–0.12 mean spacings away (all zeros: 0.9–0.96). They are pairs about to merge.
Zeros where |f| < 0.1 √H_K (5–6 % of zeros) have |Z'| ≈ 0.5 × median: not fragile. Reason: next to a zero of f
at distance y from the line, |f| ≈ |f'| y but ψ' = θ' + (arg f)' ≈ 1/y, so |Z'| = 2|f||ψ'| ≈ 2|f'|.
Checked by placing a zero of f at distance y = 0.01 from the line: the pinned zero of Z has |f| = 0.044 but
|Z'| = 6.0 (median 8.6, 2|f'| = 7.5). This corrects the Round 35–37 wording "small |f| makes a zero fragile".

## 4. Removing the jumps: count the zeros just off the line too

Near a merger Z ≈ A(τ − m)² − D. While D > 0 the two real zeros contribute 2 e^{iLm} cos(L√(D/A)); when D
turns negative they become m ± i√(|D|/A). Define

    W̃ = Σ_{zeros ρ of Z with |Im ρ| ≤ 2y₀} e^{iL Re ρ} φ(Im ρ),   φ even, smooth, φ = 1 near 0, φ = 0 for |y| ≥ 2y₀.

A complex pair then contributes 2 e^{iLm} φ(√(|D|/A)); both expressions equal 2e^{iLm} at D = 0 and have finite
one-sided derivatives in D, so W̃ is Lipschitz in the phases: no jumps at mergers, and the speed of a merging
pair (which blows up for each zero separately) cancels inside the pair. Triple and higher mergers are handled
the same way through symmetric functions of the cluster (a contour integral of Z'/Z around the cluster).
Pinned zeros move at normal speed (§3). So the stability step needs no count of fragile zeros at all.

For ζ: the true Z has only real zeros (RH), so W̃ = W for ζ itself. The class bound is applied to the
Riemann–Siegel model plus its O(t^{−1/4}) remainder; W̃ is Lipschitz, so the remainder changes it by a
negligible amount.

## 5. What remains of (S)

At a maximiser the first-order change of |W̃| vanishes (only arg W̃ rotates). The second-order loss is
(η²/6)|tr H|, H the Hessian of |W̃|, with tr H = Re(e^{−iβ} ΔW̃) + Σ_n (Im e^{−iβ} ∂_n W̃)²/|W̃| (β = arg W̃;
the second sum is ≥ 0) and Re(e^{−iβ} ΔW̃) = −L Σ_k Δγ_k sin(Lγ_k − β) − L² Σ_k |∇γ_k|² cos(Lγ_k − β)
(smoothed over clusters). With |∇γ_k|² ≈ 2H_K / Z'(γ_k)², a typical zero has L²|∇γ_k|² ≈ 52 at t = 10⁴.
If the sensitivities do not prefer the aligned zeros, |tr H| is a multiple of |W̃| and a fixed η·α works. The
measured loss at η = 0.25/α (15–24 %) means |tr H| ≈ 15 α² |W*| ≈ 2.4 × 52 |W*|, the same at all three
heights. In the worst case (sensitive zeros all aligned) |tr H| could grow like n instead of |W*|, forcing
η² ≈ |W*|/n and losing a factor ≈ ¼ log log t in the bound; the loss would then grow like n/|W*|, which goes
from 2.2 to 2.7 over the tested range. Not seen. Ways to close it: (a) the
sensitivity-weighted alignment Σ_k |∇γ_k|² e^{iLγ_k} is itself a bounded-weight linear statistic, so the same
volume lemma bounds it, one level up; iterating trades the loss for an iterated logarithm, and a continuity
argument in the window length c (trivial for small c) may close it completely. (b) Accept the loss: the chain
then gives |S(N)| ≪ N log²N · log log N, still better than the known N log³N.

## 6. Status of the route to Lemma U*

1. Volume lemma: proved (§1).
2. (T), exponential tail of |W̃|² for random phases up to s ≈ 4K σ²: open. In the language of Basu–Dembo–
   Feldheim–Zeitouni (arXiv:1709.06760) this is exponential concentration at deviation εn with rate ≍ ε²n
   for ε up to ≈ √(K/n) ≈ (log t)^{−1/2}, i.e. their small-deviation regime, but for a Weyl sum of zeros of a
   process driven by K random phases (not Gaussian, not stationary, recurrent on the window scale).
   Numerically exponential to x = 7 (Round 35).
3. (S): jumps and fragile counting removed (§4); second-order condition open, met numerically (§2, §5).
