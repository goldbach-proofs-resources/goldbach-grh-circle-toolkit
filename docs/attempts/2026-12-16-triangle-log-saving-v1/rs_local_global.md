> **镜野诗缇SiTsk.、小王123 · 研究手稿 v1**　[目录](../../attempts/2026-12-16-triangle-log-saving-v1.md) · [来源与 MIT 许可](../../attribution.d/2026-12-16-triangle-log-saving-v1.md)　文中结论及证明状态为原稿记录，未经本库认证。

# Round 41: from windows to the task through Round 21 (local-to-global lemma)

2026-12-09, user: 你决定下一步怎么办. Decision: make the chain from the window lemma to the task rigorous
before attacking the core again (the chain already had one error, Round 37).

Finding: the bilinear bookkeeping of rs_chain.md is not needed. The energy form of Lemma U*, averaged over a
unit interval of frequencies, is a local form of hypothesis NA of Round 21 (conditional_theorem.md), and NA
already implies the task with a complete proof. The only new step is a local-to-global lemma.

## 1. Hypothesis NA_loc

Windows. Fix c ∈ [1, 4] and t₀ ≥ 10. Define t_{j+1} = t_j + l_j/2 with l_j = c√t_j, and smooth φ_j ≥ 0
supported in [t_j, t_j + l_j] with Σ_j φ_j(γ)² = 1 for γ ≥ t₀ + l₀ and |φ_j'| ≤ 8/l_j (possible because
consecutive windows overlap by half). n_j = l_j log(t_j/2π)/2π.

**NA_loc.** There are C₁, L₀ with, for every j and every L ≥ L₀,

    ∫_R e^{−2|τ|} |Σ_γ φ_j(γ) e^{i(L+τ)γ}|² dτ ≤ C₁ n_j.

(The weight e^{−2|τ|} averages over frequencies within about 1 of L, i.e. over ≈ l_j/2π cells.)

U* in energy form implies NA_loc: the window sum is band-limited in L at scale 1/l_j, so the weighted
L-integral is ≲ (2π/l_j) times the sum of |W_j|² over the ≈ l_j/2π cells near L (plus geometrically weighted
neighbouring unit intervals), and U* bounds that sum by C(K_j + l_j/2π) n_j; since 2πK_j/l_j = √(2π)/c, the
result is ≲ C(1 + √(2π)/c) n_j.

## 2. Lemma (NA_loc ⟹ NA)

Assume NA_loc. Then 𝓕(x, T) = Σ_{0<γ,γ'≤T} x^{i(γ−γ')} w(γ−γ'), w(u) = 4/(4+u²), satisfies
𝓕(x, T) ≤ C₂ T log T + C₃ for x ≥ e^{L₀}, T ≥ 2, with C₂ depending on C₁, c and C₃ on t₀. In particular NA
holds (T log T ≤ 2 T log x for T ≤ x²), so by the Theorem of conditional_theorem.md, RH and NA_loc imply
|S(N)| ≤ C N log²N.

Proof. Write a_γ = x^{iγ} for 0 < γ ≤ T and 0 otherwise, so 𝓕 = Σ_{γ,γ'} a_γ ā_{γ'} w(γ−γ') =
∫ e^{−2|τ|} |Σ_γ a_γ e^{iτγ}|² dτ ≥ 0. Zero counting (L1): N(t+h) − N(t) ≤ A(h + 1) log(t + 2).

(a) Low zeros. Split a = a⁻ + a⁺ at γ = t₁* := t₀ + l₀. By Cauchy–Schwarz for the positive form,
𝓕 ≤ 2𝓕(a⁻) + 2𝓕(a⁺), and 𝓕(a⁻) ≤ N(t₁*)² = C₃/2.

(b) Partition. For γ ≥ t₁*, a_γ = Σ_j φ_j(γ)² a_γ. Put b^{(j)}_γ = φ_j(γ) a_γ. Then
𝓕(a⁺) = Σ_j Σ_{γ,γ'} φ_j(γ)² a_γ ā_{γ'} w(γ−γ') = Σ_j 𝓕(b^{(j)}) + E, with
E = Σ_j Σ_{γ,γ'} φ_j(γ)(φ_j(γ) − φ_j(γ')) a_γ ā_{γ'} w(γ−γ').

(c) Full windows. If window j lies inside (0, T], NA_loc at L = log x gives 𝓕(b^{(j)}) ≤ C₁ n_j. The window
containing T (at most two windows, since they overlap by half) is cut sharply at T. For it use the
unconditional bound 𝓕(b) ≤ Σ_{γ,γ'∈J} w(γ−γ') ≤ |J| · max_γ Σ_{γ'} w(γ−γ') ≤ A' n_j log(T+2), J the
zeros of the window. Since n_j ≪ √T log T, this is ≪ √T log²T.

(d) The error E. |φ_j(γ) − φ_j(γ')| ≤ min(1, 8|γ−γ'|/l_j), and φ_j(γ) ≠ 0 only on window j. For fixed γ
in window j, Σ_{γ'} min(1, 8|γ−γ'|/l_j) w(γ−γ') ≤ A'' log(t_j) (log l_j)/l_j by zero counting in unit
intervals (the sum over |γ'−γ| ≤ l_j is ≤ (8/l_j) Σ 4|u|/(4+u²) ≪ (log t_j)(log l_j)/l_j, the rest ≤ Σ 4/u²
≪ log t_j / l_j). Window j has ≪ n_j ≍ l_j log t_j zeros, so it contributes ≪ (log t_j)² log l_j to |E|.
There are ≈ 4√T/c windows below T, hence |E| ≪ √T log³T.

(e) Sum. Σ_j n_j ≤ 2 N(T) + O(√T log T) (each height is covered by two windows). Hence
𝓕(x,T) ≤ C₃ + 2(2 C₁ N(T) + O(√T log³T)) ≤ C₂ T log T + C₃. ∎

## 2b. NA_loc for the real zeros (zeros_rs_10000.npy, c = 2, sin² window, L from log t to 4 log t)

| window | zeros | NA_loc ratio: mean / max over L | same zeros snapped to the lattice at L₀ = 2.3 log t |
|---|---|---|---|
| [2000, 2089] | 82 | 1.02 / 1.52 | 5.5 |
| [5000, 5141] | 151 | 1.00 / 1.54 | 6.5 |
| [9000, 9190] | 220 | 1.02 / 1.44 | 7.1 |

The real zeros satisfy NA_loc with C₁ ≈ 1.5 in this range; a fully aligned window gives a ratio growing like
log t, the trivial bound.

## 3. The chain now

RS class conjecture (energy form; rs_lemma.md, rs_local.md) ⟹ U* for ζ's windows (Riemann–Siegel
approximation plus Lipschitz stability of W̃, rs_stability.md §4) ⟹ NA_loc (§1) ⟹ NA (§2) ⟹ task
(conditional_theorem.md §7, complete). The second arrow is part of the proof of the conjecture; the last three
are rigorous (§2 here, Round 21 there).

## 4. What this says about the conjecture

NA_loc with a constant is stronger than NA: summed over windows it gives 𝓕(x, T) ≪ T log T for every
x ≥ e^{L₀}, i.e. Montgomery's F(α) bounded for all α ≥ 1 on average over windows, while NA allows F to grow
like α. So the conjecture in energy form contains an averaged upper bound in Montgomery's pair correlation
conjecture for all α ≥ 1, more than Goldston–Suriajaya's (29), which they call a new conjecture. Proving it
would prove much more than the task; it is at least as hard as that open problem. The Riemann–Siegel degrees
of freedom would be a new mechanism for it, not a shortcut past it.

## 5. With a compact kernel and conceded windows (Rounds 70, 72)

The kernel e^{−2|τ|} can be replaced by a smooth k ≥ 0 with k ≥ 1 on [0, log 2] and support in [−δ, log 2 + δ]
(rs_maier.md §28.1), and NA_loc can be asked only at the windows outside a Bragg set around the heights
c x^{1/m}, m ≥ 2: the proof of §2 goes through window by window, with the trivial bound on the conceded windows
(conditional_theorem.md §11, Lemma 7), and the conceded windows cost O(N log² N) in the task (Theorem B there).

The task itself is strictly weaker than NA (Round 25: alternating band directions keep the zeros aligned while
S stays small). Any argument that bounds each window separately proves NA_loc-strength statements, so a proof
of the task that avoids NA-strength input has to use how the directions of different height bands combine
(Conjecture D of Round 30).
