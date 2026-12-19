> **镜野诗缇SiTsk.、小王123 · 研究手稿 v1**　[目录](../../attempts/2026-12-16-triangle-log-saving-v1.md) · [来源与 MIT 许可](../../attribution.d/2026-12-16-triangle-log-saving-v1.md)　文中结论及证明状态为原稿记录，未经本库认证。

# Round 37: from the window lemma to the task (corrected bookkeeping)

2026-12-09, user: 那你做吧 (carry out the plan). Writing link 1 out showed that Round 33's count was too quick:
a bound for one frequency per window is not enough. This file gives the corrected reduction.

## 1. What the window lemma has to say

Notation: window I = [t_I, t_I + l_I], l_I = c√t_I, n_I ≈ l_I log(t_I/2π)/2π zeros, K_I = ⌊√(t_I/2π)⌋;
W_I(L) = Σ_{γ∈I} e^{iL(γ − t_I)}. A frequency cell of I is an interval of length 2π/l_I.

Lemma U* (target). For every window I with t_I ≥ t₀, every L-set {L_1, …, L_J} in [log 2, ∞) with one
frequency per cell, and every v ∈ C^J:

    |Σ_j v_j W_I(L_j)|² ≤ C (K_I + J) n_I Σ_j |v_j|².

J = 1 is Lemma U of Rounds 33–35. Taking v = the vector of values gives the energy form
Σ_j |W_I(L_j)|² ≤ C (K_I + J) n_I. The "+J" is needed: for random configurations Σ_j |W_I(L_j)|² ≈ J n_I.
The statement is about ζ's zeros; the Riemann–Siegel model with unimodular coefficients is the tool for
proving it, the remainder term belongs to that proof.

Why one frequency is not enough. Window I is paired with about √t partners, which look at it at different
frequencies. A per-frequency bound |W_I(L)|² ≤ C K n_I allows I to sit at that bound at every probed frequency
at once; then Σ_{I,I'} |c||W_I||W_{I'}| ≈ √(2π) F² d² ∫∫ (t+t')^{−3/2} dt dt' grows like √T. The energy bound
∫|W_I(L)|² dL ≲ n_I log t (zero counting) caps this at about log t probed frequencies per window, which still
gives (log N)^{5/2} after adversarial coordination between windows. The energy form of U* (excess over random
at most C K n_I in total) brings it to log².

## 2. The pair sum

From Rounds 8–9 (NOTES, Theorem A sketch) and barrier_theorem.md (E):

    S(N)/N = 2 Re Σ_{γ,γ'>0} c(γ,γ') e^{iΦ(γ,γ')} + O(log log N),
    |c| = √(2π) u^{−3/2} (1 + O(1/min(γ,γ'))) e^{−u/U},  u = γ + γ',  p = γ/u,
    Φ = u (log N − H(p)) − 3π/4,  H(p) = −p log p − (1−p) log(1−p).

∂Φ/∂γ = log a*, ∂Φ/∂γ' = log(N − a*), a* = Np. Hessian: Φ_γγ = γ'/(γu), Φ_γ'γ' = γ/(γ'u), Φ_γγ' = −1/u
(rank one, Φ is homogeneous of degree one). On I × I' the quadratic remainder is O(c²) for every pair of
windows, balanced or not ((γ−t)²γ'/(γu) ≤ c² t'/t, (γ'−t')²γ/(γ'u) ≤ c², cross term ≤ 2c²√(t'/t)).
Writing e^{iQ} as a Fourier integral in the two window variables turns the block into an average of
W_I(L + ξ) W_{I'}(L' + η) over |ξ| ≲ 1/l_I, |η| ≲ 1/l_{I'}, which U* covers (test functions living on one cell).
So, schematically,

    S(N)/N ≈ 2 Re Σ_{I,I'} c_{II'} W_I(L_{II'}) W_{I'}(L'_{II'}),  L_{II'} = log(N t/(t+t')), L'_{II'} = log(N t'/(t+t')).

## 3. The bilinear bound

Diagonal and neighbouring blocks (I' = I or adjacent): single-frequency U gives |c| C K n per window,
i.e. ≈ 0.13 C log T per dyadic band [T, 2T], O(C log² N) in total.

Off-diagonal: for each I put v_I = (c_{II'} W_{I'}(L'_{II'}))_{I'}; the sum is Σ_I ⟨v_I, X_I⟩ with
X_I = (W_I(L_{II'}))_{I'}. U* applies to window I with v_I fixed (v_I does not depend on I's zeros), so

    |Σ_I ⟨v_I, X_I⟩| ≤ Σ_I √(C(K_I+J_I) n_I) ‖v_I‖ ≤ (Σ_I C(K_I+J_I) n_I)^{1/2} (Σ_I ‖v_I‖²)^{1/2},

per pair of dyadic bands (I in [T,2T], I' in [S,2S], S ≤ T; S > T is symmetric). The second factor is the
energy form of U* for the partner windows, with the probing frequencies grouped into cells:
Σ_I ‖v_I‖² ≤ Σ_{I'} C(K_{I'}+J_{I'}) n_{I'} Ω_{I'}, Ω_{I'} = the largest total |c|² falling into one cell of I'.
As t runs over [T,2T] the frequency at which I' (height ≈ S) is probed moves by ≈ log 2, over ≈ 0.11 c√S
cells, so about 9√T/(c²√S) windows I share a cell and Ω ≈ 57 T^{−5/2}/(c²√S). With J ≲ K, n ≈ 0.32 c√t log t:

    Σ_{I∈[T,2T]} C(K+J) n ≈ 0.26 C T^{3/2} log T,
    Σ_{I'∈[S,2S]} C(K+J) n Ω ≈ 11 C S log S T^{−5/2} / c²,
    |P_{T,S}| ≲ (1.7 C / c) √(S/T) √(log S log T).

Σ over dyadic S ≤ T converges geometrically (≈ 3.4 × the S ≈ T term), so each band T gives O(C log T / c),
and the bands up to height N^{O(1)} give O(C log² N). Unbalanced pairs (S ≪ T) are the case where many
partners share one cell of the low window; the energy form handles them because the excess allowed per window
is a single C K n, not one per probe.

Result (conditional, sketch): Lemma U* for all windows with t ≥ t₀ ⟹ |S(N)| ≤ C' N log² N.

## 4. Points still to be written out

1. The pair formula with all error terms (Round 8–9 sketch: Cauchy tails, trivial zeros, constant terms).
2. The Fresnel step: the Fourier expansion of e^{iQ}, with the smooth partition into windows.
3. Low heights: windows with t < t₀ have O(1) zeros; their pairs with high windows enter the S-sum with
   trivial bounds on the low side and decay like √(S/T).
4. Frequencies: L_{II'} ranges over [log 2, log N + O(1)]. Below α = L/log(t/2π) < 1 the window sums are in
   Montgomery's range and the Landau bias at L = log p^k is l log p/(2π p^{k/2}), far below √(C K n).
   Pairs whose stationary point a* falls below 1 are boundary terms (Round 8's E(ρ,ρ')).
5. Heights above N: the zero sum runs to U = N^{O(1)} with weight e^{−u/U}; the band count stays O(log N).
6. Constants: c enters as 1/c in the bound and as c² in the Fresnel remainder; any fixed c ≥ 1 works.

Nothing here uses more than U*: the whole weight of the task sits in the window lemma.
