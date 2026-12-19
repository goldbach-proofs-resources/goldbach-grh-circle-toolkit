> **镜野诗缇SiTsk.、小王123 · 研究手稿 v1**　[目录](../../attempts/2026-12-16-triangle-log-saving-v1.md) · [来源与 MIT 许可](../../attribution.d/2026-12-16-triangle-log-saving-v1.md)　文中结论及证明状态为原稿记录，未经本库认证。

# Round 42: the weak version (a log-power saving) and what it reduces to (rs_piececorr.py)

2026-12-09, user: 继续 (go for the weak version).

## 1. The target

Round 21's proof carries a loss factor linearly: if 𝓕(x, T) ≤ C λ T log x, then |S(N)| ≪ λ N log²N. The
trivial bound is λ = log T (giving the known N log³N under RH). With the local-to-global lemma
(rs_local_global.md), a per-window bound

    NA_loc-weak:  ∫ e^{−2|τ|} |W_j(L+τ)|² dτ ≤ C n_j (log t_j)^{1−ε}

gives |S(N)| ≪ N (log N)^{3−ε}, which would be new. In the piece language of Round 40 (pieces of length
l/K ≈ 2.5c, m ≈ 0.8 c log K zeros each, PE = Σ_j |W_j|²), NA_loc-weak is, up to constants,

    PE ≤ C n m^{1−ε}   (trivial: PE ≤ n m; random: PE ≈ n),

i.e. on average over pieces the alignment fraction |W_j|/m_j is at most m^{−ε/2}.

## 2. Reduction

Volume lemma (rs_stability.md §1) with F = PE (or its smoothed version through W̃). Take Y = 4C n m^{1−ε}.

- Stability can be bought cheaply here. The cell needs volume ≥ e^{−M} with M below the tail exponent, and
  the tail exponent at level Y is expected to be of order K m^{1−ε}, so cells of half-width η = m^{−A} are
  affordable (cost A K log m ≪ K m^{1−ε}). On a cell of polynomial size, PẼ changes by at most
  (η²/6)|tr H| plus the effect of degenerate clusters; with typical sensitivities |tr H| ≈ K m² · 8α²/c' and
  PE* ≈ K m · m^{1−ε}, so η ≈ m^{−ε/2}/α suffices, and a worst-case count of degenerate clusters (each costs
  a condition on the phases) only changes the power A. This is a polynomial-loss argument, not yet written.
- What remains is a single large-deviation statement for random phases:

      (T_weak)  P(PE ≥ n m^{1−ε}) ≤ m^{−C K}   for some C larger than the cell cost A.

  If the K piece energies behaved like independent exponentials, the true value would be about
  e^{−K m^{1−ε}}, far below m^{−CK}. So (T_weak) needs the pieces to pay for alignment roughly separately,
  but with a great deal of slack: losing any power of m per piece in the exponent is allowed.

Equivalently (Markov): at least s ≈ K m^{−ε}/2 pieces must have |W_j|² ≥ m^{2−ε}/2, and (T_weak) follows if
for every set S of s pieces, log E exp((c/m) Σ_{j∈S} |W_j|²) ≤ s m^{1−2ε} (the trivial bound is c s m).

## 3. Data: no collective mode (random phases, c = 2, L = 2.3 log t)

| t | pieces | samples | corr(e_j, e_{j+d}), d = 1…20 | top eigenvalues of the correlation matrix | noise level | Var(Σe_j)/ΣVar(e_j) |
|---|---|---|---|---|---|---|
| 10⁴ | 40 | 3000 | within ±0.010 | 1.22, 1.21, 1.17, 1.16, 1.14 | 1.23 | 0.98 |
| 3·10⁴ | 69 | 1500 | within ±0.005 | 1.44, 1.43, 1.39, 1.36, 1.35 | 1.43 | 1.02 |

(e_j = |W_j|²/m_j; mean 1.00, variance 0.72–0.75.) The piece energies are uncorrelated and the spectrum is at
the level expected for independent pieces: there is no direction in phase space along which many pieces
become aligned together. This is necessary for (T_weak), not sufficient (it is a second-moment statement).

## 4. Why it is still not a proof

- In the phase coordinates φ_n the variables are independent, but every phase acts on every piece (the terms
  e^{i(θ − τ log n)} span the window), so piece events cannot be conditioned apart.
- In a localized basis of the bulk (Round 38 idea) each coordinate acts on a few pieces, but on the
  unimodular torus these coordinates are not independent.
- With free Gaussian coefficients the localized coordinates are independent Gaussians, but there the claim is
  false: a dominant pair of global terms (probability e^{−O(K)}) aligns everything (the needles of Round 34).
  The unimodular constraint is what forbids that domination (mean value theorem), and it is also what
  destroys the independence. A proof has to use both at once.

## 5. A model case worth proving first

Hybrid model: low terms n ≤ M unimodular (so they cannot dominate globally), bulk n > M given by independent
complex Gaussian coefficients in a localized basis with exponentially small tails. Plan:

1. Union bound over a net of the M low phases (cost e^{O(M log m)}, negligible for M = √K).
2. Given the low part, each piece depends (up to tails) on its own and its neighbours' local coefficients, so
   for pieces in a set S' with gaps of two pieces the events are independent and
   P(∩_{S'} E_j | low) = Π P(E_j | low).
3. Single-piece lemma: if the low part on the piece is not dominant (|f_low|² ≤ R·H_M on the piece), the three
   local Gaussians move the piece's zeros by ≈ 3 rad at frequency L, and strong alignment
   (|W_j|² ≥ m^{2−ε}/2) has conditional probability ≤ m^{−C}.

The gap: step 3 needs R = O(1), but then the pieces where the low part dominates are a constant fraction
(≤ 1/R by the mean value theorem), too many to bound trivially (affordable only up to a fraction m^{−ε}).
On those pieces the alignment is decided by the M low phases, i.e. by the same problem with √K parameters.
Recursing (M → √M → …) needs log log K levels; any constant lost per level becomes a power of log K, which is
exactly the margin the weak version has. So even the model case is open as it stands; it would need either a
recursion with losses 1 + o(1) per level or a direct argument for pieces dominated by few global terms.
It would in any case not yet cover ζ, which sits in the unimodular class.
