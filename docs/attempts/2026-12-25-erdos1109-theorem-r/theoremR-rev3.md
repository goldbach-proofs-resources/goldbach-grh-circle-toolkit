# Theorem R (random-hash model) — check of (i) and the reduction of (ii) to revision-3 G

Written 2026-12-25 by the main Claude session. This is a companion to
`thmR-randommodel.md` in this folder (the "source note").

> **Status.**
> - (i) was re-checked line by line here: correct as stated, constant 5.1.
> - (ii) is reduced to `theoremG-completion.md` (revision 3), with every arithmetic input replaced by a model input.
> - Not independently reviewed.

## 1. Part (i): f_RM(N) < (5.1 + o(1))(ln N lnln N)² w.h.p. — checked

**Lemma R1(a).**
- Validity at q forces h_q(a) ≠ 0 (from a + a, since Q = q² is odd) and h_q(a) ≠ −h_q(b).
- So h_q(A) lies in one of the 2^{(Q−1)/2} maximal antipode-free subsets of ℤ/Q ∖ {0} (not the units: h_q(a) may be a nonzero multiple of q), each of size (Q−1)/2.
- Union bound: P_q ≤ 2^{(Q−1)/2}((Q−1)/(2Q))^m. ✓

**Lemma R1(b)**, for Q ≥ m (m even, A = A₁ ⊔ A₂):
- P(|h_q(A₁)| ≤ m/4) ≤ C(Q, m/4)(m/(4Q))^{m/2} ≤ (em/(4Q))^{m/4} ≤ (e/4)^{m/4}. ✓
- Conditionally on D := |h_q(A₁)| > m/4, the m/2 independent values h_q(A₂) avoid −h_q(A₁) with probability (1 − D/Q)^{m/2} ≤ e^{−m²/(8Q)}. ✓
- (e/4)^{m/4} = e^{−0.0966m} ≤ e^{−0.0966m²/Q} because Q ≥ m. Also m²/(8Q) ≥ 0.0966m²/Q. ✓

**Independence over q** holds by the model. ✓

**Prime sum.**
- For q < √m the note uses m − q²/2 ≥ m/2. This is valid but lossy.
- So ln P(A valid) ≤ −(ln 2/2)·m·π(√m) − 0.0966m²Σ_{√m≤q≤m} q^{−2} + O(m/ln m).
- By K2 this is −(0.693 + 0.193 + o(1))m^{3/2}/ln m. ✓

**First moment.**
- C(N, m) ≤ e^{m ln N}. With √m = K ln N lnln N, m^{3/2}/ln m = (K/2 + o(1))m ln N.
- So the exponent is m ln N(1 − 0.443K + o(1)), which → −∞ for K > 2.258. Then K² = 5.10. ✓
- Only primes q ≤ m = polylog N are used, and all of them are ≤ √(2N). ✓

**Free improvement (optional).**
- Keep the full sum: Σ_{q<√m}(m − q²/2)ln 2 = (2 − 1/3 + o(1))·ln 2·m^{3/2}/ln m, using Σ_{q<x}q² ~ x³/(3 ln x).
- The total becomes (1.155 + 0.193)m^{3/2}/ln m, so K > 1.484 and the constant improves to **K² ≈ 2.20**.
- A numerical check of the prime sums (m up to 10⁷) gives 0.96 and 1.52 at finite m, settling toward the asymptotic 0.886 and
  1.348 (not monotone; only the limit matters). The script's third column (≈ 1.62) shows a further valid gain from applying (a)
  also for √m ≤ q < √(2m). Script: `r_prime_sums.py` in this folder.

## 2. Part (ii): f_RM(N) ≫ (ln N lnln N)² w.h.p. — reduction to revision 3

**Model process.** This is `theoremG-completion.md`'s construction with "n mod q²" replaced by h_q(n). Write P₁, P_H, P_B with the revision-3 parameters (completion §9: β = 0.1, Y = N^{0.035}, κ = 0.045), with every prime odd and ≤ √(2N).
- S₁ := {n ≤ N : h_p(n) ≠ 0 for p ∈ P₁} and D := {n ∈ S₁ : h_p(n) ∈ B(p) for p ∈ P₁}. The halves B(p) are as before. There is no
  mod-4 condition; the model has no p = 2.
- Step 0: delete n with h_q(n) = 0 for some q ∈ P_H.
- Greedy: a uniform in R_j; kill y with h_q(y) = ±h_q(a) for some q ∈ P_H ∪ P_B.
- Output: the picks a with h_q(a) ≠ 0 for every q ∈ P_B. By the expected-count bound in the table below (row M8), w.h.p. no pick is
  discarded.

**Validity (deterministic, as Lemma 2.1).** Take picks a_i, a_j with i < j and an odd prime q ≤ √(2N).
- q ∈ P₁: h(a_i) and h(a_j) both lie in B(q), which is antipode-free and nonzero, so h(a_i) + h(a_j) ≠ 0.
- q ≥ z₁: a_j survived a_i's kill, so h_q(a_j) ≠ ±h_q(a_i).
- The diagonal a + a: 2h_q(a) ≠ 0 ⇔ h_q(a) ≠ 0. This holds on P₁ (B(p) ∌ 0), on P_H (step 0) and on P_B (output rule).

**Every arithmetic input of revision 3 and its model replacement.** In each line, "w.h.p." means simultaneously over a polynomial
family of events, via Chernoff and a union bound.

| # | input in revision 3 | where | model replacement |
|---|---|---|---|
| M1 | K1 (Konyagin Lemma 10): Var|D ∩ C| ≤ C_ε2^{−t}N^{1+ε}/M_C for M_C ≤ N, uniform in the class | Lemma O.1 small part, Φ₀(C), static sups | Given the halves, the indicators 1{n ∈ D ∩ C} are independent over n with probability π_C = ∏_{P₁}((1 − p^{−2})/2)·M_C^{−1}. So **d₀(C) = Nπ_C exactly (ξ_C ≡ 0)** and Var ≤ d₀. The relative variance ≤ 2^tM_C/(γ′N) is the K1 bound without the N^ε, valid for **every** modulus. |
| M2 | Konyagin Lemma 8 (sieve error O(N^ε)), giving ξ_V in Lemma O.1 | completion §5 | ξ_V ≡ 0. |
| M3 | Konyagin (6.30), concentration of |D| | Lemma 4.1(a), (S_st) | Chernoff: |D| = (1 ± N^{−1/3})d₀(∅) w.h.p. |
| M4 | static sups |D ∩ (V,b)| ≤ 2d₀ for M_V ≤ N^{0.38} | per-class factor F_V ≤ 8N^{c″} | Chernoff with mean ≥ N^{0.6}, union over ≤ N^{0.57} cells. |
| M5 | class count #{n ≤ N : n ≡ b (M)} ≤ N/M + 1 | Lemma B(ii), Lemma O.1 large part, big-prime bound (D8); also Lemma 4.1(a)–(b) (terminal bound B₀, big-prime part), the pathwise F_V ≤ 2N^a, and |R₀| | #{n ≤ N : h_V(n) = b} ≤ 2N/M_V + C ln N, w.h.p. for all (V, b) with M_V ≤ N^{1.2}. That is ≤ N^{1.8} cells: minimal segments have M_{V′} ≤ XQ₁² ≤ N^{1.2}, and big-prime cells (q, c) have M ≤ 2N. The extra ln N is absorbed by margins b1 (0.38), o1 (0.028) and the D8 sum Σ_{q≤√(2N)} C ln N/|R| = N^{a−1/2+o(1)}. |
| M6 | Lemma B(i): |P(y,a)| ≤ 2L/ln z₁ + 2 via ∏_{P±} q² | (y ± a) < 2N | Lemma B, Lemma S, Lemma O.1 (|P₀(n)|) | For fixed y ≠ a, |P(y,a)| is a sum of independent Bernoulli variables with Σ p_q ≤ 2λ. So P(|P(y,a)| ≥ r) ≤ (2λ)^r (a first-moment bound, not Chernoff). Taking r = 3L/ln(1/(2λ)), a union over N² pairs fails with probability ≤ N^{−1}, so |P(y,a)| ≤ 3L/ln z₁ w.h.p. That is still N^{o(1)} subsets. The same holds for P₀(n) = {q : h_q(n) = 0} (union over N). Both are static events in (h, halves), so the adaptivity of the picks is irrelevant. |
| M7 | the alive-class structure mod q² (nonzero, closed under ±, no fixed points) and n_q deterministic | §2.1, Lemma 3.1′, Hoeffding (O.2), (S0′), κ_V | Identical: the kill rule acts on h_q-values in ℤ/q², and a ∈ R_j has alive h_q(a). |
| M8 | squarefree picks: expected number of picks with q² | a for some q ∈ P_B is ≤ kN^{a−β} | O1-closure §1 | Expected number of picks with h_q(a) = 0 for some q ∈ P_B ≤ k·Σ_{q∈P_B}(2N/q² + C ln N)/|R| ≤ kN^{a−β+o(1)} → 0, using M5. |
| M9 | K2 (PNT, Mertens) | Rankin sums, k, 2^t | Unchanged: the model primes are the real primes. |
| M10 | Markov, Cauchy–Schwarz, inclusion–exclusion, Lemma 7.2 | everywhere | Unchanged (purely probabilistic or combinatorial). |

**Why nothing else changes.**
- Revision 3's dynamic analysis is pathwise given the static data (the halves, and here also h): the stopping time, the
  potentials, Lemma 5.1, bias, noise, recursion, Lemma 7.2 and closure.
- That analysis uses the static data only through M1–M8.
- The potentials Φ are expectations over all the randomness (h, halves, picks). Φ₀ is computed exactly by M1.
- The static events — (S_st) and the w.h.p. events of M5 and M6 — become clauses of τ at time 0, exactly as (S_st) in completion
  §9, and their failure probabilities are added to the closure sum.

**Conclusion.** If `theoremG-completion.md` is correct, then w.h.p. f_RM(N) ≥ (c′δ₄/2 + o(1))(ln N lnln N)². Together with (i):
**f_RM(N) ≍ (ln N lnln N)² w.h.p., conditional on revision 3** (which has only been checked by same-session subagents), with constants between 1.25·10⁻⁴ and 5.1 (about 2.2 after the improvement above).

**Caveat (unchanged from the source note).** The model removes both kinds of arithmetic structure: APs across elements, and CRT
across primes. Theorem R is evidence about the true order of ES_N, not a statement about the integers.

## 3. Review log

**R-review** (independent subagent referee, 2026-12-25): no FATAL or GAP findings.
- It checked (i) completely, including the constant 5.1 and the improvement to ≈ 2.20.
- It searched all three revision-3 files for integer facts and confirmed that each has a model replacement.
- It confirmed that adaptivity is harmless.

| # | severity | finding | status |
|---|---|---|---|
| 1 | MINOR | R1(a) said (ℤ/Q)^× instead of ℤ/Q ∖ {0} | fixed |
| 2 | MINOR | M5 "where" column incomplete (Lemma 4.1(a)–(b), pathwise F_V, |R₀|) | fixed; all moduli ≤ M_max, so the same event covers them |
| 3 | MINOR | parameters cited from the merged file (β = 0.08) instead of completion §9 | fixed |
| 4 | MINOR | M6 is a first-moment bound, and only o(1)-small at the stated r | fixed: r = 3L/ln(1/(2λ)) gives N^{−1} |
| 5 | MINOR | numerics are not monotone; further gain from (a) on [√m, √(2m)) | noted |
| 6 | MINOR | the source note is stale (points to the old notes); the R(ii) conclusion must stay conditional on revision 3 | conclusion made conditional; the source note is not edited here |

Verdict: (i) is correct. The reduction of (ii) is sound, so (ii) is exactly as reliable as revision 3.
