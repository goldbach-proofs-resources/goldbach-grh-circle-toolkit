> **Included verbatim as the source note for `theoremR-rev3.md`.** Written by a ProofMesh research session of JasperHuwww,
> 2026-12-24. Its status line and its "Not for posting" marker predate the checks. Where it differs from `theoremR-rev3.md`,
> that file wins: (i) is checked there; (ii) holds exactly as far as the Theorem G record (revision 3) does.

# Theorem R: the (ln N lnln N)² heuristic is a theorem in a random model (JasperHuwww, 2026-12-24)

Status: (i) [PROOF], self-checked. (ii) [PROOF modulo Prop G] (§2.1, 2026-12-25: reduction to the Theorem G proof, with every arithmetic input replaced by Chernoff). §3–§4 [INSTINCT]. Not for posting.

## 0. Literature check
- [LIT] van Doorn–Tao, arXiv 2512.01087 (v2), §1.3: "the current best bounds of log²N log log N ≪ ES_N ≪ N^{11/15}exp(O(log N/√(log log N)))",
  citing Konyagin [9]. No conjecture on the true order and no random model is given there. A quick web search found no random-model
  heuristic for ES_N either. So, as far as I can see, Theorem G improves the best lower bound known in 2025, and the guess
  ES_N ≍ (ln N lnln N)² is not stated in that paper. The literature check is NOT exhaustive.

## 1. The model
- For each odd prime q ≤ √(2N), let h_q : [1,N] → Z/q²Z be a uniformly random function. All values h_q(n) are independent over q
  and over n.
- A ⊆ [1,N] is RM-valid if h_q(a) + h_q(b) ≢ 0 (mod q²) for all odd q and all a, b ∈ A (a = b allowed). Let f_RM(N) be the largest
  size of an RM-valid set.
- In reality h_q(n) = n mod q², and validity at odd q means q² ∤ a+b. The model keeps the uniform marginals and the antipodal
  constraint. It replaces the arithmetic by independence: across elements (this breaks APs and other structured sets) and across
  primes (this removes the CRT-level limit).

## 2. Theorem R
(i) With probability 1 − o(1): f_RM(N) < (5.1 + o(1))·(ln N · lnln N)².
(ii) [SKETCH] With probability 1 − o(1): f_RM(N) ≫ (ln N · lnln N)².

**Lemma R1 (one prime).** Fix A with |A| = m, an odd prime q, Q = q², and P_q := P(A valid at q).
- (a) P_q ≤ 2^{(Q−1)/2}·((Q−1)/(2Q))^m < 2^{Q/2 − m}.
  Proof: h_q(A) is antipode-free and avoids 0, so it lies in one of the 2^{(Q−1)/2} maximal antipode-free sets. Each has
  (Q−1)/2 elements; take a union bound.
- (b) If Q ≥ m: P_q ≤ exp(−m²/(8Q)) + exp(−(ln 4 − 1)m/4) ≤ 2·exp(−0.0966·m²/Q).
  Proof:
  - Take m even (a valid set of size ≥ m contains a valid subset of any even size ≤ m). Split A = A₁ ⊔ A₂ with |A₁| = |A₂| = m/2.
    Let D = |h_q(A₁)|.
  - P(D ≤ m/4) ≤ C(Q, m/4)·(m/(4Q))^{m/2} ≤ (4eQ/m)^{m/4}(m/(4Q))^{m/2} = (e·m/(4Q))^{m/4} ≤ (e/4)^{m/4} for Q ≥ m.
  - Given h_q(A₁) with D > m/4, validity forces h_q(A₂) ∩ (−h_q(A₁)) = ∅. Its probability is (1 − D/Q)^{|A₂|} ≤ exp(−m²/(8Q)).
  - Finally, m²/(8Q) ≥ 0.0966·m²/Q, and 0.0966m ≥ 0.0966·m²/Q since Q ≥ m. ∎
- The events at different q are independent, so P(A valid) = ∏_q P_q.

**Proof of (i).**
- ln P(A valid) ≤ Σ_{3≤q<√m} −(m − q²/2) ln 2 + Σ_{√m≤q≤m}(ln 2 − 0.0966m²/q²)
  ≤ −(m ln 2/2)·π(√m) − 0.0966m²·Σ_{q≥√m, q≤m} q^{−2} + O(m)
  = −(0.693 + 0.193 + o(1))·m^{3/2}/ln m, using π(√m) ~ 2√m/ln m and Σ_{q≥√m} q^{−2} ~ 2/(√m ln m).
- First moment. P(some valid A with |A| = m) ≤ C(N,m)·max_A P(A valid) ≤ exp(m ln N − (0.886 + o(1))m^{3/2}/ln m).
- Put √m = K·ln N·lnln N. Then ln m = (2 + o(1))lnln N and m^{3/2}/ln m = (K/2 + o(1))·m ln N. So the exponent is
  m ln N·(1 − 0.443K + o(1)) → −∞ for K > 2.26.
- Any valid set of size ≥ m contains a valid m-subset. Hence f_RM(N) < (2.26)²(1 + o(1))(ln N lnln N)² w.h.p. ∎
- The only primes used are q ≤ m = polylog(N) ≤ √(2N).

**Sketch of (ii).** Run Theorem G's process in the model:
- random antipode-free halves B(q) at q < z₁, keeping n with h_q(n) ∈ B(q);
- then the double-kill greedy at q ≥ z₁.
Lemma F (Konyagin's Lemma 10) is replaced by Chernoff: every cell is defined by h-values, so the counts are sums of independent
indicators, and equidistribution holds at every level, even beyond any "CRT" scale. Lemmas A–E and Prop G go through verbatim.

### 2.1 Proof of (ii) as a reduction to the proof of Theorem G (added 2026-12-25) [PROOF modulo Prop G]
**Statement.** If the proof of Theorem G (lnln-doublekill.md §0–10 + lnln-propG.md) is correct, then (ii) holds with the same constant
c′δ₄/2. So (ii) is exactly as rigorous as Theorem G, which is still self-checked only.

**Method.** Run the same process in the model.
- Replace "n mod p²" by h_p(n) everywhere.
- S₂ = {n : h_p(n) ∈ B(p) for 2 < p < z₁}. As in the integers, the pick set requires h_q(n) ≠ 0 for every q ≥ z₁ (the analogue of
  "squarefree", §9 of lnln-doublekill).
- Cells are C = {(r_i, c_i)}, with D ∩ C = {n ∈ D : h_{r_i}(n) = c_i ∀i}.

The proof of Prop G is bookkeeping (exact one-step identities, Lemmas A–E, Rankin iteration, Freedman) on top of a short list of
arithmetic inputs. Each has a model counterpart that is no harder:

| Input in the integer proof | Where used | Model replacement |
|---|---|---|
| (I1) Konyagin's Lemma 10: E and Var of \|B_{d,l}(S₂)\| for d² ≤ N, (d, P(z₁)) = 1 | Lemma F, static L² deviations of all cells | Given the halves, \|D∩C\| ~ Bin(N, 2^{−t}γ/M_C)-type, with independent n. The relative variance is ≤ (E\|D∩C\|)^{−1} ≤ N^{−c′−2ε} for every cell up to M_max. No d² ≤ N restriction is needed (independence holds at every level, beyond any CRT scale). |
| (I2) Konyagin's Lemma 12 (static sup over classes) | Lemma E, sup_c \|ε\| | Chernoff + union bound over ≤ Σ_{q∈P_H} q² ≤ N^{2β} classes: sup relative deviation ≤ N^{−c′/3} w.h.p. |
| (I3) A class mod M has ≤ N/M + 1 elements of [1,N] | crude top bound; Lemma D max·mean bound for M_C q² > M_max and q ∈ P_B | A cell of modulus M has ≤ 2N/M + C log N elements w.h.p., uniformly over the N^{O(1)} cells (Chernoff). The +C log N replaces +1, so the term 4e^{s}2^{t}γ₁^{−1}·M_C/(Nq²) gains a factor log N. Summed over q it is ≤ log N·N^{δ₅+c′}·M_max/(N·Q₁) ≤ log N·N^{−2ε}/Q₁ = o(1): the log is absorbed by the N^{−2ε} slack in M_max. |
| (I4) O_x: y ≡ ±x mod q²q′² has ≤ 1 solution when q²q′² > 2N | Lemma A overlaps | Hierarchy pairs: the same cell bookkeeping (Y_C for C = {(q,±h_q(x)), (q′,±h_{q′}(x))}). Large pairs: for fixed x, the count is a sum of independent indicators over y with mean ≤ 4N·Σ_{qq′>√M_max}(qq′)^{−2} ≪ N^{(1+δ₅+c′+2ε)/2}. W.h.p. it is ≤ twice that plus log²N, uniformly in x. This is ≪ λ\|R_j\| ≈ N^{1−δ₅−c′+o(1)} since 3(δ₅+c′) + 2ε < 1. |
| (I5) Class 0 mod q² (multiples of q²) | §9 fix, Lemma C/E | Class {h_q = 0}, mass 1/q²: identical role. |
| (I6) mod 4, p = 2 | validity at 2 | Not needed (the model has odd q only). |
| (I7) Freedman, Markov over the halves | stopping time, conclusion | Purely probabilistic; unchanged. The extra randomness of h is independent of the halves and the picks. |

**Why nothing else changes.** Lemmas A–E use only exact identities for the uniform pick (P(x ∈ K_j | F_j) = |N^±(x)∩R_j|/|R_j|), the
cell decomposition, and inputs (I1)–(I5). The double-kill rule, the bias bound by Cauchy–Schwarz (Lemma C), the noise bound (Lemma D,
which uses the level-2 joint law of R, a quantity defined identically in the model) and the death bound (Lemma E) are statements
about the process given the static data. In the model the static data satisfy (I1)–(I4) with better exponents and with no
restriction to moduli ≤ N.

**Conclusion.** With probability 1 − o(1) over (h, halves, picks): f_RM(N) ≥ (c′δ₄/2 − o(1))(ln N lnln N)². Together with (i):
**f_RM(N) ≍ (ln N lnln N)² w.h.p.**, conditional only on the correctness of the Prop G bookkeeping.

## 3. What Theorem R says about the real problem [INSTINCT]
- In the generic random-like world the truth is (ln N lnln N)², and Theorem G attains it for the integers up to the constant. So
  the remaining question is entirely about **structured exceptional sets**: (ln N lnln N)² ≪ ES_N ≤ (log N)^{O(1)} would follow from
  "integers ≈ model for every A", which is exactly where the proofs break:
  1. **Independence across elements fails for structured A.** An AP-set has |A mod q²| = 1. In the model, P_q(A) is tiny for every
     A; for integers, validity of a fixed A is deterministic, and the first moment over m-sets equals the problem itself.
  2. **Independence across primes fails beyond CRT.** The relevant primes q ≤ √m have ∏q² = N^{Θ(lnln N)}.
- Heuristic tests of structured candidates (none beats the random-like order):
  - **Pure concentration** (A ⊂ r + M·Z with M = ∏_{q≤y}q², greedy above y): the room is N/M = Ne^{−2y}, and with y ≥ √m this gives
    m ≲ (¼ + o(1))(ln N)². Concentrating costs q^{−2} per prime against ½ for random halves, so it is always worse.
  - **Algebraic sets** B_J (n-th powers of primes ≡ 1 mod 2n, barriers.md): within B_J, only primes ≡ 1 (2n) constrain, and each
    kills a fraction n/q² of B_J. The kill rate equals the generic λ, while the base size is N^{1/n}. Heuristic size ≈
    (ln N lnln N/n)².
  - **Mixed** (halves at small primes, concentration or algebraic structure elsewhere): each prime's cost is at least ½ ≥ q^{−2}…
    no gain.
- **Refined conjecture [INSTINCT]: ES_N ≍ (ln N lnln N)².**

## 4. Correction to thmG-node-feedback.md item 5 [PROOF of the negative statements]
- (SQ) as stated there does **not** imply polylog. For concentrated A (|A mod q²| small at many q) the bound
  N^{1+o(1)}∏(1 − |A_q|/q²) is ≈ N and says nothing.
- The variant using classes "n mod q² ∈ A_q" is circular: T ⊇ A always, and for C_q = A_q the hypothesis is the problem itself.
- Combining (SQ) with passing to a dense class (a density increment) loses: m' = m/|A_q| drops faster than the budget
  ln N − c√m/ln m, unless |A_q| = O(1). Handling moderately concentrated sets (|A_q| ≈ q²/K) is the real gap.
- A correct conditional reduction needs an inverse statement:
  **(INV)** if A is valid with |A| = m ≥ C(ln N lnln N)², then for some modulus Q ≤ N^{1/2}, a fraction ≥ m^{−o(1)} of A lies in one
  class mod Q, with Q composed of primes at which A is "deficient".
  Iterating (INV) with the real first moment at CRT level might close. Not attempted yet.
