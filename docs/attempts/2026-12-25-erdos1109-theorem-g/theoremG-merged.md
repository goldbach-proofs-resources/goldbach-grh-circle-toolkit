# Theorem G for Erdős #1109: merged write-up with the repaired closure

Written 2026-12-25 by a Claude session (the main Goldbach session) from the ProofMesh notes `lnln-doublekill.md` and
`lnln-propG.md` (JasperHuwww's ProofMesh sessions, 2026-12-24; not included in this record), plus the repair note `propG-repair.md` (same folder as this file).
It supersedes `propG-repair.md`.

> **Revision 3 (2026-12-25): read `theoremG-completion.md` first.** It verifies K1 against Konyagin's text, writes out the
> recursion, Lemma 3.1, step 0, the beyond estimate and the closures, and repairs defect D8 (big-prime noise in large cells).
> The final parameters are β = 0.1 and Y = N^{0.035}. Where that file and this one disagree, that file wins.
>
> **Status — read first (revision 2, 2026-12-25).**
> - Revision 1 left one open item, O1 (§9): a variance bound for the overlap part of the kill fraction.
> - `O1-closure.md` (same folder) now proposes a closure. On the way it found **defect D7**: Lemma 5.4 below is false at class 0.
>   D7 is repaired by a construction change, "step 0", and by replacing (S0) with a per-class condition (S0′). The other parameter
>   changes are Q₀/β₀ retired, Y = N^{0.045}, and M_top = N^{1−3a−5ε}.
> - **Where O1-closure.md overrides this file:** §1, §2 (step 0), §4 (S0), Lemmas 5.4 and 5.5, §8 (S0) and Lemma 2.3, and §9.
> - With that note, **the argument is complete apart from the external inputs K1 and K2. It is unchecked.** Nobody else has read
>   either document. Several revisions in a row each found a new defect (D1–D7, §10), so a careful independent check is essential
>   before anyone relies on it.
> - The companion Lean file checks only the deterministic and bookkeeping parts (§11).

## 0. Statement and external inputs

f(N) := max{|A| : A ⊆ [1,N], a + a′ squarefree for all a, a′ ∈ A, including a = a′}.

**Theorem G (claimed; conditional on O1).** f(N) ≥ (c′δ₄/2 − o(1))(ln N · lnln N)², with δ₄ = 0.0289 and c′ = 0.3δ₄. That is,
f(N) ≥ (1.25·10⁻⁴ − o(1))(ln N lnln N)².

The best published lower bound is Konyagin's 2004 bound, (ln N)² lnln N. van Doorn–Tao (arXiv 2512.01087, §1.3) still cite it.

**External inputs. Checkers should verify these against the sources.**
- **K1 (Konyagin, Izv. Math. 68:3 (2004), §6, Lemma 10 and (6.8)).** Let S₂ be the random-halves set of §2. For every squarefree d
  whose prime factors are all ≥ z₁, with d² ≤ N, and every residue l mod d²:
  Var_B |S₂ ∩ {n ≡ l (d²)}| ≤ C_ε·2^{−t}N^{1+ε}/d².
  - We use it for every l, **including l ≡ 0 modulo some q² with q | d**.
  - The ProofMesh notes say Lemma 10 is uniform in l. That must be checked in the source.
  - The mean is computed directly in §3, so (6.8) itself is not needed.
- **K2 (prime number theorem, with Mertens-type sums).**
  - π(x) ~ x/ln x.
  - Σ_{q≥z} q^{−s} ~ z^{1−s}/((s−1)ln z) for fixed s > 1.
  - Σ_{z≤q≤y} 1/q = ln(ln y/ln z) + o(1).
- Everything else is elementary: Markov's inequality, Cauchy–Schwarz, CRT, and inclusion–exclusion.

## 1. Parameters

Throughout, N → ∞, L = ln N, ℓℓ = lnln N, and ε = 10⁻³. "polylog" means (ln N)^{O(1)}.

| symbol | value | role |
|---|---|---|
| z₁ | δ₄ L ℓℓ, δ₄ = 0.0289 | primes below z₁ are handled by random halves |
| P₁, t | odd primes < z₁; t = |P₁| | 2^t = N^{δ₅+o(1)}, δ₅ = δ₄ ln 2 ≈ 0.02003 (K2) |
| Q₀ | N^{β₀}, β₀ = 0.015 | per-prime stopping caps apply for q ≤ Q₀ |
| Q₁ | N^{β}, β = 0.08 | P_H = [z₁, Q₁] are the cell primes; P_B = (Q₁, √(2N)] are the big primes |
| λ | Σ_{q≥z₁} q^{−2} = (1+o(1))/(z₁ ln z₁) | per-step kill mass is about 2λ |
| s, k | s = c′L, c′ = 0.3δ₄; k = ⌊s/(2λ)⌋ | number of greedy steps |
| c″, a | c″ = c′/0.69 ≈ 0.01257; a = δ₅ + c″ ≈ 0.0326 | |R_j| ≥ N^{1−a−o(1)} before τ |
| M_max, M_top | N^{1−a−2ε}; N^{1−a−(2/3)(a+c″)−3ε} ≈ N^{0.934} | largest cells with many elements; top of the Rankin range |
| ρ | (log_N M_top)/2 − 2a ≈ 0.402 | Rankin gain |
| κ | 0.045 | stopping thresholds are N^{−κ} |

All exponent constraints are checked by `params_check.py`. The smallest margin is 0.0075, for c1 (κ/2 − β₀).

Two facts used repeatedly:
- k = (c′δ₄/2 + o(1))(Lℓℓ)², since ln z₁ ~ ℓℓ.
- **Class budget:** 2k/z₁² → c′/δ₄ = 0.3.

## 2. The construction and its validity

**Halves.**
- S₁ := {n ≤ N : n ≡ 1 (mod 4), p² ∤ n for all p ∈ P₁}.
- For each p ∈ P₁, independently, B(p) picks one element uniformly from each antipodal pair {c, −c} of nonzero classes mod p². This
  is possible because p is odd, so c ≢ −c for c ≢ 0.
- D := S₂ := {n ∈ S₁ : n mod p² ∈ B(p) for all p ∈ P₁}.

**Greedy.**
- R₀ := D. At step j < k, if R_j = ∅ stop (failure). Otherwise draw a_j uniformly from R_j and put
  K_j := {x ∈ R_j : ∃ q ∈ P_H ∪ P_B, x ≡ a_j or x ≡ −a_j (mod q²)} and R_{j+1} := R_j \ K_j.
- Output A′ := {a_j : a_j squarefree}.
- [Change from the notes: picks are NOT restricted to squarefree elements. This removes the "SF-law" term entirely.]

**Lemma 2.1 (validity; deterministic; formalised in the Lean file).** For i < j: a_i ≠ a_j, and a_i + a_j is squarefree. If a_i is
squarefree, then 2a_i is squarefree. Hence A′ is admissible.

*Proof.*
- a_i ∈ K_i, and a_j ∈ R_j ⊆ R_{i+1} = R_i \ K_i. So a_j ≠ a_i, and a_j ≢ ±a_i (mod q²) for every q ∈ P_H ∪ P_B.
- Take a prime p.
  - p = 2: a_i + a_j ≡ 2 (mod 4).
  - p ∈ P₁: if p² | a_i + a_j, the classes a_i and a_j = −a_i mod p² both lie in B(p). They are nonzero, so this contradicts B(p)
    being antipode-free.
  - z₁ ≤ p ≤ √(2N): then p ∈ P_H ∪ P_B, so p² ∤ a_i + a_j by the first point.
  - p > √(2N): p² > 2N ≥ a_i + a_j.
- For 2a_i with a_i squarefree: a_i is odd, so 4 ∤ 2a_i, and for odd p, p² | 2a_i ⇔ p² | a_i. ∎

**Lemma 2.2 (class budget).** For q ≥ z₁, at most 2j < 2k classes mod q² have been killed by time j. So
n_q(j) := #alive classes ≥ q² − 2k ≥ 0.69q² for large N. Here a class c is alive iff c ∉ ±{a_i mod q² : i < j}.

**Lemma 2.3 (discards).** With probability 1 − o(1), #{j < k : a_j not squarefree} ≤ s·ℓℓ = o(k). *(Proved in §8.)*

**Main Proposition (conditional on O1).** With probability 1 − o(1): R_j ≠ ∅ for all j < k, and Lemma 2.3 holds. Then
|A′| ≥ k − sℓℓ, which gives Theorem G.

## 3. Cells, predictions, deviations

**Cells.**
- A cell is C = ((r₁,c₁), …, (r_ℓ,c_ℓ)) with distinct r_i ∈ P_H and c_i ∈ ℤ/r_i². Write P_C = {r_i} and M_C = ∏ r_i². C also denotes
  the set {x ≤ N : x ≡ c_i (mod r_i²) for all i}.
- The empty cell ∅ (ℓ = 0) is allowed, with M_∅ = 1. Its set is [1,N].
- Y_C(j) := |R_j ∩ C|. C is alive at j iff every c_i is alive mod r_i².

**Static expectation.**
- d₀(C) := E_B|D ∩ C| = 2^{−t}|S₁ ∩ C|. This holds exactly, because each n ∈ S₁ lies in S₂ with probability 2^{−t}, independently of
  the cell condition (CRT).
- By inclusion–exclusion over d | ∏P₁, |S₁ ∩ C| = γ₁N/M_C + O(2^t) uniformly in the classes, with γ₁ = ¼∏_{p∈P₁}(1 − p^{−2}).
- So for M_C ≤ M_max: d₀(C) = (2^{−t}γ₁N/M_C)(1 + ξ_C), with |ξ_C| ≤ N^{δ₅}M_C/(γ₁N) ≤ N^{−c″−ε}.

**Pick law and kill quantities at step j** (everything below is F_j-measurable).
- μ is uniform on R_j. μ_Q is its law modulo M_Q = ∏_{q∈Q}q², for a finite set Q of primes.
- For a cell C and a pick a, let P′ := (P_H ∪ P_B) \ P_C and define the **extended kill fraction**
  x̃_C(a) := |{y ∈ R_j ∩ C : ∃ q ∈ P′, y ≡ ±a (mod q²)}| / Y_C.
  It is defined for every a ∈ R_j. If C survives the step, the true kill fraction equals x̃_C(a).
- C dies at the step iff a ∈ Dth(C) := R_j ∩ ⋃_i (±c_i mod r_i²). Then all of C ∩ R_j is killed. Put h_C := μ(Dth(C)).
- m_C := E_μ x̃_R^{(P′)}, the expected kill fraction of R itself using only the primes in P′.

**Prediction (deterministic one-step; this replaces the |R|-normalised prediction of the notes).**
- Ŷ_C(0) := d₀(C) and Ŷ_C(j+1) := Ŷ_C(j)(1 − m_C(j)).
- The deviation is A_C(j) := Y_C(j)/Ŷ_C(j) − 1 while C is alive.
- On survival: 1 + A_C(j+1) = (1 + A_C)(1 − x̃_C(a))/(1 − m_C). This holds **exactly**.
- For C = ∅ we have x̃_∅ = x_R, so A_∅ is a martingale with zero drift exactly: |R_j| = R̂_j(1 + A_∅), where R̂_j := |D|·∏(1 − m_∅).

**Level-Q laws.**
- For a set Q of primes in P_H and a product class b, (Q,b) is a cell.
- Its predicted share of R is Ŷ_{(Q,b)}/R̂ = ν_Q(1 + ξ_{(Q,b)})/n_Q, where n_Q := ∏_{q∈Q} n_q and
  ν_Q := n_Q(d₀(Q)/|D|)∏_i(1 − m_Q(i))/(1 − m_∅(i)) does not depend on b.
- Hence n_Qμ_Q(b) = ν_Q X_b/(1 + A_∅), with X_b := (1 + ξ_{(Q,b)})(1 + A_{(Q,b)}).
- Summing over the alive classes gives avg_b ν_Q X_b = 1 + A_∅ exactly.
- **Lemma 3.1.** Before τ, |ν_Q − 1| ≤ |Q|·L^{−1} for |Q| ≤ L.
  - Proof: ν_q is a product of factors n_q(i+1)/n_q(i) and (1 − m_q)/(1 − m_∅) ≈ 1 + κ_q(R).
  - E[n_q(i+1) − n_q(i) | F_i] = −Σ_{c alive}g_q(c), with g_q(c) := μ_q(c) + μ_q(−c) for c ≠ 0 and g_q(0) := μ_q(0). Also
    κ_q(R) = Σ_c μ_q(c)g_q(c). The drift difference is Σ_c(μ_q(c) − 1/n_q)g_q(c) ≤ 2Ũ_q/n_q, and its total over k steps is
    ≤ 2kV/n_q, which is ≤ L^{−2} by (S1).
  - The martingale part of n_q has variance ≤ 2k, so it is ≤ √(2k)·ℓℓ ≪ q²L^{−2} with probability 1 − o(L^{−1}).
- **Division-free deviation measures** (R's side):
  - Ũ^{(Q)} := avg_{b alive}(X_b − 1)² ≤ 2 avg_b(A_{(Q,b)}² + ξ²(1 + A_{(Q,b)})²).
  - α_Q(b) := n_Qμ_Q(b) − 1.
  - The level-(I,Q) interaction β_{I,Q} := α_{I∪Q} − α_I − α_Q − α_Iα_Q, and Ũ_β(I,Q) := avg_{c,b} β_{I,Q}².
  - The interaction is division-free, because μ_{I∪Q} = π_Iπ_Q(1 + α_{I∪Q}) and μ_I ⊗ μ_Q = π_Iπ_Q(1 + α_I)(1 + α_Q), where π is the
    uniform law on alive classes.

**Lemma 3.2 (sub-cell decomposition).** For C alive, q ∉ P_C and c alive mod q², put E_{C,c} := n_q(1 + A_C)(ρ_{C,q}(c) − 1/n_q),
where ρ_{C,q}(c) := Y_{C∪(q,c)}/Y_C. Then Σ_c E_{C,c} = 0, and
  Σ_c E_{C,c}² ≤ 2ν²·Σ_c (A_{C∪(q,c)}² + ξ_{C∪(q,c)}²(1 + A_{C∪(q,c)})²), with ν ≤ 1.1.

*Proof.* The ratio Ŷ_{C∪(q,c)}/Ŷ_C equals ν(1 + ξ_{C∪(q,c)})/n_q, with ν independent of c. Write
X_c := ν(1 + ξ)(1 + A_{C∪(q,c)}); then E_{C,c} = X_c − avg_{c′}X_{c′}. Use Σ(X_c − X̄)² ≤ Σ(X_c − ν)². ∎

The same holds for multi-prime sub-cells C ∪ (Q,b), with n_Q in place of n_q.

## 4. Stopping time and a priori bounds

τ is the first j < k at which any of the following fails (τ := k if none fails):
- **(S0)** max_{q ≤ Q₀} Ũ_q ≤ N^{−κ};
- **(S1)** 𝒱 := Σ_{Q ⊆ P_H, Q ≠ ∅, M_Q ≤ M_max} 2^{|Q|}n_Q^{−1}Ũ^{(Q)} ≤ λN^{−κ};
- **(S2)** 𝒲 := Σ_{I,Q} 2^{|I|+|Q|}n_I^{−1}n_Q^{−1}Ũ_β(I,Q) ≤ λ²N^{−κ}, over disjoint nonempty I, Q ⊆ P_H with M_IM_Q ≤ M_max;
- **(S3)** |A_∅| ≤ ½.

All four are F_j-measurable, so τ is a stopping time. Potentials are defined with the stopped process:
Φ_j(C) := E[A_C(j∧τ)²·1{C alive at j∧τ}] and Φ*(C) := max_{j≤k}Φ_j(C).

**Lemma 4.1 (a priori bounds before τ).**
- (a) |R_j| ≥ ½R̂_j ≥ ½|D|e^{−(1+o(1))S}, with S ≤ s/0.69(1 + o(1)).
  - Proof: m_∅ ≤ Σ_q κ_q(R). Also κ_q(R) ≤ 2Σ_c μ_q(c)² = 2(1 + α-variance)/n_q ≤ 2(1 + 2Ũ_q)/n_q, and the Ũ terms are negligible by
    (S1). Big primes contribute ≤ N^{a−β}. Then use (S3).
  - Consequently |D| = N^{1−δ₅+o(1)} with probability 1 − o(1) by K1, and |R_j| ≥ N^{1−a−o(1)}.
- (b) Crude bound: 1 + A_C ≤ (N/M_C + 1)/Ŷ_C ≤ 3N^{a+o(1)}(1 + M_C/N). So A_C² ≤ 9N^{2a+o(1)} for M_C ≤ N.
- (c) **Per-class factor.** F_q := max_c n_qμ_q(c) satisfies:
  - F_q ≤ 1 + 3N^{β₀−κ/2} for q ≤ Q₀, by (S0): |X_c − 1| ≤ √(n_qŨ_q).
  - F_q ≤ 3N^{c″+o(1)} for Q₀ < q ≤ Q₁. Use the static sup |D ∩ (q,c)| ≤ 2d₀(q), which holds w.h.p. by K1, Markov and a union over
    ≤ N^{3β} level-1 cells (cost N^{δ₅+5β−1+ε} → 0). Then apply (a).
  - The same static sup holds for level-2 cells with primes ≤ Q₁ (cost N^{δ₅+10β−1} → 0, constraint c7).
- (d) **Big primes, pathwise.**
  - x_C^B(a) := (fraction of C killed via P_B) ≤ Σ_{q>Q₁} 2(N/(M_Cq²) + 1)/Y_C ≤ N^{a−β+o(1)} + M_CN^{a−1/2+o(1)}.
  - E_μ x_C^B ≤ 2 max_b μ_q-type counts ≤ Σ_{q>Q₁} 2(N/q² + 1)/|R| ≤ N^{a−β+o(1)}.
  - For M_C ≤ Q₁⁴, the first bound is ≤ 2N^{a−β+o(1)} (constraint c4).

## 5. One step

Fix j < τ, F_j, and an alive cell C with M_C ≤ M_top. Write p(a) := (x̃_C(a) − m_C)/(1 − m_C) and Δ(a) := −(1 + A_C)p(a). Then:

**Lemma 5.1 (survival without normalising).**
E[A′²·1{alive′} | F_j] = Σ_{a∉Dth} μ(a)(A + Δ(a))² ≤ A² + 2A·Σ_{a∉Dth}μΔ + Σ_{all a}μΔ².
Also Σ_{a∉Dth}μΔ = −(1 + A)[𝔅 − 𝔇], where:
- 𝔅 := E_μ x̃_C − m_C is the **bias**;
- 𝔇 := Σ_{a∈Dth}μ(a)(x̃_C(a) − m_C) is the **death-set term**.

And Σ_a μΔ² = (1 + A)²(Var_μ x̃_C + 𝔅²)/(1 − m_C)².

*Proof.* On survival, A′ = A + Δ(a). The extension to a ∈ Dth adds nonnegative terms. ∎

Split the primes in P′ into H′ := P′ ∩ P_H and P_B. Then x̃_C = x̃_C^{H′} + θ·x_C^B with θ(a) ∈ [0,1]. Inclusion–exclusion over H′ is
exact:
  x̃_C^{H′}(a) = Σ_{∅≠Q⊆H′} (−1)^{|Q|+1}F_Q(a),
  F_Q(a) := |{y ∈ C ∩ R : y ≡ ±a (mod q²) for all q ∈ Q}|/Y_C = Σ_{c} ρ_{C,Q}(c)·1{a mod M_Q ∈ S(c)},
where S(c) = {b : b_q ≡ ±c_q for all q}. Terms with M_Q > 2N vanish except for the diagonal a = y, which contributes identically to C
and to R. Depth |Q| ≥ 2 terms are the **overlaps**.

**Lemma 5.2 (bias, product form at every depth).**
- 𝔅 = Σ_Q(−1)^{|Q|+1}𝔅_Q + 𝔅^B, with 𝔅_Q := Σ_c(ρ_{C,Q}(c) − μ_Q(c))·(G_Q(c) − Ḡ_Q), where G_Q(c) := μ_Q(S(c)) and Ḡ_Q is any constant.
  This holds because Σ_c ρ_{C,Q} = Σ_c μ_Q = 1 over alive product classes.
- Choose Ḡ_Q := 2^{|Q|}ν_Q/(n_Q(1 + A_∅)). By §3, G_Q(c) − Ḡ_Q = (ν_Q/(n_Q(1 + A_∅)))Σ_{b∈S(c)}(X_b − 1), and ν_Q/(1 + A_∅) ∈ [⅓, 3]
  before τ.
- Classes with zero components have |S(c)| < 2^{|Q|}. They leave an extra term ≤ n_Q^{−1}|ρ_{C,Q}(c) − μ_Q(c)| per such class:
  - its C-part is a single-sub-cell edge;
  - its R-part, n_Q^{−2}|α_Q(c)|, is routed to level-|Q| R-cells as in Lemma 6.1(iii).
- Cauchy–Schwarz with the uniform weights gives
  |𝔅_Q| ≤ 3·2^{|Q|}n_Q^{−1}√(W_{C,Q}·Ũ^{(Q)}), with W_{C,Q} := n_QΣ_c(ρ_{C,Q} − μ_Q)².
  Here (1 + A_C)²W_{C,Q} ≤ 2n_Q^{−1}Σ_b E_{C,b}^{(Q)2} + 2(1 + A_C)²Ũ^{(Q)}·9 (Lemma 3.2 plus the R-side).
- Summing over Q with M_CM_Q ≤ M_max, Cauchy–Schwarz again gives
  (1 + A_C)|𝔅^{H,≤}| ≤ 3√𝒱·(Σ_Q 2^{|Q|}n_Q^{−1}(1 + A_C)²W_{C,Q})^{1/2}.
- **Crude depths** (M_CM_Q > M_max): |𝔅_Q| ≤ F_Q(C-side) + G_Q(R-side) ≤ 2·2^{|Q|}(N/M_Q + 1)/|R|, pathwise. Summed over these Q this is
  ≤ N^{a+o(1)}(M_C/M_max)^{1/2} + N^{a−1/2+o(1)}.
- **Big primes:** |𝔅^B| ≤ E x_C^B + E x_R^B ≤ 2N^{a−β+o(1)}.

**Lemma 5.3 (death-set term).**
- Write 1_{Dth} = Σ_{∅≠I⊆[ℓ]}(−1)^{|I|+1}1_{D_I}, where D_I := R ∩ ⋂_{i∈I}(±c_i mod r_i²). This is an exact inclusion–exclusion,
  and each D_I is a union of R-cells at the prime set {r_i}_{i∈I}.
- Then 𝔇 = Σ_I(−1)^{|I|+1}μ(D_I)(E_{D_I}x̃_C − m_C).
- E_{D_I}x̃_C − E_μx̃_C, depth by depth, equals Σ_c(ρ_{D_I,Q} − μ_Q)(c)·(Σ_{b∈S(c)}ρ_{C,Q}(b) − const).
- **The key identity.** μ(D_I)·n_QΣ_c(ρ_{D_I,Q} − μ_Q)² = n_I^{−1}·avg_c β_{I,Q}(c_I,c)²·(sign-class bookkeeping). Here c_I = (±c_i) is
  the specific row, and the per-class factor μ_I(c_I) cancels.
  - Bound the row by n_I times the average: μ(D_I)√(W_{D_I,Q}) ≤ 2^{|I|}n_I^{−1/2}√(Ũ_β(I,Q)).
- Cauchy–Schwarz over Q, then (S2) through 𝒲_I := Σ_Q 2^{|Q|}n_Q^{−1}Ũ_β(I,Q) ≤ 2^{−|I|}n_I𝒲, gives
  |𝔇 − h_C𝔅-type| ≤ Σ_{I⊆[ℓ]} 2^{|I|/2}·√𝒲·(Σ_Q 2^{|Q|}n_Q^{−1}W_{C,Q})^{1/2} ≤ 2^{ℓ}λN^{−κ/2}(Σ_Q 2^{|Q|}n_Q^{−1}W_{C,Q})^{1/2}.
  The factor 2^ℓ ≤ 2^{L/(2ℓℓ)} = N^{o(1)} is harmless.
- **No per-row control and no per-class factor is used.** The m_C − E_μx̃_C part combines with 𝔅.

**Lemma 5.4 (noise, depth 1).** Write x̃_C^{H′} = Σ_{q∈H′} f_q − Ω_C, with f_q(a) := Σ_c ρ_{C,q}(c)1{a ∈ ±c} and
Ω_C := Σ_q f_q − x̃_C^{H′} ∈ [0, O_C], where O_C := Σ_{q<q′} F_{{q,q′}}. Then for every θ > 0:
  Var_μ x̃_C ≤ (1 + θ)²Var_μ(Σ_q f_q) + (1 + θ^{−1})(1 + θ)Var_μ(Ω_C) + (1 + θ^{−1})²Var_μ(x_C^B).
- *Diagonal:* Var_μ f_q ≤ E_{μ_q}(f_q − 2/n_q)² ≤ F_q·4n_q^{−3}(1 + A_C)^{−2}Σ_c E_{C,c}². This is where the per-class factor F_q of
  Lemma 4.1(c) enters.
- *Cross terms:* Cov_μ(f_q, f_{q′}) = E_{π⊗π}[(f_q − t)(f_{q′} − t′)·β_{q,q′}]. So |Cov| ≤ √(Ũ_β(q,q′))·‖f_q − t‖_π‖f_{q′} − t′‖_π.
  Weighted Cauchy–Schwarz with u_q = q^{−2} and (S2) give Σ_{q≠q′}|Cov| ≤ λN^{−κ/2}Σ_q q²‖f_q − t‖_π². **No per-class factor.**
- *Big primes:* Var_μ x_C^B ≤ max·mean ≤ N^{2(a−β)+o(1)} for M_C ≤ Q₁⁴, and ≤ N^{a−β+o(1)}(N^{a−β} + M_CN^{a−1/2}) in general.
- *Crude primes* (M_Cq² > M_max): Var_μ f_q ≤ (max f_q)·E_μf_q ≤ 2(N/(M_Cq²) + 1)Y_C^{−1}·2F_q/n_q. Summed over these q this is
  ≤ N^{a+c″+o(1)}(M_C/M_max)^{3/2} (relative to (1 + A_C)²). This is why M_top carries the factor (2/3)(a + c″).
- **The overlap part Var_μ(Ω_C) is item O1 (§9).**

**Lemma 5.5 (static input).**
- E_B[A_C(0)²] = Var_B|D ∩ C|/d₀(C)² ≤ C_ε N^{δ₅+2ε}M_C/N, by K1 and §3.
- For the empty cell, E_B[A_∅(0)²] ≤ N^{δ₅+2ε−1}.

## 6. The potential inequality

Insert Lemmas 5.1–5.5 into Σ_{j<k}(E[A²(j+1)] − E[A²(j)]). Use AM–GM in the form
2|A|·X·Y ≤ θA²X² + θ^{−1}Y², or, for the √𝒱 terms, 2|A|√𝒱 Z ≤ √𝒱(A² + Z²).

**Lemma 6.1 (recursion; conditional on O1).** For every cell C with M_C ≤ M_top:
  Φ*(C) ≤ Φ₀(C) + Σ_{(Q,b)} w̃_{Q}(C)·Φ*(C ∪ (Q,b)) + c₁Φ*(C) + η·𝓛 + e_C + [O1 term],
where:
- (i) **Sub-cell edges** (sum over sub-cells with M_CM_Q ≤ M_max), with weights per sub-cell class:
  - depth-1 diagonal: C₁kF_q q^{−6}, C₁ ≤ 60;
  - cross: kλN^{−κ/2}q^{−4};
  - bias: 9kλ^{1/2}N^{−κ/2}2^{|Q|}n_Q^{−2};
  - death set: 2^{ℓ}kλN^{−κ/2}2^{|Q|}n_Q^{−2};
  - zero-component leftovers: k²λn_Q^{−4}M_Q·ε₀^{−1}.
  - Sub-cells beyond M_max enter only through the crude terms in e_C and c₁.
- (ii) c₁ = o(1). It collects:
  - kN^{a+c″}(M_C/M_max)^{3/2}, which is ≤ N^{−ε} because M_C ≤ M_top;
  - k√𝒱-type terms, ≤ sλ^{−1/2}N^{−κ/2};
  - the A_C²·Σ_cA_{(q,c)}² pieces of Lemma 3.2, ≤ 30kz₁^{−2}𝒱;
  - kN^{a−β} from big primes;
  - ε₀ from AM–GM.
- (iii) 𝓛 := max over cells X with prime set of size ≤ 2 of Φ*(X), and η = O(s/z₁² + sλ^{−1/2}N^{−κ/2}) = o(1). This collects the
  R-side terms that the notes bounded with caps (defect D1). They are now routed to the potentials of R's own low-level cells:
  - the 2(1 + A_C)²Ũ^{(Q)} pieces;
  - the zero-component R-parts;
  - the own-prime terms 4n_r^{−2}Ũ_r.
- (iv) e_C is the genuinely additive part:
  e_C ≤ N^{2(a−β)+o(1)} [big primes, bias and noise] + k²N^{2a+o(1)}M_C/M_max [crude depths] + ξ-terms.
  The second and third are ≤ (M_C/M_top)^{1/2}N^{2a}·N^{−Ω(1)}, so they are absorbed into the Rankin terminal term.
- (v) Cells with M_top < M_C ≤ N satisfy Φ* ≤ 9N^{2a+o(1)}, by Lemma 4.1(b).

## 7. Rankin unrolling (abstract lemma: formalised in the Lean file)

**Lemma 7.1.** Let M > 0 be a size function on a set of nodes, and let each node C have finitely many children C′ with
M_{C′} ≥ 4M_C and weights w(C,C′) ≥ 0. Fix T > 0, σ ≥ 0, A, B ≥ 0. Suppose:
- (1) Φ(C) ≤ B whenever M_C > T;
- (2) for M_C ≤ T, Φ(C) ≤ a(C) + Σ w(C,C′)Φ(C′), with a(C) ≤ A(M_C/T)^σ;
- (3) Σ_{C′} w(C,C′)(M_{C′}/M_C)^σ ≤ ½ for M_C ≤ T.

Then Φ(C) ≤ 2(A + B)(M_C/T)^σ for **every** node C.

*Proof.* Induction on the least n with T < 4^n M_C; see the Lean file. ∎

**Application.**
- Divide Lemma 6.1 by (1 − c₁) ≥ ½. Take σ = ½ and T = M_top.
- The branching sum is Σ w̃(M_{C′}/M_C)^{1/2} ≤ Σ_q C₁kF_q q^{−3}(1 + o(1)) + o(1).
  - For q ≤ Q₀ this is ≈ C₁s/(4z₁) = O(1/ℓℓ).
  - For q > Q₀, F_q ≤ 3N^{c″} is absorbed: Σ_{q>Q₀} C₁kN^{c″}q^{−3} ≈ N^{c″−2β₀}·polylog → 0 (constraint c2).
  - The other families are o(1).
  - So condition (3) holds for large N.
- Take B = 9N^{2a+o(1)}. Take A to be 2(static + η𝓛 + e) relative to (M_C/T)^{1/2}. The static term is
  ≤ C N^{δ₅+2ε}(M_C/N)^{1/2}, because (M_C/N) ≤ (M_C/N)^{1/2}.
- This gives, for every cell C:
  **Φ*(C) ≤ 4N^{2a+o(1)}(M_C/M_top)^{1/2} + 4CN^{δ₅+2ε}(M_C/N)^{1/2} + 4(η𝓛 + e) + [O1].**
- Take the max over cells with at most 2 primes: 𝓛 ≤ 4N^{2β−ρ+o(1)} + 4η𝓛 + 4e. Since 𝓛 is finite and η = o(1),
  **𝓛 ≤ 5(N^{2β−ρ+o(1)} + N^{2(a−β)+o(1)}).**

## 8. Closing the stopping time (conditional on O1)

All probabilities below are over the halves and the greedy jointly. Each clause is evaluated at τ∧k, where it fails if τ < k.

- **(S0)** For q ≤ Q₀, E Ũ_q(τ∧k) ≤ 2avg_c Φ*((q,c)) + ξ ≤ 10(N^{β₀−ρ} + η𝓛 + e) ≤ N^{−0.094}. The union over π(Q₀) ≤ N^{β₀} primes
  gives P ≤ N^{β₀+κ−0.094} = N^{−0.034} → 0 (constraint c3).
- **(S1)**
  E𝒱 ≤ Σ_Q 2^{|Q|}(0.69^{|Q|}M_Q)^{−1}·2[Φ-bound] ≤ N^{−ρ+o(1)}·Σ_Q(2.9)^{|Q|}M_Q^{−1/2} + 3λe ≤ λ(N^{−ρ+o(1)} + 3e).
  - This uses Σ_Q 2.9^{|Q|}M_Q^{−1/2} = ∏(1 + 2.9/q) − 1 = N^{o(1)}.
  - Cells (Q,b) with M_Q > M_top use the crude bound and contribute N^{2a}M_top^{−1/2+o(1)}.
  - So P ≤ N^{κ}(N^{−ρ+o(1)} + 3e)/1 → 0 (constraints c3′ and c6).
- **(S2)** The same computation for interactions, with β_{I,Q} bounded by the R-cell deviations at I ∪ Q, I and Q, gives
  E𝒲 ≤ λ²(N^{−ρ+o(1)} + 3e). So P → 0.
- **(S3)** P(|A_∅(τ∧k)| > ½) ≤ 4Φ*(∅) ≤ 4(N^{2a}M_top^{−1/2} + N^{δ₅−1/2} + η𝓛 + e) → 0.
- **Static sups** (Lemma 4.1(c)) and |D| = N^{1−δ₅+o(1)} hold w.h.p. by K1 and Markov.

So τ = k with probability 1 − o(1). Then |R_j| ≥ N^{1−a−o(1)} > 0 for all j < k.

**Proof of Lemma 2.3.**
- E[#{j < τ∧k : a_j not squarefree}] = Σ_j E[Σ_q μ_q(0)·1{j < τ}], using that a_j ∈ D is odd with p² ∤ a_j for p < z₁.
- Bound the sum by Σ_{q≤Q₀}(1 + o(1))/n_q + Σ_{Q₀<q≤Q₁} 3N^{c″}/n_q + Σ_{q>Q₁}(N/q² + 1)/|R|. That is
  ≤ 1.5λ + N^{c″−β₀+o(1)} + N^{a−β+o(1)}.
- So the expectation is ≤ 1.5kλ(1 + o(1)) = 0.75s(1 + o(1)). Markov's inequality gives ≤ sℓℓ w.h.p. ∎

## 9. The open item O1 (overlap noise) — revision-1 diagnosis

> Superseded by `O1-closure.md`, which explains why this diagnosis was incomplete. The polylog floor in the first bullet below comes
> from class-0 events, not from the overlaps (D7). The per-class obstacle in the second bullet disappears once the union bound is
> indexed by modulus. This section is kept as a record.

**What is needed.** For every cell C with M_C ≤ M_top, the variance Var_μ(Ω_C) (Lemma 5.4) must satisfy:
  Σ_{j<τ∧k} E[(1 + A_C)²Var_μ(Ω_C)·1{C alive}] ≤ Σ (Rankin-admissible sub-cell edges) + o(N^{−κ−β₀}).
Ω_C is the inclusion–exclusion correction: the depth ≥ 2 terms, i.e. elements of C hit by two or more primes for the same pick.

**Why the tools here do not give it.**
- Ω_C is not a variance-free quantity: E_μ Ω_C ≈ Σ_{q<q′} 4/(n_qn_{q′}) ≈ 8λ². The crude bound Var(Ω_C) ≤ E_μ O_C² ≥ (E O_C)² therefore
  produces an additive ≈ 8sλ³ = (ln N)^{−2+o(1)} in every potential.
  - Every closure step needs potentials ≤ N^{−κ}: (S1) and (S2) by Markov, and (S0) needs N^{−κ−β₀}.
  - A polylog-small additive term is fatal. Truncating the inclusion–exclusion at any fixed depth r₀ leaves an additive ≈ λ^{2r₀}k,
    which is still only polylog-small.
- Handling the depth-Q terms in product form, as for the bias, needs E_μ[g(a mod M_Q)²] ≤ F^{(Q)}·E_π[g²], with a **per-class factor
  of R's law at depth Q**, F^{(Q)} := max_b n_Qμ_Q(b).
  - Level-2 terms with one prime > Q₀ can absorb the crude F ≤ 3N^{c″}.
  - Terms whose primes are all ≤ Q₀ need F^{(Q)} = polylog^{O(|Q|)}. Proving that by Markov and a union over the ≈ Q₀^{3|Q|} cells
    needs potentials ≤ N^{−3|Q|β₀}. That fails for |Q| ≳ 0.094/(3β₀) ≈ 2. Depths up to ≈ L/(2ℓℓ) occur.
- The original notes never treat this term. They write the overlaps as "O(λ)·(main term)", which is not enough, as shown above.

**Possible routes (untested).**
1. Higher-moment potentials for R's small-prime cells, which would give per-class sups by Markov with higher moments. This needs
   higher static moments than K1 provides; for moduli ≤ N^{1/2} they may be computable directly.
2. A process change that makes overlaps deterministic or negligible. Restricting the primes is impossible: validity needs every
   q ∈ [z₁, √(2N)].
3. A combinatorial inequality bounding Var_μ(Ω_C) by depth-1 quantities. One candidate: comparing Ω_C with the depth-1 kill structure
   of the sub-cells C ∪ (q,c).

## 10. Defects found in the original notes

| # | where | defect | status here |
|---|---|---|---|
| D1 | propG §3–§5 | additive level-1 terms bounded with caps (c₂ ≈ N^{2β−κ}, not o(N^{−κ})); §5 drops c₂ | fixed: routed to 𝓛 (Lemma 6.1(iii)) |
| D2 | propG 2.2 | squarefree pick law gives an additive drift ≈ N^{β−κ/2} | fixed: picks from all of R (§2) |
| D3 | propG 2.2 | big-prime C-vs-R difference is additive ≈ s²N^{−2ε}; with union bounds over prime pairs, no parameter choice works (it needs 2a + κ < 0) | fixed: weighted clauses (S1)/(S2) and Q₁ = N^{0.08} |
| D4 | doublekill §2, propG "overlaps" | inclusion–exclusion overlap terms in the bias treated as negligible | fixed: product form at every depth (Lemma 5.2) |
| D5 | doublekill §5, propG 2.3 | noise assumed μ ≈ uniform (per-class sups) at every prime and every depth | fixed at depth 1 in revision 1; all depths in `O1-closure.md` §2–§5 (Hoeffding decomposition and (S0′)) |
| D6 | propG §8 item 2 | survival conditioning handled through a c-dependent Γ | replaced by Lemma 5.1 and the interaction identity in Lemma 5.3 |
| D7 | propG (class-0 Lemma F); this file, Lemma 5.4 | class-0 picks (a ≡ 0 mod q²) kill one class instead of two, which adds variance ≈ Σq^{−6} that no deviation bound controls; over k steps this is a polylog floor | fixed in `O1-closure.md` §1: step 0 deletes class 0 for q ∈ P_H |

## 11. Companion Lean file

`TheoremG_Support.lean` (same folder) checks, without `sorry`:
- the definitions of f(N) and of the Theorem G statement (stated as a Prop, not proved);
- Lemma 2.1, validity of any pick sequence that satisfies the greedy invariants;
- Lemma 7.1, Rankin unrolling;
- the exponent constraints, in the revised set of `O1-closure.md` §6 (n1–n6, c3′, c4, c6, c8, o1).

It does **not** check §3–§9 or `O1-closure.md`. Those rest on K1 and on the probabilistic estimates.
