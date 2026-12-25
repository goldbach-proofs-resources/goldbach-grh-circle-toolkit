# Theorem G∞ rebuilt on revision-3 G

Written 2026-12-25 by the main Claude session. It supersedes JasperHuwww's ProofMesh outline `Ginf-outline.md` (not included)
(the "outline"), whose §2–§6 rest on the pre-repair G.

Prerequisites: `theoremG-completion.md` (rev. 3), `O1-closure.md`, `theoremG-merged.md`, all in
`docs/attempts/2026-12-25-erdos1109-theorem-g/` (the Theorem G record). "Rev. 3" below means those
three files together.

> **Status.**
> - A full architecture with every term class assigned a bound, plus explicit parameter checks (`params_ginf.py`, and Lean
>   `ginf_*`; the class budgets, g1 and g2 are checked in Python only).
> - Several steps are **rev-3 computations rerun with substitutions** (k → k_i, L → 4, N → M_i, Rankin σ = 0.46) rather than
>   written out in full. These are marked [SUBST].
> - Two genuinely new lemmas are given with proof sketches only:
>   - K1′ (conditioned Konyagin), §3.2;
>   - the single-kill Hoeffding identity, §4.3.
> - **Reviewed 2026-12-25 by two independent subagent referees (§9).** Both gaps they found now have repairs.
>   - (BN), §4.5: lnln A₀ ≥ 10³.
>   - (Bi), §4.4: uniform reference, centred sum over b, Minkowski over V, and the smaller kill range w_i = L_i²(ln L_i)³.
>   - The §4.4 repair was reviewed twice (G∞-C, G∞-D).
>     - G∞-C found ν drift for children near the (BN) cut. The pathwise patch was confirmed by G∞-D.
>     - G∞-D found two FIXABLE gaps, now repaired:
>       - noise families still used ν above M_top; fixed by Lemma 3.2′ (§4.4);
>       - the window bound needed the unstated constraint δ′ < a + 2ε; now §5.1 and row dpw in §7.
>     - These last edits are mechanical and have not been reviewed again.
>     - If rev. 3 has a gap, this inherits it.

## 0. What changed relative to the outline

1. **Old picks kill only at polylog primes; conflicts above are deleted (new).**
   - A pick of stage i kills, in later universes, only at the primes [z_i, w_i], with w_i := L_i²(ln L_i)³ (§2).
   - A later pick that conflicts with an earlier pick at a prime q > w_i is **deleted from the output**. Per step the
     conditional probability is ≤ η, so by Chernoff at most k_j/2 picks of stage j are deleted (§6). The true rate is ≤ 1.4·10⁻⁴/ln L₀.
   - This removes the outline's entire "(N) range" (old picks acting where their law is not equidistributed): the coherent drift
     D_C, κ_coh, and the "max outside the expectation" bound G∞-1. Every old kill now happens at primes where the old stage's own
     equidistribution (its (S0′), caps and static sups) applies.
2. **No death-set term (simplification, also valid for rev. 3).**
   - E[A′²1{alive′} | F] = Σ_{a∉Dth}μ(a)(A + Δ(a))² ≤ Σ_{all a}μ(a)(A + Δ(a))², where Δ is the extended deviation (defined for all a).
   - So the cross term is just 2|A|·Z|𝔅|/(1 − m_C), and §6.2 of the completion is unnecessary.
   - The cap (S2) was used only there, so **(S2) can be dropped**, in rev. 3 too.
3. **Rankin at σ = 0.46** (as in the outline). Needed because the half-primes absorb Θ(p²) kills each.
   - Every rev-3 bound that holds at σ = ½ holds at σ < ½: children satisfy M′ ≥ M, and all terminal and additive terms carry
     (M_C/M_top)^{1/2} ≤ (M_C/M_top)^σ.
4. **Construction parameters.** c′_∞ := 0.15δ₄ (half of rev. 3's c′), to absorb the old-pick kill mass. The smallest prime with
   dynamic kills is z_0 = z(A₀), and **lnln A₀ ≥ 10³** (so ln z_0 ≥ 10³).
   Rev. 3 itself needs lnln N ≳ 900 (completion §10 item 1), and the (BN) remainder needs e_N < 0 (§4.5). Every G∞-specific
   quantity (g1, g2, η, θ_b, the density ratio) only improves as A₀ grows. (Was: ln z_0 = 60, which fails both of these.)
5. **Initial potentials** use K1′ for cells with half-prime coordinates.

## 1. Statement and compactness

**Theorem G∞.** There is an infinite A ⊂ ℕ with a + b squarefree for all a, b ∈ A (a = b allowed) and
|A ∩ [1,M]| ≥ 7.8·10⁻⁶(ln M lnln M)² for all M ≥ A₀. In particular, a_n ≪ exp(C√n/ln n).

**Compactness (outline §1, unchanged; complete).** It suffices to produce, for each J, a valid A^{(J)} ⊆ [1, N_J] with
|A^{(J)} ∩ [1,M]| ≥ g(M) for all A₀ ≤ M ≤ N_J. Then take a diagonal limit. A cofinal sequence of N suffices, because
A^{(J)} ∩ [1,N] works for any N ≤ N_J.

## 2. The construction

**Scales.** N_0 := A₀ and N_{i+1} := N_i², so ln N_i = 2^i ln A₀. Write M_i := N_i, L_i := ln N_i, z_i := δ₄L_i lnln N_i, and
w_i := L_i²(ln L_i)³ (was L_i⁴; reduced in the §4.4 repair, which needs w_i^σ = o(L_i)).

**Halves.** Independent uniform antipode-free halves B(p) for all odd p < z_J, chosen once.

**Stage i = 0, 1, …, J (universe U_i = [1, N_i]).**
- D^{(i)} := {n ≤ N_i : n ≡ 1 (4), p² ∤ n and n mod p² ∈ B(p) for all odd p < z_i}.
- Step 0: delete n ≡ 0 (mod q²) for q ∈ P_H^{(i)} := [z_i, N_i^β].
- **Old kills:** for every pick a of a stage i′ < i, delete n ≡ ±a (mod q²) for every q ∈ [z_{i′}, w_{i′}].
- R^{(i)}_0 := what remains. Run k_i := ⌊s_i/(2λ_i)⌋ steps of the rev-3 double-kill greedy, with s_i = c′_∞L_i: pick a uniform in
  R^{(i)}_t, and delete n ≡ ±a (mod q²) for q ∈ [z_i, √(2N_i)].

**Output.** All picks a with
- a squarefree, and
- **no conflict**: there is no earlier-stage pick a′ (stage i′ < i) and prime q ∈ (w_{i′}, √(2N_i)] with q² | a + a′.

**Lemma V (validity; deterministic).** Take output picks a (stage i) and a′ (stage i′ ≤ i, earlier in time), and a prime p.
- p = 2: a + a′ ≡ 2 (mod 4).
- p < z_{i′}: a, a′ ∈ B(p), which is antipode-free and nonzero.
- i′ = i and z_i ≤ p ≤ √(2N_i): a was not killed by a′.
- i′ < i and z_{i′} ≤ p ≤ w_{i′}: a ∈ R^{(i)}, which excludes ±a′ mod p² by the old kills.
- i′ < i and w_{i′} < p ≤ √(2N_i): a is not in conflict with a′.
- p > √(2N_i): a + a′ ≤ 2N_i < p².
- a = a′: a is squarefree and odd, so 2a is squarefree.
- Note w_{i′} ≥ z_{i′}, so every prime is covered. ∎

**Class budgets.**
- Since k_i/k_{i+1} → ¼, Σ_{i≤j}k_i ≤ (4/3 + o(1))k_j. Also 2k_j/z_j² → c′_∞/δ₄ = 0.15.
- **Greedy primes of U_j** (q ≥ z_j): at most (4/3)·2k_j ≤ (0.2 + o(1))q² classes are killed, so n_q ≥ 0.79q².
- **Half-primes of U_j** (z_0 ≤ p < z_j): only stages i with z_i ≤ p kill there, at most (4/3)k_{i*} ≤ 0.1p² times, where i* is the
  last such stage. So the number of alive B-classes satisfies n^B_p ≥ (p² − 1)/2 − 0.1p² ≥ 0.39p².
- **Mass exponent.**
  - Stage-j steps contribute ≤ s_j/0.79.
  - Old steps contribute ≤ Σ_i k_i·2.564λ_i ≤ 1.282c′_∞L_j.
  - So |R^{(j)}| ≥ N_j^{1−a_∞−o(1)} before the stopping time, with c″_∞ := 2.548c′_∞ = 0.01105 and a_∞ := δ₅ + c″_∞ = 0.03108.

**Deterministic class structure (as completion §2.1).**
- At a greedy prime q of U_j, each step that kills at q removes exactly two alive classes. Old picks are ≢ 0 mod q² at every
  prime where they kill. Non-squarefree and conflict-deleted picks still kill, so squarefreeness is not the reason. The reason is
  that a stage-i pick kills later only at [z_i, w_i] ⊆ [z_i, N_i^β], where step 0 of U_i already removed class 0 (w_i < N_i^{0.1}).
  Also, distinct picks are never ≡ ± each other at a prime where the later one avoided the earlier one.
- At a half-prime p, each old kill removes exactly one alive B-class, the B-member of ±a.
- So n_q and n^B_p are deterministic functions of the step count.

## 3. The analysis of one universe U_j

### 3.1 Cells, global time, stopping

- **Cells of U_j.** C = ((r₁,c₁),…) with r_i ∈ 𝒫_j := {half-primes p ∈ [z_0, z_j)} ∪ P_H^{(j)}.
  - At a half-prime the coordinate is a **pair-class** {±c}, and the cell condition is n ≡ (B-member of ±c) mod p².
  - Half-primes below z_0 receive no kills and never appear in cells.
- **Global time.** The steps of stages 0, 1, …, j in order. U_j is analysed over all of them, starting at global time 0 with its
  own step 0 applied (deletions commute).
- **Prediction.** For each step with pick law ν (uniform on R^{(i)}_t for a stage-i step) and kill primes K (equal to [z_i, w_i]
  for i < j, or [z_j, √(2N_j)] for i = j), put m_C := E_ν x̃_R^{(K∖P_C)} with R = R^{(j)}_t. Then Ŷ_C ← Ŷ_C(1 − m_C).
  - The survival identity 1 + A′_C = (1 + A_C)(1 − x̃_C(a))/(1 − m_C) is exact for any pick law.
- **Global stopping time τ*.** The first global time at which any clause of any universe U_j (j ≤ J) fails:
  - (S_st)^{(j)} at time 0 (static sups for M_V ≤ N_j^{0.38}, and |D^{(j)}| concentration);
  - (S0′)^{(j)}, (S1)^{(j)}, (S3)^{(j)}, with all sets now ranging over 𝒫_j.
  - Each U_j's potentials Φ^{(j)} are defined with the process stopped at τ*.

### 3.2 Static input: K1′ (conditioned Konyagin) [SKETCH]

**Lemma K1′.** Let d = d_h·d_g, where d_h is a product of half-primes in [z_0, z_j), (d_g, P(z_j)) = 1, and d² ≤ N_j. Let C be a cell
with modulus d², whose half-prime coordinates are pair-classes. Then
E|D^{(j)} ∩ C| = (γ′N_j/d² + O(N^ε))2^{−(t−ω(d_h))}, with γ′ := ¼∏_{p∈P₁′}(1 − p^{−2}) (not γ: they differ by up to
1 + 1/(z₀ ln z₀), which is not an O(N^ε) error; with γ′ the half-prime share is exactly 2/(p² − 1) = 1/n^B_p(0), so ν(0⁺) = 1), and Var|D^{(j)} ∩ C| ≤ C_ε2^{−(t−ω(d_h))}N_j^{1+ε}/d².

*Sketch.*
- Condition on B(p) for p | d_h. The cell is then one residue class l mod d², with l mod p² ∈ B(p), so p² ∤ n is automatic.
- Rerun Konyagin's Lemma 10 over P₁′ := P₁ ∖ {p | d_h} with t′ = t − ω(d_h).
  - (6.10) needs d coprime to 2 and to P₁′. ✓
  - (6.19) needs (d, q) = 1 for q | P(P₁′). ✓
  - Lemma 8 is applied with one excluded class per prime of P₁′.
- Then uncondition. The two choices of B-member give conditional means differing by O(N^ε) (Lemma 8), so the variance of the
  conditional mean is negligible.
- **To check:** the bookkeeping of (6.13) with P₁′ in place of P₁.

Everything that rev. 3 derives from K1 — Lemma O.1 (step 0 of U_j), Φ₀, the static sups, ξ — then holds for all cells of U_j.

### 3.3 The U_j recursion: which steps contribute what

Lemma 5.1′ (point 2 of §0) gives, for every step,
  E[A′²1{alive′} | F] ≤ A² + 2|A|·Z|𝔅|/(1 − m_C) + Z²E_νΔ̃²/(1 − m_C)², where Δ̃ := x̃_C − m_C.
The steps are of two kinds.

**(a) Stage-j steps (ν = μ, uniform on R^{(j)}).** These are rev. 3 verbatim:
- §6.1 bias, Lemma O.4 noise, the beyond estimate, big primes (floor E_j = k_jL_jN_j^{a_∞−β}), and Lemma 3.1′.
- Half-prime coordinates of C are passive: stage-j picks do not kill there, so they contribute nothing to ν-drift or to x̃.
- Sums over prime sets now include half-primes ≥ z_0. Every product ∏_{q∈𝒫_j}(1 + c·q^{2σ−2}) and ∏(1 + c/q²) is ≤ 1 + o(1)
  because z_0 is large.

**(b) Old steps (stage i < j, ν = μ^{(i)}, kill primes K_i = [z_i, w_i]).** §4 below.

## 4. Old steps

Fix an old step of stage i, a cell C of U_j with M_C ≤ M_top^{(j)}, and H_i := K_i ∖ P_C. By exact inclusion–exclusion (for y ≠ a),
the kill fraction is a sum over V ⊆ P(y,a) ⊆ H_i. Split the sets V into three classes:
- **(E)** M_V ≤ M_max^{(i)} := N_i^{1−a−2ε} and M_CM_V ≤ N_j^{1−δ′};
- **(Bi)** M_V > M_max^{(i)} and M_CM_V ≤ N_j^{1−δ′};
- **(BN)** M_CM_V > N_j^{1−δ′}. This is the only truncation; its remainder is r^N(a).
Here δ′ := 0.02. It keeps the static error ξ ≤ N_j^{−0.019} in the (E) and (Bi) children. Old steps use the prediction of §4.4(i):
R-reference for (E), uniform reference for (Bi), and no (BN) term.

The diagonal y = a, if a ∈ C ∩ R^{(j)}, contributes 1/Y_C, up to the truncation correction 1{a∈C}Y_C^{−1}(1 − Σ_{V∈(E)∪(Bi)}(−1)^{|V|+1}). That correction has
|·| ≤ 1 + (N_j^{0.98}/M_C)^{1/2}, which is negligible by the same estimate. So Z/Y_C = 1/Ŷ_C ≤ M_CN_j^{a−1+o(1)}, which is pathwise
negligible.

### 4.1 (E): bias by the old stage's caps

- For V ∈ (E), E_ν[F^C_V − F^R_V] = ⟨e^{(j)}_{C,V}, Ψ_Vπ_Vα^{(i)}_V⟩. Here:
  - e^{(j)}_{C,V} = ρ_{C,V} − ρ_{R,V} (in U_j);
  - α^{(i)}_V is stage i's R-side deviation;
  - Ψ_V is (I + S) at greedy primes and the fold c ↦ ν(c) + ν(−c) at half-primes.
- This is valid because U_j's alive classes at q ∈ K_i are exactly stage i's (pairs at greedy primes, B-members of pairs at
  half-primes), and both are F_t-measurable.
- Cauchy–Schwarz (the half-prime normalisations cancel: ‖Ψπα‖² ≤ 4^{|V_g|}2^{|V_h|}Ũ/n^{(i)}_V, since ‖(I+S)α‖² ≤ 4‖α‖²) gives
  **Z|𝔅^{(E)}| ≤ √𝒱^{(i)}·(Σ_{V∈(E)} 2^{|V_g|}n^{(j)−1}_V Z²W_{C,V})^{1/2}**, matching completion §6.1. The extra 2^{|V_g|}
  raises the per-prime constant to 5.1, still ≤ 7 in the 11θ_b row. Here 𝒱^{(i)} is stage i's cap quantity, ≤ λ_iN_i^{−κ} before τ*.
- Then 2|A|·Z|𝔅^{(E)}| ≤ √𝒱^{(i)}A² + √𝒱^{(i)}(2𝔈 + 2Z²𝒱^{(j)}), as in completion §7, row 1:
  - the coefficient on A² summed over all old steps is θ_b := Σ_i k_i(λ_iN_i^{−κ})^{1/2} ≤ A₀^{−κ/2+o(1)};
  - the child edges have weight 2.5·2√𝒱^{(i)}n_V^{−2};
  - the R-side terms are cross-edges with total weight ≤ 160θ_b (cross condition: §5).

### 4.2 (E): noise by the old stage's equidistribution [SUBST]

This is Lemma O.4 with ν = μ^{(i)}:
- the Hoeffding identity (O.2, with single-kill factors at half-primes, §4.3);
- change of measure by (S0′)^{(i)} for T, T′ ∈ 𝒮_i := {M_T ≤ Y_i^{1/2}};
- κ_V regrouping for 𝓛_i;
- per-class factors of ν: F_V ≤ 1 + ε_{N_i} (M_V ≤ Y_i), ≤ 8N_i^{c″_∞} (M_V ≤ N_i^{0.38}, static^{(i)}), ≤ 2N_i^{a} (pathwise, M_V ≤ M_max^{(i)} < N_i).

Two features make this easier than in rev. 3:
- **Every single prime of K_i lies in 𝒮_i**, because w_i² = L_i⁴(ln L_i)⁶ ≪ Y_i^{1/2}. So 𝓛_i consists of sets of ≥ 0.002L_i/lnln N_i
  primes, and their total mass Σ_{𝓛_i}p^V ≤ 56Y_i^{−1/4}.
- **The Cauchy–Schwarz weight sum** Σ_{V⊆K_i}M_V^{−1/2} ≤ ∏_{z_i≤q≤w_i}(1 + 1/q) ≤ 2.2 (ln w_i/ln z_i ≤ 2.1; was 4.1 with w_i = L_i⁴). This replaces rev. 3's factor L.

Result per old step:
- the main family has weight 1.03·2.5·c_Tn_T^{−3} on children C ∪ (T,b), T ∈ 𝒮_i, with c_T = ∏(4 at greedy, 1 at half-primes);
- secondary families have rev-3 rows with k → 1, L → 2.2, N → N_i. Summed over the k_i steps of stage i they are
  ≤ k_iN_i^{−0.005}, ≤ k_iN_i^{c″_∞−0.66y}, ≤ k_iN_i^{a−0.19};
- the ε cross term is ≤ 2.2k_iε_{N_i}·O(1).

The middle row uses that the product ∏_{q∈K_i}(1 + Cq^{e}) is N_i^{o(1)} for e < −½, because w_i = L_i^{2+o(1)} (the threshold was −¾ with w_i = L_i⁴; the rows only get easier). Summed over i, all
secondary rows are ≤ A₀^{−0.001}. Children above M_top^{(j)} in these families are treated by Lemma 3.2′ (§4.4), which turns
them into a ν-free type-(d) term ≤ A₀^{−0.007}α_j(M_C/M_top)^σ.

### 4.3 The single-kill Hoeffding identity [SKETCH]

At a half-prime p, let ψ_p(y, a) := 1{y ≡ B-member of ±a} and φ_p := ψ_p − 1/n^B_p. Then:
- Σ_{b alive}φ_p(b, a) = 0: exactly one member of a's alive pair is alive in U_j.
- Averaging over a uniform on stage-i alive classes gives E_a φ_p(b, ·) = 0. This gives orthogonality (O.2(ii)).
- The kernel E_a[φ_p(b,a)φ_p(b′,a)] = δ_{bb′}/n^B_p − (n^B_p)^{−2}. Its eigenvalue on mean-zero functions is 1/n^B_p (versus 4/n_q
  for double kill), so ‖G_T‖²_π ≤ c_T n_T^{−1}‖e_T‖².
- The identity x̃ − x* = Σ_T(−1)^{|T|+1}c_TG_T expands ∏((1 − p_q) − φ_q) with p_p = 1/n^B_p at half-primes. Mixed sets T
  factorise.

### 4.4 (Bi): child edges with the uniform reference (repaired 2026-12-25; review G∞-A finding 1)

The first version took a max over b (one "max-child" edge per V). That failed: the offset ν(1+ξ) − 1 cancels only in a sum
over b, and the R-side factor was a product of two random quantities. The repair has three parts:
- **(i) uniform reference** for (Bi) in the prediction, which removes the R side;
- **(ii) a sum over b** with Lemma 3.2's centring at ν, which removes the offset;
- **(iii) Minkowski over V** with the pathwise ν-mass bound. The sum over V converges because the kill range is now
  w_i = L_i²(ln L_i)³ (§2), so ∏_{q∈K_i}(1 + Cq^{σ−1}) = N_i^{o(1)}.

**Setting.** For V ⊆ H_i let S_V(a) be the 2^{|V_g|} classes b mod M_V with b ≡ ±a at greedy primes of V and b ≡ B-member of ±a
at half-primes of V. All of them are alive in U_j (§4.1). Put
  N_V(b) := ν{a : b ∈ S_V(a)}, so E_νF^C_V = ⟨N_V, ρ_{C,V}⟩ and Σ_bN_V(b) = 2^{|V_g|}.
Pathwise, since a ranges over R^{(i)}_t ⊆ [1,N_i] with |R^{(i)}_t| ≥ N_i^{1−a−o(1)} before τ*:
  max_b N_V(b) ≤ 2^{|V|}(N_i/M_V + 1)N_i^{a−1+o(1)}, hence ‖N_V‖₂² ≤ g_V := 4^{|V|}(N_i/M_V + 1)N_i^{a−1+o(1)}.

**(i) Prediction for old steps.** For an old step put
  m_C := E_ν x̃^{(E)}_R + Σ_{V∈(Bi)} (−1)^{|V|+1} 2^{|V_g|}/n_V,
i.e. the R-reference for (E) (as in §4.1) and the *uniform* reference π_V for (Bi). There is no (BN) term.
- ⟨N_V, π_V⟩ = 2^{|V_g|}/n_V, which is deterministic (n_V is, by the class structure of §2).
- Any F_t-measurable prediction is admissible. Its effect on ν is restated in §5.1, following review G∞-C, finding 2:
  - the uniform (Bi) weights are in product form and cancel against n_V;
  - the (E) mismatch is ≤ C(𝒱^{(i)}𝒱^{(j)})^{1/2} per step;
  - the truncation-window terms are bounded in §5.1; children above M_top are handled pathwise (Lemma 3.2′ below).
- The stage-j steps keep rev. 3's prediction.

So the (Bi) bias is the **C side only**:
  𝔅^{(Bi)} = Σ_{V∈(Bi)} (−1)^{|V|+1} ⟨N_V, ρ_{C,V} − π_V⟩.

**(ii) Sum over b, centred.** Put X_b := n_VZρ_{C,V}(b) = ν_{C,V}(1 + ξ_b)(1 + A_{C∪(V,b)}). Then X̄ = Z, and
  Z‖ρ_{C,V} − π_V‖₂ = n_V^{−1}(Σ_b(X_b − X̄)²)^{1/2} ≤ n_V^{−1}(Σ_b(X_b − ν_{C,V})²)^{1/2} = n_V^{−1}ν_{C,V}t_V,
with t_V² := Σ_b(ξ_b + (1 + ξ_b)A_{C∪(V,b)})². The middle step is Σ(X_b − X̄)² ≤ Σ(X_b − c)² for any constant c, taken at
c = ν. **There is no offset term.** So
  Z|⟨N_V, ρ_{C,V} − π_V⟩| ≤ a_Vt_V, with a_V := g_V^{1/2}ν_{C,V}n_V^{−1}.

**(iii) Minkowski over V.** Put γ_V := a_V(n_VM_V^σ)^{1/2}. Cauchy–Schwarz gives
  (Z|𝔅^{(Bi)}|)² ≤ S·Σ_V a_Vt_V²(n_VM_V^σ)^{−1/2}, with S := Σ_{V∈(Bi)}(g_Vν²_{C,V}n_V^{−1}M_V^σ)^{1/2}.
Use t_V² ≤ 2Σ_b(ξ_b² + (1 + ξ_b)²A²_{C∪(V,b)}). Then 2|A|·Z|𝔅^{(Bi)}| ≤ θA² + θ^{−1}(Z𝔅^{(Bi)})² with θ := N_i^{−0.2} gives:
- **child edges** to every C ∪ (V,b), V ∈ (Bi), of weight 2θ^{−1}S·a_V(n_VM_V^σ)^{−1/2}(1 + ξ_b)². Their branching sum is
  Σ_{V,b}w·M_V^σ ≤ 2θ^{−1}S²(1 + o(1)). These edges go only to children with M_CM_V ≤ M_top^{(j)}. There are no (Bi) edges to children above M_top
  (next paragraph).
- a **ξ² additive term** (below);
- coefficient θ on A².

**Children above M_top^{(j)} (review G∞-C, finding 1).** The ν-decomposition X_b = ν(1+ξ_b)(1+A) must **not** be used for
children with M_CM_V > M_top^{(j)}.
- The (BN) cut in m_C depends on M_C. So for a child C′ within a polylog factor of N_j^{1−δ′}, m_{C′} can be 0 while m_C ≈ Σ_{q∈K_i}p_q.
- Then ν_{C,V} drifts up to N_j^{0.0043} over all old stages. That breaks ν² ≤ ∏(1 + 7/q), and with it the S bound for j − i ≥ 8.
- **Patch.** For V with M_CM_V > M_top^{(j)}, centre at 0 instead: Σ_b(X_b − X̄)² ≤ Σ_bX_b². Pathwise,
  X_b = n_VY_{C∪(V,b)}/Ŷ_C ≤ 2N_j^{a+o(1)}.
  - This gives an additive term θ^{−1}(Σ_{M_V>M_top/M_C}2g_V^{1/2}n_V^{−1/2}N_j^{a})².
  - Bound it with Rankin, s = 0.24 on M_V > N_i (the product ∏(1 + C₀q^{−1+2s}) needs −1 + 2s < −½), with s = ½ on
    (M_max^{(i)}, N_i], and with min(x,y) ≤ x^{1−σ}y^σ.
  - The result is ≤ N_i^{−0.29}·α_j(M_C/M_top)^σ per old step, so ≤ A₀^{−0.28}·α_j(M_C/M_top)^σ in total. That is a row of type (d).
  - The (E) analogue is ≤ √𝒱^{(i)}·α_j(M_C/M_top)^{1/2}.
  - These numbers are the referee's computation; I checked the M_V > N_i range: N_i^{−0.48}(M_C/M_top)^{0.24}N_j^{a}, squared
    and times θ^{−1}, is N_i^{−0.77}α_j(M_C/M_top)^{0.48} ≤ N_i^{−0.77}α_j(M_C/M_top)^σ.
- For children with M ≤ M_top the window sets in m_C − m_{C′} have M_{V′} ≥ N_j^{0.078}. Their drift is ≤ L_j²N_j^{−0.039}, so ν
  stays controlled and the edges below are valid.
- The per-step exponent of the top term on (M_max^{(i)}, N_i] is exactly the expression in constraint **bi** (−0.291), so bi covers it.
  On M_V > N_i, s = 0.24 needs σ/2 ≤ s < ¼ (row **sw** in §7).
- Centring at 0 produces no child edges, only θA² and a pathwise additive term. So branching can only drop, and Lemma 7.2 loses
  nothing (G∞-D).

**Lemma 3.2′ (pathwise centring above M_top; review G∞-D, finding 6).** The patch above covers only the bias. Two noise families
also reach children in (M_top, N_j^{0.98}], where ν may drift:
- the (Bi) noise below;
- the (E) secondary families of §4.2 (V ∈ (E) with M_CM_V up to N_j^{0.98}, for j − i ≤ 3).

For **every old-step edge family** and every child C′ = C ∪ (V,b) with M_CM_V > M_top^{(j)}, replace Lemma 3.2 by
  Σ_b(X_b − X̄)² ≤ Σ_bX_b² ≤ 4n_VN_j^{2a+o(1)}.
This is pathwise and ν-free. The family's edges to top children become an additive term:
- it is ≤ 4·(the family's ν-free branching row restricted to top V)·α_j(M_C/M_top)^σ;
- this holds because (M_CM_V/M_top)^σ ≥ 1 on top V, so Σ_{top}Σ_bw ≤ (M_C/M_top)^σ·Σw·M_V^σ.

For the (Bi) noise the top part is (1 + η^{−1})T² ≤ θ^{−1}T² with T the top sum above, so it is already bounded by the patch.
For the worst (E) secondary row (F ≤ 8N_i^{c″}, M_V > Y_i), G∞-D computed the restricted sum as ≤ N_i^{−0.008} per step. That is
summable, so the total is ≤ A₀^{−0.007}·α_j(M_C/M_top)^σ. The other secondary rows are smaller.

After this, **no old-step edge to a child above M_top uses ν**. Stage-j edges and R-cells on (M_top, M_max^{(j)}] still use ν; §5.1
covers them, using δ′ < a + 2ε.

**The sum S** (children with M_CM_V ≤ M_top^{(j)}). Write n_V ≥ 0.79^{|V_g|}0.39^{|V_h|}M_V and ν² ≤ ∏_{q∈V}(1 + 7/q) (§5.1). Each prime of V then contributes at
most C₀ := (4·1.01/0.39)^{1/2} ≤ 3.3.
- M_V ∈ (M_max^{(i)}, N_i]: the term is ≤ N_i^{a/2}C₀^{|V|}M_V^{σ/2−1}. Rankin with exponent ½ + δ gives
  ≤ N_i^{a/2}(M_max^{(i)})^{−(1−σ)/2+δ}∏(1 + C₀q^{−1−2δ}) ≤ N_i^{a/2 − (1−σ)(1−a−2ε)/2 + o(1)} = N_i^{−0.2455+o(1)}.
- M_V > N_i: the term is ≤ N_i^{(a−1)/2+o(1)}∏_{q∈V}C₀q^{σ−1}. Summing over all V ⊆ K_i gives
  ≤ N_i^{(a−1)/2+o(1)}·exp(C₀Σ_{q≤w_i}q^{σ−1}).
  - Σ_{q≤w}q^{σ−1} ≤ (1 + o(1))w^σ/(σ ln w).
  - With w_i = L_i²(ln L_i)³ and σ = 0.46, this is ≈ 1.1L_i^{0.92}(ln L_i)^{0.38} = o(L_i). At ln L_i ≥ 10³ the ratio to L_i is
    ≤ e^{−76}.
  - So this part is ≤ N_i^{−0.4845+o(1)}.
  - With the old w_i = L_i⁴ the same sum is exp(cL_i^{1.84}/ln L_i), which diverges against N_i^{0.48}. That was the obstruction.
- Hence **S ≤ N_i^{−0.2455+o(1)}**, and the branching sum per old step is ≤ 2θ^{−1}S² ≤ N_i^{−0.29}.
- Over all old steps, Σ_ik_iN_i^{−0.29} ≤ A₀^{−0.28}, and the coefficient on A² is Σ_ik_iθ_i = Σ_ik_iN_i^{−0.2}.
- Constraint **bi**: (1 − σ)(1 − a − 2ε) − a − 0.2 > 0 (value +0.291).

**ξ² additive term.** In (Bi), M_CM_V ≤ N_j^{1−δ′} (see §4 and §4.5, δ′ = 0.02), so |ξ_b| ≤ N_j^{ε}M_CM_V/N_j ≤ N_j^{−0.019}.
- The additive term is ≤ 2θ^{−1}S·Σ_V a_Vn_V^{1/2}M_V^{−σ/2}max_bξ_b².
- Rankin (exponent ½ at the top of the range) bounds this by
  ≤ N_i^{−0.5+o(1)}·(M_C/N_j)^{σ/2}·N_j^{2ε − (2−σ/2)δ′} when Y := N_j^{1−δ′}/M_C ≥ N_i.
- When Y < N_i (corrected after review G∞-C, finding 3), the (M_max^{(i)}, N_i] range dominates and the bound is
  ≈ 2θ^{−1}S·N_i^{a/2}·Y^{(3−σ)/2}(M_C/N_j)²N_j^{2ε}. Write r := log_{N_j}N_i and u := log_{N_j}M_C. The exponent is
  −0.03r + 0.73u − 0.753, which is ≤ a − β for all u ≤ 0.9377 ⊇ [0, m_top]. So the row still passes.
- That is ≤ E_j for M_C ≤ N_j^{u*}, where u* := m_top − (a + β)/σ ≈ 0.617 is where the two parts of B(C) cross. Above u*, its
  slope σ/2 is below the slope σ of α(M_C/M_top)^σ. The worst point is u*, where the exponent is −0.12 < a − β = −0.069.
- Constraint **xi**: (σ/2)(u* − 1) + 2ε − (2 − σ/2)δ′ < a − β (margin 0.05).

**Noise from (Bi).** Write f_V(a) := Z(F^C_V(a) − 2^{|V_g|}/n_V) = n_V^{−1}Σ_{b∈S_V(a)}(X_b − X̄). Then
  E_νf_V² ≤ n_V^{−2}2^{|V_g|}Σ_bN_V(b)(X_b − X̄)² ≤ a_V²t_V².
So Minkowski over V gives (Z²E_ν(x̃^{(Bi)} − π-part)²)^{1/2} ≤ Σ_Va_Vt_V. This is the same edge family with weight S·(…)
instead of θ^{−1}S·(…). Cross terms with the (E) noise are handled by (x + y)² ≤ (1 + η)x² + (1 + η^{−1})y², with η = N_i^{−0.1}. With more than two pieces ((E), (Bi), (BN), diagonal), apply this iteratively:
(1 + η)x₁² + (1 + η^{−1})(Σ_{k≥2}x_k)², then split again. The (Bi) noise edges then carry 1 + η^{−1}, and their branching is still
≤ N_i^{−0.39}. Only children with M ≤ M_top get edges; the top part goes through Lemma 3.2′.

**What made the first version fail, in one line.** Bounding by a single child (the max) is not centred, and summing the per-V
bounds needs ∏_{q∈K_i}(1 + Cq^{σ−1}) = N_i^{o(1)}. That holds iff w_i^σ = o(L_i ln w_i). It fails for w_i = L_i⁴ and holds for
w_i = L_i²(ln L_i)³ (or for σ < ¼ with w_i = L_i⁴).

### 4.5 (BN): pathwise, using the polylog prime range

- For y ≠ a, |P(y,a)| ≤ ln(2N_j)/ln z_i ≤ ln(2N_j)/ln z_0, by divisibility of y ± a.
- Minimal initial segments V′ ⊆ K_i with M_{V′} > X := N_j^{1−δ′}/M_C number ≤ 4X^{1/2}π(w_i), and each class S_{V′}(a) mod
  M_CM_{V′} meets C ∩ [1,N_j] in ≤ 2^{|V′|}(N_j^{δ′} + 1) points.
- The truncation factor is ≤ 2^{|P(y,a)|}.
- Hence pathwise
  **Z|r^N_C(a)| ≤ 8π(w_i)·N_j^{2ln2/ln z_0}(M_C/N_j)^{1/2}N_j^{a+δ′/2} ≤ (M_C/M_top)^{1/2}N_j^{e_N}**, with
  e_N := −a/2 − 2.5ε + δ′/2 + 1.386/ln z_0 + o(1) ≈ −0.0067 (at ln z_0 = 10³).
- **Correction (review G∞-A, finding 2), now moot.** With the §4.4(i) prediction there is no (BN) term in m_C, so no R-side
  remainder: the bias is the C side only, and Z cancels pathwise. The earlier text is kept for the record: m_C needed the same truncation, which leaves E_ν r^N_R inside Z·𝔅. On the R side Z does
  *not* cancel, so 2|A|·Z·e ≥ 2A²e with e := |E_ν r^N_R| ≤ (M_C/M_top)^{1/2}N_j^{e_N}. Summed over the ≤ L_j³ old steps this
  coefficient is ≤ ¼ only if **e_N < 0**, not merely e_N < a. The Z²𝔅² term needs the same. At ln z_0 = 60, e_N = +0.0051 (fails).
  At ln z_0 ≥ 10³ (§0 item 4), e_N ≤ −0.0166 for the old threshold N_j (now −0.0067 with N_j^{1−δ′}). The referee's alternative, a sharper count |V′| ≤ ln(Xw_i²)/(2 ln z_i), would
  also give e_N < 0.
- Since the bound is pathwise (Z included):
  - 2|A|Z|r| ≤ (ε₀/#old)A² + (#old/ε₀)(M_C/M_top)N_j^{2e_N};
  - the noise term is ≤ (M_C/M_top)N_j^{2e_N};
  - summed over #old ≤ L_j³ steps, the additive part is ≤ α_j(M_C/M_top)^σ once e_N < a. We keep the stronger e_N < 0 as constraint g2:
    a/2 + 2.5ε − δ′/2 − 1.386/ln z_0 > 0.

## 5. Recursion, branching budget, fixed point

For U_j, every term is one of:
- (a) Θ·A²;
- (b) child edges (including the (Bi) edges of §4.4);
- (c) cross-edges to R-cells (Q,b);
- (d) α_j(M_C/M_top)^σ, with α_j := N_j^{2a_∞+o(1)};
- (e) E_j.

**Branching budget at σ = 0.46** (Σ w(C,C′)(M_{C′}/M_C)^σ). The per-prime factors (1 + O(1/q)) from ν-drift at half-primes
(§5.1) are included.

| source | bound |
|---|---|
| stage-j main family (greedy) | 16(k_j/z_j²)z_j^{2σ−1}/(2.08 ln z_j) → 0 |
| old main family at greedy primes ≥ z_j | ≤ 0.2q² kills × 16q^{2σ−4}, so Σ_q 3.2q^{−1.08} → 0 |
| **old main family at half-primes** | integrated over time with all (p² − 1)/2 pair-classes, alive *and dead* children (completion R1 finding 3): 1.66p^{2σ−2} ≤ 1.8p^{−1.08}, so ≤ 1.8z_0^{−0.08}/(0.08 ln z_0) (g1). The static worst case, 2.17, also passes. |
| old bias (E) child edges | ≤ 10θ_b∏(1 + 7q^{2σ−2}) ≤ 11θ_b |
| old secondary (E) families | ≤ A₀^{−0.001} |
| old (Bi) child edges (children with M ≤ M_top, §4.4): bias N_i^{−0.29} + noise N_i^{−0.39} per step | ≤ Σ_ik_iN_i^{−0.29} ≤ A₀^{−0.28} |
| stage-j secondary families, ε cross terms | N_j^{−Ω(1)} (rev. 3) |

**Constraint g1** asks for this total to be ≤ ⅛. At ln z_0 = 60 the half-prime row was ≤ 0.0031, and the old greedy row ≈ 0.0055 was larger
(review G∞-B, finding 1). At ln z_0 ≥ 10³ every row is negligible (`params_ginf.py`).

**New type-(d) rows** (from children above M_top, §4.4):
- (Bi) bias top part: ≤ A₀^{−0.28}α_j(M_C/M_top)^σ;
- (E) top analogue: ≤ √𝒱^{(i)}α_j(M_C/M_top)^{1/2} per step ≤ √𝒱^{(i)}α_j(M_C/M_top)^σ (as M_C ≤ M_top and ½ > σ); summed, o(1);
- Lemma 3.2′ noise tops: ≤ A₀^{−0.007}α_j(M_C/M_top)^σ;
- diagonal truncation: ≤ α_j(M_C/M_top)N_j^{−0.118}.
They add o(1) to the coefficient of α_j(M_C/M_top)^σ in B(C).

**Coefficients Θ on A²**, summed over all steps:
- rev-3 rows from stage-j steps: 4ε₀ + o(1);
- old bias: θ_b, plus √𝒱^{(i)} per step from the (E) top analogue (summed o(1));
- old (Bi): 2Σ_ik_iN_i^{−0.2} (one θ for the S part, one for the top part);
- old (BN): ε₀.

The total is ≤ ¼ for ε₀ = 1/32 and A₀ large.

**Cross condition.**
- Σ w′B(C″) ≤ (160θ_b + o(1))·80·∏(1 + 4.2q^{2σ−2})·(α_jM_top^{−σ} + E_j) ≤ ¼B(C).
- This holds because B(C) := α_j(M_C/M_top)^σ + E_j ≥ α_jM_top^{−σ} + E_j for every C, and 160·80·θ_b·1.01 ≤ ¼ once A₀ is large.

**Lemma 7.2** (Lean: `fixed_point`, `child_condition`) applies, as in completion §8: **Φ*^{(j)}(C) ≤ 6B^{(j)}(C)** for all cells of
U_j, uniformly over the whole global history up to τ*.

### 5.1 ν-control with half-prime coordinates (Lemma 3.1′ extended)

- **Stage-j steps:** as rev. 3, so ν_{C,Q} changes only at steps that kill at some q ∈ Q.
- **Old steps, with the §4.4(i) prediction (restated after review G∞-C, finding 2).** ν_{C,Q}(t+1)/ν_{C,Q}(t) =
  ∏_{q∈Q∩K}(1 − p_q)·(1 − m_{C∪Q})/(1 − m_C). Three contributions:
  - The (Bi) uniform weights 2^{|V_g|}/n_V = ∏_{q∈V}p_q are in product form. Untruncated, they cancel exactly against the n_Q factor,
    so the (Bi) range contributes no drift.
  - The (E) parts use the R-reference. Their mismatch with product form is Σ_{V∈(E)}±⟨Ψπα^{(i)}_V, ρ_{R,V} − π_V⟩ ≤ C(𝒱^{(i)}𝒱^{(j)})^{1/2}
    per step. Both caps are clauses of τ*, so the sum over all old steps is ≤ Σ_ik_iλ_i^{1/2}N_i^{−κ/2}(λ_jN_j^{−κ})^{1/2} = o(1).
  - The truncation windows (sets V′ with N_j^{1−δ′}/(M_CM_Q) < M_{V′} ≤ N_j^{1−δ′}/M_C) contribute ≤ L_j²N_j^{−0.039} per step
    for M_CM_Q ≤ M_top^{(j)}. (E)-type window sets are taken in product form, since their mismatch is already counted in the
    previous bullet; otherwise an F ≤ N_j^{c″} factor would appear.
  - **Extension to M_CM_Q ≤ M_max^{(j)} (review G∞-D, finding 7).** Stage-j edges (Lemma 3.2 with ν ≤ 1.1) and the R-cell bound
    X̄ ∈ [⅓, 3] in Ũ^{(Q)} are used verbatim from rev. 3, for children up to M_max^{(j)} = N_j^{1−a−2ε}. There the window sets have
    M_{V′} > N_j^{1−δ′}/M_max^{(j)} = N_j^{a+2ε−δ′} = N_j^{0.0131}, so the drift is ≤ L_j^{O(1)}N_j^{−0.0065} per step, which is o(1)
    summed. This needs **δ′ < a + 2ε** (row dpw, margin 0.0131).
  - Old-step edges to children above M_top use no ν at all (Lemma 3.2′, §4.4). (E) noise main-family children reach only
    M_top·Y_i^{1/2} ≤ N_j^{0.9105}, with windows ≥ N_j^{0.069}, so they are covered here.
  - The kill-at-Q part is as before:
- At a half-prime q, these are old steps of stages i with z_i ≤ q ≤ w_i. Their summed error is
  Σ_ik_i(2Ũ_q^{(i)} + 12λ_i)/n^B_q ≤ 6c′_∞·2L_{i*}/(0.39q²) + o(1/q) ≤ 3.2/q, using z_{i*} ≤ q, so L_{i*} ≤ q/(δ₄ lnln N_{i*}).
  (Σ_{i≤i*}L_i ≤ 2L_{i*}, because the L_i double; the earlier factor 4/3 is the ratio for the k_i. The lnln factor gains ≥ 59,
  so the true constant is ≈ 0.08/q.)
- Old steps also move ν at greedy primes q ≤ w_i, by up to ≈ 6c′L_j/(0.79q²). This is not covered by 9s_j|Q_g|/z_j², but it is o(1).
- So |ln ν_{C,Q}| ≤ Σ_{q∈Q∩half}3.2/q + 9s_j|Q_g|/z_j².
- The factors ν² (Lemma 3.2) and the ν_Q² in Ũ^{(Q)} ≤ 36ν_Q²·avg(…) become per-prime factors ≤ 1 + 7/q, already included above.
- α_U = X_b/X̄ − 1 is ν-free, so (S0′) is unaffected.

## 6. Closure, conflicts, density

**Clauses.** Each universe closes exactly as in completion §9, with σ = 0.46 (constraints n4σ, c6σ; see §7). The probability that
some clause of U_j fails at τ* is ≤ N_j^{−c} with c = min(margins) > 0. So
  P(τ* < end) ≤ Σ_{j≥0}(N_j^{−c} + N_j^{−c}) ≤ 4A₀^{−c}.

**Conflicts.**
- At a stage-j step t < τ*, the conditional probability that b_t conflicts with some earlier-stage pick is
  ≤ Σ_{old a}[Σ_{q>w_i}2.9/q² + 8N_j^{c″_∞}Σ_{q>Y_j^{1/2}}2.6/q² + N_j^{a−β} + N_j^{a−1/2}] ≤ η := 0.01. The per-class factors used:
  - (S0′)^{(j)} for q² ≤ Y_j (half-primes included);
  - static sups for q ≤ N_j^{0.19};
  - class counts for big primes.
- The first sum is Σ_ik_i·3/(w_i ln w_i) ≈ Σ_i 9.4·10⁻⁵/(ln L_i)² ≤ 1.4·10⁻⁴/ln L_0 (with w_i = L_i²(ln L_i)³; the (ln L_i)³ makes the sum over stages converge). The second is #old·N_j^{c″_∞−y/2} → 0 (n1).
- By the supermartingale form of Chernoff, P(more than k_j/2 conflicts at stage j, τ* > end) ≤ (2eη)^{k_j/2}.
- Also, w.h.p. every pick is squarefree (O1-closure §1).

**Density.** With probability ≥ 1 − 4A₀^{−c} − Σ_j(2eη)^{k_j/2} − o_{A₀}(1) > 0, stage j contributes ≥ k_j/2 output picks for
every j ≤ J. Hence, for M ∈ [N_j, N_{j+1}):
  |A^{(J)} ∩ [1,M]| ≥ k_j/2 = (c′_∞δ₄/4 + o(1))(L_j lnln N_j)² ≥ 7.8·10⁻⁶(ln M lnln M)².
Then compactness (§1) gives Theorem G∞.

## 7. Parameters (checked by `params_ginf.py`; the linear ones also in Lean)

δ₄ = 0.0289, c′_∞ = 0.15δ₄, c″_∞ = 2.548c′_∞, a_∞ = δ₅ + c″_∞ ≈ 0.0311, log M_top = 1 − 3a_∞ − 5ε ≈ 0.9018, σ = 0.46,
ρ_σ = σ·log M_top − 2a_∞ ≈ 0.353, κ = 0.045, β = 0.1, y = 0.035, δ′ = 0.02, w_i = L_i²(ln L_i)³, ln z_0 ≥ 10³ (lnln A₀ ≥ 10³; was 60).

| id | quantity > 0 | role |
|---|---|---|
| n1 | y − 2c″_∞ | static F absorbed above Y (stage-j and conflict sums) |
| n1′ | 0.66y − c″_∞ | old secondary (E) row |
| n2 | 0.19 − a_∞ | pathwise F above N^{0.38} |
| n3 | 1 − δ₅ − 0.95 | static sup union |
| n4σ | σ·log M_top − 2a_∞ − (1.5 + σ)y | (S0′) union, Rankin part |
| n5 | β − a_∞ − 1.5y | (S0′) union, floor E |
| s1 | β − a_∞ − κ | (S1) vs floor E |
| c6σ | ρ_σ − κ | (S1) Rankin part |
| o1 | 2a_∞ − (2δ₅ + 2 log M_top + 2β + 3ε − 2) | Lemma O.1 large part |
| b1 | (1 − a_∞)/2 − β | Lemma B +1 piece |
| g1 | ⅛ − 1.8z_0^{−0.08}/(0.08 ln z_0) | half-prime Rankin |
| g2 | a_∞/2 + 2.5ε − δ′/2 − 1.386/ln z_0 | (BN) pathwise remainder, e_N < 0 (C side only after §4.4(i)) |
| bi | (1 − σ)(1 − a_∞ − 2ε) − a_∞ − 0.2 | (Bi) branching per old step, θ = N_i^{−0.2} (§4.4) |
| xi | (a − β) − [(σ/2)(u* − 1) + 2ε − (2 − σ/2)δ′], u* = m_top − (a + β)/σ | (Bi) ξ² additive ≤ E_j |
| wK | w_i^σ = o(L_i): with w_i = L_i²(ln L_i)³ need 2σ < 1 | Minkowski sum over (Bi) sets converges |
| xi2 | (a − β) − (0.73·m_top − 0.7534) | (Bi) ξ² additive in the regime Y < N_i (margin 0.026) |
| dpw | a_∞ + 2ε − δ′ | ν windows on (M_top, M_max^{(j)}] (§5.1) |
| sw | ¼ − σ/2 | Rankin exponent s = 0.24 ∈ [σ/2, ¼) for top children with M_V > N_i |
| A₀ | lnln A₀ ≥ 10³ | rev-3 margins (beyond coefficient; branching (4/3)(2.3/lnln N) ≤ ½) |
| σ | ½ − σ | half-prime sum converges |

## 8. What still needs checking (for a referee), ranked by risk

1. **[SUBST] rows of §4.2.** Rerun O1-closure §4(a) for ν = μ^{(i)} with K_i = [z_i, w_i], including the product estimates over K_i
   for exponents e < −½ (strict; the threshold was −¾ with w_i = L_i⁴).
2. **K1′ (§3.2)**: Konyagin's (6.13) and (6.19) with P₁′.
3. **The (Bi) step (§4.4), repaired.** Uniform reference, centred sum over b, Minkowski over V, and w_i = L_i²(ln L_i)³. Check:
   - the admissibility of the mixed prediction (R-reference for (E), uniform for (Bi));
   - the pathwise ν-mass bound;
   - the exp(C₀Σ_{q≤w_i}q^{σ−1}) estimate;
   - the ξ² row;
   - Lemma 3.2′ and the §5.1 window extension (added after G∞-D, not yet re-reviewed).
4. **Lemma 5.1′** (dropping the death set). It is a one-line inequality, but it changes rev. 3's structure, so it needs a second
   pair of eyes.
5. **The global stopping time** (§3.1): that every one-step bound for U_j at global time t uses only clauses of U_j and of the
   active stage.
6. **Constants in §5's budget** (17, 1.8, 160·80) and the half-prime class budget 0.39p².
7. **Validity (Lemma V)** is deterministic and short. It could be formalised next to `greedy_output_admissible`.

## 9. Review log

Three independent subagent referees, 2026-12-25. Each was given the files, not my conclusions.
- **G∞-A**: old-step analysis (§4–§5, Lemma 5.1′).
- **G∞-B**: construction, compactness, Lemma V, K1′ against Konyagin, τ*, closure, density, parameters and Lean.
- **R**: logged in `theoremR-rev3.md` §3.

| # | review | severity | finding | status |
|---|---|---|---|---|
| 1 | A1 | **GAP** | §4.4: max-child edge discards the affine offset; additive term ≈ A₀^{−0.4} does not decay; product of random factors | **repaired (unreviewed)**: uniform reference removes the R side; centring at ν removes the offset; Minkowski over V converges once w_i = L_i²(ln L_i)³ (the sum is exp(C₀Σ_{q≤w_i}q^{σ−1}) = N_i^{o(1)}) |
| 2 | A2 | GAP | §4.5: R-side remainder unbounded; needs e_N < 0, but e_N = +0.0051 at ln z_0 = 60 | fixed: lnln A₀ ≥ 10³; e_N = −0.0067 with the δ′ threshold; R side now absent (§4.4(i)); g2 restated |
| 3 | B1 | FIXABLE | rev. 3 needs lnln N ≳ 900; stage 0 not covered at ln z_0 = 60 | fixed: lnln A₀ ≥ 10³ (§0, §7) |
| 4 | A3 | MINOR | §4.1 normalisation is 4^{|V_g|}2^{|V_h|}, not 2^{|V|} | fixed; constant 5.1 ≤ 7 |
| 5 | A4, B5 | MINOR | §5.1 factor is 2, not 4/3; ν drift at greedy primes from old steps | fixed; true constant ≈ 0.08/q; drift is o(1) |
| 6 | A5, B1 | MINOR | budget "17" counted only alive children; old greedy row ≈ 0.0055 at ln z_0 = 60 | fixed: 1.66p^{2σ−2} (static 2.17); all rows negligible at ln z_0 ≥ 10³ |
| 7 | B2 | MINOR | "old picks ≢ 0 since squarefree" is wrong (non-squarefree and deleted picks still kill) | fixed: step 0 of U_i removed class 0 on [z_i, w_i] |
| 8 | B3 | MINOR | "1% by Freedman" is not what is proved | fixed: ≤ k_j/2 by Chernoff |
| 9 | B4 | MINOR | K1′ mean must use γ′, not γ | fixed |
| 10 | B6 | MINOR | "Equivalently" holds one way only; Lean names are `ginf_*` | fixed |

**Checked and correct by the referees:**
- Lemma 5.1′ (no death set; (S2) unused elsewhere).
- The §4.1 identity.
- The §4.3 Hoeffding identity.
- The §4.2 [SUBST] rows rerun at σ = 0.46 (n1′ = +0.012).
- §4.4's weights and pathwise ν bounds (the failure is only the offset).
- The §4.5 C side.
- Class budgets 0.798q² / 0.399p².
- The cross condition; Lemma V in every regime, including z_i > w_{i′}.
- Conflict deletion and its bound.
- K1′ against Konyagin (6.10)–(6.19).
- Global time and τ*; Chernoff; density 7.830·10⁻⁶ (margin ≈ 0.4%).
- Compactness.
- All §7 numbers vs script and Lean.

**G∞-C** (independent subagent referee of the §4.4 repair, 2026-12-25).

| # | severity | finding | status |
|---|---|---|---|
| C1 | FIXABLE | the M_C-dependent (BN) cut in m_C lets ν drift to N_j^{0.0043} for children near N_j^{1−δ′}; the S bound fails for j − i ≥ 8 | patched: children above M_top are bounded pathwise (X_b ≤ 2N_j^{a}, centred at 0), giving a type-(d) row ≤ A₀^{−0.28}α_j(M_C/M_top)^σ |
| C2 | MINOR | the ν-drift justification in §4.4(i) bounded only the uniform side | §5.1 restated: product-form cancellation, (E) mismatch ≤ C(𝒱^{(i)}𝒱^{(j)})^{1/2}, windows |
| C3 | MINOR | the ξ² formula is wrong when Y < N_i | corrected; the row still passes for u ≤ 0.9377 |
| C4 | MINOR | (1 + η^{−1}) noise factor; diagonal truncation correction | added |
| C5 | MINOR | stale numbers from w_i = L_i⁴ | fixed |

C-checked and correct:
- N_V and its pathwise bound;
- alive classes;
- the uniform reference;
- centring at ν, with X̄ = Z;
- Cauchy–Schwarz and the 2θ^{−1}S² branching;
- the (Bi) noise;
- that the R side is gone from (Bi) and (BN);
- admissibility of the mixed prediction;
- S in both ranges (−0.2455; e^{−76.1});
- wK, bi, xi, g2;
- e_N = −0.00665;
- every effect of the new w_i (Lemma V, budgets, §4.2, conflicts ≈ 1.36·10⁻⁴/ln L_0, density).

**G∞-D** (independent subagent referee of the patched §4.4/§5.1, 2026-12-25). No FATAL findings.

| # | severity | finding | status |
|---|---|---|---|
| D6 | FIXABLE | ν-control still used above M_top in old-step noise families ((Bi) noise; (E) secondary families with M_CM_V up to N_j^{0.98}) | fixed: Lemma 3.2′ (pathwise centring at 0 for every old-step family above M_top) gives ν-free type-(d) terms |
| D7 | FIXABLE | the narrowed §5.1 drops what stage-j edges and R-cells need on (M_top, M_max^{(j)}]; holds only via the unstated δ′ < a + 2ε | fixed: window bound extended in §5.1; row dpw in §7 and `params_ginf.py` |
| D5 | MINOR | the η-split needs iterating with ≥ 3 pieces | noted in §4.4 |
| D9 | MINOR | typos: λ_i^{1/2}N_i^{−κ/2}(λ_jN_j^{−κ})^{1/2}; wrong cross-reference; (E) windows in product form | fixed |
| D10 | MINOR | stale "crude-bounded by B₀" line; budget row wording; Θ list and new type-(d) rows; three §7 rows missing (xi2, dpw, sw) | fixed |

D-checked and correct:
- the C1 patch: pathwise X_b ≤ 2N_j^{a}, both Rankin ranges (−0.291 = bi; −0.769), type (d), total A₀^{−0.28};
- the (E) top analogue;
- that centring at 0 costs Lemma 7.2 nothing;
- coverage of the (Bi)/(E) bias split at M_top;
- S (−0.24553; e^{−76.1}), C₀ = 3.22, branching N_i^{−0.291};
- both ξ² regimes;
- noise with (1 + η^{−1}) (N_i^{−0.391}) and the diagonal (type (d), N_j^{−0.118});
- §5.1 product-form cancellation;
- every consequence of w_i = L_i²(ln L_i)³.

**Net status.** Every finding from four reviews has a fix applied. The D6/D7 fixes follow the referee's prescription and have not
been reviewed again. G∞-D's verdict: with these edits, §4.4 and hence G∞ are closed, conditional on rev. 3 and on the remaining
[SKETCH]/[SUBST] items (K1′ §3.2, §4.2 rows, §4.3). It all remains
conditional on rev. 3, which has only been checked by same-session subagents.

