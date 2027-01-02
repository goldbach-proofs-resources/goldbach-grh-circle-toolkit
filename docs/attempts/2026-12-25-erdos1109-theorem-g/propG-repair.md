# Repair of the Prop G closure (Theorem G, Erdős #1109): the stopping-time gaps and a fix

Written 2026-12-25 by a separate Claude session (main Goldbach session), reviewing JasperHuwww's ProofMesh notes for #1109 (not included in this record)
(`lnln-doublekill.md`, `lnln-propG.md`, `REVIEW-G-Ginf-R.md`). Notation follows those files: a := δ₅ + c″ (so |R| ≥ N^{1−a−o(1)}
before τ), s = c′ ln N, k = s/(2λ), λ ≈ 1/(z₁ ln z₁), n_q ≥ 0.7q² alive classes, M_top = N^{1−(5/3)a−3ε},
ρ := (1 − (5/3)a)/2 − 2a ≈ 0.408 (Rankin gain: a cell of modulus M ≤ M_top has Rankin term 2(M/M_top)^{1/2}N^{2a} = N^{(log_N M)/2 − ρ}).

**Status: proposed repair at the same level of detail as `lnln-propG.md`. Not independently checked. Not for posting as is.**

## 1. What is wrong with propG §3–§5

The closure of propG needs, for a union bound over N^β primes and N^{2β} prime pairs,
level-1 potentials ≤ N^{−κ−β−margin} and level-2 potentials ≤ N^{−κ−2β−margin} (propG §5). Three **additive** terms
(terms not proportional to A_C² or to sub-cell potentials) are too large for that.

- **D1. Level-1 terms in the noise and in the bias, bounded with caps.**
  - The decomposition propG 2.1 gives Σ_c E_{C,c}² ∋ 5Σ_c A_{(q,c)}². propG §3 bounds it by 5n_q η₀², with η₀ = N^{β−κ/2}.
  - Summed over q and k steps, that gives c₂ ≈ (10s/z₁²)·N^{2β−κ} ≈ N^{−0.085}/polylog. propG §3 says "c₂ = o(N^{−κ})", which is false,
    because N^{2β−κ} > N^{−κ}.
  - Even with the average U_q ≤ N^{−κ} in place of the sup, c₂ ≈ (s/z₁²)N^{−κ}, which is not below N^{−κ−β}.
  - propG §4 carries "+ o(N^{−κ})" in the unrolled bound, and §5 then drops it when it states the level-1 bound Φ* ≤ N^{−0.37}.
  - The bias AM–GM step (n^{−1}ΣE² ∋ level-1 terms, giving ≈ sN^{−3κ/2}) and the 3·Var x_R term (≈ s z₁^{−2}N^{−κ}) have the same defect.
- **D2. The squarefree pick law (propG 2.2, "SF-law term").** It is bounded as an additive drift
  Σ_q n_q^{−1}·N^{β−κ/2}lnln N·(1+|A_C|) per step. That adds about (sN^{β−κ/2})² ≈ N^{−0.086} to A², which again is not below N^{−κ−β}.
- **D3. Big primes (propG 2.2, "Big primes").** The bound Σ_{q∈P_B}(κ_q(C)+κ_q(R)) ≤ N^{−ε}λ per step is a bound on a
  C-versus-R drift difference that is NOT proportional to A_C. Over k steps it is an additive drift of size up to ≈ sN^{−ε} on A_C,
  so an additive ≈ s²N^{−2ε} in Φ. With ε tiny this is far above every threshold used in §5.
  - **This cannot be fixed by retuning parameters inside propG's architecture.** Put the big-prime cut at Q₁ = N^β. The crude bound
    gives a per-step difference ≤ N^{a−β}, so an additive ≈ N^{2(a−β)} in every potential. The level-2 union bound needs
    N^{2(a−β)} < N^{−κ−2β}, that is 2a + κ < 0. Impossible.
  - So the union bound over all prime pairs has to go.

## 2. The repair in one paragraph

(R1) Pick uniformly from R (not from R ∩ SF) and discard non-squarefree picks at the end. That removes D2.
(R2) Replace the per-pair caps, and most per-prime caps, by two **weighted scalar** stopping clauses V₁, V₂. Closing them needs
only Markov, with no union bound, so their thresholds only need potentials o(N^{−κ}).
(R3) Keep per-prime caps only for q ≤ Q₀ = N^{β₀}, with β₀ small. That is where per-class sups are needed. Primes in (Q₀, Q₁] use a
crude per-class factor N^{c″}, which the Rankin sum absorbs because q > Q₀.
(R4) Decouple the big-prime cut Q₁ = N^β from Q₀ and choose β large enough that N^{2(a−β)} is below the q ≤ Q₀ union threshold.
That removes D3.
(R5) Route level-1 terms through the potentials themselves: a closed linear system with o(1) coefficients. That removes D1.
(R6) Handle survival conditioning with the unnormalised sum over picks outside the death set. The death-set correlation is a product
term bounded by √h·√U₂ ≤ V₂. No per-row (level-3) control is needed.

## 3. The repaired process and stopping time

**Process (R1).**
- D = S₂, verbatim. Lemma F (Konyagin's Lemma 10) applies unchanged.
- At step j, draw a uniformly from R_j and delete every x ≡ ±a (mod q²) for every q ∈ P_H ∪ P_B.
- If a ≡ 0 (mod q²), this deletes the single class 0 mod q². The alive set stays symmetric under c ↦ −c, so no immunity is created.
- Class 0 mod q² is an ordinary alive class with **half** the kill rate. Its prediction carries a deterministic type factor
  T_q ≤ exp(k/n_q) ≤ e^{0.22}, in Γ, exactly as the authors planned for class-0 cells.
- Output A′ := {picks a that are squarefree}.
  - Validity: p = 2 and p < z₁ as before. For q ≥ z₁, a later pick b ∉ ±a (mod q²). And 2a is squarefree because a ∈ A′ is odd and squarefree.
  - Discards: E[#non-squarefree picks before τ∧k] ≤ k·Σ_q E ρ_q(0) ≤ k·(2e^{0.22}λ + 3N^{c″−β₀} + N^{a−β}) ≤ 1.5s(1+o(1)).
    Here q ≤ Q₀ uses the per-class sup, q ∈ (Q₀, Q₁] the crude factor below, and big primes the trivial bound.
  - So by Markov, at most s·lnln N = o(k) picks are discarded w.h.p. The final constant is unchanged.
- **The SF-law term disappears.** The pick law μ is exactly R's law, μ_q = ρ_q.

**Prime ranges.**
- Q₀ = N^{β₀} ≤ Q₁ = N^β. P_H = [z₁, Q₁] are the cell primes. P_B = (Q₁, √(2N)].
- Parameters: β₀ = 0.015, κ = 0.045, β = 0.08. δ₅, c′, s, k and the class budget are as in propG §0.

**Reference law.** π_q(c) ∝ Ŷ_{(q,c)} on the alive classes. It is constant on nonzero alive classes and carries the type factor at
class 0. Put U_q := χ²(ρ_q ‖ π_q) and U₂(q,q′) := χ²(ρ_{qq′} ‖ ρ_q ⊗ ρ_{q′}).

**Stopping time τ.** τ is the first j at which any of the following holds:
- (S0) max_{q ≤ Q₀} U_q > N^{−κ} (a per-prime cap, only up to Q₀);
- (S1) V₁ := Σ_{q∈P_H} n_q^{−1}U_q > λN^{−κ};
- (S2) V₂ := Σ_{q≠q′∈P_H} q^{−2}q′^{−2}U₂(q,q′) > λ²N^{−κ};
- (S3) the |R|-clause of propG §3, unchanged.

**Per-class bounds that hold before τ.**
- q ≤ Q₀: max_c |n_qρ_q(c)/(n_qπ_q(c)) − 1| ≤ √(n_q U_q) ≤ 1.2·Q₀N^{−κ/2} = O(N^{β₀−κ/2}) → 0, by (S0).
- Q₀ < q ≤ Q₁: max_c n_qρ_q(c) ≤ 3N^{c″+o(1)}.
  - Proof: n_qρ_q(c) ≤ n_q|D∩(q,c)|/|R|. Use (S3) and the static sup |D∩(q,c)| ≤ 2d₀(q) over all level-1 cells.
  - The static sup holds w.h.p. over the halves: Lemma 10 plus a union over N^{3β} cells costs N^{a+5β−1} → 0.
  - The same argument gives static sups for level-2 cells with q, q′ ≤ Q₁ (cost N^{a+10β−1} → 0).

## 4. Modified lemmas (only the changes)

Throughout, f_q(a) := (contribution of prime q to x_C − x_R when a is picked), S_q := n_q^{−1}Σ_c E_{C,c}², and
‖·‖_μ is the L² norm under μ_q.

**L-C′ (bias, Cauchy–Schwarz over q with V₁).**
- With g(c) = μ(c) + μ(−c) for c ≠ 0 and g(0) = μ(0), and π* the common nonzero value of π_q:
  κ_q(C) − κ_q(R) = Σ_c (ρ_C − ρ_q)(c)·(g(c) − 2π*).
- For c ≠ 0, the factor g(c) − 2π* equals (μ−π)(c) + (μ−π)(−c). Weighted Cauchy–Schwarz then gives ≤ 4√2·n_q^{−1}√(W_C(q)U_q).
- The c = 0 term is the half-rate leftover ≈ (T_q − 2)n_q^{−1}(ρ_C − ρ_q)(0). Treat it as in doublekill §9: it becomes an extra edge
  to the single sub-cell C ∪ (q,0) with weight ≈ k²λq^{−6}/ε₀. Its Rankin sum is ≈ s²/(ε₀z₁³) → 0.
- Sum over q with Cauchy–Schwarz: (1+A_C)|B_C| ≤ 6√V₁·(Σ_q n_q^{−1}S_q)^{1/2} + (class-0 edges) + (big primes, see L-B′).
- In E[A²], use 2|A|·6√V₁·(ΣS/n)^{1/2} ≤ 6√V₁·(A² + Σ_q n_q^{−1}S_q) and V₁ ≤ λN^{−κ}.
  - Multiplicative coefficient over k steps: 3sλ^{−1/2}N^{−κ/2} → 0.
  - New sub-cell edge weights: 9kλ^{1/2}N^{−κ/2}q^{−2}. Rankin sum at σ = ½ is ≈ 4.5sλ^{−1/2}N^{−κ/2}lnln N → 0.
- **No per-prime cap is used.** For q with M_Cq² > M_max, S_q is crude, ≈ 2N^{a}(1 + |A_C|). The resulting additive term is
  ≈ kλ^{1/2}N^{a−κ/2}(M_C/M_max)^{1/2} ≤ N^{2a}(M_C/M_top)^{1/2}. It is absorbed into the Rankin terminal term, so there is no
  constraint κ > 2a.

**L-D′ (noise).**
- Diagonal: E_μ[f_q²] ≤ max_c(n_qμ_q(c))·4n_q^{−3}ΣE²/(1+A)².
  - For q ≤ Q₀ the factor is 1 + o(1).
  - For q > Q₀ it is ≤ 3N^{c″}. Rankin sum of these weights: Σ_{q>Q₀} 3C₁kN^{c″}q^{−3} ≈ N^{c″−2β₀}·polylog → 0, which uses 2β₀ > c″.
- Cross-prime: |Cov_μ(f_q, f_{q′})| ≤ √U₂(q,q′)·‖f_q‖_μ‖f_{q′}‖_μ. Weighted Cauchy–Schwarz with u_q = q^{−2} gives
  Σ_{q≠q′} ≤ √V₂·Σ_q q²‖f_q‖²_μ ≤ λN^{−κ/2}·Σ_q q²‖f_q‖²_μ.
  - New weights: kλN^{−κ/2}q^{−2}. Rankin sum ≈ (s/2)N^{−κ/2}lnln N → 0.
  - **No max over pairs.**
- The term 5n_qA_C²·sup_c A_{(q,c)}² (propG 2.1) is replaced by 5A_C²·Σ_c A_{(q,c)}² ≲ 5A_C²n_qU_q. That is multiplicative, with total
  coefficient ≤ 30kz₁^{−2}V₁ ≤ 15sz₁^{−2}N^{−κ} → 0. **No sup is needed.**
- Own primes r ∈ P_C: the additive term (1+A)²·4n_r^{−2}U_r (with the class factor) is routed to level-1 potentials. Weight
  4kn_r^{−2}·(1 or 3N^{c″}), which is o(1).

**L-B′ (big primes, D3).**
- Kill fraction of C via P_B for one pick, pathwise:
  max_a x_C^B(a) ≤ Σ_{q>Q₁} 2(N/(M_Cq²) + 1)/Y_C ≤ N^{a−β} + M_CN^{a−1/2}.
- Its mean is ≤ 2Σ_{q>Q₁}(N/q² + 1)/|R| ≤ N^{a−β}. Both hold up to logarithmic factors.
- **Bias:** a per-step difference b ≤ 2N^{a−β}. From 2|A|(1+|A|)b ≤ (ε₀/k)A² + (k/ε₀)b² + 2bA², the additive part is
  (kb)²/ε₀ = N^{2(a−β)+o(1)}.
- **Noise (max·mean):** for cells with M_C ≤ Q₁⁴, M_CN^{a−1/2} ≤ N^{a−β} (because 5β ≤ ½). So the per-step variance is ≤ N^{2(a−β)}
  and the total is N^{2(a−β)+o(1)}. For higher cells, propG's crude bound is kept; its coefficient is k N^{2a}M_C/(NQ₁) ≤ N^{−0.09}.
- Requirement: N^{2(a−β)} < N^{−κ−β₀}. That is the union threshold for (S0), and it is stronger than o(N^{−κ}).

**L-E′ (survival without normalising).**
- Write E[A′²1{alive′} | F] = Σ_{a ∉ Dth(C)} μ(a)(A + Δ(a))².
- This is ≤ A² + 2A·Σ_{a∉Dth} μΔ + Σ_{all a} μΔ². The last sum extends Δ by the same formula to a ∈ Dth; those terms are nonnegative.
- The noise is therefore computed under the **full** law μ, so L-D′ applies with no level-3 law.
- The prediction is defined so that Σ_a μΔ = O(λ²) (the Γ step is 1 + Σ_{r∈P_C}κ_r(R), which is c-independent). Then the drift
  under survival is −h·E_{Dth}[Δ].
- With ρ_{Dth,q} the law of the death cell (r, ±c_r) mod q²:
  h·E_{Dth}[x_C − x_R]_q = h·Σ_c(ρ_{Dth,q} − π)(c)(ρ_C − ρ_q)(±c) + O(class-0).
- The key inequality: h_r·W_{(r,−c_r)}(q) ≤ μ_r(−c_r)·W_{(r,−c_r)}(q) ≤ U₂(r,q), because U₂(r,q) = Σ_c μ_r(c)χ²(μ_{q|c} ‖ μ_q).
  Hence h√W_D ≤ √h·√U₂(r,q).
- Cauchy–Schwarz over q and (S2), which gives Σ_q q^{−2}U₂(r,q) ≤ r²λ²N^{−κ}, then bound the term by
  ≈ λN^{−κ/2}N^{c″/2}·(Σ_q n_q^{−1}S_q)^{1/2} per own prime.
  - AM–GM gives a multiplicative coefficient ≈ 2ℓsN^{(c″−κ)/2} → 0, which uses κ > c″.
  - Edge weights have Rankin sum ≈ ℓsN^{(c″−κ)/2}lnln N → 0.
  - The part with U_q in place of W_C is additive, ≈ (ℓsλ^{1/2}N^{−κ})² ≪ N^{−κ−β₀}.
- **The c-dependent Γ-correction of propG §8 item 2 is no longer needed.**

**L-V′ (Var x_R).**
- Var x_R ≤ Σ_q E_μ f_q^{R,2} + √V₂Σ_q q²‖f_q^R‖² + Var x_R^B.
- In the recursion the first two pieces are routed to level-1 potentials, with weights ≈ 12kn_q^{−2}·(class factor) and
  ≈ 4sN^{−κ/2}; both are o(1).
- Var x_R^B ≤ N^{2(a−β)}.
- Freedman for (S3) is unchanged: the total variance is ≤ k(z₁^{−2}λN^{−κ} + λ²N^{−3κ/2} + N^{2(a−β)}) → 0.

## 5. Closing the system (R5) and the stopping time

**Per-cell bound.** Let L₁ := max over level-1 cells X (any q ∈ P_H) of Φ*(X). This is finite (≤ N^{2a+o(1)}, crude). For every cell C
with M_C ≤ M_top, the recursion now reads
  Φ*(C) ≤ Φ₀(C) + Σ_q w̃_q·avg_c Φ*(C∪(q,c)) + c₁Φ*(C) + η·L₁ + e,
where:
- w̃_q collects w_q and all the new edge weights above; the branching at σ = ½ stays ≤ ¼ for large N;
- c₁ = o(1) as in propG, plus the o(1) multiplicative pieces above;
- η = O(s/z₁² + sλ^{−1/2}N^{−κ/2} + ℓs/z₁²) = o(1) collects the routed level-1 terms. A side edge to a level-1 cell (q′,c′) costs at
  most an extra factor q′/√M_C relative to C, and the weights computed above already include it;
- e = O(N^{2(a−β)+o(1)} + (ℓsλ^{1/2}N^{−κ})²) collects the genuine additive terms.

Rankin unrolling as in propG §4 (interior additive terms sum to ≤ 2(ηL₁ + e)) gives
  Φ*(C) ≤ 2(M_C/M_top)^{1/2}N^{2a+o(1)} + 2CN^{a+4ε}(M_C/N)^{1/2}Ξ_C + 2ηL₁ + 2e.
Take the max over level-1 cells: L₁ ≤ 2N^{β−ρ+o(1)} + static + 2ηL₁ + 2e. So **L₁ ≤ 3(N^{β−ρ} + e)**.

**Closure.**
- **(S0)**, union over π(Q₀) primes. For q ≤ Q₀ the cell bound gives
  E U_q ≲ N^{β₀−ρ} + ηN^{β−ρ} + e ≈ N^{2(a−β)+o(1)} = N^{−0.095}.
  So P ≤ N^{β₀+κ−0.095} = N^{−0.035} → 0.
- **(S1)**, Markov, no union. E V₁ ≤ Σ_q n_q^{−1}·[4q·M_top^{−1/2}N^{2a} + e + ηL₁] ≈ λ·(N^{−ρ+o(1)} + e).
  So P ≤ N^{κ−ρ} + N^{κ+2(a−β)} + o(1) → 0. (The weights q^{−2} turn Σ_q q·q^{−2} into lnln N, so β does not enter.)
- **(S2)**, Markov. E V₂ ≲ Σ_{q,q′} q^{−2}q′^{−2}·[qq′M_top^{−1/2}N^{2a} + e] ≈ λ²(N^{−ρ+o(1)} + e). So P → 0.
  This needs Q₁⁴ ≤ M_top, so that level-2 cells are Rankin cells.
- **Static terms:** Markov over the halves on the weighted sums. No union over roots is needed, and Konyagin's Lemma 12 is no longer used.
- **(S3):** Freedman, as above.

## 6. Constraints and the numbers (script: `params_check.py`)

With δ₅ = 0.02, c′ = 0.3δ₄, c″ ≤ 0.0124, a = 0.0324, ρ = 0.408 and (β₀, κ, β) = (0.015, 0.045, 0.08):

| # | constraint | margin |
|---|---|---|
| c1 | per-class sup at q ≤ Q₀: β₀ < κ/2 | 0.0075 |
| c2 | crude class factor absorbed by Rankin: 2β₀ > c″ | 0.0176 |
| c3 | big primes vs the (S0) union: 2(β − a) > κ + β₀ | 0.035 |
| c3′ | big primes vs (S1)/(S2): 2(β − a) > κ | 0.050 |
| c4 | big-prime max kill for level-2 cells: 5β ≤ ½ | 0.10 |
| c5 | side edges into small-q level-1 cells: β + β₀ + κ < ρ | 0.27 |
| c6 | (S1)/(S2) Rankin part: κ < ρ | 0.36 |
| c7 | death-set weights: κ > c″ | 0.033 |
| c8 | static sups for level-2 cells: a + 10β < 1 | 0.17 |
| c9 | level-2 cells below M_top: 4β < 1 − (5/3)a | 0.63 |

The final constant is unchanged: f(N) ≥ (c′δ₄/2 − o(1))(ln N lnln N)² = (1.25·10⁻⁴ − o(1))(ln N lnln N)².

## 7. What this note does NOT establish

- It re-derives only the closure (propG §2.2–§5) and the process change. Lemmas A, B and the second-order expansion
  (propG §8 item 1) are taken from the original. So are Konyagin's Lemma 10 as used, and the Γ product structure up to
  O(sℓ ln z₁/z₁³).
- The class-0 half-rate type factor must be carried through Γ and Lemma F for class-0 cells. The original authors planned this;
  it is not written out here.
- Constants C₁, the 6, the 4√2 and the like are indicative. The margins c1 and c2 are thin (about 0.008 and 0.018) but carry only
  polylog-free exponents, so retuning β₀ and κ is easy if a constant shifts.
- Theorem G∞ (`Ginf-outline.md` §6) reuses propG's per-prime stopping clauses and its 0.47/0.03 exponents. It must be re-checked
  against this repair, in particular against D3.
- Independent verification is still needed. The three defects D1–D3 are claims about the existing text; the repair is a claim about
  a modified proof.
