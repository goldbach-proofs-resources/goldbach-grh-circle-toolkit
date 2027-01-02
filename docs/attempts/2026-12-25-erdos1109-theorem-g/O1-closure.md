# Closing O1 (overlap noise) in the Theorem G write-up — second attempt

Written 2026-12-25 by the main Claude session. This is a companion to `theoremG-merged.md` (same folder). Section and lemma numbers
such as "§5" or "Lemma 5.4" refer to that file.

> **Status.** This note proposes a closure of O1. It is a sketch at the same level of detail as `theoremG-merged.md`, and **nobody
> has checked it.**
> - On the way it found a **further defect, D7**. It is in the merged write-up and in the original notes alike: an "intrinsic"
>   noise term caused by class 0.
> - D7 is repaired by a one-line change to the construction (step 0, §1).
> - With D7 repaired, the overlap noise is handled by three tools:
>   - an orthogonal (Hoeffding) decomposition of the kill fraction;
>   - a per-class stopping condition indexed by **modulus** rather than by prime size;
>   - pathwise bounds for the remaining large moduli.
> - The changed parameters pass `params_check.py`, and the companion Lean file re-checks them.
> - If this note and the merged write-up are both correct, Theorem G holds, conditional only on the external inputs K1 and K2.

## 0. Why the first attempt failed, and what changes

The earlier §9 diagnosis had two parts.
- (a) Bounding Var_μ(Ω_C) by its second moment leaves a polylog-small additive term, which the closure cannot absorb.
- (b) Moving from R's law μ to the uniform law needs per-class factors F^{(Q)} = max_b n_Qμ_Q(b) at every depth. A union bound over
  prime sets Q ⊆ [z₁, Q₀] fails from depth about 2 onwards.

New findings:
1. **(a) has a real cause, and it is not the overlaps.** If C's law were exactly uniform on alive classes, x̃_C(a) would still vary
   with a. When a ≡ 0 mod q², the pick kills one class mod q² instead of two. This "class-0 event" has probability ≈ 1/q² and moves
   every kill fraction by ≈ 1/q².
   - So Var_μ x̃_C ≥ c·Σ_q q^{−6}. Summed over k steps this is ≈ s z₁^{−4} = (ln N)^{−3+o(1)}.
   - Lemma 5.4 of the merged write-up claims Var f_q ≤ E_{μ_q}(f_q − 2/n_q)² ≤ (deviation terms). That is false at c = 0.
   - The original notes have the same problem. Their open item "class-0 Lemma F" is a symptom of it.
   - This is **D7**. It is repaired by deleting class 0 at the start (§1). After that, every pick kills exactly two classes at every
     q ∈ P_H. Under exact uniformity the kill fraction is then constant, so all remaining noise is driven by deviations.
2. **Overlaps are not a separate problem.** In the Hoeffding (ANOVA) decomposition of x̃_C under the uniform product law, the
   "overlap" content sits in components of depth ≥ 2. These are orthogonal and deviation-sized, so no inclusion–exclusion
   cancellation is needed (§2).
3. **(b) dissolves when the per-class condition is indexed by modulus.**
   - The stopping condition (S0′) asks |A_{(U,b)}| ≤ L^{−10} for every R-cell with **M_U ≤ Y = N^{0.045}**.
   - The union bound runs over about Y^{3/2} cells, each costing L^{20}·Φ*(U,b) ≤ L^{20}N^{2a}(M_U/M_top)^{1/2}. The total is
     ≈ Y²N^{2a}M_top^{−1/2} → 0.
   - For M_U > Y, a crude per-class factor (N^{c″} from static sups, or N^{a} pathwise) is absorbed by the Rankin weights,
     because Σ_{M_V > Y} M_V^{−1} ≈ Y^{−1/2} and Y^{1/2} > N^{c″}.
   - The earlier attempt took Q ⊆ [z₁, Q₀] at every depth. That includes moduli up to Q₀^{2|Q|}, which is far too many cells.

## 1. Construction change: step 0 (repairs D7)

Before the greedy starts, delete from D every n with q² | n for some q ∈ P_H:
  R₀ := D \ ⋃_{q∈P_H} {n ≡ 0 (mod q²)}.
Equivalently, class 0 mod q² is killed at time 0 for every q ∈ P_H.

Consequences:
- **Validity (Lemma 2.1)** is unaffected, because R only shrinks.
- **Every pick is q²-free for q ≤ Q₁.** So a pick is non-squarefree only if q² | a for some big prime q ∈ P_B. The expected number of
  such picks is ≤ k·Σ_{q>Q₁}(N/q² + 1)/|R| ≤ kN^{a−β+o(1)} → 0. So **with probability 1 − o(1) every pick is squarefree**, and
  |A′| = k. Lemma 2.3 and the discard bookkeeping become unnecessary.
- **Alive classes.** For every q ∈ P_H and every j, the alive classes mod q² are nonzero and closed under c ↦ −c, and c ≢ −c. Each
  pick kills exactly the two classes ±a mod q² at every q ∈ P_H.
- **Size.** |R₀| ≥ (1 − λ − o(1))|D|, so the size loss is negligible.

**Lemma O.1 (step-0 deviations).** Step 0 is a deterministic kill, the "pick" 0 applied at once to all q ∈ P_H. Define its
prediction factor as 1 − m^{(0)}_C, with m^{(0)}_C := 1 − ∏_{q∈P_H\P_C}(1 − q^{−2}). Let A_C(0⁺) be the deviation after step 0, and
put T_C := N^{2a}(M_C/M_top)^{1/2}·N^{−ε}. Then
  E[A_C(0⁺)²] ≤ 3Φ₀(C) + C·L²N^{δ₅+2ε}(M_C/N) + T_C.

*Sketch.*
- (1 + A_C)(x̃^{(0)}_C − m^{(0)}_C) is an inclusion–exclusion sum over prime sets V ⊆ P_H \ P_C of the terms
  M_V^{−1}((1 + ξ)(1 + A_{C∪(V,0)}) − (1 + A_C)), up to ξ-terms. Split the sum at M_V = Z := (M_top/M_C)^{1/2}N^{2ε}.
- *V with M_V ≤ Z.* Apply Cauchy–Schwarz with weights u_V = M_V^{−1/2}, using Σu_V ≤ L. Then apply K1 to the cells C ∪ (V,0). Here
  M_CM_V ≤ M_topN^{2ε} < N, so K1 applies, including the class-0 case that K1 already flags.
- *V with M_V > Z.* Bound pathwise. The number of n ≤ N in the progression C with M_{V′} | n for some minimal V′ with M_{V′} > Z is
  ≤ Σ_{V′}(N/(M_CM_{V′}) + 1) ≤ N^{o(1)}(N/(M_CZ^{1/2}) + Z^{1/2}Q₁). Divide by Ŷ_C. The square is
  ≤ N^{2δ₅+o(1)}(Z^{−1} + M_C²ZQ₁²/N²) ≤ T_C. This uses M_top² Q₁² < N^{2−0.04}. ∎

Lemma 5.5 is replaced by Lemma O.1: the initial potentials are those at time 0⁺.

## 2. The Hoeffding decomposition of the kill fraction

Fix a step j < τ, an alive cell C with M_C ≤ M_top, and write H′ := P_H \ P_C. Write ρ_C for the uniform law on C ∩ R, viewed through
residues mod ∏_{q∈H′}q². Write π for the uniform law on alive product classes; this is the product of the per-prime uniform laws.

Notation:
- n_q := #alive classes mod q², and p_q := 2/n_q.
- ψ_q(y, a) := 1{y ≡ ±a (mod q²)} and φ_q := ψ_q − p_q.
- c_T := ∏_{q∈H′\T}(1 − p_q) ∈ [e^{−3λ}, 1].
- x* := 1 − ∏_{q∈H′}(1 − p_q).
- For T ⊆ H′: e_T := ρ_{C,T} − π_T on alive classes mod M_T, and
  G_T(a) := E_{y∼ρ_C} ∏_{q∈T} φ_q(y_q, a_q) = Σ_b e_T(b) ∏_{q∈T} φ_q(b_q, a_q).
  The second equality holds because Σ_{b_q alive} φ_q(b_q, a_q) = 2 − n_q p_q = 0. This uses step 0: b_q and −b_q are both alive and
  distinct.

**Lemma O.2 (exact identity, orthogonality, norm).** For a ≠ y:
- (i) x̃_C^{H′}(a) − x* = Σ_{∅≠T⊆H′} (−1)^{|T|+1} c_T G_T(a). This follows by expanding ∏_q((1 − p_q) − φ_q).
- (ii) E_π[G_T G_{T′}] = 0 for T ≠ T′. The reason: averaging φ_q(b_q, ·) over alive a_q gives 0 for every alive b_q.
- (iii) ‖G_T‖²_π = ⟨e_T, K_T e_T⟩, where K_T = ⊗_{q∈T} k_q and k_q = (2/n_q)(I + S) − (4/n_q²)J. Here S is the sign flip and J is
  the all-ones matrix.
  - Each k_q has eigenvalues in {0, 4/n_q}: 4/n_q on even non-constant functions, and 0 on constants and on odd functions.
  - Hence ‖G_T‖²_π ≤ (4^{|T|}/n_T)‖e_T‖².
- (iv) The same bound holds for g_V(a) := F^C_V(a) − p^V = Σ_{b∈S_V(a)} e_V(b), with ⊗(2/n_q)(I + S) in place of K_T.
- (v) G_T = Σ_{∅≠V⊆T} (−1)^{|T\V|} p^{T\V} g_V, where p^W := ∏_{q∈W} p_q.

The term y = a, if a ∈ C, contributes exactly 1/Y_C to x̃_C. Its variance contribution is ≤ 1/(Y_C|R|). After multiplying by
(1 + A_C)²k, this is ≤ kN^{2a}M_C/N² → 0.

By Lemma 3.2 (sub-cell decomposition), (1 + A_C)²‖e_T‖² = n_T^{−2} Σ_b E^{(T)2}_{C,b} ≤ 2ν²n_T^{−2} Σ_b (A²_{C∪(T,b)} + ξ²(1 + A)²).
So (1 + A_C)²‖G_T‖²_π is a **sub-cell edge**: it carries weight 2.3·4^{|T|}n_T^{−3} on each child C ∪ (T,b).

## 3. The stopping condition (S0′) and the change of measure

Replace (S0) by:
- **(S0′)** For every U ⊆ P_H with M_U ≤ Y := N^{0.045}, and every alive product class b mod M_U: |A_{(U,b)}| ≤ ε_N/8, where
  ε_N := L^{−10}.

Under (S0′) and |ξ| ≤ ε_N/8, R's level-U law satisfies μ_U = π_U(1 + α_U) with **|α_U| ≤ ε_N**. Write X_b := (1 + ξ_b)(1 + A_b) and
X̄ := avg_b X_b. Then α_U(b) = X_b/X̄ − 1, because ν_U and A_∅ cancel in the ratio. That is why only the cells' own deviations are
needed.

Split the sets T ⊆ H′ into 𝒮 := {T : M_T ≤ Y^{1/2}} and 𝓛 := the rest. If T, T′ ∈ 𝒮, then M_{T∪T′} ≤ Y.

**Lemma O.3 (small part).** Let h_𝒮 := Σ_{T∈𝒮} (−1)^{|T|+1} c_T G_T. Then
  E_μ h_𝒮² ≤ (1 + ε_N) Σ_{T∈𝒮} ‖G_T‖²_π + ε_N (Σ_{T∈𝒮} ‖G_T‖_π)².

*Proof.* E_μ[G_T G_{T′}] = E_π[(1 + α_{T∪T′}) G_T G_{T′}]. Then use Lemma O.2(ii) and |α| ≤ ε_N. ∎

Apply Cauchy–Schwarz to the second term with u_T = M_T^{−1/2}, using Σ_T u_T ≤ Π(1 + 1/q) ≤ L. Its Rankin weight is then
≤ ε_N·L·k·Σ_T 8.4^{|T|}M_T^{−1} ≤ ε_N L² → 0.

The first term gives the **main edge family**. Its Rankin branching sum is
  Σ_T 2.3k·4^{|T|}n_T^{−2}M_T^{1/2} ≤ 2.3k·Σ_T 8.4^{|T|}M_T^{−3/2} ≈ 1.45/lnln N → 0.
- Depth 1 dominates the sum.
- **Depth ≥ 2 costs nothing extra.** The weight decays like M_T^{−3/2}.

## 4. The large part

**Rewriting.** By Lemma O.2(v), h_𝓛 := Σ_{T∈𝓛} (−1)^{|T|+1} c_T G_T = Σ_{V≠∅} κ_V g_V, where
  κ_V := Σ_{T∈𝓛, T⊇V} (−1)^{|T|+1+|T\V|} c_T p^{T\V}.
Bounds on κ_V:
- If V ∈ 𝓛, then |κ_V| ≤ Π(1 + p_q) ≤ 2.
- If V ∈ 𝒮, then every T ⊇ V in 𝓛 has M_{T\V} > Y^{1/2}/M_V. So |κ_V| ≤ Σ_{M_W > Y^{1/2}/M_V} p^W ≤ (M_V/Y^{1/2})^{1/2}·polylog. This
  uses Rankin's trick: Σ_{M_W > Z} p^W ≤ Z^{−1/2} Σ_W 2.9^{|W|} M_W^{−1/2}.

Split the V by modulus. Let X := M_max/M_C.

**(a) Not beyond: M_V ≤ X.** Apply Cauchy–Schwarz with u_V = M_V^{−1/2}:
  E_μ(Σ κ_V g_V)² ≤ L·Σ_V κ_V² M_V^{1/2} E_μ g_V².
Bound E_μ g_V² ≤ F_V‖g_V‖²_π. Since g_V ≥ −p^V, use F_V for its positive part and treat p^V separately; this is a minor point. The
per-class factor F_V is:
- ≤ 1 + ε_N for M_V ≤ Y, by (S0′);
- ≤ 4N^{c″+o(1)} for Y < M_V ≤ N^{0.38}. This uses static sups |D ∩ (V,b)| ≤ 2d₀, which hold w.h.p. by K1 and Markov: the union over
  Σ_{M_V≤N^{0.38}} M_V ≈ N^{0.57} cells costs N^{2.5·0.38+δ₅−1+ε} → 0 (constraint n3). Then apply Lemma 4.1(a).
- ≤ 2N^{a+o(1)} pathwise for N^{0.38} < M_V ≤ X.

The Rankin branching sums of these edge families (weight 2.3kL·κ_V²F_V·8.4^{|V|}M_V^{−1} after summing over children) are:

| range | bound | → 0 because |
|---|---|---|
| V ∈ 𝒮 | kL·Y^{−1/2}·#{M_V ≤ Y^{1/2}}·polylog ≤ kLY^{−1/4+o(1)} | Y is a power of N |
| V ∈ 𝓛, M_V ≤ Y | kL·Y^{−1/4}·polylog | same |
| Y < M_V ≤ N^{0.38} | kL·N^{c″}Y^{−1/2}·polylog | Y^{1/2} > N^{c″} (n1) |
| N^{0.38} < M_V ≤ X | kL·N^{a−0.19}·polylog | 0.19 > a (n2) |

**(b) Beyond: M_V > X.** Write h_b := Σ_{V beyond} κ_V g_V.
- For y ≠ a, the primes q ∈ P_H with y ≡ ±a (mod q²) satisfy ∏q² | (y − a)(y + a) after splitting by sign. So there are at most
  L/lnln N of them, and each y lies in at most N^{o(1)} sets V.
- Hence |h_b(a)| ≤ N^{o(1)}(β_C(a) + (M_C/M_max)^{1/2}). Here β_C(a) is the fraction of y ∈ C that a hits through some V with
  M_V > X.
- For each y, the set of picks a that hit y in this way is a union of S_{V′}(y) over *minimal* such V′. These satisfy
  X < M_{V′} ≤ XQ₁², and there are at most (XQ₁²)^{1/2} of them. So
  E_μ β_C ≤ Σ_{V′} 2^{|V′|} max_b μ_{V′}(b) ≤ N^{a+o(1)}(X^{−1/2} + X^{1/2}Q₁N^{−1}) ≤ N^{a+o(1)}(M_C/M_max)^{1/2}.
- Therefore (1 + A_C)² k E_μ h_b² ≤ (2 + 2A_C²)·kN^{a+o(1)}(M_C/M_max)^{1/2}.
  - Its coefficient on Φ*(C) is o(1) provided **M_top := N^{1−3a−5ε}**, which is below the old value N^{1−(5/3)a−(2/3)c″−3ε}.
  - Its additive part is ≤ (M_C/M_top)^{1/2}N^{2a}·N^{−a}. It is absorbed into the Rankin terminal term.

**(c) Combining.** Put x̃_C^{H′} − x* = h_𝒮 + h_𝓛,≤ + h_b. Add the big-prime part x_C^B, bounded as in Lemma 4.1(d), and the y = a term.
Use E(ΣX_i)² ≤ (1 + θ)EX₁² + 4(1 + θ^{−1})Σ_{i≥2}EX_i² with θ = L^{−1}. All secondary families have power-small Rankin sums, so the
factor L costs nothing. This gives:

**Lemma O.4 (replaces Lemma 5.4; no open item).** Before τ, (1 + A_C)²Var_μ x̃_C is bounded by:
- the main edge family with weights 2.4·4^{|T|}n_T^{−3}, on children C ∪ (T,b) with T ∈ 𝒮 — or for every T, which is harmless;
- secondary edge families whose Rankin branching sums are N^{−Ω(1)};
- a coefficient o(1) on A_C²;
- an additive term ≤ N^{2(a−β)+o(1)} + (M_C/M_top)^{1/2}N^{a+o(1)}.

## 5. Closing (S0′)

P(τ < k because (S0′) fails) ≤ Σ_{M_U≤Y} Σ_b 64ε_N^{−2}·E[A_{(U,b)}(τ∧k)²]. This is at most
  64L^{20}·Σ_{M_U≤Y} M_U·(4N^{2a}(M_U/M_top)^{1/2} + 4CN^{δ₅+2ε}(M_U/N)^{1/2} + 4η𝓛 + 4e).
The four pieces:
- ≤ L^{O(1)}·Y²N^{2a}M_top^{−1/2} = N^{0.09+0.065−0.449+o(1)} → 0 (n4);
- ≤ Y^{2}N^{δ₅−1/2} → 0;
- ≤ Y^{3/2}N^{2β−ρ} → 0 (n6);
- ≤ Y^{3/2}N^{2(a−β)} = N^{0.0675−0.0948} → 0 (n5).

So (S0′) holds up to time k with probability 1 − o(1). Everything else in §8 of the merged write-up is unchanged. The (S0) and
Lemma 2.3 paragraphs are no longer needed.

## 6. Parameter changes

- Q₀ and β₀ are retired.
- Y = N^{0.045} and ε_N = L^{−10} are new.
- M_top = N^{1−3a−5ε} ≈ N^{0.897}, and ρ = (log_N M_top)/2 − 2a ≈ 0.384.
- Constraints n1–n6 are added. The old c1, c2, c3 and c5 are replaced. `params_check.py` checks all of them, and the Lean file checks
  them by `norm_num`/`linarith`.

| constraint | quantity | value |
|---|---|---|
| n1 | log_N Y − 2c″ | +0.0199 |
| n2 | 0.19 − a | +0.157 |
| n3 | 1 − δ₅ − 2.5·0.38 | +0.030 |
| n4 | log_N M_top/2 − 2a − 2 log_N Y | +0.294 |
| n5 | 2(β − a) − 1.5 log_N Y | +0.027 |
| n6 | ρ − 2β − 1.5 log_N Y | +0.156 |

## 7. What still needs checking

1. **K1**, now used for:
   - class-0 cells (unchanged requirement);
   - static sups up to modulus N^{0.38} (Chebyshev only, so uniformity in l suffices).
2. **The minor point in §4(a)**: the positive and negative parts of g_V under μ versus π. g_V ≥ −p^V, so E_μg_V² ≤ F_V E_π g_V² + 2(p^V)²·(…).
   It is believed harmless, but not written out.
3. **Lemma O.1**: the pathwise part uses counts of integers in place of counts of D-elements. This loses 2^t = N^{δ₅}, and that loss
   is included in T_C. The margin M_top²Q₁² < N^{1.96} is small (≈ 0.04 in the exponent).
4. **Interaction with the rest of the merged write-up.** Lemmas 5.1–5.3, 6.1 and 7.1 and §8 were written for the old M_top and (S0).
   - Lemmas 5.2 and 5.3 never used (S0), and their crude parts only get better with the smaller M_top.
   - Lemma 6.1(ii) must now list the new c₁ contributions; all of them are o(1).
   - Someone should still re-derive Lemma 6.1 with Lemma O.4 inserted.
5. **The 1.45/lnln N branching constant.** It tends to 0 only like 1/lnln N, so the proof is purely asymptotic. No explicit N₀ is
   claimed.
6. **Global fixed point.** The new edge families all point to sub-cells, so Lemma 7.1 applies as stated. No cross-edges to unrelated
   cells were introduced. The R-side routing via 𝓛 is unchanged.
