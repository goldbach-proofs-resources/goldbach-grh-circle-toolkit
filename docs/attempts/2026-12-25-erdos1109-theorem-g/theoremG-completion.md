# Theorem G: K1 check and the written-out steps (revision 3)

Written 2026-12-25 by the main Claude session. This is a companion to `theoremG-merged.md` (rev. 1–2) and `O1-closure.md`, both in
the same folder. Where they disagree, **this file wins**.

What this file does:
- §1 checks the external input K1 against Konyagin's text.
- §2–§8 write out the items that the earlier files only sketched:
  - the recursion (Lemma 6.1);
  - the §4(a) question;
  - Lemma 3.1, Lemma O.1, the "beyond" estimate, and the (S1)/(S2) closures.
- Writing these out exposed **one more defect, D8** (§2.3). It is repaired by changing parameters (§9).

> **Status.** Two adversarial subagent referees reviewed it on 2026-12-25. Neither found a FATAL error or a GAP, and all their
> findings are repaired here (§11). It has not been checked by a human or outside this session. The argument is asymptotic only, with
> an astronomically large N₀.

## 1. K1 against the source (item 4)

**Source.** S. V. Konyagin, "Problems on the set of square-free numbers", Izv. Math. 68:3 (2004), 493–520, §6, pp. 510–516. Read from
the mathnet.ru English PDF on 2026-12-25.

**What Konyagin proves.**
- Lemma 8 (p. 510): |R(M, B)| = γM + O(N^ε) for the sifted segment, uniformly in M ≤ N, for z ≤ log N loglog N. Consequently
  ||S₁| − γ₁N| ≤ Θ(N) = O(N^ε), which is (6.6).
- Lemma 10 (p. 512). Hypotheses: **(d, P(z₁)) = 1 and d² ≤ N.** Then, for every residue l mod d²:
  - (6.8) E|B_{d,l}(S₂)| = (γ₁N/d² + O(N^ε))·2^{−t};
  - (6.9) Var|B_{d,l}(S₂)| = O(2^{−t}N^{ε}·N/d²).
- The proof begins "Without loss of generality we can assume that −d² < l ≤ 0". The residue l enters in only two places:
  - (6.10): the set {(n − l)/d² : n ∈ B_{d,l}(S₁)} is a segment with three classes removed mod 4 (R2 correction) and one class removed
    mod p² for each p ∈ P₁. This uses only (d, P(z₁)) = 1.
  - (6.19): the conditions n ≡ l (d²), n ≡ n₀ (q₁²), n ≡ −n₀ (q₂²) define one class mod (dq)². This uses only (d, q) = 1, which
    holds because q | P(z₁)/2.
- Neither step looks at l mod q² for q | d. **So (6.8) and (6.9) hold uniformly in l, including l ≡ 0 mod q² for q | d.**
- The construction of S₂ matches ours. B(p) contains one element of each antipodal pair of nonzero classes mod p² (signs ξ_{p,j}),
  P₁ = {2 < p < z₁}, z₁ ~ δ₄ log N loglog N with δ₄ ∈ (0,1), and 2^t = N^{δ₅+o(1)} (6.7).
- |S₂| concentration is (6.24) and (6.30).

**How we use K1.** For every cell C = (V, b) with V ⊆ P_H and M_C ≤ N: d = ∏_{q∈V} q is odd, its prime factors are ≥ z₁, so
(d, P(z₁)) = 1, and d² = M_C ≤ N. Every use in the write-up — Lemma 5.5, Lemma O.1 (cells C ∪ (V,0) with M ≤ M_topN^{2ε} < N), and
the static sups up to M_V ≤ N^{0.38} — has this form.

**Verdict: K1 is verified, as stated in `theoremG-merged.md` §0.** Konyagin's error term is even better than the one we assumed:
O(N^ε) instead of O(2^t). This uses only Chebyshev's inequality and the exact mean.

## 2. Two simplifications and one new defect

### 2.0 Conventions (added after review R2, findings 2 and 5)

- **Normaliser.** Throughout, the prediction starts from the deterministic Ŷ_C(0) := d₀(C) = E|D ∩ C|, including C = ∅. Revision 1's
  R̂ := |D|·∏(1 − m_∅) is retired, so A_∅(0) = |D|/E|D| − 1. This is what makes ν_{C,Q}(0⁺) = 1 exact in §4. On (S_st) (§9),
  |D| ∈ [½, 3/2]·E|D|, so |A_∅(0)| ≤ ½ and (S3) holds at time 0. The same bound at 0⁺ is the case C = ∅ of Lemma O.1.
- **Empty alive cells.** If Y_C = 0, set x̃_C := 0 and ρ_C := 0. Every term in which they appear carries a factor Z = 1 + A_C = 0, so
  all bounds hold trivially.

### 2.1 Lemma 3.1 becomes deterministic

After step 0, the alive classes mod q² (q ∈ P_H) are nonzero, closed under negation, and never self-antipodal. **Each pick kills
exactly two alive classes at every q ∈ P_H.** So n_q(j) = q² − 1 − 2j is deterministic. The martingale part of revision 1's Lemma 3.1
disappears, and only a drift bound remains (§4).

### 2.2 The §4(a) "sign" point is not an issue

E_μ g_V² = Σ_a μ_V(a) g_V(a)² ≤ (max_a n_V μ_V(a))·n_V^{−1} Σ_a g_V(a)² = F_V ‖g_V‖²_π. This holds because g_V² ≥ 0; the sign of g_V
plays no role. O1-closure §7 item 2 was a false alarm.

### 2.3 D8: big-prime noise in large cells (revision 1, Lemmas 4.1(d) and 5.4)

Revision 1 bounded Var_μ x_C^B by max·mean, with (1 + A_C)·max x_C^B ≤ N^{a−β} + M_C N^{a−1/2}.
- The second term comes from the "+1" in #{y ∈ C : y ≡ ±a (q²)} ≤ 2(N/(M_Cq²) + 1), summed over √N big primes.
- For M_C ≥ N^{0.6} it is a positive power of N. Revision 1 never absorbed it.
- These +1 terms cannot be removed pathwise. A pick can align with many elements of a thin cell, and bounding the second moment of
  the big-hit count leads back to the same count.

**Repair.**
- Use x_C^B ∈ [0, 1], so Var_μ x_C^B ≤ E_μ (x_C^B)² ≤ E_μ x_C^B.
- E_μ x_C^B = E_{y∼ρ_C} μ(a : a big-hits y) ≤ Σ_{q>Q₁} 2 max_c μ_q(c) ≤ Σ_{q>Q₁} 2(N/q² + 1)/|R| ≤ N^{a−β+o(1)}. This holds uniformly
  in C.
- The cost: the additive floor becomes E ≍ kN^{a−β} instead of N^{2(a−β)}.
- This needs β − a > max(κ, 1.5y), which forces β = 0.1 and y = 0.035 (§9).
- The old constraint c4 (β ≤ 0.1, used for cells with M_C ≤ Q₁⁴) is no longer needed. c7 and c8 belonged to the retired 𝓛-routing.

## 3. The beyond estimate (written out; used by bias, death set and noise)

Fix a cell C and put X := M_max/M_C, so X ≥ M_max/M_top = N^{2a+3ε}. Put H := P_H \ P_C. For y, a ∈ R define
P(y, a) := {q ∈ H : y ≡ ±a (mod q²)}, and let b_X(y, a) := 1 if some V ⊆ P(y, a) has M_V > X.

**Lemma B.** Before τ:
- (i) If y ≠ a, then |P(y,a)| ≤ 2L/ln z₁ + 2. Hence #{V ⊆ P(y,a)} ≤ N^{o(1)}.
- (ii) For every y ∈ R, μ{a ≠ y : b_X(y, a) = 1} ≤ N^{a+o(1)}(X^{−1/2} + X^{1/2}Q₁N^{−1}).

*Proof.*
- (i) Write P(y,a) = P₊ ∪ P₋ with P₊ := {q : q² | y − a} and P₋ := {q : q² | y + a}. Then ∏_{P₊} q² ≤ |y − a| < N and
  ∏_{P₋} q² ≤ 2N, and every q ≥ z₁.
- (ii) Order H increasingly. If b_X(y, a) = 1, let V′ be the shortest initial segment of P(y,a) with M_{V′} > X. Then
  M_{V′ minus its largest prime} ≤ X, so X < M_{V′} ≤ XQ₁².
  - The set of all such V′ has size ≤ #{W : M_W ≤ X}·π(Q₁) ≤ X^{1/2}Q₁.
  - a lies in the class set S_{V′}(y), which has 2^{|V′|} ≤ N^{o(1)} classes mod M_{V′}, and each class has μ-mass
    ≤ (N/M_{V′} + 1)/|R|.
  - Lemma 4.1(a) gives |R| ≥ N^{1−a−o(1)}.
  - Summing, μ ≤ N^{a+o(1)}[Σ_{M>X} 2^{ω}M^{−1} + X^{1/2}Q₁/N]. Rankin's trick gives Σ_{M>X} 2^{ω}M^{−1} ≤ X^{−1/2}·polylog. ∎

**Lemma S (split of the inclusion–exclusion).** For every a ∈ R,
  x̃_C^H(a) = Σ_{∅≠V⊆H, M_V≤X} (−1)^{|V|+1} F^C_V(a) + r_C(a),
with |r_C(a)| ≤ N^{o(1)} β_C(a) + ρ_C(a)(1 + X^{1/2}), where β_C(a) := ρ_C{y ≠ a : b_X(y, a) = 1}. The same holds for R, with ρ_R = μ.

*Proof.*
- For each y: 1{y killed by a via H} = Σ_{∅≠V⊆P(y,a)} (−1)^{|V|+1}. This is exact.
- For y ≠ a, the part of the sum with M_V > X is bounded by Lemma B(i).
- For y = a, P(a,a) = H. The part with M_V > X equals 1 − Σ_{M_V≤X}(−1)^{|V|+1}, which has absolute value ≤ 1 + #{V : M_V ≤ X}
  ≤ 1 + X^{1/2}.
- Average over y ∼ ρ_C. ∎

**Consequences.**
- E_μ|r_C| ≤ N^{a+o(1)}(X^{−1/2} + X^{1/2}Q₁/N) + (1 + X^{1/2})/|R|. This uses E_μ ρ_C(a) = 1/|R|.
- With X ≤ M_max this is ≤ c_C := N^{a+o(1)}(M_C/M_max)^{1/2} + N^{a+0.49+β−1+o(1)}.
- **Second moment (corrected after review R1, finding 2).** |r_C| ≤ N^{o(1)} is false: the y = a piece is
  ρ_C(a)(1 + X^{1/2}) = (1 + X^{1/2})/Y_C, and before τ nothing bounds Y_C from below. Every use carries the weight Z², so state the
  bound weighted. The y ≠ a part is ≤ N^{o(1)} pointwise (Lemma B(i)). For the y = a part, Y_C = ZŶ_C gives
  Z²E_μ[ρ_C(a)²](1 + X^{1/2})² ≤ Z(1 + X)/(Ŷ_C|R|) ≤ Z·M_max·N^{2a−2+o(1)} = Z·N^{a−1−2ε+o(1)}.
  Hence **Z²E_μ r_C² ≤ Z²N^{o(1)}c_C + Z·N^{a−1−2ε+o(1)}**. The extra term is far below the floor E.

## 4. Lemma 3.1′ (ν control, written out)

For an alive cell C and a set Q ⊆ P_H \ P_C, the sub-cell prediction ratio is
  ν_{C,Q}(j) := n_Q(j)·Ŷ_{C∪(Q,b)}(j)/((1 + ξ_b) Ŷ_C(j)).
It does not depend on b.

**Lemma 3.1′.** Before τ, |ln ν_{C,Q}(j)| ≤ 9s|Q|/z₁² + N^{−Ω(1)} = o(1) for |Q| ≤ L/(2 ln z₁). In particular ν ∈ [0.9, 1.1].

*Proof.*
- At j = 0⁺: n_Q(0⁺) = ∏(q² − 1), d₀(C ∪ (Q,b)) = d₀(C)M_Q^{−1}(1 + ξ_b), and the step-0 factors give ∏(1 − q^{−2})^{−1}. So
  ν(0⁺) = 1 exactly.
- One step: ν(j+1)/ν(j) = ∏_{q∈Q}(1 − 2/n_q)·(1 − m_{C∪Q})/(1 − m_C). The first factor is deterministic (§2.1).
- m_C − m_{C∪Q} = E_μ[fraction of R killed through Q and through no prime of P′ \ Q]. This lies between
  E_μ μ_Q(hit through Q) − O_2 and E_μ μ_Q(hit through Q), where O_2 is the overlap mass.
- E_μ μ(hit at q) = Σ_c μ_q(c)(μ_q(c) + μ_q(−c)) = (2/n_q)(1 + avg_c α_c(α_c + α_{−c})/2). This lies in (2/n_q)[1 − Ũ_q, 1 + Ũ_q].
  Inclusion–exclusion over q ∈ Q has error ≤ Σ_{q<q′∈Q} 4F_{qq′}/(n_qn_{q′}).
- O_2 ≤ Σ_{q∈Q} Σ_{q′∉Q} 4F_{qq′}/(n_qn_{q′}).
- Per-class factors: F ≤ 1 + ε_N if M ≤ Y, by (S0′); F ≤ 4N^{c″} for M ≤ N^{0.38}; F ≤ 2N^{a} otherwise (§3 of O1-closure).
- Hence |ln(ν(j+1)/ν(j))| ≤ Σ_{q∈Q}(2Ũ_q/n_q + 12λ/n_q) + (crude terms). R2, finding 4: the (1 − m_C)^{−1} expansion gives ≈ 6λ/n_q and
  O₂ gives ≈ 5.8λ/n_q. They have opposite signs, but no cancellation is used. The crude terms sum over k steps to ≤ kN^{c″}Y^{−1/2} → 0.
- Ũ_q ≤ ε_N² for q² ≤ Y. For q² > Y, Ũ_q ≤ F_q and Σ_j F_q/n_q ≤ kN^{c″}/Y → 0.
- Summing over k steps gives Σ_q 12kλ/(0.69q²) ≤ 9s|Q|/z₁² = o(1). ∎

The same bound holds with C = ∅, which gives X̄ = (1 + A_∅)/ν_Q ∈ [⅓, 3] under (S3). Lemma 3.2 holds with ν ≤ 1.1.

## 5. Lemma O.1 (step 0, written out)

Fix an alive cell C (all classes nonzero) with M_C ≤ M_top, and put H := P_H \ P_C. Let Z_V := {n ≡ 0 (mod M_V)}.
- Inclusion–exclusion gives Y_C(0⁺) = Σ_{V⊆H} (−1)^{|V|}|D ∩ C ∩ Z_V|.
- Write |D ∩ C ∩ Z_V| = d₀(C)M_V^{−1}(1 + ξ_V)(1 + A⁰_V), with A⁰_∅ = A_C(0) and ξ_∅ = 0. By Konyagin's Lemma 8,
  |ξ_V| ≤ N^{ε}M_CM_V/N.
- Ŷ_C(0⁺) = d₀(C)∏_{q∈H}(1 − q^{−2}) = d₀(C)Σ_V(−1)^{|V|}M_V^{−1}. Therefore, exactly,
  A_C(0⁺) = ∏(1 − q^{−2})^{−1} Σ_{V⊆H} (−1)^{|V|}M_V^{−1}[(1 + ξ_V)(1 + A⁰_V) − 1].

Split the sum at Z := (M_top/M_C)^{1/2}N^{2ε}.

**Small part (M_V ≤ Z, V ≠ ∅).**
- d² = M_CM_V ≤ (M_CM_top)^{1/2}N^{2ε} ≤ M_topN^{2ε} < N, so K1 applies: E(A⁰_V)² ≤ C_εN^{δ₅+ε}M_CM_V/N.
- Apply Cauchy–Schwarz with weights M_V^{−1/2}, using Σ_V M_V^{−1/2} ≤ L:
  E(Σ_{V≠∅,≤})² ≤ 2L Σ_V M_V^{−3/2}(E(A⁰_V)² + 2ξ_V²(1 + E(A⁰_V)²)) ≤ 3C_εL²N^{δ₅+ε}M_C/N.

**Large part (M_V > Z).**
- Σ_{M_V>Z}(−1)^{|V|}|D ∩ C ∩ Z_V| = Σ_{n∈D∩C} Σ_{V⊆P₀(n), M_V>Z} (−1)^{|V|}, where P₀(n) := {q ∈ H : q² | n}.
- The inner sum is ≤ 2^{|P₀(n)|} ≤ N^{o(1)} in absolute value, and it vanishes unless some V ⊆ P₀(n) has M_V > Z.
- Take minimal initial segments V′ as in Lemma B. The number of such n ≤ N in C is
  ≤ Σ_{V′}(N/(M_CM_{V′}) + 1) ≤ N^{o(1)}(N/(M_CZ^{1/2}) + Z^{1/2}Q₁).
- Divide by d₀(C) ≥ N^{1−δ₅−o(1)}/M_C and add Σ_{M_V>Z}M_V^{−1} ≤ Z^{−1/2}·polylog. The large part is
  ≤ N^{δ₅+o(1)}(Z^{−1/2} + M_CZ^{1/2}Q₁/N).
- Its square is ≤ N^{2δ₅+o(1)}(Z^{−1} + M_C^{3/2}M_top^{1/2}Q₁²N^{4ε}/N²) ≤ N^{2a−ε}(M_C/M_top)^{1/2}. This uses
  2δ₅ + 2·log_N M_top + 2β − 2 < 2a, which is constraint o1.

**Conclusion.** E A_C(0⁺)² ≤ 3Φ₀(C) + 10C_εL²N^{δ₅+ε}M_C/N + 3N^{2a−ε}(M_C/M_top)^{1/2} ≤ α(M_C/M_top)^{1/2}, with α := N^{2a+o(1)}.
The static terms satisfy this because M_C/N ≤ (M_C/M_top)^{1/2}. ∎

## 6. The one-step decomposition (bias, death set, noise)

Fix j < τ and an alive cell C with M_C ≤ M_top. Write Z := 1 + A_C, X := M_max/M_C and H := P_H \ P_C.

**Children.** For V ⊆ H with M_V ≤ X and an alive class b, the child C ∪ (V,b) has
E_{C,b}^{(V)} := n_V Z(ρ_{C,V}(b) − 1/n_V). By Lemma 3.2 and Lemma 3.1′,
  Σ_b (E^{(V)}_{C,b})² ≤ 2.5 Σ_b (A²_{C∪(V,b)} + ξ²(1 + A_{C∪(V,b)})²).

Define the edge quantities 𝔈_γ := Σ_{M_V≤X} γ_V Σ_b (E^{(V)}_{C,b})² for weight families γ.

**R-side.** Ũ^{(V)} := avg_b α_V(b)², with 𝒱, 𝒲 and the caps (S1), (S2) as in `theoremG-merged.md` §4.

### 6.1 Bias

𝔅 := E_μ x̃_C − m_C = 𝔅^H + 𝔅^B, where m_C = E_μ x̃_R^{(P′)}.

- **Small V.** By Lemma S for C and for R:
  𝔅^H = Σ_{M_V≤X} (−1)^{|V|+1} E_μ[F^C_V − F^R_V] + E_μ[r_C − r_R].
- E_μ[F^C_V − F^R_V] = Σ_b (ρ_{C,V} − μ_V)(b)·μ_V(S_V(b)) = n_V^{−1}⟨ρ_{C,V} − μ_V, Ψ_V α_V⟩. Here Ψ_V := ⊗_{q∈V}(I + S_q), and the
  identity holds because Ψ_V π_V is constant and Σ(ρ − μ) = 0.
- ‖Ψ_V‖_op = 2^{|V|}, since I + S has eigenvalues 2 and 0. Hence
  |E_μ[F^C_V − F^R_V]| ≤ 2^{|V|}n_V^{−1}(W_{C,V}Ũ^{(V)})^{1/2}, with W_{C,V} := n_VΣ_b(ρ_{C,V} − μ_V)².
- Z²W_{C,V} ≤ 2n_V^{−1}Σ_b E² + 2Z²Ũ^{(V)}.
- Cauchy–Schwarz over V gives
  **Z|𝔅^{H,≤}| ≤ √𝒱·(2𝔈_{2^{|V|}n_V^{−2}} + 2Z²𝒱)^{1/2}.**
- **Beyond:** Z|E_μ(r_C − r_R)| ≤ Z(c_C + c_R) ≤ 2Zc_C.
- **Big primes:** |𝔅^B| ≤ E_μ x_C^B + E_μ x_R^B ≤ 2N^{a−β+o(1)} (§2.3).

### 6.2 Death set

As in revision 1, 𝔇 = h_C𝔅 + Σ_{∅≠I⊆[ℓ]} (−1)^{|I|+1} μ(D_I)Δ_I, where Δ_I := E_{D_I} x̃_C − E_μ x̃_C. Apply Lemma S to x̃_C:
- **Small V.** Δ_I^{≤} = Σ_{M_V≤X} ± ⟨e_{C,V}, Ψ_V(ρ_{D_I,V} − μ_V)⟩, with e_{C,V} := ρ_{C,V} − π_V.
- The interaction identity:
  μ(D_I)(ρ_{D_I,V} − μ_V)(b) = n_I^{−1}n_V^{−1} Σ_{s∈{±1}^I} β_{I,V}(s·c_I, b).
- Bounding the row (c_I's row) by the whole matrix gives μ(D_I)‖ρ_{D_I,V} − μ_V‖ ≤ 2^{|I|}(n_In_V)^{−1/2}Ũ_β(I,V)^{1/2}.
- With Z‖e_{C,V}‖ = n_V^{−1}(ΣE²)^{1/2}, Cauchy–Schwarz over V, and Σ_V 2^{|V|}n_V^{−1}Ũ_β(I,V) ≤ 2^{−|I|}n_I𝒲:
  **Zμ(D_I)|Δ_I^{≤}| ≤ 2^{|I|/2}√𝒲·𝔈_{2^{|V|}n_V^{−2}}^{1/2}.**
  Summing over I gives a factor Σ_I 2^{|I|/2} ≤ 2.5^ℓ = N^{o(1)}.
- **Beyond:** Σ_I μ(D_I)|E_{D_I} r_C − E_μ r_C| ≤ 2^{ℓ+1}E_μ|r_C| ≤ N^{o(1)}c_C.
- **Big primes:** Σ_{a∈Dth} μ(a)x_C^B(a) ≤ E_μ x_C^B ≤ N^{a−β+o(1)}.

### 6.3 Noise

This is Lemma O.4 of `O1-closure.md`, with three changes:
- the beyond part uses Lemma S and Lemma B. Here h_𝓛 = Σ_{M_V≤X} κ_V g_V + r′, with
  |r′| ≤ N^{o(1)}β_C + Σ_{M_V>X} p^V + ρ_C(a)(2 + Y^{1/4} + 2X^{1/2}). The y = a term of the 𝓛-part equals 1 − x* − ℓ_𝒮 with
  |ℓ_𝒮| ≤ #𝒮 ≤ Y^{1/4};
- big primes use Var ≤ mean (§2.3);
- per-class factors follow §2.2.

Result:
  Z²Var_μ x̃_C ≤ (1 + L^{−1})(1 + ε_N)·Σ_{T∈𝒮} Z²‖G_T‖²_π + 𝔈_{sec} + 12L(Z²N^{o(1)}c_C + Z²N^{a−β+o(1)}) + (tiny).
Here:
- Z²‖G_T‖²_π ≤ 4^{|T|}n_T^{−3}ΣE² (Lemma O.2(iii));
- 𝔈_{sec} is the sum of the secondary families of O1-closure §4(a), plus the ε_N cross term. All of them have Rankin sums N^{−Ω(1)}.

## 7. Lemma 6.1′ (the recursion, written out; item 1)

**Survival identity.** Lemma 5.1, with the factor (1 − m_C)^{−1} restored:
  E[A′²1{alive′} | F_j] − A² ≤ 2|A|·Z|(1 − h_C)𝔅 − Σ_I ± μ(D_I)Δ_I|/(1 − m_C) + Z²(Var_μ x̃_C + 𝔅²)/(1 − m_C)².
Here m_C ≤ 3λ.

Sum over j < k for the process stopped at τ. Put ε₀ := 1/16. Every term is bounded by one of five kinds:
- (a) Θ·A² with Θ summing over steps to ≤ 4ε₀ + o(1);
- (b) child edges;
- (c) R-side terms;
- (d) α(M_C/M_top)^{1/2};
- (e) E := Ck·L·N^{a−β+o(1)}.

The R-side terms (c) are routed to potentials and never to caps, which is what fixes D1.

| source | how it is bounded |
|---|---|
| 2|A|·√𝒱(2𝔈 + 2Z²𝒱)^{1/2} (bias, small V) | ≤ √𝒱A² + 2√𝒱𝔈 + 2√𝒱Z²𝒱. Then √𝒱 ≤ (λN^{−κ})^{1/2} pathwise, and Z² ≤ 2 + 2A². This gives (a), (b) with weight k·2√𝒱·2^{|V|}n_V^{−2}·2.5, and (c) with weight 4k√𝒱 per unit of 𝒱 |
| 2|A|·2.5^ℓ√𝒲𝔈^{1/2} (death set, small V) | ≤ 2.5^ℓλN^{−κ/2}(A² + 𝔈): (a) and (b) |
| 2|A|·Z(2c_C + N^{o(1)}c_C) (beyond, bias and death) | AM–GM with θ = ε₀/k: (ε₀/k)A² + (k/ε₀)Z²N^{o(1)}c_C². Then kZ²c_C² ≤ (2 + 2A²)kN^{2a+o(1)}M_C/M_max. The coefficient is ≤ k²N^{−3ε+o(1)} → 0 because M_top = M_maxN^{−2a−3ε}. Additive part: (d) |
| 2|A|·Z·3N^{a−β} (big primes, bias and death) | AM–GM with θ = ε₀/k: additive (k²/ε₀)·9N^{2(a−β)} ≤ E |
| Z²𝔅² | ≤ 3Z²(𝔅^{H,≤})² + 3Z²(2c_C)² + 3Z²(2N^{a−β})². The first is ≤ 𝒱(2𝔈 + 2Z²𝒱) [(b), (c)], the second (a) + (d), the third (a) + (e) |
| Z²Var, main family | (b) with weight k·1.03·2.5·4^{|T|}n_T^{−3} on children with T ∈ 𝒮 |
| Z²Var, secondary families | (b) with Rankin sums N^{−Ω(1)} |
| Z²Var, beyond | 12LZ²N^{o(1)}c_C ≤ (2 + 2A²)·12LN^{o(1)}c_C. Coefficient → 0; additive (d) |
| Z²Var, big primes | 12LZ²N^{a−β}: coefficient kLN^{a−β} → 0; additive ≤ E |
| ξ-terms in Lemma 3.2 | ≤ ξ²(…): coefficient ≤ N^{−Ω(1)} on children, plus a tiny additive term |

**R-side terms (c).** They have the form (cap)·𝒱 with cap ≤ 4k(λN^{−κ})^{1/2}, plus the analogous 𝒱² piece.
- Use Ũ^{(Q)} ≤ 36·avg_{b alive}(X_b − 1)² ≤ 80·avg_{alive}A²_{(Q,b)} + 80ξ². This holds because α = X_b/X̄ − 1 and X̄ ∈ [⅓, 3]
  (Lemma 3.1′).
- Also E[avg_{alive}A²] ≤ 1.45^{|Q|}avg_{all b}Φ*(Q,b).
- So E[term] ≤ Σ_{M_Q≤M_max} w′_Q·avg_bΦ*(Q,b), with w′_Q := 320k(λN^{−κ})^{1/2}·4.2^{|Q|}M_Q^{−1}. These are **cross-edges** to R-cells
  (Q,b).

**Lemma 6.1′.** For every alive cell C with M_C ≤ M_top:
  Φ*(C) ≤ α(M_C/M_top)^{1/2} + E + ¼Φ*(C) + Σ_{children} w(C,C′)Φ*(C′) + Σ_{R-cells} w′Φ*(C″) + (similar 𝒱² terms).
The weights satisfy:
- Σ w(C,C′)(M_{C′}/M_C)^{1/2} ≤ 2.6k·Σ_T 8.4^{|T|}M_T^{−3/2} + N^{−Ω(1)} ≤ 2.3/lnln N + N^{−Ω(1)}. Review R1, finding 3: the
  factor is 2·1.1² = 2.42, and the sum runs over all ≈ M_T classes, dead children included, which costs up to 1.45^{|T|};
- Σ w′·(α(M_Q/M_top)^{1/2} + E) ≤ N^{−κ/2+o(1)}(αM_top^{−1/2} + E).
Children with M > M_top satisfy Φ* ≤ B₀ := 4N^{2a+o(1)} ≤ α, by Lemma 4.1(b).

Dividing by ¾ gives the inequality in the form required by Lemma 7.2. Branching is (4/3)(2.3/lnln N + o(1)) ≤ ½, the cross-edge sum is
≤ ¼, and the input satisfies a ≤ (4/3)B.

## 8. Lemma 7.2 (fixed point with cross-edges; formalised in the Lean file)

**Lemma 7.2.** Let the node set be finite and let B > 0. Suppose:
- (1) Φ(C) ≤ B(C) on terminal nodes;
- (2) on all other nodes, Φ(C) ≤ λ_a B(C) + Σ w(C,C′)Φ(C′) + Σ w′(C,C″)Φ(C″), with w, w′ ≥ 0;
- (3) Σ w(C,C′)B(C′) ≤ ½B(C) and Σ w′(C,C″)B(C″) ≤ ¼B(C).

Then Φ ≤ max(1, 4λ_a)·B everywhere.

*Proof.* Let Θ := max Φ/B, attained at C₀. If C₀ is terminal, Θ ≤ 1. Otherwise Θ ≤ λ_a + ¾Θ. ∎

**Applying it.**
- Take B(C) := α(M_C/M_top)^{1/2} + E. Then (1) holds for M_C > M_top because B ≥ α ≥ B₀.
- The children part of (3) follows from Σ w(M′/M)^{1/2} ≤ ½ and M′ ≥ M. This is formalised as `child_condition` in the Lean file.
- The cross part of (3) holds because B(C) ≥ αM_top^{−1/2} + E for every C.

**Theorem (potential bound).** Before closure, for every cell C with M_C ≤ M_max:
  Φ*(C) ≤ 6(N^{2a+o(1)}(M_C/M_top)^{1/2} + CkLN^{a−β+o(1)}).

## 9. Closure, written out, and the final parameters

**Time-0 clause (added after review R1, finding 1).** Let (S_st) be the F₀-measurable event that
- |D| ∈ [½, 3/2]·2^{−t}γ₁N, and
- every static sup holds for M_V ≤ N^{0.38}.

τ := 0 if (S_st) fails. Otherwise τ is the first failure time of (S0′)–(S3). Then every "before τ" statement may use the static bounds
F_V ≤ 8N^{c″} (Y < M_V ≤ N^{0.38}) and |R| ≥ N^{1−a−o(1)} pathwise. On the failure of (S_st) the stopped potential is just Φ₀,
which K1 bounds directly. The probability of failure is counted below under "Static events".

**Parameters.** β = 0.1 (Q₁ = N^{0.1}), y = 0.035 (Y = N^{0.035}), κ = 0.045, M_top = N^{1−3a−5ε}, ρ := (log_N M_top)/2 − 2a ≈ 0.383,
and E = N^{a−β+o(1)} = N^{−0.0674+o(1)}.

Each probability is evaluated at τ ∧ k. We have P(τ < k) ≤ P((S_st) fails) + P((S3) fails at τ ∧ k) + Σ_{other clauses}
P(the clause fails at τ ∧ k **and (S3) holds at τ ∧ k**). For (S2) we also intersect with "(S1) holds".

This intersection was added after review R2, finding 3. The R-side bound Ũ^{(Q)} ≤ 80·avg A² + 80ξ² needs X̄ ∈ [⅓, 3] **at time τ**,
that is (S3) at τ. ν(τ) is fine because it depends only on steps before τ. The case where (S3) fails at τ is the (S3) term itself.

- **(S0′).** P ≤ 64L^{20}Σ_{M_U≤Y} M_U·6(α(M_U/M_top)^{1/2} + E) ≤ L^{O(1)}(Y²N^{2a}M_top^{−1/2} + Y^{3/2}E). This → 0 by
  n4 (2y + 2a − (log_N M_top)/2 < 0) and n5 (1.5y < β − a).
- **(S1).** E𝒱 ≤ Σ_{M_Q≤M_max} 2^{|Q|}n_Q^{−1}(80·1.45^{|Q|}avg_bΦ* + 80ξ²) ≤ 480(αM_top^{−1/2}Σ_Q 4.2^{|Q|}M_Q^{−1/2} + EΣ_Q 4.2^{|Q|}M_Q^{−1})
  ≤ N^{−ρ+o(1)} + 2500λE. So P ≤ N^{κ}(N^{−ρ+o(1)}/λ + 2500E) → 0, by c6 (ρ > κ) and s1 (β − a > κ).
- **(S2).** β² ≤ 4(α_{IQ}² + α_I² + α_Q² + α_I²α_Q²). So
  𝒲 ≤ 4Σ_U 4^{|U|}n_U^{−1}Ũ^{(U)}·1{|U|≥2} + 24λ𝒱 + 4𝒱².
  - The first sum has expectation ≤ N^{−ρ+o(1)} + O(λ²E), because sets U with |U| ≥ 2 carry Σ 8.4^{|U|}M_U^{−1} ≤ (8.4λ)²·e^{8.4λ}
    (the weight 4^{|U|}·1.45^{|U|}n_U^{−1}; constant corrected after R2, finding 4).
  - On the event that (S1) holds, 𝒱² ≤ λN^{−κ}𝒱.
  - So P((S2) fails, (S1) holds) ≤ N^{κ}λ^{−2}(N^{−ρ+o(1)} + O(λ²E) + 30λE𝒱-terms) → 0.
- **(S3).** P ≤ 4Φ*(∅) ≤ 24(αM_top^{−1/2} + E) → 0.
- **Static events.**
  - |D| ∈ [½, 3/2]·2^{−t}γ₁N w.h.p. (Konyagin (6.30)).
  - Static sups for M_V ≤ N^{0.38}: P ≤ Σ_{M_V≤N^{0.38}} M_V·4C_εN^{δ₅+ε}M_V/N → 0 (n3).
- **Conclusion.** With probability 1 − o(1):
  - τ = k and |R_j| ≥ N^{1−a−o(1)} > 0 for all j < k;
  - every pick is squarefree (§1 of O1-closure);
  - the picks are admissible (Lemma 2.1, formalised).

  So f(N) ≥ k = (c′δ₄/2 + o(1))(ln N lnln N)². ∎

**Constraint table** (checked by `params_check.py` and in Lean):

| id | quantity > 0 | value |
|---|---|---|
| n1 | y − 2c″ | +0.0099 |
| n2 | 0.19 − a | +0.157 |
| n3 | 1 − δ₅ − 0.95 | +0.030 |
| n4 | log_N M_top/2 − 2a − 2y | +0.313 |
| n5 | β − a − 1.5y | +0.0149 |
| s1 | β − a − κ | +0.0224 |
| c6 | ρ − κ | +0.338 |
| o1 | 2a − (2δ₅ + 2 log_N M_top + 2β + 3ε − 2) | +0.028 (with ε terms; R1 finding 4) |
| b1 | 1 − a − (1 − a)/2 − β (Lemma B, +1 piece vs X ≤ M_max) | +0.384 |

## 10. Remaining risks (for the reviewer)

1. **Asymptotic only.** The branching constant 2.3/lnln N and the beyond margin N^{−1.5ε+1.39/lnln N} need lnln N ≳ 10³; no usable
   explicit N₀ exists.
2. **The (1 − h_C) and (1 − m_C) factors, and the ν, ξ bookkeeping.** These are constant-factor items; check the weights in §7.
3. **Coverage of the edge families in §7.** Each family is believed covered by its Rankin estimate (O1-closure §4(a) table and §7
   here). The table should be checked line by line against Lemma 5.1.
4. **Lemma B(ii) uses only crude per-class bounds.** The "+1" piece is fine for every X ≤ M_max (b1).
5. **G∞ is not covered by any of this.** It has its own record, `docs/attempts/2026-12-25-erdos1109-theorem-ginf.md`.

## 11. Review log

**R1 — noise half** (independent subagent referee, 2026-12-25). No FATAL and no GAP. It rederived Lemma O.2, the change of measure, the
per-class factors, every Rankin row of O1-closure §4(a), Lemma B and Lemma S, and found no polylog-small additive term.

| # | severity | finding | status |
|---|---|---|---|
| 1 | FIXABLE | the static-sup and |D| events are not clauses of τ; on failure Φ could reach N^{+0.036} | fixed: time-0 clause (S_st), §9 |
| 2 | FIXABLE | the claim |r_C| ≤ N^{o(1)} is false; the y = a piece is (1 + X^{1/2})/Y_C | fixed: Z²-weighted bound, §3 |
| 3 | MINOR | sub-cell factor 2.42 and dead children make the depth-1 branching up to 2.3/lnln N | fixed: §7 |
| 4 | MINOR | the O1-closure Lemma O.1 margin M_top²Q₁² < N^{1.96} fails at β = 0.1; o1 should include ε terms | superseded by §5; table corrected |
| 5 | MINOR | asymptotic only; margins such as N^{−1.5ε + 1.39/lnln N} need lnln N ≳ 10³ | recorded in §10 item 1 |
| 6 | MINOR | O1-closure §2 counts the y = a term twice (harmless) | §6.3 is the correct version |

R1's verdict: the noise analysis holds after fixes 1–2, asymptotically, for extremely large N.

**R2 — recursion and closure half** (independent subagent referee, 2026-12-25). No FATAL. It checked:
- K1 against Konyagin's text (uniform in l, class 0 included, every modulus has d² ≤ N);
- Lemma 5.1 and the bias and death-set identities;
- coverage of the §7 table term by term;
- every additive term against E;
- the cross condition of Lemma 7.2 for every C, and that the Lean lemma matches it;
- the stopped-process logic (no circularity);
- (S0′) from the potentials;
- n_q deterministic at all q ∈ P_H;
- Lemma O.1's exponents;
- the final count.

| # | severity | finding | status |
|---|---|---|---|
| 1 | FIXABLE | static events are not in τ (same as R1-1) | fixed: (S_st), §9 |
| 2 | FIXABLE | two normalisers for A_∅; ν(0⁺) = 1 needs d₀ | fixed: §2.0 |
| 3 | FIXABLE | closing (S1)/(S2) needs (S3) at τ (X̄(τ) ∈ [⅓, 3]) | fixed: §9 intersection |
| 4 | MINOR | constants: 8.4 not 4.2 in (S2); 12λ not 7λ in Lemma 3.1′; three classes mod 4 in (6.10); dropped ξ²A² term | fixed (the last is N^{−Ω(1)}A², absorbed in the ξ row of §7) |
| 5 | MINOR | convention needed for empty alive cells | fixed: §2.0 |
| 6 | REMARK | N₀ astronomically large (lnln N ≳ 900) | recorded in §10 item 1 |

R2's verdict: this part holds as a sketch after three local repairs, none of which changes an exponent.

**Net status after R1 and R2.** No referee found a FATAL error or a GAP. All findings have been repaired in this file. Both referees
were subagents of the same session that wrote the proof, so this is **not** an independent human check. The reviewers' own words
include "holds as a sketch".

## 12. Simplification found while rebuilding G∞ (2026-12-25; unreviewed)

**Lemma 5.1′.** E[A′²1{alive′} | F_j] = Σ_{a∉Dth}μ(a)(A + Δ(a))² ≤ Σ_{all a}μ(a)(A + Δ(a))², where Δ is the extended deviation, which
is defined for every a.

Consequences:
- The cross term is 2|A|·Z|𝔅|/(1 − m_C), with no death-set part.
- §6.2 (death set) and its row in the §7 table are unnecessary.
- The cap (S2) was used only there, so it can be dropped from τ and from §9.

This only removes terms, and all bounds above remain valid. See `Ginf-rev3.md` §0 item 2.
