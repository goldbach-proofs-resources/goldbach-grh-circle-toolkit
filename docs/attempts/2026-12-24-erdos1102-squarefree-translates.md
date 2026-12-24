---
outcome: partial
route: exact CRT interval counts with Brun-Bonferroni; grouped CRT covering; Selberg and Rosser-type majorants; small-square CRT covering
blocker: improving x^(2/3) for A(x) needs rarity of simultaneous small linear relations among prime squares
---
# Erdős #1102: the property-Q growth threshold is exp(Θ(√j)), with sharper bounds for admissible sets

> **Status: research-stage, written proofs only.** Nothing here is refereed or formalised in Lean. The results improve
> theorems of van Doorn and Tao, [arXiv:2512.01087](https://arxiv.org/abs/2512.01087) (v2, 7 Dec 2025; cited below as
> vdT). They do not resolve the part of [Erdős #1102](https://www.erdosproblems.com/1102) that the problem page lists
> as open (whether 2^n ± 1 and n! ± 1 have property P). For toolkit purposes this is `literature_reference`-type
> material, not `direct_import`.

## Summary

| Quantity | vdT (v2) | This record |
| :--- | :--- | :--- |
| Growth guaranteeing property Q (admissible A) | a_j ≥ exp(Cj / log j) infinitely often (Thm 4) | a_j ≥ exp(C√j) infinitely often (Theorem Q\*) |
| Admissible A without property Q | a_j ≥ exp(c √(j / log j)) (Thm 6) | a_j ≥ exp(c√j) (Theorem Q†) |
| Threshold | between the two lines above | **exp(Θ(√j))** (Corollary) |
| Upper bound for A(x) − 6x/π² | O(x^{4/5}) (Thm 9) | (C + o(1)) x^{2/3} / (log x)^{4/3}, C = 27/(2^{1/3}π^{4/3}) ≈ 4.66 (Theorem A⁺) |
| Lower bound for A(x) − 6x/π² | ≫ √x / log x (Thm 9) | ≫ √x / √(log x · log log x) (Proposition A′) |

The proofs use only CRT, inclusion–exclusion with exact interval counts, and standard sieve majorants. No
level-of-distribution input is needed.

## Definitions and baseline

- A ⊆ ℕ is **admissible** if for every prime p some residue class mod p² contains no element of A.
- A has **property Q** if there are infinitely many n with n + a squarefree for every a ∈ A with a < n. A sequence with
  property Q is admissible (vdT).
- A(x) := max |A ∩ [1, x]| over admissible A.
- vdT prove: Thm 4 (property Q if a_j ≥ exp(Cj/log j) for infinitely many j, any C > 4); Thm 5 (a good n in each gap if
  a_j ≥ max(exp(5j/log j), a_{j−1} + a_{j−1}^{10/11})); Thm 6 (an admissible A ⊆ SF without property Q and with
  a_j ≥ exp(c√(j/log j))); Thm 9 (√x/log x ≪ A(x) − 6x/π² ≪ x^{4/5}).

In terms of counting functions, vdT placed the threshold for |A ∩ [1, x]| between log x · log log x and
(log x)² log log x. Theorems Q\* and Q† place it at (log x)².

## 1. Theorem Q\* (sufficiency)

**Theorem Q\*.** There is an absolute c > 0 (c = 1/(200e³) works) with the following property. If A is admissible and
|A ∩ [1, x]| ≤ c (log x)² for arbitrarily large x, then A has property Q. In particular a_j ≥ exp(C√j) for infinitely
many j (C = c^{−1/2}) suffices.

*Proof.* Fix a large x with j := |A ∩ [1, x]| ≤ c (log x)², and write A_x = A ∩ [1, x]. Set
z = (log x)/5, W = ∏_{p ≤ z} p² = x^{2/5 + o(1)}, z₂ = (log x)³ and z₃ = x^{1/20}.

*Setup.* By admissibility and CRT there is b with A ∩ (b + p²ℤ) = ∅ for all p ≤ z. Let
𝒩 = {n ∈ (x/2, x] : n ≡ −b (mod W)}. For n ∈ 𝒩 and a ∈ A_x:
- if p ≤ z, then n + a ≡ a − b ≢ 0 (mod p²);
- if p > √(2x), then n + a ≤ 2x < p².

So n ∈ 𝒩 is good (n + a squarefree for all a ∈ A_x) iff n ∉ F_p := {−a mod p² : a ∈ A_x} for every
z < p ≤ √(2x). Put ω_p = |F_p| ≤ j and u_p = ω_p/p² ≤ j/z² ≤ 25c ≤ 1/2, and
κ := Σ_{z<p≤z₂} u_p ≤ (1 + o(1)) j/(z log z) ≤ 6c log x / log log x, Π := ∏_{z<p≤z₂} (1 − u_p) ≥ e^{−2κ} = x^{−o(1)}.

*Exact counts.* For distinct primes p₁, …, p_k ∈ (z, √(2x)] and classes c_i mod p_i², CRT gives
#{n ∈ 𝒩 : n ≡ c_i (mod p_i²) for all i} = x/(2W d²) + θ with |θ| ≤ 1, where d = p₁⋯p_k.

*Step 1 (Brun–Bonferroni on (z, z₂]).* Consider the events E_{p,c} = {n ≡ c (mod p²)} for p ∈ (z, z₂] and c ∈ F_p.
Events at the same prime are disjoint, so only sets S of events at distinct primes contribute. Let m be the least odd
integer with m ≥ max(e³κ, 3). The Bonferroni inequality of odd order m gives

#{n ∈ 𝒩 avoiding every E_{p,c}} ≥ (x/2W)(Π − e_{m+1}(u)) − T_m,

where e_k is the k-th elementary symmetric function of (u_p) and T_m ≤ (jπ(z₂) + 1)^m bounds the number of sets S
with |S| ≤ m. (The tail Σ_{k>m} (−1)^k e_k is at most e_{m+1}, since e_{k+1} ≤ e_k κ/(k + 1) < e_k for k ≥ m.) Also
e_{m+1} ≤ (eκ/(m + 1))^{m+1} ≤ e^{−2(m+1)} ≤ e^{−2κ} e^{−4} ≤ Π/8.

*Step 2 (relative union bound on (z₂, z₃]).* For such p and c ∈ F_p, the even-order (m + 1) Bonferroni upper bound gives

#{n ∈ 𝒩 : n ≡ c (mod p²), n avoids the Step 1 events} ≤ (x/(2Wp²))(Π + e_{m+2}) + T_{m+1} ≤ (9/8) Π x/(2Wp²) + T_{m+1}.

Summing over p > z₂ and c ∈ F_p gives at most (9/8) Π (x/2W) · 2j/(z₂ log z₂) + jπ(z₃) T_{m+1}
= o(Π x/2W) + jπ(z₃) T_{m+1}.

*Step 3 (p > z₃).* #{n ∈ 𝒩 : n ≡ −a (mod p²) for some a ∈ A_x and z₃ < p ≤ √(2x)} ≤ j(x/(2W z₃) + π(√(2x)))
≤ x^{0.55 + o(1)}.

*Count.* log(jπ(z₂) + 1) ≤ 5 log log x and m + 2 ≤ e³κ + 4, so
log T_{m+1} ≤ (e³κ + 4) · 5 log log x ≤ 30e³c log x + O(log log x) = 0.15 log x + O(log log x).
Hence T_{m+1} ≤ x^{0.15 + o(1)}, and

#good n ≥ (7/8 − o(1)) Π x/(2W) − x^{0.2 + o(1)} − x^{0.55 + o(1)} ≥ x^{0.6 − o(1)} > 0.

So some n ∈ (x/2, x] has n + a squarefree for all a ∈ A_x ⊇ A ∩ [1, n − 1]. Letting x run through the given sequence
gives infinitely many such n. ∎

**Regular variant.** Suppose that for all large j, a_j − a_{j−1} ≥ a_j^{1/2+δ} and j ≤ cδ²(log a_j)². Then for all large j
some n ∈ (a_{j−1}, a_j) has n + a_i squarefree for all i < j. (Compare vdT Thm 5.) The proof is the same with
𝒩 ⊆ (a_{j−1}, a_j), x = a_j, A′ = A ∩ [1, a_{j−1}], z = (δ/4) log x (so W = x^{δ/2 + o(1)}) and z₃ = x^{δ/10}. The
term jπ(√(2x)) of Step 3 needs |𝒩| ≥ x^{1/2 + δ/2 − o(1)}, which is where the gap hypothesis enters, and u_p ≤ 1/2
needs j ≤ z²/2.

## 2. Theorem Q† (sharpness)

**Theorem Q†.** There is an admissible A ⊆ SF without property Q such that |A ∩ [1, x]| ≪ (log x)² for all large x,
that is, a_j ≥ exp(c√j) for all large j.

*Construction.* Fix ε > 0, a large x₁, x_{k+1} = x_k² and y_k = (1 + ε) log x_k, so that ∏_{q ≤ y_k} q² = e^{2θ(y_k)} > x_{k+1}.
Let A = ⋃_k B_k with B_k ⊆ (x_k/2, x_k] ∩ SF such that

(Cov) for every prime q ≤ y_k, B_k meets every nonzero residue class mod q².

*No property Q.* Let n ∈ (x_k, x_{k+1}]. Every a ∈ B_k satisfies a < n. If n ≢ 0 (mod q²) for some q ≤ y_k, then by (Cov)
some a ∈ B_k has a ≡ −n (mod q²), so n + a is not squarefree. Otherwise ∏_{q ≤ y_k} q² divides n, which is impossible
because that product exceeds x_{k+1} ≥ n. So no n > x₁ works.

*Admissible.* A ⊆ SF misses the class 0 mod p² for every p.

*Size.* If |B_k| ≪ (log x_k)², then for x ∈ [x_k, x_{k+1}], |A ∩ [1, x]| ≤ Σ_{i ≤ k+1} |B_i| ≪ (log x)² (a geometric sum).

*Building B_k with |B_k| = O(y²), where y = y_k and x = x_k.* Partition the primes q ≤ y into groups:
- a small group G₀ = {p ≤ P₀}, with P₀ an absolute constant;
- for each dyadic range (P, 2P] ⊆ (P₀, y], subgroups G with Q_G := ∏_{q ∈ G} q² ≤ x^{1/4}. Since
  θ(2P) − θ(P) = (1 + o(1))P and P ≤ y, each dyadic range needs at most 1 + 8(1 + o(1))P/log x ≤ 11 subgroups.

For each group put L_G = C_G (max_{q ∈ G} q)², with C_G = 4 for the dyadic subgroups and C₀ = 4π(P₀) + 4 for G₀.

1. *Shift.* Choose s ∈ ℤ/Q_G and let I_G = {i ∈ [0, L_G) : i + s ≢ 0 (mod p²) for all p ∈ G}. **Claim:** s can be
   chosen so that for every q ∈ G and every c ≢ 0 (mod q²) some i ∈ I_G has i + s ≡ c (mod q²).
   For a pair (q, c) the candidates are i_l = i₀ + l q² for 0 ≤ l < C_G, where i₀ ∈ [0, q²) and i₀ ≡ c − s (mod q²).
   They lie in [0, L_G). Candidate l fails iff p² | i_l + s for some p ∈ G \ {q}.
   - G₀: for each p, failure is one residue class of l mod p², so p kills at most C₀/p² + 1 candidates. In total at most
     C₀ Σ_p p^{−2} + π(P₀) < 0.46 C₀ + C₀/4 < C₀ candidates fail. This holds for every s.
   - Dyadic G ⊆ (P, 2P]: since p² > 4 > |l − l′|, each p kills at most one l. Given s mod q², the residues s mod p²
     (p ∈ G \ {q}) are independent and uniform (CRT). Hence P(all C_G candidates fail) ≤ (Σ_{p ∈ G} p^{−2})^4
     ≤ (2/(P log P))^4. The number of pairs (q, c) is at most 8P³/log P, so the expected number of pairs with no
     surviving candidate is at most 128/(P (log P)^5) < 1 for P > P₀. So a good s exists.
2. *Lift.* For each i ∈ I_G choose an integer t in the range x/(2Q_G) < t ≤ (x − L_G − Q_G)/Q_G with
   e_i := i + s + tQ_G squarefree. Then x/2 < e_i ≤ x. The range has length T′ ≥ x/(3Q_G) ≥ x^{3/4}/3. Moreover:
   - for p ∈ G: e_i ≡ i + s ≢ 0 (mod p²);
   - for p ∉ G with p ≤ √x: p ∤ Q_G, so exactly one class of t mod p² is forbidden, and the forbidden t number at most
     Σ_p (T′/p² + 1) ≤ 0.46 T′ + π(√x) < T′;
   - for p > √x: e_i ≤ x < p².

   So e_i ∈ (x/2, x] ∩ SF and e_i ≡ i + s (mod q²) for q ∈ G. This gives (Cov) for the primes of G.

Put B_k = ⋃_G {e_i : i ∈ I_G}. Then |B_k| ≤ Σ_G L_G ≤ C₀P₀² + Σ_{dyadic P} 11 · 4 · (2P)² ≪ y² ≪ (log x_k)². ∎

**Why both of the vdT gaps close.**
- vdT Thm 4 uses a union bound for all p > (log x)/10, which needs the forbidden mass Σ j/p² to stay below 1. Treating
  (z, (log x)³] by Brun's sieve with exact counts needs only Π ≥ x^{−small}. The remaining obstruction is local: u_p < 1
  at p ≈ log x, that is, j ≲ (log x)². Theorem Q† shows this obstruction is real.
- vdT Thm 6 uses a random set, which pays a coupon-collector factor log log x to cover every class mod p². Grouping the
  primes, so that a candidate can only be killed by primes of its own group, removes that factor.

## 3. Corollary

**Corollary.** Among admissible sequences, the growth threshold for property Q is a_j = exp(Θ(√j)). Precisely:
a_j ≥ exp(C√j) for infinitely many j implies property Q, while some admissible A ⊆ SF with a_j ≥ exp(c√j) for all
large j fails property Q.

## 4. Upper bounds for A(x)

Throughout, A(x) = max over classes (b_p) of #{n ≤ x : n ≢ b_p (mod p²) for all p}. For squarefree d, C_d denotes the
CRT class mod d² with n ≡ b_p (mod p²) for every p | d; it has exactly x/d² + θ_d elements in [1, x], |θ_d| ≤ 1.

**Proposition A.** A(x) − 6x/π² ≪ x^{2/3}.

*Proof.* Selberg's Λ² sieve with λ₁ = 1 and λ_d = 0 for d > D gives

#survivors ≤ Σ_{n ≤ x} (Σ_{d : n ∈ C_d} λ_d)² = Σ_{d₁, d₂ ≤ D} λ_{d₁} λ_{d₂} (x/[d₁, d₂]² + r_{d₁,d₂}), |r| ≤ 1.

With the optimal weights for density g(d) = 1/d², the main term is x/G(D) with G(D) = Σ_{d ≤ D} μ²(d) ∏_{p | d} 1/(p² − 1),
and |λ_d| ≤ 1. Since G(∞) = ∏_p p²/(p² − 1) = ζ(2) and G(∞) − G(D) ≤ ζ(2) Σ_{d > D} d^{−2} ≪ 1/D, the survivor count is
at most 6x/π² + O(x/D) + D². Take D = x^{1/3}. ∎

**Theorem A⁺.** A(x) − 6x/π² ≤ (C + o(1)) x^{2/3}/(log x)^{4/3}, with C = 27/(2^{1/3}π^{4/3}) ≈ 4.66.

*Proof.* Fix classes b_p and put y = √x. Let R_p = {n ≤ x : n ≡ b_p (mod p²)} and P_n = ∏{p ≤ D : n ∈ R_p}, with D ≤ y
to be chosen. Dropping the primes in (D, √x] only enlarges the surviving set, so |A| ≤ Σ_{n ≤ x} 1[P_n = 1].

*Parity majorant (Rosser type).* Write a squarefree d with its primes in decreasing order, d = p₁p₂⋯p_r. Let
𝒟 = {d : p₁⋯p_m ≤ y for every odd m ≤ r}. Then for every squarefree P,

1[P = 1] ≤ Σ_{d | P, d ∈ 𝒟} μ(d).

Each d | P with d ∉ 𝒟 factors uniquely as e · p · f, where e ∈ 𝒟 is its longest prefix in 𝒟, the first violation occurs
at the odd length ω(e) + 1 (so ep > y), and f collects the remaining smaller primes. Summing μ over f gives
Σ_{d | P, d ∉ 𝒟} μ(d) = Σ_{(e, p)} μ(ep) · 1[P has no prime factor below p] ≤ 0, because ω(ep) is odd. Since
Σ_{d | P} μ(d) = 1[P = 1], the majorant follows. (Brute-force check: `rosser_check.py`, 20000 random cases, 0 violations.)

*Shape of 𝒟.* Every d ≤ y lies in 𝒟. If d ∈ 𝒟 and d > y, then r = ω(d) is even and p₁⋯p_{r−1} ≤ y < d, so μ(d) = +1.

*Summing over n.* Let N(d) = #{n ≤ x : n ∈ R_p for all p | d} = x/d² + θ_d. Then

|A| ≤ Σ_{d ≤ y, P⁺(d) ≤ D} μ(d)(x/d² + θ_d) + Σ_{d ∈ 𝒟, d > y} N(d) ≤ x ∏_{p ≤ D}(1 − p^{−2}) + O(√x) + T,

where T = Σ_{even m ≥ 2} T_m and T_m = #{d ∈ 𝒟 : ω(d) = m, d > y, P⁺(d) ≤ D, N(d) = 1} (for d > y, d² > x, so N(d) ≤ 1).
The main term is 6x/π² + (6/π² + o(1)) x/(D log D).

*Bounding T.*
- T₂ ≤ #{q < p ≤ D primes : pq > y} ≤ π(D)²/2.
- T₄ ≤ #{e ≤ y : ω(e) = 3} · π(y^{1/3}) ≪ y^{4/3}(log log y)²/(log y)² = o(x^{2/3}/(log x)^{4/3}), because p₄ < p₃ ≤ e^{1/3}.
- For even m ≥ 6, T_m ≤ #{e ≤ y : ω(e) = m − 1} · π(y^{1/(m−1)}), so Σ_{m ≥ 6} T_m ≪ y^{6/5} log y.

*Optimising D.* Take D = λ(x log x)^{1/3}. The bound becomes [18/(π²λ) + (9/2)λ²] · x^{2/3}/(log x)^{4/3}, minimised at
λ = (2/π²)^{1/3} ≈ 0.587, where it equals (3/2)(18/π²)/λ = 27/(2^{1/3}π^{4/3}). ∎

*Numerics* (`rosser_terms.py`, exact prime counts): at x = 10¹², D = 17757, the deficit is 3.19·10⁶, T₂ = 1.99·10⁶ and
T₄ = 2.7·10⁵, so the total is 4.55 · x^{2/3}/(log x)^{4/3}.

*Remark.* Unconditionally, excess ≤ (6/π²) x/(D log D) + E₂(D) + E₄(D) + O(√x), where E₂(D) counts pairs q < p ≤ D with
pq > √x and R_p ∩ R_q ≠ ∅. Any improvement of E₂ below the trivial π(D)²/2 transfers directly. So the x^{2/3} barrier is
the trivial count of coincidences between residue progressions at primes ≈ x^{1/3}.

## 5. Lower bound for A(x)

**Proposition A′.** A(x) − 6x/π² ≥ (12/π² − o(1)) √(xk)/log x, where k ≍ log x/log log x. In particular
A(x) − 6x/π² ≫ √x/√(log x · log log x).

*Construction.* Let q₁ < q₂ < ⋯ be the primes and let k be maximal with M_k := ∏_{j ≤ k} q_j² ≤ x/k. Then
2θ(q_k) ≈ log x, so k ~ log x/(2 log log x). Put P = √(x/k) and

A := {n ≤ x : r² ∤ n for every prime r ≤ P}.

*Admissible.*
- p ≤ P: A misses the class 0 mod p².
- P < p ≤ √x: a progression b + jp² with 1 ≤ b ≤ p² meets [1, x] only for j ≤ ⌊x/p²⌋ ≤ k − 1, since x/p² < k. By CRT
  choose b mod M_k with b + jp² ≡ 0 (mod q_{j+1}²) for j = 0, …, k − 1. Since M_k ≤ x/k < p², b can be taken in [1, p²].
  Every element of [1, x] in this class is divisible by some q_{j+1}² with q_{j+1} ≤ q_k < P, so it is not in A.
- p > √x: A ⊆ [1, x] misses the class x + 1 mod p².

*Size.* A contains every squarefree n ≤ x, plus the n ≤ x with no square factor r² (r ≤ P) but with q² | n for some prime
q > P. Two such primes would give q²q′² > (x/k)² > x, so q is unique, and

|A| − SF(x) = Σ_{P < q ≤ √x} #{m ≤ x/q² : r² ∤ m for all r ≤ P} ≥ Σ_{P < q ≤ √x} SF(x/q²).

With SF(t) = 6t/π² + O(√t) and Σ_{q > t} q^{−2} ~ 1/(t log t), this is at least
(6/π²)(2√x/log x)(√k − 1)(1 + o(1)) − O(√x log k/log x). Walfisz's bound SF(x) = 6x/π² + O(√x exp(−c(log x)^{3/5 − ε}))
finishes the proof. ∎

*Limit of the method.* Covering the k points b + jp² by one class mod r² for each prime r needs at least about 0.55k
distinct primes beyond √k, so the modulus is e^{(1.1 + o(1)) k log k}. So k ≍ log x/log log x is optimal for
"small-square kills plus CRT", up to constants.

Combined: **√x/√(log x · log log x) ≪ A(x) − 6x/π² ≪ x^{2/3}/(log x)^{4/3}.**

## 6. k-free analogues (routine adaptations, not written out)

Let A_k(x) be the maximum of |A ∩ [1, x]| over A avoiding one class mod p^k for every prime p. The same arguments give:
- property-Q threshold for k-free translates: a_j = exp(Θ(j^{1/k})) (Q\* with u_p = j/p^k and j ≤ c(log x)^k; Q† with
  groups ∏ q^k ≤ x^{1/4} and L_G = C_G (max q)^k);
- A_k(x) − x/ζ(k) ≪ x^{2/(k+1)} (log x)^{−2k/(k+1)} (as Theorem A⁺, with D ≍ (x log x)^{1/(k+1)});
- A_k(x) − x/ζ(k) ≫ x^{1/k} k′^{1−1/k}/log x with k′ ≍ log x/log log x (as Proposition A′).

## 7. Structural facts about A(x)

**Interval reformulation.** A(x) = max_{N ∈ ℤ} #{j ∈ (N, N + x] : p² ∤ j for all primes p ≤ √x}.
(Given classes b_p, take N′ ≡ b_p (mod p²) for all p ≤ √x; then n avoids every b_p + p²ℤ iff p² ∤ n − N′ for all p, and
j = n − N′ runs over an interval of length x. Conversely each N gives classes. Primes p > √x are free since p² > x.)

**Low-height theorem.** If 0 ≤ N ≤ x^{3/2}, the count above is 6x/π² + O(√x + N/x). So a configuration with excess ≫ √x
must have CRT height N ≥ x^{3/2 − o(1)}.
*Proof.* Möbius inversion over squarefree √x-smooth d: the count is Σ_d μ(d) T_d with T_d = #{j ∈ (N, N + x] : d² | j}.
The terms d ≤ √x give 6x/π² + O(√x). For d > √x, |Σ μ(d) T_d| ≤ #{(d, s) : d > √x, s ≥ 1, d²s ∈ (N, N + x]}. For fixed s,
d runs over an interval of length at most min(√(x/s), x/(2√(Ns))), and d > √x forces s ≤ 1 + N/x. Summing over s gives
O(√x + N/x). ∎

**Rich-point identity.** Fix a configuration b_p (p ≤ √x), let R_p = (b_p + p²ℤ) ∩ [1, x], A = [1, x] \ ⋃ R_p and
P_n = ∏{p : n ∈ R_p}. Then

|A| = 6x/π² + Σ_{n ≤ x, P_n > √x} F⁺(P_n) + O(√x), where F⁺(P) := Σ_{m | P, m > √x} μ(m).

*Proof.* P_n = 1 forces P_n ≤ √x, so |A| = Σ_{n : P_n ≤ √x} Σ_{m | P_n} μ(m) = Σ_{m ≤ √x} μ(m)(N(m) − Rich(m)), where
N(m) = #{n ≤ x : m | P_n} = x/m² + θ_m and Rich(m) = #{n : m | P_n, P_n > √x}. The first part is 6x/π² + O(√x). For the
second, Σ_{m ≤ √x} μ(m) Rich(m) = −Σ_{n : P_n > √x} F⁺(P_n), since the full divisor sum of μ vanishes for P_n > 1. ∎
A point covered by exactly two primes p, q with pq > √x has weight +1; Proposition A′ gains exactly through such points.

**Theorem FF1 (function-field model, degree 1).** In F_q[T] (q odd), let V = {f : deg f < 3} (so x = q³) and sieve by
(T − α)² for α ∈ F_q. Each R_α = {f ∈ V : (T − α)² | N + f} is an affine line with direction (α², −2α, 1). Then
max_N #(V \ ⋃ R_α) = q³ − q² + ⌊q²/4⌋, so the excess over the sieve density q³(1 − q^{−2})^q = q³ − q² + q/2 + O(1) is
⌊q²/4⌋ − q/2 + O(1) ≍ x^{2/3}. **So x^{2/3} is sharp for any argument that does not use integrality.**
- *Upper bound (Mantel).* Join the lines through each point with r(n) ≥ 2 lines by a path of r(n) − 1 edges; the graph has
  M = Σ_n (r(n) − 1)₊ edges. Two lines meet at most once, so a triangle would need three lines meeting pairwise at three
  distinct points, hence lying in one plane. But the directions lie on the smooth conic v₁² = 4v₀v₂, and a plane's
  direction space meets it in at most two points. So the graph is triangle-free and M ≤ ⌊q²/4⌋.
- *Construction.* Split F_q = A ⊔ B, take N ≡ −P (mod P²) for P = T − α with α ∈ A and N ≡ +Q (mod Q²) for α ∈ B. For P ∈ A
  and Q ∈ B, Q − P is a nonzero constant, and f = PQ/(Q − P) satisfies f − P = P²/(Q − P) and f + Q = Q²/(Q − P), so
  f ∈ R_P ∩ R_Q. Hence M = |A||B|. Check: `ff1_construction.py` (q = 5, …, 19 and 101: M = ⌊q²/4⌋, all multiplicities ≤ 2).

Over ℤ the analogous configuration needs q − p to divide a fixed multiplier, so the meeting points spread over heights
far beyond an interval of length x. This is why the function-field extremal mechanism does not transfer.

## 8. Witness-dependent, conjectural and open material

These items are **not** claimed as results above. They were checked less carefully than §§1–7.

- **Theorem FFd [witness-dependent]** (degree-d function-field model, x = q^{3d}, primes of degree d): for q ≫ d², the
  θ = 1/3 overlap satisfies M ≪_d x^{2/3 − 1/(9d)}. The proof combines 3-star counting with Schwarz–Zippel and needs two
  nondegeneracy facts, certified by explicit rank witnesses (`ffrank_d.py`; re-run on 2026-12-24: all witnesses good for
  d = 2, 3, 4 at q = 101 and d = 5 at q = 1009). A witness mod p lifts to ℚ, so the bound holds for all but finitely many q.
  Caveat: **proved for d ≤ 5 via machine-found witnesses; general d open.**
- **Conjecture A\* [heuristic].** Proposition A′ is sharp: A(x) − 6x/π² ≍ √x/√(log x · log log x). Support: a
  best-response search gives about 0.57√x, flat for 8·10³ ≤ x ≤ 8·10⁶, and a parameter-free Poisson partial-covering
  model matches it within 3% and is asymptotically of the conjectured order.
- **Open: beating x^{2/3} over ℤ.** By the rich-point identity and the remark after Theorem A⁺, this reduces to showing
  that primes p ≈ x^{1/3} rarely satisfy several small-coefficient linear relations among their squares simultaneously.
  The simplest case (two relations among four prime squares) is the same 4-cluster problem that limits the known bounds
  for Erdős #1109. The large sieve (even with Zhao's conjectured square-moduli form), Mantel/Kővári–Sós–Turán counting and
  pointwise exponential sums all appear to stop at x^{2/3}.
- **Open:** the low-height theorem beyond N = x^{3/2}; the function-field model with q ≲ d².

## 9. Reproduction

Standard library only, from the repository root:

```console
python3 docs/attempts/2026-12-24-erdos1102-squarefree-translates/rosser_check.py
python3 docs/attempts/2026-12-24-erdos1102-squarefree-translates/rosser_terms.py 1e12
python3 docs/attempts/2026-12-24-erdos1102-squarefree-translates/ff1_construction.py
python3 docs/attempts/2026-12-24-erdos1102-squarefree-translates/ffrank_d.py 101 2 5 6
python3 docs/attempts/2026-12-24-erdos1102-squarefree-translates/ffrank_d.py 1009 5 2 9
```

Expected output: 0 violations; ratio 4.55; `ok` for every q; all witnesses `good`. (The `ffrank_d.py` arguments are
q, d, the number of random triples and the number of auxiliary primes; d = 3 and d = 4 use `101 3 3 7` and `101 4 3 8`.)

## 10. Provenance and review status

- Found in ProofMesh research sessions run by JasperHuwww (ProofMesh member) with Claude (Anthropic, Claude Opus 5.5),
  23–24 December 2026. #1102 has no ProofMesh task, so there is no task id.
- The proofs of §§1–5 and of Theorem FF1 were re-checked line by line in a separate Claude session on 2026-12-24, which
  fixed one detail (the lift range in Theorem Q†, so that e_i ≤ x). **No human referee has reviewed them.**
- Prior art, checked 2026-12-24: vdT v2 (§§1, 5 and the theorem statements); the [Erdős #1102 page](https://www.erdosproblems.com/1102),
  last edited 2 December 2025, which records vdT and no later improvement. No overlap was found. Related but distinct:
  greedy-sequence bounds for Erdős #1103/#1109.
- Suitable next steps: an independent mathematical review, and a Lean formalisation of Proposition A and the Theorem Q†
  construction (the most Lean-friendly pieces).
