> **镜野诗缇SiTsk.、小王123 · 研究手稿 v1**　[目录](../../attempts/2026-12-16-triangle-log-saving-v1.md) · [来源与 MIT 许可](../../attribution.d/2026-12-16-triangle-log-saving-v1.md)　文中结论及证明状态为原稿记录，未经本库认证。

# Round 74: OpenAI's arithmetic tensor geometry (2026-12-13)

User's prompt (12-13): OpenAI posted a proof of abc with completely new tools; learn them; there seems to be something
on PCC and matrix-multiplication complexity.

Sources read: the LaTeX sources in github.com/openai/math (commit 2c4c41b, 2026-12-12). The abc conjecture: abstract,
introduction, outline of the direct proof. The extended Riemann hypothesis for Dedekind zeta functions: introduction,
the whole outline (Section 2), the appendix section on primes in short intervals. CONTENTS.md (748 manuscripts)
searched for pair correlation, Montgomery, GUE, random matrix, Goldbach, explicit formula, zeta. Not read: the 145
pages of the ERH proof, and the papers on arithmetic tensor geometry and on Euclidean tensor geometry themselves.
Status: preprints, not reviewed; OpenAI says Lean checks the headline statements, not every result.

## 1. The tool

- Geometric tensor functional H. Place each index of a tensor at a point of a plane. H does not increase under
  tensor restriction (a linear map applied at each point), is additive under tensor products, scales linearly when
  the placement is dilated, and for a nonzero matrix with its two indices one unit apart equals log rank. An index
  shared by several points contributes log(size) times half the perimeter of their convex hull. It builds on
  Strassen's asymptotic spectrum of tensors.
- At each prime p a functional P with P(a) = log|a|_p on scalars. Adelic comparison for integral tensors U:
  0 ≤ Σ_p (H(U) − B_p(U)) ≤ log‖U‖₂. For a nonzero integer this is the product formula.
- The same functional gives the matrix-multiplication exponent 9/4 (manuscripts of 11-24). The "matrix" there is
  algebraic complexity (how many multiplications a bilinear algorithm needs), not random matrices.

## 2. How RH is proved: Stepanov–Bombieri over Z

- Model inequality. The Vandermonde determinant det(y_i^j) is divisible at every p ≤ M (replace the column t^j by
  t^s (t^p − t)^k, j = kp + s, and use Fermat), and its size is at most H^d. This gives Mertens. To do better one needs
  multiplicity m at the primes in (x, qx] while keeping log H close to m log q.
- The prime sum. S(X, s; E) = Σ_{sp/X ∈ E} (p − 1) log p / p², E a union of intervals with ∫_E dt/t = log q, required
  for every dilation s in a band. An off-line zero (Gaussian smoothing in log of variance ∝ log X isolates the dominant
  conjugate pair) gives E with S ≥ log q + m^{−1+ξ} for all s in the band, where m ≍ X^{1/2−δ} is a power of q and
  ξ = δ/1000.
- Multiplicity at p from z^p ≡ z (mod p) (a Dwork-type correction; a saving of d_p log p per tag). The high power comes
  from b^m ≡ b (mod q) for a base-q digit. Tensor geometry keeps the rank increase from A = ⌊√log m⌋ extra digits:
  excess per output e(T) ≥ c₀A − o(A) for one constructed family. If RH failed, e(T) ≤ o(1) for every admissible family.
  Contradiction as A → ∞.

## 3. What it gives, and why it does not help the task

(a) Strength. The detectable excess is m^{−1+ξ} ≈ X^{−1/2+δ}. The method sees zeros with real part above 1/2 + δ and
nothing finer. Its output is RH, which the task already has; by Theorem 1.1 (barrier_theorem.md) information of that
strength stops at N log³N.
(b) One-sided. Upper bounds for prime sums only; the task is a signed sum.
(c) Linear and multiplicative. Single primes weighted by 1/p, over unions of intervals that keep an excess under a band
of dilations. The task is bilinear (pairs a + b ≤ N), additive, and at one N; an alignment of height bands at N lasts
only over N(1 ± 1/T).
(d) Precision. X^δ losses and qualitative o(·) terms. The task needs the constant in front of a power of log at a single
point, i.e. precision X^{−1/2}(log X)^{2−ε}.
(e) The short-interval corollary at the end of the ERH paper is the standard consequence of RH (error
√x (H_L + n_L log(1/η))).
Same verdict as for Alpöge's method (alpoge_route.md, Round 19).

## 4. What might be kept

- The input is integer arithmetic (Fermat's congruence, the product formula), which Beurling worlds do not have and which
  Theorem 1.1 says a proof must use. It is the first method seen here that turns that arithmetic into quantitative upper
  bounds for weighted prime sums over unions of intervals.
- A long shot, not pursued: with polylogarithmic losses (m ≈ √X/polylog, every o(·) explicit) and the dilation band
  localized, the method might bound a single-point prime excess at X^{−1/2}·polylog, possibly below von Koch's log².
  It would still be linear; the task needs pairs.
- Function-field analogue (Round 15): Stepanov–Bombieri gives the Weil bound for each curve; zero statistics come from
  Deligne's monodromy in families. A method of Stepanov type is not expected to give pair correlation.

## 5. PCC

- No manuscript on pair correlation, Montgomery's conjecture, GUE or random matrices among the 748.
- Web search (12-13): no accepted proof of the pair correlation conjecture. Hits: Jerby, arXiv 2511.18275, claims PCC for
  the zeros of Z(t) under RH; a Tishkov preprint claims it unconditionally. Neither read, neither accepted.
- Even PCC on compact α-ranges gives only o(N log³N) (GS 2023 Thm 5(A)). The task needs 𝓕(x, T) ≪ T log x up to
  α ≈ (log x)^{1/3} (conditional_theorem.md §9, Theorem′).
