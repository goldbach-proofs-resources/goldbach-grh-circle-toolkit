# Exact Mod-$H$ Cayley Compression, Triangle-Kernel Dual Parseval Wall, and Non-Moment Spectral-Gap Obstructions for Two-Sided Prime-Dilation Operators

**Date**: 2026-12-08  
**Companion Lean module**: [`GoldbachCircleToolkit.CayleyCompressionObstructionKit`](../../lean/GoldbachCircleToolkit/CayleyCompressionObstructionKit.lean) (demo: [`CayleyCompressionObstructionKitDemo.lean`](../../lean/Examples/CayleyCompressionObstructionKitDemo.lean))

> **Scope note (Lean vs. paper).** The companion Lean module verifies 16 exact finite-sum, group-theoretic, combinatorial, and real-inequality theorems (`mod_eq_exact_sum_of_lt_two_mul` through `dirichlet_fourier_l1_ge_pointwise`, zero external axioms). Asymptotic translations via PNT/Mertens ($P \asymp Y/\log Y$, $V \asymp 1/\log Y$, $P/V^2 \asymp Y\log Y$), GRH ambient norm bounds, the sufficient condition for $R_P \subseteq R_I$ on $H = 2^k \ge 8 Y^3$, and rows 6–8 of the eight-method comparison table (Cheeger/expander, non-backtracking, and small-$H$ numerical operator-norm/SDP diagnostics) are argued on paper / computed numerically and are **not** formalized in Lean.

---

## 1. Setup and Structural Unification ($T_{Y,Y}$ as a Compressed Multiplicative Cayley Operator)

Let $H \ge 4$ be a modulus, $P_Y \subset (Y, 2Y)$ a set of primes coprime to $H$ with $P = |P_Y|$, and $I \subset [1, H / Y_{\mathrm{hi}})$ a set of integers coprime to $H$ ($Y_{\mathrm{hi}} = 2Y$). Consider the normalized two-sided prime-dilation kernel on $I \times I$ for any $V > 0$:
$$(T_{Y,Y})_{u,q} \;:=\; \frac{1}{V^2} \sum_{p_1, p_2 \in P_Y} \mathbf{1}_{p_1 u + p_2 q = H}.$$
Because $0 < p_1 u + p_2 q < 2 H$ on $P_Y \times I$, the exact integer equation $p_1 u + p_2 q = H$ is identically equivalent to the congruence $p_1 u + p_2 q \equiv 0 \pmod H$, and the diagonal $p_1 = p_2$ is impossible whenever $p_1 \nmid H$.

> **Theorem 1 (Exact Mod-$H$ Cayley Compression & Character Unification — Lean-verified).**  
> *Lean proves* (`mod_eq_exact_sum_of_lt_two_mul`, `prime_diag_impossible_of_not_dvd`, `exact_compression_identity_on_interval`, `cayley_offdiag_dirichlet_unification`, `compressed_quadratic_form_dirichlet_unification`): on $I \subset [1, H / Y_{\mathrm{hi}})$ with $(u, H) = 1$ and $p \nmid H$, $(p, H) = 1$ for $p \in P_Y$, every $f : I \to \mathbb{R}$ satisfies the exact identity
> $$\sum_{u, q \in I} f(u) f(q) \sum_{p_1, p_2 \in P_Y} \frac{\mathbf{1}_{p_1 u + p_2 q = H}}{V^2} \;=\; \frac{1}{\varphi(H)} \sum_{\chi \bmod H} \mu_{\mathrm{off}}(\chi) \left|\sum_{u \in I} f(u)\chi(u)\right|^2,$$
> where $\mu_{\mathrm{off}}(\chi) := \frac{\chi(-1)}{V^2}\bigl(|\widehat{P}_Y(\chi)|^2 - P\bigr)$ and $\widehat{P}_Y(\chi) := \sum_{p \in P_Y} \chi(p)$. That is, $T_{Y,Y} = P_I \widetilde{M}^{\bmod H} P_I = P_I \widetilde{M}^{\mathrm{off}, \bmod H} P_I$.

*Asymptotic / paper consequence (not formalized in Lean):* Taking $V = \sum_{p \in P_Y} 1/p \asymp 1/\log Y$ and $P \asymp Y/\log Y$, removing the principal character $\chi_0$ eliminates $\mu_{\mathrm{off}}(\chi_0) = P(P-1)/V^2 \asymp Y^2$, leaving $T_{Y,Y}^\perp = P_I D_{\mathrm{off}}^\perp P_I$. Unconditionally, Theorem 2 at $b \equiv 0$ gives the lower bound $\|D_{\mathrm{off}}^\perp\|_{\mathrm{op}} \ge \frac{\sqrt{P(P-1)}}{V^2}\bigl(1 - \frac{P(P-1)}{\varphi(H)}\bigr) \asymp Y \log Y$; under GRH ($|\widehat{P}_Y(\chi)| \ll Y^{1/2}\log(HY)$), dividing by $V^2 \asymp (\log Y)^{-2}$ yields the upper bound $\|D_{\mathrm{off}}^\perp\|_{\mathrm{op}} \ll Y (\log(HY))^2 (\log Y)^2$ (i.e., $Y(\log Y)^4$ when $H = Y^{O(1)}$). Thus
$$Y \log Y \;\ll\; \|D_{\mathrm{off}}^\perp\|_{\mathrm{op}} \;\ll_{\mathrm{GRH}}\; Y (\log(HY))^2 (\log Y)^2 \qquad \bigl(\text{or } Y(\log Y)^4 \text{ for } H = Y^{O(1)}\bigr).$$
Already from the unconditional lower bound $\|D_{\mathrm{off}}^\perp\|_{\mathrm{op}} \gg Y \log Y \gg Y$ alone, proving $\|T_{Y,Y}^\perp\|_{\mathrm{op}} = o(Y)$ requires an $o(1/\log Y)$ saving strictly from the projection $P_I$ onto $I$.

---

## 2. The $R_P$-Disjoint / Triangle-Kernel Dual Parseval Wall (`4 Y^2 <= H`)

Any non-moment operator-norm certificate on $P_I D_{\mathrm{off}}^\perp P_I$ that subtracts an ambient multiplicative Cayley operator $Z_b$ (with group symbol $b : (\mathbb{Z}/H\mathbb{Z})^\times \to \mathbb{C}$ and eigenvalues $z(\chi) = \sum_g b(g)\chi(g)$) satisfying $P_I Z_b P_I = 0$ seeks to minimize $\|D_{\mathrm{off}}^\perp - Z_b\|_{\mathrm{op}}$ (or $\|D_{\mathrm{off}}^\perp - Z_b\|_{L^2(\widehat{G})}$). Note carefully the distinction between two vanishing conditions on $b$:
- **Full kernel condition** ($P_I Z_b P_I = 0$): $b$ vanishes on the realized interval-ratio set $R_I := \{q u^{-1} \bmod H : u, q \in I\}$.
- **$R_P$-disjointness condition** (the hypothesis of `cayley_dual_parseval_wall`): $b$ vanishes on the negated prime-ratio set $R_P := \{-(p_1 \overline{p_2}) \bmod H : p_1 \neq p_2 \in P_Y\}$.

In the general range $4 Y^2 \le H$, these conditions can differ: a kernel symbol $b$ vanishing on $R_I$ need not vanish at an element $-(p_1 \overline{p_2}) \in R_P$ if $p_1 u + p_2 q = H$ happens to have no solution $(u, q) \in I^2$. However, the canonical family of **triangle-kernel Cayley symbols** supported on
$$R_{\triangle} \;:=\; \bigl\{ -(r_1 \overline{r_2}) \bmod H \;:\; r_1, r_2 \ge 1,\; r_1 + r_2 \le 2Y,\; (r_1 r_2, H) = 1 \bigr\}$$
satisfies **both** $P_I Z_b P_I = 0$ and $b|_{R_P} = 0$ identically whenever $4 Y^2 \le H$.

> **Theorem 2 (Prime-Ratio Injectivity, Triangle Disjointness & $R_P$-Disjoint Dual Parseval Wall — Lean-verified).**  
> *Lean proves* (`prime_ratio_injOn_offDiag`, `prime_ratio_disjoint_triangle`, `triangle_cayley_vanishes_on_interval`, `cayley_dual_parseval_wall`): whenever $4 Y^2 \le H$:
> 1. Every $r_1 + r_2 \le 2Y$ satisfies $r_1 u + r_2 q \not\equiv 0 \pmod H$ on $I \subset [1, H/(2Y))$, so every triangle-supported Cayley operator vanishes identically on $I \times I$.
> 2. $(p_1, p_2) \mapsto -(p_1 \overline{p_2}) \bmod H$ is injective on $P_Y^{\mathrm{offDiag}}$, producing $P(P-1)$ distinct elements $R_P \subset (\mathbb{Z}/H\mathbb{Z})^\times$.
> 3. $R_P \cap R_\triangle = \emptyset$ identically.
> 4. For **every** group symbol $b : (\mathbb{Z}/H\mathbb{Z})^\times \to \mathbb{C}$ vanishing on $R_P$ (in particular, every triangle-kernel multiplier), with $d(\chi) = \mathbf{1}_{\chi \neq 1}\,\mu_{\mathrm{off}}(\chi)$ and $z(\chi) = \sum_g b(g)\chi(g)$,
>    $$\frac{1}{\varphi(H)} \sum_{\chi \bmod H} |d(\chi) - z(\chi)|^2 \;\ge\; \frac{P(P-1)}{V^4}\left(1 - \frac{P(P-1)}{\varphi(H)}\right)^2,$$
>    and when $z(1) = 0$, $\sum_{\chi \neq 1} |d(\chi) - z(\chi)|^2 \ge \varphi(H)\frac{P(P-1)}{V^4} - \frac{P^2(P-1)^2}{V^4}$.

*Asymptotic / paper consequences (not formalized in Lean):*
- With $P \asymp Y/\log Y$ and $V \asymp 1/\log Y$, item 4 forces $\max_\chi |d(\chi) - z(\chi)| \ge \frac{\sqrt{P(P-1)}}{V^2}\bigl(1 - \frac{P(P-1)}{\varphi(H)}\bigr) \asymp Y \log Y \gg Y$ for every $R_P$-disjoint symbol $b$ (and in particular every triangle-kernel symbol).
- *When does $R_P \subseteq R_I$ hold (covering the full Cayley kernel)?* For $H = 2^k \ge 8 Y^3$ and $I = \{1 \le u < H/(2Y) : u \text{ odd}\}$, every pair of distinct odd primes $p_1, p_2 \in (Y, 2Y)$ satisfies $p_1 + p_2 - 2Y \ge 4$, so the $u$-interval $\bigl(\frac{H}{p_1}(1 - \frac{p_2}{2Y}), \frac{H}{2Y}\bigr)$ of positive real solutions to $p_1 u + p_2 q = H$ with $u, q < H/(2Y)$ has width $\frac{H(p_1 + p_2 - 2Y)}{2 Y p_1} \ge \frac{H}{Y^2} \ge 8 Y > 4 p_2$. Because consecutive integer solutions step by $u \mapsto u + p_2$ (which flips parity since $p_2$ is odd, while $p_1 u + p_2 q = 2^k$ forces $u \equiv q \pmod 2$), at least one odd solution $(u, q) \in I^2$ exists for every $(p_1, p_2) \in P_Y^{\mathrm{offDiag}}$. Thus for $H = 2^k \ge 8 Y^3$ (argued on paper only, not formalized in Lean), $R_P \subseteq R_I$ and Theorem 2 extends to every multiplicative Cayley symbol in $\{Z_b : P_I Z_b P_I = 0\}$.

---

## 3. Exact Centered 4th Moment, Off-Diagonal PSD Split Wall & Fourier $\ell^1$ Obstruction (`16 Y^4 <= H`)

> **Theorem 3 (Exact UPF Prime-Tuple Polynomials & Zero-Error Centered 4th Moment — Lean-verified).**  
> *Lean proves* (`prime_prod_eq_iff_multiset_eq`, `upf_moment_card_exact_1_2_3_4`, `dirichlet_centered_fourth_moment_exact`): for any finite set $P_Y$ of primes of size $P = |P_Y|$, the exact collision counts $C_m(P_Y) = \#\{(p_1,\dots,p_m,q_1,\dots,q_m) \in P_Y^{2m} : \prod_i p_i = \prod_i q_i\}$ equal
> $$C_1 = P, \qquad C_2 = 2P^2 - P, \qquad C_3 = 6P^3 - 9P^2 + 4P, \qquad C_4 = 24P^4 - 72P^3 + 82P^2 - 33P.$$
> Whenever $16 Y^4 \le H$ and $P_Y \subset (Y, 2Y)$ is coprime to $H$,
> $$\frac{1}{\varphi(H)} \sum_{\chi \bmod H} |\widehat{P}_Y(\chi)|^8 = C_4(P), \qquad \frac{1}{\varphi(H)} \sum_{\chi \bmod H} \bigl(|\widehat{P}_Y(\chi)|^2 - P\bigr)^4 \;=\; 9 P^4 - 42 P^3 + 66 P^2 - 33 P \;\le\; 9 P^4.$$

> **Theorem 4 (Off-Diagonal PSD Split Wall, Even/Odd PSD Trace Identity & Fourier $\ell^1$ Obstruction — Lean-verified).**  
> *Lean proves* (`sum_sq_cube_le_sum_sq_mul_sum_pow_four`, `offdiag_psd_split_holder_wall`, `full_even_odd_psd_trace_exact`, `dirichlet_fourier_l1_ge_pointwise`):
> 1. For $16 Y^4 \le H$, decomposing $\mu_{\mathrm{off}}^\perp(\chi) = \mu_+(\chi) - \mu_-(\chi)$ with $\mu_\pm(\chi) = \max(\pm \mu_{\mathrm{off}}^\perp(\chi), 0)$,
>    $$\left(\frac{P(P-1) - P^2(P-1)^2/\varphi(H)}{V^2}\right)^3 \;\le\; \left(\frac{1}{\varphi(H)}\sum_\chi (\mu_+(\chi) + \mu_-(\chi))\right)^2 \cdot \frac{9 P^4}{V^2}, \qquad \frac{1}{\varphi(H)}\sum_\chi (\mu_+(\chi) - \mu_-(\chi)) = -\frac{P(P-1)}{\varphi(H) V^2}.$$
> 2. For $4 Y \le H$, splitting the uncentered operator by character parity $\chi(-1) = \pm 1$ gives exact trace average
>    $$\frac{1}{\varphi(H)} \sum_{\chi(-1) = 1} \frac{|\widehat{P}_Y(\chi)|^2}{V^2} \;=\; \frac{1}{\varphi(H)} \sum_{\chi(-1) = -1} \frac{|\widehat{P}_Y(\chi)|^2}{V^2} \;=\; \frac{P}{2 V^2}.$$
> 3. For any function $g : (\mathbb{Z}/H\mathbb{Z})^\times \to \mathbb{C}$ and any unit $x \in (\mathbb{Z}/H\mathbb{Z})^\times$, $\|g(x)\| \le \sum_\chi \|\widehat{g}(\chi)\|$ where $\widehat{g}(\chi) = \varphi(H)^{-1}\sum_y g(y)\overline{\chi(y)}$.

*Asymptotic / paper consequence (not formalized in Lean):* From (1), both PSD halves $P_I D_+ P_I$ and $P_I D_- P_I$ have trace average $\ge \bigl(\frac{1}{6} - o(1)\bigr) P/V^2 \asymp Y \log Y$; from (2), both parity halves have exact trace average $P/(2V^2) \asymp \frac{1}{2} Y \log Y$; from (3), any smooth majorant $g \ge \mathbf{1}_I$ satisfies $\|\widehat{g}\|_1 \ge 1$ and cannot achieve character-basis Schur-test contraction below the ambient norm.

---

## 4. Audit Summary of Eight Non-Moment Spectral-Gap Routes on $T_{Y,Y}$

| # | Non-Moment Method | Mechanism / Quantitative Bound | Verification Scope |
| :- | :--- | :--- | :--- |
| 1 | **Dirichlet-character compression** $P_I D_{\mathrm{off}}^\perp P_I$ | Exact identity (`compressed_quadratic_form_dirichlet_unification`); $Y \log Y \ll \|D_{\mathrm{off}}^\perp\|_{\mathrm{op}} \ll_{\mathrm{GRH}} Y (\log(HY))^2 (\log Y)^2$ ($Y(\log Y)^4$ for $H = Y^{O(1)}$) | Identity & Parseval lower bound in Lean; GRH upper scaling on paper |
| 2 | **Additive-to-multiplicative / Fejér majorant** $M_g D_{\mathrm{off}}^\perp M_g$ | $\|\widehat{g}\|_1 \ge |g(x)| \ge 1$ (`dirichlet_fourier_l1_ge_pointwise`) | $\ell^1$ inequality in Lean; Schur-test consequence on paper |
| 3 | **Off-diagonal PSD split** $D_{\mathrm{off}}^\perp = D_+ - D_-$ | Exact Hölder & difference bounds (`offdiag_psd_split_holder_wall`); both halves $\ge (1/6 - o(1)) P/V^2 \asymp Y\log Y$ | Exact finite inequalities in Lean; $Y \log Y$ scaling on paper |
| 4 | **Even / odd PSD split** $M_{\mathrm{even}} - M_{\mathrm{odd}}$ | Exact trace avg $= P/(2V^2)$ (`full_even_odd_psd_trace_exact`) | Exact identity in Lean; $Y \log Y$ scaling on paper |
| 5 | **$R_P$-disjoint / triangle-kernel dual subtraction** $\min_{b|_{R_P}=0} \|D_{\mathrm{off}}^\perp - Z_b\|$ | $R_P \cap R_\triangle = \emptyset$ and Parseval wall (`cayley_dual_parseval_wall`); extends to full Cayley kernel on paper when $R_P \subseteq R_I$ (e.g., $H = 2^k \ge 8 Y^3$) | Exact finite bounds for $b|_{R_P}=0$ in Lean; $R_P \subseteq R_I$ & $Y \log Y$ scaling on paper |
| 6 | **Cheeger / conductance & expander mixing** | $T_{Y,Y}$ has row sums $\asymp Y$ on $I$; unweighted graph conductance is governed by the same $O(Y)$ scale | Argued on paper only |
| 7 | **Non-backtracking & Ihara–Bass** | $T_{Y,Y}$ is deterministic and degree-inhomogeneous; spectral transfer still requires controlling short-cycle counts (= trace moments) | Argued on paper only |
| 8 | **Krein / symmetric operator-SDP** $\inf \{t : \pm P_I D_{\mathrm{off}}^\perp P_I \preceq t P_I\} = \|P_I D_{\mathrm{off}}^\perp P_I\|_{\mathrm{op}}$ | Observed on $H \in [2^{12}, 2^{18}]$: ratio to $\mathrm{ctrl}_{\mathrm{op}}$ is `5.04x, 3.09x, 3.23x` on $(Y, 2Y)$ ($\rho=0.35$, $H=2^{12..16}$; vs. Parseval LB `12.34x, 10.83x, 12.19x`) and `1.420x, 1.647x, 1.238x` (`0.895x, 1.062x, 0.870x` after $d \le 2$, $r = 3, 5$ projection) on $(Y, 4Y)$ ($\rho=0.42$, $H=2^{14..18}$; vs. PSD half trace avg `4.82x, 6.32x, 5.34x`), whereas $R_P$-disjoint Cayley duals hit Theorem 2 and PSD splits hit Theorem 4 | $R_P$-disjoint Cayley & PSD walls in Lean; small-$H$ operator norms observed numerically |

**Takeaway:** All $R_P$-disjoint multiplicative-Cayley dual subtractions (including every triangle-kernel dual for $4 Y^2 \le H$, and every kernel Cayley symbol whenever $R_P \subseteq R_I$), PSD-splitting decompositions ($D_+ - D_-$ and $M_{\mathrm{even}} - M_{\mathrm{odd}}$), and character-basis $\ell^1$ majorant tests are blocked at $\Omega(Y \log Y)$—a full $\log Y$ factor above the trivial row-sum scale $Y$. Breaking $\|T_{Y,Y}^\perp\|_{\mathrm{op}} = o(Y)$ requires genuinely hybrid additive–multiplicative cancellation detecting $I$'s interval structure simultaneously with $(\mathbb{Z}/H\mathbb{Z})^\times$ multiplication.

---

## 5. Reproducibility

The 16 finite identities in Theorems 1–4 are verified directly by Lean (`lake env lean lean/GoldbachCircleToolkit/CayleyCompressionObstructionKit.lean` and `lean/Examples/CayleyCompressionObstructionKitDemo.lean`). For row 8, note that for the real symmetric matrix $A = P_I D_{\mathrm{off}}^\perp P_I$ on odd $u, q \in I = [1, H/(2Y))$, the symmetric primal operator-SDP optimum $\inf\{t : -t P_I \preceq A \preceq t P_I\}$ equals the spectral norm $\|A\|_{\mathrm{op}}$ directly. The quoted small-$H$ ratios are reproduced by forming $(T_{Y,Y})_{u,q} = V^{-2}\#\{(p_1, p_2) \in P_Y^2 : p_1 u + p_2 q = H\}$ on odd $u, q \in [1, H/(2Y))$ for $H \in \{2^{12}, 2^{14}, 2^{16}, 2^{18}\}$ ($Y = \lfloor H^\rho\rfloor$, $\rho = 0.35$ with $P_Y \subset (Y, 2Y)$ or $\rho = 0.42$ with $P_Y \subset (Y, 4Y)$), subtracting the rank-1 principal mode (and optionally the $d \le 2$, $r = 3, 5$ major-arc modes), and comparing $\|A\|_{\mathrm{op}}$ against the control scale $\mathrm{ctrl}_{\mathrm{op}} = |I|^{-1}\mathbf{1}_I^T T_{Y,Y}\mathbf{1}_I$, the Theorem 2 Parseval bound $\frac{\sqrt{P(P-1)}}{V^2}(1 - \frac{P(P-1)}{\varphi(H)})$, and the Theorem 4 PSD half trace average $\frac{1}{\varphi(H)}\sum_\chi \mu_+(\chi)$.
