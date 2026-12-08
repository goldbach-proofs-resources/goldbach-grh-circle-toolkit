# Exact Mod-$H$ Cayley Compression, Triangle-Kernel Dual Parseval Wall, and Non-Moment Spectral-Gap Obstructions for Two-Sided Prime-Dilation Operators

**Date**: 2026-12-08  
**Companion Lean module**: [`GoldbachCircleToolkit.CayleyCompressionObstructionKit`](../../lean/GoldbachCircleToolkit/CayleyCompressionObstructionKit.lean) (demo: [`CayleyCompressionObstructionKitDemo.lean`](../../lean/Examples/CayleyCompressionObstructionKitDemo.lean))

> **Scope note (Lean vs. paper).** The companion Lean module verifies 16 exact finite-sum, group-theoretic, combinatorial, and real-inequality theorems (`mod_eq_exact_sum_of_lt_two_mul` through `dirichlet_fourier_l1_ge_pointwise`, zero external axioms). Asymptotic translations via PNT/Mertens ($P \asymp Y/\log Y$, $V \asymp 1/\log Y$, $P/V^2 \asymp Y\log Y$), GRH ambient norm estimates, and rows 6–8 of the eight-method comparison table (Cheeger/expander, non-backtracking, and small-$H$ numerical primal SDP diagnostics) are argued on paper / computed numerically and are **not** formalized in Lean.

---

## 1. Setup and Structural Unification ($T_{Y,Y}$ as a Compressed Multiplicative Cayley Operator)

Let $H \ge 4$ be a modulus, $P_Y \subset (Y, 2Y)$ a set of primes coprime to $H$ with $P = |P_Y|$, and $I \subset [1, H / Y_{\mathrm{hi}})$ a set of integers coprime to $H$ ($Y_{\mathrm{hi}} = 2Y$). Consider the normalized two-sided prime-dilation kernel on $I \times I$ for any $V > 0$:
$$(T_{Y,Y})_{u,q} \;:=\; \frac{1}{V^2} \sum_{p_1, p_2 \in P_Y} \mathbf{1}_{p_1 u + p_2 q = H}.$$
Because $0 < p_1 u + p_2 q < 2 H$ on $P_Y \times I$, the exact integer equation $p_1 u + p_2 q = H$ is identically equivalent to the congruence $p_1 u + p_2 q \equiv 0 \pmod H$, and the diagonal $p_1 = p_2$ is impossible whenever $p_1 \nmid H$.

> **Theorem 1 (Exact Mod-$H$ Cayley Compression & Character Unification — Lean-verified).**  
> *Lean proves* (`mod_eq_exact_sum_of_lt_two_mul`, `prime_diag_impossible_of_not_dvd`, `exact_compression_identity_on_interval`, `cayley_offdiag_dirichlet_unification`, `compressed_quadratic_form_dirichlet_unification`): on $I \subset [1, H / Y_{\mathrm{hi}})$ with $(u, H) = 1$ and $p \nmid H$, $(p, H) = 1$ for $p \in P_Y$, every $f : I \to \mathbb{R}$ satisfies the exact identity
> $$\sum_{u, q \in I} f(u) f(q) \sum_{p_1, p_2 \in P_Y} \frac{\mathbf{1}_{p_1 u + p_2 q = H}}{V^2} \;=\; \frac{1}{\varphi(H)} \sum_{\chi \bmod H} \mu_{\mathrm{off}}(\chi) \left|\sum_{u \in I} f(u)\chi(u)\right|^2,$$
> where $\mu_{\mathrm{off}}(\chi) := \frac{\chi(-1)}{V^2}\bigl(|\widehat{P}_Y(\chi)|^2 - P\bigr)$ and $\widehat{P}_Y(\chi) := \sum_{p \in P_Y} \chi(p)$. That is, $T_{Y,Y} = P_I \widetilde{M}^{\bmod H} P_I = P_I \widetilde{M}^{\mathrm{off}, \bmod H} P_I$.

*Asymptotic / paper consequence (not formalized in Lean):* Taking $V = \sum_{p \in P_Y} 1/p \asymp 1/\log Y$ and $P \asymp Y/\log Y$, removing the principal character $\chi_0$ eliminates $\mu_{\mathrm{off}}(\chi_0) = P(P-1)/V^2 \asymp Y^2$, leaving $T_{Y,Y}^\perp = P_I D_{\mathrm{off}}^\perp P_I$. Even under GRH ($|\widehat{P}_Y(\chi)| \ll Y^{1/2}\log(HY)$), $\|D_{\mathrm{off}}^\perp\|_{\mathrm{op}} \asymp Y(\log Y)^2 \gg Y$, so proving $\|T_{Y,Y}^\perp\|_{\mathrm{op}} = o(Y)$ requires an $o(1/\log Y)$ saving strictly from the projection $P_I$ onto $I$.

---

## 2. The Triangle-Kernel Dual Parseval Wall (`4 Y^2 <= H`)

Any non-moment operator-norm certificate on $P_I D_{\mathrm{off}}^\perp P_I$ that subtracts an ambient multiplicative Cayley operator $Z$ satisfying $P_I Z P_I = 0$ seeks to minimize $\|D_{\mathrm{off}}^\perp - Z\|_{\mathrm{op}}$ (or $\|D_{\mathrm{off}}^\perp - Z\|_{L^2(\widehat{G})}$) over $\{Z : P_I Z P_I = 0\}$.

A canonical family of kernel Cayley multipliers is spanned by the **triangle ratios**
$$R_{\triangle} \;:=\; \bigl\{ -(r_1 \overline{r_2}) \bmod H \;:\; r_1, r_2 \ge 1,\; r_1 + r_2 \le 2Y,\; (r_1 r_2, H) = 1 \bigr\}.$$

> **Theorem 2 (Prime-Ratio Injectivity, Triangle Disjointness & Dual Parseval Wall — Lean-verified).**  
> *Lean proves* (`prime_ratio_injOn_offDiag`, `prime_ratio_disjoint_triangle`, `triangle_cayley_vanishes_on_interval`, `cayley_dual_parseval_wall`): whenever $4 Y^2 \le H$:
> 1. Every $r_1 + r_2 \le 2Y$ satisfies $r_1 u + r_2 q \not\equiv 0 \pmod H$ on $I \subset [1, H/(2Y))$, so every triangle-supported Cayley operator vanishes identically on $I \times I$.
> 2. $(p_1, p_2) \mapsto -(p_1 \overline{p_2}) \bmod H$ is injective on $P_Y^{\mathrm{offDiag}}$, producing $P(P-1)$ distinct elements $R_P \subset (\mathbb{Z}/H\mathbb{Z})^\times$.
> 3. $R_P \cap R_\triangle = \emptyset$ identically.
> 4. For **every** group symbol $b : (\mathbb{Z}/H\mathbb{Z})^\times \to \mathbb{C}$ vanishing on $R_P$ (in particular, every triangle-kernel multiplier), with $d(\chi) = \mathbf{1}_{\chi \neq 1}\,\mu_{\mathrm{off}}(\chi)$ and $z(\chi) = \sum_g b(g)\chi(g)$,
>    $$\frac{1}{\varphi(H)} \sum_{\chi \bmod H} |d(\chi) - z(\chi)|^2 \;\ge\; \frac{P(P-1)}{V^4}\left(1 - \frac{P(P-1)}{\varphi(H)}\right)^2,$$
>    and when $z(1) = 0$, $\sum_{\chi \neq 1} |d(\chi) - z(\chi)|^2 \ge \varphi(H)\frac{P(P-1)}{V^4} - \frac{P^2(P-1)^2}{V^4}$.

*Asymptotic / paper consequence (not formalized in Lean):* With $P \asymp Y/\log Y$ and $V \asymp 1/\log Y$, the RHS forces $\max_\chi |d(\chi) - z(\chi)| \ge \frac{\sqrt{P(P-1)}}{V^2}\bigl(1 - \frac{P(P-1)}{\varphi(H)}\bigr) \asymp Y \log Y \gg Y$.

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
| 1 | **Dirichlet-character compression** $P_I D_{\mathrm{off}}^\perp P_I$ | Exact identity (`compressed_quadratic_form_dirichlet_unification`); ambient $\|D_{\mathrm{off}}^\perp\| \asymp Y(\log Y)^2$ under GRH | Identity in Lean; GRH ambient scaling on paper |
| 2 | **Additive-to-multiplicative / Fejér majorant** $M_g D_{\mathrm{off}}^\perp M_g$ | $\|\widehat{g}\|_1 \ge |g(x)| \ge 1$ (`dirichlet_fourier_l1_ge_pointwise`) | $\ell^1$ inequality in Lean; Schur-test consequence on paper |
| 3 | **Off-diagonal PSD split** $D_{\mathrm{off}}^\perp = D_+ - D_-$ | Exact Hölder & difference bounds (`offdiag_psd_split_holder_wall`); both halves $\ge (1/6 - o(1)) P/V^2 \asymp Y\log Y$ | Exact finite inequalities in Lean; $Y \log Y$ scaling on paper |
| 4 | **Even / odd PSD split** $M_{\mathrm{even}} - M_{\mathrm{odd}}$ | Exact trace avg $= P/(2V^2)$ (`full_even_odd_psd_trace_exact`) | Exact identity in Lean; $Y \log Y$ scaling on paper |
| 5 | **Triangle-kernel dual subtraction** $\min_{Z \in \ker} \|D_{\mathrm{off}}^\perp - Z\|$ | $R_P \cap R_\triangle = \emptyset$ and Parseval wall (`cayley_dual_parseval_wall`) | Exact finite bounds in Lean; $Y \log Y$ scaling on paper |
| 6 | **Cheeger / conductance & expander mixing** | $T_{Y,Y}$ has row sums $\asymp Y$ on $I$; unweighted graph conductance is governed by the same $O(Y)$ scale | Argued on paper only |
| 7 | **Non-backtracking & Ihara–Bass** | $T_{Y,Y}$ is deterministic and degree-inhomogeneous; spectral transfer still requires controlling short-cycle counts (= trace moments) | Argued on paper only |
| 8 | **Krein / operator-SDP duals** $\inf \{t : \pm P_I D_{\mathrm{off}}^\perp P_I \preceq t P_I\}$ | Small-$H$ numerical primal SDP achieves $O(Y/\sqrt{\log Y})$, while pure Cayley-algebra duals hit Theorems 2 and 4 | Cayley dual walls in Lean; primal SDP observed numerically on small $H$ |

**Takeaway:** All purely multiplicative-Cayley, PSD-splitting, Fejér-majorant, and triangle-kernel dual methods are blocked at $\Omega(Y \log Y)$—a full $\log Y$ factor above the trivial row-sum scale $Y$. Breaking $\|T_{Y,Y}^\perp\|_{\mathrm{op}} = o(Y)$ requires genuinely hybrid additive–multiplicative cancellation detecting $I$'s interval structure simultaneously with $(\mathbb{Z}/H\mathbb{Z})^\times$ multiplication.

---

## 5. Reproducibility

The finite identities in Theorems 1–4 are verified directly by Lean (`lake env lean lean/GoldbachCircleToolkit/CayleyCompressionObstructionKit.lean` and `lean/Examples/CayleyCompressionObstructionKitDemo.lean`). The small-$H$ numerical check of row 8 is reproduced by forming the sparse symmetric matrix $(T_{Y,Y})_{u,q} = V^{-2}\#\{(p_1, p_2) \in P_Y^2 : p_1 u + p_2 q = H\}$ on odd $u, q \in [1, H/(2Y))$, projecting orthogonally to the constant/principal vector, and comparing its largest singular value against $\sqrt{P(P-1)}/V^2$ and the exact finite expressions in Theorems 2–4.
