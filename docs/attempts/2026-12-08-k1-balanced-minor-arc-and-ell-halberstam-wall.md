# `k = 1` Balanced-Box Minor-Arc Gram Operator: Hybrid Mellin–GRH Closure, Structural Obstructions, and the Balanced Type-II Elliott–Halberstam Wall

**Date**: 2026-12-08  
**Companion Lean module**: [`GoldbachCircleToolkit.BalancedMinorArcGramKit`](../../lean/GoldbachCircleToolkit/BalancedMinorArcGramKit.lean) (demo: [`BalancedMinorArcGramKitDemo.lean`](../../lean/Examples/BalancedMinorArcGramKitDemo.lean))

---

## 1. Setup & Linear Frequency Split

Fix an even target $N$, balanced boxes $\mathcal{M} = \{m \in [M, 2M] : (m, N) = 1\}$, $\mathcal{K} = \{n \in [K, 2K] : (n, N) = 1\}$ with $M = K \asymp N^{1/2}$ ($\mu = 1/2$, $4 M K < N$), polynomial-scale primes $\mathcal{P}_Y = \{p \in [Y, 2Y] \cap \mathbb{P} : p \nmid N\}$ ($Y = N^\rho$, $\rho \in (0, 1/2)$), $Q = \lfloor N/Y \rfloor = N^{1-\rho}$, and $V = \sum_{p \in \mathcal{P}_Y} 1/p \asymp (\log Y)^{-1}$, $|\mathcal{P}_Y| \asymp Y/\log Y$. Define
$$F_p(q, n) = \frac{1}{V} \sum_{\substack{m \in \mathcal{M} \\ m n + p q = N}} \nu(m), \qquad F(q, n) = \sum_{p \in \mathcal{P}_Y} F_p(q, n), \qquad \Phi_v(\alpha) = \sum_{q \sim Q} c_v(q)\,e(q \alpha),$$
where $c_v(q) = \sum_{n \in \mathcal{K}} F(q, n) v(n) = V^{-1}\sum_{p \in \mathcal{P}_Y} (\nu * v)(N - p q)$ (`cofactor_sum_eq_dirichlet_conv_prime_shift`). Control size is $Q_{\mathrm{tot}}(\mathbf{1}, \mathbf{1}) \asymp N Y = N^{1+\rho}$ ($\|G_{\mathrm{tot}}^{(\mathbf{1})}\|_{\mathrm{op}} \asymp N^{1/2+\rho}$).

By the **Linear Operator Frequency Split** (`linear_frequency_split_gram`, `off_diag_quad_abs_le_major_minor_diag`), for any measurable partition $[0, 1] = \mathfrak{M}_Q \sqcup \mathfrak{m}_Q$,
$$G_{\mathrm{off}} = G_{\mathfrak{M}} + G_{\mathfrak{m}} - G_{\mathrm{diag}}, \qquad |v^* G_{\mathrm{off}} v| \le v^* G_{\mathfrak{M}} v + v^* G_{\mathfrak{m}} v + v^* G_{\mathrm{diag}} v,$$
eliminating the diagonal strip `Reg2(Diag)` and cross strips $\mathfrak{M}_Q \times \mathfrak{m}_Q$ from 2-frequency Frobenius analysis. Unconditionally (`diag_quad_le_multiplicity_conv_l2` with divisor multiplicity $B = \lfloor 1/\rho \rfloor$),
$$\|G_{\mathrm{diag}}\|_{\mathrm{op}} \le \frac{\lfloor 1/\rho \rfloor}{V^2} \left(\max_{u \le N} \tau(u)\right) \|\nu\|_2^2 \ll_{\rho, \varepsilon} N^{1/2 + \varepsilon} \ll_A \frac{N^{1/2+\rho}}{(\log N)^A} \qquad (\forall \rho > 0).$$
By `tot_quad_le_card_mul_diag`, trivial Cauchy–Schwarz in $p \in \mathcal{P}_Y$ gives $v^* G_{\mathrm{tot}} v \ll \rho^{-1} N^{1/2+\rho}(\log Y)(\log N)$ for flat $|\beta| \le 1$ ($v = \beta / K^{1/2}$), whereas over arbitrary $\|v\|_2 = 1$ the multiplicative convolution $T_\mu : v \mapsto \mu * v$ has Bondarenko–Seip GCD-matrix norm $\|T_\mu\|_{\mathrm{op}}^2 \ge M \exp((1+o(1))\sqrt{\frac{\log K \log\log\log K}{\log\log K}})$.

---

## 2. Exact Hybrid Mellin–GRH Master Bound (Using Primitive Gauss-Sum Orthogonality over $(a, r) = 1$)

Partition $[0, 1]$ by Dirichlet approximation with parameter $R = Q^{1/2} = N^{(1-\rho)/2}$: every $\alpha$ has $\alpha = a/r + \beta$ with $1 \le r \le Q^{1/2}$, $(a, r) = 1$, $|\beta| \le 1/(r Q^{1/2})$. Fix a dyadic scale $r \sim R_1 \in [1, Q^{1/2}]$ and shift width $B \in [\frac{1}{R_1 Q}, \frac{1}{R_1 Q^{1/2}}]$.

**Step 1 (Exact Gauss-sum orthogonality over $(a, r) = 1$ — avoiding imprimitive-$d$ blowup)**:  
Do **not** relax $(a, r) = 1$ to all $a \bmod r$ (which injects an extra factor $R_1$ on principal/small-conductor characters $d \mid r$ and would break the $r \sim Q^{1/2}$ narrow-arc bound). Instead, apply Cauchy–Schwarz in $p \in \mathcal{P}_Y$ first (excluding the $O(\log N)$ primes $p \mid r$, which contribute negligibly) and keep $(a, r) = 1$ exact. For each fixed $p \in \mathcal{P}_Y$ ($p \nmid r$) and $(m n, r) = 1$ (splitting general $(m, r) = g_1, (n, r) = g_2$ costs $\tau(r)^2 \ll_\varepsilon r^\varepsilon$), since $q = (N - m n)/p \equiv \overline{p}(N - m n) \pmod r$,
$$e\!\left(\frac{a q}{r}\right) = e\!\left(\frac{a \overline{p} N}{r}\right) e\!\left(-\frac{a \overline{p} m n}{r}\right) = \frac{e(a \overline{p} N / r)}{\varphi(r)} \sum_{\psi \bmod r} \tau(\overline{\psi})\, \psi(-a \overline{p})\, \psi(m n).$$
Because $|e(a \overline{p} N / r)| = 1$ is independent of $(m, n)$ for fixed $p$, exact orthogonality over $(a, r) = 1$ yields
$$\sum_{\substack{a \bmod r \\ (a, r) = 1}} \left|\sum_{\substack{m \in \mathcal{M},\, n \in \mathcal{K} \\ m n \equiv N (p),\, (m n, r) = 1}} \nu(m) v(n) e\!\left(\frac{a(N - m n)}{p r} - \frac{\beta m n}{p}\right)\right|^2 = \frac{1}{\varphi(p)^2 \varphi(r)} \sum_{\psi \bmod r} |\tau(\overline{\psi})|^2 \left|\sum_{\chi \bmod p} \overline{\chi(N)} \sum_{m, n} \nu(m) v(n) (\chi\psi)(m n) e\!\left(-\frac{\beta m n}{p}\right)\right|^2.$$
Equivalently, on coprime cofactors $(q, r) = 1$ (splitting by $g = \gcd(q, r)$ costs $\tau(r) \ll_\varepsilon r^\varepsilon$), exact Gauss-sum orthogonality over $(a, r) = 1$ reads
$$\sum_{\substack{a \bmod r \\ (a, r) = 1}} \left|\sum_{(q, r) = 1} c(q) e\!\left(\frac{a q}{r}\right)\right|^2 = \frac{1}{\varphi(r)} \sum_{\psi \bmod r} |\tau(\overline{\psi})|^2 \left|\sum_{(q, r) = 1} c(q) \psi(q)\right|^2.$$
For $\psi \bmod r$ induced by a primitive character $\psi^* \bmod d$ ($d \mid r$), the exact Gauss-sum norm is $|\tau(\overline{\psi})|^2 = \mu(r/d)^2 d$. Writing $r = k d$ with $k \sim R_1/d$ and summing over $r \sim R_1$, the weight attached to each primitive $\psi^* \bmod d$ is
$$\sum_{\substack{r \sim R_1 \\ d \mid r}} \frac{\mu(r/d)^2 d}{\varphi(r)} \le \frac{d}{\varphi(d)} \sum_{k \sim R_1 / d} \frac{1}{\varphi(k)} \ll \log\log N$$
(and Möbius-removing $(n, k) = 1$ via Cauchy–Schwarz costs at most $\sum_{k \sim R_1/d} \frac{\tau(k)^2}{\varphi(k)} \ll (\log N)^3$).

**Step 2 (Exact Mellin–Plancherel $L^2$-equivalence & Hybrid Multiplicative Large Sieve under GRH)**:  
For any sequence $c_\psi(u)$ supported on $u \in [M K, 4 M K]$ and $T_p := B M K / p \asymp B Q \ge 1$, Gallagher's lemma plus the logarithmic change of variables $u/(M K) = e^w$ gives zero-loss $L^2$-equivalence:
$$\int_{-B}^{B} \left|\sum_u c_\psi(u) e\!\left(-\frac{\beta u}{p}\right)\right|^2 d\beta \ll \frac{1}{Q} \int_{-C T_p}^{C T_p} \left|\sum_u c_\psi(u) u^{-i t}\right|^2 dt$$
(and for $B < 1/Q$, bound $\int_{-B}^{B} \le 2 B \sup_{|\beta| \le B}$ with $T_p = 1$). Applying Cauchy–Schwarz over $\chi \bmod p$, GRH $|\sum_{m \in \mathcal{M}} \nu(m)(\chi\psi)(m) m^{-it}| \ll_\varepsilon M^{1/2+\varepsilon}$ (for $\nu = \mu$, $\Lambda$, or $\mu\mathbf{1}_{P^->z}$ with $z \le (\log N)^2$), and the Montgomery–Gallagher Hybrid Multiplicative Large Sieve over primitive $\psi^* \bmod d$ ($d \sim D_1 \le R_1$), $\chi \bmod p$, and $|t| \le C T_p$:
$$\sum_{d \sim D_1} \sum_{\psi^* \bmod d}^* \sum_{\chi \bmod p}^* \int_{-C T_p}^{C T_p} |\widehat{v}(\chi\psi^*, t)|^2\,dt \ll \left(p D_1^2 T_p + K\right) \|v\|_2^2.$$
Summing over dyadic $D_1 \le R_1$ and multiplying by $\frac{|\mathcal{P}_Y|^2}{V^2} \frac{M^{1+2\varepsilon}}{\varphi(p) Q} \asymp \frac{Y M^{1+2\varepsilon}}{Q} = N^{2\rho - 1/2 + 2\varepsilon}$ yields the **Master Bound** (valid for every $R_1 \in [1, Q^{1/2}]$, $B \in [\frac{1}{R_1 Q}, \frac{1}{R_1 Q^{1/2}}]$, and arbitrary $\|v\|_2 = 1$):
$$\sum_{r \sim R_1} \sum_{\substack{a \bmod r \\ (a, r) = 1}} \int_{|\beta| \le B} \left|\Phi_v\!\left(\frac{a}{r} + \beta\right)\right|^2 d\beta \ll_\varepsilon \min(1, B Q)\, N^{2\rho + 2\varepsilon} + (B Q)\, R_1^2\, N^{3\rho - \frac{1}{2} + 2\varepsilon}.$$

| Region | Parameter Range | Master Bound (GRH, $\nu = \mu$) | Status vs. $N^{1/2+\rho}$ |
| :--- | :--- | :--- | :--- |
| Major arcs $\mathfrak{M}_Q$ | $r \le L^{A_0}$, $|\beta| \le \frac{L^{A_0}}{r Q}$ | $L^{2 A_0} N^{2\rho + 2\varepsilon}$ | **Closed (power saving)** for all $\rho \in (0, 1/2)$ |
| Archimedean Zone 3 | $r \le L^{A_0}$, $\frac{L^{A_0}}{r Q} < |\beta| \le \frac{1}{r Q^{1/2}}$ | $L^{A_0} N^{\frac{5}{2}\rho + 2\varepsilon}$ | **Closed (power saving)** for all $\rho \in (0, 1/3)$ |
| Narrow arcs (all $r$) | $1 \le r \le Q^{1/2}$, $|\beta| \le \frac{1}{r Q}$ | $N^{\frac{5}{2}\rho + 2\varepsilon}$ | **Closed (power saving)** for all $\rho \in (0, 1/3)$ |
| Lower Zone 1 | $L^{A_0} < r \le N^{\frac{1}{2} - \frac{3}{2}\rho - \delta}$, full $|\beta| \le \frac{1}{r Q^{1/2}}$ | $R_1 N^{\frac{5}{2}\rho + 2\varepsilon}$ | **Closed (power saving)** for all $\rho \in (0, 1/3)$ |
| Unified closed hyperbola | $|\beta| r^2 < N^{-\rho - \delta}$ | $N^{\frac{1}{2} + \rho - \delta + 2\varepsilon}$ | **Closed (power saving)** |
| Large-$r$ Zone 2 | $|\beta| r^2 \ge N^{-\rho}$, up to $r \sim Q^{1/2}, |\beta| \sim 1/Q$ | $N^{\frac{1}{2} + 2\rho + 2\varepsilon}$ | **Open** (exact deficit $N^\rho = Y$) |

---

## 3. Quantitative Obstructions & The Balanced Type-II Elliott–Halberstam Wall

Every attempted shortcut on Zone 2 ($r \sim Q^{1/2}$) is blocked by a formally verified obstruction in `BalancedMinorArcGramKit`:

1. **Wide-matrix wall (`wide_matrix_l2_lower_bound`)**: Whenever $\mu < \rho$ ($K > Q$), an adversarial $\beta$ achieves $(K/Q)\|F\|_F^2$ regardless of cancellation in $\nu$.
2. **Sparse-comb kernel obstruction (`sparse_comb_kernel_lower_bound`)**: Treating $a_v(u) = (\nu * v)(u)$ as an arbitrary $\ell^2([1, N])$ vector fails at the trivial ceiling: $a(u) = \mathbf{1}_{\exists p \in \mathcal{P}_Y,\, u = N - p q_0}$ satisfies $\|(T a)(\alpha)\|^2 = (|\mathcal{P}_Y|/V^2)\|a\|_2^2$ pointwise for every $\alpha \in \mathbb{R}$, forcing $\|T_{\mathfrak{m}}\|_{\ell^2(u) \to L^2(\mathfrak{m}_Q)}^2 \ge \operatorname{meas}(\mathfrak{m}_Q)|\mathcal{P}_Y|/V^2 \asymp Y \log Y$.
3. **Divisor-conductor & $f = 2^j \mid 2^k$ traps (`divisor_conductor_minor_arc_migration`, `power_of_two_divisor_conductor_trap`)**: Even on $N = 2^k$ ($\mathrm{rad}(N) = 2$), any dyadic divisor $2^j \mid 2^k$ with a $\chi$-biased subset $A \subset [Y, 2Y]$ migrates $98.6\%$ of $\|G_{\mathrm{tot}}\|_{\mathrm{op}}$ into $\mathfrak{m}_Q$ (verified numerically at $N = 2^{16}$, $f = 8, 16$). Hence $N = 2^k$ does **not** bypass the need for prime equidistribution of $\mathcal{P}_Y$.
4. **Single-divisor column compression (`single_divisor_column_compression`)**: Without enforcing $(n, N) = 1$, any divisor $n \mid N$ ($n \sim N^{1/2}$) makes $\Phi_{e_n}(\alpha)$ strictly $1/n$-periodic, placing $1 - O(1/n)$ of its $N^{1/2+\rho}$ control mass into $\mathfrak{m}_Q$ (verified on $N = 2^9 \cdot 315$: $99.2\%$ in $\mathfrak{m}_Q$).
5. **Flat-vector prime-conductor lower bound**: Even on $N = 2^k$ with the full prime set $\mathcal{P}_Y$, $(m n, N) = 1$, and flat $|\nu| = |\beta| = 1$, taking $\nu = \beta = \chi_r$ at prime $r \in (L^{A_0}, Y/L^2]$ achieves $v^* G_{\mathfrak{m}} v \ge c N^{1/2+\rho}/r$ unconditionally (verified at $r = 7$, $N = 2^{18}$: $23\times$ spike at $\alpha = a/7$), ruling out any power saving over arbitrary $|\nu| \le 1$.
6. **Balanced Type-II Elliott–Halberstam Wall (`moebius_square_eq_liouville_sf`, `tot_quad_implies_level_of_distribution_l1`)**: Testing the flat vector $v(n) = \mu(n)/K^{1/2}$ yields $(\mu * \mu)(u) = \lambda(u) \tau_{M, K}^{\mathrm{sf}}(u)$, so any bound $\|G_{\mathfrak{m}}\|_{\mathrm{op}} \ll_A N^{1/2+\rho}/(\log N)^A$ implies
   $$\sum_{q \sim N^{1-\rho}} \left|\sum_{\substack{u < N \\ u \equiv N \pmod q}} \lambda(u)\,\tau_{M, K}^{\mathrm{sf}}(u)\cdot \frac{1}{V}\mathbf{1}_{\frac{N-u}{q} \in \mathcal{P}_Y}\right| \ll_A \frac{N}{(\log N)^{A/2}}.$$
   For $\rho \in (1/4, 3/8)$, the modulus is $Q = N^{1-\rho} \in (N^{5/8}, N^{3/4})$. Even dropping $\mathcal{P}_Y$ to smooth multipliers, breaking $Q = N^{1/2}$ in $L^1(q)$ for a balanced Type-II convolution ($M = K = N^{1/2}$) at a fixed residue class $N \pmod q$ with arbitrary modulus signs is open even under GRH.
7. **Smooth/Type-I counterpoint**: When multipliers are smooth (or Type-I sifted to level $E = N^\eta$) and $\nu = \alpha_D$ ($D = N^\delta$), Poisson summation in $\ell \bmod q$ + Bettin–Chandee (2018) Theorem 1 unconditionally breaks into the critical balanced box $\mu = 1/2$ across $\rho - \eta \in (9/19, 1/2)$, $\delta < \min(\frac{19(\rho-\eta)-9}{14}, \frac{28(\rho-\eta)-13}{38}) \le \frac{1}{38}$.
