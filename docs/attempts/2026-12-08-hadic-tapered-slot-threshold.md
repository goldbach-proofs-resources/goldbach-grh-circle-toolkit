# Prime-Band Threshold $k$, AM–GM Tapered Dummy Allocation, and the $\sqrt{L \log L}$ Envelope in an $H$-Adic Fiber Parameter Model

**Date**: 2026-12-08  
**Companion Lean module**: [`GoldbachCircleToolkit.HadicTaperedSlotKit`](../../lean/GoldbachCircleToolkit/HadicTaperedSlotKit.lean) (demo: [`HadicTaperedSlotKitDemo.lean`](../../lean/Examples/HadicTaperedSlotKitDemo.lean))

> **Scope note (Lean vs. paper).** The companion Lean module verifies 12 self-contained real-analytic, combinatorial, and arithmetic theorems (`exp_ge_e_mul_self` through `twosided_cross_allocation_raw_coord_dvd_failure`, zero external axioms) governing the continuous real-valued budget / CRT / spectral-root contraction inequalities, unequal-band cofactor bijection, weighted AM–GM optimality, and a two-sided raw-coordinate divisibility counterexample. The §1 parameter model itself is **our own abstraction** inspired by determinant / prime-predecessor methods for binary Chowla and shifted-prime sums; verifying `hdom` asymptotically for large $L$ when $\alpha < (k - 2 - 4 E_0)/2$, rounding $J_r + 1$ to integers with prime-band realization at scale $c_\lambda \log L$, the reflected exceptional-pair ceiling in §4.1, and the log-space numerical checks are argued on paper / verified numerically and are **not** formalized in Lean.

---

## 1. Literature Context and Parameter Model (Paper Abstraction)

Recent determinant / prime-predecessor moment-contraction arguments for binary Chowla sums $\sum \mu(n)\mu(n+1)$ and shifted-prime sums $\sum_p \mu(p+2)$ appear in J. D. Lichtman (`arXiv:2611.28392`, *Improved bounds for the binary Chowla conjecture*) and G. Lü, Z. Wang & J. Wu (`arXiv:2610.20242`, *On the Hardy–Littlewood–Chowla conjecture*). Neither paper treats Goldbach or an "$H$-adic fiber engine" on $H - n$ directly.

Inspired by those determinant/moment-contraction methods, we formulate the following **parameterized abstraction** for a shifted-fiber $H - n$ setting:
- $k$ pairwise-disjoint dyadic prime bands $I_1, \dots, I_k$ with log-scales $\lambda_r = \log Y_r$ ($r = 1, \dots, k$, top scale $\Lambda = \lambda_k = \log Y$) and dummy-prime multiplicities $J_r \ge 0$ ($J_r + 1$ slots per band),
- total state log-budget $A = \sum_{r=1}^k (J_r + 1)\lambda_r$,
- CRT equidistribution ceiling $2 R A \le c_{\mathrm{crt}} L$ (where $L = \log H$ and $2 R$ is the walk length),
- spectral-root contraction condition
  $$\rho_{\mathrm{eff}} \;:=\; \exp\!\left(\frac{A}{2 R}\right)\sqrt{\frac{2 R}{\prod_{r=1}^k (J_r + 1)}} \;\le\; C^{-1/2} L^{-E_0},$$
  where $E_0 \ge 0$ encodes polynomial loss absorbed by minor-arc / reflection transfer ($E_0 = 0$ for pure $o(1)$ relative contraction, $E_0 = 1/2$ for $L^{-1/2}$, $E_0 = 1$ for $L^{-1}$).

---

## 2. Unconditional $k = 1$ Impossibility and the Equal-Allocation Fixed-$k$ Ceiling

### 2.1 Unconditional $k = 1$ Obstruction (Lean-verified)

> **Theorem 1 (`exp_ge_e_mul_self`, `k1_contraction_sq_lower_bound`, `k1_contraction_impossibility` — Lean-verified).**  
> For **every** real $R > 0$, $\lambda \ge \log 2$, and integer $J \ge 0$,
> $$\exp\!\left(\frac{(J + 1)\lambda}{2 R}\right)\sqrt{\frac{2 R}{J + 1}} \;\ge\; \sqrt{2 e \lambda} \;\ge\; \sqrt{2 e \log 2} \;>\; 1 \qquad (\sqrt{2 e \log 2} \approx 1.941221).$$

Hence within this parameter model, $k = 1$ cannot achieve bare contraction $\rho_{\mathrm{eff}} < 1$ for any choice of $(R, J, \lambda)$.

### 2.2 Exact Equal-Allocation Fixed-$k$ Ceiling (Lean-verified)

When all $k \ge 2$ bands share the same dummy multiplicity $J_1 = \dots = J_k = J$ (so $A = c_D (J + 1) \Lambda$ and $\prod_{r=1}^k (J_r + 1) = (J + 1)^k$), optimizing $x = A / R$ via $x^a e^{-b x} \le (a / (b e))^a$ yields:

> **Theorem 2 (`rpow_exp_upper_bound`, `equal_allocation_fixed_k_ceiling` — Lean-verified).**  
> For any fixed integer $k \ge 2$, any $E_0 \in \mathbb{R}$, and any positive $(L, c_{\mathrm{crt}}, c_D, C, A, R, \Lambda, J+1)$ satisfying $A = c_D (J + 1) \Lambda$, $2 R A \le c_{\mathrm{crt}} L$, and $C L^{2 E_0} (2 R) e^{A / R} \le (J + 1)^k$,
> $$\Lambda \;\le\; \frac{(c_{\mathrm{crt}}/2)^{\frac{k-1}{2k}}}{c_D (2 C)^{1/k}} \left(\frac{k+1}{2 e}\right)^{\frac{k+1}{2k}} L^{\frac{k - 1 - 4 E_0}{2 k}}.$$

Thus under equal dummy allocation, no finite fixed $k$ can reach $\Lambda \asymp L^{1/2}$: with $\theta_{\mathrm{eq}}(k) = \frac{k - 1 - 4 E_0}{2 k}$, for $E_0 = 0$ we get $1/4, 1/3, 3/8, 2/5$ at $k = 2, 3, 4, 5$; for $E_0 = 1/2$, positive exponent starts at $k = 4$ ($1/8$ at $k = 4$, $1/5$ at $k = 5$); for $E_0 = 1$, positive exponent starts at $k = 6$ ($1/12$ at $k = 6$, $1/7$ at $k = 7$).

---

## 3. AM–GM Tapered / Unequal Dummy Allocation ($J_k = 0$)

### 3.1 Algebraic Compatibility & Weighted AM–GM Optimality (Lean-verified)

Allowing unequal band sizes $|S_r| = J_r + 1$ across pairwise-disjoint prime bands $S_1, \dots, S_k$—explicitly permitting **$J_k = 0$** (zero dummy primes in the top band, $|S_k| = 1$)—preserves the algebraic invariants of the cofactor/gcd construction:
- *Lean proves* (`unequal_band_cofactor_card`): with $c = \prod_r \prod_{p \in S_r} p$ and $B = \{\prod_r f(r) : f \in \prod_r S_r\}$, every $b \in B$ divides $c$ and $|\{c / b : b \in B\}| = |B| = \prod_{r=1}^k |S_r|$.
- *Lean proves* (`unequal_band_gcd_eq_dummy`): for any $d > 0$ and coprime $(a, b)$, $\gcd(d b, d a) = d$, $(d b)/d = b$, and $(d a)/d = a$.
- *Lean proves* (`weighted_amgm_slot_product_le`): under $\sum_{r=1}^k (J_r + 1)\lambda_r \le A$,
  $$\left(\prod_{r=1}^k (J_r + 1)\right)\left(\prod_{r=1}^k \lambda_r\right) \;\le\; \left(\frac{A}{k}\right)^k.$$

### 3.2 Exact Phase Diagram of AM–GM Tapered Allocation (Continuous Parameter Model)

Both witnesses below are formalized in Lean over the **continuous real-valued parameter model** (rounding $J_r + 1$ to positive integers and ensuring each small band at scale $c_\lambda \log L$ contains enough primes are standard paper-side steps, not formalized in Lean).

1. **Supercritical Regime I ($k > 2 + 4 E_0$, with $J_k = 0$):**  
   - *Lean proves* (`supercritical_tapered_sqrt_L_log_L_witness`): for any $s = k - 1$, $E_0$, $c_{\mathrm{crt}}, \alpha > 0$, $L \ge e$, setting $A = \sqrt{c_{\mathrm{crt}}\alpha L \log L / 2}$, $R = A/(\alpha\log L)$, $S_{\mathrm{slots}} = L^{2 E_0}(2 R) L^\alpha$, and $S_{\mathrm{small}} = C_{\mathrm{small}} \log L \cdot S_{\mathrm{slots}}^{1/s}$, **under the explicit dominance hypothesis** `hdom` ($S_{\mathrm{small}} \le \frac{1}{2} A$) we obtain exact CRT saturation $2 R A = c_{\mathrm{crt}} L$, exact contraction $\exp(A/(2R))\sqrt{2R/S_{\mathrm{slots}}} = L^{-E_0}$, and $\Lambda = A - S_{\mathrm{small}} \ge \frac{1}{2}\sqrt{c_{\mathrm{crt}}\alpha L \log L / 2}$.
   - *Asymptotic / paper step (not formalized in Lean):* Since $S_{\mathrm{small}} \asymp (\log L)\, L^{\frac{2 E_0 + 1/2 + \alpha}{k-1}} (\log L)^{O(1)}$ and $A \asymp \sqrt{L \log L}$, the dominance hypothesis `hdom` holds for all sufficiently large $L$ whenever $0 < \alpha < \frac{k - 2 - 4 E_0}{2}$, reaching $\Lambda = \bigl(\sqrt{\frac{c_{\mathrm{crt}}(k - 2 - 4 E_0)}{4}} - o(1)\bigr)\sqrt{L \log L}$ at finite fixed $k$: **$k = 3$** ($E_0 = 0$), **$k = 5$** ($E_0 = 1/2$), **$k = 7$** ($E_0 = 1$).
2. **Boundary-Strip Regime II ($1 + 4 E_0 < k \le 2 + 4 E_0$):**  
   - *Lean proves* (`boundary_strip_tapered_boost`, `tapered_vs_equal_exponent_gap`): setting $A = R = \sqrt{c_{\mathrm{crt}} L / 2}$, $J_{\mathrm{tiny}} = A/(k c_\lambda \log L)$, $J_k + 1 = L^{2 E_0}(2 A) e / J_{\mathrm{tiny}}^{k - 1}$, and $\Lambda = (A/k)/(J_k + 1)$ achieves exact CRT saturation, exact contraction $L^{-E_0}$, and exact closed form
     $$\Lambda \;=\; \frac{(c_{\mathrm{crt}}/2)^{\frac{k-1}{2}}}{2 e k^k c_\lambda^{k-1}} \cdot \frac{L^{\frac{k - 1}{2} - 2 E_0}}{(\log L)^{k - 1}},$$
     whose exponent $\frac{k - 1}{2} - 2 E_0$ equals **exactly $k$ times** the equal-allocation exponent $\frac{k - 1 - 4 E_0}{2 k}$. (Note on paper: $J_k + 1 \ge 1$ for large $L$ requires $k \le 2 + 4 E_0$, matching the Regime II upper boundary.)

| $E_0$ | Band count $k$ | Equal Allocation $\log Y$ | AM–GM Tapered $\log Y$ | Regime |
| :- | :- | :--- | :--- | :--- |
| $0$ | $k = 1$ | Impossible ($\rho \ge 1.9412$) | Impossible ($\rho \ge 1.9412$) | Subcritical |
| $0$ | $k = 2$ | $\Theta(L^{1/4})$ | $\Theta(L^{1/2} / \log L)$ ($2\times$ exponent) | Regime II |
| $0$ | $k = 3$ | $\Theta(L^{1/3})$ | $\Theta(\sqrt{L \log L})$ ($J_3 = 0$) | **Regime I** |
| $1/2$ | $k = 4$ | $\Theta(L^{1/8})$ | $\Theta(L^{1/2} / (\log L)^3)$ ($4\times$ exponent) | Regime II |
| $1/2$ | $k = 5$ | $\Theta(L^{1/5})$ | $\Theta(\sqrt{L \log L})$ ($J_5 = 0$) | **Regime I** |
| $1$ | $k = 6$ | $\Theta(L^{1/12})$ | $\Theta(L^{1/2} / (\log L)^5)$ ($6\times$ exponent) | Regime II |
| $1$ | $k = 7$ | $\Theta(L^{1/7})$ | $\Theta(\sqrt{L \log L})$ ($J_7 = 0$) | **Regime I** |

---

## 4. Honest Structural Limits: Reflected Exceptional Pairs & Two-Sided Cross-Allocation

1. **Reflected Exceptional-Pair Ceiling (argued on paper only; not formalized in Lean):** Although AM–GM tapering pushes $\log Y$ to $\Theta(\sqrt{L \log L})$ at finite fixed $k > 2 + 4 E_0$, in a reflected shifted-fiber transfer the exceptional-pair error depends on the smallest-band prime scale as well as the product of band scales. Shrinking $\lambda_1 \asymp \log L$ trades off directly against the exceptional-pair saving, capping full reflected closure on paper at $H / L^{\frac{k - 1 - 4 E_0}{k}}$ (fixed $k$) and $H / L^{1 - O(\frac{\log\log\log L}{\log\log L})}$ (variable $k \asymp \frac{\log L}{\log\log L}$).
2. **Two-Sided Cross-Allocation Obstruction:**  
   - *Lean proves* (`twosided_cross_allocation_raw_coord_dvd_failure`): explicitly at $p = 11$, $d = 3 \cdot 5 \cdot 13 \cdot 17 = 3315$, $a_L = 7$, $b_R = 101$, $a_R = 103$, $p$ is prime, $p \nmid d b_R a_L$, yet $d(a_R - b_R) \equiv 8 \not\equiv 10 \equiv -d b_R a_L \pmod{11}$.
   - *Paper context (not formalized in Lean):* Inserting prime multipliers on both sides of the shifted equation ($b_R a_L m n - a_R b_L r s = (b_R - a_R) H$, determinant $d(a_R - b_R)$, state product $c = d b_R a_L$) therefore **need not satisfy** the one-sided raw-coordinate divisibility congruence $\det(w, w') \equiv -c \pmod p$ for opposite-side returning primes $p \mid b_L$ coprime to $c$.

---

## 5. Reproducibility

The 12 formal results are verified directly by Lean (`lake env lean lean/GoldbachCircleToolkit/HadicTaperedSlotKit.lean` and `lean/Examples/HadicTaperedSlotKitDemo.lean`). The phase-diagram exponents in §3 can be numerically cross-checked in log-space at large $\log L \in \{400, 800\}$ by grid-searching $\log x = \log(A/R)$ under the exact constraints $2 R A = c_{\mathrm{crt}} L$ and $\log\rho_{\mathrm{eff}} = -E_0 \log L$ for equal vs. tapered $(J_1, \dots, J_k)$ allocations.
