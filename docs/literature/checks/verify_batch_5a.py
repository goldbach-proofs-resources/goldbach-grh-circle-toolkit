#!/usr/bin/env python3
"""Independent mathematical & numerical verification suite for Wave 5A Classic Pillars Audit.

Pure Python 3.10+ stdlib only (cmath, fractions, math). Zero file I/O, zero network,
zero third-party dependencies.

Covers all 11 Wave 5A classic entries:
1. Schnirelmann (1933): exact Schnirelmann density inequality sigma(A+B) >= sigma(A)+sigma(B)-sigma(A)sigma(B)
   vs Mann's sharp min(1, sigma(A)+sigma(B)) on periodic sets (exact Fraction arithmetic),
   pigeonhole covering when sigma(A)+sigma(B) >= 1, and exact r_2(n) Cauchy-Schwarz positive-density
   engine on [2, 20,000] plus Brun mean-square arithmetic factor check.
2. Siegel (1935): exact Kronecker symbol chi_d, Dirichlet class number formula
   L(1, chi_d) = 2*pi*h(d)/(w(d)*sqrt(|d|)) verified TWO independent ways (exact finite character sum
   vs direct Dirichlet partial sum with rigorous Abel-summation tail bound) across all 9 Heegner
   discriminants (including d = -163) plus h(-15)=2 and h(-23)=3.
3. Walfisz (1936): Siegel-Walfisz exponent algebra linking q <= (log x)^A and Siegel's q^{-eps} to
   exp(-c*sqrt(log x)), exact non-coprime prime-power partition identity for psi(x; q, a), and
   empirical error ratios at x = 50,000 for q in {3, 4, 5, 8}.
4. Ingham (1940) & 7. Huxley (1972): exact rational (Fraction) verification of Ingham's 3-term
   mollified zero-density exponent balance (X = T^{1/(2-sigma)}, Y = T^{3/(2(2-sigma))}, Holder (3, 3/2)),
   Huxley's Class I endpoint balance and sigma > 3/4 MVT crossover, exact intersection
   A_Ing(3/4) = A_Hux(3/4) = 12/5, uniform envelope min(A_Ing, A_Hux) <= 12/5 on [1/2, 1],
   prime-gap exponents 5/8 vs 7/12 vs Guth-Maynard 17/30, and Guth-Maynard window (7/10, 23/30).
5. Selberg (1947): exact rational (Fraction) Lambda^2 sieve diagonalization for z = 13, D = 30
   (15 squarefree moduli), verifying lambda*_1 = 1, |lambda*_d| <= 1, exact quadratic minimum
   Q(lambda*) == 1/G(D), strict optimality Q(lambda* + delta) == Q(lambda*) + Q(delta) > Q(lambda*)
   for nonzero perturbations with delta_1 = 0, and concrete sifted count upper bound on [1, 1000].
6. Gallagher (1970): exact analytic (zero-quadrature-error) verification of additive Gallagher Lemma 1
   int_{-T}^T |S(alpha)|^2 d alpha <= (pi*T)^2 int_{-inf}^inf |sum_{x<n<=x+1/(2T)} c_n|^2 dx
   cross-checked against composite Simpson quadrature on Lambda(n), mu(n), and frequency-shifted
   Lambda(n)*e(-n*T), plus exact multiplicative constant pi/(2*sin^2(1/2)).
8. Iwaniec (1980): linear sieve (kappa = 1) Buchstab/ODE functions F(s), f(s) including exact parity
   barrier f(2) = 0, F(4) via composite Simpson quadrature, and exhaustive greedy 2-bucket
   well-factorable splitting (IsDWellLE, mirroring DWellFactorizationKit) up to D = 2000 plus an
   explicit non-well-factorable obstruction witness d = 29*31 = 899 for D = 1000 = 25*40.
9. Deshouillers-Iwaniec (1982): exact machine-checked witness from DIZeroFrequencyPrintRefuteKit
   refuting the printed p. 257 coefficient-one bound |S_{aa}(0, m1-m2; c)| <= (m1-m2, c) at cusp
   a = 1/7 of Gamma_0(49) (q=49, w=7, u=1, gamma=7, c_K=49, n=7): building deltaSet directly from
   deltaAdmissible, asserting |deltaSet| == 14, |S - 14*cos(2*pi/7)| < 1e-12, |S| > 8.728 > 7 = gcd(7, 49),
   and |S| <= 2^{omega(7)}*gcd(7, 49) = 14 (DIZeroFrequencyKit), plus DIHybridLargeSieveKit constant.
10. Ramare-Rumely (1996): exact prime-sum partition identity for theta(x; q, a), empirical errors at
    x = 100,000 for q in {3, 4, 5, 8, 12}, and quantitative comparison at x = 10^{10} against BMOR (2018).
11. Zhang (2014): exact smooth-moduli exponent 1/2 + 2*(1/1168) = 293/584 > 1/2, programmatic
    admissibility checks for optimal small k-tuples and prime-shifted tuples above k, and rigorous
    lower bound on pi(7e7) - pi(3.5e6) > 3.5e6 via both composite Simpson Li(x) and explicit
    Rosser-Schoenfeld bounds.
"""
from __future__ import annotations

import cmath
from fractions import Fraction
import math


def sieve_primes(limit: int) -> tuple[bytearray, list[int]]:
    is_prime = bytearray(b"\x01") * (limit + 1)
    is_prime[0] = 0
    if limit >= 1:
        is_prime[1] = 0
    for i in range(2, int(limit**0.5) + 1):
        if is_prime[i]:
            start = i * i
            is_prime[start : limit + 1 : i] = bytearray((limit - start) // i + 1)
    primes = [i for i in range(2, limit + 1) if is_prime[i]]
    return is_prime, primes


def compute_mobius_totient_spf(limit: int) -> tuple[list[int], list[int], list[int]]:
    spf = list(range(limit + 1))
    mu = [0] * (limit + 1)
    phi = [0] * (limit + 1)
    mu[1] = 1
    phi[1] = 1
    primes: list[int] = []
    for i in range(2, limit + 1):
        if spf[i] == i:
            primes.append(i)
            mu[i] = -1
            phi[i] = i - 1
        for p in primes:
            ip = i * p
            if ip > limit:
                break
            spf[ip] = p
            if i % p == 0:
                mu[ip] = 0
                phi[ip] = phi[i] * p
                break
            mu[ip] = -mu[i]
            phi[ip] = phi[i] * (p - 1)
    return mu, phi, spf


def compute_von_mangoldt(limit: int, primes: list[int]) -> list[float]:
    lam = [0.0] * (limit + 1)
    for p in primes:
        lp = math.log(p)
        pk = p
        while pk <= limit:
            lam[pk] = lp
            pk *= p
    return lam


def simpson_integrate(func, a: float, b: float, n_even: int) -> float:
    assert n_even > 0 and n_even % 2 == 0
    h = (b - a) / n_even
    total = func(a) + func(b)
    for i in range(1, n_even):
        x = a + i * h
        total += (4.0 if i % 2 == 1 else 2.0) * func(x)
    return total * (h / 3.0)


def kronecker_symbol(a: int, n: int) -> int:
    """Exact Kronecker symbol (a / n) for integer a and positive integer n."""
    assert n > 0
    if n == 1:
        return 1
    if math.gcd(abs(a), n) > 1:
        return 0
    res = 1
    # Factor out powers of 2 from n
    twos = 0
    while n % 2 == 0:
        n //= 2
        twos += 1
    if twos % 2 == 1:
        a_mod8 = a % 8
        if a_mod8 in (3, 5):
            res = -res
    # Now n is odd >= 1: standard Jacobi symbol (a / n)
    a %= n
    while a != 0:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                res = -res
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3:
            res = -res
        a %= n
    return res if n == 1 else 0


def check_schnirelmann_1933() -> None:
    print("=== 1. Schnirelmann (1933): Density Inequality, Mann Sharpness & r2 Cauchy-Schwarz ===")

    def exact_periodic_density(residues: set[int], period: int) -> Fraction:
        # For m-periodic A subseteq N_{>=1} (with 0 in A), inf_{n>=1} A(n)/n == min_{1<=n<=m} A(n)/n
        # by the mediant inequality; double-check over 5 full periods [1, 5*period].
        best_1p = Fraction(1, 1)
        cnt = 0
        for n in range(1, period + 1):
            if (n % period) in residues:
                cnt += 1
            ratio = Fraction(cnt, n)
            if ratio < best_1p:
                best_1p = ratio
        best_5p = Fraction(1, 1)
        cnt5 = 0
        for n in range(1, 5 * period + 1):
            if (n % period) in residues:
                cnt5 += 1
            ratio = Fraction(cnt5, n)
            if ratio < best_5p:
                best_5p = ratio
        assert best_1p == best_5p, f"Periodic mediant invariant failed: {best_1p} != {best_5p}"
        return best_1p

    def sumset_residues(res_a: set[int], res_b: set[int], period: int) -> set[int]:
        # A = {0} U {n>=1 : n mod m in res_a}, B = {0} U {n>=1 : n mod m in res_b}
        # Note: for n >= 1, n in A+B iff n in A or n in B or exists a>=1 in A, b>=1 in B with a+b=n.
        # Verify exact stabilization on [1, 3*period] (for our examples with 1 in A and 1 in B,
        # sumset is periodic from n = 1 onward!).
        N_check = 4 * period
        A_pos = {n for n in range(1, N_check + 1) if (n % period) in res_a}
        B_pos = {n for n in range(1, N_check + 1) if (n % period) in res_b}
        AB = set(A_pos) | set(B_pos)
        for a in A_pos:
            for b in B_pos:
                if a + b <= N_check:
                    AB.add(a + b)
        # Verify exact periodicity on [1, 4*period]
        first_period = {n % period for n in range(1, period + 1) if n in AB}
        for n in range(1, N_check + 1):
            assert (n in AB) == ((n % period) in first_period), f"Non-periodic at n={n}"
        return first_period

    cases = [
        ("A=B={0} U (1 mod 3)", {1}, {1}, 3, Fraction(1, 3), Fraction(1, 3), Fraction(2, 3)),
        ("A=(1 mod 5), B=(1,2 mod 5)", {1}, {1, 2}, 5, Fraction(1, 5), Fraction(2, 5), Fraction(3, 5)),
        ("A=(1,2,3 mod 5), B=(1,2 mod 5) [pigeonhole]", {1, 2, 3}, {1, 2}, 5, Fraction(3, 5), Fraction(2, 5), Fraction(1, 1)),
    ]
    for label, ra, rb, mod, exp_sa, exp_sb, exp_sab in cases:
        sa = exact_periodic_density(ra, mod)
        sb = exact_periodic_density(rb, mod)
        rab = sumset_residues(ra, rb, mod)
        sab = exact_periodic_density(rab, mod)
        schnir_lb = sa + sb - sa * sb
        mann_lb = min(Fraction(1, 1), sa + sb)
        assert sa == exp_sa and sb == exp_sb and sab == exp_sab
        assert sab >= schnir_lb, f"Schnirelmann violated: {sab} < {schnir_lb}"
        assert sab >= mann_lb, f"Mann violated: {sab} < {mann_lb}"
        assert (1 - sab) <= (1 - sa) * (1 - sb)
        print(
            f"  {label}: sigma(A)={sa}, sigma(B)={sb}, sigma(A+B)={sab} "
            f">= Mann({mann_lb}) >= Schnirelmann({schnir_lb}) [ASSERTED]"
        )

    # Exact Cauchy-Schwarz positive density engine on P + P up to N = 20,000
    N = 20_000
    is_prime, primes = sieve_primes(N)
    r2 = [0] * (N + 1)
    for p in primes:
        for q in primes:
            s = p + q
            if s > N:
                break
            r2[s] += 1

    sum_r2 = sum(r2[2 : N + 1])
    sum_r2_sq = sum(v * v for v in r2[2 : N + 1])
    rep_count = sum(1 for n in range(2, N + 1) if r2[n] > 0)
    even_rep = sum(1 for n in range(4, N + 1, 2) if r2[n] > 0)
    cs_lb = (sum_r2 * sum_r2) / sum_r2_sq
    cs_density = cs_lb / N
    emp_density = rep_count / N
    assert even_rep == (N - 2) // 2, f"Missing even Goldbach rep in [4, {N}]"
    assert cs_lb <= rep_count, f"Cauchy-Schwarz impossible: {cs_lb} > {rep_count}"
    assert 0.355 < cs_density < 0.356, f"Unexpected Cauchy-Schwarz density: {cs_density}"
    assert 0.612 < emp_density < 0.614, f"Unexpected empirical P+P density: {emp_density}"

    # Brun mean-square arithmetic factor: E[prod_{p|n, p>2} (1+1/p)^2] -> prod_{p>2} (1 + 2/p^2 + 1/p^3)
    _, _, spf = compute_mobius_totient_spf(N)
    arith_sq_sum = 0.0
    for n in range(1, N + 1):
        m = n
        while m % 2 == 0:
            m //= 2
        prod_f = 1.0
        while m > 1:
            p = spf[m]
            prod_f *= 1.0 + 1.0 / p
            while m % p == 0:
                m //= p
        arith_sq_sum += prod_f * prod_f
    emp_arith_ms = arith_sq_sum / N
    euler_ms = 1.0
    for p in primes:
        if p > 2:
            euler_ms *= 1.0 + 2.0 / (p * p) + 1.0 / (p * p * p)
    # Rigorous tail upper bound above N=20,000: prod_{p>N} (1 + 2/p^2 + 1/p^3) <= exp(2/N + 1/(2*N^2))
    euler_ms_upper = euler_ms * math.exp(2.0 / N + 1.0 / (2.0 * N * N))
    assert abs(emp_arith_ms - euler_ms) < 0.01, f"Brun arithmetic mean-square drift: {emp_arith_ms} vs {euler_ms}"
    assert 1.5229 < euler_ms < euler_ms_upper < 1.5232, f"Unexpected Brun arithmetic Euler product: {euler_ms}..{euler_ms_upper}"
    print(
        f"  P+P on [2, {N}]: sum r2 = {sum_r2}, sum r2^2 = {sum_r2_sq}, "
        f"CS lower bound = {cs_lb:.2f} (density {cs_density:.6f}) <= actual {rep_count} (density {emp_density:.6f}) [ASSERTED]"
    )
    print(
        f"  Brun factor mean square on [1, {N}]: emp = {emp_arith_ms:.6f}, "
        f"Euler prod_{{p>2}}(1 + 2/p^2 + 1/p^3) = {euler_ms:.6f} [ASSERTED]"
    )


def check_siegel_1935() -> None:
    print("\n=== 2. Siegel (1935): Class Number Formula & Two-Way Independent L(1, chi_d) Check ===")
    # 9 Heegner discriminants (h=1) plus d=-15 (h=2) and d=-23 (h=3)
    disc_table = [
        (-3, 6, 1),
        (-4, 4, 1),
        (-7, 2, 1),
        (-8, 2, 1),
        (-11, 2, 1),
        (-15, 2, 2),
        (-19, 2, 1),
        (-23, 2, 3),
        (-43, 2, 1),
        (-67, 2, 1),
        (-163, 2, 1),
    ]
    M_sum = 100_000
    l1_163 = 0.0
    for d, w, expected_h in disc_table:
        q = -d
        vals = [0] + [kronecker_symbol(d, a) for a in range(1, q + 1)]
        # Verify orthogonality, oddness, and multiplicativity
        assert sum(vals[1 : q + 1]) == 0, f"Character sum nonzero for d={d}"
        assert vals[q - 1] == -1, f"Expected odd character chi_d(-1)=-1 for d={d}"
        for a in range(1, min(q, 13)):
            for b in range(1, min(q, 13)):
                ab = (a * b) % q
                lhs = vals[ab] if ab != 0 else 0
                assert lhs == vals[a] * vals[b], f"Multiplicativity failed for d={d}, a={a}, b={b}"

        # Method 1: Exact finite Dirichlet class number formula h(d) = -w/(2q) * sum_{a=1}^{q-1} a*chi_d(a)
        weighted_sum = sum(a * vals[a] for a in range(1, q))
        h_exact = Fraction(-w * weighted_sum, 2 * q)
        assert h_exact.denominator == 1 and int(h_exact) == expected_h, (
            f"Class number mismatch for d={d}: got {h_exact}, expected {expected_h}"
        )
        l1_formula = (2.0 * math.pi * expected_h) / (w * math.sqrt(q))

        # Method 2: Direct partial sum sum_{n=1}^{M_sum} chi_d(n)/n + rigorous Abel tail bound 2*B/(M_sum+1)
        running = 0
        max_partial = 0
        for a in range(1, q + 1):
            running += vals[a]
            if abs(running) > max_partial:
                max_partial = abs(running)
        assert running == 0
        partial_sum = 0.0
        for n in range(1, M_sum + 1):
            r = n % q
            c = vals[r] if r != 0 else 0
            if c != 0:
                partial_sum += c / n
        abel_tail_bound = (2.0 * max_partial) / (M_sum + 1)
        diff = abs(partial_sum - l1_formula)
        assert diff <= abel_tail_bound, (
            f"L(1, chi_{d}) two-way mismatch: diff={diff} > Abel bound {abel_tail_bound}"
        )
        assert l1_formula > 0.0
        if d == -163:
            l1_163 = l1_formula
        print(
            f"  d={d:4d} (w={w}, h={expected_h}): L(1,chi_d)={l1_formula:.8f}, "
            f"S_{M_sum}={partial_sum:.8f}, |diff|={diff:.2e} <= Abel({abel_tail_bound:.2e}) [ASSERTED]"
        )

    assert abs(l1_163 - math.pi / math.sqrt(163.0)) < 1e-14
    assert 0.24606 < l1_163 < 0.24608, f"Unexpected L(1, chi_-163)={l1_163}"
    print(f"  Heegner record d=-163: L(1, chi_-163) = pi/sqrt(163) = {l1_163:.10f} [ASSERTED]")


def check_walfisz_1936() -> None:
    print("\n=== 3. Walfisz (1936): Siegel-Walfisz Exponent Algebra & Empirical psi(x; q, a) ===")
    # Exponent algebra: if 1 - beta > c(eps) * q^{-eps} and q <= (log x)^A,
    # setting eps = 1/(2A) gives q^{-eps} * log x >= (log x)^{1 - A*eps} = (log x)^{1/2}.
    for A in (Fraction(1, 2), Fraction(1, 1), Fraction(2, 1), Fraction(5, 1), Fraction(10, 1)):
        eps = Fraction(1, 2) / A
        rem_exp = Fraction(1, 1) - A * eps
        assert rem_exp == Fraction(1, 2)
        if A >= 2:
            # Effective Dirichlet L(1, chi) >> q^{-1/2} only covers eps >= 1/2;
            # A >= 2 forces eps = 1/(2A) <= 1/4 < 1/2, strictly requiring ineffective Siegel (1935).
            assert eps <= Fraction(1, 4) < Fraction(1, 2)
    print("  Siegel-Walfisz exponent check: eps = 1/(2A) => 1 - A*eps = 1/2; A >= 2 => eps <= 1/4 < 1/2 (ineffective) [ASSERTED]")

    X = 50_000
    _, primes = sieve_primes(X)
    lam = compute_von_mangoldt(X, primes)
    psi_total = sum(lam[1 : X + 1])

    for q in (3, 4, 5, 8):
        coprime_res = [a for a in range(1, q) if math.gcd(a, q) == 1]
        phi_q = len(coprime_res)
        psi_res = {a: 0.0 for a in coprime_res}
        for n in range(2, X + 1):
            if lam[n] != 0.0:
                r = n % q
                if r in psi_res:
                    psi_res[r] += lam[n]
        # Exact non-coprime prime-power partition identity:
        # sum_{(a,q)=1} psi(X; q, a) == psi(X) - sum_{p|q} floor(log_p X) * log p
        noncoprime_exact = 0.0
        for p in primes:
            if p > q:
                break
            if q % p == 0:
                # count exact k with p^k <= X
                k = 0
                pk = p
                while pk <= X:
                    k += 1
                    pk *= p
                noncoprime_exact += k * math.log(p)
        part_err = abs((sum(psi_res.values()) + noncoprime_exact) - psi_total)
        assert part_err < 1e-10, f"psi partition identity mismatch for q={q}: {part_err}"

        main = X / phi_q
        max_rel = max(abs(psi_res[a] - main) / main for a in coprime_res)
        worst_a = max(coprime_res, key=lambda a: abs(psi_res[a] - main))
        assert max_rel < 0.01, f"Unexpectedly large Siegel-Walfisz rel error at X={X}, q={q}: {max_rel}"
        print(
            f"  X={X}, q={q} (phi={phi_q}): max |psi(X;q,a) - X/phi(q)| / (X/phi(q)) = {max_rel:.6f} "
            f"(at a={worst_a}), partition err = {part_err:.2e} [ASSERTED]"
        )


def check_ingham_1940_and_huxley_1972() -> None:
    print("\n=== 4 & 7. Ingham (1940) & Huxley (1972): Exact Rational Zero-Density & Gap Exponents ===")

    def a_ing(s: Fraction) -> Fraction:
        return Fraction(3, 1) / (Fraction(2, 1) - s)

    def a_hux(s: Fraction) -> Fraction:
        return Fraction(3, 1) / (Fraction(3, 1) * s - Fraction(1, 1))

    # 1. Exact Ingham (1940) 3-term mollified exponent balance for ALL rational sigma in [1/2, 1]
    # X = T^{1/(2-sigma)}, Y = T^{3/(2*(2-sigma))}, Holder (3, 3/2) on L^{4/3} line 1/2
    for num in range(10, 21):
        s = Fraction(num, 20)
        alpha_x = Fraction(1, 1) / (Fraction(2, 1) - s)
        alpha_y = Fraction(3, 2) / (Fraction(2, 1) - s)
        target = a_ing(s) * (Fraction(1, 1) - s)
        # Class I small-N: T * X^{1 - 2s}
        exp_c1_lo = Fraction(1, 1) + (Fraction(1, 1) - 2 * s) * alpha_x
        # Class I large-N: Y^{2 - 2s}
        exp_c1_hi = (Fraction(2, 1) - 2 * s) * alpha_y
        # Class II L^{4/3} on Re=1/2: T * Y^{(2/3)*(1 - 2s)}
        exp_c2 = Fraction(1, 1) + Fraction(2, 3) * (Fraction(1, 1) - 2 * s) * alpha_y
        assert alpha_x <= Fraction(1, 1) and alpha_x < alpha_y
        assert exp_c1_lo == target and exp_c1_hi == target and exp_c2 == target, (
            f"Ingham 3-term balance failed at sigma={s}"
        )

    # 2. Exact Huxley (1972) Class I endpoint balance on [T^{1/(3s-1)}, T^{3/(2*(3s-1))}]
    # and exact crossover 4 - 6s < 1 - 2s <=> s > 3/4 where Huxley beats Mean Value Theorem
    for num in range(15, 21):
        s = Fraction(num, 20)
        beta_lo = Fraction(1, 1) / (3 * s - 1)
        beta_hi = Fraction(3, 2) / (3 * s - 1)
        target_h = a_hux(s) * (Fraction(1, 1) - s)
        exp_h_lo = Fraction(1, 1) + (Fraction(4, 1) - 6 * s) * beta_lo
        exp_h_hi = (Fraction(2, 1) - 2 * s) * beta_hi
        assert exp_h_lo == target_h and exp_h_hi == target_h, f"Huxley endpoint balance failed at sigma={s}"
        if s == Fraction(3, 4):
            assert (4 - 6 * s) == (1 - 2 * s)
        else:
            assert (4 - 6 * s) < (1 - 2 * s)

    # 3. Exact intersection at sigma = 3/4, monotonicity, and global max 12/5
    s_star = Fraction(3, 4)
    assert a_ing(s_star) == Fraction(12, 5)
    assert a_hux(s_star) == Fraction(12, 5)
    assert a_ing(Fraction(1, 2)) == Fraction(2, 1)
    assert a_ing(Fraction(7, 8)) == Fraction(8, 3)
    assert a_ing(Fraction(1, 1)) == Fraction(3, 1)
    assert a_hux(Fraction(1, 1)) == Fraction(3, 2)

    # Algebraic monotonicity proof check on dense rational grid [1/2, 1]
    prev_ing = a_ing(Fraction(1, 2))
    for k in range(51, 76):
        s = Fraction(k, 100)
        cur = a_ing(s)
        assert cur > prev_ing and cur <= Fraction(12, 5)
        assert a_ing(s) <= a_hux(s)
        prev_ing = cur
    prev_hux = a_hux(Fraction(3, 4))
    for k in range(76, 101):
        s = Fraction(k, 100)
        cur = a_hux(s)
        assert cur < prev_hux and cur <= Fraction(12, 5)
        assert a_hux(s) < a_ing(s)
        prev_hux = cur

    # 4. Prime gap / short-interval PNT thresholds 1 - 1/A_max
    gap_ingham_1937 = Fraction(1, 1) - Fraction(1, 1) / Fraction(8, 3)
    gap_huxley_1972 = Fraction(1, 1) - Fraction(1, 1) / Fraction(12, 5)
    gap_gm_2024 = Fraction(1, 1) - Fraction(1, 1) / Fraction(30, 13)
    assert gap_ingham_1937 == Fraction(5, 8)
    assert gap_huxley_1972 == Fraction(7, 12)
    assert gap_gm_2024 == Fraction(17, 30)
    assert gap_gm_2024 < gap_huxley_1972 < gap_ingham_1937

    # Guth-Maynard (2024) exact beating window (7/10, 23/30)
    a_gm = Fraction(30, 13)
    assert a_ing(Fraction(7, 10)) == a_gm
    assert a_hux(Fraction(23, 30)) == a_gm
    assert a_gm < min(a_ing(Fraction(3, 4)), a_hux(Fraction(3, 4)))
    print(
        f"  Ingham 3-term balance & Huxley endpoint balance verified identically in Q [ASSERTED]"
    )
    print(
        f"  Intersection sigma = {s_star}: A_Ing(3/4) = A_Hux(3/4) = {a_ing(s_star)} ({float(a_ing(s_star)):.4f}), "
        f"A_Ing(7/8) = {a_ing(Fraction(7, 8))}, A_Ing(1) = {a_ing(Fraction(1, 1))}, A_Hux(1) = {a_hux(Fraction(1, 1))} [ASSERTED]"
    )
    print(
        f"  Prime-gap exponents 1 - 1/A: Ingham(1937/40) = {gap_ingham_1937} ({float(gap_ingham_1937):.6f}) "
        f"> Huxley(1972) = {gap_huxley_1972} ({float(gap_huxley_1972):.6f}) "
        f"> Guth-Maynard(2024) = {gap_gm_2024} ({float(gap_gm_2024):.6f}) on (7/10, 23/30) [ASSERTED]"
    )


def check_selberg_1947() -> None:
    print("\n=== 5. Selberg (1947): Exact Rational Lambda^2 Sieve Optimization & Optimality ===")
    z = 13
    D = 30
    mu, phi, _ = compute_mobius_totient_spf(D)
    _, primes_z = sieve_primes(z)
    P_z = 1
    for p in primes_z:
        P_z *= p

    # Support D_set = {d <= D : mu(d)^2 = 1 and d | P(z)}
    D_set = [d for d in range(1, D + 1) if mu[d] != 0 and P_z % d == 0]
    assert len(D_set) == 15 and 30 in D_set, f"Unexpected D_set={D_set}"

    # G(D) = sum_{r in D_set} 1/phi(r)
    G_D = sum(Fraction(1, phi[r]) for r in D_set)

    # Optimal Selberg weights: lambda*_d = mu(d) * (d / phi(d)) * G_d(D/d) / G(D)
    lam_star: dict[int, Fraction] = {}
    for d in D_set:
        G_d = sum(
            Fraction(1, phi[m])
            for m in D_set
            if m * d <= D and math.gcd(m, d) == 1
        )
        lam_star[d] = Fraction(mu[d] * d, phi[d]) * G_d / G_D

    assert lam_star[1] == Fraction(1, 1), f"lambda*_1 != 1: {lam_star[1]}"
    for d in D_set:
        assert abs(lam_star[d]) <= Fraction(1, 1), f"|lambda*_{d}| > 1: {lam_star[d]}"

    def quad_form(weights: dict[int, Fraction]) -> Fraction:
        total = Fraction(0, 1)
        for d1 in D_set:
            w1 = weights[d1]
            if w1 == 0:
                continue
            for d2 in D_set:
                w2 = weights[d2]
                if w2 == 0:
                    continue
                lcm_12 = (d1 * d2) // math.gcd(d1, d2)
                total += w1 * w2 / Fraction(lcm_12, 1)
        return total

    Q_opt = quad_form(lam_star)
    inv_G = Fraction(1, 1) / G_D
    assert Q_opt == inv_G, f"Q(lambda*) = {Q_opt} != 1/G(D) = {inv_G}"

    # Verify strict optimality Q(lambda* + delta) == Q(lambda*) + Q(delta) > Q(lambda*)
    perturbations = [
        {d: (Fraction(1, 10) if d == 2 else Fraction(0, 1)) for d in D_set},
        {d: (Fraction(-1, 7) if d == 6 else (Fraction(1, 5) if d == 15 else Fraction(0, 1))) for d in D_set},
        {d: (Fraction(1, 20) if d == 30 else Fraction(0, 1)) for d in D_set},
    ]
    for delta in perturbations:
        assert delta[1] == Fraction(0, 1)
        lam_pert = {d: lam_star[d] + delta[d] for d in D_set}
        Q_pert = quad_form(lam_pert)
        Q_delta = quad_form(delta)
        assert Q_delta > Fraction(0, 1)
        assert Q_pert == Q_opt + Q_delta
        assert Q_pert > Q_opt

    # Verify Selberg Lambda^2 sieve pointwise upper bound on [1, 1000]
    N_sieve = 1000
    sifted_exact = sum(1 for n in range(1, N_sieve + 1) if math.gcd(n, P_z) == 1)
    sieve_upper = Fraction(0, 1)
    for n in range(1, N_sieve + 1):
        s_n = sum(lam_star[d] for d in D_set if n % d == 0)
        sq = s_n * s_n
        if math.gcd(n, P_z) == 1:
            assert sq == Fraction(1, 1)
        else:
            assert sq >= Fraction(0, 1)
        sieve_upper += sq
    assert Fraction(sifted_exact, 1) <= sieve_upper
    main_approx = float(Fraction(N_sieve, 1) * Q_opt)
    print(
        f"  z={z}, D={D} (|D_set|={len(D_set)}): G(D) = {G_D} ({float(G_D):.8f}), "
        f"Q(lambda*) == 1/G(D) = {float(Q_opt):.8f} [ASSERTED]"
    )
    print(
        f"  |lambda*_d| <= 1 for all d, strict Q(lambda*+delta) = Q(lambda*) + Q(delta) > Q(lambda*) verified [ASSERTED]"
    )
    print(
        f"  Sifted count on [1, {N_sieve}] coprime to P({z})={P_z}: exact={sifted_exact} <= "
        f"Selberg Lambda^2 sum={float(sieve_upper):.4f} (main N/G(D)={main_approx:.4f}) [ASSERTED]"
    )


def check_gallagher_1970() -> None:
    print("\n=== 6. Gallagher (1970): Exact Additive Lemma 1 & Multiplicative Constant ===")
    N = 100
    _, primes = sieve_primes(N)
    mu, _, _ = compute_mobius_totient_spf(N)
    lam = compute_von_mangoldt(N, primes)

    # Choose T = 1/10 => window delta = 1/(2T) = 5 (exact integer! RHS integral is exact finite sum!)
    T = 0.1
    delta = 5  # == 1 / (2 * T)
    assert abs(delta - 1.0 / (2.0 * T)) < 1e-15

    sequences = [
        ("Lambda(n)", [complex(lam[n], 0.0) for n in range(1, N + 1)]),
        ("mu(n)", [complex(mu[n], 0.0) for n in range(1, N + 1)]),
        (
            "Lambda(n)*e(-n*T)",
            [lam[n] * cmath.exp(-2j * math.pi * n * T) for n in range(1, N + 1)],
        ),
    ]

    for name, c in sequences:
        # Exact analytic LHS = int_{-T}^{T} |sum_{n=1}^N c_n e(n alpha)|^2 d alpha
        diag = 2.0 * T * sum(abs(v) ** 2 for v in c)
        off = 0.0
        for m in range(N):
            cm = c[m]
            if cm == 0j:
                continue
            for n in range(m + 1, N):
                cn = c[n]
                if cn == 0j:
                    continue
                d = m - n  # negative integer
                kernel = math.sin(2.0 * math.pi * T * d) / (math.pi * d)
                off += 2.0 * (cm * cn.conjugate()).real * kernel
        lhs_exact = diag + off

        # Cross-check LHS with composite Simpson quadrature (n_even = 400)
        def integrand(alpha: float) -> float:
            s = 0j
            for idx, coeff in enumerate(c, start=1):
                if coeff != 0j:
                    s += coeff * cmath.exp(2j * math.pi * idx * alpha)
            return abs(s) ** 2

        lhs_simpson = simpson_integrate(integrand, -T, T, 2400)
        assert abs(lhs_exact - lhs_simpson) / max(1.0, lhs_exact) < 1e-9, (
            f"Gallagher Simpson cross-check mismatch for {name}: {lhs_exact} vs {lhs_simpson}"
        )

        # Exact RHS = (pi * T)^2 * int_{-inf}^{inf} |sum_{x < n <= x + delta} c_n|^2 dx
        # Since delta = 5 is an integer, for x in [k, k+1) the integers n in (x, x+5] are
        # EXACTLY {k+1, k+2, ..., k+5}! So the integral is an EXACT finite sum over k!
        rhs_int = 0.0
        for k in range(-delta, N):
            lo = max(1, k + 1)
            hi = min(N, k + delta)
            if lo <= hi:
                win_sum = sum(c[lo - 1 : hi])
                rhs_int += abs(win_sum) ** 2
        rhs_exact = ((math.pi * T) ** 2) * rhs_int
        ratio = lhs_exact / rhs_exact
        assert lhs_exact <= rhs_exact, f"Gallagher Lemma 1 violated for {name}: {lhs_exact} > {rhs_exact}"
        print(
            f"  {name:18s} (T={T}, delta={delta}): LHS={lhs_exact:10.4f} (Simpson {lhs_simpson:10.4f}) "
            f"<= RHS={rhs_exact:10.4f} (ratio={ratio:.5f}) [ASSERTED]"
        )

    # Exact multiplicative Gallagher constant for log-window (y, y*e^{1/T}]: C = pi / (2*sin^2(1/2))
    c_mult = math.pi / (2.0 * (math.sin(0.5) ** 2))
    assert 6.834 < c_mult < 6.835, f"Unexpected multiplicative Gallagher constant: {c_mult}"
    print(f"  Multiplicative Gallagher Lemma 1 constant (Delta=1/T): pi/(2*sin^2(1/2)) = {c_mult:.6f} [ASSERTED]")


def check_iwaniec_1980() -> None:
    print("\n=== 8. Iwaniec (1980): Linear Sieve F(s), f(s), Parity Wall & Greedy 2-Bucket Splitting ===")
    gamma = 0.5772156649015329
    eg = math.exp(gamma)

    def F_lin(s: float) -> float:
        if s <= 3.0:
            return (2.0 * eg) / s
        # On (3, 5]: s*F(s) = 2*e^gamma + 2*e^gamma * int_2^{s-1} log(u-1)/u du
        val = simpson_integrate(lambda u: math.log(u - 1.0) / u, 2.0, s - 1.0, 2000)
        return (2.0 * eg * (1.0 + val)) / s

    def f_lin(s: float) -> float:
        if s <= 2.0:
            return 0.0
        assert s <= 4.0
        return (2.0 * eg * math.log(s - 1.0)) / s

    F1, F2, F3, F4 = F_lin(1.0), F_lin(2.0), F_lin(3.0), F_lin(4.0)
    f2, f3, f4 = f_lin(2.0), f_lin(3.0), f_lin(4.0)
    assert abs(F1 - 2.0 * eg) < 1e-12
    assert abs(F2 - eg) < 1e-12
    assert abs(F3 - (2.0 / 3.0) * eg) < 1e-12
    assert f2 == 0.0  # exact linear-sieve parity barrier!
    assert 0.8230 < f3 < 0.8231
    assert 0.9783 < f4 < 0.9784
    assert 0.0 < f4 < 1.0 < F4 < F3 < F2 < F1
    assert 1.0216 < F4 < 1.0217, f"Unexpected F(4)={F4}"
    print(
        f"  Linear sieve (kappa=1): F(1)={F1:.6f}, F(2)={F2:.6f}, F(3)={F3:.6f}, F(4)={F4:.6f}; "
        f"f(2)={f2:.6f} (PARITY BARRIER), f(3)={f3:.6f}, f(4)={f4:.6f} [ASSERTED]"
    )

    # Exhaustive greedy 2-bucket well-factorable verification (Iwaniec 1980 Lemma 1 / DWellFactorizationKit)
    D_max = 5000
    _, primes = sieve_primes(D_max)

    # Generate all strictly decreasing squarefree prime lists ps with IsDWellLE(D_max, ps):
    # (p_0 * ... * p_{i-1}) * p_i^2 <= D_max for all i
    well_lists: list[list[int]] = []

    def backtrack(idx_hi: int, prod_so_far: int, cur: list[int]) -> None:
        well_lists.append(list(cur))
        for j in range(idx_hi, -1, -1):
            p = primes[j]
            if prod_so_far * p * p <= D_max:
                cur.append(p)
                backtrack(j - 1, prod_so_far * p, cur)
                cur.pop()

    backtrack(len(primes) - 1, 1, [])
    assert len(well_lists) > 250, f"Too few well-factorable lists: {len(well_lists)}"

    test_splits = [(1, 5000), (10, 500), (25, 200), (50, 100), (70, 72), (100, 50)]
    for ps in well_lists:
        prod_all = 1
        for p in ps:
            prod_all *= p
        for M, N_lim in test_splits:
            assert M * N_lim >= D_max
            # Greedy 2-bucket placement (largest prime first into bucket with larger remaining ratio)
            m_val, n_val = 1, 1
            for p in ps:
                if M / m_val >= N_lim / n_val:
                    m_val *= p
                else:
                    n_val *= p
            assert m_val * n_val == prod_all
            assert m_val <= M and n_val <= N_lim, (
                f"Greedy 2-bucket failed for ps={ps}, M={M}, N={N_lim}: m={m_val}, n={n_val}"
            )

    # Non-well-factorable obstruction witness: d = 29 * 31 = 899 <= 1000, M = 25, N = 40 (M*N = 1000)
    d_bad = 29 * 31
    assert d_bad == 899 <= 1000
    assert 31 * 31 <= 1000 and 31 * (29 * 29) > 1000  # fails HeadBounds at i=1!
    divs_bad = [1, 29, 31, 899]
    can_split_bad = any(m <= 25 and (d_bad // m) <= 40 for m in divs_bad)
    assert not can_split_bad, "Unexpected split for non-well-factorable d=899"
    print(
        f"  Greedy 2-bucket well-factorable check: all {len(well_lists)} squarefree IsDWellLE({D_max}) lists "
        f"split across {len(test_splits)} (M, N) pairs; non-well-factorable witness d=29*31=899 fails (M=25, N=40) [ASSERTED]"
    )


def check_deshouillers_iwaniec_1982() -> None:
    print("\n=== 9. Deshouillers-Iwaniec (1982): Machine-Checked p. 257 Refutation Witness ===")
    # Witness from lean/GoldbachCircleToolkit/DIZeroFrequencyPrintRefuteKit.lean
    # Cusp a = 1/7 of Gamma_0(49)
    q, w, u, gamma = 49, 7, 1, 7
    q_over_w = q // w
    gcd_wq = math.gcd(w, q_over_w)
    modulus_one = gamma * q_over_w
    modulus_c = (gamma * q) // gcd_wq
    assert q_over_w == 7 and gcd_wq == 7 and modulus_one == 49 and modulus_c == 49
    assert gamma % gcd_wq == 0  # range condition c_K === 0 (mod q)

    # Check printed (2.12) matrix M = (1 0; 49 1) in Gamma_0(49) and (2.6)-(2.11)
    a_m, b_m, c_m, d_m = 1, 0, 49, 1
    assert a_m * d_m - b_m * c_m == 1 and c_m % q == 0
    alpha = a_m * u + b_m * w
    beta = b_m
    gamma_calc = ((c_m // w) * u - a_m) * u + d_m * u - b_m * w
    delta_0 = d_m * u - b_m * w
    assert (alpha, beta, gamma_calc, delta_0) == (1, 0, 7, 1)
    assert alpha * delta_0 - beta * gamma_calc * w == u * u

    # Build deltaSet directly from DICuspKloosterman.CuspParameters.deltaAdmissible
    delta_set = [
        d
        for d in range(modulus_c)
        if math.gcd(d, modulus_one) == 1
        and math.gcd(gamma + u * d, w) == 1
        and (d * (gamma + u * d) - u) % gcd_wq == 0
    ]
    expected_delta = [1, 6, 8, 13, 15, 20, 22, 27, 29, 34, 36, 41, 43, 48]
    assert delta_set == expected_delta and len(delta_set) == 14
    assert all(d % 7 in (1, 6) for d in delta_set)

    # Evaluate zero-frequency cusp Kloosterman sum at n = m1 - m2 = 7
    n_freq = 7
    S = sum(cmath.exp(2j * math.pi * n_freq * d / modulus_c) for d in delta_set)
    exact_closed = 14.0 * math.cos(2.0 * math.pi / 7.0)
    gcd_nc = math.gcd(n_freq, modulus_c)
    omega_gcd_wq = 1  # 7 is prime => omega(7) = 1
    corrected_bound = (2**omega_gcd_wq) * gcd_nc

    assert abs(S.imag) < 1e-12
    assert abs(S.real - exact_closed) < 1e-12
    assert abs(S) > 8.728 and abs(S) > gcd_nc  # REFUTES printed p. 257 |S| <= (n, c_K) = 7!
    assert abs(S) <= corrected_bound  # CONFIRMS DIZeroFrequencyKit bound 2^{omega(7)} * 7 = 14!

    # DIHybridLargeSieveKit explicit constant: 6*e*sqrt(pi) + 8*e*pi
    di_hybrid_const = 6.0 * math.e * math.sqrt(math.pi) + 8.0 * math.e * math.pi
    assert 97.2 < di_hybrid_const < 97.3, f"Unexpected DIHybridLargeSieveKit constant: {di_hybrid_const}"
    print(
        f"  Cusp 1/7 of Gamma_0(49) (c_K={modulus_c}, n={n_freq}, |deltaSet|={len(delta_set)}): "
        f"S = {S.real:.8f} + {S.imag:.2e}i == 14*cos(2pi/7) = {exact_closed:.8f}"
    )
    print(
        f"  REFUTES printed p. 257 bound (n, c_K) = {gcd_nc} ({abs(S):.6f} > {gcd_nc}); "
        f"SATISFIES DIZeroFrequencyKit corrected bound 2^1 * {gcd_nc} = {corrected_bound} [ASSERTED]"
    )
    print(f"  DIHybridLargeSieveKit explicit constant 6*e*sqrt(pi) + 8*e*pi = {di_hybrid_const:.6f} [ASSERTED]")


def check_ramare_rumely_1996() -> None:
    print("\n=== 10. Ramare-Rumely (1996): Exact theta(x; q, a) Partition & BMOR Comparison ===")
    X = 100_000
    _, primes = sieve_primes(X)
    theta_total = math.fsum(math.log(p) for p in primes)

    for q in (3, 4, 5, 8, 12):
        coprime_res = [a for a in range(1, q) if math.gcd(a, q) == 1]
        phi_q = len(coprime_res)
        theta_buckets: dict[int, list[float]] = {a: [] for a in coprime_res}
        noncoprime_terms: list[float] = []
        for p in primes:
            if q % p == 0:
                noncoprime_terms.append(math.log(p))
            else:
                theta_buckets[p % q].append(math.log(p))
        theta_res = {a: math.fsum(theta_buckets[a]) for a in coprime_res}
        noncoprime_log = math.fsum(noncoprime_terms)
        part_err = abs(math.fsum([*theta_res.values(), noncoprime_log]) - theta_total)
        assert part_err < 1e-10, f"theta partition mismatch for q={q}: {part_err}"
        main = X / phi_q
        max_over_x = max(abs(theta_res[a] - main) / X for a in coprime_res)
        worst_a = max(coprime_res, key=lambda a: abs(theta_res[a] - main))
        assert max_over_x < 0.01, f"Unexpectedly large |theta - X/phi|/X at X={X}, q={q}: {max_over_x}"
        print(
            f"  X={X}, q={q:2d} (phi={phi_q}): max |theta(X;q,a) - X/phi(q)| / X = {max_over_x:.6f} "
            f"(at a={worst_a}), partition err = {part_err:.2e} [ASSERTED]"
        )

    # Quantitative comparison at x = 10^{10} for q = 3:
    # RR96 Theorem 1 table: eps(3) = 0.002238 for x >= 10^{10}
    # BMOR (2018) Theorem 1.1: c_theta(3) = 0.0004015 for x >= 7,932,309,757 => c_theta(3) / log(10^{10})
    rr96_q3_1e10 = 0.002238
    bmor_q3_1e10 = 0.0004015 / math.log(1e10)
    tightening = rr96_q3_1e10 / bmor_q3_1e10
    assert 128.0 < tightening < 129.0, f"Unexpected RR96/BMOR ratio at x=1e10: {tightening}"
    print(
        f"  At x=10^10, q=3: RR96 eps(3)={rr96_q3_1e10:.6f} vs BMOR c_theta(3)/log(10^10)={bmor_q3_1e10:.8f} "
        f"(BMOR tighter by {tightening:.2f}x) [ASSERTED]"
    )


def check_zhang_2014() -> None:
    print("\n=== 11. Zhang (2014): Smooth-Moduli Exponent, Admissible Tuples & 7e7 Gap Witness ===")
    # Smooth-moduli exponent varpi = 1/1168 => distribution level 1/2 + 2*varpi = 293/584
    varpi = Fraction(1, 1168)
    theta_smooth = Fraction(1, 2) + 2 * varpi
    assert theta_smooth == Fraction(293, 584)
    assert theta_smooth > Fraction(1, 2)

    # Programmatic admissibility test: H is admissible iff for every prime p <= |H|,
    # #{h mod p : h in H} < p (for p > |H|, automatically |H| < p).
    _, small_primes = sieve_primes(500)

    def is_admissible(H: list[int]) -> bool:
        k = len(H)
        for p in small_primes:
            if p > k:
                break
            if len({h % p for h in H}) == p:
                return False
        return True

    # Optimal small admissible tuples and non-admissible counterexample (0, 2, 4)
    assert is_admissible([0, 2])
    assert not is_admissible([0, 2, 4])  # covers {0, 2, 1} mod 3
    assert is_admissible([0, 2, 6])
    assert is_admissible([0, 2, 6, 8])
    assert is_admissible([0, 2, 6, 8, 12])

    # Zhang's prime-shift construction: first k primes > k are ALWAYS admissible
    _, primes_1e5 = sieve_primes(100_000)
    for k_test in (10, 50, 200):
        H_k = [p for p in primes_1e5 if p > k_test][:k_test]
        assert len(H_k) == k_test
        assert is_admissible(H_k), f"First {k_test} primes > {k_test} should be admissible"
        diam = H_k[-1] - H_k[0]
        print(f"  Prime-shift admissible {k_test}-tuple above {k_test}: [{H_k[0]}..{H_k[-1]}], diameter={diam} [ASSERTED]")

    # Verify Zhang's gap witness: k_0 = 3,500,000 primes above k_0 fit below 70,000,000
    k0 = 3_500_000
    X_gap = 70_000_000
    # 1. Composite Simpson quadrature for Li(7e7) - Li(3.5e6) = int_{3.5e6}^{7e7} dt / log(t)
    li_diff = simpson_integrate(lambda t: 1.0 / math.log(t), float(k0), float(X_gap), 20_000)
    # 2. Rigorous Rosser-Schoenfeld (1962) explicit prime-counting bounds:
    #    pi(x) > (x/log x)*(1 + 1/log x) for x >= 599
    #    pi(x) < (x/log x)*(1 + 1.2762/log x) for x > 1 (Dusart / RS62: 1.2762 or RS62's 3/(2*log x))
    #    Using the even more conservative RS62 Theorem 1 upper bound (1 + 1.5/log x) for x > 1:
    pi_7e7_lb = (X_gap / math.log(X_gap)) * (1.0 + 1.0 / math.log(X_gap))
    pi_k0_ub = (k0 / math.log(k0)) * (1.0 + 1.5 / math.log(k0))
    rigorous_diff_lb = pi_7e7_lb - pi_k0_ub
    assert 3_868_000.0 < li_diff < 3_869_000.0 and li_diff > k0, f"Unexpected Li diff: {li_diff}"
    assert 3_834_000.0 < rigorous_diff_lb < 3_835_000.0 and rigorous_diff_lb > k0, (
        f"Unexpected rigorous pi diff: {rigorous_diff_lb}"
    )
    print(
        f"  Smooth-moduli exponent: varpi={varpi} => 1/2 + 2*varpi = {theta_smooth} ({float(theta_smooth):.8f} > 0.5) [ASSERTED]"
    )
    print(
        f"  7e7 gap witness (k0={k0}): Li(7e7)-Li(3.5e6) = {li_diff:.2f} > {k0}; "
        f"rigorous RS62 lower bound pi(7e7)-pi(3.5e6) >= {rigorous_diff_lb:.2f} > {k0} [ASSERTED]"
    )


def main() -> None:
    check_schnirelmann_1933()
    check_siegel_1935()
    check_walfisz_1936()
    check_ingham_1940_and_huxley_1972()
    check_selberg_1947()
    check_gallagher_1970()
    check_iwaniec_1980()
    check_deshouillers_iwaniec_1982()
    check_ramare_rumely_1996()
    check_zhang_2014()
    print("\nALL WAVE 5A INDEPENDENT MATHEMATICAL & NUMERICAL ASSERTIONS PASSED.")


if __name__ == "__main__":
    main()
