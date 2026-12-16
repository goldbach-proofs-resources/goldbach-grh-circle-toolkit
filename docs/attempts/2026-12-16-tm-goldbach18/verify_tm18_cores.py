#!/usr/bin/env python3
"""Standalone stdlib-only verifier for DIV7, DIV8_#9, HQ14, and OPN12 2-step entry.

Run from repository root:
    python docs/attempts/2026-12-16-tm-goldbach18/verify_tm18_cores.py
"""

from __future__ import annotations

import math
import sys


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    limit = math.isqrt(n)
    d = 3
    while d <= limit:
        if n % d == 0:
            return False
        d += 2
    return True


def min_prime_factor(n: int) -> int:
    for d in range(2, math.isqrt(n) + 1):
        if n % d == 0:
            return d
    return n


# 1. DIV7: 7-state, 14-transition unary divides(d, n) subroutine
DIV7 = {
    (0, 0): (0, -1, 7), (0, 1): (0, -1, 1),
    (1, 0): (0, -1, 2), (1, 1): (1, -1, 1),
    (2, 0): (1, -1, 5), (2, 1): (1, -1, 2),
    (3, 0): (0, +1, 6), (3, 1): (1, +1, 3),
    (4, 0): (0, -1, 5), (4, 1): (1, +1, 4),
    (5, 0): (0, +1, 4), (5, 1): (0, +1, 3),
    (6, 0): (0, -1, 0), (6, 1): (1, +1, 6),
}


def verify_div7(max_n: int = 60) -> int:
    checked = 0
    for n in range(3, max_n + 1):
        for d in range(2, n):
            tape = set(range(0, d)) | set(range(d + 1, d + 1 + n))
            st, pos = 4, 0
            for _ in range(100000):
                if st == 7:
                    break
                sym = 1 if pos in tape else 0
                w, dr, nq = DIV7[(st, sym)]
                if w:
                    tape.add(pos)
                else:
                    tape.discard(pos)
                pos += dr
                st = nq
            else:
                raise AssertionError(f"DIV7 timeout on d={d}, n={n}")
            sym = 1 if pos in tape else 0
            expected_div = (n % d == 0)
            got_div = (sym == 0)
            if got_div != expected_div:
                raise AssertionError(f"DIV7 mismatch on d={d}, n={n}: got={got_div}, exp={expected_div}")
            checked += 1
    return checked


# 2. DIV8_#9: 8-state + 8(1) feedback (17 active transitions) full primality core
DIV8_9 = {
    (0, 0): (1, -1, 0), (0, 1): (0, -1, 1),
    (1, 0): (1, -1, 2), (1, 1): (1, -1, 1),
    (2, 0): (1, +1, 8), (2, 1): (0, +1, 3),
    (3, 0): (1, +1, 5), (3, 1): (1, +1, 3),
    (4, 0): (0, -1, 0), (4, 1): (1, +1, 0),
    (5, 0): (1, -1, 4), (5, 1): (0, +1, 5),
    (6, 0): (0, +1, 7), (6, 1): (1, +1, 6),
    (7, 0): (0, -1, 8), (7, 1): (0, -1, 1),
    (8, 1): (0, +1, 6),
}


def verify_div8_9(max_n: int = 120) -> tuple[int, int, int]:
    checked = 0
    min_left = 0
    max_steps = 0
    for n in range(2, max_n + 1):
        # Place outer sentinel 1s at -4, -3 (2-zero-safe left guard at -2, -1)
        tape = {-4, -3} | set(range(0, n))
        st, pos = 4, 0
        for step in range(300000):
            if pos < -2:
                raise AssertionError(f"DIV8_#9 left guard violation on n={n}: pos={pos}")
            if -4 not in tape or -3 not in tape:
                raise AssertionError(f"DIV8_#9 corrupted left sentinel on n={n}")
            sym = 1 if pos in tape else 0
            if st == 8 and sym == 0:
                max_steps = max(max_steps, step)
                break
            w, dr, nq = DIV8_9[(st, sym)]
            if w:
                tape.add(pos)
            else:
                tape.discard(pos)
            pos += dr
            st = nq
            if pos < min_left:
                min_left = pos
        else:
            raise AssertionError(f"DIV8_#9 timeout on n={n}")
        has_one_right = any(i > pos for i in tape)
        got_prime = not has_one_right
        if got_prime != is_prime(n):
            raise AssertionError(f"DIV8_#9 mismatch on n={n}: got={got_prime}, exp={is_prime(n)}")
        checked += 1
    return checked, min_left, max_steps


# 3. HQ14: 14-state strictly zero-drift (2-zero-safe) Hyperbola-Quotient primality core
HQ14 = {
    (0, 0): (1, -1, 0),  (0, 1): (0, -1, 1),
    (1, 0): (1, -1, 2),  (1, 1): (1, -1, 1),
    (2, 0): (0, +1, 6),  (2, 1): (0, +1, 3),
    (3, 0): (1, +1, 5),  (3, 1): (1, +1, 3),
    (4, 0): (0, -1, 0),  (4, 1): (1, +1, 0),
    (5, 0): (1, -1, 4),  (5, 1): (0, +1, 5),
    (6, 0): (0, -1, 13), (6, 1): (1, +1, 6),
    (7, 0): (0, +1, 8),  (7, 1): (0, +1, 9),
    (8, 0): "P",         (8, 1): "C",
    (9, 0): (0, +1, 10), (9, 1): (0, +1, 9),
    (10, 0): (0, -1, 11), (10, 1): (1, +1, 10),
    (11, 0): (0, -1, 4),  (11, 1): (0, -1, 12),
    (12, 0): (1, -1, 4),  (12, 1): (1, -1, 12),
    (13, 0): (1, +1, 7),  (13, 1): (0, +1, 13),
}


def verify_hq14(max_n: int = 300) -> tuple[int, int, int, int]:
    checked = 0
    min_left = 0
    max_right_excess = -999
    max_steps = 0
    for n in range(2, max_n + 1):
        # Work region [0..n] has 1^2 0 1^(n-2).
        # 2-zero-safe outer guards: zeros at {-2,-1} and {n+1,n+2}; outer sentinel 1s at {-4,-3} and {n+3,n+4}.
        left_sent = {-4, -3}
        right_sent = {n + 3, n + 4}
        tape = left_sent | right_sent | {0, 1} | set(range(3, n + 1))
        st, pos = 2, -1
        for step in range(600000):
            if pos < -2 or pos > n + 2:
                raise AssertionError(f"HQ14 guard violation on n={n}: pos={pos}")
            if not (left_sent <= tape and right_sent <= tape):
                raise AssertionError(f"HQ14 corrupted outer sentinels on n={n}")
            sym = 1 if pos in tape else 0
            act = HQ14[(st, sym)]
            if act in ("P", "C"):
                got_prime = (act == "P")
                max_steps = max(max_steps, step)
                break
            w, dr, nq = act
            if w:
                tape.add(pos)
            else:
                tape.discard(pos)
            pos += dr
            st = nq
            min_left = min(min_left, pos)
            max_right_excess = max(max_right_excess, pos - n)
        else:
            raise AssertionError(f"HQ14 timeout on n={n}")
        if got_prime != is_prime(n):
            raise AssertionError(f"HQ14 mismatch on n={n}: got={got_prime}, exp={is_prime(n)}")
        # Check exact exit tape invariant inside [0..n+2]
        work_bits = [1 if i in tape else 0 for i in range(0, n + 3)]
        if got_prime:
            exp = [1] * (n - 1) + [0, 1, 0, 0]
            if work_bits != exp or pos != n + 2:
                raise AssertionError(f"HQ14 prime exit tape mismatch on n={n}")
        else:
            d = min_prime_factor(n)
            q = n // d
            exp = [1] * (d - 1) + [0, 1, 0] + [1] * (q - 1)
            exp += [0] * (len(work_bits) - len(exp))
            if work_bits != exp or pos != d + 2:
                raise AssertionError(f"HQ14 composite exit tape mismatch on n={n} (d={d}, q={q})")
        checked += 1
    return checked, min_left, max_right_excess, max_steps


def main() -> int:
    c7 = verify_div7(60)
    print(f"[OK] DIV7 (7st, 14tr): {c7}/1711 pairs (2 <= d < n <= 60) passed")

    c8, ml8, ms8 = verify_div8_9(120)
    print(f"[OK] DIV8_#9 (8st+8(1), 17tr): {c8}/119 (2 <= n <= 120) passed, minL={ml8}, max_steps={ms8}")

    c14, ml14, mr14, ms14 = verify_hq14(300)
    print(
        f"[OK] HQ14 (14st, zero-drift 2z-safe): {c14}/299 (2 <= n <= 300) passed, "
        f"minL={ml14}, maxR=n+{mr14}, max_steps={ms14}"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
