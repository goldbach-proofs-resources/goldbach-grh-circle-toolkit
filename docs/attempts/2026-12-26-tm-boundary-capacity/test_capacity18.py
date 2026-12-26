"""Independent checks for the 18-state row-capacity comparison machine."""

from __future__ import annotations

import unittest
from itertools import product

from capacity18 import TABLE, bounds, encode, row_cap, run
from rules import find_violation, parse_rule


def replay(c, a, n):
    """Build two sparse tracks directly, without calling encode() or run()."""
    ones = set(range(c))
    width = max(1, a.bit_length(), n.bit_length())
    for i in range(width):
        col = c + 3 + 3 * i
        ones.add(col)
        if a & (1 << i):
            ones.add(col + 1)
        if n & (1 << i):
            ones.add(col + 2)

    head, state = c - 1, "A"
    for steps in range(1_000_000):
        action = TABLE[ord(state) - ord("A")][int(head in ones)]
        if action == "---":
            return state, head, steps
        write, direction, state = action
        if write == "1":
            ones.add(head)
        else:
            ones.discard(head)
        head += 1 if direction == "R" else -1
    raise AssertionError(f"reference replay did not halt for {(c, a, n)}")


class CapacityTests(unittest.TestCase):
    def test_format(self):
        self.assertEqual(len(TABLE), 18)
        for row in TABLE:
            self.assertEqual(len(row), 2)
            for cell in row:
                self.assertRegex(cell, r"^(?:---|[01][LR][A-R])$")
        self.assertEqual(encode(1, 0, 0), ("1000100", 0))
        self.assertEqual(encode(2, 5, 2), ("11000" "110" "101" "110", 1))

    def check_case(self, c, a, n):
        gap = n - c * a
        expected = "R" if gap > 0 else "E" if gap < 0 else "P"
        verdict = "EXCLUDED" if gap > 0 else "INCONCLUSIVE"
        state, head, steps = replay(c, a, n)
        self.assertEqual(state, expected)
        result = run(c, a, n)
        self.assertEqual((result.state, result.head, result.steps), (state, head, steps))
        self.assertEqual(result.verdict, verdict)

    def test_small_grid(self):
        for c, a, n in product(range(1, 6), range(16), range(16)):
            with self.subTest(c=c, a=a, n=n):
                self.check_case(c, a, n)

    def test_strict_boundary_and_long_borrows(self):
        for a in (1, (1 << 64) - 1, 1 << 128, (1 << 128) + 1):
            for delta in (-1, 0, 1):
                with self.subTest(a=a, delta=delta):
                    self.check_case(11, a, 11 * a + delta)

    def test_budget_is_not_a_verdict(self):
        for n in (14, 15, 16):
            state, _, steps = replay(3, 5, n)
            short = run(3, 5, n, limit=steps - 1)
            self.assertEqual((short.verdict, short.steps), ("STEP_LIMIT", steps - 1))
            exact = run(3, 5, n, limit=steps)
            self.assertEqual((exact.state, exact.steps), (state, steps))
            self.assertNotEqual(exact.verdict, "STEP_LIMIT")

    def test_capacity_examples(self):
        self.assertEqual(row_cap([2, 3], [4, 9]), (5, 36, 5, 11, 794))
        self.assertEqual(row_cap([2], []), (2, 2, 3, 5, 11))
        n, a = bounds(64, 48)
        self.assertEqual((n, a), (9_223_372_036_854_775_806, 768_895_811_381_275_306))
        self.check_case(11, a, n)
        n, a = bounds(20, 10)
        self.assertEqual((n, a), (524_286, 210_739))
        self.check_case(11, a, n)


class RuleTests(unittest.TestCase):
    def test_degree_period_and_values(self):
        rule = parse_rule("p**2 >= q and (q**2 > 20 or (p-q)**3 % 5 == 0)")
        self.assertEqual((rule.degrees, rule.moduli), ((1, 2), (5,)))
        for p, q in product(range(1, 8), range(2, 8)):
            self.assertEqual(rule.holds(p, q), p * p >= q and (q >= 5 or p % 5 == q % 5))

    def test_first_violation(self):
        self.assertEqual(find_violation(parse_rule("False"), 4)["reason"], "missing_start")
        self.assertEqual(find_violation(parse_rule("True"), 4)["reason"], "included_unit")
        rule = parse_rule("p >= q")
        self.assertIsNone(find_violation(rule, 6))
        # (4,4) is not visited by the blank run, but closure still applies.
        self.assertEqual(find_violation(rule, 8), {
            "N": 8, "p": 4, "q": 4, "reason": "descent_not_closed",
            "next_p": 3, "next_q": 5,
        })

    def test_invalid_terms_even_if_unused(self):
        for term in ("q % 0 == 0", "q % p == 0", "q**p > 1", "abs(p-q) > 1"):
            with self.subTest(term=term), self.assertRaises(ValueError):
                parse_rule("True or " + term)


if __name__ == "__main__":
    unittest.main()
