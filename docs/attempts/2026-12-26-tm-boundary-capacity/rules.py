"""Restricted predicates on C(p,q); no expression is executed as Python.

Atoms: integer polynomials compared with <, <=, ==, !=, >= or >, or
polynomial % positive_literal compared with a nonnegative literal.
Use Python precedence, ** for powers, and/or/not, True and False.
"""

from __future__ import annotations

import ast
import operator
from dataclasses import dataclass
from math import isqrt
from typing import Callable


_COMPARISONS = {
    ast.Eq: operator.eq, ast.NotEq: operator.ne, ast.Lt: operator.lt,
    ast.LtE: operator.le, ast.Gt: operator.gt, ast.GtE: operator.ge,
}
_ARITHMETIC = {ast.Add: operator.add, ast.Sub: operator.sub, ast.Mult: operator.mul}


@dataclass(frozen=True)
class Rule:
    degrees: tuple[int, ...]
    moduli: tuple[int, ...]
    _test: Callable[[int, int], bool]

    def holds(self, p: int, q: int) -> bool:
        if any(type(x) is not int or x.bit_length() > 64 for x in (p, q)):
            raise ValueError("p and q must be integers of at most 64 bits in magnitude")
        return self._test(p, q)


def _literal(node):
    if isinstance(node, ast.Constant) and type(node.value) is int and 0 <= node.value < 2**64:
        return node.value
    raise ValueError("expected a nonnegative integer literal of at most 64 bits")


def _poly(node):
    """Build an arithmetic function with upper bounds on q-degree and result bits."""
    if isinstance(node, ast.Name) and node.id in ("p", "q"):
        return (lambda p, q: p if node.id == "p" else q), int(node.id == "q"), 64
    if isinstance(node, ast.Constant):
        n = _literal(node)
        return (lambda p, q: n), 0, max(1, n.bit_length())
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, (ast.UAdd, ast.USub)):
        f, d, bits = _poly(node.operand)
        sign = -1 if isinstance(node.op, ast.USub) else 1
        return (lambda p, q: sign * f(p, q)), d, bits
    if not isinstance(node, ast.BinOp):
        raise ValueError("expected an integer polynomial in p and q")
    f, d, bits = _poly(node.left)
    if isinstance(node.op, ast.Pow):
        n = _literal(node.right)
        if n > 64:
            raise ValueError("power must be at most 64")
        result = lambda p, q: f(p, q) ** n
        degree, size = d * n, max(1, bits * n)
    elif type(node.op) in _ARITHMETIC:
        op = _ARITHMETIC[type(node.op)]
        g, e, other = _poly(node.right)
        result = lambda p, q: op(f(p, q), g(p, q))
        if isinstance(node.op, ast.Mult):
            degree, size = d + e, bits + other
        else:
            degree, size = max(d, e), max(bits, other) + 1
    else:
        raise ValueError("expected +, -, * or ** in a polynomial")
    if size > 8192:
        raise ValueError("polynomial exceeds the 8192-bit intermediate bound")
    return result, degree, size


def parse_rule(text: str) -> Rule:
    """Read a predicate; conservatively include even short-circuited atoms."""
    if not isinstance(text, str) or len(text) > 1024 or not text.isascii() or "#" in text:
        raise ValueError("expected at most 1024 ASCII characters, no comments")
    try:
        root = ast.parse(text.strip(), mode="eval").body
    except (SyntaxError, RecursionError) as exc:
        raise ValueError("invalid rule syntax") from exc
    if sum(1 for _ in ast.walk(root)) > 128:
        raise ValueError("rule exceeds 128 syntax nodes")
    degrees, moduli = [], []

    def predicate(node):
        if isinstance(node, ast.Constant) and type(node.value) is bool:
            return lambda p, q: node.value
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.Not):
            child = predicate(node.operand)
            return lambda p, q: not child(p, q)
        if isinstance(node, ast.BoolOp):
            combine = all if isinstance(node.op, ast.And) else any
            children = [predicate(v) for v in node.values]
            return lambda p, q: combine(child(p, q) for child in children)
        if not isinstance(node, ast.Compare) or len(node.ops) != 1 or type(node.ops[0]) not in _COMPARISONS:
            raise ValueError("expected a single comparison or a boolean connective")
        op = _COMPARISONS[type(node.ops[0])]
        left, right = node.left, node.comparators[0]
        if isinstance(left, ast.BinOp) and isinstance(left.op, ast.Mod):
            f, _, _ = _poly(left.left)
            m, r = _literal(left.right), _literal(right)
            if m == 0:
                raise ValueError("the modulus must be positive")
            moduli.append(m)
            return lambda p, q: op(f(p, q) % m, r)
        f, d, _ = _poly(left)
        g, e, _ = _poly(right)
        degrees.append(max(d, e))
        return lambda p, q: op(f(p, q), g(p, q))

    test = predicate(root)
    return Rule(tuple(degrees), tuple(moduli), test)


def find_violation(rule: Rule, limit: int) -> dict | None:
    """First failed necessary condition on even layers; None is not a proof."""
    if type(limit) is not int or not 4 <= limit <= 2048:
        raise ValueError("layer limit must be an integer in 4..2048")
    primes = {n for n in range(2, limit + 1) if all(n % d for d in range(2, isqrt(n) + 1))}
    for n in range(4, limit + 1, 2):
        if not rule.holds(n - 2, 2):
            return dict(N=n, p=n - 2, q=2, reason="missing_start")
        if rule.holds(1, n - 1):
            return dict(N=n, p=1, q=n - 1, reason="included_unit")
        # Even pairs not reached by the blank run matter for forward closure.
        above = True
        for p in range(n - 2, 1, -1):
            q = n - p
            below = rule.holds(p - 1, q + 1)
            if above and not below and not (p in primes and q in primes):
                return dict(N=n, p=p, q=q, reason="descent_not_closed", next_p=p - 1, next_q=q + 1)
            above = below
    return None
