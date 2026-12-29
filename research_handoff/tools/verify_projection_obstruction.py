"""Check a finite obstruction to extending proper binary decoders after projection.

Standard library only. See the accompanying note for the certificate format.
"""

import argparse
import json
from functools import lru_cache
from pathlib import Path


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def submasks(mask):
    """Include both the given mask and the empty set."""
    part = mask
    while True:
        yield part
        if not part:
            return
        part = (part - 1) & mask


def labeled(rows, domain, sizes):
    for d in submasks(domain):
        if d.bit_count() in sizes:
            for w in sorted({h & d for h in rows}):
                yield d, w


def can_cover(groups, count):
    """Choose at most one subset per group to cover all count requirements."""
    choices = [
        [(i, s) for i, group in enumerate(groups) for s in group if (s >> j) & 1]
        for j in range(count)
    ]

    @lru_cache(maxsize=None)
    def visit(remaining, used):
        if not remaining:
            return True
        # Every solution covers this requirement using an unused group.
        options = min(
            ([p for p in row if not (used >> p[0]) & 1]
             for j, row in enumerate(choices) if (remaining >> j) & 1),
            key=len,
        )
        return any(visit(remaining & ~s, used | (1 << i)) for i, s in options)

    return visit((1 << count) - 1, 0)


def check_point(n, concepts, witness):
    i, b = witness.get("point"), witness.get("side")
    require(type(i) is int and 0 <= i < n, "invalid point")
    require(type(b) is int and b in (0, 1), "invalid side")
    x = 1 << i
    domain = ((1 << n) - 1) ^ x
    image = {h & domain for h in concepts}
    side = {h & domain for h in concepts if h & x == b * x}

    keys = sorted(labeled(image, domain, (0, 1, 2)))
    values = witness.get("values")
    require(isinstance(values, list) and len(values) == len(keys), "wrong table length")
    table = dict(zip(keys, values))
    for (d, w), h in table.items():
        require(type(h) is int and h in image and h & d == w, "improper table entry")

    missed = []
    samples = 0
    for d, w in labeled(image, domain, range(2, n)):
        samples += 1
        fits = [(t, table[t, w & t]) for t in submasks(d)
                if t.bit_count() <= 2 and table[t, w & t] & d == w]
        require(any(t.bit_count() == 2 for t, _ in fits), "unserved projected sample")
        # A matching projected output can lift to b exactly when it lies in side.
        if any(h & d == w for h in side) and all(h not in side for _, h in fits):
            missed.append((d, w))

    groups = []
    for t, label in labeled(side, domain, (0, 1)):
        # This group is the message containing (i,b) and the labeled subset t.
        options = set()
        for h in side:
            if h & t == label:
                options.add(sum(1 << j for j, (d, w) in enumerate(missed)
                                if t & d == t and h & d == w))
        groups.append(sorted(options))
    require(not can_cover(groups, len(missed)), "side does not certify an obstruction")
    return i, samples, len(missed)


def verify(data):
    require(isinstance(data, dict), "expected a JSON object")
    n = data.get("dimension")
    require(type(n) is int and 3 <= n <= 10, "expected 3 to 10 coordinates")
    rows = data.get("concepts")
    require(isinstance(rows, list) and rows and
            all(type(h) is int and 0 <= h < 1 << n for h in rows), "invalid concepts")
    concepts = set(rows)
    domain = (1 << n) - 1
    require(all(len({h & d for h in concepts}) < 8 for d in submasks(domain)
                if d.bit_count() == 3), "shattered triple")
    witnesses = data.get("witnesses")
    require(isinstance(witnesses, list) and len(witnesses) == n and
            all(isinstance(w, dict) for w in witnesses), "expected a table per point")
    results = sorted(check_point(n, concepts, witness) for witness in witnesses)
    require([i for i, _, _ in results] == list(range(n)), "duplicate or missing point")
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    args = parser.parse_args()
    try:
        results = verify(json.loads(args.certificate.read_text(encoding="utf-8")))
    except (ValueError, OSError) as exc:
        parser.error(str(exc))
    print("point  projected_samples_ge_2  forced_samples")
    for i, samples, forced in results:
        print(f"{i:5d}  {samples:22d}  {forced:14d}")
    print(f"PASS: all {len(results)} points obstructed for both proper decoder formats")


if __name__ == "__main__":
    main()
