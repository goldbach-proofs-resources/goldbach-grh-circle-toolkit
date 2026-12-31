"""Resumable fixed-point endpoint verifier for Chebyshev progression discrepancies."""
from argparse import ArgumentParser
from decimal import Decimal, localcontext
from fractions import Fraction
from math import gcd, isqrt
from bisect import bisect_left
from pathlib import Path
import json

SCALE = 10**30
MODULI = [12,20,24,28,36,40,44,48,52,56,60,68,72,76,80,84,88,92,96,100,104]


def primes_in(lo, hi, base):
    flags = bytearray(b'\x01') * (hi - lo + 1)
    for p in base:
        if p * p > hi:
            break
        start = max(p * p, (lo + p - 1) // p * p) - lo
        if start < len(flags):
            flags[start::p] = b'\x00' * (1 + (len(flags) - start - 1) // p)
    return (lo + i for i, bit in enumerate(flags) if bit)


def base_primes(limit):
    return list(primes_in(2, limit, range(2, isqrt(limit) + 1))) if limit >= 2 else []


def rounding_bounds(p):
    with localcontext() as ctx:
        ctx.prec = 40
        u = Decimal(p).ln()
        lo = Fraction(u.next_minus()) * SCALE
        hi = Fraction(u.next_plus()) * SCALE
    return lo.numerator // lo.denominator, -(-hi.numerator // hi.denominator)


def event_block(lo, hi, base, higher):
    yield from primes_in(lo, hi, base)
    i = bisect_left(higher, (lo, 0))
    j = bisect_left(higher, (hi + 1, 0), i)
    yield from higher[i:j]


def check(q, a, x, ledger, phi, threshold, side):
    lo, hi = ledger[a]
    dlo = phi * lo - SCALE * x
    dhi = phi * hi - SCALE * x
    lhs = max(dlo * dlo, dhi * dhi) * threshold.denominator**2
    rhs = threshold.numerator**2 * phi**2 * SCALE**2 * x
    if lhs > rhs:
        raise ArithmeticError(f"q={q}, a={a}, x={x}, side={side}: enclosure does not certify the threshold")


def save(path, state):
    if path is None:
        return
    temp = path.with_suffix(path.suffix + '.tmp')
    temp.write_text(json.dumps(state), encoding='utf-8')
    temp.replace(path)


def verify(args):
    threshold = args.threshold
    moduli = sorted(set(args.q))
    settings = {'limit': args.limit, 'q': moduli, 'threshold': str(threshold), 'scale': SCALE,
                'mode': 'continuous-endpoint-v1'}
    reduced = {q: [a for a in range(q) if gcd(a,q)==1] for q in moduli}
    phis = {q: len(reduced[q]) for q in moduli}
    masks = {q: set(reduced[q]) for q in moduli}
    if args.checkpoint and args.checkpoint.exists():
        state = json.loads(args.checkpoint.read_text(encoding='utf-8'))
        if state['settings'] != settings:
            raise ValueError('checkpoint belongs to a different bound or range')
        ledgers = {q: state['sums'][str(q)] for q in moduli}
        lo, count = state['next'], state['events']
        if not 2 <= lo <= args.limit + 1 and args.limit != 1:
            raise ValueError('checkpoint position is outside the requested window')
    else:
        ledgers = {q: [[0,0] for _ in range(q)] for q in moduli}
        lo, count = 2, 0
        for q in moduli:
            for a in reduced[q]:
                check(q,a,1,ledgers[q],phis[q],threshold,'initial')
    base = base_primes(isqrt(args.limit))
    higher = []
    for p in base:
        x = p*p
        while x <= args.limit:
            higher.append((x,p))
            x *= p
    higher.sort()
    blocks = 0
    while lo <= args.limit:
        hi = min(lo + args.segment - 1, args.limit)
        events = sorted((n,n) if isinstance(n,int) else n for n in event_block(lo,hi,base,higher))
        for n,p in events:
            low,high = rounding_bounds(p)
            for q in moduli:
                a = n % q
                if a not in masks[q]:
                    continue
                ledger = ledgers[q]
                check(q,a,n,ledger,phis[q],threshold,'left limit')
                ledger[a][0] += low
                ledger[a][1] += high
                check(q,a,n,ledger,phis[q],threshold,'right value')
        for q in moduli:
            for a in reduced[q]:
                check(q,a,hi,ledgers[q],phis[q],threshold,'segment endpoint')
        lo, count = hi+1, count+len(events)
        blocks += 1
        save(args.checkpoint, {'settings':settings,'next':lo,'events':count,'sums':ledgers})
        if args.stop_after and blocks >= args.stop_after and lo <= args.limit:
            print(f'certified continuous prefix [1,{lo-1}]; checkpoint next={lo}; prime-power events={count}')
            return
    for q in moduli:
        for a in reduced[q]:
            check(q,a,args.limit,ledgers[q],phis[q],threshold,'final')
    print(f'certified continuous [1,{args.limit}] for {len(moduli)} moduli; prime-power events={count}; threshold={threshold}')


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument('--limit', type=int, required=True)
    p.add_argument('--q', nargs='+', type=int, default=MODULI)
    p.add_argument('--threshold', type=Fraction, default=Fraction('1.745'))
    p.add_argument('--segment', type=int, default=100_000)
    p.add_argument('--checkpoint', type=Path)
    p.add_argument('--stop-after', type=int)
    args = p.parse_args()
    if args.limit < 1 or min(args.q) < 1 or args.segment < 1 or args.threshold < 0:
        p.error('range, moduli and segment must be positive, and threshold nonnegative')
    if args.stop_after is not None and (args.stop_after < 1 or not args.checkpoint):
        p.error('--stop-after requires a positive count and a checkpoint file')
    verify(args)


if __name__ == '__main__':
    main()
