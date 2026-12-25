# Prime interval reciprocal mass

Author: hongwei-2026, with OpenAI Codex assistance (GPT-6 family;
exact runtime model version unavailable). Released under Apache-2.0.

[Module](../../lean/GoldbachCircleToolkit/PrimeBandReciprocalMassKit.lean)
and [examples](../../lean/Examples/PrimeBandReciprocalMassKitDemo.lean).

This independently written formalization packages elementary first-Mertens
upper bounds. It uses Mathlib's von Mangoldt divisor identity, finite sum
reindexing, the quotient/remainder identity and monotonicity of the real
logarithm. No third-party proof source was copied, and no mathematical
novelty is claimed. The quadratic-band argument was first developed in
the author's local normalization work; the public version accepts arbitrary
finite prime subsets and arbitrary nonnegative power ratios.

For a positive integer M, the module proves

    sum_(1 <= d <= M) Lambda(d)/d <= 2 log M.

Consequently any finite prime set S contained in (lo, hi], where lo>1
and hi>=1, satisfies

    sum_(p in S) 1/p <= 2 log(hi)/log(lo).

For hi=t^rho, t>1 and rho>=0, this is at most 2*rho. Arbitrary additional
selectors are retained by choosing S accordingly. Puncturing a quadratic
prime band by all prime divisors of any integer N gives mass at most 4;
a finite family of such bands, with independently varying endpoints and
puncturing integers, therefore has product mass at most 4^card(I).

The finite reciprocal estimate replaces a growing logarithmic envelope
for a product normalizer by a constant for any fixed family. It does not
provide a positive lower bound or nonemptiness, and it does not estimate
signed cancellation, prime-pair correlations or either Goldbach core.
There is no prime number theorem, GRH or RE premise in this module.
