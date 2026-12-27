# CenteredMobiusMomentKit

Contributed by @ll3me under the Apache-2.0 license. The module and its examples
are new formalizations written for this toolkit. OpenAI GPT-6 assisted with
the proofs and tests through Codex 0.177.4. The implementation uses Mathlib
alone and introduces no additional axioms.

## Mathematical scope

The weight for a factorization `n = d m` is `μ(d) (log m − log d)^k`.
The proof of `moment_succ` extracts a von Mangoldt factor on each side
of the factorization. The two shifts of the logarithm have opposite signs,
so only even powers of the shift survive. Keeping the term with index zero
gives `pow_vonMangoldt_le_moment`. At degree four, `moment_four_sub_coprime`
evaluates the difference explicitly and `moment_four_strict_iff` characterizes
strictness by two prime powers, including repeated factors.

## References

* E. Bombieri, [On twin almost primes](https://matwbn.icm.edu.pl/ksiazki/aa/aa28/aa2828.pdf#page=1)
  (1975), equations (1.1)–(1.2), gives the classical uncentered recurrence.
* Y. Ihara, [On M-functions closely related to the distribution of L′/L-values](https://www.kurims.kyoto-u.ac.jp/~prims/pdf/44-3/44-3-29.pdf#page=27)
  (2008), Proposition 3.8.11, treats convolution powers on coprime products
  and prime powers.

These references provide mathematical background. No priority claim is made
for the underlying identities.
