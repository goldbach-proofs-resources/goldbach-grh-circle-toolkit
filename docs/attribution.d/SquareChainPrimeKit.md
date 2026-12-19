# SquareChainPrimeKit

Contributed by @hoot22 under [Apache-2.0](../../LICENSE). [Module](../../lean/GoldbachCircleToolkit/SquareChainPrimeKit.lean) · [Examples](../../lean/Examples/SquareChainPrimeKitDemo.lean).

This is a standalone Lean formalization of a classical order argument, not a claim of a new primality test. Written with OpenAI Codex (specific model version not exposed; Codex CLI 0.179.0-alpha.5.1). Pure Mathlib, standard axioms only; no third-party proof code imported or copied.

`primeBySquares` checks an odd `n ≥ 3` from a base and an iteration count. If `d` squarings give minus one modulo `n`, every prime divisor of `n` exceeds `2^(d+1)`. Otherwise a period no larger than that odd divisor has a power-of-two part at most `2^d`, forcing an odd power of minus one to equal one. Consequently `n < (2^(d+1)+1)^2` suffices. The strict inequality matters: `7^2 ≡ −1` modulo 25.

Unlike [PrattCertificateKit](../../lean/GoldbachCircleToolkit/PrattCertificateKit.lean), this API needs no recursive list of certified factors of `n−1`; it is a sufficient criterion with a size restriction, not a replacement for general Pratt certificates. Compare Mathlib’s `NumberTheory.LucasPrimality` and `Nat.pepin_primality` for Fermat numbers. The executable chain reduces modulo `n` after each squaring, so the examples can use kernel reduction without expanding the full power.
