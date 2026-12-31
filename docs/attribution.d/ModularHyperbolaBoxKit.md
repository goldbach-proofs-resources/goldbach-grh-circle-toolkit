# ModularHyperbolaBoxKit

Original pure-Mathlib formalization contributed by `Quimos-M` under Apache-2.0.
Initial formalization assisted by OpenAI Codex (GPT); audited, consolidated into a standalone kit, cleaned for static guards, and verified with Antigravity (Gemini).

This module consolidates an elementary modular hyperbola counting pipeline over squarefree moduli `q`, using Mathlib's `AddChar.IsPrimitive`, `AddChar.sum_mulShift`, `AddChar.norm_apply`, `AddChar.map_neg_eq_conj`, `AddChar.IsPrimitive.zmod_char_eq_one_iff`, `AddChar.zmod_char_primitive_of_eq_one_only_at_zero`, `ZMod.stdAddChar`, and `ZMod.isPrimitive_stdAddChar`:

- Elementary fourth-moment bound for Kloosterman sums over finite fields (`fourth_moment`, `kloosterman_four_le`).
- Chinese-remainder factorization and squarefree modular Kloosterman bound (`modular_product`, `squarefree_modular`).
- L1 and divisor-weighted discrete Fourier bounds for interval indicator waves (`prefix_nonzero`, `weighted_modes`).
- Unscaled and divisibility-scaled modular hyperbola box counts (`rectangle_count`, `scaled_box_estimate`, `sieve_box`).

Relation to `GoldbachCircleToolkit.KloostermanDispersionKit` on `main`: `KloostermanDispersionKit` proves sharper Kloosterman bounds for `ZMod.stdAddChar`, namely `kloostermanSum_norm_pow_four_le_prime` (`‖S(m,n;p)‖⁴ ≤ 2p³` for `m, n ≠ 0`), `kloostermanSum_norm_pow_four_le_squarefree` (`‖S(m,n;q)‖⁴ ≤ τ(q) q³` for `m, n` coprime to `q`), `kloostermanSum_mul_of_coprime` (twisted multiplicativity), and an interval L1 bound of `q(1 + log q)` via `stdAddChar_Ico_norm_le` and `sum_q_div_two_min_le`. This module differs in scope by proving `kloosterman_four_le` over any finite field, `prefix_nonzero` for any primitive additive character, and `modular_prime` / `squarefree_modular` for arbitrary `r, t : ℕ` carrying `gcd(q, r)`; when `m` and `n` are coprime to `q`, the `3^ω(q) q³` factor here is weaker than `main`'s `2^ω(q) q³ = τ(q) q³`.

All declarations depend solely on standard axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` or external hypotheses.
See the worked examples in [ModularHyperbolaBoxKitDemo.lean](../../lean/Examples/ModularHyperbolaBoxKitDemo.lean).
