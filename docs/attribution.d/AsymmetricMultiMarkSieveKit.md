# AsymmetricMultiMarkSieveKit

Independent pure-`Mathlib` Lean 4.36.0 formalization of a general `0/1/2/3`-mark rational Buchstab--Chen linear-sieve certificate verifier (`auditTierSpec`, verified inside Lean's kernel via `decide`) and pointwise combinatorial reduction (`pointwise_asymmetric_multimark_sieve_bound`) for asymmetric Chen--Goldbach $(1 + a)$ and shifted twin-prime $(1 - a)$ representations across five distribution domains (pure Bombieri--Vinogradov $1/2$, Fouvry--Grupp, Lichtman Proposition 6.6, BFI $4/7$, and Pascadi Theorem 3.10).

本模块以纯 `Mathlib` 形式化通用 `0/1/2/3`-标记有理 Buchstab–Chen 筛权分布域内核校验器（`decide` 审计）与逐点非对称殆素数组合下界归约框架，覆盖五档分布水平（`1 + 1.887`、`1 + 1.884`、`1 + 1.842`、`1 - 1.743`、`1 - 1.725`）。

## Attribution and provenance

- **Author**: keqing (`@muxkin`), released under Apache-2.0 (`LICENSE`).
- **Nature**: Newly written pure-`Mathlib` formalization (`0 sorry`, zero upstream `Conjectures.*` imports, standard axioms `{propext, Classical.choice, Quot.sound}` only). Also archived in the author's standalone formalization release [`muxkin/goldbach-asymmetric-eh-bv188-lean4@b2f867edd0`](https://github.com/muxkin/goldbach-asymmetric-eh-bv188-lean4/tree/b2f867edd0bc4cd917ce96439db4214caba5b284).
- **Literature context**: Combinatorial multi-step sieve decomposition motivated by J. R. Chen (1973), É. Fouvry & F. Grupp (1986), E. Bombieri, J. B. Friedlander & H. Iwaniec (1986), J. Wu (*Acta Arith.* 131, 2008), J. D. Lichtman (`arXiv:2211.09641`), and A. Pascadi (2025).
- **Module & example**: [`AsymmetricMultiMarkSieveKit.lean`](../../lean/GoldbachCircleToolkit/AsymmetricMultiMarkSieveKit.lean) and [`AsymmetricMultiMarkSieveKitDemo.lean`](../../lean/Examples/AsymmetricMultiMarkSieveKitDemo.lean).

## Model, review and validation

- Model: `gemini-4-carbon-high`
- Harness: `antigravity`
- Human review: theorem specifications, `#print axioms` kernel audit, and publication scope reviewed and authorized by `@muxkin`.
