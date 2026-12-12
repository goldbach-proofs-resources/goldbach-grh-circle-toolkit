# Goldbach log-rank cross-conjecture stage audit

This documentation records an audit of public Lean source from `CGandGameEngineLearner/goldbach-proofs`, snapshot `87ff91dafa706aae07ec0175777692496b7bfd74`. The audit was prepared from the exact source blobs listed in the accompanying catalog shard.

The mathematical comparison uses the public papers by Shachar Lovett (arXiv:1306.1877v2), Benny Sudakov and István Tomon (arXiv:2311.18524), and Zhao Song (arXiv:2608.01812). The repository theorem itself is attributed to the upstream project; this audit does not claim authorship of the underlying mathematics or establish priority.

The report distinguishes a verified Lean rectangle-bound theorem from the separate paper-based derivation to deterministic communication complexity. It also records why GRH/RH, Corrádi–Kátai, parity, No-Three-in-Line, and narrow slice-family statements are not counted as new famous-conjecture results.

Prepared with OpenAI Codex assistance and parallel proof, literature, and repository-history review. Audit prose and structured evidence follow this repository's Apache-2.0 license. No upstream proof code is copied into this documentation contribution.
