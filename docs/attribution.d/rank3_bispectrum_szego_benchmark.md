# Attribution: `RANK3_BISPECTRUM_AND_SZEGO_PARITY_BENCHMARK`

- **Scope**: Tier-3 diagnostic research note [`docs/research/RANK3_BISPECTRUM_AND_SZEGO_PARITY_BENCHMARK.md`](../research/RANK3_BISPECTRUM_AND_SZEGO_PARITY_BENCHMARK.md) and catalog shard [`docs/catalog.d/rank3_bispectrum_szego_benchmark.json`](../catalog.d/rank3_bispectrum_szego_benchmark.json), contributed under Apache-2.0.
- **Reproducibility**: Every numerical table and residual bound reported in the benchmark note is generated deterministically by `python scripts/parity_wall_forge.py all --json` using only the Python 3.10+ standard library.
- **Scope & Accuracy**: The document records offline benchmark experiments and negative/invariance controls (M2 sign-flip invariance, subcritical horizon blindness, and dyadic rough-integer anti-cheat controls). Ordinary zeta-RH PCC and binary Goldbach remain open.
- **Authoring**: Prepared for `goldbach-proofs-resources/goldbach-grh-circle-toolkit` with AI engineering assistance (Antigravity / Gemini); automated verification is distinct from human mathematical review.
