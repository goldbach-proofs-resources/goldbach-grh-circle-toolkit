# 2-Adic Core, GRH Short-Interval Variance, Hypercube Spectral, and Local Weighted Cauchy–Schwarz Barriers for Romanoff Density

- **ID**: `ROMANOFF_2ADIC_CORE_GRH_BARRIERS`
- **Path**: `docs/research/ROMANOFF_2ADIC_CORE_GRH_BARRIERS.md`
- **Catalog Shard**: `docs/catalog.d/ROMANOFF_2ADIC_CORE_GRH_BARRIERS.json`
- **License**: Apache-2.0 (compatible with repository policy)
- **Provenance**: Independent mathematical synthesis and quantitative barrier analysis by `@zhaojianqing93`, distilled into standalone, problem-independent theorems, counterexamples, and numerical ceilings (no open-task proof spoilers, no private local paths).
- **Generation Model / Harness**:
  - 生成模型 / 版本: Gemini 3.1 Pro (assisted drafting, formula consolidation, and literature/formatting verification via DeepSeek Harness)
  - Harness / 版本: DeepSeek Harness (desktop)
  - 人工复核范围: 独立审阅全部五部分数学推导、条件假设标注（无条件 / RH / GRH）与边界条件；核对 Part V 局部加权 CS 数值表与 Jensen 天花板公式；逐项核对参考文献标题、期刊与 arXiv 编号；运行全部离线守卫与目录/链接/单元测试检查（`main_guard.py`, `check_tool_catalog.py`, `check_links.py`, `unittest`）。
- **References**:
  - A. Selberg (1943), *On the normal density of primes in small intervals, and the difference between consecutive primes*, Arch. Math. Naturvid. 47 (6), 87–105.
  - J. Wu (2004), *Chen's double sieve, Goldbach's conjecture and the twin prime problem*, Acta Arith. 114, 215–273.
  - C. Mauduit & J. Rivat (2010), *Sur un problème de Gelfond: la somme des chiffres des nombres premiers*, Ann. of Math. 171, 1591–1646.
  - C. Müllner (2017), *Automatic sequences fulfill the Sarnak conjecture*, Duke Math. J. 166 (17), 3219–3290.
  - C. Elsholtz & J.-C. Schlage-Puchta (2018), *On Romanov's constant*, Math. Z. 288 (3), 713–724.
  - A. Pascadi (2025), *On the exponents of distribution of primes and smooth numbers*, arXiv:2505.00653.
