> **镜野诗缇SiTsk.、小王123 · 研究手稿 v1**　[目录](../../../attempts/2026-12-16-triangle-log-saving-v1.md) · [来源与 MIT 许可](../../../attribution.d/2026-12-16-triangle-log-saving-v1.md)　文中结论及证明状态为原稿记录，未经本库认证。

# AI_GUIDE

这份文件给不能看图的 AI 用：魔法阵里画出来的每样东西，都能在这里找到它的数据和原文位置，直接读文本即可。
包的根目录就是本文件所在的文件夹。原项目 goldbach 的全部文件都装在 `goldbach.pack` 里；下文凡是写成 `triangle/...` 的路径，都是相对于原项目根目录 goldbach/ 的路径。
生成时间 2026-12-15 22:58。

## 1. 先读什么

项目里全部 .md 文档原样复制在 `records/` 下，路径与原项目相同，不用解包就能读：

- 研究任务和已证结果：`records/triangle/LEDGER.md`。第 0 节是任务与文献，第 1 节已证，第 2 节已关闭的路线，第 3 节开放陈述，第 4 节数值，第 5 节错误，第 6 节文件位置。
- 逐轮记录：`records/triangle/rs_maier.md`，第 42 轮起，后半按日期登记。
- R′ 反演定理分支：`records/triangle/r_prime.md`。
- 规则：`records/CLAUDE.md`。

## 2. 索引文件

| 文件 | 行 | 内容 |
|---|---|---|
| `ai_nodes.tsv` | 472 | 每个节点一行：id、种类、路线族、时间 t、时间标签、出处文件与行号、坐标 r 与 θ、撞到的墙、上一条记录、标题、数学片段、提到的文件 |
| `ai_files.tsv` | 51830 | 每个文件一行：序号、路径、扩展名、字节数、修改时间、类型、是否服务器结果、提到它的节点 id、坐标 r 与 θ |
| `ai_arrays.tsv` | 1062 | 每个 npz/npy 一行：数组的数学形状，以及 dtype、最小值、最大值、均值 |
| `goldbach_index.tsv` | | 包里每个文件一行：路径、存法、偏移、存储字节、原字节、修改时间、SHA-256 |
| `layout.tsv` | | 魔法阵上每个东西的坐标：节点、文件、墙、路线扇区、卫星、文件夹弧、时间圈 |
| `magic_data.txt` | | 魔法阵的节点、分支、引用、路线族、墙、时间圈、数学圈、程序圈；格式见第 9 节 |
| `files.tsv` | | 文件星尘的全部字段，含 64 个抽样原值和文本开头；格式见第 9 节 |
| `raw.txt` | | 三道原始数据圈的数值 |

读一个节点的原文：在 `ai_nodes.tsv` 找到它的 `source_file` 和 `source_line`，打开 `records/` 下的同名文件，从那一行读起。LEDGER 的条目读到下一个以 `- ` 或编号开头的条目为止；rs_maier.md 和 r_prime.md 的小节读到下一个 `##` 或 `###` 标题为止。

## 3. 取出原文件

任何文件都可以从包里取出。取出时逐个核对 SHA-256，并恢复原来的修改时间；退出码是失败的个数，日志写在输出目录的 `extract_log.txt`：

```
magic.exe --extract triangle/S.npy  [path omitted]        一个文件，或一个文件夹及其下全部
magic.exe --extract-all  [path omitted]                   全部还原，得到原来的 goldbach 文件夹内容
```

在窗口里选中一个文件、节点、原始数据圈或较小的文件夹，按 O 键，会把它取到临时文件夹并打开。

## 4. 节点

共 472 个节点、529 条分支，时间 t 从 0 到 77.97：t = r 表示第 r 轮，t = 74 起按日计，74 是 12-12，75 是 12-13，76 是 12-14，77 是 12-15，小数部分是当天的先后。

| 种类 | 代码 | 数量 |
|---|---|---|
| 文献 | literature | 5 |
| 定理 | theorem | 19 |
| 条件结论 | conditional | 1 |
| 开放 | open | 42 |
| 关闭 | closed | 27 |
| 数值 | numeric | 152 |
| 错误 | mistake | 75 |
| 记录 | record | 100 |
| 用户想法 | user | 51 |

路线族：

| id | 名称 | 节点数 |
|---|---|---|
| lit | 目标与文献 | 6 |
| barrier | 屏障世界 | 20 |
| chain | 条件定理链 | 26 |
| fe | 函数方程与对偶 | 20 |
| rs | RS 模型与针 | 63 |
| other | 其他关闭路线 | 9 |
| steps | 四步计划与子环面 | 117 |
| band | 带与 Farey 峰 | 59 |
| prime | 素数侧与方差 | 15 |
| rigid | 刚性与反演 R′ | 24 |
| tower | 塔与层内符号 | 79 |
| tool | 造工具与用户想法 | 5 |
| misc | 杂项 | 29 |

四面墙，节点文本提到哪面墙就连到哪面：

| 墙 | 名称 | 节点 |
|---|---|---|
| W1 | 平均配对相关 α>1 | 5 9 10 19 22 26 28 36 150 227 228 248 253 259 274 290 292 314 325 346 451 453 454 455 456 458 |
| W2 | 层内符号 C2 即原题 | 150 259 260 451 453 454 455 458 |
| W3 | 系数刚性 R′ | 105 106 150 151 260 261 262 454 455 457 458 |
| W4 | 猜想 D 层锁定 | 73 105 260 261 451 456 |

全部节点，按时间排序；标题截到 80 字，完整字段在 `ai_nodes.tsv`：

| id | 种类 | 族 | t | 出处 | 标题 |
|---|---|---|---|---|---|
| 0 | 文献 | 目标与文献 | 0.00 | triangle/LEDGER.md:16 | RH ⟹ S(N) ≪ N log³N |
| 1 | 文献 | 目标与文献 | 0.00 | triangle/LEDGER.md:17 | Unconditionally S(N) = Ω(N log log N) |
| 2 | 文献 | 目标与文献 | 0.00 | triangle/LEDGER.md:18 | RH + their hypothesis |
| 3 | 文献 | 目标与文献 | 0.00 | triangle/LEDGER.md:20 | S(N) differs from the error term in Fujii's average Goldbach formula by O(N) |
| 4 | 文献 | 目标与文献 | 0.00 | triangle/LEDGER.md:21 | GS Theorem 8 |
| 5 | 定理 | 屏障世界 | 7.49 | triangle/LEDGER.md:28 | 1.1 Barrier theorem |
| 19 | 关闭 | 条件定理链 | 17.49 | triangle/LEDGER.md:172 | Hard-edge layers |
| 20 | 关闭 | 函数方程与对偶 | 18.49 | triangle/LEDGER.md:174 | Functional equation |
| 152 | 错误 | RS 模型与针 | 21.49 | triangle/LEDGER.md:947 | Random level of Montgomery sums |
| 7 | 定理 | 条件定理链 | 23.49 | triangle/LEDGER.md:96 | 1.2 Elementary identities |
| 16 | 关闭 | 屏障世界 | 24.10 | triangle/LEDGER.md:166 | RH-level information alone |
| 17 | 关闭 | 其他关闭路线 | 24.29 | triangle/LEDGER.md:167 | The website's window-moment cut |
| 18 | 关闭 | 屏障世界 | 24.49 | triangle/LEDGER.md:170 | Positivity protecting zeros above √N |
| 156 | 错误 | 屏障世界 | 24.69 | triangle/LEDGER.md:953 | spread_world.py |
| 157 | 错误 | 四步计划与子环面 | 24.88 | triangle/LEDGER.md:954 | Tilted Metropolis chains for the far tail did not mix |
| 23 | 关闭 | 屏障世界 | 25.49 | triangle/LEDGER.md:182 | Converse |
| 22 | 关闭 | 其他关闭路线 | 26.49 | triangle/LEDGER.md:180 | Circle method, bilinear forms, averaged twin primes |
| 153 | 错误 | 杂项 | 28.49 | triangle/LEDGER.md:949 | Round 28: table comparing Gonek with the trivial bound dropped a factor √X. |
| 30 | 开放 | 目标与文献 | 30.25 | triangle/LEDGER.md:250 | 3.1 The task. |
| 31 | 开放 | 带与 Farey 峰 | 30.73 | triangle/LEDGER.md:251 | 3.2 Conjecture D |
| 24 | 关闭 | 素数侧与方差 | 32.24 | triangle/LEDGER.md:186 | Re-weighted real primes |
| 25 | 关闭 | 条件定理链 | 32.73 | triangle/LEDGER.md:189 | Per-window bounds |
| 36 | 关闭 | RS 模型与针 | 33.16 | triangle/LEDGER.md:314 | 3.5 Riemann–Siegel class conjecture |
| 154 | 错误 | 杂项 | 33.49 | triangle/LEDGER.md:950 | Round 33: count: one frequency per window is not enough (corrected in Round 37,  |
| 158 | 错误 | RS 模型与针 | 33.82 | triangle/LEDGER.md:955 | Rounds 33–43: treated the sup over the whole unimodular torus as the target |
| 155 | 错误 | 杂项 | 35.49 | triangle/LEDGER.md:951 | Rounds 35–37: "small /f/ makes a zero fragile" is wrong |
| 229 | 记录 | RS 模型与针 | 42.00 | triangle/rs_maier.md:85 | 3. Correction to Round 42 §5 |
| 227 | 记录 | 条件定理链 | 42.16 | triangle/rs_maier.md:7 | 1. What the weak version needs |
| 159 | 错误 | RS 模型与针 | 42.24 | triangle/LEDGER.md:958 | Round 42: §5 thought a per-piece bound m^{−C} suffices for (T_weak) |
| 228 | 记录 | RS 模型与针 | 42.49 | triangle/rs_maier.md:35 | 2. The Maier idea |
| 160 | 错误 | RS 模型与针 | 42.73 | triangle/LEDGER.md:959 | Hard pieces |
| 230 | 记录 | RS 模型与针 | 42.82 | triangle/rs_maier.md:95 | 4. A different route to (T): the entropy method with a self-bounding gradient |
| 8 | 条件结论 | 条件定理链 | 43.24 | triangle/LEDGER.md:102 | 1.3 Conditional theorem |
| 10 | 定理 | 条件定理链 | 43.73 | triangle/LEDGER.md:121 | 1.4 Transfer inequality T and Theorem AA, almost all N in logarithmic density |
| 231 | 记录 | RS 模型与针 | 44.00 | triangle/rs_maier.md:146 | 5. Round 44: the resonant needle (rs_resonant.py, rs_resonant2.py) |
| 37 | 开放 | 刚性与反演 R′ | 44.49 | triangle/LEDGER.md:328 | 3.6 Conjecture R |
| 232 | 记录 | 函数方程与对偶 | 45.00 | triangle/rs_maier.md:213 | 6. Round 45: the Gram harmonics on their own (rs_gram.py) |
| 233 | 记录 | RS 模型与针 | 46.00 | triangle/rs_maier.md:257 | 7. Round 46: real zeros at 10¹² … 10²⁸ (rs_hiary.py, hiary_zeros/) |
| 234 | 记录 | 塔与层内符号 | 47.00 | triangle/rs_maier.md:292 | 8. Round 47: where the climbed maxima sit, and what this says about R (rs_rtest. |
| 38 | 开放 | 条件定理链 | 47.49 | triangle/LEDGER.md:332 | Round 47: τ0 must be restricted to within O(K) of the window, and closeness must |
| 235 | 记录 | 刚性与反演 R′ | 48.00 | triangle/rs_maier.md:317 | 9. Round 48: three pasted ideas tested (rs_templates.py, rs_walkout.py; rs_rtest |
| 39 | 开放 | 刚性与反演 R′ | 48.49 | triangle/LEDGER.md:336 | Round 48: → R′: templates are collapses to a Hardy-Z-form function at a low heig |
| 14 | 定理 | RS 模型与针 | 49.24 | triangle/LEDGER.md:138 | 1.7 Needle theorem |
| 15 | 定理 | 带与 Farey 峰 | 49.73 | triangle/LEDGER.md:148 | 1.8 Arithmetic side of the band amplification law |
| 236 | 记录 | 四步计划与子环面 | 50.00 | triangle/rs_maier.md:384 | 10. Round 50: step 4, the bridge from sums back to zeros (rs_bridge.py) |
| 40 | 开放 | 四步计划与子环面 | 50.49 | triangle/LEDGER.md:342 | 3.7 Step 4, the bridge to the zeros |
| 237 | 记录 | RS 模型与针 | 51.00 | triangle/rs_maier.md:423 | 11. Round 51: e^{iLρ} grows off the axis; contour at distance 1/L (rs_complexzer |
| 41 | 开放 | RS 模型与针 | 51.24 | triangle/LEDGER.md:349 | Round 51: correction (rs_maier.md §11): abs(e^{iLτ}) grows like e^{L·Im τ}, so t |
| 225 | 错误 | 四步计划与子环面 | 51.73 | triangle/LEDGER.md:1183 | Round 51: to make step 4 a contour integral, the flat W~ of Round 39 (e^{iL Re ρ |
| 238 | 记录 | RS 模型与针 | 52.00 | triangle/rs_maier.md:469 | 12. Round 52: the self-bounding test for the cutoff energy (rs_selfbound3.py) |
| 42 | 开放 | RS 模型与针 | 52.24 | triangle/LEDGER.md:355 | Round 52: the self-bounding ratio of this cutoff energy (complex zeros included, |
| 181 | 错误 | RS 模型与针 | 52.73 | triangle/LEDGER.md:1016 | Rounds 52–68: used α = 1.06 as the standard probe "close to the Gram frequency"  |
| 239 | 记录 | RS 模型与针 | 53.00 | triangle/rs_maier.md:495 | 13. Round 53: where the α² goes, and the within-piece inequality at the needle |
| 43 | 开放 | 条件定理链 | 53.24 | triangle/LEDGER.md:358 | Round 53: the α² is structural, but through conditional_theorem.md §9 a NA_loc l |
| 161 | 错误 | 杂项 | 53.73 | triangle/LEDGER.md:961 | Round 53: 's (log log N)² assumed V_J ≤ C α² m pointwise |
| 44 | 开放 | 四步计划与子环面 | 54.24 | triangle/LEDGER.md:363 | Round 54: step 1. Proved: V_J ≤ C α² m_J for real, c₀-separated zeros with slope |
| 162 | 错误 | 杂项 | 54.73 | triangle/LEDGER.md:962 | Round 54: said "abs(A_n ξ) ≍ abs(ξ) for all but three n" in the local limit theo |
| 45 | 开放 | 四步计划与子环面 | 55.16 | triangle/LEDGER.md:371 | Round 55: the local limit theorem rewritten (three ranges of ξ, uniform in K) |
| 163 | 错误 | 杂项 | 55.49 | triangle/LEDGER.md:964 | Round 55: guessed that phase coherence made abs(W_J)² and V_J correlated |
| 164 | 错误 | 四步计划与子环面 | 55.82 | triangle/LEDGER.md:966 | Adaptive Metropolis steps run past 2π at small tilts |
| 240 | 记录 | 刚性与反演 R′ | 56.00 | triangle/rs_maier.md:544 | 14. Round 56: the needle in the gradient, a template cutoff, and step 2 as an ar |
| 46 | 开放 | RS 模型与针 | 56.24 | triangle/LEDGER.md:376 | Round 56: Γ stable for K = 40 … 399 (1.22–1.44 at α ≤ 2) |
| 165 | 错误 | RS 模型与针 | 56.73 | triangle/LEDGER.md:968 | The zero finder of rs_selfbound3 |
| 241 | 记录 | 四步计划与子环面 | 57.00 | triangle/rs_maier.md:616 | 15. Round 57: how many coefficients the needle needs, the shape of the cutoff, s |
| 47 | 开放 | RS 模型与针 | 57.49 | triangle/LEDGER.md:382 | Round 57: the needle needs nearly all K coefficients (partial needles keep ≤ 25% |
| 242 | 记录 | 四步计划与子环面 | 58.00 | triangle/rs_maier.md:687 | 16. Round 58: why the gradient correlations decay, what unit modulus does, and t |
| 48 | 开放 | 刚性与反演 R′ | 58.24 | triangle/LEDGER.md:387 | Round 58: the decay of the gradient correlations is a derivative effect (the j_n |
| 166 | 错误 | 刚性与反演 R′ | 58.73 | triangle/LEDGER.md:974 | Round 58: wrote that the template cutoff removes the multiplicative modes "when  |
| 243 | 记录 | 四步计划与子环面 | 59.00 | triangle/rs_maier.md:755 | 17. Round 59: the multiplicative subtorus, which contains ζ |
| 49 | 开放 | 刚性与反演 R′ | 59.16 | triangle/LEDGER.md:392 | Round 59: ζ, its windows and the templates lie on the subtorus Λ^⊥ where all mul |
| 167 | 错误 | 四步计划与子环面 | 59.49 | triangle/LEDGER.md:979 | Round 59: guessed that the gradient in the prime coordinates carries an extra fa |
| 168 | 错误 | 杂项 | 59.82 | triangle/LEDGER.md:981 | Round 59: 's report gave per-zero values as "0.811, against 0.833 and 0.959" wit |
| 244 | 记录 | 四步计划与子环面 | 60.00 | triangle/rs_maier.md:873 | 18. Round 60: which multiplicative combinations carry the offset |
| 50 | 数值 | 四步计划与子环面 | 60.16 | triangle/LEDGER.md:400 | Round 60: the offset is carried by the lowest multiplicative relations (abs(j)²  |
| 169 | 错误 | 杂项 | 60.49 | triangle/LEDGER.md:983 | Round 60: guessed that complete multiplicativity raises the real-zero fraction b |
| 178 | 错误 | 四步计划与子环面 | 60.82 | triangle/LEDGER.md:1006 | Rounds 60–67: concluded from the measured head profile (relations below ≈ K/7 ca |
| 245 | 记录 | 四步计划与子环面 | 61.00 | triangle/rs_maier.md:1026 | 19. Round 61: the K = 399 signal, and two defects of the zero finder |
| 51 | 开放 | RS 模型与针 | 61.08 | triangle/LEDGER.md:408 | Round 61: the K = 399 signal replicates with fresh seeds and a fixed zero finder |
| 170 | 错误 | RS 模型与针 | 61.24 | triangle/LEDGER.md:986 | The root test abs(F) < 1e-8 of the zero finders |
| 171 | 错误 | 四步计划与子环面 | 61.41 | triangle/LEDGER.md:990 | numpy's arange(t, t + l, h) fills with the step |
| 172 | 错误 | 四步计划与子环面 | 61.57 | triangle/LEDGER.md:992 | Round 61: 's report gave the K = 399 C-sums and ρ_E without saying they were on  |
| 174 | 错误 | RS 模型与针 | 61.73 | triangle/LEDGER.md:997 | Round 61: said the K = 399 C-sum is not a piece-length resonance because it surv |
| 175 | 错误 | 四步计划与子环面 | 61.90 | triangle/LEDGER.md:1000 | rs_multhead.py reused the name c for a column index after reading the window con |
| 246 | 记录 | 四步计划与子环面 | 62.00 | triangle/rs_maier.md:1108 | 20. Round 62: exact or approximate relations, and the growth with K |
| 52 | 开放 | 素数侧与方差 | 62.24 | triangle/LEDGER.md:412 | Round 62: on T^K the shared energy part grows like K² in variance (ρ_E 1.13 → 1. |
| 173 | 错误 | 杂项 | 62.73 | triangle/LEDGER.md:995 | Round 62: called ρ_E − 1 "∝ K" from one 200-configuration value at K = 599 (1.48 |
| 247 | 记录 | 四步计划与子环面 | 63.00 | triangle/rs_maier.md:1168 | 21. Round 63: conditioning on the head, and where the shared parts live |
| 53 | 开放 | 四步计划与子环面 | 63.24 | triangle/LEDGER.md:417 | Round 63: with the head n ≤ 16 fixed, the tail part of the cross-piece gradient  |
| 62 | 数值 | 杂项 | 63.73 | triangle/LEDGER.md:458 | Round 63: being the spike's edge [Numerics, K = 399]. |
| 248 | 记录 | 四步计划与子环面 | 64.00 | triangle/rs_maier.md:1241 | 22. Round 64: the worst head, and the cut at more α |
| 54 | 开放 | 塔与层内符号 | 64.49 | triangle/LEDGER.md:422 | Round 64: the worst heads found by climbing give E[PE / h] ≈ 1.08 × the random-h |
| 249 | 记录 | 函数方程与对偶 | 65.00 | triangle/rs_maier.md:1283 | 23. Round 65: the single-relation response R₄, measured; a prediction that faile |
| 55 | 开放 | 条件定理链 | 65.16 | triangle/LEDGER.md:425 | Round 65: Lemma 2.0 proved as a reduction (inputs (A) tail self-bounding, (B) co |
| 176 | 错误 | 杂项 | 65.49 | triangle/LEDGER.md:1002 | Round 65: passed seeds like "92.71" (built from the amplification) to int() |
| 177 | 错误 | 杂项 | 65.82 | triangle/LEDGER.md:1004 | Round 65: 's waiting loop stopped on a stale Traceback from the failed first lau |
| 250 | 记录 | 四步计划与子环面 | 66.00 | triangle/rs_maier.md:1337 | 24. Round 66: single relations cannot be measured; the response is mostly the ze |
| 56 | 开放 | 四步计划与子环面 | 66.49 | triangle/LEDGER.md:429 | Round 66: single-relation coefficients at true amplitude are unmeasurable (per-b |
| 251 | 关闭 | 带与 Farey 峰 | 67.00 | triangle/rs_maier.md:1380 | 25. Round 67: the count response from the expected log-modulus |
| 57 | 数值 | 带与 Farey 峰 | 67.25 | triangle/LEDGER.md:433 | Round 67: the count of zeros in the band from the expected log-modulus (non-circ |
| 179 | 错误 | 杂项 | 67.73 | triangle/LEDGER.md:1010 | Round 67: compared the first-order offset with the logarithm of the measured rat |
| 252 | 记录 | 四步计划与子环面 | 68.00 | triangle/rs_maier.md:1435 | 26. Round 68: the kernel does not decay for small numbers; the head computed exa |
| 58 | 关闭 | 四步计划与子环面 | 68.02 | triangle/LEDGER.md:437 | Round 68: Lemma 2.3 as stated (fixed head, tail atoms bounded in the gradient) i |
| 66 | 关闭 | 四步计划与子环面 | 68.06 | triangle/LEDGER.md:481 | Round 68: assumed for PE (slope 0.98 ± 0.29 / 0.81 ± 0.58 at K = 126 / 399), so  |
| 108 | 数值 | 素数侧与方差 | 68.09 | triangle/LEDGER.md:741 | Real primes, N ≤ 10⁷ |
| 109 | 数值 | 素数侧与方差 | 68.13 | triangle/LEDGER.md:742 | Real S(N) |
| 110 | 数值 | RS 模型与针 | 68.17 | triangle/LEDGER.md:744 | Real zeros |
| 111 | 数值 | RS 模型与针 | 68.21 | triangle/LEDGER.md:747 | RS class at t = 10⁴, c = 2 |
| 112 | 数值 | RS 模型与针 | 68.25 | triangle/LEDGER.md:753 | Maier test |
| 113 | 数值 | RS 模型与针 | 68.28 | triangle/LEDGER.md:756 | Self-bounding ratio R̃ = /∇PẼ/²/(α² m PẼ) |
| 114 | 数值 | RS 模型与针 | 68.32 | triangle/LEDGER.md:758 | Resonant needle at t = 10⁶ |
| 115 | 数值 | 函数方程与对偶 | 68.36 | triangle/LEDGER.md:759 | Gram harmonics |
| 116 | 数值 | RS 模型与针 | 68.40 | triangle/LEDGER.md:762 | Real zeros at T = 10¹², …, 10²⁸ |
| 117 | 数值 | RS 模型与针 | 68.43 | triangle/LEDGER.md:765 | Random unimodular model |
| 118 | 数值 | RS 模型与针 | 68.47 | triangle/LEDGER.md:770 | Weighted within-piece mean |
| 119 | 数值 | RS 模型与针 | 68.51 | triangle/LEDGER.md:773 | Γ for K = 40, 69, 126, 199, 399 |
| 120 | 数值 | RS 模型与针 | 68.55 | triangle/LEDGER.md:775 | Needle a_n = n^{iτ0} |
| 121 | 数值 | RS 模型与针 | 68.58 | triangle/LEDGER.md:777 | Partial needles |
| 122 | 数值 | RS 模型与针 | 68.62 | triangle/LEDGER.md:779 | Cross-piece correlation of the gradient field, Σ_{D≥1} C(D)/C(0) |
| 123 | 数值 | 素数侧与方差 | 68.66 | triangle/LEDGER.md:781 | Energy variance ratio ρ_E = Var(PE)/Σ local variances |
| 124 | 数值 | 四步计划与子环面 | 68.70 | triangle/LEDGER.md:783 | Multiplicative subtorus |
| 125 | 数值 | 四步计划与子环面 | 68.73 | triangle/LEDGER.md:790 | Carriers of the subtorus offset |
| 126 | 数值 | RS 模型与针 | 68.77 | triangle/LEDGER.md:797 | K = 399 cross-piece signal |
| 127 | 数值 | 四步计划与子环面 | 68.81 | triangle/LEDGER.md:800 | Coset test K = 399 |
| 128 | 数值 | 四步计划与子环面 | 68.85 | triangle/LEDGER.md:803 | Fixed heads |
| 129 | 数值 | 四步计划与子环面 | 68.89 | triangle/LEDGER.md:807 | Worst head at K = 199 |
| 130 | 数值 | 四步计划与子环面 | 68.92 | triangle/LEDGER.md:810 | Round 68: first-order subtorus offset 0.204, 0.263, 0.307, 0.384, 0.495 at K = 6 |
| 180 | 错误 | RS 模型与针 | 68.96 | triangle/LEDGER.md:1012 | Round 68: guessed that a Gram-dominated configuration locks in "half of the wind |
| 253 | 记录 | 带与 Farey 峰 | 69.00 | triangle/rs_maier.md:1551 | 27. Round 69: configurations with a defect at a small number, and the Bragg wind |
| 59 | 数值 | 四步计划与子环面 | 69.16 | triangle/LEDGER.md:443 | Round 69: configurations with a defect at a small n over a completely multiplica |
| 131 | 数值 | 四步计划与子环面 | 69.49 | triangle/LEDGER.md:816 | Round 69: D − 2 at α = 1: +0.392, +0.510, +0.611, +0.751 (K = 69, 126, 199, 399) |
| 182 | 错误 | 函数方程与对偶 | 69.82 | triangle/LEDGER.md:1019 | Rounds 69–70: read the second Gram harmonic of D − 2 at α = 2 exactly (+0.002 …  |
| 254 | 记录 | 四步计划与子环面 | 70.00 | triangle/rs_maier.md:1663 | 28. Round 70: where the chain needs the energy bound, and whether any coset beat |
| 60 | 开放 | 条件定理链 | 70.25 | triangle/LEDGER.md:449 | Round 70: the chain needs the energy bound only for L − 2θ′ ≥ log 2π − δ (conten |
| 132 | 数值 | 塔与层内符号 | 70.73 | triangle/LEDGER.md:821 | Round 70: coset climb K = 126, fresh draws minus subtorus at α = 1.25 / 1.5: −0. |
| 255 | 记录 | 四步计划与子环面 | 71.00 | triangle/rs_maier.md:1726 | 29. Round 71: structured twists, the coefficient table, and the harmonics |
| 61 | 数值 | 四步计划与子环面 | 71.10 | triangle/LEDGER.md:453 | Round 71: the structured Euler-factor twists (η and the points with factor zeros |
| 133 | 数值 | 四步计划与子环面 | 71.29 | triangle/LEDGER.md:825 | Round 71: ridge fit G ≈ 0.14, c ≈ 13. Twists minus subtorus at K = 126 (kernel k |
| 183 | 错误 | 塔与层内符号 | 71.49 | triangle/LEDGER.md:1022 | Round 71: quoted "+8% at the climbed heads" without its K |
| 184 | 错误 | 四步计划与子环面 | 71.69 | triangle/LEDGER.md:1024 | Round 71: ended by proposing a head-exact, tail-Gaussian two-point computation o |
| 202 | 错误 | 四步计划与子环面 | 71.88 | triangle/LEDGER.md:1088 | Debye–Waller |
| 256 | 定理 | 塔与层内符号 | 72.00 | triangle/rs_maier.md:1846 | 30. Round 72: Lemma 3 with the Bragg band, the count cap, tail defects, and the  |
| 63 | 定理 | 条件定理链 | 72.10 | triangle/LEDGER.md:459 | Round 72: Theorem B, NA outside the Bragg band [2m(θ′ − log 16), 2mθ′ + m/2] (m  |
| 134 | 数值 | 四步计划与子环面 | 72.29 | triangle/LEDGER.md:833 | Round 72: subtorus minus T^K at L − 2θ′ = 1.54 (kernel k): PE +0.197, +0.204, +0 |
| 185 | 错误 | 杂项 | 72.49 | triangle/LEDGER.md:1028 | Round 72: Theorem B first said the dyadic sum above T_m⁺ of T_m⁺/T₀ is ≤ 1 |
| 186 | 错误 | 四步计划与子环面 | 72.69 | triangle/LEDGER.md:1030 | Round 72: recommended moving steps 1–3 to the subtorus without rechecking step 0 |
| 187 | 错误 | 四步计划与子环面 | 72.88 | triangle/LEDGER.md:1035 | Round 72: §30.15 called the coset sup on T^K "probably unbounded" from growing d |
| 257 | 记录 | 四步计划与子环面 | 73.00 | triangle/rs_maier.md:2155 | 31. Round 73: the subtorus route; turning a small prime is a frequency modulatio |
| 258 | 记录 | 四步计划与子环面 | 73.00 | triangle/rs_maier.md:2257 | 32. Round 73 (continued): the decision rules of route_map.md, rules 1 and 2, the |
| 11 | 定理 | 杂项 | 73.01 | triangle/LEDGER.md:129 | Round 73: . Names: Theorem AA = B7 (proved) |
| 12 | 定理 | 条件定理链 | 73.02 | triangle/LEDGER.md:131 | 1.5 Local-to-global lemma |
| 13 | 定理 | 条件定理链 | 73.03 | triangle/LEDGER.md:135 | 1.6 Volume lemma |
| 64 | 数值 | 四步计划与子环面 | 73.04 | triangle/LEDGER.md:471 | Round 73: turning a small prime is, up to the truncation term, a frequency modul |
| 65 | 数值 | 四步计划与子环面 | 73.05 | triangle/LEDGER.md:476 | Round 73, decision rules of route_map.md: back on T^K |
| 67 | 关闭 | 四步计划与子环面 | 73.06 | triangle/LEDGER.md:533 | Round 73, K = 10⁶: T7 per probe fails as written — blocks with n₁ ≤ √K exceed th |
| 68 | 数值 | 四步计划与子环面 | 73.07 | triangle/LEDGER.md:537 | Round 73, K = 10⁴: the j = 3 excess and strict T7's failure hold at K = 10⁴ too  |
| 69 | 开放 | 四步计划与子环面 | 73.08 | triangle/LEDGER.md:541 | Round 73, bookkeeping: T7's strict form is now case (a) of the "no foothold" rul |
| 70 | 开放 | 四步计划与子环面 | 73.09 | triangle/LEDGER.md:545 | Round 73, interaction test at K = 10⁴: two flipped blocks are super-additive (+0 |
| 71 | 开放 | 四步计划与子环面 | 73.10 | triangle/LEDGER.md:549 | Round 73, Lemma 2.0*: [Argument, to be reviewed]: Herbst on the whole torus for  |
| 72 | 数值 | 塔与层内符号 | 73.12 | triangle/LEDGER.md:554 | Round 73, run C: at K = 10⁵ the step-2 term follows S = −κB with κ = 0.43 indepe |
| 73 | 开放 | 四步计划与子环面 | 73.13 | triangle/LEDGER.md:558 | Round 73, local wall of Lemma 2.0*: weighted twists of M raise the coset mean by |
| 74 | 数值 | 四步计划与子环面 | 73.14 | triangle/LEDGER.md:565 | Round 73, S: at K = 10⁷ (§32.33 end): −0.0069 ± 0.0007 (8 configurations, where  |
| 75 | 数值 | 四步计划与子环面 | 73.15 | triangle/LEDGER.md:568 | Round 73, phase versus modulus: with only the phase derivative, as Herbst on T^K |
| 76 | 开放 | 四步计划与子环面 | 73.16 | triangle/LEDGER.md:571 | Round 73, K = 10⁵: the same in phase-only form (intercepts −0.03 … 0.00 ± 0.02 f |
| 77 | 数值 | 杂项 | 73.17 | triangle/LEDGER.md:573 | 0.10 → 0.45 from 10⁴ to 10⁵) and removed by the projection |
| 78 | 定理 | 四步计划与子环面 | 73.18 | triangle/LEDGER.md:574 | Round 73, Lemma 2.4*: [Proved as a reduction]: (A*) follows from the self-boundi |
| 79 | 开放 | 四步计划与子环面 | 73.19 | triangle/LEDGER.md:579 | Round 73, the n₁ scan: on cosets multiplicative up to n₁, step 1's within-piece  |
| 80 | 数值 | 素数侧与方差 | 73.20 | triangle/LEDGER.md:580 | 0.43 + 0.275 ln n₁ |
| 81 | 开放 | 素数侧与方差 | 73.21 | triangle/LEDGER.md:583 | Round 73, tests A and B: one coefficient of M turned by π lowers the window vari |
| 82 | 开放 | 四步计划与子环面 | 73.23 | triangle/LEDGER.md:589 | Round 73, test Z: step 1's excess on M comes from isolated zeros with small /F′/ |
| 83 | 关闭 | 四步计划与子环面 | 73.24 | triangle/LEDGER.md:595 | Round 73, test RT: coset means sit at or below M's and fall from it like 1/n per |
| 84 | 数值 | 四步计划与子环面 | 73.25 | triangle/LEDGER.md:601 | Round 73, rule H at K = 10⁶: the atom-free cross-piece C-sum in phase-only form  |
| 85 | 数值 | 四步计划与子环面 | 73.26 | triangle/LEDGER.md:604 | Round 73, rule 4 triggered: on ζ-like configurations the mean of 1//F′/² over ze |
| 86 | 开放 | 四步计划与子环面 | 73.27 | triangle/LEDGER.md:608 | Round 73, test F: in M's prime coordinates (θ₀, ψ_p) the within-piece ratio at K |
| 87 | 开放 | 四步计划与子环面 | 73.28 | triangle/LEDGER.md:614 | Round 73, step 1's case: (§32.33 end): a four-zero cluster (two real zeros 0.19  |
| 88 | 数值 | 四步计划与子环面 | 73.29 | triangle/LEDGER.md:618 | Round 73, rules FK and FK-M: in M's prime coordinates Lemma 2.0's second term 6  |
| 89 | 数值 | 四步计划与子环面 | 73.30 | triangle/LEDGER.md:625 | Round 73, rule KR step 1: b ∝ m, the zeros per piece, for a converged local law  |
| 90 | 数值 | 四步计划与子环面 | 73.31 | triangle/LEDGER.md:629 | Round 73, rule KR step 2a: up to K = 10⁷, M's density of small θ₀ velocities, wh |
| 91 | 数值 | 四步计划与子环面 | 73.32 | triangle/LEDGER.md:633 | Round 73, rule KR step 2b: measured directly on 400 short stretches, β_M(10⁶) =  |
| 92 | 数值 | 四步计划与子环面 | 73.34 | triangle/LEDGER.md:640 | Round 73, rule M1-P: on M in prime coordinates, configurations aligned with a ne |
| 93 | 开放 | 四步计划与子环面 | 73.35 | triangle/LEDGER.md:644 | Round 73, M1-C addendum and rule M1-L: ζ's weighted misalignment from the needle |
| 94 | 数值 | 四步计划与子环面 | 73.36 | triangle/LEDGER.md:654 | Round 73, rule M1-C: R is not a function of the weighted misalignment s across k |
| 95 | 数值 | 带与 Farey 峰 | 73.37 | triangle/LEDGER.md:659 | Round 73, rule TC: on the 800 KR stretches per K the self-bounding ratio E_λG/E_ |
| 96 | 数值 | 四步计划与子环面 | 73.38 | triangle/LEDGER.md:662 | Round 73, rule M1-S: in the mid-prime misalignment s_mid, partial needles with θ |
| 97 | 数值 | 四步计划与子环面 | 73.39 | triangle/LEDGER.md:666 | Round 73, Debye–Waller check: R of the partial needles falls exponentially in th |
| 98 | 数值 | 带与 Farey 峰 | 73.40 | triangle/LEDGER.md:672 | Round 73, rule M1-T: the DW form holds at 10⁴ (all six cells within 2 SE of the  |
| 99 | 数值 | 四步计划与子环面 | 73.41 | triangle/LEDGER.md:677 | Round 73, rule M1-H: head-only cutoff (head = primes ≤ √K, tilt on the tail) |
| 100 | 数值 | 塔与层内符号 | 73.42 | triangle/LEDGER.md:682 | Round 73, rule M1-V: the climbed high points are off the line (more complex zero |
| 101 | 数值 | 四步计划与子环面 | 73.43 | triangle/LEDGER.md:690 | Round 73, pair-kernel map: the coset mean is not a quadratic form in the turned  |
| 102 | 关闭 | 四步计划与子环面 | 73.45 | triangle/LEDGER.md:693 | Round 73, the whole window at K = 10⁶: O's tail C-sum grows with the stretch at  |
| 103 | 开放 | 塔与层内符号 | 73.46 | triangle/LEDGER.md:696 | Round 73, the user's three points: κ = −S/B fell from 0.80 to 0.41 (3.7σ), which |
| 135 | 数值 | 四步计划与子环面 | 73.47 | triangle/LEDGER.md:849 | Round 73: prime gradient / T^K gradient at subtorus points, single probe (L − 2θ |
| 136 | 数值 | 四步计划与子环面 | 73.48 | triangle/LEDGER.md:854 | Round 73, rules: needle peak (excess PE/n₀ over Λ^⊥, K = 399 → 1500) +0.47 → +0. |
| 137 | 数值 | 四步计划与子环面 | 73.49 | triangle/LEDGER.md:867 | Round 73, Bochner second round: head slopes on the first-order pattern (K = 126  |
| 138 | 数值 | 四步计划与子环面 | 73.50 | triangle/LEDGER.md:872 | Round 73, T7 at K = 1500: PE −0.090, −0.052, −0.019, −0.009, O −0.017, −0.017, − |
| 139 | 数值 | 四步计划与子环面 | 73.51 | triangle/LEDGER.md:876 | Round 73, T7: z² of F_p turned by π: p = 2, 3, 5, 7: −0.021, −0.007, −0.001, −0. |
| 140 | 数值 | 四步计划与子环面 | 73.52 | triangle/LEDGER.md:881 | Round 73, third round: cosets at K = 399 (O, d₀ = 1.54): powers of 2 flipped −0. |
| 141 | 数值 | 四步计划与子环面 | 73.53 | triangle/LEDGER.md:887 | Round 73, step-0 geometry: needle kernel excess at 1.54, K = 399, for c = 0.0625 |
| 142 | 数值 | 素数侧与方差 | 73.55 | triangle/LEDGER.md:904 | Prime side, X = 3·10⁷ |
| 143 | 数值 | 带与 Farey 峰 | 73.56 | triangle/LEDGER.md:909 | Tails of the band intensity |
| 144 | 数值 | 屏障世界 | 73.57 | triangle/LEDGER.md:912 | Screen precision |
| 145 | 数值 | 屏障世界 | 73.58 | triangle/LEDGER.md:915 | Precision requirement |
| 188 | 错误 | 刚性与反演 R′ | 73.59 | triangle/LEDGER.md:1038 | Round 73: route_map.md's first version called the L-templates untested, and I re |
| 189 | 错误 | 刚性与反演 R′ | 73.60 | triangle/LEDGER.md:1042 | Round 73, rule 1: the first template run judged needle-likeness by the kernel at |
| 190 | 错误 | 带与 Farey 峰 | 73.61 | triangle/LEDGER.md:1047 | Round 73: the zero finder misses complex pairs near the edge of the search band  |
| 191 | 错误 | 杂项 | 73.62 | triangle/LEDGER.md:1051 | Round 73: §32.14–32.16 read the K = 1500 δO for p = 5, 7 from 40 configurations  |
| 192 | 错误 | 四步计划与子环面 | 73.63 | triangle/LEDGER.md:1054 | Round 73: after the first 120 K = 1500 configurations of §32.18 I told the user  |
| 193 | 错误 | 四步计划与子环面 | 73.64 | triangle/LEDGER.md:1057 | Round 73: from the K = 399 step-2 term (+0.003/+0.004, 1–1.6σ) I told the user t |
| 194 | 错误 | 四步计划与子环面 | 73.66 | triangle/LEDGER.md:1061 | Round 73: the first fast finder lost a zero at two close real pairs where the Ne |
| 195 | 错误 | 四步计划与子环面 | 73.67 | triangle/LEDGER.md:1064 | Round 73: the old finder's partner search accepts a zero more than 1e-7 from kno |
| 196 | 错误 | 四步计划与子环面 | 73.68 | triangle/LEDGER.md:1068 | Round 73: I wrote that the J₀ route needs an 8-dimensional characteristic functi |
| 197 | 错误 | 四步计划与子环面 | 73.69 | triangle/LEDGER.md:1072 | Round 73: I first explained the coset that overshoot the T^K plateau (powers of  |
| 198 | 错误 | 四步计划与子环面 | 73.70 | triangle/LEDGER.md:1075 | Round 73: route_map.md §6 proposed "the Euler product makes the phase-field spec |
| 199 | 错误 | 四步计划与子环面 | 73.71 | triangle/LEDGER.md:1079 | route_map.md's step-0 cell |
| 200 | 错误 | 四步计划与子环面 | 73.72 | triangle/LEDGER.md:1084 | Round 73, rule 2: the defect-plus-block class put the block at [600, 660] |
| 201 | 错误 | 杂项 | 73.73 | triangle/LEDGER.md:1086 | Round 73, D/O split: with relations ≤ 48 the O slope at K = 399 came out −0.66 ± |
| 203 | 错误 | 四步计划与子环面 | 73.74 | triangle/LEDGER.md:1093 | Round 73, blueprint review: (i) B11 item 3 said "F has a pair of complex zeros ( |
| 204 | 错误 | 四步计划与子环面 | 73.75 | triangle/LEDGER.md:1102 | Round 73, amplified-twist design: I quoted S/R = 0.01 for p = 5 without its erro |
| 205 | 错误 | 杂项 | 73.77 | triangle/LEDGER.md:1107 | Round 73, the H statistic of §32.26: "window maximum minus the mean over the res |
| 206 | 错误 | 带与 Farey 峰 | 73.78 | triangle/LEDGER.md:1111 | Round 73: "a block with d₁ > −5.55 keeps its second harmonic in the conceded ban |
| 207 | 错误 | 带与 Farey 峰 | 73.79 | triangle/LEDGER.md:1116 | Round 73: the C-sum values before §32.32 used zero sets from the old candidate f |
| 208 | 错误 | 四步计划与子环面 | 73.80 | triangle/LEDGER.md:1120 | Round 73, follow-up: the d₁ positions read off argmaxes next to the trough were  |
| 209 | 错误 | 杂项 | 73.81 | triangle/LEDGER.md:1124 | Round 73: C-sums of different functionals are each divided by their own within p |
| 210 | 错误 | 四步计划与子环面 | 73.82 | triangle/LEDGER.md:1126 | Round 73: the block scans' list n₁ = 150 … 4800 had no block with n₁ ≤ √K at K = |
| 211 | 错误 | 四步计划与子环面 | 73.83 | triangle/LEDGER.md:1129 | Round 73: at K = 10⁵ blk:300 is above the subtorus at its j = 2 position (d = 11 |
| 212 | 错误 | 四步计划与子环面 | 73.84 | triangle/LEDGER.md:1133 | Round 73: a growth exponent read off one wide/narrow pair (E ∝ N^0.76 at K = 10⁴ |
| 213 | 错误 | 带与 Farey 峰 | 73.85 | triangle/LEDGER.md:1136 | Round 73: from the interaction curves I wrote that two sets couple "where their  |
| 214 | 错误 | 条件定理链 | 73.86 | triangle/LEDGER.md:1140 | Round 73: I read the C-sum's slope against stretch length as exact atoms through |
| 215 | 错误 | 四步计划与子环面 | 73.88 | triangle/LEDGER.md:1144 | Round 73: I wrote in Lemma 2.0*'s remark (vii) that T7′ carries no load because  |
| 216 | 错误 | 四步计划与子环面 | 73.89 | triangle/LEDGER.md:1148 | Round 73: Lemma 2.0** remark (i) sized the term (R/P)∇P with the untilted E(R/P) |
| 217 | 错误 | 四步计划与子环面 | 73.90 | triangle/LEDGER.md:1152 | Round 73, test F's rule: F1 fitted shapes to r_F of hm:n₁, the sum of the indepe |
| 218 | 错误 | 函数方程与对偶 | 73.91 | triangle/LEDGER.md:1158 | Round 73: when M1-C was set up I said the Chebyshev threshold with (template cou |
| 219 | 错误 | 四步计划与子环面 | 73.92 | triangle/LEDGER.md:1162 | Round 73, rule M1-L: the decision asked for α's interval at both K, and at K = 3 |
| 220 | 错误 | 四步计划与子环面 | 73.93 | triangle/LEDGER.md:1165 | Round 73, M1-S: I read the null cells at θ ≤ 0.55 as "no excess" and the step fr |
| 221 | 错误 | 条件定理链 | 73.94 | triangle/LEDGER.md:1169 | Round 73: I wrote that NA_B is stronger than Goldston–Suriajaya's (29) |
| 222 | 错误 | 四步计划与子环面 | 73.95 | triangle/LEDGER.md:1171 | Round 73, M1-H: I registered decision 2 on heights reached by gradient ascent |
| 223 | 错误 | 四步计划与子环面 | 73.96 | triangle/LEDGER.md:1176 | Round 73, M1-H reading: I said height cannot matter, only volume |
| 224 | 错误 | 塔与层内符号 | 73.97 | triangle/LEDGER.md:1180 | Round 73, M1-V: none of the earlier climbs or needle studies looked at where the |
| 21 | 关闭 | 其他关闭路线 | 74.12 | triangle/LEDGER.md:176 | OpenAI's arithmetic tensor geometry |
| 104 | 关闭 | 四步计划与子环面 | 74.37 | triangle/LEDGER.md:701 | Round 74: rule M1-W paused before any run (m1_prime.md §20: E_δ and its gradient |
| 105 | 开放 | 四步计划与子环面 | 74.61 | triangle/LEDGER.md:710 | Round 74, rule M1-W at K = 399: of rh_only.md as the fallback |
| 106 | 开放 | 四步计划与子环面 | 74.86 | triangle/LEDGER.md:718 | Round 74, rule W3′: . U* on zeta's own windows, 24 disjoint windows at each K0 ∈ |
| 459 | 记录 | 刚性与反演 R′ | 75.04 | triangle/r_prime.md:6 | 0. 记号 |
| 259 | 用户想法 | 四步计划与子环面 | 75.05 | triangle/rs_maier.md:5844 | Rule M1-W paused; the main line returns to the task under RH alone (2026-12-13,  |
| 460 | 用户想法 | 刚性与反演 R′ | 75.11 | triangle/r_prime.md:19 | 1. 接口（用户 12-13，UTC） |
| 260 | 记录 | 四步计划与子环面 | 75.16 | triangle/rs_maier.md:5862 | Rule M1-W resumed for W2–W4 at 399, with a registered overlap measure (2026-12-1 |
| 461 | 定理 | 刚性与反演 R′ | 75.19 | triangle/r_prime.md:35 | 2. (R′-a) 第一步：水平集（引理 A） |
| 462 | 定理 | 刚性与反演 R′ | 75.26 | triangle/r_prime.md:77 | 3. (R′-a) 第二步：泊松桥（引理 B） |
| 261 | 数值 | 四步计划与子环面 | 75.27 | triangle/rs_maier.md:5940 | Rule M1-W at 399: results (local run, analysed 2026-12-12, about 20:10 UTC) |
| 463 | 开放 | 刚性与反演 R′ | 75.34 | triangle/r_prime.md:168 | 4. (R′-b) 的陈述（猜想） |
| 263 | 记录 | 条件定理链 | 75.35 | triangle/rs_maier.md:6433 | D: conditional covariance of the piece excesses (registered 2026-12-13 08:30 UTC |
| 265 | 记录 | 刚性与反演 R′ | 75.36 | triangle/rs_maier.md:6503 | A, stage 1: harmonic matrix in the true model (registered 2026-12-13 08:36 UTC,  |
| 267 | 记录 | RS 模型与针 | 75.36 | triangle/rs_maier.md:6566 | D2: higher cumulants of the piece-excess sum (registered 2026-12-13 08:42 UTC, b |
| 262 | 记录 | 四步计划与子环面 | 75.38 | triangle/rs_maier.md:6021 | Rule W3′ registered (2026-12-12, 20:33 UTC, before any W3′ data) |
| 464 | 记录 | 刚性与反演 R′ | 75.41 | triangle/r_prime.md:187 | 4.1 近乎实和 F² 恒等式（2026-12-13 UTC） |
| 107 | 开放 | 塔与层内符号 | 75.49 | triangle/LEDGER.md:728 | Round 75: , charge-2 test C2 in model class M (discussion on whether the charge- |
| 264 | 数值 | 四步计划与子环面 | 75.49 | triangle/rs_maier.md:6467 | D results (2026-12-13, about 08:45 UTC; dcov.py 33d6b646…) |
| 465 | 记录 | 刚性与反演 R′ | 75.49 | triangle/r_prime.md:246 | 4.2 多片：串、相位和模板位置（2026-12-13 UTC） |
| 268 | 记录 | 塔与层内符号 | 75.55 | triangle/rs_maier.md:6583 | TD: tower detectors on the real primes (registered 2026-12-13 13:14 UTC, before  |
| 269 | 数值 | 塔与层内符号 | 75.56 | triangle/rs_maier.md:6611 | TD results (2026-12-13 13:25 UTC; td_main.txt, td_main.npz, tower_detect.py copi |
| 270 | 记录 | 塔与层内符号 | 75.56 | triangle/rs_maier.md:6644 | LM: mirror correlation of window surpluses, layer by layer (registered 2026-12-1 |
| 466 | 记录 | 刚性与反演 R′ | 75.57 | triangle/r_prime.md:330 | 4.3 第 2′ 步的结构：反演、乘性、刚性（2026-12-13 UTC） |
| 271 | 数值 | RS 模型与针 | 75.57 | triangle/rs_maier.md:6657 | LM results (2026-12-13 13:36 UTC; lm_out.txt and layers_mirror.py copied into th |
| 272 | 记录 | RS 模型与针 | 75.58 | triangle/rs_maier.md:6676 | GU: the self-resonance of the zeros as a prime sum (registered 2026-12-13 13:53  |
| 273 | 数值 | RS 模型与针 | 75.58 | triangle/rs_maier.md:6699 | GU results (2026-12-13 13:58 UTC; gu_out.txt and gram_unify.py copied into the p |
| 266 | 数值 | RS 模型与针 | 75.60 | triangle/rs_maier.md:6522 | A, stage 1 results (2026-12-13; harm_matrix.py 048c5cca2abee07b…) |
| 467 | 记录 | 刚性与反演 R′ | 75.64 | triangle/r_prime.md:373 | 4.4 反演恒等式：(A1)(A2) 的严格版本（2026-12-13 UTC，续） |
| 274 | 记录 | 带与 Farey 峰 | 75.66 | triangle/rs_maier.md:6727 | ZC: zeros on the cylinder (registered 2026-12-13 15:44 UTC, before any run) |
| 275 | 数值 | 带与 Farey 峰 | 75.67 | triangle/rs_maier.md:6772 | ZC results (2026-12-13 16:00 UTC; zc_real.txt, zero_cylinder.py e0d12c9e1dcb14cc |
| 276 | 记录 | 塔与层内符号 | 75.69 | triangle/rs_maier.md:6794 | U* tail, spread families, head climbs: registered analyses (2026-12-13 16:30 UTC |
| 281 | 数值 | 函数方程与对偶 | 75.69 | triangle/rs_maier.md:6887 | FE results, first run (2026-12-13 16:38 UTC; fe_out.txt; the registration stamp  |
| 280 | 记录 | 塔与层内符号 | 75.69 | triangle/rs_maier.md:6850 | FE: does the functional equation constrain towers? (registered 2026-12-13 16:40  |
| 282 | 记录 | 函数方程与对偶 | 75.69 | triangle/rs_maier.md:6901 | FE follow-up: E(T) against T (registered 2026-12-13 16:40 UTC, before the run) |
| 283 | 数值 | 函数方程与对偶 | 75.70 | triangle/rs_maier.md:6912 | FE follow-up results (2026-12-13 16:45 UTC; fe_scaling_1e9.txt) |
| 277 | 记录 | 塔与层内符号 | 75.71 | triangle/rs_maier.md:6801 | Tail windows (rs_ustar3.py; both groups complete) |
| 468 | 记录 | 刚性与反演 R′ | 75.72 | triangle/r_prime.md:506 | 4.5 从排齐到伪装：成对一致性和 Halász（2026-12-13 UTC，续；第 4.4 节末的第 3、4 项） |
| 284 | 记录 | 函数方程与对偶 | 75.72 | triangle/rs_maier.md:6925 | GA: Gram self-resonance against lattice alignment (registered 2026-12-13 17:18 U |
| 285 | 数值 | 函数方程与对偶 | 75.72 | triangle/rs_maier.md:6952 | GA results (2026-12-13 17:19 UTC; ga_out.txt, gram_alias.py 2057bb007e31ad42…) |
| 286 | 记录 | 塔与层内符号 | 75.73 | triangle/rs_maier.md:6969 | GH: can a partial tower satisfy a family of Gram-harmonic special functions? (re |
| 469 | 定理 | 刚性与反演 R′ | 75.79 | triangle/r_prime.md:559 | 4.6 驻相（H4′）、扫描律钉死（K′）的严格版本；s = 1 分支的渐近定理（2026-12-13 UTC，续） |
| 278 | 记录 | 屏障世界 | 75.82 | triangle/rs_maier.md:6812 | Spread families (rs_spread_fam.py; 399 and 800 local, 1500 from the server, all  |
| 470 | 用户想法 | 刚性与反演 R′ | 75.87 | triangle/r_prime.md:626 | 4.7 (b1′)：需要的强度、它在 x_ζ 上就是 U*、近乎实分界的漏洞、熵的路线（2026-12-13 UTC；用户：转去 (b1′)） |
| 279 | 记录 | 塔与层内符号 | 75.93 | triangle/rs_maier.md:6838 | Head-only climbs (rs_headclimb2.py; preview: 800 lacks window 20, both tails sti |
| 471 | 记录 | 刚性与反演 R′ | 75.94 | triangle/r_prime.md:723 | 5. 下一步 |
| 287 | 数值 | 函数方程与对偶 | 76.01 | triangle/rs_maier.md:6995 | GH results (2026-12-14; outputs gh_1000_03.txt, gh_1000_01.txt, gh_4000_03.txt;  |
| 288 | 记录 | 函数方程与对偶 | 76.02 | triangle/rs_maier.md:7022 | DP: are zeta's alias values the dual prime sums of the explicit formula? (regist |
| 289 | 数值 | 函数方程与对偶 | 76.03 | triangle/rs_maier.md:7040 | DP results (2026-12-14; output dp_1000.txt; run as registered) |
| 6 | 定理 | 四步计划与子环面 | 76.04 | triangle/LEDGER.md:81 | Update 2026-12-14: user's three remarks, checked step by step |
| 290 | 记录 | 塔与层内符号 | 76.05 | triangle/rs_maier.md:7053 | RT: where does a tower sit in Montgomery's pair correlation? (registered 2026-12 |
| 291 | 数值 | 带与 Farey 峰 | 76.06 | triangle/rs_maier.md:7079 | RT results (2026-12-14; output rt_out.txt, arrays rt_F_zeta.npz, rt_F_eta0.2.npz |
| 292 | 记录 | 带与 Farey 峰 | 76.07 | triangle/rs_maier.md:7092 | FP: can linear statistics at x0 see the inter-band S-phase? (registered 2026-12- |
| 293 | 数值 | 屏障世界 | 76.09 | triangle/rs_maier.md:7115 | FP results (2026-12-14; output fp_out.txt; run as registered) |
| 294 | 记录 | 塔与层内符号 | 76.10 | triangle/rs_maier.md:7134 | Head-only climbs: final analysis (2026-12-14; hc_800_20_zeta and hc_800_20_rand  |
| 295 | 用户想法 | 其他关闭路线 | 76.11 | triangle/rs_maier.md:7145 | 注册：满格子 W_N 的 Montgomery 函数（2026-12-14，先于运行；脚本 fwn_check.py；用户清单第 (2) 条） |
| 9 | 定理 | 四步计划与子环面 | 76.11 | triangle/LEDGER.md:110 | Update 2026-12-14: step-by-step check, r_prime.md item 44 |
| 296 | 用户想法 | 带与 Farey 峰 | 76.13 | triangle/rs_maier.md:7158 | 注册：lattice-GUE 带的正性门槛与集中（2026-12-14，先于运行；由 fork 2 执行；用户关于障碍定理的补充 (3)） |
| 297 | 数值 | 杂项 | 76.14 | triangle/rs_maier.md:7167 | FW 结果（2026-12-14；输出 fwn_out.txt；fwn_check.py sha 72bff7cd5af17bd4；按注册运行，10.6 s） |
| 298 | 数值 | 屏障世界 | 76.15 | triangle/rs_maier.md:7197 | LG 结果（2026-12-14；fork 2 按注册运行；脚本 lg_check.py，已复制到项目，sha ab95cb9dd5e69c7f；seed 1， |
| 299 | 用户想法 | 塔与层内符号 | 76.17 | triangle/rs_maier.md:7212 | 注册：看不见的倾斜（2026-12-14，先于运行；脚本 hidden_lean.py；用户问"直塔会不会其实有歪但注意不到"） |
| 300 | 数值 | 带与 Farey 峰 | 76.18 | triangle/rs_maier.md:7226 | 看不见的倾斜：结果（2026-12-14；输出 hidden_lean_out.txt、hidden_lean.png；hidden_lean.py sha 2 |
| 26 | 关闭 | 条件定理链 | 76.19 | triangle/LEDGER.md:192 | NA′ through Hardy–Littlewood errors, and "the barrier world has no Farey spectru |
| 301 | 用户想法 | 带与 Farey 峰 | 76.19 | triangle/rs_maier.md:7242 | 注册：小倾斜（2026-12-14，先于运行；脚本 hidden_lean2.py；用户提出 ε ∈ {0.005, 0.01, 0.02, 0.03} 与两条 |
| 302 | 数值 | 带与 Farey 峰 | 76.21 | triangle/rs_maier.md:7257 | 小倾斜：结果（2026-12-14；输出 hidden_lean2_out.txt、hidden_lean2.png；202 s） |
| 303 | 用户想法 | 塔与层内符号 | 76.22 | triangle/rs_maier.md:7281 | 注册：只有中段偏移的塔（2026-12-14，先于运行；脚本 mid_offset.py；用户问"塔自己中间部分会有偏移吗"） |
| 304 | 数值 | 塔与层内符号 | 76.23 | triangle/rs_maier.md:7294 | 只有中段偏移的塔：结果（2026-12-14；输出 mid_offset_out.txt、mid_offset.png；mid_offset.py sha 75 |
| 305 | 用户想法 | 带与 Farey 峰 | 76.25 | triangle/rs_maier.md:7311 | 注册：带勘测 BS，第 0 步，零点到 10⁵（2026-12-14，先于运行；脚本 bs_zeros.py；用户选了"带分得更细、每带存完整剖面、带内统计、零 |
| 306 | 数值 | 带与 Farey 峰 | 76.26 | triangle/rs_maier.md:7324 | BS 第 0 步：结果（2026-12-14；输出 bs_zeros_out.txt、zeros_bs_1e5.npy；bs_zeros.py sha 9efa |
| 27 | 关闭 | 其他关闭路线 | 76.26 | triangle/LEDGER.md:203 | Montgomery's theorem plus positivity at the level of F(α) |
| 307 | 记录 | 带与 Farey 峰 | 76.27 | triangle/rs_maier.md:7336 | 注册：带勘测 BS，第一期（本地，零点到 10⁵；2026-12-14，先于任何真实零点上的运行；定义和算法见 band_survey.md §1–§3） |
| 308 | 数值 | 带与 Farey 峰 | 76.28 | triangle/rs_maier.md:7386 | 注册：BS 限段重做 BSR（2026-12-14，先于运行；脚本 bs_analysis2.py；原因见 BS 第一期结果：N ≤ 10⁶ 段的奇异级数结构污 |
| 309 | 数值 | 带与 Farey 峰 | 76.30 | triangle/rs_maier.md:7404 | BS 第一期：结果（2026-12-14；输出 bs_validate_out.txt、bs_real.npz、bs_g101–104.npz、bs_main. |
| 310 | 数值 | 带与 Farey 峰 | 76.31 | triangle/rs_maier.md:7448 | BSR：结果（2026-12-14；输出 bs_bsr.txt、bs_bsr.npz；bs_analysis2.py sha 10732caefac3ab74； |
| 311 | 记录 | 条件定理链 | 76.32 | triangle/rs_maier.md:7465 | 注册：带勘测第二期 BS2（服务器，零点到 10⁶；2026-12-14，先于任何第二期运行；规格 bs2_spec.md sha 5b36fc94c25c81 |
| 312 | 数值 | 带与 Farey 峰 | 76.34 | triangle/rs_maier.md:7521 | 补充注册：BS2 标度律的无参数版本（2026-12-14；第二期已开跑，还没看到任何第二期结果；bs_law.py sha 9cbbaf7069216a0d， |
| 28 | 关闭 | 其他关闭路线 | 76.34 | triangle/LEDGER.md:208 | Quantum chaos, i.e |
| 313 | 用户想法 | 带与 Farey 峰 | 76.35 | triangle/rs_maier.md:7543 | BS2 律的核查：算术部分与余项（2026-12-14，未注册的分析，用户同意后做；第二期结果还没回来；bs_arithsplit.py sha 49d97e6 |
| 314 | 记录 | 带与 Farey 峰 | 76.36 | triangle/rs_maier.md:7561 | BS2 律的核查（续）：余项压低跟什么走，以及"记账"解释的检验（2026-12-14，未注册；bs_arithsplit2.py sha a96632a11a |
| 315 | 数值 | 带与 Farey 峰 | 76.38 | triangle/rs_maier.md:7589 | BS 第二期：结果（2026-12-14；服务器会话在按小时计费的 4090 机器上运行，结果在 bs2/，sha256 见 bs2/sha_bs2.txt，本 |
| 316 | 用户想法 | 带与 Farey 峰 | 76.39 | triangle/rs_maier.md:7677 | BS2 律的后续：换算核对、有限高度项、论文用的表述（2026-12-14，未注册的分析，回应用户的四点；bs2_lawfit.py，输出 bs2_lawfit |
| 317 | 用户想法 | 带与 Farey 峰 | 76.40 | triangle/rs_maier.md:7703 | 注册：Y‴ 复检 BS2R（2026-12-14，先于运行；运行要用服务器上的带系数，等用户定） |
| 29 | 关闭 | 屏障世界 | 76.41 | triangle/LEDGER.md:217 | The screen |
| 318 | 用户想法 | 带与 Farey 峰 | 76.42 | triangle/rs_maier.md:7719 | BS 探索：原始结构的四项检查（2026-12-14，用户提出，不预设假设；未注册的探索，看到的结构在下一条登记，换独立数据检验） |
| 319 | 记录 | 其他关闭路线 | 76.43 | triangle/rs_maier.md:7752 | 注册：探索中看到的结构，换独立数据检验（2026-12-14，先于运行；探索见上一条） |
| 320 | 数值 | 带与 Farey 峰 | 76.44 | triangle/rs_maier.md:7767 | 探索结构的独立检验：X2 结果（2026-12-14；bs_explore_cluster_X2.py，种子 41，输出 bs_explore_cluster_ |
| 321 | 记录 | 带与 Farey 峰 | 76.46 | triangle/rs_maier.md:7773 | 注册：X1 的补充，素数对结构的位置和强弱（2026-12-14，先于 X1 运行；两种模型并列登记，由数据定） |
| 322 | 数值 | 带与 Farey 峰 | 76.47 | triangle/rs_maier.md:7788 | 探索结构的独立检验：X1 结果（2026-12-14；新零点到 2·10⁶，bs2/t3/zeros_bs2_2e6.npy；bs_explore_X1.py、 |
| 323 | 用户想法 | 带与 Farey 峰 | 76.48 | triangle/rs_maier.md:7826 | X1 结果的更正（2026-12-14，用户的意见，经服务器会话转来；bs_bragg_lines.py，输出 bs_bragg_lines_out.txt） |
| 32 | 开放 | 带与 Farey 峰 | 76.49 | triangle/LEDGER.md:254 | Update 2026-12-14: band survey, band_survey.md |
| 324 | 数值 | 带与 Farey 峰 | 76.50 | triangle/rs_maier.md:7847 | BS2R 核对细则与补充登记（2026-12-14，先于任何 BS2R 结果；核对脚本 bs2r_eval.py、bs2r_datacheck.py，已用服务器 |
| 325 | 用户想法 | 条件定理链 | 76.51 | triangle/rs_maier.md:7874 | 侧聊的四个想法与用户的审阅（2026-12-14，经侧聊会话转来，用户的原意；没有新计算） |
| 326 | 数值 | 带与 Farey 峰 | 76.52 | triangle/rs_maier.md:7909 | BS2R：结果（2026-12-14；服务器会话在按小时计费的 4090 机器上运行，bs2r.py 1126 s、bs2r_save.py 606 s；结果在 |
| 327 | 用户想法 | 带与 Farey 峰 | 76.54 | triangle/rs_maier.md:7956 | 算术一侧的引理：奇异级数在频带里的能量（2026-12-14，用户说"开始写引理"；文件 arith_lemma.md；数值 arith_lemma_check |
| 328 | 定理 | 带与 Farey 峰 | 76.55 | triangle/rs_maier.md:7981 | 注册：带能量标度的独立检验（2026-12-14，先于运行；脚本 arith_lemma_check2.py） |
| 329 | 数值 | 带与 Farey 峰 | 76.56 | triangle/rs_maier.md:7991 | 带能量标度的独立检验：结果（2026-12-14；arith_lemma_check2.py sha 818e5de81ed473e7，输出 arith_lem |
| 33 | 开放 | 带与 Farey 峰 | 76.57 | triangle/LEDGER.md:261 | Update 2026-12-14: band survey stage 2, zeros to 1e6, 79 complete pair bands to  |
| 330 | 用户想法 | 其他关闭路线 | 76.58 | triangle/rs_maier.md:7998 | F(α) 在 α > 1 的峰：图像、可证的比较、推不到逐点的原因（2026-12-14，用户在分叉会话里问"α > 1 时 F(α) 长什么样，能否证明 α  |
| 331 | 用户想法 | 素数侧与方差 | 76.59 | triangle/rs_maier.md:8019 | 算术一侧的引理：文献核对（2026-12-14，用户同意去查 Hall 1982 和黎曼定理下的推广；定理陈述读自 arXiv HTML 版，由取网页的子代理引 |
| 332 | 用户想法 | 塔与层内符号 | 76.60 | triangle/rs_maier.md:8037 | Farey 峰簇两端的探索（2026-12-14，用户在分叉会话里问"塔的起始和结束的区域，在一定精度下有没有别的东西"；笔记 fork_falpha/edge |
| 333 | 记录 | 带与 Farey 峰 | 76.62 | triangle/rs_maier.md:8053 | 注册：Farey 峰簇两端的独立检验（2026-12-14，先于运行；由分叉会话执行，主会话定稿） |
| 334 | 记录 | 带与 Farey 峰 | 76.63 | triangle/rs_maier.md:8078 | 注册修订：E4 的峰脚算法（2026-12-14，先于检验运行；检验数据未看，GUE 201、202 尚在生成） |
| 34 | 开放 | 条件定理链 | 76.64 | triangle/LEDGER.md:308 | 3.3 NA_avg |
| 335 | 数值 | 带与 Farey 峰 | 76.64 | triangle/rs_maier.md:8101 | Farey 峰簇两端的独立检验：结果（2026-12-14；登记见第 8053 行，E4 的修订见第 8078 行；分叉会话执行，只跑一次；主会话从原始零点独立 |
| 336 | 数值 | RS 模型与针 | 76.66 | triangle/rs_maier.md:8129 | 分叉会话结论汇总的核对（2026-12-14；来源 fork_falpha/peak_bound.md、edge_scan.md §6、tail_check*、 |
| 337 | 记录 | 素数侧与方差 | 76.67 | triangle/rs_maier.md:8162 | 素数侧：方差的对角/非对角分解与 k 方向的抵消（2026-12-14，主会话探索，未登记；hgap/prime_variance.py，输出 prime_va |
| 338 | 用户想法 | 其他关闭路线 | 76.68 | triangle/rs_maier.md:8187 | 量子混沌与 H 的补回：文献与对应（2026-12-14；用户："有人指点你，这个方法可能不局限在数论，可能和物理接驳，需要你学习混沌效应"；通过 ar5iv  |
| 339 | 用户想法 | 屏障世界 | 76.70 | triangle/rs_maier.md:8212 | 筛子：真实世界、GUE 世界与障碍世界（2026-12-14；用户："先搭筛子"，"我感觉工具也需要描述数据精度"；代码 screen/worlds.py、sc |
| 340 | 用户想法 | 屏障世界 | 76.71 | triangle/rs_maier.md:8236 | 筛子第三版：三个 N、BN 世界、刀切误差与精度需求表（2026-12-14；用户："这一轮的问题呢，而且工具必须描述数据精度，现有的工具都缺少这个"，"现有的 |
| 35 | 开放 | 条件定理链 | 76.72 | triangle/LEDGER.md:309 | 3.4 Weak NA_loc |
| 341 | 用户想法 | 屏障世界 | 76.72 | triangle/rs_maier.md:8283 | 审阅三条的核对：BN 的显式公式、BN 族的增长、单边精度（2026-12-14；用户转来三条审阅；代码 screen/bn_check.py，输出 scree |
| 342 | 用户想法 | 屏障世界 | 76.73 | triangle/rs_maier.md:8317 | 审阅第二轮的核对：重数、正性与 c(N)、八度条件与 Gonek 阈值（2026-12-14；用户的三条；代码 screen/margin_check.py，输 |
| 343 | 用户想法 | 素数侧与方差 | 76.75 | triangle/rs_maier.md:8346 | Gonek 公式的核对与 α ≥ 2 区域的对应（2026-12-14；用户） |
| 344 | 用户想法 | 带与 Farey 峰 | 76.76 | triangle/rs_maier.md:8356 | 八度精度表：在 x = N/2 处逐个八度比较对齐比例（2026-12-14；用户："继续做"，并给出 Gonek 公式的核对与 α ≥ 2 的对应；代码 sc |
| 345 | 用户想法 | 条件定理链 | 76.77 | triangle/rs_maier.md:8378 | θ 版定理′的检验：S 是 v 的全纯二次型，八度一次和管不住它（2026-12-14；用户的两条：规格需要 θ 版定理′；Vaughan 拆分只会是描述性的； |
| 346 | 用户想法 | 条件定理链 | 76.79 | triangle/rs_maier.md:8410 | 规格改写：按局部能量（NA′/NA_loc）（2026-12-14；用户："规格按局部能量（NA′/NA_loc）重写即可，八度表不必重做，在旧表上注明作废原因 |
| 146 | 数值 | 带与 Farey 峰 | 76.79 | triangle/LEDGER.md:925 | Octave table at x = N/2 |
| 347 | 用户想法 | 屏障世界 | 76.80 | triangle/rs_maier.md:8444 | BN 族定理的数值前置：对格点偏移 c 取第二个傅里叶系数（2026-12-14，登记先于运行；用户："之后转去把 BN 族写成定理，把翻转符号的构造一起纳入" |
| 348 | 用户想法 | 屏障世界 | 76.81 | triangle/rs_maier.md:8465 | BN 族写成定理（2026-12-14；用户："之后转去把 BN 族写成定理，把翻转符号的构造一起纳入"；bn_theorem.md） |
| 349 | 用户想法 | 杂项 | 76.83 | triangle/rs_maier.md:8473 | E1 的核对：平凡界与所需界之比、求和形式与均值定理路线（2026-12-14；用户："关于 E1：请先给出 Σ_a f(a)a^{−1/2+it}E(N−a) |
| 350 | 用户想法 | 屏障世界 | 76.84 | triangle/rs_maier.md:8490 | 反向定理第 1–3 步：均方形式与拆解实验的登记（2026-12-14，登记先于运行；用户："从反向定理开始"，并提出两点：第 3 步直接写成关于真实 μ 的命 |
| 351 | 用户想法 | 刚性与反演 R′ | 76.85 | triangle/rs_maier.md:8565 | 反向定理收尾；剩下两个候选按三条标准的核对（2026-12-14；用户："反向定理按现写法到此收尾，(a)(b) 都不做……下一个候选的选择条件：额外的算术信息 |
| 147 | 数值 | 条件定理链 | 76.87 | triangle/LEDGER.md:932 | Spec rewritten as local energy |
| 352 | 用户想法 | 函数方程与对偶 | 76.87 | triangle/rs_maier.md:8588 | 通道 (a)：Chebyshev–Voronoi 伸缩系统的登记（2026-12-14，登记先于运行；用户："守标准，走 (a)"，"想办法优化计算精度，并且引 |
| 353 | 用户想法 | 塔与层内符号 | 76.88 | triangle/rs_maier.md:8651 | 注册：塔区叠加 TS（2026-12-14，先于运行；脚本 tower_stack.py；用户问"塔的顶部会不会不是尖的""把塔的起始点和终点之间的区域全部单独 |
| 354 | 用户想法 | 塔与层内符号 | 76.89 | triangle/rs_maier.md:8691 | 注册：塔区连接 TC（2026-12-14，先于运行，也先于看 TS 的任何结果；脚本 tower_concat.py；用户澄清"我说的不算叠在一起是连在一起， |
| 355 | 数值 | 塔与层内符号 | 76.91 | triangle/rs_maier.md:8711 | 塔区叠加 TS：结果（2026-12-14；输出 tower_stack_out.txt、tower_stack.npz、tower_stack.png、tow |
| 356 | 数值 | 塔与层内符号 | 76.92 | triangle/rs_maier.md:8733 | 塔区连接 TC：结果（2026-12-14；输出 tower_concat_out.txt、tower_concat.npz、tower_concat.png； |
| 357 | 数值 | 塔与层内符号 | 76.93 | triangle/rs_maier.md:8746 | 补登记：TC′（2026-12-14，在看到 TC 结果之后，属于事后修正；脚本 tower_concat2.py） |
| 226 | 错误 | 屏障世界 | 76.94 | triangle/LEDGER.md:1189 | Screen, 2026-12-14 |
| 358 | 数值 | 塔与层内符号 | 76.95 | triangle/rs_maier.md:8753 | TC′：结果（2026-12-14；输出 tower_concat2_out.txt、tower_concat2.npz、tower_concat.png（重画 |
| 359 | 用户想法 | 塔与层内符号 | 76.96 | triangle/rs_maier.md:8761 | 注册：随机波模型 RW（2026-12-14，先于运行；脚本 tower_wave.py；用户看连接图 tower_concat.png 问"会有说法吗"） |
| 360 | 数值 | 塔与层内符号 | 76.97 | triangle/rs_maier.md:8778 | 随机波模型 RW：结果（2026-12-14；输出 tower_wave_out.txt；tower_wave.py sha d4d807cc6306c1cb； |
| 361 | 用户想法 | RS 模型与针 | 77.00 | triangle/rs_maier.md:8789 | 伸缩恒等式的闭合分析：零点部分与整数部分分开，扭曲非对角项由求和法则定死（2026-12-15；用户给出闭合方案：Jutila 给右边、正性加 GGOS 给伸缩 |
| 362 | 关闭 | 条件定理链 | 77.02 | triangle/rs_maier.md:8809 | 伸缩恒等式路线收尾（2026-12-15；用户："伸缩恒等式路线到此收尾，两个选项都不做"） |
| 363 | 用户想法 | 塔与层内符号 | 77.03 | triangle/rs_maier.md:8816 | 注册：荷 2 片统计量与荷 2 爬坡 C2（2026-12-15；讨论中对方猜想"荷 2 需要的逆定理比荷 0 弱"，引理 (D)；用户批准小测试） |
| 364 | 记录 | 塔与层内符号 | 77.03 | triangle/rs_maier.md:8839 | 补登记：C2-chirp（C2 的 A 部分已出、B 部分未完时登记，2026-12-15） |
| 365 | 记录 | RS 模型与针 | 77.05 | triangle/rs_maier.md:8850 | 补登记：C2 的 V2 步长扫描（2026-12-15，C2 第 12 窗口跑完后） |
| 366 | 数值 | 塔与层内符号 | 77.06 | triangle/rs_maier.md:8856 | C2 结果（2026-12-15；rs_c2climb.py → c2_399_4.npz/.txt、c2_399_12.npz/.txt；rs_c2chirp |
| 367 | 用户想法 | 塔与层内符号 | 77.06 | triangle/rs_maier.md:8879 | 注册：荷 2 同步随 K 的变化 C2K，与 F 近实零点的比例 C2-Fz（2026-12-15；用户同意跑 K0 = 1500；对方指出单换一个 K 分辨力 |
| 368 | 数值 | 四步计划与子环面 | 77.08 | triangle/rs_maier.md:8901 | C2-Fz 结果（2026-12-15；rs_c2fz.py → c2fz_399_4.txt/.npz、c2fz_399_12.txt/.npz、c2fz_1 |
| 369 | 用户想法 | RS 模型与针 | 77.08 | triangle/rs_maier.md:8913 | 注册：Θ 的下穿与 F 的右侧零点 TD（2026-12-15；用户同意跑；推导来自与对方讨论的这一轮） |
| 370 | 数值 | RS 模型与针 | 77.09 | triangle/rs_maier.md:8939 | TD 结果（2026-12-15；rs_thdown.py → thdown_399_4.txt/.npz、thdown_399_12.txt/.npz；每个构 |
| 371 | 用户想法 | 塔与层内符号 | 77.11 | triangle/rs_maier.md:8966 | 注册：带模型 RH 约束的荷 2 爬坡 C2RH（2026-12-15；用户同意，对方赞成） |
| 372 | 用户想法 | 函数方程与对偶 | 77.11 | triangle/rs_maier.md:8998 | 注册：ζ 的右侧比例偏低是结构性的还是涨落 RHO（2026-12-15；用户同意，约束爬坡跑完后接着跑） |
| 148 | 数值 | 塔与层内符号 | 77.12 | triangle/LEDGER.md:940 | Top band concedable |
| 373 | 用户想法 | RS 模型与针 | 77.12 | triangle/rs_maier.md:9022 | 注册：C2RH 的两项加跑 C2CP（2026-12-15；用户同意，接在 RHO 之后跑） |
| 374 | 数值 | 塔与层内符号 | 77.14 | triangle/rs_maier.md:9046 | C2RH 结果（2026-12-15；rs_c2rh.py → c2rh_399_4.txt/.npz、c2rh_399_12.txt/.npz；第 4 窗 1 |
| 375 | 数值 | 杂项 | 77.14 | triangle/rs_maier.md:9081 | RHO 结果（2026-12-15；rs_rho.py → rho_399.txt/.npz，290 s；判读用 rho_analysis.py） |
| 376 | 用户想法 | 带与 Farey 峰 | 77.16 | triangle/rs_maier.md:9106 | 注册：逐驼峰检验 PH（2026-12-15；对方提出的机制检验；小程序，用户说小程序直接跑） |
| 377 | 数值 | 带与 Farey 峰 | 77.17 | triangle/rs_maier.md:9121 | PH 结果（2026-12-15；rs_c2ph.py → c2ph_399_4.txt/.npz、c2ph_399_12.txt/.npz；各 3 s） |
| 378 | 记录 | 塔与层内符号 | 77.17 | triangle/rs_maier.md:9136 | 注册：投影梯度的约束爬坡 PROJ（2026-12-15；设计含对方的六处修改；排在 C2CP 之后自动跑） |
| 379 | 数值 | 带与 Farey 峰 | 77.19 | triangle/rs_maier.md:9160 | C2CP 结果（2026-12-15；rs_c2cp.py → c2cp_399_4.txt/.npz、c2cp_399_12.txt/.npz；299 s、3 |
| 380 | 记录 | RS 模型与针 | 77.19 | triangle/rs_maier.md:9185 | 注册：右侧零点的深度、Θ mod π 直方图、Kac–Rice、Littlewood 恒等式 DEP（2026-12-15；小程序，直接跑） |
| 381 | 数值 | RS 模型与针 | 77.20 | triangle/rs_maier.md:9210 | DEP 结果（2026-12-15；rs_depth.py → depth_399.txt/.npz，154 s，单线程） |
| 382 | 记录 | RS 模型与针 | 77.22 | triangle/rs_maier.md:9241 | 注册：回退跨线检验 ST（2026-12-15；H_phase 的逐零点检验，对方加了两项；小程序，直接跑） |
| 383 | 数值 | RS 模型与针 | 77.22 | triangle/rs_maier.md:9265 | ST 结果（2026-12-15；rs_straddle.py → straddle_399.txt/.npz，115 s，单线程） |
| 384 | 数值 | 塔与层内符号 | 77.23 | triangle/rs_maier.md:9289 | PROJ 结果（2026-12-15；rs_c2proj.py → c2proj_399_{4,12}.txt/.npz；第 4 窗 1414 s，第 12 窗 |
| 385 | 用户想法 | RS 模型与针 | 77.25 | triangle/rs_maier.md:9305 | 登记：三零点间距检验 GUE（2026-12-15；对方的 H_GUE；用户睡前说可以先自己看，所以只做小检验） |
| 386 | 记录 | RS 模型与针 | 77.25 | triangle/rs_maier.md:9329 | 登记：内函数表示的核对 BL（2026-12-15；对方第一节的分解和局部化检验） |
| 387 | 记录 | 塔与层内符号 | 77.27 | triangle/rs_maier.md:9353 | 登记：PROJ2，钉在起点深度的下限（2026-12-15；我提出，对方同意，并建议 η 取 0.5 和 0.2） |
| 388 | 数值 | 塔与层内符号 | 77.28 | triangle/rs_maier.md:9372 | PROJ2 结果（2026-12-15；rs_c2proj2.py → c2proj2_399_{4,12}_e{50,20}.txt/.npz；每次 175– |
| 389 | 数值 | RS 模型与针 | 77.28 | triangle/rs_maier.md:9400 | GUE 结果（2026-12-15；rs_gue.py → gue_399.txt/.npz，876 s，单线程；判读脚本 gue_analysis.py 在  |
| 390 | 数值 | 函数方程与对偶 | 77.30 | triangle/rs_maier.md:9427 | BL 结果（2026-12-15；rs_blaschke.py → blaschke_399.txt/.npz，22 s，单线程） |
| 391 | 记录 | 函数方程与对偶 | 77.31 | triangle/rs_maier.md:9444 | 登记：BL-4（2026-12-15；BL-2、BL-3 的基线不过，修正后重做） |
| 392 | 记录 | 塔与层内符号 | 77.31 | triangle/rs_maier.md:9461 | 登记：BIND，PROJ2 终点卡住的是哪些驼峰（2026-12-15；读现有终点，小诊断） |
| 393 | 数值 | 函数方程与对偶 | 77.33 | triangle/rs_maier.md:9466 | BL-4 结果（2026-12-15；rs_blaschke2.py → blaschke2_399.txt/.npz，30 s，单线程） |
| 394 | 数值 | 塔与层内符号 | 77.33 | triangle/rs_maier.md:9496 | BIND 结果（2026-12-15；rs_bind.py → bind_399.txt；单线程，每窗约 1 分钟） |
| 395 | 记录 | RS 模型与针 | 77.34 | triangle/rs_maier.md:9504 | 注册：顶端相干的跨窗检验 HT、右侧零点对关联 PC、D_dual 的终点版本 DD（2026-12-15；对方提出，用现有窗口；小程序，直接跑） |
| 396 | 数值 | 带与 Farey 峰 | 77.36 | triangle/rs_maier.md:9546 | DD 结果（2026-12-15；rs_ddual.py → ddual_399_4.txt/.npz、ddual_399_12.txt/.npz；83 s、1 |
| 397 | 数值 | 带与 Farey 峰 | 77.36 | triangle/rs_maier.md:9584 | 补登记：右侧零点对关联的峰位 PC-2（2026-12-15；看到 PC 的粗格结果之后、细格计算之前写下） |
| 149 | 数值 | 塔与层内符号 | 77.37 | triangle/LEDGER.md:941 | Layer-sign hypothesis |
| 398 | 数值 | RS 模型与针 | 77.38 | triangle/rs_maier.md:9595 | HT、PC 结果（2026-12-15；rs_htop.py → htop_399_a/b.txt/.npz，两个进程各约 10 分钟；判读用 htop_ana |
| 399 | 记录 | 塔与层内符号 | 77.39 | triangle/rs_maier.md:9631 | 注册：预算形式 (D_cap) 的检验 CAP，对准与有序的分离 PC-3（2026-12-15；对方提出，双方同意；小程序） |
| 400 | 数值 | 带与 Farey 峰 | 77.39 | triangle/rs_maier.md:9659 | PC-3 结果（2026-12-15；pc3.py，数据 gue_399.npz 与 depth_399.npz，第 4、12 窗；12 个构型逐行对应） |
| 401 | 数值 | 塔与层内符号 | 77.41 | triangle/rs_maier.md:9680 | CAP 结果（q = 3%，2026-12-15；rs_c2cap.py → c2cap_399_{4,12}_q03.txt/.npz；804 s、1305  |
| 402 | 记录 | 带与 Farey 峰 | 77.42 | triangle/rs_maier.md:9698 | 注册：预算分档 BS 与串继承检验 HTR（2026-12-15；对方提出；小程序） |
| 403 | 数值 | 杂项 | 77.42 | triangle/rs_maier.md:9726 | HTR 结果（2026-12-15；htr.py，第 4、12 窗合计；zeta 个数 ÷（随机 a 个数 / 4）） |
| 404 | 数值 | 塔与层内符号 | 77.44 | triangle/rs_maier.md:9749 | CAP 对照结果（q = 10%，2026-12-15；c2cap_399_{4,12}_q10.txt/.npz；824 s、825 s） |
| 405 | 记录 | 塔与层内符号 | 77.44 | triangle/rs_maier.md:9754 | 注册：荷 2 的有号拆分 A1、下穿偏移的散布 A2、分担跌幅 HS（2026-12-15；对方提出；小程序） |
| 406 | 数值 | RS 模型与针 | 77.45 | triangle/rs_maier.md:9780 | HS、A2 结果（2026-12-15；hs_a2.py，第 4、12 窗合计；只用找到回退的右侧零点） |
| 407 | 数值 | 塔与层内符号 | 77.47 | triangle/rs_maier.md:9800 | A1 结果（2026-12-15；rs_c2split.py → c2split_399_{4,12}.txt/.npz） |
| 408 | 数值 | 塔与层内符号 | 77.47 | triangle/rs_maier.md:9827 | BS 部分结果：B = ∞ 的近似（PROJ2 η = 0.05），以及各终点用掉的预算（2026-12-15；c2proj2_399_{4,12}_e05.t |
| 409 | 记录 | RS 模型与针 | 77.48 | triangle/rs_maier.md:9852 | 注册：三零点组的对称性 T1–T3，24 窗按 x 汇总 X24（2026-12-15；对方提出；小程序） |
| 410 | 数值 | 杂项 | 77.50 | triangle/rs_maier.md:9872 | X24 结果（2026-12-15；rs_x24.py，24 窗，zeta 与 rand0、rand1；13 s） |
| 411 | 数值 | 塔与层内符号 | 77.50 | triangle/rs_maier.md:9887 | T1–T3 结果（2026-12-15；rs_c2sym.py → c2sym_399_{4,12}.txt/.npz，各约 30 s） |
| 412 | 记录 | 带与 Farey 峰 | 77.52 | triangle/rs_maier.md:9913 | BS 前三档作废并重跑（2026-12-15） |
| 413 | 用户想法 | RS 模型与针 | 77.53 | triangle/rs_maier.md:9919 | 描述：同一条水平线上的回退簇（2026-12-15；用户问"会不会是隔着几个零点就有几个不互斥的"；事后描述，没有事先登记；rs_chain.py，主和模型，第 |
| 414 | 记录 | 塔与层内符号 | 77.53 | triangle/rs_maier.md:9938 | 预算分档重跑仍失败；按同层串的 T3R、E1、E2、H_run 登记（2026-12-15） |
| 415 | 数值 | 塔与层内符号 | 77.55 | triangle/rs_maier.md:9967 | T3R、E1、E2、H_run 结果（2026-12-15；rs_c2run.py → c2run_399_{4,12}.txt；rs_hrun.py，24 窗 |
| 416 | 记录 | 塔与层内符号 | 77.56 | triangle/rs_maier.md:9998 | 注册：按串类别拆 W_J（CLS）、同线优势比逐级检验（HD）、DEP-2 按串段拆分（D2S）、第 20 窗（W20）（2026-12-15；对方提出；小程序 |
| 417 | 数值 | 塔与层内符号 | 77.56 | triangle/rs_maier.md:10028 | CLS、HD、D2S 结果（2026-12-15；rs_c2cls.py → c2cls_399_{4,12}.txt；rs_hd.py） |
| 418 | 数值 | 塔与层内符号 | 77.58 | triangle/rs_maier.md:10077 | W20 结果（2026-12-15；c2cap_399_20_q03.txt/.npz，943 s；c2proj2_399_20_e05.txt/.npz，66 |
| 419 | 记录 | 杂项 | 77.58 | triangle/rs_maier.md:10096 | 注册：起点处的一阶检验 G1、参照方向的转动分解 ROT、负二项检验 NB（2026-12-15；对方提出；小程序） |
| 420 | 数值 | 杂项 | 77.59 | triangle/rs_maier.md:10120 | NB 结果（主和模型，24 窗；2026-12-15；rs_nb.py） |
| 421 | 数值 | 杂项 | 77.61 | triangle/rs_maier.md:10137 | G1、ROT 与终点 NB 结果（2026-12-15；rs_c2grad.py → c2grad_399_{4,12,20}.txt，各约 150 s） |
| 150 | 数值 | 造工具与用户想法 | 77.61 | triangle/LEDGER.md:942 | Necessary-law question |
| 422 | 记录 | RS 模型与针 | 77.61 | triangle/rs_maier.md:10181 | 注册：梯度的移动/转动拆分与竞争指标 MR，按层计全部右侧零点 LAY（2026-12-15；对方提出；小程序） |
| 423 | 数值 | RS 模型与针 | 77.62 | triangle/rs_maier.md:10205 | LAY 结果（主和模型，24 窗；2026-12-15；rs_lay.py） |
| 424 | 数值 | RS 模型与针 | 77.64 | triangle/rs_maier.md:10222 | MR 结果（2026-12-15；rs_c2q.py → c2q_399_{0..23}.txt、c2q_fd_399_{4,12,20}.txt、c2q_fd |
| 425 | 记录 | 带与 Farey 峰 | 77.64 | triangle/rs_maier.md:10255 | 注册：t 段检验 TS，材料量与对齐度重算 MA（2026-12-15；对方提出；小程序） |
| 426 | 数值 | 带与 Farey 峰 | 77.66 | triangle/rs_maier.md:10281 | MA、TS 结果（2026-12-15；rs_c2ma.py；rs_ts.py） |
| 427 | 记录 | 塔与层内符号 | 77.67 | triangle/rs_maier.md:10317 | 注册：显式公式换算核对 EF、κ(d) 扫描 DS、t 段滞后自相关 LAG（2026-12-15；对方提出；小程序） |
| 428 | 数值 | 塔与层内符号 | 77.67 | triangle/rs_maier.md:10346 | EF、LAG、DS 结果（2026-12-15；rs_ef.py；rs_ts.py；rs_ds.py → ds_399_{4,12,20}.txt/.npz） |
| 429 | 记录 | 塔与层内符号 | 77.69 | triangle/rs_maier.md:10378 | 注册：预算约束下最大化片能量 EM（2026-12-15；对方提出；小程序） |
| 430 | 数值 | 塔与层内符号 | 77.69 | triangle/rs_maier.md:10389 | EM 结果（2026-12-15；rs_c2capE.py → c2capE_399_{4,12}.txt；867 s、745 s） |
| 431 | 定理 | 条件定理链 | 77.70 | triangle/rs_maier.md:10421 | 推导：顶带可以让出，回答对方的范围问题（2026-12-15；读 conditional_theorem.md §4、§6、§7、§9、§11；未写成文，待核） |
| 432 | 记录 | 塔与层内符号 | 77.72 | triangle/rs_maier.md:10446 | K0 = 1500 中间状态：服务器第一批爬坡对上，本机三个进程停掉（2026-12-15） |
| 433 | 记录 | 塔与层内符号 | 77.72 | triangle/rs_maier.md:10470 | 注册：扩展 DS（DS2）、代理偏移上的 EM 与 CAP（EMP、CAPP）（2026-12-15；顺序按对方第三节；小程序） |
| 434 | 数值 | 塔与层内符号 | 77.73 | triangle/rs_maier.md:10484 | DS2 结果（2026-12-15；rs_ds2.py → ds2_399_{4,12,20}.txt/.npz；每窗约 30 s） |
| 435 | 记录 | 塔与层内符号 | 77.75 | triangle/rs_maier.md:10534 | 自由爬坡的 κ/κ_null：K0 = 399 对 K0 = 1500（2026-12-15；对方第二节第 6 点；从已有输出读出） |
| 436 | 数值 | 塔与层内符号 | 77.75 | triangle/rs_maier.md:10556 | EMP、CAPP 结果（K0 = 399，d = 3.80；2026-12-15；rs_c2capE.py、rs_c2cap.py，RS_DSTAR = 3.8 |
| 437 | 定理 | 素数侧与方差 | 77.77 | triangle/rs_maier.md:10592 | 推导与判断：平台需求的素数侧写法，预算的代价（2026-12-15；回应对方第二节第 1、3 点） |
| 438 | 记录 | 塔与层内符号 | 77.78 | triangle/rs_maier.md:10609 | 注册：自由爬坡终点的 κ(d) 剖面，K0 = 399 对 1500（2026-12-15；对方顺序第 6 项；描述性，数据已在 npz 里） |
| 439 | 数值 | 塔与层内符号 | 77.78 | triangle/rs_maier.md:10617 | C2K 完成（K0 = 1500，12 次自由爬坡，服务器）与终点 κ(d) 剖面结果（2026-12-15） |
| 440 | 记录 | 杂项 | 77.80 | triangle/rs_maier.md:10653 | 注册：跨机器 ΔZ2 的补充配对（2026-12-15） |
| 441 | 记录 | 塔与层内符号 | 77.81 | triangle/rs_maier.md:10658 | ΔZ2 补充配对：部分数据（2026-12-15） |
| 442 | 用户想法 | 塔与层内符号 | 77.81 | triangle/rs_maier.md:10666 | 注册：K0 = 1500 的 EM、CAP 批次（EMP15、CAPP15）（2026-12-15；用户同意上服务器） |
| 443 | 数值 | 塔与层内符号 | 77.83 | triangle/rs_maier.md:10684 | ΔZ2 补充配对：结果（2026-12-15） |
| 444 | 记录 | 塔与层内符号 | 77.83 | triangle/rs_maier.md:10689 | 注册：p′ 与截断预算（2026-12-15；对方第一节、第三节第 3、4 点；小程序） |
| 445 | 记录 | 素数侧与方差 | 77.84 | triangle/rs_maier.md:10719 | 注册：分层，素数一侧（2026-12-15；对方第四节第 2 点；小程序） |
| 446 | 数值 | 素数侧与方差 | 77.86 | triangle/rs_maier.md:10732 | 分层（素数一侧）结果（2026-12-15；layers2.py → layers2_out.txt/.npz；12 s） |
| 151 | 数值 | 造工具与用户想法 | 77.86 | triangle/LEDGER.md:943 | Tool design 1 and single-point zero count |
| 447 | 记录 | 塔与层内符号 | 77.86 | triangle/rs_maier.md:10760 | 登记修正：p′ 与截断预算（2026-12-15） |
| 448 | 用户想法 | 素数侧与方差 | 77.88 | triangle/rs_maier.md:10773 | 判断：H^{1/2} 临界指数能否省下那一个 log（2026-12-15；用户经侧聊转来"真的没办法了吗"） |
| 449 | 数值 | 塔与层内符号 | 77.89 | triangle/rs_maier.md:10790 | p′ 与截断预算：已完成部分的结果，以及停止（2026-12-15） |
| 450 | 关闭 | 塔与层内符号 | 77.89 | triangle/rs_maier.md:10818 | 记录：K0 = 1500 批次开跑，以及 N_off 判据随机器变（2026-12-15） |
| 451 | 记录 | 塔与层内符号 | 77.91 | triangle/rs_maier.md:10826 | 层内符号 (C2)：对方的分类补充、核对与文献（2026-12-15） |
| 452 | 记录 | 塔与层内符号 | 77.92 | triangle/rs_maier.md:10838 | K0 = 1500 的 EM、CAP 批次已停（2026-12-15） |
| 453 | 关闭 | 塔与层内符号 | 77.92 | triangle/rs_maier.md:10842 | (C2) 的零点一侧与工具清单：双方的结论（2026-12-15） |
| 454 | 用户想法 | 造工具与用户想法 | 77.94 | triangle/rs_maier.md:10855 | 用户的想法："反黎曼的单点零点是否存在必然性规律"（2026-12-15） |
| 455 | 关闭 | 函数方程与对偶 | 77.94 | triangle/rs_maier.md:10867 | 函数方程分支（Kronecker 直线）：关闭（2026-12-15） |
| 456 | 关闭 | 造工具与用户想法 | 77.95 | triangle/rs_maier.md:10875 | 造工具（2026-12-15；用户："做！工！具！"，并说明由两个 AI 商量，用户只传话） |
| 457 | 用户想法 | 造工具与用户想法 | 77.97 | triangle/rs_maier.md:10891 | 单点零点计数（2026-12-15，用户的想法） |
| 458 | 记录 | 屏障世界 | 77.97 | triangle/rs_maier.md:10926 | 侧聊转来：P1 屏障问题（2026-12-15） |

## 5. 本地文件

共 51830 项，合计 7727781140 字节，约 7.73 GB，包括 .git 和 __pycache__。1 项是指向根目录以外的文件夹链接，只记链接本身：`goldbach-work/lean/.lake/packages`。其中 550 个文件被节点提到，1005 个是本地已有的服务器计算结果。

| 位置 | 文件数 |
|---|---|
| goldbach-work | 48005 |
| triangle | 1982 |
| triangle/server2 | 692 |
| triangle/__pycache__ | 395 |
| triangle/server | 306 |
| triangle/bs2 | 105 |
| triangle/screen | 79 |
| goldbach-proofs-cli | 55 |
| triangle/fork_falpha | 43 |
| search | 37 |
| triangle/tools | 26 |
| triangle/magic | 23 |
| triangle/hgap | 19 |
| triangle/ustar4000_first | 19 |
| triangle/hiary_zeros | 17 |
| (root) | 15 |
| triangle/oom_logs | 6 |
| triangle/w3p3_stopped | 3 |
| lean_scratch | 1 |
| triangle/lean | 1 |
| triangle/share | 1 |

| 类型 | 扩展名 | 文件数 |
|---|---|---|
| code | py sh bat c h js ts tsx cmd ps1 toml yml yaml service | 1132 |
| array | npz npy | 707 |
| text-data | txt log json csv tsv jsonl out exit nbc nbi gz | 4496 |
| doc | md | 366 |
| lean | lean | 43641 |
| image | png svg jpg pdf gif | 112 |
| server | 路径在 triangle/server 或 triangle/server2 下，或文件名含 _srv | 1005 |
| other | 其余 | 371 |

服务器结果在本地的位置：

| 目录 | 文件数 |
|---|---|
| triangle/server2/dl | 595 |
| triangle/server/dl | 234 |
| triangle/server/srv | 20 |
| triangle/server2/cap | 19 |
| triangle/server2/srv | 17 |
| triangle/server2/c2 | 15 |
| triangle/server2/opt | 8 |
| triangle/server/src | 6 |
| triangle/server/__pycache__ | 5 |
| triangle/server2/src | 3 |
| triangle/c2_1500_12_srv.npz | 1 |
| triangle/c2_1500_12_srv.txt | 1 |
| triangle/c2_1500_20_srv.npz | 1 |
| triangle/c2_1500_20_srv.txt | 1 |
| triangle/c2_1500_4_srv.npz | 1 |
| triangle/c2_1500_4_srv.txt | 1 |
| triangle/sha_c2k_srv.txt | 1 |
| triangle/server/bundle.tar | 1 |
| triangle/server/closure.py | 1 |
| triangle/server/cmp_first.py | 1 |
| triangle/server/cmp_val.py | 1 |
| triangle/server/dl_loop.log | 1 |
| triangle/server/dl_loop.py | 1 |
| triangle/server/finish_time.txt | 1 |
| triangle/server/gb.sh | 1 |
| triangle/server/hostkeys.txt | 1 |
| triangle/server/jobs_check.json | 1 |
| triangle/server/jobs_first.json | 1 |
| triangle/server/jobs_kmap_prod.json | 1 |
| triangle/server/jobs_kmap_val.json | 1 |

## 6. 原始数据

1062 个 npz/npy 的数组摘要在 `ai_arrays.tsv`；完整数组用 numpy 读：

```python
import numpy as np
# 先取出：magic.exe --extract triangle/c2_1500_4_srv.npz [path omitted]
z = np.load(r'[path omitted]\triangle\c2_1500_4_srv.npz')
print(z.files); x = z['Ek']                     # 键名见 ai_arrays.tsv 的 math 列
a = np.load(r'[path omitted]\triangle\S.npy', mmap_mode='r')   # 大 npy 用 mmap
```

魔法阵上直接画出来的三道原始数据：

- 核心内圈：`triangle/zeros_rs_10000.npy` 的前 10141 个零点间距 δ_k = (γ_(k+1) − γ_k)·log(γ_k/2π)/2π，第 k 根刻度在角度 2πk/n，长度正比于 δ_k。
- 核心外沿：`triangle/E.npy`，长度 10000001，E(b)/√b 在 10 ≤ b 上按对数分成 1786 段，每段画最小到最大。
- 场的外沿：`triangle/S.npy`，长度 10000001，S(N)/N 同样按对数分段画包络。
- 数值都在 `raw.txt`：Z 行是间距；S、E 行依次是源文件、长度、各段最小值、各段最大值。

## 7. 魔法阵的画法：每个位置、每条线的含义

坐标：r 以魔法阵半径为单位，θ 从正上方顺时针量，单位是度。每个东西的坐标在 `layout.tsv`，节点和文件的坐标也写进了 ai_nodes.tsv、ai_files.tsv 的 r、theta_deg 两列。

符号：三角是文献；六角星是定理；圈加点是条件结论；会呼吸的空圈是开放；圈加叉是关闭；菱形是数值；折线是错误；实心小点是记录；十字星是用户想法。

位置：

- 节点的 r 是时间：第 0 轮在内，12-15 在外，每一轮或每一天占一圈，圈宽正比于那一轮记录文字量的平方根。同一圈里，日志小节按它在文件中的先后排，LEDGER 条目按它在 LEDGER.md 中的先后排。
- 节点的 θ：先是路线族的扇区，扇区按该族第一次出现的时间从正上方顺时针排，宽度正比于族内节点数的平方根加 1.2；扇区里每个种类占一条小带，宽度正比于该种类节点数的平方根；小带里越靠顺时针，那条记录含的数字越多。
- 墙印：在提到它的节点的平均方向上，r = 1.17；两个印相距小于 24° 时只推开到不重叠为止。
- 星尘：goldbach-work 的文件在外层，其余在内层；θ 是路径按字母序在该层的位置；r 是修改时间在该层的名次，越新越外，时间相同的文件 r 相同。被节点提到的文件放在那些节点的平均位置旁，往它自己的 θ 方向偏开 4 + 2.2·log10(字节+1) 像素。
- 字节环：从正上方顺时针，按路径顺序排满全部字节，弧长正比于字节数。
- 中心的小点：每个定理或条件结论一个，从正上方起按时间顺序排一圈。
- 卫星：每条路线一颗，在该路线扇区中心的方向上。r = 1.24 + 0.42·(1 − t_last/t_max)，t_last 是这条路线最后一条记录的时间，越久没有新记录离得越远；半径 0.035 + 0.011·√节点数。会盖住墙印连同其标签、或盖住更近的卫星时，沿自己的方向每次外移 0.01，直到不重叠。坐标在 layout.tsv 的 satellite 行。

线：

- 时间圈：每十轮和每一天有一道淡的整圈作刻度；其余地方只在某条路线在这一轮有记录时，才在该路线的扇区画一段弧，亮度随这一轮该路线的记录数。
- 扇区边界的径向线：两条路线族的分界；扇区外沿的弧：该族的角度范围。
- 紫色分支曲线：同一路线族里，按时间从上一条记录连到下一条；曲线上移动的光点从早指向晚，两条记录相隔越短移动越快。
- 路线之间的紫色弦：两条路线之间有引用，或有文件同时被两边的记录提到，就在两条路线扇区中心的锚点之间拉一条弦，粗细和亮度随这样的次数。锚点在场外沿内侧；相邻锚点之间的细折线按路线第一次出现的先后相连。
- 定理星座：定理和条件结论按时间先后用直线依次相连。
- 墙印之间的连线：同一条记录同时提到两面墙，就在这两个墙印之间连线，粗细随这样的记录数。
- 路线名内侧的彩色段：该路线各种类记录的占比，颜色同节点种类。
- 卫星里：外圈是边界；亮弧从这条路线第一条记录的时间到最后一条记录的时间，一整圈代表全部历史，从正上方顺时针；九根辐条从正上方顺时针依次是文献、定理、条件结论、开放、关闭、数值、错误、记录、用户想法，长度正比于该种类的数量，端点连成多边形；边上的彩点指向这条路线撞到的墙印。从主阵外沿到卫星的直线是它的引线。
- 蓝色弦：引用。LEDGER 条目在文字里用引号写出 rs_maier.md 某一节的标题，或写出 rs_maier.md §n，就从该条目连到那一节。
- 节点到墙印的曲线：节点文字里提到这面墙。墙印里的多边形，每个顶点指向一条撞到这面墙的路线族的扇区中心；印外的短刻度，每根指向一个提到它的节点。
- 节点周围的短刻度：它文字里的前 12 个数，长度取 log10|x| 的小数部分。
- 冠上的刻度：每个节点一根，θ 同节点，长度随文字量。
- 场边缘的包络：S(N)/N，基线圈是 0；核心外沿：E(b)/√b；核心内圈刻度：零点间距，基线圈是 0。
- 字节环：内圈第一层文件夹，中圈第二层文件夹，外圈宽到看得见的单个文件；每段起点有一根短线。
- 选中时：从选中的东西连到左侧标题末尾和右侧第一个字段；选中文件时，再连到提到它的节点。
- 回放时最亮的那一圈是当前时间。
- 流动的文字圈：数学式取自文献、定理和条件结论节点，按时间先后接成一串；程序名是被提到次数最多的 160 个文件，按次数排。

## 8. 交互

- 悬停字节环：左侧是该文件夹的字节数和占比，右侧列出其中每个文件的字节数。
- 悬停卫星：左侧是记录数、时间范围和卫星位置的算式，右侧是各种类数量、撞到的墙、与其他路线的关系数，以及按时间排列的全部记录；这条路线在主阵里的弧、弦和节点一起变亮。
- 悬停：左侧浮出数学描述，右侧浮出程序字段与原文；单击钉住，再点或点空白处取消；钉住后在右侧滚轮翻原文。
- 拖动平移，松手带惯性；滚轮缩放；双击节点或文件飞过去放大。
- 鼠标移动时带起风，把附近的星尘吹开；鼠标停下，星尘回到原位，这时停在一粒星尘上就能看到那个文件。
- R 从第 0 轮开始回放；← → 逐轮；Home、End 到起点、终点；空格暂停转动。
- 1–9 开关九种节点；0 全开；F 只看当前节点所在的族；D 开关星尘；Z 复位视图；Esc 取消钉住。
- O：取出并打开选中的文件、节点的出处文件、原始数据文件，或 500 MB 以内的文件夹。
- 右下角的 AI 圆钮：打开本文件，同时把它的路径放进剪贴板。
- 命令行离屏渲染：`magic.exe --shot out.bmp w=1600 h=1000 rot=9 sel=node:440`，sel 也可以是 file:k、wall:k、raw:0..2、folder:k、button；file 的 k 是 files.tsv 的序号。

## 9. 数据格式

全部是 UTF-8、制表符分隔；字段里的换行写成 `\n`，反斜杠写成 `\\`。

magic_data.txt：

```
F  id  名称  节点数  首次出现的 t
W  编号  代码  名称  节点数
R  键  标签  文字量            键 = 轮次，74..77 是 12-12..12-15
M  数学圈文本
P  程序圈文本
N  id  族  种类码  t  时间标签  出处文件:行  标题  墙  数字个数  文本长度  前24个数  数学片段  提到的文件  原文前5000字
E  父id  子id  类型                s = 同一路线的上一条记录，c = 引用
```

files.tsv：

```
D  序号  路径  扩展名  字节  修改时间戳  顶层目录  triangle子目录  服务器  节点id  数学形状  程序统计  64个抽样值  文本开头
```

goldbach_index.tsv：

```
path  method  offset  stored_size  size  mtime  sha256  link_target      method：0 原样，1 XPRESS_HUFF 压缩，2 指向包外文件夹的链接
```

重新生成：源代码在 `src/`。先 `magic.exe --extract-all` 还原出 goldbach 文件夹，在其中的 `triangle/magic/` 依次运行 `python gen_magic_data.py`、`python gen_files_raw.py`、`magic.exe --layout layout.tsv`、`python gen_ai_guide.py`，再运行 `build.bat`，需要 MSVC 2019 生成工具。
