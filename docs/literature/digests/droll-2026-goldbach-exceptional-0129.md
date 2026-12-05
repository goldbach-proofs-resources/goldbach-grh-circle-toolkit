# 二元哥德巴赫例外集的 0.129 指数 (`droll-2026-goldbach-exceptional-0129`)

## 1. 元信息与适用定位

Andrew D. Droll，2026 年 11 月 29 日版本。作者披露 AI 系统参与数学推导、形式化和写作。核查依据为正文、详细证明附件和 `goldbach-frontier` v0.1.0 的固定提交 `4e22ecafd8d92998c7f9fc4814cdd9794acfa7e5`。本条目按 `PARTIAL_TOOL_ONLY` 收录独立核查的计数转换，并记录其余结论对应的证明入口与复核范围。[正文](https://hexagonmath.org/pdf/2611.01394v1) · [Zenodo 版本记录](https://doi.org/10.5281/zenodo.24664004) · [Lean 快照](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/tree/4e22ecafd8d92998c7f9fc4814cdd9794acfa7e5)

## 2. 核心问题与一页导读

记 `E(X)` 为 `[4,X]` 内不能写成两个素数之和的偶数个数，`E_dyad(X)` 为 `[X,2X]` 内同一谓词的计数。素数 2 和相同素数均允许。Theorem 1.1 对每个 `θ > 29/225` 分别给出 `E(X) ≤ Cθ X^θ`（整数 `X ≥ 1`）和 `E_dyad(X) ≤ Cθ X^θ`（整数 `X ≥ 3`），每条界的常数可依赖 `θ`。`129/1000 − 29/225 = 1/9000`，所以标题中的指数是定理所覆盖的一个取值。

对证明路线最直接的复用点是把整段累计计数交给一个精确处理整数边界的引理，然后集中证明倍增区间界。对逐点求解，仍需控制每一个候选偶数。例外集上界允许有限或无限多个例外。

## 3. 可复用定理与引理清单

### ✅ 经核查可安全复用的独立引理/恒等式/脚本

**闭倍增区间到累计计数。** 对固定 `θ > 0`，假设所有整数 `Y ≥ 3` 有 `E_dyad(Y) ≤ C Y^θ`，其中 `C > 0` 与 `Y` 无关。则所有整数 `X ≥ 1` 有 `E(X) ≤ D X^θ`，可取 `D = C/(1 − 2^(−θ))`。适用于计数谓词与尺度无关且小边界可单独处理的同类问题。正文 §9 和 Lean 声明采用同一个边界处理。[`Goldbach.classical_bound_of_dyadic_bound`](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4e22ecafd8d92998c7f9fc4814cdd9794acfa7e5/lean/Goldbach/ClassicalForm.lean#L9-L84)

### ⛔ 未证或存疑的主结论（禁止当作已证定理引用）

以下主结论的独立验收待完成。源码存在带证明体的对应声明，作者的构建和重放记录见 §5。

- **Theorem 1.1–1.2。** 例外集界以及任意子集的高阶加性能量下界。固定 `k ≥ 1`、`ε > 0` 后，在足够大的尺度，对每个 `A ⊆ E_dyad` 有 `E_k(A) ≥ |A|^(2k) X^(−(29/225+ε))`。若另有 `E_k(A) ≤ κ|A|^k`，可推出 `|A|^k ≤ κ X^(29/225+ε)`，空集直接成立。累计计数、倍增计数以及能量声明均通过同一个内置零点定理关闭对应的显式输入。[Lean 声明](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4e22ecafd8d92998c7f9fc4814cdd9794acfa7e5/lean/Goldbach/Unconditional/DoubleSieve.lean#L149-L183)
- **Theorem 1.3。** 对每个 `θ > 83/641`，`[X,2X]` 内有序素数对数严格低于 `n/(768000 log² n)` 的偶数至多 `Cθ X^θ` 个。这个阈值也计入有表示但表示数偏少的偶数。由于 `83/641 > 0.129`，不能用标题指数概括这一结论。[Lean 声明](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4e22ecafd8d92998c7f9fc4814cdd9794acfa7e5/lean/Goldbach/Unconditional/DoubleSieve.lean#L141-L147)
- **Theorem 1.4。** `θ > 19/150` 的倍增与累计例外集界仍需显式 `Goldbach.DS7.PublishedKloostermanBoundWith (1 / 2)`。正文 §12.1 将固定权重估计接到 Pascadi Corollary 5.5，并给出调制一致性的论证提纲。复用时须兑现式 (1.1) 的量词顺序，常数 `K` 先于 `τ` 选取，对两个符号和全部容许参数给出 `K(1+|τ|)^7` 的控制。期刊推论本身以依赖导数阶数的常数表述权重条件。[Lean 声明](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4e22ecafd8d92998c7f9fc4814cdd9794acfa7e5/lean/Goldbach/Published/Spectral150.lean#L15-L41) · [正文 pp. 41–43](https://zenodo.org/records/24664004/files/goldbach-exceptional-set.pdf?download=1#page=41) · [Pascadi Corollary 5.5](https://www.cambridge.org/core/journals/forum-of-mathematics-pi/article/large-sieve-inequalities-for-exceptional-maass-forms-and-the-greatest-prime-factor-of-n21/DC9B30CB4824955671C7B018C473863A#corollary2)

## 4. 核心证明思路与形式化切入点

- **计数转换。** 输入是一条对全部倍增尺度统一的界，输出是同指数的累计界。数学难度低，Lean 移植预计较低，主要工作在自然数取整、闭区间覆盖和实幂单调性。适合已有局部例外集界的路线。
- **双筛的有限证书与解析桥接。** 正文 §8 的双筛把粗因子分型、有限符号裕量与局部解析估计连接起来。Lean 的 `compact225_certificate` 提供有理区间与裕量证书，`goldbach_exceptional_double_sieve6_29_225` 同时使用该证书、解析接口 `ds5_typeI2_grid` 和 `DirichletLZerosOnLine` 得到倍增界。纸笔复核和移植难度均高。若已有相同分型框架，优先把区间一阶均值和剩余类误差的统一参数对齐，再评估能否采用证书。有限正裕量要经解析桥接才能推出最终计数。[证书入口](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4e22ecafd8d92998c7f9fc4814cdd9794acfa7e5/lean/Goldbach/DoubleSieve6Data225Certificate.lean#L133) · [解析调用](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4e22ecafd8d92998c7f9fc4814cdd9794acfa7e5/lean/Goldbach/DoubleSieve6.lean#L1-L22)
- **Dirichlet 零点输入。** 条件版接受 `DirichletLZerosOnLine`，断言正模数的 Dirichlet 特征在 `0 < Re s < 1` 中的零点具有 `Re s = 1/2`。公开版 `Unconditional` 入口传入 vendored `LFunction_eq_zero_re`。源码中该定理用 `New.zeros_on_line New.grh` 构造。复核这一路线时应把 vendored 定理和它的 Lean、Mathlib 版本一并固定。[谓词定义](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4e22ecafd8d92998c7f9fc4814cdd9794acfa7e5/lean/vendor/grh-compact/src/Statements.lean#L6-L16) · [证明入口](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4e22ecafd8d92998c7f9fc4814cdd9794acfa7e5/lean/vendor/grh-compact/src/Main.lean#L1-L13)

## 5. 已知勘误、边界局限与排雷警示

- `θ = 29/225` 的等号端点超出 Theorem 1.1 的范围。正文没有给出数值 `Cθ` 或能量界的数值 `X₀`。两个更小的有理数 `64209/500000` 和 `6183/50000` 是有限证书公告，解析传递仍待补全。见正文 Remark 1.5、§11.5、§12。[正文](https://hexagonmath.org/pdf/2611.01394v1)
- 作者报告公开发布版默认构建 `failures=0 blocked=0 total=6675`，公理审计覆盖 117 个入口及另 58 个 canonical 声明，报告的依赖公理为 `[propext, Classical.choice, Quot.sound]`。原开发树的 `29/225` 端到端核验使用累计分窗，含零点证明的流在第 10 阶段报告接受 303,986 个解声明。原树另有 compact GRH、有限证书和部分解析模块的独立新内核环境重放。公开发布版的记录另列一个完成的烟雾测试和一次未完成的 four-powers 重放。公开版构建与原树分窗核验分别对应两棵树，发布记录尚未记载公开版 headline 闭包的新内核重放结果。[作者验证记录](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4e22ecafd8d92998c7f9fc4814cdd9794acfa7e5/VERIFY.md) · [发布提交的 CI](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/actions/runs/46283345340)
- 独立复现已启动。2026-12-05 在 Windows x86-64 下校验了官方 Lean 4.33.1 工具链归档 SHA-256 `f63029c0e1e6daed0f4807481b6fcd8f8b77fbce6d63f205c7f9191072387a7a`，`lean --version` 返回提交 `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`。核对发布版 Git 提交、`lake-manifest.json` 中全部九个依赖的 Git 提交，以及原 GRH 库清单中的全部 481 个文件 SHA-256。Mathlib 缓存使用固定版本的 `lake env lean --run .lake/packages/mathlib/Cache/Main.lean get`，命令退出码为 0，报告 `Already decompressed 8690 file(s)`。依赖缓存来自 Mathlib 官方缓存；发布版项目模块从源码构建。
- Windows 构建适配只调整上游 `scripts/build.sh` 内嵌 Python 的路径分隔符、文件锁、进程等待及内存统计接口。上游 `scripts/ReplayRoots.lean` 原样运行，小型测试声明的闭包 31 个声明通过新内核重放，另一个带额外测试公理的声明被拒绝（退出码 1）。主定理入口的构建计划包含 4,878 个模块。待该入口的公理报告与闭包重放完成后，按上游默认范围继续构建其余模块。该范围共 6,675 个模块，排除了 `lean/heavy/`。Mathlib 固定提交为 `0df444a360eaa60ab8c11dca51a86af692955474`。[复现说明](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4e22ecafd8d92998c7f9fc4814cdd9794acfa7e5/scripts/verify.md#L89-L142)

- 2026-12-06 对照上游 `lsernau/grh-lean` 固定提交 `72fead102f663d5c7a407964a13dc0cf9d977207` 的 Git 文件对象。上游 794 个 Lean 源文件中有 737 个与发布版逐字节相同，包括 `Statements.lean`、`Main.lean` 和 `New/Main.lean`。其余 57 个有改动，发布版另加一个 `Compat433.lean`。在独立副本中反向应用发布版附带的补丁后，全部 794 个文件对象均与上游精确匹配。零点定理的独立新内核重放仍在等待其依赖构建。 [上游源码树](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src) · [发布版补丁](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4e22ecafd8d92998c7f9fc4814cdd9794acfa7e5/lean/vendor/grh-compact/backport-v4.33.1.diff)

- 2026-12-06 已独立完成计数转换引理的 Lean 复核。源码构建 `Goldbach.Defs` 和 `Goldbach.ClassicalForm` 成功。使用官方 Lean 4.33.1、同一 Mathlib 缓存及上述独立构建产物运行 `#print axioms Goldbach.classical_bound_of_dyadic_bound`，退出码 0，报告 `[propext, Classical.choice, Quot.sound]`。随后执行 `lean --run scripts/ReplayRoots.lean Goldbach.ClassicalForm Goldbach.classical_bound_of_dyadic_bound`，退出码 0，完整输出如下。

  ```text
  Replaying 1 named declarations and their closure (16472 declarations).
  Axioms in closure: [propext, Classical.choice, Quot.sound]
  All requested declarations passed fresh kernel replay.
  ```

  这项重放覆盖 §3 的独立计数工具。`Goldbach.Unconditional.DoubleSieve` 两个主定理入口的构建、公理报告与独立新内核重放仍待完成。

- 2026-12-06 用 Python 标准库 `fractions.Fraction` 重算 `29/225` 证书的最终扣减。按源码对区间 `I,J` 取 `U(I,J) = max(a*b for a in endpoints(I) for b in endpoints(J))`。左槽为末端槽，峰值取 `6`，所以使用 `r4.high` 计算末端扣减。代入固定提交里的 `d1`–`d4`、`r1`–`r4` 及 `u4`，得到精确等式：

  ```text
  d1.low − U(r1,d2) − U(r2,d3) − U(r3,d4) − 6·u4·r4.high − 1/10^12
  = 23195005217329561118692999615427532526220862146050379
    / 2000000000000000000000000000000000000000000000000000000000
  ```

  该值约为 `0.0000115975`，严格为正，等于 `compact225.margin`。此检查以源码中的区间端点、粗均值上界和峰值为输入。 [区间和扣减顺序](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4e22ecafd8d92998c7f9fc4814cdd9794acfa7e5/lean/Goldbach/DoubleSieve6Data225.lean#L56-L107) · [末端扣减公式](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4e22ecafd8d92998c7f9fc4814cdd9794acfa7e5/lean/Goldbach/DoubleSieve6FiniteNet.lean#L100-L117) · [固定裕量](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4e22ecafd8d92998c7f9fc4814cdd9794acfa7e5/lean/Goldbach/DoubleSieve6Data225Tables.lean#L135-L142)

- 另用 `fractions.Fraction` 重算九个汇总区间的端点。分解为一个素数原子项和六个复合因子次数 `2,…,7` 的区间贡献。每个端点把有符号整数对 `⟨pos, neg⟩` 按 `(pos − neg)/(10^22 × 20,000,000)` 转为有理数，再与对应的素数项相加。六组共 54 个输入区间均端点有序，所得八个分数与残差区间的 16 个端点均与 `d1`–`d4`、`r1`–`r4` 精确相等。粗均值区间的上端点恰为 `u4`，下端点大于零。 [分次数数据](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4e22ecafd8d92998c7f9fc4814cdd9794acfa7e5/lean/Goldbach/DoubleSieve6Data225PriceValues.lean) · [汇总逻辑](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4e22ecafd8d92998c7f9fc4814cdd9794acfa7e5/lean/Goldbach/DoubleSieve6Data225Finish.lean#L31-L64)
- 从六个次数的原始数据另行复算。对每个样本按网格阈值与四张系数表重建分数，再按截断减法计算残差。对每个分量，用 `q` 表示样本的带符号整数分子，用 `L,H` 表示样本所引用质量区间的整数端点之和。区块端点分别累加 `min(qL,qH)` 和 `max(qL,qH)`。全部 593 个区块、1,153 个样本和 9,996 条质量记录参与计算。10,674 个区块端点及 108 个分次数端点均与公布的整数值相等。样本上的 `residual3` 最大值为 `6`，在次数 5 的两个样本处达到，其中一个是 `geometryD5Chunk032` 的第 2 条。 [样本分数与残差](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4e22ecafd8d92998c7f9fc4814cdd9794acfa7e5/lean/Goldbach/DoubleSieve6Data225Charges.lean#L16-L42) · [区块端点算法](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4e22ecafd8d92998c7f9fc4814cdd9794acfa7e5/lean/Goldbach/DoubleSieve6FinitePacketPrice.lean#L14-L20) · [峰值检查](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4e22ecafd8d92998c7f9fc4814cdd9794acfa7e5/lean/Goldbach/DoubleSieve6Data225ChargeCheck.lean#L13-L23) · [达到峰值的样本](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4e22ecafd8d92998c7f9fc4814cdd9794acfa7e5/lean/Goldbach/DoubleSieve6Data225GeometryD5Part07.lean#L99-L115)
- 用整数和有理数复算几何分割。1,153 个分区的签名在各自次数内互不重复，全部 3,940,448 项顶点墙面比较和 110,275 对同分区单纯形的分离检查通过。按顶点坐标计算行列式体积，9,996 个值逐一与质量记录匹配。每个次数 `k = 2,…,7` 的体积和恰等于 `(1 − k·29/225)^(k−1)/(k!·(k−1)!)`。 [签名及体积检查](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4e22ecafd8d92998c7f9fc4814cdd9794acfa7e5/lean/Goldbach/DoubleSieve6ChambersCheck.lean#L14-L17) · [分离平面](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4e22ecafd8d92998c7f9fc4814cdd9794acfa7e5/lean/Goldbach/DoubleSieve6ChambersSeparate.lean#L14-L23) · [质量记录与顶点匹配](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4e22ecafd8d92998c7f9fc4814cdd9794acfa7e5/lean/Goldbach/DoubleSieve6MassMatch.lean#L12-L16)
- 独立检查了 27 组有符号求积规则的重心坐标和 1,511 条代表性单项式矩等式。每组次数 `k`、阶数 `s` 的规则覆盖总次数至多 `2s+1` 的单项式。单项式的指数向量只需按坐标置换取代表，因为每个节点块对坐标置换封闭且块内权重相同。归一化参考矩为 `(k−1)!·∏αᵢ!/(k−1+∑αᵢ)!`。 [求积规则](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4e22ecafd8d92998c7f9fc4814cdd9794acfa7e5/lean/Goldbach/DoubleSieve6MassCompute.lean#L12-L40) · [矩等式的交叉乘法](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4e22ecafd8d92998c7f9fc4814cdd9794acfa7e5/lean/Goldbach/DoubleSieve6MassRuleCompute.lean#L7-L30)

- 逐行复算 52 个质量数据分片的定向求积。固定发布提交，并核对数据分片及整数公式源文件的 Git blob。由每条记录给出的单纯形坐标列、体积和求积阶数生成重心节点，计算 1,391,541 个倒数密度节点值的向下取整，经带符号加权、尾项估计和外向取整得到区间。次数 2–7 分别核对 7、51、292、1,469、4,888、3,289 行。9,996 行的 19,992 个整数端点均与发布版一致。控制几何尾项的整数 `gap = (r+1)·1024 − (r+k)·max(q)` 范围为 `[5016,11544]`，其中 `q` 是源码中按 `1024` 放大的整数索引。`massD2Chunk001` 首行的端点为 `2317757257110407466207` 和 `2317757693115422154441`，单位为 `10⁻²²`。 [节点计算与定向取整](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4e22ecafd8d92998c7f9fc4814cdd9794acfa7e5/lean/Goldbach/DoubleSieve6MassCompute.lean#L60-L115) · [首个质量区块](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4e22ecafd8d92998c7f9fc4814cdd9794acfa7e5/lean/Goldbach/DoubleSieve6Data225MassD2Part01.lean)

- 用整数和有理数核对左右槽共用网格的有效条件。筛选门槛为 `29/225`，Type I 上限为 `127/225 = (1+29/225)/2`，短变量上限为 `283/1800 = 1/8+(29/225)/4`。四张系数表的标度都为正，`D1(prime)=1`。`7·29/225 < 1 < 8·29/225`，因此复合型核查只需处理次数 `2,…,7`。 [网格条件](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4e22ecafd8d92998c7f9fc4814cdd9794acfa7e5/lean/Goldbach/DoubleSieve6Defs.lean#L116-L130) · [固定网格及证书](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4e22ecafd8d92998c7f9fc4814cdd9794acfa7e5/lean/Goldbach/DoubleSieve6Data225Tables.lean#L126-L142)

## 纸笔核查记录

**独立计数推导。** `X ≤ 4` 时计数为零，因为 4 有表示 `2+2`。`X ≥ 5` 时取 `Y = ⌊(X+1)/2⌋`，则 `3 ≤ Y < X`、`X ≤ 2Y`，且 `Y−1 ≤ (X−1)/2`。按 `n ≤ Y` 与 `n > Y` 划分，同一谓词在两个区间中分别给出上界 `E(Y)` 与 `E_dyad(Y)`。强归纳时用较强目标 `E(X) ≤ D(X−1)^θ`，得到 `E(X) ≤ D(Y−1)^θ + C Y^θ ≤ (D·2^(−θ)+C)(X−1)^θ = D(X−1)^θ`。闭区间交于 `Y` 只会让计数上界多计一次。最小递归输入 `X=5` 时得到合规尺度 `Y=3`。`θ>0` 确保几何常数有限。


**几何覆盖。** 固定复合因子次数 `k`，省去末坐标后，排序切片是凸紧多面体。减去每个坐标的下界 `t = 29/225` 后，未排序的切片在这张坐标图上的体积是 `(1−kt)^(k−1)/(k−1)!`。置换坐标保持体积，包括与末坐标交换的情形，此时线性部分的行列式绝对值为 1。排序条件将体积等分为 `k!` 份，交叠只发生在坐标相等的零测超平面上。顶点检查保证每个单纯形都在排序切片内。分区之间由不同签名中的一个墙面分隔，同分区内已逐对核对非零分离平面，所以任意两单纯形的重叠为零测。有限并是闭集且体积等于切片的体积，故包含切片的内部，否则会漏掉一个有正体积的开球。切片的体积为正且凸，其内部稠密，闭并因此覆盖整个切片。离开网格墙面后，每个点的比较结果等于覆盖它的单纯形所属分区的样本比较，分数与残差由这些比较确定。峰值检查所用的复合型定义域允许坐标排序并列，排除网格墙面。 [覆盖引理](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4e22ecafd8d92998c7f9fc4814cdd9794acfa7e5/lean/Goldbach/DoubleSieve6ChambersCover.lean#L140-L161) · [定义域](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4e22ecafd8d92998c7f9fc4814cdd9794acfa7e5/lean/Goldbach/DoubleSieve6Defs.lean#L142-L150) · [样本峰值的传递](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4e22ecafd8d92998c7f9fc4814cdd9794acfa7e5/lean/Goldbach/DoubleSieve6Data225ChargeSound.lean#L49-L72)

**求积误差。** 对单纯形上的每个坐标取正的中点 `mᵢ`，写倒数密度为 `(∏mᵢ)⁻¹∏(1−δᵢ)⁻¹`。顶点上的 `|δᵢ| ≤ qᵢ` 通过凸组合传递到全域。设 `hⱼ(q) = ∑_{|α|=j} q^α`。逐个指数减一得到 `(j+1)hⱼ₊₁(q) = ∑_{|α|=j} q^α∑ᵢ(αᵢ+1)qᵢ ≤ (j+k)q_max hⱼ(q)`，所以从 `r = 2s+2` 开始，级数尾项受几何公比 `(r+k)q_max/(r+1)` 控制。截断多项式的总次数至多 `2s+1`，其归一化积分与求积值相等。对两边的余项分别用归一化积分的范数 `1` 和求积权重绝对值和控制。再加节点向下取整带来的误差，最后乘单纯形体积并向外取整。 [连续余项](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4e22ecafd8d92998c7f9fc4814cdd9794acfa7e5/lean/Goldbach/DoubleSieve6MassApprox.lean#L87-L103) · [求积误差](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4e22ecafd8d92998c7f9fc4814cdd9794acfa7e5/lean/Goldbach/DoubleSieve6MassApprox.lean#L124-L159) · [整数端点公式](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4e22ecafd8d92998c7f9fc4814cdd9794acfa7e5/lean/Goldbach/DoubleSieve6MassCompute.lean#L88-L105)

**解析桥接的接口。** 对给定 `θ > 29/225`，先选 `29/225 < a < min(θ,1/6)`。`choose_sharp_admissible` 在遍历网格、系数表与子区间之前固定共同参数 `p`。随后把锐截断估计传给两侧的斜坡权，组合五个原始项与两个墙面守卫，得到以 `compact225.margin/8` 为系数的中心化间隙。若某个四分区内的例外集合有至少 `⌈X^a⌉` 个元素，就取相应大小的子集。设 `c` 为间隙系数，`S` 为分支系数绝对值之和，统一用 `c/(S+1)` 作为各分支的误差容限。取有限个规模门槛的最大值后，`cS/(S+1) < c` 给出矛盾。以上核查了接口的量词顺序和最后的不等式。各分支的素数和估计与零点闭包仍待验证。 [共同参数与斜坡权](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4e22ecafd8d92998c7f9fc4814cdd9794acfa7e5/lean/Goldbach/DoubleSieve6Pieces.lean#L13-L45) · [中心化间隙](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4e22ecafd8d92998c7f9fc4814cdd9794acfa7e5/lean/Goldbach/DoubleSieve6Analytic.lean#L15-L48) · [合并分支](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4e22ecafd8d92998c7f9fc4814cdd9794acfa7e5/lean/Goldbach/DoubleSieve6Closing.lean#L23-L78)

**墙面损失。** 扩张后的小盒每个坐标方向宽 `5/J`。若盒子与某张网格墙相交，同盒点在对应坐标子集上的和离阈值至多 `5k/J`。墙涉及非空真子集。若子集含省去的末坐标，利用坐标和为 `1` 改用补集，再沿组内任一自由坐标切片。宽度 `w` 的墙条带在每条切线上的长度至多 `2w`。该坐标图的其余自由坐标都在 `[0,1]`，且倒数密度至多 `9^k`，因此每张墙的质量至多 `9^k·10k/J`。素数型的墙面得分为零。两槽标记质量分别为 `β_L, β_R`，各槽总粗质量为 `U`。取 `A = ∑ᵢ |cᵢ|ℓᵢrᵢ`，其中 `ℓᵢ,rᵢ` 是第 `i` 项两侧分数的绝对值上界。改标签最多损失 `2A(β_L U + Uβ_R)`，两个系数为 `−(1+A)` 的守卫再损失 `(1+A)(β_L U + Uβ_R)`。由条带界，二者的总损失至多某个与 `J` 无关的 `K/J`，可取 `J > max(1,K/allowance)`，从同一个 `1/10^12` 预算扣除。 [小盒与条带](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4e22ecafd8d92998c7f9fc4814cdd9794acfa7e5/lean/Goldbach/DoubleSieve6ProfilesCells.lean#L131-L165) · [切片估计](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4e22ecafd8d92998c7f9fc4814cdd9794acfa7e5/lean/Goldbach/DoubleSieve5ProfilesAuxStrips.lean#L22-L69) · [标记质量](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4e22ecafd8d92998c7f9fc4814cdd9794acfa7e5/lean/Goldbach/DoubleSieve6MeanBoundary.lean#L75-L135) · [守卫与改标签](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4e22ecafd8d92998c7f9fc4814cdd9794acfa7e5/lean/Goldbach/DoubleSieve6ProfilesGuard.lean#L50-L121) · [选择固定网格](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4e22ecafd8d92998c7f9fc4814cdd9794acfa7e5/lean/Goldbach/DoubleSieve6GapModel.lean#L46-L73)

**四分区覆盖。** 取 `x₀=X`、`xᵢ₊₁=xᵢ+⌊xᵢ/4⌋`。四个半开区间 `[xᵢ,xᵢ₊₁)` 连同终点 `{x₄}` 覆盖 `[X,2X]`。对 `X≥10`，迭代 `xᵢ₊₁≥5xᵢ/4−3/4` 得 `x₄≥(625X−1107)/256≥2X`。`X=4,…,9` 时，直接算得 `x₄=8,10,12,15,18,20`。各尺度 `xᵢ≤(5/4)^i X`，因此同一局部计数界可用于全部四个区间，且仅放大常数。 [四分区到倍增区间](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4e22ecafd8d92998c7f9fc4814cdd9794acfa7e5/lean/Goldbach/DoubleSieveClosing.lean#L190-L243)

**零点证明的第二尺度。** 固定 `3<R<4`。对两条误差函数 `E,E'`，输入是 `|E(v)|,|E'(v)| ≤ t·exp(v)`，以及加权矩 `∫₀∞ v^k exp(−3v) E(v) dv` 和 `E'` 的对应矩绝对值均至多 `k!·t/R^k`。取 `k=⌈t²/9⌉`。若 `E(u)−X E'(u)>exp(−t)` 对 `u∈[t,t²]` 恒成立，则在被积函数 `v^k exp(−3v)(E(v)−X E'(v)−exp(−t))` 上加入 `v^k exp(7t−Rv)` 和 `v^k exp(2t−t²−v)`，分别控制区间左、右端之外的负部。两段控制只用 `0≤X≤exp(t)` 和 `t(1+X)+1≤exp(2t)`。以 `k!·exp(−t)/3^(k+1)` 为单位，两项补偿的积分上界分别为 `exp(8t)(3/R)^(k+1)` 和 `exp(3t−t²)3^(k+1)`，误差矩的上界为 `3 exp(3t)(3/R)^k`。三项对 `X` 一致趋于零，与补偿后的被积函数非负矛盾。作者将此窗口用于 `t=10^6 log x`，结合主不等式和厚点比例下界得到单边素数误差估计。这里独立核查的是矩界到选点的推导。矩界的解析输入、上游主不等式及零点判据的其他依赖仍待完成重放。 [矩估计与窗口引理](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4e22ecafd8d92998c7f9fc4814cdd9794acfa7e5/lean/vendor/grh-compact/src/New/Endgame/OneSidedCriterion.lean#L38-L99) · [第二尺度应用](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4e22ecafd8d92998c7f9fc4814cdd9794acfa7e5/lean/vendor/grh-compact/src/New/Main.lean#L147-L167)

- `quantifiers_uniformity` · CAVEAT。计数转换要求 `C` 对 `Y` 一致。桥接先固定分支的共同参数，再统一各分支误差。分支估计及调制估计待复核。
- `log_and_boundary_terms` · CAVEAT。取整和小尺度已核。主解析估计中的对数损失尚待独立复核。
- `sign_and_parity` · CAVEAT。偶数过滤与有序对计数已对读。已从单纯形输入复算质量区间，再用区间和样本重算各区块端点、样本峰值与末端余量，并独立核查分区覆盖所需的几何数据。解析桥接仍待独立复核。
- `effectiveness_clarity` · PASS。转换相对于输入常数显式，主定理不给数值常数。
- `circularity_hidden_assumptions` · CAVEAT。两个已识别的外部输入见 §3–4；主证依赖闭包尚待独立重放。
- `scaling_edge_cases` · PASS。此结论限计数转换及其整数取整。
- `citation_and_errata` · CAVEAT。固定正文及代码版本，调制一致性的引用仅随正文论证提纲记录。
- `empirical_or_formal_check` · CAVEAT。计数引理已通过独立 Lean 编译、公理报告及新内核重放（16,472 个依赖声明）。主定理完整依赖闭包仍在构建。

## 7. L3 正文与源码获取指引

- [Hexagon 2611.01394v1 正文](https://hexagonmath.org/pdf/2611.01394v1) · [Zenodo 正文、详细证明附件及 TeX](https://doi.org/10.5281/zenodo.24664004)
- [Lean 代码版本归档](https://doi.org/10.5281/zenodo.24657047) · [对应 Git 提交](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/tree/4e22ecafd8d92998c7f9fc4814cdd9794acfa7e5)
