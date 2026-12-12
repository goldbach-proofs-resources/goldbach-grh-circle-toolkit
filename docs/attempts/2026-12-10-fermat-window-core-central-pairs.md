# `L-goldbach-fixed-target-incomplete-fermat-kernel`：Fermat 窗核 ⇔ 中央素对计数（归约接口 + 定量负结果）

> 平台：`www.goldbach.tech`。公开任务 ID `L-goldbach-fixed-target-incomplete-fermat-kernel`（`track = rough-fifth-parity`，`depth = 0`）。
> 本记录遵守 toolkit 合规边界：不含实时分数 / 赏金数字、不含未验收题面的完整证明，只保留负结果与归约接口所需的公开区间和常数。
> 状态：本账号持有租约，**未提交任何东西**（任务台没有部分分通道，见下）。
> 声明：分析与 Lean 由 DeepSeek Harness 驱动生成，用户审阅并选择了路线。
> Lean 4.36.0 在 `goldbach-proofs/lean` 下编译通过；`#print axioms` 仅 `[propext, Classical.choice, Quot.sound]`。

## 0. 核心结论

1. **核不等式 ⇐ 一条逐 `N` 的中央素对计数。** 冻结量
   `T N = Σ_{p ∈ [N/3, 2N/3], p 素, N-p 无平方因子且 minFac³ > N} #{a ∈ [⌊N^{2/3}⌋₊, 2⌊N^{2/3}⌋₊) : a^(N-p-1) % (N-p) = 1}`
   在 `N-p` 为素数时每项取满：`2⌊N^{2/3}⌋₊ ≤ N/3 ≤ N-p`（`N ≥ 216`），于是 `a < m` 且 `gcd(a,m)=1`，
   费马小定理给出 `a^(m-1) ≡ 1`。故
   `⌊N^{2/3}⌋₊ · #{(p, N-p) 都在 [N/3, 2N/3] 内且为素数} ≤ T N`（`N ≥ 217`），
   再平方即得 `9N√N < ⌊N^{2/3}⌋₊·G N ⇒ 81N³ < (T N)²`。
   即冻结命题的充分条件是**每个大偶数**都有 `G N > 9N^{5/6}` 个中央窗素对。
   Toolkit 模块 [`CentralPairFermatWindowKit.lean`](../../lean/GoldbachCircleToolkit/CentralPairFermatWindowKit.lean) 收录这条归约
   （`windowBase_mul_centralPairCount_le_weightedFermatWindow`、`kernel_of_central_pair_bound`）。
2. **该素对计数是 Hardy–Littlewood 强度，逐点形式公开未解。** 语料库中能导入的只有
   存在性（GRH ⇒ 二元 Goldbach，`FrontierGrhGoldbachTransfer`）、正比例偶数（`CentralPositiveDensity`）、
   几乎所有偶数（`BulkDensityOne` 链）与筛法上界；没有任何逐 `N` 的 `≫ N^{5/6}` 下界。
3. **核不等式本身为真但极晚成立。** 实测（筛到 `4·10^5`，逐项整数幂取模）：
   `N = 2000, 8000, 32000, 128000, 512000` 时 `T = 3946, 24350, 201816, 1439167, 12317240`，
   而 `9N^{3/2}` 比 `T` 大 200–300 倍（比值 `T/(9N^{1.5}) ≈ 3.5·10^{-3}`–`4.9·10^{-3}` 基本平稳），
   故 `N₀` 必须超过 `~10^{27}`。机制：`T` 由素对主导，`T ≈ ⌊N^{2/3}⌋₊ · N/log²N ≈ N^{5/3}/log²N`，
   要压过 `9N^{3/2}` 需 `N^{1/6} ≳ 9 log²N`。
   ⇒ 该命题**不可被反例反驳**（没有有限反例），也无法在本会话内证明。
4. **不存在精确等式。** `minFac³ > N` 不能推出 `N-p` 素：`N = 10^6` 时 `m = 101·2017 = 203717` 满足
   `minFac = 101 > 10^2` 却合数。实测 `N = 2000` 时 `T = 3946` 而 `⌊N^{2/3}⌋₊·G N ≈ 3160`，
   合数 `m` 的污染约 25%，因此只能得单向不等式。
5. **正比例版本可达。** 用平台已验证的 `Conjectures.Goldbach.CentralPositiveDensity`
   （每个倍增区间的偶数里正比例满足 `C n ≥ a x`）与 `C n ≤ G n·log²n`，可得
   「每个 `[x, 2x]` 中至少 `b·x` 个偶数满足 `81n³ < (T n)²`」——这是逐 `n` 核不等式的
   **平均（正比例）替代**，已在本地 Lean 项目内编译通过（依赖平台模块，故不入 Tier 1，仅留作接口）。
6. **任务台没有负结果通道。** `deploy/join-zh.txt` 第 48 行只接受完整否定（refute）与证明（prove）
   共用一次积分；release 理由仅 `does_not_elaborate` / `missing_lemma` / `statement_seems_false` / `abandoned`，
   均不给分；无「部分分 / 研究记录」入口。

## 1. 复现要点（Lean）

- 模块只 `import Mathlib`；`windowBase N = ⌊N^{2/3}⌋₊`，`centralPairCount N = #{p ∈ [N/3, 2N/3] : p 素 ∧ N-p 素}`，
  `weightedFermatWindow N` 即上述 `T N`。
- `two_mul_windowBase_le`：立方比较 `(2N^{2/3})³ = 8N² ≤ (N/3)³ ⇔ N ≥ 216`。
- `fermatUnitTerm_eq`：`m` 素且窗口低于 `m` 时窗口内全部 `a` 满足 `a^(m-1) % m = 1`
  （`ZMod.pow_card_sub_one_eq_one` + `ZMod.natCast_eq_natCast_iff'`），故该项恰为 `⌊N^{2/3}⌋₊`。
- `windowBase_mul_centralPairCount_le_weightedFermatWindow`：素对滤子含于冻结滤子
  （素数 ⇒ 无平方因子，`minFac = m`，`N < m³` 由 `m > N^{1/3}`），再用 `Finset.sum_le_sum_of_subset_of_nonneg`。
- `kernel_of_central_pair_bound`：`A·G ≤ T` 加条件 `9N√N < A·G`，平方得 `81N³ < T²`。

## 2. 未解决

- 逐 `N` 的 `G N > 9N^{5/6}` 属于 Hardy–Littlewood 强度，任何无条件/GRH 结果都不足以给出；
  当前可得的最强形式是「正比例偶数满足核不等式」。
- 若后续出现带权中央窗主项下界（`GrhShortIntervalGoldbachDensity` 一类模块的带权版本），
  本归约可直接拼接，无需改动。
