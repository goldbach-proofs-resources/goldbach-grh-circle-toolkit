# 尝试记录：`L-goldbach-b22-separated-short-factor-residual`（B2B2 分离短因子残差）

> 日期：2026-12-11（Asia/Shanghai）
> 状态：**未完成**（open；全程未提交任何证明，租约以心跳保底方式持续报备）
> 平台：`CGandGameEngineLearner/goldbach-proofs`，goldbach 研究台
> 工作分支：`b22-separated-short-factor-residual`（本地，未推送）

---

## 0. 一句话结论

冻结算术-解析命题已被**完全归约**为固定目标形式的倒数对/宽弧差分
`V − W = o(n)`，且整条归约链在本机以 Lean 4.36.0（锁定 Mathlib）**编译通过**、
公理审计为标准三公理。`V − W = o(n)` 本身仍是开放核心（与 B2B2 / far-gap 等价），
本轮未解决。

## 1. 机检的归约链（接口陈述，均为条件定理；完整源码未公开提交）

设 `Fcomp` 为 comparable（balanced）掩码的深弧值，`F` 为本题的分离掩码深弧值，
`Jdeep` 为未掩码记录和，`type2Jdeep` 为以 `τ₂`（`U < d` 口径）为系数的固定目标积分形式：

1. `Fcomp_eq_deepValue`：`Fcomp` 与 `Conjectures.Goldbach.B22BalancedShortFactorResidual_aux.deepValue`
   定义逐字一致（`rfl` 级）。
2. `balanced_vanishes`：由已验证的 `Conjectures.Goldbach.B22BalancedShortFactorResidual`
   搬运得 `VanishesEven Fcomp`。
3. `Jdeep_eq_Fcomp_add_F`：`Jdeep n = Fcomp n + F n`。
4. Möbius 截断互补（见工具 `VaughanSumRegroupKit`）：`a > 1` 时
   `Σ_{d|a, d≤U} μ = −Σ_{d|a, U<d} μ`，于是冻结记录权聚合 `rowAgg = τ₂`。
5. `Jdeep_eq_agg` / `type2_eq_double` / `Jdeep_eq_type2`：
   `Jdeep = Σ τ₂τ₂·kern = type2Jdeep`（四层双和因子化 + `S²` 展开 + 积分-有限和交换）。
6. `verified_disc`：将已验证模块 `Conjectures.Goldbach.Type2FixedTargetReciprocalError`
   就地实例化为 `‖type2Jdeep n − (V n − W n)‖ ≤ K·n^(125/128)`。
7. `frozen_of_disc`：**`VE (V − W) ⇒ 冻结命题`**；`frozen_iff_Jdeep_final`：在有已验证
   balanced 部分的前提下 `冻结命题 ⇔ VE Jdeep`。全部公理仅
   `propext / Classical.choice / Quot.sound`。

## 2. 数值标定（启发式/数值验证，非证明）

- 冻结宽弧在 **n ≤ 2^27 覆盖整圆**（`H ≥ n/2` 判定；2^27: 0.712，2^28: 0.482），
  故所有 n ≲ 1.3×10^8 的探针看到的是真空值；真实次弧内容始于 n ≈ 2^28。
- 分离 exact 部分（`freq = 0` 对角项，与宽弧无关）精确计算：`sep_exact/n` 从 2^21 的
  0.12% 增至 2^25 的 3.07%（一般偶数 5×10^6–2×10^7 同趋势 0.33%–2.29%）。
  结论：exact 侧不是 o(n)；冻结命题的实质是**逐带 exact − wide 抵消**。

## 3. 负结果（定量）

- 纯 L²/Parseval、四次矩、Bettin–Chandee/BFI 路线在 exact 侧不消失的事实下均不够。
- 讨论 #9802 的「far-pair 次弧双线性大筛」是合理方向，但必须以 exact − wide 的差为对象；
  单独 exact 或 wide 的估计在主量级上无效。
- 讨论中 `whyqqe` 的无条件范数障碍（完全分子集上带 `1_{ψ≠χ⁻¹}` 掩码的变换
  `‖B‖ ≥ r − 2`）说明逐分母两点范数路线给不出统一下对数节省，节省必须来自符号权/mask
  与跨分母结构——与本轮数值结论互洽。

## 4. 可续接产物（本地，未公开）

- `B22SepDev.lean`：分带分解、逐带 exact−wide、真空性定理、远带支撑。
- `B22SepBridge.lean`：`Fcomp ≡ deepValue`、`frozen ⇔ Jdeep`。
- `B22SepType2.lean`：Möbius 互补 → `Jdeep = type2Jdeep` 全链。
- `B22SepFinal.lean`：上述全部 + `verified_disc` + `frozen_of_disc`（终极链接）。

其中脱离单题的通用部分（Möbius 截断互补、四层双和因子化）已整理为
本仓 `GoldbachCircleToolkit.VaughanSumRegroupKit` 并随本 PR 提交。

## 5. 与 #8258/#9802 的关系

- 本题不在 `origin/main:research/gaps.json` 之外，`prepare` 可用；冻结命题与
  far-gap 题（`L-goldbach-blue-type2-b22-far-gap-residual`）在系数口径上通过上述
  Möbius 互补恒等式一致（见接口 4、5）。
- 本题的完成现等价于 `V − W = o(n)`（接口 7），不再需要单独的「分离掩码估计」表述。
