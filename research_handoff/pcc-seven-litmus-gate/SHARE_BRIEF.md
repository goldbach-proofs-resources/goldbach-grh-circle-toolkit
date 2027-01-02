# PCC 奇偶墙“7 关门禁”快速筛查工具箱 v3.0（一页分享版）

在纯 $\zeta$-RH（不引入 GRH）下攻关黎曼 $\zeta$ 函数零点对关联猜想（Montgomery PCC，$\alpha > 1$）、打穿 **Selberg 奇偶墙** 并消除**连续奇异谱 $\nu_{\rm s}([1,1.02])=0$** 与边界原子 $m_*=0$ 的过程中，绝大多数看似精巧的解析或随机模型方案，最终都会撞上奇偶障壁、信息守恒回传墙或假背景噪声。

本工具箱（`pcc-seven-litmus-gate` **v3.0**，属本仓 Tier-3 `research_handoff/` 预检与证伪工具，非 Lean 认证核心）将多轮独立复核的实战排雷经验浓缩为一套 **2 分钟纸面安检 + 2 秒命令行 X 光跑分** 的前置门禁。完整结构障碍说明见 [`PCC_PARITY_WALL_AND_SEVEN_LITMUS_GATE.md`](../../docs/research/PCC_PARITY_WALL_AND_SEVEN_LITMUS_GATE.md)。

---

### v3.0 核心升级

1. **G4+ 超临界全纯压缩硬门禁（$\mathcal H_1 = \mathcal H_\infty$）**
   - 在纯 $\zeta$-RH 下，所有 $u > 1$ 的正频解析乘积（含连续部分及任意固定混合乘数 $Z_i$）均可**不经共轭**、以显式 $O(\|w\|_\infty/\sqrt n)$ 二次代价压回严格短于 $1$ 的解析多项式闭包 $\mathcal H_1$，且误差谱绝对连续、逐层保留全部奇异投影。
   - **双向斩杀**：反向直接排除“在 $u>1$ 外挂独立高频噪声”的假模型；正向自动标红“只做低频可测恢复、却没给 $u\ge 1$ 新联合内积”的空转路线。
2. **G2+ 四块防空转底线（总长 $\le 1.03$）**
   - 四块矩泛函基线说明：仅在总长 $\le 1.03$ 内叠加跨 1 抵消、截断压缩与单根取样正性，仍拦不住非零奇异测度与 $-1/2$ 异奇偶交叉。因此**凡锁死在 $\le 1.03$ 且只用单根二次正性的正向提案，直接一票否决**。
3. **G1+/G3+ 超临界光滑反射检验（$d_* \in (1.1766, 1.1978)$）**
   - 将四块模型推过精确临界 $d_* = 1 + 2\tau_- - \lambda_+ \in (1.1766, 1.1978)$ 后，固定光滑测试下的真实反射恒等式 $|F_\epsilon| = |G_\epsilon|$ 直接击穿原样正平方延长，逼迫任何高次有符号修补直面总 Gram 正定性与多根正性（$k \ge 2$）。
4. **G6+ 奇偶墙本质优先护栏**
   - 明确将“推进奇偶墙/连续奇异谱本质机制”与“刷局部上界小数点”分开；无新结构突破的纯常数微调一律标 `DEFER`。

---

## v3.0 七道硬门禁一览

| 门禁 | 名称 | 一句话硬判据（不过关立刻重设计） |
|---|---|---|
| **G1+** | **Beurling + 模一炸弹 + 光滑反射** | 换成 Beurling 广义素数或模一微扰 $a_p\to 1$ 时必须有精确步骤报错；反向模型越过 $d_*\approx 1.18$ 必须过光滑反射 $|F_\epsilon|=|G_\epsilon|$。 |
| **G2+** | **Selberg 奇偶 + 四块（$\le 1.03$）底线** | 翻号 $\Lambda\mapsto -\Lambda$、换随机半素数或只留上界筛必须崩溃；正向提案必须说明凭什么跳出总长 $\le 1.03$ 单根四块底线（总长 $>1.03$ / 多根 $k\ge 2$ / 真实奇偶相消）。 |
| **G3+** | **格点零点炸弹 + 反射链** | 代入等距格点 $\gamma_k=2\pi k/\log T$（$\alpha=1,2,3,\dots$ 共振）看矛盾机制；检查高次有符号修补在连续反射与总 Gram 正定性下是否崩塌。 |
| **G4+** | **黑盒转接头 + $\mathcal H_1=\mathcal H_\infty$ 全纯压缩** | 换同 $L^2$ 黑盒或 $a_p\to 1$ 必须失效；反向模型在 $u>1$ 不得有 $\mathrm{dist}(W_+,\mathcal H_1)>0$ 的独立噪声；正向提案不能止步于“可压缩”而不给新联合内积。 |
| **G5** | **函数域透视镜（$\mathbb F_q[t]$）** | 翻译到已有严格解的 $\mathbb F_q[t]$ 短区间方差（Keating–Rudnick），指出其在单值群 / 上同调 / 全局正性上的对应来源。 |
| **G6+** | **GUE/HL 先知尺 + 反常数内卷护栏** | 先算真实预期符号与主项抵消，严禁过早取绝对值；纯刷上界小数点、不碰奇偶墙与连续奇异谱本质的方案直接 `DEFER`。 |
| **G7** | **真素数 5 秒验尸** | 用真素数与平方自由异号列实测小分母优弧漏风（$q=2,3,4,6$ 的 $O(1)$ 峰值），杜绝“平滑函数幻觉”。 |

---

## 一键运行（需要 Python 3.10+ 与 NumPy）

从仓库根目录运行，一行命令约 2 秒完成全套 v3.0 体检：

```bash
python research_handoff/pcc-seven-litmus-gate/pcc_xray.py demo
```

常用单项 X 光命令：

```bash
# G4+ 超临界全纯压缩二进壳 O(1/n) 检验
python research_handoff/pcc-seven-litmus-gate/pcc_xray.py holomorphic-compress --ns 4,16,64

# G1+/G2+/G3+ 四块反射阈值 D_*=R+N-2Q 与 C^∞ 光滑冲突
python research_handoff/pcc-seven-litmus-gate/pcc_xray.py fourblock-reflect --taumin 0.5983 --lmax 1.02

# G1+/G4+ 模一微扰炸弹与 G1/G2/G6/G7 素数对核扫描
python research_handoff/pcc-seven-litmus-gate/pcc_xray.py unimodular-bomb --T 800 --H 100 --b 0.1
python research_handoff/pcc-seven-litmus-gate/pcc_xray.py kernel --name haar116 --T 400 --H 50
python research_handoff/pcc-seven-litmus-gate/pcc_xray.py major-arcs --mode primes --shifts 2,4,6 --maxq 6
```

完整校准表与可复制的 v3.0 预检打分卡见 [`SEVEN_LITMUS_GATE.md`](./SEVEN_LITMUS_GATE.md)，CLI 与 API 文档见 [`README.md`](./README.md)。
