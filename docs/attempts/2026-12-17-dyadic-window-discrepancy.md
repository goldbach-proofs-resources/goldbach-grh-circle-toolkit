---
task: L-triangle-log-saving-a04b
outcome: blocked
route: 离散方波、前缀误差稳定性与稀疏抽样
blocker: 同一序列在许多二幂尺度上能同时产生正的反射相关
kits: WindowDiscrepancyKit
---

# 窗口的平方根抵消与素对上界还缺什么

下面构造的序列在任一区间上都有平方根级的抵消，且能稀疏化为对数权重。稀疏化后，每个固定模数的互素剩余类都有预期的主项，平移配对和反射配对也都有奇异级数型的上界。沿一列端点，**即使先把各层带符号相加，和仍达到 $n\log^3 n$ 的量级**。

这里考察的是一般序列。没有构造真正的素数或满足特定零点条件的 ζ 函数，也没有得到关于冯·曼戈尔特函数的反例。本文只排除完全依赖下述估计的推法。背景见[中心化三角和手稿](2026-12-16-triangle-log-saving-v1.md)。其中的[连续障碍模型](2026-12-16-triangle-log-saving-v1/barrier_theorem.md)讨论的是另一组假设。

## 1. 两种计算同一层的方式

设 $z$ 为正整数上的实序列，$F(x)=\sum_{1\le t\le x}z(t)$，负下标一律补零。令

$$
 R_z(s)=\sum_{a,b\ge1,\ a+b=s}z(a)z(b),\qquad
 D_hF(x)=F(x)-F(x-h).
$$

对整数 $1\le h$、$2h\le n$ 定义

$$
 L_z(n,h)=\frac{1}{2h}\sum_{0\le u,v<h} R_z(n-u-v)
         =\frac{1}{2h}\sum_{1\le x<n}D_hF(x)D_hF(n-x).
$$

第二个等号只需展开并令 $a=x-u,\ b=n-x-v$。若 $S(n)=\sum_{s\le n}R_z(s)$，则把第一个式子对 $v$ 求和，得到 $S$ 在 $n$ 结束的后 $h$ 项均值与后 $2h$ 项均值之差。参见[手稿的有限恒等式](2026-12-16-triangle-log-saving-v1/edge_layers.md)。下文取自然对数。用 $\mathcal H_n$ 表示 $\log n<h\le\sqrt n$ 且 $2h\le n$ 的正二幂窗长。这里包括 $2^0$。

## 2. 有界序列与统一的窗口估计

对**每个**整数 $m\ge20$，取 $B=2^{4m}$。各块 $(B,2B]$ 不相交。对 $H=2^j,\ m\le j\le 2m$，令周期为 $2H$ 的 $f_H$ 在剩余类 $1,\ldots,H$ 取 $1$，其余取 $-1$。设

$$
 g_H(t)=f_H(t-H/4),\qquad
 z(B+t)=P_B(t)=(\log B)\sum_{j=m}^{2m}\frac{g_{2^j}(t)}{\sqrt{2^j}},
 \quad 1\le t\le B.
$$

块外令 $z=0$。以下 $P_B$ 在所有整数上按上式周期延拓。因 $(2+\sqrt2)(\log B)2^{-m/2}<1$ 且趋于零，故 $|z|\le1$ 且 $z(t)=o(1)$。各块都由整周期组成，块和为零。

长度 $r$ 的任一区间中，单个方波之和的绝对值至多为 $\min(r,H)$。按 $H\le r$ 和 $H>r$ 分开，两段几何和给出

$$
 \sum_H\frac{\min(r,H)}{\sqrt H}\le2(2+\sqrt2)\sqrt r .
$$

区间至多有两个不完整的块。对右端点 $x$ 因此有
$|D_rF(x)|\le 14\sqrt r\log(2+x)$。再利用 $H\le\sqrt B$，还得到
$|D_rF(x)|\ll x^{1/4}\log(2+x)$，这个界与 $r$ 无关。
由反射公式，每层的绝对值至多为 $O(n\log^2 n)$。

## 3. 相移为什么能使各层同号

取 $n=3B$。对 $h\in\mathcal H_n$，写 $k=u+v$。在 $a+b=3B-k$ 中，只有当前块内的配对能贡献。此前各块的整数均不超过 $B/8$，而 $3B-2\sqrt{3B}>2B+B/8$，下一块从 $16B+1$ 开始。因此

$$
 R_z(3B-k)=\sum_{t=1}^{B-k-1}P_B(t)P_B(-t-k).
$$

将上限补足至 $B$，误差至多为 $k+1$。代回 $L_z$ 后每层误差至多为 $h^2/2$，总误差至多为 $2n/3=2B$。

完整周期上，两个不同尺度的交叉项为零。把求和变量平移较大的半周期，较小方波保持不变，较大方波变号。同尺度令 $q=k+1$，利用 $f_H(1-t)=-f_H(t)$ 及相差 $d$ 的两个方波在每周期恰有 $2\,\mathrm{dist}(d,2H\mathbb Z)$ 处异号，得到

$$
 C_H(q)=\frac1{2H}\sum_{t=1}^{2H}g_H(t)g_H(-t-k)
       =-1+\frac2H\,\mathrm{dist}(q+H/2,2H\mathbb Z).
$$

考虑 $\sum_{0\le u,v<h} C_H(1+u+v)$。

- $h\ge2H$ 时，对 $u$ 求和便覆盖整周期，和为零。
- $h=H$ 时，$(u,v)\mapsto(H-1-u,H-1-v)$ 把 $q$ 变成 $2H-q$，两值相消。
- $h\le H/2$ 时，$1\le q<H$，故 $C_H(q)=2\min(q,H-q)/H\ge0$。

特别地，$h=H/2$ 时有

$$
 \sum_{u,v<h} C_H(1+u+v)
 =\frac{h^2+2\sum_{j=1}^{h-1} j^2}{h}
 =\frac{2h^2+1}{3}.
$$

每个 $H/2$ 都落在 $\mathcal H_{3B}$ 中，甚至大于 $\log^2(3B)$。乘回 $B(\log B)^2/(2hH)$，每个尺度至少贡献 $B(\log B)^2/6$。从而

$$
 \sum_{h\in\mathcal H_{3B}} L_z(3B,h)
 \ge \frac{m+1}{6} B(\log B)^2-2B.
$$

只保留 $\log^2 n<h\le\sqrt n$ 的层时同样成立。因 $m=(\log B)/(4\log 2)$，右侧具有 $n\log^3 n$ 的量级。

## 4. 稀疏化的代价

固定 $n\ge1$，仅考虑 $2h\le n$ 的正二幂窗长。设 $G$ 是另一个累计函数，$\max_{0\le t\le n}|G(t)-F(t)|\le D$。在某一层若 $|D_hF(t)|\le A$，则单个反射乘积变化至多 $4D(A+D)$。若所有选中层有 $|D_hF(t)|\le K\sqrt h$ 且 $\sqrt h\ge r>0$，对任意这样的二幂子集 $\mathcal H$ 有

$$
 \sum_{h\in\mathcal H}|L_{G'}(n,h)-L_{F'}(n,h)|
 \le \frac{8(n-1)D}{r}\left(K+\frac Dr\right).
$$

这里撇号表示相邻整数的一阶差分，取 $F(0)=G(0)=0$。用到的几何和是 $\sum_{h\in\mathcal H} r/\sqrt h\le4$。[Lean 模块](../../lean/GoldbachCircleToolkit/WindowDiscrepancyKit.lean)给出上述误差界，[示例](../../lean/Examples/WindowDiscrepancyKitDemo.lean)将其用于带符号下界。取 $K,D=O(\log n)$、$r=\sqrt{\log n}$，总损失为 $O(n\log^{3/2}n)$。

## 5. 每格选一个数，改为对数权重

令 $a(t)=1+z(t)\ge0$，从充分大的固定整数 $T_0$ 出发。令 $T_j$ 是首个大于 $T_{j-1}$ 且满足

$$
 \sum_{T_0<t\le T_j} a(t)\ \ge
 \sum_{1\le i<j}\log T_i+\log T_j
$$

的整数。因 $a(t)=1+o(1)$，这样的整数存在。记两边之差为 $e_j$，令 $e_0=0$。由首次达到条件和 $a(t)\le2$ 得 $0\le e_j<2$，于是每格 $I_j=(T_{j-1},T_j]$ 的长度满足

$$
 \ell_j\sim \log T_j,\qquad
 \sum_{t\in I_j}a(t)=\log T_j+e_j-e_{j-1}.
$$

在各格独立选一个整数 $\beta_j$，令 $b(\beta_j)=\log\beta_j$，其余地方 $b(t)=0$。无论如何选，完整各格的累计舍入损失满足

$$
 0\le \sum_{j\le J}\log(T_j/\beta_j)\le\log(T_J/T_0).
$$

未完的一格贡献 $O(\log(2+x))$，而初段固定。故 $G(x)=\sum_{t\le x}(b(t)-1)$ 满足 $|G(x)-F(x)|\ll\log(2+x)$。第 4 节保证第 3 节的三对数增长在 $b-1$ 上保留。同时对所有 $1\le h\le n$ 和 $0\le x\le n$ 有

$$
 |D_hG(x)|\ll\min(\sqrt h,n^{1/4})\log(2+n)
 \ll\sqrt h\log(2n/h).
$$

最后一步按 $h\le n^{3/4}$ 与其补集分开即可。特别地，前向或后向的窗口平方和均满足二对数型上界，前向时把右端点范围扩大到 $2n$。

### 固定模数

取满足 $Q_j=k_j!\le(\log T_j)^{1/3}$ 的最大阶乘。先从模 $Q_j$ 的可逆剩余类中等概率选一个，再从格内该类的整数中等概率选一个。由 $\ell_j/Q_j\to\infty$，可选到整数。各格的两步选择相互独立于其他格。增大 $T_0$ 使 $2\mid Q_j$ 对每格都成立，因此所有选点均为奇数。

固定 $q$ 后最终总有 $q\mid Q_j$。可逆类在模 $q$ 下均匀投影，因此若 $(c,q)=1$，格内选点属于 $c\bmod q$ 的概率恰为 $1/\varphi(q)$。将 $\log\beta_j$ 换成 $\log T_j$ 的累计误差对每种选择都是 $O(\log N)$。由格的构造和第 2 节的长窗估计，取期望可得

$$
 \mathbb E \sum_{t\le N,\ t\equiv c\bmod q}b(t)
 =\frac{N}{\varphi(q)}+O_q(N^{1/4}\log N).
$$

几乎必然，对每个固定 $q$ 和每个可逆类同时有
$\sum_{t\le N,\ t\equiv c\bmod q} b(t)=N/\varphi(q)+O_q(\sqrt N\log N)$。
非可逆类仅含有限个选点。下面与配对误差一起说明概率估计。

### 两类配对

当 $1\le d\le N$ 时，分别取 $v(t)=t+d$ 和 $v(t)=d-t$。只对 $1\le t,v(t)\le N$ 求和，记相应的有效长度为 $M=N-d$ 或 $M=d-1$。若 $d$ 为奇数，配对权重为零。对正偶数定义

$$
 \mathfrak S(d)=\prod_p\frac{1-\nu_p(d)/p}{(1-1/p)^2},
 \qquad \nu_p(d)=
 \begin{cases}1 &p\mid d,\\2 &p\nmid d.\end{cases}
$$

几乎必然，两种配对对所有正偶数 $d\le N$ 一致满足

$$
 \sum_{1\le t\le N,\ 1\le v(t)\le N} b(t)b(v(t))
 \le (1+o(1))\mathfrak S(d)\,M+o(N).
$$

加法误差以 $N$ 为基准，故在 $M$ 很小时这里不主张相对误差趋零。

令 $L=\log N$，舍去任一端点小于 $U=\lceil N/L^4\rceil$ 的配对，至多损失 $2UL^2=o(N)$。其余格的 $T_j$ 在 $[U,2N]$ 内。由于 $(\log (2N)/\log U)^{1/3}\to1$，只可能出现至多两个相邻的阶乘模数。格内均匀地有

$$
 \mathbb E b(t)=(1+o(1))w_{Q_j}(t),\qquad
 w_Q(t)=\frac Q{\varphi(Q)}\,\mathbf 1_{(t,Q)=1}.
$$

这由每类候选数为 $\ell_j/Q_j+O(1)$ 及 $\ell_j\sim\log T_j$ 得到。不同格独立，同一格的不同整数乘积为零，反射对角 $t=v$ 至多贡献 $L^2$。

按 $t,v$ 两端所用模数分成至多三段连续区间。每段固定 $Q=k!,Q'=k'!$。对周期 $\max(Q,Q')$，中国剩余定理给出
$w_Q(t)w_{Q'}(v)$ 的平均值恰为 $\mathfrak S(d)$ 中 $p\le k_*=\min(k,k')$ 的部分积。只在一个模数中出现的素因子对平均值贡献 $1$。不完整周期损失至多 $\max(Q,Q')^3=O(L)$。每个未取的因子都至少为 $1-1/(p-1)^2$，故其乘积不小于
$\prod_{a=k_*}^{\infty}(1-1/a^2)=(k_*-1)/k_*$。
于是部分积至多为 $(1+o(1))\mathfrak S(d)$，一致于 $d$。这就证明了期望的所需上界。

### 一次选择同时满足全部估计

对统计量及其相反数分别应用 [McDiarmid 有界差不等式](https://www.cs.columbia.edu/~djhsu/coms4773-s24/lectures/mcdiarmid.pdf#page=1)。若改变第 $j$ 格使统计量的变化量至多为 $c_j$，偏离期望至少 $u$ 的概率至多为 $2\exp(-2u^2/\sum c_j^2)$。这是对逐格揭示的条件期望用 Hoeffding 引理所得，条件增量的取值区间长度至多 $c_j$。

- 固定剩余类时，相关格数为 $O(N/\log N)$，因为 $\sqrt N$ 以后每格长度至少是 $\log N$ 的固定正比例。取 $c_j=\log N$，$u=C\sqrt N\log N$，充分大的 $C$ 使概率对 $N$ 可求和。再对固定模数和剩余类取可数交。
- 配对时，一个位置作为第一或第二坐标各至多出现一次。改变一格只改两个位置，可以取 $c_j=4\log^2 N$。相关格数至多 $N$。取 $u=N^{3/4}$，对两种配对和全部 $d$ 作并集，失败概率至多为 $4N\exp(-\sqrt N/(8\log^4 N))$，对 $N$ 可求和。

由第一 Borel–Cantelli 引理，这些结论在同一个样本上同时成立。第 3 节的下界扣除第 4 节的 $O(n\log^{3/2}n)$ 损失后，对每种选择得到的 $b-1$ 都成立，所以得到的是一条固定的稀疏序列。

## 6. 复核范围

[整数复核程序](2026-12-17-dyadic-window-discrepancy/wave_check.py) 只依赖 Python 标准库。在仓库根目录运行

```bash
python -O docs/attempts/2026-12-17-dyadic-window-discrepancy/wave_check.py
```

程序在 $H=4,8,\ldots,256$ 检查了所有周期对和全部相移，并检查 $h=1,2,\ldots,512$ 中的二幂窗长。另取从 $m=2$ 起的缩小模型，在 $m=2,3$ 直接计算三角和均值之差，核对周期主项与边界损失。用公共因子 $2^m/(4\log 2)$ 缩放序列，全部运算在 $\mathbb Z[\sqrt 2]$ 中进行。这些小块只验证恒等式和截断，不检验大块的单位幅度界或渐近结论。

## 7. 结论的边界

抽样只要求候选数与当格的阶乘模数互素，候选中允许有合数。构造没有要求冯·曼戈尔特函数的乘法恒等式、完整的素数幂结构或真实零点信息。仅靠逐窗平方根界、固定模数分布和上述单侧配对估计，尚不能限制不同层的正贡献同时出现。完整构造与概率论证为数学研究稿，Lean 核验范围仅包括第 4 节的稳定性与应用示例。参见[归属和核验范围](../attribution.d/2026-12-17-dyadic-window-discrepancy.md)。
