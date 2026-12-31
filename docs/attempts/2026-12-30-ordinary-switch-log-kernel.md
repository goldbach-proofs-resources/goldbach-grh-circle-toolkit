---
task: L-goldbach-alpoge-liu-chen-ordinary-switch-continuous-kernel
outcome: partial
route: "固定积变量后以 u = log x 换元，内层化为部分分式积分并验证系数精确抵消；核单调性用 log t ≤ t-1 初等收口；剩余为无界域可积性、Tonelli 换序与测度换元形式化。"
blocker: "工程缺口在无界集 Ici T 上含分母 log x·log y 的可积性证明、非负紧支撑下的 Tonelli 换序与区间换元边界，而非积分公式本身；纸面推导，未做形式化编译。"
kits: []
barriers: ["integrability-on-Ici", "tonelli-fubini", "change-of-variables"]
---

# 普通开关连续核：内层对数积分的精确抵消与单调性初等证明

## 任务与状态

- 公开任务：`L-goldbach-alpoge-liu-chen-ordinary-switch-continuous-kernel`（公开简介说明为重述 Yilin Liu 的相关解析笔记中的核估计步骤）。
- 状态为纸面归约，未进行 Lean 形式化。

## 数学陈述概述

令核函数 $J(a,b)$ 在 $2a<b$ 时取 $\frac{1}{b}\log\frac{b-a}{a}$，否则取 $0$。任务对满足 $0<N,q$、$1<T$、$0<B$ 的正参数以及连续非负且支撑在 $[0,B]$ 内的实函数 $W$，断言两个结论的合取：

1. $\frac12 \int_{x\ge T}\int_{y\ge T} \frac{W(qxy/N)}{\log x\,\log y}\,dy\,dx$ 等于 $\frac{N}{q}\int_{v>0} W(v)\,J(\log T,\log(Nv/q))\,dv$（外层与内层积分域分别为 `Set.Ici T` 与 `Set.Ioi 0`）；
2. 单变量函数 $b\mapsto J(\log T,b)$ 在区间 $[2\log T,\,3\log T]$ 上单调不减（`MonotoneOn`）。

## 纸面已核对的部分

### 1. 内层部分分式积分与系数精确抵消

记 $a=\log T>0$（因 $T>1$）。在对数坐标下，$x$ 与 $y$ 满足 $\log x+\log y=\log(Nv/q)=:b$（其中 $v=qxy/N$）。令 $u=\log x$，则 $\log y=b-u$，条件 $x\ge T$ 与 $y\ge T$ 把 $u$ 限制在 $[a,\,b-a]$（区间非空要求 $b\ge 2a$，而 $J$ 的非零分支严格取 $b>2a$）。相应的 1 维内层对数分母积分公式为

$$\int_{a}^{b-a}\frac{du}{u(b-u)} = \frac1b\int_a^{b-a}\left(\frac1u+\frac1{b-u}\right)du = \frac{1}{b}\left[\log\frac{u}{b-u}\right]_{u=a}^{u=b-a} = \frac{2}{b}\log\frac{b-a}{a}.$$

当 $b\le 2a$ 时可行区间 $[a,b-a]$ 为空（或退化端点），内层积分为 $0$，与 $J(a,b)=0$ 一致。配合 $v=qxy/N$ 的测度变换因子与左侧外层系数 $\frac12$，形式系数比为 $\frac12\times 2\times\frac{N}{q}=\frac{N}{q}$（固定 $x$ 时 $dy=N/(qx)\,dv$，后续换元有 $dx/x=du$，换序与端点处理仍待形式化）。

### 2. 单调性的纯初等证明（无需对超越函数做数值估计）

设 $b\in[2a,3a]$，令 $t=\frac{b-a}{a}$，则 $b=a(t+1)$ 且 $t\in[1,2]$，于是

$$J(a,b)=\frac{\log t}{b}=\frac1a\cdot\frac{\log t}{t+1}.$$

对 $f(t)=\frac{\log t}{t+1}$ 求导得
$$f'(t)=\frac{1+\frac1t-\log t}{(t+1)^2}.$$
只用初等不等式 $\log t\le t-1$（$t>0$），便有
$$1+\frac1t-\log t \ \ge\ 2-t+\frac1t.$$
函数 $g(t)=2-t+1/t$ 在 $[1,2]$ 上导数 $-1-1/t^2<0$ 单调递减，故 $g(t)\ge g(2)=\frac12>0$。因此 $f'(t)>0$ 在 $t\in[1,2]$ 上处处成立，从而 $J(a,b)$ 关于 $b$ 在 $[2a,3a]$ 上严格单调（特别地 `MonotoneOn` 成立）。这条路线在 Lean 里只需一个对数不等式加导数符号或单调差引理即可收口，不依赖 `log 2` 的数值近似。

## 卡点与剩余工程（尚未形式化）

1. **无界积分域上的可积性与 Tonelli 换序**：积分区域写的是 `Set.Ici T`（无界）与 `Set.Ioi 0`，需要先用 `W` 支撑在紧区间 $[0,B]$ 把非零被积项限制在 $[T,NB/(qT)]^2$（若上端低于 $T$，支持为空）。该区域内分母至少为 $(\log T)^2$，绝对值至多为 $\sup_{[0,B]}|W|/(\log T)^2$，处理端点 $x=T$（`log x = log T` 有限非零，分母无奇异，但严格支撑边界 `qxy/N ∈ [0,B]` 与 `Ici` 闭集交界的测度细节要理清），再用 `W ≥ 0` 走非负 Tonelli 定理换序，避免直接套要求绝对可积的 Fubini。
2. **变量替换与测度因子**：从 $(x,y)$ 换到 $(x,v)$（固定 $x$，$y=Nv/(qx)$）时的 Jacobi 因子、以及随后 $u=\log x$ 换元对应到 `intervalIntegral` 或 `integral_image_eq_integral_abs_deriv_smul` 一类引理，需要逐段验证区间端点映射与 `b ≤ 2a` 空集分支。
3. **结论为两条合取**：建议先拆成两个独立定理分别证明（连续核等式、核单调性），最后再 `exact ⟨..., ...⟩` 合并，便于单独迭代排错。
