> **镜野诗缇SiTsk.、小王123 · 研究手稿 v1**　[目录](../../../attempts/2026-12-16-triangle-log-saving-v1.md) · [来源与 MIT 许可](../../../attribution.d/2026-12-16-triangle-log-saving-v1.md)　文中结论及证明状态为原稿记录，未经本库认证。

# α > 1 时 F(α) 的峰：图像、能证明的比较、证不到逐点的原因

分叉会话，2026-12-14，回应用户"α > 1，找一下函数图像，试试证明 α > 1 的情况下峰不超过 α < 1"。
文件都在 triangle/fork_falpha/：脚本 F_alpha.py、F_alpha_fig.py；数据 F_alpha.npz；输出 F_alpha_out.txt；图 fig_F_alpha.png。
这里的数值是测量，不是登记过的预测。

## 0. 记号与已知结果

- 黎曼定理下零点写成 $\rho=\tfrac12+i\gamma$。记 $L:=\log T$，$w(u):=\dfrac{4}{4+u^2}$，$A_T(s):=\sum_{0<\gamma\le T}e^{i\gamma s}$。
- $\mathcal F(x,T):=\sum_{0<\gamma,\gamma'\le T}x^{i(\gamma-\gamma')}w(\gamma-\gamma')$，$F(\alpha):=\dfrac{2\pi}{TL}\,\mathcal F(T^\alpha,T)$。$F$ 是偶函数。
- 因为 $\int_{\mathbb R}e^{-2|v|}e^{iuv}\,dv=w(u)$，有
$$\mathcal F(e^s,T)=\int_{\mathbb R}e^{-2|v|}\,|A_T(s+v)|^2\,dv.\tag{$\star$}$$
- [定理，Montgomery 1973] 对 $0\le\alpha\le1$ 一致地有 $F(\alpha)=(1+o(1))T^{-2\alpha}L+\alpha+o(1)$。
- [猜想，Montgomery] 对固定的 $A>1$，在 $1\le\alpha\le A$ 上一致地有 $F(\alpha)=1+o(1)$。
- [文献，GRH 下] Goldston–Gonek–Özlük–Snyder：对 $1\le\alpha\le\tfrac32-2\varepsilon$ 与 $T\ge T_0(\varepsilon)$，$F(\alpha)\ge\tfrac32-\alpha-\varepsilon$。据检索摘要，未核对原文。
- NA：$\mathcal F(x,T)\le C_0T\log x$（$x\ge x_0$，$2\le T\le x^2$），即 $F(\alpha)\le2\pi C_0\,\alpha$（$\alpha\ge\tfrac12$）。Theorem′ 只用到 $\alpha\le(\log x)^{1/3}$ 这一段。

## 1. "α > 1 的峰不超过 α < 1"的三种读法

- (A) 和 $\alpha=0$ 处的尖峰比：$\sup_\alpha F(\alpha)\le F(0)$。
- (B) 和 $[\delta,1]$ 上的斜坡比：$\limsup_{T\to\infty}\sup_{1\le\alpha\le A}F(\alpha)\le1$。这是 Montgomery 猜想的上半部分。
- (C) 只要有界：$\sup_{\alpha\ge1/2}F(\alpha)/\alpha\le C$。限制在 $\alpha\le(\log x)^{1/3}$ 上，就是 Theorem′ 需要的 NA′。

(A) 成立，但只给出平凡界，见 §3 定理 1。(B)、(C) 都未证；§4 说明为什么正定性加 Montgomery 定理推不到它们。

## 2. 图像（数值）

- 数据：
  - 真实零点 $0<\gamma\le10^6$，共 1747146 个，文件 triangle/bs2/t2/zeros_bs2_1e6.npy；
  - GUE 世界 101，共 1747137 个，文件 triangle/bs2/data/zeros_gue_101.npy。
- 算法：
  - $A_T$ 在网格 $s=k\cdot2.5\cdot10^{-6}$ 上用 finufft 第一型求出（Nyquist $\pi/\Delta s>T$），再按 $(\star)$ 用双向一阶递推滤波做 $e^{-2|v|}$ 卷积。
  - 对前 300 个零点与直接双重求和比较，相对差 $\le8.6\cdot10^{-7}$。
- 两种归一：
  - (a) Montgomery 的 $F(\alpha)$，横轴 $\alpha=\log x/\log T$。
  - (b) 窗口版：只取 $T/2<\gamma\le T$，共 928731 个。令 $F_W(\beta):=\mathcal F_W(x)/\#W$，横轴 $\beta:=\log x/\log(T_c/2\pi)$，$T_c=T/\sqrt2$。这样对角项为 1，斜坡的拐点在 $\beta=1$。

| 量 | 真实零点 | GUE 101 |
|---|---|---|
| $F(0)$ | 8.818 | 8.831 |
| $\max_{[0.5,\,1]}F$ | 0.8302 | 0.7957 |
| $\max_{[1,\,3]}F$ 及位置 | 0.8142，$\alpha=1.000$ | 0.7975，$\alpha=2.29$ |
| $[1.5,3]$ 上 $F$ 的均值 ± 标准差 | 0.7945 ± 0.0013 | 0.7946 ± 0.0014 |
| $F_W(0)$ | 11.70 | 11.72 |
| $\max_{[0.5,\,1]}F_W$ | 0.9910 | 0.9712 |
| $\max_{[1,\,3]}F_W$ 及位置 | 1.0551，$\beta=1.076$ | 1.0032，$\beta=1.85$ |
| $[1.5,3]$ 上 $F_W$ 的均值 ± 标准差 | 1.0000 ± 0.0024 | 0.9998 ± 0.0020 |
| NA 归一 $\mathcal F/(T\log x)$ 的最大值：$\alpha\in[0.5,1]$ 与 $\alpha\in[1,3]$ | 0.1581 与 0.1296 | 0.1589 与 0.1265 |

- (a) 有限高度下，拐点在 $\log(T/2\pi)/\log T=0.867$，平台是对角项 $N(T)/(TL/2\pi)=0.795$。
  - 真实零点的算术鼓包在 $\alpha\approx0.92$，落在 $\alpha<1$ 一侧。
  - 所以在这个归一下"$\alpha>1$ 上的最大值 0.814 小于 $[0.5,1]$ 上的 0.830"，只是有限高度造成的位置偏移。
- (b) 拐点在 $\beta=1$。
  - 真实零点有三个峰：$\beta=1.076$ 处 1.055，$\beta\approx1.165$ 处约 1.05，$\beta\approx1.30$ 处约 1.013。斜坡在 $[0.5,1]$ 上的最大值是 0.991。
  - GUE 世界的最大值是 1.003，$\beta\ge1.5$ 上的标准差 0.0020，所以 1.055 的峰比噪声高约 25 个标准差。
  - [启发] 峰的位置与素数对的 Farey 谱 $\beta=1+\log H/\log(T_c/2\pi)$ 相符，$H=2$ 时为 1.060。权重 $w$ 在 $\beta$ 方向的平滑宽度约 $1/(2\log(T_c/2\pi))=0.043$，相邻的峰合在了一起。
- 所以 (B) 在 $T=10^6$ 的自然归一下不成立：$\beta>1$ 上的峰比 $\beta<1$ 的斜坡高 6.4%。
  - [启发] 按 Bogomolny–Keating 的公式，这个超出量随 $1/\log T$ 减小，所以它不否定 (B) 的渐近形式。
- 在 NA 的归一下，$\alpha>1$ 上的值低于 $[0.5,1]$ 上的值，因为 $F/\alpha$ 在 $F\approx1$ 时随 $\alpha$ 下降。

## 3. 能证明的部分

**定理 1**（正定性）。对每个 $T\ge2$ 和每个实数 $\alpha$，$0\le F(\alpha)\le F(0)$。

证明。由 $(\star)$ 得 $\mathcal F\ge0$。又 $\mathcal F(e^s,T)=\sum_{\gamma,\gamma'}w(\gamma-\gamma')e^{is(\gamma-\gamma')}$，系数 $w\ge0$，所以 $|\mathcal F(e^s,T)|\le\sum_{\gamma,\gamma'}w(\gamma-\gamma')=\mathcal F(1,T)$。□

推论。$F(\alpha)\le F(0)=(1+o(1))\log T$，即 $\mathcal F(x,T)\le(1+o(1))\,T\log^2T/2\pi$。这是平凡界，比 NA 多一个 $\log T$ 因子，对应 $S(N)$ 的 $\log^3$。

**定理 2**（平滑后与 $\alpha=0$ 比较）。设 $K\in L^1(\mathbb R)$ 为偶函数，且 $\hat K(u):=\int K(a)e^{iau}\,da\ge0$。则对每个 $T$ 和每个实数 $b$，
$$\int_{\mathbb R}F(\alpha)K(\alpha-b)\,d\alpha\;\le\;\int_{\mathbb R}F(\alpha)K(\alpha)\,d\alpha.$$

证明。左边等于 $\dfrac{2\pi}{TL}\sum_{\gamma,\gamma'}w(\gamma-\gamma')\,e^{ibL(\gamma-\gamma')}\,\hat K(L(\gamma-\gamma'))$。每一项的系数 $w\cdot\hat K\ge0$，取绝对值即得。□

推论 [定理，黎曼定理下]。取 Fejér 核 $K_1(a):=(1-|a|)_+$。它的变换 $\hat K_1(u)=\big(\sin(u/2)/(u/2)\big)^2\ge0$，支撑在 $[-1,1]$，所以右边只用到 $[-1,1]$ 上的 $F$。由 Montgomery 定理，
$$\int FK_1=\int_{-1}^{1}\big(T^{-2|\alpha|}L+|\alpha|\big)(1-|\alpha|)\,d\alpha+o(1)=1+\tfrac13+o(1)=\tfrac43+o(1).$$
所以对一切 $b$，$\int F(\alpha)(1-|\alpha-b|)_+\,d\alpha\le\tfrac43+o(1)$。再由 $F\ge0$ 得 $\int_{b-1/2}^{b+1/2}F\le\tfrac83+o(1)$。

这是"$\alpha>1$ 不超过 $\alpha<1$"能严格成立的版本，分辨率是 $\alpha$ 方向的单位窗口。

- [文献] 这类区间平均的上下界已有系统研究：Goldston；Goldston–Gonek；Carneiro–Chandee–Chirre–Milinovich（Crelle 2022，arXiv 2108.09258）；Carneiro–Milinovich–Ramos（Math. Comp. 2025，arXiv 2310.01913）。后两篇用 Fourier 最优化改进了常数。确切的陈述和常数没有核对原文。
- [数值] 图 (d)：对 $\varepsilon=1,\ 0.3,\ 0.1,\ 1/\log T$，$(F*K_\varepsilon)(b)$ 的最大值都在 $b=0$，与定理 2 一致。

## 4. 为什么推不到逐点

**命题 3**（对数 Lipschitz）。对一切实数 $s,\delta$，$\mathcal F(e^{s+\delta},T)\ge e^{-2|\delta|}\mathcal F(e^s,T)$。

证明。由 $(\star)$，$\mathcal F(e^{s+\delta},T)=\int e^{-2|u-s-\delta|}|A_T(u)|^2du$，而 $e^{-2|u-s-\delta|}\ge e^{-2|\delta|}e^{-2|u-s|}$。□

推论。对 $|\alpha-\alpha_0|\le1/L$ 有 $F(\alpha)\ge e^{-2}F(\alpha_0)$。所以 $F$ 在 $\alpha_0$ 处的逐点上界，与 $F$ 在宽度 $\asymp1/\log T$ 的 $\alpha$ 窗口上的平均上界，相差至多常数因子 $e^2$，两者等价。

分辨率的损失：
- 把定理 2 用到宽度为 $\varepsilon$ 的 Fejér 核 $K_\varepsilon(a):=\varepsilon^{-1}(1-|a|/\varepsilon)_+$。右边由 $\alpha=0$ 附近决定，那里的尖峰 $T^{-2|\alpha|}L$ 质量为 $1+o(1)$。
- 所以当 $1/\log T\ll\varepsilon\le1$ 时，
$$\int FK_\varepsilon=\varepsilon^{-1}\big(1+o(1)+O(1/(\varepsilon\log T))\big)+\varepsilon/3+o(1).$$
- 当 $\varepsilon\asymp1/\log T$ 时，右边 $\asymp\log T$，正好是平凡界。
- [数值] $T=10^6$，$\varepsilon=1,\ 0.3,\ 0.1,\ 1/\log T$ 时，$(F*K_\varepsilon)(0)=0.93,\ 1.96,\ 4.25,\ 5.02$；而 $b\ge1$ 上的实际值一直在 0.80–0.81。
- 结论：正定性的比较总是回到 $\alpha=0$ 的尖峰。它只在宽度 $\asymp1$ 的窗口上比平凡界好；从宽度 1 到宽度 $1/\log T$ 恰好丢掉一个 $\log T$ 因子，也就是 $\log^3$ 与 $\log^2$ 之间的差距。
- [启发] 尖峰也不能先减掉再用正定性。它对应极限对关联密度 $1-(\sin\pi u/\pi u)^2+\delta(u)$ 里的常数项 1；减掉后剩下 $\delta(u)-(\sin\pi u/\pi u)^2$，这不是正测度。

**命题 4**（只靠这些性质推不出更多）。设 $T\ge4$，$L=\log T$，$G(\alpha):=|\alpha|+T^{-2|\alpha|}L$（$|\alpha|\le1$），$\tilde G$ 为 $G$ 以 2 为周期的延拓。则：
1. $\tilde G$ 连续、非负，在 $[-1,1]$ 上等于 Montgomery 的主项。
2. $\tilde G$ 正定：$\tilde G(\alpha)=\sum_{n\in\mathbb Z}c_ne^{i\pi n\alpha}$，其中 $c_0=1-\tfrac12T^{-2}$，对 $n\ne0$
$$c_n=\frac{2L^2}{4L^2+\pi^2n^2}\big(1-(-1)^nT^{-2}\big)+\frac{(-1)^n-1}{\pi^2n^2},$$
   并且所有 $c_n>0$。
3. 平均值为 $c_0=1+o(1)$。
4. 在 $s=\alpha L$ 下，$(4-\partial_s^2)\tilde G\ge0$（作为测度）。由 $(\star)$，$(4-\partial_s^2)\mathcal F=4|A_T|^2\ge0$，这正是"$\mathcal F$ 是 $|A_T|^2$ 被 $e^{-2|v|}$ 平滑"所给的约束。
5. 在 $[1,\tfrac32]$ 上 $\tilde G(\alpha)\ge2-\alpha\ge\tfrac32-\alpha$，与 GGOS 的下界相容。
6. $\tilde G(2)=\log T$。

另外 $\tilde G$ 的单位窗口平均 $\sup_b\int_{b-1/2}^{b+1/2}\tilde G=\tfrac32-O(\log L/L)$，$T=10^6$ 时数值为 1.38；Fejér 平均的最大值 $(\tilde G*K_1)(0)=\tfrac43-\tfrac1{2L}+O(T^{-2})$，$T=10^6$ 时为 1.297。

证明。
- 第 2 条：$|\alpha|$ 的系数是 $\int_0^1\alpha\cos(\pi n\alpha)\,d\alpha=((-1)^n-1)/(\pi^2n^2)$。尖峰的系数是 $\int_0^1Le^{-2L\alpha}\cos(\pi n\alpha)\,d\alpha=\frac{2L^2}{4L^2+\pi^2n^2}(1-(-1)^ne^{-2L})$。
  - 偶数 $n$ 时只有正的第一项。
  - 奇数 $n$ 时 $c_n>\frac{2L^2}{4L^2+\pi^2n^2}-\frac{2}{\pi^2n^2}$，它为正当且仅当 $L^2>\pi^2n^2/(\pi^2n^2-4)$。$n=1$ 时要 $L>1.30$，$n\ge3$ 时要 $L>1.03$；$T\ge4$ 给出 $L\ge1.386$。
  - $c_n=O(n^{-2})$ 绝对可和，所以 $\tilde G$ 是正有限测度 $\sum c_n\delta_{\pi n}$ 的 Fourier 变换。
- 第 4 条：
  - 每个尖峰在 $s$ 下是 $Le^{-2|s-c|}$，$(4-\partial_s^2)$ 作用后为 $4L\,\delta(s-c)$。
  - 三角波的线性段贡献 $4\times$（三角波）$\ge0$；它在偶数 $\alpha$ 处的谷贡献 $-\tfrac2L\delta$，在奇数 $\alpha$ 处的峰贡献 $+\tfrac2L\delta$。
  - 在偶数 $\alpha$ 处，与尖峰合起来为 $(4L-\tfrac2L)\delta>0$。在奇数 $\alpha$ 的接缝处，两侧尖峰尾巴的导数跳变贡献 $-4LT^{-2}\delta$，与 $+\tfrac2L\delta$ 合起来为 $(\tfrac2L-\tfrac{4L}{T^2})\delta$，在 $T^2>2L^2$ 时为正，$T\ge4$ 满足。
- 第 1、3、5、6 条可直接验证。□

推论。任何只用"Montgomery 定理 + $F$ 正定 + $F\ge0$ + $(4-\partial_s^2)\mathcal F\ge0$ + 均值为 1"的论证，都推不出 $F(2)=o(\log T)$，从而推不出 (B) 或 (C)。凡是只用这几条推出的平均界，$\tilde G$ 都满足。

项目里的障碍定理（LEDGER §1.1、§2）是这件事在实际"世界"层面的版本：即使加上可实现性和显式公式，也仍然只有 $\log^3$。所以缺的是 $\Lambda$ 在整数上的算术输入。

## 5. 结论

- [定理] (A)：逐点有 $F(\alpha)\le F(0)$，只给平凡界。
- [定理] 分辨率为 1 时：对一切 $b$，$F$ 在 $b$ 附近的 Fejér 平均不超过它在 $\alpha=0$ 附近的 Fejér 平均，即 $\le\tfrac43+o(1)$。这是"$\alpha>1$ 不超过 $\alpha<1$"严格成立的形式。
- [命题] 从分辨率 1 到逐点（分辨率 $1/\log T$）恰好丢一个 $\log T$ 因子。正定性加 Montgomery 定理补不上这个因子，见命题 4。
- [数值] $T=10^6$ 时，在自然归一下，$\alpha>1$ 上由素数对造成的峰 1.055 高于 $\alpha<1$ 的斜坡 0.991，所以 (B) 的有限高度形式不成立；GUE 没有这个峰。
- 状态：(B) 是 Montgomery 猜想的上半部分，(C) 是 NA，两者都需要算术输入。这与 rs_maier.md"侧聊的四个想法与用户的审阅"的结论一致。

## 6. 文件

- F_alpha.py：计算。
- F_alpha.npz：数值结果。
- F_alpha_out.txt、F_alpha_log.txt：运行输出。
- F_alpha_fig.py、fig_F_alpha.png：图。
