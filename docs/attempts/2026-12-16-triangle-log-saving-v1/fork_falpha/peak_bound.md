> **镜野诗缇SiTsk.、小王123 · 研究手稿 v1**　[目录](../../../attempts/2026-12-16-triangle-log-saving-v1.md) · [来源与 MIT 许可](../../../attribution.d/2026-12-16-triangle-log-saving-v1.md)　文中结论及证明状态为原稿记录，未经本库认证。

# 峰高的可预期上界：能证明的部分、数值核对与边界

分叉会话，2026-12-14，回应用户"我们要尝试证明极峰上界可预期的"。
文件在 triangle/fork_falpha/：脚本 peak_identity.py，输出 peak_identity_out.txt，数据 peak_identity.npz。

## 0. 问题与记号

- 黎曼定理下零点写成 $\tfrac12+i\gamma$，$\gamma\in\mathbb R$，正负两侧都计，按重数计。
- 光滑带窗：$\hat h(t)=\psi\big((t-\gamma_c)/\Delta\big)$，$\psi(\tau)=e^{-\tau^2/2}$，$\check\psi(w):=\int\psi(\tau)e^{i\tau w}d\tau=\sqrt{2\pi}\,e^{-w^2/2}$，相对宽度 $\varepsilon:=\Delta/\gamma_c$。
- 带和 $A_h(s):=\sum_\gamma\hat h(\gamma)e^{i\gamma s}$，对角量 $n_h:=\sum_\gamma\hat h(\gamma)^2\sim\sqrt\pi\,\Delta\log(\gamma_c/2\pi)/2\pi$。
- 记 $x:=e^s$，$\sigma:=s-\log(\gamma_c/2\pi)$，$H:=e^\sigma$，$L:=\log T$。
- "峰高有可预期的上界"的意思：存在只由素数决定、能事先算出的量 $U$，使峰高 $\le U$；并且在需要的范围内 $U$ 有界。

## 1. 恒等式

**命题 A**（显式公式）。对 $s\ge1$，
$$A_h(s)=-\frac{\Delta}{2\pi}\,e^{i\gamma_c s}\sum_{n\ge1}\frac{\Lambda(n)}{n^{1/2+i\gamma_c}}\,\check\psi\big(\Delta(s-\log n)\big)+R(s).$$
余项 $R(s)$ 由负的 $\gamma$、$\hat h(\pm i/2)$、$\Gamma$ 因子的积分、以及含 $\check\psi(\Delta(s+\log n))$ 的项组成；这些项都不超过 $O\big(e^{-1/(3\varepsilon^2)}+e^{-\Delta^2s^2/3}\big)$ 乘以 $\log$ 的幂。

证明。对整函数 $f(t)=\hat h(t)e^{its}$ 用 Weil 显式公式：
$$\sum_\gamma f(\gamma)=f(\tfrac i2)+f(-\tfrac i2)-\frac1{2\pi}\int f(t)\big[\log\pi-{\rm Re}\,\tfrac{\Gamma'}{\Gamma}(\tfrac14+\tfrac{it}2)\big]dt-\frac1{2\pi}\sum_n\frac{\Lambda(n)}{\sqrt n}\big[\hat f(\log n)+\hat f(-\log n)\big],$$
其中 $\hat f(u)=\int f(t)e^{-itu}dt=\Delta e^{i\gamma_c(s-u)}\check\psi(\Delta(s-u))$。公式见 Iwaniec–Kowalski 定理 5.12、Montgomery–Vaughan 第 12 章，写法以原文为准。除 $\hat f(\log n)$ 这一项外，其余各项都按高斯衰减，所以小。□

[数值] $\gamma_c=7.5\cdot10^5$，$\varepsilon=0.01$，共用 251140 个零点；在 $\sigma\in[-2.6,5.5]$ 内随机取 6000 个 $s$，把零点直接求和与素数侧求和比较：
- 最大差 $3.5\cdot10^{-6}$，而 $\max|A|=569$；
- 相对误差中位数 $3\cdot10^{-9}$。

也就是说，这条带在每个 $s$ 处的峰高，都由 $\log n\in s\pm O(1/\Delta)$ 的少数几个素数幂精确决定。

## 2. 逐点上界

**推论 A′**。$|A_h(s)|\le B_h(s)+|R(s)|$，其中 $B_h(s):=\dfrac{\Delta}{2\pi}\sum_n\dfrac{\Lambda(n)}{\sqrt n}\big|\check\psi(\Delta(s-\log n))\big|$。$B_h$ 是 $e^s$ 附近素数的显式函数。

**命题 B**（Brun–Titchmarsh）。用 Montgomery–Vaughan 的不等式：对 $y\ge1$，$z>1$，有 $\pi(y+z)-\pi(y)\le 2z/\log z$。取 $0<\eta\le1$，在 $\eta x/\Delta\ge2$ 时，
$$B_h(s)\le 2\sqrt x\,\frac{\log 2x}{\log(\eta x/\Delta)}\,(1+O(\eta))+O\Big(\frac{\Delta\log x}{\sqrt x}+\log x\Big),$$
最后一项来自 $k\ge2$ 的素数幂。归一后，
$$\frac{|A_h(s)|^2}{n_h}\le\frac{4}{\sqrt\pi}\,\frac{H}{\varepsilon\,\log(\gamma_c/2\pi)}\Big(\frac{\log 2x}{\log(\eta H/2\pi\varepsilon)}\Big)^2(1+O(\eta))+\text{低阶项}.$$

证明。把 $p$ 按 $\log p$ 分成长 $\eta/\Delta$ 的格子，每格素数个数用上面的不等式控制，权重取格内最大值，再求和成积分 $\int e^{u/2}\check\psi(\Delta u)\,du=(2\pi/\Delta)(1+O(\Delta^{-2}))$。□

[数值] 第 1 节那条带上，$K_{\rm eff}:=(\sum{\rm 权})^2/\sum{\rm 权}^2$ 是窗口里有效的素数项数：

| $\sigma$ 区间 | $K_{\rm eff}$ 中位数 | $\lvert A\rvert/B$ 中位数 | $\lvert A\rvert^2/n_h$ 最大 | $B^2/n_h$ 中位数 / 最大 |
|---|---|---|---|---|
| $[-2.6,-0.1)$ | 1.8 | 0.85 | 12.4 | 1.5 / 23.1 |
| $[0.1,2)$ | 12 | 0.22 | 13.1 | 13.4 / 55.8 |
| $[2,5.5)$ | 157 | 0.056 | 7.9 | 210 / 1241 |

- 塔的起点处项数少，$B$ 几乎就是实际值。项数多时，实际值约为 $B/\sqrt{K_{\rm eff}}$，说明素数相位在互相抵消。
- 在 $\varepsilon$、$H$ 固定时，命题 B 的界随 $L$ 增长。这不全是界的损失：$|A_h|^2/n_h$ 在约 $\varepsilon\gamma_cL$ 个独立窗口上取最大值，按极值统计本来就约为 $\log(\text{窗口数})\sim L$。

## 3. 对 NA 的对象 $F$

**定理 C**（Montgomery 显式公式加 Montgomery–Vaughan 均值定理；证明梗概）。黎曼定理下，对 $x\ge T\ge2$，
$$\mathcal F(x,T)\le(1+o(1))\,\frac{T\log x}{2\pi}\Big(1+c_0\frac xT\Big)+O(\log^3T),$$
其中 $c_0$ 是绝对常数。因此 $F(\alpha)\le(1+o(1))\,\alpha\,(1+c_0T^{\alpha-1})$，即 $F\le(1+o(1))(1+c_0H)$，$H=T^{\alpha-1}=e^\sigma$。

证明梗概。
- $\mathcal F(x,T)=\frac1{2\pi}\int_0^T|L(x,t)|^2dt+O(\log^3T)$，其中 $L(x,t)=\sum_\gamma x^{i\gamma}\frac{2}{1+(t-\gamma)^2}$。这一步用到 $\int\frac{dt}{(1+(t-a)^2)(1+(t-b)^2)}=\frac{2\pi}{4+(a-b)^2}$。
- Montgomery 1973 的引理：$L(x,t)=-x^{-1/2}\sum_na_nn^{-it}x^{it}+x^{-1+it}\log\tau+O(x^{-1/2}\tau^{-1})$，其中 $a_n=\Lambda(n)\min\big((n/x)^{1/2},(x/n)^{3/2}\big)$。
- Montgomery–Vaughan：$\int_0^T|\sum a_nn^{-it}|^2dt=\sum|a_n|^2(T+O(n))$。
- 由素数定理，$\sum a_n^2\sim x\log x$，$\sum a_n^2n\sim\tfrac43x^2\log x$；交叉项用 Cauchy–Schwarz 控制。□

- 推论：在塔的起点，即 $H=O(1)$、$\alpha-1=O(1/\log T)$ 时，$F$ 的峰有显式常数上界 $1+c_0H$。
- [命题，证明梗概，未写全] 用 Selberg 上界筛法可以把范围推到 $H\lesssim\log T$。对 $t$ 做正定平滑后，非对角部分是 $\sum_n\Lambda(n)\Lambda(n+k)$ 的非负组合；筛法给出 $\sum_{n\le X}\Lambda(n)\Lambda(n+k)\le(C_S+o(1))\mathfrak S(k)X$，于是 $F\le1+O\big((C_S-1)H/\log T\big)+o(1)$。平滑核、对 $k$ 的一致性和素数幂还要写全并核对。

## 4. 边界在哪里，为什么

- 上面各条只用了显式公式和整数结构：$\log n$ 之间的间距（MV 均值定理）、短区间素数个数的上界（Brun–Titchmarsh）、筛法。这是障碍世界里没有的算术输入。它们能管住峰高的范围是 $H=T^{\alpha-1}=O(1)$，用筛法可到 $H\lesssim\log T$。
- 再往外，它们都损失一个约为 $H$ 的因子：它们控制的是长约 $x/T=H$ 的窗口里素数的个数，相当于相干求和；真实大小却取决于这些素数相位之间的抵消，也就是 $\sum_{k<h}(h-k)E(X;k)$ 在 $k$ 方向的平均，即 $q=1$ 的弧。
- 由显式公式的对偶，控制素数一侧的相位和，与控制零点一侧的带和是同一件事，绕不过去。
- NA（Theorem′）要求 $\alpha$ 一直到 $(\log x)^{1/3}$，相应的 $H$ 远超 $\log T$。
- [数值] 实际的峰并不随 $H$ 增长：$|A_h|^2/n_h$ 在三段的最大值是 12.4、13.1、7.9；$\beta\ge1.5$ 上 $F_W=1.000\pm0.002$。可预期的上界在数值上成立，缺的是抵消的证明。

## 5. 对尾部启发的更正

edge_scan.md 第 6 节说"少数几项随机相位之和"解释了 $\langle u^2\rangle<2$，这个解释不完整。
- 若窗口里素数的个数按泊松分布起伏，复合泊松给出 $\langle u^2\rangle=2+\sum w^4/(\sum w^2)^2>2$，尾巴反而更重。
- 要让尾巴变轻，短区间里的素数个数必须比泊松规整，即 ${\rm Var}(\sum w^2)<\mathbb E\sum w^4$，这时 $\langle u^2\rangle=2-\frac{\sum w^4}{(\sum w^2)^2}\big(1-\frac{\rm Var}{\rm Poisson}\big)$。
- [启发，未核实] Goldston–Montgomery 意义下，$\psi(x+h)-\psi(x)$ 的方差约为 $h\log(x/h)$，泊松值是 $h\log x$，比值为 $1-\log h/\log x$。取窗口长 $h\sim10^2$、$x\sim10^5$ 到 $10^7$、$K_{\rm eff}\sim3$ 到 $12$，得 $\langle u^2\rangle\approx2-(\log h/\log x)/K_{\rm eff}\approx1.85$ 到 $1.98$，与实测的 1.857 到 1.942 同量级。

## 6. 下一步

- 把第 3 节筛法那一条写全，范围 $H\lesssim\log T$。
- 缺口在 $k$ 方向的抵消。现有工具（MRT、Mikawa）都对 $|E|$ 取绝对值，丢掉了这一部分。
- 数值上可以继续看 $|A_h|^2/n_h$ 的最大值随 $H$、$T$ 怎样变，是否一直保持在 $\log(\text{窗口数})$ 的量级。

## 7. 人为弥补 $H$ 的尝试（用户："尝试人为弥补 H"）

### 7.0 要补回的是什么

下面三条说法彼此等价，相差常数和 $\log$ 的幂。这是 [论证]，依据是 Goldston–Montgomery 的等价。
- (a) 零点：固定 $x$，把 $[0,x]$ 里的零点切成约 $H$ 条宽 $T$ 的高度带，$[0,T]$ 这一条在 $x$ 处的对和只占总量的约 $1/H$。
- (b) 素数：在长 $h=x/T$ 的窗口里，带符号的平均误差满足 $\sum_{0<|k|\le h}\phi(k/h)E(x;k)\ll x\log x$，其中 $E(x;k):=\sum_{n\le x}\Lambda(n)\Lambda(n+k)-\mathfrak S(k)x$。
- (c) 方差：$J(x,h):=\int_0^x(\psi(y+h)-\psi(y)-h)^2dy\ll hx\log x$。

### 7.1 尝试一：正定优函数加 Selberg 筛法（成功一部分）

**命题 D**（证明梗概，主要步骤已写出；筛法常数和对 $k$ 的一致性来自文献，未核对原文）。黎曼定理下，对 $T\le x\le T(\log T)^A$，记 $H=x/T$，有
$$F(\alpha)\le\frac{\pi^2}{4}\,\alpha\Big(1+\frac{16\pi}{3}\,C_S\,\frac{H}{\log x}\Big)(1+o(1)),$$
其中 $C_S$ 是 Selberg 上界筛法的常数：$\sum_{n\le y}\Lambda(n)\Lambda(n+k)\le(C_S+o(1))\mathfrak S(k)y$，$C_S=4$，文献为 Bombieri–Davenport、Halberstam–Richert 定理 3.11。所以 $H\le\log x$ 时 $F\ll1$。

证明步骤：
1. Montgomery：$2\pi\mathcal F(x,T)=\int_0^T|L(x,t)|^2dt+O(\log^3T)$，其中 $L=-x^{-1/2}D(t)x^{it}+x^{-1+it}(\log\tau+O(1))+O(x^{-1/2}\tau^{-1})$，$D(t)=\sum_na_nn^{-it}$，$a_n=\Lambda(n)\min\big((n/x)^{1/2},(x/n)^{3/2}\big)$。
2. 系数 $a_n$ 是实数，所以 $\int_0^T|D|^2=\tfrac12\int_{-T}^T|D|^2\le\tfrac12\int\Phi(t/T)|D(t)|^2dt$。这里取
   $$\Phi(u)=\frac{\pi^2}{4}\Big(\frac{\sin(\pi u/2)}{\pi u/2}\Big)^2\ \ge\ \mathbf 1_{[-1,1]}(u),\qquad \hat\Phi(y)=\frac{\pi^2}{2}\Big(1-\frac{|y|}{\pi}\Big)_+\ \ge0 .$$
3. 展开：$\int\Phi(t/T)|D|^2=\sum_{n,m}a_na_m\,T\hat\Phi(T\log(m/n))$。每个系数都 $\ge0$，并且只有 $|m-n|\le2\pi n/T$ 的对有贡献。
4. 对角项：$T\cdot\frac{\pi^2}{2}\sum a_n^2=\frac{\pi^2}{2}Tx\log x\,(1+o(1))$。
5. 非对角项：令 $m=n+k$。由筛法，$\sum_na_na_{n+k}\le(C_S+o(1))\mathfrak S(k)\int W^2$，再用 $\sum_{k\le K}\mathfrak S(k)\sim K$，得到
   $$\text{非对角}\le\pi^2T\,C_S\int W(y)^2\,\frac{2\pi y}{T}\,dy\,(1+o(1))=\frac{8\pi^3}{3}\,C_S\,x^2\,(1+o(1)),$$
   其中 $W(y)=\min\big((y/x)^{1/2},(x/y)^{3/2}\big)$，$\int W^2=x$，$\int yW^2=\tfrac43x^2$。
6. 合起来：$\mathcal F\le\frac{\pi}{8}\,T\log x\,\big(1+\frac{16\pi}{3}C_S\frac{H}{\log x}\big)(1+o(1))$。$L$ 中其余项与交叉项用 Cauchy–Schwarz 控制，量级更低。□

和定理 C 相比，损失从 $c_0H$ 降到 $C\,H/\log x$，补回了一个 $\log$；代价是常数 $\pi^2/4$。再往下补不动：筛法给出的是 $C_S\mathfrak S(k)$，它比真值多出 $(C_S-1)\mathfrak S(k)x$；而补回 $H$ 要求平均误差精确到 $x\log x/h$ 的量级，常数倍的上界做不到。

### 7.2 尝试二：用已知的部分去扣（失败）

- Montgomery 的 $\alpha<1$ 渐近式有幂次节省的误差，所以高度在 $x$ 以上的零点带是已知的。
- 但"部分不超过整体"只能拿 $[0,T]$ 去和 $[0,x]$ 或更大的集合比。两者之间隔着高度在 $(T,x]$ 的一段，那里 $\alpha_t=\log x/\log t\in(1,\log x/\log T]$，正是未知的区域。
- 要补回 $H$，这一段的对和得知道到 $1/H$ 的相对精度。
- 在 GRH 下用 Goldston–Gonek–Özlük–Snyder 的下界 $F\ge\tfrac32-\alpha$ 去扣，只省下约一半，即一个常数因子。

### 7.3 尝试三：平均（只在平均意义下成功）

- 在 $\alpha$ 方向取宽 $\varepsilon$ 的窗口，正定性给出的界约为 $1/\varepsilon$。$\varepsilon=1$ 时是 $4/3$，完全没有损失；但逐点需要 $\varepsilon\asymp1/\log T$，界就成了 $\log T$。
- 对 $N$ 平均就是定理 AA。
- 原题要求固定 $N$，也就是固定 $x$ 逐点成立。即使退到 NA_avg（固定 $x$、对 $T$ 二进平均），由 $F_m\le\min(\alpha_mH_m,\log T_m)$ 算出来的仍是 $\sum_m mF_m\asymp\log^3x$，比需要的 $\log^2x$ 多一个 $\log$。

### 7.4 尝试四：加假设（条件性的）

[论证，出处未核对：Goldston–Montgomery 1987，Montgomery–Soundararajan] 若 Hardy–Littlewood 对 $k\le h$ 一致地有误差 $O(x^{1/2+\varepsilon})$，则 $\sum_{k<h}(h-k)E\ll h^2x^{1/2+\varepsilon}\ll hx\log x$ 对 $h\le x^{1/2-2\varepsilon}$ 成立，于是 (c) 成立，相当于 $\alpha<2$ 范围内的 NA。这个假设远超现有知识，连单个 $k$ 都没有证明。

### 7.5 小结

- 无条件能补回的只有一个 $\log$：$H\to H/\log x$（命题 D）。和黎曼定理的封顶合起来，$F\ll\min\big(1+H/\log x,\ \log T\big)$。
- 完全补回 $H$ 等价于 (b)，即 $k$ 方向带符号的平均抵消，也就是 $q=1$ 的弧；这又等价于对应 $\alpha$ 处的 NA。
- 数据里补偿是完全的：$\beta\ge1.5$ 时 $F_W=1.000\pm0.002$。真实世界做到了，证明没有做到。

## 8. 不用常数倍（用户："尝试不用常数倍"）

### 8.1 常数倍出在哪里

命题 D 里只有两处常数倍：
- Fejér 优函数 $\Phi\ge\mathbf 1_{[-1,1]}$ 在对角项上多出 $\pi^2/4$；
- Selberg 筛法用 $C_S\mathfrak S(k)x$ 代替了真值 $\mathfrak S(k)x+E(x;k)$。

### 8.2 去掉之后得到的精确形式

- 高度方向用光滑权重 $\Phi(\gamma/T)$，不再用 $\mathbf 1_{[0,T]}$，这样不需要优函数；Hardy–Littlewood 主项和 $\sum_{k\le h}(\mathfrak S(k)-1)=-\tfrac12\log h+O(1)$ 都精确代入。
- [论证，即 Goldston–Montgomery 等价的精确写法，出处未核对] 于是
$$F_\Phi(\alpha)=1+R(x,H)+o(1),\qquad R(x,H):=\frac{2}{Hx\log x}\sum_{k<H}(H-k)\,E(x;k),$$
  其中 $H=x/T$ 只出现在余项 $R$ 里，主项里没有 $H$。
- 这条写法要求 $H\le x^{1/2}/\log^2x$。更大的 $H$ 要把一阶矩项单列，或者把 $E$ 的主项改成与实际素数计数配套的形式；见上文对恒等式的核对。

### 8.3 只靠"每个 $k$ 单独准"补不回 $H$

设对一切 $k\le H$ 一致地有 $|E(x;k)|\le\varepsilon(x)\,x$。因为 $\sum_{k<H}(H-k)\approx H^2/2$，所以 $R\le\varepsilon H/\log x$，要求 $\varepsilon\ll\log x/H$。各种情形：

| 对单个 $k$ 的精度 $\varepsilon$ | 能补回的范围 | 对应的 $\alpha$ |
|---|---|---|
| $C_S-1$（筛法，常数倍） | $H\lesssim\log x$ | $\alpha\le1+O(\log\log x/\log x)$ |
| $o(1)$（若有逐个 $k$ 的渐近式） | $H=o(\log x/\varepsilon)$，仍是 $\log$ 级 | 同上 |
| $(\log x)^{-A}$ | $H\lesssim(\log x)^{A+1}$ | 同上 |
| $x^{-\delta}$（幂次节省） | $H\lesssim x^\delta$ | $\alpha\le1/(1-\delta)$ |
| $x^{-1/2+\epsilon}$（平方根，最强的逐点猜想） | $H\lesssim x^{1/2-\epsilon}$ | $\alpha<2$ |

所以：
- 光把常数倍换成精确的渐近式（$\varepsilon=o(1)$）不够，需要的是收敛速度：相对误差要 $\ll\log x/H$。
- 即使有最强的逐点猜想（平方根误差），也只能补到 $\alpha<2$。

### 8.4 $\alpha\ge2$ 必须靠 $k$ 方向的抵消

[启发] 单个 $E(x;k)$ 的典型大小约为 $\sqrt x\log x$，可以看成 $x/\log^2x$ 个大小约 $\log^2x$ 的随机项之和。于是：
- 各个 $E$ 同号时，$\sum_{k<H}\approx H\sqrt x\log x$，只在 $H\le\sqrt x$ 时 $\ll x\log x$，对应 $\alpha\le2$；
- 各个 $E$ 的符号像随机的，$\sum_{k<H}\approx\sqrt H\sqrt x\log x$，一直到 $H\approx x$ 都 $\ll x\log x$。

因此在 $\alpha\ge2$，即 $H\ge\sqrt x$ 时，补回 $H$ 只能靠 Hardy–Littlewood 误差在 $k$ 方向上的符号抵消；任何逐个 $k$ 的上界，不管多精确都不够。而原题恰好需要这一段：LEDGER §2 记录过，硬边分层把原题归约到 $\alpha\ge2$ 处的对关联。

### 8.5 结论

- 不用常数倍，得到的是一个精确的等价：$F_\Phi-1=R+o(1)$，$H$ 只在余项里。
- 要让 $R$ 有界：$\alpha<2$ 时需要对 $k$ 一致的幂次节省的 Hardy–Littlewood；$\alpha\ge2$ 时还需要误差在 $k$ 方向上互相抵消。
- 这两条都是开放问题，而后一条正是原题需要的那一段。
- 可以做的数值：用 $x\sim10^7$ 以内的素数，直接算 $\sum_{k<H}E(x;k)$ 和 $\sum_{k<H}|E(x;k)|$，看 $H$ 越过 $\sqrt x\approx3\cdot10^3$ 时，$k$ 方向的抵消是怎样出现的。
