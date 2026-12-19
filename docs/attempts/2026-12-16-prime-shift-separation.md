# 用区间外的素数平移区分整数位置

从整数区间里选定一个未知位置 $x$。可以预先指定若干平移 $a$，每一列只记录 $a+x$ 是否为素数。需要多少列才能区分这些位置？如果只保留答案为真的若干列，它们能否单独确定 $x$？

下文对一组明确的候选位置给出上下界。其中近乎全部位置的列数上下界在首项上相合。推导未在 Lean 中形式化。所有对数均为自然对数，估计均在 $X\to\infty$ 时成立。

## 1. 矩阵和结论

记 $L=\log X,\ \ell=\log L$，令 $Q=2$ 或取第 2 节构造的偶平方自由数，写 $\rho=Q/\varphi(Q)$。定义
$$
 E=\{x\in[2,2X]\cap\mathbb Z:\gcd(x,Q)=1\},\qquad
 \mathcal A=\{a\in(2X,3X]\cap\mathbb Z:Q\mid a\}.
$$
列 $a$ 在行 $x$ 的值为 $H_a(x)=\mathbf1_{\{a+x\ {\rm prime}\}}$。所有被测试的数都大于 $2X$。区间中与 $Q$ 不互素的位置在所有列上都为零，故只要求区分 $E$。有 $|E|=2X/\rho+O(Q)$。

对一套共同的列 $A\subseteq\mathcal A$，若存在非空 $J\subseteq A$ 使
$$
 \{y\in E:H_a(y)=1\ \text{对每个}\ a\in J\}=\{x\},
$$
就称 $J$ 分出了 $x$。不同的行可以使用不同的 $J$。下界中还允许直接读取整行的零一模式，此时同一模式至多正确识别一个位置。

固定任意 $\epsilon>0$，记 $r=\lceil(1+\epsilon)L/\ell\rceil$。

* **全部位置。** 至多 $\lceil(1+\epsilon)L^2/\rho\rceil$ 列就能把所有位置分出，每个 $|J|\le r$。任意删去 $\lfloor cL\rfloor$ 列后仍然成立，允许重新选各行的 $J$。这里 $c$ 为固定常数，满足 $0<c<1+\epsilon$ 且 $1+\epsilon-c+c\log(c/(1+\epsilon))>1$。
* **几乎全部位置。** 至多 $\lceil(1+\epsilon)L^2/(\rho\ell)\rceil$ 列，仍取 $|J|\le r$，可使遗漏比例至多为 $\exp(-c_\epsilon L/\ell)$，其中 $c_\epsilon>0$。反之，正确识别 $1-o(1)$ 比例的行至少需要 $(1-o(1))L^2/(\rho\ell)$ 列，即使允许读取整行模式。
* **较精细的界。** 对第 2 节的小素数乘积，$\rho\sim e^\gamma\ell$，其中 $\gamma$ 为欧拉常数。第 6 节给出遗漏比例为 $o(1/\ell)$ 时的两侧界，分母均为 $\rho(\ell-\log\ell+O(1))$，分子为 $L^2$。此处保留实际的 $\rho$。

例如，取 $X=10,Q=2$，列 22 命中 $\{7,9,15,19\}$，列 24 命中 $\{5,7,13,17,19\}$，列 30 命中 $\{7,11,13,17\}$。三个集合的交集只剩 7。这个例子仅说明分出的含义。

## 2. 单行的命中率

从 $\mathcal A$ 均匀抽一列。对 $x\in E$ 一致地有
$$
 p_x=\Pr(H_a(x)=1)=(1+o(1/\ell))\rho/L. \tag{1}
$$
$Q=2$ 时只需本节末尾使用的定量素数定理。下面给出另一种 $Q$ 及所需精度的来源。

将 $[2X,5X]$ 等分为 $\lceil\ell(\log\ell)^2\rceil$ 段，取整网格点，两端向外取整。用 [Banks、Freiberg、Maynard 的定理 4.2 和式 (4.9)](https://arxiv.org/pdf/1404.5094#page=8)，取 $C=4,\theta=1/3$ 以及固定充分小的 $\epsilon_0>0$。在每个网格端点 $N$ 收集该文的 $Z_{N^{2\epsilon_0}}$，略去 1，所得素数集合记为 $\mathcal Z$。令
$$
 Y=L/\ell^2,\qquad Q=\prod_{p\le Y,\ p\notin\mathcal Z}p.
$$
由 (4.9)，被删素数均 $\gg\ell$，故 $Q$ 为偶数。被删素数中不超过 $\ell(\log\ell)^4$ 者，倒数和由素数定理分部求和得 $O((\log\log\ell)/\log\ell)$。余者由网格点个数给出 $O(1/(\log\ell)^2)$。因此 [Mertens 乘积公式](https://math.colgate.edu/~integers/graham17/graham17.pdf#page=1) 给出 $\rho\sim e^\gamma\log Y\sim e^\gamma\ell$。

有 $\log Q=O(Y)$，最大素因子至多为 $Y$，故 $Q<N^{\epsilon_0}$ 且 $P^+(Q)<N^{\epsilon_0/\log\log N}$。在各端点取定理 4.2 中的 $q_0=Q$，仅保留 $q=Q$ 项。对全部单位类 $b$，按冯·芒戈尔特函数计权的和满足
$$
 \psi(N;Q,b)=\psi(N)/\varphi(Q)+O(X/(\varphi(Q)L^4)).
$$
取 $b=x\bmod Q$，用邻近网格点从内外夹住 $(2X+x,3X+x]$。由[经典 Siegel–Walfisz 定理](https://personal.science.psu.edu/rcv4/Bombieri.pdf#page=2)取模 1，可用 $\psi(N)=N+O(X/L^4)$。网格的相对误差为 $o(1/\ell)$。素数幂总权 $O(\sqrt X L^2)$ 可忽略，因为 $Q=X^{o(1)}$。去掉 $L+O(1)$ 的素数权，再除以 $M=|\mathcal A|=X/Q+O(1)$，即得 (1)。

## 3. 两行同时命中

设 $x,y\in E$ 不同，$\Delta=|x-y|$。我们证明一致上界
$$
 \Pr(H_a(x)=H_a(y)=1)\ll \ell^2/L^2,\qquad
 \Pr(H_a(y)=1\mid H_a(x)=1)\ll \ell^2/(\rho L). \tag{2}
$$
写 $a=Qt$，其中 $t$ 遍历连续 $M$ 个整数。取 $z=M^{1/5}$。对每个不整除 $Q\Delta$ 的素数 $p\le z$，两个数 $Qt+x,Qt+y$ 同为素数，要求 $t$ 避开模 $p$ 的两个不同类。以下 $d,e,v,u$ 均限于由这些素数组成的平方自由数，包括 1。令
$$
 g(d)=2^{\omega(d)}/d,\quad h(d)=\prod_{p\mid d}2/(p-2),\quad G=\sum_{d\le z}h(d),
$$
其中 $\omega(d)$ 计不同素因子。因 $2\mid Q$，各分母均为正。令 $B_d(t)$ 指示 $d$ 的每个素因子都命中禁止类，则 $\sum_t B_d(t)=M g(d)+O(2^{\omega(d)})$，由中国剩余定理即得。

用 Selberg 平方权 $\big(\sum_{d\le z}\lambda_d B_d(t)\big)^2$ 作上界。取
$$
 \lambda_d=\frac{\mu(d)h(d)}{Gg(d)}
 \sum_{\substack{u\le z/d\\(u,d)=1}}h(u).
$$
有 $\lambda_1=1$，而 $h(d)/g(d)=\sum_{v\mid d}h(v)$，展开后各 $uv\le z$ 互异，故 $|\lambda_d|\le1$。主项二次型为
$$
 \sum_{d,e\le z}\lambda_d\lambda_e g([d,e])
 =\sum_{v\le z}\frac1{h(v)}
 \left(\sum_{\substack{d\le z\\v\mid d}}g(d)\lambda_d\right)^2=1/G.
$$
第一步用 $\sum_{v\mid(d,e)}1/h(v)=1/g((d,e))$，第二步由 Möbius 反演，括号内为 $\mu(v)h(v)/G$。误差至多为常数乘 $\big(\sum_{n\le z}\tau(n)\big)^2\ll z^2\log^2(2z)$，这里 $\tau$ 为除数函数，使用了 $2^{\omega([d,e])}\le\tau(d)\tau(e)$。

最后 $\sum_{n\le z}\tau(n)/n\gg\log^2 z$，只取两个因子均不超过 $\sqrt z$ 即可。按 $n$ 中允许的不同素因子之积归组，每个允许素数的正次幂贡献
$$
 \sum_{j\ge1}(j+1)p^{-j}=(2p-1)/(p-1)^2\le 2/(p-2).
$$
其余素数的总乘子至多为 $\prod_{p\mid Q\Delta}(1-1/p)^{-2}\ll\ell^2$。这对 $p\le L$ 用 Mertens 公式，对 $p>L$ 用 $\log(Q\Delta)=O(L)$。所以 $\log^2 z\ll G\ell^2$。将平方权总和除以 $M$，再用 $\log z\asymp L$ 和 (1)，即得 (2)。

## 4. 同时分出全部位置并容许删列

按第一项上界独立有放回抽取 $K=\lceil(1+\epsilon)L^2/\rho\rceil$ 列。出现重复的概率为 $O(K^2/M)=o(1)$。固定一行 $x$，命中次数 $H$ 服从均值 $\nu=Kp_x=(1+\epsilon+o(1))L$ 的二项分布。将 $c$ 略增至仍满足严格不等式的 $c'$。由 $\mathbb E e^{tH}\le\exp(\nu(e^t-1))$，取 $t=\log(c'/(1+\epsilon))$ 得
$$
 \Pr(H<c'L)\le\exp\big(-(1+\epsilon-c'+c'\log(c'/(1+\epsilon))+o(1))L\big)=o(X^{-1}).
$$
同理取充分大的 $C_\epsilon$，有 $\Pr(H>C_\epsilon L)=o(X^{-1})$。

条件于该行完整的命中下标集，命中列仍相互独立，各自服从给定命中 $x$ 的条件分布。这只用抽样的独立性。任选其中 $r$ 个下标，由 (2) 和并集界，这组列的交集还包含其他行的概率至多
$$
 2X(C\ell^2/L)^r\le X^{-\epsilon/2}.
$$
固定整数 $s>4/\epsilon$。任选 $sr$ 个命中下标并按顺序等分为 $s$ 组，全都未分出 $x$ 的概率至多 $X^{-s\epsilon/2}$。在 $c'L\le H\le C_\epsilon L$ 时，需检查的挑法至多
$$
 \binom{\lfloor C_\epsilon L\rfloor}{sr}
 \le(eC_\epsilon L/(sr))^{sr}=\exp(o(L)).
$$
对所有挑法和所有行求并，失败概率仍趋于零。故存在一套无重复的列同时满足以上条件。任删 $\lfloor cL\rfloor$ 列后，每行至少还剩 $(c'-c)L-1>sr$ 个命中下标，取其中任意 $sr$ 个即有一组成功。

## 5. 近乎全部位置的首项

用 $K=\lceil(1+\epsilon)L^2/(\rho\ell)\rceil$ 列，取 $r_0=\lceil(1+\epsilon/3)L/\ell\rceil$。均值至少为 $(1+2\epsilon/3)L/\ell$，故 $\Pr(H<r_0)\le\exp(-c_0 L/\ell)$，其中 $c_0>0$ 只依赖 $\epsilon$。有足够命中时取最先的 $r_0$ 个，条件失败概率至多 $2X(C\ell^2/L)^{r_0}\le X^{-\epsilon/6}$。取遗漏行数的期望即得结论，可减小指数常数。重复列最终并为一列，不影响交集。

反过来，每列命中数至多为 $(1+o(1/\ell))2X/L$，对 $(a,a+2X]$ 用第 2 节的普通素数定理即可。若固定 $0<\delta<1$ 且 $K\le(1-\delta)L^2/(\rho\ell)$，行均命中次数至多为 $(1-\delta+o(1))L/\ell$。令 $h=\lfloor(1-\delta/2)L/\ell\rfloor$，由 Markov 不等式，至少固定正比例的行命中次数不超过 $h$。把列数补到上限的整数部分 $K_0$，补位均填零，这些行的模式总数至多
$$
 \sum_{j=0}^h\binom{K_0}{j}\le (h+1)(eK_0/h)^h\le \exp((1-\delta/2+o(1))L)=o(|E|).
$$
因此任意解码法都将遗漏固定正比例的行。

## 6. 小素数乘积的次项

此节取第 2 节构造的乘积，令 $D=\ell-\log\ell$。由 (2) 得条件命中率至多为 $C_0\ell/L$。取固定 $C_1>\max(1,\log C_0+2)$，定义
$$
 K_+=\left\lceil\frac{L^2}{\rho(D-C_1-2)}\right\rceil,\qquad
 K_-=\left\lfloor\frac{L^2}{\rho(D+4)}\right\rfloor.
$$
使用 $K_+$ 列时可以将遗漏比例降到 $\exp(-c_* L/\ell^3)$，其中 $c_*>0$。事实上令 $r_1=\lceil L/(D-C_1)\rceil$，一组 $r_1$ 次命中未能分出的条件概率至多 $2X(C_0\ell/L)^{r_1}\le e^{-L/\ell}$。由 (1)，命中均值 $\nu$ 至少比 $r_1$ 大 $L/\ell^2$，且 $\nu=O(L/\ell)$。二项下尾界 $\exp(-(\nu-r_1)^2/(2\nu))$ 给出所需指数，再同第 5 节取期望。

若 $K\le K_-$，则平均命中次数至多为 $(1+o(1/\ell))L/(D+4)$。取 $h=\lfloor L/(D+3)\rfloor$，至少 $\gg |E|/\ell$ 行命中次数不超过 $h$。这些行的模式数取对数，至多为
$$
 \log(h+1)+h\log(eK_-/h)
 \le O(\ell)+h(D+1-\gamma+o(1))\le L-\Omega(L/\ell),
$$
这里用了 $\log\rho=\log\ell+\gamma+o(1)$。模式数为 $o(|E|/\ell)$，故必遗漏至少常数倍 $1/\ell$ 的比例。

上述下界只限制用指定范围内的平移逐行识别位置。它没有给出计算某个汇总统计量的下界。整个构造是存在性证明，未估计寻找平移或解码的时间。
