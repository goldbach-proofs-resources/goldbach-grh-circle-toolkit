# 反射余类的逐模分布不强制出现指定互补对

纸面推导，尚未形式化或外审。下面构造一族无权整数集。即使在很宽的模数范围内，每个指定余类的计数都接近素数的参照值，仍可能缺少一个预先指定的和。构造同时控制较小范围内的全体互素余类，并且对区间一致。

## 1. 两种分布条件

令 N 为充分大偶数，$L=\log N,\ \ell=\log L$，
$$
 z=\exp(\ell^2),\qquad H=\exp(\ell^4),\qquad Q=\sqrt N/H^2 .
$$
设 $\lambda(n)=(-1)^{\Omega(n)}$，$\Omega$ 计重数。存在 $\mathcal A_N\subseteq[2,N-1]\cap\mathbb Z$，使

* 每个 $a\in\mathcal A_N$ 都和 N 互素，没有不超过 z 的素因子，且 $m=N-a>1$ 满足 **$\lambda(m)=+1$**。
* $\mathcal A_N\cap(N-\mathcal A_N)=\varnothing$。
* 写 $I\subseteq[2,N-1]$ 为任意实区间，$\mathcal L(I)=\int_I dt/\log t$。对任意固定 $A>0,\ 0<\epsilon<1$，以下估计当 N 充分大时成立。首先，对所有 $1\le d\le N^{1-\epsilon}$ 且 $(d,N)=1$，
$$
 \max_I\left|
 \#\{a\in\mathcal A_N\cap I:d\mid N-a\}
 -\frac{\mathcal L(I)}{\varphi(d)}\right|
 \ll_{\epsilon,A}\frac{N}{dL^A}.                               \tag{1}
$$
若 $(d,N)>1$，左侧的集合为空。其次有
$$
 \sum_{q\le Q}\max_{(a_0,q)=1}\max_I
 \left|\#\{a\in\mathcal A_N\cap I:a\equiv a_0\bmod q\}
   -\frac{\mathcal L(I)}{\varphi(q)}\right|
 \ll_A NL^{-A}.                                                \tag{2}
$$
这里 $Q>N^{1/2-\epsilon}$ 对每个固定 $\epsilon>0$ 最终成立，但 $Q$ 小于通常带固定对数幂损失的平方根水平。到接近 1 水平的 (1) 只针对指定的反射余类，不是全部余类。

即使对 $a\in\mathcal A_N$ 的补数单独要求为真素数，表示也为零，因为素数的 Liouville 值为 $-1$。另一方面，对 $d\le N^{1-\epsilon},(d,N)=1$ 的任意区间 $I_d$ 和系数 $|b_d|\le\tau(d)^C$，(1) 的误差按 $|b_d|$ 逐项加权求和后仍为 $O_{A,C,\epsilon}(NL^{-A})$。只须预先增大 A，使用 $\sum_{d\le N}\tau(d)^C/d\ll_C L^{O_C(1)}$，后者按素数乘积逐项上界即得。这里 $\tau(d)$ 是正约数个数，$C\ge0$ 固定。

## 2. 用到的 Liouville 平均

记
$$
 E_x(q)=\max_{a\bmod q}\max_{J\subset[1,x]}
  \left|\sum_{n\in J,\ n\equiv a\bmod q}\lambda(n)\right|
$$
其中 J 是区间，这里的 a 可以不是单位。对每个固定 $B>0$，有常数 $C_B$ 使
$$
 \sum_{q\le\sqrt x/(\log x)^{C_B}} E_x(q)\ll_B x(\log x)^{-B}.    \tag{3}
$$

说明采用的输入与转化。首先，[Davenport 界，见 Green–Tao 式 (1.1)](https://arxiv.org/pdf/0807.1736#page=2) 给 $\sum_{n\le x}\mu(n)e(\alpha n)\ll_B x(\log x)^{-B}$，一致于 $\alpha\in\mathbb R$，$e(t)=\exp(2\pi it)$。因 $\lambda(n)=\sum_{b^2\mid n}\mu(n/b^2)$，对 $b\le x^{1/4}$ 逐项使用该界，对其余 b 直接计数，得到 $\lambda$ 的同一界。展开单个剩余类的加法字符后，每个类的和都满足此界，单位类的平均也满足。因此满足 [Granville–Shao 定理 1.1(b) 的式 (1.2)](https://arxiv.org/pdf/1706.05710#page=2)。$\lambda$ 完全乘性，属于该文的 $\mathcal C$，其卷积逆函数是 $\mu^2$。它在素数上恒为 $-1$，限制到素数后的 BV 正是[经典素数 BV](https://wiki.math.ntnu.no/_media/ma3001/2025h/analyticnumbertheory/bombieri--vinogradov.pdf#page=12)，用各单位类平均替换公共主项最多损失常数 2。由该定理，固定右端点 x 的单位类对单位平均之差满足 (3) 的范围和结论。

要把平均项也删去，注意
$$
 \sum_{\substack{n\le x\\(n,q)=1}}\lambda(n)
 =\sum_{e\mid q}\mu^2(e)\sum_{n\le x/e}\lambda(n).
$$
逐素数校验即可。对 $q\le\sqrt x$，求和端点 $x/e\ge\sqrt x$，故绝对值为 $O_B(x(\log x)^{1-B})$。乘 $1/\varphi(q)$ 求和仅多损失对数幂。这里以及下文允许预先取更大的 B。

再把固定端点改成可任选区间。按宽度 $x/(\log x)^{B+4}$ 对前缀端点分格，取所有非零整格端点及 x。固定端点估计可先选更大指数，支付格数及各端点的分布范围。取整损失求和至多
$\sum_{q\le\sqrt x}(1+x/(q(\log x)^{B+4}))\ll_B x(\log x)^{-B}$。任意区间作两前缀之差。最后，若 $(a,q)=g$，则写 $n=gn'$，提出 $\lambda(g)$，在尺度 $x/g$、模数 $q/g$ 上得到一个单位类。以所有 $g\le\sqrt x$ 求和支付最大值。因为 $q/g\le\sqrt{x/g}/(\log x)^{C_B}$ 且 $\log(x/g)\ge(\log x)/2$，仅损失一个对数，增大指数可吸收。这证明 (3)。

## 3. 带权样本与有限容斥

设 $P=\prod_{p\le z}p,\ C_z=\prod_{p\le z}(1-1/p)^{-1}\ll\log z$，p 为素数。先定义抽样概率
$$
 w(a)=\frac{C_z}{\log a}\,1_{(a,P)=1}\big(1+\lambda(N-a)\big),
 \qquad \sqrt N\le a\le N-1,
$$
其余取零。这里 $C_z\ll\log z$ 是初等乘积界，可比较 $\zeta(1+1/\log z)$，利用 $p^{-1}-p^{-1-1/\log z}\le (\log p)/(p\log z)$ 及 $\sum_{p\le z}(\log p)/p\ll\log z$，最后一式由 $\sum_{p\le z}\lfloor z/p\rfloor\log p\le\log(\lfloor z\rfloor!)$ 得到。也可只用较弱的 $C_z\ll (\log z)^3$，由 $p^{1/\log z}\le e$ 及 $\sum_{p\le z}1/p\le e\log\zeta(1+1/\log z)$ 即得。故 $0\le w(a)=o(1)$。暂不要求 $(a,N)=1$。

考察 $q\le N^{1-\epsilon}$，$(a_0,q)=1$ 的类及任意区间。证明 (2) 时在这一步单取 $\epsilon=1/2$，因为 $Q<\sqrt N$。先估计去掉 $C_z/\log a$ 的和。写 $R=\lfloor\ell^2\rfloor$，在
$$
 1_{(a,P)=1}=\sum_{\substack{h\mid P\\h\mid a\\\omega(h)<R}}\mu(h)
       +O\left(\sum_{\substack{h\mid P\\h\mid a\\\omega(h)=R}}1\right)
$$
中，余项来自容斥恒等式 $\sum_{j=0}^{R-1}(-1)^j\binom{t}{j}=(-1)^{R-1}\binom{t-1}{R-1}$（$t\ge R$）。所用 $h\le z^R\le H$，且与 q 不互素时该条件为空。因
$$
 \sum_{\substack{h\mid P\\\omega(h)=R}}\frac1h
 \le \frac{(\sum_{p\le z}1/p)^R}{R!}
 \ll_A L^{-A},
$$
用中国剩余定理计量余项，每个 h 至多 $N/(qh)+1$ 行，故总成本 $\ll_A N/(qL^A)+H$。常数部分 1 在主和中也可直接计数，截断 Euler 积的尾用同一容斥估计（或以独立概率 $1/p$ 取期望）。若区间与 $[\sqrt N,N-1]$ 的交集长为 V，此部分等于
$$
 \frac Vq\prod_{\substack{p\le z\\p\nmid q}}(1-1/p)
       +O_A(N/(qL^A)+H).
$$
再乘 $C_z$ 后，主系数与 $1/\varphi(q)$ 仅差 $O_A(1/(qL^A))$，因为 $\sum_{p\mid q,\ p>z}1/p\le L/(z\log2)$ 且 $q/\varphi(q)\ll 1+L$。由于 $H=N^{o(1)}$，它在当前范围也可吸收。

**目标余类。** 取 $q=d,\ a_0\equiv N\bmod d$，$(d,N)=1$。在 Liouville 部分写 $N-a=dk$。固定与 d 互素的 h 后，$h\mid a$ 等价于
$$
 k\equiv Nd^{-1}\pmod h .
$$
从 $\lambda(dk)$ 提出 $\lambda(d)$，k 的范围为 $[1,N/d]$ 内某个区间。故全部 h 的误差绝对值之和至多
$$
 \sum_{h\le H} E_{N/d}(h)\ll_{\epsilon,A}\frac N{d L^A}.
$$
这是利用了 $N/d\ge N^\epsilon$，故 H 低于 (3) 的上限。若 h 和 N 有公因子，(3) 允许非单位类。

**全部余类。** 对任意 $(a_0,q)=1$，$(h,q)=1$ 时，$a\equiv a_0\bmod q,\ h\mid a$ 给 $N-a$ 指定一个模 $qh$ 的剩余类。故当 $q\le Q$，两次求和的误差至多
$$
 \sum_{q\le Q}\sum_{h\le H}E_N(qh)
 \le \sum_{v\le QH}\tau(v)E_N(v)\ll_A NL^{-A}.
$$
最后一步用 $QH=\sqrt N/H$、(3) 和 Cauchy 不等式。第二个平方和以 $E_N(v)\le 1+N/v$、$\tau^2\le\tau_4$ 得 $\sum\tau(v)^2E_N(v)\ll NL^4$。

对这两种情形均可用部分求和放回 $C_z/\log a$，误差指数按需预先增大。补回积分下端 $[2,\sqrt N]$ 的费用至多 $O(\sqrt N/\varphi(q))$。再令 $w(a)=0$ 于 $a=N-1$、$a=N/2$ 和 $(a,N)>1$。对所测的任意单位类，最后一类删去的项只可能由 $p\mid N,\ p>z,\ p\nmid q$ 引起。按每个这样的 p 至多 $N/(qp)+1$ 个位置，合计 $\ll NL/(qz)+L$。这就证明权 w 同时满足 (1)(2) 的计数估计。$(d,N)>1$ 时剩余样本的目标余类必空。

## 4. 舍入为集合和适用边界

将 $[1,N-1]$ 中每个无序互补对 $\{a,N-a\}$ 独立处理，分别以 $w(a),w(N-a)$ 的概率选择单个端点，以剩余概率两个都不选。中心单点永不选取。权的上确界趋于零，概率合法。对每个区间和每个模 q 的剩余类，计数是至多 $N/q+1$ 个独立零一变量之和，期望等于该区间与余类上的权和。由 [Hoeffding 不等式](https://doi.org/10.1080/01621459.1963.10500830)，偏差超过 $L\sqrt{1+N/q}$ 的概率至多 $2e^{-2L^2}$。这里只需考虑 $q\le N$，更大的模数每个区间内至多一个位置，偏差至多 1。区间与余类的不同取法总共 $O(N^4)$，故存在同时满足全部界的集合。该选择不依赖于 A 或 $\epsilon$。

对 (1)，$L\sqrt{1+N/d}=o_{\epsilon,A}(N/(dL^A))$。对 (2)，误差求和至多 $O(L\sqrt{NQ})$，足够。所有保留下来的 a 自带 $\lambda(N-a)=1$，因而第 1 节所列零值均严格成立。

该模型只针对一个给定的 N。每次可取不同集合，没有声称存在一列同时作用于所有 N 的无限集合。模型也不能代替真实素数。事实上可在舍入时再要求入选的真素数只占 $o(1)$ 的比例。由 $\pi(N)\ll N/L$ 与 $\sup w=o(1)$，入选素数的期望为 $o(N/L)$，用 Markov 不等式可将此条件与上面的高概率事件相交，(1) 取 $d=1$ 给出集合规模 $\sim N/L$。

这说明两类分布输入与小素数排除条件合在一起，仍不足以推断指定互补对的存在。该推导不涉及对真实素数集合的否定结论。
