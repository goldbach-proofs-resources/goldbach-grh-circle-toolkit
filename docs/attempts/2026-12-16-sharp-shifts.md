# 平方根处的 Möbius 除数和与任意有界数列的大相关位移

纸面推导，未经形式化或外部评审。下面给出一个与具体任务无关的估计。移动端点保留严格不等号。对同一列数据，每个位移还可自行挑选一个子区间。结论允许少量位移例外。

## 1. 结论

令 $X$ 为充分大的整数，$L=\log X$。记 $\mu$ 为 Möbius 函数，$\tau$ 为正约数个数，$e(t)=\exp(2\pi it)$。在 $1\le n\le 3X$ 定义

$$
 c(n)=\mu^2(n)\sum_{d\mid n,\ d^2<n}\mu(d),
$$

在其他整数上补零。也允许在内和再要求 $d>\sqrt X/L^B$，其中 $B>0$ 是固定常数。

设 $|f(m)|\le1$ 是 $1\le m\le 2X$ 上的任意复数列，可以随 $X$ 改变。固定符号 $\sigma=\pm1$。对 $1\le j\le 2X$ 令
$$
 V(j)=\max_{I\subseteq[1,2X]}\left|\sum_{m\in I} f(m)c(j+\sigma m)\right|,
$$
其中 $I$ 取任意整数区间。固定 $A>0,\ \epsilon>0$，则
$$
 \#\{j: V(j)>X/L^A\}\ll_{A,B,\epsilon} L^{4A+\epsilon}.                 \tag{1}
$$
更强地，对任意 $H\ge L^{4A+\epsilon}$ 个互异位移组成的集合 $J$，有
$$
 \frac1H\sum_{j\in J}V(j)=o(X/L^A).                                  \tag{2}
$$
对每个 $j$ 取达到最大值的区间 $I_j$，再乘模为 1 的共轭相位 $\beta_j$ 使该和等于 $V(j)$。零和时取 $\beta_j=1$。下文直接估计这些和的平均。$f$ 必须为所有位移共用。若对每个位移重新挑选整列 $f$，证明中的大筛步骤失效。没有声称指数最优。

## 2. 端点与平方因子

以下隐常数可依赖固定参数。取
$$
 0<\eta<\min(1,\epsilon/4),\quad Y=L^{A+\eta},
 \quad Y_0=L^{A+2},\quad D_0=\sqrt X/L^F
$$
其中 $F>2A+B+10$。先舍去 $n<X/L^{A+4}$ 的项。对每个 $j$，$m\mapsto n=j+\sigma m$ 单射，故损失至多 $\sum_{n<X/L^{A+4}}\tau(n)\ll XL^{-A-3}$。把保留的 $n$ 范围并入 $I_j$。对 $d\le D_0$，$d^2<n$ 自动成立。分成以下两段，均与原来的 $d$ 范围相交。

* 在 $d\le D_0$ 用 $\mu^2(n)=\sum_{s^2\mid n}\mu(s)$ 并截至 $s\le Y_0$。
* 在 $D_0<d\le\sqrt{3X}$ 同样展开并截至 $s\le Y$。

设 $[u,v]$ 表示最小公倍数。在任一段 $\mathcal D$ 上令 $K=1+\log(\sqrt{3X}/\max(1,\inf \mathcal D))$。空段略过。因 $(s^2,d)=\sum_{g\mid s^2,\ g\mid d}\varphi(g)$，
$$
 \sum_{d\in\mathcal D}\frac1{[s^2,d]}
 \le\frac1{s^2}\sum_{g\mid s^2}\varphi(g)\sum_{d\in\mathcal D,\ g\mid d}\frac1d
 \ll K\tau(s^2)/s^2 .
$$
正倍数的个数至多 $3X/[s^2,d]$，故截至 $s\le Z$ 的损失每个 $j$ 至多 $X K Z^{-1+o(1)}$，这里 $Z=Y_0$ 或 $Y$。两段分别有 $K\ll L$ 与 $K\ll_F 1+\log L$，损失均为 $o(X/L^A)$。使用了 $\tau(s^2)=s^{o(1)}$，逐素数幂比较 $2u+1$ 和 $p^{\delta u}$ 即得。

## 3. 不规则区间的有限网格

令 $W=\lceil X/L^{3A+12}\rceil$，写 $[t]_W=\lfloor t/W\rfloor$。将 $I_j$ 在 $m$ 上向内取整到整格，最后一个不足整格的部分也可删去。大段的条件 $d^2<n$ 改为
$$
 [d^2]_W<[j]_W+\sigma[m]_W .
$$
这一条件只可能在 $|n-d^2|\le3W$ 改变。固定 $j,s,d$，两种取整所影响的 $m$ 处在有界个长度 $O(W)$ 的区间内，还要求 $[s^2,d]\mid n$。故总损失不超过
$$
 O\left(\sum_{s\le Y_0}\sum_{d\le\sqrt{3X}}
       (1+W/[s^2,d])\right)\ll Y_0\sqrt X+WL=o(X/L^A).
$$
取整后仍有 $n>0$。在展开频率前做这一步，便能直接按倍数计费。

小段只需展开区间 $I_j$。大段还要展开网格不等式。取整数周期 $P=20\lceil X/W\rceil+20$。区间指示写成 $[m]_W$ 的有限 Fourier 级数，第二个条件是 $[j]_W+\sigma[m]_W-[d^2]_W$ 落在 $1,\ldots,\lfloor P/2\rfloor$。实际差在 $(-P/2,P/2)$ 内。几何级数给出每个频率 $\ell$ 的归一化系数绝对值 $\ll (1+|\ell|_P)^{-1}$，其中 $|\ell|_P$ 是到 $P\mathbb Z$ 的距离。这个上界与端点无关。于是两次展开的总代价 $\ll(1+\log P)^2=L^{o(1)}$。区间系数可先除以上界再并入 $\beta_j$。

## 4. 分母与 Möbius 消去

先在取整后的表达式上展开
$$
 1_{[s^2,d]\mid n}=\frac1{[s^2,d]}
       \sum_{r\mid [s^2,d]}\ \sum_{b\bmod r}^{*}e(bn/r).
$$
星号指既约分子，含分母 1 的常数项。只有平方自由的 $s,d$ 有贡献。写 $d=uv$，$u=(s,d)\mid s,\ (s,v)=1$，则 $[s^2,d]=s^2v$。所有能出现的 $r$ 唯一写为
$$
 r=ah,\quad a\mid s^2,\quad (h,s)=1,\quad h\mid v .
$$
特别地 $h$ 平方自由。固定 $s,r$，在 $d\le T$ 上每个分子的系数为
$$
 C_{s,r}(T)=\frac{\mu(h)}{s^2h}\sum_{u\mid s}\mu(u)
               \sum_{\substack{w\le T/(uh)\\(w,sh)=1}}\frac{\mu(w)}w .       \tag{3}
$$
其他分母系数取零。这一式先按 $v=hw$ 分解，再用 $\mu(hw)=\mu(h)\mu(w)$。大段所需的是两个端点的差。

令 $R=\exp(M(\log L)^2)$，$M>10A+30$。对 $r\le R$ 先**不做**第 3 节的 Fourier 展开。对每个 $m,j$，大段的网格限制给出的 $d$ 仍为连续整数区间，非空时涉及的部分和端点均至少为 $D_0-1$。小段取 $T=D_0$。因此 (3) 中所有非空末和的上端至少为 $X^{.4}$。用经典估计
$$
 M_1(t)=\sum_{v\le t}\frac{\mu(v)}v\ll \exp(-c\sqrt{\log t}),\qquad t\ge2.
$$
这可由 [Lee 与 Leong，定理 1.1 式 (9)](https://arxiv.org/pdf/2208.06141#page=2) 部分求和得到，级数在无穷处的和由 $1/\zeta(1+z)\to0$ 和 Abel 极限定理确定为零。对于互素条件，记 $b\mid Q^\infty$ 表示 $b$ 的所有素因子都整除 $Q$。逐素数卷积给出
$$
 \sum_{\substack{w\le t\\(w,Q)=1}}\mu(w)/w
 =\sum_{b\le t,\ b\mid Q^\infty} M_1(t/b)/b .                     \tag{4}
$$
取 $Q=sh\le 3X$。对于 $\theta=1/\log L$，
$$
 \prod_{p\mid Q}(1-p^{-1+\theta})^{-1}=L^{o(1)} .
$$
确实 $p>L$ 各对数项 $\ll1/L$，总数 $O(L)$。在 $p\le L$ 上用 $p^\theta\le e$ 与 $\sum_{p\le L}1/p\le e\log\zeta(1+1/\log L)\ll1+\log\log L$。在 (4) 中 $b>\sqrt t$ 的尾由此至多 $O(t^{-\theta/2}L^{o(1)})$，其余用 $M_1$。当 $t\ge X^{.4}$ 时，每个末和 $\ll e^{-c'\sqrt L}$。于是 $r\le R$ 的全部项都可逐点舍去，因为 $Y_0 R^2=\exp(o(\sqrt L))$。

## 5. 剩余分母的大筛

现在对 $r>R$ 用第 3 节的 Fourier 展开，并固定两个频率。吸收 $j,m$ 的相位后，仍记相应权为 $\beta_j,f(m)$，模都至多 1。$d$ 只多出一个模为 1 的相位 $w_d$，小段 $w_d=1$。每个分子的系数 $C_{s,ah}$ 满足
$$
 |C_{s,ah}|\le L^{o(1)}/(s^2 h).                                    \tag{5}
$$
小段由 (3)(4) 及 $M_1(t)\ll1$。大段中给定 $u$ 后，$w$ 在 $D_0/(uh)$ 到 $\sqrt{3X}/(uh)$ 之间，其倒数和 $O_F(1+\log L)$，所以可以按绝对值求和。两段均有 $\tau(s)=L^{o(1)}$。

下式的 $f(m)$ 取遍原区间 $1\le m\le2X$，相位已吸收，区间限制已分离。固定 $s,a$，将 $h$ 限于 $h\le H_0$ 的任一子集。记 $F(\alpha)=\sum_m f(m)e(\sigma m\alpha)$，$Z(\alpha)=\sum_{j\in J}\beta_j e(j\alpha)$。分数 $b/(ah)$ 的圆周间距至少为 $1/(aH_0^2)$，所以
$$
 \sum_{h,b}^{*}|F(b/(ah))|^2\ll(X+aH_0^2)\sum_m |f(m)|^2 .            \tag{6}
$$
这是加法大筛，亦见 [Tao 讲义命题 6](https://terrytao.wordpress.com/2015/01/10/254a-notes-3-the-large-sieve-and-the-bombieri-vinogradov-theorem/)。直接证明时在每个频点取长为上述间距的不交圆弧，用圆弧上 $|F|^2$ 的平均值加 $\int |(|F|^2)'|$ 控制中心值。相加后用 Parseval 及 $\|F'\|_2\ll X\|F\|_2$ 即得。

另一边补齐分子再用正交性。写 $\mathcal H$ 为所取的 $h$ 集合，$K_1=\sum_{h\in\mathcal H}1/h$。只要 $ah>R$，有
$$
 \sum_{h\in\mathcal H}\frac1{(ah)^2}
         \sum_{b\bmod ah}^{*}|Z(b/(ah))|^2
 \le \sum_{h\in\mathcal H}\frac1{ah}
          \sum_{\substack{j,j'\in J\\ ah\mid j-j'}}1
 \le a^{-1}(H K_1+H^2 L^{-M+o(1)}).                               \tag{7}
$$
对 $j\ne j'$，令 $v=|j-j'|$。此时 $h\mid v$ 且 $h>R/a$，故倒数和不超过
$(a/R)^\theta\prod_{p\mid v}(1-p^{-1+\theta})^{-1}\le L^{-M+o(1)}$。这使得 $J$ 无需等距。

将 (5) 至 (7) 代入 Cauchy 不等式，固定 $s,a$ 的平均贡献至多
$$
 X L^{o(1)}\left(1+\frac{aH_0^2}{X}\right)^{1/2}
 \frac{\sqrt a}{s^2}\left(\sqrt{K_1/H}+L^{-M/2}\right).               \tag{8}
$$

## 6. 只保留靠近平方根的频率

对两段均令 $H_*=\sqrt X\exp(-(\log L)^3)$。若 $h\le H_*$，(5) 的 $L^{o(1)}$ 可换为 $O_D(L^{-D})$，对任意固定 $D>0$ 成立。小段直接用 (3)(4)，因末和上端至少为 $\exp((\log L)^3/2)$。大段的 $w_d$ 在 $[d^2]_W$ 的每个固定值上为常数，这样的连续区间只有 $O(L^{3A+12})$ 个。将每个非空区间写成两个部分和之差后，上端仍至少为 $\exp((\log L)^3/2)$。由 (4)，两项节省分别是 $\exp(-c''(\log L)^{3/2})$ 与 $\exp(-(\log L)^2/4)$ 乘 $L^{o(1)}$，足以支付网格。于是这些 $h$ 在 (8) 即使取 $K_1\ll L$，再求和并付展开费用后也可忽略。

其余 $h$ 均有 $K_1\ll1+(\log L)^3=L^{o(1)}$。小段 $H_0=D_0$，故 $aH_0^2\le X$。对 (8) 的系数求和得
$$
 \sum_{s\le Y_0}s^{-2}\sum_{a\mid s^2}\sqrt a\le
 \sum_{s\le Y_0}\tau(s^2)/s=L^{o(1)}.
$$
大段 $H_0=\sqrt{3X}$，系数求和至多常数乘 $\sum_{s\le Y}\tau(s^2)=L^{A+\eta+o(1)}$。这样，除去已经单独估计的损失，(2) 的左边至多
$$
 X L^{A+\eta+o(1)}(H^{-1/2}+L^{-M/2}).
$$
取 $H\ge L^{4A+\epsilon}$ 即得 (2)，由此也得 (1)。这里对平方根附近的频率仍然使用了位移的平均。对单个位移直接取 $H=1$ 不会给出同样的节省。
