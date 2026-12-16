# 混合模数的剩余类估计与半素数检验仍容许零配对

**研究草稿，尚未形式化或经过人工同行评审。** 给定一个偶数，能否从单个集合的剩余类分布，以及它在互补位置上的半素数计数，推出集合中有两个数相加等于这个偶数？下文构造一个只含合数的集合。它在两类检验中都有很小的总误差，却从不同时选中互补的两个位置。

本文只讨论这些统计条件的逻辑强度。所有因子都是通常整数的真实素因子，半素数计数的参照是下文的筛权 $B$。集合随偶数及预先指定的检验族改变。构造没有对真实素数的配对数量作出判断。

## 1. 命题和量词

取充分大的偶数 $N$，所有对数均为自然对数。写

$$
\begin{aligned}
I&=[N/4,3N/4], & L&=\log N, & \mathcal L(J)&=\int_J\frac{dt}{\log t},\\
z&=\exp(\sqrt L), & y&=z^2, & Z&=\exp\left(\frac{L^{2/3}}{(\log L)^3}\right),\\
E&=\exp(L^{2/3}), & Q&=N/E .
\end{aligned}
$$

记 $P^-(n)$ 为最小素因子，$\varphi$ 为欧拉函数。乘积及求和中的 $p,q,r,s$ 均指素数。定义

$$
 C_v=\prod_{p<v}(1-1/p)^{-1},\qquad
 B(n)=\frac{C_z}{\log n}1_{P^-(n)\ge z},\qquad
 \mathcal Q=\{q\text{ 素数}\mid z\le q<y\}.
$$

一次检验 $i$ 为每个 $q\in\mathcal Q$ 指定一个实系数 $|c_{iq}|\le1$ 和一个可为空的区间 $J_{iq}\subset[N/(4q),3N/(4q)]$，计算

$$
 S_i(f)=\sum_{q\in\mathcal Q}c_{iq}\sum_{r\in J_{iq}} f(N-qr).
$$

**先给定**任意至多 $\exp(z^{1/3})$ 个这样的检验。拟证明存在**同一个**集合 $\mathcal A\subset I\cap\mathbb Z$，同时满足以下条件。

* 每个 $n\in\mathcal A$ 都满足 $P^-(n)\ge Z$。两个整数 $n,N-n$ 都是合数，且 $N-n\notin\mathcal A$。
* 对每个固定 $A>0$，剩余类的总误差满足

$$
 \sum_{hk^2\le Q}
 \max_{\substack{a\bmod hk,\ (a,hk)=1\\(N-a,hk)=h}}
 \sup_{J\subset I}
 \left|\#\{n\in\mathcal A\cap J\mid n\equiv a\bmod hk\}
       -\frac{\mathcal L(J)}{\varphi(hk)}\right|
 \ll_A NL^{-A}. \tag{1}
$$

* 对每个固定 $A>0$，所有预先指定的检验满足

$$
 \max_i|S_i(1_{\mathcal A})-S_i(B)|\ll_A NL^{-A}. \tag{2}
$$

这里 $h,k$ 是正整数，$J$ 遍历子区间，空的最大值取零。两式都是绝对误差界，不能当作每个小区间上的相对误差界。式 (1) 包含两个有用的范围。对 $d\le\sqrt Q$，给定任意单位类，取 $h=(N-a,d)$ 和 $k=d/h$ 即有 $hk^2\le d^2$。对 $(d,N)=1$ 的指定类 $a=N\bmod d$，取 $h=d,k=1$，可一直取到 $d\le Q$。这些是对所构造集合的估计。

例如，在全部 $1\le b\le2$ 上统计 $N-n=qr$ 且 $r\ge N/z^b$ 的情形，只需把每个 $J_{iq}$ 与这一半直线相交，系数取 1。由于 $q<y<r$，分解唯一，阈值变化只产生 $O(N)$ 个不同的检验。第 5 节给出参照计数及其量级。

## 2. 在合数上放置概率

令 $\mathcal P$ 为区间 $[Z^{32},Z^{64}]$ 内的素数集，$\beta=\sum_{s\in\mathcal P}1/s$。取完全积性函数 $g$，在 $p\ge y$ 时令 $g(p)=-1$，在 $p<y$ 时任取 $g(p)=\pm1$。暂不固定这些可选符号。令

$$
 w_0(n)=\frac{C_Z}{\log n}1_{P^-(n)\ge Z}
            \frac{\sum_{s\in\mathcal P}1_{s\mid n}}{\beta},
 \qquad w(n)=w_0(n)(1+g(N-n)).
$$

每个正权位置都带有一个小于 $N/4$ 的素因子 $s$，且 $N-n$ 为素数时权重自动为零。由 [Mertens 公式](https://zteitler.github.io/analytic-number-theory-notes/sec-mertens.html)，$\beta\to\log 2$ 且 $C_Z\sim e^\gamma\log Z$。每个位置至多有 $L/(32\log Z)$ 个标记因子，所以

$$
 0\le w(n)\le\frac{2e^\gamma}{32\log 2}+o(1)<1/2.
$$

第 3、4 节证明无论怎样选择符号，$w$ 均满足 (1) 的加权版本。第 5 节将 $w_0$ 与参照 $B$ 比较。第 6 节才固定符号和选择集合。

## 3. 小素数任意赋号时的消去估计

对上述任意 $g$，当 $E\le x\le N$、$D\le\sqrt x E^{-1/3}$ 时，拟用的估计为

$$
 \sum_{l\le D}\tau(l)^2
 \max_{c\bmod l}\ \sup_{J\subset[x/4,3x/4]}
 \left|\sum_{a\in J,\ a\equiv c\bmod l}g(a)\right|
 \ll_A xL^{-A}. \tag{3}
$$

这里 $\tau$ 是除数个数，最大值允许非单位类。调用 Möbius 函数的 Bombieri–Vinogradov 定理，参见 [Shao，第 961 页的例外集形式](https://msp.org/ant/2017/11-4/ant-v11-n4-p06-p.pdf#page=3)及 [Le Boudec，EPFL 习题 4 的求和形式](https://wiki.epfl.ch/tan-tnt/documents/TNT%202014-2015/Sheet%203.pdf#page=2)。用到的是单位类上 $\sum_{n\le t,\ n\equiv c(l)}\mu(n)$ 的绝对值，先对类取最大再对 $l\le\sqrt t/(\log t)^{B(A)}$ 求和，结果为 $O_A(t/(\log t)^A)$。

先去掉 $\tau(l)^2$，只考虑单位类，并允许 $x\ge E^{1/2}$。写 $g=\mu*f$，则 $f=1*g$，这里 $1$ 为常函数。$0\le f(p^j)\le j+1$，且 $p\ge y$ 时 $f(p^j)=1_{2\mid j}$。令 $\sigma=1-1/\log y$，由欧拉乘积和 Mertens 估计，

$$
 \sum_{d\ge1}\frac{f(d)}{d^\sigma}
 \le\prod_{p<y}(1-p^{-\sigma})^{-2}
     \prod_{p\ge y}(1-p^{-2\sigma})^{-1}\ll L^{O(1)}.
$$

第一项用 $p^{1/\log y}\le e$ 估计一次项，其余幂次的和有界。令 $H=E^{1/8}$。于是 $\sum_{d>H} f(d)/d\ll L^{O(1)}\exp(-L^{1/6}/16)$。对 $d\le H$，固定端点 $t\in[x/4,3x/4]$，将 $d$ 约掉后仍是单位类，且 $D\le \sqrt{t/d}\,2E^{-1/3+1/16}$。因 $\log(t/d)\gg L^{2/3}$，上述定理对每个 $d$ 省任意对数幂，乘 $f(d)$ 求和只多出 $\sum f(d)/d\ll L^{O(1)}$，这里的和限于 $d\le H$。

**卷积尾部不能逐模数使用同一个平凡界。** 令 $r(n)=\sum_{d\mid n,\ d>H}f(d)$。由上段有 $\sum_{n\le x} r(n)\ll_A xL^{-A}$，且 $r\le\tau_3$，$\tau_3$ 计有序三因子分解。利用 $\sum_{n\le x}\tau_3(n)^3\ll xL^{O(1)}$ 和 Cauchy–Schwarz 不等式得 $\sum r(n)^2\ll_A xL^{-A}$。固定阶除数矩的界可由在 $s=1+1/\log x$ 的欧拉乘积得到，一次项为常数倍的 $p^{-s}$，二次以上绝对和有界。对每个 $l$ 任选一类 $c_l$，置 $W(n)=\sum_{l\le D}1_{n\equiv c_l\bmod l}$。中国剩余定理给出

$$
 \sum_{n\le x}W(n)^2
 \le\sum_{l,j\le D}\left(\frac{x(l,j)}{lj}+1\right)
 \ll xL^3+D^2 .
$$

最后一步展开 $(l,j)=\sum_{v\mid l,\ v\mid j}\varphi(v)$。故 $\sum_{n\le x}r(n)W(n)\ll_A xL^{-A}$，这控制了各模数分别选取最坏剩余类的情形。

为同时取最大端点，将 $[x/4,3x/4]$ 等分为 $\lceil L^{A+3}\rceil$ 段，对网格点先用更高精度的估计。因 $|g|\le1$，移动端点的合计代价 $\ll\sum_{l\le D}(xL^{-A-3}/l+1)\ll xL^{-A}$。这一步对完整的 $g$ 进行。

恢复 $x\ge E$。对非单位类以 $v=(c,l)$ 约去公因子，完全积性给 $g(va)=g(v)g(a)$。对每个 $v\le D$，$x/v\ge E^{1/2}$ 且 $D/v\le\sqrt{x/v}\,E^{-1/3}$，可对 $l/v$ 用单位类的结论，再以 $\sum 1/v\ll L$ 吸收。最后令 $B_l$ 为 (3) 中去掉权的最大值，用 $B_l\le x/l+1$ 和

$$
 \left(\sum_{l\le D}\tau(l)^2B_l\right)^2
 \le \left(\sum B_l\right)\left(\sum\tau(l)^4(x/l+1)\right)
 \ll_A x^2 L^{-A}
$$

即可得到 (3)。以上用到的系数上界与小于 $y$ 的素数上的赋号无关。

## 4. 混合模数的同余计数

固定 $h,k$ 满足 $hk^2\le Q$，记 $d=hk$。给定符合 (1) 的 $a$，有 $(h,N)=1$。令 $N-n=h t$，则 $x=N/h\ge E$，$k\le\sqrt{x/E}$，$t$ 跑过 $[x/4,3x/4]$ 内的子区间和一个模 $k$ 的单位类。对 $n$ 的小素因子作 $K$ 与 $K+1$ 层容斥，$K=\lfloor(\log L)^2\rfloor$。交集模数记作 $e$，只含小于 $Z$ 的素数，且无平方因子。在非空项中 $es$ 与 $d$ 互素，因此 $\{n\equiv a\bmod d,\ es\mid n\}$ 等价于

$$
 t\equiv (N-a)/h\pmod{k},\qquad t\equiv Nh^{-1}\pmod{es}.
$$

第二个条件未必给出单位类。这正是 (3) 中保留非单位类的原因。两个模数互素，所以得到模 $kes$ 的一个剩余类。由于 $1+g(N-n)\ge0$，可先用 Bonferroni 不等式作上下截断，再将每个截断中的 $1$ 与 $g$ 分开估计。

**常数项。** 每个计数是 $|J|/(des)+O(1)$。换成 $1/\log n$ 的加权版本，主项的长度变成 $\mathcal L(J)$，端点误差仍为 $O(1)$。总共的 $(e,s)$ 不超过 $Z^{K+65}=E^{o(1)}$，而 $\sum_{hk^2\le Q}1\ll Q$，故端点误差合计至多 $Q E^{o(1)}$，这里利用了 $(K+65)\log Z=o(\log E)$。完整主项为

$$
 \frac{C_Z\mathcal L(J)}d\,
 \frac{\sum_{s\in\mathcal P,\ s\nmid d}1/s}\beta
 \prod_{\substack{p<Z\\ p\nmid d}}(1-1/p)
 =\frac{\mathcal L(J)}{\varphi(d)}(1+O(L/Z)).
$$

这用了 $\sum_{p\mid d,\ p\ge Z}1/p\ll L/Z$。上下截断主项的差相对未筛质量至多 $(O(\log L))^{K+1}/(K+1)!$，可吸收 $C_Z$ 及 $\sum_{hk^2\le Q}1/(hk)\ll L^2$。

**符号项。** 用 $g(N-n)=g(h)g(t)$，对每个固定 $h$ 使用 (3)。有 $kes\le\sqrt{x/E}\,E^{o(1)}\le\sqrt x E^{-1/3}$，而每个模数 $l=kes$ 最多有 $\tau(l)^2$ 种分解。$1/\log(N-ht)$ 的单调加权由分部求和吸收。于是对所有 $k$ 求和的代价 $\ll_A xL^{-A}$，可先增大 $A$ 吸收 $C_Z/\beta$。再用 $\sum_h N/h\ll NL$。

这就证明了概率版本的 (1)，在每个剩余类中只需将计数换成 $\sum w(n)$。

## 5. 为什么半素数检验的参照量相同

先比较尚未赋号的两种权。下面的区间 $J$ 位于 $[N/(4q),3N/(4q)]$。

$$
 \sum_{q\in\mathcal Q}\sup_J
 \left|\sum_{r\in J}(w_0(N-qr)-B(N-qr))\right|
 \ll_A NL^{-A}. \tag{4}
$$

若 $q\mid N$，则 $q<Z$ 且 $q\mid N-qr$，故 $w_0$ 项为零。用 $B\ll 1$ 和 $\sum_{q\mid N,\ q\ge z}1/q\ll L/z$，所有这种 $q$ 合计贡献 $O(NL/z)$。

以下设 $q\nmid N$。对偶数 $M$ 记

$$
 \mathfrak S_v(M)=C_v\prod_{\substack{p<v\\p\nmid M}}
                          \left(1-\frac1{p-1}\right),
 \qquad \mathfrak S(M)=\lim_{v\to\infty}\mathfrak S_v(M).
$$

局部因子在 $p\mid M$ 时为 $p/(p-1)$，否则为 $1-1/(p-1)^2$。所以该极限为正，对 $M=N,Nq$ 至多按 $L$ 的固定幂增长。

对 $B$ 用筛限 $z$，对 $w_0$ 用筛限 $Z$ 并求和标记因子 $s$。两种情形均作第 4 节的两次容斥。若 $p\mid N$ 且 $p$ 在筛内，则 $p\nmid N-qr$，因为 $r>Z^{64}$ 且 $q\nmid N$。**第二种筛还应删去 $p=q$**，因为 $q\nmid N-qr$。同理，$s\mid N$ 的标记不产生贡献。其余项中，令 $l=e$ 或 $es$，条件等价于

$$
 r\equiv Nq^{-1}\pmod l,\qquad (Nq,l)=1 .
$$

固定 $q$，取 $X=N/q$，所有 $l\le Z^{K+65}=E^{o(1)}$。同一截断中 $l$ 至多出现一次，因为 $s$ 可由 $l$ 唯一识别。对 $r$ 用[素数的 Bombieri–Vinogradov 定理，Tao 讲义定理 17](https://terrytao.wordpress.com/2015/01/10/254a-notes-3-the-large-sieve-and-the-bombieri-vinogradov-theorem/)。具体地，先对 $[X/4,3X/4]$ 的固定端点用 von Mangoldt 权的估计。用素数定理的经典误差和 $\sum_{l\le D}1/\varphi(l)\ll\log(2D)$ 把平均项换成端点除以 $\varphi(l)$。在这里去掉素数幂的总代价至多 $E^{o(1)}\sqrt X (\log X)^2$。以任意更高对数精度在等距网格上求和，再用相邻端点间每个剩余类至多有区间长度除以 $l$ 加 1 个整数，得到对每个模数取最大端点的版本。网格段数只需取 $L$ 的充分大固定幂。分部求和去掉 $\log r$ 并保留 $1/\log(N-qr)$，两项倒数在该区间的全变差均为 $O(1/L)$。

于是每种权的总误差对每个 $q$ 为 $O_A(XL^{-A})$。这里也计入了两次截断的主项差，因为 $\sum_{p<Z,\ p\nmid Nq}1/(p-1)\ll\log L$，截断尾界与第 4 节同阶。两种主项都是

$$
 \int_J\frac{dt}{\log t\,\log(N-qt)}
$$

分别乘以

$$
 \mathfrak S_z(N),\qquad
 \mathfrak S_Z(Nq)\frac1\beta
 \sum_{\substack{s\in\mathcal P\\s\nmid N}}\frac1{s-1}.
$$

两系数均为 $\mathfrak S(N)(1+O(L/z))$。截断误差由 $\sum_{p\ge z}(p-1)^{-2}\ll1/z$ 和 $N$ 的大素因子倒数和控制。第二个乘积中 $q$ 带来的比值为 $(q-1)/(q-2)$，标记因子的归一化比值为 $1+O(L/Z^{32})$。最后以 $\sum_{q\in\mathcal Q}1/q\ll1$ 求和得到 (4)。

**计数的尺度。** 写 $U=\mathfrak S(N)N/(2L^2)$。令 $S_b$ 表示第 1 节的阈值检验。全区间的积分为 $(1+O(L^{-1/2}))N/(2qL^2)$，因为 $\log r=L+O(\sqrt L)$。阈值 $N/z^b$ 只在 $z^b/4<q<z^b$ 内可能让区间长度与按 $q<z^b$ 取整段的做法不同。该段素数的倒数和为 $O(L^{-1/2})$。由 Mertens 公式，一致地有

$$
 S_b(B)/U=\sum_{z\le q<z^b}\frac1q+O(L^{-1/2})
          =\log b+O(L^{-1/2})\qquad(1\le b\le2).
$$

记全部区间、全部系数为 1 的检验为 $S_{\rm all}$，则 $S_{\rm all}(B)/U=\log 2+O(L^{-1/2})$。

## 6. 同时选择符号及集合

**符号。** 对 $\mathcal Q$ 中每个素数独立地以等概率选取 $g(q)=\pm1$。其余 $p<y$ 取 $+1$，$p\ge y$ 恒取 $-1$。每个指定的 $m=qr$ 中 $r>y$，所以 $1+g(m)=1-g(q)$。从 $w_0$ 到 $w$ 的第 $i$ 项改变量是若干独立符号乘以下列实系数再求和

$$
 -c_{iq}\sum_{\substack{r\in J_{iq}\\r\text{ 素}}}w_0(N-qr).
$$

每个系数的绝对值为 $O(N/q)$。平方和至多 $O(N^2/z)$。由 [Hoeffding 不等式](https://doi.org/10.1080/01621459.1963.10500830)，以 $N z^{-1/4}$ 为误差界，每项越界概率至多 $2\exp(-c\sqrt z)$。因此对至多 $\exp(z^{1/3})$ 个检验取并集，失败概率仍趋于零。先固定一种成功的赋号，第 4 节的同余误差估计对它照样适用。

**舍入。** 对每个不同的无序对 $\{n,N-n\}$，其中 $n\ne N/2$，分别以概率 $w(n),w(N-n)$ 选择一项，剩下的概率不选。不同组独立。中心 $N/2$ 不选，少掉至多一个单位。每个剩余类和区间只涉及 $O(N/d+1)$ 个组，每个组的贡献在 $[0,1]$ 内，故 Hoeffding 不等式和对多项式个事件的并集界保证以趋于 1 的概率将全部舍入误差控制在 $O(\sqrt{(N/d+1)L})$。这些误差的总和满足

$$
 \ll\sqrt{NL}\sum_{k\le\sqrt Q} k^{-1/2}
                \sum_{h\le Q/k^2}h^{-1/2}
 \ll\sqrt{NLQ}=o_A(NL^{-A}).
$$

每个 $m=qr$ 至多出现一次，一个互补组对每个检验的贡献都在 $[-1,1]$ 内。舍入误差超过 $Nz^{-1/4}$（另加中心单点的 1）的概率至多 $2\exp(-c'N/\sqrt z)$。对全部预选检验求并集，失败概率仍趋于零。因此可以同时满足同余和半素数两种要求。综合 (4)、赋号误差与舍入误差，并利用 $z^{-1/4}=o_A(L^{-A})$，得到 (2)。两次概率选择均无需依赖 $A$。

## 7. 可以区分模型的检验

固定符号后，在舍入阶段再加入一项检验 $S_g$。它采用完整区间，令 $c_q=g(q)$。赋号导致的变化恰为

$$
 S_g(w)-S_g(w_0)=-\sum_{q\in\mathcal Q}\sum_{N/(4q)\le r\le 3N/(4q)}
                   w_0(N-qr)=-S_{\rm all}(w_0),
$$

因为 $g(q)^2=1$。式 (4) 控制 $S_g(w_0)-S_g(B)$ 的绝对值，也控制无符号总量。再用第 5 节的全区间估计和第 6 节的舍入界，得到

$$
 S_g(1_{\mathcal A})-S_g(B)=-(\log 2+o(1))U.
$$

这说明预先选定检验族这个条件有实际作用。知道构造内部符号后再选权，可以看到主项量级的差别。还有一种更直接的区分方法，即检验入选数是否带有 $\mathcal P$ 中的素因子。这里每个入选数都有这种因子，中央区间内的素数都没有。以上讨论没有给出可在所有偶数上通用的一个集合，也没有估计真实素数在两个互补位置上的相关性。
