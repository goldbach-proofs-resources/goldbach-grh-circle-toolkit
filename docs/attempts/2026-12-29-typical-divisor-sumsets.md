# 正约数和集的典型规模与平均亏损

令 $D_n$ 为正整数 $n$ 的正约数集，$t=\tau(n)=|D_n|$。$kD_n$ 表示其 $k$ 重和集，允许重复。若每个和只有一种无序表示，就有 $\binom{t+k-1}k$ 个不同的和。定义亏损

$$
 B_k(n)=\binom{t+k-1}k-|kD_n|.
$$

$B_k(n)$ 计数的是每个和保留一组无序表示后，多出来的表示总数。例如 $n=6$ 的约数是 $1,2,3,6$，十组无序对中只有 $2+2=1+3$ 重合，故 $B_2(6)=1$。

[Igor Rivin 在 MathOverflow 上的问题](https://mathoverflow.net/questions/223036/a-different-kind-of-divisor-sums)询问二重和集的典型、平均与极大行为。数据见 [OEIS A260152](https://oeis.org/A260152)。相关工作中，[Letendre](https://arxiv.org/abs/2404.17424)研究单个整数的约数集内的加法关系，[Wu](https://arxiv.org/abs/2612.26864)给出平方自由整数的二重和集一致下界。这里在全体正整数上平均，允许任意重的素因子。本文是数学研究笔记，未作 Lean 形式化，也不主张文献检索已经穷尽。

## 1. 结论

对每个固定 $k\ge2$，有

$$
 |kD_n|\sim\frac{\tau(n)^k}{k!}
 \qquad\text{在一个自然密度为一的整数集上}.                    \tag{1}
$$

更定量地，对每个正整数 $m$，有

$$
 \sup_{X\ge1}\frac1X\sum_{n\le X}
       \left(\frac{B_k(n)}{\tau(n)^{k-1}}\right)^m<\infty.       \tag{2}
$$

定义有序加法能量的非平凡部分

$$
 E_*(n)=\#\{(a,b,c,d)\in D_n^4 : a+b=c+d\}-2t^2+t .
$$

对两个不同的统计量，存在绝对常数 $A,C,\delta,c_*>0$ 及实常数 $A_0,C_0$，使 $X\to\infty$ 时

$$
 \begin{aligned}
 \frac1X\sum_{n\le X} E_*(n)
   &= A\log X+A_0+O(X^{-\delta}),\\
 \frac1X\sum_{n\le X} B_2(n)
   &= C\log X+C_0+
      O\left(\exp\left(-c_*\sqrt{\log X\log\log X}\right)\right).
 \end{aligned}                                                  \tag{3}
$$

下文给出四个系数的绝对收敛表达式。第二行也给出 $|2D_n|$ 的平均，只需从 $\frac1{2X}\sum_{n\le X}(\tau(n)^2+\tau(n))$ 中减去该行。最后证明 $D_n$ 恰为 Sidon 集的整数具有严格介于零和一之间的自然密度。本文不处理极大阶。

## 2. 原始加法关系的可和性

考虑有限个分块，各块 $B$ 使用互不相交的变量，在每块上给定线性方程 $\sum_{i\in B}c_i d_i=0$，系数是固定的非零整数。只计正整数解，并要求每一块内的变量最大公因数为一，且该块无非空真子和为零。下面称这样的解为原始解。允许不同块的解相同。

设总变量数为 $s$，$L$ 为全部变量的最小公倍数。对任意 $0<\eta<2^{-s}$ 有

$$
 \sum_{\text{原始解}} L^{-1+\eta}<\infty .                         \tag{4}
$$

**证明。** 给每个非空指标子集 $S$ 置一个初值为一的变量 $x_S$。对每个素数幂 $p^\ell\mid L$，$\ell\ge1$，令 $S=\{i:p^\ell\mid d_i\}$，将 $x_S$ 乘以 $p$。于是逐素数有

$$
 d_i=\prod_{S\ni i}x_S,\qquad L=\prod_S x_S .
$$

这一编码是单射。不同 $x_S$ 可以有共同素因子。任何包含整块的 $S$ 均只能有 $x_S=1$。对其余非空子集按 $2^{e_S}\le x_S<2^{e_S+1}$ 分箱。若没有这类子集，结论显然。取一个 $e_S$ 最大的子集，先固定所有别的变量。某个块与 $S$ 有非空真交集。在这个块的方程中，$x_S$ 只在交集对应的项出现，次数为一。在可行解处其系数非零，否则交集给出零子和。因此 $x_S$ 至多有一个选择。

置 $E=\sum_S e_S$。该箱对 (4) 的贡献至多

$$
 2^{E-\max e_S} 2^{(-1+\eta)E}
 \le 2^{-(2^{-s}-\eta)E}.
$$

固定 $E$ 的箱数至多是 $E+1$ 的固定次幂，故结论成立。此界对同一分块的非零系数一致。

对于单个方程，记 $R_c(n)$ 为原始解在 $D_n$ 中的数目。展开 $R_c(n)^m$ 时对 $m$ 个块一起用 (4)，便得

$$
 \frac1X\sum_{n\le X}R_c(n)^m
 \le\sum_{\text{联合原始解}}\frac1L\ll_{m,s}1.                     \tag{5}
$$

这里 $s$ 表示单块大小，(4) 中的总数取 $ms$。若允许每个块有共同因子，一个最小公倍数为 $L$ 的单块原始解可以整体放大 $\tau(n/L)$ 种，只要 $L\mid n$。放大次数总不超过 $\tau(n)$。

## 3. 典型和集

一个和若有 $r\ge1$ 个不同无序表示，贡献亏损 $r-1\le r(r-1)$。因此可用两边多重集不同的有序等和关系计数来控制亏损。

将等号两侧的 $2k$ 个带号位置分成极小的零和块。每块至少两个位置。若所有块都只有两个位置，两侧的多重集就相同，所以非平凡关系中至多有 $k-1$ 块。对每个固定分块，在每块内约去最大公因数。第 2 节末的计数说明，关系总数至多

$$
 \tau(n)^{k-1}\prod_B R_{c_B}(n),
$$

其中 $c_B$ 是该块的符号向量。分块数只依赖 $k$，用 Hölder 不等式和 (5) 即得 (2)。

整数 $n$ 在 $[1,X]$ 中均匀取值时，$\tau(n)$ 依概率趋于无穷。事实上对任意固定的有限素数集，整除指标的极限律由中国剩余定理给出，彼此独立且均值为 $1/p$。令所选素数的倒数和趋于无穷并用 Chebyshev 不等式即可。由 (2)，$B_k(n)/\tau(n)^k+1/\tau(n)$ 依概率趋零。对这个量的阈值 $1/j$ 逐一选取截点，使超过截点后相应的坏数比例不超过 $1/j$。在相邻截点间依次删去该段的坏数。由于阈值递减，此前删去的数也都满足当前的坏数条件。剩余集合密度为一，故得 (1)。

## 4. 有序加法能量

有序关系 $d_1+d_2=d_3+d_4$ 中，两边多重集相同的共有 $2t^2-t$ 组。其他关系没有真零子和，因为一个二项零子和会迫使另外两项也相消。记 $\mathcal R$ 为所有有序非平凡原始四元组，$L_j$ 为第 $j$ 组的最小公倍数。于是

$$
 E_*(n)=\sum_{j\in\mathcal R,\,L_j\mid n}\tau(n/L_j).
$$

用 Dirichlet 双曲线公式

$$
 D(y)=\sum_{r\le y}\tau(r)=y\log y+(2\gamma-1)y+O(\sqrt y)
 \quad(y\ge1),
$$

其中 $\gamma$ 是欧拉常数。此式由 $D(y)=2\sum_{r\le\sqrt y}\lfloor y/r\rfloor-\lfloor\sqrt y\rfloor^2$ 以及调和和的标准估计直接得到。将 $D(X/L_j)$ 对 $L_j\le X$ 求和并除以 $X$，得 (3) 第一行，其中

$$
 A=\sum_{j\in\mathcal R}\frac1{L_j},\qquad
 A_0=\sum_{j\in\mathcal R}\frac{2\gamma-1-\log L_j}{L_j}.
$$

确实，固定 $0<\eta<1/16$。双曲线公式的误差至多常数乘
$X^{-\eta}\sum_j L_j^{-1+\eta}$。主项延拓到 $L_j>X$ 时用 $1+\log(L_j/X)\ll_\eta (L_j/X)^\eta$，也由 (4) 得到同阶界。$1+3=2+2$ 说明 $A>0$。

## 5. 二重和集如何去重

对每个和，保留字典序最小的非降表示对，其他每一对各计一次亏损。令 $\mathcal J$ 是 $\mathcal R$ 中两边都非降且左侧字典序较大的四元组。写其左侧为 $s_j u_j$，其中 $u_j$ 是互素的非降对，$s_j$ 是左侧两数的最大公因数。令 $t_j=L_j/s_j$。对正整数 $d,e$ 定义

$$
 \Psi(d,e)=\#\{u_j : j\in\mathcal J,\ s_j\mid d,\ t_j\mid e\}.
$$

这里取不同的 $u_j$，不重复计算有多种较小表示的情形。因为 $u_j$ 的两项都整除 $t_j$，故 $\Psi(d,e)\le\tau(e)^2$。有精确恒等式

$$
 B_2(n)=\sum_{de=n}\Psi(d,e).                                  \tag{6}
$$

事实上，任何未保留的非降对唯一写成 $d u$，其中 $u$ 互素。将它与一个较小的同和表示放在一起，约去这四个数的最大公因数 $r$，得到某个 $j\in\mathcal J$，满足 $d=r s_j$ 且 $r L_j\mid n$。于是 $t_j\mid n/d$。反过来，满足两个整除条件的 $j$ 按 $d/s_j$ 放大就给出一对可被替换的表示。因此恰好计数一次。

用莫比乌斯函数 $\mu$ 取两个变量的约数差

$$
 b_{a,b}=\sum_{i\mid a,\ j\mid b}\mu(a/i)\mu(b/j)\Psi(i,j).
$$

由 (6) 和反演，

$$
 B_2(n)=\sum_{ab\mid n} b_{a,b}\,\tau(n/(ab)).                  \tag{7}
$$

### 5.1 最大素因子必须出现

若 $b_{a,b}\ne0$，则 $ab>1$。令 $p=P^+(ab)$ 为最大素因子，约定 $P^+(1)=1$。必存在 $j\in\mathcal J$ 使

$$
 s_j\mid a,\quad t_j\mid b,\quad p\mid L_j .                    \tag{8}
$$

否则在所有 $i\mid a,r\mid b$ 上，$\Psi(i,r)$ 都不依赖 $i,r$ 的 $p$ 进估值。若 $p\mid a$，莫比乌斯求和中非零项在 $i$ 的两个相邻估值上成对相消。若 $p\mid b$，对 $r$ 同样处理。两者均与系数非零矛盾。由 (8) 可写

$$
 ab=L_j w,\qquad P^+(w)\le L_j .
$$

又 $|b_{a,b}|\le\tau(a)\tau(b)^3\le\tau(ab)^4$。对固定的 $ab$ 共有 $\tau(ab)$ 种拆法。故对于任意非负权 $W$，

$$
 \sum_{a,b\ge1}\frac{|b_{a,b}|}{ab}W(ab)
 \le\sum_{j\in\mathcal J}\frac{\tau(L_j)^5}{L_j}
    \sum_{P^+(w)\le L_j}\frac{\tau(w)^5}{w}W(L_j w).           \tag{9}
$$

### 5.2 光滑数尾界

对 $Y\ge3$、$0\le\sigma\le1/4$，有

$$
 \log\left(\sum_{P^+(w)\le Y}\frac{\tau(w)^5}{w^{1-\sigma}}\right)
 \ll \sum_{p\le Y}p^{-1+\sigma}
 \ll Y^\sigma \log\log(3Y).                                   \tag{10}
$$

第一个不等式只用 Euler 乘积，每个素数的局部级数是 $1+O(p^{-1+\sigma})$，因为 $p^{-1+\sigma}\le2^{-3/4}$。第二个可用 $\sum_{p\le Y}1/p\le e\log\zeta(1+1/\log Y)$，再用积分比较 $\zeta(1+1/\log Y)\le1+\log Y$。

给定充分大的 $Z$，取 $W(x)=1_{x>Z}$ 以及

$$
 V=\sqrt{\log Z\log\log Z},\qquad Y=e^V .
$$

对 (9) 中 $L_j>Y$ 的部分，先去掉 $W$，再在 (10) 中取上限 $L_j$ 和 $\sigma=0$。用 $\tau(L_j)^5\ll_\eta L_j^{\eta/4}$ 和 $(\log(3L_j))^{O(1)}\ll_\eta L_j^{\eta/4}$ 后，由 (4) 得到 $O_\eta(Y^{-\eta/2})$，其中固定 $0<\eta<1/16$。这里任意小幂的约数界可按每个素数幂 $p^\nu$ 比较 $\nu+1$ 与 $p^{\nu\eta/20}$，仅有限多个小素数要额外常数。

对 $L_j\le Y$ 取 $\sigma=\log\log Y/(4\log Y)$。必有 $w>Z/Y$，故可用 $W(L_j w)\le(wY/Z)^\sigma$。外和 $\sum_j \tau(L_j)^5/L_j$ 由 (4) 有界，(10) 将这部分估为

$$
 O\left(\exp\left[-\sigma\log(Z/Y)
        +O\big((\log Y)^{1/4}\log\log(3Y)\big)\right]\right).
$$

这里 $\sigma\log(Z/Y)\sim V/8$，括号内的正误差是 $o(V)$。两段合并后得到某个绝对 $c>0$ 使

$$
 \sum_{ab>Z}\frac{|b_{a,b}|}{ab}
 \ll \exp(-c\sqrt{\log Z\log\log Z}).                           \tag{11}
$$

若再乘 $1+\log(ab)$，减小 $c$ 后结论仍成立。可按 $2^r\log Z<\log(ab)\le2^{r+1}\log Z$ 分段，负指数的大小至少按 $2^{r/2}$ 增长。

### 5.3 常数项

将 (7) 求和，使用第 4 节的 $D(X/(ab))$。这次取

$$
 C=\sum_{a,b\ge1}\frac{b_{a,b}}{ab},\qquad
 C_0=\sum_{a,b\ge1}\frac{b_{a,b}}{ab}\big(2\gamma-1-\log(ab)\big).
$$

由 (11) 两式均绝对收敛。对 $ab\le\sqrt X$，双曲线公式的误差除以 $X$ 后合计 $O(X^{-1/4})$。对 $ab>\sqrt X$，直接以 (11) 的带对数版本控制原和及两项延拓，得到 (3) 第二行的误差。又 $2+2=1+3$ 对应 $s_j=2,t_j=3$，故在 $6\mid n$ 时有 $B_2(n)\ge\tau(n/6)$，从而 $C\ge1/6$。

## 6. 完全无碰撞的自然密度

$D_n$ 是 Sidon 集当且仅当 $B_2(n)=0$，也就是任意两个不同的无序约数对都给出不同的和。由第 4 节，不满足该条件的整数正是某个 $L_j$ 的倍数，$j\in\mathcal R$。只保留 $L_j\le Y$ 给出有限个周期集合的并。忽略其余的上密度误差不超过 $\sum_{L_j>Y}1/L_j\ll_\eta Y^{-\eta}$。故两类整数都有自然密度。非 Sidon 的一类至少包含六的倍数。

另一方面，不被任何 $p\le Y$ 整除的数不会触及 $L_j\le Y$，因为每个 $L_j>1$。这类数的密度为 $\prod_{p\le Y}(1-1/p)$，由 (10) 证明中的倒数和上界可知它至少是常数乘以 $(\log(3Y))^{-O(1)}$。取 $Y$ 足够大，这一密度严格大于前述尾和，故 Sidon 一类也有正密度。

## 附录　有限复核

以下 Python 3.9 以上标准库程序从无序对直接计算和集与有序能量，并独立枚举原始四元组，按 (6)、(7) 复算亏损。程序也核对第 2 节的编码、第 4 节的能量公式和 (8) 对最大素因子的限制。把代码保存为 check.py，保留断言运行 `python check.py`。一次输出如下。

```text
range 4096 pairs 34720 nonzero 1842
sum of deficits 40455 energy excess 364132
first deficits [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 5]
```

这些有限检查用于排查重数、方向和去重上的错误。它们不能验证渐近式或估计极限常数。

```python
from collections import defaultdict
from itertools import combinations_with_replacement
from math import gcd, lcm, prod

X = 4096
D = [[] for _ in range(X+1)]
for d in range(1, X+1):
    for n in range(d, X+1, d):
        D[n].append(d)
tau = list(map(len, D))
pr = [p for p in range(2, X+1) if tau[p] == 2]
mu = [1]*(X+1)
for p in pr:
    for n in range(p, X+1, p):
        mu[n] *= -1
    for n in range(p*p, X+1, p*p):
        mu[n] = 0


def encode(z):
    box = defaultdict(lambda: 1)
    for p in D[lcm(*z)]:
        if tau[p] != 2:
            continue
        q = p
        while True:
            key = tuple(i for i, v in enumerate(z) if v % q == 0)
            if not key:
                break
            box[key] *= p
            q *= p
    assert prod(box.values()) == lcm(*z)
    assert all(prod(v for A, v in box.items() if i in A) == z[i]
               for i in range(4))


B = [0]*(X+1)
E = [0]*(X+1)
R = [0]*(X+1)
events = defaultdict(set)
for n in range(1, X+1):
    by_sum = defaultdict(list)
    for a, b in combinations_with_replacement(D[n], 2):
        for c, d in by_sum[a+b]:
            z = a, b, c, d
            if gcd(*z) == 1 and lcm(*z) == n:
                encode(z)
                s = gcd(a, b)
                events[s, n//s].add((a//s, b//s))
                R[n] += 2*(2-(a == b))*(2-(c == d))
        by_sum[a+b].append((a, b))
    B[n] = tau[n]*(tau[n]+1)//2 - len(by_sum)
    E[n] = sum(sum(2-(a == b) for a, b in rows)**2
               for rows in by_sum.values()) - 2*tau[n]**2 + tau[n]

psi, C = {}, {}
checks = 0
for n in range(1, X+1):
    for a in D[n]:
        b = n//a
        ab = [(i, j) for i in D[a] for j in D[b]]
        keys = [(i, j) for i, j in ab if (i, j) in events]
        psi[a, b] = len(set().union(*(events[key] for key in keys)))
        C[a, b] = sum(mu[a//i]*mu[b//j]*psi[i, j] for i, j in ab)
        if C[a, b]:
            assert n > 1
            p = max(p for p in D[n] if tau[p] == 2)
            assert any(i*j % p == 0 for i, j in keys)
            checks += 1
    assert B[n] == sum(psi[a, n//a] for a in D[n])
    assert E[n] == sum(R[a]*tau[n//a] for a in D[n])
    assert B[n] == sum(tau[n//m]*sum(C[a, m//a] for a in D[m])
                       for m in D[n])
print("range", X, "pairs", len(C), "nonzero", checks)
print("sum of deficits", sum(B), "energy excess", sum(E))
print("first deficits", B[1:13])
```
