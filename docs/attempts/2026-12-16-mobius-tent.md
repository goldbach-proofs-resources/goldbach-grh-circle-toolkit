# 移位素数上三角形 Möbius 除数和的绝对一阶矩

研究稿，尚未形式化。以下讨论整数上的线性式取素数值时，一个局部化除数和能有多大。自变量的范围、三角形的宽度及位置彼此独立。

## 1. 估计

设 $X$ 充分大，$L=\log X$，$1\le W\le .01L$，$X^{.49}\le H\le X^{.51}$。对非零互素整数 $A,B$，令
$$
 f(y)=\max(0,W-|y-W|),\quad
 g(n)=\prod_{\substack{\ell\mid n\\\ell>2}}\frac{\ell-1}{\ell-2},
 \qquad \gamma=\frac32-\sqrt2.
$$
$\ell$ 始终表示素数，$\mu$ 为 Möbius 函数。下文给出
$$
 \sum_{\substack{1\le m\le X\\ |A m+B|\ {\rm prime}}}
 \left|\sum_{d\mid m}\mu(d) f\big(\log(d/H)\big)\right|
 \ll g(|AB|)\frac{X}{L}\left(\frac WL\right)^\gamma.             \tag{1}
$$
隐常数不依赖于 $X,A,B,H,W$。例如 $A=B=1$ 时只取 $m+1$ 为素数的 m。在这个例子中，当 W 有界时，右侧为 $O(X/L^{1+\gamma})$。f 在两个端点连续，峰值为 W。按高度一归一化时应将两边同除以 W。这里的取值条件只通过上筛使用，结论不提供该线性式取素数值次数的下界。

[Granville、Koukoulopoulos、Maynard](https://arxiv.org/abs/1606.06781) 研究部分平滑的 Möbius 除数和的偶次矩。这里估计的是有素数条件的绝对一阶矩。证明先保留 m 中小素因子带来的正负抵消，再对每个频带分别选取 Cauchy 不等式的权。尺度 V 随 m 改变，以控制光滑部分异常大的情形。下文仅使用经典的素数定理余项、Mertens 公式、Plancherel 公式及上筛，不主张指数最优或文献优先权。

## 2. 光滑部分的积分

固定 $4\le V\le .001L$，$Y=e^V$。记 $P^+(n)$ 和 $P^-(n)$ 为最大、最小素因子，取 $P^+(1)=1,\ P^-(1)=\infty$。$\omega(n)$ 数不同素因子，$\tau(n)$ 数正除数。给定 $P^+(a)\le Y$，设
$$
 F_a(x)=\sum_{u\mid a}\mu(u)f(\log u-x),\qquad
 g(a)=\prod_{\ell\mid a,\ \ell>2}\left(1+\frac1{\ell-2}\right).
$$
要用的平均界是
$$
 \sum_{\substack{a\le X^{.05}\\ P^+(a)\le Y}}
  \frac{g(a)a^{1/V}}a \int_{\mathbb R}|F_a(x)|\,dx
 \ll \sqrt L\big(W^{3/2}+ V^{\sqrt2} W^{3/2-\sqrt2}\big).             \tag{2}
$$
$\log a+2W\le L$，所以每个积分可用 $\sqrt L\|F_a\|_2$ 控制。取 $\widehat f(t)=\int f(x)e^{-itx}\,dx$，因 $f=1_{[0,W]}*1_{[0,W]}$，
$$
 |\widehat f(t)|\le\min(W^2,4/t^2),\quad
 |\widehat{F_a}(t)|=|\widehat f(t)|\prod_{\ell\mid a}|1-\ell^{it}|.
$$
对 $T=2^j,\ j\in\mathbb Z$ 分别估计 $T\le|t|<2T$，先将每个 a 的二范数按频带作三角不等式。令
$$
 \kappa_\ell=
 \begin{cases} T\log\ell & T\log\ell\le1,\\
                \sqrt2 & T\log\ell>1,\end{cases}
 \qquad K_a=\prod_{\ell\mid a}\kappa_\ell,\qquad h(a)=g(a)a^{1/V-1}.
$$
对该频带 $I_T$ 用 Cauchy 不等式。将 $\sum_a h(a)\|\widehat{F_a}\|_{L^2(I_T)}$ 平方，所得上界为
$$
 \left(\sum_a h(a)K_a\right)
 \int_{T\le |t|<2T}|\widehat f(t)|^2
   \left(\sum_a h(a)K_a^{-1}\prod_{\ell\mid a}|1-\ell^{it}|^2\right)dt.
$$
这里两个关于 a 的和都可以扩到所有 Y 光滑数。各自取 Euler 乘积。对 $\ell\le Y$ 有
$$
 \sum_{j\ge1}h(\ell^j)
  =\frac1\ell+O\left(\frac{\log\ell}{V\ell}+\ell^{-3/2}\right).
$$
该误差在素数上求和为 $O(1)$。两列中乘在局部非恒定项上的因子都为 $O(1)$。在 $T\log\ell\le1$ 的部分二者都为 $O(T\log\ell)$，对数总贡献为 $O(1)$。其余素数的起点取 $P=\exp(1/T)$，为空时乘积为 1。非空时两个乘积相乘再开根号得到上界
$$
 \ll \exp\left(\sqrt2\sum_{P<\ell\le Y}\frac1\ell
             -\frac1{\sqrt2}\sum_{P<\ell\le Y}
                      \frac{\cos(t\log\ell)}\ell\right).
$$

当 $T\le1$ 时，余弦和为 $O(1)$。用[素数定理的经典余项](https://arxiv.org/abs/1809.03134) $O(x\exp(-c\sqrt{\log x}))$ 作部分求和，误差受常数控制，主积分换元为 $\int_{|t|/T}^{|t|V}\cos u\,du/u$，下限至少为 1。当 $T>1$ 时将 $\log\ell\le C\log^2(2+T)$ 的部分平凡估为 $O(1+\log\log(2+T))$。其余部分同样作部分求和，取绝对常数 C 足够大，使 $(1+2T)\int_{C\log^2(2+T)}^\infty \exp(-c\sqrt s)\,ds\ll1$。由 Mertens 公式，上面的乘积开方至多
$$
 \ll \begin{cases}
 (1+VT)^{\sqrt2}&T\le1,\\
 V^{\sqrt2}\log(2+T)^{O(1)}&T>1 .
 \end{cases}
$$
乘上 $T^{1/2}\min(W^2,T^{-2})$ 后求和。$T\le1/W$ 用增长的几何级数，$1/W<T\le1$ 用 $T^{-3/2}$ 与 $V^{\sqrt2}T^{-\gamma}$ 的几何级数，$T>1$ 绝对收敛。因 $W\ge1$，Plancherel 公式给出 (2)。这里按频带改变 $\kappa_\ell$，避免付出额外的对数幂。

## 3. 分离光滑部分，按大小选取筛限

取 $V_i=c_0 L/2^i$，$c_0=.001$。令 $Y_i=e^{V_i}$，从 $i=0$ 用至最后一个 $V_i\ge4$。对 (1) 求和中的 m，记 $a_i$ 为 m 中全部不超过 $Y_i$ 的素因子的乘积，计重数。挑最小的 i 使 $a_i\le X^{.05}$。未能挑出的 m 总贡献可忽略。确实，最后 $4\le V_i<8$，此时
$$
 W\sum_{\substack{m\le X\\a_i>X^{.05}}}\tau(m)
 \ll WXL\sum_{P^+(a)\le e^8,\,a>X^{.05}}\frac{\tau(a)}a
 \ll WXL X^{-.025}.
$$
这里用 $\tau(ab)\le\tau(a)\tau(b)$ 及固定有限素数上的 Euler 乘积。令 $p=|A m+B|$。每个 p 至多对应两个 m，故 $p\le X^{.01}$ 的贡献至多 $O(WX^{.51})$，以下删去。

固定选中的 i，省去下标，写 $m=ab$。所有 $b$ 的素因子均大于 Y。令 $d=uv$，其中 $u\mid a,\ v\mid b$，置 $w=b/v$。对 u 保留符号，对 v 用三角不等式，得到
$$
 \left|\sum_{d\mid m}\mu(d) f(\log(d/H))\right|
 \le\sum_{vw=b}|F_a(\log(H/v))| .                                \tag{3}
$$
不要求 a 或 b 平方自由。对右侧每个非零项，$H/a\le v\le H e^{2W}$，故 $X^{.42}\le v\le X^{.53}$，$M=X/(av)\ge X^{.42}$。w 满足 $w\le M$，无需假设 w 有正幂下界。

若 $i>0$，前一档有 $a_{i-1}>X^{.05}$。因此至少符合以下一项。

* $a>X^{.01}$。
* v 中落在 $(Y,Y^2]$ 的素因子部分超过 $X^{.02}$。
* w 中落在 $(Y,Y^2]$ 的素因子部分超过 $X^{.02}$。

在后两种情形，逐个取这些因子直到乘积首次超过 $X^{.01}$，得到一个 $X^{.01}<h\le X^{.012}$ 的除数。可以把所有这样的 h 求和，其倒数和满足
$$
 \sum_h \frac1h
 \le e^{-.01 L/V}\prod_{Y<\ell\le Y^2}(1-\ell^{-1+1/V})^{-1}
 \ll e^{-.01 L/V}.                                               \tag{4}
$$
这里 $\ell^{1/V}\le e^2$，Mertens 公式给出该段素数倒数和有界。抽因子每项只进行一次，在 v 或 w 中择一。$i=0$ 时无需额外条件，统一视为 $h=1$。

## 4. 两次上筛

固定 a 和 v。要求 w 为 Y 粗数且 $p=|Aavw+B|>X^{.01}$ 为素数。若已从 w 抽出 h，就筛 $w'=w/h\le M/h$，否则取 $h=1$。对每个 $\ell\le Y$，至少排除 $w'\equiv0$，$\ell\nmid ABav$ 时再排除使 $Aavhw'+B\equiv0$ 的类。h 只有大于 Y 的素因子。2 处只使用第一条排除条件。若 $\ell\mid ABav$，也只使用第一条。由二维上筛，w 的个数
$$
 \ll\frac{M}{h V^2}g(|AB|)g(a).                            \tag{5}
$$
理由是 v 亦为 Y 粗数，通常的局部因子为 $1-2/\ell$，奇素数处换成 $1-1/\ell$ 的代价为 $(\ell-1)/(\ell-2)$。乘积中属于 $|AB|$ 的附加代价合计 $\ll g(|AB|)$，a 的代价由 $g(a)$ 支付。若以随 X 增长的对数幂代替这两个因子，便会失去 (1) 的一致性。

再把 $x=\log(H/v)$ 按步长 $\Delta=L^{-10}$ 分格。对与支撑相交的一格，v 所在实区间的长度 $\asymp v\Delta$。若从 v 抽出 h，就对 $v/h$ 作一维上筛，得
$$
 \sum_{\substack{v\ {\rm in\ cell},\ h\mid v\\P^-(v)>Y}}\frac1v
 \ll \frac{\Delta}{hV}.                                         \tag{6}
$$
不抽时仍取 $h=1$。两次被筛区间长度均大于 $X^{.38}$。第 5 节给出对所有参数一致的上筛证明。

格上取 $|F_a|$ 上确界再乘 $\Delta$ 求和，至多
$$
 \int |F_a(x)|\,dx+\Delta\,2W\,2^{\omega(a)}.
$$
这是总变差不超过 $2W\,2^{\omega(a)}$ 的直接后果。由 Euler 乘积
$\sum_{P^+(a)\le Y}g(a)a^{1/V-1}2^{\omega(a)}\ll V^2$，
故格误差在 (2) 的右边以内。第一种额外条件 $a>X^{.01}$ 时用 $1\le e^{-.01 L/V}a^{1/V}$。其余情形保留 $a^{1/V}\ge1$，并按 (4) 求 h。将 (3) 至 (6) 和 (2) 合并，本档总贡献至多
$$
 \ll Xg(|AB|)\frac{\sqrt L}{V^3}
          \left(W^{3/2}+V^{\sqrt2}W^\gamma\right)
          \begin{cases}1&i=0,\\ e^{-.01 L/V}&i>0.\end{cases}
$$
除以 (1) 右边后只剩
$$
 \ll\big((L/V)^3(W/L)^{\sqrt2}+(L/V)^{3-\sqrt2}\big)
        \begin{cases}1&i=0,\\ e^{-.01 L/V}&i>0.\end{cases}
$$
$W/L\le1$，$L/V=2^i/c_0$，求和有统一常数，故 (1) 成立。

## 5. 两个上筛的依据

为说明误差的一致性，给出使用的 Selberg 上筛细节。一般背景可参看 [Kevin Ford 的筛法讲义](https://ford126.web.illinois.edu/sieve2023.pdf)。设区间长 $J\ge X^{.38}$，每个 $\ell\le Y$ 禁去 $\nu_\ell$ 个类，$1\le\nu_\ell\le2,\ \nu_2=1$。本节所有除数变量仅取由不超过 Y 的素数生成的平方自由数。定义乘性函数
$$
 u(\ell)=\nu_\ell/\ell,\qquad r(\ell)=u(\ell)/(1-u(\ell)),\qquad
 Z=X^{.03},\quad R=\sum_{q\le Z} r(q).
$$
向每个 q 赋予概率 $r(q)/\prod_{\ell\le Y}(1+r(\ell))$，其 $\log q$ 的期望为
$\sum_{\ell\le Y}u(\ell)\log\ell\le2\log Y+O(1)$。
因此由 Markov 不等式，$R\ge\frac12\prod_{\ell\le Y}(1+r(\ell))$，对 $c_0\le .001$ 及充分大 X 一致成立。

令 $E_d(n)$ 表示 n 在 $d$ 的每个素因子处均属于禁类的指示，$E_1=1$。取实数 $\alpha_d$，支撑在 $d\le Z$，使
$$
 \sum_{\substack{d\le Z\\q\mid d}}\alpha_d u(d)=\mu(q)r(q)/R \qquad(q\le Z).
$$
此式左边固定 q，在 $d\le Z$ 中取 q 的倍数。由反演，
$$
 \alpha_d=\frac{\mu(d)r(d)}{u(d)R}
 \sum_{\substack{j\le Z/d\\(j,d)=1}}r(j).
$$
故 $\alpha_1=1$，并且 $|\alpha_d|\le1$，因为上式内和乘 $\prod_{\ell\mid d}(1+r(\ell))$ 后为 R 中一部分。每个通过筛选的 n 对 $(\sum\alpha_d E_d(n))^2$ 贡献 1。由中国剩余定理，展开的主项为
$$
 J\sum_{d,e}\alpha_d\alpha_e u([d,e])
 =J\sum_{q\le Z}\frac1{r(q)}
       \left(\sum_{\substack{d\le Z\\q\mid d}}\alpha_d u(d)\right)^2=J/R.
$$
这里用了 $1/u((d,e))=\sum_{q\mid(d,e)}1/r(q)$，方括号表示最小公倍数。误差至多常数倍的
$(\sum_{d\le Z}2^{\omega(d)})^2\ll Z^2\log^2(2Z)$，远小于 $J/(\log X)^2$。所以通过筛选的个数为 $O(J\prod_{\ell\le Y}(1-u(\ell)))$。这同时给出 (5) 和 (6) 所需的计数界。
