# 刘维尔函数对任意频率倒数多项式的一致消去

写 $e(x)=\exp(2\pi i x)$，$\lambda(n)=(-1)^{\Omega(n)}$，$\mu$ 为 Möbius 函数。下文研究

$$
 \lambda(n)e\left(\frac{\theta_1}n+\frac{\theta_2}{n^2}
                       +\cdots+\frac{\theta_k}{n^k}\right)
$$

在长区间上的平均。次数固定，各个 $\theta_j$ 可以互相独立地随区间变化，大小没有限制。

**范围。** 本文给出定性数学推导和有限算例，未经 Lean 形式化。证明中固定许多层素数区间，最后才令原求和区间增长。该方法没有给出实用的收敛速度。

## 1. 结论与有限分解

记 $\Phi_\theta(t)=\sum_{j=1}^k\theta_jt^j$，$\mathcal S_Y$ 为素因子都不超过 $Y$ 的正整数集，$B_Y=\prod_{p\le Y}(1-1/p)$。形如 $\prod_{p\in\mathcal P}$ 的欧拉乘积中，每个素数各取一次。

**定理。** 固定正整数 $k$ 和 $0<c<C<\infty$，写 $I=[c,C]$。对 $f=\lambda$ 或 $f=\mu$ 均有

$$
 \boxed{\displaystyle
 \lim_{X\to\infty}\sup_{\theta\in\mathbb R^k}
 \frac1X\left|\sum_{n/X\in I} f(n)e(\Phi_\theta(1/n))\right|=0.}
 \tag{1}
$$

另有光滑数版本

$$
 \lim_{Y\to\infty}B_Y\int_0^\infty
 \sup_{\theta\in\mathbb R^k}
 \left|\sum_{\substack{a\in\mathcal S_Y\\au\in I}}
      \frac{f(a)}a e(\Phi_\theta(1/a))\right|\frac{du}u=0 .
 \tag{2}
$$

这里的上确界在积分内，允许逐个 $u$ 改变所有频率。两式都允许在和内乘 $n^{it}$ 或 $a^{it}$，并同时对 $|t|\le T$ 取上确界，$T$ 任意固定。也可以把各因子 $e(\theta_j/a^j)$ 换成离散加法群 $\mathbb Q$ 上任意单位模字符 $\chi_j(1/a^j)$，字符可分别选取。这是因为每个有限和可取公分母 $L$，只需指定 $\chi_j(1/L^j)$，而实频率已可给出它的所有值。取上确界的函数可测，例如实频率可以限制到可数稠密集。

只需证明 $f=\lambda$。由

$$
 \mu(n)=\lambda(n)\sum_{d^2\mid n}\mu(d),\qquad
 \lambda(d^2m)=\lambda(m),
$$

固定 $d$ 后，(1) 用尺度 $X/d^2$，(2) 换元 $u'=d^2u$，每个系数除以 $d^{2j}$。在 (2) 中只对 $d\in\mathcal S_Y$ 求和。两式在 $d>D$ 部分分别由 $C\sum_{d>D}d^{-2}$ 和 $\log(C/c)\sum_{d>D}d^{-2}$ 控制。因此 $\lambda$ 的结论可逐项传给 $\mu$。

### 1.1 证明思路

单看相位对 $n$ 的导数，$\theta_j$ 任意大时很难统一选定估计的尺度。这里先把整数的一部分分解为许多短区间内的因子。每个因子有一张候选表，真实位置在表中均匀分布。把候选分母通分后，问题变成一个紧环面上三角多项式的最大值估计。

先用只含素数的表。互素性让各候选在给定共同像时可以独立取原像。这一步把高值集合限制到很少的格子，却不一定降低最大值。再加入一张由素数和两个素数的乘积混合而成的表。若最大值依然几乎不变，则几乎每个候选都必须命中那少数格子。本文证明这些命中只能集中在同一个小分母有理点附近。此时用两类候选的相反符号和素数和估计就能迫使最大值下降。

处理混合次数时，高值格子可能只在部分坐标上靠近有理数。为此先分别对每一个次数迭代无符号多项式，再通过偶次矩同时控制有符号多项式的所有一维切片。

### 1.2 有限判据

给定 $0<\delta<1/10$。取一个有限素数集 $\mathcal P$，各 $p\in\mathcal P$ 独立取非负整数估值 $V_p$，其分布为 $\Pr(V_p=v)=(1-1/p)p^{-v}$。令 $A=\prod p^{V_p}$，$B=\prod_{p\in\mathcal P}(1-1/p)$。每个支撑在 $\mathcal P$ 上的正整数 $a$ 有概率 $B/a$。

我们在第 6 节构造 $\mathcal P$ 并使用辅助随机量，公布一部分信息，达到以下条件。失败与否由公布的信息决定，失败概率至多 $3\delta$。成功时，条件分布可以写成

$$
 A=b_0\prod_\ell q_{\ell,i_\ell},\qquad
 P_\ell\le q_{\ell,i}<(1+w_\ell)P_\ell,\qquad
 \sum_\ell w_\ell\le\delta.                                      \tag{3}
$$

各表、$b_0$ 和所有区间均已公布。隐藏的 $i_\ell$ 独立，分别在 $\{1,\ldots,m_\ell\}$ 中均匀。允许重复。置

$$
 Q_\ell=\prod_{i=1}^{m_\ell}q_{\ell,i},\quad
 D(\mathbf i)=\prod_\ell \frac{Q_\ell}{q_{\ell,i_\ell}},\quad
 F(\theta)=\mathbb E_{\mathbf i}\lambda(D(\mathbf i))
       e\big(\Phi_\theta(D(\mathbf i))\big).
$$

成功时还要求

$$
 \|F\|_{L^\infty(\mathbb T^k)}\le\delta ,
 \qquad \mathbb T=\mathbb R/\mathbb Z .                           \tag{4}
$$

**由判据推定理。** 在 (2) 中令 $Y\ge\max\mathcal P$。按 $B_Y/a$ 的概率分布抽取 $a$，把它写成 $Ab$，固定 $\mathcal P$ 外的独立部分 $b$。成功时以 $A_*=b_0\prod P_\ell$ 替代窗口里的 $A$。因为 $1\le A/A_*\le e^\delta$，指示函数的误差在 $du/u$ 中至多 $2\delta$。令 $L=bb_0\prod Q_\ell$，有 $Ab=L/D(\mathbf i)$，$\lambda(Ab)=\lambda(L)\lambda(D(\mathbf i))$。把 $\theta_j$ 换成 $\theta_j/L^j$ 后，条件平均由 (4) 控制。失败时直接以窗长估计。故 (2) 的左端在取极限前至多 $2\delta+4\delta\log(C/c)$。若加扭曲，可同时把 $(Ab)^{it}$ 换成 $(A_*b)^{it}$，代价至多 $T\delta\log(C/c)$。

在 (1) 中令 $g(v)=v1_I(v)$，先不加扭曲。归一化和恰等于

$$
 \frac1B\sum_{(b,\prod_{p\in\mathcal P}p)=1}
    \frac{\lambda(b)}b\,
       \mathbb E_A\!\left[
       \lambda(A)e(\Phi_\theta(1/(Ab)))g(Ab/X)\right].
$$

对每个固定的 $A,A_*$，把 $g(Ab/X)$ 换成 $g(A_*b/X)$。用各互素余类上的 Riemann 和，对绝对误差有

$$
 \lim_{X\to\infty}\frac1B\sum_{(b,\prod p)=1}
 \frac{|g(Ab/X)-g(A_*b/X)|}b
 =\int_0^\infty |g(vA/A_*)-g(v)|\,\frac{dv}v\ll_I\delta .
$$

同理，单项的绝对权和极限为 $\int|g(v)|\,dv/v$。这里固定 $\mathcal P$，每个区间 $[x,Cx/c]$ 中正整数倒数和一致有界，所以这些 $b$ 和有与 $A,A_*,X$ 无关的可积上界，允许对公布数据及隐藏位置使用支配收敛。现在应用 (4)，失败时仍只用绝对权和，得上极限 $O_I(\delta)$。扭曲的替换同前。令 $\delta\downarrow0$ 即可。

通过阶梯逼近，(1) 的窗函数可换成正半轴上任意固定紧支撑连续函数，(2) 的窗函数可换成 $L^1(du/u)$ 中任意固定函数。后者的逼近误差至多相应的 $L^1$ 距离，对一般函数所用的级数由绝对值积分有限而几乎处处收敛。

## 2. 最后一张表所需的算术估计

本节独立于表的构造。令 $P$ 趋于无穷，$L=\log P$，$1/L\le w\le 1/2$。在 $[P,(1+w)P)$ 上分别按倒数权抽取

- $\mathcal L_1$ 中的素数，
- $\mathcal L_2$ 中的 $n=qr$，$q,r$ 均为素数，$P^{0.30}\le q<P^{0.35}$。

后一种分解唯一，因为 $r>q$。两类未归一化的倒数质量都为 $\asymp w/L$。第一类直接用素数定理，第二类先对 $r$ 用素数定理，再用 $\sum_{P^{0.30}\le q<P^{0.35}}1/q\sim\log(0.35/0.30)$，这里 $q$ 只过素数。这些估计均由下文引用的素数定理及分部求和得到。

置 $\mathcal L=(\mathcal L_1+\mathcal L_2)/2$。设 $1\le b\le P^{0.04}$，$c_1,\ldots,c_k$ 为整数，$\xi_j$ 为实数，$\|\xi\|_\infty\le P^{0.04}$。以 $\bar n$ 表示 $n$ 模 $b$ 的逆，$b=1$ 时相应项视为零。每个候选的最小素因子至少为 $P^{0.30}$，均可取逆。我们要证一致估计

$$
 \mathbb E_{n\sim\mathcal L}\lambda(n)
 e\left(\sum_{j=1}^k\left(\frac{c_j\bar n^j}{b}
                        +\xi_j(P/n)^j\right)\right)=o(1).
 \tag{5}
$$

### 2.1 两个初等多项式估计

先回顾 Weyl 估计。对 $j\ge2$，$R$ 为首项系数 $\alpha$ 的 $j$ 次实多项式，$J$ 是长度 $H$ 的区间。若 $(a,q)=1$，$|\alpha-a/q|\le 2/q^2$，$q\le H^j$，则

$$
 \left|\frac1H\sum_{n\in J}e(R(n))\right|^{2^{j-1}}
 \ll_j H^{o(1)}(H^{-1}+q^{-1}+qH^{-j}).                       \tag{6}
$$

为说明所用的范围，把区间和乘以共轭，按两个自变量的差展开，此后每步先对已有的差用 Cauchy 再展开平方。共做 $j-1$ 次，每个差的绝对值至多 $2H$，内层区间为若干平移区间的交。任一差为零的贡献为 $O_j(H^{-1})$，其余内和为一次相位的几何级数，线性系数为 $j!\alpha$ 乘各差的积。因此左端至多

$$
 O_j(H^{-1})+O_j\left(
 H^{-j}\sum_{h=1}^{\lfloor(2H)^{j-1}\rfloor}
 \tau_{j-1}(h)\min(H,\|j!\alpha h\|^{-1})\right),
$$

其中 $\|x\|$ 表示到最近整数的距离，$\tau_m$ 是有序 $m$ 因子分解数。固定 $m$ 时 $\tau_m(h)\le h^{o(1)}$，由素数幂公式即可得到。按每段 $\max(1,\lfloor q/(8j!)\rfloor)$ 个相邻 $h$ 分组，段内不同 $j!\alpha h$ 的圆距至少 $1/(2q)$，因为对应的有理点不同，差的逼近误差至多 $1/(4q)$。每段贡献至多 $O(H+q\log(2q))$ 乘约数界。相乘即得 (6)。

令 $B$ 为所有分数 $a_j/b$ 约分后的最小公分母。对某个只依赖 $k$ 的 $0<\nu\le1$，有

$$
 \frac1b\left|\sum_{u\bmod b}^{*}
 e\left(\sum_{j=1}^k a_j u^j/b\right)\right|\ll_k B^{-\nu},
 \tag{7}
$$

星号表示单位类。单位群到模 $B$ 的单位群的约化满射等纤维，每个纤维至多 $b/B$ 个元素，故只须证 $B=b>1$。

记 $B_j$ 为单个分数的简约分母，$v_j=(10k)^{-j}$。取最大的 $j$ 使 $B_j>b^{v_j}$，它存在，因为 $\prod B_j\ge b$ 且 $\sum v_j<1$。以 $\sum_{d\mid(u,b)}\mu(d)$ 展开互素条件。对 $d>b^{v_k/(10k)}$ 的项，除以 $b$ 后总量至多 $\tau_2(b)b^{-v_k/(10k)}$。其余 $d$ 令

$$
 \ell=\operatorname{lcm}(d,B_{j+1},\ldots,B_k)
   \le b^{v_k/(10k)+\sum_{i>j}v_i}\le b^{v_j/(3k)} .
$$

在允许的每个 $\ell$ 余类中写 $u=u_0+\ell x$。次数高于 $j$ 的项模一恒定，$j$ 次项的首系数分母 $q=B_j/(B_j,\ell^j)$ 至少 $b^{v_j/2}$，且 $q\mid b/\ell$。若 $j=1$，整周期和为零。其余情况取 $H=b/\ell$，有 $q\le H$，所以 (6) 省去 $b$ 的某个固定正幂。合并各类，再乘至多 $\tau_2(b)=b^{o(1)}$ 项即证 (7)。

另对 $m\asymp M$ 内任意子区间 $J$，有

$$
 \left|\int_J e\left(\sum_{j=1}^k T_j(M/m)^j\right)dm\right|
 \ll_k M(1+\|T\|_\infty)^{-1/k}.                                \tag{8}
$$

比例常数在固定的正紧区间内选取。换元 $u=M/m$，得到固定光滑权和多项式 $R(u)=\sum T_j u^j$。若 $W=\|T\|_\infty>1$ 且 $k\ge2$，集合 $|R'|\le W^{1/k}$ 的长度 $h$ 为 $O_k(W^{-1/k})$。事实上，若 $h>0$，在其中可取 $k$ 个互距至少 $h/(3k)$ 的点，在这些点上对 $R'$ 作 Lagrange 插值得 $W\ll_k W^{1/k}h^{-(k-1)}$。其余部分划分为 $O_k(1)$ 个 $R'$ 单调且不变号的区间，各用一次分部积分。$k=1$ 直接分部积分，$W\le1$ 用长度估计。

在 $m\asymp M$ 的任一子区间，把各单位类的和换为积分除以 $b$，每类误差由总变差控制为 $O_k(1+\|T\|_\infty)$。因为取逆置换单位类，(7)、(8) 给出

$$
 \begin{aligned}
 &\left|\sum_{m\in J,\,(m,b)=1}
  e\left(\sum_{j=1}^k(a_j\bar m^j/b+T_j(M/m)^j)\right)\right|\\
 &\qquad\ll_k M B^{-\nu}(1+\|T\|_\infty)^{-1/k}
                + b(1+\|T\|_\infty).
 \end{aligned}                                                 \tag{9}
$$

### 2.2 证明 (5)

先把有理系数同时约分，使 $b$ 恰为最小公分母。这不影响候选上的相位。置 $Z=\|\xi\|_\infty$，取 $A=1000k/\nu$。

若 $\max(b,Z)\le L^A$，使用 [Kedlaya 讲义中的 Siegel–Walfisz 定理 10.11](https://kskedlaya.org/ant/chap-errorbounds2.html)。对 $x$ 与 $P$ 或 $P/q$ 同阶的尺度、任意单位类 $s\bmod b$，有

$$
 \pi(x;b,s)=\frac{\operatorname{Li}(x)}{\varphi(b)}
          +O_{k}(xL^{-4A-10}).
$$

这里 $\varphi$ 为 Euler 函数，$q$ 是第二类中的小素数。先看第一类，逐类分部求和。去掉 $\lambda$ 后的期望为

$$
 \frac{1}{\varphi(b)}\sum_{s\bmod b}^{*}
 e\left(\sum_j c_j s^j/b\right)
 \frac{\int_1^{1+w}e(\sum_j \xi_j/t^j)\,dt/t}{\log(1+w)}+o(1).
 \tag{10}
$$

确实，误差可支付 $b$ 个类、$O_k(1+Z)$ 的变差和 $L/w$ 的归一化。将积分内的 $1/\log(Pt)$ 换为 $1/L$ 引入的归一化误差为 $O(1/L)$。对第二类固定 $q$，对 $r$ 作同样计算，尺度换成 $P/q$。乘 $q$ 再取逆仍置换单位类，代换 $t=qr/P$ 后得到完全相同的 (10)，误差对 $q$ 一致。最后按 $q$ 的实际条件权重平均。两类的 $\lambda$ 分别为 $-1,+1$，故主项相消。

以下设 $\max(b,Z)>L^A$。在 $(n,b)=1$ 上定义 $H(n)$ 为 (5) 中的指数因子，其余处置零。对每个子区间 $J\subset[P,2P)$，我们证明

$$
 \left|\sum_{n\in J}\Lambda(n)H(n)\right|
 +\left|\sum_{\substack{qr\in J,\ q,r\ {\rm prime}\\
                         P^{0.30}\le q<P^{0.35}}} H(qr)\right|
 \ll_k P L^{-15}.                                                \tag{11}
$$

$\Lambda$ 为 von Mangoldt 函数。去掉素数的高次幂只需 $O(\sqrt P\,L^2)$，对第一和用权 $1/(n\log n)$，对第二和用权 $1/n$ 分部求和。再用两类倒数质量下界可知各自的归一化期望均为 $o(1)$。

为证 (11)，令 $U=V=P^{1/4}$，下标表示截断，$*$ 表示 Dirichlet 卷积。由 $\log=1*\Lambda$、$\mu*1=1_{\{1\}}$ 展开 Vaughan 恒等式

$$
 \Lambda=\mu_{\le U}*\log-\mu_{\le U}*\Lambda_{\le V}*1
           +\Lambda_{\le V}+(\mu_{>U}*1)*\Lambda_{>V}.
$$

第三项消失。前两项先固定 $u\le P^{1/2}$，外系数绝对值至多 $1+\log u$，因为 $\sum_{d\mid u}\Lambda(d)=\log u$。可限于 $(u,b)=1$。对剩余变量 $m$ 用 (9)，取 $M=P/u$，$a_j=c_j\bar u^j$，$B=b$，$T_j=\xi_j$。若有权 $\log m$ 再作分部求和。总贡献至多

$$
 O_k\left(L^3\big[P L^{-100}+P^{1/2} b(1+Z)\big]\right)
 \ll_k P L^{-15}.
$$

最后一个卷积和第二类素数乘积和均分为 $O(L^2)$ 个双线性和。在每个二倍区间盒内，$m\asymp M$，$n\asymp N$，$MN\asymp P$，$M,N\gg P^{1/4}$，$mn\in J$，系数满足

$$
 \sum_m|\alpha_m|^2\ll ML^3,\qquad \sum_n|\beta_n|^2\ll NL^3 .
$$

这是因为 $|\mu_{>U}*1|\le\tau_2$，$\tau_2(m)^2\le\tau_4(m)$，$\sum_{m\le x}\tau_4(m)\ll x\log^3(2x)$。其余系数只涉及 $\Lambda$ 或素数指示函数。

对 $m$ 作 Cauchy，展开平方后内积的核为

$$
 K(n,n')=\sum_{\substack{m\asymp M\\mn,mn'\in J}}
 H(mn)\overline{H(mn')}.
$$

取 $(nn',b)=1$。在 (9) 中代入

$$
 a_j=c_j(\bar n^j-(\overline{n'})^j),\qquad
 T_j=\xi_j(P/M)^j(n^{-j}-n'^{-j}).
$$

其中 $\overline{n'}$ 表示 $n'$ 的逆。由中值定理，$\|T\|_\infty\asymp_k Z|n-n'|/N$。我们验证每行的绝对值和均为 $O_k(MNL^{-50})$。

- 误差项贡献 $\ll_k Nb(1+Z)\ll_k NP^{0.08}$，足够。
- 若 $Z>L^A$，则对 (9) 中的主项只用连续积分节省。$|n-n'|\le NZ^{-1/2}$ 的项贡献 $\ll M(1+NZ^{-1/2})$，其余贡献 $\ll_k MNZ^{-1/(2k)}$。
- 若 $b>L^A$，取 $c_j/b$ 的简约分母 $b_j\ge b^{1/k}$。新公分母 $B$ 至少为 $b_j/(b_j,n^j-n'^j)$。对每个 $d\mid b_j$，模 $d$ 单位群中 $j$ 次方映射的每个纤维至多 $j^{2\omega(d)}$ 个元素，$\omega$ 为不同素因子个数。这由奇素数幂的单位群循环、二的幂的单位群至多有两个循环因子和中国剩余定理得到。对固定 $j$ 这是 $d^{o(1)}$ 的界。因 $N\gg P^{1/4}$，$d\le P^{0.04}$，有

$$
 \begin{aligned}
 \frac1N\sum_{n'\asymp N}(b_j,n^j-n'^j)
 &=\sum_{d\mid b_j}\frac{\varphi(d)}N
       \#\{n'\asymp N:n'^j\equiv n^j\bmod d\}\\
 &\ll_k b_j^{o(1)}.
 \end{aligned}
$$

由 $0<\nu\le1$ 和凹性，$B^{-\nu}$ 在允许的 $n'$ 上求和除以 $N$ 至多 $O_k(b_j^{-\nu+o(1)})$。这给出所需行和界。

最后用 $2|\beta_n\beta_{n'}|\le|\beta_n|^2+|\beta_{n'}|^2$ 及核的对称绝对值。每个双线性和的模方至多 $O_k(M^2N^2L^{-44})$。加总各盒即得 (11)，从而证明 (5)。

## 3. 随机素数的原像落在少量格子中的概率

这一步给出以后迭代所用的指数。以下记 $[k]=\{1,\ldots,k\}$，$s=\sum_{j=1}^k j$，$s_J=\sum_{j\in J}j$，其中 $\varnothing\ne J\subseteq[k]$。设

$$
 \begin{gathered}
 C_0=2^{k+6}(s+1),\quad C_1=10kC_0,\quad C_2=10(s+C_1),\\
 C_*=10kC_2,\qquad \sigma=\delta/64,\qquad
 0<\varepsilon<\frac{\sigma}{10^5 k C_*},\\
 \beta=\frac{1+\varepsilon^2}{1+\varepsilon},\qquad
 d_J=s_J-C_*\varepsilon^2.
 \end{gathered}                                                  \tag{12}
$$

固定这些参数，令 $P$ 充分大。每个第 $j$ 坐标等分为 $\lceil P^{j(1+\varepsilon)}\rceil$ 格，取半开格，作乘积网格。记

$$
 T_n(x)_j=n^j x_j\pmod1,\qquad
 B_p(E;y)=p^{-s_J}\#\{x\in E:T_p(x)=y\}.
$$

**原像引理。** 设 $E\subset\mathbb T^J$ 由选定的 $N$ 个格覆盖。当 $|J|\ge2$ 时，再要求对每个 $j\in J$，固定其余坐标的格号后，所选的第 $j$ 坐标格数至多 $P^{j(1+\varepsilon)-\sigma}$。$|J|=1$ 时完全没有这个要求。写 $\gamma=N/P^{s_J(1+\varepsilon)}$。则对所有 $y$ 有

$$
 \mathbb E_{p\sim\mathcal L_1} B_p(E;y)
 \ll_k\frac{\log P}{w}\big(\gamma^\beta+P^{-d_J}\big).           \tag{13}
$$

### 3.1 大命中数迫使出现有理逼近

以下 $C=2^{k+3}$ 仅用于网格误差。为兼顾第 5 节的混合分布，对每个格中心 $z$，令 $n_z$ 计数 $P\le n<2P$ 内最小素因子至少 $P^{0.30}$ 且满足

$$
 \|n^j z_j-y_j\|\le C P^{-j\varepsilon}\qquad(j\in J)          \tag{14}
$$

的整数。若某个坐标有

$$
 z_j=a/b+v\pmod1,\quad (a,b)=1,\quad
 b\le P^{C_0\varepsilon},\qquad P^j|v|\le P^{C_0\varepsilon},
 \tag{15}
$$

则称这个坐标有小分母逼近。

若 $R\subseteq J$ 是所有有小分母逼近的坐标，$r=s_R$，则

$$
 n_z\ll_k P^{1-(s_J-r)\varepsilon}.                             \tag{16}
$$

只需对剩下的坐标 $J'=J\setminus R$ 论证，可把整数的素因子限制去掉。若 $J'$ 为空则显然。对每个 $j\in J'$ 取 $H_j=\lfloor P^{j\varepsilon}/(4C)\rfloor$。Fejér 核 $H_j^{-1}|\sum_{v=0}^{H_j-1}e(vx)|^2$ 在 $\|x\|\le C P^{-j\varepsilon}$ 上至少为一个正常数乘 $H_j$，其常数 Fourier 系数为一，其余系数绝对值至多一。展开这些核在 $n^j z_j-y_j$ 上的乘积。若命中数大于足够大常数倍 $P^{1-s_{J'}\varepsilon}$，则常数项至多占总和一半，故有某非零整数向量 $|h_j|<H_j$ 使

$$
 \left|\sum_{P\le n<2P}e\left(\sum_{j\in J'}h_j z_j n^j\right)\right|
 \gg_k P^{1-s_{J'}\varepsilon}.
$$

取最高非零次 $j$。若 $j=1$，几何级数直接给出 (15)。若 $j\ge2$，令 $A=2^{k+3}(s+1)$。对 $h_jz_j$ 作 Dirichlet 逼近，得互素 $a',q$，$q\le P^{j-A\varepsilon}$，误差至多 $2/(qP^{j-A\varepsilon})$。由 (6) 有

$$
 P^{-2^{j-1}s_{J'}\varepsilon}
 \ll_k P^{o(1)}(P^{-1}+q^{-1}+P^{-A\varepsilon}).
$$

因此 $q\le P^{A\varepsilon}$。除以 $h_j$ 并约分即得 (15)，与 $j\in J'$ 矛盾。这证明了 (16)。

所有有小分母逼近的坐标的格号组合至多 $P^{C_1\varepsilon}$ 种。每个坐标有 $O(P^{2C_0\varepsilon})$ 个有理点，每个点影响 $O_k(P^{(C_0+j)\varepsilon})$ 个格。

### 3.2 很多命中时的更精确逼近

对任何固定 $0<U<\varepsilon/10$，若 $n_z\ge P^{1-U}$，则每个坐标都满足

$$
 z_j=a/b+v\pmod1,\quad (a,b)=1,\quad
 b\le P^{2U},\qquad |v|\le P^{-j(1+\varepsilon)+2U}.
 \tag{17}
$$

事实上由 (16) 每个坐标均有 (15)。固定其中一个，令 $M=P^j|v|$。在每个模 $b$ 的余类上，有理部分 $n^j a/b$ 模一不变，实函数 $x^jv$ 在 $[P,2P)$ 变动 $O_k(M)$。若 $M>0$，导数绝对值 $\asymp_k M/P$，因此 (14) 限制在 $O_k(1+M)$ 个区间内，总长至多

$$
 O_k\big(P\min(1,P^{-j\varepsilon}(1+1/M))\big).
$$

每个区间的点数至多长度除以 $b$ 再加一。合计所有类得

$$
 P^{-U}\ll_k\min(1,P^{-j\varepsilon}(1+1/M))+b(1+M)/P.
$$

由 (12)、(15) 知最后一项为 $o(P^{-U})$，故 $M\ll_k P^{-j\varepsilon+U}$，$M=0$ 时亦然。现在 $a n^j/b$ 距 $y_j$ 至多 $O_k(P^{-j\varepsilon+U})$。由于 $b<P^{0.30}$，每个命中整数在模 $b$ 下均为单位。利用第 2 节的单位根计数，能命中的余类数至多 $O_k(b^{o(1)}(bP^{-j\varepsilon+U}+1))$。所以

$$
 P^{-U}\ll_k P^{o(1)}(P^{-j\varepsilon+U}+1/b),
$$

从而 $b\le P^{2U}$，得到 (17)。

### 3.3 合计格子的贡献

给定 $p$，每格至多含一个 $T_p$ 原像，因为每边长度小于 $p^{-j}$。每个原像所在格的中心满足 (14)。单个素数的概率 $\ll\log P/(wP)$，所以只需证明

$$
 P^{-s_J-1}\sum_{z\ {\rm selected}} n_z
 \ll_k \gamma^\beta+P^{-d_J}.                                   \tag{18}
$$

按 $R$ 分类。

- 若 $R$ 为空，(16) 给出 $O_k(\gamma)$，足够，因为 $\gamma\le 2^k$。
- 若 $\varnothing\ne R\ne J$，一方面用所选的总格数 $N$，另一方面枚举 $R$ 的格号，对任一 $j\in J\setminus R$ 用切片条件，其余坐标任取。结合 (16)，贡献至多常数乘

$$
 \min\big(\gamma P^{\varepsilon r},\,P^{-r-\sigma+C_1\varepsilon}\big)
 \le\gamma^\beta .
$$

这里将第一项的 $\beta$ 次幂乘第二项的 $1-\beta$ 次幂，用了
$\beta\varepsilon-(1-\beta)=\varepsilon^2$ 以及
$\varepsilon^2 r\le(1-\beta)(\sigma-C_1\varepsilon)$。

- 若 $R=J$，取 $u=C_2\varepsilon^2$。其中 $n_z<P^{1-u}$ 的格子贡献至多常数乘

$$
 P^{-u}\min\big(\gamma P^{\varepsilon s_J},P^{-s_J+C_1\varepsilon}\big)
 \le\gamma^\beta ,
$$

因为 $u\ge\varepsilon^2s_J+(1-\beta)C_1\varepsilon$。其余格子满足 (17)，每个坐标有 $O(P^{4u})$ 个可能的分数，每个分数影响 $O(P^{2u})$ 个格子。格数至多 $P^{10ku}$，故这些格子的贡献至多常数乘 $P^{-s_J+10ku}=P^{-d_J}$。得到 (18)，从而 (13) 成立。

## 4. 逐层缩小高值集合

把 (3) 中的一张表称为一层。看已抽取的表，以下记 $D$ 为其 $D(\mathbf i)$ 的一个确定上界。除 (4) 中的有符号多项式外，同时考虑每个次数的无符号多项式

$$
 F_j^+(t)=\mathbb E_{\mathbf i}e(D(\mathbf i)^jt).
$$

本节用 $H$ 表示 $F$ 或某个 $F_j^+$，相应取 $J=[k]$ 或 $J=\{j\}$。各多项式的系数绝对值和至多一，且 $|\partial_j H|\le 2\pi D^j$。令

$$
 S=\|H\|_\infty,\qquad G(t)=|\{x:|H(x)|\ge t\}|,
$$

测度为归一化 Haar 测度。假定 $S\ge\delta$ 并已知

$$
 G(t)\le\exp[-h(t-a)_+]\quad(t\in\mathbb R),\quad h>0.
 \tag{19}
$$

其中 $x_+=\max(x,0)$。对无符号多项式始终有 $S=1$，取 $0<a\le\delta/16$。对有符号多项式取 $\delta/4\le a\le\delta/3$。

新表在 $[P,(1+w)P)$ 中独立抽 $m$ 个数 $q_i$，置 $Q=\prod_i q_i$。更新为

$$
 H'(\theta)=\frac1m\sum_{i=1}^m
        \omega_i H(T_{Q/q_i}(\theta)).
 \tag{20}
$$

对 $F$ 取 $\omega_i=\lambda(Q/q_i)$，对 $F_j^+$ 取 $\omega_i=1$。于是 $S'\le S$，$D'=D(2P)^{m-1}$ 可作新的上界。假定 $D\le P^{1+\varepsilon}$，$1/\log P\le w\le1/2$，$0<\kappa\le\delta/100$，$\log(1/\kappa)=o(\log P)$。第 6 节将使这个小量对所有层一致趋零。

### 4.1 由单次数控制所有切片

在对 $F$ 用纯素数层更新 (19) 时，额外假定每个 $F_j^+$ 已有 (19)，参数记为 $h_j,a^+$，且 $h_j\ge(\log P)/2$。固定 $j$ 之外所有坐标，对每个 $v>0$ 有

$$
 \int_{\mathbb T}\cosh(v|F(\theta)|)\,d\theta_j
 \le\int_{\mathbb T}\cosh(v|F_j^+(t)|)\,dt .                     \tag{21}
$$

确实，把 $|F|^{2m}$ 展开为 $F^m\overline F^{\,m}$，对 $\theta_j$ 积分只留下两侧 $D(\mathbf i)^j$ 之和相等的项。逐项取绝对值，就得到无符号多项式的同一偶次矩。再按非负系数求和即得 (21)。

取 $v=h_j/2$。由 (19)，右端至多 $2e^{v a^+}$，这是把 $\exp(v(|F_j^+|-a^+)_+)$ 用尾积分估计所得。因此所有这样的切片在 $|F|\ge \delta/4-\delta/100$ 处的长度至多

$$
 4\exp[-v(\delta/4-\delta/100-a^+)]\le P^{-2\sigma}.           \tag{22}
$$

注意，无符号多项式的起始水平 $a^+$ 低于有符号多项式的起始水平 $a$。这个差额使 (22) 能覆盖下文每一个需要使用切片估计的水平。

把第 3 节每个大格沿各边再等分成 $\lceil 10k/\kappa\rceil$ 份。由导数界，和 $E_t=\{|H|\ge t\}$ 相交的小格都落在 $E_{t-\kappa}$ 内。只保留这些小格所在的大格，个数至多

$$
 N\ll_k \kappa^{-k}P^{s_J(1+\varepsilon)}G(t-\kappa).
 \tag{23}
$$

当 $H=F$ 且 $t>a+\kappa$，固定其余坐标的大格号，再分别固定各小格号。每个组合取这些小格的中点作切片。由 (22) 计数，所选的第 $j$ 坐标大格数至多

$$
 O_k\big(\kappa^{-k}P^{j(1+\varepsilon)-2\sigma}\big)
 \le P^{j(1+\varepsilon)-\sigma}.
$$

所以满足 (13) 的切片条件。无符号单次数始终可以直接用 (13)。

### 4.2 纯素数层

设 $q_i$ 独立同分布于 $\mathcal L_1$，记

$$
 \eta=\varepsilon^2/1000,\quad
 c_*=\min\left(\beta h,\frac{d_J\log P}{S-a}\right),\quad
 R=1+\log\log P+\log(1/w)+\log(1/\kappa).
$$

若对充分大的常数 $C_k'$ 有

$$
 \kappa c_*\ge C_k' R,                                          \tag{24}
$$

则除去候选重复以及额外概率至多 $e^{-\kappa c_*}$ 的事件，(19) 对新多项式成立，参数为

$$
 a'=a+10\kappa,\qquad h'=(1-\eta)m c_* .                         \tag{25}
$$

**证明。** 对 $0\le t\le S$，由 (13)、(19)、(23) 有

$$
 \sup_y\mathbb E_{p\sim\mathcal L_1}B_p(E_t;y)
 \le\exp\big(O_k(R)-c_*(t-a-\kappa)_+\big).                      \tag{26}
$$

确实 $c_*(t-a-\kappa)_+\le d_J\log P$。当 $t\le a+\kappa$ 时只用概率至多一，无需切片估计。

固定互异的素数 $q_i$，令 $\theta$ 均匀，$y=T_Q(\theta)$，$x_i=T_{Q/q_i}(\theta)$。给定 $y$，各 $x_i$ 独立且在 $T_{q_i}(x_i)=y$ 的所有根中均匀。对每个坐标，$Q^j$ 个原像由模 $Q^j$ 的余类编号，其模各 $q_i^j$ 的投影由中国剩余定理给出独立均匀余类，不同坐标也独立。

若 $|H'(\theta)|\ge t$，则 $\sum_i|H(x_i)|\ge mt$。把各值向下取整到间距 $\kappa$ 的网，得 $0\le r_i\le S$，$\sum_i r_i\ge m(t-\kappa)$。对每组 $r_i$，在候选互异事件上先用上述根分解，再对非负乘积 $\prod_i B_{q_i}(E_{r_i};y)$ 去掉互异指示。此时用各候选独立性和 (26) 相乘即可，不需要对重复的候选使用根分解。对至多 $(2/\kappa)^m$ 组网点取并集，利用
$\sum_i(r_i-a-\kappa)_+\ge m(t-a-2\kappa)_+$，得

$$
 \mathbb E[1_{\rm distinct}G'(t)]
 \le \exp\big(O_k(mR)-mc_*(t-a-2\kappa)_+\big).
 \tag{27}
$$

这里 $G'$ 表示新多项式的尾函数。对 $[a+9\kappa,1]$ 内间距 $\kappa$ 的整数倍网点，用 Markov 不等式估计违反

$$
 G'(t)\le\exp[-(1-\eta)mc_*(t-a-9\kappa)]
$$

且候选互异的概率。每点至多 $\exp(O_k(mR)-7m\kappa c_*)$。由 (24)，加总至多 $2/\kappa$ 点仍不超过 $e^{-\kappa c_*}$。再将任意 $t\in[a+10\kappa,1]$ 向下取整，得到 (25)。

### 4.3 混合层保留单次数估计

混合层从 $\mathcal L$ 独立抽样，可以有重复。只要 $h\kappa\ge\log(1/\kappa)$，(19) 总可取

$$
 a'=a+10\kappa,\qquad h'=h .                                    \tag{28}
$$

当 $t\le1$ 且 $|H'|\ge t$ 时，至少 $\kappa$ 比例的子值满足 $|H(x_i)|\ge t-\kappa$，因为各子值绝对值至多一。每个整数乘法保持均匀测度，故 $G'(t)\le G(t-\kappa)/\kappa$，得到 (28)。我们只需在无符号多项式上用这一步。

## 5. 混合层迫使最大值下降

回到完整的有符号多项式 $F$。仍假定 $D\le P^{1+\varepsilon}$、$S\ge\delta$，且有 (19)，$\delta/4\le a\le\delta/3$。现在假定

$$
 h(S-a)\ge \big((1+\varepsilon)s-3C_*\varepsilon^2\big)\log P.
 \tag{29}
$$

在 (20) 取 $m=\lceil(\log P)^2\rceil$，各 $q_i$ 独立同分布于 $\mathcal L$。设

$$
 \Delta=\frac{\delta\varepsilon^2}{10^4 s},\qquad
 \rho=\frac{\delta^2\varepsilon^2}{10^8 s},\qquad
 \tau=\frac{\delta}{100},\qquad U=20C_*\varepsilon^2.
$$

那么除概率 $O_{k,\delta,\varepsilon}(\exp(-c_\delta\log^2 P))$ 的事件，有

$$
 S'\le S-\rho .                                                 \tag{30}
$$

**证明。** 把 (23) 用在 $t=S-\Delta$，其中用 $\Delta$ 代 $\kappa$。由 (19)、(29) 和 $S-a\ge2\delta/3$，集合 $\{|F|\ge S-\Delta\}$ 可以用至多

$$
 \begin{aligned}
 O_k(\Delta^{-k})P^{s(1+\varepsilon)}
       \exp[-h(S-a-2\Delta)]
 \le P^{4C_*\varepsilon^2}
 \end{aligned}                                                  \tag{31}
$$

个大格覆盖。这里先固定全部参数再取 $P$ 充分大。

在保留的大格中，称格中心逐坐标都满足 (17) 的格为有理邻域。由 (12) 有 $U<\varepsilon/(100k)$。对任一 $y$，若某个候选 $n$ 有 $T_n(x)=y$ 且 $x$ 落在其余保留格内，则该格中心满足 (14)。即使把 $y_j$ 移到距离不超过 $P^{-j\varepsilon}$ 的网点，(14) 所取常数仍已足够。由 (17) 的逆否命题和 (31)，在每个网点，所有这些候选的数目至多 $P^{1-U+4C_*\varepsilon^2}$。单个候选的概率 $\ll(\log P)^2/P$，所以命中概率为 $o(1)$。对每个网点用 Hoeffding 不等式，再对 $P^{O_k(1)}$ 个网点取并集。除所述小概率外，对所有 $y$ 同时成立如下事实，至多 $\tau m$ 个样本指标能在这些非有理邻域的保留格中给出原像。

另一个同时成立的高概率估计是，对所有 $1\le b\le P^{2kU}$、$0\le c_j<b$、$|u_j|\le P^{-j\varepsilon+3U}$，有

$$
 \left|\frac1m\sum_{i=1}^m \lambda(q_i)
 F\left(\left(\frac{c_j\bar q_i^j}b+\frac{u_j}{q_i^j}\right)_{j=1}^k\right)
 \right|\le 2\tau .                                              \tag{32}
$$

这里 $b,c_j$ 为整数，$\bar q_i$ 对模 $b$ 取逆。固定旧表。对 $F$ 中任一项 $e(\Phi_\theta(d))$，$d\le P^{1+\varepsilon}$，代入 (32) 后对应于 (5) 的整数系数为 $d^jc_j$，实系数 $\xi_j=d^ju_j/P^j$ 满足 $|\xi_j|\le P^{3U}$。这些参数均在 (5) 的范围内，故平均的期望一致为 $o(1)$，因为旧多项式的系数绝对值和至多一。对实部和虚部分别用 Hoeffding 不等式。取所有可能的 $b,c_j$ 及各 $u_j$ 步长至多 $P^{-2}$ 的有限网，网点总数 $P^{O_k(1)}$ 就已足够，各 $u_j$ 的导数至多 $2\pi P^{j\varepsilon}$。联合估计和插值给出 (32)，失败概率仍如前。两处并集界都利用了 $m\ge\log^2 P$。

若 (30) 失败，取一点 $\theta$ 使 $|F'(\theta)|>S-\rho$。写 $y=T_Q(\theta)$ 和 $x_i=T_{Q/q_i}(\theta)$。平均绝对值迫使除至多 $\rho/\Delta<\tau$ 比例的指标外，都有 $|F(x_i)|\ge S-\Delta$。由第一个高概率事件，除至多 $2\tau$ 比例外，各 $x_i$ 落在有理邻域内。对这些指标逐坐标写

$$
 x_{i,j}=a_{i,j}/b_{i,j}+v_{i,j}\pmod1,\quad
 (a_{i,j},b_{i,j})=1,\quad b_{i,j}\le P^{2U},\quad
 |v_{i,j}|\le 2P^{-j(1+\varepsilon)+2U}.
$$

因 $T_{q_i}(x_i)=y$，$y_j$ 距 $q_i^j a_{i,j}/b_{i,j}$ 至多 $P^{-j\varepsilon+3U}$。每个分数都已约分，所得有理点中任意两个不同的点圆距至少 $P^{-4U}$。由于 $7U<\varepsilon$，对每个 $j$ 所有这些分数模一相同。取各坐标的最小公分母 $b\le P^{2kU}$，写成 $c_j/b$。取 $u_j=y_j-c_j/b$ 的小实代表，则 $q_i^jv_{i,j}=u_j$，所以

$$
 x_{i,j}=\frac{c_j\bar q_i^j}{b}+\frac{u_j}{q_i^j}\pmod1.
$$

最后 $\lambda(Q/q_i)=\lambda(Q)\lambda(q_i)$。由 (32) 及至多 $2\tau$ 比例例外项的替换误差，有 $|F'(\theta)|\le2\tau+4\tau<S-\rho$，矛盾。混合层中完全没有要求各候选彼此互素。

## 6. 有限抽样及所有误差的合计

下面逐步实现 (3)、(4)。$k,\delta,\varepsilon$ 已定，取一个辅助整数 $N$ 最后趋于无穷。我们先安排所有试验段，令 $\mathcal P$ 为这些段内的全体素数。每个 $N$ 只用有限集。

### 6.1 从估值产生候选

以 $\log\log p$ 为素数的坐标。一个试验段占据 $[s_0,s_0+4)$，令 $X=\exp(\exp(s_0+2))$。按给定 $1/\log X\le w\le1/2$，把 $[X,X^2)$ 划成相邻的 $[P,(1+w)P)$，舍去不完整的末段。初始层和纯素数层的候选为各区间内的素数。混合层再允许第 2 节中的素数乘积。它们的素因子都在同一试验段内，因为 $0.30e^2>1$ 且 $2e^2<e^4$。

一个试验段中估值的乘积恰为候选 $n$ 的概率为

$$
 B_{\rm seg}/n,\qquad B_{\rm seg}=\prod_{p\ {\text{in segment}}}(1-1/p)
 \longrightarrow e^{-4}.
$$

最后的极限由素数倒数和的 Mertens 公式得到，亦可对第 2 节的素数定理分部求和。初始层和纯素数层中，只要乘积为候选就算成功。在混合层的每个区间，设两类的未归一化倒数质量为 $H_1,H_2$。若乘积为第 $i$ 类的候选，再独立地以概率 $\min(H_1,H_2)/H_i$ 接受，接受才算成功。不公布实际类型。于是给定成功及区间，乘积的分布恰为 $\mathcal L_1$ 或 $\mathcal L$。每个完整区间贡献的成功概率 $\asymp w/\log X$，区间数 $\asymp(\log X)/w$，故每个试验段成功概率至少为某个绝对常数 $c_0>0$。不交的试验段独立。

每层预留多个相邻试验段，选第一个成功的段。若有任何层全部失败，则宣布失败。否则公布所选的段号、区间和所有未选段的估值。未选段的乘积并入 $b_0$。条件于这些信息，各层所选乘积相互独立，服从上述分布。根据所有已知区间决定每层的候选数 $m$，再把真实乘积放在均匀随机的一个位置，其余 $m-1$ 个位置独立地从相同分布抽取。公布有序表之后，真实位置仍然独立均匀，包括表中有重复值的情形。事实上，给定任一隐藏位置，表的条件分布都是同一个乘积律。

### 6.2 初始化

先取充分大的固定整数 $K$，取法见 6.4 节。从坐标 $N$ 起连续放 $K$ 个初始层，每层预留 $A_0$ 个段，取 $A_0$ 使 $K(1-c_0)^{A_0}\le\delta/2$。每层取 $w=\eta\delta/(100K)$、$m_0=\lceil e^N\rceil$ 个候选。给定区间，至少一张初始表出现重复的概率为 $o(1)$，由单个候选的概率上界 $\ll\log P/(wP)$ 和至多 $K m_0^2$ 对候选的并集界即得。

没有重复时，初始的 $m_0^K$ 个互补乘积 $D(\mathbf i)$ 互异，因为各层使用不交的素数。这些乘积的第 $j$ 次幂亦互异，故 $\|F_j^+\|_2^2=m_0^{-K}$。由 Markov 不等式，对所有 $j$ 同时得到 (19)，可取

$$
 h_0=KN/2,\qquad a_0^+=\delta/32 .
$$

确实在 $a_0^+\le t\le1$ 时用 $m_0^{-K}/(a_0^+)^2\le e^{-KN/2}$，其余水平显然。初始的确定乘积上界可取 $D_0=\prod_{\rm initial}(2P)^{m_0-1}$，故

$$
 \log D_0\le\exp(2N+O_{k,\delta,\varepsilon,K}(1)).
$$

### 6.3 后续分块和尺度

其余各层依次编号 $i=1,2,\ldots$，起始坐标为 $s_i$，占据 $[s_i,s_i+B_i)$，其中

$$
 B_i=4\lceil A_1+A_2\log(i+1)\rceil,\qquad
 w_i=\kappa_i=\frac{\eta\delta}{100(i+1)^2}.
$$

取 $A_1,A_2$ 使 $\sum_{i\ge1}(1-c_0)^{B_i/4}\le\delta/2$。所有层的宽度之和小于 $\delta$。每次 (25) 或 (28) 的水平增量为 $10\kappa_i$，总量小于 $\delta/32$。无符号从 $\delta/32$ 起永不超过 $\delta/16$。有符号在每块内从 $\delta/4$ 开始，永不超过 $\delta/3$。

第一个后续层取 $s_1=4N$，在所有初始层之后。取固定 $G$ 使 $e^{-G}<\eta/100$。按第 $i$ 层的类型安排下一层起点

$$
 s_{i+1}=\begin{cases}
 s_i+B_i+G & \text{纯素数层},\\
 3(s_i+B_i)+G & \text{混合层}.
 \end{cases}
$$

分成 $\lceil 2/\rho\rceil$ 个块。从第 $i_0$ 层开始的块，依次放置两批纯素数层，每批 $\lceil100 s_{i_0}/\varepsilon^2\rceil$ 层，最后放一个混合层。这个安排是确定的。因混合层总数 $R_*=\lceil2/\rho\rceil$ 已经固定，直接递推得到

$$
 4N+i-1\le s_i,\qquad s_i+B_i\le C'(N+(i+1)^2),              \tag{33}
$$

其中 $C'$ 可以依赖 $k,\delta,\varepsilon$，与 $K,N$ 无关。对上界只需把全部加法项之和乘 $3^{R_*}$。由此也知，在每层的每个试验段，$w_i\ge1/\log X$，且 $\log(1/\kappa_i)=o(\log P_i)$ 一致成立。$P_i$ 表示该层选定的区间左端点。

知道所有层的区间后，递推取 $D_i=D_{i-1}(2P_i)^{m_i-1}$。混合层取 $m_i=\lceil(\log P_i)^2\rceil$，纯素数层取

$$
 m_i=1+\left\lfloor
 \frac{(1+\varepsilon)\log P_{i+1}-\log D_{i-1}}{\log(2P_i)}
 \right\rfloor .
$$

每个纯素数层后必有下一层。逐层可得

$$
 D_{i-1}\le P_i^{1+\varepsilon},\qquad
 \frac{m_i\log P_i}{\log P_{i+1}}\ge1+\varepsilon-\eta
 \quad\text{在纯素数层}.                                       \tag{34}
$$

第一层用初始界。混合层后 $\log D_i\le2(\log P_i)^3$，而下一层若存在则 $\log P_{i+1}\ge e^G(\log P_i)^3$。纯素数层的上界直接由向下取整得到，下界用 $\log P_i/\log P_{i+1}\le e^{-G}$ 及 $\log P_i/\log(2P_i)=1-o(1)$。纯素数层还有 $100\le m_i\le C''(i+1)^{C''}$，上界由 $s_{i+1}+B_{i+1}-s_i=B_i+B_{i+1}+G$ 得出。于是由 (33)，

$$
 \sum_{i\ {\rm pure}}O\left(\frac{m_i^2\log P_i}{w_iP_i}\right)=o(1).
$$

这控制所有纯素数表出现重复的总概率。

### 6.4 尾估计在全部层上的可用性

条件于各区间和无重复的初始表，对后续表逐层分析。先对每个 $F_j^+$ 在全部纯素数层应用 (25)，在混合层应用 (28)。有符号 $F$ 只在各块的第二批纯素数层应用 (25)，启动方式见下节。若已有 $\|F\|_\infty\le\delta$ 则以后都不会增加，可以结束估计。

记 $p_i$ 为第 $i$ 层之前已完成的后续纯素数层数。在第 $i$ 层开始前，递推仍未失败时有

$$
 h\ge (KN/2)2^{p_i},\qquad c_*\ge(KN/3)2^{p_i}.
 \tag{35}
$$

对无符号多项式从 $h_0$ 开始。对有符号多项式每次启动均取 $h=\sigma\log P_i$，也满足第一式，因为 $\log P_i\ge e^{4N+i-1}$。由 $\beta>2/3$、$d_J>1/2$ 及 $S-a\le1$ 得第二式，纯素数层的 $m_i\ge100$ 使 (25) 足以维持第一式，混合层的 (28) 保持 $h$。

现在核对上述归纳每步都可调用。由 $p_i\ge i-1-R_*$ 及 (33)、(35)，有

$$
 \kappa_i c_*\ge \frac{\eta\delta KN\,2^{i-1-R_*}}{300(i+1)^2},
 \qquad R_i\le C'''(N+(i+1)^2),
$$

其中 $R_i$ 是 4.2 节的 $R$，$C'''$ 与 $K$ 无关。因此可以先取 $K$ 足够大，使 (24) 对每层成立。具体只用 $\sup_{i\ge1}(i+1)^4/2^i<\infty$。混合层所需 $h\kappa_i\ge\log(1/\kappa_i)$ 同样满足。随后才令 $N$ 趋于无穷。加总所有层和至多 $k+1$ 个多项式使用 (25) 时的额外失败概率，至多

$$
 (k+1)\sum_{i\ge1}
 \exp\left(-\frac{\eta\delta KN\,2^{i-1-R_*}}{300(i+1)^2}\right)
 =o(1).
$$

各层均可条件在全部区间及此前已抽取的表上，只对当前表用概率估计。无需对所有可能的旧表作并集。对满足 (29) 的混合层再用第 5 节，因总块数固定，额外失败概率之和仍为 $o(1)$。

### 6.5 每块使最大值下降

在一个块内，若 $\|F\|_\infty$ 始终大于 $\delta$ 且整块下降量小于 $\rho$，我们将推出矛盾。对当前更新 (19) 的任一多项式，取第 $i$ 层开始前的参数定义

$$
 r_i=\frac{h(S-a)}{\log P_i}.
$$

纯素数层上由 (25)、(34) 得

$$
 \begin{aligned}
 r_{i+1}
 &=(1-\eta)\frac{m_i\log P_i}{\log P_{i+1}}\,
   \frac{S'-a'}{S-a}\min(\beta r_i,d_J)\\
 &\ge(1+\varepsilon-10\eta)\min(\beta r_i,d_J)\\
 &\ge\min\big((1+\varepsilon^2/2) r_i,\,
                 (1+\varepsilon)s_J-3C_*\varepsilon^2\big).
 \end{aligned}                                                   \tag{36}
$$

用到 $S-a\ge2\delta/3$，$S-S'\le\rho$（无符号时为零），$a'-a=10\kappa_i$，以及 (12) 的参数。无符号时这一步不需要对有符号多项式下降量的假设。

块首无符号的 $r_{i_0}\ge (2\delta/3)e^{-2s_{i_0}}$，因为 $h\ge1$ 且 $B_{i_0}\le s_{i_0}$。第一批的层数足够使每个 $r_i$ 达到 (36) 右端的第二个阈值。确实 $\log(1+\varepsilon^2/2)\ge\varepsilon^2/4$，因此未达到时的总增长因子至少为 $\exp(25s_{i_0})$。达到后在本块余下的纯素数层仍然保持这个阈值。特别地，第二批各层开始前对所有 $j$ 均有 $h_j\ge(\log P_i)/2$。

在第二批首层开始前取有符号多项式的 $a=\delta/4$，$h=\sigma\log P_i$。由 (22) 积掉其余坐标知 $G(\delta/4)\le P_i^{-2\sigma}$，在 $\delta/4\le t\le1$ 已足够给出 (19)，其余水平显然。这也验证了 6.4 节的启动条件。此时 $r_i\ge2\sigma\delta/3$，故第二批的层数足够使 $J=[k]$ 的 $r_i$ 达到 (36) 的第二个阈值。这正是混合层开始前所需的 (29)。于是 (30) 迫使该层自身就下降至少 $\rho$，得到矛盾。

初始最大值至多一，$R_*\rho>1$。因此在所有上述估计成立时，最后一定达到 (4)。至少有一层找不到成功试验段的概率至多 $\delta$，初始表和纯素数表出现重复以及各层估计失败的总概率为 $o(1)$。取 $N$ 充分大，总失败概率小于 $3\delta$。全部这些检验只依赖公布的信息。由此构造了 1.2 节的有限分解，定理得证。

## 7. 结论的使用范围

对固定次数的相位，可以把单个指数函数换成它们的线性组合，只要系数绝对值和有统一上界。相位和系数可以随区间改变。在 (2) 中若组合依赖 $u$，则逐点应用上确界估计即可，积分时假定相应函数可测。

例如在有限循环群上令 $A(d)=\mathbb E_x g(x)h(x+d)$，其中 $|g|,|h|\le1$。由 Parseval 和 Cauchy，$A$ 的 Fourier 系数绝对值和至多一。给定 (1) 中的求和区间，取所有 $n$ 的一个公倍数 $L$。用 $A(\sum_j b_j(L/n)^j)$ 作权，$b_j$ 为任意整数，就有同样的一致消去，群的阶和 $L$ 均可任意大。三项及更长的平移乘积一般不能由这个两项的 Fourier 绝对和估计直接处理。本文也不要求、没有证明次数随区间无界增长时的结论。

## 附录　有限复核

以下 Python 3 程序只用标准库。第一组检验候选表的条件律与完全乘法符号，特意允许重复和共同因子。第二组枚举第 4 节用的互素原像编号。第三组在支撑 $1\le d\le12$ 上用高斯整数计算 (21) 的前四个偶次矩，省去两侧相同的归一化因子。最后一组以精确分数代入 (12)、(18)、(36) 的参数不等式。它们是对有限恒等式及部分参数取值的检查，不能验证渐近估计。


```python
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import prod


def lam(n):
    a, p = 1, 2
    while p*p <= n:
        while n % p == 0:
            n, a = n//p, -a
        p += 1
    return a if n == 1 else -a


# Exact joint law of a published table and the hidden location.
mass = {5: F(6, 16), 6: F(5, 16), 10: F(5, 16)}
m = 3
joint = defaultdict(F)
for i, q in product(range(m), mass):
    for x, y in product(mass, repeat=2):
        row = [x, y]
        row.insert(i, q)
        joint[tuple(row), i] += mass[q]*mass[x]*mass[y]/m
assert sum(joint.values()) == 1
for row in product(mass, repeat=m):
    for i in range(m):
        assert joint[row, i] == prod(mass[q] for q in row)/m
        d = prod(row)//row[i]
        assert lam(d) == lam(prod(row))*lam(row[i])
print("conditional law and signs:", len(joint))


# Conditional CRT at one coordinate of degree j.
qs = (2, 3, 5)
for j in (1, 2, 3):
    moduli = [q**j for q in qs]
    M = prod(moduli)
    roots = {tuple(a % r for r in moduli) for a in range(M)}
    assert roots == set(product(*(range(r) for r in moduli)))
    print("CRT:", j, len(roots))


# For the slice inequality use other frequencies in (1/4) Z.
# Gaussian integer pairs are stored as two small exact integers.
def moment(j, r, theta, signed):
    coeff = {0: (1, 0)}
    units = [(1, 0), (0, 1), (-1, 0), (0, -1)]
    for _ in range(r):
        new = defaultdict(lambda: (0, 0))
        for d in range(1, 13):
            t = sum(c*d**i for i, c in enumerate(theta, 1) if i != j)
            u, v = units[(t + 1-lam(d)) % 4] if signed else (1, 0)
            for n, (a, b) in coeff.items():
                x, y = new[n+d**j]
                new[n+d**j] = (x+a*u-b*v, y+a*v+b*u)
        coeff = new
    return sum(a*a+b*b for a, b in coeff.values())


tests = strict = 0
for j, r in product(range(1, 4), range(1, 5)):
    upper = moment(j, r, (), False)
    for theta in product(range(4), repeat=3):
        if theta[j-1]:
            continue
        value = moment(j, r, theta, True)
        assert value <= upper
        strict += value < upper
        tests += 1
print("slice moments:", tests, "strict:", strict)


# Sample rational parameters, with epsilon half its upper bound.
cases = 0
for k, delta in product(range(1, 13), [F(1, 11), F(1, 1000)]):
    s = k*(k+1)//2
    C0 = 2**(k+6)*(s+1)
    C1 = 10*k*C0
    C2 = 10*(s+C1)
    Cs = 10*k*C2
    sigma = delta/64
    e = sigma/(200000*k*Cs)
    beta, eta = (1+e*e)/(1+e), e*e/1000
    U = 20*Cs*e*e
    assert 100*k*U < e and 2*k*U < F(1, 25)
    assert e*e*s <= (1-beta)*(sigma-C1*e)
    assert C2*e*e >= e*e*s+(1-beta)*C1*e
    A = 1+e-10*eta
    assert A*beta >= 1+e*e/2
    for t in range(1, s+1):
        target = (1+e)*t-3*Cs*e*e
        assert A*(t-Cs*e*e) >= target >= F(1, 2)
        cases += 1
print("parameter checks:", cases)
```

运行输出为

```text
conditional law and signs: 81
CRT: 1 30
CRT: 2 900
CRT: 3 27000
slice moments: 192 strict: 136
parameter checks: 728
```
