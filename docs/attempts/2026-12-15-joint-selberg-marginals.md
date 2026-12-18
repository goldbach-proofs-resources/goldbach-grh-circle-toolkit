# 联合除数平方权的上限与达到上限的情形

**定量负结果，纸面推导，未经 Lean 形式化。** 对每个有序分拆 $(x,y)$，左端、右端为素数时各计一次。若这个计数的加权平均超过 1，就能保证出现素数对。把两端的除数系数联合选择后，这个平均能有多大？

在下文的支撑和误差条件下，即使准许联合系数取任意符号，平方后加权得到的平均也至多为 $1/2+o(1)$。允许支撑指数趋近边界时，两端分别选择的乘积权已可任意逼近该统一常数。这里要求总权至少为 $N$ 乘某个固定的负对数幂。主不等式另给出不要求这个下界的加法误差版本。

相关背景为 [D. H. J. Polymath 2014，第 3.14 定理和第 6 节](https://arxiv.org/pdf/1407.4897#page=16) 中扩大单纯形支撑、同时要求高处的边际积分为零的思路。下文直接证明所需的二维不等式。这里的两个线性式是 $x,N-x$，每个偶数单独处理。本文不主张首创上述筛法或变分框架。

## 1. 适用的权

取充分大偶数 $N$，整数 $x\in I=(N/3,2N/3)$，$y=N-x$。用 $P$ 表示素数指示。令
$$
 L=\log N,\qquad \ell=\log L,\qquad w=N^{1/(\ell\log\ell)},\qquad
 v=\prod_{p\le w}(1-1/p),\qquad T=v L .
$$
$R_w$ 表示没有素数 $p\le w$ 整除。写
$$
 S_w=\prod_{p\le w}\frac{1-|\{0,N\}\bmod p|/p}{(1-1/p)^2},
 \qquad H=\frac{N S_w}{3L^2},\qquad
 \beta_N=\frac{3L}{N}\int_I\frac{dt}{\log t}=1+O(1/L).
$$
$S_w\gg1$，且与标准奇异级数之比趋于 1。固定 $0<\epsilon<1/4$。下列求和中 $d,e$ 都是只含 $p>w$ 的平方自由数，允许为 1。实系数 $\lambda_{d,e}$ 可以依赖 $N$，绝对值至多 $L^B\tau(de)^B$，$B$ 固定。要求
$$
 de\le N^{1/2-\epsilon},\qquad
 d=1\ \text{或}\ e=1\quad\Longrightarrow\quad de\le N^{1/4-\epsilon}.
 \tag{1}
$$
因此两边都非平凡时，每个除数单独可以超过 $N^{1/4}$。不要求系数可分离。令
$$
 f(x,y)=\sum_{d\mid x,e\mid y}\lambda_{d,e},\quad
 W(x)=R_w(x)R_w(y) f(x,y)^2,\quad
 Q=\sum_I W,\quad J=\sum_I W(P(x)+P(y)),\quad G=\sum_I P(x)P(y).
$$
对任意固定 $A>0$，一致于满足 (1) 的上述系数，有
$$
 \boxed{\quad J\le\tfrac12\beta_N Q+O_{A,B,\epsilon}(NL^{-A}),\qquad
 Q\ge16\lambda_{1,1}^2 H-O_{A,B,\epsilon}(NL^{-A}).\quad} \tag{2}
$$
若 $Q\gg N/L^C$，$C$ 固定，归一化得到 $J/Q\le 1/2+o(1)$。当 $\lambda_{1,1}=1$ 时，素数对行权恒等于 1，故两侧合数的总权满足
$$
 \sum_I W(1-P(x))(1-P(y))=Q-J+G\ge (8-o(1))H+G .
$$
在该归一化下，无论 $G$ 取何值，$Q-J$ 都有正的主项下界。只要求这个合数总权非负，不可能逼出 $G>0$。该结论只适用于 (1) 和所列权重。若再筛掉某一段额外素因子，需重新论证。

## 2. 二维边际积分

设 $c>0$，实函数 $F\in L^2$ 支撑在 $s,t\ge0,\ s+t\le 2c$。记
$$
 h_0(s)=\int F(s,t)\,dt,\qquad k_0(t)=\int F(s,t)\,ds .
$$
要求 $h_0,k_0$ 在自变量大于 $c$ 时为零，允许零积分来自符号相消。则
$$
 \|h_0\|_2^2+\|k_0\|_2^2\le 2c\|F\|_2^2,\qquad
 \left|\iint F\right|^2\le c^2\|F\|_2^2 . \tag{3}
$$
第二式利用两个超出 $[0,c]^2$ 的三角形各有零积分，再对正方形用 Cauchy。

对第一式，取任意 $h,k\in L^2([0,c])$。在 $c<u\le 2c$ 上延拓为
$$
 h(u)=-k(2c-u),\qquad k(u)=-h(2c-u).
$$
积分 $\iint F(s,t)(h(s)+k(t))\,ds\,dt$ 在延拓前后不变。计算延拓后 $h(s)+k(t)$ 在整个三角形的平方积分。正方形贡献
$c\int_0^c(h^2+k^2)+2(\int_0^c h)(\int_0^c k)$。在 $t>c$ 的三角形，换元 $u=2c-t$ 得
$$
 \int_{0\le s\le u\le c}(h(s)-h(u))^2\,ds\,du
 =c\int_0^c h^2-\left(\int_0^c h\right)^2 .
$$
第三块给出 $k$ 的同类式。三块之和恰是
$$
 2c\int_0^c(h^2+k^2)-\left(\int_0^c h-\int_0^c k\right)^2 .
$$
令 $h=h_0,k=k_0$ 限制在 $[0,c]$，对前一段的配对积分用 Cauchy 就得到 (3)。$F$ 取正方形指示时两式同时取等。第一式允许高处有非零函数值。

## 3. 离散系数的精确变换

对每个 $p>w$ 取两组互相独立的 Bernoulli 变量 $X_p,Y_p$，各自成功概率为 $1/p$，不同 $p$ 也独立。将 $1_{d\mid x}$ 写成 $\prod_{p\mid d}X_p$，另一侧类似。下文 $f$ 也表示如此得到的多项式，$f(0,Y)$ 表示所有 $X_p$ 均为零。记
$$
 \psi_r(X)=\prod_{p\mid r}(1-pX_p),\qquad
 c_{rs}=\mu(r)\mu(s)\sum_{r\mid d,\ s\mid e}\frac{\lambda_{d,e}}{de}.
$$
因 $X_p=(1-\psi_p)/p$，有 $f=\sum c_{rs}\psi_r(X)\psi_s(Y)$。这组函数正交，$\mathbf E\psi_r^2=\varphi(r)$，且 $\psi_r(0)=1$。特别地
$$
 \sum_r c_{rs}=\mu(s)\sum_{s\mid e}\lambda_{1,e}/e ,
$$
因为 $\sum_{r\mid d}\mu(r)=1_{d=1}$。同样可求 $\sum_s c_{rs}$。这正是轴上约束变成边际消失的原因。

对全部平方自由的 $w$ 粗数 $r\le N^{1/2}$，按整数从小到大排列相接区间 $I_r$，从 0 开始，长度 $1/(T\varphi(r))$。在 $I_r\times I_s$ 上赋值
$$
 F=T\varphi(r)\varphi(s)c_{rs},
$$
在其余位置取零。于是精确地
$$
 \|F\|_2^2=\mathbf E f^2,\qquad
 \iint F=\lambda_{1,1}/T,\qquad
 \|h_0\|_2^2+\|k_0\|_2^2=
 \big(\mathbf E f(0,Y)^2+\mathbf E f(X,0)^2\big)/T. \tag{4}
$$
这里的阶梯函数允许随 $N$ 剧烈变化，无需任何光滑性或系数极限。

为确定阶梯函数的支撑，需要粗数的调和和估计
$$
 \frac1T\sum_{\substack{r\le N^u\\R_w(r)=1}}\frac{\mu(r)^2}{\varphi(r)}
 =u+o(1)\qquad(0\le u\le 1/2).
$$
下面给出细节。令 $P_w=\prod_{p\le w}p$。由 [Mertens 公式](https://terrytao.wordpress.com/2013/12/11/mertens-theorems/)，$T\asymp\ell\log\ell$。对固定 $\xi,C>0$，Rankin 乘子 $(a/N^\xi)^{1/\log w}$ 给出
$$
 \sum_{\substack{a\mid P_w\\a>N^\xi}}\frac{C^{\omega(a)}}a
 \le \exp(-\xi\ell\log\ell)\prod_{p\le w}(1+Ce/p)
 \le \exp(-\xi\ell\log\ell+O_C(\ell)).
$$
这里 $e$ 为自然对数的底。若被加项多乘 $\log a$，改用半个指数并利用 $\log a\ll (\log w)a^{1/(2\log w)}$ 即可，仍节省任意固定对数幂。

固定 $u>0$，令 $Z=N^u$。对 $\sum_{r\le Z}R_w(r)/r$ 展开容斥，得到
$$
 \sum_{\substack{a\mid P_w\\a\le Z}}\frac{\mu(a)}a
  \left(\log(Z/a)+\gamma+O(a/Z)\right)
 =v\left(\log Z+\gamma+\sum_{p\le w}\frac{\log p}{p-1}\right)+O(1).
$$
误差按 $a\le Z$ 直接相加，主项由上面的尾估计延至全部 $a\mid P_w$，含素数的附加项乘 $v$ 后为 $O(1)$。去掉带平方的粗数只损失 $O(L/w)$。粗数上 $r/\varphi(r)=1+O(L/w)$，故换用 $1/\varphi(r)$ 只损失 $O(L^2/w)$。除以 $T$ 得所需极限，$u=0$ 时由 $T\to\infty$ 得到。

取固定有限等距网格后利用单调性，再把网格间距趋于零，得整个区间上一致收敛。故 $I_r$ 的右端至多 $\log_N r+o(1)$，一致于所有 $r$。由 $rs\mid de$、(1) 的固定余量，以及两条边际求和公式，充分大时 $F$ 精确满足 (3) 的条件，取 $c=1/4$。这就证明独立模型中的 (2)。

## 4. 真实整数的转移

需要的两个式子为
$$
 \begin{aligned}
 Q&=H T^2\mathbf E f^2+O_A(NL^{-A}),\\
 J&=H T^2\frac{\beta_N}{T}
 \big(\mathbf E f(0,Y)^2+\mathbf E f(X,0)^2\big)+O_A(NL^{-A}).
 \end{aligned} \tag{5}
$$
这里及下文的常数也允许依赖 $\epsilon,B$。代入 (3)、(4) 即得 (2)。以下说明为什么可以对联合系数使用 (5)。

* 首先只把 $p\le w$ 的容斥截断到模数 $N^{\epsilon/2}$。在普通行上局部生存率为 $v^2 S_w$。当 $x$ 为素数时，在单位类上筛另一侧，局部生存率为 $vS_w$。若截断改变行值，则 $x,y$ 至少一侧上不同小素数因子的乘积超过 $N^{\epsilon/4}$。按 $a$ 的倍数至多有 $N/a$ 个计数，上一节的尾估计给出至多 $O_A(NL^{-A})$ 行。截断后的小素数容斥绝对值至多为 $\tau(x)\tau(y)$，又有 $|f|\le L^B(\tau(x)\tau(y))^{B+1}$。用 Cauchy、$\tau(n)^j\le\tau_{2^j}(n)$ 及 $\sum_{n\le N}\tau_k(n)\ll_k NL^{k-1}$，可将总误差保持在任意固定对数精度内。这里 $\tau_k$ 为有序 $k$ 因子分解数。恢复模型乘积时，小素数处禁类概率至多 $2/p$，同一尾估计适用。
* 展开普通行的平方，令 $d'=[d_1,d_2], e'=[e_1,e_2]$ 为最小公倍数。则 $d'e'\le N^{1-2\epsilon}$。合并到同一 $d',e'$ 时，每个素因子在原四个数中的分配至多有 16 种，故绝对系数 $\ll L^{2B} C^{\omega(d'e')}$，其中 $C$ 固定。将小模数也算入，总模数不超过 $N^{1-3\epsilon/2}$。每个总模数对应的禁类数和因子分配数仍由常数的不同素因子数次幂控制。中国剩余定理逐类计数的总取整误差为 $O(N^{1-3\epsilon/2}L^{O_B(1)})$。
* 对 $p>w$，真密度为 $1_{(d',e')\mid N}(d',e')/(d'e')$。把它换成独立密度 $1/(d'e')$ 的总绝对代价为 $O(L^{O_B(1)}/w)$，这里先不乘长度。独立模型中含共同素因子的一切项，按 $p$ 加总至多是 $\sum_{p>w}p^{-2}$ 乘对数幂。真模型中有贡献的共同素因子全部整除 $N$，按 $p$ 加总由 $\sum_{p\mid N, p>w}1/p\le O(L/w)$ 乘对数幂控制。其余欧拉因子乘积至多 $\prod_{p\le N}(1+C'/p)$。此估计覆盖同一个系数内部 $d,e$ 不互素的情况，不需要因式分离。
* 当 $x$ 为素数时，$d_1=d_2=1$，因为 $x>N/3$。余下 $[e_1,e_2]\le N^{1/2-2\epsilon}$，合并小模数后至多 $N^{1/2-3\epsilon/2}$。用 [Bombieri–Vinogradov 定理 17](https://terrytao.wordpress.com/2015/01/10/254a-notes-3-the-large-sieve-and-the-bombieri-vinogradov-theorem/) 作分部求和，区间主项为 $\int_I dt/\log t$。单位类最大误差 $E(q)$ 满足 $\sum E(q)\ll_A NL^{-A}$ 且 $E(q)\ll NL/q$，用 Cauchy 和 $\sum_{q\le N} C^{2\omega(q)}/q\ll L^{O_C(1)}$ 可吸收因子分配数。删去素数幂的总损失 $O(N^{1-3\epsilon/2}L^{O_B(1)})$。$e'$ 与 $N$ 不互素时该素数类不可能出现，其模型代价仍由 $\sum_{p\mid N,p>w}1/p$ 控制。其余 $1/\varphi(e')$ 换成 $1/e'$ 的相对代价为 $O(L/w)$，按展开绝对和计仍可忽略。$y$ 为素数时反射即可。

上述各步中，乘回 $N$ 后凡 $O(L^{O_B(1)}/w)$ 仍可取得 $O_A(NL^{-A})$，因为 $w$ 快于任意固定对数幂。由此得到 (5)。

## 5. 常数、稳定性与边界

设 $a<1/4$ 为任意固定正数。取 $D=N^a$，$\mathcal D$ 是不超过 $D$ 的平方自由 $w$ 粗数，$V=\sum_{r\in\mathcal D}1/\varphi(r)$。取乘积
$$
 f(X,Y)=\frac1{V^2}
 \left(\sum_{r\in\mathcal D}\frac{\psi_r(X)}{\varphi(r)}\right)
 \left(\sum_{s\in\mathcal D}\frac{\psi_s(Y)}{\varphi(s)}\right).
$$
单边展开为整除项时，$d$ 的系数绝对值至多 $d/\varphi(d)$，故符合上界，且 $\lambda_{1,1}=1$。取 $0<\epsilon<1/4-a$ 有 (1)。$\mathbf E f^2=1/V^2$，$\mathbf E f(X,0)^2=\mathbf E f(0,Y)^2=1/V$，$V/T\to a$。于是 $Q/H\to a^{-2}$，$J/Q\to 2a$，$(Q-J)/H\to a^{-2}-2a^{-1}$。先取 $N\to\infty$，再取 $a\uparrow 1/4$，说明统一的 16、1/2、8 都锐利。固定 $\epsilon$ 时还有改进余量。给定 $0<\eta<\epsilon/2$，取 $c=1/4-\epsilon/2+\eta$。由 (1) 及区间端点的一致估计，$s+t$ 方向和两个边际方向都仍有固定余量，故 (3) 继续适用。先令 $N\to\infty$ 再令 $\eta\downarrow0$。在 $\lambda_{1,1}=1$ 时，这给出
$$
 \frac JQ\le\frac12-\epsilon+o(1),\qquad
 \frac QH\ge (1/4-\epsilon/2)^{-2}-o(1).
$$
这里没有断言固定 $\epsilon$ 下的两个界都能达到。

还有精确的偏离量。令 $C=[0,1/4]^2$，则 (3) 的第二式实际给出
$$
 \frac QH = 16\lambda_{1,1}^2+
 \left\|T F-16\lambda_{1,1}1_C\right\|_2^2+o(1).
$$
这是因为 $\int_C TF=\lambda_{1,1}$。因此要使 $Q/H$ 在 $\lambda_{1,1}=1$ 时趋近 16，联合系数的阶梯函数必须在均方意义下接近正方形常值。单独扩大内部的 $de$ 支撑、允许任意正负交叉系数，无法越过这个统一上限。

本结论没有估计真实素数对数 $G$，也不限制对 $W$ 额外乘一个非平凡算术权后能否取得新信息。尤其不能将 (2) 解读为所有筛法的极限。
