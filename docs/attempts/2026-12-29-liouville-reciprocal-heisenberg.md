# 刘维尔函数与 Heisenberg 群上的倒数伸缩

固定 $0<c<C$，令 $I=(c,C]$。写 $\lambda(n)=(-1)^{\Omega(n)}$，$\mu$ 为莫比乌斯函数，$e(t)=\exp(2\pi i t)$。本文讨论的模型例子是

$$
 \frac1X\sum_{n/X\in I}\lambda(n)
 \psi(\{A/n\})\,
 e\left(\frac{B}{n^2}+\frac{2D}{n}\left\lfloor\frac A n\right\rfloor\right).
$$

对每个固定的光滑函数 $\psi$ 紧支撑于 $(0,1)$，这个量当 $X\to\infty$ 时趋于零，对全部实数 $A,B,D$ 一致。这里有局部截断。若直接去掉截断，靠近整数处的跳跃需要另外处理。

**范围与依赖。** 本文是数学研究笔记，未做 Lean 形式化。证明用到[倒数多项式笔记](https://github.com/goldbach-proofs-resources/goldbach-grh-circle-toolkit/pull/1023)的[固定版本](https://github.com/dhw1225/goldbach-grh-circle-toolkit/blob/d8295df4d4d78737d1b9f265343542ea269abe41/docs/attempts/2026-12-29-liouville-reciprocal-polynomials.md)，下文简称 P 笔记。尤其使用其中第 1 节的有限分解、第 2 节的经典算术估计及第 4–6 节的抽样与迭代。为便于查阅，P 笔记中的公式一律用数字，本文使用字母加数字。P 笔记也是研究稿。两篇均只给定性估计。

## 定理

令 $G$ 为三维实 Heisenberg 群。写 $\omega(u,v)=u_1v_2-u_2v_1$，取

$$
 G=\mathbb R^2\times\mathbb R,\qquad
 (u,z)(v,t)=(u+v,z+t+\omega(u,v)),\qquad
 \Gamma=\mathbb Z^2\times\mathbb Z .
$$

对 $r>0$ 置 $\partial_r(u,z)=(ru,r^2z)$。正整数伸缩作用于 $G/\Gamma$。对非整数 $r$ 先在群里伸缩指定代表元，再取陪集。令 $f:G/\Gamma\to\mathbb C$ 连续，$l$ 为 $\lambda$ 或 $\mu$。则

$$
 \lim_{X\to\infty}
 \sup_{g\in G}\frac1X\left|
     \sum_{n/X\in I}l(n)f(\partial_{1/n}(g)\Gamma)
 \right|=0 .                                                 \tag{H1}
$$

另记 $\mathcal S_Y$ 为所有素因子均不超过 $Y$ 的正整数集，$B_Y=\prod_{p\le Y}(1-1/p)$，乘积只取素数。则

$$
 \lim_{Y\to\infty}B_Y\int_0^\infty
 \sup_{g\in G}\left|\sum_{\substack{a\in\mathcal S_Y\\ au\in I}}
    \frac{l(a)}a f(\partial_{1/a}(g)\Gamma)\right|\frac{du}u=0. \tag{H2}
$$

群元可在每个 $u$ 上重新选择。两式也允许在和中加上 $n^{it}$ 或 $a^{it}$，对任意固定 $T$ 和 $|t|\le T$ 一致。紧区间的端点可任取开闭。开头的例子取 $g=((A,D),B+AD)$ 及

$$
 f((x,y),z)=\sum_{m\in\mathbb Z}
       \psi(x+m)e(z-xy-2my).
$$

右乘格元 $((r,s),t)$ 只使求和指标变为 $m+r$，因而函数确实下降到商空间。每处至多一项非零。

### 化为有限表格上的最大值

先对 $f$ 作一致光滑逼近，再沿中心圆作 Fejér 逼近。光滑逼近可在紧商空间的有限张坐标图上用单位分解和卷积得到。两式对一致误差的损失至多区间常数乘该误差，因 $B_Y\sum_{a\in\mathcal S_Y}1/a=1$。中心零频率项降到二维环面，作有限 Fourier 逼近后只需 P 笔记的一次版本。其余只需证明 $|f|\le1$ 且有固定非零中心整数频率 $k$ 的情形。使用 $\mu(n)=\lambda(n)\sum_{d^2\mid n}\mu(d)$，固定 $d$ 后对 $g$ 作 $\partial_{1/d^2}$ 换元，按 P 笔记第 1 节处理平方尾项，也只需研究 $l=\lambda$。

给定任意小的容差 $\delta>0$。按 P 笔记 (3) 使用有限素数集，独立抽取几何估值 $\Pr(V_p=v)=(1-1/p)p^{-v}$。要求在公布辅助信息后，除 $O(\delta)$ 的失败概率以外有

$$
 \prod_p p^{V_p}=b_0\prod_j q_{j,i_j},\quad
 P_j\le q_{j,i}<(1+w_j)P_j,\qquad \sum_j w_j\le\delta .
$$

给定信息后，$b_0$ 和各表已经确定，隐藏位置 $i_j$ 独立、各自在其表中均匀。写 $Q_j=\prod_i q_{j,i}$，$d=\prod_j (Q_j/q_{j,i_j})$。所需的进一步性质是

$$
 \sup_{x\in G/\Gamma}
 \left|\mathbb E_{\mathbf i}\lambda(d) f(\partial_d x)\right|
 \le\delta.                                                  \tag{H3}
$$

确实，固定表外因子 $b$ 后，真实分母为 $L/d$，其中 $L=bb_0\prod_j Q_j$，故将 $x$ 取为 $\partial_{1/L}(g)\Gamma$ 即可。用 $bb_0\prod_j P_j$ 替换区间指示与扭曲中的分母，误差按 P 笔记第 1.2 节的对数积分或余类 Riemann 和估计为 $O_{I,T}(\delta)$。上确界可取在可数稠密集上。由此 (H3) 对任意小容差成立便推出 (H1)、(H2)。

### 证明中需要的额外步骤

纯素数表把函数换成多份伸缩的平均。给定共同像后，各个原像仍独立。与环面情形相比，新的难点在于沿一条水平闭轨的高值可能集中，中心方向的偶次矩在这条轨道上不再适用。以下分为五部分。

- 第一部分给出闭轨重参数化、轨道均值及离散抽样的误差。
- 第二部分在闭轨间传递指数矩，对方向、分母和偏移都一致。
- 第三部分用交替型的整数配对控制轨道命中小盒的次数，并将大值处的原像归到共同有理点附近。
- 第四部分通过素数和双线性估计处理这些有理点。
- 第五部分安排参数与抽样，使最大值降到任意固定的正水平以下。

以下用 $X$ 表示商空间时，暂不使用 (H1) 中的求和尺度。

## 一　水平闭轨上的积分

### 1. 空间、伸缩与条件原像

写 $\omega(u,v)=u_1v_2-u_2v_1$。取
$$
 G=\mathbb R^2\times\mathbb R,\quad
 (u,z)(v,t)=(u+v,z+t+\omega(u,v)),\quad
 \Gamma=\mathbb Z^2\times\mathbb Z,\quad X=G/\Gamma .
$$
商空间有归一化不变体积，伸缩 $\partial_d(u,z)=(du,d^2z)$ 对正整数 $d$ 诱导 $X$ 上的满射，保体积，有 $d^4$ 个等权原像。下文不用导数符号表示这个伸缩以外的运算。固定 $C^1$ 函数 $f:X\to\mathbb C$，$|f|\le1$，且
$$
 f((0,t)x)=e(kt)f(x),\qquad 0\ne k\in\mathbb Z .
$$
紧性给出一致估计 $|f((v,t)x)-f(x)|\ll_f |v|+|t|$。角频率为 $e(t)=\exp(2\pi i t)$。

若 $q_i$ 两两互素，$Q=\prod q_i$，$x$ 在 $X$ 均匀，给定 $y=\partial_Q x$，则 $x_i=\partial_{Q/q_i}x$ 相互独立，各为 $y$ 在 $\partial_{q_i}$ 下的均匀原像。证明时取 $y=g\Gamma$，则 $x=\partial_{1/Q}(g\gamma)\Gamma$，$\gamma$ 按 $\Gamma/\partial_Q\Gamma$ 均匀取左陪集的代表元。子群 $\partial_d\Gamma$ 的指数 $d^4$，可先选择两个水平坐标模 $d$，再选择中心模 $d^2$。$\cap_i\partial_{q_i}\Gamma=\partial_Q\Gamma$，因此自然映射到各个陪集集合的乘积为单射，基数又相等。无需这些子群为正规子群。

记正整数 $d$ 的有限分布为 $\pi_d$，支撑于 $d\le D$。只有第 4 节的 (L7) 和 (L8) 后的应用要求 $d$ 同阶，这两处取 $D=\max d$，并另假设 $D/e\le d$。第 3 节大参数矩和第 5 节原像比较允许任意上界 $D$。考虑
$$
 F(x)=\sum_d \pi_d \sigma_d f(\partial_d x),\qquad |\sigma_d|\le1.
$$
其局部网格由左乘 $|u|\lesssim 1/D,\ |z|\lesssim 1/D^2$ 的小盒给出，每盒体积 $\asymp D^{-4}$，振幅变化由相应常数控制。对固定水平坐标，积分中心变量的偶次矩不超过
$$
 \int_0^1\left|\sum_d\pi_d e(d^2 t)\right|^{2r}dt.
$$
这由中心频率 $kd^2$ 的相等和条件给出。水平坐标通常没有这样的比较。例如令 $f((x_1,x_2),z)=\psi(x_1)e(k(z-x_1x_2))$ 在 $|x_1|<1/4$ 的局部条带，用光滑权 $\psi$ 截断，$\psi(0)=1$，再按商关系延拓。它在水平线 $x_1=z=0$ 上恒为一，无符号版本的 $F$ 也如此。该水平线的固定小振幅邻域体积至少 $\gg D^{-3}$。

### 2. 轨道记号、尺度与占据长度

取原始整数向量 $w$，$W=|w|$，及 $\omega(w,w')=1$ 的整数向量 $w'$。设 $h_0=(a/b)w'$，$a,b$ 互素，$b\ge1$。取 $v\perp w$，$R=D|v|$。任意实数 $z_0$，写
$$
 g(s)=(v,0)(bsw,0)(h_0,z_0)\Gamma,\qquad s\in\mathbb T .
$$
这是周期一的参数化，因为
$$
 g(s+j/b)=(0,2ja/b)g(s),\qquad j\in\mathbb Z.                 \tag{L1}
$$
这个等式由右乘 $(jw,0)$ 的商关系得出。原始周期可能更小。$g$ 在左平移坐标中的速度满足
$$
 g(s+t)=(btw,2bt\omega(v,w))g(s).                              \tag{L2}
$$
因此 $s\mapsto F(g(s))$ 的 Lipschitz 常数 $\ll_f DbW(1+R)$。

对任意正整数 $r$，$\partial_r g(s)$ 仍是同类参数化。更准确地，取 $b'=b/(r,b)$，将 $ra/b$ 约分为 $a'/b'$。新数据为
$$
 w,\ w',\ a',\ b',\ rv,\ r^2z_0,\qquad s'=(rb/b')s .
$$
$a'$ 也可模 $b'$ 改整数代表，因为沿 $w'$ 的整数变化不引入中心项。若在连续 $s$ 中取均值，$s'$ 仍为 Haar。若 $s$ 在 $p$ 个方程 $ps=y$ 的根上均匀且 $(r,p)=1$，则 $(rb/b',p)=1$，所以 $s'$ 仍为某个 $p$ 原像表的均匀参数。这里即使 $p$ 整除 $b$ 也成立。

令 $T(t)=|\{x\in X:|F(x)|\ge t\}|$。若 $W\le D/10$ 且 $b(1+R)\le D^2/100$，则对固定 $0<\kappa<1$ 有
$$
 |\{s:|F(g(s))|\ge t\}|
   \ll_{f,\kappa} \frac{D^3 T(t-\kappa)}{b W(1+R)} .             \tag{L3}
$$
证明如下。在每个命中点左乘半径 $c/D,c^2/D^2$ 的小盒，$c>0$ 足够小只依赖 $f,\kappa$。每盒都在右侧所用水平内。固定空间点若同时在两个盒内，则两个轨道点相差一次 $O(c/D),O(c^2/D^2)$ 的左乘。设 $b(s-s_0)=j+\tau$，其中 $j$ 是整数，$|\tau|\le1/2$。由水平分量，存在 $m\in\mathbb Z^2$ 使 $|\tau w-m|\ll c/D$。因此 $|\omega(m,w)|\ll cW/D<1$，故 $m$ 是 $w$ 的整数倍。得到 $|\tau|\ll c/(DW)$。由 (L1)、(L2) 与同一水平小向量的唯一性，中心需满足
$$
 \|2ja/b+2\tau\omega(v,w)\|\ll c^2/D^2 .
$$
由假设和 $c$ 的选取，$2ja/b$ 是整数，$j$ 模 $b$ 只有至多两个可能。又 $|\tau|\ll c/(DW(1+R))$。所以覆盖任一空间点的参数长度至多 $O(c/(DbW(1+R)))$。积分两次，除以单盒体积 $\asymp c^4D^{-4}$，即得 (L3)。

### 3. 三种大参数的高矩估计

记
$$
 U(\theta)=\sum_d\pi_d e(d^2\theta),\qquad
 M_{2r}=\int_0^1 |U(\theta)|^{2r}d\theta .
$$
任取 $r\ge1$，展开 $|F|^{2r}$ 后，对应的中心频率为 $k\Delta$，$\Delta=\sum_{i\le r}d_i^2-\sum_{i>r}d_i^2$。所有 $\Delta=0$ 项的概率和是 $M_{2r}$。

#### 3.1 分母大

若 $b>2|k|rD^2$，则
$$
 \int |F(g(s))|^{2r}ds\le M_{2r}.                              \tag{L4}
$$
由 (L1) 对 $j\bmod b$ 平均，所有非零 $\Delta$ 项消失。可以先固定若干层指定的互补因子 $r_0$ 上，按第 2 节重参数化，再对其余层应用 (L4)。此时有效分母为 $b/(b,r_0)$。

#### 3.2 方向长

若 $W$ 大，则对任意整数 $J\ge1$ 有
$$
 \int |F(g(s))|^{2r}ds
 \le M_{2r}+J^{-1/2}+O_f(rDJ/W).                              \tag{L5}
$$
分解 $w'=\alpha w+u$，$u\perp w$，$|u|=1/W$。考察 $s\mapsto s+j\alpha/b$。写 $H=g(s)$ 的所用群代表的水平部分为 $v+bsw+h_0$。由 (L2) 及
$$
 (j\alpha w,0)=(-ju,0)(jw',0)(0,j^2\omega(u,w')),
$$
把 $(jw',0)$ 移到代表元的右侧，中心另加 $2j\omega(w',H)$。因此存在与 $s$ 无关的常数 $A,B$ 使
$$
 g(s+j\alpha/b)=(-ju,\, Aj+Bj^2-2bjs)g(s).
$$
伸缩 $d$ 后，忽略水平小向量的代价 $\ll_f DJ/W$。在 $2r$ 次乘积中用望远镜，代价 $\ll_f rDJ/W$。其余对每个 $\Delta\ne0$，$1\le j\le J$ 上的指数和
$$
 \mathbb E_j e(k\Delta(Aj+Bj^2-2bjs))
$$
在 $s$ 中的 $L^2$ 范数恰为 $J^{-1/2}$，不要求原来的 $2r$ 个因子与 $s$ 独立。绝对值积分后求和即得 (L5)。

#### 3.3 残余水平偏移大

若 $R>0$，对任意 $J\ge1$ 有
$$
 \int |F(g(s))|^{2r}ds
 \le M_{2r}+O_f(J D^2/R+r/J).                                \tag{L6}
$$
在 (L2) 中平均 $0\le t\le1/(JDbW)$。每项经伸缩后的水平误差 $\ll_f1/J$。对非零 $\Delta$，中心频率 $2k\Delta b\omega(v,w)$ 绝对值至少 $2bRW/D$，积分该指数函数即得所述界。

例如 $A=\max(b,W,R)$ 足够大，$A\ge D^6$ 时，按最大者取 (L4)、(L5) 的 $J=\lfloor D^2\rfloor$ 或 (L6) 的 $J=D^2$。对 $1\le r\ll\log D$，均给出 $M_{2r}+O_f(D^{-1})$。更一般在 (L5) 中只需 $W\gg D^{1+c}$、在 (L6) 中只需 $R\gg D^{2+c}$ 就有某个幂次的余量。把高偶矩乘以 $h^{2r}/(2r)!$ 求和，取 $h=c_0\log D$、$c_0$ 充分小，可以直接控制 $\int\cosh(h|F(g(s))|)$。从 $r>C\log D$ 开始的尾用 $|F|\le1$ 和阶乘下界。

### 4. 轨道均值与二阶估计

假设有符号标量多项式已满足
$$
 \sup_{\theta,\phi}\left|\sum_d\pi_d\sigma_d e(d^2\theta+d\phi)\right|\le\epsilon_0.
$$
再假设 $\max d/\min d\le1+\epsilon_1$。则所有 $b,W,R,z_0$ 上一致有
$$
 \left|\int F(g(s))ds\right|
 \ll_{f,k}\epsilon_0+\sqrt{\epsilon_1}.                         \tag{L7}
$$
事实上，对每一项先按 $s\mapsto s+1/(db)$ 平移。伸缩后水平沿 $w$ 增加一个整数单位，由右乘格元的等价关系乘上 $e(2kda/b)$。故除非 $b\mid2kd$，否则积分为零。若保留，$da/b$ 的小数部分为 $c/(2|k|)$，$0\le c<2|k|$。把 $r=dbs$ 代入积分，由其周期一及右乘格元的等价关系，积分恰为
$$
 e(kd^2z_0)
 \int_0^1 f((dv,0)(rw,0)((c/(2|k|))w',0)\Gamma)\,dr .
$$
若 $R>\epsilon_1^{-1/2}$，把 $(dv,0)$ 与 $(rw,0)$ 换序，得到频率 $2kd\omega(v,w)$ 的实相位，其模 $\gg RW$。剩余因子的导数 $\ll_f W$，一次分部积分即得 $O_f(1/R)$。若 $R\le\epsilon_1^{-1/2}$，把 $dv$ 换成 $(\max d)v$，左乘误差 $\ll_f\sqrt{\epsilon_1}$，因此内积分仅依赖 $c$。每个 $\{da/b\}=c/(2|k|)$ 是空集或一个模 $b$ 的剩余类。其指示函数有绝对系数和至多一的线性 Fourier 展开，按 $c$ 求和即证。

还有一个无符号二阶估计。对任意 $H\ge1$，有
$$
 \int |F(g(s))-\textstyle\int F(g(u))du|^2 ds
 \le \sup_{0<|n|\le H}\Pr_d[d\mid n]
      +O_f\left((DbW(1+R)/H)^2\right).                          \tag{L8}
$$
确实，每个 $s\mapsto f(\partial_d g(s))$ 的频率为 $d$ 的倍数，因为将 $s$ 增加 $1/d$ 等于把伸缩后的 $w$ 参数增加 $b$，而 $2b\,da/b$ 为整数。对 $0<|n|\le H$ 的 Fourier 系数用 Cauchy，将可能贡献的 $d$ 的质量提出，再用 Parseval 求和。其余部分用 (L2) 的导数界。

特别地，若最后一张表是互异素数 $q_i\asymp P_0$、数目 $m$，各均匀，且旧因子和这一表素数都互素，则对来自不同真实位置的两个频率 $d,d'$，其最小公倍数至少为 $d P_0$，这里取 $P_0=\min_i q_i$。故 $H<DP_0/e$ 时 (L8) 的第一项至多 $1/m$。

### 5. 随机素数原像的平均误差

给定 $P$，按 P 笔记的 $\mathcal L_1$ 在 $[P,(1+w_0)P)$ 取一个素数，$1/\log P\le w_0\le1/2$。为免和方向混淆，这里以 $w_0$ 表示相对宽度。记
$$
 \mathcal B_p(J;Y)=\frac1p\sum_{0\le j<p}J((Y+j)/p).
$$
若 $J\colon \mathbb T\to\mathbb C$ 模至多一，Lipschitz 常数至多 $b A$，$A\ge1$，且其 Fourier 支撑在单个模 $b$ 剩余类内，则
$$
 \mathbb E_p\sup_Y
 \left|\mathcal B_p(J;Y)-\int J\right|
 \ll \frac{\log(2bAP)}{w_0 P}\sqrt A .                           \tag{L9}
$$
事实上 $J$ 的 Fourier 级数由一次导数的 Parseval 界及 Cauchy 绝对可和。只留下 $p\mid n$ 的非零频率，单个 $n$ 的此事件概率至多 $O(\log(2|n|)/(w_0P))$。$|n|\le b A$ 处只有 $O(A)$ 项，绝对系数和 $\ll\sqrt A$。对 $2^r bA<|n|\le 2^{r+1}bA$，数量 $O(2^r A)$，平方和 $\ll 2^{-2r}$。按段求和即得。

设 $J(s)$ 是第 3 节中 $2r$ 次矩中一个具体元组的乘积，先取 $z_0=0$。由 (L1)，$J$ 的所有频率都满足
$$
 n\equiv 2ka\Delta\pmod b.
$$
由 (L2) 可取 $A=1+C_f rDW(1+R)$。加入任意 $z_0$ 只是对这个元组乘 $e(k\Delta z_0)$。因所有元组系数绝对值和至多一，(L9) 在固定 $a,b,w,w',v$ 后给出
$$
 \mathbb E_p\sup_{Y,z_0}
 \left|\mathcal B_p(|F\circ g|^{2r};Y)-\int |F\circ g|^{2r}\right|
 \ll_f \frac{\log(2bAP)}{w_0P}\sqrt A .                         \tag{L10}
$$
这里不对主项展开后取绝对值。只有误差部分作三角不等式。即使 $z_0$ 依赖于 $p$，也可在误差内取上确界。

例如令 $D\le P^{1.01}$，$b,W,R\le P^{0.01}$，$r\le\log^2 P$。存在一个只依赖旧表的坏素数集合，其抽样概率 $O_f(P^{-0.1})$，在集合外对上述全部参数都有
$$
 \sup_{Y,z_0}
 \left|\mathcal B_p(|F\circ g|^{2r};Y)-\int |F\circ g|^{2r}\right|
 \le P^{-0.05}.                                                  \tag{L11}
$$
证明时每个 $w$ 固定一个 $w'$，其余选择只是把轨起点与中心移位。整数选择 $a\bmod b,b,w$ 共 $O(P^{0.04})$ 个。把 $v$ 沿垂直于 $w$ 的直线以 $P^{-0.06}/D$ 为步长离散，共 $O(P^{0.07})$ 种。相邻选择的变动是一直线上的左乘，误差 $O_f(rP^{-0.06})$，分别对根均值和连续均值都成立。逐网点用 (L10) 和 Markov，再对 $r$ 并集即得。将 (L11) 乘 $h^{2r}/(2r)!$ 加总，对 $h\le0.01\log P$、补上高阶尾，可以把根上的 $\cosh(h|F|)$ 均值与连续均值比较至 $O(P^{-0.03})$。

## 二　水平闭轨上指数矩的传递

### 1. 局部设定与结论

正整数随机因子 $d_0\le D_0$ 和其符号 $\sigma_0$ 已给定，$|\sigma_0|\le1$。前一张表是 $m$ 个不同的奇素数 $\ell_i\in[L,2L)$，$Q=\prod_i\ell_i$。假设 $d_0$ 与 $Q$ 互素。取 $P,L$ 充分大，设

$$
 \begin{gathered}
 m\ge10^{10},\quad m=(\log L)^{O(1)},\qquad
 1/m\le\log L/\log P\le1.02/m,\\
 D_0\le L^{1.01},\quad D=D_0(2L)^{m-1}\le P^{1.01}.
 \end{gathered}
$$

所有 $\ell_i$ 与 $2k$ 互素。写

$$
 F_I(x)=\frac1m\sum_{i\in I} u_i
   \mathbb E_{d_0}\sigma_0 f(\partial_{(Q/\ell_i)d_0}x),\qquad
 |u_i|\le1,\qquad F=F_{[m]}.
$$

在此 $\partial_d$ 是伸缩，$f$ 是第一部分第 1 节固定的 $C^1$ 垂直频率 $k\ne0$ 的函数。设

$$
 U_0(z)=\mathbb E_{d_0} e(d_0^2 z),\qquad h_0^+=0.01\log L .
$$

以下参数 $\alpha>0$ 是任意固定小数。要求

$$
 \sup_y\mathbb E_{z: \ell_i z=y}
   \exp\big(h_0^+\Re(\zeta U_0(z))\big)
 \le\exp(h_0^+\alpha)
 \quad(i\in[m],\ |\zeta|\le1).                                  \tag{T1}
$$

另给 $a\ge 10\alpha$，$h\ge h_{\min}>0$，要求对任意 $I\subseteq[m]$、任意 $|\zeta|\le1$ 和第一部分第 2 节的任意闭轨 $g$ 都有

$$
 \int_0^1 \exp\big(h\Re(\zeta F_I(g(s)))\big)\,ds
 \le\exp\big(ha|I|/m\big).                                      \tag{T2}
$$

**传递命题。** 取 $a\le1$，固定 $0<\omega_0\le a/100$，令

$$
 h_*=\min(h,10^{-12}\omega_0\log P),\qquad
 h'=h_*.
$$

按倒数权从 $[P,(1+w)P)$ 中抽取素数 $p$，其中 $1/\log P\le w\le1/2$。除概率 $O_f(P^{-0.08})$ 的情形外，对所有 $|\zeta|\le1$、闭轨 $g$ 及 $Y\in\mathbb T$ 同时有

$$
 \mathbb E_{s:ps=Y}\exp\big(h'\Re(\zeta F(g(s)))\big)
 \le\exp\big(h'(a+P^{-0.00001})\big).                            \tag{T3}
$$

若 (T2) 只给出 $I=[m]$，结论在 $a$ 换成 $a+2\alpha+\omega_0$ 后仍成立。这一版只需在启动时用一次。

#### 1.1 如何取得 (T1)

若对 $U_0$ 已有 P 笔记 (19)，水平至多 $\alpha/3$，强度至少 $(\log L)/2$，则连续指数矩的上界至多 $2e^{h_0^+\alpha/3}$。比较 $\ell$ 原像与连续均值时，把指数函数展开成 $\Re(\zeta U_0)$ 的幂，保留次数不超过 $\log^2 L$，余项小于任意固定负幂。每个幂中项的绝对系数和至多一。原像与连续平均的差只来自 $\ell\mid\Delta\ne0$ 的项，其中 $\Delta$ 是不超过 $\log^2 L$ 个 $\pm d_0^2$ 的和。按区间内倒数权抽取素数 $\ell$，这种事件的概率至多 $L^{-1+o(1)}$，因为 $|\Delta|\le L^3$。误差对 $y,\zeta$ 同时成立，绝对值上界的期望为 $L^{-1+o(1)}e^{h_0^+}$。Markov 不等式和对 $m$ 个标签的并集界保证 (T1)，例外概率 $O(L^{-0.4})$。其中区间相对宽度按 P 笔记至少为 $1/\log L$。

#### 1.2 子表的连续指数矩

若 $\varnothing\ne T\subseteq[m]$，写

$$
 Q_T=\prod_{i\in T}\ell_i,\quad r_T=Q/Q_T,\quad
 d_T=(Q_T/\ell_i)d_0,\quad D_T=D_0(2L)^{|T|-1},
 \qquad U_T(z)=\mathbb E_{i\in T,d_0}e(d_T^2 z).
$$

取 $i$ 均匀。记 $F^T$ 为用这些 $d_T$ 和符号 $u_i\sigma_0$ 作的归一化平均。因此
$F_T(x)=(|T|/m)F^T(\partial_{r_T}x)$。由 (T1)，对所有 $T$ 同时有

$$
 \int e^{H\Re(\zeta U_T(z))}\,dz\le e^{H\alpha},
 \qquad 0\le H\le |T|h_0^+,\quad |\zeta|\le1.                   \tag{T4}
$$

事实上，给定 $Q_T^2 z$ 后 $(Q_T/\ell_i)^2 z$ 是独立的 $\ell_i^2$ 次原像，后者是 $\ell_i$ 次原像分布的混合。用 (T1) 相乘，再对指数用 Hölder 缩小参数。整个推导同时给出所有子集，无需另作并集界。

### 2. 任意 $p$ 原像表的规格化

闭轨 $g$ 的 $p$ 个原像组成一个周期表

$$
 x_j=(j u/p,c_0 j/p)\,x,\qquad
 u\in\mathbb Z^2,\qquad c_0+2\omega(u,X)=A\in\mathbb Z,\qquad
 j\bmod p,
$$

$X$ 为 $x$ 的一个水平代表。由 (L2)，$u=bw,\ c_0=2b\omega(v,w),\ A=2a_g$，$a_g/b$ 为定义闭轨的分数。故若 $p\mid u$ 的两个分量，则 $p\nmid A$，表是均匀的中心 $p$ 原像。这个情形单独处理。

若 $u$ 模 $p$ 非零，在模 $p$ 的直线 $\mathbb F_p u$ 上取最短非零整数代表 $w$。则 $1\le W=|w|\ll\sqrt p$，并且 $w$ 原始。上界由把 $p$ 个点放进少于 $p$ 个边长 $O(\sqrt p)$ 的方格取同格差得到。若有公因数，除以该因数仍在同一直线上，矛盾。取 $t$ 使 $tu=w+pn$。把 $j$ 换为 $tj$，将 $jn$ 的水平整数平移放到右侧消去，得

$$
 x_j=\big(jw/p,(cj+c'j^2)/p\big)\,x,\qquad
 c=tA-2\omega(w,X),\quad c'=-\omega(w,n)\in\mathbb Z.             \tag{T5}
$$

若伸缩 $r$ 与 $p$ 互素，之后把 $j$ 换为 $r^{-1}j\bmod p$，表的同一表达式变成

$$
 x'_j=\big(jw/p,(rcj+c'j^2)/p\big)\,\partial_r x.                \tag{T6}
$$

核验时取 $rt'=1+pB$，水平余项为 $Bjw$，与 $jw/p$ 的交替积为零，余下的中心线性差为整数 $rB(c+2\omega(w,X))j$。二次差也是整数。这种换序只用于单个积分或已整体固定的分组，不改变 $j$ 的均匀律。

下面还用一个连续参数事实。若 $w$ 原始且 $\beta+2\omega(w,X')$ 是精确分母 $q$ 的有理数，令

$$
 \mathcal C_{w,\beta,x'}(J)=
  \int_0^1\mathbb E_{n\bmod q} J((s w,\beta s+n/q)x')\,ds .
$$

这是第一部分第 2 节某条闭轨的均匀平均。确实取 $v\perp w$ 且 $2\omega(v,w)=\beta$，则 $2\omega(w,X'-v)=\beta+2\omega(w,X')$。将 $X'-v$ 写成 $s_0w+(a_g/b)w'$，其中 $b\mid2q$，$w'$ 为行列式为一的搭档。取适当 $z_0$ 后，$x'=g(s_0/b)$。按 (L2)，$((s+j)w,\beta(s+j))x'$ 等于 $(s w,\beta s+j(\beta+2\omega(w,X')))x'$。这也说明原像参数在乘 $2q$ 后变为闭轨上的均匀参数模一，条件是 $p$ 不整除 $2q$。归一残差是 $D_T|\beta|/(2W)$。整体再伸缩 $r$ 时，方向仍为 $w$，漂移成为 $r\beta$，分母成为 $q/(q,r)$，连续平均仍在该新轨上均匀。

### 3. 小子表的误差估计

以下只考虑 $1\le|T|\le m/100$。此时 $D_T\le P^{0.012}$。置

$$
 \xi=10^{-4},\qquad l=\lfloor m/100\rfloor,\qquad
 l_1=\lfloor m/10^6\rfloor,\qquad H_1=10^{-9}\log P .
$$

对 $\exp(H\Re(\zeta F^T))$ 的各次幂均按 1.1 节展开。若一个元组中正负号分别由函数和其共轭给出，则其中心频率为 $k\Delta$，$\Delta=\sum\pm d_T^2$。当 $\Delta=0$ 时，忽略系数及振幅中的所有相位得到的总上界是

$$
 \int \exp(H\Re U_T(z))\,dz\le \exp(H\alpha)
 \qquad(H\le |T|h_0^+).
$$

若所有非零频率项的积分至多 $P^{-c}$，指数矩只多 $O(e^H P^{-c})$ 再加任意幂次小的截尾误差。这里和下文均取次数上限 $\log^2 P$，各固定负幂估计均对充分大 $P$ 而言。

#### 3.1 中心轨与二次漂移

在纯中心 $p$ 原像情形，取 $|T|=l$，伸缩 $r_T$ 后仍是中心 $p$ 原像。所有非零频率项都消失，因为 $0<|k\Delta|\le P^{0.03}<p$。取 $H=H_1$ 后用 (T4)，再对所有 $T$ 使用 Jensen 不等式，即得 (T3)，且可把水平取为 $2\alpha$。

在 (T5) 的 $c'\ne0\bmod p$ 情形，也取 $|T|=l$，使用 (T6)。一个非零频率项在 $j$ 上是

$$
 J(j/p)e\big(k\Delta(r_T c j+c'j^2)/p\big),\qquad
 J(s)=\prod_{\rm tuple} f^{\pm}(\partial_{d_T}((s w,0)\partial_{r_T}x)).
$$

此处 $f^-= \overline f$，$|J|\le1$ 且 $\operatorname{Lip}(J)\ll_f \log^2 P\,D_T W$。线性系数取最近整数，余下实相位吸收入 $J$，只增加 $O(1)$ 的 Lipschitz 常数。其在 $j\bmod p$ 上的归一 Fourier 系数绝对值和为

$$
 \ll_f \log p+\sqrt{1+\log^2 P\,D_T W}.
$$

证明时减去连接两个端点的仿射函数，其离散 Fourier 绝对和为 $O(\log p)$，余下函数周期连续，其 Fourier 绝对和按 (L9) 证明中的 Cauchy 和一次导数估计得到上述根号。离散化后按模 $p$ 合并系数不会增大绝对和。非零二次项的完整 Gauss 和归一绝对值为 $p^{-1/2}$，这由平方后按差分组立即得到。于是每个非零频率项都为 $O_f(P^{-0.2})$，仍可取 $H_1$ 和水平 $2\alpha$。

#### 3.2 线性漂移的判据

只余 $c'=0\bmod p$。先取 $|T|=l$。若每个 $1\le |h_2|\le P^{0.03}$ 的整数都满足

$$
 \|h_2 r_T c/p\|>P^{-0.4},
$$

则一次分部求和将每个非零频率项估为
$O_f((1+\log^2 P\,D_T W)P^{-0.6})=O_f(P^{-0.07})$，同样得 $H_1$ 和水平 $2\alpha$。否则写成

$$
 r_T c/p=A_T/q+\beta/p,\qquad (A_T,q)=1,\quad
 q\le P^{0.03},\quad |\beta|\le 2P^{0.6}.                      \tag{T7}
$$

此时 $\beta+2\omega(w,r_T X)$ 的精确分母为 $q$。按 $j\bmod q$ 分组，用 (T6) 中 $s=j/p$ 的 Riemann 和，把指数矩换成

$$
 \mathcal C_{w,\beta,\partial_{r_T}x}
    \big(\exp(H\Re(\zeta F^T))\big).                             \tag{T8}
$$

绝对误差至多
$O_f(e^H(1+H)(1+D_T W+D_T^2|\beta|)q/p)\ll_f e^H P^{-0.3}$，$0\le H\le H_1$。这里按实际项数加权，端点的余项也由同一界控制。这个换元对任意较小子组也适用，只要 (T7) 中的尺度条件成立。

#### 3.3 分母中的标签

写 $B=(q,Q_T)$，$J=\{i\in T: \ell_i\mid B\}$。把 (T8) 中的 $F^T$ 分为 $J$ 部分和 $T\setminus J$ 部分，仍各以 $|T|$ 作分母。对 $n\bmod q$ 平均时，可以先取均匀 $n_0\bmod q$，再独立加入

$$
 \sum_{i\in J} n_i q/\ell_i,\qquad n_i\bmod \ell_i .
$$

均匀律不变。对 $i\in J$ 的项，只有其自己的 $n_i$ 产生变化，在每个 $d_0$ 上乘

$$
 e\left(\frac{k(Q_T/\ell_i)^2 d_0^2 n_i}{\ell_i}\right).
$$

其他项完全不变。固定 $s,n_0$ 后对 $n_i$ 求指数矩。强度 $H/|T|\le h_0^+$ 时，展开并取绝对值，非零项要求 $\ell_i\mid\sum\pm d_0^2$，故上界是 $U_0$ 在 $\ell_i$ 原像 $y=0$ 的相同强度、方向 $1$ 的指数矩，至多 $e^{H\alpha/|T|}$。此处只用 $(kQ_T/\ell_i,\ell_i)=1$。联合得到因子

$$
 \exp(H\alpha |J|/|T|).                                        \tag{T9}
$$

即使 $q$ 含有 $\ell_i$ 的高次幂，以上阶 $\ell_i$ 的子群仍然有效。

#### 3.4 其余标签的大参数情形

继续假设 $|T|=l$，取 $H=H_1$。若

$$
 \max\left(W,\ D_T|\beta|/(2W),\ q/B\right)>P^\xi,              \tag{T10}
$$

则 (T8) 仍由 $\exp(2H_1\alpha)$ 控制。事实上，用 (T9) 后只余 $I=T\setminus J$。若 $I$ 空结论已得。否则取 $U$ 为 $I$ 中大小 $\min(|I|,l_1)$ 的均匀子集，由 Jensen 只需估计 $F^U$ 在相应轨道上的平均，强度

$$
 H_U=H_1 |I|/|T|\le |U| h_0^+.
$$

新轨道由原轨道伸缩 $r=Q_T/Q_U$ 得到，分母为 $q/(q,r)=q/B$，方向仍为 $w$，归一残差为 $D_Ur|\beta|/(2W)$。其中 $D_Ur/D_T\ge 2^{-m}=P^{-o(1)}$。所以 (T10) 保证新分母、方向长度、归一残差至少有一个大于 $P^{0.00009}$，而 $D_U\le P^{0.000002}$。

对指数矩逐个元组使用 (L4)、(L5)、(L6) 的证明。对一般正负号的非零 $\Delta$ 完全相同，(L4) 的分母条件可取大于 $2|k|(\log P)^2 D_U^2$。后两式中取辅助平均长度参数 $\lfloor P^{0.00003}\rfloor$。于是非零 $\Delta$ 的积分均为 $O_f(P^{-0.000014})$。零频率用 (T4)，从而得到

$$
 \exp(H_U\alpha)+O_f(e^{H_U}P^{-0.000014}).
$$

乘 (T9) 并用 $H_1\to\infty$ 即可。合并 3.1 至 3.4，若所有 $|T|=l$ 的表都已处理，按这些 $T$ 使用 Jensen 并将强度从 $H_1$ 降至 $h'$，即得 (T3)。

### 4. 出现小参数子组时的全表处理

因此可假设至少有一个 $|T|=l$ 的子组满足 (T7) 且 (T10) 失败。由该子组给出的分数直接约分，得到

$$
 c/p=A/b+\gamma/p,\qquad (A,b)=1,\qquad
 b_*:=b/(b,Q)\le P^\xi,\qquad
 W\le P^\xi,\qquad D|\gamma|/(2W)\le P^{2\xi}.                  \tag{T11}
$$

事实上 $b\mid r_Tq$，$Q=r_TQ_T$，故 $b_*\mid q/(q,Q_T)$，且 $\gamma=\beta/r_T$，$D/(D_Tr_T)\le2^m=P^{o(1)}$。这里不需要比较来自不同 $T$ 的分数。令 $B_*=(b,Q)$，将表分为

$$
 J_*=\{i: \ell_i\mid B_*\},\qquad I_*=[m]\setminus J_*,
 \qquad \rho_*=|J_*|/m .
$$

先考虑 $b\le P^{0.10}$。把 $j$ 乘以 $2b$，有理中心项消失，因此原表正是 2 节末尾的 $p$ 原像，闭轨分母参数至多 $2P^{0.10}$。可直接使用 (L11) 的证明对 $\Re(\zeta F)^r$ 估计，$r\le\log^2P$。按 (T11)，$W\le P^{0.0001}$，归一残差至多 $P^{0.0002}$。方向和分母分子的网点共 $O(P^{0.201})$ 个，垂直于方向的残差网点 $O(P^{0.061})$ 个。每个网点的 (L10) 误差上界期望为 $O_f(P^{-0.49})$。对误差阈值 $P^{-0.05}$ 作 Markov 和并集，坏素数概率 $O_f(P^{-0.1})$。有任意正负号的元组仍只支持一个模分母的频率类，系数中的 $\zeta$ 仅在误差上取绝对值。故指数矩与连续值间的误差至多 $P^{-0.03}$，用全表 (T2) 即得 (T3)。

从此可设 $b>P^{0.10}$。因 $b\le P^\xi(2L)^{\rho_*m}$，必有 $\rho_*>0.08$。

#### 4.1 $J_*$ 部分

$J_*$ 非空时，取 $T'$ 为其中大小 $\min(|J_*|,l)$ 的均匀子组。把式 (T11) 乘 $r_{T'}$。新有理部分的精确分母 $q'$ 满足

$$
 Q_{T'}\mid q',\qquad q'\mid Q_{T'}b_*,
$$

因为 $r_{T'}$ 与 $Q_{T'}$ 互素且含 $B_*/Q_{T'}$。由 $Q_{T'}\le P^{0.012}$ 和 $|r_{T'}\gamma|\le 2WP^{2\xi}$，满足 (T7) 的尺度条件。因此 (T8)、(T9) 可用，且每个标签都被 (T9) 处理。取指数矩强度 $\rho_* H_1$，它不超过 $|T'|h_0^+$。按子组取 Jensen 得

$$
 \mathbb E_{j\bmod p}\exp(H_1\Re(\zeta F_{J_*}(x_j)))
 \le \exp(2\alpha \rho_* H_1).                                \tag{T12}
$$

这里 $\rho_* H_1\ge10^{-9}\log L/1.02$ 趋于无穷，故 Riemann 误差可以吸收。空集时该式显然成立。

#### 4.2 $I_*$ 部分

令 $I_*$ 非空。对 $i\in I_*$，$B_*\mid Q/\ell_i$。写

$$
 \widetilde F(x')=\frac1m\sum_{i\in I_*}u_i
   \mathbb E_{d_0}\sigma_0 f(\partial_{Qd_0/(B_*\ell_i)}x'),
 \qquad F_{I_*}(x)=\widetilde F(\partial_{B_*}x).
$$

伸缩 $B_*$，按 (T6) 换序得到

$$
 \big(jw/p,(A/b_*+B_*\gamma/p)j\big)\,\partial_{B_*}x .
$$

再将 $j$ 乘以 $2b_*$，有理中心相位消失，余下为 2 节末尾所述闭轨的 $p$ 个原像。它的分母参数至多 $2b_*$，方向长度为 $W$，归一残差为
$(D/B_*)|B_*\gamma|/(2W)\le P^{2\xi}$。所以可用 (L11)。

明确起见，需要的 (L11) 版本是对 $\Re(\zeta\widetilde F)^r$，$r\le\log^2 P$，而且对所有 $\zeta$ 和所有可能的 $I_*$ 同时成立。证明中给定正负号的元组仍只有模轨道分母的单个频率类，$|\zeta|\le1$ 的系数只需在误差里取绝对值，所有元组系数绝对值和仍至多一。每个 $I_*$ 唯一决定 $B_*$，因此额外并集至多 $2^m=P^{o(1)}$ 种。$\widetilde F$ 的系数绝对值和至多一，上界 $D/B_*$ 足够。由 (L11) 展开指数函数，仅需排除抽样概率 $O_f(P^{-0.08})$ 的素数，所有这些参数下一致的指数矩误差至多 $P^{-0.03}$，可用到强度 $h_*$。

连续均值满足 (T2) 给出的 $e^{h_*a(1-\rho_*)}$ 上界。核对这一点，可以取原始点 $x$，漂移改取 $\gamma$，方向取 $w$。由 (T11) 和 $c+2\omega(w,X)\in\mathbb Z$，$\gamma+2\omega(w,X)$ 为有理数。其闭轨均匀平均在伸缩 $B_*$ 后恰为上面使用的闭轨均匀平均。于是由 $\widetilde F(\partial_{B_*}x)=F_{I_*}(x)$ 和 Hölder 降低强度即可。得到

$$
 \mathbb E_{j\bmod p}\exp(h_*\Re(\zeta F_{I_*}(x_j)))
 \le \exp(h_*a(1-\rho_*))+P^{-0.03}.                           \tag{T13}
$$

若启动时只有 (T2) 全表版本，仍可对 (T13) 取上界 $e^{h_*a}+P^{-0.03}$。事实上，沿中心对 $n\bmod B_*$ 取平均有

$$
 F_{I_*}(x)=\mathbb E_{n\bmod B_*}F((0,n/B_*)x),
$$

因为 $B_*$ 平方自由，且每个 $\ell_i$ 与 $k$ 及所有可能的 $d_0$ 互素。用 Jensen 和任意中心平移的全表估计即得。

#### 4.3 合并

由 Hölder 指数 $1/(1-\omega_0)$、$1/\omega_0$，(T13) 所需强度为 $h_* /(1-\omega_0)$，其中超过 $h_*$ 的部分只用 $|F_{I_*}|\le1$。(T12) 用强度 $h'/\omega_0\le H_1$。取对数得上界

$$
 h'\big((1-\rho_*)a+2\alpha\rho_*+\omega_0\big)+P^{-0.03}
 \le h'(a+P^{-0.00001}) .
$$

最后一步用了 $\rho_*>0.08$、$\alpha\le a/10$、$\omega_0\le a/100$ 及 $h\ge h_{\min}$ 固定正下界。启动版同理只多 $(2\alpha+\omega_0)h'$。由此证明 (T3)。

### 5. 迭代接口

新纯素数表的每个标签 $p_i$ 均取自 (T3) 的好集合且彼此不同。令 $M$ 为新表大小，$Q'=\prod_i p_i$，令 $F'_I$ 为在新表中只保留 $I$ 的平均，分母仍为 $M$。给定新轨道的 $Q's$ 后各 $(Q'/p_i)s$ 独立均匀取原像。第一部分第 2 节说明各自的轨道重参数化仍为相应的 $p_i$ 原像，故 (T3) 相乘得

$$
 \int \exp(Mh'\Re(\zeta F'_I(g(s))))\,ds
 \le \exp\big(|I|h'(a+P^{-0.00001})\big).
$$

各项的单位模系数可吸收进方向 $\zeta$。因此下一层恢复任意掩码版本 (T2)，而强度变为 $Mh'$。

## 三　小盒命中与短水平关系

### 1. 一个初等定量等分布判据

这里允许 $d$ 份 Heisenberg 群的直积 $G^d$，水平向量属于 $\mathbb R^{2d}$，中心属于 $\mathbb R^d$，商空间 $X^d$，行列式按份计算。写 $g=(u,z)$。令 $F$ 为有界 Lipschitz 函数，模至多一，各中心频率 $k_i$ 都是非零整数，即
$F((0,z)x)=e(\sum_i k_i z_i)F(x)$。用紧集上左乘小元的变差定义 Lipschitz 常数。记

$$
 \Omega(u,v)=\sum_{i=1}^d k_i\omega(u_i,v_i).
$$

这是非退化交替型。若 $H\ge2$，各 $|k_i|$ 及 Lipschitz 常数至多 $H$，且对长度不超过 $N$ 的整数区间 $J$ 有

$$
 \left|\sum_{n\in J}F((n\alpha,n^2 Z+nZ_1)\Gamma^d)\right|
 \ge N/H ,
$$

则存在非零整数向量 $l$ 使

$$
 |l|\le H^{C_d},\qquad \|l\cdot\alpha\|\le H^{C_d}/N .          \tag{G1}
$$

常数可随 $d$ 变化。若 $N$ 小于预先所需的 $H$ 的某个固定幂，不等式可直接取 $l$ 为坐标向量。若额外右乘任意固定 $x$，仍有相同结论。确实把 $x$ 取有界代表并移到左边，产生一个线性中心项，又把 $F$ 改成一个有界左平移，其 Lipschitz 常数最多乘固定常数。

**证明。** 把 $\alpha$ 各分量取模一的有界代表，在右边减少整数 $n m$ 所添的中心项是 $n^2$ 乘固定向量，可合并到 $Z$。平方后按差分组，得到 $\gg N/H^2$ 个整数 $h$，对应于 $J\cap(J-h)$ 的相邻两值乘积和模至少 $N/(3H^2)$。写 $h\alpha=m_h+v_h$，$m_h$ 整数，$v_h$ 每个分量在 $[-1/2,1/2)$。因

$$
 (n+h)\alpha=v_h+n\alpha+m_h,
$$

把右边最后一项放在最右边，中心的随 $n$ 变化部分给出频率
$2h\, k\cdot Z-2\Omega(v_h,\alpha)$，这里 $k=(k_i)$。具体地，左乘 $(v_h,0)$ 后再右乘 $(m_h,0)$ 产生中心交替项
$n\omega(v_h,\alpha)+n\omega(\alpha,m_h)+\omega(v_h,m_h)$，前两项相等。原乘积中剩余部分是

$$
 F((v_h,0)x)\overline{F(x)},
$$

它对中心平移不变，是水平环面上的 Lipschitz 函数，常数 $H^{O_d(1)}$。各坐标用 Fejér 核平滑到次数 $H^{O_d(1)}$，一致误差可取 $1/(10H^2)$，由核的一阶绝对矩 $O(\log M/M)$ 即得。几何级数估计给出对每个上述 $h$ 都有某 $|l|\le H^{O_d(1)}$ 使

$$
 \|2h\,k\cdot Z-2\Omega(v_h,\alpha)+l\cdot\alpha\|
      \le H^{O_d(1)}/N .
$$

取同一 $l$ 后，仍有 $\gg N/H^{O_d(1)}$ 个 $h$。对每个选整数 $n_h$，令 $t_h=2h\,k\cdot Z-2\Omega(v_h,\alpha)-n_h$。这些 $t_h$ 在一个长 $H^{O_d(1)}/N$ 的实区间中。将 $h$ 再分入长 $N/H^A$ 的区间，将 $v_h$ 各坐标分入长 $1/H^A$ 的区间，取 $A$ 足够大但只依赖 $d$，仍有一盒中有 $\gg N/H^{O_d(1)}$ 个点。

固定其中一点，从其他点减去它。每个差仍有形式 $(h,v,t)$，其中 $v=h\alpha-m$，$t=2h\,k\cdot Z-2\Omega(v,\alpha)-n$，$m,n$ 整数。任意两个差满足

$$
 h t'-h't-2\Omega(v,v')\in\mathbb Z,
$$

因为 $\Omega(v,v')=h\Omega(m',\alpha)-h'\Omega(m,\alpha)+\Omega(m,m')$。由小盒宽度，左端绝对值小于 $1$，故恰为零。此配对在实空间 $\mathbb R^{2d+2}$ 非退化，故所有这些差张成的各向同性空间维数至多 $d+1$，这是因为该空间包含于其辛正交补。

投影成 $(h/N,v)$，得到一个有界盒内至少 $M\gg N/H^{O_d(1)}$ 个不同点，包含零，秩 $r\le d+1<2d+1$，均属格

$$
 \Lambda=\{(h/N,h\alpha-m): h\in\mathbb Z,\ m\in\mathbb Z^{2d}\}
$$

中。其余体积为 $1/N$。这些点中有某个满 $r$ 维单形的 $r$ 体积至多 $O_d(1/M)$。确实，可先把凸包的顶点剖分成单形，再将其他点逐个插入，细分包含新点的所有面和相邻单形，得到以所有给定点为顶点的剖分。每个点至少属于一个满维单形，而这些单形的总 $r$ 体积有界。取小单形的 $r$ 条边，再从 $\Lambda$ 的标准有界基中补入 $2d-r$ 个向量，得 $2d$ 个线性独立向量的外积，其范数 $\ll_d1/M$。取对应法向量并乘 $N$，得到非零对偶格向量，范数至多 $H^{O_d(1)}$。双格的元素形如 $(N(j-l\cdot\alpha),l)$，$j,l$ 整数。$N$ 充分大时 $l\ne0$，即 (G1)。

**两个推论。**

- 在任意固定有界实区间上，若把求和换成 $\int F((t\alpha,t^2 Z+tZ_1)x)\,dt$，模至少 $1/H$，则存在 $0<|l|\le H^{O_d(1)}$ 使 $|l\cdot\alpha|\le H^{O_d(1)}$。取任意细的 Riemann 和，水平步长 $\alpha/N$，应用 (G1) 并让 $N$ 足够大即可。
- 若序列 $F(\partial_n R)$ 以 $b$ 为周期且完整周期平均模至少 $1/H$，则存在 $0<|l|\le H^{O_d(1)}$ 使 $l\cdot\alpha\in\mathbb Z$，其中 $\alpha$ 为 $R$ 的水平部分。令求和长度为 $b$ 的任意大倍数。

### 2. 总空间小盒及分层

下文只用一份 $G$。记

$$
 B(r)=\{(u,z): |u|_\infty\le r,\ |z|\le r^2\},
 \qquad V_r(x)=B(r)x .
$$

这些左乘小盒的体积为 $\asymp r^4$，且 $B(r)B(s)\subseteq B(r+s)$，由行列式界 $|\omega(u,v)|\le2rs$。因此可取两两间距至少为 $r$ 的极大分离网，半径 $r$ 的盒覆盖空间，稍小固定比例的盒不交，固定倍放大后的重叠数有绝对上界。也可将群上的这个右不变距离下降到商空间。每对充分接近的点有唯一的小左乘差，这由紧基本域上格的共轭具有统一的正离散半径得到。

取 $P$ 大、固定充分小的 $\varepsilon>0$，$r=P^{-1-\varepsilon}$，$\Delta=P^{-\varepsilon}$。对 $x,y\in X$ 设

$$
 n_x=\#\{P\le n<2P: \ \partial_n x\in V_{C\Delta}(y)\}.
$$

可附加 $n$ 的所有素因子至少 $P^{0.30}$ 的条件，只在第 3 节精细估计时需要。常数 $C$ 固定。所有 $P^{O(\varepsilon)}$ 的指数常数仅依赖固定几何数据和此处的 $C$，可以依次固定，最后把 $\varepsilon$ 取得充分小。除基准界外，下面给出四种可能的限制。它们均在 $V_{c r}(x)$ 内保持，允许增大 $O(\varepsilon)$ 的常数。

1. 无限制时的基准界为 $n_x\ll P^{1-4\varepsilon}$。
2. 一条水平关系时，写
   $x=(v,0)(s w,0)(h_0,Z_0)\Gamma$，
   $w$ 原始，$v\perp w$，$h_0=(a/b)w'$，$\omega(w,w')=1$。有
   $|w|+|w'|+b\le P^{O(\varepsilon)}$，$|v|\le P^{-1+O(\varepsilon)}$。若无需其他限制，命中数 $\ll P^{1-3\varepsilon}$。
3. 在第 2 类中还可有 $\|Z_0-c/q\|\le P^{-2+O(\varepsilon)}$、$q\le P^{O(\varepsilon)}$。仅余 $s$ 自由时，命中数 $\ll P^{1-\varepsilon}$。
4. 两个水平坐标都受限时，写
   $x=(\nu,0)(H,Z')\Gamma$，
   其中 $H$ 为有理向量，分母 $\le P^{O(\varepsilon)}$，且 $|\nu|\le P^{-1+O(\varepsilon)}$。若仅余 $Z'$ 自由，命中数 $\ll P^{1-2\varepsilon}$。
5. 在第 4 类中还可有
   $\|Z'-c'/q'\|\le P^{-2+O(\varepsilon)}$、$q'\le P^{O(\varepsilon)}$，命中数用平凡上界 $P+1$。

该表述是指每一点都可归为至少一个类别，所列的命中数上界只在被归入该类时使用。邻盒保持的是相应参数限制，邻盒不必满足同一命中数上界。各类按以下次序划分。

#### 2.1 首个水平关系

若第 1 类界不成立，用一个模至多一、支撑在 $V_{2C\Delta}(y)$、在 $V_{C\Delta}(y)$ 上为一的非负函数计数。用通常 Lipschitz 小盒权，常数 $\ll_C\Delta^{-2}$，积分 $\ll_C\Delta^4$。例如在唯一的左乘小坐标内用逐坐标截断函数即可。先沿中心做 Fejér 展开，误差 $o(\Delta^4)$，再对零频率的水平函数作 Fejér 展开，误差同样小，次数皆取 $P^{O(\varepsilon)}$。若 $n_x$ 大于充分大常数倍 $P\Delta^4$，则有非平凡一项的平均 $\gg P^{-O(\varepsilon)}$。对非零中心频率用 (G1)，对水平非零频率用几何级数，皆得

$$
 0<|l|\le P^{O(\varepsilon)},\qquad
 \|l\cdot X_x\|\le P^{-1+O(\varepsilon)} .
$$

其中 $X_x$ 是 $x$ 的水平向量。写 $l\cdot X_x=g\omega(w,X_x)$，$g$ 为 $l$ 两坐标的最大公因数。取 $w'$ 使行列式为一，且 $|w'|\ll1+|w|$，这由调整 $w'$ 的 $w$ 分量可得。取 $a/b$ 为最近的 $\omega(w,X_x)$ 的分母整除 $g$ 的近似值，再取 $v\perp w$ 使 $\omega(w,v)=\omega(w,X_x)-a/b$。即得第 2 类的参数化。可把 $a$ 模 $b$、$s$ 模 $b$，$Z_0$ 模一，均不改变商上的点。

#### 2.2 沿一条水平关系继续计数

按 $n\bmod b$ 分组。该类中有 $h_c=(c a/b)w'$，$c$ 为类号，且

$$
 \partial_n x=(nv,0)(n s w,0)(h_c,n^2 Z_0)\Gamma.
$$

令 $\theta=ns/b\bmod1$，$\phi=n^2 Z_0\bmod1$。将第 2.1 节的小盒上界函数代入

$$
 (Pt v,0)(b\theta w,0)(h_c,\phi)\Gamma,
 \qquad 1\le t\le2 ,
$$

所得函数在 $(\theta,\phi)$ 两变量中周期一，各 Lipschitz 常数为 $P^{O(\varepsilon)}$，对 $t$ 亦然。这一点用左乘坐标直接求差，$P|v|$、$b$、$|w|$ 都在同一范围。固定 $t$ 的双变量积分 $\ll_C\Delta^3$。事实上，水平至少有一坐标沿 $\theta$ 走非零整数倍的整周，命中比例 $\ll_C\Delta$。固定水平后，$\phi$ 占据长度 $\ll_C\Delta^2$。

若 $n_x$ 超过充分大常数倍 $P\Delta^3$，把 $[1,2]$ 分成 $P^{O(\varepsilon)}$ 个足够短的区间，逐区间固定 $t$，再对两个环变量作 Fejér 展开，均使误差 $o(\Delta^3)$。在某个类号及区间，必有非零频率 $(j,k')$，$|j|+|k'|\le P^{O(\varepsilon)}$，对相位

$$
 j n s/b + k' n^2 Z_0,\qquad n=c+b l',
$$

相应区间和模至少 $P^{1-O(\varepsilon)}$。若 $k'\ne0$，二次 Weyl 估计给 $Z_0$ 的第 3 类逼近。具体地，对 $k'b^2 Z_0$ 作分母上限 $P^{2-A\varepsilon}$ 的 Dirichlet 逼近，取 $A$ 大于既有指数常数的充分大固定倍数，由 P 笔记 (6) 即得分母 $P^{O(\varepsilon)}$ 和误差 $P^{-2+O(\varepsilon)}$。若 $k'=0$，几何级数给 $s$ 的分母 $P^{O(\varepsilon)}$、误差 $P^{-1+O(\varepsilon)}$ 的逼近。

此外，只要 $n_x$ 超过充分大常数倍 $P\Delta$，在任一 $w$ 非零分量的水平坐标上单独数点，几何级数与 Fejér 展开就给该水平坐标同一精度的有理逼近，故也给 $s$ 的逼近。于是没有 $s$ 逼近时可归入第 2 或第 3 类。若有 $s$ 的逼近，两个水平坐标均为小分母近似，进入下节。

#### 2.3 两个水平关系及邻盒稳定性

此时写 $x=(\nu,0)(H,Z')\Gamma$，重新取中心参数 $Z'$，不沿用 $Z_0$。按 $n$ 模 $H$ 的分母分组后，$\partial_n x=(n\nu,0)(H_c,n^2 Z')\Gamma$，这里 $H_c=c H$ 可直接保留，沿 $H$ 方向的整数平移不引入中心项。照前节只对 $\phi$ 做 Fejér 展开，固定其他坐标后的积分 $\ll_C\Delta^2$。若 $n_x\gg P\Delta^2$ 且常数足够大，则给出第 5 类的 $Z'$ 有理逼近，否则为第 4 类。

对于邻盒稳定性，左乘 $(u,t)\in B(c r)$。在第 2、3 类中分解 $u=\lambda w+\beta$，$\beta\perp w$。新参数为

$$
 v+\beta,\quad s+\lambda,\quad Z_0+t+2\lambda\omega(w,v)+\lambda\omega(w,\beta).
$$

所以 $Z_0$ 变化至多 $P^{-2+O(\varepsilon)}$。第 4、5 类中变化为 $\nu\mapsto\nu+u$、$Z'\mapsto Z'+t+\omega(u,\nu)$，亦满足所需估计。

### 3. 近乎全命中的精细逼近

从本节起，计算 $n_x$ 时只取所有素因子均至少 $P^{0.30}$ 的 $n$。若 $0<U<\varepsilon/1000$ 固定且 $n_x\ge P^{1-U}$，则第 5 类中可取

$$
 H\in b^{-1}\mathbb Z^2,\quad b\le P^{4U},\quad
 Z'=c/q+\gamma,\quad q\le P^{10U},\quad
 |\nu|_\infty\le P^{-1-\varepsilon+2U},\quad
 |\gamma|\le P^{-2-2\varepsilon+5U}.                           \tag{G2}
$$

**证明。** 对水平两个坐标分别使用 P 笔记 (17) 中 $j=1$ 的证明，得各分母至多 $P^{2U}$，各误差至多 $P^{-1-\varepsilon+2U}$。与第 5 类原来的水平有理逼近相同，因为不同小分母有理点的间距至少 $P^{-O(\varepsilon)}$。可在实代表上使 $H$ 保持不变，故仍有 $Z'=c/q+\gamma$，$(c,q)=1$，$q\le P^{O(\varepsilon)}$，$|\gamma|\le P^{-2+O(\varepsilon)}$。

所有命中者的 $nH$ 模一相同，因为均距 $y$ 的水平向量 $O_C(P^{-\varepsilon+2U})$ 且分母整除 $b$。取此共同水平向量的有界代表 $H_c$，写 $y=(v_y,0)(H_c,z_y)\Gamma$，$|v_y|\ll_C P^{-\varepsilon+2U}$。由格关系，

$$
 \partial_n x=(n\nu,0)(H_c,n^2Z'-n\omega(H_c,H))\Gamma .
$$

命中时左乘差的水平分量是 $n\nu-v_y$，长度 $O_C(\Delta)$。中心差可取
$n^2Z'-n\omega(H_c,H)-z_y-\omega(n\nu,v_y)$，模一距零 $O_C(\Delta^2)$。由 $\omega(n\nu,v_y)=\omega(n\nu,v_y-n\nu)$，得到

$$
 \|n^2Z'-n\omega(H_c,H)-z_y\|
      \le P^{-2\varepsilon+3U}.
$$

令 $M=P^2|\gamma|$。若 $M>0$，按 $n\bmod q b^2$ 分组，每组只需对 $n^2\gamma$ 的实变化计数。其导数绝对值 $\asymp M/P$。允许区间至多 $O(1+M)$ 个，总长至多 $O(P\min(1,P^{-2\varepsilon+3U}(1+1/M)))$。求和得

$$
 P^{-U}\ll \min(1,P^{-2\varepsilon+3U}(1+1/M))
       +qb^2(1+M)/P .
$$

最后一项为 $o(P^{-U})$。故 $M\le P^{-2\varepsilon+5U}$，$M=0$ 时亦成立。于是固定 $n\bmod b^2$ 后，分数 $n^2 c/q$ 模一落在长 $P^{-2\varepsilon+6U}$ 以内的区间。由 P 笔记第 2 节的单位平方根计数，命中的模 $q$ 余类数至多 $O(q^{o(1)}(1+qP^{-2\varepsilon+6U}))$。因此

$$
 P^{-U}\ll b^2 P^{o(1)}(q^{-1}+P^{-2\varepsilon+6U}),
$$

给出 $q\le P^{10U}$，证毕。

这类点的格数为 $O(P^{100U})$。具体地，取第 5 类的水平代表在固定有界域内，$b\le P^{4U}$ 给出 $O(P^{12U})$ 种，中心分数至多 $O(P^{20U})$ 种。每个有理点只需左乘 $V_{rP^{4U}}$ 内的小元，由体积和分离网可知共 $O(P^{16U})$ 个格。此处有界水平代表可以一开始就在第 5 类选取，在第 2.3 节重新定义 $Z'$ 时相应调整，故不增加第 3 节的分母界。

### 4. 高值格子的原像平均

设 $D\le P^{1+\varepsilon}$，$F(x)=\mathbb E_d\sigma_d f(\partial_d x)$，$S=\|F\|_\infty\ge\delta>0$，$a\in[\delta/4,\delta/3]$。要求在水平 $t\ge\delta/5$ 上，对任意固定水平坐标的中心切片和对第一部分中任意水平闭轨都有

$$
 \Pr(|F|\ge t)\le P^{-2\sigma}                                  \tag{G3}
$$

其中 $\sigma>0$ 只依赖已固定的小水平，独立于 $\varepsilon$。中心切片由单次数无符号的偶矩比较得到，见 P 笔记 (21)。水平闭轨由第二部分的传递 (T2) 得到，取 $\Re(\zeta F)$ 四个方向之一至少为 $|F|/2$，传递中的起始水平可事先取为 $\delta/100$，最终水平至多 $\delta/50$。

取 $0<\kappa<\delta/100$，$\log(1/\kappa)=o(\log P)$，以及 $t>a+\kappa$。选择与 $\{|F|\ge t\}$ 相交的全部大盒 $V_r(x)$，取其个数 $N$，置 $\gamma_0=NP^{-4(1+\varepsilon)}$。每个盒内取一个命中点。通过左乘半径 $c_f\kappa r$ 的小盒，$F$ 的变化至多 $\kappa$，因为伸缩 $d$ 会把左乘改成半径 $d c_f\kappa r$ 的小盒。这些小盒的重叠次数有绝对上界，故

$$
 \gamma_0\ll_f\kappa^{-4} |\{|F|\ge t-\kappa\}| .                \tag{G4}
$$

在第 2 节的第 2、3、4 类中，受限制的齐次维数分别为 $j=1,3,2$。这些类中的选中盒数分别至多

$$
 P^{4(1+\varepsilon)-j-\sigma+C_0\varepsilon}.                 \tag{G5}
$$

为证此式，将每个小盒都按第 2.3 节的稳定性归入相应参数限制，直接估计其并体积。第 2 类用水平管状区域后对中心积分，给出 $P^{-1+O(\varepsilon)}P^{-2\sigma}$。第 4 类有 $P^{-2+O(\varepsilon)}$ 的水平区域，同样沿中心切片。第 3 类按有限的 $w,w',a/b,c/q$ 求和，可能数 $P^{O(\varepsilon)}$。每组按 $(v,s,Z_0)$ 积分，其中 $v$ 是垂直于 $w$ 的一个实坐标，长度 $P^{-1+O(\varepsilon)}$，$Z_0$ 长度 $P^{-2+O(\varepsilon)}$。Jacobian 绝对值为 $|w|$，$s$ 在一个周期 $b$ 中积分。按 (G3) 的水平闭轨估计，即得 $P^{-3+O(\varepsilon)}P^{-2\sigma}$。实际取商时原像有重叠只会使这个上界更宽松。各式除以小盒体积并吸收 $\kappa^{-4}$ 即得 (G5)。同理第 5 类不需要切片，选中盒数至多 $P^{4(1+\varepsilon)-4+C_0\varepsilon}$。可统一扩大固定 $C_0$，使 (G5) 及第 5 类的格数估计在把 $C_0$ 换成 $C_0-4$ 后仍成立。这样稍后乘以命中数时还可吸收至多 $P^{4\varepsilon}$ 的因子。

现取

$$
 \beta=(1+\varepsilon^2)/(1+\varepsilon),\quad
 C_1=10(4+C_0),\quad u=C_1\varepsilon^2,\quad
 d_*=4-100C_1\varepsilon^2 .
$$

取 $\varepsilon$ 充分小使 $u<\varepsilon/1000$，且
$4\varepsilon^2\le (1-\beta)(\sigma-C_0\varepsilon)$。对各类合计，

$$
 P^{-5}\sum_{\rm selected} n_x
       \ll \gamma_0^\beta+P^{-d_*}.                            \tag{G6}
$$

第 1 类直接得到 $O(\gamma_0)$。第 2 至 4 类用 (G5) 得
$\min(\gamma_0 P^{j\varepsilon},P^{-j-\sigma+C_0\varepsilon})$，按 $\beta,1-\beta$ 插值。第 5 类若 $n_x<P^{1-u}$，用
$P^{-u}\min(\gamma_0 P^{4\varepsilon},P^{-4+C_0\varepsilon})$，仍按同样比例插值。其余点由 (G2) 和其后格数估计得 $O(P^{-d_*})$。

当 $p\in[P,2P)$ 为素数，每个大盒内至多有一个 $\partial_p$ 的原像。若有两个，二者相差半径 $2r$ 的小左乘，其伸缩后半径 $\le4\Delta$，远小于统一的离散半径，因而该群元必为单位元。若这个盒有 $y$ 的原像，则 $\partial_p x$ 落在 $V_{2\Delta}(y)$ 内。结合 (G6)，单个素数的概率 $\ll\log P/(wP)$ 和每点 $p^4$ 个原像，得到

$$
 \sup_y \mathbb E_p
    \Pr_{z: \partial_p z=y}(|F(z)|\ge t)
 \ll \frac{\log P}{w}
       \left((\kappa^{-4}|\{|F|\ge t-\kappa\}|)^\beta
                 +P^{-d_*}\right).                            \tag{G7}
$$

这就是 P 笔记 (13)、(23) 合用时总齐次维数 $4$ 的版本。由第一部分第 1 节的中国剩余原像分解，P 笔记第 4.2 节对绝对值尾概率的归纳可以逐行沿用。

### 5. 末层归并到同一有理点

假定 (G7) 的迭代已将 $|F|\ge S-\delta_1$ 的格数压到 $P^{C_2\varepsilon^2}$ 以下，$C_2$ 固定。取 $U=10(C_2+1)\varepsilon^2<\varepsilon/1000$。照 P 笔记第 5 节对格子命中的 Hoeffding 估计，对终表 $m=\lceil\log^2P\rceil$ 个独立候选，除概率 $\exp(-c\log^2P)$ 的事件，对所有 $y$ 同时成立以下估计。至多任意预先指定的小比例 $\tau$ 能命中不具备 (G2) 的高值格子。确实，先对 $y$ 取半径 $\Delta$ 的网，合并进 $n_x$ 定义中加大的固定常数 $C$。每个网点上不具备 (G2) 的格子总共影响至多 $P^{1-U+C_2\varepsilon^2}$ 个候选，单个候选的质量 $O(\log^2 P/P)$。可对至多 $P^{O(1)}$ 个网点并集。

若 $\partial_n x_n=y$ 且 $x_n$ 在具备 (G2) 的格子中，则可写

$$
 x_n=(v_n,t_n)R_n,\qquad R_n=(H_n,C_n)\Gamma,\qquad
 b_n H_n,\ b_n C_n\ \text{均为整数},\quad b_n\le P^{14U},
$$

其中 $|v_n|\le P^{-1-\varepsilon+3U}$、$|t_n|\le P^{-2-2\varepsilon+6U}$，由盒子的左乘半径 $r$ 和 (G2) 直接得到。于是

$$
 y=(n v_n,n^2 t_n)\partial_n R_n .
$$

所有这些 $\partial_n R_n$ 在 $X$ 中必须相等。它们的水平有理向量分母至多 $P^{14U}$，水平方向距离 $O(P^{-\varepsilon+3U})$ 迫使相同。统一取有界水平代表后，中心分母至多 $P^{14U}$，因为只引入该有理向量和整数向量的行列式。此时中心的差也远小于 $P^{-28U}$，故相同。记公共有理点为 $R=(H,C_0')\Gamma$，取 $b\le P^{14U}$ 为共同分母。由小左乘差的唯一性，有 $n v_n=u,\ n^2 t_n=z$ 均与 $n$ 无关，且 $|u|\le P^{-\varepsilon+4U}$、$|z|\le P^{-2\varepsilon+7U}$。

$\partial_j R$ 作为 $j$ 的函数以 $b$ 为周期，因为 $bH$ 为整数向量，沿该向量的平移与 $jH$ 交替积为零。对 $R_n$ 同理周期 $b_n$。每个候选 $n$ 都与 $bb_n$ 互素，取其模 $\operatorname{lcm}(b,b_n)$ 的逆，便得到

$$
 x_n=(u/n,z/n^2)\partial_{\bar n} R,\qquad \bar n=n^{-1}\pmod b .
                                                                    \tag{G8}
$$

因此仅剩算术估计

$$
 \mathbb E_{n\sim\mathcal L}\lambda(n)
 f\big((A P/n,B(P/n)^2)\partial_{\bar n}R'\big)=o(1)           \tag{G9}
$$

在 $|A|,|B|\le P^{7U}$、有理点 $R'$ 的公共分母至多 $P^{14U}$ 上一致成立。对 $F$ 的各项取 $A=du/P,\ B=d^2z/P^2,\ R'=\partial_d R$，$d\le P^{1+\varepsilon}$，即满足所需条件。对 $u,z$ 取步长 $P^{-4}$ 的网，取所有有界小分母代表，控制 (G8) 的经验平均。网内插值只用左乘时中心附加的行列式项，导数至多固定幂 $O_f(P^{3\varepsilon+10U})$，故网的总规模仍为 $P^{O(1)}$。Hoeffding 与有限并集后，以 P 笔记 (30) 相同的最大值下降步骤收尾。

## 四　素数与两个素数的乘积

### 1. 目标

固定 $C^1$ 垂直频率 $k\ne0$ 的函数 $f:X\to\mathbb C$，$|f|\le1$，其余记号取自第一部分。设 $P\to\infty$，$L=\log P$，$1/L\le w\le1/2$。令 $\mathcal L$ 为 $[P,(1+w)P)$ 上的两类候选的等概率混合。各类分别按 $1/n$ 取样，第一类为素数，第二类为 $n=qr$，$q,r$ 均素且 $P^{0.30}\le q<P^{0.35}$。设 $b\le P^{0.02}$，$R=(X_0,Z)\Gamma$，$bX_0,bZ$ 为整数，$|A|,|B|\le P^{0.02}$，其中 $A$ 为水平向量，$B$ 为实数。证明一致估计

$$
 \mathbb E_{n\sim\mathcal L}\lambda(n)
    f((A P/n,B(P/n)^2)\partial_{\bar n} R)=o(1),
 \qquad \bar n=n^{-1}\pmod b .                                 \tag{A1}
$$

这是第三部分 (G9) 所需的范围。共同分母 $b$ 不必最小。由 $\partial_u R$ 对整数 $u$ 的周期性，取任意逆代表均可。可先使 $X_0,Z$ 代表有界而保留 $b$ 为公共分母。因为对水平分量作整数平移，中心只会改 $X_0$ 与整数向量的行列式。

为允许后面使用多达 $L^{O(1)}$ 项的逼近，先将第一类和第二类的非归一化权重分别改为

$$
 \frac{\log n}{L n},\qquad \frac{\log r}{qr\log(P/q)} .
$$

仍各自归一化。于每个候选处，新旧权重比为 $1+O(1/L)$，故两种混合律的全变差为 $O(1/L)$。只在原始有界被积函数上支付一次误差。记新混合律为 $\mathcal L^\star$。

### 2. 一般算术判据

设 $b\le P^{0.05}$，$U_b=(\mathbb Z/b)^\times$，$G:U_b\times[1/4,2]\to\mathbb C$，$|G|\le1$，在第二变量上的 Lipschitz 常数至多 $P^{0.05}$。记

$$
 \begin{aligned}
 \mathcal A_1(G)&=\sup_{J\subset[1/2,1]}
   \left|\mathbb E_{u\in U_b}\int_J G(u,t)\,dt\right|,\\
 \mathcal A_2(G)&=\mathbb E_{a\in U_b}\int_{1/2}^2
   \sup_{J\subset[1/2,1]}
   \left|\mathbb E_{u\in U_b}\int_J
      G(u,t)\overline{G(au,st)}\,dt\right|\,ds .
 \end{aligned}
$$

$J$ 都是区间。对任意固定 $K\ge1$，下列两种前提各自都给出

$$
 \left|\mathbb E_{n\sim\mathcal L^\star}
     \lambda(n)G(\bar n,P/n)\right|\ll L^{-K}.                 \tag{A2}
$$

- $b$ 及 Lipschitz 常数都至多 $L^C$，其中 $C$ 固定，隐常数可依赖 $C,K$。
- $\mathcal A_1(G)+\mathcal A_2(G)\le L^{-10(K+100)}$。

**第一种情形。** 对每个单位类，素数按 $\log n/n$ 求和，[Siegel–Walfisz 估计](https://kskedlaya.org/ant/chap-errorbounds2.html)和分部求和将未归一化素数主项写成 $\varphi(b)^{-1}\int_1^{1+w}G(u,1/s)\,ds/s$，统一误差可取 $O_{C,D}(L^{-D})$，$D$ 任意固定。总和中的常数 $1/L$ 在归一化后消失。对第二类固定 $q$，只对 $r$ 作同一步骤，$qr$ 的类号仍走遍单位类。条件于 $q$ 的主项相同，且尺度 $P/q$ 上的 $\log$ 与 $L$ 同阶，误差一致。分母对常数函数作同样估计，取 $D$ 足以支付单位类数和 $1/w$，两类归一化后相消，得 (A2)。

**第二种情形。** 定义 $H(n)=G(\bar n,P/n)$，非单位类上置零。按 P 笔记第 2 节 (11) 的步骤，对第一类改用 $\Lambda$，以 $P^{1/4}$ 为两个截断尺度作 Vaughan 分解。对任意 $J'\subset[P,2P)$，Type I 部分固定 $n\le P^{1/2}$，令 $M=P/n$。若 $(n,b)=1$，则对 $mn\in J'$ 的任一子区间，按 $m\bmod b$ 分组，换积分变量 $t=P/(mn)$ 得

$$
 \left|\sum_m H(mn)\right|
 \ll M\mathcal A_1(G)+b(1+P^{0.05}).
$$

每类用总变差付 $O(1+P^{0.05})$ 的求和误差。积分中的权 $t^{-2}$ 用一次分部积分消去，且 $m$ 的单位类经乘 $n$ 和求逆后仍遍历所有单位类。额外 $\log m$ 权用分部求和。由外系数 $\ll 1+\log n$，全部 Type I 至多

$$
 O\big(L^3(P\mathcal A_1(G)+P^{0.60})\big).
$$

Type II 及第二类的和均在 $m\asymp M,n\asymp N$ 的二倍盒内，$M,N\gg P^{1/4}$，$MN\asymp P$。第二类可将 $\log r/\log(P/q)$ 分在两个变量上，两个系数均取 $\log r/L$、$L/\log(P/q)$ 的相应因子，保留外面的 $1/(qr)$ 作分部求和。两种情形均有各系数平方和 $\ll M L^3,N L^3$，见 P 笔记第 2.2 节。对 $m$ 用 Cauchy，内积核

$$
 K(n,n')=\sum_{m\asymp M,\ mn,mn'\in J'} H(mn)\overline{H(mn')}
$$

在 $(nn',b)=1$ 时取 $a=n\bar n'\bmod b$、$s=n/n'$。以 $\Psi(a,s)$ 记 $\mathcal A_2(G)$ 定义中绝对值的区间上确界。与前述 Type I 同样处理 $m$，得

$$
 |K(n,n')|\ll M\Psi(a,s)+b(1+P^{0.05}).
$$

$\Psi(a,s)$ 对 $s$ 的 Lipschitz 常数 $\le P^{0.05}$。固定 $n$，对 $n'$ 按模 $b$ 再分组，$s=n/n'$ 换元的 Jacobian $\ll N$，单位类仍由 $a$ 遍历。由此每行绝对值和

$$
 \ll MN\mathcal A_2(G)+(M+N)b(1+P^{0.05})
 \ll MN\big(\mathcal A_2(G)+P^{-0.14}\big).
$$

核的绝对值对称，故每盒的双线性和模长至多
$O(MN L^3\sqrt{\mathcal A_2(G)+P^{-0.14}})$。合计 $O(L^2)$ 盒，去素数高次幂，再分部求和并使用两类的归一化分母 $\asymp w/L$。第一类中的 $1/L$ 仍在，第二类已计入系数。由所取的对数余量即得 (A2)。

#### 2.1 有理二次相位的推论

若 $\psi$ 模至多一、Lipschitz 常数 $L^{O(1)}$，相位 $c_1 u+c_2 u^2$ 为有理数系数，二者公共分母 $\le P^{0.05}$，则

$$
 G(u,t)=\psi(t)e(c_1 u+c_2 u^2)
$$

满足 (A2)，$K$ 可任意固定。确实可把模数改为最小公分母 $B$。若 $B$ 至多 $L^{C_K}$ 用第一种情形。否则由 P 笔记 (7) 及 $B/\varphi(B)=B^{o(1)}$，$\mathcal A_1(G)\ll B^{-\nu+o(1)}$。设某个 $c_j$ 的简约分母 $B_j\ge\sqrt B$。在 $\mathcal A_2$ 中相位差的公分母至少 $B_j/(B_j,a^j-1)$，而

$$
 \mathbb E_{a\in U_B}(B_j,a^j-1)
 =\sum_{d\mid B_j}\varphi(d)
 \frac{\#\{v\in U_d:v^j=1\}}{\varphi(d)}
 \le B_j^{o(1)}.
$$

故 $\mathcal A_2(G)\ll B^{-\nu/2+o(1)}$，取 $C_K$ 充分大即可。若附加 $u$ 的模 $g$ 单位类指示且 $g\le L^{O(1)}$，可作线性 Fourier 展开，绝对系数和一，只需新公分母仍在允许范围。若本来指定的 $b$ 不是相位分母的倍数，可在两者最小公倍数上取逆后再下推，所需的是候选均与这些因子互素。

### 3. 处理大的实参数

现在

$$
 G(u,t)=f((At,Bt^2)\partial_u R).
$$

它的 $t$ Lipschitz 常数 $\ll_f |A|+|B|$，因为 $tA$ 和 $t'A$ 的交替积为零。下文所有 $L^{O(1)}$ 中的指数均为固定数，可以逐次选定。为避免循环取参，先固定 (A2) 所需精度 $K=2$，令 $E=10(K+100)+10$。若 $\mathcal A_1+\mathcal A_2\ll L^{-E}$ 即已足够。

#### 3.1 没有短水平关系

用第三部分 (G1) 的实积分推论。若单个 $u$ 在某区间上的积分模大于 $L^{-E-5}$，则有 $0<|l|\le L^C$ 使 $|l\cdot A|\le L^C$。对于 $\mathcal A_2$ 中两个因子的乘积，取函数 $f\otimes\overline f$，两个垂直频率是 $k,-k$，实水平步长为 $(A,sA)$，初始右乘点任意。若有该量级的大积分，则有

$$
 0<|l|+|l'|\le L^C,\qquad
 |l\cdot A+s l'\cdot A|\le L^C.
$$

取同一足够大的 $C$ 覆盖两种推论。若任一 $0<|l|\le L^C$ 都有 $|l\cdot A|> L^{6C+E+10}$，则第一种不可能，第二种只能有 $l'\ne0$，对 $s$ 的允许长度至多 $2 L^{-5C-E-10}$。对所有 $l,l'$ 并集仍为 $O(L^{-E-5})$。因此 $\mathcal A_1+\mathcal A_2\ll L^{-E}$，得到 (A2)。

#### 3.2 近一条有理方向

其余情形，将 $A$ 写成

$$
 A=T w+v,\qquad w\text{ 为原始整数向量},\qquad
 |v|+|w|\le L^{C_1}.
$$

由上一节的短关系取其核的原始向量 $w$，并以正交投影取 $v$。置
$\beta=B-T\omega(v,w)$。令 $\alpha_u\in[-1/2,1/2)$ 表示 $2k\omega(w,uX_0)\bmod1$。则

$$
 G(u,t)=e(k\beta t^2+\alpha_u T t)\psi_u(t,Tt),\qquad
 \psi_u(t,y)=e(-\alpha_u y)
   f((vt,0)(yw,0)\partial_u R).
$$

$\psi_u$ 在 $y$ 上周期一，因把 $y$ 加一正是中心改变 $2\omega(w,uX_0)$。两个实变量的 Lipschitz 常数均至多 $L^{C_2}$，与 $u$ 的代表无关。特别是改变 $y$ 时左乘的中心变化受 $2|v||w|$ 控制。用 Fejér 核在 $y$ 上逼近至次数 $M=\lceil L^{C_3}\rceil$，取 $C_3$ 足够大使一致误差 $O(L^{-3})$。得到 $O(M)$ 个模至多一的函数

$$
 G_j(u,t)=\psi_{u,j}(t)e\big(k\beta t^2+(j+\alpha_u) Tt\big),
 \qquad |j|< M ,
$$

其中 $\operatorname{Lip}(\psi_{u,j})\le L^{C_2}$。以下对每项要求 (A2) 的精度 $K_1=C_3+5$，置 $E_1=10(K_1+100)+10$。再固定 $D\ge100(E_1+C_2+C_3+1)$。先假定 $|T|>L^{10D}$。

若 $j+\alpha_u$ 并非对所有单位 $u$ 恒为零，则

$$
 \Pr_{u\in U_b}(|j+\alpha_u|\le L^{-D})
    \ll L^{-D+o(1)} .
$$

$j\ne0$ 时显然。$j=0$ 时令 $q>1$ 为 $2k\omega(w,X_0)$ 的简约分母，$\alpha_u$ 均匀遍历模 $q$ 的单位分数。若 $q<L^D$ 无此情形，否则比例 $\ll(1+qL^{-D})/\varphi(q)$，利用 $q/\varphi(q)\ll \log\log(3q)\ll\log L$。固定非例外 $u$ 与任意 $a$，再除长 $O(L^{-D})$ 的 $s$ 集合，有

$$
 |j+\alpha_u-s(j+\alpha_{au})|\ge L^{-2D}.
$$

这是因为 $s\in[1/2,2]$，若左边能小于 $L^{-2D}$，则 $|j+\alpha_{au}|\gg L^{-D}$。因此单项积分及两项乘积的积分都有至少 $L^{8D}$ 的一次相位系数。二次相位系数任意，由 P 笔记 (8) 证明中使用的二次多项式实积分估计和分部积分，所有子区间上的积分均为 $O(L^{C_2-4D})$。例外部分用模至多一。三角不等式允许先在每个 $u$ 的积分上取区间上确界。故 $\mathcal A_1(G_j)+\mathcal A_2(G_j)\ll L^{-E_1}$，得到所需 (A2)。

#### 3.3 恒零的一次频率

唯一剩余项要求 $j=0$ 且 $2k\omega(w,X_0)\in\mathbb Z$。若 $|\beta|>L^{10D}$，单项用二次相位，乘积用 $k\beta(1-s^2)$，除 $|s-1|\le L^{-D}$ 外均有同样充分的振荡，仍由 $\mathcal A_1,\mathcal A_2$ 得证。

设 $|\beta|\le L^{10D}$。取 $\omega(w,w')=1$，$|w'|\ll 1+|w|$，写

$$
 X_0=s_0 w+h_0,\qquad h_0=(a_0/g)w',\qquad
 Z_0=Z-\omega(s_0 w,h_0).
$$

其中 $a_0/g=\omega(w,X_0)$ 约分，故 $g\mid 2|k|$ 且 $g\mid b$。于是

$$
 \partial_u R=(us_0w,0)(u h_0,u^2 Z_0)\Gamma .
$$

在 $\psi_{u,0}$ 的 $y$ 积分上移位 $us_0$，由周期一得

$$
 G_0(u,t)=e(k u^2 Z_0)\, e(k\beta t^2)
           \int_0^1 f((vt,0)(yw,0)(u h_0,0)\Gamma)\,dy.
$$

最后积分只依赖 $u\bmod g$ 和 $t$，后者的 Lipschitz 常数为 $L^{O(1)}$。因 $s_0=\omega(X_0,w')$ 的分母整除 $b$，$Z_0$ 的分母整除 $bg$。按有限个模 $g$ 类应用 2.1 节即可。

### 4. 小实水平步长及有理变量

现在 $|T|\le L^{10D}$，从而 $|A|\le L^{C_4}$，其中 $C_4$ 固定。这里回到完整函数 $G$，不再使用 3.2 节的 Fourier 展开。若 $|B|>L^{10(C_4+E+1)}$，把 $e(kBt^2)$ 提出，余下振幅的 Lipschitz 常数为 $O_f(|A|)$。乘积同样处理，只需舍去 $|s-1|<L^{-E-2}$ 的区间。与 3.3 节相同的积分估计即给 $\mathcal A_1+\mathcal A_2\ll L^{-E}$。从此设 $|A|+|B|\le L^{C_5}$。

#### 4.1 完整单位平均的短关系

给定 $t,a,s$，考察

$$
 G(u,t),\qquad G(u,t)\overline{G(au,st)}.
$$

它们各自在模 $b$ 的全部整数上有周期延拓，不要求 $u$ 为单位。作为单群或双群上函数，其水平与中心 Lipschitz 常数至多 $L^{O(1)}$，因为两个固定左平移的水平长度均至多 $2|A|$。水平步长分别为 $\xi=X_0$ 或 $\xi=(X_0,aX_0)$，有理参数中 $a$ 取任意单位代表。对其中任一周期函数 $J(u)$，有

$$
 \mathbb E_{u\in U_b}J(u)=
 \frac b{\varphi(b)}
 \sum_{d\mid b}\frac{\mu(d)}d
    \mathbb E_{u\bmod b}J(du).
$$

若内部完整平均模大于 $L^{-E-10}$，由 (G1) 的周期推论，有 $0<|h|\le L^{C_6}$ 使 $d\,h\cdot\xi\in\mathbb Z$。记 $q_h$ 为 $h\cdot\xi$ 的简约分母。每个 $h$ 导致的例外 $d$ 的倒数和至多

$$
 \sum_{d\mid b,\ q_h\mid d}d^{-1}
 \le q_h^{-1}\sum_{d\mid b}d^{-1}
 \le q_h^{-1} b/\varphi(b).
$$

因为 $b/\varphi(b)\ll\log L$，若所有这些 $q_h>L^{C_7}$，其中 $C_7=10(C_6+E+10)$，则单位平均模为 $O(L^{-E-5})$。这一步只用约数倒数和，不需约数个数的对数幂上界。

设对于所有 $0<|l|\le L^{C_6}$，$l\cdot X_0$ 的简约分母都大于 $L^{C_8}$，其中 $C_8=10(C_7+C_6+E+10)$。则单群满足上述条件。双群中，若 $h=(l,l')$ 且 $l'\ne0$，则 $a\,l'\cdot X_0\bmod1$ 均匀遍历某分母 $q>L^{C_8}$ 的单位分数。能使 $l\cdot X_0+a\,l'\cdot X_0$ 的分母至多 $L^{C_7}$ 的比例至多 $O(L^{2C_7}/\varphi(q))$。对至多 $O(L^{4C_6})$ 个 $h$ 并集，例外 $a$ 比例仍为 $O(L^{-E-5})$。从而 $\mathcal A_1+\mathcal A_2\ll L^{-E}$。

#### 4.2 有短有理关系时的降维

余下存在 $l$，$0<|l|\le L^{C_6}$，使 $l\cdot X_0$ 的简约分母至多 $L^{C_8}$。写 $l\cdot X_0=d_0\omega(w,X_0)$，其中 $w$ 原始，$d_0$ 为 $l$ 两坐标的最大公因数。按 3.3 节分解

$$
 X_0=s_0w+h_0,\quad h_0=(a_0/g)w',\quad
 Z_0=Z-\omega(s_0w,h_0).
$$

现在 $|w|,|w'|,g$ 都至多 $L^{O(1)}$，$g\mid b$。固定 $u\bmod g$ 为 $c$，可写

$$
 G(u,t)=e(k u^2 Z_0)\,
      \Psi_c(t,s_0 u/g),\qquad
 \Psi_c(t,y)= f((At,Bt^2)(g y w,0)(c h_0,0)\Gamma).
$$

后式在 $y$ 上周期一，两个变量的 Lipschitz 常数均至多 $L^{O(1)}$。在 $y$ 上取次数 $L^{C_9}$ 的 Fejér 展开，使一致误差 $O(L^{-3})$。按 $c$ 和频率逐项得到

$$
 1_{u=c\bmod g}\,\psi_{c,j}(t)
 e(k u^2 Z_0+j s_0 u/g) .
$$

每项的共同分母整除 $bg\le P^{0.05}$，Lipschitz 常数至多 $L^{O(1)}$，模至多一。可先以 $bg$ 为模取逆。从 2.1 节取任意足够大的固定 $K$，支付 $g(2L^{C_9}+1)$ 项。由此完成 $\mathcal L^\star$ 的估计。回到 1 节，原律的误差 $O(1/L)$ 即得 (A1)。

## 五　抽样与估计的合并

### 1. 表的记号

按 (H3) 的构造，每层把旧 $F$ 换成 $\mathbb E_i\lambda(Q/q_i)F(\partial_{Q/q_i}x)$。新上确界至多等于旧上确界。纯层使用素数，混合层使用第四部分第 1 节的原始分布 $\mathcal L$。各层的初始化及标量估计均按 P 笔记，在下文指定的参数下同时进行。

### 2. 参数顺序

置

$$
 a_{\rm lin}=\delta/100,\qquad
 \alpha=a_{\rm lin}/100,\qquad
 \omega_0=a_{\rm lin}/100,\qquad c_T=10^{-12}\omega_0 .
$$

取固定 $\delta_0>0$ 足够小，$\delta_0<\alpha/10$，使 (L7) 的上界在 $\epsilon_0\le\delta_0$、$\epsilon_1\le 2\delta_0$ 时小于 $a_{\rm lin}/4$。要求每次抽样的总宽度不超过 $\delta_0$，在各纯层编号 $i$ 使用 P 笔记的 $w_i=\kappa_i=\eta\delta_0/(100(i+1)^2)$，$\eta=\varepsilon^2/1000$，初始表宽度按 P 笔记第 6.2 节。于是对真实取值的全表始终有 $\max d/\min d\le e^{\delta_0}\le1+2\delta_0$。仅 (L7) 处用 $D=\max d$，各归纳上界和 (L4) 至 (L6)、(L9) 至 (L11) 均可用较松的 $D$。

取 $\sigma=c_T\delta/1000$。轨道传递达到 $h\ge c_T\log P$、水平不超过 $2a_{\rm lin}$ 时，对任意闭轨，以四个单位方向中实部至少为模的一半者作 Markov，可知 $|F|\ge\delta/5$ 的轨道比例至多
$4 P^{-c_T(\delta/10-2a_{\rm lin})}\le P^{-2\sigma}$。中心切片的同一估计由标量无符号二次尾和偶次矩比较得到。这验证了第三部分 (G3) 需要的常数独立于 $\varepsilon$。

再取第三部分 (G5) 的常数 $C_0\ge1$，令
$C_1=10(4+C_0)$、$C_*=100 C_1$，
$C_2=4C_*$、$U=10(C_2+1)\varepsilon^2$。选 $\varepsilon$ 足够小，使 P 笔记 (12) 在 $k=2,\delta_0$ 下成立，并满足

$$
 0<\varepsilon<0.001,\quad
 U<\varepsilon/1000,\quad 14U<0.02,\quad
 4\varepsilon^2\le(1-\beta)(\sigma-C_0\varepsilon),\qquad
 \beta=\frac{1+\varepsilon^2}{1+\varepsilon}.
$$

第三部分中有限多处 $P^{O(\varepsilon)}$ 所需的上限也一起满足。取
$\Delta_S=\delta\varepsilon^2/(4\cdot10^4)$、
$\rho_S=\delta^2\varepsilon^2/(4\cdot10^8)$、
$\tau_S=\delta/100$。这些量全先固定，再令 P 笔记第 6 节抽样中的辅助初始坐标 $N_0$ 趋于无穷。

### 3. 各批顺序及尺度

先按 P 笔记第 6 节以精度 $\delta_0$ 完成次数 $1,2$ 的有符号多项式上确界下降。后接 $\lceil2/\rho_S\rceil$ 个 Heisenberg 块。预先规划所有层，原来最后一个混合层后继续按混合层后的起点规则。所有区间起点、试验段、宽度、确定上界 $D_i$ 和各候选数按 P 笔记第 6.3 节决定，把固定间距常数 $G$ 加大到 $e^{-G}<\min(10^{-12},\eta/100)$。每一纯层都满足以下三个条件。

- 候选数 $m_i\ge10^{10}$ 且 $m_i\le C(i+1)^C$。
- $(1+\varepsilon-\eta)\log P_{i+1}\le m_i\log P_i\le 1.02\log P_{i+1}$。
- $D_{i-1}\le P_i^{1+\varepsilon}$，$D_i=D_{i-1}(2P_i)^{m_i-1}\le P_{i+1}^{1+\varepsilon}$。

上界由 $m_i\le 1+(1+\varepsilon)\log P_{i+1}/\log(2P_i)$ 和间距直接得出，其余同 P 笔记 (34)。各表使用的素数不交，纯层排除候选重复。总混合层数是固定数，故 P 笔记 (33)、(35) 的统一尺度估计仍可用，先用标量块和 Heisenberg 块的总数作为混合层上界，再取初始层数 $K$ 充分大。特别是，所有标量无符号尾估计可贯穿全程。重启标量有符号下降只在原来的标量块发生，以后不再需要它的全表尾估计。标量混合次数的上确界只会缩小。

每个 Heisenberg 块分为下列批次。

1. 在块首编号 $i_0$ 开始放 $\lceil100 s_{i_0}/\varepsilon^2\rceil$ 个纯层，使无符号二次估计达到 P 笔记 (36) 的饱和阈值。块内余下的纯层开始时，无符号强度均至少 $(\log P_i)/2$，水平至多 $\delta_0/16$。
2. 再放一张纯层，作为轨道传递的前表。用第二部分第 1.1 节在此表和以后各纯表取得 (T1)。其下层无符号前提由第一批提供。以 (L7) 的小均值及 Taylor 展开，对所有闭轨同时启动全表 (T2)，取 $a=a_{\rm lin}$，固定 $h=a_{\rm lin}/10$ 即可。
3. 从此刻的层号 $i_1$ 开始放 $\lceil100s_{i_1}/\varepsilon^2\rceil$ 个纯层。这里层数按新的起点 $s_{i_1}$ 计算。每一层以 (T3) 和第二部分第 5 节的条件独立更新，强度递推
   $h_{i+1}=m_i\min(h_i,c_T\log P_i)$。因此
   $h_{i+1}/\log P_{i+1}\ge(1+\varepsilon/2)\min(h_i/\log P_i,c_T)$。
   起点的比值至少 $(a_{\rm lin}/10)e^{-2s_{i_1}}$，故这一批末达到 $c_T$，以后在本块剩余纯层保持。启动额外水平增量 $2\alpha+\omega_0$ 只支付一次，其余 $P_i^{-0.00001}$ 的和为 $o(1)$。总水平小于 $2a_{\rm lin}$。故 (G3) 在下一批可用。
4. 从 $i_2$ 开始再放 $\lceil100s_{i_2}/\varepsilon^2\rceil$ 个纯层。继续保持 (T1)、(T2)，并用 (G7) 更新总空间尾。最后跟一个混合层。

每块均从头恢复标量无符号强度和轨道矩。所有额外不良表事件的概率合计为 $o(1)$，因为第 $i$ 层的传递误差概率至多 $O_f(P_i^{-0.4}+m_iP_i^{-0.08})$，且 $m_i$ 至多编号的固定幂，$\log P_i\ge e^{4N_0+i-1}$。各批层数可由起点确定，所新增的有限块不改变每层失败概率对全部层的可和性。

### 4. 总空间尾与极大值

写 $S=\|F\|_\infty$ 和 $G_F(t)=|\{|F|\ge t\}|$。若 $S\le\delta$ 则完成，否则总空间尾在第 4 批起点由 (G3) 沿中心积分启动

$$
 G_F(t)\le\exp[-h(t-a)_+],\quad
 a=\delta/4,\qquad h=\sigma\log P_{i_2}.
$$

确实 $t>\delta/4$ 时可用 $P^{-2\sigma}$，$t\le\delta/4$ 时用一。第 4 批每层应用 (G7)，重复 P 笔记第 4.2 节的条件独立、网点和 Markov 推导，得到

$$
 a'=a+10\kappa_i,\qquad
 h'=(1-\eta)m_i\min\left(\beta h,\frac{(4-C_*\varepsilon^2)\log P_i}{S-a}\right).
$$

所用 $a$ 始终不大于 $\delta/3$，切片只在 $t>a+\kappa_i$ 时需要，完全满足 (G3)。相应的 (24) 在第 4 批由 $\sigma\log P_{i_2}$ 起始和每次至少倍增直接保证，或与 P 笔记 (35) 同估。坏表概率可和。

若本块内 $S$ 下降量始终小于 $\rho_S$ 且 $S>\delta$，按 P 笔记 (36) 将总齐次维数换为 $4$，得到混合层开始前

$$
 h(S-a)\ge (4(1+\varepsilon)-3C_*\varepsilon^2)\log P .
$$

其中几何更新的比值每次至少是
$(1+\varepsilon-10\eta)\min(\beta h(S-a)/\log P_i,4-C_*\varepsilon^2)$，与 P 笔记 (36) 所用不等式相同。用 (G4) 在 $t=S-\Delta_S$、$\kappa=\Delta_S$ 得高值格数不超过 $P^{4C_*\varepsilon^2}$，因为 $S-a\ge2\delta/3$ 且
$2\Delta_S/(S-a)\le 3\varepsilon^2/(4\cdot10^4)$。

混合层前述格数允许使用第三部分第 5 节和终层算术 (A1)。若某点新平均模大于 $S-\rho_S$，则旧平均模小于 $S-\Delta_S$ 的指标比例至多 $\rho_S/\Delta_S<\tau_S$。高值中不在 (G2) 精细格子的指标至多占全表的 $\tau_S$，其余按同一有理点的 (G8) 恢复。对所有有理点和小左乘参数，经验平均的绝对值至多 $2\tau_S$，这由 (A1) 和第三部分末段的 Hoeffding 网点估计得到，失败概率 $\exp(-c\log^2 P)$。补齐至全部标签的替换损失至多 $4\tau_S$，故新平均模至多 $6\tau_S<S-\rho_S$，矛盾。每块下降至少 $\rho_S$ 或已满足目标。因初始上确界至多一，累计这些块得到 (H3)，从而证明 (H1)、(H2)。

估计适用于固定观测函数，也适用于可用有限个固定观测函数作任意精度一致逼近的函数族。这由 (H1)、(H2) 的一致范数误差界直接推出。论证没有将任意三项相关函数归约为这类观测函数。

## 附录　有限恒等式的复核

以下用 Python 3.8 以上的标准库，以有理数精确计算。将代码存入 check.py，运行 `python check.py`，保留断言。群元以三元组存储，red 表示右乘格元归约到半开单位立方体。程序检查原像分解、(L1)、(L2)、(L7) 中的平移、(T5)、(T6)、(G1) 证明中的整数配对及 (G8) 所用的逆伸缩。这些例子用于发现分母、符号和陪集方向的错误，不检验渐近估计。

一次运行的输出如下。

```text
fibres 6 1296
fibres 10 10000
fibres 15 50625
line, table, dilation 660 3546 14184
pairing, inverse 3243 2424
```

```python
from fractions import Fraction as F
from itertools import product, combinations
from math import floor, gcd


def det(u, v):
    return u[0]*v[1] - u[1]*v[0]


def mul(g, h):
    return g[0]+h[0], g[1]+h[1], g[2]+h[2]+det(g, h)


def dil(d, g):
    x, y, z = g
    return d*x, d*y, d*d*z


def red(g):
    a, b, c = mul(g, (-floor(g[0]), -floor(g[1]), 0))
    return a, b, c % 1


def eq(g, h):
    assert red(g) == red(h)


def vec(d, w, z=0):
    return d*w[0], d*w[1], z


Y = F(7, 11), F(-2, 13), F(9, 17)
for p, q in [(2, 3), (2, 5), (3, 5)]:
    Q = p*q
    pairs, first, second = set(), set(), set()
    for r in product(range(Q), range(Q), range(Q*Q)):
        x = red(dil(F(1, Q), mul(Y, r)))
        eq(dil(Q, x), Y)
        i, j = red(dil(q, x)), red(dil(p, x))
        pairs.add((i, j))
        first.add(i)
        second.add(j)
    assert (len(pairs), len(first), len(second)) == (Q**4, p**4, q**4)
    print("fibres", Q, len(pairs))

n_line = n_tab = n_dil = 0
for w, wp in [((1, 0), (0, 1)), ((2, -3), (1, -1)), ((7, 2), (3, 1))]:
    assert det(w, wp) == 1
    v = vec(F(-2, 9), (-w[1], w[0]))
    for a, b in [(0, 1), (-3, 4), (7, 5), (2, 11)]:
        z = vec(F(a, b), wp, F(5, 19))

        def line(s):
            return mul(v, mul(vec(b*s, w), z))

        s = F(5, 23)
        x = line(s)
        u, c0 = vec(b, w), 2*b*det(v, w)
        A = c0 + 2*det(u, x)
        assert A == 2*a
        for j in range(-5, 6):
            eq(line(s+F(j, b)), mul((0, 0, F(2*j*a, b)), x))
            h = F(j, 37)
            eq(line(s+h), mul(vec(h, u, h*c0), x))
            for d in [1, 2, 5, 7, 22]:
                eq(dil(d, line(s+F(j, d*b))),
                   mul((0, 0, F(2*j*d*a, b)), dil(d, x)))
                n_line += 1

        for p in [5, 7, 11, 13]:
            if b % p == 0:
                assert len({red(line(s+F(i, p))) for i in range(p)}) == p
                continue
            for t in range(1, p):
                m = tuple((t*i+p//2)//p for i in u[:2])
                W = tuple(t*i-p*j for i, j in zip(u, m))
                c, cp = t*A-2*det(W, x), -det(W, m)
                for j in range(p):
                    h = F(j, p)
                    eq(line(s+t*h), mul(vec(h, W, h*(c+cp*j)), x))
                    n_tab += 1
                    for r in [2, 3, 6, 17]:
                        ri = pow(r, -1, p)
                        eq(dil(r, line(s+t*ri*h)),
                           mul(vec(h, W, h*(r*c+cp*j)), dil(r, x)))
                        n_dil += 1
print("line, table, dilation", n_line, n_tab, n_dil)

n_pair = n_inv = 0
for k in [-7, 1, 3]:
    pts = []
    for h in range(-23, 24):
        v = tuple((h*a+F(1, 2)) % 1-F(1, 2) for a in Y[:2])
        t = 2*k*(h*Y[2]-det(v, Y)) - h//3
        pts.append((h, v, t))
    for (h, v, t), (j, w, u) in combinations(pts, 2):
        assert (h*u-j*t-2*k*det(v, w)) % 1 == 0
        n_pair += 1
for b in range(2, 42):
    R = F(11, b), F(-13, b), F(4, b)
    for n in range(1, 100):
        if gcd(b, n) == 1:
            eq(dil(pow(n, -1, b), dil(n, R)), R)
            n_inv += 1
print("pairing, inverse", n_pair, n_inv)
```
