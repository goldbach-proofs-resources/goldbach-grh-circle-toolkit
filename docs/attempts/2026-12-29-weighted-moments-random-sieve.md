# 随机余类筛中，有限模数预算能保证多大的空区间概率？

从每个素数模数中各删去一个余类。若只规定小乘积模数上的联合分布，长度为 $\lfloor K\log X\rfloor$ 的区间，能有多小的概率被完全删空？下文对一个明确的有限模型求出极小概率的双对数主项。

**范围。** 本文是数学推导，未经 Lean 形式化。比较对象是同一有限样本空间上的概率律。极小化时允许大乘积模数间有相关性。这里没有估计真实素数间隔，也没有把构造的相关性赋给任何短整数区间。

## 1. 模型和结论

所有对数为自然对数。取固定 $1/2\le\beta\le1$，$0<\alpha\le1$，$K>0$。令

$$
 z=X^\beta,\qquad m=\lfloor K\log X\rfloor,\qquad
 \Omega=\prod_{p\le z}\mathbb Z/p\mathbb Z ,
$$

其中 $p$ 遍历素数。基准律 $\mu$ 为均匀乘积律，坐标记为 $R_p$。对每个 $1\le b\le m$ 及 $0\le v\le z$，设

$$
 I_b(v)=1_{\{R_p+b\ne0\bmod p\ \text{对所有 }p\le v\}},\qquad
 E=\Big\{\sum_{b=1}^m I_b(z)=0\Big\}.
$$

令 $\mathcal M_\alpha$ 为在每个 $\mathcal P\subseteq\{p\le z\}$、$\prod_{p\in\mathcal P}p\le X^\alpha$ 上具有与 $\mu$ 完全相同联合边际的概率律。称对这些坐标的任意实函数为一次允许的测试，允许把不同测试线性组合。特别地，若一项只看若干整除条件，其涉及的不同素数的乘积至多 $X^\alpha$，它的期望就已固定。记

$$
 F_\alpha(K,X)=\min_{\nu\in\mathcal M_\alpha}\nu(E).
$$

**定理。** 固定 $\alpha,\beta$。对任意 $\varepsilon>0$，先取 $K$ 充分大，再取 $X$ 充分大，有

$$
 \boxed{\quad
 \exp\{-\exp((2+\varepsilon)K/\alpha)\}
 \ \le F_\alpha(K,X)\le
 \exp\{-\exp((2-\varepsilon)K/\alpha)\}.\quad}                 \tag{1}
$$

换言之，对 $\log\log(1/F_\alpha)/K$ 先取 $X\to\infty$ 的上极限或下极限，再令 $K\to\infty$，结果同为 $2/\alpha$。这里不要求对固定 $K$ 的内层极限存在。

左边对所有可行律成立，不要求密度上界。右边可用满足 $d\nu/d\mu\le1+O_\varepsilon(e^{-cK})$ 的律实现，其中 $c>0$ 可依赖固定参数。这里说的实现是满足右侧不等式，不要求该律本身达到极小值。

右侧还有一个变体。允许一次测试在规定的坐标以外，再读任意固定 $s$ 个 $I_b(v)$（每个 $v\le z$ 可分别指定）。把右端分母 $\alpha$ 换成 $\alpha+\beta s$ 仍有这样的构造。该变体只给单向估计。

基准律的模型可参见 [Banks、Ford 与 Tao](https://arxiv.org/abs/1908.08613) 的随机筛。这里的 $\mu$ 给每个位置的幸存概率为 $\prod_{p\le z}(1-1/p)\sim e^{-\gamma}/(\beta\log X)$，其中 $\gamma$ 为欧拉常数。取 $\beta=e^{-\gamma}$ 时，幸存数的均值渐近于 $K$。在这个标度上，(1) 的常数仍为 $2/\alpha$。

### 证明路线与来源

* 第 2–3 节在所有可行律下给出下界。除数矩计算采用 [Wren Aquila 的论文](https://hexagonmath.org/pdf/2612.00379v2) 第 2–4 节的记号和计算，另见 [Ding、Li 与 Zhang](https://arxiv.org/abs/2612.11137) 的相邻维构造。这里用一族对数核和一个额外的低费用二次统计量。后者控制平方权的极端取值，使模数预算的主项只支付两份核支撑。
* 第 4–8 节构造匹配所有允许测试的概率律。把素数分层，在每个大层内记录多个细层的**全部**通过或失败信息。用多项分布上沿整数方向的插值，把最终无人幸存的质量移走。对一层内多个细层的费用求和时会出现常数 $e^{-\gamma}$，它恰好抵消基准幸存率里的同一因子。

## 2. 下界所需的筛权

先固定小常数 $\eta>0$。取 $u=\omega\log X$，$W=\prod_{p\le u}p$，$\omega>0$ 很小。取正数 $\rho,\sigma$，满足

$$
 \omega+2\rho+2\sigma<\alpha,\quad
 \max(\rho,\sigma)<\beta,\qquad 2\rho>(1-\eta)\alpha.
$$

令 $h=W/(\varphi(W)\log X)$。在 $R_p,\ p\le u$ 所定的余类 $a\bmod W$ 里，令 $\mathcal T$ 为尚存位置的集合，$M=|\mathcal T|,\ \lambda=hM$。因 $W=X^{\omega+o(1)}$，每个可行律对 $a$ 都给出均匀分布。对余类求平均有 $\mathbb E_a\lambda=m/\log X\le K$，故至少 $\eta/(1+\eta)$ 比例的类满足 $\lambda\le K'=(1+\eta)K$。只考虑这些类。以下 $\mathbb E_a^0$ 和 $\mathbb E_a^\nu$ 分别表示两种律在该类的条件均值。

### 2.1 除数和与矩公式

采用普通整除记号 $d\mid R+b$，对无平方因子的 $d$ 它表示 $R_p+b=0\bmod p$ 对所有 $p\mid d$ 成立。以下 $\mu_{\rm ar}$ 为 Möbius 函数。对 $U\subseteq\mathcal T$ 及 $j=|U|$，写

$$
 D_U(F)=\sum_{d_b\mid R+b,\ b\in U}
   \prod_{b\in U}\mu_{\rm ar}(d_b)\,
   F((\log d_b/\log X)_{b\in U}).
$$

只求和于无平方因子 $d_b$，包括一，且所用核在每个坐标上的支撑小于 $\beta$，故只涉及已有素数。单个坐标时写 $D_b$。给定实对称光滑核 $f_j$，正维时紧支撑于 $t_i>0,\ \sum t_i<\rho$，只用有限多个维数。令

$$
 F_j(\mathbf v)=\int_{t_i\ge v_i} f_j(\mathbf t)\,d\mathbf t,\qquad
 Z=\sum_{U\subseteq\mathcal T}D_U(F_{|U|}),\qquad
 Tf_{j+1}(\mathbf t)=\int f_{j+1}(\mathbf t,v)\,dv .
$$

零维按标量处理。令 $Z_b$ 是在 $\mathcal T\setminus\{b\}$ 上用 $f_j+Tf_{j+1}$ 构成的同类和。取实光滑 $G$，使 $G(0)=1$、$G(t)=0$ 于 $t\ge\sigma$，写 $c_G=\int_0^\infty |G'|^2$。有逐点估计

$$
 Z^2 1_E\ \ge\ Z^2-\sum_{b\in\mathcal T} Z_b^2 D_b(G)^2.             \tag{2}
$$

事实上，若有 $b$ 活到最后，所有含该坐标的项在该坐标只能取 $d_b=1$。合并含与不含它的项便有 $Z_b=Z$，同时 $D_b(G)=1$。若无人幸存，右侧减去的都是非负数。

令 $p_j=\lambda^j/j!$。固定 $K$ 及核，令 $X\to\infty$，则

$$
 \begin{aligned}
 \mathbb E_a^0 Z^2 &= w+o(1), & w&=\sum_j p_j\|f_j\|_2^2,\\
 \mathbb E_a^0\sum_b Z_b^2 D_b(G)^2&=c_G v+o(1),&
 v&=\lambda\sum_j p_j\|f_j+Tf_{j+1}\|_2^2.
 \end{aligned} \tag{3}
$$

误差对上述类一致。这是 Aquila 引理 3 和引理 4 证明中对 (4.5) 右侧所作的计算。本文所用的改动及后续还要用到的版本如下。

* 这里只对完整余类平均。Aquila 引理 3 中兼容的约束直接给出各最小公倍数的联合同余密度，没有有限区间取整误差。因此对**固定有限**个槽位，计算不要求各个槽位的支撑之和很小。每个单独的除数只须涉及 $p\le z$。若在推导 Euler 乘积时延拓到更大素数，可先给它们补入独立坐标，原有限和不变。将其 $u=(\log X)/32$ 改成 $\omega\log X$ 只改变其 (3.3) 中的常数。这里任意固定数目的非零位置差的乘积有对数 $O_K(\log X)$，所需的异常素数倒数和仍是 $o(1)$。
* 具体地，若若干单变量 $D_b(F)$ 的乘积涉及 $l$ 个不同位置，平均为 $h^l$ 乘以各位置局部系数的乘积再加 $o(h^l)$。同一位置只出现一次时，系数为 $-F'(0)$。出现两次时为 $\int_0^\infty F'_1 F'_2$，共轭可放入第二个函数。若出现三或四次，系数绝对值至多
  $$
    C\prod_i\left(1+\int_{\mathbb R}|\widehat{e^t F_i}(y)|(1+|y|)^8\,dy\right).      \tag{4}
  $$
  这里各函数取固定的光滑紧支撑延拓。在该引理的局部因子中，分子由槽位的奇数大小子集给出，每个槽位至多参与四次，分母各因子的模至少为一，故有此界。对支撑在固定紧集内的延拓，上述积分由至多十阶导数的上界控制。后面在极限系数中使用积分，只需该极限泛函的连续性。
* 对多变量核，出现一次的坐标取相应的混合导数在坐标面上的值。因 $f_j$ 和 $f_j+Tf_{j+1}$ 在坐标面为零，两份子集不相同的项没有主项。相同子集用二次公式，$h^j\binom Mj=p_j+o(1)$。指定一个额外位置时用 $Mh^{j+1}\binom{M-1}j=\lambda p_j+o(1)$。$M=0$ 时整个标记和按零计。这给出 (3)。

条件于 $a$ 会用去一次模数 $W$。余下各项的素数乘积至多 $X^{2\rho+2\sigma}$。故 (3) 左侧在 $\mathbb E_a^\nu$ 下完全相同。

### 2.2 对数核

取 $L=(1+\eta)K'/\rho$，$b_0=K^{-4}$，$a_0=b_0e^{-L}$，$K$ 足够大使 $b_0<\sigma$。取 $g$ 为 $[a_0,b_0]$ 内的非负光滑函数，在 $[2a_0,b_0/2]$ 上与 $1/t$ 成比例。具体可在 $1/t$ 的两端乘固定光滑截断的缩放，再归一化到 $\int g=1$。于是

$$
 \int t g^2=\frac{1+O(1/L)}{L},\qquad
 \int t^2g^2\ll b_0/L^2,\qquad
 \log(2+\|g\|_{C^{12}})=O_\eta(K).
$$

隐常数也允许依赖固定的 $\alpha,\beta$。取固定实光滑截断 $\chi$，$0\le\chi\le1$，在 $[0,\rho/(1+\eta/2)]$ 及其邻域为一，紧支撑于 $(-1,\rho)$，并有 $\|\chi^{(j)}\|_\infty\le C_\eta^{j+1}(j!)^2$。例如用 Aquila 第 5 节的标准阶跃函数，经平移、缩放后相乘。导数估计见其 (6.2)。取

$$
 f_j(\mathbf t)=(-1)^j\chi\Big(\sum_i t_i\Big)\prod_i g(t_i),\qquad
 k=\lceil\rho/a_0\rceil.
$$

仅 $0\le j\le k$ 可能非零。置 $M_0=\lambda\int g^2$。令 $S$ 为强度 $\lambda g(t)^2dt$ 的 Poisson 点过程各点位置之和。按点数展开，

$$
 w=e^{M_0}\mathbb E\chi(S)^2,\qquad
 v=\lambda e^{M_0}\mathbb E\left|\chi(S)-\int g(t)\chi(S+t)\,dt\right|^2.
$$

均值 $\mathbb E S\le(1+O(1/L))\rho/(1+\eta)$，方差 $O(K b_0/L^2)$，故由 Chebyshev 和 $\chi$ 的 Lipschitz 界，$w\ge(1-o_K(1))e^{M_0}$，$v\ll_\eta K b_0^2 e^{M_0}$。结合 (2)–(3)，对 $K$ 充分大且随后 $X$ 充分大有

$$
 \mathbb E_a^\nu Z^2 1_E \ge \tfrac34 e^{M_0}.                         \tag{5}
$$


## 3. 只用低费用的二次统计去权

若用四阶矩直接去权，就得给四份核留预算。这里把极大值的控制放到更小的除数尺度上。

### 3.1 逐点控制

取傅里叶约定 $\chi(x)=\int\widehat\chi(\xi)e^{i\xi x}d\xi$，定义

$$
 D_b(\xi)=D_b\left(v\mapsto\int_v^\infty g(t)e^{i\xi t}\,dt\right),
 \qquad A(\xi)=\sum_{b\in\mathcal T}D_b(\xi).
$$

下文以实频率参数区别于第 2 节以函数为参数的 $D_b$。设 $e_j$ 是第 $j$ 个基本对称多项式，$e_0=1$。按定义

$$
 Z=\int\widehat\chi(\xi)
       \sum_{j=0}^k(-1)^j e_j((D_b(\xi))_b)\,d\xi.                        \tag{6}
$$

以点表示对频率求导，置 $\ell(\xi)=\log(2+|\xi|)$ 和

$$
 B=\int_{\mathbb R}e^{-\ell(\xi)^2}
 \left(|A|^2+|\dot A|^2+
       \sum_{b\in\mathcal T}(|D_b|^2+|\dot D_b|^2)\right)d\xi .
$$

$B$ 每项涉及的素数乘积不超过 $X^{2b_0}$，故 $\mathbb E_a^\nu Z^2B=\mathbb E_a^0 Z^2B$。这个等式完全精确。求和有限，积分只改变系数。

在 $[\xi-1,\xi+1]$ 用一维 Sobolev 不等式，分别对标量 $A$ 和向量 $(D_b)_b$ 应用，得到

$$
 \max(1,|A(\xi)|,\|D(\xi)\|_2)\le T(\xi)=
 C(1+\sqrt B)\exp(C\ell(\xi)^2).
$$

这是维数无关的，例如从某个范数平方不超过区间均值的点积分导数即可。对幂和 $P_l=\sum_b D_b^l$，有 $|P_1|\le T$ 且 $|P_l|\le\|D\|_2^l\le T^l$ 于 $l\ge2$。Newton 恒等式 $j e_j=\sum_{l=1}^j(-1)^{l-1}e_{j-l}P_l$ 由归纳给出 $|e_j|\le T^j$。此步避免了对 $M$ 个位置逐个取绝对值。

第 2.2 节的导数估计经分部积分，取次数为 $c_\eta\sqrt{|\xi|}$ 的整数部分，给出 $|\widehat\chi(\xi)|\ll_\eta e^{-c'_\eta\sqrt{|\xi|}}$。于是

$$
 \log(2+|Z|)\ll_\eta k\big(1+\log(1+B)+\log^2(2+k)\big).                 \tag{7}
$$

例如把 (6) 的积分在 $|\xi|=k^4$ 处分开。内侧直接用 $\ell(\xi)\ll\log(2+k)$，外侧 $Ck\ell(\xi)^2\le c'_\eta\sqrt{|\xi|}/2$ 对充分大的 $k$ 成立。

### 3.2 带两个标记的矩

我们需要

$$
 \mathbb E_a^0 Z^2 B\le e^{M_0+C_\eta K}.                                 \tag{8}
$$

以下先固定 $K$，算主项再估计。把 $Z$ 写成 (6)，另一份作共轭。$B$ 的每个被积项是两个单变量因子之积，可能都在同一个位置。称这一个或两个位置为标记位置。

先说明可以在**极限系数**中直接用三个频率积分。固定子集及标记的相等模式。把 (6) 中多变量核视为单变量核张量积的积分，$B$ 也一样，导数只在 $g(t)$ 上添加 $it$。对负半轴，可统一用光滑函数乘在原始积分延拓上，使延拓紧支撑并在非负半轴不变。各单变量延拓的每个固定光滑范数至多按频率的固定幂增长。因两份 $\widehat\chi$ 及 $e^{-\ell^2}$ 都有任意阶绝对矩，先积分得到固定维数下的光滑紧支撑核，按第 2.1 节取极限。极限系数是对核连续的多线性泛函，这可由该节的傅里叶公式及 (4) 的多变量形式看出。每槽频率只需有界次幂，紧支撑上有限阶混合导数就足以控制。故可在极限系数中再把积分移到外面。并不需要把随维数变化的误差逐频率积分。固定 $K$ 时模式数有限，涉及 $l$ 个位置的误差 $o(h^l)$ 乘至多 $O_K(M^l)$ 仍为 $o(1)$。

若某个未标记位置仅出现在一份 $Z$ 中，则因 $g(0)=0$ 系数为零。其余未标记位置须两份都出现。每对的局部系数模至多 $\int g^2$，与两份 $Z$ 的频率无关。对 $j$ 个这样的共同位置，两个子集是无序的，只需选一次。连同期望中的 $h^j$，对所有 $j$ 求和至多

$$
 \sum_{j\ge0}\frac{\lambda^j}{j!}\Big(\int g^2\Big)^j=e^{M_0}.
$$

每个标记位置在两份 $Z$ 中各有选或不选两种可能，加上 $B$ 提供的槽位，至多四个槽位。设三个频率为 $\xi,\xi',y$。由 (4) 和 $g$ 的导数界，两处标记合起来的局部系数模至多

$$
 e^{C_\eta K}(1+|\xi|+|\xi'|+|y|)^C
$$

其中 $C$ 不依赖 $k$。选取标记并计入相应的 $h$ 幂次只损失 $O(\lambda+\lambda^2)$。三重积分收敛，遂得 (8)。

### 3.3 完成下界

取 $B_*=4e^{C_\eta K}$。由 (8) 和预算相等性，

$$
 \mathbb E_a^\nu[Z^2 1_{B>B_*}]\le e^{M_0}/4.
$$

结合 (5)，在 $E$ 且 $B\le B_*$ 的区域上仍有至少 $e^{M_0}/2$ 的平方权质量。也可直接用逐点不等式

$$
 1_E\,\sup_{B\le B_*} Z^2
 \ \ge\ Z^2-\sum_b Z_b^2D_b(G)^2-B_*^{-1}Z^2 B ,
$$

其中空集的上确界约定为零。右侧每项都在允许的线性空间内，条件余类的费用已计入。由 (7) 及 $\log k=L+O(\log K)$，上确界至多 $\exp(\exp(L+O_\eta(\log K)))$。对可用余类平均，并用

$$
 L=(1+\eta)^2 K/\rho < 2(1+\eta)^2 K/((1-\eta)\alpha),
$$

先选 $\eta$ 充分小便得 (1) 左侧。


## 4. 上界所需的有限概率引理

本节另起记号。固定有理数 $0<q<1$ 和正整数 $n$。一个大层含 $n$ 个独立的细层，每个细层以概率 $q$ 通过。类型 $a\in\{0,1\}^n$ 记录全部细层的结果，记其概率为 $p_a$。全通过类型记作 $*$，$\tau=p_*=q^n$。给每个非空 $S\subseteq\{0,\ldots,n-1\}$ 定义

$$
 H_S(a)=\prod_{i\in S}\frac{a_i-q}{\sqrt{q(1-q)}},\qquad
 h_S=H_S(*)>0,\qquad
 c_S=\min\left(1,\sum_{i\in S}q^i\right).
$$

这些函数与常数一构成正交标准基。写

$$
 \mathcal L=\tau\sum_{S\ne\varnothing}h_S^2/c_S .                           \tag{9}
$$

从 $M$ 个独立标签开始，依次经过大层 $J-1,J-2,\ldots,0$。每层只让上次全通过的标签参加，每次独立抽类型。以 $N_{j+1}$ 记进入层 $j$ 的数目，$N_J=M$。以 $Y_{j,a}$ 记本层类型 $a$ 的数目，$N_j=Y_{j,*}$。给定 $N_{j+1}$，本层计数服从多项分布。取变量

$$
 C_{j,S}=\sum_a H_S(a)Y_{j,a},\qquad \text{费用为 }\tau^j c_S.
$$

单项式的费用是次数乘相应费用再求和。多项式的预算是所有单项式费用的最大值。由展开全通过指示函数，

$$
 N_j=\tau N_{j+1}+\tau\sum_{S\ne\varnothing}h_S C_{j,S}.                     \tag{10}
$$

故 $N_j$ 可用预算 $\tau^j$ 表示。把 $c_S$ 截在一，保证下一次要读取的全通过计数不会产生更高费用。

**引理。** 记 $\lambda=M\tau^J$。固定 $\epsilon\in(0,1)$。当 $J,\lambda$ 都充分大时，存在支持在 $N_0\ge1$ 上的概率律，匹配全部预算不超过
$$
 D_*=(2-\epsilon)\lambda/(J\mathcal L)                                   \tag{11}
$$
的实多项式期望。其相对原律的密度在 $N_0\ge1$ 上为 $1+O(e^{-c\lambda})$。常数与阈值可依赖 $q,n,\epsilon$。这里只用计数作密度，给定计数后的细节保持不变。

证明分成两步。第 5 节给出一层内的插值。第 6 节把各层合起来。每层只记录是否全通过会丢掉 (9) 中来自多个细层的贡献。

## 5. 多项分布上的局部插值

### 5.1 一元插值的系数

固定小正数 $\delta\in(0,1/10)$。令 $d=(1-\delta)/2$，$R=\sqrt{2d}<1$，$V$ 很大，$k=\lfloor dV\rfloor$。在 $[-R,R]$ 上按半圆概率密度
$$
 \frac{2}{\pi R^2}\sqrt{R^2-t^2}
$$
取第 $(i-1/2)/k$ 分位点 $t_i$，$1\le i\le k$。允许每点移动至 $z_i$，只要求 $|z_i-t_i|\le b_\delta/k$，其中 $b_\delta>0$ 足够小。因密度有界，$|z_i-z_j|\gg_\delta |i-j|/k$。设 $l_i$ 为从 $z_i$ 用 Lagrange 插值回 $-1$ 的系数。则对某个 $a_\delta>0$，一致有

$$
 \log|l_i|\le V(1-z_i^2)/2-a_\delta V.                                 \tag{12}
$$

证明如下。设 $U(x)$ 是半圆概率测度的 $\log|x-t|$ 积分。由系数的乘积公式，
$$
 k^{-1}\log |l_i|=U(-1)-U(z_i)+o(1).
$$
分子在 $-1$ 处没有奇性。分母中把距离按下限 $s>0$ 截断，连续紧集上的截断函数族给出一致收敛。去掉对角项的代价为 $|\log s|/k$。由间距下界，恢复小距离的误差至多 $2k^{-1}\sum_{1\le j\le Cks}\log(Cks/j)=O(s)$，积分侧也为 $O(s)$。这证明了一致性。

代入 $t=R\cos\theta$，测度变为 $(1-\cos(2\theta))d\theta/\pi$。令 $\cosh v=1/R$，则
$$
 U(x)=\log(R/2)-1/2+x^2/R^2\quad (|x|\le R),\qquad
 U(-1)=\log(R/2)+v+e^{-2v}/2.
$$
第一式把 $x=R\cos\phi$ 代入，分解成常数与 $\log|1-e^{i(\theta\pm\phi)}|$ 两项。第二式用对称性和 $1-R\cos\theta=(Re^v/2)|1-e^{-v+i\theta}|^2$。展开 $\log|1-se^{it}|=-\sum_{l\ge1}s^l\cos(lt)/l$，积分时仅二次谐波留下。取 $s\uparrow1$ 可用常数加 $|\log|\sin(t/2)||$ 支配。由连续性，略超出端点的 $z_i$ 也只产生 $o(1)$ 误差。把第一式的二次式延至 $-1$，它比真正的 $U(-1)$ 大 $\sinh(2v)/2-v>0$。因 $R^2=2d$，得到 (12)。

### 5.2 一层的插值结论

记一层的入数为 $m'$，当前计数为 $y=(y_a)_a$，其多项概率为 $P_{m'}(y)$。考虑 $m'>0$ 且全通过数不足均值的情形。设

$$
 d_0=1-\frac{y_*}{m'\tau}>0,\qquad
 \Delta=\max_a\left|\frac{y_a}{m'p_a}-1\right|,\qquad
 V=m'\Delta^2.
$$

以下 $\Delta$ 至多为依赖固定类型表的常数。对任意固定小正数 $\zeta>0$，若 $V$ 充分大，能选出有限个整数方向 $v_i$，每个方向配以费用 $w_i$ 和 $k_i$ 个正整数节点 $h$，使下列性质成立。

1. 沿方向 $v_i$ 的移动为 $y\mapsto y+hv_i$。每个方向的分量和为零，星号分量严格为正。任意方向子集及节点组合都合法，每个节点至多 $C m'$。方向及对应费用来自固定有限表。若方向改变了 $\sum_a H_S(a)y_a$，则 $w_i\le c_S$，并且总有 $w_i\le1$。
2. 以 $l_{i,h}$ 记各方向从这些节点插值回零的系数。对任意非空方向子集 $T$ 和相应节点，
   $$
   \prod_{i\in T}|l_{i,h_i}|\,
   \frac{P_{m'}(y)}{P_{m'}(y+\sum_{i\in T}h_i v_i)}
      \le \exp(-c V).                                                   \tag{13}
   $$
3. 总次数费用满足
   $$
   \sum_i w_i k_i\ge c V,\qquad
   \sum_i w_i k_i\ge(1-\zeta)\,\frac{m'\tau d_0^2}{2\mathcal L}
        \quad\text{若 }\Delta\le\Delta_0.                              \tag{14}
   $$
   此处 $c,\Delta_0>0$ 可依赖类型表与 $\zeta$。

### 5.3 任意偏差的粗界

有某个 $a\ne *$ 满足 $y_a/(m'p_a)\ge1+c_0\Delta$，因为加权偏差的和为零且最小类型概率为固定正数。将 $h$ 个单位从这个类型移到全通过类型，费用取 $\min_S c_S$。取 $u=c_1m'\Delta$，其中 $c_1$ 足够小。在 $h\in[u,2u]$ 的移动中，走完前 $l<h$ 步后的下一步概率比为

$$
 \frac{(y_a-l)/p_a}{(y_*+l+1)/\tau}\ge 1+c_2\Delta.
$$

这是因为 $l+1\le2u$ 且 $y_*\le m'\tau$。所以对数增益至少 $c_3V$。在 $[u,2u]$ 取 $k=\lfloor c_4 V\rfloor$ 个等距整数节点，从 $\lceil u\rceil$ 开始，步距 $\lfloor u/(2k)\rfloor$。取 $c_4$ 小使 $k\le u/4$。插值系数绝对和至多 $\sum_{j=0}^{k-1}(8k)^{k-1}/(j!(k-1-j)!)\le100^k$。继续减小 $c_4$ 即得 (13) 及 (14) 的第一式。因此若 $d_0\le c_5\Delta$，取 $c_5>0$ 足够小，第二式也已成立。

### 5.4 精确系数

剩下 $\Delta$ 很小且 $d_0>c_5\Delta$ 的情形。写
$$
 Z_S=(m')^{-1/2}\sum_a H_S(a)y_a.
$$
以下对 $S$ 的求和均只含非空子集。由正交性，
$$
 \sum_S Z_S^2=\sum_a\frac{(y_a-m'p_a)^2}{m'p_a}\le V,\qquad
 -\sum_S h_S Z_S=\sqrt{m'}\,d_0 .
$$
只选 $-Z_S\ge b\sqrt V$ 的坐标，$b>0$ 为充分小的固定数。被去掉的负坐标对后一式的正贡献至多 $b\sqrt V\sum h_S$。因此所选负坐标的贡献至少 $(1-\delta)\sqrt{m'}d_0$，其中 $\delta$ 可预先任取充分小。由 Cauchy，
$$
 \sum_{\text{所选 }S} c_S Z_S^2\ge(1-\delta)^2\,m'\tau d_0^2/\mathcal L .       \tag{15}
$$

方向取 $v_S(a)=L_S p_a H_S(a)$，其中 $L_S>0$ 固定使所有分量均为整数。这可行，因为 $q$ 有理且对固定 $S$ 可统一去掉平方根。其费用取 $c_S$。方向只改变本坐标，每步使 $Z_S$ 增加 $L_S/\sqrt{m'}$。用第 5.1 节取 $V_S=Z_S^2$，把
$$
 \frac{\sqrt{m'}\,|Z_S|}{L_S}(1+t_i)
$$
四舍五入得到节点 $h_i$。归一后的 $z_i=-1+L_S h_i/(\sqrt{m'}\,|Z_S|)$ 距 $t_i$ 至多 $L_S/(2\sqrt{m'}\,|Z_S|)$，乘以节点数后为 $O(\Delta)$。故取 $\Delta_0$ 小即可满足 (12)。节点为正，任意移动组合都使相对均值的偏差至多 $C\Delta$，从而合法。

若只移动非空子集 $T$，各被移坐标从 $Z_S$ 变到 $|Z_S|z_{i(S)}$。由 Stirling 公式及在类型概率处的二次展开，概率对数增益为
$$
 \sum_{S\in T} \tfrac12 Z_S^2(1-z_{i(S)}^2)+O(\Delta V+1).
$$
确实，$\sum y_a\log(y_a/(m'p_a))=\tfrac12\sum Z_S^2+O(\Delta V)$，移动前后 Stirling 的对数前因子之差有界。各个 $Z_S^2\ge b^2 V$（在所选集合上），所以 (12) 中的严格余量吸收误差。这里先固定 $\delta,b$，再取 $\Delta_0$ 小和 $V$ 大。得到 (13)。节点数至少 $(1-2\delta)Z_S^2/2$，用 (15) 及 $d_0>c_5\Delta$，先把 $\delta$ 按 $\zeta$ 取得足够小即得 (14)。对于 $\Delta>\Delta_0$ 始终用第 5.3 节。


## 6. 跨层插值与正概率

### 6.1 哪些层可以使用

在计数空间的一个坏点 $N_0=0$ 上，写
$$
 x_j=N_j/(\lambda\tau^{-j}),\qquad u_j=\min(1,\sqrt{x_j}).
$$
有 $x_0=0,\ x_J=1$。只在 $x_j<1$ 且 $x_{j+1}>x_j$ 时考虑第 5 节的移动。此时 $m'=N_{j+1}>0$，$d_0=1-x_j/x_{j+1}$。把本层参数记为 $\Delta_j,V_j$，只保留
$$
 V_j\ge b_1\lambda(1+j)^2
$$
的层。被丢弃层的 $u$ 正增量之和小于 $\zeta$，因为
$$
 u_{j+1}-u_j\le\sqrt{x_{j+1}}d_0
 \le \sqrt{V_j\tau^{j+1}/\lambda}
$$
且可取 $\sqrt{b_1}\sum_{j\ge0}(1+j)\tau^{(j+1)/2}<\zeta$。在保留层中，$V_j$ 一致趋于无穷。

在每个保留层用第 5 节的全部选定方向。给本层的第 $i$ 个移动变量费用 $\tau^j w_i$，其节点数记为 $k_{j,i}$。我们需要
$$
 D'=\sum_{j\text{ 为保留层}}\tau^j\sum_i w_i k_{j,i}>D_* .                       \tag{16}
$$

若 $D'>2\lambda/(J\mathcal L)$ 就已经足够。否则由 (14) 第一式，每个保留层满足 $x_{j+1}\Delta_j^2\le C/J$。故在 $\Delta_j>\Delta_0$ 的保留层有 $u_{j+1}\le t=C'/(\Delta_0\sqrt J)$。令 $v_j=(u_j-t)_+$。这些层对 $v$ 不再有正增量。在其余保留层，
$$
 \sqrt{x_{j+1}}d_0
 =(\sqrt{x_{j+1}}-\sqrt{x_j})(1+\sqrt{1-d_0})
 \ge (1+\sqrt{1-\Delta_0})(v_{j+1}-v_j)_+ .
$$
由 (14) 第二式和 Cauchy，
$$
 D'\ge\frac{(1-\zeta)(1+\sqrt{1-\Delta_0})^2\lambda}{2J\mathcal L}
          (1-t-\zeta)^2 .
$$
先取 $\zeta$ 小、$\Delta_0\le\zeta$，再取 $J$ 大，即得 (16)。这里对 $x$ 取平方根再求增量，产生主常数中的因子四。

### 6.2 移动后的低层记录

固定坏点、方向与节点，允许部分或全部方向不动。按 $j$ **递增**作各层移动，即先移动流程末端。较小编号层的移动不改变编号 $j$ 的原入数和类型表。第 $j$ 层移动增加全通过数
$$
 H=\sum_i h_i v_i(*)\ge0.
$$
把这些新增标签各自独立按原始过程跑完 $j-1,\ldots,0$ 层，将所得计数加在现有的低层记录上。所有计数非负，并仍满足上下层的衔接等式。这里处理的是分层计数，无需在固定标签名上指定置换。

对任意预算不超过 $D_*$ 的多项式 $P(C)$，固定起点，移动后取新增标签的平均，得到节点变量 $h_{j,i}$ 的多项式，按第 6.1 节的费用计预算仍不超过 $D_*$。理由如下。

* 在本层，坐标的改变量是线性的。一个方向只改变原费用至少为该方向费用的坐标。
* 在较小编号的层 $l<j$，新增标签各自贡献一个随机向量。展开单项式时，属于同一来源的出现次数按是否来自同一个新增标签分组。若有 $r$ 个互异标签，因子为下降阶乘 $(H)_r=H(H-1)\cdots(H-r+1)$，其次数不超过所用的出现次数。每次出现原费用至少 $\tau^l q^{n-1}>\tau^j$，足够支付新变量的费用。不同来源的新增过程相互独立。
* 这一多项式只需在所用的整数节点和零点取到相应均值。对同一组节点同时执行移动与随机添加，等价于在原始计数上加各层的确定增量和各批独立新增标签的计数。因此没有依赖移动量的抽样分母。

由 (16)，所得多项式的每个单项式必有某个方向上的次数小于该方向的节点数。对各方向作用“零点取值减去由节点插值的取值”，这些算子的乘积为零。展开，将全零取值的一项单独移出。原来的 $|P|$ 因而至多为各非空移动组合下 $|P|$ 的平均，分别乘以插值系数绝对值之积，再求和。

### 6.3 逆向概率核与求和

在一层中固定非空移动方向子集和正整数节点，合称方案 $\sigma$。若该局部类型表选定了这些方向且这些节点可用，令 $C_\sigma(y,m')$ 为相应系数绝对值的乘积，否则为零。层的选取及节点可全部按本层数据决定，遇到并列按固定顺序取舍。即使起点不是坏点，也可这样定义。

设 $\pi$ 为原计数律。给定上游各层后，给本层乘权 $C_\sigma$，再实施确定增量 $d=\sum h_i v_i$ 与第 6.2 节的随机添加。在目标表 $y+d$ 处，相对 $\pi$ 的密度为
$$
 C_\sigma(y,m')\frac{P_{m'}(y)}{P_{m'}(y+d)}.                              \tag{17}
$$
无合法原像时取零。事实上目标表唯一决定此层的原表，而给定原表的下游记录由 $y_*$ 个独立标签生成。补入 $d_*$ 个独立标签恰好给出目标表所需的条件分布。这个恒等式已经对下游所有原像求了和。

以 $R_{j,\sigma}$ 表示 (17) 的上确界。按 (13) 只需对局部可用表取 $\exp(-cV_j)$ 的上确界。若 $x_{j+1}\le2$，节点均不超过 $C\lambda\tau^{-j-1}$。若 $x_{j+1}>2$，则因 $x_j<1$ 有 $\Delta_j\ge d_0>1/2$，节点均不超过 $CV_j$。方向表的大小固定，最大节点不超过 $H_1$ 的方案数至多 $C(1+H_1)^C$。第二种情形可抽出按最大节点指数衰减的因子求和。故
$$
 \sum_\sigma R_{j,\sigma}
 \le C(1+\lambda\tau^{-j-1})^C e^{-c'b_1\lambda(1+j)^2},
 \qquad \sum_{j,\sigma}R_{j,\sigma}=O(e^{-c''\lambda}).
$$

对第 6.2 节末的不等式在坏点上积分。右侧非负，可扩大为所有起点及所有非空方案组合。按层号递增作乘权和转移，因为先前操作不改变此后要读的局部表。每个正算子按 (17) 把受 $A\pi$ 支配的测度变成受 $AR_{j,\sigma}\pi$ 支配的测度。于是一并得到

$$
 \mathbb E_\pi[1_{\{N_0=0\}}|P|]\le
 \left(\prod_{j=0}^{J-1}\Big(1+\sum_\sigma R_{j,\sigma}\Big)-1\right)
 \mathbb E_\pi|P|\le \eta_1\mathbb E_\pi|P|,\quad \eta_1=O(e^{-c''\lambda}).     \tag{18}
$$

### 6.4 从绝对值估计到正测度

设 $G=\{N_0\ge1\}$。由 (18)，映射 $P|_G\mapsto\mathbb E_\pi[1_{G^c}P]$ 是 $L^1(G,\pi)$ 一个子空间上的良定义实线性泛函，范数至多 $\eta_1/(1-\eta_1)$。由有限维 Hahn–Banach 定理，存在实函数 $g$，$\|g\|_\infty\le\eta_1/(1-\eta_1)$ 且 $\mathbb E_\pi[1_G gP]=\mathbb E_\pi[1_{G^c}P]$。于是密度 $1_G(1+g)$ 非负，保持全部指定矩，常数矩保证总质量为一。这就证明了第 4 节的引理。


## 7. 细层费用的极限

第 4 节的 $\mathcal L$ 满足
$$
 \lim_{\substack{q\uparrow1\\q\in\mathbb Q}}\quad
 \lim_{n\to\infty}\frac{\mathcal L}{n\log(1/q)}=e^{-\gamma}.                \tag{19}
$$

事实上 $\tau h_S^2=q^{n-|S|}(1-q)^{|S|}$。取独立的 $B_i\sim{\rm Bernoulli}(1-q)$，置 $U=\sum_{i=0}^{n-1}q^i B_i$。则 $\mathcal L$ 是在 $U>0$ 上 $1/\min(1,U)$ 的未归一化期望。去掉分母中的截断，误差至多一。按首个被选位置求和，

$$
 \mathcal L=(1-q)\sum_{l=0}^{n-1}\mathbb E(1+\sum_{i=1}^l q^i B_i)^{-1}+O(1)
          =n(1-q)A(q)+O(1),
$$

其中 $A(q)=\mathbb E(1+\sum_{i\ge1}q^i B_i)^{-1}$。后一误差由尾部均值 $q^{l+1}$ 求和得到。Laplace 积分给出

$$
 A(q)=\int_0^\infty e^{-t}
 \prod_{i\ge1}\big(1-(1-q)(1-e^{-t q^i})\big)\,dt.
$$

对固定 $t$，乘积的对数趋于 $\int_0^1(e^{-t x}-1)dx/x$。这是步长 $\log(1/q)$ 的 Riemann 和，二阶误差至多 $O((1-q)^2\sum_i t q^i)=o(1)$。设此极限的指数为 $F(t)$。支配收敛以及 $(tF(t))'=e^{-t}F(t)$ 给出
$$
 \lim_{q\uparrow1}A(q)=\lim_{t\to\infty}tF(t)=e^{-\gamma}.
$$
最后一个等式可在正整数 $t$ 上与 $\sum_{i=1}^t1/i=\int_0^1(1-(1-x)^t)dx/x$ 比较。差的积分在 $x\le1/2$ 用 $O(tx^2 e^{-tx})$ 控制分子，在其余区间指数小。于是 (19) 成立。若只记录整个大层通过与否，就不再有上式中的随机分母。

## 8. 从素数余类到有限层

### 8.1 选择参数

同时处理第 1 节的附加测试，主定理取 $s=0$。只需证明 $0<\varepsilon<1$ 的情形。取
$$
 J=\left\lfloor\frac{(2-\varepsilon/2)K}{(\alpha+\beta s)n\log(1/q)}\right\rfloor,
 \qquad Q=q\big(1+(nJ)^{-2}\big),\qquad
 z_i=X^{\beta Q^i}\quad(0\le i\le nJ).
$$
用 (19) 先取有理 $q$ 充分接近一，再取 $n$ 充分大，二者在 $K\to\infty$ 前固定。故对大 $K$，$q<Q<1$ 且 $(Q/q)^{nJ}=1+o_K(1)$。以下始终先固定这些参数再令 $X\to\infty$。

先揭示所有 $p\le z_{nJ}$ 的余类。以 $M$ 表示尚存位置数。对任意固定小正数 $\delta>0$，除了一支总概率至多
$$
 \exp(-c_\delta K Q^{-nJ})+o_X(1)
$$
的例外，有
$$
 M\ge (1-\delta)\frac{K e^{-\gamma}}{\beta Q^{nJ}}.                      \tag{20}
$$

为证此式，令 $L_0=(\log X)^4$，$T$ 为通过至 $L_0$ 的位置数。则 $\mathbb E T=m\prod_{p\le L_0}(1-1/p)\to\infty$，且 $T/\mathbb E T\to1$ 依概率成立。以下给出这个二阶矩的细节。对两个不同位置，联合通过概率除以单个通过概率的平方，等于对 $p\le L_0$ 的局部比的乘积。在 $p$ 整除位置差时局部比是 $1+1/(p-1)$，否则是 $1-1/(p-1)^2$。截到固定 $y$ 后，平均比趋于一，因为两位置在固定周期上渐近独立均匀。截断乘积最多为 $O(\log y)$。对 $p>y$，忽略小于一的因子，展开余下乘积并按平方自由 $d>1$ 求和。模 $d$ 相同的不同位置对比例至多 $2/d$，故尾乘积超过一的正部均值至多
$$
 2\left(\prod_{p>y}(1+1/(p(p-1)))-1\right)=O(1/y).
$$
取 $y\to\infty$，再计入对角项 $1/\mathbb E T$，即得所需方差界。

对 $L_0<p\le z_{nJ}$ 有 $p>m$。每个素数至多击中一个标签，命中向量与独立 Bernoulli$(1/p)$ 向量的全变差至多 $O(m^2/p^2)$，这可按零次、一次和多次命中分别比较。累加后是 $o_X(1)$。在独立模型中，给定 $T$ 后的 $M$ 为二项分布，均值为 $T\prod_{L_0<p\le z_{nJ}}(1-1/p)$。由上面的集中性、Mertens 及二项下尾估计，得到 (20)。全变差近似仅用于评估例外概率，下面的矩匹配不使用近似。

### 8.2 每个素数先分给一个位置

若 (20) 失败，保留原律。否则固定这些小素数数据。对每个 $p>z_{nJ}$（始终限于 $p\le z$），独立预分配一个在 $M$ 个活跃标签中均匀的标签 $b_p$。再独立以概率 $M/p$ 令 $R_p=-b_p\bmod p$，否则在未被活跃标签占用的 $p-M$ 个余类中均匀抽取。平均掉预分配后，这正是原来的均匀乘积律，因为 $p>m$。

把 $z_{i+1}<p\le z_i$ 称作细层 $i$。给定预分配，标签 $b$ 在这一层不中的概率为
$$
 q_{i,b}=\prod_{\substack{z_{i+1}<p\le z_i\\ b_p=b}}(1-M/p).
$$
在预分配的随机性下，
$$
 \mathbb E[-\log q_{i,b}]=\sum_{z_{i+1}<p\le z_i}\frac1p+O(M/z_{nJ})
   =-\log Q+o_X(1),\qquad
 \operatorname{Var}[-\log q_{i,b}]\ll M/z_{nJ}.
$$
因 $Q>q$ 且 $MnJ=O_K(\log X)$，同时满足所有 $q_{i,b}\ge q$ 的概率为 $1-o_X(1)$。不满足时也保留原律。以上各处的 $o_X(1)$ 可以依赖所有已固定参数。

现在固定合格的预分配。对每个细层和标签，独立补一枚成功概率为 $q/q_{i,b}$ 的硬币。记该位为一当且仅当本层不中且硬币成功。给定预分配，这些位相互独立，成功概率均为 $q$。把 $i=jn+l,\ 0\le l<n$ 的位组成大层 $j$。按大层从 $J-1$ 到零依次处理，形成第 4 节的计数。任一全部通过的标签都真实地避开了本模型的所有被删余类。

### 8.3 为什么匹配的确实是全部允许测试

固定小素数数据及预分配。若一个素数分给 $b$，则它只可能击中这个活跃标签。因此读取 $R_p$ 只需读一个标签的一个细层的细节。读取 $I_b(v)$ 至多需要一个标签的全部细层细节。未进入这 $M$ 个标签的原始位置，其所有 $I_b(v)$ 已由小素数数据确定。

任一允许测试在给定分支中可先展开为逐标签、逐细层函数的乘积的线性组合。给定全部二进制位后，各细层和标签的细节独立。取条件均值后，每个因子是所读各位的函数。即使读取了同一标签同一细层的几个素数，也只需该位一次。对单个标签，记此乘积为 $\prod_j F_j(a_j)$，$a_j$ 是该标签在大层 $j$ 的类型。没有读取的大层取 $F_j=1$。这里只在本小节使用这些局部函数名。记 $m_j=\mathbb E F_j,\ f_j=F_j(*)$。只保留单标签路径直到首次未通过的大层，未参加的层重新按原始分布平均，则条件均值为

$$
 \prod_j m_j+
 \sum_j\left(\prod_{l>j}f_l\right)\left(\prod_{l<j}m_l\right)
 1_{\{\text{到达层 }j\}}\,(F_j(a_j)-m_j).                              \tag{21}
$$

这由逐层揭示后对相邻条件均值之差求和得到。给定每个标签各自的停止路径后，不同标签的剩余数据仍相互独立。所有计数都是这些路径的函数，故可先乘各标签的条件均值，再对给定计数的路径分配取平均。展开中心化的 $F_j$，只出现由已读位组成的非空 $H_S$。每个原始单标签项 $1_{\{\text{到达层 }j\}}H_S(a_j)$ 计费 $\tau^j c_S$。读到 $p$ 且 $i=jn+l$ 时
$$
 \log p/\log X > \beta Q^{jn+l+1}\ge \beta q\,\tau^j q^l.
$$
所以原始费用之和至多 $\alpha/(\beta q)+s$，其中每个额外的幸存测试可一次支付其标签的费用一。

还需对标签名求条件均值。给定所有计数 $Y$，每个失败类型的数目和最后的全通过数目已知。由标签的交换性，完整的停止路径按其重数均匀分给标签。对一组互异指定标签的乘积，可以对所有互异取法求和再除以下降阶乘 $(M)_l$，$l$ 为指定标签数。用容斥去掉互异条件后，每项是若干个“同一标签上若干因子的乘积，再对标签求和”的乘积。下面核对这种合并不会超支。

若被合并的因子来自不同层，只需保留编号最小的层 $j$，因为到达它的标签在所有编号更大的层必为全通过。若同在层 $j$，展开 $H_S$ 的乘积只需各集合并集里的位。非空项对标签求和成为 $C_{j,S'}$，由截断费用的次可加性，费用至多原和。常数项乘到达数 $N_{j+1}$，按 (10) 其费用至多 $\tau^{j+1}$，也小于本层任一非空项的费用。这就证明给定计数的条件均值为预算至多 $\alpha/(\beta q)+s$ 的多项式。

### 8.4 应用引理

给定 (20)，$\lambda=M\tau^J\ge(1-\delta-o_K(1))K e^{-\gamma}/\beta$。可以选取参数使
$$
 \frac{\alpha}{\beta q}+s
 < \frac{(2-\epsilon)\lambda}{J\mathcal L}.
$$
具体地，右侧的下界在 $K$ 大时至少为
$$
 \frac{(2-\epsilon)(1-\delta-o_K(1))}{2-\varepsilon/2}
 \frac{\alpha+\beta s}{\beta}
 \frac{e^{-\gamma} n\log(1/q)}{\mathcal L}.
$$
先令 $\epsilon,\delta$ 远小于 $\varepsilon$，再按 (19) 依次选 $q,n$，便有严格余量。第 4 节的引理可以在每个合格分支上同时保持所有测试，并使至少一个标签通过到底。最后遗忘预分配和辅助硬币，所得律仍精确匹配所有测试，且密度上界保留。空区间只能来自保留原律的例外分支。因此
$$
 \nu(E)\le\exp(-c_\delta K Q^{-nJ})+o_X(1).
$$
由于 $nJ\log(1/Q)=(2-\varepsilon/2)K/(\alpha+\beta s)+O_{q,n}(1)$，先取 $K$ 充分大，随后把 $X$ 取得充分大以吸收余项，即得 (1) 右侧及变体。

## 9. 如何使用这两个界

第 3.3 节给出的逐点下界只用允许的线性组合。反过来，若某个允许的线性组合 $P$ 在每个余类向量上都满足 $P\le1_E$，则 $\mathbb E_\mu P=\mathbb E_\nu P\le\nu(E)$，第 8 节构造的律就给出对它的限制。这个限制不要求 $P$ 是平方权，也不限制组合中有多少项。

绕开该限制可能用到完整周期上不成立的算术约束，或费用更大的联合统计。特别地，实际整数上各个筛截止之间可能有额外的确定关系。这里没有排除使用这类信息的论证。


## 附录　小参数复核

下面的 Python 3.10+ 程序只用标准库，在 $q=1/2,\ n=2,\ J=2$ 上核对两处有限恒等式。第一个检查把位的费用乘八，以基函数的正交展开验证 (21) 及同标签合并的费用上界。低两位是最后参加的层。第二个检查取入数九，沿三个整数方向各移动零到两步，对每个合法的起点和移动组合枚举下游原像，核对 (17) 在不乘权时的因子。这里类型均匀，枚举时分母中的四的幂相消。检查不代替插值渐近或定理的证明。

```python
"""Exact small checks for the stopped path basis and reverse kernel."""
from fractions import Fraction as F
from itertools import product
from math import factorial
from collections import defaultdict

# The low two bits belong to the last block. 0..2 mean early failure.
paths = [[4*i+j for j in range(4)] for i in range(3)] + [[12+j] for j in range(4)]
mass = [F(len(a),16) for a in paths]
def sign(x,s):
    return (-1)**((s & ~x).bit_count())

def stop(s):
    return tuple(F(sum(sign(x,s) for x in a),len(a)) for a in paths)

def dot(x,y):
    return sum(p*u*v for p,u,v in zip(mass,x,y))

basis = [stop(s) for s in (0,1,2,3,4,8,12)]
cost = [0,8,4,8,2,1,2]
def check(x,d):
    c = [dot(x,b)/dot(b,b) for b in basis]
    assert all(v==0 or w<=d for v,w in zip(c,cost))
    assert all(sum(v*t for v,t in zip(c,row))==u for row,u in zip(zip(*basis),x))
for s in range(16):
    check(stop(s),sum(w for i,w in enumerate((8,4,2,1)) if s>>i&1))
for i,x in enumerate(basis):
    for j,y in enumerate(basis):
        check([a*b for a,b in zip(x,y)],cost[i]+cost[j])
print("basis: 16 Walsh tests, 49 products OK")

def types(n):
    for a in range(n+1):
        for b in range(n-a+1):
            for c in range(n-a-b+1):
                yield (a,b,c,n-a-b-c)
def ways(u):
    t = factorial(sum(u))
    for x in u:
        t //= factorial(x)
    return t
def plus(u,v):
    return tuple(a+b for a,b in zip(u,v))

cases = 0
for step in product(range(3),repeat=3):
    if not any(step):
        continue
    d = tuple(sum(h*sign(a,s) for s,h in enumerate(step,1)) for a in range(4))
    for y in types(9):
        new = plus(y,d)
        if min(new)<0:
            continue
        after = defaultdict(int)
        for u in types(y[-1]):
            for v in types(d[-1]):
                after[plus(u,v)] += ways(y)*ways(u)*ways(v)
        for w in types(new[-1]):
            assert F(after[w],ways(new)*ways(w)) == F(ways(y),ways(new))
            cases += 1
print("reverse kernel:",cases,"target tables OK")
```

运行得到

```text
basis: 16 Walsh tests, 49 products OK
reverse kernel: 82222 target tables OK
```
