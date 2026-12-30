# 相邻维删点筛的四阶矩损失和所需维数

**结果。** 对固定单纯形支撑、满足一个二次删点条件的除数和，本文同时求出最小四阶矩比的对数与最小核维数的量级。它们同阶，且同一族光滑核同时达到两个上界。由此可判断，若只优化这族核，再用四阶矩和 Cauchy 不等式去掉平方权，所得比例下界仍有双指数损失。

这是纸面推导，未作 Lean 形式化。在删点估计给出严格正余量时，它提供保留加权质量的充分条件。下述下界只约束这个变分问题，未给真实未加权事件的概率设上界。

## 1. 定义和结论

背景为 [Ding、Li 与 Zhang 的相邻维消去法](https://arxiv.org/abs/2612.11137)。采用 [Aquila 的定量论文](https://hexagonmath.org/pdf/2612.00379v2) 第 2–4 节的记号和矩计算，后文以 A 指该文。所有对数均为自然对数。

固定 $0<\rho\le 1/32$ 和 $\tau>0$。考虑实对称核族 $f=(f_j)_{j\ge0}$，其中 $f_0$ 是标量，正维的 $f_j$ 为光滑函数，紧支于

$$
 t_i>0,\qquad \sum_{i=1}^j t_i<\rho .
$$

非零核只有有限多个。记 $k(f)=\max\{j:f_j\ne0\}$。在零维采用通常的标量约定。置

$$
 Tf_{j+1}(\mathbf u)=\int_0^\infty f_{j+1}(\mathbf u,t)\,dt,\qquad
 w=\sum_{j\ge0}\frac{\lambda^j}{j!}\|f_j\|_2^2,\qquad
 v=\lambda\sum_{j\ge0}\frac{\lambda^j}{j!}\|f_j+Tf_{j+1}\|_2^2 .
$$

这里 $\lambda>0$。称 $w>0$ 且 $v\le\tau w$ 的族为可用族。例如 A 引理 4 用一个固定的常数 $c_G>0$，若 $c_G v<w$，则删点后仍保留正的平方权质量。为留出固定余量，可取 $0<\tau<1/c_G$。本文的变分问题也研究一般的 $\tau$，等号 $c_G v=w$ 本身不保证正余量。

### 除数和及极限

令 $H$ 为趋于无穷的整数，定义

$$
 u=(\log H)/32,\qquad W=\prod_{p\le u}p,\qquad h=\frac{W}{\varphi(W)\log H}.
$$

取 $H$ 个连续整数中的一个模 $W$ 余类 $a_0$。取互异整数平移的集合 $\mathcal S$，每个 $s\in\mathcal S$ 满足 $\gcd(a_0+s,W)=1$。设其直径至多 $H^A$，$A>0$ 固定，且 $m=|\mathcal S|$ 满足 $mh\to\lambda$。写

$$
 F_j(\mathbf y)=\int_{t_i\ge y_i\;(1\le i\le j)} f_j(\mathbf t)\,d\mathbf t,\qquad F_0=f_0 .
$$

从该余类在区间内的点均匀取 $n$，令

$$
 Z=\sum_{U\subseteq\mathcal S}\;
 \sum_{\substack{d_s\ge 1,\ d_s\mid n+s\\s\in U}}
 \left(\prod_{s\in U}\mu(d_s)\right)
 F_{|U|}\left(\left(\frac{\log d_s}{\log H}\right)_{s\in U}\right).
$$

每个子集只取一次。由支撑条件，即使遇到 $n+s=0$ 也只需求有限和。先固定 $\lambda,f$ 再令 $H\to\infty$。由 A 引理 3，$\mathbb E Z^2\to w$，且

$$
 M(f,\lambda)=\lim_{H\to\infty}\frac{\mathbb E Z^4}{(\mathbb E Z^2)^2}
$$

存在，与区间位置及具体平移无关。用均匀概率代替 A 的 $W/H$ 归一权只差 $1+o(1)$ 倍。

**定理。** 令

$$
 r=\lambda/\rho,\qquad a=\sqrt{\tau/\rho},\qquad D=(\sqrt r-a)^2,\qquad M_0=e^D .
$$

当 $r$ 充分大时，存在依赖于 $\rho,\tau$ 的 $c,C>0$，使得

- 对每个可用族，$k(f)\ge c M_0$ 且 $\log M(f,\lambda)\ge c M_0$。
- 有可用族同时满足 $k(f)\le C M_0$ 和 $\log M(f,\lambda)\le C M_0$，且 $v<\tau w$。

因而在可用族中取下确界，两次对数后的四阶矩损失是 $D+O_{\rho,\tau}(1)$。允许每个 $\lambda$ 选择自己的核族，本文没有使用随 $H$ 变动的维数或核的一致矩渐近式。

## 2. 两个预备事实

### 维数的下界

采用 [Polymath8b 的变分上界方法](https://arxiv.org/abs/1407.4897) 第 6 节。对 $l\ge1$，固定除第 $i$ 个外的 $l-1$ 个变量，令 $y=\rho-\sum_{j\ne i}t_j>0$。在 $[0,y]$ 上用权 $y+(l-1)t_i$ 作 Cauchy，其倒数积分为 $\log l/(l-1)$，在 $l=1$ 时取一。对 $i$ 求和时，各权之和恰为 $l\rho$，故

$$
 l\|Tf_l\|_2^2\le \rho\,\frac{l\log l}{l-1}\|f_l\|_2^2 .
$$

由删点条件及加权直和中的反三角不等式，若 $\lambda>\tau$ 则 $k=k(f)\ge1$，且

$$
 (\sqrt\lambda-\sqrt\tau)^2 w
 \le \lambda\sum_{j\ge0}\frac{\lambda^j}{j!}\|Tf_{j+1}\|_2^2
 \le \rho(1+\log k)w .
$$

这给出 $k\ge e^{D-1}$。四阶矩下界需要另一个论证。

### 独立整除模型

对每个坐标 $s$ 和每个 $p>u$ 独立抽取成功率为 $1/p$ 的 Bernoulli 变量。在 $s$ 处只允许所有素因子均大于 $u$ 且在该坐标成功的平方自由除数，始终允许 $1$。在此模型中用同一公式定义 $Z$。后文涉及的附加事件只在本模型使用。

该模型复现算术模型的二阶及四阶极限。为说明理由，固定 A 引理 3 中的一个槽位分拆，$b$ 个不同坐标的槽位集合分别为 $I_1,\ldots,I_b$。在复变量 $z_\alpha=(1+i y_\alpha)/\log H$ 处，独立模型的大素数因子是

$$
 \prod_{j=1}^b\left(1+\sum_{\varnothing\ne E\subseteq I_j}
 (-1)^{|E|}p^{-1-\sum_{\alpha\in E}z_\alpha}\right).
$$

它与 A 引理 3 的比较因子 $B_p$ 之比为 $1+O(p^{-2})$，常数只依赖固定槽位数，估计对频率一致。小素数因子仍为一。按该引理的 Fourier 反演和截尾，每一分拆都给相同的 $h^b(c+o(1))$。每种分拆至多有 $m^b$ 次赋值，且分拆总数在取极限时固定。由此可在独立模型计算 $M(f,\lambda)$。在那里对任意固定有限支撑也可使用该矩计算，因为无需把同余计数替换成完整密度。特别地，极限矩在固定各维数和紧支撑时关于核的光滑拓扑连续，这也可从 A 引理 3 的 Fourier 积分及第 6 节的多项式频率界直接得到。

## 3. 四阶矩下界

### 在一个坐标上删点

给定 $0<\theta<\rho$，令 $E_s$ 表示在坐标 $s$ 处没有 $u<p\le H^\theta$ 的素数成功。计数 $X=\sum_s 1_{E_s}$ 为二项变量。由 Mertens 乘积公式，记 Euler 常数为 $\gamma$，有

$$
 p_H=\Pr(E_s)\sim e^{-\gamma}h/\theta,\qquad
 \mu_H=m p_H\longrightarrow\mu_* = e^{-\gamma}\lambda/\theta .
$$

令 $Z_s$ 为删去坐标 $s$ 后以 $f_j+Tf_{j+1}$ 为核的除数和。取光滑 $0\le g\le1$，在 $[0,\theta/2]$ 上为零，在 $[\theta,\infty)$ 上为一。令 $B_s$ 为删去 $s$ 后以 $\int g(t) f_{j+1}(\cdot,t)\,dt$ 为核的除数和。令 $D_s(g)$ 只包含原来含有 $s$ 的项，在取累积积分之前把核乘以 $g(t_s)$。则在 $E_s$ 上，

$$
 Z=Z_s-B_s+D_s(g). \tag{2}
$$

因为含 $1-g$ 的部分在该坐标上只允许除数 $1$。$Z_s,B_s$ 都与 $E_s$ 独立。写 $p_j=\lambda^j/j!$。二阶矩公式给出

$$
 \lim\mathbb E Z_s^2=v/\lambda,\qquad
 \lim\mathbb E B_s^2=\sum_{j\ge0}p_j\int\left|\int g(t)f_{j+1}(\mathbf u,t)\,dt\right|^2d\mathbf u,
$$

$$
 \lim\sum_s\mathbb E |D_s(g)|^2
 =\lambda\sum_{j\ge0}p_j\int |g(t) f_{j+1}(\mathbf u,t)|^2\,d\mathbf u\,dt .          \tag{3}
$$

最后一式中，不同子集出现单独的槽位，该主项因相应变量在零点处的核为零而消失。相同子集按各坐标配对积分，标记 $s$ 后计数因子为 $m\binom{m-1}{j}h^{j+1}\to\lambda p_j$。

### 用剩余支撑长度估计尾项

令 $L=\log(\rho/\theta)$ 充分大。对固定的 $\mathbf u$ 写 $y=\rho-\sum u_i$，只考虑 $y\ge\theta/2$。在 $[\theta/2,y]$ 上用权

$$
 b(t)=(t-\theta/4)(1-t/(2\rho)),\qquad
 B(y)=L+\log(y/\rho+e^{-L/2})+\log 16.
$$

有 $B(y)\ge L/2$，且倒数权的积分至多为 $B(y)$。事实上，$1/b(t)$ 等于 $1/(t-\theta/4)$ 加 $t/((t-\theta/4)(2\rho-t))$。也可直接积分，得到

$$
 \int_{\theta/2}^y \frac{dt}{b(t)}
 =\frac{1}{1-\theta/(8\rho)}\log\left(
 \frac{y-\theta/4}{\theta/4}\frac{2\rho-\theta/2}{2\rho-y}\right)
 \le \log(8y/\theta)+O(Le^{-L})\le B(y).
$$

因此 (3) 之前的 $B_s$ 二阶矩公式中的内积分平方至多为 $B(y)\int_{\theta/2}^y b(t)|f_{j+1}|^2\,dt$。

设 $P_H=\mu_H^{-1}\sum_s\mathbb E[1_{E_s}|B_s-D_s(g)|^2]$。以 $1+128/L$ 及 $1+L/128$ 分别控制平方差中的两项。第一项可用独立性，第二项直接去掉指标。按 (3)，第二项在 $t\ge\theta/2$ 上的系数至多为 $(1+L/128)e^\gamma\theta$。对充分大 $L$，它至多为

$$
 (1+128/L) B(y)\,(\theta/4)(1-t/(2\rho)).
$$

两项合并恰可将 $t-\theta/4$ 放回 $t$，于是

$$
 \limsup P_H\le(1+128/L)
 \sum_{j\ge0}p_j\int B(y)t(1-t/(2\rho))|f_{j+1}(\mathbf u,t)|^2\,d\mathbf u\,dt.       \tag{4}
$$

此处已用非负性把积分延长到整个支撑。下面说明为什么保留 $y$ 能额外省出 $\log L$。

对任一支撑点，记 $x_i=t_i/\rho,\ S=\sum_i x_i,\ R=1-S,\ V=\sum_i x_i^2$。平均标记坐标后要估计的量为

$$
 \sum_i x_i(1-x_i/2) B(\rho(R+x_i))
 \le S L-\tfrac14 L V+S\log(R+V/S+e^{-L/2})+O(1).                         \tag{5}
$$

这是用 $B\ge L/2$ 控制二次项，再以 $x_i/S$ 为权用 Jensen。若 $S\le1/2$，右端至多 $L/2+O(1)$。否则置 $z=R+V+e^{-L/2}$，有 $R+V/S+e^{-L/2}\le2z$，且 $S\log z\le\log z+O(1)$，因为 $R\le z$。故 (5) 至多为

$$
 L-Lz/4+\log z+O(1)\le L-\log L+O(1).
$$

利用对称性和 $\lambda p_j=(j+1)p_{j+1}$，(4) 遂给

$$
 \limsup P_H\le \frac{w}{r}(L-\log L+C_1)
$$

其中 $C_1$ 为绝对常数。对 (2) 在带有权 $1_{E_s}$ 的坐标直和上用三角不等式，得到

$$
 \limsup\left(\frac{\mathbb E[Z^2 X]}{\mu_H\mathbb E Z^2}\right)^{1/2}
 \le \frac{a+\sqrt{L-\log L+C_1}}{\sqrt r}.                               \tag{6}
$$

### 把均值亏损转成四阶矩

取 $L=D+\log r-C_2$，$C_2$ 是足够大的固定常数。因为 $L/r\to1$，有 $L-\log L+C_1\le D-4$。故 (6) 右侧至多为 $1-2/r$。固定充分大的 $r$，再取 $H$ 充分大，在概率密度 $Z^2/\mathbb E Z^2$ 下有 $\mathbb E_{\rm weighted}X\le(1-1/r)\mu_H$。

由 Markov，事件 $X\le(1-1/(2r))\mu_H$ 的加权概率至少为 $1/(2r)$。在未加权的独立模型中，Chernoff 界给其概率至多为 $\exp(-\mu_H/(8r^2))$。对加权概率应用 Cauchy 后令 $H\to\infty$，得到

$$
 M(f,\lambda)\ge \frac{\exp(\mu_* /(8r^2))}{4r^2},\qquad
 \mu_*=e^{-\gamma-C_2}r^2 M_0 .
$$

这就是所需下界。用到的二项分布仅属于辅助模型。转回算术平均时只传递无条件二阶和四阶矩。

## 4. 构造同时达到两种上界的核

构造从带相反符号的乘积核开始。用总支撑的光滑截断控制删点范数，再把每个变量按尺度分组，分别限制各组的变量数。后一限制用于控制四阶矩。

### 单变量核和总支撑

沿用 $D,M_0$。另取

$$
 q=1-a/\sqrt r+1/r,\qquad L'=D+12,\qquad
 \Delta=\rho/r,\qquad b=c_0\Delta,\qquad s_*=b e^{-L'} ,
$$

其中 $c_0>0$ 为稍后固定的充分小常数。$r$ 充分大时有 $0<q<1$。取 $0\le\phi\le1$ 光滑，在 $[s_*,b]$ 恒为一，支撑在 $[s_*/2,2b]$，两端由固定形状缩放。令

$$
 A_0=\int_0^\infty\phi(t)\,\frac{dt}{t}\in[L',L'+\log4],\qquad
 G(t)=\frac{q\phi(t)}{A_0t},\qquad \int_0^\infty G(t)\,dt=q .
$$

取 $0\le\chi\le1$ 光滑紧支，等于一于 $[0,\rho-2\Delta]$，在 $[\rho-\Delta,\infty)$ 为零，且 $\|\chi'\|_\infty\le C_3/\Delta$，其中 $C_3$ 为固定常数。第 5 节会规定更具体的平滑方式，首导上界不变。先考虑

$$
 f^o_j(\mathbf t)=(-1)^j\chi\left(\sum_i t_i\right)\prod_i G(t_i).
$$

设 $\Pi$ 为强度 $\lambda G(t)^2\,dt$ 的 Poisson 点过程，$S$ 为其各点之和，$P_0=\exp(\lambda\int G^2)$。按点数展开指数级数，并利用 Poisson 和的均值与方差，得到

$$
 w^o=P_0\,\mathbb E \chi(S)^2,\qquad
 \mathbb E S=\lambda\int tG^2\le\rho\frac{D+3}{D+12}\le\rho-8\Delta,\qquad
 \operatorname{Var} S=\lambda\int t^2G^2\le 8c_0\Delta^2 .
$$

这里 $r q^2\le D+3$，且 $L'/r\to1$。取 $c_0$ 足够小，由 Chebyshev 得 $w^o\ge 3P_0/4$。又有

$$
 \left|\int G(t)\big(\chi(x)-\chi(x+t)\big)\,dt\right|
 \le \frac{C_3}{\Delta}\int tG(t)\,dt\le\frac{4 C_3 c_0}{r}\qquad (x\ge0).           \tag{7}
$$

固定 $c_0$ 使 $4C_3 c_0\le1/10$。

### 各尺度的变量数

将 $G$ 分解成有限个非负光滑项 $G_i$，$0\le i\le I=\lceil\log_2(b/s_*)\rceil$。写 $s_i=2^i s_*$。可取固定形状的二进单位分解，在两端合并有限项，使 $G_i$ 支撑在 $[s_i/4,4s_i]$，且对每个固定的 $d\ge0$ 有

$$
 \sup_i\|L's_i G_i(s_i\,\cdot)\|_{C^d}=O_d(1).
$$

给每个变量一个标签 $i$，按 $G=\sum_i G_i$ 展开乘积。对每个标签规定上限

$$
 k_i=\left\lceil C_4 M_0(i+1)^2 2^{-i}\right\rceil .
$$

仅保留每个标签出现次数不超过 $k_i$ 的赋值，记所得乘积之和为 $Q_j(\mathbf t)$，约定 $Q_0=1$。最终取

$$
 f_j=(-1)^j\chi\left(\sum_i t_i\right) Q_j(\mathbf t).
$$

这是对称核，$f_0=1$，且 $k(f)\le\sum_i k_i=O(M_0)$。

在点 $t$ 处独立按概率 $G_i(t)/G(t)$ 给 $\Pi$ 的点加标签，$G=0$ 处的约定无关紧要。第 $i$ 组点数为 Poisson 变量，均值

$$
 \lambda\int G_i G\le \frac{C\lambda}{(L')^2s_i}\le C' M_0\,2^{-i}.
$$

取 $C_4$ 足够大，使 $k_i$ 至少为该均值的四倍。因为 $2^I\le2e^{12}M_0$ 且 $I\asymp r$，各 $k_i$ 一致地至少为常数倍的 $r^2$。这一点可分 $i\le I/2$ 和 $i>I/2$ 查看。故任一组点数达到上限的概率总计为 $O(e^{-c_5 r^2})$。

给定所有点以后，$Q_j/\prod G(t_l)$ 是各组点数都不超限的条件概率。亏损在 $[0,1]$ 内，平方至多为自身。以 $\|\cdot\|_\lambda^2=\sum_j p_j\|\cdot\|_2^2$ 记加权直和范数，因而

$$
 \|f-f^o\|_\lambda^2\le P_0 O(e^{-c_5 r^2}),\qquad
 \|T(f-f^o)\|_\lambda^2\le P_0 O(e^{-c_5 r^2}).
$$

第二个不等式中 $T$ 按相邻维作用。因为再添一个变量才会被截去的赋值，在原来的点中已经至少有一组达到上限，积分新变量最多给出因子 $\int G=q<1$。

于是 $w\ge P_0/2$。由 (7)，$\|Tf^o+q f^o\|_\lambda\le\sqrt{P_0}/(10r)$。转到最终的 $f$ 得

$$
 \sqrt{v/(\lambda w)}
 \le 1-q+\frac{\|Tf+q f\|_\lambda}{\sqrt w}
 \le 1-q+\frac1{2r}<\frac a{\sqrt r}.
$$

这说明删点条件成立。

## 5. 第四矩的上界

以下计算在独立模型中进行。每个固定 $r$ 下，核、各尺度和所有标签上限都已经固定。只需证明极限第四矩至多 $\exp(CM_0)$，因为 $w\ge f_0^2=1$。

### 单个坐标

令 $Y_{i,\xi}$ 表示单坐标上以 $e^{i\xi t}G_i(t)$ 为核的除数和，仍先对核作累积积分再取 Möbius 加权和。存在固定整数 $B$ 使得对 $l=2,3,4$，

$$
 \limsup_{H\to\infty} h^{-1}\mathbb E |Y_{i,\xi}|^l
 \le \frac{C (1+|\xi|s_i)^B}{s_i(L')^l}.                                \tag{8}
$$

将该坐标的尺度 $\log H$ 换成 $s_i\log H$，则单坐标矩的因子 $h$ 换为 $h/s_i$，新核为 $s_i e^{i\xi s_i x}G_i(s_i x)$。它支撑在 $[1/4,4]$，任一固定 $d$ 阶的导数上界为 $O_d((1+|\xi|s_i)^d/L')$。A 引理 3 的同坐标二、四槽积分给出 (8)。具体地，归一尺度后第 6 节式 (6.4) 的分部积分只需每个变量至十阶的导数，换成固定盒 $[0,4]$ 仅改变常数。乘积取两份原核及两份共轭核即得绝对四次矩，三次绝对矩由二、四次 Cauchy 得到。缩放只用于独立模型的单坐标计算，小素数截点仍是 $u$。比较因子的截断误差趋零，因为对固定 $s_i>0$ 有 $\log u=o(\sqrt{s_i\log H})$。

### 径向截断的频率代价

采用归一化使 $\chi(x)=\int\widehat\chi(\xi)e^{i\xi x}\,d\xi$。在第四矩的四个核中分别作这个展开。每一份中样本的标签数不超过 $k_i$，所以 (8) 的频率损失至多

$$
 \mathcal P(\xi)=\prod_{i=0}^I(1+|\xi|s_i)^{B k_i}.
$$

由 $M_0s_i/\Delta\le C2^i$ 与 $\sum_i(i+1)k_i=O(M_0)$，有固定常数 $C_6,C_7$ 使

$$
 \mathcal P(\xi)\le \exp(C_6 M_0)\max(1,|\xi|\Delta/M_0)^{C_7 M_0}.          \tag{9}
$$

现在指定 $\chi$。先选一个取值于 $[0,1]$、支撑在 $[-2\rho,\rho-5\Delta/4]$ 的光滑函数，在 $[-\rho,\rho-7\Delta/4]$ 恒为一，首导至多 $C_3/\Delta$。将它与 $N=\lceil(C_7+2)M_0\rceil$ 个 $[-\Delta/(8N),\Delta/(8N)]$ 上的均匀概率密度卷积。这保持第 4 节所需的支撑、平台和首导上界。由各均匀密度的 Fourier 变换，

$$
 |\widehat\chi(\xi)|\le C\rho\min(1,8N/(\Delta|\xi|))^N .
$$

在 $|\xi|\le 8N/\Delta$ 和其补集分别积分，结合 (9) 得

$$
 \int |\widehat\chi(\xi)|\mathcal P(\xi)\,d\xi\le \exp(C_8 M_0).              \tag{10}
$$

确实第一段长度 $16N/\Delta$ 的对数为 $O(\log r+D)$，而 $8N/M_0$ 有界。第二段在端点以外至少按幂次 $N-C_7 M_0>1$ 衰减。这里先固定首导常数，随后固定 $c_0,C_4,B,C_7$，最后选 $N$，没有循环依赖。

### 合并所有槽位

对第四矩中的四份除数和，先固定四个频率。一个被用到的坐标对应于非空集合 $J\subseteq\{1,2,3,4\}$，即包含它的各份编号。若 $|J|=1$，单例主项为零，因为所有单坐标核在零点取零。若 $l=|J|\ge2$，给该坐标各份指定标签 $i_j$，由 Hölder 和 (8)，其矩主项除以 $h$ 后的绝对值，去除已在 (9) 计过的频率因子，至多为

$$
 C(L')^{-l}\prod_{j\in J}s_{i_j}^{-1/l}.
$$

频率代价已经在保留标签上限的条件下统一提出。现在忽略上限，对各标签求和，只付

$$
 C (L')^{-l}\left(\sum_{i=0}^I s_i^{-1/l}\right)^l\le \frac{C'}{s_*(L')^l}
$$

的代价。设每种 $J$ 出现 $n_J$ 个坐标，总数 $b'=\sum n_J$。因为原来使用的是无序子集，这些坐标的安排数为 $(m)_{b'}/\prod n_J!$，分子为下降阶乘。乘上 $h^{b'}$ 后极限等于 $\lambda^{b'}/\prod n_J!$。将非负上界延长到所有 $n_J\ge0$ 并求和，得到

$$
 \exp\left(\sum_{J:\,|J|\ge2}\frac{C'\lambda}{s_*(L')^{|J|}}\right)
 \le \exp(C_9 M_0).
$$

最后用 (10) 四次。这证明 $\lim\mathbb E Z^4\le\exp(C_{10}M_0)$。这里 Fourier 展开可在取矩极限后进行。固定 $r$ 时只有有限多个维数、槽位分拆和标签赋值，先用有限区间上的 Riemann 和逼近 Fourier 反演，再扩大区间。乘上固定紧支撑的单坐标核后，此逼近在每个有限阶导数下收敛。第 2 节的连续性和 (10) 分别保证等式和绝对估计。无需对随 $H$ 增长的频率取得算术误差的一致界。

## 6. 使用范围

- 对固定有限个平方的非负组合 $P=\sum_l c_l Z_l^2$，如果只要求 $\sum_l c_l v_l\le\tau\sum_l c_l w_l$ 且总二阶质量非零，同样的下界适用于 $\log(\lim_{H\to\infty}\mathbb E P^2/(\mathbb E P)^2)$ 及最大维数。把各 $\sqrt{c_l}Z_l$ 视为一个向量，直和、能量和二阶估计均可相加，混合四阶矩仍由相同的分拆计算。上界只要一个平方。
- 对某事件 $E$，用 Cauchy 从 $\mathbb E[Z^2 1_E]$ 推得的下界是 $(\mathbb E[Z^2 1_E])^2/\mathbb E Z^4$。即使分子中的加权质量达到全部二阶质量，此下界也至多为 $1/M(f,\lambda)$ 的极限量级。反过来，若删点估计给出固定正比例的保留质量，第 4–5 节的构造在相应的 $\tau$ 下给出匹配量级。其他去权方法仍须另行分析。
