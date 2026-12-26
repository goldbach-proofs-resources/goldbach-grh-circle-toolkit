# 避开一段素因子的数列与平方根附近的除数和

纸面推导，尚未形式化或外审。本稿估计同一列数据在若干不同位移上的相关平方和。只处理靠近平方根的约数，要求数据的支撑避开一个素因子区间。文末附独立的非对角与对角估计。

## 1. 结论

固定 $B>0$。对充分大的整数 $X$ 记 $L=\log X,\ \ell=\log L$，
$$
 D=\sqrt X/L^B,\qquad Z=\exp(\ell^2),\qquad Y=X^{1/4000}.
$$
记 $\mu$ 为 Möbius 函数，$\tau$ 为正约数个数。对整数 $n\ge1$ 令
$$
 c_D(n)=\mu^2(n)\sum_{d\mid n,\ D<d,\ d^2<n}\mu(d).
$$
对 $n\le0$ 取零。设 $f(p)$ 是 $1\le p\le2X$ 上的复数列，$|f(p)|\le1$，一旦 p 有素因子落在 $(Z,Y]$ 就有 $f(p)=0$。**文中 p 是整数变量**。定义
$$
 S(j)=\sum_{1\le p\le 2X} f(p)c_D(j-p).
$$
给定固定 $K>0$，对任意 $J\subseteq[X,2X]\cap\mathbb Z$，$1\le H=|J|\le L^K$，有
$$
 \left(\sum_{j\in J}|S(j)|^2\right)^{1/2}
 \ll_{B,K} X\ell^{15/2}/L.                                          \tag{1}
$$
若另有 $\sum_p |f(p)|^2\le C_0 X/L$，指数 $15/2$ 可改为 $13/2$，常数也可依赖 $C_0$。特别地，对任意固定 $A\ge1$ 和 $\eta>0$，
$$
 \#\{j\in[X,2X]\cap\mathbb Z:|S(j)|>\eta X/L^A\}
 \ll_{A,B,\eta} L^{2A-2}\ell^{15}.                                \tag{2}
$$
加上二范数条件后右边可将 15 改为 13。为证此推论，取 $K>2A$，从超标点中任取至多 $\lfloor L^K\rfloor$ 个套用 (1)，所得个数上界小于 $\lfloor L^K\rfloor$，故对全部超标点适用。(2) 仍允许个别位移有大相关。改变 f 后超标点集合也会改变。

## 2. 公共筛权

先说明如何在包含所有 j 的平方和里使用同一个非负权。设 $s\le L^C$，C 固定。令 $\mathcal D$ 为 $d\le Y$ 的平方自由数，其所有素因子均大于 Z 且不整除 $s\prod_{j\in J}j$。它对取约数封闭，含 1。记
$$
 B_*=\sum_{d\in\mathcal D}1/\varphi(d)\gg L/\ell^2 .
$$
本段 q 只取素数。为见此，将 $\sum_{n\le Y}1/n$ 按禁用素数部分和其余部分的根基 d 分组。给定 d 后，其余部分倒数全和为 $\prod_{q\mid d}1/(q-1)=1/\varphi(d)$。禁用素数部分的倒数和至多 $O(\log Z)=O(\ell^2)$，因为大于 Z 的禁用素数倒数和 $\ll_K L^{K+1}/Z$。小素数乘积界可用 $q^{-1}-q^{-1-1/\log Z}\le(\log q)/(q\log Z)$ 与 $\sum_{q\le Z}(\log q)/q\ll\log Z$ 比较 $\zeta(1+1/\log Z)$，最后的和由 $\sum_{q\le Z}\lfloor Z/q\rfloor\log q\le \log(\lfloor Z\rfloor!)$ 得到。

令 $y_t=\mu(t)/(\varphi(t)B_*)$，取
$$
 \xi_d=d\sum_{d\mid t,\ t\in\mathcal D}\mu(t/d)y_t,\qquad
 W_*(p)=\left(\sum_{d\in\mathcal D,\ d\mid p}\xi_d\right)^2
       =\sum_{r\mid p}\gamma_r .
$$
则 $\xi_1=1,\ |\xi_d|\le d/\varphi(d)\le2$，最后一步用所有素因子均大于 Z。故 $W_*(p)=1$ 在 f 的支撑上成立，且对所有整数非负。$\gamma_r$ 仅在 $r=[d,d']\le X^{1/2000}$ 处非零，$\gamma_1=1$，$|\gamma_r|\le4\tau(r)^2$。求和只取这些有限模数。用 $(d,d')=\sum_{t\mid d,d'}\varphi(t)$ 和 $\sum_{d\in\mathcal D,t\mid d}\xi_d/d=y_t$ 得
$$
 \sum_r\frac{\gamma_r}{r}
 =\sum_{t\in\mathcal D}\varphi(t)y_t^2=1/B_* .
$$

因此
$$
 \|f\|_2^2\le\sum_{1\le p\le2X}W_*(p)
 = 2X/B_*+O\left(\sum_r|\gamma_r|\right)\ll X\ell^2/L .
$$
误差由 $r\le X^{1/2000}$ 和 $\tau(r)=r^{o(1)}$ 即可处理。以下实际证明
$$
 \|(S(j))_{j\in J}\|_2
 \ll_{B,K}\|f\|_2\sqrt{X/L}\,\ell^{13/2}+X/L^2.                       \tag{3}
$$

## 3. 取整与分离

取 $M>K+10$，用 $\mu^2(n)=\sum_{s^2\mid n}\mu(s)$ 截至 $s\le L^C$，$C>2M+10$。单个位移的损失至多
$$
 \sum_{s>L^C}\sum_{v\le 2X/s^2}\tau(s^2v)
 \ll XL\sum_{s>L^C}\frac{\tau(s^2)}{s^2}\ll_M XL^{-M}.
$$
最后一步由 $\tau(s^2)\le\tau_3(s)$ 和 $\sum_s\tau_3(s)/s^{3/2}=\zeta(3/2)^3$，其中 $\tau_3$ 计有序三因子分解。对有贡献的 s、d 两者均平方自由。取 $u=(s,d),\ h=d/u$，则 $u\mid s$，$(h,s)=1$，$[s^2,d]=s^2h$，$\mu(d)=\mu(u)\mu(h)$。因此固定 s、u 后考虑
$$
 \sum_{p=1}^{2X} f(p)\!
 \sum_{\substack{D<uh\le\sqrt{2X}\\(h,s)=1}}
 \mu(h)1_{s^2h\mid j-p}1_{j-p>(uh)^2}.                               \tag{4}
$$

取整数 $W=\lceil X/L^F\rceil$，F 大于 $M+3C+10$。用 $\lfloor j/W\rfloor-\lfloor p/W\rfloor-\lfloor (uh)^2/W\rfloor>0$ 替换 (4) 的严格不等式。若发生变化则 $|j-p-(uh)^2|\le3W$。每个 h 受影响的 p 至多 $1+6W/(s^2 h)$，这里直接计整数，故对所有 $s,u,h$ 总费用 $\ll_M XL^{-M}$。取周期 $P=20\lceil X/W\rceil+20$，差值严格位于 $(-P/2,P/2)$。区间 $[1,\lfloor P/2\rfloor]$ 模 P 的归一化离散 Fourier 系数绝对值和 $\ll 1+\log P\ll_F\ell$，由几何级数得到。

因此只需处理单频，将 h 相位记作 $z_h$，它在 $O(L^F)$ 个区间分别恒定。在两个附录中取大于 F 和 C 的固定指数界定分段和参数。j 相位可并入任意复向量 $\beta_j$，$\sum|\beta_j|^2=1$，p 相位可并入 f 而不改变二范数和支撑。取
$$
 F_s(n)=\sum_{D<uh\le\sqrt{2X},\ (h,s)=1}z_h\mu(h)1_{s^2h\mid n}.
$$
$F_s(0)$ 也按所有 h 整除零处理。
## 4. 平方和与对偶

对每个频率及每个 s、u，由 Cauchy 不等式，只需估计
$$
 \sum_{p\in\mathbb Z} w(p/X)W_*(p)
       \left|\sum_{j\in J}\beta_j F_s(j-p)\right|^2.
$$
w 为固定非负光滑函数，支撑在 $[-1,3]$ 且在 $[0,2]$ 为 1。附录 B 式 (B1) 给出对角估计，其中 $D_1\ll X\ell^5/s^2$。故全部含 $\gamma_r$ 的对角项合计至多
$$
 \ll X\ell^5/(s^2B_*)+O_{M'}(XL^{-M'}).
$$
非对角由附录 A 式 (A1) 及 $\|\beta\|_1^2\le H$ 给出 $O_{M'}(HXL^{-M'})$，这里 $|\gamma_r|\le4\tau(r)^2$，且 r 与所有 $s,j$ 互素。取 $M'>K+2C+10$，平方和 $\ll X\ell^7/(s^2 L)$。h 相位的分段仅在有任意对数节省的项中逐段估计，主上界没有乘上分段数。

开平方后与 f 的二范数相乘，付出 $O(\ell)$ 的频率代价及 $\sum_{s\le L^C}\tau(s)/s\ll_C\ell^2$ 的外层代价。误差项合计 $O(\sqrt H X L^{-M})$。这给出任意单位二范数向量 $\beta$ 与相关列的配对界，取对偶即得 (3)。

## 5. 两个附录使用的算术输入

下文 $\nu$ 可以是 $\mu$ 或 $\lambda(n)=(-1)^{\Omega(n)}$，$\Omega$ 按重数计算。主定理只需 $\mu$。记 $M_1(t)=\sum_{n\le t}\mu(n)/n$。由[Lee 与 Leong 定理 1.1 式 (9)](https://arxiv.org/pdf/2208.06141#page=2)的 Mertens 界部分求和，得 $M_1(t)\ll e^{-c\sqrt{\log t}}$，$t\ge2$。这里收敛后用 $1/\zeta(1+z)\to0$ 和 Abel 极限定理确定极限为零。对 $Q\le X^2$，逐素数卷积给出
$$
 \sum_{n\le t,\ (n,Q)=1}\frac{\mu(n)}n
 =\sum_{b\le t,\ b\mid Q^\infty} M_1(t/b)/b ,
$$
其中 $b\mid Q^\infty$ 表示 b 的所有素因子均整除 Q。令 $\theta=1/\log L$，则
$$
 \prod_{q\mid Q,\ q\ {\rm prime}}(1-q^{-1+\theta})^{-1}=L^{o(1)}.
$$
在 $q\le L$ 用 $q^\theta\le e$ 和第 2 节的乘积界，较大素因子的每个对数项 $O(1/L)$，总数 $O(L)$。故 $b>\sqrt t$ 的尾至多 $t^{-\theta/2}L^{o(1)}$，其余至多 $e^{-c'\sqrt{\log t}}L^{o(1)}$。当 $t\ge X^\delta$、$\delta>0$ 固定时，得 $O_\delta(e^{-c_\delta\sqrt L})$，而当 $\log t\gg(\log L)^3$ 时得任意负对数幂。对 $\lambda$ 用 $\lambda(n)=\sum_{e^2\mid n}\mu(n/e^2)$，对 $e\le t^{1/4}$ 用上述界，其余以 $O((1+\log t)t^{-1/4})$ 付费即可。

## 附录 A 不同位移之间的相关

### A1. 估计的形式

本附录 $D$ 为约数权指数，$Y$ 可作局部求和端点。设 $X$ 充分大，$L=\log X$，$B,C,D$ 为固定正常数。令 $w\ge0$ 为固定光滑函数，支撑在 $[-1,3]$，在 $[0,2]$ 恒为 $1$。取 $1\le s,u\le L^C$，两个不同整数 $j,j'\in[1,2X]$。令 $\mathcal I_i$ 为 $[\sqrt X/L^B,\sqrt{2X}]$ 中任意两个子区间，允许不同的端点约定。令 $\nu_i=\mu$ 或 $\lambda$，其中 $\lambda(h)=(-1)^{\Omega(h)}$。定义
$$
 F_i(n)=\sum_{\substack{u h\in\mathcal I_i\\ (h,s)=1}}
         \nu_i(h)\,1_{s^2h\mid n}.
$$
$n$ 可以为负数或零，一切正整数均整除零。对 $r\ge1$ 定义
$$
 C_r=\sum_{p\in\mathbb Z,\ r\mid p} w(p/X)F_1(j-p)\overline{F_2(j'-p)}.
$$
对任意固定 $A>0$，一致有
$$
 \sum_{\substack{r\le X^{1/1000}\\(r,sjj')=1}}\tau(r)^D |C_r|
 \ll_{A,B,C,D,w} X L^{-A}.                                      \tag{A1}
$$
这里 $\tau$ 是约数函数。若每个 $\mathcal I_i$ 中另乘一个随 $h$ 改变、模长至多 1、在至多 $L^C$ 个子区间上分段常数的权，仍有 (A1)，只须先分段再提高 $A$。

### A2. 约分与 Poisson 展开

固定 $(r,sjj')=1$。两个整除条件要求 $s^2\mid j'-j$，否则 $C_r=0$。设
$$
 v=(j'-j)/s^2\ne0,\qquad h_1=ga,\quad h_2=gb,\quad (a,b)=1 .
$$
于是 $g\mid v$，且 $r\mid p$ 强制 $(r,gab)=1$。写 $j-p=s^2ga t$。其余两条同余为
$$
 a t\equiv-v/g\pmod b,\qquad
 a t\equiv j\,\overline{s^2g}\pmod r.
$$
上横线表示相应模数下的乘法逆元。令
$$
 c(b)\equiv j'\,\overline{s^2gb}\pmod r.
$$
则 $t\equiv(-v/g+b c(b))\bar a\bmod br$，因为 $j'=j+s^2v$。模 1 的剩余类和指数按平凡项理解。故 $p$ 落在模 $s^2gabr$ 的一个剩余类。记 $z=X/(s^2gabr)$，$e(x)=\exp(2\pi i x)$，$\widehat w(y)=\int_{\mathbb R}w(t)e(-yt)\,dt$。对该类求和 Poisson 公式给出
$$
 \sum_{k\in\mathbb Z}
 z\,\widehat w(kz)e(kjz/X)
 e\left(\frac{k(v/g)\bar a}{br}\right)
 e\left(-\frac{k c(b)\bar a}{r}\right).                         \tag{A2}
$$
直接代入 $p=j-s^2gat$ 可查正负号。模 $br$ 下的逆元约到模 $r$ 仍为逆元。全过程允许 $p=j$ 或 $p=j'$，不需要在平方展开后删掉孤立项。

### A3. 零频

固定 $r$ 时的 $k=0$ 项等于
$$
 \widehat w(0)\frac{X}{s^2r}
 \sum_{\substack{g\mid v\\(g,rs)=1}}\frac1g
 \sum_{\substack{uga\in\mathcal I_1,\ ugb\in\mathcal I_2\\
                  (a,b)=1,\ (ab,rs)=1}}
 \frac{\nu_1(ga)\overline{\nu_2(gb)}}{ab}.                         \tag{A3}
$$
$g>X^{1/10}$ 时，上式双和绝对值 $\ll L^2$，而 $\sum_{g\mid v,\ g>X^{1/10}}1/g\le X^{-1/10}\tau(|v|)=X^{-1/10+o(1)}$。

对 $g\le X^{1/10}$，固定 $g,b$。若 $\nu_1=\mu$，可提取 $\mu(g)$ 并加上 $(a,g)=1$，若 $\nu_1=\lambda$ 则只提取 $\lambda(g)$。剩余 $a$ 轴就是 $\nu_1(a)/a$，附 $(a,Q)=1$，其中 $Q=brs$ 或 $brsg$，均不超过 $X^2$。非空区间的下端至少为 $\sqrt X/(ugL^B)\ge X^{1/3}$。由正文第 5 节得
$$
 \sum_{\substack{a\le Y\\(a,Q)=1}}\nu_1(a)/a
 \ll e^{-\kappa\sqrt L}\qquad (X^{1/4}\le Y\le X)
$$
其中 $\kappa>0$ 为绝对常数。子区间两端作差时取整数端点。对 $b,g$ 的倒数绝对求和至多损 $O(L^2)$。最后 $\sum_{r\le X^{1/1000}}\tau(r)^D/r\ll L^{O_D(1)}$，例如按 Euler 乘积上界，每素数局部因子为 $1+2^D/p+O_D(p^{-2})$。因此零频满足 (A1)。

### A4. 非零频

以下甚至允许 $\nu_i$ 替换为任意模长至多 1 的分离系数。只需区间支撑和逐轴限制。我们证明 (A1) 的非零频部分绝对聚合为 $O(X^{.996})$，其中对同一个 $g,k$ 的双线性和保留振荡。

先限制 $0<|k|g\le rX^{.001}$。由 $g^2ab\le2X/u^2$ 有 $z\ge g/(2s^2r)$，故其余频率满足 $|k|z\ge X^{.001}/(2s^2)$。对任意固定 $M>1$ 和 $U\ge1$，
$$
 \sum_{|k|z>U} z\,|\widehat w(kz)|\ll_{M,w}U^{1-M}
$$
对所有 $z>0$ 一致，按 $|k|z$ 倍增分段即得。取 $M$ 充分大，计入 $O(X)$ 对 $h_1,h_2$ 及额外的 $O(X^{.001})$ 个 r，舍去部分为 $O(X^{-2})$。

在保留部分固定 $g,k,r$，按 $a\bmod r$ 分成至多 $r$ 类。式 (A2) 末项便仅依赖 $b$，可并入 $b$ 轴系数。取 $m=a,\ n=br$，余下的分式相位为
$$
 e(\mathfrak a\bar m/n),\qquad \mathfrak a=k v/g\ne0.
$$
此时 $(a,b)=1$ 和 $(a,r)=1$ 等同 $(m,n)=1$。其余限制都可分到单轴。特别是 $n$ 轴只在 $r\mid n$ 的稀疏集合上有权，$b=n/r$ 唯一。

分入 $M<m\le2M,\ N<n\le2N$ 的倍增矩形，每轴可补零。若矩形非空，$m,n$ 的范围与线性变换给出
$$
 \|\alpha\|_2\|\beta\|_2\ll X^{1/2},\qquad
 MN\ll X^{1.001},\qquad M+N\ll X^{.501},\qquad
 0<|\mathfrak a|\le 2X^{1.002}.
$$
范数使用 $a,b\le\sqrt{2X}/(gu)$，没有把 $br$ 的空位计入。式 (A2) 首个权 $V(z)=z\widehat w(kz)e(kjz/X)$ 满足
$$
 |(z\partial_z)^i V(z)|\ll_w 1\qquad(0\le i\le2,\quad k\ne0),
$$
因为 $j/X\le2$ 且 $\widehat w$ 和各阶导数快速下降。作为 $m,n$ 的函数，$z=X/(s^2gmn)$，一阶偏导数分别为 $O_w(1/M)$ 与 $O_w(1/N)$，混合偏导数为 $O_w(1/(MN))$，此处导数指复合函数 $V(z)$。两次普通分部求和可去掉该权，只须一致控制任意子矩形的和。

用 [Duke、Friedlander、Iwaniec，Inventiones 128 (1997)，第 24 页定理 2 式 (1.5)](https://www.math.ucla.edu/~wdduke/preprints/bilinear.pdf#page=2)，其中式 (1.2) 说明分式中逆元的方向以及任意复权。对任意 $\epsilon>0$ 有
$$
 \left|\sum_{(m,n)=1}\alpha_m\beta_n e(\mathfrak a\bar m/n)\right|
 \ll_\epsilon\|\alpha\|_2\|\beta\|_2
 (|\mathfrak a|+MN)^{3/8}(M+N)^{11/48+\epsilon}.
$$
该式对正整数参数一致，负参数整体共轭即可。子矩形也可直接补零套用。取 $\epsilon=1/1000$，每份指数不超过
$$
 \tfrac12+1.002\cdot\tfrac38+.501\cdot(11/48+.001)
 =.9910635 .
$$
对每个 $r$，$(g,k)$ 组合至多 $O(rX^{.001}L)$，再计至多 $r$ 个剩余类、$O(L^2)$ 个矩形以及全部 $r\le X^{.001}$ 的权 $\tau(r)^D$，附加损失 $\le X^{.004+o(1)}$。总指数 $\le.9950635+o(1)<.996$，证毕。

## 附录 B 同一位移的对角项

本附录的 $Y,f$ 分别用于特征导子分段和分解模数，倒数和中的 $\ell$ 也可作素因子求和变量。下列 $D$ 只表示约数权的固定指数，与正文的约数截点无关。设 B、C 为固定正常数。记 $L=\log X$，$R=X^{1/2000}$，$Z=\exp((\log L)^2)$。固定 $s,u\le L^C$ 及 $1\le j\le 2X$，设
$$
 F(n)=\sum_{h}\alpha_h 1_{s^2h\mid n},\qquad
 \alpha_h=1_{u h\in\mathcal I}1_{(h,s_0)=1}\nu(h)z_h,
$$
其中 $s_0\mid s$，$\nu=\mu$ 或 $\lambda$，$\mathcal I\subseteq[\sqrt X/L^B,\sqrt{2X}]$ 为区间，$|z_h|\le1$，分成至多 $L^C$ 个常值区间。$w$ 如附录 A，$w\ge0$，在 $[0,2]$ 为 1，支撑于 $[-1,3]$。设
$$
 D_r=\sum_{p\in\mathbb Z,\ r\mid p} w(p/X)|F(j-p)|^2 .
$$
全体整数包括零，每个正整数都整除零。用 $\mathcal R_j$ 表示所有 $r\le R$ 平方自由、$(r,sj)=1$ 且每个素因子都大于 $Z$ 的整数，含 1。则有
$$
 D_1\ll X\ell^5/s^2,\qquad
 \sum_{r\in\mathcal R_j}\tau(r)^D |D_r-D_1/r|\ll_{A,B,C,D,w} XL^{-A}       \tag{B1}
$$
对任意固定 $A,D>0$ 成立。第二式中的 $1/r$ 依赖下限 $Z$，不能原样用于带小素因子的模数。

### B1. 分母为 1 的估计

$p=j$ 一项是 $w(j/X)|\sum_h\alpha_h|^2$。由正文第 5 节，部分求和并将各段相加，得 $O_A(XL^{-A})$。对 $r>1$ 该项不出现。以下先从各和中删掉 $p=j$。

展开 $h_1=ga,h_2=gb,(a,b)=1$，令 $j-p=s^2gab k$，$k\ne0$。记 $V=\sqrt{2X}/u$，$U=\sqrt X/(uL^B)$，则 $a,b\in[U/g,V/g]$。对固定 $g,a,b$，可用的非零 k 至多 $O(X/(s^2gab))$，无加一项。对 $g\le L^{C_1}$ 或 $g\ge \sqrt X\exp(-(\log L)^3)$，直接取绝对值总共至多
$$
 \ll \frac X{s^2}(1+\log(V/U))^2\sum_{\text{上述 }g\le V}\frac1g
 \ll X\ell^5/s^2 .
$$
这里 $C_1>2C+5$ 是固定数。对中间的 g，将非零 k 的和换成
$$
 \frac X{s^2gab}\int_{\mathbb R}w(y)\,dy+O_w(1).
$$
这是积分与格点和的有界变差误差，删去零点也由误差承担。全部误差至多 $O(V^2/L^{C_1})$。主项固定 $g,b$ 后，a 的权是 $\nu(a)/a$ 乘互素限制和常值分段，条件中可取 $Q=bs_0g$（$\mu$）或 $bs_0$（$\lambda$）。若提取的 $\mu(g)$ 为零则整项消失。每个非空段下端至少为 $\exp((\log L)^3/2)$。此时仍有对任意固定 $M$ 的一致节省 $O_M(L^{-M})$。具体地，用正文第 5 节，在 $Q\le X^2$ 时将互素条件卷开，用 $\theta=1/\log L$ 给 $Q$ 光滑因子尾界 $L^{o(1)}\exp(-(\log L)^2/4)$，短端点取整时减小指数常数即可。$\lambda$ 由 $\lambda(a)=\sum_{e^2\mid a}\mu(a/e^2)$，在每个端点 $Y$ 分 $e\le Y^{1/4}$ 与其尾，前者仍有同类节省，尾为 $O((1+\log Y)Y^{-1/4})$。取 M 足以支付常值分段与 $g,b$ 的倒数和，得到 (B1) 第一式。

### B2. 平方和对较大公因子的分布

以下证明第二式。函数可先按全部 h 取原权，不按常值区间拆开。删去的 $p=j$ 对 $D_1/r$ 的总费用可忽略，因为 $\sum_{r\le R}\tau(r)^D/r\ll L^{O_D(1)}$。这类估计在后面也使用，可由逐素数乘积及 $\sum_{\ell\le R,\ \ell\ {\rm prime}}1/\ell=O(\log\log R)$ 得到。

先取 $g>X^{.01}$。此时 $r\mid p$ 等价于 $s^2gab k\equiv j\bmod r$。若 $(gab,r)=1$，k 被限制到一个剩余类，故带权 k 和与原 k 和的 $1/r$ 相差 $O_w(1)$，仍可删去零点。总误差
$$
 \ll \sum_{r\le R}\tau(r)^D \sum_{g>X^{.01}}(V/g)^2\ll X^{.9905+o(1)} .
$$
若 $(gab,r)>1$ 则没有解。对每个 $0<|j-p|\ll X$，
$$
 \sum_{r\in\mathcal R_j,\ (r,j-p)>1}\frac{\tau(r)^D}{r}
 \ll L^{O_D(1)}\sum_{\ell\mid j-p,\ \ell>Z,\ \ell\ {\rm prime}}\ell^{-1}
 \ll L^{O_D(1)}/Z.                                                    \tag{B2}
$$
因 $gab\mid j-p$，用 (B2) 对应的 $D_1/r$ 项可忽略。此处展开系数绝对值在所有 $g,a,b,k$ 下的总质量 $\ll X L^3$，由附录 B1 非零 k 计数立得，无需对带符号的平方和作局部上界。

### B3. 小公因子与特征大筛

现在 $g\le X^{.01}$，$0<|k|\le 4Xg/(s^2 U^2)$。在 $(a,b)=1$ 上展开 $\sum_{t\mid a,b}\mu(t)$，写 $a=t a', b=t b'$。$t>X^{.02}$ 的项即使对每个 r 完全取绝对值，利用非零 k 个数也只需
$$
 \ll X L^{O(1)} R\sum_{t>X^{.02}}t^{-2}=O(X^{.981}) .
$$
对余下各项，由 $(j,r)=1$ 用模 r 特征表示
$$
 1_{s^2gt^2a'b'k\equiv j\bmod r}=
 \frac1{\varphi(r)}\sum_{\chi\bmod r}
 \overline{\chi(j)}\chi(s^2gt^2k)\chi(a')\chi(b').
$$
主特征相对 $1/r$ 在不互素时按 (B2) 处理，在互素时用
$|r/\varphi(r)-1|\ll L/Z$，总误差为任意负对数幂。展开 t 后绝对质量仍为 $O(X L^3)$，只多出 $\sum_t t^{-2}$。

每个非主特征的导子 c 满足 $c>Z$。因 r 平方自由，写 $r=cf$，$(c,f)=1$，特征是模 c 的本原特征乘 $1_{(\cdot,f)=1}$。固定 $g,t,k,f$，对 $a',b'$ 取两个倍增区间，尺度分别为 $M,N\in[U/(2gt),2V/(gt)]$，故 $M,N\ge X^{.46}$。各轴系数吸收与 f 的互素限制。光滑权
$$
 w\big((j-s^2gt^2a'b'k)/X\big)
$$
在这两个区间上的归一化一阶及混合偏导数有界，因只要导数非零就有 $|s^2gt^2a'b'k|/X\le 4$。两次分部求和后对每个固定子矩形先对特征求和再积分，权的导数与特征无关。记两个截短特征和为 $A_\chi,B_\chi$。对 $Y<c\le2Y$ 使用 [Tao 讲义命题 10 的本原特征大筛](https://terrytao.wordpress.com/2015/01/10/254a-notes-3-the-large-sieve-and-the-bombieri-vinogradov-theorem/)，得
$$
 \sum_{c\sim Y}\sum_{\chi\bmod c}^{*}|A_\chi B_\chi|
 \ll \sqrt{(M+Y^2)M(N+Y^2)N}\ll MN .
$$
这里 $Y\le R$，子矩形任意，但对同一次求和中各个特征取相同端点。因 $\tau(c)^D/\varphi(c)\ll_D Y^{-1/2}$，对所有 $c>Z$ 及 f 求和，含分母和约数权的总和
$$
 \ll MN Z^{-1/2}L^{O_D(1)}
$$
其中用了 $\sum_{f\le R}\tau(f)^D/\varphi(f)\ll L^{O_D(1)}$。可先分 $c\in(2^i Z,2^{i+1}Z]$，每个 f 只取允许的 c，对 Cauchy 后的非负平方和，扩大 c 的求和范围只会增大上界。最后 $MN\ll V^2/(g^2t^2)$，对 k 的个数、g、t 和倍增矩形求和，费用至多
$$
 XL^{O_{B,C,D}(1)}Z^{-1/2}\sum_{g\le X^{.01}}\frac1g\sum_{t\ge1}t^{-2}
 \ll_A XL^{-A}.
$$
这得到 (B1)。整个对角估计未在系数为零的相位使用 Kloosterman 分式估计。
