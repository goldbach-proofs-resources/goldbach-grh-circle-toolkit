# 乘积行上带独立区间和截点的 Möbius 除数和

纸面推导，未经形式化或同行评审。考虑乘积表 $(h,p)$，每行自行选取若干不相交区间。在每个区间内，对 $N-hp$ 取同一个截断的 Möbius 除数和，再按共用列权加总。下面估计这些区间和的绝对值之和。区间与截点均可按数据选择。

记 $\mu$ 为 Möbius 函数，$\varphi$ 为 Euler 函数，$\tau$ 为正约数个数，$P^-,P^+$ 表示最小、最大素因子，令 $P^+(1)=1$。记 $(u,v)$ 为最大公因子，$[u,v]$ 表示最小公倍数时在文中注明。本文中 $h,p$ 都是整数变量。

## 1. 量词

设 X 充分大，写 $X\le N\le2X$，N 是整数，$L=\log X,\ \ell=\log L$，$\eta=1/\ell,\ z=X^{1/\ell^2}$。定义
$$
 U_x(m)=1_{P^-(m)>z}\sum_{d\mid m,\ d\le x}\mu(d),
 \qquad P^-(1)=\infty .
$$
设 $X^{.1}\le Y\le X^{.5-2\eta}$，$Q=Y X^\eta$。给定 $A>0$，存在固定 $B=B(A)$。令 $h\in[H,2H),\ p\in[P,2P)$ 都取整数，$H,P\ge1$，$HP\le 2X$。这里 p 可以是任意正整数。给定正整数 R，要求
$$
              \min(H,P/R,X/(RQ^2))\ \ge L^B.                         \tag{1}
$$
任取一列复数 $|b_p|\le1$。每个 h 自选至多 R 个互不相交的 p 区间 $\mathcal J_h$，按行下标及区间自选 $X^{.1}\le x_{h,J}\le Y$。有
$$
 \boxed{\sum_h\sum_{J\in\mathcal J_h}
       \left|\sum_{\substack{p\in J\\hp<N}} b_p U_{x_{h,J}}(N-hp)\right|
        \ll_A X L^{-A}.}                                              \tag{2}
$$
所有选择都可在看到完整数据后作出。公共的 $b_p$ 不得随 h 变。内和只取指定倍增段内的 p。把 $hp<N$ 并入各区间即可。给每个区间乘一个任意模长不超过 1 的系数后求总和，证明绝对值有同一上界，就能按各和的辐角取到 (2)。

## 2. 把取整和小导子的损失放在除数和一端

记 $n=hp,\ m=N-n$。每个 n 的出现次数至多 $\tau(n)$。在 $U_x(m)\ne0$ 且 $(n,N)>1$ 时，有大于 z 的素数同时整除 n 与 N。这种 n 至多 $O(XL/z)$ 个。因此可在原和中只留 $(n,N)=1$，误差可省任意固定对数幂。确实在任意 E 个位置上，权 $\tau(n)\tau(m)^2$ 的总和至多 $O((EX)^{1/2} L^{O(1)})$，由 Cauchy 和固定阶约数矩即得。互素条件沿两轴独立施加。

把粗糙指示换成 $\sum_{l\mid m,\ l\le X^\eta,\ P^+(l)\le z}\mu(l)$，允许 $l=1$。例外时 m 的 z 光滑部分大于 $X^\eta$。取 $\sigma=(\log\ell)/(2\log z)$，Rankin 上界为
$$
 O(X\exp(-\eta L\sigma+O(\sigma\log z\, z^\sigma)))
       =O(X L^{-(\log\ell)/2+o(1)}).
$$
这里可把 m 中所有不超过 z 的素因子按重数取出，记其乘积为 $s_z(m)$。展开乘性函数 $s_z^\sigma$ 与常数列 1 的卷积表示，另一因子在素数幂 $r^a$ 处为 $1_{r\le z}(r^{a\sigma}-r^{(a-1)\sigma})\ge0$。故
$$
 \sum_{m\le2X}s_z(m)^\sigma
 \le2X\prod_{r\le z,\ r\ {\rm prime}}
 \left(1+\frac{r^\sigma-1}{r(1-r^{\sigma-1})}\right).
$$
用 $r^\sigma-1\le\sigma r^\sigma\log r$ 和 $\sum_{r\le z,\ r\ {\rm prime}}\log r/r\ll\log z$ 得上述指数界，后一个估计由对阶乘按素因子计数即得。误差指数中 $\sigma \log z\,z^\sigma=O(\sqrt\ell\log\ell)=o(\ell)$。

因此同一约数矩界也支付这项误差，且与 R 无关。展开后 $q=[l,d]\le Q$ 是平方自由数，方括号表最小公倍数，只有 $(q,N)=1$ 时可能整除 m。对 $n\equiv N\bmod q$ 作乘法特征展开。导子 f 的部分为
$$
 \frac{1_{(q,n)=1}}{\varphi(q)}
       \sum_{\chi\bmod f}^{*}\chi(n)\overline{\chi(N)},\qquad f\mid q,  \tag{3}
$$
含 $f=1$ 的平凡项。星号表本原特征。

先处理 $f\le L^D$，其中 D 是稍后选定的固定常数。固定 h、p 和它所在区间，此时 x 已固定。对每个平方自由 f，在 (3) 中先对 l、d 求和。写 $e=(d,l), d=e v$。则 $e\mid l,\ (v,l)=1,\ q=lv$。设 $g=f/(f,l)$，条件 $f\mid q$ 等价于 $g\mid v$。若 $(lg,nN)>1$ 则无项。其余情况令 $v=g a$，除去因子 $\mu(l)\mu(e)\mu(g)/\varphi(lg)$ 后，剩下
$$
              \sum_{\substack{a\le x/(eg)\\(a,lgnN)=1}}
                    \frac{\mu(a)}{\varphi(a)} .
$$
端点至少 $X^{.09}$，因为 $e\le X^\eta,\ g\le L^D$。互素参数至多 $X^3$。由第 5 节的引理，内和一致为 $O(e^{-c\sqrt L})$。外层只损固定对数幂，因为 $\sum_{l\le X^\eta}\tau(l)/\varphi(l)\ll L^{O(1)}$，小导子特征共 $O(L^{2D})$ 个。最后对 $O(X)$ 个乘积位置求和。这一步不要求 $b_p$ 在小模数上均匀，也不要求短区间素数定理。

## 3. 大导子的区间分解

先令左端权为 $F(h,p)=1_{(hp,N)=1} b_p c_{h,J}$，$|c_{h,J}|\le1$，区间外为零。此处先不让截点参与。对平方自由的 $q\le Q,\ (q,N)=1$，记 $E_q(\mathcal F)$ 为用 F 对 (3) 求和再把 $f\in\mathcal F,\ f\mid q$ 相加的结果。对 $T\ge1$、任意 $\mathcal F\subseteq[T,2T)$ 及任意固定整数 $j\ge0$，有
$$
 \frac1X\sum_q\tau(q)^j |E_q(\mathcal F)|
 \ll_j L^{C_j} \max_{T\le f<2T}\tau(f)^j
 \left(\frac1T+\frac1{\sqrt H}+\sqrt{\frac R P}
                           +T\sqrt{\frac R X}\right).                \tag{4}
$$
这里 $C_j$ 与 A、B、D 无关，求和只取上述 q。证明如下。

写 $q=f r$，将 $(hp,r)=1$ 拆在两轴，利用 $\varphi(fr)\ge\varphi(f)\varphi(r)$，最后按 $\sum_{r\le Q}\tau(r)^j/\varphi(r)\ll_j L^{O_j(1)}$ 计。这时 f 上用绝对值，故可放宽 f 取值。将 p 的整数段补零成长度为 2 的幂。在二进树上把每个 J 分成极大包含于 J 的节点。第 M 层这里指有 $M=2^i$ 个等长节点的层，每节点长度 $O(P/M)$。每行在这层至多出现 $m_0=\min(2R,M)$ 个节点，因为一个区间在一层至多保留左右边界两处，其余完整兄弟节点都会合并。一个节点在同一行只能归一个 J。

对节点 I 令 $a_{h,I}$ 为该行对应的区间权或零，$b_{p,I}=b_p1_{p\in I}$，互素指示都已并入。则
$$
 \sum_{I,h}|a_{h,I}|^2\ll H m_0,\qquad
 \sum_{I,p}|b_{p,I}|^2\ll P .
$$
对节点与所有本原特征一起用 Cauchy，两个平方和分别套 [Tao 讲义命题 10 的乘法大筛式 (12)](https://terrytao.wordpress.com/2015/01/10/254a-notes-3-the-large-sieve-and-the-bombieri-vinogradov-theorem/)。在 $f\in[T,2T)$ 上用 $1/\varphi(f)\le (f/\varphi(f))/T$，提出 f 的约数权后，这层至多
$$
 \ll\frac1T\sqrt{(H+T^2)H m_0(P/M+T^2)P}.
$$
展开，用 $m_0/M\le1,\ m_0\le2R,\ HP\le2X$，即为 (4) 的四项乘 X。只需相加 $O(L)$ 层。关键是每层中的 p 轴平方和只算一次，不按每个 h 的区间数重复。

## 4. 约数权和变动截点

记 $E_q^>$ 对应 $f>L^D$。由 (4) 取 $j=0$ 并按倍增段求和，在 $B\ge4D$ 时
$$
                \sum_q |E_q^>|\ll X L^{C-D}
$$
其中 C 是绝对常数。另有与 D 无关的常数 $C'$ 使
$$
                \sum_q\tau(q)^4 |E_q^>|\ll X L^{C'}.                 \tag{5}
$$
确实，这里的 F 已并入 $hp<N$。完整展开给出原同余计数，绝对值用 $\tau(n)$ 支付每个乘积分解。故完整展开的带权总量至多
$$
            \sum_{1\le n<N}\tau(n)\tau(N-n)^5\ll X L^{O(1)} .
$$
须减去的小导子部分仍对 F 用 (4)，取 $j=4$。此处 $\tau(f)^4\ll f^{1/2}$，由 (1) 及 $B\ge4D$，在 $T\le L^D$ 上括号乘 $T^{1/2}$ 各项有界。由此得到 (5)。若直接按小导子中特征个数收费，会让粗界指数依赖 D。Cauchy 给
$$
           \sum_q\tau(q)^2 |E_q^>|
                  \ll X L^{(C+C'-D)/2}.                             \tag{6}
$$

回到 $d\le x_{h,J}$。在阶 $2\lceil X\rceil+1$ 的循环群上把 $1_{[0,\lceil X\rceil]}(\lfloor x_{h,J}\rfloor-d)$ 展开。整数差的正负未越过半周期，归一化 Fourier 系数绝对值和 $O(L)$。这是因为零频系数至多 1，其余频率用绝对值最小的代表 k，由几何级数知系数模长 $\ll 1/|k|$。每个频率下把截点相位乘到 $c_{h,J}$，把 d 相位乘到除数系数。先取所有 $d\le Y$，对固定 q 的 l、d 分解至多 $\tau(q)^2$ 个，每个系数模长至多 1。故 (6) 适用。选 D 足够大，再定 $B\ge4D$，就有 (2)。小导子消去在 Fourier 展开之前已完成，只对大导子作此分离。

## 5. 小导子所需的互素部分和

对 $X^{.09}\le y\le X$ 和 $1\le K\le X^3$，有一致的
$$
 \sum_{\substack{a\le y\\(a,K)=1}}\frac{\mu(a)}{\varphi(a)}
              \ll e^{-c\sqrt L}
$$
其中 $c>0$。用经典的 Möbius 和估计 $\sum_{n\le t}\mu(n)\ll t\exp(-c_0\sqrt{\log t})$，例如 [Lee 与 Leong 定理 1.1](https://arxiv.org/pdf/2208.06141#page=2) 中的经典零点自由区形式，减小常数可吸收对数因子。部分求和给出 $\sum_{n\ge1}\mu(n)/n$ 收敛，由 $1/\zeta(s)$ 在 $s\downarrow1$ 时的极限知其和为零。再估计尾和可得
$$
 M(t)=\sum_{n\le t}\frac{\mu(n)}n\ll \exp(-c_1\sqrt{\log t}),\qquad t\ge1.
$$

把 $1_{(a,K)=1}\mu(a)/\varphi(a)$ 写成 $\mu(n)/n$ 与乘性函数 $h_K$ 的 Dirichlet 卷积。对素数 r 和 $j\ge1$，比较局部系数可得
$$
 h_K(r^j)=
 \begin{cases}
 r^{-j}&r\mid K,\\
 -1/((r-1)r^j)&r\nmid K.
 \end{cases}
$$
于是 $\sum_v|h_K(v)|\ll 1+L$，$\sum_v\sqrt v\,|h_K(v)|\le\exp(O(\sqrt L))$。确实，不整除 K 的素数对应的两个局部乘积均绝对收敛。整除 K 的不同素数有 $O(L)$ 个，第 i 小者至少为 $i+1$。故第一组因子至多给出 $\prod_{i=1}^{\omega(K)}(i+1)/i$，第二组因子的对数之和为 $O(\sum_{i\le\omega(K)}i^{-1/2})$。在 $\sum_{v\le y}h_K(v)M(y/v)$ 里，$v\le\sqrt y$ 时用第一式和 M 的衰减，余项至多 $O(y^{-1/4}\exp(O(\sqrt L)))$，这就证明所需的界。

文中的固定阶约数矩可直接由 $\tau(n)^j\le\tau_{2^j}(n)$ 得出，$\tau_m$ 计有序 m 因子分解。对素数幂，j 个介于 0 与 a 的指数按从 1 到 a 的各层记录哪些指数达到该层。每种子集的出现次数组成一个 $2^j$ 元弱组合，可由这些次数恢复原指数。最后按前 $2^j-1$ 个因子求调和和即可。同理，$\sum_{r\le Q}\tau(r)^j/\varphi(r)$ 也只有对数幂损失，因为 $r/\varphi(r)\le\tau(r)$。

## 6. 一个尺度例子和边界

取 $H=P=\lfloor\sqrt X/3\rfloor,\ Y=X^{.2}$。给定 A，取足够大的 B 后，$R=\lfloor P/L^B\rfloor$ 满足 (1)，且整个乘积块都满足 $hp<N$。因此可把每行划成约 R 段，平均每段约 $L^B$ 个整数。各行分段无需对齐。

估计控制的是各段绝对误差的总量。它允许个别短段偏差很大。若每行可独立选择整列权，或许多区间重复覆盖同一位置，第 3 节的平方和估计不再由当前证明保证。截点的上限还受 $RQ^2$ 约束，本文没有给出达到平方根的估计。
