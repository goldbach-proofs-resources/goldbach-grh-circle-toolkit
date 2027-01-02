# 单纯形上的截断幂差分如何保留结点之间的抵消

纸面推导，尚未形式化，待数学审阅。目标是估计带奇异密度的绝对积分。把不同结点分开取绝对值会丢失相位关系。下文将同次幂的所有结点合在一个三角多项式中，把平方平均写成有限个一维变换的幂。最后给出两结点算例及一段积分上的定量改进。

## 1. 记号与上界

设整数 $k>r\ge1$，实系数 $c_j$ 和结点 $0\le b_j<1$ 均只有有限项。记 $v_+=\max(v,0)$，置
$$
 g(v)=\sum_j c_j(1-b_j-2v)_+^r,\quad
 \Delta_k g(x)=\sum_{A\subseteq\{1,\ldots,k\}}(-1)^{|A|}
            g\left(\sum_{i\in A}x_i\right).
$$

在单纯形 $x_i>0,\ \sum_i x_i=1$ 上，以 $x_k=1-\sum_{i<k}x_i$ 消去最后一个坐标。定义
$$
 L_k(g)=\frac1{k!}\int |\Delta_k g(x)|\,
                 \frac{dx_1\cdots dx_{k-1}}{\prod_{i=1}^k x_i}.
$$

令 $s>0$，频率 $\beta\in\mathbb R$，在正半轴定义
$$
 d\lambda_s(u)=2|\sin u|e^{-su}\frac{du}{u},\quad
 D_\beta(s)=\int e^{i\beta u}d\lambda_s(u),\quad D(s)=D_0(s).
$$
在下式中各变换取同一个 s。置
$$
 J_k(s)=\frac12\sum_{j,l}c_jc_l\,
 \Re\left(D_{b_j-b_l}(s)^k+(-1)^{k-r-1}D_{b_j+b_l}(s)^k\right).
$$
则 $J_k$ 非负，且
$$
 \boxed{ L_k(g)\le
 \frac{r}{\pi k!}\int_0^\infty
      s^{r-1}\sqrt{D(s)^k J_k(s)}\,ds .}                         \tag{1}
$$

逐项三角不等式会将根号替换为 $W D(s)^k$，其中 $W=\sum_j|c_j|$。式 (1) 的被积函数逐点不大于这个粗界。若另有逐项的特殊消去，例如 $b_j=0$ 且 $k-r$ 为偶数，则可先删去该项再比较。不同次数应分别套用 (1)，各自带有对应的径向幂和相位。

## 2. 径向变量和傅里叶反演

对 $y_i>0$ 置 $S=\sum_i y_i$，$V(y)=S^r\Delta_k g(y/S)$。换元 $y_i=Sx_i$ 的雅可比为 $S^{k-1}$，所以
$$
 k!\,\Gamma(r)L_k(g)=
 \int e^{-S}|V(y)|\prod_i\frac{dy_i}{y_i}.                       \tag{2}
$$

设 $B_y$ 为区间 $[-y_i,y_i]$ 指示函数的 k 重卷积。逐个积分得
$$
 B_y(z)=\frac{1}{(k-1)!}\sum_A(-1)^{|A|}
             \left(z+S-2\sum_{i\in A}y_i\right)_+^{k-1}.
$$
也可先在长方体中对坐标和的上限求体积，平移各轴至正半轴，对超过边长的坐标作容斥，再将体积求导。于是
$$
 V(y)=r!\sum_j c_j B_y^{(k-r-1)}(-b_j S).
$$
至多求 $k-2$ 次导数，因此在结点也成立。取傅里叶变换约定 $\widehat h(t)=\int e^{-itu}h(u)\,du$。区间指示的变换为 $2\sin(ty_i)/t$。把正负频率配对，得到
$$
 \begin{aligned}
 P(w)&=\Re\left(i^{k-r-1}\sum_j c_j e^{-ib_j w}\right),\\
 V(y)&=\frac{r!}{\pi}\int_0^\infty P(tS)
                \prod_i 2\sin(t y_i)\,\frac{dt}{t^{r+1}} .
 \end{aligned}
$$
反演积分在零附近由 $O_y(t^{k-r-1})$、无穷远由 $O_g(t^{-r-1})$ 控制。关于不等长区间卷积的特征函数方法，参见 [Bradley 与 Gupta 的论文](https://arxiv.org/abs/math/0411298)。这里用未归一化的区间指示，因而没有概率密度中的边长分母。

## 3. 同一频率上合并结点

将反演式代入 (2)，在 t 积分外取三角上界。由非负被积函数可换序。令 $u_i=t y_i,\ s=1/t$。注意 $tS=\sum_i u_i$ 且 $r!/\Gamma(r)=r$，得到
$$
 L_k(g)\le\frac{r}{\pi k!}\int_0^\infty s^{r-1}
     \int |P(\sum_i u_i)|\prod_i d\lambda_s(u_i)\,ds .
$$
内层测度总质量为 $D(s)^k$。若 $k-r-1$ 为偶数则 P 是余弦和乘同一个符号，奇数时是正弦和乘同一个符号。积化和差并逐轴积分即得
$$
 J_k(s)=\int P(\sum_i u_i)^2\prod_i d\lambda_s(u_i).
$$
Cauchy–Schwarz 给出 (1)，而 $|P|\le W$ 给出 $J_k\le W^2D^k$。由正积分表示，D 与 $J_k$ 随 s 非增。这个结论并不要求每个复数变换的实部单调。对网格段 $[a,b]$，式 (1) 中的积分可用
$$
 \frac{b^r-a^r}{r}\sqrt{D(a)^k J_k(a)}
$$
上包。无穷远用 $D(s)\le2/s$，在 $0<s\le1$ 时按 $u=1,1/s$ 分段有 $D(s)\ll1+\log(1/s)$，两端均可积。

## 4. 两个二次截断幂

取 $g(v)=(3/4-2v)_+^2+(1/2-2v)_+^2$。例如 $k=6$ 且 $x_i=1/6$ 时，只有子集大小 0、1、2 有非零项。差分等于
$$
 \frac{13}{16}-6\cdot\frac{29}{144}+15\cdot\frac1{144}
 =-\frac7{24}.
$$
这时相位平方取自两个正弦项，不能改成两个余弦项。

对这一 g，所有 $k\ge6$ 在 $0<s\le1/64$ 上都有
$$
 \sqrt{D(s)^k J_k(s)}\le \frac54 D(s)^k.
$$
同区间逐项粗界为 $2D(s)^k$。这个比例只比较该段的两个上界。

验证如下。由绝对收敛的余弦级数
$$
 |\sin u|=\frac4\pi\sum_{n\ge1}\frac{1-\cos(2nu)}{4n^2-1}
$$
逐项积分，取 $z=s-i\beta$，得
$$
 D_\beta(s)=\frac4\pi\sum_{n\ge1}\frac{\log(1+4n^2/z^2)}{4n^2-1}.
$$
级数系数可将 $\sin u$ 在 $[0,\pi]$ 上与余弦相乘积分得到。交换和与积分可由 $\beta=0$ 的正项积分支配。对数公式先在正实 z 上对余弦频率求导再积回，在右半平面取从正实轴延伸的分支。

因为 $\sum (4n^2-1)^{-1}=1/2$，有 $D(s)\ge(4/\pi)\log(2/s)>6$。对 $1/4\le|\beta|\le1$，有 $1/16\le |z|^2\le2$。每个对数的实部在 0 与 $\log(65n^2)$ 之间，虚部绝对值至多 $\pi$。再由望远镜求和
$$
 \sum_{n\ge1}\frac{\log n}{4n^2-1}
 =\sum_{j\ge1}\frac{\log(1+1/j)}{4j+2}
 \le \frac14\sum_{j\ge1}j^{-2}=\frac{\pi^2}{24},
$$
得 $0\le\Re D_\beta<4,\ |\Im D_\beta|\le2$。因此 $|D_\beta|<9/2<3D/4$。

式 (1) 的 $J_k$ 中两项同结点的差频合计给出 $D^k$。其余各项的系数绝对值之和取合并前为 3，频率绝对值都在 $[1/4,1]$。所以
$$
 J_k/D^k\le 1+3(3/4)^k\le 1+3(3/4)^6<25/16.
$$
这证明了区间上的改进。没有对单纯形上每个点的差分规定符号。
