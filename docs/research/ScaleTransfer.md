# 论文方法迁移 · 从手头的估计选择工具

在仓库根运行 `python scripts/tool_catalog.py --id ScaleEnvelopeKit` 查 Lean 声明，或用 `python scripts/tool_catalog.py --query entropy` 查方法笔记。下文前两节对应 [Lean 模块](../../lean/GoldbachCircleToolkit/ScaleEnvelopeKit.lean) 和 [调用示例](../../lean/Examples/ScaleEnvelopeKitDemo.lean)。其余各节为纸笔归约，各自的外部输入需另证。

## 递推只在有限层成立时，怎样消掉一个整数计数？

受 [Kai Xu, Appendix E.2](https://arxiv.org/abs/2612.20720v1) 的截断迭代启发，[原讨论](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/11438) 把解析输入分离出来。设参数非负，整数 $D,P\ge1$，$x_0\le K$。只需在 $0\le n<N$ 有 $x_n\ge0$ 和

$$x_{n+1}^D\le A r^n x_n^P+B s^n.$$

调用 `ScaleTools.powered_envelope` 时取 `d = D - 1`、`p = P - 1`。代入候选上界 $Kq^n$，右侧变为 $AK^P(rq^P)^n+Bs^n$。逐项检查

$$rq^P\le q^D,\qquad s\le q^D,\qquad AK^P+B\le(Kq)^D.$$

于是 $x_N\le Kq^N$。第一项管反馈，第二项管尾项，第三项管初始预算。$D=1$ 可直接用 `envelope`。若 $P>D$ 且 $q>0$，减小 $q$ 有助于反馈，却会压缩预算，选参时需同时检查。

示例取 $D=1,P=2,A=1,r=2,B=1/32,s=1/4,K=1/8,q=1/2$。预算为 $3/64\le1/16$。若自然数 $m\le1000x_8$，则 $m\le125/256<1$，`count_zero` 给 $m=0$。若对象为固定非负实数且每层都有几何上界，取 $q<1$ 用 `inner_zero`。递推和覆盖估计都由调用方提供。

## 怎样把逐层极限变成总和或窗口一致极限？

- `shell_limit` 需要每个固定层趋零，并且最终同时对所有层有同一个可求和上界 $g(j)$。反例 $u(i,j)=1_{i=j}$ 逐层趋零，总和恒为 1。
- `uniform_limit` 先固定 $t=\varepsilon/2$，允许常数和起点依赖 $t$。若最终对全部窗口 $w$ 有 $|f(i,w)|\le t+C_t g_t(i)$ 且 $g_t(i)\to0$，则最终全部窗口误差小于 $\varepsilon$。若起点依赖窗口，移动尖峰反例仍适用。

## 熵碰撞如何一次取得整条二进差链？

[Raghavan, Prop. 2.11 及第 11 页](https://arxiv.org/pdf/2512.11217v2#page=11) 是寻找高熵分布的线索。[迁移推导](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/8438#discussioncomment-20353097) 中可单独复用下面的有限步骤。

设 $U$ 支撑在有限整数集 $S$ 上，$V$ 为独立副本。若 $H(U-2V)\le H(U)+b$ 且 $kb<H(U)$，取 $k+1$ 个独立样本，将它们映到 $(x_i-2x_{i-1})_{i=1}^k$。输出熵至多 $k(H(U)+b)$，严格小于输入熵，所以支撑上有两组不同输入碰撞。两组逐项之差每步翻倍，首差必非零。交换次序得到 $d>0$，使 $2^jd\in S-S$ 对 $0\le j\le k$ 同时成立。

若另有分布对 $S-S$ 中的平移近似不变，便可按二进位加入均匀等差列。用于漏点还需独立的等差列命中上界及高熵分布构造。差链本身不保证 $S$ 含整条等差列。

## 怎样强制图案各顶点互异？

沿用[遗传能量输入与八点归约](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/8438#discussioncomment-20343023)。对非空有限整数集 $B$ 写 $r(h)=|B\cap(B-h)|$。若 $|B|^4\le K\sum_h r(h)^2$ 且 $K(|F|+t)<|B|^2$，其中 $K,t\ge0$，则有 $h\notin F$ 使 $r(h)>t$。否则禁集内贡献至多 $|F||B|^2$，外部至多 $t\sum r=t|B|^2$，矛盾。

当前图案为 $D$ 时禁掉 $D-D$，就能让 $D$ 与 $D+h$ 不交。把起点换为 $B\cap(B-h)$，再用新图案的差集。由 $D=\{0,2\}$ 出发，两轮禁集大小至多 4 和 16。第二轮要能对缩小后的起点集重新使用能量输入。

## 混合进制允许进位时怎样剪枝？

按低位到高位读数。每个前缀最多有 $m$ 个孩子。自底向上，令 $N_j$ 为至少有 $j$ 个活孩子的父节点数，选 $b$ 最大化 $jN_j$，保留符合条件的父节点且每个留 $b$ 个孩子。由 $\sum_jN_j\le (\sum_{j=1}^m1/j)bN_b$，每轮最多损失一个调和数因子。已剪过的下层分支数统一，故活孩子的叶权相等。

抽取独立均匀叶子，给定各自低位后，进位确定，下一位仍条件独立，可逐层乘最大原子上界。[完整条件与谱估计](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/8438#discussioncomment-20420749) 还需要素数基数、分支限制和随阶数统一的能量估计。固定阶结果无法直接代入增长的阶数。

## 如何从有限周期转到固定差奇异级数平均？

采用 [Goldston–Hunts–Ngotiaoco 的均方尾界](https://arxiv.org/abs/1409.2151) 和[分母截断推导](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/8438#discussioncomment-20427731)。把偶数目标的 Ramanujan 展开按分母 $q\le y$ 截断，将奇平方自由 $d$ 与 $2d$ 合并，系数为 $(1+1_{2d\le y})/\varphi(d)^2$。在奇素数 $p\le y$ 的乘积周期上，两分母不同时总有一个素数只出现一次，平均为零。相同分母时，$c_p(m)c_p(m+1)$ 的局部平均为 $-1$。

取 $y=\eta\log M$，$\eta>0$ 足够小，使周期至多 $M^{1/2}$。截断和的绝对值由 $2\prod_{2<p\le y}(1+1/(p-1))$ 控制。均方尾界与 Cauchy 将两个因子的替换误差控制到 $O(1/y)$。对角和延至无穷时只需估计 $d>y/2$ 的 $O(\varphi(d)^{-4})$ 尾项。于是

$$M^{-1}\sum_{m\le M}\mathfrak S(2m)\mathfrak S(2m+2)=4\prod_{p>2}(1-(p-1)^{-4})+O(1/\log M).$$

这里的对象仅为主项系数。真实素数卷积减主项后的相关还含混合项，参见[有限实验](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/8438#discussioncomment-20428233)。
