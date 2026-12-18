---
task: L-goldbach-gs05-two-fault-equilibrium
outcome: blocked
route: 由步长矩、位移表或自相关恢复指定配对
blocker: 无标签的全部矩仍允许重排步长，带标签的差表也可能丢失指定和
kits: [FiniteCoverageKit]
barriers: [B12-green-tao-and-moments]
---

# GS05 与指定配对：哪一步丢了目标坐标？

[公开讨论 #11775](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/11775) 指出了固定步长 30 对素数间距的必要条件。这里记录从可变步长回到固定步长时遇到的障碍，以及两个容易混淆的邻近问题。以下是有限模型的负结果，未形式化。GS05 本身仍开放。

| 保留的观测 | 仍可变化的目标 | 能区分下列例子的补充信息 |
|---|---|---|
| 所有偶步长计数的完整直方图 | 指定步长 30 的起点数，6 或 0 | 保留步长标签，或给出坏步长不能包含 30 的算术限制 |
| 带标签的互相关，唯独漏两格 | 零位重合数，3 或 0 | 补回第二个漏格，配合总量即可恢复 |
| 带标签的完整有向差表 | 指定和 100 的有序表示数，2 或 0 | 给定唯一偶素数作为锚点，再读奇差 |

## 一、把所有阶矩算准，能否点名 30？

在模 $n=65618$ 的圆上，真素数模型的完整点是 $i,n-i$ 均为奇素数的位置。对位置集 $F$ 记
$$
r_F(d)=\#\{i\in F:i+d\in F\},\qquad D=\{2,4,\ldots,32808\}.
$$
这里每对相反的非零偶步长只计一个方向。删一个位置最多破坏两个起点，因此 $r_F(d)\ge5$ 能保证任删两个位置仍有一对。这里只讨论这一充分条件，低于五不能判定平衡解不存在。

[阈值覆盖引理](../../lean/GoldbachCircleToolkit/FiniteCoverageKit.lean) 用 $m=|D|, A=\sum_D r_F, Q=\sum_D r_F^2$ 给出
$$
\max(0,A-4m)^2\le \#\{d\in D:r_F(d)\ge5\}\,(Q-8A+16m).
$$
真素数样本中，$|F|=1084$，$m=16404$，$A=586986$，$Q=48679150$。上式保底 6144 个步长，枚举有 10465 个。$r_F(2)=0$ 而 $r_F(30)=198$。这是数值校验，单个正例不外推。

**保持反射对称和奇偶性的对照。** 现在仅保留奇数位置和 $F=-F$，放松素性。取
$$
U=\{32809+30k:1\le |k|\le4,\ k\in\mathbb Z\},\qquad V=3U\pmod n.
$$
乘 3 是这个圆的自同构，保持奇偶和反射。由 $r_V(3d)=r_U(d)$ 及 $r_U(-d)=r_U(d)$，在 $D$ 上两个直方图完全相同。于是每个阶矩和每个阈值的覆盖数也相同。$U$ 中两段四连各贡献三个起点，$V$ 中的差只可能为 $90j\pmod n$，其中 $|j|\le8$，故 $r_U(30)=6$、$r_V(30)=0$。

这个分离可放大。将 4 换为 $L\ge2$，另取 $n\equiv2\pmod4$、$3\nmid n$、$n>180L+30$，中心换为 $n/2$，同一计算给出 $2(L-1)$ 对零。乘 3 不保留素性，所以这一步只排除依赖无标签统计与上述对称性的推理。完全覆盖所有步长当然足够。

## 二、标签还在，只漏两个位移

在 $\mathbb Z/11$ 上令 $C_B(h)=\#\{x\in A:x+h\in B\}$。固定 $A=\{1,3,4,5,9\}$。

| 右列 | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| {1,4,5} | 3 | 2 | 1 | 2 | 1 | 0 | 1 | 2 | 1 | 1 | 1 |
| {6,8,10} | 0 | 2 | 1 | 2 | 1 | 3 | 1 | 2 | 1 | 1 | 1 |

九格逐项精确相同，总量也同为 15。若只缺零位，直接从 $|A||B|$ 减去其余读数之和即可。近似读数需要控制误差的带符号总和。这个例子针对两列互相关，不能直接套给第一节的自相关。

## 三、从差恢复指定和，何时有锚点？

取两个奇素数子集 $E=\{5,11,41,47,59,71\}$ 和 $H=\{5,11,17,41,53,71\}$。正差均为
$6,6,12,12,18,24,30,30,36,36,42,48,54,60,66$（含重数）。零差和负差也相同。和为 100 的有序对在 $E$ 中是 $(41,59),(59,41)$，在 $H$ 中为空。

两个边界值得保留。完整差表直接给出差 2 或差 30 的计数。若已知素数子集含 2，则每个正奇差 $k$ 只能从 2 出发，读数就是 $2+k$ 的成员指示。把 2 同时加回这两个集合后，奇差 15 就能区分它们。

## 与其他记录的交点

- [B12](../route_barriers_2026.json) 讨论矩估计容许稀疏例外。第一节把矩误差降为零，仅用步长重排就能留下指定点的歧义。这里的变量是步长，B12 讨论的是目标偶数。
- [固定亏损图的连续模型](2026-12-15-fixed-deficit-kernel.md) 保持整张亏损图仍能移动目标配对量。第二节给出离散互相关的对应诊断。两种模型的可实现性条件不同。
- [联合筛权上限](2026-12-15-joint-selberg-marginals.md) 已经固定目标偶数，受限的是可用权的支撑与误差。保住目标标签之后仍要分别检查这种定量限制。

建议补例时写清三件事：固定了哪些观测，什么变换保持它们却改变目标，哪一条真实算术输入会破坏这个变换。若目标本身在变换下不变，应另查估计精度或正性阈值。

## 复算

Python 3 标准库。以下只核对有限数据，未使用平台任务证明代码。

~~~python
from collections import Counter
from math import isqrt

n = 65618
def prime(x):
    return x >= 2 and all(x % j for j in range(2, isqrt(x) + 1))

F = {i for i in range(3, n - 2, 2) if prime(i) and prime(n-i)}
D = range(2, n//2, 2)
def counts(S):
    return Counter(min(x-y, n-x+y) for x in S for y in S if x > y)

r = counts(F)
m, a, q = len(D), sum(r.values()), sum(x*x for x in r.values())
assert (len(F), m, a, q) == (1084, 16404, 586986, 48679150)
b = q - 8*a + 16*m
assert (max(0, a-4*m)**2 + b-1)//b == 6144
assert (sum(r[d] >= 5 for d in D), r[2], r[30]) == (10465, 0, 198)
U = {n//2 + 30*k for k in range(-4, 5) if k}
V = {3*x % n for x in U}
u, v = counts(U), counts(V)
assert Counter(u[d] for d in D) == Counter(v[d] for d in D)
assert (u[30], v[30]) == (6, 0)
for B in ({1,4,5}, {6,8,10}):
    print([sum((x+h)%11 in B for x in {1,3,4,5,9}) for h in range(11)])
E, H = {5,11,41,47,59,71}, {5,11,17,41,53,71}
def differences(S):
    return Counter(y-x for x in S for y in S)
assert differences(E) == differences(H)
print(sorted(y-x for x in E for y in E if y > x))
assert [sum(100-x in S for x in S) for S in (E,H)] == [2,0]
~~~

记录由 @YueNing0327 整理，使用 OpenAI Codex（GPT-6）辅助。例子用于界定方法范围，不主张首创。
