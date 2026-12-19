---
task: L-goldbach-quad-square-centers-linked-norm-pairs
outcome: blocked
route: 平方中心的筛后检验与 Wave15 零点截断恢复
blocker: 误收上界与解码精度都未给出同一目标上通过配对数的独立下界
---

# 从候选到真配对，哪一步还缺下界？

整理 [平方中心公开讨论](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/10941#discussioncomment-20409881) 和 [Wave15 模 30 插值记录](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/11212)，另附有限精度的素数子集对照。以下将公开推导、有限实验和模型反例分开。未主张解决开放任务。

## 先问在数哪一批

在同一中心、同一窗口、同一批候选上，令 $C$ 为候选数，$T$ 为检验通过数，$G$ 为真配对数，$E$ 为误收数，$L$ 为漏收数。恒有
$$
G=T-E+L,\qquad G\ge T-E.
$$
若已知 $E\le B$，证明 $T>B$ 就够。只知 $C>B$ 没有这个推论。即使 $E=L=0$，也只得到 $G=T$。可以先把两个误差项都设成零，检查路线是否还要另证 $T>0$。

## 一、平方中心：能排除大批误收，能否保证有人通过？

令 $D=M^{3/4}$，$M<m\le2M$，$D/2<d<D$，两端取 $2m^2\pm d^2$。在乘积平方自由、总质因子数至多七的候选中，两端都通过底数 2 的费马检验才记入 $T_m$。充分大尺度上两端真为素数时必通过。

- 上述公开跟帖的纸面估计为，除 $O(M^{0.90})$ 个中心外，$0\le T_m-G_m\ll M^{0.74}$。这里的例外集不能消去，估计也未在本文形式化。
- 若同批有 $T_m\gg D/(\log M)^3$，误收可吸收。把候选总数的下界写到 $T_m$ 上会跳过关键一步。仅把检验改写为行列式或秩的等价条件，还要独立证明有足够多的位置满足它。
- 有限误收例为 $M=15,m=16,d=7$。两端为 463 与 $561=3\cdot11\cdot17$，都通过。此例只针对上述两个因子条件，不要求额外的粗糙性，也不反驳渐近估计。

另一个易混处是量词。若保住和 $4m^2$，但允许偏移从 $d^2$ 改为 $d^2+h$，证明某个 $h$ 可行不能指定 $h=0$。即使检验没有误差，换过窗口或偏移后的计数也不能直接代入上式。这与 [GS05 步长重排](https://github.com/goldbach-proofs-resources/goldbach-grh-circle-toolkit/pull/859) 的共同点是目标坐标，两个算术模型并不等价。

## 二、零点截断：先区分读法与正性

固定同一张高度 5000 的零点表，按公开帖的数值实验，$1561=7\cdot223$ 和 $3439=19\cdot181$ 相加为 5000。两者均通过 2、3、5 预筛，原半整数差读数约为 0.5681 和 0.6431，均超过 $1/3$。把预筛信息用于模 30 插值权后，两者读数的绝对值都低于 $3\cdot10^{-8}$。

| 公开实验的读法 | 5000 的有序对数 | 4 至 5000 有计数误差的偶数数目 |
|---|---:|---:|
| 半整数差 | 792 | 2048 / 2499 |
| 半整数差后预筛 | 256 | 1904 / 2499 |
| 模 30 插值 | 152 | 0 / 2499 |

读法改变消除了这批误判。原读法的反例约束该读法，不能排除同高度的其他核。反过来，即使给出每个位置的精确素性，仍需证明每个目标的反射交集非空。对零点求和而言，读回单点与控制同一目标上的双端乘积是两项要求。表中数据来自原帖，下面的短复算只独立核对算术真值。

## 三、有限精度：连续频带内的近似观测仍可对应两个答案

另取 $N=2100000000000$，$A=525000152849$，三个步长 $h=(2,30,1188)$。在八个数 $A+\sum_{j\in S}h_j$ 中，按 $|S|$ 的偶奇分成两组，分别加入共同伙伴 $N-A$。两组各含五个素数。小数两两相加均小于 $N$，只有偶数组含 $A$，故有序表示数分别为 2 和 0。

令 $F_\pm(t)$ 为两组中 $x^{it}$ 的和。共同伙伴消去，余下是三重有限差分。把三次差分逐次写成导数积分，因
$$
(x^{it})'''=(it)(it-1)(it-2)x^{it-3},
$$
在整段 $|t|\le10^6$ 上有
$$
|F_+(t)-F_-(t)|\le 2\cdot30\cdot1188\,((10^6+2)/A)^3<4.93\cdot10^{-13}.
$$
取两者逐点中值作观测，允许每点复数绝对误差 $2.465\cdot10^{-13}$ 时，两组都与这份观测相容。这是有界误差下的最坏情况。输入是人为选取的素数子集的幂和，未改变真实零点，也未证明精确频带读数不唯一。

## 与社区记录的区别

[单边剩余类分布的反例](2026-12-14-one-sided-residue-obstruction.md) 放松了元素的素性，保留大范围分布统计。第三节保留每个元素的素性，放松为可选择的子集，只要求指定频带内的近似观测。两种反例不能直接拼成一个同时满足全部输入的例子。若要检验联合输入，需要同一对模型同时通过两组约束。

## 复算与交接

Python 3 标准库。试除核对全部九个素数，用整数比较核对频带上界。公开帖中零点求和的复算方法见 [#11212](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/11212)。

~~~python
from math import isqrt, prod
from itertools import product

def prime(x):
    return x >= 2 and all(x % k for k in range(2, isqrt(x)+1))

a, b = 2*16**2 - 7**2, 2*16**2 + 7**2
assert (a,b) == (463,561) and prime(a) and b == 3*11*17
assert all(pow(2, x-1, x) == 1 for x in (a,b))
assert 1561 == 7*223 and 3439 == 19*181 and 1561 + 3439 == 5000
P = {x for x in range(2,5001) if prime(x)}
counts = [sum(n-x in P for x in P) for n in range(4,5001,2)]
assert (len(counts), counts[-1], sum(counts)) == (2499,152,254879)

N, A, h = 2100000000000, 525000152849, (2,30,1188)
groups = [{N-A}, {N-A}]
for bits in product((0,1), repeat=3):
    groups[sum(bits)%2].add(A + sum(x*y for x,y in zip(bits,h)))
points = groups[0] | groups[1]
assert len(points) == 9 and all(prime(x) for x in points)
assert [sum(N-x in S for x in S) for S in groups] == [2,0]
assert prod(h) * (10**6+2)**3 * 10**15 < 493 * A**3
print(counts[-1], sum(counts), [len(S) for S in groups])
~~~

建议补充路线时注明：能否保住同一目标和候选集，误差置零后还缺哪个下界，误差恢复后下界需要多大。三问分别检查目标变动、正性与分辨率。

由 @YueNing0327 据已有研究记录整理，OpenAI Codex（GPT-6）辅助。未主张首创或全链形式化。
