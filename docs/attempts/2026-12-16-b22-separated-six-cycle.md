---
task: L-goldbach-b22-separated-short-factor-residual
outcome: blocked
route: 固定偶数下的长素数二部图
blocker: 两侧顶点边际不确定带符号短权总分
---

# B22 分离短因子：保持两侧边际的六环

2026-12-16（Asia/Shanghai）｜未解决。整理自 @0x8A63F77D 的[公开讨论 #11283](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/11283)，有 AI 协助。本文是有限算术检验，不含 Lean 证明。

[研究台任务](https://www.goldbach.tech/?lemma=L-goldbach-b22-separated-short-factor-residual)已有[同题的 V−W 归约记录](2026-12-11-b22-separated-vw-reduction.md)。这里补的是另一件事：如果只保留每个长素数的搭档总质量，能否恢复短权总分？

## 固定目标及检验范围

固定偶数 $n$，令 $L=1+\log n$、$U=\lfloor n^{1/16}\rfloor$、$m_0=\lfloor n/L^{12}\rfloor$，短权 $c(a)=-\sum_{d\mid a,\ d\le U}\mu(d)$。取讨论帖中的定向窗口：

$$
ap+bq=n,\quad m_0<ap<n-m_0,\quad n^{1/4}<a,b\le n^{1/3},\quad b>a\exp(L^{3/50}),
$$

其中 $p,q>\sqrt n$ 为素数。讨论帖将目标缩到估计这组边的 $\sum c(a)c(b)\log p\log q$，并给出回接冻结余项的纸笔思路；以下有限检验不依赖回接成立。

## 六条边

取 $n=7^{16}+1=33232930569602$，此时 $U=7$、$m_0=0$。以 $p,q$ 为左右顶点，按环顺序列出：

| a | b | p | q | c(a)c(b) |
|---:|---:|---:|---:|---:|
| 3831 | 25781 | 4994407499 | 546889393 | 0 |
| 2789 | 25503 | 6914883607 | 546889393 | 0 |
| 2807 | 25581 | 6914883607 | 540356213 | 0 |
| 3413 | 25571 | 5688684983 | 540356213 | 0 |
| 3977 | 16573 | 5688684983 | 640139407 | 1 |
| 3465 | 24881 | 4994407499 | 640139407 | −2 |

复算可对长因子试除至平方根，逐行代入等式与窗口；此处 $c(x)=-1+\sum_{d\in\{2,3,5,7\}}\mathbf1_{d\mid x}-\mathbf1_{6\mid x}$。

从边质量 $M_{pq}=\log p\log q$ 出发，按顺序交替加减 $\varepsilon$，其中 $0<\varepsilon<\min M_{pq}$。每个顶点一增一减，两侧所有顶点边际都不变，但总分差为 $\varepsilon(0-0+0-0+1-(-2))=3\varepsilon$。

这排除了在允许任意重分配的模型里仅凭两侧边际恢复总分。扰动后的质量不再是题面规定的 $\log p\log q$，所以本例不是 B22 的反例，也不推出实际误差的渐近下界或筛法奇偶障碍。

## 尝试与断点

写 $x=ap$，把两个整除条件合成 $x(n-x)\equiv0\pmod{pq}$。在原定向上展开仍得到 $x/p\equiv n\bar p\pmod q$；交换方向只是镜像配对，不产生独立平均。只估两侧边际，也无法分辨上面的扰动。下一步要在固定 $n$ 下保留真实搭档和两份截断 Möbius 权的联合抵消；能区分六环可以作为检查，但还不是全域 $o(n)$ 的估计。
