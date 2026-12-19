# 反射 Chowla 与 Corrádi–Kátai 线：阶段交叉核对

日期：2026-12-10（Asia/Shanghai）。本记录把 CGandGameEngineLearner/goldbach-proofs 中已定位的 Liouville/Möbius 终端，与本工具库已有的路线障碍作一致性核对。它是源码审计记录，不是对上游 Lean 证明的重新认证。

## 当前最重要的三层命题

1. BinaryChowlaLiouville.lean 和 BinaryChowlaMoebius.lean 的终端只对充分大的偶数 H 给出反射卷积
   sum_{0<n<H} f(n) f(H-n) = O(H / (log H)^(1-epsilon))，其中 f 分别是 lambda 和 mu。这是加法反射相关，不是通常的固定乘法移位 sum_{n<=X} f(n) f(n+h)。
2. KcTargetThm15TwoLiouville.lean 的另一终端声称对所有充分大的整数 N，对任意 delta > 0 最终有
   |sum_{1<=n<N} lambda(n) lambda(N-n)| <= delta * N。若其完整依赖链通过独立内核和数学复核，这正是 Corrádi–Kátai 二元 Liouville 相关猜想的全 N 版本，而不是只对偶数的中间命题。
3. KcTargetThm15TwoMoebius.lean 是相应的 Möbius 线。MoebiusGoldbachComplement.lean 和 BinaryChowla* 还给出素数取样或偶数反射的组件，但这些组件本身没有把反射相关变成正的素数卷积。

## 与工具库既有障碍的冲突

工具库 docs/route_barriers_2026.json 的 P04-fixed-N-moebius-and-reflected-chowla 仍标记为 open-route：固定大偶数 N 的反射 Chowla 及 mu(N-p) 素数取样需要解决增长移位 h=N 的 shift-transfer、模 N Kloosterman 和及剩余类方差问题。

因此，源码声称的 KcTargetThm15TwoLiouville/BinaryChowla* 与 P04 不是可以自动合并的“同一已知结果”：它们来自不同的上游快照和审计层级。正确的阶段判断是：**上游源码声明已经跨过了工具库台账记录的开放障碍，但该跨越尚未被本次复核认证。** 这应作为最高优先级的复核对象，而不是直接改写 P04 为已解决。

## 依赖和可信度边界

- 选定源码中可见 New.grh、New.zeros_on_line 或 tight_half_plane_of_pinned_GRH 的调用；所以报告应写成“依赖仓库 GRH 路线的源码主张”。
- 当前阶段没有在目标仓库固定快照上完成全量 lake build、终端 #print axioms 传递闭包、独立内核重放或逐行解析数论复核。
- 工具库 P04 的旧障碍记录不能单独反驳上游新终端；反过来，上游文件名、CI 标签和局部源码也不能单独证明障碍已经解决。

## 与其他著名猜想的准确关系

- 反射 lambda(n) lambda(N-n) 是 Goldbach 奇偶路线的算术工具，与固定移位 Chowla、Elliott 猜想和孪生素数猜想不同。
- lambda(p+2) 或 mu(p+2) 在素数样本上的平均消去会触及孪生素数筛法的奇偶信息，但 Omega(p+2) 的奇偶还包含三因子、五因子等合数层，不能推出 p+2 为素数。
- 即使反射相关为 o(N)，仍需独立的素数/von Mangoldt 正性、异常项控制和奇偶拼接，才能得到二元 Goldbach 的存在性结论。
- 若 KcTargetThm15TwoLiouville 的全 N 终端经核验，它应单独标记为 Corrádi–Kátai 方向的重大候选结果；不能把它写成已经解决孪生素数、通常 Chowla 或强哥德巴赫。

## 阶段结论与下一步

当前可发布的结论是：仓库同时包含（a）素数移位的 Liouville/Möbius 奇偶统计，（b）偶数反射 Chowla 型终端，以及（c）源码声称的全 N Corrádi–Kátai 二元 Liouville 终端。这些确实构成对其他著名问题的明确数学关联；其中 (c) 的可信度和新颖性优先级最高，但仍是“待独立认证的源码主张”。

下一步固定每个终端对应的 Git SHA，先编译最小 import 闭包，再分别导出终端和关键 GRH 声明的 #print axioms，最后核对量词、奇偶拼接、异常对计数和增长移位的解析输入。完成前保留 P04=open-route 状态。
