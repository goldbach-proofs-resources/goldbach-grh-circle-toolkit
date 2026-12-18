# 哥德巴赫跨猜想阶段复核：素数移位奇偶信息与 Chen 推论

日期：2026-12-11（Asia/Shanghai）。本阶段补充 [PR #498](https://github.com/goldbach-proofs-resources/goldbach-grh-circle-toolkit/pull/498) 的审查材料，回答这些源码命题能否成为其他著名猜想的组成部分，以及是否已被 Goldbach 证明实际使用。

## 本轮结论

素数采样的 Möbius/Liouville 平均消去触及素数筛中的奇偶信息，是值得核验的跨问题候选；它不是通常整数采样的二点 Chowla 猜想，也不推出孪生素数。Chen 型 Goldbach 终端的例外集界，在数学逻辑上可推出无穷多 Chen 素数，但这一推论是经典已知结论。当前证据未建立两个 Chen 终端被 Goldbach 主终端实际调用的关系。

“源码命题”不等于本报告独立认证了它的证明。没有运行完整上游 Lean 构建或传递公理审计，因此本报告没有确认新的著名猜想突破。

## 固定快照与覆盖

逐项复核下面五个文件，固定提交 6d003e867af9b40493c41a2684201f7b3c2570f2。逐文件 Git blob SHA-1 已与缓存完整 Git 树核对，见 [机器清单](./2026-12-11-goldbach-parity-chen-stage-evidence.json)。本轮尝试取得 6adbc92fe1fbdfe761f1c11e0ffb3c012a2495e4 的完整树与增量未成功，故不把本报告描述为该提交的全量审查，也不称其为当前最新版本。此前全仓覆盖是路径、声明、导入与词法扫描，不是全部证明逐行认证。

## 素数采样消去与 Chowla、孪生素数的关系

[ShiftedPrimeSquareLayers](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/6d003e867af9b40493c41a2684201f7b3c2570f2/lean/Conjectures/Goldbach/ShiftedPrimeSquareLayers.lean#L36570) 的终端对每个固定奇数 d、每个 ε>0，断言充分大 x 时，素数 p≤x 且 d²∣p+2 上的 μ((p+2)/d²) 和的绝对值不超过 ε π(x)。取 d=1 得 Σ_{p≤x} μ(p+2)=o(π(x))。量词是每个固定 d，不能自动升级为任意随 x 增长的 d 的一致估计。

[LiouvilleShiftedPrimes](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/6d003e867af9b40493c41a2684201f7b3c2570f2/lean/Conjectures/Goldbach/LiouvilleShiftedPrimes.lean#L490) 的终端断言 Σ_{p≤x} λ(p+2)=o(π(x))。源码使用平方因子分解，将有界层、中间层和大平方层分别控制；该关联有证明中的分层调用支持，并非只从模块名称推测。

通常二点 Chowla 讨论 Σ_{n≤x} λ(n)λ(n+h)=o(x)。此处取样限于素数，并改变权重和归一化。普通整数平均也无法仅靠限制到稀疏素数子集而保留误差。因此两者不能直接互换。

λ(m)=-1 表示 Ω(m) 为奇数，包含 Ω=3,5,… 的合数。例如 p=43 为素数，但 p+2=45=3²·5 满足 λ(45)=-1，却不是素数。不能把负号项数认作孪生素数数目；还需要隔离 Ω=1 的额外筛信息及正下界。

这些属于与 Hardy–Littlewood–Chowla 型素数移位统计有关的候选结果。尚未独立认证其有效性或新颖性，不能把“涉及奇偶障碍”写成“已突破奇偶障碍并证明孪生素数”。

## 分层阻尼版本的实际依赖与权重限制

[TwinPrimes/LiouvilleShiftTwoMoments](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/6d003e867af9b40493c41a2684201f7b3c2570f2/lean/Conjectures/TwinPrimes/LiouvilleShiftTwoMoments.lean#L34170) 在区间 l<n≤u≤X 的素数上加入 n mod q=r、d²∣n+2 和 0≤t≤1。权值为 μ(m)t^Ω(m) 或 (-t)^Ω(m)，其中 m=(n+2)/d²；q,d≤log(X+2)，误差尺度为 ε π(X)/log log(X+16)。

中间定义 pass 接受函数 w，但最终量词只证明 pass X (fun _ => 1)。不能把终端称为任意外部权重的统一消去。阻尼、区间和剩余类的一致性也不等于任意筛权重的一致性。

比 import 更直接的证据是：最终定理引用 TwinDamping.scored_target；后者在第 34206 行实际调用 uniform_damping_eventually，参数为 TwinDampingPinned.grh_half、grh_goldbach、rh。三个 pinned 引理在第 34170–34179 行从 New.grh 与零点在线性质获得。

因此应记录“证明消费了仓库的 GRH/RH 路线”，不能只因终端没有显式参数就称为无条件定理。本报告未认证 New.grh 或传递闭包，同样也不预先断言它必然是额外公理。导入关系连接 Goldbach 命名的奇偶模块与 TwinPrimes 模块，但尚未建立这些端点通向终端 Goldbach 或孪生素数存在命题的完整声明调用链。

## Chen 型终端的准确逻辑推论

[ChenCoprimeShiftProducts](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/6d003e867af9b40493c41a2684201f7b3c2570f2/lean/Conjectures/Goldbach/ChenCoprimeShiftProducts.lean) 的最终命题：存在 0<δ<1、C>0 和阈值，充分大 X 的 [X,2X] 中，满足 n≡4 mod 6 却不能写成合格 n=p+q 的目标至多 C X^(1−δ)。合格 p,q 为素数，p+2,q+2 各至多两个素因子（计重数），且两者互素。

该剩余类在区间中有线性多个目标，例外为次线性多个，所以有趋于无穷的成功目标。若合格素数 r 只有有限多个，则两合格素数之和有统一上界，与成功目标无界矛盾。因此该源码命题若获认证，确实蕴含无穷多素数 r 使 r+2 为 P₂。

这是 Chen 定理已有的结论类型，不是孪生素数猜想的新证明。两端同时 P₂、互素及几乎处处 Goldbach 表示结构更强，需独立核验；不能由经典 Chen 定理倒推本文件整个命题成立。

[ChenPairAdmissibleShifts](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/6d003e867af9b40493c41a2684201f7b3c2570f2/lean/Conjectures/Goldbach/ChenPairAdmissibleShifts.lean) 还保留局部可容许性：每个素数 ℓ 均有剩余类避开 a(a+h)(n−a)(n−a+k) 的零点。它只控制满足前提的偶数目标。取 h=k=2 推出 Chen 素数无穷性时，仍须验证可容许目标有正密度。

n≡4 mod 6 可逐素数检验：ℓ=2 取奇数 a；ℓ=3 此时 n≡1，四个因子的根只覆盖 0、1，取 a≡2；ℓ≥5 至多四个禁用根，不覆盖全部 ℓ 类。固定移位的对数上界充分大时成立。结合次线性例外界可作上述无穷性推论。这是数学解释，本报告没有新增该推论的 Lean 证明。

## 消费者证据和验证边界

| 方向 | 已看到的证据 | 尚不能声称 |
| --- | --- | --- |
| 平方层到 Liouville | 源码分解及分层估计调用 | 所有传递依赖已内核认证 |
| 奇偶模块到 TwinPrimes | 导入关系；终端实际调用 GRH/RH 路线 | 已推出孪生素数存在性 |
| Chen 到经典 P₂ 无穷性 | 次线性例外集加无界目标的数学推论 | 新的 Chen 定理突破 |
| Chen 到 Goldbach 主链 | 既有导入扫描未找到终端消费者 | 对最新全仓声明依赖已作完全否定认证 |

下一步需固定完整源码，对这些端点运行真实 Lean 编译和 #print axioms，区分实际声明调用、导入闭包与名称关联；再检查从奇偶估计到正下界筛量之间缺少的桥。其他领域增量审查仍未完成。本次不以五文件深读冒充全仓完成。工具库文档检查与单元测试核验交付材料，不认证上述上游数学证明。
