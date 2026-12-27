# FiniteGramTransferKit

**来源与许可。** @YueNing0327，Apache-2.0。由贡献者已有的个人研究稿 `FiniteGramTransfer.lean` 适配，仅依赖 Mathlib，未移植第三方源码，不引入外部公理。不主张有限 Gram 分解的数学首创性。

**[模块](../../lean/GoldbachCircleToolkit/FiniteGramTransferKit.lean)解决的问题。** 在实内积空间中固定一族有限多个向量。若要反复比较不同系数的线性组合，只需一次构造：取完整 Gram 矩阵 `G` 的半正定平方根，令 `J = I − √G`。对任意系数 `x, y`，组合的内积是 `(x − Jx) · (y − Jy)`，原始系数点积减此内积则是 `((2J − J²)x) · y`。两个式子用同一张对称矩阵。没有假设 `J` 是投影，也不保证差额非负。

- `realize_family` 不要求环境空间有限维，也不要求向量线性无关。
- `realize_linear_images` 接收任意实线性映射和有限输入族，不要求映射连续。
- `realize_rows` 将结论写成自然数下标的有限行和。固定索引集与向量族后可共用同一张表，改变位移时只需替换系数。

[调用示例](../../lean/Examples/FiniteGramTransferKitDemo.lean)将线性像的能量上界化为有限二次型的符号检验，并在原始移位相关为零时，用两次行运算表示变换后的相关。

本轮生成模型：OpenAI GPT-6。Harness：OpenAI Codex Desktop（codex-cli 0.180.0）。旧稿的具体生成模型版本未核实；不声称已逐行人工复核。
