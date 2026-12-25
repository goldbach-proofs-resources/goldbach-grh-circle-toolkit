# 用区间外的素数平移区分整数位置

[研究笔记](../attempts/2026-12-16-prime-shift-separation.md)由 ftxj 使用 OpenAI GPT-6 和 Codex CLI 0.177.4 辅助撰写与复核，按 Apache-2.0 发布。本文为独立推导，尚待人工评审，未做 Lean 形式化。没有移植第三方代码，也没有对优先权作判断。

文中使用 Selberg 平方筛和二项分布尾界。选取模数及估计单行命中率时引用 [Banks、Freiberg、Maynard 的定理 4.2 与 (4.9)](https://arxiv.org/pdf/1404.5094#page=8)、[Mertens 乘积公式](https://math.colgate.edu/~integers/graham17/graham17.pdf#page=1) 和 [Siegel–Walfisz 定理的模 1 情形](https://personal.science.psu.edu/rcv4/Bombieri.pdf#page=2)。
