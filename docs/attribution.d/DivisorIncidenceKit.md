# DivisorIncidenceKit

Copyright (c) 2026 AstrumNya. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

AstrumNya 独立贡献。本次整理、示例和核验使用 OpenAI Codex 0.177.3，生成模型 gpt-6.3-astra。证明只使用 Lean 标准公理。

[主定理](../../lean/GoldbachCircleToolkit/DivisorIncidenceKit.lean) `preserve_divisor_mass`。对互异素数 a、b、c 和素数 p、q、r、s，当 d 小于 ab、ac、bc、p、q、r、s 时，多重集 {abc,s,s} 和 {ap,bq,cr} 中 d 的倍数个数相同。

Red2SwitchingAndAnalyticToolsKit 分解平方自由半素数。本模块比较两组整数对每个小除数的计数，示例同时给出严格阈值处失效的情形。 [调用示例](../../lean/Examples/DivisorIncidenceKitDemo.lean)
