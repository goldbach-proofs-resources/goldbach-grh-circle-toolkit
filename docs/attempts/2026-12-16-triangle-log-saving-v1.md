# 中心化三角和的对数节省 · 研究手稿 v1

**手稿署名：镜野诗缇SiTsk.、小王123**

令 z(n) = Λ(n) − 1。研究目标是在黎曼猜想假设下，对每个整数 N ≥ 2 控制正整数对 a+b ≤ N 上 z(a)z(b) 的总和，使其绝对值为 O(N log² N)。

这里收录研究草稿、试验记录和失败路线。原稿中关于黎曼猜想、其他定理的证明进度及 Lean 认证的表述均为历史记录，本库未予核实。阅读归约时请保留 RH 及各节明示的额外假设。原稿中提到的程序、数据和操作说明仅供溯源，所需外部文件见原始发布。

## 建议阅读顺序

[原始发布](https://github.com/ShueiTsuki/centered.triangle.log.saving/releases/tag/v1) · [版权与 MIT 许可](../attribution.d/2026-12-16-triangle-log-saving-v1.md)

1. 从[研究概述](2026-12-16-triangle-log-saving-v1/share/研究概述_草稿.md)与[路线图](2026-12-16-triangle-log-saving-v1/route_map.md)了解目标与记号。
2. 对读[条件定理](2026-12-16-triangle-log-saving-v1/conditional_theorem.md)、[障碍模型](2026-12-16-triangle-log-saving-v1/barrier_theorem.md)和[逆向分析](2026-12-16-triangle-log-saving-v1/converse.md)，区分逐点估计、平均估计与反例的适用范围。
3. 讨论结构 L2 时先看[模型定义](2026-12-16-triangle-log-saving-v1/blueprint.md)，再读[单调性手稿](2026-12-16-triangle-log-saving-v1/L2_monotone.md)和[待解决问题](2026-12-16-triangle-log-saving-v1/open_items.md)。

## 文件目录

- [L2_monotone.md](2026-12-16-triangle-log-saving-v1/L2_monotone.md)　L2 的单调性表述（第 73 轮，用户：写成不依赖份额大小的单调性命题）
- [LEDGER.md](2026-12-16-triangle-log-saving-v1/LEDGER.md)　Ledger (internal), state of 2026-12-09
- [NOTES.md](2026-12-16-triangle-log-saving-v1/NOTES.md)　L-goldbach-centered-triangle-log-saving: working notes (2026-12-09)
- [SUMMARY.md](2026-12-16-triangle-log-saving-v1/SUMMARY.md)　三角形和的 log² 问题：现状（2026-12-09）
- [almost_all.md](2026-12-16-triangle-log-saving-v1/almost_all.md)　Round 22: a transfer inequality, the averaged hypothesis, and "almost all N" under RH alone
- [alpoge_route.md](2026-12-16-triangle-log-saving-v1/alpoge_route.md)　Round 19: Alpöge's method (idea 3)
- [arith_lemma.md](2026-12-16-triangle-log-saving-v1/arith_lemma.md)　算术一侧的引理：奇异级数在频带里的能量
- [b_half_tools.md](2026-12-16-triangle-log-saving-v1/b_half_tools.md)　B 半（T7 第二半）的工具：破坏乘性结构以后，零点为什么像随机（第 73 轮，思路稿）
- [band_survey.md](2026-12-16-triangle-log-saving-v1/band_survey.md)　带勘测（BS）：设计与结果
- [barrier_theorem.md](2026-12-16-triangle-log-saving-v1/barrier_theorem.md)　障碍定理：只知道“零点都在临界线上”推不出三角形和的 N·log²N 界
- [bigK_plan.md](2026-12-16-triangle-log-saving-v1/bigK_plan.md)　Plan for K = 10⁸ (Round 73)
- [blueprint.md](2026-12-16-triangle-log-saving-v1/blueprint.md)　已证结果蓝图（第 73 轮整理）
- [bn_theorem.md](2026-12-16-triangle-log-saving-v1/bn_theorem.md)　BN 族：保持精确零点个数的障碍系统
- [bs2/run_notes.md](2026-12-16-triangle-log-saving-v1/bs2/run_notes.md)　BS2 运行笔记（服务器会话，2026-12-14）
- [bs2_spec.md](2026-12-16-triangle-log-saving-v1/bs2_spec.md)　带勘测第二期 BS2：服务器规格（2026-12-14，主会话写）
- [bs2r_spec.md](2026-12-16-triangle-log-saving-v1/bs2r_spec.md)　BS2R：Y‴ 复检、独立区间 Y⁗、相量图数据（服务器规格，主会话写）
- [bs_summary.md](2026-12-16-triangle-log-saving-v1/bs_summary.md)　带勘测与 Farey 谱：结果、算法、想法的总汇
- [conditional_theorem.md](2026-12-16-triangle-log-saving-v1/conditional_theorem.md)　Round 21: no lattice alignment of zeros ⇒ the triangle bound (complete proof)
- [converse.md](2026-12-16-triangle-log-saving-v1/converse.md)　Round 25: is the task equivalent to a pair-correlation bound? (alt_phase_world.py, alt_phase_ra
- [edge_layers.md](2026-12-16-triangle-log-saving-v1/edge_layers.md)　Round 17: the hard edge, layer by layer
- [fallback_TK.md](2026-12-16-triangle-log-saving-v1/fallback_TK.md)　T^K 路线的退路：已证什么、还缺什么（第 73 轮补全）
- [fe_route.md](2026-12-16-triangle-log-saving-v1/fe_route.md)　Round 18: what the functional equation adds (idea 2)
- [fork_falpha/F_alpha_peaks.md](2026-12-16-triangle-log-saving-v1/fork_falpha/F_alpha_peaks.md)　α > 1 时 F(α) 的峰：图像、能证明的比较、证不到逐点的原因
- [fork_falpha/edge_scan.md](2026-12-16-triangle-log-saving-v1/fork_falpha/edge_scan.md)　算术峰簇的起点和终点：多分辨率探索
- [fork_falpha/peak_bound.md](2026-12-16-triangle-log-saving-v1/fork_falpha/peak_bound.md)　峰高的可预期上界：能证明的部分、数值核对与边界
- [lit_check.md](2026-12-16-triangle-log-saving-v1/lit_check.md)　查新记录（第 73 轮，2026-12-11）
- [m1_prime.md](2026-12-16-triangle-log-saving-v1/m1_prime.md)　M1 在素数坐标下重算（第 73 轮末，规则 M1-P）
- [magic/AI_GUIDE.md](2026-12-16-triangle-log-saving-v1/magic/AI_GUIDE.md)　AI_GUIDE
- [needle_theorem.md](2026-12-16-triangle-log-saving-v1/needle_theorem.md)　Needle theorem (Round 49): the torus form of the Riemann–Siegel class conjecture fails — a dich
- [open_items.md](2026-12-16-triangle-log-saving-v1/open_items.md)　证明还差什么：盘点（第 73 轮末，2026-12-12）
- [openai_tensor_route.md](2026-12-16-triangle-log-saving-v1/openai_tensor_route.md)　Round 74: OpenAI's arithmetic tensor geometry (2026-12-13)
- [openai_tools_math.md](2026-12-16-triangle-log-saving-v1/openai_tools_math.md)　OpenAI 张量几何工具的精确说明（供平均 Goldbach 误差项项目参考）
- [r_prime.md](2026-12-16-triangle-log-saving-v1/r_prime.md)　R′ 的证明计划和 (R′-a)（第 74 轮，2026-12-13 UTC 起）
- [real_function.md](2026-12-16-triangle-log-saving-v1/real_function.md)　Round 30: the real S(N) itself, and the direction conjecture (real_function.py)
- [rh_only.md](2026-12-16-triangle-log-saving-v1/rh_only.md)　只用黎曼定理攻原题（第 74 轮起，2026-12-13）
- [route_map.md](2026-12-16-triangle-log-saving-v1/route_map.md)　路线全图（第 73 轮，按用户给的骨架核对后写定）
- [rs_chain.md](2026-12-16-triangle-log-saving-v1/rs_chain.md)　Round 37: from the window lemma to the task (corrected bookkeeping)
- [rs_lemma.md](2026-12-16-triangle-log-saving-v1/rs_lemma.md)　Round 35: plan for proving the unimodular lemma (rs_smallset.py)
- [rs_local.md](2026-12-16-triangle-log-saving-v1/rs_local.md)　Round 40: how the alignment is built, and a local form of the conjecture (rs_local.py)
- [rs_local_global.md](2026-12-16-triangle-log-saving-v1/rs_local_global.md)　Round 41: from windows to the task through Round 21 (local-to-global lemma)
- [rs_maier.md](2026-12-16-triangle-log-saving-v1/rs_maier.md)　Round 43: the Maier idea, and an attempt at (log N)^{3−ε} (rs_maier.py, rs_selfbound.py, rs_sel
- [rs_rigidity.md](2026-12-16-triangle-log-saving-v1/rs_rigidity.md)　Round 33: Riemann–Siegel degrees of freedom limit zero alignment (rs_rigidity.py)
- [rs_stability.md](2026-12-16-triangle-log-saving-v1/rs_stability.md)　Round 38: stability without counting fragile zeros (rs_stability.py)
- [rs_tail.md](2026-12-16-triangle-log-saving-v1/rs_tail.md)　Round 39: the tail estimate (T) — what it is and how far it holds (rs_subset.py)
- [rs_weak.md](2026-12-16-triangle-log-saving-v1/rs_weak.md)　Round 42: the weak version (a log-power saving) and what it reduces to (rs_piececorr.py)
- [screen/screen.md](2026-12-16-triangle-log-saving-v1/screen/screen.md)　筛子：候选工具的三类世界检验
- [share/研究概述_草稿.md](2026-12-16-triangle-log-saving-v1/share/研究概述_草稿.md)　哥德巴赫三角和的 log² 上界：研究概述
- [spread_world.md](2026-12-16-triangle-log-saving-v1/spread_world.md)　Round 24: does positivity protect the zeros above √N? (window_world.py, spread_world.py)
- [step1_J0.md](2026-12-16-triangle-log-saving-v1/step1_J0.md)　第 1 步的精确公式：E_Q 里两点 Kac–Rice 的 J₀ 乘积表示（第 73 轮）
- [step1_lemma.md](2026-12-16-triangle-log-saving-v1/step1_lemma.md)　Step 1: the within-piece inequality — statement file (Round 56)
- [step2_lemma.md](2026-12-16-triangle-log-saving-v1/step2_lemma.md)　Step 2 as five lemmas (draft, Rounds 63–72)
- [steps34_interface.md](2026-12-16-triangle-log-saving-v1/steps34_interface.md)　T^K 路线第 3、4 步：每一步接收什么、交给下一步什么（第 73 轮，只写陈述）
- [within_piece.md](2026-12-16-triangle-log-saving-v1/within_piece.md)　Step 1: the within-piece inequality (Round 54)
