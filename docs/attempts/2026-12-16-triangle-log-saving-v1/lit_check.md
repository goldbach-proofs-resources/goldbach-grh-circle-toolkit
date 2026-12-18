> **镜野诗缇SiTsk.、小王123 · 研究手稿 v1**　[目录](../../attempts/2026-12-16-triangle-log-saving-v1.md) · [来源与 MIT 许可](../../attribution.d/2026-12-16-triangle-log-saving-v1.md)　文中结论及证明状态为原稿记录，未经本库认证。

# 查新记录（第 73 轮，2026-12-11）

起因：审阅意见第 6 条，B7 的新颖性只凭通读 Goldston–Suriajaya 2023 一篇。这一轮由一个子代理做检索，主会话抽查了其中两处。

对象：Fujii 平均哥德巴赫公式的误差项 E(N)，Σ_{n≤N} G(n) = N²/2 − 2Σ_ρ N^{ρ+1}/(ρ(ρ+1)) + E(N)。S(N) = E(N) + O(N)（conditional_theorem.md §7）。

## 查的四条

- (A) B7 定理 AA：RH 下 Σ_N φ(log N/log Y)|E(N)|/(N² log²N) ≪ log Y，例外集的对数密度结论。
- (B) B8 定理 A（梗概）：(1/log X)∫_X^{X²} (E(N)/N)² dN/N ≪ log⁴X。
- (C) B3 定理′：NA 只要求在 e^{(log x)^{2/3}} ≤ T ≤ x² 上成立。
- (D) B2 障碍定理：零点排成等差数列的假素数测度，满足零点在线上、密度上界、显式公式、测度非负，而 S_N(N) ~ N log³N/(8π)。

## 结论

- (A)：没找到。没有任何文献对 E(N) 给出几乎所有 N 或对数密度的结论。同类的陈述只在素数定理一侧有：Kerr（arXiv 2301.09053，|ψ(x) − x| 大值的测度），Gallagher 1980（√x (log log x)² 在有限对数测度的集合之外；代理没有核到原文）。
- (B)：没找到。文献里的 L² 估计都是辅助性的（指数和或短弧上的积分，Bhowmik–Schlage-Puchta 引理 3、Languasco–Zaccagnini 引理 1 和 3、Goldston–Yang 引理 7）；Bhowmik–Halupczok 综述里的均方是 G(n) − J(n) 本身的，不是 E 的。
- (C)：在哥德巴赫这一侧没找到。最接近的是 Goldston–Suriajaya 2023 的 Thm 8（下端 e^{√log x}），以及 Goldston–Suriajaya 2022（Res. Number Theory 8，arXiv 2205.06503）关于素数定理的推论 1、2：缩短 T 的范围来换 log，推论 2 要的范围是 T²/log⁴T ≪ x ≪ T^{(log T)^{1/3}}，得到 x^{1/2}(log x)^{3/2}。主会话核对了推论 1、2 的原文，和代理的描述一致。所以这种用范围换 log 的做法已有先例，E(N) 上下端取 e^{(log x)^{2/3}} 的版本没有出现。
- (D)：只有一个弱得多的近亲。Languasco–Zaccagnini 2012（PAMS 140，arXiv 1011.3198）末尾的注记：一个满足他们两个 L² 引理的函数，使他们证明里的 I₃ 那一步只能到 N log³N，所以光靠这些 L² 信息改进不了那一步。它挡住的是圆法证明里的一步，不是构造一个零点在线上、有显式公式和非负性的素数测度。两人和 Bhowmik–Schlage-Puchta 也都用文字说过 log³ 是现有方法的极限。用模型系统当障碍，在素数定理一侧是成熟的做法（Beurling 素数，例如 Broucke–Debruyne–Vindas，Adv. Math. 2020，arXiv 2004.11501），哥德巴赫这一侧没找到。

措辞：这些是检索没有找到，不等于确认是新的。对外说"新"之前，至少还要补上下面"没查到"的几项。

## 检索范围

- 引用 Goldston–Suriajaya 2023（arXiv 2110.14250）和 Goldston–Yang（arXiv 1601.06902）的论文：Semantic Scholar 接口、OpenAlex；
- OpenAlex 里另查了 Languasco–Zaccagnini 2012、Bhowmik–Schlage-Puchta 2010、Brüdern–Kaczorowski–Perelli 2019、Goldston–Suriajaya 2022、Billington 等、Matsumoto–Suzuki、Bhowmik–Ruzsa 的引用；
- zbMATH Open 接口、arXiv 接口、网页检索；Suriajaya 和 Goldston 到 2026 年的论文列表。

读了全文（HTML）的：
- Bhowmik–Schlage-Puchta, Nagoya Math. J. 200 (2010)，arXiv 0806.3295：RH 下 E ≪ x log⁵x，E = Ω(x log log x)；
- Languasco–Zaccagnini, PAMS 140 (2012)，arXiv 1011.3198：RH 下 O(N log³N)，末尾的注记见 (D)；
- Goldston–Yang, arXiv 1601.06902；
- Brüdern–Kaczorowski–Perelli, Trans. AMS 372 (2019)，arXiv 1712.00737：k > 0 的 Cesàro–Riesz 平均的显式公式，k = 0 的式子只是形式上的；
- Bhowmik–Halupczok, ASPM 84 (2020)，arXiv 1809.06920（综述）；
- Billington–Cheng–Schettler–Suriajaya, IJNT 21 (2025)，arXiv 2306.09102（最后约 4% 没读）；
- Goldston–Suriajaya 2022，arXiv 2205.06503；
- Matsumoto–Suzuki, JNT 280 (2026)，arXiv 2409.00888（前一部分）；
- Nguyen, arXiv 2407.18266；Kerr, arXiv 2301.09053；Languasco 综述 arXiv 1606.00860。

只看了摘要或 zbMATH 评论的：Bhowmik–Ruzsa 2018；Bhowmik–Halupczok–Matsumoto–Suzuki 2019；Egami–Matsumoto 2007；Rüppel 2012；Suzuki 2017；Fujii I–III；Goldston–Suriajaya 的光滑平均（2023）；Ikeda–Suriajaya 2025；Bhowmik–Ernvall-Hytönen–Palojärvi；Mossinghoff–Trudgian 2022；Matsumoto arXiv 2101.07446；Bhowmik–Ramaré–Schlage-Puchta 2016；Cantarini–Gambini–Zaccagnini；Han；Migliaccio–Zaccagnini；Nguyen arXiv 2409.13368；Li–Liu arXiv 2610.26756。

主会话另看了两篇的摘要：arXiv 2507.06823（Goldston–Lee–Schettler–Suriajaya，备择假设下的对关联）和 arXiv 2508.10857（Baluyot–Goldston–Suriajaya–Turnage-Butterbaugh，备择假设）。两篇讲零点间距落在半平均间距的倍数上，摘要里没有哥德巴赫平均。

没查到：
- Google Scholar 的被引列表（检索时被机器人验证拦住）；
- Granville 2007/2008 的全文（只有 PDF）；
- Rüppel 2009；
- k > 0 的 Cesàro 平均论文，只看了摘要。

## 对蓝图的改动

B7 末尾、B3 末尾和状态表里的"查新未完成"，改成"检索没找到前人结果（见本文件）"，并保留上面的措辞限制。
