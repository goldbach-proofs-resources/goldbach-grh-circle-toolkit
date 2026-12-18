# SmoothCompactMellinKit

Contributor `@xiyveyveyve`. Released under Apache-2.0.

This module constructs explicit piecewise-polynomial `C^3` compactly supported cutoff and bump functions (`step3`, `bump3`, `psiDelta`) and proves general cubic vertical Mellin decay (`norm_mellin_le_of_contDiff3`, order `O((1 + |τ|)^{-3})`) as well as Mellin inversion (`mellin_inversion_of_contDiff3`) for arbitrary `C^3` real functions compactly supported inside `(a, b) ⊆ (0, ∞)`.

Unlike `DIDyadicCutoffKit` (smooth `C^∞` dyadic cutoff profiles) and `DIMellinSchwartzKit` (Schwartz log-profile Mellin formulas), this kit requires only `ContDiff ℝ (3 : ℕ)` via explicit three-fold integration by parts and provides polynomial `C^3` plateau weights without exponential bump factors.

AI assistance used Claude/Gemini in Antigravity. Compiled and axiom-audited under Lean `v4.36.0` (`propext`, `Classical.choice`, `Quot.sound`).
