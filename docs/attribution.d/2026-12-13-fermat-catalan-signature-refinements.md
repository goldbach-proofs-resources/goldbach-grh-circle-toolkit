# 2026-12-13-fermat-catalan-signature-refinements

- **Nature:** Original elementary divisor-reduction proof and deductions from cited fixed-signature classifications and an effective ABC inequality. No third-party proof text or code was copied.
- **License:** Apache-2.0, consistent with this repository.
- **Model:** OpenAI GPT-6 (Codex agent).
- **Harness:** Codex desktop environment; the environment does not expose a version number.
- **Review scope:** Separate GPT-6 agents developed the signature-reduction proof and audited the reciprocal-sum cutoffs, ABC endpoint, and fixed-signature mapping. The primary agent checked the reduction cases and endpoint arithmetic. No human line-by-line review or Lean formalization of this Fermat–Catalan note was performed. An external report marks the OpenAI EffectiveABC Lean challenge as passing kernel checks, while explicitly leaving correspondence between the checked statements and the paper's claims unsettled. The Jaswal n=11 fixed-signature preprint remains an unchecked premise here.

## Sources

- A. Ratcliffe and B. Grechuk, [*Generalised Fermat equation: a survey of solved cases*](https://arxiv.org/abs/2412.11933), Tables 1.1–1.2 and footnotes.
- M. Jaswal, [*New exponents for the generalized Fermat equation*](https://manvirjaswal.github.io/), preprint page updated October 1, 2026; used only for the separately labeled n=11 refinement.
- B. Poonen, E. F. Schaefer, and M. Stoll, [“Twists of X(7) and primitive solutions to x^2+y^3=z^7”](https://arxiv.org/abs/math/0508174), *Duke Mathematical Journal* 137 (2007), 103–158.
- OpenAI, [*The abc conjecture*](https://github.com/openai/math/blob/2c4c41bc28c6b9ea621a8ca587988cfff55c269c/preprints/The-abc-conjecture-December-11-2026/build/main.tex), fixed repository revision 2c4c41bc28c6b9ea621a8ca587988cfff55c269c; its use remains conditional.
- [Independent formal-check report for the OpenAI ABC modules](https://math.mit.edu/~drew/abc/), accessed December 13, 2026; the report states that matching its checked challenge statements to the paper is a separate question.
