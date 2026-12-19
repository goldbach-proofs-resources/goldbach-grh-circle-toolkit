# TapeLocalityKit

[Module](../../lean/GoldbachCircleToolkit/TapeLocalityKit.lean) · [Example](../../lean/Examples/TapeLocalityKitDemo.lean)

This contribution introduces an absolute-coordinate tape with arbitrary state
and symbol types. The replay proof uses induction on the number of transitions
and the triangle inequality on the integers. The example gives a sharp bound
for reading one bit and returning to the starting cell.

The author account is `YZ-YZ-1995`. OpenAI GPT-6 assisted with the design,
Lean implementation and local checks through the Codex harness. No independent
human review is claimed. The module and example were written for this project,
use Mathlib and are distributed under the [repository license](../../LICENSE).
