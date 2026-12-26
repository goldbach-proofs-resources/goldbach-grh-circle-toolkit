# TiltedPhaseKit

Sharp tilted disk inequalities and two-moment tests for relative phases with noisy or partially observed data.

[Lean module](../../lean/GoldbachCircleToolkit/TiltedPhaseKit.lean) · [Worked example](../../lean/Examples/TiltedPhaseKitDemo.lean)

Let m ≥ 0 satisfy 2m² = 1. On the complex unit disk, Re z + |z − m| ≤ 2m. `Tilt.optimal` certifies optimality against the two vertices m ± im. `TiltGap.near` controls squared distance to the vertex on the same side of the real axis by 44 times the deficit.

For unit rotations W, `JointPhaseGap.joint_phase_gap` tests 2 Re W − Re(W²) against nonnegative weights. Exact rotation uses 88 times the combined deficit under the square root. `NoisyPhaseGap.noisy_phase_gap` uses 132 times that deficit plus three times the weighted squared mismatch. The test has Lipschitz constant 4 on the disk. A large moment alone need not imply pointwise proximity.

`ObservedPhase.observed_phase_gap` estimates mismatch from two fits to the same observations. `MissingPhase.missing_phase_gap` permits a common upper weight with a correction of four times the missing mass. The demo checks the extremal center and the zero-error phase test.

## Attribution

ZanyDReam, Apache-2.0. Original Lean implementation and examples by this project
with OpenAI Codex (GPT-6.3 Astra). No mathematical priority is claimed.
No third-party proof code was copied or adapted. The module imports only
Mathlib and uses only the standard kernel axiom allowance.
No independent human verification is claimed.
