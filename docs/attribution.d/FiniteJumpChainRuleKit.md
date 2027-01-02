# FiniteJumpChainRuleKit

Adapted from [StudyingFather’s public proof](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/00d1970d8de640777f5cd187ef17976426b25d5e/lean/Conjectures/Cuts/Refutec7f5db1c0a1c5b4c6ca0a64a.lean)
in commit `00d1970d8de640777f5cd187ef17976426b25d5e`, merged in
[upstream PR #17396](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/17396).
The upstream repository uses Apache-2.0. The source file carries no separate copyright notice.

`GoldbachCircleToolkit.FiniteJump.Context.chain_rule` extends the coordinate jump
identities to any real function of a field with finite range. This version proves
the constant case by integration by parts, so the field and its traces may take
values anywhere in the complex plane. The proof depends only on Mathlib and
uses the standard logical axioms. The example specializes it to a single phase.

StudyingFather used OpenAI GPT-6 with Codex 0.180.0. The checks are mechanical.
No independent human review is claimed.

```text
Copyright (c) 2027 StudyingFather

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
```
