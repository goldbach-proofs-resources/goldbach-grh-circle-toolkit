# Exact finite-window power-sum collision counts

Run `python research_handoff/tools/exact_collision_numerics.py --M 64 --power 4`.
The window is the integer interval from 1 through M. Triples are ordered and may
repeat coordinates in the full collision and joint-fiber totals. The
distinct-coordinate count requires all six coordinates to differ. It counts
ordered pairs, while the defect-band histogram counts unordered pairs of ordered
triples. A positive square-sum defect d enters band j when
d^8 > M and 2^j ≤ d < 2^(j+1).

The implementation groups sorted triples and weights them by the number of
distinct permutations. Two distinct injective triples give 72 ordered pairs
when they have disjoint coordinates. The band histogram counts 36 unordered
pairs for that pair of sorted triples. Joint fibers use a pair of integer
keys. These calculations are finite-window experiments.

Independent brute-force enumeration of pairs of ordered triples matched all
reported statistics for M=1 through 10 and powers 1 through 5. For M=64 and
power 4 there are 1,316,124 ordered equal pairs, including 40,032 ordered
pairs with six distinct coordinates. The experiment records 45,544 joint
fibers and a largest joint fiber of 24.

An independent Python implementation prepared with OpenAI Codex from the
standard power-sum collision counting problem. Apache-2.0.
