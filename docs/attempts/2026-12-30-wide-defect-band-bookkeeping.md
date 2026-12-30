# Fixed-defect bounds and wide-band summation

Let A be a finite integer set in [1,M]. For triples x and y from A, group
eligible equal-value pairs by their signed defect h. For cubic-value
collisions one may use the difference of linear sums as h. For quartic-value
collisions one may use the difference of square sums. Additional eligibility
restrictions, such as disjointness, can be retained in each slice.

Suppose the count in every fixed slice under consideration is at most
B=C M^ε |A|³ with the same C. The band H<|h|≤2H contains at most
2⌊2H⌋−2⌊H⌋ integer labels, so its count has that many copies of B as an
upper bound. The same argument gives (2⌊M^(1/8)⌋+1)B on the quartic
small-square-defect region |h|≤M^(1/8). Both implications are conditional on
the uniform fixed-slice estimate.

Across all square-sum differences the bound is O(M² B), since |h|≤3(M²−1).
This costs a factor of order M^(15/8) relative to O(M^(1/8) B). It
does not show how many labels are occupied or what the actual counts are.
Obtaining the small-defect scale uniformly in wide bands requires information
about the distribution across labels.

The largest dyadic band contains at least the total count divided by the
number of nonempty bands. The denominator can be of order log M in the
available range. An absolute fraction or a uniform upper bound on the
largest band needs additional evidence. Finite samples describe their
sampled sizes and cannot establish either asymptotic statement.

Enlarging to all equal-value quartic pairs gives a conditional implication
from a uniform sixth-moment bound for the larger count. Inclusion gives no
reverse implication. The counting argument above is paper-checked.

See the public discussions of [square-defect bands](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/8450)
and [cubic defects](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/8302).
