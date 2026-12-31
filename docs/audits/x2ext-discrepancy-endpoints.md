# Endpoint checks for a normalized Chebyshev discrepancy

For a reduced residue class a modulo q, define
R(x) = |φ(q) ψ(x;q,a) − x| / (φ(q) √x). A prime-power sieve can enumerate the jumps of ψ. Certification on a continuous interval also requires the limiting values approaching each jump, along with the ends of the interval.

Indeed, on any positive interval where ψ = C/φ(q) is constant, the signed numerator divided by √x is C/√x − √x. Its derivative is −(C+x)/(2x^(3/2)), which is negative since C≥0. The supremum of its absolute value is therefore achieved at one of the endpoint values or one-sided limits. At a jump the left limit uses the old sum, and the value at the jump uses the updated sum. For integer coverage the last sample before a jump is the preceding integer, when it lies in the interval.

For q=12 and a=5 the first contribution is log 5. On the integer window [1,5], R(4)=1/2 while R(5)=|4 log 5 − 5|/(4√5), about 0.161. On the real window the supremum is at least √5/4, the left limit. Thus post-update samples alone can miss larger discrepancies. Comparing to a bound for |φψ−x| also requires multiplying the reported normalized ratio by φ.

The two programs in the research handoff agreed to reported precision for 21 moduli at both 10^7 and 10^8. The runs measure post-update discrepancies and do not certify both sides of every jump. Floating-point agreement is a reproducibility check; a rigorous numerical certificate still requires a proven rounding enclosure. The full-range claim at 1.2345 × 10^13 remains unverified. This note supplies a mathematical check on what a future certificate must cover.
