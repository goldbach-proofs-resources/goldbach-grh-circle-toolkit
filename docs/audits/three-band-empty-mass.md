# Three bands can hide the loss of the empty state

Let B₁,B₂,B₃ be nonempty disjoint sets of coordinates. Under a product law μ, coordinate i is selected independently with probability pᵢ∈(0,1). Write vⱼ=∏_{i∈Bⱼ}(1−pᵢ) and assume vⱼ≤1/2 in each band. Put cⱼ=vⱼ/(1−vⱼ). On band j, set fⱼ=1 on the empty selection and −cⱼ otherwise. Each fⱼ has mean zero under μ and absolute value at most one.

Define ν(A)=μ(A)(1−∏ⱼ fⱼ(A∩Bⱼ)). This is nonnegative, has total mass one by independence, and assigns zero weight to the empty state. For any subset D, the difference μ(D⊆A)−ν(D⊆A) is the expectation of the product of the three factors on D⊆A. If D misses one band, the difference vanishes by its mean-zero factor. If D hits every band, the absolute difference is μ(D⊆A)∏ⱼ cⱼ. Consequently, the sum of absolute differences over all D is ∏ⱼ[cⱼ(∏_{i∈Bⱼ}(1+pᵢ)−1)].

For an exact finite example take three bands of three coordinates each, with pᵢ=1/4. Then vⱼ=27/64 and cⱼ=27/37. All containment tests of degree at most two agree, as do all tests of any degree that miss a band. The empty-state mass nevertheless falls from (27/64)^3 to zero. The displayed absolute error formula specifies what an additional all-band error requirement would have to detect.

This is a finite probability model for containment tests, without a claim about actual prime values or about a specific analytic sieve's applicability. It complements [signed fiber bookkeeping](../attempts/2026-12-30-mobius-fiber-signed-loss.md) by preserving all tests missing a band exactly.
