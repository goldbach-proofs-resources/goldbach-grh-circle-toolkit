# Attribution Shard: `DivisorMultiplicityFactorKit`

- **Components**: [`lean/GoldbachCircleToolkit/DivisorMultiplicityFactorKit.lean`](../../lean/GoldbachCircleToolkit/DivisorMultiplicityFactorKit.lean), [`lean/Examples/DivisorMultiplicityFactorKitDemo.lean`](../../lean/Examples/DivisorMultiplicityFactorKitDemo.lean)

## Summary

A function analytic on an open disk `Metric.ball c R` that is not identically zero has finitely many zeros in any smaller closed disk `Metric.closedBall c r` (`r < R`), and on the whole disk it factors as the multiplicity-weighted product over those zeros,

`f z = (∏ ρ ∈ Z, (z - ρ) ^ analyticOrderNatAt f ρ) * g z`,

where the cofactor `g` is analytic on `Metric.ball c R` and nonzero at every zero. This is the multiplicity-aware form of the divisor factorization used across the upstream `Conjectures/**` files: it is the common input for the analytic logarithm of a divisor, the partial-fraction expansion with multiplicity counts, and the zero-counting bounds.

The zero set is produced by the kit itself, not assumed: finiteness comes from the codiscrete-within discreteness of the zero preimage of a nonzero analytic function, restricted to the compact closed disk. The one hypothesis that the naive statement is missing is `hne : ∃ z ∈ Metric.ball c R, f z ≠ 0`; without it `f ≡ 0` is analytic and its zero set on `Metric.closedBall c r` is the whole (infinite) disk, so no `Finset ℂ` can have it as its coercion. The intermediate form `exists_prod_factor` takes the finite zero set as an argument together with the exact set equality, so callers that already know the zeros avoid the finiteness argument.

## Independent authorship

Independently authored by @Dr-HeartBeat; Apache-2.0; Mathlib only.

No upstream source file was copied. The proof is a direct construction (one `if z ∈ Z` cofactor), not the induction on the zero set used by the neighbouring simple-zero kits.

## Mathlib lemmas used

Multiplicity bookkeeping (`Mathlib/Analysis/Analytic/Order.lean`):

- `:63` `analyticOrderNatAt` — `noncomputable def analyticOrderNatAt (f : 𝕜 → E) (z₀ : 𝕜) : ℕ := (analyticOrderAt f z₀).toNat`; this is the exponent in the product.
- `:73` `Nat.cast_analyticOrderNatAt (hf : analyticOrderAt f z₀ ≠ ⊤) : ↑(analyticOrderNatAt f z₀) = analyticOrderAt f z₀`.
- `:77` `analyticOrderAt_eq_top : analyticOrderAt f z₀ = ⊤ ↔ ∀ᶠ z in 𝓝 z₀, f z = 0`.
- `:119` `AnalyticAt.analyticOrderAt_ne_top (hf : AnalyticAt 𝕜 f z₀) : analyticOrderAt f z₀ ≠ ⊤ ↔ ∃ g, AnalyticAt 𝕜 g z₀ ∧ g z₀ ≠ 0 ∧ f =ᶠ[𝓝 z₀] fun z ↦ (z - z₀) ^ analyticOrderNatAt f z₀ • g z` — the local peel at one zero.
- `:148` `AnalyticAt.analyticOrderAt_eq_zero (hf : AnalyticAt 𝕜 f z₀) : analyticOrderAt f z₀ = 0 ↔ f z₀ ≠ 0`.
- `:755` `AnalyticOnNhd.preimage_zero_mem_codiscreteWithin {x : 𝕜} (h₁f : AnalyticOnNhd 𝕜 f U) (h₂f : f x ≠ 0) (hx : x ∈ U) (hU : IsConnected U) : f ⁻¹' {0}ᶜ ∈ Filter.codiscreteWithin U`.

Finiteness of the zero set:

- `Mathlib/Topology/DiscreteSubset.lean:298` `Filter.codiscreteWithin_mono {s₁ ⊆ s} : codiscreteWithin s₁ ≤ codiscreteWithin s`.
- `Mathlib/Topology/DiscreteSubset.lean:524` `IsCompact.finite_sdiff_of_mem_codiscreteWithin (hK : IsCompact K) (hs : s ∈ codiscreteWithin K) : (K \ s).Finite`.
- `Mathlib/Topology/MetricSpace/ProperSpace.lean:39` `ProperSpace.isCompact_closedBall : ∀ x : α, ∀ r, IsCompact (closedBall x r)` (exported unqualified at `:41`).
- `Mathlib/Topology/MetricSpace/Pseudo/Defs.lean:557` `Metric.closedBall_subset_ball (h : ε₁ < ε₂) : closedBall x ε₁ ⊆ ball x ε₂`.
- `Mathlib/Analysis/Normed/Module/Connected.lean:184` `isConnected_ball (hr : 0 < r)`.
- `Mathlib/Analysis/Analytic/IsolatedZeros.lean:212` `AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (hU : IsPreconnected U) (h₀ : z₀ ∈ U) (hf0 : f =ᶠ[𝓝 z₀] 0) : EqOn f 0 U` — forces the order at a zero to be finite.

Analyticity of the product and of quotients:

- `Mathlib/Analysis/Analytic/Constructions.lean:1210` `Finset.analyticAt_fun_prod (N : Finset α) (h : ∀ n ∈ N, AnalyticAt 𝕜 (f n) c) : AnalyticAt 𝕜 (fun z ↦ ∏ n ∈ N, f n z) c`.
- `Mathlib/Analysis/Analytic/Constructions.lean:55` `analyticAt_const`, `:195` `AnalyticAt.sub`, `:683` `AnalyticAt.pow`, `:1128` `AnalyticAt.div`.
- `Mathlib/Analysis/Analytic/Linear.lean:158` `analyticAt_id`.
- `Mathlib/Analysis/Analytic/Basic.lean:492` `AnalyticAt.congr (hf : AnalyticAt 𝕜 f x) (hg : f =ᶠ[𝓝 x] g) : AnalyticAt 𝕜 g x`.

Products over finite sets and removable values:

- `Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean:773` `Finset.mul_prod_erase (s) (f) (h : a ∈ s) : (f a * ∏ x ∈ s.erase a, f x) = ∏ x ∈ s, f x`.
- `Mathlib/Algebra/BigOperators/GroupWithZero/Finset.lean:33` `Finset.prod_eq_zero (hi : i ∈ s) (h : f i = 0) : ∏ j ∈ s, f j = 0`, `:63` `Finset.prod_ne_zero_iff`.
- `Mathlib/Algebra/GroupWithZero/Units/Basic.lean:465` `mul_div_mul_left (a b : G₀) (hc : c ≠ 0) : c * a / (c * b) = a / b`.
- `Mathlib/Algebra/GroupWithZero/Basic.lean:217` `zero_pow (hn : n ≠ 0) : (0 : M₀) ^ n = 0`.
- `Mathlib/Topology/Separation/Hausdorff.lean:295` `Filter.Tendsto.limUnder_eq {f : Filter Y} [NeBot f]` — the removable value of `f / P` at a zero.
- `Mathlib/Analysis/Normed/Field/Basic.lean:276` `nhdsNE_neBot (x : α) : NeBot (𝓝[≠] x)` (instance), so the punctured-neighbourhood limit exists.
- `Init/Core.lean:1172` `ite_eq_left (hc : c) : (ite c t e) = t`, `:1181` `ite_eq_right (hnc : ¬c) : (ite c t e) = e`.

The only axioms used are `propext`, `Classical.choice`, `Quot.sound`: a declaration-by-declaration axiom audit performed locally on that build reports exactly `[propext, Classical.choice, Quot.sound]` for both public declarations.

## Relation to nearest kits

The nearest declaration in main is `factor_inner_divisor` at `lean/GoldbachCircleToolkit/AnalyticDiskDivisorLogDerivKit.lean:72-76`: from `DiffContOnCl ℂ f (Metric.ball c R)` and an arbitrary finite set `Z` of zeros inside `Metric.ball c R`, it returns a `DiffContOnCl` cofactor `g` with `f z = (∏ ρ ∈ Z, (z - ρ)) * g z` for every `z : ℂ`, peeling one simple factor per zero through `factor_linear_zero` at `:44-47`. That file already carries the multiplicity-weighted polynomial `divisorPoly` (`:27-28`, exponent map `m : ℂ → ℕ`) and both of its multiplicity-aware consumers, `jensen_diskDivisor_product_bound` at `:163-169` and `logDeriv_mul_exists_analytic_remainder` at `:321-328`, but each of those takes a factorization `f = divisorPoly Z m * g` as the input hypothesis `hfac`; `factor_inner_divisor` is the only construction from analytic data in that file, and it is multiplicity-free. This kit supplies exactly that construction: `exists_prod_factor` (`DivisorMultiplicityFactorKit.lean:38-43`) returns the cofactor with `f z = (∏ ρ ∈ Z, (z - ρ) ^ analyticOrderNatAt f ρ) * g z`, and `exists_divisorPoly_factor` (`:125-133`) additionally produces `Z` as the exact zero set of `f` in `Metric.closedBall c r` (`r < R`) instead of taking it as an argument. Three further differences are exact: the cofactor is `AnalyticOnNhd ℂ g (Metric.ball c R)` rather than `DiffContOnCl ℂ g (Metric.ball c R)`; it carries `∀ ρ ∈ Z, g ρ ≠ 0`, which `:72-76` does not assert; and the hypotheses are `AnalyticOnNhd ℂ f (Metric.ball c R)` together with `∃ z ∈ Metric.ball c R, f z ≠ 0`, where `:72` assumes `DiffContOnCl ℂ f (Metric.ball c R)` and needs no non-vanishing point. The overlap is the shape "finite zero product times analytic cofactor", and it is not a duplication because the multiplicities `analyticOrderNatAt f ρ` may exceed `1` while `factor_inner_divisor` can only peel each zero once, because the cofactor here is certified nonzero at every zero, and because `Z` is derived from `f` rather than supplied — at the cost of asserting the identity only on `Metric.ball c R`, where `:75-76` asserts it on all of `ℂ`.

The import surface is `Mathlib` only, so the proof here uses neither `dslope` nor `DiffContOnCl` and has no in-repository dependency.

## Reusable declarations

Both are in namespace `GoldbachCircleToolkit.DivisorMultiplicityFactor`.

- `exists_prod_factor` — prescribed zero set, no finiteness argument needed:
  `{f : ℂ → ℂ} {c : ℂ} {r R : ℝ} (hrR : r < R) (hf : AnalyticOnNhd ℂ f (Metric.ball c R)) (hne : ∃ z ∈ Metric.ball c R, f z ≠ 0) (Z : Finset ℂ) (hZ : (↑Z : Set ℂ) = {ρ : ℂ | ρ ∈ Metric.closedBall c r ∧ f ρ = 0}) : ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (Metric.ball c R) ∧ (∀ ρ ∈ Z, g ρ ≠ 0) ∧ ∀ z ∈ Metric.ball c R, f z = (∏ ρ ∈ Z, (z - ρ) ^ analyticOrderNatAt f ρ) * g z`.
- `exists_divisorPoly_factor` — the upstream-shaped form, zero set produced internally:
  `{f : ℂ → ℂ} {c : ℂ} {r R : ℝ} (hr : 0 < r) (hrR : r < R) (hf : AnalyticOnNhd ℂ f (Metric.ball c R)) (hne : ∃ z ∈ Metric.ball c R, f z ≠ 0) : ∃ (Z : Finset ℂ) (g : ℂ → ℂ), (↑Z : Set ℂ) = {ρ : ℂ | ρ ∈ Metric.closedBall c r ∧ f ρ = 0} ∧ AnalyticOnNhd ℂ g (Metric.ball c R) ∧ (∀ ρ ∈ Z, g ρ ≠ 0) ∧ ∀ z ∈ Metric.ball c R, f z = (∏ ρ ∈ Z, (z - ρ) ^ analyticOrderNatAt f ρ) * g z`.

The four theorems in `lean/Examples/DivisorMultiplicityFactorKitDemo.lean` (`divisorPolyFactorConstDemo`, `divisorPolyFactorSqDemo`, `divisorPolyFactorLinearDemo`, `divisorPolyFactorSimpleFormDemo`) are drop-in usage shapes: empty zero set, a double zero with `analyticOrderNatAt = 2`, a simple zero, and the all-simple-zeros collapse to the unweighted product of `factor_inner_divisor`.
