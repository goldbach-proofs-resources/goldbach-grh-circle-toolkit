# Prime-field points on a separated quartic

[QuarticStepanov.lean](../../lean/GoldbachCircleToolkit/QuarticStepanov.lean) counts ordered pairs
$(x,y) \in \mathbb F_p^2$ with $P(y)=Q(x)$. Write $N$ for the number of pairs.
If $\deg P=4$, $1\leq\deg Q\leq4$ and $P(Y)-Q(X)$ is irreducible over the
algebraic closure, then

$$
|N-p| \leq 52\sqrt p.
$$

The statement includes small primes and singular curves satisfying these hypotheses.
Use `estimate_of_degree` for arbitrary leading coefficient, `estimate` for monic
$P$, or `count_estimate` for an existing `Forms` structure. In each case the
irreducibility hypothesis is a Lean proposition about a polynomial in $Y$ with
coefficients in $\overline{\mathbb F}_p[X]$.

## Proof and example

The proof uses Stepanov's method. On unramified fibers it bounds the points fixed by
Frobenius and those moved by Frobenius separately. For a moved root, division by
the known linear factor leaves a cubic condition. That condition accounts for
the factor of three in the second dimension inequality. Interpolation by derivatives
ensures the auxiliary polynomial is nonzero.

The [example](../../lean/Examples/QuarticStepanovDemo.lean) applies Eisenstein's
criterion at $X$ to $Y^4-X^3-X$. It derives the estimate for every prime and
shows there are at least 53 affine solutions whenever $p\geq 2809$.

## Source and changes

Proof by allezgavin with Codex (GPT-6.3-Astra).

The starting point is the author's published
[Stepanov.lean in goldbach-proofs](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/35dbe338deefc276261e6f6744487fa454e152b1/lean/Conjectures/Oeis/Sun24K3ConeCollisionEnergy/Stepanov.lean),
licensed under [Apache-2.0](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/35dbe338deefc276261e6f6744487fa454e152b1/LICENSE).
This adaptation keeps the interpolation, tangent derivation and Frobenius arguments.
It changes the parameter choices and the treatment of small primes, reduces the
error constant from 20,048 to 52, and proves invariance under simultaneous
rescaling to handle a nonmonic quartic. The example and the direct interface
for filtered finite sets are included for reuse.

The adaptation and example are distributed under [Apache-2.0](../../LICENSE).
