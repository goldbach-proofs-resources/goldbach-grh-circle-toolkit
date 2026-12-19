# Sharp four-corner bounds with a fixed product phase

ZanyDReam, Apache-2.0. Independent Lean implementation prepared with
OpenAI Codex (GPT-6 family) assistance. The only dependency is Mathlib.
Verification is automated with model review. No mathematical priority
or independent human review is claimed.

## Two ways to use the module

Let $a,b,c,d$ be unit complex numbers, $Z=a-b-c+d$ and $ad=bcw$.
The [module](../../lean/GoldbachCircleToolkit/FourCornerPhaseKit.lean)
gives the following two estimates.

* `stable` and `exact_remainder` bound
  $|ad-bc|^2+|a-d|^2+|b-c|^2$ by $16-|Z|^2$ and identify the
  remaining nonnegative squares. The product defect is $|w-1|$.
  Use `weighted` to sum its square with arbitrary nonnegative weights.
* `sharp_with_losses` proves
  $$|Z|^2+|a-d|^2+|b-c|^2\le8+4|1+w|.$$
  The corresponding bound on $|Z|^2$ alone is optimal for every
  prescribed unit $w$ by `exists_eq_sharp_envelope`. For $w=-1$ the
  maximum is eight. For $w=1$ it is sixteen.

The [examples](../../lean/Examples/FourCornerPhaseKitDemo.lean)
show the exact identity when the diagonal products are opposite, exhibit
attainment in that case and bound a weighted family with $|1+w|\le\delta$.

## Proof idea

Set $x=a+d$ and $y=b+c$. Unit norms imply
$\bar x\,ad=x$ and $\bar y\,bc=y$. The real cross term satisfies
$$
 (x\bar y+\bar x y)bcw=xy(1+w).
$$
Thus its absolute value is $|x||y||1+w|$, which is at most $4|1+w|$.
Expand $|x-y|^2$ and apply the parallelogram identity separately to
each diagonal. To attain the upper bound take $a=d$ equal to a square
root of $w$ and $b=c$ equal to a common sign chosen to maximize the
distance of the diagonal sums.

The calculations use elementary complex algebra and the parallelogram
identity. The contribution is the combination of the exact loss identity,
the sharp phase-dependent estimate and its matching construction in one
interface. The unit-norm hypotheses are essential for this normalization.
