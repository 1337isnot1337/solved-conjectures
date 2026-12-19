# An explicit Gaussian range in every rank for the primal type-A lattice

For the integer lattice of coordinate sum zero in $`N`$ coordinates
with the usual norm, put

```math
 P_\alpha(x)=\sum_{\sum m_i=0}\exp\bigl(-\alpha\sum_i(m_i-x_i)^2\bigr),
 \qquad \sum_i x_i=0,\quad m_i\in\mathbb Z .
```

**Theorem.** If $`N\ge4`$ and $`\alpha\ge16/5`$, the global minimizers
are precisely the classes of common coordinate residue $`k/N`$ for
$`k`$ nearest to $`N/2`$. If $`N`$ is even the proof works for
$`N\ge2`$ and $`\alpha\ge4\log 2`$. The odd case $`N=3`$ also follows
from the argument for $`\alpha\ge9\log(3/2)`$.

These classes are the deep holes. Indeed put $`t_i=\{x_i\}`$ and
$`k=\sum_i t_i`$. Subtracting the integer parts gives a nearest-point
problem with integer sum $`k`$. Rounding up the $`k`$ largest entries
has squared error at most $`k-\sum t_i^2\le k-k^2/N`$. To see the
first inequality, the sum of the largest $`k`$ entries is at least
$`\sum t_i^2`$ by maximizing a linear form over vectors in the unit
cube with sum $`k`$. Equality in the second inequality requires a
scalar vector. For a scalar vector, a zero-one rounding is nearest
by convexity. The last bound is largest at the stated levels.

The proof below gives an explicit range independent of rank in
[issue #967](https://github.com/1337isnot1337/solved-conjectures/issues/967).
It replaces a large-rank estimate by two finite comparisons, one
within a level and the other between levels.

## A probability bound at the mean

If independent Bernoulli variables have parameters $`s_i\in[0,1]`$
summing to the integer $`k`$, then the probability of exactly $`k`$
successes is at least

```math
 B_{N,k}=\binom Nk (k/N)^k(1-k/N)^{N-k},
```

with zeroth powers equal to one. This is a special case of [Hoeffding's](https://arxiv.org/pdf/1908.10024#page=3)
comparison for the Poisson binomial distribution. Here is a direct
proof. Minimize the probability on this compact slice, with the
fewest strictly interior parameters at a minimum. Given two interior
parameters with fixed sum, the probability is affine in their
product by conditioning on all other variables. Unless the parameters
are equal, a minimum is possible only for a constant affine function,
in which case moving to a boundary contradicts minimality of the
interior count.

The remaining random variables thus all have the same parameter.
Their mean number of successes $`a`$ and mean number of failures $`b`$
are integers at most $`k,N-k`$, respectively. The probability is
$`B_{a+b,a}`$, interpreted as one for a deterministic sum. This
decreases separately in $`a,b`$. For example, on increasing $`a`$
by one with $`b>0`$ the ratio is

```math
 \frac{(1+1/a)^a}{(1+1/(a+b))^{a+b}}\lt1
```

with numerator one at zero, by monotonicity of $`(1+1/u)^u`$.
This proves the assertion. Also, for fixed $`N`$, $`B_{N,k}`$ is
smallest at the middle levels, since the ratio for increasing
$`k`$ by one is $`(1+1/k)^k/(1+1/(N-k-1))^{N-k-1}`$.

Write $`h(s)=-s\log s-(1-s)\log(1-s)`$, extended by continuity.
For any positive numbers $`b_i`$, the elementary symmetric polynomial
satisfies

```math
 e_k(b_1,\ldots,b_N)
 \ge B_{N,k}\exp\left(\sum_i [h(t_i)+t_i\log b_i]\right)
 \qquad(0\le t_i\le1,\ \sum t_i=k).
```

Indeed for $`0\lt k\lt N`$ choose $`r>0`$ so that the parameters
$`s_i=r b_i/(1+r b_i)`$ sum to $`k`$. The probability just bounded
is $`r^k e_k(b)/\prod_i(1+r b_i)`$. Use
$`\log(1+r b_i)\ge h(t_i)+t_i\log(r b_i)`$ and cancel $`r^k`$.
The endpoints are immediate.

## Permutation orbits and the contribution of the tails

Use the integer sum $`k`$ and the unit-cube coordinates $`t_i`$
above. Define

```math
 R_k=\binom Nk^{-1}
 \sum_{\sum m_i=k}\exp\left(-\alpha\sum_i m_i(m_i-1)\right).
```

For each integer vector of sum $`k`$, the average of
$`\exp(2\alpha\sum_i m_i t_i)`$ over all coordinate permutations
of the vector is at least its average for a zero-one vector with
$`k`$ ones. In fact the averaged function is convex and symmetric
in the vector. If two integer entries differ by at least two,
transfer one unit from the larger to the smaller. This gives a
convex combination of the vector and its transposition and strictly
decreases its sum of squares. Iteration reaches the zero-one orbit.

All weights in $`R_k`$ are constant on each such orbit. Applying
the last comparison and the symmetric polynomial bound with
$`b_i=e^{2\alpha t_i}`$ gives

```math
 \begin{aligned}
 P_\alpha(x)
 &\ge e^{-\alpha(\sum_i t_i^2+k)} R_k\,e_k(b)
\\ &\ge R_k B_{N,k}\exp\left(\sum_i g(t_i)\right),
 \qquad g(t)=h(t)-\alpha t(1-t).
 \end{aligned}
```

Both inequalities are equalities when all $`t_i=k/N`$.

Crucially, the factor $`R_k`$ is minimized at the middle levels.
By the [Jacobi triple product](https://dlmf.nist.gov/20.5),

```math
 \sum_{m\in\mathbb Z} e^{-\alpha m(m-1)} z^m
 =(1+z)\prod_{r\ge1}(1-e^{-2\alpha r})
 (1+ze^{-2\alpha r})(1+z^{-1}e^{-2\alpha r}).
```

The product following $`1+z`$, raised to the $`N`$th power,
has symmetric nonnegative Laurent coefficients $`c_j=c_{-j}`$.
Convergence is absolute on the unit circle. Therefore
$`R_k=c_0+\sum_{j\ge1}c_j[r_j(k)+r_j(N-k)]`$ where

```math
 r_j(k)=\frac{\binom N{k-j}}{\binom Nk}
 =\prod_{l=0}^{j-1}\frac{\max(k-l,0)}{N-k+l+1}
```

and an out-of-range numerator is zero. Each factor on the right
is nonnegative, increasing and convex for real $`k\in[0,N]`$,
where increasing allows equality. So is the product, by applying
the convexity inequalities and using that the factors are ordered
in the same direction. The symmetrized sum is convex and invariant
under reflection about $`N/2`$, proving the claim.

## A supporting line at the middle level

By reflection, using $`1-t_i`$ as representatives if needed, take
$`k\le N/2`$. Put $`p=\lfloor N/2\rfloor/N`$. For $`0\lt p\lt1`$,

```math
 \frac{h(p)+h'(p)(t-p)-h(t)}{(t-p)^2}
 =\int_0^1\frac{1-u}{(p+u(t-p))(1-p-u(t-p))}\,du.
```

The continuous value at $`t=p`$ is understood. The ratio is strictly
convex in $`t`$, since $`1/[s(1-s)]=1/s+1/(1-s)`$. Its maximum
on the unit interval is attained at an endpoint and equals

```math
 \max\left\{\frac{-\log(1-p)}{p^2},
             \frac{-\log p}{(1-p)^2}\right\}.
```

For $`2/5\le p\le1/2`$ both numbers are strictly less than
$`16/5`$. For example, $`-\log(1-v)/v^2`$ is decreasing on
$`[2/5,3/5]`$, since $`v/(1-v)+2\log(1-v)`$ is negative there
(its derivative changes from negative to positive at one half).
At the left endpoint use $`\log(5/3)<64/125`$. The latter follows
by summing the exponential series through degree four at $`64/125`$.
At $`p=1/2`$ the exact endpoint value is $`4\log 2`$, and at
$`p=1/3`$ the larger value is $`9\log(3/2)`$.

Thus in the stated range $`g(t)\ge g(p)+g'(p)(t-p)`$ on the
unit interval. Also $`g'(p)\le0`$ by symmetry and the supporting
line applied to $`1-p`$. For $`p<1/2`$ the inequality for the slope
is strict, since $`1-p`$ is interior and distinct from $`p`$.
Summing and using $`k\le Np`$ gives $`\sum_i g(t_i)\ge N g(p)`$.
The two middle-level comparisons and equality at the scalar
configuration complete the proof.

For the equality assertion, strict supporting-line inequality holds
at every interior point other than $`p`$. At the threshold there
can be endpoint equality, but for a nondeterministic level the
bound on the elementary symmetric polynomial is strict if any
$`t_i`$ is an endpoint, since all tilted probabilities lie in the
open interval. For deterministic levels $`B_{N,k}=1`$ strictly
exceeds its central value. This leaves only the stated classes.

This is a written argument with no independent review or Lean
formalization. For the complementary range see the
[positive contour proof](CONTOUR.md).
