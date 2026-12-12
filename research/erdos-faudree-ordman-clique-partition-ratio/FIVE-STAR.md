# A reduction for the full type with five covers

Use the [profile dual](REDUCTION.md) with five covering labels and
let $x$ maximize $`x^T Yx`$ for a fixed feasible matrix of scores $Y$.
We take the target $`t=5/28`$, since the partition objective
is $`x^T Yx/2`$. Active types are those with positive mass.
Let $U$ be the full type, write $`p_{ij}=(y_{ij})_+`$ and set

```math
 \psi(p)=\min(2p,1),\qquad f(p)=\max(p,2p-0.5858),\qquad K=2t .
```

**Proposition.** If $`x^TYx\gt t`$, one can assign a nonnegative
vector $v_U$ of norm at most one to the full type, using just the
five label coordinates, with the following guarantees.

* Give every singleton its unit label vector. On each active
  full-type to singleton edge, with $`g=\langle v_U,v_i\rangle`$,
  we have $`p_{Ui}-g f(p_{Ui})\le K\psi(p_{Ui})`$.
* Every coordinate of $v_U$ is at least 0.410, and the sum on
  any two different labels is at least 0.835.

The proof uses the [weighted cap argument](FOUR-STAR.md#a-weighted-form-of-the-capped-score-argument)
and a finite check. It leaves pairs not containing the full type
to be handled separately.

## The large star

We first exclude the case in which $U$ and all five singletons
are active, every arm score is at least 0.65, and the sum $P$
of the five arm scores is at least 4.5. Assume all these conditions.

Use $`W_{ij}=\max(y_{ij},-10)`$ as in the weighted cap argument.
Write $`h=-W_{UU}`$. Then $`0.5\le h\le10`$ since
$`P\le 5(1+h)/2`$ by the profiles with two centers.
Choose the test vector and scalar

```math
 z_U=95918,\qquad z_i=17698\ \text{on singletons},\qquad
 z_i=0\ \text{otherwise},\qquad \theta=815595 .
```

For this part alone use vectors on the five label coordinates
and ten triple coordinates. Allocate the following squared norms
to the labels in a type of size $a$, split equally among them,

```math
 (u_1,u_2,u_3,u_4,u_5)=(1,0.600,0.615,0.840,1).
```

Split the remaining squared norm equally among triples meeting the
type in precisely two labels. Each coordinate has clique support.
For sizes $a,b$ and overlap $d$ the inner product is

```math
 d\sqrt{\frac{u_a u_b}{ab}}+
 \left(\binom d2(5-a-b+d)+d(a-d)(b-d)\right)
 \sqrt{\frac{(1-u_a)(1-u_b)}{\binom a2\binom b2(5-a)(5-b)}} .
```

Omit the second term if its denominator is zero. Use the lower
bound $`g_{ij}`$ obtained by rounding both square roots down to
multiples of $`10^{-8}`$ before multiplying by the counts.

Put $`r_i=t(\theta+\sum_k z_k)-(Wz)_i`$. The
[checker](five_star.py) verifies $`r_i\ge0`$ and, for positive
scores $`p=p_{ij}`$,

```math
 \theta(p-g_{ij} f(p))\le
 \tfrac12(\sqrt{r_i}+\sqrt{r_j})^2\,\psi(p).
```

These imply $`x^TYx\le t`$ by the weighted cap argument, which
uses only stationarity and the [local slope inequality](SLOPE.md)
along with the cap. Its proof is unchanged for five labels.

Specifically, the checker takes one unary case per type size and
one pair per feasible $`(a,b,d)`$ with $`a\le b`$ and distinct
types. It reuses the [integer bounds](four_star.py) with the
five-arm data above. The rows are those in the
[four-arm check](FOUR-STAR.md#exact-linear-checks) for the star plus
the tested types, with $`0.5\le h\le10`$, $`4.5\le P\le5`$,
arm floor 0.65 and no extra large-sum cut. The same chords apply.
There are five unary tests and sixteen chord tests for each of
seventeen pairs, with a second set of sixteen for the small-score
branch on each pair except an arm. For the upper branch the auxiliary
variable can take the value $`p-g_{ij}f(p)`$ within $`[-10,10]`$.
All 533 tests use nonnegative multipliers proposed by HiGHS, with
the whole residual bounded in integer arithmetic.

Run `python3 research/erdos-faudree-ordman-clique-partition-ratio/five_star.py`
from the repository root with `highspy==1.16.1` and NumPy.

## Allocating the five entries

On a positive arm score $p$, the required entry is at most

```math
 \frac{p-K\psi(p)}{f(p)}.
```

This is $`1-2K`$ up to one half, then $`1-K/p`$ up to
0.5858, and thereafter

```math
 G(p)=\frac{p-K}{2p-0.5858}.
```

These pieces join and are nondecreasing. We have
$`0.410\lt G(0.65)\lt0.411`$ and $`G(1)\lt0.455`$.

If any arm is inactive or has score at most 0.65, allocate
0.411 there and 0.455 elsewhere. The squared norm is at most one.
Otherwise all arms are active and have scores at least 0.65.
By the large-star exclusion their sum is less than 4.5.
Use the five entries $`G(p_i)`$, one per arm. Their squares sum
to at most $`5G(0.9)^2\lt1`$ by concavity of $`G^2`$ on
$`[0.65,1]`$. Indeed the second derivative has the sign of
$`2K-0.5858-4(p-K)`$, which is negative there.

If at most one of these entries is below 0.425, the two smallest
already sum to at least 0.835. Otherwise raise every entry below
0.425 to 0.425. The squared norm is then at most
$`2(0.425)^2+3(0.455)^2\lt1`$. This proves the proposition.

Written work by Cinna Davis and GPT-6.3 Astra on
[issue #990](https://github.com/1337isnot1337/solved-conjectures/issues/990).
No independent review or Lean verification is claimed.
