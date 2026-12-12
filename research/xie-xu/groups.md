# Ultra-log-concavity with up to two repetitions

**Partial theorem for [Xie and Xu, Conjecture 4.4](https://arxiv.org/pdf/2408.09152v2#page=15), 12 December 2026.** The construction gives unbounded-rank examples outside both the two-matroid intersection theorem and the conditional antipodal-pairs criterion. It also tests a possible [one-element induction](marginals.md). The unrestricted question in [issue 206](https://github.com/1337isnot1337/solved-conjectures/issues/206) remains open in this work.

## The systems

Take $`t\ge2`$ groups of $`m\ge2`$ points each, and one marker. For the ordinary points of a set, let the support be the groups met and the excess be the number of ordinary points minus the support size.

* With the marker, allow exactly excess zero.
* Without it, allow every set of excess zero or one. At excess two the repeated groups contain either a triple in one group or a pair in each of two groups. Choose an arbitrary catalogue of such patterns of actual points. Allow exactly the sets whose repeated groups give a listed pattern. No larger excess is allowed.

**Theorem.** Give each ordinary point weight one and the marker arbitrary weight $`L\ge0`$. The feasible set weight totals $`I_j`$ at size $`j`$, divided by $`\binom nj`$, are log-concave for $`n=mt+1`$. If the catalogue is full, the same holds after deleting any one ordinary point and using the smaller order $`n=mt`$.

The systems are downsets. For additive 2-augmentation take feasible $`S,T`$ with $`|T|\ge |S|+2`$. If $`T`$ meets a group outside the support of $`S`$, add a point in that group. This preserves every repeated group. Otherwise, writing $`s`$ for the support size of $`S`$, we have $`s+2\le |S|+2\le |T|\le s+2`$. Thus $`S`$ is an unmarked transversal, and $`T`$ is unmarked with excess two on the same support. Any point of $`T\setminus S`$ creates just one repetition. Deletion preserves the axiom.

## Why the examples matter

For the full catalogue with at least three groups still having two or more points, the system cannot be the intersection of two ordinary matroids. Select a pair in each of three such groups. Each pair together with the marker must be a circuit of one of the two matroids, since it is forbidden but every proper subset is allowed. Two circuits must belong to the same matroid. Circuit elimination at the marker gives a dependent subset of the union of their ordinary pairs, which is allowed. Thus [Schweitzer's Corollary 1](https://arxiv.org/abs/2608.23262) does not cover these examples.

The full catalogue with $`m=2`$ and one deletion has $`t-1`$ pairs, a singleton group and the marker. Write $`F_j`$ for the number of feasible $`j`$-sets having a feasible complement. For $`t\ge3`$,

```math
 \begin{aligned}
 F_t &= 2\big(2^{t-1}+(t-1)2^{t-2}\big),
 \\ F_{t-1} &= (t-1)2^{t-2}+\binom{t-1}{2}2^{t-3}+2^{t-1}.
 \end{aligned}
```

Indeed the marked side omits $`h`$ pairs entirely and takes one point from every other pair, with $`h\le2`$ for the complement to be feasible. If it takes the singleton with indicator $`d`$, its size is $`t-h+d`$. Balance uses $`(h,d)=(0,0),(1,1)`$, counting either side. For a size difference of two the possibilities are $`(1,0),(2,1),(0,1)`$, counting just the smaller side. At $`t=7`$ the comparison $`7\cdot512\ge8\cdot496`$ fails, and $`F_t/F_{t-1}`$ tends to zero. This rules out the sufficient criterion of [Kahn and Neiman, Theorem 1](https://arxiv.org/abs/0907.0243). Earlier examples of this obstruction by [Schubr](https://doi.org/10.5281/zenodo.25038396) and in the [oakplank note](https://github.com/oakplank/mathematics/blob/main/combinatorics/xie-xu-rank-five/ten-point-example/proof.md) are intersections of two matroids.

For another test, use the full catalogue without deletion and $`L=1`$. Consider the cross ratio $`X_i`$ of [the marginal reduction](marginals.md) at the marker $`i`$ and index $`k=t+1`$. Put

```math
 U=(m-1)/2,\qquad V=(m-1)(m-2)/6,\qquad
 H_s=sV+\binom s2 U^2 .
```

On $`s`$ fixed groups the unmarked counts of excess zero, one, two with exactly that support are $`m^s`$ times $`1,sU,H_s`$ respectively. Hence $`I_{k-1}^+/I_k^+=t/m`$, $`I_{k+1}^-=m^t H_t`$ and $`I_k^-=m^t(tU+(t/m)H_{t-1})`$. This gives

```math
 X_i=\frac{H_t}{mU+H_{t-1}}=\frac{10}{9}\quad\text{when }m=t=4.
```

Thus a uniform upper bound of one cannot close that induction. The stronger necessary lower bound in the reduction when the marker is in no top set would be $`2k/(k+1)=5/3`$ at this index, so this example does not reach it.

## Counting and proof of the theorem

Let $`A,B\in[0,1]`$ be the allowed fractions of the possible triples and two-pair patterns, respectively. Set the triple fraction to zero if there are no triples. For $`0\le j\le t+2`$ write $`u=t-j+2`$, and $`(j)_s`$ for the falling factorial. Define

```math
 \begin{aligned}
 C &=24m^2u(u-1)+12m(m-1)(j)_2 u,
 \\ D &=4(m-1)(m-2)(j)_3,
 \\ E &=3(m-1)^2(j)_4,
 \\ M &=24mLj u,
 \\ Q(j,u)&=C+AD+BE+M .
 \end{aligned}
```

Then

```math
 I_j=\frac{m^j t!}{24m^2 j!\,u!} Q(j,u).
 \tag{1}
```

Indeed, choosing support of size $`s`$ contributes $`\binom ts m^s`$ before the repetition factor. For no repetitions use $`s=j`$, for one use $`s=j-1`$ and multiply by $`sU`$, and for two use $`s=j-2`$ and multiply by $`AsV+B\binom s2U^2`$. The fractions apply to the totals because every pattern of the same type has the same number of extensions by singleton groups. The marker term is $`L\binom t{j-1}m^{j-1}`$. Infeasible support sizes contribute zero. These give (1) by cancelling factorials.

For a full catalogue and one deletion put $`p=mt`$ and replace $`Q`$ by

```math
 Q'(j,u)=(p-j)(C+D+E)+(p-j+1)M
```

and divide the right side of (1) by $`p`$. By transitivity on the ordinary points the deleted point occurs in fractions $`j/p`$ and $`(j-1)/p`$ of the unmarked and marked sets, respectively, on nonempty levels of each type.

At $`j=1`$ the desired inequality follows from the sum of squares bound for the weights, since all pairs are allowed. Beyond $`t+1`$ the next level is empty. For $`2\le j\le t+1`$ substitution of (1) gives the equivalent polynomial inequality, using $`Q'`$ throughout in the deletion case,

```math
 (n-j)(u+1)Q(j,u)^2
 -(n-j+1)u Q(j-1,u+1)Q(j+1,u-1)\ge0.
 \tag{2}
```

The factors follow from the adjacent product of the factorial prefactors divided by the square of the central one, namely $`ju/((j+1)(u+1))`$.

**Exact polynomial certificate.** Put $`m=z+2`$, $`u=y+1`$, $`t=j+u-2`$. Use separately $`j=2`$ and $`j=x+3`$. In the case without deletion put $`A=a/(1+a)`$, $`B=b/(1+b)`$ and multiply each $`Q`$ by $`(1+a)(1+b)`$. This covers fractions below one, with endpoints following by continuity. The variables $`x,y,z,L,a,b`$ are nonnegative. The [standard-library verifier](group_check.py) expands the left side by integer additions and exponent convolution. The complete coefficient sign check gives the following counts.

| System | Index | Positive | Negative |
|---|---|---:|---:|
| Arbitrary catalogue | 2 | 645 | 0 |
| Arbitrary catalogue | at least 3 | 3331 | 0 |
| Full, one deletion | 2 | 130 | 0 |
| Full, one deletion | at least 3 | 939 | 0 |

This proves (2) on the entire parameter ranges, completing the computer-assisted proof. Run `python3 research/xie-xu/group_check.py` from the repository root. The independent enumeration in the same file checks both types of counts for 28 small systems, checks the downset and augmentation axioms when the order is at most ten, and verifies the two numerical examples. These finite tests are supplementary. There is no Lean verification or independent review.
