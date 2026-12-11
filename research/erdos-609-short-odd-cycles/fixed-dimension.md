# A fixed number of new coordinates cannot give a fixed-factor expansion

This is a restriction on lower-bound constructions for [Erdős 609](README.md). Use the box formulation of [Zhu, Section 2](https://arxiv.org/abs/2402.10025). We allow an arbitrary expansion of a single path coordinate, including nonlinear choices of all its output labels.

Take positive integers $`n,d,m_1,\ldots,m_d`$. Put $`r=2^{d-1}`$. Suppose that each input label $`t\in\{1,\ldots,2n\}`$ produces a group $`P_t`$ of $`r`$ rows with labels in

```math
 \prod_{i=1}^d \{1,\ldots,2m_i\}.
```

* In each union of two consecutive groups, any two distinct rows have labels differing by one in some coordinate. Rows count with multiplicity, so this also precludes repeats within such a union.
* Every row of $`P_1`$ and $`P_{2n}`$ has at least one label equal to an endpoint in its coordinate.

**Theorem.** Write $`m=\min_i m_i`$ and $`L=3r`$. Then

```math
 m\le n+1/2+L+2L\sqrt{(n-1)r\binom d2}.
```

In particular $`m\le n+O_d(\sqrt n)`$. No fixed number of output coordinates can increase all the half-lengths by a factor bounded away from one as $`n`$ grows. The increment need not be zero. Zhu's two-coordinate expansion gives $`m=n+1`$. The theorem allows the construction to depend on $`n`$ and makes no assumption about the parities of the copies beyond what the pair condition forces.

## Choosing parities

Take two consecutive groups, or three with the middle group common to two such pairs. In each coordinate, partition the labels appearing in the selected groups into maximal runs of consecutive integers. Each run has span at most $`3r-1`$. In a chosen subset of the coordinates, select one parity independently for each run. A row matches if each of its labels in the chosen coordinates has the selected parity in its own run.

If we use all $`d`$ coordinates, exactly one row matches in each union of two consecutive groups under consideration. Indeed, two rows that differ by one in a coordinate cannot both match there. Fair independent choices give an expected count of $`2^d 2^{-d}=1`$, so every choice gives exactly one.

If we omit coordinate $`i`$, exactly two rows match in each such union and their $`i`$-labels differ by one. All matched pairs must be served by coordinate $`i`$, so there can be at most two. The expectation is now two. The use of runs from a third group preserves both arguments.

## Passing a bound across a common neighbour

Fix real centres $`z_i`$. Give a label $`a`$ in coordinate $`i`$ the score

```math
 e_i(a)=(-1)^a(a-z_i).
```

On each run we can select a parity for which all selected scores are at most $`L`$. On a run entirely to one side of $`z_i`$, take the parity with nonpositive scores, even if absent. A run straddling the centre has span less than $`L`$. Also, scores of two labels of the same parity in a run differ by less than $`L`$.

For any group $`P`$ define

```math
 D(P)=\max\left(L,\ \min_{x\in P}\max_i e_i(x_i)\right).
```

For two consecutive groups at least one has $`D=L`$, by matching in all coordinates with the selections just described. Call a group exceptional if in some row two distinct coordinates have scores less than $`L`$ apart.

For a triple $`A,B,C`$ of consecutive groups, in either order, we claim

```math
 D(A)\le D(C)+2+L\,\mathbf 1_{\{C\text{ exceptional}\}}.
```

Choose a row $`x`$ of $`C`$ minimizing its largest score, and let $`i`$ be a coordinate attaining that score. Omit $`i`$ and make the other selections on all three groups as above, with one change. On each run containing $`x_j`$ in coordinate $`j\ne i`$, take the parity of $`x_j`$.

Thus $`x`$ matches. For any matching row the scores in the selected coordinates are at most $`D(C)+L`$. If $`C`$ is not exceptional they are at most $`D(C)`$, since each $`e_j(x_j)`$ with $`j\ne i`$ is at least $`L`$ below the largest score of $`x`$.

There are precisely two matches in each of $`A\cup B`$ and $`B\cup C`$. At most one is in $`B`$.

* If none is in $`B`$, both matches in $`A`$ have consecutive $`i`$-labels. Their $`i`$-scores sum to $`1`$ or $`-1`$, so at least one is at most $`1/2`$.
* If one is in $`B`$, its $`i`$-label is adjacent to that of $`x`$ and to that of the unique match in $`A`$. Hence these last two labels have the same parity and differ by at most two. The match in $`A`$ has $`i`$-score at most $`D(C)+2`$.

This proves the claim, including the case $`d=1`$.

## Using both endpoints

For $`Z>0`$ choose each $`z_i`$ independently and uniformly from the interval of radius $`Z`$ about $`m_i+1/2`$. At the two end groups we have

```math
 D(P_1),D(P_{2n})\ \ge\ m-1/2-Z
```

by the endpoint condition. A given group has probability at most $`r\binom d2 L/Z`$ of being exceptional. Indeed for two fixed coordinates in one row we can condition on one of the centres, leaving an interval of length at most $`2L`$ for the other.

Start at the left endpoint and take steps of two to the odd index in $`\{n,n+1\}`$. From the right endpoint take steps of two to the even index in the same set. These paths together have $`n-1`$ steps, each path having at most $`n/2`$. At least one of the two destinations has $`D=L`$. Apply the claim along its path, charging exceptional destinations of individual steps on **both** paths. If $`J`$ counts these exceptions, then

```math
 m-1/2-Z\le L+ 2\lfloor n/2\rfloor+LJ.
```

Taking expectations gives

```math
 m\le n+1/2+ L+Z+(n-1)r\binom d2 L^2/Z .
```

The infimum over $`Z>0`$ of the last two terms is $`2L\sqrt{(n-1)r\binom d2}`$. This proves the theorem.

## Consequence for a varying number of outputs

Even for a varying $`d`$, a gain $`m\ge(1+\epsilon)n`$ for fixed $`\epsilon>0`$ requires

```math
 d\ge \left(\frac13-o(1)\right)\log_2 n.
```

Indeed the additive terms are $`O(d\,2^{3d/2}\sqrt n)`$, which are $`o(n)`$ whenever $`d\le(1/3-\delta)\log_2 n`$ for a fixed $`\delta>0`$.

## Several inputs with all pair conditions retained

The same restriction holds for a rule on a whole input box with $`b\le d`$ coordinates of half-lengths $`n_1,\ldots,n_b`$, giving $`2^{d-b}`$ output rows per input point. Suppose distinct copies of the same input and all copies of any two inputs differing by one somewhere must be served. Suppose also that all copies of any boundary input are boundary outputs.

Vary one input coordinate $`j`$ through its whole range. In every other input coordinate independently allow two adjacent labels. Each value of coordinate $`j`$ then gives $`2^{b-1}2^{d-b}=r`$ rows. These are groups as in the theorem with $`n=n_j`$. In particular we may take $`n=\min_j n_j`$.

A rule applied only to a selected family of input rows need not contain these groups. The argument does not impose this restriction on arbitrary good boxes or on general edge-colourings.
