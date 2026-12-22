# An exact count for every spacing

[Back to the question](README.md) · [Lean verification](verification.md)

With spacing $`N\ge1`$ and $`K\ge1`$ marks, let $`n=NK`$ and let $`c_n`$ count all completed self-avoiding walks of length $`n`$ starting at the origin. For each cutoff $`h`$, we count the walks for which no line has more than $`h`$ marbles. Call this number $`C_h`$. The answer is

```math
\boxed{F(N,K)=K-\frac{1}{C_K}\sum_{h=0}^{K-1} C_h},
\qquad
\Pr(M=m)=\frac{C_m-C_{m-1}}{C_K}\quad(1\le m\le K).
```

Indeed $`C_K=c_n`$. A walk scoring $`m`$ contributes to exactly $`K-m`$ terms in the sum. Successive differences count walks with score exactly $`m`$.

As a check, take $`N=1,K=3`$. There are $`4\cdot3\cdot3=36`$ walks. After the first two steps, just one of the three possible last steps continues the second in the same direction. The other two give a triangle. Thus $`F(1,3)=7/3`$. Including the start as another marble would change the question.

## Computing the counts

All vertices lie in the finite diamond $`V=\{(x,y)\in\mathbb Z^2:|x|+|y|\le n\}`$. Use one variable $`x_v`$ for each vertex and one $`z_\ell`$ for each distinct line through two vertices of $`V`$. Let $`A`$ be the adjacency matrix of this part of the square grid. Define diagonal matrices by

```math
D_{vv}=x_v,\qquad B_{vv}=\prod_{\ell\ni v}z_\ell.
```

Multiply with commuting variables, discarding any monomial containing $`x_v^2`$ or $`z_\ell^{h+1}`$. Let $`S_h`$ sum the surviving coefficients. With $`e_0`$ the unit vector at the origin, the formula is

```math
C_h=S_h\!\left(x_0 e_0^{\mathsf T}\big[(AD)^N B\big]^K\mathbf 1\right).
```

Start with one term at the origin. Each multiplication by $`AD`$ appends a step and records its destination. A second visit to any vertex, including the origin, kills the term. Each multiplication by $`B`$ increments all line counters at the current vertex. They only increase, so we may discard a term the first time it exceeds the cutoff. Every line with two marbles is represented, and even a single marble lies on some represented line. This leaves exactly the required walks. Two walks producing the same monomial still contribute twice.

The formal version represents a line by its [intersection with the diamond](../../lean/Conjectures/Asides/Xkcd2529Variables.lean). It stores [one row as a list of terms](../../lean/Conjectures/Asides/Xkcd2529Terms.lean), keeping multiplicities by repetition. The [row invariant and counting theorems](../../lean/Conjectures/Asides/Xkcd2529Matrix.lean) prove that these operations give the displayed answer. The [geometric equivalence](../../lean/Conjectures/Asides/Xkcd2529Lines.lean) covers vertical lines and arbitrary real slopes.

## Checking the picture

To compute the 16-step example, cut the walk at the second marble and translate that vertex to the origin. Reverse the first half. Now each half starts at the origin and consists of two four-step pieces. There are 100 possible four-step walks. Keep a pair of halves precisely when each half is self-avoiding and the two share only the origin. Reversing the first half again and translating the starting point to zero gives the [inverse map](../../lean/Conjectures/Asides/Xkcd2529Split.lean).

At the cut, write the marks in chronological order as $`a,0,c,d`$. With $`[u,v]=u_xv_y-u_yv_x`$, the illustrated triple passes the test $`[a,c]-[a,d]+[c,d]=0`$. The other three tests use $`[a,c]`$, $`[a,d]`$ and $`[c,d]`$. If two triples pass, the two lines share at least two distinct marbles and all four are collinear. Excluding those walks gives a disjoint count.

| Only these marbles on the line | Walks |
| --- | ---: |
| 1, 2, 3 | 1,784,000 |
| 1, 2, 4 | 922,528 |
| 1, 3, 4 | 921,336 |
| 2, 3, 4 | 1,705,496 |
| **Total** | **5,333,360** |

For each left half the [Lean computation](../../lean/Conjectures/Asides/Xkcd2529Compute.lean) tests all 10,000 ordered pairs of right pieces in a single packed integer, using 14 bits per field. For a mask of zeroes and ones its residue modulo $`2^{14}-1`$ counts the ones exactly, since $`10000\lt 2^{14}-1`$. The [packing identities](../../lean/Conjectures/Asides/Xkcd2529Radix.lean), [collision checks](../../lean/Conjectures/Asides/Xkcd2529Collision.lean), [area tests](../../lean/Conjectures/Asides/Xkcd2529Aligned.lean) and [extraction of the counts](../../lean/Conjectures/Asides/Xkcd2529Totals.lean) are part of the proof.

For a quick independent calculation, run the [Python program](https://github.com/1337isnot1337/solved-conjectures/blob/27b23150f797ae6e86c43f52f57d825d631162fe/asides/xkcd-2529/split.py) in the [calculator checkout](README.md#reproduce-the-counts). It uses the standard library and needs Python 3.10 or later. Its space and time requirements grow exponentially. Use small inputs.

```sh
python3 split.py 4 4
```

```text
2 11671472
3 5333360
4 240500
walks 17245332
mean 1119584/479037
```

## How many sets of marbles are there?

Let $`B_{N,K}`$ count the distinct unordered sets of marble locations. To recover the histogram, [weight each set by the number of walks producing it](../../lean/Conjectures/Asides/Xkcd2529Grouped.lean). An $`N`$-step displacement $`(x,y)`$ has both $`x+y`$ and $`x-y`$ in $`\{-N,-N+2,\ldots,N\}`$. The displacements determine the marks, so $`B_{N,K}\le (N+1)^{2K}`$.

There is also an exponential saving uniformly in the spacing. For some $`0\lt\delta\lt\mu`$ and $`c\gt0`$ and all sufficiently large $`n=NK`$,

```math
B_{N,K}\,e^{cn}\le(\mu-\delta)^n,
\qquad \mu=\lim_{m\to\infty} c_m^{1/m}.
```

To see why, read the walk backwards from its tip and use the [two short patterns](../../lean/Conjectures/Asides/Xkcd2529Slots.lean) from the [limit argument](limits.md). At spacing one, reroute the longer pattern through the same sites. At larger spacings, the shorter pattern admits corner changes at zero-based positions 2 and 13. Each change alone uses an enclosed empty site. If both positions are marked, $`N`$ divides 11, so $`N=11`$. A third route changes only positions 8 through 10, all unmarked in that case. The allowed [replacements](../../lean/Conjectures/Asides/Xkcd2529Choices.lean) preserve the set of marks and [keep the whole walk self-avoiding](../../lean/Conjectures/Asides/Xkcd2529Remake.lean).

Choose the earliest occurrence and discard all starts overlapping it. At most 18 starts are lost each time. The replacement has the same length, so both choices leave all later disjoint occurrences available. With $`s`$ starts there are at least $`2^{\lfloor s/18\rfloor}`$ [compatible walks](../../lean/Conjectures/Asides/Xkcd2529Fiber.lean). Except on an exponentially small fraction of walks, $`s`$ is at least a positive constant times $`n`$. Bound sets containing a typical walk by dividing the total count by this multiplicity, and bound all remaining sets by the number of exceptional walks. The [exponential estimate](../../lean/Conjectures/Asides/Xkcd2529Grouping.lean) follows from $`\log c_n=n\log\mu+o(n)`$.

For longer walks, [the moment method](approximation.md) estimates the mean using joint line counts and gives a deterministic error bound.
