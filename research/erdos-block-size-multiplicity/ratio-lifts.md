# Splitting a carrier in two without translation symmetry

OpenAI Codex and Cinna Davis · 27 December 2026

The [translated construction](https://github.com/1337isnot1337/solved-conjectures/blob/1956bfc4c2455ab265bc19d1617aa64a5997bf60/research/erdos-block-size-multiplicity/ratio-matchings.md) forces linear multiplicity. With the same allowable blocks but no invariance, there is an exact construction with maximum multiplicity $`O(n^{3/4})`$. This order is sharp if each carrier is split into at most two blocks. We also quantify how much of each carrier the two largest blocks would have to miss to get closer to the square-root target of [Erdős 734](https://www.erdosproblems.com/734).

## Coordinates

Let $`K`$ be a field of order $`q`$, a power of two, and put $`\eta(z)=z^2+z`$ and $`U=\eta(K)`$. Use the $`n=q(q-1)/2`$ points of $`K^\times\times U`$. Rows are indexed by the first coordinate. Our carriers are
```math
 L(t,u)=\{(r,\eta(tr)+u): r\in K^\times\},\qquad t\in K,\quad u\in U.
```
These are precisely the sets (6) of the translated construction in different coordinates. Send the unordered pair $`\{x,x+d\}`$, $`d\ne0`$, to $`(1/d,\eta(x/d))`$. This is a bijection because $`\ker\eta=\{0,1\}`$.

Cover every pair of points in different rows exactly once by blocks of size at least two, each assigned to a carrier containing it. Let $`M`$ be the largest multiplicity of any size. On each carrier $`L`$ take the two largest assigned blocks, treating absent blocks as empty, and let $`e_L`$ count the points of $`L`$ in neither. Put $`E=\sum_L e_L`$.

**Theorem.** For sufficiently large $`q`$,
```math
 M\gg\frac{q^2}{\sqrt{q+E/q}}. \tag{1}
```
If every carrier has at most two assigned blocks then $`E=O(q^2)`$, so $`M\gg q^{3/2}`$. There are coverings with at most two assigned blocks per carrier and $`M\ll q^{3/2}`$. Both conclusions also hold on adding one whole block per row to complete a pairwise balanced design.

In particular $`M=O(\sqrt n)`$ would require the largest two blocks to miss a positive proportion of all point-carrier incidences. This necessary condition leaves arbitrary splittings open.

## The lower bound

Each point is on $`q`$ carriers. Any two points in different rows $`r,s`$ share exactly two carriers. Subtracting their ordinates gives the equation $`\eta(t(r+s))=v+w`$ for the slope parameter, where $`v,w`$ are the two ordinates. There are exactly two solutions and each determines $`u`$.

At a fixed point in row $`r`$, two through-carriers with parameters $`t,t'`$ distinct have another point in common except when $`t+t'=1/r`$. Indeed a second common point must have row $`s=r+1/(t+t')`$, which works precisely when nonzero. Thus a point can be unused by all assigned blocks on at most two of its through-carriers. Otherwise two unused carriers would share a second point, leaving the pair uncovered. When there are at most two blocks per carrier this proves $`E\le2n`$. More generally,
```math
 E\le 2n+\sum_L\sum_{\substack{D\text{ assigned to }L\\D\text{ after the first two}}}|D|.
```

For (1) we may suppose $`M\le q^{3/2}`$, so the total block count is at most $`q^{5/2}`$. Put signs on each carrier. Give the two largest blocks opposite signs and put a point of their intersection, if any, on the first side. Give unused positions either sign. Let $`W`$ be the matrix with point rows and carrier columns containing these signs on incidences and zero elsewhere.

On each carrier mark the $`e_L`$ leftover positions and the possible intersection point, at most $`e_L+1`$ in total. Away from pairs touching a mark, agreement of signs means that one of the first two blocks covers the pair. The only further pairs covered on this unmarked part have opposite signs and are covered by later blocks. Each such block accounts for at most one unordered pair there, since it meets each of the first two blocks at most once.

A pair in different rows has exactly two common carriers. Its signs agree on exactly one of them unless one of the exceptions just counted occurs. Thus in the absence of exceptions its off-diagonal entry in $`WW^T`$ vanishes. Points in the same row share no carrier. With $`s_L`$ the sum of signs on $`L`$, it follows that
```math
 \sum_L s_L^2=\mathbf1^T WW^T\mathbf1
 \le qn+O\left(q\sum_L(e_L+1)+q^{5/2}\right)
 =O(q^3+qE). \tag{2}
```
Each exceptional pair costs at most two per ordering.

Let $`R=\sqrt{q+E/q}`$. There are $`q^2/2`$ carriers, so (2) gives $`|s_L|=O(R)`$ on all but at most a quarter of them with an absolute constant. There is also $`e_L=O(R)`$ on all but at most a quarter, since $`E/q^2\le R^2/q\le R`$ for large $`q`$. On at least half the carriers both selected sizes are therefore $`(q-1)/2+O(R)`$, allowing empty positions in the list of blocks.

If $`R`$ is at least a fixed small multiple of $`q`$, then (1) already follows from $`M\gg q`$ by counting pairs. Otherwise both selected blocks on the good carriers are nonempty, by taking that multiple sufficiently small. There are $`\gg q^2`$ distinct blocks in a range of $`O(R)`$ sizes, proving (1).

## The construction

Independently for each point $`(r,v)`$ choose one of its two lifts $`(r,z)`$, $`\eta(z)=v`$, with equal probability. Intersect the chosen points with each affine line
```math
 z=tr+b
```
and project the intersection back, keeping sizes at least two. Every pair in distinct rows is covered once because its lifts determine just one line. For $`u=\eta(b)`$ the two lines with intercepts $`b,b+1`$ split $`L(t,u)`$ into complementary pieces. The construction need not use whole stars of the original edge set.

Here is the simultaneous multiplicity estimate. We give details because the two possible lifts of one point are dependent. Write $`X_k`$ for the number of the $`q^2`$ lines having exactly $`k`$ chosen points. Each line count is binomial with parameters $`q-1,1/2`$, so $`\mathbb E X_k=O(q^{3/2})`$ by the central binomial estimate.

For two lines assigned to the same carrier, including a line paired with itself, the sum over $`k`$ of the absolute covariances of their size-$`k`$ indicators is at most two. These give $`O(q^2)`$ in total. For different carriers the lines use at most two common coin tosses. Indeed the projected graphs meet at most twice by the equation $`\eta((t+t')r)=u+u'`$ when $`t\ne t'`$, and are disjoint for $`t=t'`$.

Condition on the common tosses. The two counts are now independent, and each conditional probability of size $`k`$ is a shift $`b_{k-j}`$, $`0\le j\le2`$, of the binomial masses with parameters $`m,1/2`$, $`q-3\le m\le q-1`$, extended by zero. With $`a_k`$ the masses for $`m+1`$ tosses,
```math
 b_k-b_{k-1}=2\left(1-\frac{2k}{m+1}\right)a_k,\qquad
 \sum_k(b_k-b_{k-1})^2\le\frac{4\max_k a_k}{m+1}=O(q^{-3/2}).
```
By telescoping at most two steps, the sum over $`k`$ of the variances of each conditional probability is $`O(q^{-3/2})`$, using $`b_k`$ as a fixed comparison. Cauchy–Schwarz gives the same bound for the sum of absolute covariances of the indicators.

Consequently
```math
 \sum_k\operatorname{Var}(X_k)=O(q^2+q^4q^{-3/2})=O(q^{5/2}).
```
With probability tending to one, $`\sum_k(X_k-\mathbb E X_k)^2\le q^3`$ by Markov's inequality. All sizes then have multiplicity $`O(q^{3/2})`$ simultaneously. This is the random restriction method of [Erdős and Purdy, Theorem 2](https://users.renyi.hu/~p_erdos/1978-42.pdf) with paired choices. Compare the [variance argument for independent retention](https://github.com/llopez-s/erdos-734-sloped-designs/blob/ba66ed52ddbeea92dc48994e83fbca75b158e440/mixed/mixed-quadratics.tex#L508).
