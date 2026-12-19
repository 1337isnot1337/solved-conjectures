# Dyadic families of operations

The input to the quadratic walk is a collection of families of contractions, one for each occurring bit length $k$. All families act on the **same** space. We build them with short descriptions so that sampling takes polynomial time in $n$ even for exponentially small error.

## A fixed starting family for parities

Take a binary linear map on $n$ bits with output length $|X|=O(n)$ a power of four, every nonzero input giving a sign vector of absolute average at most $5/16$. Here a bit $u$ represents the sign $(-1)^u$. The following elementary construction suffices.

Choose the least positive $l$ with $q=2^l$ satisfying $ql\ge16(n+l)$. Then $ql=O(n)$ by minimality. Pack the message into $\lceil n/l\rceil$ coefficients over $\mathbb F_q$, zero-padding at the end, and evaluate at every element of the field. A nonzero polynomial so obtained vanishes on at most $q/16$ inputs. Use any binary basis and encode each field value by $r$ binary linear forms, with $r$ the least power of two at least $256l$ making $qr$ a power of four.

To choose the forms, for each nonzero input $w$ to this inner map let $T_w$ be its eventual sum of signs. Under independent uniform forms the expectation of
```math
 \sum_{w\ne0}\left((3/2)^{T_w}+(3/2)^{-T_w}\right)
```
is $2(q-1)(13/12)^r<(3/2)^{r/4}$. For instance $(13/12)^4/(3/2)<15/16$ and $r\ge256l$. Fix forms one by one by trying all $q$ possibilities and keeping a choice that does not increase conditional expectation. Remaining terms contribute the known factor $(13/12)$ for each remaining form. Thus every $|T_w|<r/4$. This gives the required bias after concatenation. The computation takes polynomial time in $n$, including finding the field by testing binary polynomials of degree $l$ for irreducibility. The average is over the square $X$ of $qr$ positions.

For a nonzero test vector let $D$ be the resulting diagonal sign matrix on $X$. Use the lazy degree-16 square walk of [the square-walk estimate](https://github.com/1337isnot1337/solved-conjectures/blob/caf063cd5c1acdbcee08803ef7efb953d8e768a7/research/permutation-group-expanders/tools.md#amplify-a-gap), based on [Gabber–Galil, as recorded by Hoory–Linial–Wigderson, Theorem 8.2](https://www.cs.huji.ac.il/~nati/PAPERS/expander_survey.pdf). Explicitly on the square of residues modulo $\sqrt{|X|}$ take the four permutations
```math
 (x,y)\mapsto(x+2y+c,y),\qquad(x,y)\mapsto(x,y+2x+c),\qquad c=0,1,
```
their inverses and eight copies of the identity. The 256-step transition $P$ satisfies $`\|P-J\|\le(31/32)^{256}<1/64`$ for the averaging projection $J$. Therefore
```math
 \|PDP\|\le\|JDJ\|+2/64 <1/2 .
```
A sample from this average costs $d_0=2048$ bits. It acts by a permutation, with a sign at the intermediate position. The permutation and the $n$-bit column giving this sign by inner product can be computed without the test vector. Along any sequence of such samples, just add the visited columns modulo two.

## A short internal walk

More generally, start with any family of contractions $W$ indexed by $d_0$ bits with $`\|\mathbb E W\|\le1/2`$. For every sufficiently large $k$ we construct a family $U$ indexed by exactly $k$ bits with
```math
 \|\mathbb E U\|\le2^{-k/2+O(\sqrt k\log k)}
 \le 2^{-(k-k^{3/4})/2}.
```
Each sample is a product of $O(k)$ members of $W$. We include the argument for exact binary lengths. It uses the register reuse of [Cohen and Cohen](https://doi.org/10.4230/LIPIcs.CCC.2026.21) and a bilinear update.

Let $a$ be the smallest power of two at least $\sqrt k$, put $m=\lceil\log k\rceil$ and use $m$ registers each of $2ad_0$ bits. Use the available bits to initialize all registers uniformly and perform
```math
 \ell=\left\lfloor\frac{k-2ad_0m}{2a}\right\rfloor
```
updates with $2a$ fresh bits each. Ignore any leftover bits. Use the first $\ell$ letters of the word built by starting empty and replacing the previous word $W'$ by $W',j,W'$ for $j=1,\ldots,m$. Every interval has a letter occurring exactly once, by taking the largest letter present. Indeed between two occurrences of a letter there is a larger one. After an update use its scheduled register as the $2a$ successive indices of members of $W$ and apply their product. The resulting controlled operation is a contraction. Averaging that register alone gives an operator of norm at most $2^{-2a}$.

Write $F=\mathbb F_{2^a}$. Identify the register bits in order with $d=2d_0m$ field coordinates. For large $k$ we have $d<a$. At each update sample independent $u,v$ uniformly in $F$ and add the vector
```math
 (u v,\ u v^2,\ u v^{2^2},\ldots,\ u v^{2^{d-1}})
```
to the register vector. Every Fourier character has the form $(-1)^{\mathrm{Tr}(\sum_i \alpha_i y_i)}$ for the absolute field trace. The eigenvalue of a nontrivial character under this average is
```math
 \Pr_v\left[\sum_{i=0}^{d-1}\alpha_i v^{2^i}=0\right]\le2^{d-1-a},
```
by first averaging over $u$ and then counting roots of a nonzero polynomial. The trace pairing is nondegenerate because the trace polynomial is nonzero of degree less than $|F|$ and multiplication by a nonzero field element is bijective. No simultaneous spectral estimate is assumed from the individual registers.

Let $P_0$ denote averaging all these registers. Write their transition as $K=P_0+Z$ with $`\|Z\|\le\lambda=2^{d-a}`$. Both terms commute with every individual register average because updates are translations. The average product on the original space is obtained by starting constant in the registers, alternating $K$ and the controlled operations and projecting onto constants at the end. Expand every $K$ as above. Between successive full projections, including the initial and final ones, consider a stretch of $g\ge1$ controlled operations. There are $g-1$ internal copies of $Z$. For the unique letter in this interval, slide the corresponding individual averages from both ends through all other operations up to its sole occurrence. This replaces its controlled operation by its average, with norm at most $2^{-2a}$. Thus the stretch costs at most $\lambda^{g-1}2^{-2a}\le\lambda^g$. An extra initial $Z$ annihilates constants. Summing at most $2^\ell$ terms gives
```math
 (2\lambda)^\ell\le 2^{-k/2+O(\sqrt k\log k)} .
```
The register initialization, the rounding and the $d+1$ lost bits per update are included here.

The field used for large $a$ can be built by successive quadratic extensions. At each stage find a basis element $b$ of trace one by trying the basis. The image of $x\mapsto x^2+x$ has codimension one and trace zero, so $x^2+x+b$ is irreducible. With a tower of height $\log a$, basic multiplication takes polynomial time in $a$ by the constant number of smaller multiplications per level. Computing traces, building the tower and following the walk take polynomial time in $k$. There is no enumeration of the $2^a$ field elements in this part.

These operators have the bounds required in the [path sum](summation.md) since $k=k_h=(Mh)^4$ there. They return to the original space after averaging their internal bits. In an individual sample only the selected product of starting operations on that space is used.
