# A six-sevenths power saving at diameter three

OpenAI Codex and Cinna Davis, 27 December 2026. Written research for [Garbe's linear-defect question](https://arxiv.org/pdf/2611.26037v1#page=21), [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1499).

**Theorem.** Let $`G`$ be a finite simple graph of maximum degree at most $`d`$, diameter at most three, and order $`n`$. Its Moore defect satisfies

```math
f=1+d+d(d-1)+d(d-1)^2-n
      \ \ge\ (8^{-5/7}-o(1))\,d^{6/7} .
```

This improves the [four-fifths power](https://github.com/1337isnot1337/solved-conjectures/blob/3788a15f640543389a46101a072a16cf8531dc32/results/moore-fixed-radius/diameter-three/TRACE-NORM.md). It leaves the linear bound open.

## Setup

It suffices to work along sequences with $`d\to\infty`$ and $`f=o(d)`$. Eventually $`G`$ is $`d`$-regular and of girth at least five. A missing neighbor costs at least $`1+(d-1)+(d-1)^2`$ positions in a tree of nonbacktracking walks to depth three. A triangle or quadrangle gives two walks of length at most two with common endpoints, and appending the same edge outside the cycle gives at least $`d-2`$ distinct endpoints with duplicates.

Write $`A`$ for adjacency, $`J`$ for the all-ones matrix, $`z=d-1`$, and

```math
E=A^3+A^2-2zA-zI-J,\qquad
 s=\frac1n\sum_{x,y} E_{xy}^2 .
```

The entries of $`E`$ count nonbacktracking walks of lengths zero through three in excess of one. In particular $`E`$ is symmetric, nonnegative, has row sums $`f`$ and commutes with $`A`$. The [shifted determinant and second moment comparison](https://github.com/1337isnot1337/solved-conjectures/blob/14b0e7fe2e12c4ea6bfe50b1b98ac517645905ac/research/diameter-three-defect/ENTROPY.md#3-the-shifted-determinant) from [Garbe's method](https://arxiv.org/pdf/2611.26037v1) give

```math
s\ge(1/8-o(1))d. \tag{1}
```

We recall this estimate below. In particular $`f>0`$ and $`s/f\to\infty`$. Call $`(x,y)`$ a repeat if $`E_{xy}>0`$. We count ordered pairs throughout.

## Moving a sequence of repeats

For every positive integer $`h`$ with $`6hf+2\lt d`$ we have

```math
(d-6hf-2)\mathop{\mathrm{tr}}(A E^h)\le n f^h. \tag{2}
```

The trace counts sequences $`v_0,\ldots,v_h`$ of consecutive repeats with $`v_0\sim v_h`$, weighted by $`\prod_i E_{v_{i-1}v_i}`$. We will move all their vertices to neighbors while retaining the weight up to a controlled loss. The injectivity of this operation uses the adjacency of the two ends.

Call an edge bad if it lies on a cycle of length five or six. At most $`2f`$ bad edges meet any vertex. Traversing such a cycle in the direction of that edge gives a path of length three to a repeat, and at most $`2f`$ walks from a vertex go to repeats. Two distinct nonbacktracking walks of length at most three with common endpoints form a five- or six-cycle by the girth condition. In particular a nonbacktracking walk of length three containing a nonbad edge is the unique walk of length at most three between its endpoints.

Fix a repeat $`(u,v)`$ with $`e=E_{uv}`$. On rows $`p\sim u`$ and columns $`q\sim v`$, start with the matrix of entries $`E_{pq}`$. As in the [single-step transport argument](https://github.com/1337isnot1337/solved-conjectures/blob/14b0e7fe2e12c4ea6bfe50b1b98ac517645905ac/research/diameter-three-defect/TRANSPORT.md), every row and column sum is at least $`e`$, and the total is at most $`de+f`$. Indeed

```math
\sum_{q\sim v}E_{pq}=(AE)_{pv}\ge e,\qquad
 (AEA)_{uv}=(A^2E)_{uv}\le de+f,
```

since off-diagonal entries of $`A^2`$ are at most one. The column bound follows by symmetry.

Trim each row to sum $`e`$ by decreasing entries without making any negative. Next trim columns above $`e`$ to $`e`$. The latter operation costs at most $`f`$ in total since the original columns all had sum at least $`e`$. Delete rows with $`up`$ bad and columns with $`vq`$ bad. Also delete columns $`q`$ adjacent to any repeat of $`u`$ other than $`v`$. The latter costs at most $`f`$ columns, since each other repeat and $`v`$ have at most one common neighbor. Denote the remaining matrix, with deleted lines set to zero, by $`M(u,v)`$. It is bounded entrywise by the original block and has the following properties.

* $`M(u,v)/e`$ has row and column sums at most one and total at least $`d-6f`$, since at most $`5f`$ lines were deleted and $`f/e\le f`$.
* At a positive entry $`(p,q)`$, both $`up`$ and $`vq`$ are nonbad. Given $`u`$ and $`q`$, the vertex $`v`$ is recoverable as the only repeat of $`u`$ adjacent to $`q`$.

For a fixed sequence $`v_0,\ldots,v_h`$ in the trace, multiply its $`h`$ successive normalized matrices. The intermediate coordinates range over the same neighbor sets. Discard the row $`p_0=v_h`$ and the column $`p_h=v_0`$ of the product to exclude endpoint reversals. The remaining matrix has total at least $`d-6hf-2`$. Indeed a product of matrices with row and column sums at most one retains that property, and multiplying on the right decreases its total by at most the sum of the row deficits of the new factor. Start from the identity matrix of size $`d`$. The final row and column deletions lose at most two more units.

Undoing normalization, each term is indexed by a lifted sequence $`p_0,\ldots,p_h`$, with $`p_i\sim v_i`$, and contributes at most $`\prod_i E_{p_{i-1}p_i}`$. No positive term from another original sequence can have the same lifted sequence. Indeed $`p_0,v_0,v_h,p_h`$ is a nonbacktracking path containing a nonbad edge. It is uniquely determined by $`p_0,p_h`$. Starting with $`v_0`$, successively recover $`v_i`$ as the unique repeat of $`v_{i-1}`$ adjacent to $`p_i`$. Thus we can bound the sum of all positive terms by the sum of the weights of **all** lifted sequences, namely $`nf^h`$. This proves (2).

## Producing many walks of three repeats

We claim

```math
\mathop{\mathrm{tr}}(AE^3)\ \ge\ (1-o(1))\,\frac{ns^5}{f^4}. \tag{3}
```

For fixed ordered endpoints $`x,y`$ write all the distinct three-edge paths as $`x,a_i,b_i,y`$, $`1\le i\le m=m_{xy}`$. Their interiors are disjoint by the girth. Also $`m-1\le E_{xy}\le m`$, since there is at most one shorter walk. Hence

```math
\sum_{x,y}m(m-1)\ge n(s-f).
```

For every ordered choice of three distinct indices $`i,j,k`$ form the sequence

```math
a_i,\ b_j,\ a_k,\ b_i .
```

Its ends are adjacent, and consecutive pairs are repeats. For example $`a_i,b_j`$ are opposite on the six-cycle $`x,a_i,b_i,y,b_j,a_j`$. The sequences are distinct, even across different endpoints. The common neighbor of $`a_i,a_k`$ recovers $`x`$ and that of $`b_i,b_j`$ recovers $`y`$, each uniquely. The three paths are then determined since their first neighbors are distinct and their last neighbors are distinct. Write $`e_1,e_2,e_3`$ for the three consecutive multiplicities in the sequence. It contributes $`e_1 e_2 e_3`$ to the trace.

Give each such triple weight $`1/(m-2)`$ and denote summation with these weights by $`\int`$. Every ordered pair of distinct indices for $`m\ge3`$ has weight one in each of the projections $`(i,j),(k,j),(k,i)`$. The total mass is at least $`n(s-3f)`$, since pairs with $`m=2`$ cost at most $`2nf`$. Moreover

```math
\int \frac1m\le nf,\qquad \int\frac1{e_\ell+1}\le nf\quad(1\le\ell\le3). \tag{4}
```

For the first bound sum $`m-1`$ over pairs with $`m\ge3`$. For the others use the corresponding projection, for instance $`(i,j)`$ for $`e_1`$. Rotate the ordered six-cycle above by one step. This injects the ordered path pairs into ordered path pairs with endpoints $`a_i,b_j`$. Thus the sum is at most

```math
\sum_{u,v}\frac{m_{uv}(m_{uv}-1)}{E_{uv}+1}
 \le\sum_{u,v}E_{uv}=nf .
```

Zero numerators contribute zero, and $`E_{uv}+1\ge m_{uv}`$. The same rotation works for the other two projections by symmetry of $`E`$.

Restrict to the triples where all four numbers $`m,e_1+1,e_2+1,e_3+1`$ are at least $`\sqrt{s/f}`$. By (4) the discarded mass is at most $`4nf\sqrt{s/f}=o(ns)`$. The remaining mass $`L`$ satisfies $`L\ge(1-o(1))ns`$. With the remaining weights normalized to probability, each of the four numbers has geometric mean at least its harmonic mean, which is at least $`L/(nf)`$. Replacing them by $`m-2,e_1,e_2,e_3`$ costs a factor $`1-o(1)`$ uniformly since $`\sqrt{s/f}\to\infty`$. Taking the arithmetic mean of the product now gives

```math
\mathop{\mathrm{tr}}(AE^3)\ge\int (m-2)e_1e_2e_3
 \ge (1-o(1))L\left(\frac{L}{nf}\right)^4 .
```

The first inequality uses the injectivity above and cancels the weights. This proves (3).

Combining (2) at $`h=3`$ with (3) gives $`f^7\ge(1-o(1))d s^5`$. Substitution of (1) proves the theorem.

## The spectral input

For completeness, put $`F(X)=X^3+X^2-2zX-z`$. The nonprincipal eigenvalues $`\lambda`$ of $`A`$ pair with $`\mu=F(\lambda)`$ of $`E`$, where $`|\mu|\le f=o(d)`$. After division by $`z^{3/2}`$ the equation for $`x=\lambda/\sqrt z`$ is $`x^3-2x+z^{-1/2}(x^2-1)=\mu z^{-3/2}`$. Its solutions stay bounded and are within $`O(d^{-1/2})`$ of the three simple roots of $`x^3-2x`$. Hence the middle eigenvalues are bounded, and the outer ones have $`\lambda=\pm\sqrt{2z}+O(1)`$. From $`\mathop{\mathrm{tr}}(A^2)=nd`$ and $`n\sim d^3`$, their respective counts $`a,b`$ satisfy $`a/n=1/2+O(d^{-1/2})`$ and $`b/a=1+O(d^{-1/2})`$.

The determinant of $`2A+I`$ is an odd integer. Thus the geometric mean of $`|2\lambda+1|`$ over the middle cluster is at least $`(2d+1)^{-1/a}(\sqrt{8d}+O(1))^{-b/a}=(1-o(1))/\sqrt{8d}`$. Since

```math
F(X)-1/8=(X+1/2)(X^2+X/2-2z-1/4),
```

the geometric mean of $`|\mu-1/8|`$ there is at least $`(1-o(1))\sqrt{d/8}`$. The root mean square is at least as large, and removing the shift costs at most $`1/8`$ in that norm. This already gives $`s\ge(1/16-o(1))d`$. Nonnegativity of entries and the diagonal of $`A^2`$ now yield

```math
dns\le\mathop{\mathrm{tr}}(A^2E^2)
 \le d^2 f^2+O(ns)+(2d+O(\sqrt d))\sum_{\mathrm{outer}}\mu^2 .
```

The principal contribution $`d^2 f^2`$ is $`o(dns)`$. At least a fraction $`1/2-o(1)`$ of $`ns`$ is therefore on the outer clusters. The middle contribution is at least $`(1/16-o(1))nd`$, proving (1).
