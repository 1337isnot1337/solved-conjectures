# Recovering a Conway graph from its code over seven elements

**Which Lean result concerns the rank?** [Healy-Gardner, 27 December, Section 5](https://zenodo.org/records/25700718/files/main.pdf#page=13) corrects secondary accounts of Davis’s separate [level-seven calculation](https://github.com/1337isnot1337/conway-99/blob/85bf6860c7e767ed2d54630840b83c185db93557/lean/Conway99LevelSeven.lean#L420-L504). The exclusions there concern even ranks through 32 under explicit algebraic hypotheses. The [companion note](https://github.com/1337isnot1337/conway-99/blob/85bf6860c7e767ed2d54630840b83c185db93557/research/eigenlattices/level_seven.md#L1-L4) leaves 34, 36, 38, 40 and 42. Healy-Gardner [lists additional assumptions](https://zenodo.org/records/25700718/files/main.pdf#page=1) for the later exclusions through 36. These ranks refer to $`I+2A-J`$ over $`\mathbb F_7`$ for a hypothetical 99-graph. They are separate from the transport result in this repository.

[Tracking issue 1352](https://github.com/1337isnot1337/solved-conjectures/issues/1352) · [Ninety-eight real marks](MARKS.md) · [Completion modulo 49](LIFT.md) · [Signed words](SIGNED.md) · [Exact profile bounds](PROFILES.md) · [Source comparison and scope](SOURCES.md) · [Verifier](check.py)

**Research result, 12 December 2026.** Let $A$ be the adjacency matrix of a hypothetical strongly regular graph with parameters $`(99,14,1,2)`$. Over $`\mathbb F_7`$ put

```math
S=I+2A-J,\qquad C=\mathop{\mathrm{im}} S,\qquad K=\ker S=C^\perp.
```

The code $C$ determines the graph, even up to monomial equivalence. More precisely,

1. The nonzero words of $K$ of weight at most 13 are scalar multiples of grid indicators or differences of two prism indicators as specified [here](PROFILES.md#interpreting-small-supports). The minimum distances satisfy $`d(K)\ge9`$ and $`d(C)\ge14`$. No word of $C$ has weight 15.
2. The words of least Hamming weight in $`2\mathbf1+C`$ are exactly the **99 neighborhood words** $`2e_i+4\mathbf1_{N(i)}`$. Their weight is 15. Their unique coordinate with value 2 identifies the center, and the coordinates with value 4 give its neighbors.
3. Every monomial equivalence between codes of two such graphs is a global scalar times a graph isomorphism.

The proof includes a finite certificate in integers. It uses no rank exclusions, choices of a shortest translate or hypotheses on automorphisms. It does not decide whether a graph exists.

The [two projections](INDUCED.md) and [a test on the pair labels](TEN.md) give exact tests for completion from the edges among any 89 or more sites. Passing the tests forces a unique graph up to relabeling the missing sites. No such input is known. See also [98 marks](MARKS.md) for a test using just one projection.

A [separate characterization](LIFT.md) uses just 89 signed words of length 99 with distinct single zero positions, mutually orthogonal modulo 49. These conditions suffice for completion after row and column sign changes. Finding or excluding the 89 words remains open.

There is also a [recovery argument in the full kernel](SIGNED.md) which only uses a small arithmetic table. The [integral lattice of the code](FRAMES.md) has a norm-seven shell and a characteristic minimum of 21 described by two sets of labels. Every orthogonal frame of 99 norm-seven vectors gives a Conway graph with at most the original Seidel rank.

The [differences across edges](SQUARES.md) give a matrix on the 693 edges. Its real rank is 692, while at Seidel rank 36 its rank modulo seven is at most 666. The same comparison gives lower and upper bounds for alternating sums on squares.

## Basic identities

The parameter equation $`A^2+A=12I+2J`$ and the row sums 14 give, over the integers,

```math
S^2=49(I+J),\qquad S\mathbf1=-70\mathbf1 .
```

Thus $`C\subseteq K\cap\mathbf1^\perp`$. Each $`x\in K`$ with coordinate sum $s$ satisfies $`Ax=3x+4s\mathbf1`$ modulo seven. A word in $`s\mathbf1+C`$ has sum $s$ and square $`x^\mathsf T x=s^2`$ since $`99\equiv1`$. The displayed neighborhood words are $`2\mathbf1+2Se_i`$, so belong to the indicated coset.

The [finite profile test](PROFILES.md) leaves only three nonzero symbol counts through weight 15 that satisfy the square condition. Scaling a word of nonzero sum to have sum 2, the counts on symbols $`1,\ldots,6`$ are

```math
(0,1,0,14,0,0),\qquad (3,0,6,0,6,0).
```

At zero sum the only possibility up to scaling is $`(7,0,0,0,0,7)`$. This proves the two assertions about $C$ in part 1.

## Identifying the center

In the first weight-15 pattern, let $i$ have symbol 2 and let $D$ be the 14 sites with symbol 4. Write $`d=\lvert N(i)\cap D\rvert`$. The equation at $i$ gives $`4d\equiv0`$. Every neighbor of $i$ outside $D$ sees at least five points of $D$, because its sum from $D$ is $`1-2`$ modulo seven. Counting two-step walks from $i$ to $D$ gives $`5(14-d)\le28-d`$. Thus $`d=14`$.

## Eliminating the other weight-15 pattern from the coset

Assume $`x\in2\mathbf1+C`$ has the second pattern. Lift $3x$ to the nonnegative integer vector $z$ with values 3 on the three sites of symbol 1, 2 on the six sites of symbol 3 and 1 on the six sites of symbol 5. The sum of $z$ is 27. The projection onto the negative eigenspace gives

```math
u=Ez,\qquad E=\frac{3I-A+J/9}{7},\qquad
7u=3z-Az+3\mathbf1.
```

The formula for the projector follows immediately from the parameter equation. The vector $u$ is integral by the word equation for $3x$. Also $`Su=-7u`$ and $`\sum_i u_i=0`$, so $`z^\mathsf T u\equiv0\pmod7`$ by the coset hypothesis. Hence $`u^\mathsf T u=z^\mathsf T u`$ is a multiple of 14, evenness following from the sum. Since $`Az\ge0`$, positive coordinates of $u$ can only be 1, on sites of weight 2 or 3 in $z$. Thus $`u^\mathsf T u\le21`$.

Suppose the square is 14. By the [short-vector argument](PROFILES.md#interpreting-small-supports), $`u=\mathbf1_P-\mathbf1_Q`$ for disjoint seven-sets. Each point of $Q$ sees four points in $P$ and each site outside the two sets sees at most one. The set $P$ is independent. Put $`b=\sum_{i\in Q} z_i`$, so $`\sum_{i\in P}z_i=14+b`$. Summing the projection identity on $P$ and then counting the same quantity by sites gives

```math
14+3b=\sum_{i\in P}(Az)_i
\le 4b+(27-14-2b)=13+2b.
```

This is impossible. Consequently $`u=0`$ and $`Az=3z+3\mathbf1`$.

The [affine equality test](PROFILES.md#an-affine-equality-test) now shows that $H$, the nine sites with $`z_i\ge2`$, has four neighbors per site inside and one per site outside. Thus $`A\mathbf1_H=3\mathbf1_H+\mathbf1`$, implying $`\mathbf1_H\in K`$. But then

```math
21=z^\mathsf T\mathbf1_H
\equiv6\cdot9\pmod7
```

would follow from $`z\bmod7\in6\mathbf1+C`$. The residues are 0 and 5, respectively. This contradiction completes part 2.

## Monomial equivalence

Permute labels so that a nonsingular diagonal matrix $D$ maps $C$ onto the code of a second graph $G'$. The coordinatewise products of pairs of words in $C$ span $`\mathbf1^\perp`$. Indeed they lie there by self-orthogonality and the squares of the columns of $S$ are $`\mathbf1-e_i`$. Thus self-orthogonality of $DC$ makes the squares of the entries of $D$ constant. Divide out a global scalar and write $`D=\mathop{\mathrm{diag}}(\epsilon_i)`$ with all signs $`\epsilon_i=\pm1`$.

Since $`D=D^{-1}=D^\mathsf T`$, it also maps $K$ to the second kernel. In particular $`\epsilon=D\mathbf1`$ lies in that kernel. Let $b_i$ count neighbors of $i$ in the first graph having the other sign. The signed star $`D(4e_i+\mathbf1_{N(i)})`$ lies in the second kernel. After scaling by $`\epsilon_i`$ it has center 4, $`14-b_i`$ entries 1 and $b_i$ entries $-1$. The [profile test](PROFILES.md) allows only $`b_i\in\{0,10\}`$.

Apply the **first** graph's kernel equation to $`D\mathbf1`$, which belongs to $K$ since $D$ also sends the second kernel back to the first. At each $i$ this gives

```math
4\sum_j\epsilon_j=(18-2b_i)\epsilon_i\pmod7.
```

The four residues $`\pm4,\pm5`$ are distinct. All signs must therefore be the same. The two codes agree, and part 2 recovers the same graph from either. Conversely every scalar times a graph isomorphism induces a monomial equivalence.

## A converse without a symmetry test

There is a Conway graph if and only if there is a self-orthogonal code $`C\subseteq\mathbf1^\perp`$ of length 99 over seven elements with the following balanced selection. For every $i$ choose one word in $`2\mathbf1+C`$ having 2 at $i$, 4 at fourteen other positions $D_i$, and zeros elsewhere. Each position must occur in fourteen of the sets $D_i$.

Necessity follows above. For sufficiency divide the chosen words by 4. Two different resulting words have dot product 2 modulo seven. Put $`b_{ij}=[j\in D_i]+[i\in D_j]`$ and $`h_{ij}=\lvert D_i\cap D_j\rvert`$. Then $`h_{ij}+4b_{ij}\equiv2`$. For $`b_{ij}=0,1,2`$ the least possible nonnegative values of $h_{ij}$ are 2, 5, 1. In particular $`h_{ij}\ge2-b_{ij}/2`$ with strict inequality at 1. Yet

```math
\sum_{i\lt j}h_{ij}=99\binom{14}2
=2\binom{99}2-99\cdot14/2
=\sum_{i\lt j}(2-b_{ij}/2).
```

All inequalities are equalities. Hence the selection is reciprocal with exactly the required intersection numbers. The existence of a code admitting this selection remains open.
