# Short monochromatic odd cycles and a simultaneous expansion

**Research on [Erdős #609](https://www.erdosproblems.com/609), [issue #1371](https://github.com/1337isnot1337/solved-conjectures/issues/1371).**
The question of Erdős and Graham is to estimate the largest possible odd girth of a `k`-edge-colouring of the complete graph on $`2^k+1`$ vertices. Here odd girth means the length of a shortest monochromatic odd cycle. See [question (iii), printed page 526](https://users.renyi.hu/~p_erdos/1975-23.pdf#page=12) and the [source and scope notes](sources.md).

The [quadratic upper bound](quadratic-upper.md) applies to every colouring. It uses the bipartite double cover of each colour and factors the overlaps of half-dimensional subspaces. The earlier [Gaussian](gaussian-upper.md) and [random partition](polynomial-upper.md) proofs give the weaker exponents five halves and three. The separate result below is an exact optimum for a specified family of expansions. One new coordinate can increase the lengths of arbitrarily many old coordinates at once. It does not give the order of the unrestricted Ramsey function. The separate expansion argument is self-checked, with no independent review or Lean proof.

For constructions with one odd cycle label per colour a [linear upper bound](cycle-labels.md) holds, including the case when deleting a vertex makes each individual colour bipartite. A [separate obstruction](weight-path-obstruction.md) rules out a class of label assignments that record a position determined by the total weight of the binary word and the number of ones already read.

The [refined upper bound](coefficient.md) gives $23k^2$ for every positive colour count. Separated centres let us reuse weight indices across components, removing the previous linear term. The [complete Lean proof](Erdos609Full.lean) also covers overlapping colour graphs. The [verification guide](coefficient.md#reproduction) describes the standalone build, comparison against the [published theorem with coefficient 16,384](https://github.com/1337isnot1337/solved-conjectures/blob/771568fb6027580e55cb890dc08eb4b76682cced/results/erdos-609-short-odd-cycles/FORMALIZATION.md), axiom audit and kernel replay.

## What an expansion must do

Use the path labels $`1,\ldots,2n`$ for an input coordinate of half-length $`n`$. A pair is served if its labels differ by one in some coordinate. A boundary row has a first or last label in at least one coordinate.

Following [Zhu, Section 2](https://arxiv.org/abs/2402.10025), start with a set of $`2^k`$ boundary rows in a box with $`k`$ coordinates, serving all distinct pairs. In an expansion from one coordinate to $`d`$ coordinates each input label gives $`2^{d-1}`$ rows. Within each input label and between successive labels all distinct copies must be served. At either endpoint all copies must be boundary rows. Thus replacing that coordinate produces $`2^{k+d-1}`$ boundary rows with the same pair property. The original coordinate may take the same value on distinct original rows, but such a pair was already served elsewhere.

Add one all-zero row and interpret the labels in a coordinate of half-length $`a`$ modulo $`2a+1`$. Each pair now has some coordinate with difference $`\pm1`$ modulo its cycle length. Colour the pair by any such coordinate. An odd closed walk of length less than $`2a+1`$ cannot map to that cycle, since its signed steps would have to sum to zero. This gives the Ramsey lower bound and, for equal lengths, an independent set in a strong power of the cycle complement.

The [general limit on a single-coordinate expansion](fixed-dimension.md) says that the shortest output half-length is at most $`n+O_d(\sqrt n)`$ for a fixed number $`d`$ of outputs. In particular, increasing every half-length by a fixed factor greater than one requires at least $`(1/3-o(1))\log_2 n`$ outputs. This uses only the pair and endpoint conditions above, with all columns free. Conversely, a [four-output construction](four-outputs.md) increases the shortest half-length by four using just three additional coordinates, for every odd $`n\ge9`$.

## The simultaneous shift

Take integers $`n\ge1`$ and $`p\ge2`$. For $`1\le t\le2n`$, a binary word $`u=(u_1,\ldots,u_p)`$ and $`b\in\{0,1\}`$, prescribe the first $`p+1`$ coordinates by

```math
 A=t+2|u|,\qquad
 B_j=2t+4\sum_{i\lt j}u_i-u_j+2b,\qquad 1\le j\le p,
```

where $`|u|`$ is the number of ones. Their half-lengths are $`n+p`$ and $`2n+2j-1`$, respectively. Before adding $`2b`$, this is $`p`$ applications of Zhu's map $`(t,u)\mapsto(t+2u,2t-u)`$ to the first coordinate. We shift all the other coordinates together.

**Theorem.** The largest half-length of a single last coordinate completing these prescribed columns to an expansion is

```math
 m=2n-1+\left\lceil\frac{2n}{p-1}\right\rceil.
```

In particular the final list is $`n+p,2n+1,2n+3,\ldots,2n+2p-1,m`$. Optimality allows an arbitrary last label for each individual copy.

### Constructing the last column

With $`r=|u|`$, put

```math
 h(t,r)=\min\left(m,\max\left(1,t+\left\lceil\frac{t-r}{p-1}\right\rceil\right)\right),
 \qquad C=2h(t,r)-b.
```

All columns are in range. At $`t=1`$ the all-zero word has $`A=1`$. Otherwise the first one gives $`B_j=1`$ for $`b=0`$, and $`h(1,r)=1`$ gives $`C=1`$ for $`b=1`$. At $`t=2n`$ the all-one word has maximal $`A`$. Otherwise the first zero gives maximal $`B_j`$ for $`b=1`$, and $`h(2n,r)=m`$ gives maximal $`C`$ for $`b=0`$.

Pairs with equal $`b`$ are served by the original splits. In fact at one split of two equal labels the long outputs of distinct copies differ by one. For consecutive labels the short outputs serve unless the smaller has bit zero and the larger bit one, when the long outputs serve.

Consider a remaining pair $`(t,u,0),(t',v,1)`$ with $`|t'-t|\le1`$. Let

```math
 e_j=v_j-u_j,\qquad D_j=t'-t+2\sum_{i\lt j}e_i.
```

The differences in the old columns are $`D_{p+1}`$ and $`2D_j-e_j+2`$. Suppose none has absolute value one.

* From $`D_j=-1`$ any nonzero step $`e_j`$ serves the pair, so this state would persist and leave a final difference of minus one. This excludes $`t'-t=-1`$.
* From $`D_1=0`$ the walk stays in $`\{0,-2\}`$. A positive step at zero or a negative step at minus two would serve. Hence $`|v|-|u|\in\{0,-1\}`$.
* From $`D_1=1`$ the walk cannot reach minus one and cannot end at one. Hence $`1\le |v|-|u|\le p`$.

In the second case the numerator in the ceiling increases by zero or one. In the third case it changes by an integer between $`1-p`$ and zero, while the term outside the ceiling increases by one. Clipping preserves the resulting relation

```math
 h(t',|v|)-h(t,|u|)\in\{0,1\}.
```

Thus the last labels differ by one. This argument includes witnesses created by the shift from an earlier difference of three.

### Why no longer last column works

Join pairs that still need serving after $`A,B_1,\ldots,B_p`$ are given. Any last column must map each such edge to a unit step. The following edges suffice for the upper bound.

1. At fixed $`t,u`$ one may flip $`b`$.
2. From $`(t,u,0)`$ one may move to $`(t+1,v,1)`$ whenever the support of $`v`$ strictly contains that of $`u`$. Indeed all $`D_j\ge1`$, the long differences are at least three, and $`D_{p+1}\ge3`$.

Start at $`t=1`$ with a word of weight one and $`b=1`$. Its prescribed columns miss the boundary. Increase $`t`$ by one and the weight by one at each forward step of type 2, using type 1 first when needed to have $`b=0`$. Whenever the weight reaches $`p`$, immediately traverse a reversed edge of type 2 to the empty word one layer lower, even if the full word was in layer $`2n`$. Stop in layer $`2n`$ at weight below $`p`$ with $`b=0`$, using a final flip if needed. This endpoint also misses the boundary.

After a reversal the weight is zero. It takes $`p`$ forward steps to the next reversal, so this procedure terminates, including for $`p=2`$. If there were $`q`$ reversals, the number of forward steps is $`2n-1+q`$. The final weight is $`2n-q(p-1)`$, between one and $`p-1`$. Consequently

```math
 q=\left\lceil\frac{2n}{p-1}\right\rceil-1.
```

Every move from bit zero to bit one is a forward step. Since the path starts at bit one and ends at bit zero, its length is $`2(2n-1+q)+1=2m-1`$. Both endpoint labels in the last column must be boundary values, and an odd number of unit steps puts them at opposite ends. A path of this length cannot span a column with more than $`2m`$ labels. This proves optimality.

**Check.** Run `python3 verify.py` from this directory. The [verifier](verify.py) generates the split rows directly and checks the boundary conditions and every required pair. It computes the shortest distance between the two forced boundary sets in the actual graph of missed pairs. The 31 cases include 8,672 rows in total. The finite check tests the formulas, while the argument above covers every parameter.
