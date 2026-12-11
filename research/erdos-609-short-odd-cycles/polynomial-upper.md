# A polynomial upper bound for short monochromatic odd cycles

**Unrefereed proof, 11 December 2026.** This is a one-sided result for [Erdős–Graham, question (iii), p. 526](https://users.renyi.hu/~p_erdos/1975-23.pdf#page=12), tracked in [issue 1371](https://github.com/1337isnot1337/solved-conjectures/issues/1371). It leaves the matching lower bound open. See the [source audit](sources.md) for the earlier bounds. No independent review or Lean verification is claimed.

**Theorem.** For every integer $`k\ge1`$, every edge-colouring of $`K_{2^k+1}`$ in $`k`$ colours has a monochromatic odd cycle of length at most $`1024k^3+1`$.

The proof assigns a subspace of relative dimension one half to each vertex in each colour. Multiplying these dimensions across the colours leaves room for precisely $`2^k`$ mutually independent subspaces. The difficulty is that nearby orthogonality of individual pairs gives poor control when there are exponentially many pairs. We correct a whole block of pairs at once. A random partition makes the correction exact in expectation, and the unused colours bound the norm of each block.

## 1. Half-dimensional subspaces

Write $`N=2^k+1`$, $`D=512k^3`$, $`a=(\log N)/D`$ with natural logarithms. Suppose for a contradiction that each colour graph on the common vertex set $`V`$ has no odd cycle of length at most $`2D+1`$. Its balls of radius $`D`$ are bipartite by distance parity. Indeed, an edge within a parity class would give a closed odd walk of length at most $`2D+1`$, which contains an odd cycle no longer than the walk.

In one such graph with distance $`d`$, define vectors in $`\mathbb R^V`$ by

```math
 f_x(z)=\max\{e^{-a d(x,z)}-1/N,0\},\qquad
 w_x(z)=(-1)^{d(x,z)} f_x(z),\qquad
 v_x=w_x/\|w_x\|_2.
```

Set both entries to zero at infinite distance. The norm is at least $`1-1/N`$. For an edge $`xy`$, wherever either weight is positive both distances are at most $`D`$ and their parities are opposite. The weights differ there by at most $`a(\max(f_x(z),f_y(z))+1/N)`$, using $`1-e^{-a}\le a`$. Thus, with $`M=\max(\|w_x\|_2,\|w_y\|_2)`$,

```math
 \|w_x+w_y\|_2\le a(2M+N^{-1/2})\le3aM,\qquad
 \|v_x+v_y\|_2\le 6a.
```

The second estimate follows by first dividing both vectors by the larger norm and then using the reverse triangle inequality.

For completeness take $`N`$ pairwise anticommuting self-adjoint involutions $`\Gamma_j`$ on $`H=(\mathbb R^2)^{\otimes N}`$. For the $`j`$th use the tensor product with $`Z=\mathrm{diag}(1,-1)`$ before position $`j`$, the two-by-two swap matrix $`X`$ there and identities after it. Each has trace zero and anticommutation follows from $`XZ=-ZX`$. Consequently $`\Gamma(v)=\sum_j v_j\Gamma_j`$ squares to $`\|v\|_2^2 I`$. The matrices

```math
 P_x=\tfrac12(I+\Gamma(v_x))
```

are orthogonal projections of rank $`\dim(H)/2`$. All unmarked matrix norms below are operator norms. We have

```math
 \|P_x+P_y-I\|\le 3a\qquad (xy\text{ an edge}).
```

Write $`P_{ix}`$ for the projections in colour $`i`$, using a separate copy $`H_i`$ of this space for each colour.

## 2. A local correction equal to one on edges

Set $`R=\lceil4\log N\rceil\le6k`$. For one colour choose a uniform radius $`r\in\{1,\ldots,R\}`$ and an independent uniform permutation of the vertices. Assign each $`x`$ to the first vertex of its closed $`r`$-ball in this permutation. Call that vertex its centre. A cluster is the set assigned to a given centre, and its two sides are the parities of distance to the centre. Those sides are independent in this colour. No connectedness within a cluster is needed.

Call $`x`$ padded if all its neighbours in the colour have the same centre as $`x`$. For fixed $`r`$ this holds if the first vertex in $`B_{r+1}(x)`$ belongs to $`B_{r-1}(x)`$. With $`b_j=|B_j(x)|`$, its failure probability after averaging is at most

```math
 \frac1R\sum_{r=1}^R(1-b_{r-1}/b_{r+1})
 \le \frac1R\log\frac{b_R b_{R+1}}{b_0 b_1}
 \le \frac{2\log N}{R}\le \frac12.
```

Let $`p_x`$ be the actual padding probability. Define the random ordered-pair weight

```math
 M(x,y)=p_x^{-1}\mathbf1\{x\text{ padded, and }x,y
       \text{ on opposite sides of the same cluster}\}.
```

It vanishes on the diagonal, is at most two, and has expectation exactly one on each ordered edge. The padding and the denominator concern only the first vertex. This last feature will make the normalization a row scaling.

In any cluster of centre $`c`$, put $`E_0=P_c`$, $`E_1=I-P_c`$. Telescoping the edge bound along a shortest path gives

```math
 \|P_x-E_b\|\le\eta:=3aR
 \quad\text{for every vertex on side }b.
```

In particular $`\|E_{1-b}P_x\|\le\eta`$ there. The path may leave the cluster.

## 3. An estimate stable under deleting colours

Keep all the original projections and choose partitions independently across colours. For any subset $`J`$ of the colours and subset $`U\subseteq V`$ on which every pair is covered by a colour in $`J`$, put

```math
 Q_x=\bigotimes_{i\in J}P_{ix},\qquad
 F:\bigoplus_{x\in U}\mathrm{ran}(Q_x)\longrightarrow
 \bigotimes_{i\in J}H_i,\qquad F((z_x)_x)=\sum_x z_x.
```

We prove by induction on $`|J|`$ that $`G=F^*F`$ satisfies $`\|G-I\|\lt1`$. In particular

```math
 \left\|\sum_{x\in U}Q_x\right\|=\|FF^*\|=\|G\|\le2.
```

For no colours, $`U`$ has at most one vertex and the assertion holds with the empty tensor interpreted as the real line. For the step, let a scalar array act on $`G`$ by multiplying its $`(x,y)`$ block, denoted by $`\odot`$. The diagonal blocks of $`G`$ are identities. Independence of the random partitions and coverage of every pair give the exact equality

```math
 I=\mathbb E\left[\left(\prod_{i\in J}(1-M_i)\right)\odot G\right],
```

where the product is entrywise. Indeed one factor has zero expectation on each off-diagonal pair.

Fix a nonempty subset $`S\subseteq J`$ of size $`s`$ and fix the partitions. We claim

```math
 \left\|\left(\prod_{i\in S}M_i\right)\odot G\right\|
 \le 2(4\eta)^s.
```

Group vertices by their tuple of clusters for $`S`$, and within each tuple by their bit string of sides. Before padding and scaling, the retained blocks go only from each side string to its bitwise complement in the same tuple. Each block row and column in this grouping has at most one such block. It therefore suffices to bound a single cross block $`F_A^*F_B`$, where $`F_A,F_B`$ restrict the summation map to the two opposite classes. Padding and scaling multiply rows by numbers of absolute value at most $`2^s`$.

Write $`b`$ for the side string of $`A`$. Each pair inside $`A`$ is served by $`J\setminus S`$, since none of the chosen colours has an edge on one side of a cluster. The same holds in $`B`$. For $`z\in\{0,1\}^S`$ use the mutually orthogonal projections

```math
 T_z=\left(\bigotimes_{i\in S}E_{i,z_i}\right)\otimes I_{J\setminus S},
 \qquad \sum_z T_z=I,
```

with the fixed centres from the cluster tuple. If $`h`$ bits of $`z`$ differ from $`b`$, then

```math
 \|T_z F_A\|^2
 =\left\|T_z\left(\sum_{x\in A}Q_x\right)T_z\right\|
 \le \eta^{2h}
 \left\|\sum_{x\in A}\bigotimes_{i\in J\setminus S}P_{ix}\right\|
 \le 2\eta^{2h}.
```

For the first inequality, each positive factor $`E_{i,z_i}P_{ix}E_{i,z_i}`$ is bounded in positive semidefinite order by the identity times $`\eta^2`$ on a mismatch and by the identity otherwise. The last inequality is the induction hypothesis. For $`B`$ the exponent is $`2(s-h)`$. Inserting the sum of the $`T_z`$ between the two maps bounds the norm of the cross block by $`2^s\cdot 2\eta^s`$. The row scaling gives the claim. No symmetry of the masks was assumed.

Expand the exact equality by inclusion and exclusion. The empty term is $`G`$, so

```math
 \|G-I\|\le 2\big((1+4\eta)^{|J|}-1\big)
 \le 2(e^{4k\eta}-1)\lt1.
```

Indeed $`\log N\le k\log3`$ gives $`4k\eta\le72\log(3)/512\lt1/4`$. This completes the induction.

## 4. Dimension contradiction

Take all the colours and vertices. Invertibility of $`F^*F`$ makes $`F`$ injective. Its domain has dimension $`N\,2^{-k}\prod_i\dim H_i`$, strictly larger than the target dimension $`\prod_i\dim H_i`$. This contradiction proves the theorem.

The vector spaces are finite and can be extremely large. The proof is a dimension argument and needs no computation in them. It controls a finite product of $`k`$ colour graphs at the threshold $`2^k+1`$. It does not bound the limiting Shannon capacity of a fixed graph by two.
