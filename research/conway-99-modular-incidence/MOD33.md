# An exact test using two codes and their integer lifts

[Conway's 99-graph](https://oeis.org/A248380/a248380.pdf#page=1) · [Issue #1352](https://github.com/1337isnot1337/solved-conjectures/issues/1352) · [Finite arithmetic checks](check33.py) · [Scope and sources](SOURCES.md)

**Reduction, 12 December 2026.** The following test uses both the ternary and the eleven-element fields. It requires no automorphism, prism, Seidel rank or shifted minimum hypothesis. It still asks for two subspaces. I have neither produced a passing pair nor excluded them all.

Use the standard dot product on 99 coordinates. Write $`\mathbf1`$ for the all-one vector, $`J=\mathbf1\mathbf1^\mathsf T`$ and $`e_i`$ for the coordinate vectors. All lengths below are **squared** lengths.

Choose two nondegenerate subspaces $`C_3,C_{11}`$ of dimensions 45 and 55 over the respective fields, each containing $`\mathbf1`$. Let $`P`$ be the matrix modulo 33 reducing to their two orthogonal projections. Form the lattices

```math
M=\{x\in\mathbb Z^{99}:Px=x\bmod 33\},
\qquad
M'=\{y\in\mathbb Z^{99}:Py=0\bmod 33\}.
```

Then $`M'=33M^*`$ by orthogonality in each field and $`33\mathbb Z^{99}\subset M`$. Put $`w_i`$ equal to the representative of $`-8Pe_i-\mathbf1`$ with coordinates in $`[-16,16]`$.

**Theorem.** A strongly regular graph with parameters $`(99,14,1,2)`$ exists if and only if a pair as above satisfies both conditions below.

1. The minimum of $`M`$ is 65 and every $`w_i`$ has length 65.
2. The minimum of $`M'`$ is 114, at least 1,386 vectors attain it, and every vector attaining it has coordinate sum zero.

In fact 1,386 is an upper bound if condition 1 and the minimum and sum requirements of condition 2 hold. In the graph case the shortest vectors of $`M`$ are exactly $`\pm w_i`$. The signs of each shortest pair of $`M'`$ encode an edge. In particular no pairing between a proposed edge set and the coordinates has to be supplied in the test.

## 1. From a graph to the codes

Let $`A`$ be its adjacency matrix and put

```math
D=2A-3I,\qquad F=D+8I=2A+5I,\qquad P=4(D+J)\bmod33.
```

The identity $`A^2+A=12I+2J`$ gives $`DF=33I+8J`$, with $`D\mathbf1=25\mathbf1`$, $`F\mathbf1=33\mathbf1`$. As $`-8\cdot4\equiv1\bmod33`$, $`P`$ is a symmetric idempotent fixing $`\mathbf1`$. For instance $`(D+J)^2=-8(D+J)+33I+165J`$. Thus its two images are nondegenerate. The eigenvalues of $`A`$ are 14, 3 and $`-4`$ with multiplicities 1, 54 and 44 by the identity and the trace. The integer matrix $`4(D+J)`$ therefore has eigenvalues 496, 12 and $`-44`$ with those multiplicities. Reducing the characteristic polynomial gives ranks 45 and 55.

The representatives are $`w_i=De_i`$, and

```math
M=D\mathbb Z^{99}+\mathbb Z\mathbf1.
```

Indeed $`D=-8P-J\bmod33`$ and $`P\mathbf1=\mathbf1`$. The right-hand side also contains $`33\mathbb Z^{99}`$ by the formula for $`DF`$. Equivalently the sum-zero part of $`M`$ consists of $`x`$ of sum zero satisfying $`(14I-A)x=0\bmod33`$, because $`8(I-P)=F+J\bmod33`$ and $`F=33I-2(14I-A)`$. For these $`x`$ the unique sum-zero preimage under $`D`$ is $`Fx/33`$.

## 2. Short vectors of the first lattice

Take $`x=Dz+c\mathbf1`$ of positive length at most 65, with $`z`$ and $`c`$ integral. Adding a constant to $`z`$, adjusting $`c`$ and negating together if necessary, arrange $`0\le s=\sum z_i\le49`$. Let $`q=z^\mathsf Tz`$ and $`t=25s+99c`$. The eigenvalues of $`D`$ on the sum-zero space are 3 and $`-11`$. Hence

```math
65\ge x^\mathsf T x\ge9(q-s^2/99)+t^2/99,\qquad
q\ge s,\qquad q\equiv s\bmod2.
```

The inequality $`9s(99-s)\le65\cdot99`$ gives $`s\le7`$ and then $`1\le q\le7`$. The case $`q=0`$ could only give a constant vector.

Let $`a=\sum_{i\sim j,\ i\lt j}z_i z_j`$. From $`D^2=57I-16A+8J`$,

```math
32a\ge57q+8s^2+50cs+99c^2-65.
```

The total positive and negative masses are at most $`(q+s)/2`$ and $`(q-s)/2`$. Split each signed site into as many mutually nonadjacent copies as its mass. Between sites of the same sign keep every edge between the copies of adjacent sites. There is no four-clique, since a graph edge has just one common neighbor. By Turán's theorem applied to each sign,

```math
a\le \left\lfloor\frac{(q+s)^2}{12}\right\rfloor
 +\left\lfloor\frac{(q-s)^2}{12}\right\rfloor .
```

For clarity, the table lists all pairs $`(q,c)`$ from the first length inequality at each $`s`$, before the two tests on $`a`$.

| $`s`$ | $`(q,c)`$ | Survive both tests |
| --- | --- | --- |
| 0 | (2,0), (4,0), (6,0) | none |
| 1 | (1,−1), (1,0), (3,0), (5,0) | (1,0) |
| 2 | (2,−1), (2,0), (4,−1), (4,0) | none |
| 3 | (3,−1), (5,−1) | none |
| 4 | (4,−1), (6,−1) | none |
| 5 | (5,−1) | none |
| 6 | none | none |
| 7 | (7,−2) | (7,−2) |

In the last case $`z`$ is a seven-set indicator with at least fourteen induced edges. For the seven internal degrees $`d_i`$, counting common neighbors gives $`\sum_i\binom{d_i}2\le2\binom72-a`$, so $`\sum d_i^2\le84`$. Yet $`\sum d_i\ge28`$ would imply $`\sum d_i^2\ge112`$. This leaves just the stated columns and their negatives. Each has length $`9+14\cdot4=65`$.

## 3. Short vectors of the scaled dual

Suppose $`y\in M'`$ has positive length at most 114. Since $`\mathbf1\in M`$, its sum is $`33r`$, so $`|r|\le3`$ by Cauchy. As $`D`$ has columns in $`M`$, $`z=Dy/33`$ is integral with sum $`25r`$. Its squared distance to the line of constants is at most $`114/9`$ by the two eigenvalues of $`D`$ on that line's orthogonal complement. For an integer vector of sum congruent to $`s\bmod99`$, where $`|s|\le49`$, this distance is at least $`|s|-s^2/99`$ by translating to sum $`s`$. At $`|r|=1,2,3`$ the corresponding $`|s|`$ is 25, 49, 24 respectively. All give a contradiction.

Thus $`r=0`$, $`y=Fz`$ and $`q=z^\mathsf Tz`$ is positive, even and at most 12. We have

```math
y^\mathsf T y=73q+16z^\mathsf TAz\ge9q.
```

* If $`q=2`$, $`z=e_i-e_j`$. The length is 114 on an edge and 146 on a nonedge.
* At $`q=4,6`$, each sign has mass at most $`q/2`$. Thus $`z^\mathsf TAz\ge-q^2/2`$, giving length at least 164 or 150.
* At $`q=8`$, we would need $`z^\mathsf TAz\le-30`$. Each sign would have mass four, so all nonzeros are units, with at least fifteen edges between two four-sets. Two vertices would have four common neighbors.
* At $`q=10,12`$, the length is $`9q\bmod32`$ since $`z^\mathsf TAz`$ is even. Thus it must equal $`9q`$, so $`Az=-4z`$. A coordinate of magnitude at least two would require opposite mass at least eight, though each sign has mass at most six. For unit entries with $`k`$ of each sign, every positive vertex has at least four negative neighbors. Counting pairs of negative neighbors gives $`6k\le2\binom k2`$, so $`k\ge7`$, again impossible.

Conversely $`F(e_i-e_j)`$ always belongs to $`M'`$, since it is a difference of columns of $`F+J=8(I-P)\bmod33`$. Invertibility of $`F`$ gives $`2\cdot693=1386`$ shortest vectors. On the three edges of a triangle the three suitably oriented vectors sum to zero. Each such three-vector relation comes from a triangle by invertibility and cancellation of the three coordinate differences.

## 4. Reconstruction without a prescribed graph

Assume the two minimum conditions on a pair of codes. Write $`W=(w_1,\ldots,w_{99})`$, so $`W=-8P-J\bmod33`$. The matrix is symmetric by its choice of representatives. Put $`F=W+8I`$. The columns of $`F+J`$ belong to $`M'`$. Write $`s_i=\sum_j W_{ji}`$. Since $`s_i\equiv25\bmod33`$, $`s_i`$ is odd by the length 65, and $`s_i^2\le99\cdot65`$, we have $`s_i\in\{-41,25\}`$. Pairing $`w_i`$ with the corresponding column of $`F+J`$ gives

```math
65+8W_{ii}+s_i\equiv0\bmod33,\qquad W_{ii}=-3
```

by $`|W_{ii}|\le8`$. If $`s_i=-41`$, that column of $`F+J`$ has length $`196+2s_i=114`$ and sum 66. Hence every $`s_i=25`$.

For distinct $`i,j`$ put $`r=W_{ij}`$ and $`h=w_i^\mathsf T w_j`$. The columns cannot be negatives by their sums. Equality would put $`8(e_i-e_j)`$ in $`M'`$ and hence $`e_i-e_j`$ there, since 8 is a unit modulo 33. The two minima now give

```math
|h|\le32,\qquad
114\le\|F(e_i-e_j)\|^2=162-2h-32r.
```

Indeed both $`w_i\pm w_j`$ are nonzero vectors of $`M`$. Pairing $`w_i`$ with column $`j`$ of $`F+J`$ yields $`h+8r\equiv8\bmod33`$. We claim $`h+8r\le8`$. Otherwise $`h+8r\ge41`$. As $`h\le32`$ this forces $`r\ge2`$, contrary to $`h+16r\le24`$.

It follows that $`W^2+8W-8J`$ has nonpositive off-diagonal entries and diagonal 33. Its row sum is $`25^2+8\cdot25-8\cdot99=33`$. Therefore

```math
WF=33I+8J.
```

Take any shortest $`y\in M'`$. It has sum zero by assumption, and $`z=Wy/33`$ is integral and of sum zero. Thus $`y=Fz`$. On the sum-zero space $`W`$ has eigenvalues among 3 and $`-11`$ by the identity. Hence $`0\lt q=z^\mathsf Tz\le114/9`$. Now $`F^2=97I+8W+8J`$ and $`z^\mathsf TWz\equiv q\bmod2`$ by the diagonal of $`W`$. Consequently

```math
114=97q+8z^\mathsf TWz\equiv9q\bmod16.
```

This forces $`q=2`$ and $`z=e_i-e_j`$. Substitution gives $`114=146-16W_{ij}`$, so $`W_{ij}=2`$. Conversely every such ordered pair gives a shortest vector. Each row has off-diagonal square sum $`65-9=56`$, allowing at most fourteen entries equal to two. This proves the claimed upper bound of $`99\cdot14=1386`$. Equality forces every remaining off-diagonal entry to be zero.

Finally $`A=(W+3I)/2`$ is symmetric, binary, loopless and of degree 14. Expanding $`WF=33I+8J`$ gives exactly $`A^2+A=12I+2J`$, completing the converse.

## What remains

The original point-by-triangle matrix $`B`$ has columns $`e_i+e_j+e_k`$ indexed by the triples recovered in Section 3. Its ternary kernel on points is a subspace of $`C_3`$, since $`BB^\mathsf T=A+7I`$ and its kernel modulo three lies in the image of $`P`$. The [line-sum bound](README.md) therefore applies to every passing pair. At eleven that Gram matrix is invertible. Neither this fact nor the two dimensions establish the minimum and multiplicity conditions. No independent mathematical review, formal verification or exhaustive search of the codes is claimed.
