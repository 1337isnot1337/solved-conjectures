# Integral orthogonal splittings for the 99-graph problem

**Partial reduction, 12 December 2026.** The [target](https://github.com/1337isnot1337/solved-conjectures/issues/1352) is existence of a strongly regular graph with parameters $`(99,14,1,2)`$. The criteria below impose **no dimensions, entry bounds or adjacency choices** on the unknown subspaces. The dimensions and the graph would follow from two divisibility tests. I do not know whether such subspaces exist. [Sources and checks](SOURCES.md) · [Integer calculation](check.py). No independent review or Lean verification.

For a rational subspace $D$ of a Euclidean coordinate space let $P_D$ denote orthogonal projection. Let $e(D)$ be the least positive integer clearing its entries. Equivalently it is the exponent of the discriminant group of the lattice of integer vectors in $D$. Write $e(0)=1$.

## Two equivalent tests

Pair 14 points by seven disjoint edges. Take the 84 unordered pairs other than those seven edges and let $N$ be their unsigned point-by-pair incidence matrix. Put $K=\ker N$ over the rationals.

**Theorem.** The following statements are equivalent.

1. A Conway 99-graph exists.
2. There is a rational orthogonal decomposition $`K=D\perp T`$ in which the odd part of $e(D)$ divides 7 and $e(T)$ is odd.
3. There is a rational orthogonal decomposition $`\mathbf1^\perp=U\perp V`$ in 99 coordinates in which the part of $e(U)$ prime to 3 divides 7 and $e(V)$ is prime to 3.

In (2) the dimensions must be 30 and 40, and actually $`e(D)\mid 56`$ and $`e(T)\mid 105`$. In (3) the dimensions must be 44 and 54, and actually $`e(U)\mid 63`$ and $`e(V)\mid 77`$. Section 4 gives a single-lattice version of (3).

To see the lattice interpretation, take a basis matrix $X$ of $`D\cap\mathbb Z^n`$ with vectors as columns. This lattice is primitive. Indeed an integer vector whose nonzero multiple belongs to $D$ itself belongs to $D$. Thus $X$ has an integer left inverse by Smith normal form. Now

```math
P_D=X(X^\mathsf{T} X)^{-1}X^\mathsf{T}.
```

Multiplying on both sides by the left inverse and its transpose recovers the inverse Gram matrix. So $e(D)$ is the largest Smith factor of the Gram matrix. In particular the oddness condition on $e(T)$ just asks that a primitive basis have odd Gram determinant.

## 1. Why integrality suffices

Write $J$ for an all-ones matrix of the indicated size. If a symmetric integer matrix $B$ has row sums $d$ and $`(B^2+B)_{ii}=d`$ at each position, then

```math
0=(B^2+B)_{ii}-\sum_j B_{ij}
 = B_{ii}^2+\sum_{j\ne i} B_{ij}(B_{ij}-1).
```

Every term is nonnegative. Hence the diagonal vanishes and every other entry is 0 or 1. In particular there is no need to prescribe a trace.

## 2. At a vertex

Let $M$ swap the seven pairs of points. For a hypothetical graph, the 14 neighbors of a vertex induce a matching, as each has one common neighbor with the vertex. Every outside vertex has two neighbors among these 14, and they cannot be mates. Each nonmatched pair has the original vertex as one common neighbor and must have a unique other one outside. Thus the adjacency matrix must have the form

```math
A=
\begin{pmatrix}
0 & \mathbf1^\mathsf{T} & 0
\\ \mathbf1 & M & N
\\ 0 & N^\mathsf{T} & B
\end{pmatrix}.
```

Set $`C=N^\mathsf{T}N`$ and $`H=N^\mathsf{T}MN`$. The identity $`A^2+A=12I+2J`$ is equivalent for symmetric $B$ to

```math
NB=2J-(I+M)N,\qquad B^2+B=12I+2J-C.
```

Indeed $`NN^\mathsf{T}=11I+J-M`$. Its eigenvalues on the constants, the sum-zero pair-constant vectors and the pair-antisymmetric vectors are respectively 24, 10 and 12. So $K$ has dimension 70. On the three corresponding images under $`N^\mathsf{T}`$, the first equation forces the actions of $B$ to be $12,-2,0$ respectively. On $K$ the second equation allows just the eigenvalues $-4$ and 3. Conversely these actions on the four orthogonal spaces suffice for both equations. For the second equation the right side on the first three spaces acts by $`12+168-24=156`$, $`12-10=2`$ and $`12-12=0`$.

The two matrices completing the fixed action by a scalar $t$ on $K$ are

```math
F_3=3I+\frac{2J-3C-H}{8},
\qquad F_{-4}=-4I+\frac{2J+4C-H}{15}.
```

For example $C$ acts on the three images by $24,10,12$ and $H$ by $24,10,-12$. Both vanish on $K$, which verifies the formulas. Decompose $K$ into the $-4$ and 3 spaces $D$ and $T$. Thus

```math
B=F_3-7P_D=F_{-4}+7P_T.
```

If $B$ is obtained from a graph, these equalities give the indicated divisors 56 and 105. Conversely given (2), define $B$ by the same equalities. The first expression has only powers of two in its denominators. The second has only odd denominators. Hence $B$ is integral. Its row sums are 12 and the diagonal of $B^2+B$ is also 12. Section 1 gives a graph, and the block equations prove the required common-neighbor counts. The fixed three spaces contribute $`12-2\cdot 6=0`$ to the trace. Hence $`3(70-\dim D)-4\dim D=0`$, giving the claimed dimensions.

**A consequence for candidates.** A nonzero rational subspace $S$ of $D$ or of $T$ cannot satisfy $`e(S)\mid 7`$. Moving it to the other side would add or subtract $7P_S$ in the expression for $B$, still an integral matrix with the required actions. This would change the forced dimensions. In particular one cannot pad a solution with a summand of this kind.

## 3. Without a distinguished vertex

On the constants a Conway adjacency matrix acts by 14. On their orthogonal complement the equation $`A^2+A=12I+2J`$ permits just $-4$ and 3. Write $U,V$ for those spaces in that order. Then

```math
A=3I+\frac{J}{9}-7P_U=-4I+\frac{2J}{11}+7P_V.
```

These expressions give the stated divisors 63 and 77 for a graph. Conversely for any decomposition as in (3) these expressions are equal. Only powers of 3 can occur in the first denominator, while the second denominator is prime to 3. So $A$ is integral. The equation holds on each of the three spaces, since $`14^2+14=12+2\cdot99`$. Section 1 with $d=14$ again gives a graph. Trace zero gives $`14-4\dim U+3(98-\dim U)=0`$ and the stated dimensions.

## 4. One integer lattice and one congruence

Here is a version that requires neither a complementary basis nor the primitivity of a proposed witness.

**Corollary.** Existence is equivalent to the following conditions on some integral lattice $`L\subset\mathbb Z^{99}\cap\mathbf1^\perp`$. Write $`L^*`$ for the dual in its span and $`\det L`$ for the Gram determinant.

- $`63L^*\subseteq L`$ and $`\det L=9\cdot 7^a`$ for some nonnegative integer $a$.
- $L$ contains a vector $w$ with every coordinate congruent to 1 modulo 9.

For necessity take $`L=U\cap\mathbb Z^{99}`$ from Section 3. The exponent divides 63. Every column of $`63P_U=27I-9A+J`$ is a possible $w$. To check the power of 3 in the determinant, take a primitive basis as above, with Gram matrix $G$ and integer left inverse $R$ of the basis matrix. Reduction modulo 9 gives

```math
63G^{-1}=R(63P_U)R^\mathsf{T}\equiv RJR^\mathsf{T}\pmod 9.
```

The image has size at most nine, since $J$ factors through one coordinate. Conversely $`63P_U`$ factors through $`63G^{-1}`$, and its image modulo 9 has size nine. If the Smith factors of $G$ are $d_i$ they divide 63. Each scalar $`63/d_i`$ has image of size equal to the 3-part of $d_i$ modulo 9. Thus the 3-part of the determinant is exactly nine.

For sufficiency let $P$ project onto the span of $L$. Since every element of $L$ has sum zero, $`w/9\in L^*`$. Its class modulo $L$ has order exactly nine by the coordinate congruence. Thus it generates the entire 3-primary subgroup of $`L^*/L`$. For any integer column $z$ we have $`Pz\in L^*`$, so the class of $7Pz$ has order dividing nine. Write

```math
7Pz\equiv t\, w/9\pmod L .
```

Writing $`w=\mathbf1+9b`$ gives $`\sum b_i=-11`$, hence $`w^\mathsf{T}w/9=-11+9b^\mathsf{T}b\equiv 7\pmod9`$. Pair the congruence with $w/9$ and multiply by nine. This gives

```math
7\sum_i z_i\equiv 7z^\mathsf{T}w
 \equiv t\,w^\mathsf{T}w/9\equiv 7t\pmod9.
```

Thus $`t\equiv\sum z_i\pmod9`$. Consequently $`7P-J/9`$ is integral. The first expression in Section 3 now produces the graph.

In particular **every** witness in this last criterion must have rank 44 and span the entire negative eigenspace of the resulting graph. The test still requires an embedding in the specified integer coordinate lattice. Abstract Smith factors alone do not supply one.

[The first translate](SHORT.md) characterizes the two possible shortest squared lengths in this residue class. It also gives explicit incidence matrices for all 52 marked configurations passing the path tests. The adjacency among the remaining 75 vertices is unresolved.
