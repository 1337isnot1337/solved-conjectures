# Recovering the graph from a twist of its two eigenspaces

A second necessary condition for [Conway 99](README.md), 12 December 2026. It retains the actual matching between the two projections. The proof uses neither the lower bound in the first note nor an automorphism. A small [integer enumeration](twist_check.py) is part of this proof. It does not decide existence.

## Result

Write $`P`$ and $`Q`$ for the orthogonal projections to the $`-4`$ and $`+3`$ eigenspaces respectively. From any such graph one obtains two even lattices $`X,Y`$ in the 98-dimensional sum-zero space of determinants $`11\cdot2^{54}`$ and $`11\cdot2^{44}`$. Both have minimum squared norm at least 6. Write

```math
\bar X=\sqrt2\,Y^*,\qquad \bar Y=\sqrt2\,X^*.
```

These contain $`X,Y`$ respectively with index 11. The following statements use squared norms.

1. The nonzero vectors of $`\bar X`$ below 6 are exactly the 99 antipodal pairs of norm $`56/11`$ represented by
   $`v_i=-3Pe_i+\sqrt2\,Qe_i`$. Their Gram matrix is $`5I-A+J/11`$. Thus the abstract lattice $`Y`$ determines the graph. Two different lines are adjacent precisely when the absolute inner product of their shortest vectors is $`10/11`$.
2. The nonzero vectors of $`\bar Y`$ below 6, if any, have norm $`52/11`$. Their antipodal pairs correspond bijectively to 18-vertex independent sets $`M`$ satisfying $`A1_M=0\bmod 3`$. Equivalently they correspond to nine-vertex induced 2-factors in the binary adjacency kernel with a distinguished triangle component. They yield a 19-vertex independent set.

The second statement gives the exact count as the number of binary supports of cycle type $`6+3`$ plus three times that of type $`3+3+3`$. Zhang studied the binary supports and proved the three independent contact classes in the latter case. The link to the reciprocal lattice uses a distinguished triangle in either type. See [overlap and related results](SOURCES.md).

## Construction

Let $`C`$ be the integral sum-zero lattice in 99 coordinates. In its dual put

```math
z=n-\frac{b}{33}\mathbf1,\qquad n\in\mathbb Z^{99},\quad
\sum n_i=3b.
```

Such $`z`$ constitute $`T^*`$, where $`T`$ consists of the same vectors with $`11\mid b`$. In fact $`T`$ extends $`C`$ with index three by a centered indicator of size 33, of norm 22. It is even of determinant 11. Pairing with this extra vector requires the coordinate sum of an integral representative for a dual vector to be divisible by three. Choose $`-16\le b\le16`$ for uniqueness.

On the sum-zero space put $`U=7P`$ and $`V=7Q`$, so that $`U+V=7I`$ and $`UV=0`$. The graph equations give

```math
Uz=(3I-A)n+(b/3)\mathbf1\in T,\qquad Vz=7z-Uz\in T^*.
```

In particular both operators preserve $`T`$. Consider two maps

```math
D_X=P/2+\sqrt2\,Q,\qquad D_Y=\sqrt2\,P+Q/2 .
```

Define $`X`$ by applying $`D_X`$ to the $`z\in T`$ with $`Uz\in2T`$, and $`Y`$ by applying $`D_Y`$ to the $`z\in T`$ with $`Vz\in2T`$. The barred versions use $`T^*`$ in both places. In the first case the parity test still gives $`Uz\in2T`$ since $`[T^*:T]=11`$. For example, the first definition pairs $`x\in P(T^*)`$ and $`y\in Q(T^*)`$ by requiring $`2x+y\in T`$ and then taking $`x+\sqrt2 y`$. To see this directly, $`Pz/2=4Pz-Uz/2`$, and conversely $`7x`$ belongs to $`T`$ for $`x\in P(T^*)`$. The factor 2 changes the matching of projection classes at 7. Weighting the second norm by 2 restores integrality.

Indeed $`D_X^2=2I-U/4`$. For $`z\in T^*`$ passing the first parity test, $`(z,Uz)/4=(Uz/2,Uz/2)/7`$ is even, since $`(z,Uz)`$ is integral and $`T`$ is even. This proves evenness on $`X`$ and the first congruence below. The parallel argument with $`V`$ gives evenness on $`Y`$. For the barred second case use $`4D_Y^2=I+U`$. If $`N`$ is the norm of the image, then $`4N=(z,z)+(z,Uz)`$. The denominator of $`N`$ divides 11 and $`11N`$ is even because 11 times the image lies in $`Y`$, which is even. Thus

```math
11N\equiv -2b^2\bmod11\quad(\bar X),\qquad
11N\equiv 8b^2\bmod11\quad(\bar Y).
```

Over the 2-adic integers the projections split $`T`$ orthogonally, since 7 is a unit. The input indices are therefore $`2^{44}`$ and $`2^{54}`$. Combining these with the determinants of the maps gives the asserted lattice determinants and indices. Also $`D_XD_Y=I/\sqrt2`$. A first-test input and a second-test input pair evenly when one belongs to $`T`$ and the other to $`T^*`$, by the same orthogonal splitting modulo 2. This proves the dual inclusions, with equality by determinants.

## Two simultaneous integer labels

In the first construction take $`z=2x+y`$ with $`x`$ negative and $`y`$ positive, and put $`t=x-3y=Uz/2-3z`$. In the second take $`z=x+2y`$ and $`t=3x-y=3z-Vz/2`$. Here negative and positive refer to the eigenvalues. In both cases $`t\in T^*`$. Write $`t=m-c\mathbf1/33`$ with $`\sum m_i=3c`$ and $`-16\le c\le16`$. We have

```math
5N=(z,z)+(t,t).
```

The two systems follow by applying $`A`$ to these linear combinations.

| System | $`c\bmod33`$ | $`An`$ | $`Am`$ |
| --- | ---: | --- | --- |
| $`\bar X`$ | $`8b`$ | $`-3n-2m+(17b+2c)\mathbf1/33`$ | $`-3n+2m+(3b+12c)\mathbf1/33`$ |
| $`\bar Y`$ | $`-6b`$ | $`2n-2m+(12b+2c)\mathbf1/33`$ | $`-3n-3m+(3b+17c)\mathbf1/33`$ |

In particular the constant in the $`An`$ column must be integral, fixing $`c`$ uniquely. Conversely the displayed label systems give the indicated $`t`$ and parity condition directly. This proves that the test keeps the two projections of the same graph.

## A short finite calculation

We detail the enumeration to make its scope reproducible. Take $`b\ge0`$ by negation. Put $`h=11N`$, $`i=(n,n)`$, $`j=(m,m)`$, $`q=11i-b^2`$, $`r'=11j-c^2`$.

* Loop over $`0\le b\le16`$, even $`2\le h\le64`$ in the required congruence, and $`i+j=(5h+b^2+c^2)/11`$. The lower bounds are $`i\ge3b`$, $`j\ge3\lvert c\rvert`$, with the parities of $`b,c`$ respectively. If $`n=0`$ the first column equation forces $`m=0`$.
* Orthogonality of $`x,y`$ gives $`4r'\ge q`$ and $`9q\ge r'`$. The value of $`55(n,m)`$ is $`3q-2r'+5bc`$ for $`X`$ and $`2r'-3q+5bc`$ for $`Y`$. Keep integral values of $`(n,m)`$ satisfying Cauchy–Schwarz. The equation for $`An`$ then fixes $`g=(n,An)`$.
* If $`b=0`$, require $`j\ge8`$ for the first system and $`j\ge11`$ for the second. Require the number of odd entries of $`n`$ to be zero or at least 8. We justify these cuts below.
* Enumerate all signed multiplicities of nonzero entries of $`n`$ by decreasing magnitude, filling in the two unit multiplicities from the sum and norm. Discard if $`g`$ exceeds the value from complete graphs within each sign with no crossing edges.

For the final cut in the first system, assign each positive site of magnitude $`a`$ an arbitrary subset of the negative sites as neighbors. Write $`d`$ for its size and $`s`$ for the sum of its magnitudes. By $`An\equiv n+b\mathbf1\bmod2`$ the positive neighbors must have total magnitude at least $`\epsilon=(a+b+s)\bmod2`$. Consequently

```math
-g\le\sum_{a>0} a(2s-\epsilon),\qquad
\sum_{a>0}\binom d2\le 2\binom{\#\{\text{negative sites}\}}2.
```

The second inequality counts common neighbors. Dropping the cost of negative-negative edges is safe. Maximize the right side of the first bound by retaining the best partial score at each used pair count while processing the positive sites in turn. This allows more choices than an actual graph.

### Why the support cuts hold

For any set of $`w`$ vertices spanning $`e`$ edges, let $`d_i`$ count its neighbors at $`i`$. Then

```math
\sum_i d_i=14w,\qquad \sum_i\binom{d_i}{2}=w(w-1)-e.
```

When no exterior degree is one, the exterior pair count is at least $`(14w-2e)/2`$. Thus a nonempty such set has $`w\ge8`$. At equality all internal degrees are at most one. Apply this to the odd entries of $`n`$ since $`An`$ is even outside that support, except for $`X`$ with odd $`b`$. In the latter case all exterior degrees are odd. Then $`15w\ge99`$, and at $`w=7`$ only six incidences remain beyond one per exterior vertex. This gives at most 21 exterior pairs and at most 15 interior pairs since $`2e\le6`$, short of $`42-e\ge39`$.

When $`b=0`$, reduction of $`m`$ modulo 3 gives $`Am=-m`$ or $`Am=0`$ respectively. A zero residue with nonzero $`m`$ costs at least 18 since $`\sum m_i=0`$. A nonzero residue has no exterior singleton contact. For the second system use also the signed-pair argument from the ternary adjacency literature. Write the residues as signs, with $`p`$ positive and $`w-p`$ negative sites. Now degree one is impossible anywhere. At degree two the signs must be opposite. The number of common-neighbor witnesses of same-sign pairs therefore satisfies

```math
w^2/2-w-e\le p(p-1)+(w-p)(w-p-1)-e
\le\sum_i d_i(d_i-2)=2w^2-16w-2e.
```

Here $`\binom d2\le d(d-2)`$ for $`d\ge3`$. Thus $`w\ge10`$, with equality requiring five sites of each sign, no internal edges, and all same-sign witnesses in monochromatic triples. The positive pairs alone require 20 witnesses, indivisible by three. This proves the weaker bound 11 sufficient here.

### Eight remaining rows

Running `python3 -I twist_check.py` in this directory gives the following complete list after the preceding relaxations. In every row the positive entries are 1. The negative entries are $`-1`$ except for the indicated single $`-2`$.

| System | $`b`$ | $`c`$ | $`h`$ | $`i`$ | $`j`$ | $`(n,m)`$ | $`g`$ | Positive, negative counts in $`n`$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| X | 0 | 0 | 44 | 8 | 12 | 0 | −24 | 4, 4 |
| X | 1 | 8 | 64 | 9 | 26 | −2 | −20 | 6, 3 |
| X | 1 | 8 | 64 | 11 | 24 | 0 | −30 | 7, 4 |
| X | 4 | −1 | 56 | 14 | 13 | 2 | −22 | 13, 1 |
| X | 4 | −1 | 56 | 18 | 9 | 6 | −42 | 14, 1 at $`-2`$ |
| Y | 0 | 0 | 44 | 8 | 12 | 0 | 16 | 4, 4 |
| Y | 1 | −6 | 52 | 9 | 18 | 0 | 18 | 6, 3 |
| Y | 5 | 3 | 46 | 15 | 9 | −3 | 66 | 15, 0 |

Both rows with $`b=0`$ are impossible because internal degrees are at most one, giving $`\lvert g\rvert\le 8`$. In the last row $`j=\sum m_i=9`$, so $`m`$ is an indicator, contradicting $`(n,m)=-3`$.

### The first twist

For $`b=1`$ the internal degrees on the support of $`n`$ are even. Write $`k`$ for the number of crossing edges, $`e_0`$ for the total within the two signs, and $`d_p`$ for the number of negative neighbors of a positive site $`p`$. Then $`k`$ is even, $`k-e_0=-g/2`$ and $`\sum d_p=k`$.

* At $`i=9`$ the three negatives give $`\sum\binom{d_p}2\le6`$ and hence $`k\le12`$ by $`d\le1+\binom d2`$. If $`k=10`$ there are no same-sign edges. Five positive sites each see two negatives, the last sees none. The three negative pairs have multiplicities 2, 2, 1, giving odd degrees at two negatives. If $`k=12`$ every positive sees two negatives and each pair occurs twice. Every crossing degree is even, so the two same-sign edges would have to form an even graph.
* At $`i=11`$ the four negatives give $`\sum\binom{d_p}2\le12`$. Cauchy–Schwarz yields $`k^2\le7(24+k)`$, so $`k=16`$ and $`e_0=1`$. Here $`\sum(d_p-2)^2\le4`$. If the single edge is negative the pair budget drops to 11 and the sum of squares to at most 2. All $`d_p`$ would be even and equal to two, with incorrect sum. If the edge is positive its endpoints are the only sites with odd $`d_p`$. The sum of squares forces all other $`d_p=2`$, so those endpoints each see three negatives. An adjacent pair would share at least two neighbors.

At $`b=4,i=14`$ the sole negative has an odd number $`k`$ of positive neighbors and $`k-e_0=11`$. If $`k=11`$ two positives have internal degree zero, contradicting odd parity. If $`k=13`$ all positives already have an odd crossing degree, and two positive edges cannot preserve every parity.

At $`b=4,i=18`$ let $`u`$ be the site at $`-2`$. Every positive needs an odd number of positive neighbors. With $`e_0`$ positive edges and $`k`$ neighbors of $`u`$ among the positives,

```math
21=2k-e_0\le 2\cdot14-7=21.
```

Equality gives $`n=Ae_u-2e_u`$ and the label equations give $`m=-3e_u`$. Conversely each such pair satisfies the equations by $`A^2+A=12I+2J`$. The image under $`D_X`$ is $`v_u`$. The inner products follow from $`9P+2Q=5I-A+J/11`$.

## The reciprocal twist

The remaining row has $`n=1_P-1_T`$ for disjoint sets of sizes six and three. In this section $`P,T`$ denote vertex sets. Since $`j=18=-\sum m_i`$ we have $`m=-1_M`$ for an 18-set. Put $`E=P\cup T`$. As $`An`$ is even, all contact counts $`d_i`$ into $`E`$ are even. The pair count above gives

```math
\sum_{i\in E}\binom{d_i}2\le 9,\qquad
18=(n,An)\le\sum_{i\in E}d_i\le2\sum_{i\in E}\binom{d_i}2 .
```

Hence every internal edge joins like signs. Every internal degree is two since equality forces each degree to be 0 or 2 and the sum is 18. All exterior contacts have size zero or two. The set $`T`$ is a triangle and $`P`$ a six-cycle or two triangles. On $`E`$ we have $`An=2n`$, so $`M`$ is disjoint from $`E`$. The label equations become

```math
An=2n+2\,1_M,\qquad A1_M=3(n+\mathbf1-1_M).
```

Thus $`M`$ consists of the exterior sites with both contacts in $`P`$, is independent and misses $`T`$.

**Converses.** Start with an independent 18-set $`M`$ whose indicator is in the ternary adjacency kernel. Each outside site has at most seven neighbors there since its neighborhood is a matching. The only possible degrees into $`M`$ are 0, 3 and 6. The 81 outside sites supply 252 contacts and 306 pair witnesses, forcing the three multiplicities 3, 72 and 6. Set $`n=A1_M/3+1_M-\mathbf1`$ and $`m=-1_M`$. The SRG identity gives the two label equations, hence a vector of the indicated norm.

Alternatively start with such a binary kernel 2-factor and distinguished triangle $`T`$. An exterior site sees zero or two of its vertices by the same pair count. It cannot see two in $`T`$. The 36 sites touching $`T`$ see one vertex of $`P`$ each. Of the 72 outgoing contacts from $`P`$, the remaining 36 go to 18 double-contact sites $`M`$. Thus $`An=2n+2\,1_M`$. Applying $`A`$ gives the second identity. All constructions recover the original labels uniquely once the sign $`b=1`$ is chosen.

For clarity write $`B`$ for the 36 exterior sites touching $`T`$ and $`Z`$ for the 36 missing $`E`$. The partition in the order $`T,P,M,B,Z`$ is equitable with matrix

```math
\begin{pmatrix}
2&0&0&12&0
\\ 0&2&6&6&0
\\ 0&2&0&6&6
\\ 1&1&3&3&6
\\ 0&0&3&6&5
\end{pmatrix}.
```

Indeed $`A1_T=2\,1_T+1_B`$ gives $`A1_B`$ by one more application of $`A`$. The indicator equations determine all the remaining columns. The verifier also checks size balance and the quotient polynomial. These checks cannot settle whether the partition occurs.
