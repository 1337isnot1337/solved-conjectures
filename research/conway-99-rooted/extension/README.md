# Extending both shortest markings in the Conway graph

**Conditional reduction, 12 December 2026.** [Issue #1352](https://github.com/1337isnot1337/solved-conjectures/issues/1352) · [Sources and scope](SOURCES.md)

Suppose a strongly regular graph with parameters $(99,14,1,2)$ exists and the [first translated minimum](../SHORT.md) is $178/9$. Take the union of the two markings related by switching at the same edge. It has 33 vertices.

* There are at most **27,407** marked graphs up to the relabelings below. Of the 27,483 passing the cycle tests, four violate positive semidefiniteness, 58 lack a required pair of incidences and 14 violate integer linear inequalities. Each exclusion covers every possible exterior.
* Given the marked graph and its incidence to the other 66 vertices, the only remaining choice is an orthogonal projection of rank **13** in dimension 37, or of rank **14** in dimension 38 in six exceptional cases. One entrywise integrality condition is necessary and sufficient. Each exceptional case forces a 3-eigenvector of squared length 14 on the marking.
* Separately, **none of the 52 particular incidence matrices** in the [earlier test](../SHORT.md#three-forced-paths-and-a-limit-of-the-incidence-test) admits an exterior adjacency. That test supplied only one witness per orbit. This observation by itself excludes **zero** path orbits.

The [third fibre obstruction](THIRD.md) and [matching octad extension test](OCTAD.md) together require between three and seven of the twelve other neighbours of $p$ to miss the marked six-cycle. The projection problem remains open. A graph could also have minimum $196/9$, where these marked graphs are not required. There is no symmetry assumption on the graph.

[Signed rows](ROWS.md) detect the marking by a single scalar once the contact counts are known. For all fourteen remaining pairs of third-fibre counts, compatible separate rows can fail simultaneous extension even with their common core prescribed.

[The six double contacts](CUBIC.md) give two further signed equations. When none is a triple and no two are adjacent, a twelve-site cubic bipartite support is forced. An integer row test requires that support to meet the first two fibres in two or four sites.

## How to encode both markings

Use the [earlier notation](../SHORT.md#the-rigid-configuration). Let $a,b,p$ be the triangle on the distinguished edge $ab$. The two fibres of $a,b$ off the triangle have twelve vertices each. Their union $F$ splits into the two independent sets $S$ and $U=F\setminus S$ from the two markings. Use subscripts $a,b$ for the fibres. Each of the four resulting groups has six members. Write $C_i$ for the other three negative points in the first marking and $R_i$ for the positive point labelled by the pair in $C$ omitting $C_i$. The six vertices form a cycle, with $C_i$ adjacent to $R_j$ exactly when $i\ne j$.

Each member of $S$ has one neighbour in $C$ and none in $R$. The switch gives the reversed statement for $U$. Colour an $S$ point by the index of its neighbour in $C$, and a $U$ point by the index of its neighbour in $R$. Each colour occurs twice in each of the four groups.

The internal and cross-fibre matchings give circuits read in the order

```math
S_a,\ U_a,\ S_b,\ U_b,\ S_a,\ \ldots
```

Index the first group by six positions and propagate those positions through the next three groups. The step back to $S_a$ gives a permutation $\pi$ on the six positions. Its cycle lengths partition six. The adjacency $H$ on all 33 points is now specified by $\pi$ and four colour words.

Two tests on the words follow from the common-neighbour bound.

1. If the two circuit neighbours of a point have the same colour, the point has that colour too. For example, a point of $U$ between two points of colour $i$ in $S$ has two common neighbours with $C_i$. Its neighbour in $R$ cannot give a third.
2. Opposite points of a four-cycle have different colours. They already have two common neighbours on the circuit.

[The enumeration](circuits.py) takes one permutation per cycle type and generates every tuple passing these tests. It fixes the names of the three colours by their order of first appearance in the first word. For the first, second and third words $a',b',c'$ it requires $b'_i=a'_i$ if $a'_i=c'_i$. For the last word it enforces the same middle-point rule at each of the three remaining positions, including across the step by $\pi$. It also tests both opposite pairs at fixed points of $\pi$.

With first group and signs fixed, changes of positions commute with $\pi$. Swapping fibres starts the reading two steps later. Interchanging signs reverses the reading, starting at a point in $U_a$ or $U_b$, so the position bijection $m$ satisfies $m\pi=\pi^{-1}m$. These give exactly the four actions used in the code, followed by colour normalization. All are relabelings or the switch. Each computed orbit is checked to lie in the remaining set before removal.

## Constraints on all 66 columns

Let $B$ be the binary incidence with the marked points as rows, and $E$ the remaining adjacency. The block equations include

```math
B\mathbf1=14\mathbf1-H\mathbf1,\qquad
BB^\mathsf T=G=12I+2J-H-H^2 .
```

For any column $x$, let $g=x_p$ and let $c,r$ count its hits on the triples $C,R$ respectively. It misses $a,b$, whose neighbours are all marked. Each fibre contributes $2-g$ points by the common-neighbour counts with $a,b$. The signed equation of the first marking gives

```math
\lvert x\cap S\rvert=2-g+c-r,\qquad
\lvert x\cap U\rvert=2-g+r-c .
```

Here a column is identified with its support. We have $c,r\le 2$ by applying the [degree bound](../SHORT.md#three-forced-paths-and-a-limit-of-the-incidence-test) to both markings. For $c=2$ the column has no neighbour in $U$, as those points have positive degree into the negative set of the first marking. Thus $r=g$. Likewise $r=2$ forces $c=g$.

[The checker](check_cores.py) generates all 26,874 supports under these rules before filters depending on $H$. It requires $(H+I)x\le2\mathbf1$ and disallows a pair $i,j$ if $G_{ij}=0$. Also $x$ must be orthogonal to the kernel of $G$, since $G=BB^\mathsf T$. The exclusions use two simple consequences.

* Every positive entry of $G$ needs at least one surviving column containing both indices, or the single index for a diagonal entry.
* For any integer weights $w_{ij}$, the sum of $w_{ij}G_{ij}$ is at most 66 times the maximum of the sum of $w_{ij}x_i x_j$ over the surviving columns. [Fourteen lists of weights](inequalities.json) violate this bound. Each triple in a list gives two zero-based indices and a coefficient. Each term is counted once.

The point order is $a,b,p$, then $C,R$ in colour order, followed by $S_a,S_b,U_a,U_b$ in position order. The keys give $\pi$ and the four words in circuit order, using digits starting at zero. A linear program suggested the weights. The verification uses only exact integer arithmetic.

## Ranks

Let $M=3I-H+J/9$ and $L=4I+H-2J/11$. They are principal blocks of seven times the negative and positive orthogonal projections, respectively. The two full ranks are 44 and 54 by the spectrum and trace.

The projected columns for $a,b$ are redundant in each case. For the negative projection, the two relations are the columns at $a,b$ of $A+4I$ in the kernel of the projection. They are supported on the marked set and their two by two block has determinant 15. For the positive projection use $A-3I$, giving determinant 8. Consequently the checker may omit $a,b$ from both principal blocks. It checks the characteristic polynomials after multiplying by 9 and 11, respectively. For a real symmetric matrix $D$, positive semidefiniteness is equivalent to nonnegative coefficients of $\det(tI+D)$, since a negative eigenvalue would give a positive root. The multiplicity of zero determines the rank.

The [census](check_cores.py) gives rank 30 for $L$ in every surviving case. The rank of $M$ is 31 in 27,401 cases and 30 in the following six.

```text
012345 001122 002211 112200 221100
102345 001122 002211 112200 221100
102345 001122 110022 112200 002211
103245 001122 002211 112200 221100
103245 001122 002211 220011 110022
103254 001122 002211 112200 221100
```

In each of these six, the checker also exhibits a vector $v$ with seven entries of each sign, the rest zero, satisfying $Hv=3v$. Then $Gv=0$, so $B^\mathsf T v=0$. Extending by zeros gives a full 3-eigenvector. Compare the [prior norm-14 classification](https://github.com/1337isnot1337/conway-99/blob/483b97d5f3799a25b64244ab7a628b11eacfd485/research/eigenlattices/positive_lattice.md).

To compute the dimension of $\ker B$, the space $\ker B^\mathsf T$ consists of vectors supported on the 33 points whose images under $A$ stay there. Its sum-zero part splits into supported 3- and $-4$-eigenvectors, by applying the two spectral projections on the sum-zero space. These have dimensions $32-\mathop{\mathrm{rank}}M$ and $32-\mathop{\mathrm{rank}}L$. Indeed the corresponding kernels of the principal blocks must each be intersected with the sum-zero hyperplane, and the relations at $a$ above have nonzero sum. There is one further dimension in $\ker B^\mathsf T$ since $a$ is saturated. Hence the rank of $B$ is $\mathop{\mathrm{rank}}M+\mathop{\mathrm{rank}}L-32$, as claimed.

## The remaining integrality test

Take a marked graph listed by the enumeration and any binary $B$ with the stated row sums, Gram matrix and column rules. Put $R_0=J/9-B$ and let $M^\dagger$ denote the inverse on the range of $M$, zero on its kernel. Then existence of the required common adjacency $E$ is equivalent to existence of an orthogonal projection $P$ onto a subspace of $\ker B$ such that

```math
E=3I+J/9-R_0^\mathsf T M^\dagger R_0-7P
```

is integral. Its projection rank is necessarily $44-\mathop{\mathrm{rank}}M$.

In fact $M^2+R_0R_0^\mathsf T=7M$ by the two block equations. This implies that $M$ is positive semidefinite and the range of $R_0$ lies in that of $M$. The matrix

```math
P_0=\frac17
\begin{pmatrix}M\\R_0^\mathsf T\end{pmatrix}
M^\dagger
\begin{pmatrix}M&R_0\end{pmatrix}
```

is an orthogonal projection of rank $\mathop{\mathrm{rank}}M$ by multiplication. Its range is spanned by the first 33 columns of the putative negative projection. It kills the constant vector by the row sums. The all-one vector on the 66 points is in the row space of $B$, since the row of $p$ plus the sum of one fibre's rows is constant two.

In a completion, subtracting $P_0$ from the negative projection therefore gives a projection supported on the 66 points. Its range is orthogonal to the constants and killed by $R_0$, hence by $B$. Conversely any such $P$ on $\ker B$, extended by zeros, is orthogonal to $P_0$ and kills constants. Now $A=3I+J/9-7(P_0+P)$ has the specified marked blocks, row sums 14 and $A^2+A=12I+2J$. If the displayed $E$ is integral, so is $A$. At every row $i$,

```math
A_{ii}^2+\sum_{j\ne i} A_{ij}(A_{ij}-1)=0 .
```

All terms are nonnegative, so this is a loopless binary graph. Its trace fixes the rank. This adapts the [earlier integral splitting criterion](../README.md) to both markings.

## The earlier samples

In the original 24-point description write the marked adjacency as $Q$ and its 75 columns as $b_j$. For a given exterior vertex $j$, its exterior neighbour set $T$ must have size $14-\lvert b_j\rvert$ and satisfy

```math
\sum_{k\in T} b_k=2\mathbf1-(Q+I)b_j.
```

Every selected column shares at most one point with $b_j$. Any two selected columns share at most one point with each other because they already have $j$ as a common neighbour. [The search](check_samples.py) branches on one positive remaining coordinate and tries every subset of incident columns of the exact required size. Forbidding used or incompatible columns and removing overfilled branches preserves all solutions. The 52 samples have 424 failing vertices among the 3,900 tested, between three and sixteen per matrix. These failures concern only those samples.

## Replay

Run in this directory with Python 3.12 and `python-flint==0.9.0`.

```sh
python3 ../check_short.py
python3 check_samples.py
python3 check_cores.py
python3 check_projection.py
```

The [projection control](check_projection.py) extracts a residual projection and recovers the exterior block on the 9- and 243-vertex examples with residual ranks 1 and 88. It uses a closed neighbourhood in each example, without assuming a shortest marking there. The checks here are author checks. No independent review, Lean verification or external refereeing has taken place.
