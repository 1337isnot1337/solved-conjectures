# Short sums of standard columns at squared length 196/9

**Research note, 12 December 2026 UTC.** Assume a graph with the parameters in the [five-site note](SECOND.md). Use its notation $D=3I-A$, $W=D+J/9$, $w_i=We_i$ and $H_1$. The five-site note gives an exact membership criterion in the integral span given the full eigenlattice. Here we describe images of short sums, allowing repetitions and cancellations, and relate generation to a binary code. All assertions concern the shell at $196/9$ even if the minimum is $178/9$.

For an integral coefficient vector $x$ write $m=\sum x_i$ and $E(x)=\sum_{i\sim j}x_ix_j$ with each edge taken once. For a set $S$ write $e(S)=E(\mathbf1_S)$ and $D_S=D\mathbf1_S$. Since $W^2=7W$,

```math
Wx\in H_1,\quad\|Wx\|^2=196/9
\quad\Longleftrightarrow\quad
m\equiv1\pmod9,\qquad
27\|x\|^2-18E(x)+m^2=28 .
```

## Up to eleven signed columns

**Theorem 1.** With $`\sum\lvert x_i\rvert\le11`$, all the possibilities are as follows. Every row suffices as well.

| Coefficients | Condition |
|---|---|
| $e_i$ | Any site $i$ |
| $`-\mathbf1_S`$ | Eight sites, fourteen edges, necessarily a rook grid missing one corner |
| $`\mathbf1_S+e_i`$ | Nine-site rook grid $S$ and $i\in S$, giving $w_i$ |
| $`\mathbf1_S`$ | Ten sites with nineteen edges |
| $`\mathbf1_S-\mathbf1_T`$ | A triangular prism $S$ and a disjoint five-site graph $T$ with six edges, with no edges between the two sets |

The five-site graph is a bowtie (two triangles meeting at one vertex) or a house (a triangle and an edge, with a matching from both ends of the edge to the triangle). The [incomplete grid](https://github.com/1337isnot1337/conway-99/blob/483b97d5f3799a25b64244ab7a628b11eacfd485/research/grids-and-triangles/incomplete_grid.md) and its [mark](https://github.com/mxym/math/blob/08aa76b1bf8930a5745eb02af9cf49525ec1d5f9/research/conway-99/unpublished-neighbor-sieve/nongrid-squares-fano-unconditional.md) are known.

### Proof

For $n$ sites with internal degrees $d_i$ and $e$ edges,

```math
\sum_i d_i^2\le2n(n-1),\qquad
e\le d+\lfloor d/2\rfloor+2(n-1-d)+\binom{n-1-d}2
```

for each degree $d$. The first bound counts two-step walks inside the set. For the second, the neighbors of that vertex induce a matching and each nonneighbor meets at most two of them. Two degrees sum to at most $n+1$ by the common-neighbor bounds.

For $n=1$ through 9 we obtain upper bounds $0,1,3,4,6,9,11,14,18$ on $e$. Use Cauchy on the first inequality. For $n=5$ a degree of three or more forces at most six edges by the second inequality. For $n=7,8$ a degree of at least four or five respectively forces at most eleven or twelve edges. At eight with maximum degree four and at least fifteen edges there would be at least six vertices of degree four. Each needs total degree deficit at least two among its neighbors relative to four, since the neighbor degree sum is at most fourteen by two-step counting. The total deficit is at most two and a deficient vertex cannot see six vertices.

At nine sites with eighteen edges, equality in Cauchy gives degree four everywhere and every pair has its full quota of common neighbors. This is the rook grid. Indeed the four neighbors of a site form two pairs, and the other four sites correspond to pairs crossing those pairs. The edges along the two coordinates are forced by the triangle quotas. Each outside site sees at most one grid vertex, hence exactly one by counting. Thus $W\mathbf1_S=0$.

At five or six sites with six or nine edges there must be a triangle. Otherwise a vertex of degree at least three has an independent neighborhood receiving at most two edges from each nonneighbor, giving at most five or eight edges respectively by omitting the matching term in the bound. Each site outside a triangle meets it at most once. This proves the house, bowtie and prism alternatives.

For a nonnegative vector $z$ of mass $l$ one has $E(z)\le l^2/3$. Move all the mass of a nonadjacent pair of occupied sites to the one with larger neighbor sum. This never decreases $E$ and terminates on a clique of size at most three. Now $m$ is one of $1,-8,10$.

If $m=1$, write $x=p-q$ on disjoint supports, of masses $k+1,k$ with $0\le k\le5$. Put $`g(z)=3\|z\|^2-2E(z)`$. We need

```math
g(p)+g(q)+2p^tAq=3 .
```

For masses $0$ through $6$ the respective lower bounds on $g$ are $0,3,4,3,4,3,0$. They follow from the edge bounds for unit entries. For a nonunit vector use $`\|z\|^2\ge l+2`$ and the mass bound on $E$. At mass six, equality with a nonunit would require a single double on a five-site support, giving $E\le6+4\lt12$. Hence either $k=0$ or $k=5$ with both supports as dense as possible and anticomplete.

For the other sums all coefficients have one sign. For $z=\lvert x\rvert$ coordinatewise we need $g(z)=-4$ or $-8$, respectively. The mass bound implies $`\|z\|^2\le12`$ or $`\|z\|^2\le18`$ respectively, using parity. The table checks the nonunit possibilities. The second column lists just the entries exceeding one.

| Mass | Repeated entries | Required $E$ | Upper bound |
|---|---|---:|---:|
| 8 | 2 | 17 | 15 |
| 8 | 2, 2 | 20 | 17 |
| 10 | 2 | 22 | 22 |
| 10 | 2, 2 | 25 | 24 |
| 10 | 3 | 28 | 24 |
| 10 | 2, 2, 2 | 28 | 26 |
| 10 | 3, 2 | 31 | 27 |
| 10 | 2, 2, 2, 2 | 31 | 27 |

To verify the bounds put $r=z-\mathbf1_S$ on the support $S$. Then $E(z)=e(S)+\sum r_i d_i+E(r)$. Sum the two-degree bound over pairs of repeated sites. For a single double or triple use the degree-dependent edge bound as well as the global edge bound. For example at mass ten and one double, a degree at least five gives $e+d\le21$. Equality at 22 therefore requires the nine-site grid. The two unit cases follow from the norm criterion.

### The dense supports

The [standard-library enumerator](check_generators.py) gives the following counts subject only to the internal edge count and the pair ceilings. For eight sites it finds just one type. Deleting a corner of the rook grid realizes this type as an abstract graph. Each signature below is a nonincreasing degree list.

| Sites | Edges | Signature | Types |
|---:|---:|---|---:|
| 8 | 14 | `44443333` | 1 |
| 10 | 19 | `5444444441` | 1 |
| 10 | 19 | `5444444432` | 2 |
| 10 | 19 | `4444444442` | 1 |
| 10 | 19 | `5444444333` | 3 |
| 10 | 19 | `4444444433` | 10 |

The enumerator uses the two inequalities above and fills one adjacency row at a time. It discards a branch only when degree or pair bounds fail or a permutation of as yet undistinguished vertices realizes an earlier choice. It tests isomorphism of survivors by extending a partial bijection. The ten-site labeling $D_S+\mathbf1$ takes the values $4-d_i$ inside and $1-d_i$ outside, counting contacts with $S$. Thus the five ten-site signatures give, in order, standard, reflected, reflected, unit and unit labelings.

## Short relations modulo two

Over the binary field put $B=\ker(I+A+J)$. This is the reduction of $\ker W\cap\mathbb Z^{99}$. Indeed $9W$ reduces to $I+A+J$ and its integral kernel is primitive of rank 55. In characteristic two, $A$ is idempotent of rank 54 from its characteristic polynomial. The image of $J$ adds one disjoint dimension and $I+A+J$ is complementary to $A+J$. Thus the binary kernel has exactly the required dimension. In particular

```math
Wx/2\ \text{is generated by the standard columns}
\quad\Longleftrightarrow\quad
x\bmod 2\in B.
```

In one direction subtract twice an integral representative. In the other subtract an integral kernel lift. If $Wx/2\in H_1$, its fractional part implies $m\equiv2\pmod9$ and $Dx$ is constant modulo two with entries congruent to $m$. Thus $x\bmod2\in B$ automatically.

**Theorem 2.** Every odd word of $B$ has weight at least nine. The weight-nine words are exactly the nine-site grids.

For an odd word on $S$ of size $s$ we have $A\mathbf1_S\equiv\mathbf1-\mathbf1_S$ modulo two. Set $q=(A\mathbf1_S+\mathbf1_S-\mathbf1)/2$. It has nonnegative integral entries and

```math
Aq=6\mathbf1_S+(s-7)\mathbf1,\qquad
\sum_i\binom{q_i}2=\frac{2s^2-47s+2e(S)+297}8 .
```

These identities follow by squaring and summing, using $A^2+A=12I+2J$. At $s\le7$ they are impossible. For equality at seven every exterior neighbor sum vanishes, and every vertex has an exterior neighbor, so $q=0$.

For $s=9$ the same exterior argument gives $q_i\le2$. Among the nine sites let $a,b,c$ have internal degrees four, two and zero respectively. Write $r$ for the number of exterior sites seeing five of the nine. Counting the entries of $q$ equal to two gives $4r=3b+2c$. Those $r$ five-subsets have pairwise intersections of size at most two. For $r>0$, if $t_i$ are their point multiplicities, Cauchy gives

```math
25r^2/9\le\sum t_i^2\le5r+4\binom r2 ,
```

so $r\le3$. Each such exterior vertex has neighbor sum two in $q$ and hence sees at least three of the $c$ isolates. Therefore $c\ge3$, $b\le2$, $c\le6$ and $a\ge1$. In at most six active vertices two degree-four vertices cannot be adjacent, as they would have two common neighbors. A degree-four vertex would then need four degree-two neighbors. This contradiction proves $r=0$ and all degrees are four. The grid description and its converse follow as above.

## Half sums using at most eleven signed columns

**Theorem 3.** A nonstandard vector in $H_1$ of squared length $196/9$ with a representation $Wx/2$, $x$ integral and $`\sum\lvert x_i\rvert\le11`$, is obtained exactly by the following rules. Write $S$ for the support of an odd word of $B$ on eleven sites.

- If $e(S)=17$, take $x=\mathbf1_S$ or take $x=2\mathbf1_T-\mathbf1_S$ where $T$ is a pair in $S$ with exactly two edges from $T$ to $S\setminus T$.
- If $e(S)=13$, take $x=2\mathbf1_T-\mathbf1_S$ where $T$ is a pair of isolated vertices of $S$.

There are no repetitions of columns in such an $x$. A choice in either row is sufficient without further lattice conditions.

**Proof.** The residue condition on $m$ and the norm condition give

```math
m\equiv2\pmod9,\qquad
27\|x\|^2-18E(x)+m^2=112 .
```

Conversely these equations and $x\bmod2\in B$ suffice. If $x$ is even, Theorem 1 gives only standard columns at this length. For a nonempty even-weight parity support $S$ of size $s$, the induced degrees are odd and all exterior contact counts even. Write $q=(A\mathbf1_S-\mathbf1_S)/2$. Directly,

```math
\sum_i\binom{q_i}2=\frac{2s^2-13s-6e(S)}8 .
```

Thus $s\ge8$ since $e(S)\ge s/2$, and at eight there are four disjoint edges with only zero or two contacts from each exterior vertex. This is also the [binary octad argument](https://github.com/mxym/math/blob/08aa76b1bf8930a5745eb02af9cf49525ec1d5f9/research/conway-99/unpublished-neighbor-sieve/binary-octad-zero-layer.md).

At $s=8$ write $x$ as a sign vector $v$ on $S$ with possibly one addition $2\epsilon e_i$, where $\epsilon=\pm1$ and an addition on $S$ must have the existing sign. We need $m=2$ and $x^tDx=12$. But $v^tDv\ge16$, and the addition changes this by $12+4\epsilon(Dv)_i$, positive even outside $S$ since $`\lvert(Dv)_i\rvert\le2`$ there.

At $s=10$ all coefficients on $S$ are signs with six pluses and four minuses. We need $E(x)=9$. The binomial sum gives $e(S)\le11$ and $e(S)\equiv1\pmod4$. Hence $e(S)=9$ with no edge between signs. On the four negative sites the only possibilities are a claw or two disjoint edges. The six positive sites therefore carry at least six edges. A degree-five site there would have all other positives in its neighborhood, where the matching bound and odd degrees force all five to have degree one. That gives only five edges. So all degrees are one or three, with four degree-three sites. The binomial sum of two is now entirely exterior. There are exactly two exterior sites with four contacts and the other exterior contact counts are zero or two.

Two disjoint edges on the negative sites would put four degree-three sites among the six positives. There would be at least five edges on those four sites, impossible. Therefore the negative sites form a claw. The three positive degree-three sites form a triangle with three pendant edges.

At the claw center the sum of the ten-set contact counts on its neighbors is $12+20-3=29$. Its three internal neighbors contribute three, and the eleven exterior neighbors each have at least two contacts. Their sum 26 forces both four-contact sites. At a leaf of the claw the sum is $12+20-1=31$. The center contributes three and the thirteen exterior neighbors contribute 28, forcing exactly one four-contact site at each leaf. Yet each of the two such sites sees at most one leaf as it is adjacent to the center. This is impossible.

For odd $s$ we have $m=-7$ or 11. If $s=9$ then $S$ is a grid. When $m=11$ the only possibility is to add two copies of a site to $\mathbf1_S$, giving a standard column. At $m=-7$, replace $x$ by $x+\mathbf1_S$, leaving the image unchanged. The result is even of sum two with total negative mass at most two. Theorem 1 again gives a standard column.

Finally let $s=11$. The size bound forces unit coefficients. For any such odd support, $W\mathbf1_S/2$ lies in $H_1$ and its squared length is at least $178/9$. The norm formula and $e(S)\equiv1\pmod4$ from the odd binomial sum give $e(S)\le17$. At $m=11$ we need exactly 17 edges. At $m=-7$ we need $E(x)=13$, which gives the two cut conditions in the theorem. With zero cut the two selected sites must both be isolated by even degree.

To see that the outputs are nonstandard, at 17 edges the first labeling is $(D\mathbf1_S+\mathbf1)/2$, with no entry exceeding two. A pair with cut two consists either of adjacent degree-two sites or of an isolate and a degree-two site. The signed labeling is $d_i+d_j$ minus the first labeling at this pair $i,j$. Its entries on the pair are respectively $1,1$ or $1,2$, and elsewhere at most one by the profile classification in [the five-site note](SECOND.md). At 13 edges the signed labeling is $(Dx-\mathbf1)/2$, equal to one at both selected sites, which rules out a standard column. In fact there cannot be a third isolate, since that site would get value $-2$.

## Exact counts from the negative matching

These relations do not require a coefficient-length bound. A **charge** $j$ labeling $z$ satisfies $(A+4I)z=-2j\mathbf1$. Write $G_{j,t}$ for the number of such integral labelings of cost $t=z^tz$. Its centered vector is $z+(j/9)\mathbf1$. Count either all of them or throughout only those whose centered vector is generated. Keep both orientations of neutral vectors.

Write $F=G_{0,14}$, $M=G_{2,22}$, and $S_i$ for the number of unit labelings of charge one and cost 23 with $i$ positive edges. Let $U$ count unit neutral vectors of cost 28 and $R$ count charge-three labelings of cost 39 with two or three independent positive sites, all with value one. Then

```math
\begin{aligned}
G_{0,28}&=U+12S_0+10S_1+21F,
\\ G_{3,39}&=231+22M+21F+S_0+2S_1+R.
\end{aligned}
```

In particular the sum of the first count and twice the second is

```math
462+44M+63F+14(S_0+S_1)+U+2R.
```

Compare Zhang's earlier [Fano translations](https://github.com/mxym/math/blob/08aa76b1bf8930a5745eb02af9cf49525ec1d5f9/research/conway-99/unpublished-neighbor-sieve/fano-motif-transports.md) and [norm-28 directions](https://github.com/mxym/math/blob/08aa76b1bf8930a5745eb02af9cf49525ec1d5f9/research/conway-99/unpublished-neighbor-sieve/shared-norm-18/two-extra-matchings.md). The formulas here account for each matching edge, the two possible orientations of a single double, and the residual populations.

For the first formula suppose $y$ is neutral of cost 28. No coordinate can have magnitude three or more, since orienting it positively would give a charge-one labeling $d_i-y$ of cost at most nine. At a positive double, $b=d_i-y$ has cost 23 and $b_i=1$. Conversely every such pair $b,i$ works. For unit $b$, the double at $i$ is the only positive double and the only possible negative double comes from a positive neighbor of $i$. For reflected $b=d_j+f$ the three positive unit sites lie outside the neighborhood of $j$ and are mutually nonadjacent. Thus $y$ has exactly the two doubles, at $i,j$. The isolated positive sites of unit labelings give $6S_0+4S_1$ singly doubled vectors and their negatives. The vectors with both signs doubled give $2S_1+3\cdot7F$ with the orientation already fixed by the positive double.

For the second formula, $\sum c_i(c_i+1)/2=3$ at charge three and cost 39. A site $i$ with value two must have fourteen negative neighbors and $c-d_i$ is the negative indicator of a 22-coclique. Conversely every such charge-two indicator gives 22 choices of $i$. A negative double must see two positives by the equation, and a negative triple is impossible. Hence in all remaining cases there are two or three positive units.

For any positive edge $pq$ of $c$, subtract $d_p+d_q$. This gives a charge-one labeling $b$ of cost 23 with a negative edge $pq$. Conversely add back that sum at any negative edge of $b$. The seven edges at each standard column give the 231 triangle labelings $D_T$, each with three choices of positive edge. For a reflected column at $j$ there are exactly three negative edges, all with cap $j$. Indeed four positive neighbors in the norm-14 vector cancel four distinct pairs of the neighborhood matching at one end each. The other six negative sites of the norm-14 vector each share both common neighbors with $j$ among the four canceled sites. Thus none creates a new negative edge. In the reflected and unit cases the addition makes $pq$ the unique positive edge, since all other neighbors of either end have value at most zero after addition. These contributions give the claimed equality. All operations change centered vectors by sums of standard columns, possibly after negation.

### Counting bowties in charge three

There is a further exact correspondence. Count charge-three, cost-39 labelings $c$ together with an induced bowtie $Q$ among their $-1$ sites. Their number equals the number of unit $b$ at charge one, cost 23 whose two negative edges have the **same positive cap**. The maps in both directions are

```math
b=-c-\mathbf1-D_Q,\qquad c=-b-\mathbf1-D_Q .
```

Indeed $D_Q^2$ in the sense of squared length is $21\cdot5+2\cdot25-14\cdot6=71$. The vector $-c-\mathbf1$ has cost 72 and dot product 12 with each $d_i$ on $Q$. Hence $b$ has cost 23. The center of $Q$ receives value one and its four leaves value $-1$. A standard or reflected column cannot have these values, since its negative edges are capped by its unique nonunit positive site. Conversely for the indicated $b$ the bowtie is recovered from the matching and its common cap. On $Q$, $b=-D_Q$ in restriction, so $c$ is $-1$ there. Also $b^tD_Q=-11$ and $\mathbf1^tD_Q=-55$, giving $c^tc=39$. The two charge equations follow from $(A+4I)D=-2J$.

For example, classify prisms $S$ by equal images $W\mathbf1_S$. For each class and each bowtie $Q$ anticomplete to a representative, take $c=-D_S-\mathbf1$. This has charge three and cost 39 since a prism is cubic on six sites. It equals $-1$ on $Q$. Distinct pairs of class and bowtie therefore give distinct generated unit labelings with two negative edges having the same positive cap. This accounts for the bowtie case of the last row of Theorem 1 without counting a class once for each representative.

## Scope

Both tests classify short representations, including half sums in the second test. They do not bound the representation length of an arbitrary generated vector, and the graph is not known to force any nonstandard point of the shell. These are author checks. No independent review or Lean verification has been carried out.
