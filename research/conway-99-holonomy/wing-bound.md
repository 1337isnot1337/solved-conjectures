# Switched unit labelings over one edge

**Research note for [Conway's 99-graph problem](https://github.com/1337isnot1337/solved-conjectures/issues/1352), 12 December 2026.** Assume a graph with adjacency matrix $`A`$ and parameters $`(99,14,1,2)`$. Fix any edge $`xy`$. Consider unit labelings

```math
 (A+4I)b=-2\mathbf1,\qquad b_i\in\{-1,0,1\},\qquad b_x=b_y=1.
```

The cost is $`b^tb`$. Put $`d_i=(3I-A)e_i`$, switch $`b`$ to $`b'=d_x+d_y-b`$, and use the difference $`t=b-b'`$ up to overall sign to represent the unordered pair.

**Theorem.** At cost 23 there are at most **14** switched pairs whose differences are mutually orthogonal. There are at most **16** in a family whose differences have pairwise scalar products divisible by seven. Moreover a difference at cost 21 is orthogonal to every difference at cost 23 with which its scalar product is divisible by seven.

Neither the graph nor any extra labeling is assumed to exist. The orthogonal bound does not require a rank hypothesis or a restriction to a chosen lattice. The second bound does require divisibility. It applies, for example, if all $`b+\mathbf1/9`$ are in the integral span of the columns $`d_i+\mathbf1/9`$. Indeed then $`t`$ is also in that span, and every column pairs with any integral $`-4`$ eigenvector in a multiple of seven. The bounds address both possible minima $`178/9,196/9`$ of the first translate since the cost 23 result never assumes absence of cost 21. No bound here forces a contradiction for the whole graph.

## Matchings at the two roots

The [first translate](https://github.com/1337isnot1337/solved-conjectures/blob/d8b05ebfdbf2bbbbca90a1f69844b0cddbf6bc36/research/conway-99-rooted/SHORT.md), [degree counts](https://github.com/1337isnot1337/solved-conjectures/blob/d8b05ebfdbf2bbbbca90a1f69844b0cddbf6bc36/research/conway-99-rooted/SECOND.md#local-degree-counts), [Djematene's note 244, Section 2](https://github.com/amazing-source/conway99-c1/blob/18d4c08187065dbde2c0707c5364734ee64c67de/notes/244_CODEX_FANTOMES_ET_CIBLE_INDEPENDANTE_UNIFORME.md) and [Zhang's switch](https://github.com/mxym/math/blob/08aa76b1bf8930a5745eb02af9cf49525ec1d5f9/research/conway-99/unpublished-neighbor-sieve/shared-norm-18/two-extra-marks-intersecting.md) give the starting structure. Here are the details needed for the bounds.

The label sum is $`-11`$. At cost 23 the sign sets $`P,N`$ have sizes 6 and 17. At a positive site the number of negative neighbours is six plus its positive degree, and at a negative site the number of positive neighbours is two plus its negative degree. Thus $`e(N)=1+e(P)`$. Negative sites use at least $`17+4e(N)`$ of the $`30-e(P)`$ common-neighbour slots of positive pairs. Consequently $`xy`$ is the only positive edge. If the two negative edges met, their central vertex would see four positives. The two leaves would each see three positives, at most one among those four by adjacency to the centre. They would share the remaining two positives and the centre, impossible. At cost 21 the sign sizes are 5 and 16, $`e(N)=e(P)-1`$, and $`16+4e(N)\le20-e(P)`$ forces $`e(N)=0`$.

The switch preserves the equation and cost since $`d_i^tb=7b_i+2`$ and $`\|d_x+d_y\|^2=36`$. It preserves the values at $`x,y`$, and no entry exceeds one. A value at most $`-2`$ would require at least six positive neighbours, but would consume at least one of the at most six units in $`\sum_i b'_i(b'_i+1)/2`$. Thus the switch is unit. The third point $`z`$ of the triangle on $`xy`$ must be negative in both labelings since their sum there is $`-2`$.

Write $`X=N(x)\setminus\{y,z\}`$, $`Y=N(y)\setminus\{x,z\}`$, $`W=X\cup Y`$. Each root gives six mate edges in its wing. Matching opposite edges of squares on $`xy`$ gives a bijection between the wings, since each vertex in one has precisely one neighbour in the other. These three matchings exhaust the induced edges of $`W`$ and give cycles of length divisible by four.

The difference $`t`$ is a $`-4`$ eigenvector vanishing at $`x,y,z`$. On $`W`$ it takes values $`s=\pm1`$, balanced separately on the two wings, since each position is negative in just one of the two labelings. Each cycle edge with agreeing signs is a negative edge of one labeling. Hence all such agreements form a matching with at most four edges at cost 23 and none at cost 21. Off the triangle and wings the values are $`0,\pm2`$. The squared length $`4b^tb-36`$ is 56 or 48 respectively.

## A projection inequality

We use a short-vector fact from the [signed support argument](https://github.com/mxym/math/blob/08aa76b1bf8930a5745eb02af9cf49525ec1d5f9/research/conway-99/short-support-packing/README.md). A nonzero integral $`-4`$ eigenvector of squared length at most 14 has length squared exactly 14, with seven sites of each sign and no other nonzero sites. Indeed a magnitude at least two would require opposite mass at least eight and hence total absolute mass at least sixteen. With $`n`$ sites of each sign the common-neighbour count gives $`6n\le2\binom n2`$, because each site has at least four opposite neighbours. Thus $`n=7`$ and equality holds. Each sign set is independent and every pair in it already has both common neighbours in the opposite sign set. In particular an exterior site sees at most one of either sign. These are the signed Fano vectors.

Take $`m`$ mutually orthogonal differences $`t_j`$ at cost 23, with restrictions $`s_j`$. Set

```math
 G=3I-A+J/9,\qquad v_i=Ge_i/\sqrt7.
```

The graph equation gives $`G^2=7G`$ and $`Gt_j=7t_j`$. Thus $`G`$ is the Gram matrix of the $`v_i`$. For a coefficient vector $`\lambda`$ supported on $`W`$, let $`F=\sum_i\lambda_i v_i`$ and let $`F^\perp`$ be its projection off the three triangle vectors. Bessel's inequality on the orthonormal vectors $`t_j/\sqrt{56}`$, perpendicular to the triangle, gives

```math
 \sum_j(\lambda^t s_j)^2\le8\|F^\perp\|^2.
```

If $`F=F^\perp`$ and equality holds, then

```math
 G\lambda=\frac18\sum_j(\lambda^t s_j)t_j .
```

On three successive vertices of a wing cycle take coefficients $`1,-1,1`$. Each wing has coefficient sum zero or one. In some order the inner products of $`F`$ with the triangle vectors are $`(-8,1,1)/9`$. Their Gram matrix $`4I-8J/9`$ has inverse $`I/4+J/6`$, giving

```math
 \|F^\perp\|^2=13+1/9-5/18=77/6.
```

Assume there are at least fifteen pairs and take exactly fifteen. Let $`l_i`$ count agreements across these fifteen on the cycle edge starting at position $`i`$, with indices read cyclically. In the triple there is at most one agreement per field. With $`L=l_i+l_{i+1}`$, the inequality is $`135-8L\le8\cdot77/6`$. Thus $`L\ge5`$. All 24 triples together require at least 120, while each field contributes at most eight. Hence **every field has four agreements and every triple has exactly five**. On each cycle the counts alternate between $`a`$ and $`5-a`$, with $`0\le a\le2`$.

## A longer cycle would force four short vectors

Suppose some cycle has length at least eight. Start at an edge with count $`a`$ and take four consecutive vertices with coefficients $`1,-1,1,-1`$. The wing totals vanish and $`\|F\|^2=18`$. Let $`b_0`$ count fields agreeing on both end edges of this path. There are $`10-a+b_0`$ fields with no agreement on the path, giving absolute inner product four with the coefficient vector. The $`2(a-b_0)`$ agreeing on just one end give two. All others give zero. Hence

```math
 160-8(a-b_0)\le144.
```

This forces $`a=2`$, $`b_0=0`$ and equality. In the equality formula, $`G\lambda`$ is integral and the eight contributions $`\pm t_j/2`$ sum to an integral vector because all fields have the same coordinate parities. Thus a signed sum of the remaining four contributing fields divided by four is integral. Reversing any two signs preserves integrality, again by parity.

Absorb the original signs into these four fields and combine them with the following rows, dividing by four.

```math
 \begin{pmatrix}
 1&1&1&1
 \\ 1&1&-1&-1
 \\ 1&-1&1&-1
 \\ 1&-1&-1&1
 \end{pmatrix}
```

Orthogonality gives four integral eigenvectors of squared length 14. Each vanishes at the triangle and can therefore meet each wing in at most two sites by the short-vector fact. Yet at every wing site the sum of their four squared coordinates is one, by column orthogonality of the matrix. This requires $`24\le4\cdot4`$, impossible.

## Six four-cycles

Every field now has two agreements on each of two cycles and none elsewhere. Call these two cycles broken for that field. On each cycle $`i`$ take alternating coefficients $`\lambda_i`$ starting at a chosen vertex with coefficient one. Put $`C_{ij}=\lambda_i^ts_j/4`$. This is zero for a broken cycle and a sign otherwise. The alternating vector has squared Gram norm 20, so the projection inequality allows at most ten unbroken fields on each cycle. Since $`6\cdot10=15\cdot4`$, equality holds throughout. In particular

```math
 G\lambda_i=\frac12\sum_j C_{ij}t_j,\qquad CC^t=10I.
```

The latter identity follows because different cycles have no edges between them and the coefficient sums vanish. The supports of two rows $`i,k`$ intersect in $`5+n_{ik}`$ columns, where $`n_{ik}`$ counts fields broken at both. Orthogonality makes $`n_{ik}`$ odd. Its sum over the fifteen pairs is fifteen, so each pair occurs once. Index columns by the edges of $`K_6`$ joining the two broken cycles.

For each $`i`$, take the row of signs at its chosen vertex on the five columns incident with $`i`$, extended by zero elsewhere. Call this row $`D_i`$. The full row of signs there is $`C_i+D_i`$. Evaluating the equality formula for $`k\ne i`$ at this vertex gives $`D_i\cdot C_k=0`$. It also holds for $`k=i`$ by disjointness.

Write $`q_i`$ for the product of all nonzero entries in $`C_i`$ and $`D_i`$ together. For distinct $`i,k`$, the six common entries of $`C_i,C_k`$ have three opposite pairs, whereas each of $`D_i,C_k`$ and $`C_i,D_k`$ has two opposite pairs on four common entries. Multiplying gives

```math
 q_iq_k D_{i,ik}D_{k,ik}=-1 .
```

Multiply each $`D_i`$ by $`q_i`$. Then multiply columns of both matrices by signs so each column of $`D`$ has a plus at the smaller endpoint and a minus at the larger. The orthogonality relations persist. Each $`C_i`$ now orients the complete graph on the other five points, and orthogonality to the rows of $`D`$ says that every point has outdegree two.

The [finite check](wing-bound.py) enumerates all such rows by fixing the first nonzero sign to one, which just chooses between a tournament and its reversal. It tries the other nine signs in all ways and retains the twelve balanced rows. In order of the six omitted points, append every row orthogonal to all earlier rows. The respective numbers of prefixes are

```math
 12,\quad36,\quad66,\quad72,\quad24,\quad0 .
```

There is no sixth row. This proves the orthogonal bound.

## Scalar products divisible by seven

The inner product of any two differences at the fixed edge is divisible by four. Indeed both sign words in each wing are balanced on twelve positions, hence their Hamming distance is even. Off the wings both differences are even. Under the additional divisibility hypothesis the inner product is therefore a multiple of 28. Between costs 21 and 23 a nonzero product must be $`\pm28`$ by Cauchy. Orient to obtain $`28`$. The half-difference would be integral of squared length $`(48+56-56)/4=12`$, impossible.

Now consider distinct cost 23 pairs in such a family. Regard the differences as lines. Join two lines when they are nonorthogonal, and choose representatives $`t,u`$ with product 28. Then $`f=(t-u)/2`$ is an integral signed Fano vector and its line labels the edge. Moreover $`t\cdot f=14`$, so reflection in the hyperplane normal to $`f`$ sends $`t`$ to $`u`$.

All these labels have mutual products divisible by seven, on clearing the denominator four. Distinct Fano lines have absolute product at most four by [Zhang's three-point closure](https://github.com/mxym/math/blob/08aa76b1bf8930a5745eb02af9cf49525ec1d5f9/research/conway-99/short-support-packing/README.md#the-fano-configuration-is-determined-by-three-vertices-of-one-sign). Indeed after orienting the product nonnegative there are at most two common positives and two common negatives. Thus distinct labels are orthogonal. By [Zhang's exclusion of three orthogonal Fano configurations](https://github.com/mxym/math/blob/08aa76b1bf8930a5745eb02af9cf49525ec1d5f9/research/conway-99/unpublished-neighbor-sieve/README.md#three-orthogonal-fano-configurations-cannot-coexist), there are at most two labels.

One label cannot occur in different connected components. Both endpoints of an edge in another component would be perpendicular to the original two endpoints, hence also to their half-difference. Within a component, every line is reached by products of the indicated reflections. With one label this gives at most two lines. With two labels the reflections commute and give at most four lines. In the latter case take a line incident with both labels. Its projections onto both label directions are nonzero and have squared length 14 apiece. Its projection off them has squared length 28, so independently reversing signs on the two projections gives four distinct lines. Lines differing in both signs are orthogonal, since $`28-14-14=0`$. Deleting at most two lines in total therefore leaves an orthogonal family. This proves the bound of sixteen.

## Checks and overlap

Run `python3 wing-bound.py` with Python 3 from this directory. It uses only integers and the standard library. A separate check generated the five-point cyclic tournaments from permutations and found clique number five for the compatibility graph on the 72 rows up to reversal. I also replayed [Zhang's three-configuration checker](https://github.com/mxym/math/blob/08aa76b1bf8930a5745eb02af9cf49525ec1d5f9/research/conway-99/unpublished-neighbor-sieve/three_fano.py) at the cited revision. It passed the six cases. These are author checks of the present argument and a replay of a dependency. There is no independent review of the present argument or Lean verification.

[Zhang's earlier parity argument](https://github.com/mxym/math/blob/08aa76b1bf8930a5745eb02af9cf49525ec1d5f9/research/conway-99/unpublished-neighbor-sieve/shared-norm-18/cost21-edge-parity.md) bounds labelings at cost 21 under additional spectral exclusions. [Research PR 1999](https://github.com/1337isnot1337/solved-conjectures/pull/1999) studies support uniqueness. Here the restrictions come from simultaneous projections of signs on both wings at cost 23, allowing defects on the mate and square matchings. This does not give an unconditional count of all cost 23 pairs on the edge.

I supplemented the [earlier source screen](cross-root-sources.md) on 12 December 2026 around 22:00 UTC with cost 23, 196/9, fantôme, ghost vertices, signed eigenvectors, Fano, orthogonal, switch and wing transport. These included the source trees cited above and [Hexagon](https://hexagonmath.org/api/v1/works?q=Conway%20Fano%20eigenvectors&limit=100), [DataCite](https://api.datacite.org/dois?query=strongly%20regular%20graph%20signed%20eigenvectors&page%5Bsize%5D=50), [OpenAIRE](https://api.openaire.eu/search/publications?keywords=strongly%20regular%20graph%20signed%20eigenvectors&format=json&size=30) and [Zenodo](https://zenodo.org/api/records?q=%2299-graph%22%20AND%20%22eigenvector%22&size=20). [Wu and Peng's six-prism exclusion](https://doi.org/10.5281/zenodo.24834120) concerns a full triangle shell and cannot by itself exclude the six four-cycles on just two wings here. Two broad DataCite responses were truncated. No search certifies priority or rules out an unindexed proof.
