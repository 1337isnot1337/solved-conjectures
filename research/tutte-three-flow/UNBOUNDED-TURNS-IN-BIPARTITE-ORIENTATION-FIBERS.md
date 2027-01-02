# Unbounded turns in bipartite orientation fibers

**Reviewed partial research, December 1, 2026.** Bounded degree, a bipartite
tie graph and an exact closest-state face do not bound the exceptional
paths in FT6. For every positive integer $`r`$, the construction
below has a connected simple bipartite subcubic physical graph and
exactly $`r`$ half-integral coordinates at one extreme point. It is
an orientation-fiber diagnostic for
[FC](FRACTIONAL-COHERENCE-AND-TIGHT-COMPONENTS.md) and
[FT](TIGHT-COMPONENT-TURNS-AND-FRACTIONAL-COHERENCE.md), not an
original critical three-flow source.

## 1. One physical block and two reference orientations

The vertices are $`0,1,2,3,4,5,a`$. The candidate path is
$`P=0-1-2-3-4`$. The nine edges and the old directions are

```math
0\to1,\quad2\to1,\quad2\to3,\quad3\to4,\quad
1\to a,\quad a\to3,\quad5\to2,\quad4\to5,\quad5\to0.
\tag{BO1}
```

Their outgoing totals, in the displayed vertex order, are
$`d=(1,1,2,1,1,2,1)`$. The graph is bipartite with classes
$`L=\{0,2,4,a\}`$ and $`H=\{1,3,5\}`$. Define the second
reference $`D_1`$ by orienting every edge from $`L`$ to $`H`$.
Both references have minority degree at most one at every vertex.

Let the orientation cost be disagreement with $`D_1`$, zero in
its direction and one in the reverse direction. Set $`\pi=0`$
on $`L`$ and $`\pi=1`$ on $`H`$. At either allowed tail of
every edge, cost minus $`\pi`$ is zero. Thus all nine edges are
actual ties for this closest-state objective. Every orientation
with outgoing totals $`d`$ has cost
$`\sum_v\pi(v)d(v)=4`$, so the entire feasible fiber is the
minimum-cost face. **BO2**

## 2. The exact fractional interval

Apply FC to $`P`$, with both endpoints allowed on every edge.
At $`Y=\{1,a,3\}`$ the old outgoing cut has size one, while
$`P[Y]`$ has two components and contains neither endpoint. Hence

```math
b(Y)=1,\qquad\gamma_P(Y)=2,\qquad x_P\le\frac12.
\tag{BO3}
```

At $`x_P=1/2`$ the following table gives an actual feasible
endpoint allocation. The two numeric entries are the amounts
allocated to the endpoints in the indicated order; they sum to
the edge's capacity.

```math
\begin{array}{c|cc}
\text{edge and endpoint order}&\text{first}&\text{second}
\\01&1/2&0
\\21&1/2&0
\\23&1/2&0
\\34&0&1/2
\\1a&1/2&1/2
\\ a3&1/2&1/2
\\25&1/2&1/2
\\45&1/4&3/4
\\50&3/4&1/4
\\04\text{ (macro)}&1/4&1/4
\end{array}\tag{BO4}
```

The outgoing totals are $`d-x_P\mathbf1_{\{1,2,3\}}`$,
exactly as required. Interpolating this allocation with the old
orientation at $`x_P=0`$ gives every $`x_P\in[0,1/2]`$.
Together with BO3, the projected feasible polytope is exactly
$`[0,1/2]`$. The nonzero endpoint is extreme, and no actual
orientation in the fiber makes $`P`$ coherent. **BO5**

The old directed graph is strongly connected: it contains the cycle
$`0\to1\to a\to3\to4\to5\to0`$, and $`5\to2\to1`$
joins the remaining vertex to that cycle. In BO4 the new tight SCCs
are precisely

```math
C=\{1,a,3\},\qquad O=\{0,2,4,5\}.
\tag{BO6}
```

The first is connected by the two bidirected chord-path edges; the
second by the bidirected edges incident with $`5`$ and the macro.
All four crossing path arcs point from $`O`$ to $`C`$. The macro
has both ends in $`O`$. Consequently the actual FT column is

```math
w_P=2e_O-2e_C,
\tag{BO7}
```

which is exactly the repeated-component exception, not an ordinary
incidence column.

## 3. Arbitrarily many exceptions in one connected subcubic graph

Take $`r`$ disjoint copies, and add a bridge from vertex $`4`$
of copy $`i`$ to vertex $`0`$ of copy $`i+1`$, oriented this way
in BOTH references. Prescribe their actual old outgoing totals.
All degrees remain at most three. Alternating the two bipartition
names between consecutive copies makes the whole graph bipartite.
Both reference orientations still have minority degree at most one.
The $`r`$ candidate paths are vertex-disjoint. **BO8**

Every bridge direction is forced by the fixed outgoing totals: on
the prefix consisting of the first $`i`$ blocks, the prescribed
outgoing sum minus the number of internal edges is one, and its
only cut edge is that bridge. The same statement holds in the
fractional compression. In each complete block the demand decreases
by $`3x_i`$ and the total internal capacity also decreases by
$`3x_i`$. Thus every bridge still allocates its entire unit to the
old tail, independently of all $`x_i`$. **BO9**

It follows that the fractional feasible polytope is the product
$`[0,1/2]^r`$. The all-half point is extreme. The fractional
cardinality optimum is $`r/2`$, while the only integral feasible
selection is empty. Keep the potentials
$`0,1`$ from each block; on each new bridge both endpoint
potentials are zero. Its old direction has reduced cost zero and
the reverse has reduced cost one. Since it is forced, every actual
orientation in the fiber has the same minimum disagreement cost
$`4r`$. The exact tie graph is the union of the bipartite blocks;
there is no appeal to an arbitrary declared face. **BO10**

The old graph has $`r`$ strong components, linked by the forward
bridges. At the all-half allocation it has the $`2r`$ components
from BO6, with bridges only between successive $`O`$ components.
Thus the fractional count attains FC8 exactly:

```math
|\mathcal I|=r=m-m_0,
```

and every one of its $`r`$ disjoint fractional blocks has the
nonordinary column BO7. None can be bounded using maximum degree,
the minority inequality or a bipartite closest-state tie graph alone.

## Scope and review

This construction does not provide the original degree-five/four
graph, its seven-owner boundary, a missing original flow, or its full
private-response family. Its two references are not asserted to have
the original prescribed modular errors. Those hypotheses remain
available for a genuinely source-dependent exclusion of FT6.
The author and independent five-flow reviewer read and passed the
complete BO1--10 proof at
`2f69b47cdb0c1b276b8da96a540e947e3549595101225340613e5ee4119a6975`.
The five-flow reviewer reopened FC1--9 and all of FT1--6. Both checked
the nine edge costs, all seven allocation totals, the forced bridge
directions, the product polytope and the exact tight-component column.
The original critical-source absence is part of the reviewed scope.
The displayed allocation verifies the entire interval directly; no
numerical search or formal verification is used.
