# Counting majority choices from lists using disjoint target blocks

Suppose each vertex of a finite loopless digraph has 73 distinct out-neighbors. Opposite arcs are allowed. Fix disjoint sets of 73 vertices. Each vertex must have at least **64 out-neighbors in one of these sets**. The set may depend on the vertex and need not contain it. There is no indegree bound.

Give each vertex any list of three distinct colors. There are at least $2.96083^n$ choices on the $n$ vertices in which every vertex shares its color with at most 36 out-neighbors. The table gives two weaker hypotheses as well.

| Required hits in one set | Cap per color | Lower bound on choices per set | Lower bound on choices on the graph |
| ---: | ---: | ---: | ---: |
| 62 | 25 | 4401888603430460844945732750280656 | $2.88982^n$ |
| 63 | 26 | 13976434856900991063417238401537168 | $2.93592^n$ |
| 64 | 27 | 25899447785720303810944965153924240 | $2.96083^n$ |

For the last row, use each color at most 27 times in each set. At any vertex at most 27 matches come from its target set and at most nine from outside. The other rows work the same way. The counting step is to show that different lists cannot reduce the number of choices respecting a cap.

## A common list minimizes the count under a cap

On $b$ labeled vertices let $c$ be a nonnegative integer. The minimum number of choices using each color at most $c$ times, over all assignments of lists of size three, is

```math
F(b,c)=\sum_{\substack{i+j+k=b\\0\le i,j,k\le c}}\frac{b!}{i!j!k!}.
```

Number the colors in the union of the lists. For $a\lt z$, replace $z$ by $a$ in every list containing $z$ but missing $a$. We show that this operation cannot increase the count.

Fix the set of vertices that choose a color in $`\{a,z\}`$ and fix the choices at all other vertices. These specifications are available on both sides of the replacement. Discard those violating a cap on another color. Of the vertices in the set, let $p$ have only $a$ available from the pair, $q$ only $z$, and $t$ both, before the replacement. The count for this specification is

```math
\sum_{j=t+q-c}^{c-p}\binom{t}{j},
```

where $j$ counts the choices of $a$ among the $t$ flexible vertices. Use zero outside $[0,t]$ and zero for an empty sum. The replacement changes $(p,q)$ to $(p+q,0)$.

The interval has unchanged length. The distance of its midpoint from $t/2$ goes from $`|p-q|/2`$ to $(p+q)/2$. By symmetry we can reflect either interval to the left of center, meaning its midpoint is at most $t/2$. Each further unit shift to the left loses the right endpoint and gains a coefficient at least as far from the center. Binomial coefficients decrease weakly with that distance. This proves the comparison.

Every nontrivial replacement decreases the sum of the color indices in the lists. At termination all lists equal $`\{1,2,3\}`$, giving the displayed multinomial count. This proves sharpness for choices satisfying the cap. Other majority colorings may also exist.

## Unequal degrees and several target blocks

Partition the vertices into blocks $B$ with integer caps $c_B\ge\lceil |B|/3\rceil$. Unrestricted vertices can be singleton blocks with cap one. Write $H_v$ for $v$ together with its out-neighbors. If every vertex satisfies

```math
\sum_B \min\bigl(c_B,|H_v\cap B|\bigr)
\le 1+\left\lfloor d^+(v)/2\right\rfloor,
```

then there are at least $`\prod_B F(|B|,c_B)`$ majority choices. Indeed, choose independently in each block subject to its cap. The sum bounds the occurrences of the color of $v$ in $H_v$, including $v$ itself. This also saves one required hit in the table when the target set contains the vertex.

For the table take the sets as blocks and use singletons elsewhere. For each listed base $x/10^5$ the [checker](check_target_blocks.py) verifies

```math
x^{73}\le 10^{365} F(73,c) \lt (x+1)^{73}.
```

Each singleton gives three choices, so the bounds hold even when the sets do not cover all vertices.

## Comparison and an unbounded family

This is a sufficient condition for [Conjecture 2 of Kreutzer, Oum, Seymour, van der Zypen and Wood](https://arxiv.org/pdf/1608.03040v1) in the [list setting of Anholcer, Bosek and Grytczuk](https://arxiv.org/abs/1608.06912). [Issue #1762](https://github.com/1337isnot1337/solved-conjectures/issues/1762) remains open. The [tournament theorem in #2490](TOURNAMENT.md) uses a common palette. In regular degree 73 the [grouping argument in #2705](OVERLAP.md#a-different-sufficient-condition-for-large-intersections) already gives $1.8^n$ choices for a common palette with only 50 hits in a disjoint 73-set. Here the hit requirement is higher, but we count choices from arbitrary lists and allow unbounded indegree.

The [repair theorem in #2705](CAPACITY-REPAIR.md#blocks-of-arbitrary-total-order) works on up to 4,874 prescribed vertices. Its arbitrary-order table controls how many out-neighbors leave the block **containing** a vertex. To separate that table from the target condition, arrange $L\ge85$ blocks of size 73 cyclically and add nine extra vertices. Label each block by residues modulo 73. Each block vertex with label $i$ sends arcs to labels $i,i+1,\ldots,i+63$ in the next block and to all nine extra vertices. Each extra vertex sends arcs to the entire first block.

Every vertex meets the 64-hit test. Each extra vertex has indegree $73L$. In any partition passing the repair table, each vertex needs at least 67 successors in its own part, since at most six may leave. A part containing a block vertex must therefore contain at least 58 vertices of the next block. Iterating around the cycle puts at least $58L>4874$ vertices in this part, exceeding every row of the table.

## Checks

Run `python3 research/majority-three-coloring/check_target_blocks.py` at the repository root. It checks the integers by two counts, tests the list comparison on small instances and constructs the example at $L=85$. The argument above is a written proof. The checks do not constitute a Lean formalization or establish priority.
