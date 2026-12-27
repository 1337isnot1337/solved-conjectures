# Near-transversals that lift through ternary blocks

This is a partial result for [the Ryser–Brualdi–Stein question](https://github.com/1337isnot1337/solved-conjectures/issues/2443), [ProofAtlas 444](https://www.proofatlas.ai/open-problems/#problem-ryser-brualdi-stein-partial-transversal-conjecture) on 27 December 2026. [Wanless, Conjecture 2](https://arxiv.org/pdf/0903.5142#page=4) asks for a near-transversal in every Latin square. [Montgomery, Theorem 1.2](https://arxiv.org/pdf/2310.19779#page=3) proves this for sufficiently large orders. We impose a structural hypothesis on the starting square. The general question remains open here.

## Statement

In a Latin square $L$ of order $m$, a line means a row, a column or a symbol class. A **2-plex** is a set of cells meeting every line twice. A **near-transversal** is a set of $`m-1`$ cells meeting each line at most once. Write $N(L)$ for the number of near-transversals contained in at least one 2-plex. Count each near-transversal once.

In a block extension of order $q$, replace every line label by a fiber of size $q$. Over each base cell $`(i,j,k)`$ put a Latin square of order $q$ on the corresponding three fibers. The blocks can be chosen independently. This gives a Latin square $L'$ of order $qm$.

**Ternary extension theorem.** For every extension of order three,

```math
N(L') \ge 6\cdot 3^m N(L).
```

In particular the construction iterates through any number of ternary layers. The 2-plexes in this statement can be disconnected. The proof also gives exact counts for a prescribed distribution of the selected cells among blocks.

**Binary starting step.** If $D$ is a connected 2-plex, every binary extension has at least $`2m\cdot 2^{m+1}`$ near-transversals contained in 2-plexes over $D$. The families for distinct connected 2-plexes are disjoint as sets of near-transversals. Thus any binary extension over a connected 2-plex can be followed by arbitrarily many ternary extensions.

The [earlier transfer theorem](https://github.com/1337isnot1337/solved-conjectures/blob/e25188387aac103f3e3849fb528ff7205e7b08a0/research/ryser-brualdi-stein/TRANSFER.md) lifts connected 2-plexes through affine blocks. Here we keep a near-transversal inside a 2-plex at each ternary step. This distinction matters when the last block size is odd.

## Red and blue cells

Fix one near-transversal $T$ counted by $N(L)$ and one 2-plex $D$ containing it. Join the two cells of $D$ on each line by an edge. The resulting simple cubic graph has three perfect matchings, one for each type of line. Color the cells in $T$ red and the other cells of $D$ blue. No edge has two red ends.

A component on $2r$ vertices has $r$ edges of each type. It has at most $r$ red vertices. Since there are $`m-1`$ red vertices altogether, exactly one component has $`r-1`$ red vertices for its own value of $r$. Call it $G$. There is exactly one blue-blue edge of each type in $G$. All other edges of the entire graph join red to blue.

Every ternary block has the form

```math
a x+b y+c z=t,\qquad a,b,c\in\mathbb F_3^\times
```

in the given fiber indices $`x,y,z\in\mathbb F_3`$. Indeed, normalizing the first row and column of a Latin square of order three forces the addition table, and every permutation of three elements is affine. Through any point of the block there is a unique local transversal. Starting at that point, add $`(h/a,h/b,h/c)`$ for $`h\in\mathbb F_3`$. These points satisfy the equation since $3h=0$. Conversely the three changes after weighting by $a,b,c$ between two cells on distinct lines are nonzero and sum to zero. In $`\mathbb F_3`$ they must all agree. There are therefore three local transversals.

In components other than $G$, take an entire local transversal in each red block and nothing in the blue blocks. The choices give $`3^{m-r}`$ distinct selections outside $G$. Inside $G$ take two points in each red block and one in each blue block, for a total of

```math
2(r-1)+(r+1)=3r-1.
```

We will enforce the line conditions on these points. Once this is done, the selection lies in a 2-plex of the extension. In every block over $D$ complete the selected points to one local transversal, choosing any local transversal in empty blocks. Each fiber index then occurs once at each end of the corresponding edge.

## The three exceptional edges

Write $a_{ve}$ for the coefficient at vertex $v$ of the variable on its incident edge $e$. At a red vertex, let $x_{ve}$ be the index omitted on this line by its two points. At a blue vertex, let it be the index used by its one point. In either case the three indices describe a cell of the block, and they determine the selection uniquely. The red selection consists of the other two points on the local transversal through that cell. The vertex equation is

```math
\sum_{e\ni v} a_{ve}x_{ve}=t_v.
```

On red-blue edges the two endpoint indices must agree. On the three blue-blue edges they must differ. Choose a first and second end for each edge. Write the two indices as $`x_e,x_e+\delta_e`$, with $`\delta_e=0`$ on red-blue edges and $`\delta_e\in\{1,-1\}`$ on blue-blue edges. These conditions are sufficient since an ordinary edge then uses all three indices once, while an exceptional edge uses two distinct indices.

For fixed differences the matrix $A$ on the $3r$ variables $x_e$ has the two nonzero entries $a_{ve}$ at the ends of each column. A left null vector $\lambda$ satisfies

```math
\lambda_v a_{ve}+\lambda_w a_{we}=0
\quad\text{for every edge }e=vw.
```

Since $G$ is connected, a value at one vertex determines the rest. The left kernel has dimension at most one, and every nonzero member has full support.

* At rank $2r$, all eight difference choices work. Each gives $3^r$ solutions.
* At rank $`2r-1`$, fix a nonzero left null vector $\lambda$. The single compatibility condition is

```math
\sum_{e\ \mathrm{blue\text{-}blue}}
 \lambda_{w(e)}a_{w(e)e}\delta_e=\sum_{v}\lambda_v t_v,
```

where $w(e)$ is the second end. Each coefficient on the left is nonzero. The sum of three independently chosen signs in $`\mathbb F_3`$ takes the value zero twice and each nonzero value three times. Every compatible choice gives $`3^{r+1}`$ solutions.

Thus the prescribed selection inside $G$ has exactly $`8\cdot3^r`$, $`6\cdot3^r`$ or $`9\cdot3^r`$ realizations according to the rank and the right-hand side. The differences and all indices can be recovered from the selected points. Multiplying by the outside choices gives at least $`6\cdot 3^m`$ near-transversals for this $T$. The base cells whose blocks have at least two selected points are exactly $T$. Consequently different parent near-transversals never contribute the same selection, even when their chosen 2-plexes overlap. This proves the inequality.

## A binary step before the ternary steps

We use the [binary deletion argument](https://github.com/1337isnot1337/solved-conjectures/blob/e25188387aac103f3e3849fb528ff7205e7b08a0/research/ryser-brualdi-stein/README.md#last-binary-extension). On a connected 2-plex of order $m$ omit one of the $2m$ blocks. Put one point in every other block. Assign opposite bits at the ends of each edge. Every surviving block gives one equation $`x+y+z=t`$ over $`\mathbb F_2`$. In one variable per edge the matrix is the vertex-edge incidence matrix with the omitted row removed. Its rank is $`2m-1`$, since any dependence before deletion has equal coefficients at adjacent vertices. This gives $`2^{m+1}`$ choices, all distinct because each edge has a surviving end.

To see that each choice lies in a 2-plex, in each surviving block take **both** cells with the chosen symbol bit. In the omitted block take both cells with the symbol bit opposite to that of its partner along the symbol edge. Each block now uses each row and column index once. The two blocks on a symbol edge use opposite indices twice each. This gives a 2-plex containing the selected near-transversal. Its projection before completion recovers the deleted cell from the unique deficient base row and column, hence also recovers $D$. This proves the binary starting step.

## Examples and scope

For addition modulo $`m\ge 2`$, the two diagonals $`(i,i)`$ and $`(i,i+1)`$ form a connected 2-plex. The row and column edges form a cycle. In odd order each diagonal uses every symbol once. In even order each even symbol occurs twice on the first diagonal and each odd symbol twice on the second. In odd order take the first diagonal minus one cell. For $`m=2s`$, take the first diagonal on $`0\le i\lt s`$ and the second on $`s\le i\lt 2s-1`$. Their column sets are disjoint and they use distinct even and odd symbols respectively.

This gives the initial hypothesis for ternary towers over cyclic squares of every order at least two, including even orders with no full transversal. More generally, the binary starting step only requires a connected 2-plex in the base. These constructions do not show that every Latin square has a near-transversal in a 2-plex.
