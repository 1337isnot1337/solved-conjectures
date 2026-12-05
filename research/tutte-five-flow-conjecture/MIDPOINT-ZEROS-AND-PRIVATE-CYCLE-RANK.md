# How many cycle directions the forbidden middle trace requires

Consider the equal-sum, two-unit case of the
[physical two-state response](INTERNAL-RELEASE-AND-ORIGINAL-PAIR-ROWS.md).
The poles lie on the singleton shore and the connected opposite shore has
internal graph $`B`$. Retain every boundary incidence, including every
unchanged crossing, with the orientations and currents used in IR1–2.
Use the [physical private rows](TWO-CUT-ORIGINAL-SOURCE-COMPRESSION.md)
on the current induced graph. All currents below lie in $`\mathbb F_5`$.

Choose actual nowhere-zero realizations $`j_0,j_1`$ on the opposite shore
at its two allowed extremes. Their modular midpoint
$`m=(j_0+j_1)/2`$ satisfies the same vertex boundary as each endpoint
and takes the missing trace at the two variable ports. Indeed the
allocation-to-current map $`x\mapsto 2x-3`$ is affine, and ST7 identifies
the arithmetic midpoint of the allocations as the unique missing
admissible trace. In particular both midpoint port currents are nonzero.
All other boundary currents agree in both realizations.

Let $`Z`$ be the internal edges on which $`m`$ is zero. This set is
nonempty, since otherwise the middle trace would be realized. It
contains every capacity-three change edge, whose allocations at one end
are zero and three. It also contains edges with allocations one and two
in opposite states.

## Private rows give cycle-rank inequalities on every subset

For each nonempty $`K\subseteq Z`$, collapse each connected component
of the spanning subgraph $`B\setminus K`$ to a vertex. Call the resulting
connected multigraph $`H_K`$. Retain all edges of $`K`$, including loops.
For every $`f\in K`$, the graph $`H_K-f`$ has a nowhere-zero flow.

To prove this, take the original private row $`\phi_f`$ with its sole zero
at $`f`$. Its restriction to the singleton shore is nowhere zero, and
every unused crossing retains the original current by BC1–7. Its trace
is therefore the unique middle trace by IR2. On the opposite shore the
difference $`\phi_f-m`$ is an internal circulation, since all boundary
currents agree. Its restriction to $`K`$ has its only zero at $`f`$.
Summing conservation over each contracted component proves the assertion,
also when a retained edge becomes a loop.

Conversely every circulation on $`H_K`$ is the restriction of an
internal circulation on $`B`$. The required divergences on each component
of $`B\setminus K`$ sum to zero. Route those demands on a spanning tree
of that component. The kernel consists of the circulations on
$`B\setminus K`$. Writing $`b_1`$ for cycle-space dimension, this gives

```math
r(K)=\dim \{c|_K:\ c\text{ is a circulation on }B\}
=b_1(B)-b_1(B\setminus K)
=|K|-|V(H_K)|+1.
```

If $`|K|\ge2`$, there is no one-edge or two-edge cut in $`H_K`$.
For a one-edge cut choose $`f`$ elsewhere in $`K`$. For a two-edge cut
choose $`f`$ on the cut. In either case summing the private circulation
at that shore leaves exactly one nonzero term. For at least two
vertices, every singleton cut consequently has at least three edges.
Counting nonloop ends gives $`3|V(H_K)|\le2|K|`$. For one vertex,
$`r(K)=|K|`$. Thus in both cases

```math
r(K)\ge \left\lceil 1+|K|/3\right\rceil
\qquad (K\subseteq Z,\quad |K|\ge2).
```

In particular a path with $`k\ge2`$ capacity-three edges requires at
least $`\lceil1+k/3\rceil`$ independent circulation restrictions **on
those very edges**. Cycles with zero restriction to the path contribute
nothing to this count. The [arbitrarily long two-state tree examples](UNBOUNDED-TWO-STATE-CHANGE-CORES.md)
have zero cycle rank and therefore cannot themselves furnish the
original private rows.

## Four distinct obstructions to repairing the middle

Let $`c`$ be any internal circulation nonzero on every edge of $`Z`$.
Each nonzero scalar $`a\in\mathbb F_5`$ gives an assignment $`m+ac`$
at the absent middle trace, nonzero on $`Z`$. It must vanish on some
edge outside $`Z`$. Such an edge has $`c_e\ne0`$ and determines its
unique scalar $`a=-m_e/c_e`$. Hence

```math
\{-m_e/c_e:\ e\notin Z,\ c_e\ne0\}=\mathbb F_5^*.
```

Consequently each such circulation uses at least four edges outside
$`Z`$. If there is an internal edge $`g\notin Z`$, then
$`c=\phi_g-m`$ supplies one such circulation, and at scalar one its
unique obstructing edge is $`g`$. In particular the complement of $`Z`$
among internal edges is either empty or has at least four members.
If it is empty, an everywhere-nonzero internal circulation itself
would realize the missing trace.

These constraints apply before any contraction used for counting
circulations. The argument supplies a lower bound on the attachment
rank of a long change path. An upper bound on the available rank in a
minimum counterexample remains open.

The coordinating researcher and two independent reviewers checked the
whole written argument against the private-row and two-state source
hypotheses. A separate review checked the four obstruction scalars.
