# Colour multiplicities across ordered cuts

**Partial result for Erdős 761.** Fix a graph $G$, an integer $q\ge1$, and an ordering of the vertices. Preorient any subgraph $J$ of $G$. There is an orientation extending these prescriptions such that every $q$-dicolouring $c$ satisfies the following inequality on **every nonempty prefix** $H$ of the ordering. Write $h=|H|$ and let $d_i(v,H)$ count neighbours of $v$ in $H$ of colour $i$ joined to $v$ by an edge outside $J$. Then

```math
\sum_{v\notin H}\left\lfloor\frac{\min_{1\le i\le q}d_i(v,H)}{2}\right\rfloor < C_q h,\qquad C_q=2^{4q+4}.
```

If every orientation of $G$ is $q$-dicolourable, one global dicolouring of the constructed orientation therefore satisfies all the inequalities and respects the preoriented subgraph. In particular, for a single chosen $H$ one may prescribe every direction inside $H$, and fewer than $C_q h$ outside vertices can have at least two neighbours of every colour in $H$. The bound is independent of the number of outside vertices. It controls the least frequent hue at each vertex, which may differ from that vertex's assigned colour.

## A probability estimate for a single cut

Fix an arbitrary set $H$ with $h\ge1$ and direct the edges outside $J$ independently and uniformly. For any positive integer $m$, the probability that some $q$-dicolouring has left-hand side at least $m$ is at most

```math
q^h\left(1+\frac{2qm}{h}\right)^h(1-4^{-q})^m.
```

Only the random edges crossing this cut are needed. Internal directions on each side can be arbitrary, including choices made after seeing the crossing edges.

Fix the colours on $H$. For each $v$ outside $H$, let $t_v=\lfloor\min_i d_i(v,H)/2\rfloor$. In each hue choose $t_v$ disjoint pairs of eligible neighbours of $v$. Group the first pair in every hue into one batch, then the second pair in every hue, and so on. When the sum of the $t_v$ is at least $m$, select exactly $m$ batches. All choices can be fixed before exposing the random edges. The incidence edges used by different batches are distinct, including when the same pair of vertices in $H$ is used for two different outside vertices.

Every dicolouring admits a topological ordering within each full colour class. For a selected pair, remember only which endpoint comes first. The simple graph on $H$ of all selected pairs has at most $qm$ edges. Repeated pairs have the same comparison. Every compatible pattern directs this comparison graph acyclically, as witnessed by concatenating the orders of the colour classes. An acyclic orientation is determined by its indegrees. Indeed, the edges on which two orientations of the same indegrees differ would form a balanced digraph in either orientation, containing a directed cycle if nonempty. The number of patterns is consequently at most the product of one plus the comparison degrees. The arithmetic-geometric mean bounds this by $(1+2qm/h)^h$.

For a fixed pattern, a batch at $v$ blocks every assignment to $v$ when in each pair the later vertex points to $v$ and $v$ points to the earlier one. With either endpoint order the probability is $4^{-q}$. Assigning any hue to $v$ would then contradict the specified topological order in that hue. Distinct batches block independently. A union bound over the comparison patterns and at most $q^h$ trace colourings proves the estimate.

## All prefixes with one orientation

Set $m=C_qh$. The single-cut probability is at most $e^{-2h}$. Indeed, using $1-x\le e^{-x}$, the logarithm divided by $h$ is at most $\ln q+\ln(1+2qC_q)-4^{-q}C_q$. Here $4^{-q}C_q=2^{2q+4}$ and $\ln q+\ln(1+2qC_q)\le 2\ln q+(4q+6)\ln2<2^{2q+4}-2$ for $q\ge1$. There is at most one prefix of each positive size. Summing $e^{-2h}$ gives less than one, regardless of the dependence between overlapping cuts. This proves the simultaneous assertion.

## A sufficient condition on the original graph

For $q=2$, take a vertex set $H$ and a fixed packing of vertex-disjoint cycles inside it. For each outside vertex $v$, let $a_v$ count the packed cycles whose entire vertex sets are adjacent to $v$. If

```math
\sum_{v\notin H}\lfloor a_v/2\rfloor\ \ge\ C_2|H|,
```

then $G$ has an orientation requiring at least three colours. Preorient every packed cycle cyclically. Each cycle uses both hues in every two-dicolouring, giving $d_i(v,H)\ge a_v$ for both $i$. Choose $H$ as a prefix and apply the theorem. The same argument works with disjoint terminal sets inside a preoriented subgraph on $H$ whenever each terminal set must use both hues in every two-dicolouring. Such sets need only be adjacent to the tested vertex, and their diversity may be forced by edges elsewhere in $H$.

A graph of large ordinary chromatic number need not have triangles, and in a triangle-free graph no external neighbourhood contains a cycle. The cycle criterion alone therefore cannot give a bound for all graphs in the conjecture. The simultaneous prefix assertion permits arbitrary preoriented internal constraints, though no argument here converts its least-hue bound into a uniform ordinary chromatic bound.
