# Magnitude-block charges and feedback control cutwidth

This conditional structural bound applies to any connected loopless cubic graph
with a nowhere-zero five-flow, including the
[actual cross-smoothed rigid core](PLATEAU-COMPONENTS.md#cross-smoothing-gives-a-smaller-rigid-exact-five-graph).
For a chosen flow, let $`k`$ count its positive odd magnitude blocks
and let $`h`$ be the size of a directed feedback-edge set in the
quotient defined below. Then

```math
 \mathop{\rm cw}(K)\le 10k+3h+2.
```

For the actual smoothing of a smallest counterexample $`G`$,
restoring the deleted vertices gives $`\mathop{\rm cw}(G)\le10k+3h+6`$.
The saved two-group support reduction then gives an explicit order
bound. Thus bounding these two flow-dependent parameters would give
an effective finite-core theorem for the original target. No uniform
bound on them is proved here.

## 1. The directed quotient has only five-unit charges

Let $`K`$ be a connected loopless cubic multigraph with a
nowhere-zero $`\mathbb F_5`$-flow $`f`$. Fix
$`a\in\mathbb F_5^\times`$. At every vertex one of the
magnitude classes $`\{a,-a\}`$ and $`\{2a,-2a\}`$ has
degree one and the other has degree two. The $`2a`$-class
therefore spans all vertices, and its components are paths with at
least two vertices or cycles. Parallel-edge cycles are allowed.

Contract every $`2a`$-component, retaining every $`a`$-edge
and orienting it so that its value is $`+a`$. Call the resulting
directed multigraph $`Q`$. Retain loops and parallel arcs; a loop
contributes one to both indegree and outdegree. These are the
bidirected blocks of the residual digraph for increment $`a`$.

Along a $`2a`$-path the outward $`2a`$-phases alternate.
If the first endpoint phase is $`+2a`$, its two $`a`$-ports
both have value $`-a`$. Each interior vertex has one $`a`$-port
with the same sign as its outward $`2a`$-phase. The last endpoint
obeys the same two-port rule. Thus a path on $`v`$ vertices has
$`v+2`$ port incidences and integer outward sign sum

```math
 \begin{cases}
 0,&v\text{ even},
 \\ -5,&v\text{ odd}.
 \end{cases}
```

Reversing the first phase reverses the nonzero sum. On a cycle the
phases alternate, so its length is even and its $`v`$ port
incidences have sum zero. An $`a`$-edge internal to one block
contributes opposite incidences, which cancel and become a quotient
loop.

Consequently every vertex of $`Q`$ has integer divergence
$`0,+5`$ or $`-5`$. If $`k`$ vertices have divergence $`+5`$,
exactly $`k`$ have divergence $`-5`$. There are precisely
$`2k`$ odd path blocks, each with at least three vertices. The
three-vertex path is the smallest charged block and has five ports.

The arc multiset of $`Q`$ decomposes into directed cycles and paths
from positive to negative charge vertices. Adjoin balancing arcs
from negative to positive vertices, decompose the resulting Eulerian
digraph, and remove those added arcs. This fixed-flow decomposition
does not authorize deletion of any original edge of $`K`$.

## 2. A feedback set gives an explicit width bound

Choose any directed feedback-edge set $`F`$ of size $`h`$:
$`D=Q-F`$ is acyclic, so $`F`$ contains every loop. Put

```math
 B=\sum_v\max\{0,\mathop{\rm outdeg}_D(v)-\mathop{\rm indeg}_D(v)\}.
```

Deleting an arc transfers one unit of divergence from its tail to
its head and increases this positive-divergence sum by at most one.
Deleting a loop has no effect. Hence $`B\le5k+h`$.

Choose a topological order of $`D`$. No arc enters any prefix
$`U`$, and therefore

```math
 |\delta_D(U)|=\sum_{v\in U}\mathop{\rm div}_D(v)\le B.
```

The same order has undirected edge cutwidth at most $`B+h`$ in
$`Q`$. All incoming arcs at a vertex cross the preceding prefix;
all outgoing arcs cross the following prefix. Its indegree and
outdegree in $`D`$ are individually at most $`B`$, and its
degree in $`Q`$, counting loop incidences twice, is at most
$`2B+2h`$. Thus bounded $`k+h`$ also bounds the size of each
path or cycle block.

Expand the blocks contiguously in that order, using path order or
a cyclic order with one break. At a cut inside the current block,
at most two $`2a`$-edges cross. The nonincident $`D`$-arcs
and incoming arcs to its still-unprocessed vertices are a subset of
the pre-block frontier, numbering at most $`B`$. Outgoing arcs
add at most $`B`$. All edges of $`F`$ together, including
quotient loops, add at most $`h`$. This proves

```math
 \boxed{\mathop{\rm cw}(K)\le2B+h+2\le10k+3h+2.}
```

For $`k=1,h=0`$ the bound is twelve. A source in this acyclic
quotient must be its unique positive-charge vertex, with degree
five, so its block is a three-vertex path. The sink is the analogous
negative block. Internal balanced blocks have degree at most ten.
Nothing here asserts that a rigid core admits this special quotient.

## 3. Direct restoration bounds the original counterexample

Now let $`G`$ be a smallest bridgeless cubic counterexample to
Tutte's five-flow conjecture, and let $`K`$ be its actual cross
smoothing. Write the restored edges as

```math
 ua,ub,uv,vc,vd,
 \qquad p=ac,\quad q=bd
```

for the two artificial edges in $`K`$. The four attachment vertices
are distinct in this construction.

Put $`u,v`$ first, then use the vertex order of $`K`$ from Section 2.
The cuts after just $`u`$ and after $`u,v`$ have sizes three and four.
For a prefix $`S`$ of the old vertices, let $`t`$ count the four
attachment vertices already in $`S`$, and let $`r`$ count the
artificial edges crossing $`S`$. The exact comparison is

```math
 |\delta_G(S\cup\{u,v\})|
   =|\delta_K(S)|-r+(4-t)
   \le |\delta_K(S)|+4.
```

The restored edge $`uv`$ is internal, and precisely $`4-t`$ of its
four spokes cross. Hence

```math
 \boxed{\mathop{\rm cw}(G)\le10k+3h+6.}
```

Apply the already proved
[two-group bounded-cutwidth theorem](TENSOR-SECTIONS.md#two-flow-groups-give-finite-cores-at-bounded-cutwidth)
directly to $`G`$. It tracks the complete prefix supports over
$`\mathbb F_5`$ and $`\mathbb Z_6`$: equal states preserve the missing
five-flow and a six-flow witness to bridgelessness. Its state bound is

```math
 M(w)=\sum_{j=0}^{w}2^{\,4^j+5^j}.
```

A repeated state would yield a strictly smaller bridgeless cubic
counterexample, possibly after taking a component. Therefore the
original minimum satisfies

```math
 \boxed{|V(G)|\le M(10k+3h+6)-1.}
```

In particular, if every hypothetical minimum counterexample had an
actual cross smoothing with some flow and feedback set satisfying
$`k+h\le b`$, its order would be at most $`M(10b+6)-1`$. This is an
explicit conditional finite-core bound for the original counterexample,
not merely finiteness of boundary tensors or of a broader rigid-pair
class. The pumping acts on $`G`$ itself, so it does not require a new
restoration-compatible replacement of $`K`$ or preservation of its
inherited girth and cyclic connectivity during intermediate replacements.

The missing step is a universal bound on $`k+h`$ for a suitable flow
of an actual smoothing. Directed cycle deletion in $`Q`$ is only a
width argument; it is not a deletion of edges from a graph carrying
all the original flows. Optimizing over witnessing flows can improve
this bound without changing the graph, but a cancellation confined
to one flow cell does not preserve the complete marked response.

## 4. A global minimum constrains quotient cycles

Choose a nowhere-zero $`\mathbb F_5`$-flow minimizing
$`c(f)`$, the number of edges in $`\{2,-2\}`$, over the full
set of witnessing flows of $`K`$. This changes only the witness,
so every universal marked relation of the actual core is retained.
On an all-magnitude-two cycle the traversal values alternate
$`2,-2`$. Adding one around it changes half its edges to
magnitude one and leaves all values nonzero, decreasing $`c`$.
Thus every magnitude-two component of a minimum is a path.

Multiplication of the whole flow by two interchanges the magnitude
classes, giving $`c(f)\le3|V(K)|/4`$. If there are $`b`$
path blocks, then $`c(f)=|V(K)|-b`$, so $`b\ge|V(K)|/4`$.
Their average order is at most four; no maximum order follows.

Give each path consecutive positions $`t=0,\ldots,v_B-1`$.
Write $`s_B(t)\in\{1,-1\}`$ for its outward magnitude-two phase:
every such incidence has value $`2s_B(t)`$. These phases
alternate. At an interior vertex the unit port has outward value
$`s_B(t)`$; at an endpoint the two unit ports both have outward
value $`-s_B(t)`$.

A simple directed cycle in $`Q`$ enters each visited block at
$`i`$ and leaves at $`j`$. Its entry phase is $`-1`$ at
an interior vertex and $`+1`$ at an endpoint; its exit phase
is $`+1`$ in the interior and $`-1`$ at an endpoint.
The vertices $`i,j`$ are distinct: an interior vertex has only
one unit incidence, while an endpoint's two unit arcs point the same
way. The unique path between them has positive length
$`d_B=|i-j|`$. Distinct visited blocks are disjoint, so replacing
the quotient transits by these paths gives a simple graph cycle.
This includes quotient loops and directed two-cycles.

Adding one around this lifted cycle is a legal modular augmentation.
A unit arc changes from magnitude one to magnitude two and costs one.
A free traversal with old value $`+2`$ costs zero; one with
old value $`-2`$ costs minus one. Alternation gives the exact
cost on a path segment,

```math
 -\frac{d_B}{2}+\frac{s_B(i)-s_B(j)}4.
```

Let $`r`$ be the number of quotient arcs, $`D`$ the sum
of segment lengths, $`E`$ the number of endpoint incidences
among its $`2r`$ entries and exits, and $`\ell=r+D`$
the lifted cycle length. Summing the phase differences gives
$`2E-2r`$, and hence

```math
 \Delta c=\frac{r-D+E}{2}
          =\frac{2r-\ell+E}{2}\ge0,
 \qquad \boxed{\ell\le2r+E\le4r.}
```

In particular, girth at least ten excludes quotient loops and directed
two-cycles for this globally chosen witness. More generally a
directed quotient cycle has at least
$`\lceil \mathop{\rm girth}(K)/4\rceil`$ arcs. This bounds
cycle lengths from below, not the size of a feedback set.

There is also an exact global potential formulation. Independently
choose $`\epsilon_B\in\{1,-1\}`$ for every path and set

```math
 \phi_B^\epsilon(t)=\frac{\epsilon_Bt}{2}-\frac{s_B(t)}4,
 \qquad
 w_\epsilon(e)=1+\phi_B^\epsilon(j)-\phi_C^\epsilon(i)
```

for a quotient arc from position $`j`$ of $`B`$ to position
$`i`$ of $`C`$. Each block occurs once on a simple quotient
cycle $`Z`$, so independent minimization gives

```math
 \Delta c(Z)=\min_\epsilon\sum_{e\in Z}w_\epsilon(e).
```

Thus every fixed $`\epsilon`$ has no negative directed cycle.
Adding a source with zero-weight arcs and taking shortest-path
distances gives a potential $`\pi_\epsilon`$ satisfying

```math
 w_\epsilon(B\to C)+\pi_\epsilon(B)-\pi_\epsilon(C)\ge0.
```

Conversely these potential inequalities for every $`\epsilon`$
imply all the cycle-cost inequalities. The quantifier is
$`\forall\epsilon\ \exists\pi_\epsilon`$; no common potential
is asserted. Whole-path costs avoid treating a trivial opposite
traversal of one free edge as a genuine negative cycle.

If all entries and exits were interior, then $`E=0`$
and every segment would have odd positive length. The cost inequality
would force $`D=r`$: every transit would be one edge and
the increment-one augmentation would have cost zero. Section 5 uses
a different increment to exclude such a cycle altogether. Neither
argument supplies a bound on $`k+h`$.

## 5. A second increment gives one global integer height

Retain the same global minimum. Orient every unit edge with value
$`1`$ and every magnitude-two edge with value $`-2=3`$,
and call the resulting full orientation $`O`$.

For the residual increment $`3`$, a magnitude-two edge is
traversable only in its $`O`$ direction: $`3+3=1`$ is
legal, while $`2+3=0`$ is not. A unit edge is traversable
in both directions. Give these residual arcs integer costs

```math
 w(e)=
 \begin{cases}
 -1,&e\text{ has magnitude two, in its }O\text{ direction},
 \\ 0,&e\text{ is a unit edge, in its }O\text{ direction},
 \\ 1,&e\text{ is a unit edge, opposite }O.
 \end{cases}
```

On any simple directed cycle with distinct physical edges, adding
three is a legal nowhere-zero circulation, with exact cost

```math
 \Delta c
 =\#\{\text{unit traversals opposite }O\}
  -\#\{\text{magnitude-two traversals}\}\ge0.
```

The only simple directed cycles that repeat a physical edge are
the trivial forward/reverse pairs on unit edges. They project to
zero circulation, so their assigned cost is not a change in
$`c`$; nevertheless that cost is $`+1`$. Thus every
directed simple cycle has nonnegative assigned cost, and so does
every directed closed walk.

Add a source with zero-cost arcs to every vertex and let
$`\pi`$ be the integer shortest-path distance. The inequalities
$`w(u\to v)+\pi(u)-\pi(v)\ge0`$, with $`\tau=-\pi`$,
give a single integer height on the original graph:

```math
 \boxed{
 \begin{aligned}
 \tau(v)-\tau(u)&\ge1
   &&\text{on magnitude-two edges }u\to v\text{ of }O,
 \\ \tau(v)-\tau(u)&\in\{0,1\}
   &&\text{on unit edges }u\to v\text{ of }O.
 \end{aligned}}
```

The upper bound on a unit edge uses its reverse residual arc.
Conversely these height inequalities certify all the assigned
cycle inequalities. They do not certify global optimality among
all modular flows.

Orientation $`O`$ is acyclic. Every directed cycle would
have to contain a magnitude-two edge: at an interior path vertex
there is only one unit incidence, and at an endpoint both unit
incidences point the same way. The height would then strictly
increase around that cycle, a contradiction. Equivalently,
increment three sends $`1\mapsto-1`$ and $`3\mapsto1`$,
strictly lowering $`c`$ on any such cycle.

Every simple directed quotient cycle must therefore turn at a
path endpoint. Otherwise Section 4 forces every transit to be a
single interior free edge with traversal value $`-2=3`$.
Together with the unit arcs these form a directed $`O`$-cycle.

The same first-increment inequality also has a compact transit
form. Let $`T_2`$ count whole two-vertex path transits. For
every other transit put

```math
 \delta_B=\frac{d_B-1-E_B}{2}\ge0,
 \qquad \sum_B\delta_B\le T_2.
```

Here $`E_B`$ is its endpoint-incidence count. For
$`E_B=0,1,2`$, the segment length is respectively odd,
even, odd; the sole negative value of this expression is
$`E_B=2,d_B=1`$, exactly a whole two-vertex path. Each
such transit supplies one unit of positive cycle cost, proving
the inequality.

The terminals of $`O`$ are path endpoints. Each even block
gives one source and one sink; the $`k`$ positive and
$`k`$ negative odd blocks give two sources or two sinks
each. Hence $`O`$ has $`b`$ sources and $`b`$ sinks,
where $`b`$ is the total number of path blocks, rather than
$`k`$. Its interior vertices are splits or merges. Giving
unit edges weight one and magnitude-two edges weight three,
every source or split has weighted divergence $`+5`$ and
every sink or merge has divergence $`-5`$.

Consequently this acyclic orientation and height do not give
acyclicity of $`Q`$, bounded frontiers, or a bound on
$`k+h`$. Height-zero edges form degree-at-most-two unit
components, but their global coupling and the inherited marked
rigidity still need to be used. No graph or flow-support replacement
is made.

## 6. Opposite small charge blocks have a directed cut of size at most four

Assume $`|V(K)|>6`$, as in the actual girth-ten core, and keep
the global minimum and orientation $`O`$. Let $`S`$ be
a positive three-vertex odd path block and $`T`$ a negative
one. All five unit ports of $`S`$ point out in $`O`$,
and all five unit ports of $`T`$ point in. Contract these
two blocks to $`s,t`$ and delete their four internal edges.

There are at most four edge-disjoint directed $`s`$-to-$`t`$
paths. Consequently a directed edge cut of size at most four
separates them. This is a directed cut; its incoming edges are
not bounded.

Suppose instead that five such routes exist. They exhaust the five
outgoing arcs of $`s`$ and the five incoming arcs of $`t`$.
No other source or sink of $`O`$ can occur internally.
Every remaining vertex has indegree one or outdegree one, so
edge-disjoint routes cannot share an interior vertex. Each split
has an incoming unit edge and two outgoing free edges; each merge
has two incoming free edges and an outgoing unit edge. Thus the
routes alternate unit edges of traversal value $`1`$ and free
edges of value $`3`$, beginning and ending with unit edges.
Intermediate routes need not use different original path blocks.

Add three along all five routes, negate the internal edges of
$`S,T`$, and keep every other edge unchanged. The values change
as follows:

```math
 \begin{aligned}
 1&\longmapsto4=-1
   &&\text{on route unit edges},
 \\ 3&\longmapsto1
   &&\text{on route free edges},
 \\ f(e)&\longmapsto-f(e)
   &&\text{on internal edges of }S,T.
 \end{aligned}
```

All remain nonzero. At an interior route vertex the entering and
leaving current increments agree. At every vertex of $`S,T`$
all three incidences have been negated, because all five ports of
each block belong to the routes. Hence conservation holds everywhere.

If $`m`$ free route edges lie outside $`S,T`$, this new
flow satisfies $`c(f')=c(f)-m`$. Moreover $`m>0`$:
otherwise all five routes would be direct unit edges between the
two blocks. Their six vertices would then form an entire connected
component of the cubic graph, contrary to connectedness and
$`|V(K)|>6`$. This contradicts the global minimum.

The cut formulation follows from the unit-capacity augmenting-path
algorithm: a maximum value at most four supplies its residual
reachable-set cut of the same size. The argument proves neither
existence of opposite three-vertex blocks nor existence of a forbidden
five-route packet in a large core. Inherited cyclic edge-connectivity
does not turn a small directed cut into a small undirected cut.
No graph is replaced, and the universal marked rigidity has not
yet been used to force this routing configuration.

## Review and verification

The coordinating and three-flow reviewers passed the actual written
charge and sharpened width proof on 2026-11-30. Both then passed the final integrated file and README, including the
direct restoration formula and its application to the saved two-group
pumping theorem for the original minimum counterexample. This is a symbolic structural
bound; no graph census, numerical test, Lean verification, universal
parameter bound or full five-flow result is claimed.

The coordinating and three-flow reviewers independently passed the actual Section 4 scratch proof and then the final integrated Section 4 and README on 2026-11-30. Scoped Markdown, whitespace and control-character checks passed. The proof is symbolic and uses no numerical diagnostic.

The coordinating and three-flow reviewers independently passed the actual Section 5 scratch proof and then the final integrated Section 5, revised Section 4 ending and README on 2026-11-30. Scoped Markdown, whitespace and control-character checks passed. No numerical computation enters the proof.

The coordinating and three-flow reviewers independently passed the actual Section 6 scratch proof and then the final integrated Section 6 and README on 2026-11-30. Scoped Markdown, whitespace and control-character checks passed. This is a symbolic routing argument without a numerical test or an undirected-cut conclusion.
