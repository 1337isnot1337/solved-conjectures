# Clique branches and private colorings

This is the separator part of the [cut theorem](TRACEABILITY-CUT.md).
We include the earlier [branch reduction](https://github.com/1337isnot1337/solved-conjectures/blob/0539744d6fe7642ede2aa08a14ea0748c34bf455/research/erdos-hajnal-odd-cycle-chromatic-span/PATH-THREE-THREE-ISOLATES.md)
and [leaf argument](https://github.com/1337isnot1337/solved-conjectures/blob/0539744d6fe7642ede2aa08a14ea0748c34bf455/research/erdos-hajnal-odd-cycle-chromatic-span/OMISSION-LEAF-PALETTE.md)
in the form needed here.

## Branch decomposition

Suppose $G$ contains no induced $`P_3+3P_1`$. Let $I$ be an
inclusion-maximal independent set of size at least five. Call a
vertex outside $I$ a connector if it has at least two neighbors
in $I$. Each other outside vertex has a unique neighbor $i$ in
$I$ and belongs to the branch of $i$, as does $i$ itself.

Each branch is a clique. A nonadjacent pair in the branch
would form an induced path with $i$, with three isolates
available from the other members of $I$. An edge between two
branches would give such a path starting at a representative,
again leaving three isolates. The branches are therefore
mutually anticomplete.

Say a connector is exceptional at a branch if it has any
nonneighbor in it. It is exceptional at most twice. Indeed, if
there were three or more such branches, choose neighbors in two
different branches, using as many branches complete to the
connector as possible. Three other incomplete branches remain,
since there are at least five branches. Nonneighbors from them
together with the connector and its two chosen neighbors give
the forbidden induced graph. This argument only needs two
branches touched by the connector.

## Bad cuts

Now assume $G$ is vertex-critical, so every proper induced
subgraph can be colored with $K=\chi(G)-1$ colors. It is
connected and has no cut vertex, since the colorings could be
permuted to agree at that vertex. A separating pair leaves
exactly two components. Indeed, each component together with
the pair allows a nonempty subset of the two relations on the
pair's colors, equal and different. If all allow a common
relation, their colorings glue. Otherwise two sides already
force incompatible relations. Their induced union with the
pair is not $K$-colorable and hence is the entire graph.

Take an inclusion-minimal $S$ with $`c(G-S)\ge |S|+2`$,
if there is one. Then $`|S|\ge3`$, so at least five components
remain. Each is a clique since an induced three-vertex path in
one would have three isolates in the others. Adding back any
member of $S$ must reduce the component count by at least two,
by minimality. So it touches at least three components and,
by the argument above, is exceptional at most twice. Call these
components branches and members of $S$ connectors.

## Extension and omissions

Fix a partition of $S$ into at most $K$ independent classes,
leaving $p$ colors unused. A branch $C$ fits precisely when one
can match at least $|C|-p$ of its vertices to distinct classes,
each anticomplete to its matched vertex. Color the remaining
vertices with distinct unused colors. Every usable class is
contained in the set $E_C$ of connectors exceptional at $C$.
Different branches can extend independently.

Every such partition fails somewhere, and for each $C$ there
is a *private* partition failing only at $C$. Take the
restriction of a $K$-coloring after deleting a vertex of $C$.
In particular, no branch can be implied by another.

Form a multigraph on the branches. A connector exceptional
twice joins its two branches, one exceptional once gives a stub,
and one exceptional nowhere is left out. At least two components
are trees with no stubs, since only these have more vertices
than edges plus stubs and each has excess one.

At most one branch has no exception, since these branches
require only $p\ge|C|$. A branch with $`E_C=\{x\}`$ can use
one class exactly when $x$ is a singleton. Two such branches
for the same $x$ are impossible by nesting. This excludes a
two-vertex tree without stubs. Thus some tree has at least
three vertices and there are branches with a single exception,
called leaves here, even when their connector is a stub.

All leaves have the same size $d$. Fitting a larger one would
force $p\ge d-1$ for its size $d$ and hence fit every smaller
one. Put $b=d-1$. A branch without exceptions is impossible.
If its size is at most $b$, a leaf implies it. If larger, it
implies every leaf. In any private partition $p\ge b$. A
private failure for one leaf has $p=b$, its own connector
nonsingleton and all other leaf connectors singleton.

## Degree-two exclusion

For a branch $C$ sharing an exceptional connector $x$ with a
leaf, $|C|\ge d+1$. Otherwise whenever the leaf fits, either
$p\ge d$ or $p=b$ with singleton $x$, and in both cases $C$
fits too. The set $E_C$ cannot have size two. In a private
partition for that leaf, $x$ is nonsingleton and hence at most
one class is contained in the two-element set. This would
also make $C$ fail.

Consequently no tree without stubs is a path. Each has at
least three leaves, so there are at least six distinct leaf
connectors. The [forced forest](OMISSION-FOREST.md) extends
the singleton constraint beyond leaves.
