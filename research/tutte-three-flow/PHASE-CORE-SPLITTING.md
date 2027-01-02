# A compatible split gives an exact three-corner response

This supporting argument continues the conditional
[least phase-core reduction](MARKED-CORE.md#a-least-phase--phase-core-has-no-nontrivial-five-cut),
including its majority-extractor closure. It gives an exact three-corner
response on a smaller one-cubic graph. It does not exclude that response,
bound core order or prove three-flow nonvanishing.

Let $`P`$ be the least phase--phase core from that package. Thus $`P`$ is
simple and flowable, has nonadjacent cubics $`r,t`$ and quintics elsewhere,
every cut of size at most five is a vertex star, and all nowhere-zero
$`\mathbb F_3`$ flows satisfy $`b_r=\tau b_t`$ for one fixed $`\tau`$ in $`\mathbb F_3^*`$. Its measure is
at most $`C\le\mu(R)-21\le\mu(H)-34`$, with the same distinct $`H,R,P`$ minima.

## 1. The two cubics cannot have identical neighbourhoods

Suppose $`N(r)=N(t)=\{a,b,c\}`$. Delete both cubics, obtaining $`F`$ with three
cubics $`a,b,c`$ and quintics elsewhere. For a nontrivial $`F`$-cut, complement
so that its shore $`U`$ contains $`k\le1`$ of $`a,b,c`$. Then

```math
|\delta_F(U)|=|\delta_P(U)|-2k.
```

$`U`$ is ordinary in $`P`$, so its old cut is at least five. A new three-cut
can only be an old ordinary singleton five-cut at the selected one
of $`a,b,c`$. Consequently $`F`$ is three-edge-connected with only those
three cubic-star cuts. Its measure is $`\mu(P)-8\lt\mu(H)`$, so marked
minimality supplies a flow. Restore $`r,t`$ with any opposite nonzero
phases: their contributions at each of $`a,b,c`$ cancel. This gives
a $`P`$-flow with $`b_r=-b_t`$.

Now delete only $`t`$, obtaining $`J`$ with $`r`$ cubic, $`a,b,c`$ quartic and all
other vertices quintic. Represent a cut by $`U`$ omitting $`r`$ and put
$`k=|U\cap\{a,b,c\}|`$. Then $`|\delta_J(U)|=|\delta_P(U)|-k`$. The old $`U`$
is ordinary in $`P`$. A cut of size at most two could only come from
an old five-cut with $`k=3`$, but an old five-cut is a singleton and has
$`k\le1`$. A new three-cut requires old cut six and $`k=3`$ (the alternative
old five, $`k=2`$ is likewise impossible). Such $`U`$ contains all neighbours
of both cubics. Put $`W=V(P)\setminus(U\cup\{r,t\})`$. Its cut has size

```math
|\delta_P(W)|=|\delta_P(U)|-6=0.
```

Connectedness forces $`W`$ empty, so the new three-cut is precisely the
$`r`$-star in $`J`$. Hence $`J`$ is three-edge-connected with only that star,
and is admissible with $`r`$ and any other vertex marked. Its measure
is $`\mu(P)-4\lt\mu(H)`$, so it has a flow. If its $`r`$-phase is $`b`$, each of
$`a,b,c`$ has contribution $`-b`$ toward $`r`$. Replace this contribution by
two contributions $`b+b=-b`$, restoring $`P`$ with $`b_r=b_t=-b`$. This contradicts
the universal phase ratio, which the earlier flow forced to be -1.

The neighbourhoods are therefore different. Since they both have
size three, choose $`v`$ in $`N(t)\setminus N(r)`$.

## 2. Contracted cut constraints and the admissibility graph

Contract $`tv`$ into a degree-six vertex $`s`$, obtaining $`K`$. Its remaining
vertices $`V_0`$ contain the sole cubic $`r`$ and otherwise quintics. None of
the six $`s`$-ports ends at $`r`$. The two original $`t`$-ports are labelled $`i,j`$;
the other four come from $`v`$. All port endpoints are ordinary, but
two port occurrences may share an endpoint when $`t,v`$ have a common
neighbour. Such coincidences are retained throughout the argument.

For $`U\subseteq V_0`$ let $`h(U)`$ count its $`s`$-port occurrences and let $`d(U)`$
be its $`K`$-cut size. This equals its $`P`$-cut size. If $`1\le h(U)\le5`$, both
$`U`$ and $`V_0\setminus U`$ contain an ordinary port endpoint, so

```math
\begin{aligned}
d(U)&\ge5,
\\ d(V_0\setminus U)&=d(U)+6-2h(U)\ge5,
\\ d(U)&\ge\max\{5,2h(U)-1\}.
\end{aligned}
```

The exceptional survivor cut isolating $`r`$ has $`h=0`$ and size three; its
complement has $`h=6`$ and size nine. Both descriptions give the unchanged
$`r`$-star cut of size three after complete pairing. Other
$`h\in\{0,6\}`$ cuts obey the same required
five-connectivity after the root is removed.

Call a root shore dangerous when $`h\in\{2,3\}`$ and
$`d\in\{5,6\}`$.
A pair of root occurrences is individually admissible for preserving
local connectivity five between ordinary survivors and three to $`r`$
exactly when no dangerous shore contains both occurrences. Indeed,
splitting that pair decreases just such shore cuts by two. Higher
port counts cannot produce another individual obstruction, by the
displayed complementary bound; the $`r`$ exception has no root port.

Moreover, a complete pairing preserves all those local connectivities
if and only if each of its pairs is individually admissible. For a
shore with $`h`$ ports and $`\ell`$ paired pairs wholly inside, the final cut
is $`d-2\ell`$. Cases $`h\in\{0,1\}`$ are unchanged. For $`h\in\{2,3\}`$ a decrease below five
is exactly a forbidden pair in a dangerous shore. For $`h=4`$, the only
new bad case has $`d\in\{7,8\}`$ and $`\ell=2`$; its two outside ports are paired
together, and their complementary shore has $`h=2`$ and $`d\in\{5,6\}`$. Cases $`h\in\{5,6\}`$
follow from their $`h\in\{1,0\}`$ complements. This also handles a loop-producing
coincident pair: its ordinary singleton is a dangerous $`h=2,d=5`$ shore.

Define the forbidden-pair graph on the six port occurrences by putting
an edge between each nonadmissible pair. The admissibility graph is
its complement.

## 3. Forbidden pairs form disjoint cliques of size at most three

Every dangerous three-port shore has size six. A size-five shore in
$`P`$ is an ordinary singleton, which receives at most two $`s`$-port
occurrences by simplicity of $`P`$.

First, two different dangerous three-port sets cannot overlap in
ports. Choose dangerous shores $`X,Y`$. If their port sets overlap in
one occurrence, their intersection has a port and their union has
five. Thus $`d(X\cap Y)\ge5`$ and $`d(X\cup Y)\ge9`$, contradicting
submodularity and $`d(X)+d(Y)=12`$.

If the overlap has two occurrences, put $`I=X\cap Y`$. The same inequalities give
intersection cut at least five and union cut at least seven.
Equality is forced: $`d(I)=5`$, $`d(X\cup Y)=7`$, and there are no edges
between $`D_1=X\setminus Y`$ and $`D_2=Y\setminus X`$. Each $`D_i`$ has one root port, so its cut
is at least five. Writing $`a_i=|E(I,D_i)|`$ gives

```math
d(D_i)=6-5+2a_i=1+2a_i,
```

so $`a_i\ge2`$. But $`I`$ already has two root edges, giving $`d(I)\ge2+2+2=6`$,
a contradiction. This argument concerns port sets; two shores with
the same three-port set do not cause a problem.

Now suppose $`ab`$ and $`bc`$ are forbidden pairs, with a,b,c distinct.
Choose dangerous shores $`X,Y`$ containing them. If $`X`$ also contains c,
or $`Y`$ also contains a, that shore already forbids $`ac`$. Otherwise their
port sets intersect at b. They cannot both have three ports by the
preceding nonoverlap result.

If one has three ports and the other two, their union has four ports.
The intersection/union cut lower bounds are five/seven. Since the
two dangerous cut sizes total at most twelve, both are six and the
intersection $`I`$ has cut five, the union cut seven, with no edge
between their differences. Each difference contains an ordinary
port endpoint. The same identity gives $`d(D_i)=1+2a_i\ge5`$. Since $`I`$
has one root edge and cut five, both $`a_i`$ are exactly two; both
differences therefore have cut five. The three shores $`I,D_1,D_2`$
are ordinary singletons, because all $`P`$ five-cuts are vertex stars
and each is a root-free shore. Two edges between $`I`$ and $`D_1`$ would
contradict simplicity. Thus this case is impossible.

If both dangerous shores have two ports, their union has three.
When its cut is at most six, it is itself dangerous and forbids $`ac`$.
Otherwise its cut is at least seven; the identical equality and
singleton argument just given again contradicts simplicity.

Hence the forbidden-pair relation is transitive on distinct ports,
and its components are cliques. The argument also shows that every
three-port clique is the port set of a dangerous shore. A clique of
size four would contain two such triples overlapping in two ports,
already excluded. Thus every clique has size at most three. Isolated
ports are considered singleton cliques. The admissibility graph is
therefore a complete multipartite graph with parts of size at most
three.

## 4. A supported opposite-sign pairing exists

The saved local pair-expansion corollary supplies a $`P`$-flow in which
$`tv`$ and a chosen other leg at $`v`$ have the same outward value. Thus $`tv`$
is a majority edge at $`v`$. After contracting $`tv`$, its $`K`$-flow has three
positive and three negative root values, with $`i,j`$ on the same side.
Normalize $`b_r=1`$. Then $`i,j`$ both have value $`\tau`$.

In the complete multipartite admissibility graph, this supported
3+3 coloring has a perfect matching using only opposite colors.
Let $`C_+,C_-`$ be its two color classes. For Hall's condition, a set of positive ports meeting at least two
parts sees every negative port. If it lies in one part $`D`$, it has
at most $`|D\cap C_+|`$ members, while its neighbours are
the $`3-|D\cap C_-|`$ negative ports outside $`D`$. The latter
number is at least the former because $`|D|\le3`$. Hall therefore gives
the claimed matching. In particular it never pairs $`i`$ with $`j`$.

Completely split $`s`$ by this pairing. Section 2 shows that the resulting
graph $`S`$ preserves local connectivity at least five between all ordinary
vertices and at least three to $`r`$. It is loopless, has sole cubic $`r`$
and quintics elsewhere, only the $`r`$-star three-cut, and no four-cut.
The given $`K`$-flow descends through its opposite pairs, so $`S`$ is flowable.
Its measure is

```math
\mu(S)=\mu(P)-6.
```

Indeed contraction of $`tv`$ costs two in measure, and complete splitting
of a degree-six vertex costs another four. No general flow-compatible
splitting theorem has been invoked; the argument uses the exact
six-port admissibility graph.

## 5. The resulting response has exactly three sign corners

Let $`g,h`$ be the two distinct replacement wires containing $`i,j`$,
respectively. All their endpoints are ordinary, because every root
port ends at an ordinary vertex. Orient each wire toward the endpoint
of its corresponding $`i`$ or $`j`$ port, so its value equals that port's
outward value at the former $`s`$.

Every $`S`$-flow lifts to a $`K`$-flow. Whenever $`f(g)=f(h)=b`$, the root can
be expanded back into $`t,v`$, using value $`b`$ outward from $`t`$ on $`tv`$.
All original edges are then nonzero and conservation follows from
$`2b+\sum_{\text{other four ports}}f=0`$. The universal $`P`$ relation consequently
forces $`b=\tau b_r`$. Thus the normalized corner $`(-\tau,-\tau)`$, with
$`b_r=1`$, is absent from $`S`$. The compatible flow constructed in Section 4
realizes $`(\tau,\tau)`$.

Both mixed corners must occur. If $`(-\tau,\tau)`$ were absent, every
normalized $`S`$-flow would have $`f(g)=\tau`$; if $`(\tau,-\tau)`$ were absent,
every normalized $`S`$-flow would have $`f(h)=\tau`$. Either case would
give a universal relation between the sole cubic phase and an
ordinary edge. The saved one-cubic conversion produces an admissible
nonflow graph with three marks at measure

```math
\mu(S)+5=\mu(P)-1\lt\mu(H),
```

contradicting $`H`$-minimality. Hence the normalized joint support is
exactly

```math
(f(g),f(h))\in\{(\tau,\tau),(\tau,-\tau),(-\tau,\tau)\}.
```

No value on the third replacement wire or another edge was fixed
or suppressed. The conclusion is the stated projection of the full
flow support; it does not identify or discard any charged sector.
The three-corner response itself is not contradicted by the preceding
conversion; a further graphical coupling or reduction remains needed.

## Verification scope

On 2026-11-30 UTC, the coordinating and independent five-flow agents
reviewed the complete temporary proof. Both actual-draft reviews passed,
including twin exclusion, every port-count constraint, uncrossing and
forbidden-pair transitivity, Hall matching, the exact measure decrease
and the two one-cubic conversions. Both agents then reviewed this
companion and the README; both final actual repository-file reviews
passed on 2026-11-30 UTC. The exception statement explicitly distinguishes
the old size-nine complementary shore from its resulting cubic-star
cut. No numerical diagnostic or graph census is used.
