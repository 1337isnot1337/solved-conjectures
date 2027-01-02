# Five-port support and terminal-cut augmentation

**Supporting partial lemma, not a new-discovery claim.**
Let $G$ be a finite loopless 5-edge-connected multigraph with at most
six odd-degree vertices, and let $w$ have degree five. Every prescribed
modulo-three orientation at $w$ extends to a modulo-three orientation
of $G$. The extension can have integer divergence zero at every even
vertex and divergence $+3$ or $-3$ at every odd vertex.

Consequently all five minority coordinates of the boundary tensor of
$G-w$ are positive, including when its even vertices are restricted to
divergence exactly zero. This is an affirmative support criterion based
on graph hypotheses, not a uniform lower bound on normalized entries.
It does not cover arbitrary 5-regular graphs.

Ordinary existence with at most four odd vertices is already covered by
[Peres–Dahab](https://www.sciencedirect.com/science/article/pii/S1877050921021748).
The statement here prescribes the entire orientation at $w$. Priority
for the extension statement has not been established. Mader splitting-off
reduces this bounded-odd-vertex case to small multigraphs, as detailed
below. This note must not be counted as a new solved conjecture or a
substantial novel theorem without a further priority comparison. Its
main purpose is the general terminal-cut argument; the bounded case
provides a supporting positive tensor section.

## Orientation criterion

In this note divergence means **indegree minus outdegree**. Reversing
this convention changes all signs and leaves the statements unchanged.
For an undirected graph $H$, an integer vector $d$ is an orientation's
divergence vector if and only if

```math
\sum_vd(v)=0,\qquad d(v)\equiv\deg_H(v)\pmod2,
\qquad |d(S)|\le|\delta_H(S)|\quad(S\subseteq V(H)).
```

The edge-to-tail assignment proof is recorded in [README.md](README.md).

## A forbidden configuration of three six-cuts

The following structural lemma allows arbitrarily many odd vertices.
Let $O$ be the odd-degree set of a 5-edge-connected graph. Let
$`Q_0,Q_1,Q_2,Q_3`$ be disjoint subsets of $O$, each of odd cardinality.
There cannot be three sets $`A_1,A_2,A_3`$ satisfying all of:

- $`|\delta(A_i)|=6`$ and $`A_i\cap O=Q_0\cup Q_i`$;
- an edge $e$ joins $`A_1\cap A_2\cap A_3`$ to
  $`V(G)\setminus(A_1\cup A_2\cup A_3)`$.

Odd vertices outside the four groups may occur outside all three sets.
For $i\ne j$, the cut identity is

```math
12=|\delta(A_i\setminus A_j)|+|\delta(A_j\setminus A_i)|
   +2|E(A_i\cap A_j,V(G)\setminus(A_i\cup A_j))|.
```

The two difference sets contain respectively $Q_i$ and $Q_j$ as their
odd vertices, so their cuts have odd size at least five. The last edge
set contains $e$. Equality forces both difference cuts to have size
five, and forces that last edge set to consist of $e$ alone.

Partition the vertices by their three membership bits. Each of the
atoms $110,101,011$ has no odd vertex. For fixed $i$, the two sets
$`A_i\setminus A_j`$ and $`A_i\setminus A_k`$ have cuts of size
five. If both of their differences were nonempty, those differences
would be two of the preceding even atoms, each with cut size at least
six. The same cut identity would give $`10\ge6+6`$, impossible.
Consequently at most one of the atoms $110,101,011$ is nonempty.

Choose an index $i$ absent from that possible atom. Then $A_i$ is the
disjoint union of the common atom $111$ and the atom belonging only
to $A_i$. Both are nonempty, because they contain $Q_0$ and $Q_i$.
For the other two indices $j,k$, the previously identified singleton
edge set between $A_j\cap A_k$ and the outside of $A_j\cup A_k$
contains the common-to-outside edge $e$. It therefore contains no edge
between the two pieces of $A_i$. Their separate cuts each have size at
least five, so $`|\delta(A_i)|\ge10`$, contradicting six.

This direct proof was supplied by the independent Mahler research
agent and checked by the 3-flow agent. It supersedes the longer
essential-core induction used in the initial draft.

## Two odd vertices

If the only odd vertices are $w$ and $u$, choose five mutually
edge-disjoint paths joining them. They exhaust the five edges at $w$. Direct each path
according to its prescribed edge at $w$. The remaining graph has even
degree everywhere and can be oriented Eulerian component by component.
All vertices other than $w,u$ have divergence zero, and $u$ has the
opposite divergence to $w$. The same argument applies if the specified
degree-five vertex is a contracted boundary vertex and the other odd
vertex has degree greater than five.

## Four odd vertices: only three choices must be considered

Write $`T=\{u_1,u_2,u_3\}`$ for the odd vertices other than $w$.
Reverse all prescribed directions if necessary so that four ports point
into $H=G-w$ and one points out. Let $e=wz$ be this minority edge.
For a set $S\subseteq V(H)$, write $k(S)$ for its number of ports,
$b(S)$ for their net inward divergence, and
$c(S)=|\delta_H(S)|$. For nonempty proper $S$,

```math
c(S)\ge\max(5-k(S),k(S)),
\qquad c(S)+k(S)\equiv |S\cap T|\pmod2.
```

Seek total divergence $+3$ at two vertices of $T$, $-3$ at a chosen
vertex $r\in T$, and zero at the even vertices. The sum of these
divergences is three, equal to $b(V(H))$. Subtracting the prescribed
port divergences therefore gives an internal vector with sum zero and
the correct parity.

Cuts containing zero odd vertices satisfy the orientation inequality
because $`|b(S)|\le k(S)\le c(S)`$. Cuts containing all three follow
by complementation. A cut containing two odd vertices is likewise
equivalent to its complementary cut containing one. It suffices to
consider $`S\cap T=\{u\}`$.

If $u\ne r$, the required inequality is $`|3-b(S)|\le c(S)`$;
the displayed bounds and parity always imply it. If $u=r$, the
inequality is $`|-3-b(S)|\le c(S)`$. Checking $`0\le k\le5`$
shows that it can fail only in the following cases:

```math
z\notin S,\qquad k(S)\in\{2,3,4\},\qquad c(S)=k(S)+1.
```

In fact these conditions are also sufficient for failure. Thus a choice
$r=u$ is blocked precisely when a set $S$ with these properties contains
$u$ and no other vertex of $T$. Each such set contains at least two
of the four majority ports and avoids the minority port.

## Uncrossing prevents all three choices from being blocked

Suppose all three choices are blocked, witnessed by $S_1,S_2,S_3$.
Put $`A_i=S_i\cup\{w\}`$. Then

```math
|\delta_G(A_i)|=c(S_i)+5-k(S_i)=6.
```

These cuts have odd labels $`\{w,u_i\}`$, and $e=wz$ joins their
common intersection to the outside of their union. The structural
lemma applies with $`Q_0=\{w\}`$ and $`Q_i=\{u_i\}`$, a
contradiction. Choose an unblocked $r$. Every cut inequality then holds,
and the orientation criterion completes the prescribed extension.

## Six odd vertices: a positive section after splitting-off

First suppose $G$ is 5-regular on six vertices. For distinct vertices
$x,y$, let $m(x,y)$ be their edge multiplicity. The cut of
$`\{x,y\}`$ has size $`10-2m(x,y)\ge5`$, so every multiplicity
is at most two. Keep the prescribed root $w$ and minority edge $wz$,
and put $a=m(w,z)$.

There is a vertex $`v\notin\{w,z\}`$ satisfying

```math
b=m(w,v)\le1,
\qquad a+b+m(z,v)\le3.
```

If $a=2$, the four integers $`m(w,v)+m(z,v)`$ sum to six.
One is at most one, which gives both requirements. If $a=1$ and
$w$ has a nonneighbor $v$, that vertex works because $`m(z,v)\le2`$.
Otherwise all four remaining vertices have multiplicity one at $w$;
their multiplicities at $z$ sum to four, so one is at most one.

Assign divergence $-3$ to $w,z,v$ and $+3$ to the other three
vertices. This agrees with the prescribed divergence at $w$. We
check all internal orientation inequalities on $H=G-w$. The required
internal divergence is $`d(x)-b(\{x\})`$ and has total zero, so
only one- and two-vertex shores need checking.

For a singleton $x$, write $k=m(w,x)$. A positive vertex requires
$`|3-k|\le5-k`$, which holds. Vertex $z$ requires
$`a+1\le5-a`$, which follows from $`a\le2`$. Vertex $v$
requires $`3+b\le5-b`$, which follows from $`b\le1`$.
For a pair of positive vertices with multiplicity $q$ and $k$ root
edges, the inequality is $`6-k\le10-k-2q`$, equivalent to
$`q\le2`$. A mixed-sign pair has desired total divergence zero,
so $`|b(S)|\le k(S)\le c(S)`$ suffices. The remaining pair is
$`\{z,v\}`$: its inequality is

```math
4+a+b\le10-a-b-2m(z,v),
```

which is exactly $`a+b+m(z,v)\le3`$. Thus all cuts pass. The
orientation criterion supplies an extension, with an explicit feasible
sign section $`P=V(G)\setminus\{w,z,v\}`$.

For a general 5-edge-connected graph with at most six odd vertices,
use the classical local-connectivity splitting-off theorem of Mader,
stated as [Király–Lau, Theorem 2.3](https://cs.uwaterloo.ca/~lapchi/papers/ori.pdf).
At a vertex of positive degree other than three, with no incident
bridge, some pair of incident edges can be replaced by an edge between
their other endpoints while preserving all local edge connectivities
between the other vertices. This is an external dependency, not a
new splitting-off result.

Delete any loops created during the reduction, recording them for
lifting. Completely split off every even vertex; at every other odd
vertex except $w$, split until its degree is five. Never split at $w$.
Here is why the repeated applications are legitimate. During the
elimination of an even vertex $s$, every two other vertices retain
edge connectivity at least five. A bridge would therefore have to
separate $s$ alone from all the others. After loops are removed its
positive degree is even, so it cannot be one; hence there is no such
bridge. At an odd vertex we stop at degree five, and every retained
vertex cut still has size at least five. Splitting and deleting loops
preserve degree parity at all other vertices. Their degrees cannot
fall below five because their local edge connectivities are preserved.
The operation strictly decreases the number of edges, so it terminates
with a loopless 5-regular, 5-edge-connected multigraph on the original
odd vertices. There are two, four, or six of them.

Every surviving edge records an edge-disjoint trail in the original
graph, and every deleted loop records a closed trail. Orient surviving
trails according to the orientation of the reduced graph, and orient
the recorded closed trails cyclically. Repeated vertices in a trail
cause no problem: each internal visit contributes one incoming and one
outgoing edge. Equivalently, reverse each split individually, replacing
an oriented edge by a directed two-edge walk. Thus all eliminated even
vertices have divergence zero, and all retained odd vertices keep
divergence $+3$ or $-3$.

The five original incidences at $w$ remain five distinct incidences
throughout the reduction. No split occurs at $w$, and a loop at $w$
would leave its nonloop degree at most three, contradicting the
preserved connectivity to the other odd vertices. Consequently each
root incidence carries its original prescribed direction to the reduced
graph, and lifting preserves that direction. Apply the two- or
four-odd-vertex result above, or the six-vertex argument just proved.
This establishes the opening support statement.

A November 29, 2026 source check located
[Peres–Dahab's six-odd-vertex work](https://www.lawcg.mat.br/lawcg20/posters/LAWCG2020_poster_40.pdf),
whose stated six-vertex theorem concerns four degree-three vertices
and two higher odd vertices, without a prescribed degree-five boundary.
That is a different stated scope. The check does not establish priority
for the supporting corollary here; no new-discovery claim is made.

## Remaining general step

The general selection problem can be stated exactly. Suppose $H=G-w$
has $`|T|=2t+1`$ odd vertices as measured in $G$, with the same
boundary prescription of total inward divergence three. Choose the
$t+1$ vertices $P\subseteq T$ assigned divergence $+3$; the others
receive $-3$. Define, for $X\subseteq T$,

```math
F(X)=\min_{S\subseteq V(H),\ S\cap T=X}\big(c(S)+b(S)\big),
\qquad h(X)=\frac{3|X|+F(X)}2,
\qquad U(X)=\left\lfloor\frac{h(X)}3\right\rfloor.
```

The prescribed coordinate has such an exactly balanced extension if
and only if there is a set $P$ of size $t+1$ with

```math
|P\cap X|\le U(X)\qquad(X\subseteq T).
```

This follows directly by grouping the upper orientation inequalities
$`3(2|P\cap S|-|T\cap S|)-b(S)\le c(S)`$ by $X=S\cap T$.
The lower inequalities are the upper inequalities for complementary
sets, since the total prescribed internal divergence is zero.

The function $F$ is submodular: choose minimizing sets for two terminal
subsets and use cut submodularity and the modularity of $b$. Parity
makes $h$ integer-valued, and $h$ is also submodular. Furthermore
$`F(X)\ge0`$, $`F(\varnothing)=0`$, and $`F(T)=3`$.
For proper nonempty shores, $`c\ge k\ge|b|`$ gives the first
inequality. For $S$ containing all of $T$, apply
$`c(S)=c(\overline S)\ge b(\overline S)=3-b(S)`$; taking
$S=V(H)$ then gives $F(T)=3$.

If the rounded function $U$ is itself submodular, an affirmative
selection theorem follows. Start with a maximal feasible set $P$.
For every $v\notin P$, maximality gives a tight set $X_v$ containing
$v$, with $`|P\cap X_v|=U(X_v)`$. Submodularity implies that a
union of tight sets is tight. Their union $X$ contains $T\setminus P$,
so

```math
|P|=U(X)+|T\setminus X|\ge t+1.
```

Here $`U(X)\ge\lfloor|X|/2\rfloor`$ for proper $X$, using
$F(X)\ge0$; this yields the displayed bound, while $`U(T)=t+1`$.
The constraint at $T$ also gives $`|P|\le t+1`$, proving existence.
Thus submodularity of the rounded terminal capacities is an explicit
sufficient condition for positive contraction.

Rounding is the unresolved issue: $U$ need not be submodular, even for
$K_6$. With root $w$ and minority neighbor $z$, two three-element
terminal sets containing $z$ and sharing two elements have
$`U(X)=U(Y)=U(X\cap Y)=2`$ and $`U(X\cup Y)=3`$.
The desired coordinate is nevertheless positive. A universal argument
must handle these rounding defects or show that a failed selection
forces a forbidden configuration such as the three six-cuts above.
Neither implication is proved here.

## A failed maximal choice forces a crossing with at most one edge

The global submodularity hypothesis can be replaced by a more local
condition on a maximal feasible choice. Call $X\subseteq T$
**tight for $P$** if $`|P\cap X|=U(X)`$. Suppose $P$ is inclusionwise
maximal among feasible sets and $`|P|<t+1`$. Then there are two tight
sets $X,Y$ such that, writing $`W=X\cup Y`$, $`I=X\cap Y`$,

```math
U(W)-|P\cap W|=1,\qquad U(I)-|P\cap I|=0,
\qquad 0\le h(X)+h(Y)-h(W)-h(I)\le1.
```

For proof, maximality supplies tight witnesses $X_v$ for every
$v\in T\setminus P$. If all successive unions of these witnesses
were tight, their final union would give $`|P|\ge t+1`$ by the
preceding argument. Take the first union that is not tight; its two
inputs are tight. Write $`h(Z)=3U(Z)+r(Z)`$, where
$`r(Z)\in\{0,1,2\}`$. Feasibility and tightness of the inputs imply

```math
\Delta=U(W)+U(I)-U(X)-U(Y)\ge1.
```

Submodularity of $h$ gives

```math
0\le -3\Delta+r(X)+r(Y)-r(W)-r(I)\le4-3\Delta.
```

Consequently $\Delta=1$, the intersection is tight, and the union has
slack exactly one. Moreover $`r(X)+r(Y)\ge3`$ and
$`r(W)+r(I)\le1`$, and the submodular slack of $h$ is zero or one.

This has a concrete graph consequence. Put

```math
g(S)=\frac{3|S\cap T|+c(S)+b(S)}2,
```

and choose minimizing shores $S_X,S_Y$ defining $h(X),h(Y)$. Cut
submodularity is an exact identity here:

```math
\begin{aligned}
h(X)+h(Y)-h(W)-h(I)
&=|E_H(S_X\setminus S_Y,S_Y\setminus S_X)|
\\ &\quad +\big(g(S_X\cup S_Y)-h(W)\big)
       +\big(g(S_X\cap S_Y)-h(I)\big).
\end{aligned}
```

Parity gives $`c(S)+b(S)\equiv|S\cap T|\pmod2`$, so $g(S)$ is
integer-valued; consequently both minimizer deficits are integers.
All three terms on the right are nonnegative. Therefore the
two exclusive shores have at most one edge between them. If there is
one edge, their union and intersection both remain minimizing shores.
If the slack on the left is zero, there is no edge between the
exclusive shores and both combined shores remain minimizing. These
conclusions hold for any choices of minimizing shores.

This yields an alternative affirmative criterion that only inspects
tight sets and does not assume global submodularity: a maximal feasible
$P$ already has the required size if
every pair of nonnested $P$-tight sets has minimizing shores with at
least two edges between their exclusive parts. A failed maximal choice
always supplies an explicit exception with the residue and slack
conditions above. Connectivity alone has not been shown to exclude
these exceptions; the existing $K_6$ control realizes the one-edge
case with $`P=\{z,u\}`$.

These witnesses can be found using ordinary minimum cuts. Feasibility
of a proposed $P$ is exactly nonnegativity, for all shores $S$, of

```math
c(S)+b(S)+3|S\cap T|-6|S\cap P|.
```

This is an undirected cut function plus integer vertex weights. A
minimum-cut computation tests it; a failed single-element addition
returns a tight witness containing that element. Conditional minimum
cuts compute the minimizing shores for terminal subsets. Thus the
reduction supplies a finite certificate for where the greedy selection
stops, without evaluating the full tensor.

## The crossing can supply a candidate exchange triple

The two tight witnesses can be chosen so that their intersection
contains a selected terminal and each exclusive part contains an
unselected terminal. This removes a local obstruction to attempting an
exchange, but does not yet make the exchange feasible for all cuts.

For a nonempty proper terminal set $X$, cut parity gives the stronger
lower bounds

```math
F(X)\ge
\begin{cases}
3,& |X|\text{ odd},
\\4,& |X|\text{ even}.
\end{cases}
```

Indeed $`c(S)+b(S)=|\delta_G(S)|-2\mathbf1_{z\in S}`$,
and the cut has parity $|X|$. Thus
$`U(X)\ge\lceil|X|/2\rceil`$. Every nonempty tight set
contains at least as many selected as unselected terminals.

Let $`N=T\setminus P`$ and take a minimum-cardinality collection
of tight sets covering $N$. Each member has a private terminal of $N$
belonging to no other member. Form the intersection graph of this
collection. Its component unions are pairwise disjoint. If they were
all tight, the preceding selected-versus-unselected inequality would
give $`|P|\ge|N|`$, contrary to $`|P|\le t<|N|`$.
Choose a component with nontight union, order its members so each new
one intersects the previous union, and stop at the first nontight
union. Let $X$ be its previous union and $Y$ its new member.

The earlier crossing theorem applies to this pair. In addition,
$`I=X\cap Y`$ is nonempty, and each of $`X\setminus Y`$
and $`Y\setminus X`$ contains a private unselected terminal.
The intersection is tight and has $`r(I)\le1`$. It must contain
strictly more selected than unselected terminals: equality would give
even $|I|$ and

```math
r(I)=h(I)-3|P\cap I|=F(I)/2\ge2,
```

a contradiction. Consequently choose

```math
p\in P\cap I,
\qquad u\in N\cap(X\setminus Y),
\qquad v\in N\cap(Y\setminus X).
```

The candidate $`Q=(P\setminus\{p\})\cup\{u,v\}`$ has
one more selected terminal. It obeys the four constraints at
$X,Y,I,W$: their selected counts change by $0,0,-1,+1$,
respectively, and the union has slack one.

For precision, put $`s(Z)=U(Z)-|P\cap Z|`$. The candidate fails
another constraint exactly when

```math
\mathbf1_{u\in Z}+\mathbf1_{v\in Z}-\mathbf1_{p\in Z}>s(Z).
```

Thus a remaining witness is either a tight set for which the left
side is positive, or a set with slack one containing both $u,v$ and
excluding $p$. Sets with slack at least two cannot block the move.
The tight witnesses include sets containing one new terminal but not
$p$, and sets containing both new terminals even when they contain
$p$. Controlling this entire family is the missing augmentation step;
repairing $X,Y,I,W$ alone is insufficient. No universal augmentation
theorem is claimed.

## In a simple essential core, all balanced tight blockers can be repaired

Assume additionally that $G$ is simple and every five-edge cut isolates
a single vertex. There is no bound on the number of odd vertices.
Under these hypotheses, the candidate exchange triple above can be
chosen to satisfy **every balanced tight constraint**, where balanced
means $`|P\cap Z|=|N\cap Z|`$. The remaining tight blockers must
have a strict selected majority. Slack-one blockers remain possible.

The graph input is a nested-cut property. All six-edge-cut shores
containing $z$ and excluding $w$ form a chain under inclusion. Suppose
instead that two such shores $A,B$ cross, and put $`I=A\cap B`$,
$`W=A\cup B`$. Posimodularity gives

```math
12=|\delta(A\setminus B)|+|\delta(B\setminus A)|
   +2|E(I,V(G)\setminus W)|.
```

Both exclusive shores are nonempty, and the last edge set contains
$wz$. Therefore both exclusive cuts have size five, and the last edge
set consists of $wz$ alone. The complement of either exclusive shore
contains $I$, the other exclusive shore, and $w$, so it is not a
singleton. The hypothesis on five-cuts forces
$`A\setminus B=\{a\}`$ and $`B\setminus A=\{b\}`$.
In particular $a,b$ have degree five. From $`|\delta(A)|=|\delta(B)|=6`$
one obtains $`|E(a,I)|=|E(b,I)|=q`$ and

```math
|\delta(I)|=2q+1,
\qquad |\delta(W)|=11-2q-2m(a,b).
```

Both cuts have size at least five, so $`2\le q\le3`$.
If $q=2$, the cut of $I$ has size five, hence $`I=\{z\}`$;
its complement is not a singleton. But $`|E(a,I)|=2`$ contradicts
simplicity. If $q=3$, the cut of $W$ has size five and $`m(a,b)=0`$.
Then $`V(G)\setminus W=\{w\}`$. Vertex $w$ has just its one
edge to $I$ and at most one edge to each of $a,b$, contradicting its
degree five. This proves the chain property.

For a nonempty balanced tight terminal set $Z$, the identities
$`h(Z)=3|P\cap Z|+r(Z)`$ and $`|Z|=2|P\cap Z|`$ give
$`F(Z)=2r(Z)`$. The earlier lower bound forces $`F(Z)=4`$
and $`r(Z)=2`$. Every minimizing shore thus has six cut edges and
contains $z$, because $`F(Z)=|\delta(S)|-2\mathbf1_{z\in S}`$.
The chain property applies to all such shores. Consequently the
balanced tight terminal sets themselves form a chain.

If there are none, the earlier exchange-triple lemma already has the
claimed property. Otherwise let $`B_*`$ be the largest balanced tight
set. Cover $N$ by $`B_*`$ and a minimum number of additional tight sets.
Each additional set has a private unselected terminal outside $`B_*`$.
As in the earlier cover argument, some overlap component has a nontight
union. Order its members by connected overlap, starting with $`B_*`$ if
that member belongs to the component. At the first nontight union let
$X$ be the previous union and $Y$ the new member. Their intersection
has a strict selected majority, and their union has slack one.

If $X$ contains an additional cover member, choose private unselected
terminals $`u\in X\setminus Y`$ and $`v\in Y\setminus X`$
from that member and $Y$. Both lie outside $`B_*`$. Any selected
$`p\in X\cap Y`$ then gives an exchange obeying every balanced
tight constraint: neither new terminal belongs to such a set, while
removing $p$ cannot hurt it. This case includes components not
containing $`B_*`$.

The remaining case is $`X=B_*`$. Write the balanced tight chain as
$`\varnothing=B_0\subset B_1\subset\cdots\subset B_k=B_*`$.
Each layer $`B_i\setminus B_{i-1}`$ has equally many selected and
unselected terminals. Pair these terminals within each layer. Since
$`I=B_*\cap Y`$ has a strict selected majority, some selected
$`p\in I`$ is paired with an unselected $`u\in B_*\setminus I`$.
Choose $v$ to be a private unselected terminal of $Y$, which is outside
$`B_*`$. The terminals $p,u$ have identical membership in every
balanced tight set, while $v$ belongs to none. Thus the exchange
$`P-p+u+v`$ leaves all balanced tight counts unchanged. It also
repairs $X,Y,I,W$ as before.

In this last case the exchange satisfies every six-cut inequality
whose shore contains $z$ and excludes $w$, even if its terminal set
is not tight. A nonempty terminal set $Z$ of such a shore has
$`F(Z)=4`$ and $`U(Z)=|Z|/2`$, so tightness is precisely balance.
Such a shore is comparable with a minimizing shore of
$`B_*`$. Below it, $v$ is absent and the selected count increases by
at most one; any tight constraint there is balanced and was already
repaired. Above it, $p,u$ both occur and cancel; the possible addition
of $v$ is safe because a strictly larger terminal set cannot be
balanced-tight. Empty terminal sets are harmless. This additional
conclusion has only been established for the branch $`X=B_*`$.

This is a reduction of an entire blocker family for arbitrary odd
count, not a universal augmentation theorem. The unresolved implication
is whether the choices can simultaneously avoid all tight sets with
a strict selected majority and all slack-one sets containing both new
terminals but not the removed terminal.

[Li–Li (2026), Theorems A.8 and A.10](https://arxiv.org/html/2609.08377v1)
prove rooted extension under essential 23-connectivity or exclusion of
bond sizes six through twenty. Those hypotheses do not cover the
six-cuts allowed here. They do not supply the remaining exchange.
No priority claim is made for the supporting cut-chain argument.

## Zero-residual tight constraints can be repaired simultaneously

Keep the hypotheses of the preceding simple-core result and write

```math
\sigma(Z)=h(Z)-3|P\cap Z|.
```

This is a nonnegative integer submodular function. Tightness is
equivalent to $`\sigma(Z)\le2`$. The zero sets are closed under
unions and intersections, so their union $Z_0$ satisfies
$`\sigma(Z_0)=0`$. Moreover, adjoining $Z_0$ to any tight set keeps
it tight, because submodularity gives

```math
\sigma(Y\cup Z_0)+\sigma(Y\cap Z_0)\le\sigma(Y)\le2.
```

There is an exchange triple repairing the four crossing constraints,
every balanced tight constraint, **and every zero-residual constraint**.
Its two added terminals can both be chosen outside $Z_0$.

If $`Z_0=\varnothing`$, use the preceding result. Otherwise let
$`B_*`$ be the largest balanced tight set, or the empty set if there
is none. Take a minimum number of additional tight sets
$`Y_1,\ldots,Y_k`$, each enlarged by $Z_0$, that together with
$`B_*\cup Z_0`$ cover $N$. Every additional set has a private
unselected terminal outside both base sets. There is at least one:
the tight set $`B_*\cup Z_0`$ cannot itself contain all of $N$.

Start with $Z_0$ and successively adjoin the $Y_i$. If a first
nontight union occurs, it occurs at $`i\ge2`$, since
$`Z_0\cup Y_1=Y_1`$ is tight. Its previous union $X$ and new member
$Y_i$ are tight and intersect in a set containing the nonempty $Z_0$.
Choose private unselected terminals from a previous additional member
and from $Y_i$. Both lie outside $`B_*\cup Z_0`$ and in opposite
exclusive parts. The earlier crossing theorem supplies a selected
terminal in the intersection. Removing it and adding the two private
terminals repairs the four crossing constraints. Since no terminal is
added to any balanced tight set or any zero set, all these constraints
also hold.

Otherwise the final union $`A=Z_0\cup\bigcup_iY_i`$ is tight.
The union $`A\cup B_*`$ covers $N$, so it is not tight. Also
$`A\cap B_*\ne\varnothing`$: if the two sets were disjoint,
selected-majority counting on tight $A$ and balanced $`B_*`$ would
give $`|P|\ge|N|`$. Apply the crossing theorem to $A$ and $`B_*`$.
Their intersection has a strict selected majority. Pair selected and
unselected terminals within the layers of the balanced chain, as
before. Some selected terminal in the intersection is paired with an
unselected terminal in $`B_*\setminus A`$, which is outside $Z_0$.
For the other addition choose a private terminal of an additional
member $Y_i$; it lies in $`A\setminus B_*`$ and outside $Z_0$.
The layer pairing repairs all balanced tight constraints, and neither
addition belongs to any zero set. This proves the simultaneous claim.

Thus, under the simple-core hypotheses, remaining tight blockers may
be restricted to sets with a strict selected majority and residual
one or two. Slack-one blockers remain as well. No assertion is made
that these surviving families can yet be eliminated.

## A terminal outside all residual-one sets admits a feasible swap

This supporting exchange needs only the general terminal-capacity
setup, without the additional simple-core hypotheses. Let $P$ be
feasible and inclusionwise maximal, and let $v\notin P$ belong to no
set with $`\sigma\le1`$. There is a nonempty family of tight sets
containing $v$: otherwise adding $v$ would preserve every constraint.
Each member has residual exactly two.

This family is closed under unions and intersections. Indeed, the
union and intersection of two members both contain $v$, so both have
residual at least two; submodularity bounds the sum of their residuals
by four. Let $S_v$ be the intersection of the family. Then
$`\sigma(S_v)=2`$, and $S_v$ is contained in every tight set
containing $v$. The selected-majority inequality for nonempty tight
sets gives $`P\cap S_v\ne\varnothing`$, since $v$ is unselected.

For **every** $`p\in P\cap S_v`$, the single swap

```math
P'=(P\setminus\{p\})\cup\{v\}
```

is globally feasible. A constraint can increase only when its set
contains $v$ but not $p$. Such a set is not tight by the definition
of $S_v$, so it has enough slack for the increase of one. This proves
feasibility for every terminal set, not just the tight witnesses used
to define $S_v$.

The swap changes the location of a selected terminal and preserves its
number. An increasing sequence of feasible swaps leading to an
augmentation is not established here.

## Residual-one swap blockers split into disjoint pieces

Assume now that $G$ is loopless, 5-regular, and 5-edge-connected.
Simplicity and the exclusion of nontrivial five-cuts are not required
for this section. Every vertex of $H$ is a terminal, and the residual
has the direct expression

```math
\sigma(S)=4|S|-3|P\cap S|-e_H(S)-\mathbf1_{z\in S},
```

where $e_H(S)$ counts edges with both endpoints in $S$. Keep $P$
feasible and inclusionwise maximal. Let $v\notin P$ lie outside the
union $Z_0$ of all zero-residual sets, and suppose it belongs to a
residual-one set. The residual-one sets containing $v$ are closed under
unions and intersections: their union and intersection each have
residual at least one, so submodularity forces equality. Let $R$ be
their minimum member.

For $`D\subseteq R\setminus\{v\}`$, define

```math
f(D)=\sigma(R\setminus D)-1.
```

Then $`f(\varnothing)=0`$ and $f(D)\ge1$ for every nonempty $D$,
by minimality of $R$. The maximal sets with $f(D)=1$, denoted
$`D_1,\ldots,D_k`$, are pairwise disjoint. Otherwise their nonempty
intersection has $f\ge1$, and submodularity makes their union another
set with $f=1$, contradicting maximality. Distinct pieces also have
no edges between them. Their disjoint union has $f=2$: submodularity
gives the upper bound, and maximality excludes $f=1$. The exact graph
identity

```math
f(D_i)+f(D_j)-f(D_i\cup D_j)-f(D_i\cap D_j)=e_H(D_i,D_j)
```

therefore gives $`e_H(D_i,D_j)=0`$. Put
$`Q=R\setminus\bigcup_jD_j`$. The same identity gives

```math
\sigma(Q)=k+1,
\qquad \sigma(D_j)=e_H(D_j,Q)-1.
```

**Exact swap criterion.** For $`p\in P\cap R`$, the swap
$`P-p+v`$ is globally feasible exactly when $p\in Q$.
To prove this, suppose a tight set $A$ contains $v$ but not $p$.
It cannot have residual zero or one, so $\sigma(A)=2$.
Its intersection with $R$ is a proper subset containing $v$ and
therefore has residual at least two; its union with $R$ has residual
at least one. Submodularity forces residuals two and one respectively.
Thus $`D=R\setminus A`$ has $f(D)=1$ and contains $p$, placing
$p$ in some maximal piece. Conversely, if $p\in D_j$, the tight
set $`R\setminus D_j`$ blocks the swap. This checks every tight
constraint, and constraints with positive integer slack tolerate a
single swap.

There is a further degree restriction on a failed swap. Write
$`r_j=\sigma(D_j)`$ and let $`a=|E_G(Q,V(G)\setminus R)|`$.
The two displayed identities and the degree sum on $Q$ give

```math
\sum_{j=1}^k(1-r_j)
=3\bigl(|Q\setminus P|-|Q\cap P|\bigr)
-2\mathbf1_{z\in Q}-2+a.
```

For completeness, substitute
$`e_H(Q)=4|Q|-3|P\cap Q|-\mathbf1_{z\in Q}-k-1`$
and $`e_H(D_j,Q)=r_j+1`$ into
$`5|Q|=2e_H(Q)+\sum_je_H(D_j,Q)+a`$.
If every selected terminal in $R$ is blocked, the exact criterion says
$`P\cap Q=\varnothing`$. Since $`a\ge\mathbf1_{z\in Q}`$,
the right side is at least
$`3|Q|-\mathbf1_{z\in Q}-2`$. It is positive whenever $v\ne z$,
because $v\in Q$. Consequently a failed swap into such a $v$ forces
at least one of the disjoint pieces $D_j$ to have residual zero.
In fact the number of zero-residual pieces is at least that lower
bound; pieces with $r_j\ge2$ increase the required number.

**Zero-free corollary.** If $`Z_0=\varnothing`$, every unselected
terminal $v\ne z$ admits a globally feasible single swap. For a
terminal lying in no residual-one set, use the preceding residual-two
lemma. Otherwise apply the decomposition: absence of zero-residual
pieces forces a selected terminal in $Q$, which supplies the swap.
The minority neighbor $z$ is excluded from this corollary. In all
cases the proved operation preserves $|P|$; a terminating sequence
leading to an augmentation remains unproved.

## Internal swaps reduce a zero shore to connectivity one, two, or four

Continue with a loopless, 5-regular, 5-edge-connected graph and a feasible
selection $P$ smaller than the required size. Choose an orientation $D$
of $H$ with indegrees at most

```math
b_P(v)=4-3\mathbf1_{v\in P}-\mathbf1_{v=z}.
```

Such an orientation exists by the edge-assignment criterion above. With
$`s(v)=b_P(v)-d_D^-(v)`$, every shore satisfies

```math
\sigma(S)=\sum_{v\in S}s(v)+d_D^-(S).
```

Thus a zero shore has no slack and no incoming arc. It is inclusionwise
minimal exactly when its induced digraph is strongly connected: a source
strong component would otherwise be a smaller zero shore. Here a source
component means one with no incoming arc from another component.

Let $Z$ be a nontrivial minimal zero shore. Every selected vertex in $Z$
has internal indegree one. In particular, $z$ cannot be selected in $Z$,
since its indegree would be zero. Write $`k(v)=m_G(v,w)`$. An unselected
vertex has total $H$-outdegree $`1-k(v)+\mathbf1_{v=z}`$. Strong
connectivity forces this to be at least one internally. Hence an
unselected vertex other than $z$ has $k(v)=0$, while an unselected $z$
has $k(z)=1$. Every unselected vertex therefore has internal outdegree
one and no variable boundary port. Selected internal outdegrees and
unselected internal indegrees are at most four.

**Exact-three split.** Suppose a selected $p$ and an unselected $n$ in
$Z$ have exactly three edge-disjoint directed $`p`$-to-$`n`$ paths in
$D[Z]$. Reverse three such paths and replace $P$ by $`P-p+n`$.
Only the indegrees of their endpoints change: that of $p$ increases
by three and that of $n$ decreases by three. These changes agree
exactly with the changed capacities, including $n=z$. All slacks
and all edges outside $H[Z]$ remain unchanged. This proves feasibility
for every shore and preserves the full boundary state of $Z$.

By the directed max-flow/min-cut theorem, there is a proper internal
shore $S$ containing $p$ and excluding $n$ with three outgoing arcs.
The three paths have total net crossing number three. They use at most
the three available outgoing arcs, so they use each of them once and
use no incoming arc of this cut. Consequently reversal leaves no arc
from $S$ to $`Z\setminus S`$. Thus the complement $`Z\setminus S`$
has no incoming arc from anywhere in $H$ and still has zero slack.
It is a proper zero shore. A source strong component of its induced
digraph is therefore a strictly smaller minimal zero shore.

**Normal form.** Repeatedly perform an exact-three split whenever one
is available in the current minimal zero shore, then pass to a source
component inside it. The shore size strictly decreases, so this
process terminates after fewer than $|Z|$ swaps. It preserves the
selection size and global feasibility. At termination, either a
selected vertex can release three variable boundary ports, or the
shore is mixed and every selected-to-unselected internal connectivity
belongs to $`\{1,2,4\}`$. A release means three edge-disjoint directed
paths inside the shore ending on three distinct $H$-boundary edges;
root incidences are not used as path edges.

The singleton and unmixed cases in this assertion require care.
A nontrivial zero shore cannot be entirely unselected: every internal
outdegree would be one and every internal indegree at least three,
contradicting equality of their sums. A singleton zero shore must be
the selected vertex $z$, since the graph
has no loops. The deficient case excludes the two-vertex graph. Thus
the cut of $`\{w,z\}`$ gives $`10-2k(z)\ge5`$, so $z$ has at least
three $H$-edges, all directed outward. These directly supply a release.
If a nontrivial zero shore is entirely selected, its strongly connected
indegree-one digraph is a directed cycle. A vertex $v$ on it has
$`3-k(v)`$ variable boundary ports. At most four root incidences meet
these selected vertices, since the minority neighbor is absent.
If each vertex had at most one variable port, the cycle would have
exactly two vertices, both with $k(v)=2$, and only two $H$-boundary
edges. This is impossible: every nonempty proper shore of $H$ has
at least three boundary edges, since its boundary size $c$ and its
number $k$ of root incidences satisfy $`c\ge\max(5-k,k)`$.
The zero shore is proper because the deficient selection has
$`\sigma(V(H))>0`$. Hence some selected vertex has at least two
variable ports. Every proper internal shore containing that vertex
has an internal outgoing arc as well, while the whole shore has at
least three boundary edges. Directed max-flow/min-cut gives the
claimed three-port release. In a mixed terminal shore, strong
connectivity and the endpoint-degree bounds leave only the values
one, two, three, and four; termination has excluded three.

There is a further restriction on the remaining swaps. If a selected
$p$ and an unselected $n$ have internal connectivity four, reversing
any three edge-disjoint internal paths and exchanging their statuses
preserves strong connectivity. For an internal shore containing $p$
but not $n$, its outgoing cut drops by three from a value at least
four; the opposite separation increases it by three, and every other
cut is unchanged. This swap also preserves the entire family of zero
shores in $H$. A zero shore intersecting the strongly connected $Z$
must contain all of $Z$; zero shores disjoint from $Z$ or containing
it have unchanged residuals because the selection size inside $Z$
is unchanged. The same reasoning applies after the swap.

This is an arbitrary-size reduction of the internal-state problem.
It does not prove that connectivity-four swaps can force an exact-three
split or a boundary release. A release itself lowers the selected
count by one and creates three units of outside slack; using that
slack to obtain a net augmentation is also unproved. No termination
claim for the full existence problem follows from this normal form.

## An unrooted variational section excludes all supercritical modulo-three packets

This construction starts again with the whole loopless, 5-regular,
5-edge-connected graph $G$. It does not prescribe the five directions
at a root. Write $`n=|V(G)|`$, $`m=5n/2`$, and
$`\alpha=(n-1)/m`$. There are positive edge resistances $w_e$ and
a balanced vector $`\eta\in\{-3,3\}^{V(G)}`$ with the following
properties. Put $`W=\mathop{\mathrm{diag}}(w_e)`$, choose an arbitrary
reference incidence matrix $B$, and set

```math
L=BW^{-1}B^{\mathsf T},\qquad
\theta=L^+\eta,\qquad u=W^{-1}B^{\mathsf T}\theta.
```

Here $L^+$ is the inverse on the zero-sum vertex space, extended
by zero on constants. Then

```math
Bu=\eta,\qquad
|u_e|\le3\alpha<\frac65,\qquad
|\theta_p-\theta_q|\le3R_{\rm eff}(p,q).
```

Every cut of size at most twelve satisfies the exact orientation
inequality $`|\eta(S)|\le|\delta_G(S)|`$. In addition, orient the
edges with $`|u_e|>1`$ in the direction of decreasing potential,
and call this directed graph $F$. No nonempty edge subset of $F$
has divergence divisible by three at every vertex. Consequently,
every subgraph $F'$ satisfies

```math
|E(F')|\le2\bigl(|V(F')|-c(F')\bigr),
```

where $c(F')$ counts its components. Equivalently, the underlying
graph of $F$ is the union of two forests. These are necessary
properties of this candidate sign section; its full tensor
contraction is not proved positive.

**Finite equal-marginal weights.** The weights use the
log-determinant normalization in the proof of
[Alon–Bucić–Davies, Lemma 7, Case 2](https://arxiv.org/html/2609.36220v1#S2.SS3),
also discussed for graph cycle spaces in
[Jafari, Appendix A.1](https://arxiv.org/html/2610.07034v4#A1.SS1).
The strict rank inequalities here give actual positive weights;
no endpoint limit of weights is required.

Let $U$ be an integral cycle basis with $`d=m-n+1`$ columns, and
put $`\mu=d/m=1-\alpha`$. For an edge set $A$,

```math
\mathop{\mathrm{rank}}(U_A)=|A|-c(G-A)+1.
```

Every nonempty proper $A$ has rank greater than $`\mu|A|`$.
If $G-A$ is connected this is immediate. Otherwise put
$`r=c(G-A)`$. Its component partition has at least $`5r/2`$
crossing edges, all in $A$. Since $A$ is proper and the graph
has no loops, $r<n$, giving

```math
\frac{\mathop{\mathrm{rank}}(U_A)}{|A|}
\ge1-\frac{2(r-1)}{5r}
>1-\frac{2(n-1)}{5n}=\mu.
```

For completeness, minimize

```math
\Psi(t)=\log\det\bigl(U^{\mathsf T}\mathop{\mathrm{diag}}(e^{t_e})U\bigr)
-\mu\sum_e t_e
```

on $`\sum_e t_e=0`$. It is invariant under adding a constant.
Cauchy–Binet and a greedy maximum-weight row basis give, after
sorting the coordinates,

```math
\Psi(t)\ge
\sum_{j=1}^{m-1}(t_j-t_{j+1})
\bigl(\mathop{\mathrm{rank}}(U_{[j]})-\mu j\bigr)
\ge\varepsilon(t_1-t_m)
```

for some $`\varepsilon>0`$, because there are finitely many
proper row sets and all the rank inequalities are strict.
Thus the minimum is attained. Set $`w_e=e^{t_e}`$ there.
Differentiation makes every diagonal entry of the orthogonal
projection onto $`W^{1/2}\ker B`$ equal to $\mu$.
Its complementary projection is
$`W^{-1/2}B^{\mathsf T}L^+BW^{-1/2}`$. Hence every edge has

```math
\frac{R_{\rm eff}(e)}{w_e}=\alpha.
```

This is also its marginal probability in the spanning-tree
distribution with conductances $`1/w_e`$.

**Global charge minimization.** Since $n$ is even, the affine lattice

```math
\mathcal L=\{\xi\in(6\mathbb Z+3)^{V(G)}:\ \sum_v\xi_v=0\}
```

is nonempty. Choose a global minimizer of
$`E(\xi)=\xi^{\mathsf T}L^+\xi`$ on $\mathcal L$.
The quadratic form is positive definite on the zero-sum space,
so such a minimizer exists. For any integer zero-sum vector $a$,

```math
0\le E(\eta+6a)-E(\eta)
=12a^{\mathsf T}\theta+36a^{\mathsf T}L^+a.
```

Taking $`a=\pm(e_p-e_q)`$ proves the potential bound. On an
edge it gives $`|u_e|\le3\alpha`$. Therefore
$`|\eta_v|\le15\alpha=6(n-1)/n<6`$; the only allowed odd
multiples of three are $\pm3$. The sum-zero condition balances
the two signs. The minimization is over the full lattice
$\mathcal L$, not merely over moves already known to preserve
a chosen sign pattern or root boundary.

**Small cuts and the unresolved inequalities.** If a cut of size
$c$ violates the orientation inequality, put
$`\Delta=|\eta(S)|-c>0`$. Summing the current gives
$`\Delta<(1/5)c`$. Also $\Delta$ is even, since both
$`\eta(S)`$ and $c$ have the parity of $|S|$, and
$`\Delta\equiv-c\pmod3`$. Its smallest possible positive
values are two, four, and six for $`c\equiv1,2,0\pmod3`$,
respectively. Thus the first possible cut sizes in those
classes are thirteen, twenty-three, and thirty-three.
In particular all cuts of size at most twelve are valid.
This arithmetic consequence of the approximation bound does
not control the larger cuts.

**Correlated packets.** Suppose a nonempty $`J\subseteq E(F)`$
has integer divergence $\kappa$ divisible by three at every
vertex. Subtract two units of current in the direction of each
edge of $J$. The new boundary is $`\eta-2\kappa\in\mathcal L`$,
while the energy of this candidate current changes by

```math
\sum_{e\in J}w_e\bigl((|u_e|-2)^2-|u_e|^2\bigr)
=4\sum_{e\in J}w_e(1-|u_e|)<0.
```

The electrical current minimizes energy among all currents
with its given boundary. Replacing this candidate by that
minimum-energy current would therefore contradict global
minimality on $\mathcal L$. This excludes packets with any
number of sources and sinks, including a union of three
edge-disjoint directed paths with common endpoints.

To obtain the forest bound, suppose a subgraph of $F$ has $a$
edges and incidence rank $`r=|V|-c`$, with $a>2r$.
Keep $r$ independent incidence equations over $\mathbb F_3$
and consider

```math
B_F(x_e^2)_{e\in E}=0.
```

These are $`r`$ quadratic equations in $`a`$ variables.
The Chevalley–Warning divisibility argument is elementary here:
sum $`\prod_{i=1}^r(1-f_i(x)^2)`$ over $`\mathbb F_3^a`$,
where $f_i$ are those equations. This counts their common
zeros modulo three. The product has degree at most $`4r<2a`$;
a monomial could have nonzero sum only if every variable had
a positive even exponent, requiring degree at least $2a$.
The count is therefore divisible by three. Besides the zero
solution there is a nonzero solution. Its squares are a
nonempty binary edge subset with divergence zero modulo three,
contradicting the packet exclusion. The edge inequalities follow;
the standard forest-partition criterion gives arboricity at most two.

The packet exclusion is stronger than the individual pair-transfer
bounds. It still does not show that every violated large cut supplies
such a packet, nor that a different correlated transfer must improve
the energy. Establishing all cut inequalities, or obtaining a net
augmentation compatible with the earlier rooted construction, remains
open. No general nonvanishing claim follows from this section.

## Protected linkages in a one-hole section

**Minimal counterexample reduction.** If a 5-edge-connected graph with
no nowhere-zero $`\mathbb Z_3`$-flow exists, choose one with the fewest
vertices, and then the fewest edges. Loops can be removed, since they
never affect existence of a nowhere-zero flow. The chosen graph $G$
is 5-regular and every edge contraction admits a nowhere-zero flow.
Here the two minimality conclusions must be justified together.

Use the same [Mader splitting theorem, stated by Király–Lau as
Theorem 2.3](https://cs.uwaterloo.ca/~lapchi/papers/ori.pdf), as above.
If a vertex has odd degree at least seven, split an admissible pair
there. Its new degree is still at least five; every cut that separates
two other vertices still has size at least five. The only remaining
cut to check isolates the split vertex, so the resulting graph is
5-edge-connected. Delete any new loops, recording them for lifting.
A flow on this graph lifts through the split pair, including a deleted
loop as a directed two-edge cycle. Thus this graph would be a
counterexample with the same number of vertices and fewer edges.

If a vertex has positive even degree, completely split it off instead.
During this procedure its remaining degree is even, and local edge
connectivity between all other vertices remains at least five. An
incident bridge would either separate two other vertices, contradicting
that connectivity, or isolate the split vertex, contradicting its
positive even degree after loops have been deleted. Consequently Mader's
theorem applies at every positive intermediate degree, including two.
The other vertices remain connected, and the final graph is
5-edge-connected on one fewer vertex. Any flow lifts along the split
pairs and recorded cycles, balancing the removed vertex. This again
contradicts minimality. Graphs on at most two vertices have a
nowhere-zero flow when 5-edge-connected, so the reduction has no
exception with too few other vertices. Every degree is therefore five.
Finally, contraction preserves 5-edge-connectivity; after removing
loops, its smaller vertex count proves the contraction assertion.

**One-hole orientation.** Fix $`e=uv`$. A flow on its contraction
lifts to nonzero values on every edge of $`H=G-e`$, conserving flow except
possibly at $u,v$, whose boundaries sum to zero. Edges that became
loops on contraction can be given arbitrary nonzero values. If the two
boundaries were nonzero, a nonzero value on $e$ would complete the flow
on $G$. They must therefore both vanish, giving a nowhere-zero flow
on $H$. This deletion property is standard for flow-critical graphs;
see [Li–Ma–Shi–Wang–Wu, Theorem 2.4(i)](https://www.lijiaao-dm-nk.com/pdf/pub/Jiaao27_3flow_critical_EJC22.pdf).

Orient each edge so its flow value is one. In this orientation of $H$,
the degree-four vertices $u,v$ have outdegree two; every other vertex
has outdegree one or four. Call these latter types $D_1,D_4$.
Neither $u$ nor $v$ reaches the other by a directed path in $H$:
reversing such a path and inserting $e$ in the opposite direction
would give outdegrees one and four at its endpoints and complete a
nowhere-zero flow on $G$.

**Protected fan bound.** Insert $e$ as $`u\to v`$. The only defects
are then $u$ of outdegree three and $v$ of outdegree two. There cannot
be three edge-disjoint directed paths from $u$ to any $D_1$ vertex
$p$. Such paths would use all three outgoing edges of $u$, including
$e$. Delete the initial edge $e$ from that path and reverse the
remaining three paths: two run from $u$ to $p$, and one from $v$ to
$p$. The resulting outdegrees at $`(u,v,p)`$ are $`(1,1,4)`$,
and all other outdegrees remain good. Dually, three edge-disjoint
paths from any $D_4$ vertex $q$ to $v$ would use all three incoming
edges of $v$, including $e$. Deleting that terminal edge and reversing
the paths gives outdegrees $`(q,v,u)=(1,4,4)`$. Thus both of these
local directed connectivities are at most two in every unrepairable
one-hole section.

**Protected two-path sets.** Return to the orientation of $H$, and put

```math
A_2=\{u\}\cup\{a\ne u:\text{there are two edge-disjoint directed }u\text{--}a\text{ paths in }H\},
\qquad
B_2=\{v\}\cup\{b\ne v:\text{there are two edge-disjoint directed }b\text{--}v\text{ paths in }H\}.
```

These sets are disjoint. Moreover, $`A_2\setminus\{u\}`$ consists
of $D_1$ vertices, since a $D_4$ vertex has only one incoming edge;
$`B_2\setminus\{v\}`$ consists of $D_4$ vertices by the dual
outdegree observation. There is **no edge of $H$ between $A_2$ and
$B_2$**.

To prove the last assertion, let $`a\in A_2,b\in B_2`$. An edge
$`a\to b`$ would give a directed $`u`$--$`v`$ walk, already excluded.
Suppose instead that $`h=b\to a`$ is an edge. Choose two
edge-disjoint paths $`P_1,P_2:u\to a`$ and two edge-disjoint
paths $`Q_1,Q_2:b\to v`$. If $a=u$ or $b=v$, use two empty
paths for that pair. No $P_i$ can share a vertex with a $Q_j$:
their prefixes and suffixes would give a directed $`u`$--$`v`$ walk.
Also $h$ lies on none of these paths. Thus all the edge reversals
below are compatible, even though paths within one pair may share
vertices.

Reverse all four paths, reverse $h$ to $`a\to b`$, and insert
$e$ as $`u\to v`$. When the four endpoints are distinct, their
new outdegrees are

```math
(d^+(u),d^+(v),d^+(a),d^+(b))=(1,4,4,1).
```

If $a=u$, the new outdegrees at $`(u,v,b)`$ are $`(4,4,1)`$;
if $b=v$, those at $`(u,v,a)`$ are $`(1,1,4)`$. The case of
both equalities would itself give a directed $`v`$--$`u`$ edge in $H$
and is already excluded. Internal vertices retain their outdegrees,
so each possible case completes a nowhere-zero flow on $G$, a
contradiction. In particular, $e$ is the only edge of $G$ between
$A_2$ and $B_2$.

The linkages give actual repairs when the displayed configurations
occur. They do not yet show that 5-edge-connectivity forces a
connector, a disjoint cover by small directed cuts, or a sequence of
hole changes with a strictly improving bounded potential. Reversing
directed cycles with the hole fixed cannot change these protected
sets: a shore's outgoing cut size is the sum of its vertex outdegrees
minus its internal edge count. Fixing every outdegree therefore fixes
every directed cut capacity and, by the directed path-cut theorem,
all local path connectivities. A global argument must move between
different outdegree sections, rather than only reverse cycles within
one section. The existence problem remains open.

## Review and finite controls

On November 29, 2026, the coordinating agent independently checked the
direct six-cut lemma, the four-odd-vertex orientation cases, the
terminal-capacity reduction, the selection proof when $U$ is submodular, and the
$K_6$ rounding example. The Mahler research agent independently checked
the original extension proof and supplied the direct six-cut proof;
the 3-flow agent checked that proof and its odd-group generalization.
These are written-proof agent reviews, not external peer review or
Lean verification. Priority for the supporting results remains
unestablished.

Later on November 29, 2026, the coordinating agent independently
reviewed the maximal-tight-set crossing reduction, including the
maximal-union contradiction, the exact residue identity, integrality of
the minimizer deficits, and the minimum-cut witness construction. That
audit found the argument valid. The augmentation step remains open.

A further review that day by the coordinating agent checked the
private-terminal cover argument giving the exchange triple and the
six-vertex multiplicity construction with all singleton and pair cut
inequalities. The splitting-off dependency is stated explicitly above;
the verifier checks finite reduced cores, not Mader's theorem.
The final audit also checked the repeated splitting operations, removal
and lifting of loops and trails, and preservation of all five original
root incidences.

The coordinating agent subsequently checked the six-cut chain proof,
including both possible values of $q$ and the consequences of
simplicity, and the deduction that balanced tight terminal sets form
a chain. The subsequent audit checked the minimum tight cover with
the largest balanced set included, the private-terminal choices, and
the layer pairing that makes the exchange satisfy every balanced
tight constraint. The targeted finite control below passed independently;
the remaining blocker classes are explicitly unresolved.

On November 29, 2026, the coordinating agent and the five-flow research
agent independently checked the simultaneous zero-residual and
balanced-blocker argument, including both first-union cases and the
private-terminal choices. The five-flow agent also independently ran
the finite checker successfully. The coordinating agent supplied the
residual-two single-swap argument above; the three-flow agent checked
its union/intersection closure and all-constraint feasibility proof.

Later that day, the coordinating agent independently checked the
residual-one complement decomposition and degree identity. The
five-flow agent then independently audited the full written section,
including the exact coefficient in the edge-submodularity identity,
the global-swap characterization, the minority-neighbor term in the
degree sum, and the zero-free corollary. The extended finite checker
passed independently. Neither review supplies a terminating
augmentation argument.

The coordinating agent and the five-flow research agent independently
reviewed the internal-swap normal form on November 29, 2026. Both
checked the exact-three reversal and its complementary source shore,
the root multiplicities and unmixed cases, and preservation of the
entire zero-shore family under a four-path swap. The five-flow agent
also reran the existing finite checker successfully. The remaining
mixed connectivity-one, two, and four case is unresolved; these are
internal proof reviews, not external refereeing or formal verification.

The coordinating agent and the five-flow research agent independently
audited the variational section on November 29, 2026. Both checked the
strict cycle-row rank inequalities, finite log-determinant normalization,
full affine-lattice minimum, cut thresholds, arbitrary packet energy
comparison, and the finite-field counting proof of the forest bound.
Both reviews passed. This is an analytic argument; the existing finite
checker was not extended to certify it. Its unrooted scope and the
unresolved larger cut inequalities remain explicit.

On November 29, 2026, the coordinating agent and the five-flow research
agent independently reviewed the protected one-hole repairs, including
the cross-family path disjointness and the cases with empty paths.
The section records a written argument, with no new finite census or
Lean verification. Its minimal-counterexample reduction uses the
explicitly cited Mader theorem; the global repair step remains open.

```sh
python3 research/tutte-three-flow/five_port_extension.py
```

[The checker](five_port_extension.py) compares exact tensor contraction
with exhaustive orientation counts on a four-vertex core and a
five-vertex graph with a nontrivial five-cut, with the prescribed vertex
on either side. It verifies all ten boundary assignments, exhibits a
case where two of the three sign choices are blocked, and checks the
$K_6$ rounding defect and its four feasible sign sections. Two six-vertex
controls, $K_6$ and a degree-preserving switch creating two doubled
edges, exercise all three branches of the constructive section proof.
For every minority edge the checker verifies all residual cut
inequalities and independently contracts the prescribed divergence
section. It also checks the exchange triple and successful augmentation
on $K_6$. These finite controls do not replace the general proofs above
or establish a universal augmentation rule.
For the same partial $K_6$ choice, the checker also verifies every
terminal outside all residual-zero and residual-one sets, its minimum
tight set $S_v$, and every permitted single swap: six swaps in total.

A twelve-vertex control joins two copies of $K_6$ minus a perfect
matching by the corresponding six-edge matching. Exhaustive cuts verify
the simple essential-core hypotheses. With root zero, minority neighbor
six, and $`P=\{1,2,6,7,9\}`$, the unique balanced tight terminal
set is $`B_*=\{6,7,8,9,10,11\}`$. The partial choice is maximal.
The witness $`Y=\{1,3,6,7,9\}`$ permits the paired exchange
$`p=9,u=10,v=3`$. The checker verifies all terminal inequalities for
the augmented set and independently contracts its prescribed section,
whose value is exactly one. This exercises a nonempty balanced blocker;
it does not establish the unresolved general exchange implication.
In the same control, the union of all zero-residual sets is the
nontrivial five-terminal set $`Z_0=P`$. Both added terminals of the
displayed exchange lie outside it. The checker tests every
zero-residual constraint on the augmented set, so this also exercises
the simultaneous reduction without adding a separate graph census.
The same graph also exercises the residual-one decomposition. For
$v=8$, its minimum region is $`R=\{1,2,6,7,8,9\}`$, the maximal
pieces are $`\{9\}`$ and $`\{1,2\}`$, and $`Q=\{6,7,8\}`$.
For $v=10,11$, the region is $`R=\{6,7,9,v\}`$, its sole piece
is $`\{7\}`$, and $`Q=\{6,9,v\}`$. The checker tests the
piece identities, the degree identity, and every candidate swap in
each region against all terminal constraints.
