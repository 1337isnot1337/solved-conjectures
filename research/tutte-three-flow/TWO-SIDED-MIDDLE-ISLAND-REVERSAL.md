# A whole-island reversal between both extremal negative shores

**Reviewed partial research, 2026-12-01.** This extends TI's uniform island
elimination from a boundary wholly in C to a boundary in BOTH R and C.
The entire internal region may have arbitrary order and color mixture.
The exact three-incidence boundary premise is retained and is not forced.

## 1. The original class, exact endpoint degrees and cardinality

Use the [original conditional seven-owner source](SEVEN-OWNER-BOUNDARY-RESPONSE.md#1-exact-source-data)
and the [complete weak class and extremal-shore inequalities](UNIT-DEFECT-BOUNDARY-BISECTION.md#1-exact-orientation-demands-and-a-weak-witness).
Write $`d_A=1+3\mathbf1_A-\mathbf1_N`$ and $`\rho_A(Y)=d_A(Y)-e(Y)`$.
The negative family has intersection R, union W, exterior C=V minus W,
and middle Z=W minus R. Put S=A and U=V minus A. Use precisely
[TI's refined minimum and prescribed-error orientation](TIGHT-MIDDLE-ISLAND-REVERSAL.md#1-the-same-minimum-class-and-the-exact-boundary-hypothesis),
with the [same full-class potential](EXCESS-CORE-CUBIC-EXCHANGE.md#1-the-full-weak-class-and-the-move):

```math
(\Psi(A),|Z(A)|),\qquad
E(A)=m(A)+|M\cap S|+|N\cap U|,\qquad \Psi(A)=E(A)+2|Z(A)|.
```

The [original upstream gates](PROPER-SEVEN-PATH-ELIMINATION.md#8-exact-consequence-and-the-upstream-implication-gates)
remain. No new objective or monochromatic R/C hypothesis is imposed. Choose
p in R and q in C; TI2's direct capacity proof supplies an orientation
D with outdegrees $`d_A+\mathbf1_p-\mathbf1_q`$. R is exactly the set reached from p,
C exactly the set that can reach q, and W and R are D-closed.

Suppose nonempty X subset Z has no owner and its full boundary lies
in R union C. Let P subset R and Q subset C be its touched endpoints.
Assume

```math
e(v,X)=3\quad(v\in P\cup Q).\tag{TS1}
```

All edges are original physical edges. R and C are disjoint, as are
P and Q. Either P or Q may be empty, but not both. The source graph
is connected, and X avoids the nonempty R and C.

The minimal-R inequality $`\deg_R(v)\ge d_A(v)+1`$ implies that every R
boundary vertex is unselected and its exterior degree is at most
$`3-\mathbf1_M(v)`$. Therefore P subset U, P avoids M, all its exterior edges
are its three X edges, and

```math
\deg_R(v)=2-\mathbf1_N(v)\quad(v\in P).
```

The maximal-W inequality gives Q subset S, Q avoids N, all its
exterior-to-C edges are its three X edges, and

```math
\deg_C(v)=2-\mathbf1_M(v)\quad(v\in Q).\tag{TS2}
```

Thus all other neighbors of P lie in R and all other neighbors of Q
lie in C. In particular no P--Q edge is hidden in the later counts.

Every R--X edge is directed X->R, and every C--X edge C->X. Since
X avoids p,q and the owners,

```math
\begin{gathered}
e(X)=|U\cap X|+4|S\cap X|-3|P|,
\\ \delta(X)=3(|U\cap X|-|S\cap X|)+6|P|=3(|P|+|Q|).
\end{gathered}
```

Consequently

```math
|U\cap X|-|S\cap X|=|Q|-|P|.\tag{TS3}
```

This is the balance identity needed to change the partition; neither
the number nor the orientations of internal X edges are discarded.

## 2. Full reversal and the possible immediate repair

Put

```math
A'=[(A\mathbin{\triangle}X)\cup P]\setminus Q.
```

TS3 gives |A'|=|A|. Reverse EVERY original edge having at least one
endpoint in X, and leave every other orientation unchanged. At X
the outdegree becomes $`5-d_A`$, exactly its flipped target. At P the
actual and target outdegrees both increase by three; at Q they both decrease by three.
All other vertices are unchanged. Thus the resulting orientation D'
has

```math
d_{D'}=d_{A'}+\mathbf1_p-\mathbf1_q.\tag{TS4}
```

This proves A' weak. The original graph, degrees and forbidden beta_M
remain identical. The error vertices may belong to P or Q: both their
target and actual outdegree change by the same three, so the original
unit error is preserved. No endpoint error is excluded by assumption.

If D' has a directed p-to-q path, reverse that path. The resulting
orientation has exactly d_A' everywhere, realizing the missing beta_M.
This is impossible in the original source. Hence no such path exists.

Let X_R be the X endpoints of R--X edges and X_C the X endpoints of
C--X edges. In old D[X], define

```math
L=\{x\in X:x\text{ reaches }X_R\},\qquad
J=\{x\in X:x\text{ is reached from }X_C\}.
```

Reachability includes paths of length zero; an empty seed set gives
an empty reachable set. If L intersect J were nonempty, there would
be an old D[X] path from X_C to X_R. After reversal this, together
with the new R->X and X->C edges, gives a D' path from R to C and
hence from p to q. Therefore

```math
L\cap J=\varnothing.\tag{TS5}
```

The proof has not assumed this separation: the alternative is already
a literal repairing orientation on the unchanged original graph.

## 3. The complete old and new negative families

Let B0 be the old negative shores disjoint from X. It is nonempty
because it contains R. Its intersection is R and its union is W minus X.
Indeed W minus X is D-closed: its only possible X neighbors lie in R,
and all old edges between X and R point into R. It contains p and
avoids q, hence is negative.

Any old negative shore contains R, avoids C and has the form B union T
with B subset W minus X and T subset X. Since the only X neighbors
in B are in R and those outside W are in C, its closure condition is
exactly the closure of B outside X and of T within old D[X]. Thus

```math
\mathcal B(A)=\{B\cup T:B\in\mathcal B_0,\ T\subseteq X,\ \mathop{\rm out}_{D[X]}(T)=0\}.\tag{TS6}
```

Every new negative shore still contains old R and avoids old C,
because their induced orientations are unchanged and the old paths
from p and to q remain. Its outside part again belongs to B0: old
and new outside-X orientations coincide, and that part has no old
outgoing edge toward X. For its inside part T, the reversed internal
orientation requires $`\mathop{\rm in}_{D[X]}(T)=0`$. All R-boundary X endpoints must
be included, or a new R->X edge would leave the shore. All C-boundary
X endpoints must be excluded, or a new X->C edge would leave it.
These are the complete conditions:

```math
\mathcal B(A')=\{B\cup T:B\in\mathcal B_0,\ T\subseteq X,
\mathop{\rm in}_{D[X]}(T)=0,\ X_R\subseteq T,\ T\cap X_C=\varnothing\}.\tag{TS7}
```

They account for every old and every new negative shore, including
internal regions with no individual rooted routing certificate.

The smallest predecessor-closed T containing X_R is L. The largest
predecessor-closed T avoiding X_C is X minus J. By TS5 both are
permitted in TS7. Consequently the extremal shores change exactly by

```math
R'=R\cup L,\qquad C'=C\cup J,\qquad
W'=W\setminus J,\qquad Z'=Z\setminus(L\cup J).\tag{TS8}
```

There is no lost part of old R or old C. Neither L nor J is silently
replaced by all of X. Original source pieces outside these reachable
sets remain in the middle with their exact family conditions.

## 4. The full owner-aware energy identity

Write

```math
\begin{gathered}
n_P=|N\cap P|,\qquad m_Q=|M\cap Q|,
\\ z=e(P,(U\cap R)\setminus P),\qquad
 y=e(Q,(S\cap C)\setminus Q).
\end{gathered}
```

Every edge internal to X or crossing from X to P or Q has both
endpoints recolored and retains its monochromatic status. The same
is true for edges internal to P or Q. TS2 says there are no other
affected edges except P--(R minus P) and Q--(C minus Q).

The number of P--(R minus P) edges is $`2|P|-n_P-2e(P)`$. Exactly z were
monochromatic. Since P was unselected, their monochromatic change is
that total minus $`2z`$. The owner change on P is $`-n_P`$. Similarly the Q
edge total is $`2|Q|-m_Q-2e(Q)`$, exactly y were monochromatic, and the
owner change is $`-m_Q`$. Thus

```math
E(A')-E(A)=2\bigl(|P|+|Q|-n_P-m_Q-e(P)-e(Q)-z-y\bigr).\tag{TS9}
```

This counts all internal same-color corrections and both possible
owner types, including owners chosen as error vertices.

The set L has NO incoming old D edge. There is no incoming edge from
X minus L by backward reachability. No C edge meets L, by TS5; all
other external edges point from L to R. All R cut endpoints lie in L.
Since L is owner-free and avoids p,q,

```math
\delta(L)=3(|S\cap L|-|U\cap L|)=3|P|+e(L,X\setminus L).
```

Similarly J is old D-closed, no R edge meets J, and all C cut
endpoints lie in J. Therefore

```math
\delta(J)=3(|U\cap J|-|S\cap J|)=3|Q|+e(J,X\setminus J).
```

These identities remain true when P,L or Q,J is empty. In particular
both internal crossing counts displayed are multiples of three, and

```math
\begin{gathered}
|L|=|P|+2|U\cap L|+\tfrac13e(L,X\setminus L),
\\ |J|=|Q|+2|S\cap J|+\tfrac13e(J,X\setminus J).
\end{gathered}\tag{TS10}
```

Combining TS8--TS10 gives the exact potential change

```math
\begin{aligned}
\Psi(A')-\Psi(A)
 &=-4|U\cap L|-4|S\cap J|
 \\ &\quad-\tfrac23\bigl[e(L,X\setminus L)+e(J,X\setminus J)\bigr]
 \\ &\quad-2\bigl[n_P+m_Q+e(P)+e(Q)+z+y\bigr]\le0.
\end{aligned}\tag{TS11}
```

An edge between L and J is correctly counted in BOTH crossing terms;
the formula comes from the sum |L|+|J| and does not claim disjoint cut
edge sets. The vertex sets themselves are disjoint by TS5.

The middle loses $`|L|+|J|\ge|P|+|Q|>0`$ vertices. Therefore TS11 contradicts
the same lexicographic minimum, even if its energy difference is zero.
No change of the coefficient two in Psi, and no new weighted objective,
has been used. This proves the uniform exclusion under TS1.

## 5. The global incidence obstruction now includes R attachments

At the refined minimum, no nonempty owner-free X subset Z whose entire
physical boundary lies in R union C can have three incidences at every
touched boundary vertex. Equivalently EVERY nonempty union of owner-free
connected components of Gamma[Z] has a touched vertex in R union C with
one or two incidences. The original minimal/maximal-shore inequalities
bound each such boundary degree by three.

This extends TI to middle islands with R attachments. All internal
Hall selection and source-root routing assumptions have been removed
for this whole-shore move. A subset with an owner, a boundary to an
omitted middle component, or nontriple boundary degrees is not covered.
No existence of a violating union, number/size bound or finite core is
claimed. The incidence defect bookkeeping on two sides is signed:
$`\delta_C(X)-\delta_R(X)`$ is divisible by three. One must not import the
strictly positive multiple-of-three defect mass from the separate
one-sided floating-cluster calculation to this new two-sided setting.

The [middle-first continuation](MIDDLE-FIRST-RETAINED-TRANSFER.md)
uses a separate minimum that prioritizes the number of middle vertices.
It retains rooted packet returns without a monochromatic-core premise
and excludes a directed one-to-one transfer through an island with two
residual single incidences. The remaining obstruction is an exact tight
internal separator; the earlier potential-only restrictions are not
transferred to that new minimum.

## Written-proof review and remaining scope

The author, coordinating reviewer and five-flow reviewer each read the
complete TS1–TS11 draft at SHA-256
`172ed0c5e673defa8c2a217f771f8d59691ff3d5e55bc8714b7b1f26574de233`
and passed. The author and five-flow reviewer used the actual saved
UB, TI and ECX demands, shore inequalities, prescribed-error orientation
and potential conventions. The coordinating reviewer checked the whole
new proof against those retained interfaces without claiming a fresh
complete audit of every older dependency. All three checked both full
negative-family factorizations, the possible literal repair, unchanged
error locations, owner corrections and the twice-counted crossing edge.

This integration preserves the complete proof and adds mathematical
typesetting and durable dependency links. The author, coordinating
reviewer and five-flow reviewer each read the entire saved proof and
both navigation diffs and passed. The exact three file hashes, five
local proof targets, scoped Markdown, repair idempotence, control bytes,
EOF and whitespace were checked. The separate IC relocation draft is not
part of this package. No new external theorem, numerical experiment or
Lean formalization is claimed. The one/two-incidence boundary cases,
existence of a violating island union and original-order bound remain
open.
