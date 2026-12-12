# Reversing a tight middle island without an internal routing hypothesis

**Reviewed partial research, 2026-12-01.** The new move changes the
weak partition on an entire physical shore. It needs no internal Hall
selection, acyclic support or rooted path from every island vertex.
Its exact boundary condition remains an explicit hypothesis.

The [two-sided extension](TWO-SIDED-MIDDLE-ISLAND-REVERSAL.md) removes
the requirement that the island boundary lie only in C. At the same
refined minimum, it excludes every owner-free middle region whose full
boundary lies in R union C with exactly three incidences at each touched
vertex. Its complete family calculation retains both enlarged extremal
shores; the one/two-incidence interface and order bound remain open.

## 1. The same minimum class and the exact boundary hypothesis

Use the [original conditional seven-owner source](SEVEN-OWNER-BOUNDARY-RESPONSE.md#1-exact-source-data)
and its absent boundary. Keep the
[complete weak class and extremal-shore inequalities](UNIT-DEFECT-BOUNDARY-BISECTION.md#1-exact-orientation-demands-and-a-weak-witness),
UB1–UB6, and the [full-class potential](EXCESS-CORE-CUBIC-EXCHANGE.md#1-the-full-weak-class-and-the-move).
The [original upstream gates](PROPER-SEVEN-PATH-ELIMINATION.md#8-exact-consequence-and-the-upstream-implication-gates)
remain unchanged.

```math
\begin{gathered}
d_A(v)=1+3\mathbf1_A(v)-\mathbf1_N(v),\qquad
\rho_A(Y)=d_A(Y)-e(Y)\ge-1,
\\ E(A)=m(A)+|M\cap A|+|N\setminus A|,
\qquad \Psi(A)=E(A)+2|Z(A)|.
\end{gathered}
```

Write S=A, U=V minus A. The original negative family has intersection
R, union W, common exterior C=V minus W, and middle Z=W minus R.
For this theorem choose A lexicographically minimizing

```math
(\Psi(A),|Z(A)|).\tag{TI1}
```

over the SAME entire finite weak class. This is a refinement of the
previous Psi minimum, not TM's different monochromatic-edge minimum.
Every earlier contradiction giving a strict Psi decrease still applies.
Any extra already imposed structural hypothesis on this selected source
must be stated separately; none beyond the original weak class is needed
for the new comparison. The candidate A' below belongs to that same class.

Choose p in R and q in C and an actual orientation D with outdegrees

```math
d_D=d_A+\mathbf1_p-\mathbf1_q.
```

Here is the capacity check without a monochromatic-core premise. Every
shore Y needs $`\rho_A(Y)+\mathbf1_{p\in Y}-\mathbf1_{q\in Y}\ge0`$. The only non-immediate
case is p outside Y and q inside Y. Uncrossing Y with R gives
```math
\rho_A(Y)-1=\rho_A(Y\cap R)+\rho_A(Y\cup R)+e(Y\setminus R,R\setminus Y)\ge0.
```
The intersection is a proper subset of R and the union contains q.
Thus $`\rho_A(Y)\ge1`$ in that case. In the other three cases the inequality
follows because all negative shores contain p and avoid q. Total
capacity is the number of edges, so UB's integral edge-capacity criterion
supplies D. This is the same prescribed-error mechanism used in OF.

The D-reachable set from p is exactly R,
and the vertices that can reach q are exactly C: a negative shore is
precisely a D-closed set containing p and avoiding q; intersections and
unions give these two reachability descriptions. In particular W and R
are D-closed.                                                       (TI2)

Suppose X is a nonempty owner-free subset of Z, so X avoids M union N,
whose ENTIRE physical boundary has its other endpoint in C. Let Q be
the set of its boundary neighbors. Suppose every v in Q has exactly
three physical edges to X, with multiplicity retained:

```math
\delta(X)\subseteq E(X,C),\qquad Q=N_\Gamma(X)\setminus X,
\qquad e(v,X)=3\quad(v\in Q).\tag{TI3}
```

This includes any union of owner-free components of Gamma[Z] with no
edge to R, if the displayed three-edge condition holds. It does not
assert that an arbitrary tight shore satisfies TI3.

The maximal-negative-shore inequality says, for v in C touching W,

```math
v\in S,\qquad e(v,W)\le d_A(v)-1=3-\mathbf1_N(v).
```

Thus Q subset S, Q avoids N, and EVERY edge from Q to W is one of its
three edges to X. All other neighbors of Q lie in C. Since degree is
five except at the seven owners,

```math
\deg_C(v)=2-\mathbf1_M(v)\quad(v\in Q).\tag{TI4}
```

All X--Q edges point from Q to X because W is D-closed. Consequently
X itself is D-closed, rho_A(X)=0, and every original edge incident with
X is still present. As X is owner-free and avoids p,q,

```math
e(X)=|U\cap X|+4|S\cap X|,\qquad
\delta(X)=3(|U\cap X|-|S\cap X|)=3|Q|.
```

In particular $`|U\cap X|-|S\cap X|=|Q|`$. Q is nonempty by
connectedness of Gamma and the fact X avoids the nonempty R,C.     (TI5)

## 2. A full-shore reversal stays in the weak class

Set

```math
A'=(A\mathbin{\triangle}X)\setminus Q.
```

TI5 proves |A'|=|A|. Reverse EVERY physical edge with at least one
endpoint in X, including every internal X edge and its full cut.
Leave all other oriented edges unchanged, obtaining D'. At x in X,

```math
d_{D'}(x)=5-d_D(x)=d_{A'}(x).
```

At v in Q, exactly the three old outgoing cut edges have reversed,
so $`d_{D'}(v)=d_D(v)-3`$. Since v was selected, $`d_{A'}(v)=d_A(v)-3`$.
Every other vertex is unchanged. Therefore

```math
d_{D'}=d_{A'}+\mathbf1_p-\mathbf1_q.\tag{TI6}
```

This proves all weak inequalities for A' at once. The error locations
have not moved. The vertex p lies in R and is untouched. The vertex q
lies outside X; it MAY belong to Q. In that event its old negative
unit error is still the same -1 after its target and actual outdegrees
both decrease by three. Three old outgoing edges guarantee that the
new outdegree is nonnegative. There is no implicit q-avoidance premise
borrowed from QM's different rooted-packet construction.

The graph, owner degrees and beta_M are unchanged. No contraction,
ordinary graph return, or transfer of criticality to a new graph is
used. The original absent boundary and all upstream gates remain the
same. In particular this is an admissible A-changing operation in TI1.

## 3. The entire old and new negative families

Put

```math
\mathcal B_0=\{B\in\mathcal B(A):B\cap X=\varnothing\}.
```

This family is nonempty because R belongs to it. Its intersection is R
and its union is W minus X: there are no edges between X and W minus X,
rho_A(X)=0 and rho_A(W)=-1, so W minus X itself is negative.

Every old negative shore avoids C. It therefore splits into disjoint
parts B outside X and Y inside X with no edge between them. By the
orientation description in TI2, it is negative precisely when B is
in B0 and Y is D-closed. Conversely every such union is negative:

```math
\mathcal B(A)=\{B\cup Y:B\in\mathcal B_0,\ Y\subseteq X,\ \mathop{\rm out}_D(Y)=0\}.\tag{TI7}
```

All induced edges in C are unchanged, so every old C vertex still has
its D' path to q wholly inside C. Such an old path cannot enter W,
which was D-closed. All induced edges in R are unchanged,
and every vertex of R is still reached from p. No incident R edge was
changed, since the boundary of X is in C. Thus every new negative shore
contains R and avoids C. It too splits as B union Y with B outside X
and Y inside X, with no physical edge between these two parts.

The D' incidences of B are unchanged, because B avoids both X and C.
At Y every incident edge was reversed. Hence the exact new family is

```math
\mathcal B(A')=\{B\cup Y:B\in\mathcal B_0,\ Y\subseteq X,\ \mathop{\rm in}_D(Y)=0\}.\tag{TI8}
```

where $`\mathop{\rm in}_D(Y)=0`$ means NO original D edge enters Y from its full
complement in Gamma. It is not merely an internal-X condition. This
retains every new negative shore, not only one extremal witness.

Let J be the vertices of X reachable in D[X] from the X endpoints of
its physical boundary, and put I=X minus J. The set I has no incoming
D edge: it avoids the boundary endpoints, and no edge goes from J to I
by forward reachability. Conversely any $`Y\subseteq X`$ with $`\mathop{\rm in}_D(Y)=0`$
is contained in I, since no path from a boundary endpoint can enter it.
Thus I is the largest such Y. Since the empty Y is also permitted,
TI8 proves the exact extremal changes

```math
R'=R,\qquad W'=W\setminus J,\qquad C'=C\cup J,\qquad Z'=Z\setminus J.\tag{TI9}
```

The set J is nonempty. No assertion says I is empty: old source regions
inside X can remain in the middle. The reversal absorbs precisely the
forward-reachable part J, with all internal Hall obstructions retained
in the family formula rather than assumed away.

## 4. Exact physical energy and the strict lexicographic descent

All endpoints of edges internal to X or between X and Q have changed
color, so their monochromatic status is unchanged. Edges internal to Q
also have both colors changed. The only color-status changes are the
edges from Q to C minus Q. Put

```math
m_Q=|M\cap Q|,\qquad y=e(Q,(S\cap C)\setminus Q).
```

The Q--(U intersect C) edges become monochromatic and the y edges cease
to be monochromatic. TI4 gives

```math
e(Q,U\cap C)+y=2|Q|-m_Q-2e(Q).
```

The owner part of E changes by -m_Q, because X has no owners and Q has
no minority owner. Consequently the FULL exact energy change is

```math
E(A')-E(A)=2(|Q|-m_Q-e(Q)-y).\tag{TI10}
```

No same-color internal edge or owner contribution was omitted.

The set J is D-closed: paths cannot leave J into I, and the entire X
cut was originally incoming. Every boundary edge of X ends in J, so

```math
\delta(J)=3|Q|+e(I,J).
```

Every vertex of J is owner-free, has original degree five and has the
original target outdegree. Its exact D-closed degree identity is

```math
3(|U\cap J|-|S\cap J|)=3|Q|+e(I,J).
```

Thus e(I,J) is a multiple of three and

```math
|J|=|Q|+2|S\cap J|+e(I,J)/3.
```

Combining this with TI9--TI10 gives

```math
\Psi(A')-\Psi(A)=-4|S\cap J|-\frac23e(I,J)-2\bigl(m_Q+e(Q)+y\bigr)\le0.\tag{TI11}
```

But $`|Z'|=|Z|-|J|<|Z|`$. This contradicts the lexicographic minimum TI1.
The equality case in TI11 is fully permitted by the proof; it is the
reason for the explicit secondary minimum. In that case J is entirely
unselected, e(I,J)=0, Q has no majority owner or internal edge, and
every Q neighbor in C is unselected. No unsupported strict-Psi claim
has replaced the lexicographic comparison.

## 5. A global terminal certificate, with its exact limit

At TI1 there is no nonempty owner-free X in the middle whose entire
boundary is in C and for which every touched C vertex has exactly
three X incidences. This excludes arbitrary-size internal regions;
their color mixture, cycles, original rootless pieces and internal
Hall obstructions need no case enumeration or separate orientation
selection. The graph and all seven owner incidences remain fixed.

Equivalently, for EVERY nonempty union X of owner-free components of
Gamma[Z] that have no edge to R, there is a boundary vertex v in C
with

```math
e(v,X)\in\{1,2\}.\tag{TI12}
```

The upper bound three is the original maximal-shore inequality.
This is a simultaneous physical boundary obstruction for all such
component unions, not merely a condition on each component separately.
An island containing an owner, a middle region with a boundary edge
to R, or the residual one/two-incidence interface is not covered.
Neither a bound on the number/size of such regions nor a finite core
or full three-flow conclusion follows here. Boundary criticality is
not presumed to remove the remaining one/two demands automatically.

## Written-proof review and remaining scope

The author and coordinating reviewer read the complete TI1–TI12 draft
at SHA-256
`9ef8ee2e18c7fc305fd7e44f1612a31ddfad6b15b1a343db001a07c8e2d7ee7c`
and passed its capacity argument, whole-family factorization, error
positions and full potential calculation. The five-flow reviewer also
read every draft section and reopened the actual UB1–UB6 and ECX1–ECX2
dependencies before passing. The author separately reopened those
dependencies and the prescribed-error orientation characterization.
The coordinating reviewer did not repeat the full older dependency
proofs during this draft audit. No stronger source review is claimed.

This integration preserves the complete reviewed proof and adds durable
dependency links and mathematical typesetting. The author, coordinating
reviewer and five-flow reviewer read the complete saved proof and both
navigation diffs and passed. Both navigation statements were then checked
with the precise exclusion-at-the-refined-minimum wording. The four local
proof targets, exact hashes and scoped documentation checks passed. The optional
orientation-independent residual addendum remains outside this package.
No computation, new external theorem or Lean formalization is claimed.
The boundary condition is not forced, and the remaining one/two-incidence
interface and graph-order problem remain open.
