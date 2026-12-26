# Middle-first minimization and a retained island transfer

**Reviewed partial research, December 1, 2026.** Prioritizing the size of
the extremal middle gives a physical return for rooted packets even when
the original negative core is not monochromatic. At this new minimum,
an owner-free island with one residual incidence on each side cannot
carry a directed transfer between those two ports: reversing the other
island edges would strictly shrink the middle. The exact remaining
obstruction is an internal tight shore separating the ports.

This changes the order of optimization in the same original weak class.
It does not transfer properties proved only at a minimum of the earlier
potential. Every physical incidence, owner and original boundary remains;
no path existence or graph-order bound is asserted.

## 1. The same finite weak class, with a different primary objective

Keep the [conditional seven-owner source](SEVEN-OWNER-BOUNDARY-RESPONSE.md#1-exact-source-data)
and its absent $`\beta_M`$:
owner sets M,N have sizes five and two and degree four, all other degrees
are five, Gamma is simple and four-edge-connected. The last assertion
is the [actual EC2–EC3 cut consequence](GAMMA-BOUNDARY-RIGIDITY.md#7-the-strengthened-cut-profile),
not an assumption about a compressed graph. Use the [original full weak class](UNIT-DEFECT-BOUNDARY-BISECTION.md#1-exact-orientation-demands-and-a-weak-witness)

```math
\begin{gathered}
\mathcal U=\{A:|A|=(|V|-1)/2,\ \rho_A(Y)\ge-1\text{ for every }Y\},
\\ d_A=1+3\mathbf1_A-\mathbf1_N,\qquad \rho_A(Y)=d_A(Y)-e(Y).
\end{gathered}
```

Every member has a nonempty negative family B(A), or it would orient
the missing boundary. Let R=intersection B(A), W=union B(A),
C=V minus W, and Z=W minus R. Select A lexicographically minimizing

```math
(|Z(A)|,\Psi(A)),\qquad
\Psi=m+|M\cap A|+|N\setminus A|+2|Z|.\tag{MF1}
```

The [original upstream gates](PROPER-SEVEN-PATH-ELIMINATION.md#8-exact-consequence-and-the-upstream-implication-gates) remain. Only the first coordinate will be used. This is a finite nonempty
choice in the SAME weak class, but changes the order of optimization.
In particular a standalone Psi-decreasing move that increases |Z|
is not excluded by MF1. No TM minimum or monochromatic R/C hypothesis
is transferred.

Put S=A,U=V minus A. The [actual TI2 capacity proof](TIGHT-MIDDLE-ISLAND-REVERSAL.md#1-the-same-minimum-class-and-the-exact-boundary-hypothesis), valid without a
monochromatic-core premise, supplies for ANY p in R,q in C an orientation

```math
d_D=d_A+\mathbf1_p-\mathbf1_q.\tag{MF2}
```

Its negative shores are exactly its closed sets containing p and
avoiding q. Thus $`R=\mathop{\rm reach}_D(p)`$, $`C=\mathop{\rm anc}_D(q)`$, and R,W are D-closed.
The UB extremal inequalities remain unchanged: every boundary vertex
of R lies in U and has at most $`3-\mathbf1_M`$ exterior incidences; every C vertex
touching W lies in S and has at most $`3-\mathbf1_N`$ incidences outside C.

## 2. Rooted physical packets still have a strict return

Here is the precise replacement for importing an old Psi payment.
Let P_R be a nonempty subset of eligible R vertices, where eligible
means exactly three original exterior incidences. Such vertices are
in U and avoid M. Let P_U be ordinary unselected vertices outside R,
let Q be selected vertices outside R, and let T be relays outside R.
All these sets are disjoint, and q belongs to none of them. Allow p
in P_R. Suppose a physical subgraph J, with old orientation D and
$`V(J)=P_R\cup P_U\cup Q\cup T`$, uses:

* exactly the three exterior edges at every P_R vertex, no internal R edge;
* all five physical edges at every P_U vertex, giving divergence -3;
* divergence +3 at Q;
* exactly one incoming and one outgoing edge at T;
* a directed J path from every support vertex to an active P_R root.

P_U has four incoming and one outgoing edge in D. Integer divergence
summation gives $`|Q|=|P_R|+|P_U|`$. Reverse J and flip $`P=P_R\cup P_U`$
against Q. The new demand identity is

```math
d_{D_1}=d_{A_1}+\mathbf1_p-\mathbf1_q,\qquad A_1=(A\setminus Q)\cup P.\tag{MF3}
```

It proves weak membership and preserves cardinality. All D[R] edges
were untouched. Reversed rooted paths therefore make every J vertex
reachable from old R. Any new negative shore contains $`R\cup V(J)`$.
On that shore the changed demands sum to zero, so it was old negative.
Conversely every old negative shore containing V(J) has unchanged
residual and is new negative. Consequently

```math
\begin{gathered}
\mathcal B(A_1)=\{B\in\mathcal B(A):V(J)\subseteq B\},
\\ R_1\supseteq R\cup V(J),\qquad W_1\subseteq W,
\\ |Z_1|\le|Z|-|P_U|-|Q|-|T|\lt|Z|.
\end{gathered}\tag{MF4}
```

The nonempty new family also proves that every support vertex outside
R was in old Z. This is a conclusion, not an extra hidden restriction.
MF4 contradicts MF1. The whole argument used no colors of internal R
neighbors and no monochromatic-edge cost calculation.

Thus a physically constructed balanced-support or rooted-cycle witness
retains its contradiction whenever the displayed packet hypotheses
are verified at this new source. This sentence transfers
only the displayed physical return, not every old statement's setup.
In particular the seven-exception/eight-path counts requiring $`R\subseteq U`$,
and all independent Psi inequalities, must not be imported. The selected
indegree profiles, disjoint basin/port constructions and signed group-
algebra arguments can be reapplied only with their literal hypotheses.
The same observation applies directly to a whole-island reversal whose
complete family calculation strictly enlarges R or C while preserving
both old cores. It does not identify the two optimization orders.

## 3. One retained path makes an exact weak-class island move

Suppose X is nonempty and connected in Gamma[X], is contained in Z,
and has no owner. Its ENTIRE physical boundary lies in R union C.
Let P subset R and Q subset C have three X incidences each. Apart from
these, there are exactly two boundary vertices a in R minus P and
b in C minus Q, each with exactly one X incidence. Name these edges
ax and by, with x,y in X (possibly x=y). There is no other boundary.

Thus

```math
\delta(X)=3(|P|+|Q|)+2,\qquad e(a,X)=e(b,X)=1.\tag{MF5}
```

Four-edge-connectivity implies $`|P|+|Q|>0`$. The extremal inequalities
give a,P subset U, b,Q subset S, P avoids M, Q avoids N. Every
exterior R incidence at P is one of its three X edges, and every
exterior C incidence at Q is one of its three X edges. In particular
all other P neighbors lie in R and all other Q neighbors lie in C.

Choose p=a,q=b in MF2. Every X--R edge points into R and every C--X
edge points into X. Degree summation on owner-free X gives

```math
|U\cap X|-|S\cap X|=|Q|-|P|.\tag{MF6}
```

Suppose D[X] contains a directed y-to-x path. Take one with no repeated
vertex; if x=y use the path of length zero. Together with b->y and
x->a it forms a simple physical b-to-a path pi whose internal vertices
all lie in X.

Set $`A_1=((A\mathbin{\triangle}X)\cup P)\setminus Q`$. Reverse EVERY
physical edge incident with X except the edges of pi. In particular
all pi edges retain their original directions. At an internal pi
vertex exactly one incoming and one outgoing edge were excepted, so
its resulting outdegree is still $`5-d_A`$, the flipped target. Every
other X vertex also has this outdegree. At P and Q the outdegrees
and targets change by +3 and -3 respectively. The sole X edge at
a,b is unchanged, and neither a nor b is recolored. Thus

```math
|A_1|=|A|,\qquad d_{D_1}=d_{A_1}+\mathbf1_a-\mathbf1_b.\tag{MF7}
```

This remains true for owner endpoints a,b or owners in P,Q; the
fixed $`-\mathbf1_N`$ terms and both unit errors were retained. It proves A1
weak. A D1 path from a to b would repair both errors and realize
beta_M; therefore none exists.

## 4. Every new negative shore and the strict middle loss

Let B0 be the old negative shores disjoint from X. It contains R,
has intersection R and union W minus X, because W minus X is old
D-closed. All outside-X orientations are unchanged. Let $`H=D_1[X]`$,
let X_P be all X endpoints of P--X edges and X_Q all X endpoints
of Q--X edges. Define

```math
L=\mathop{\rm reach}_H(X_P),\qquad J=\mathop{\rm anc}_H(X_Q).\tag{MF8}
```

Empty seed sets give empty sets. An intersection $`L\cap J`$
would give a D1 path from R to C, hence from a to b. Thus L,J are
disjoint.

Every new negative shore contains old R and avoids old C: the
induced orientations and their old root/ancestor paths are unchanged.
Its outside part belongs to B0. Its inside part T must be H-closed,
contain X_P, and avoid X_Q. These are also sufficient. The retained
low edge x->a is harmless for closure because a is included; b->y is
harmless because b is excluded. Thus the COMPLETE new family is

```math
\mathcal B(A_1)=\{B\cup T:B\in\mathcal B_0,\ T\subseteq X,
\ \mathop{\rm out}_H(T)=0,\ X_P\subseteq T,\ T\cap X_Q=\varnothing\}.\tag{MF9}
```

The smallest permitted T is L and the largest is X minus J. Hence

```math
R_1=R\cup L,\qquad C_1=C\cup J,\qquad Z_1=Z\setminus(L\cup J).\tag{MF10}
```

At least one of P,Q is nonempty by MF5, so at least one seed set is
nonempty. The middle strictly shrinks. This contradicts MF1.

Therefore, at the source MF1, EVERY connected owner-free region with
the exact boundary MF5 has NO directed y-to-x path in D[X]. This is
a uniform exclusion of the transfer, not a proof that the boundary
pattern itself is absent or that any region has bounded order.

## 5. The path obstruction is an exact, orientation-independent cut

For every T subset X, define

```math
\lambda_X(T)=\rho_A(T)-e(T,R).\tag{MF11}
```

Since $`R\cup T`$ has residual $`-1+\lambda_X(T)`$, weakness gives
$`\lambda_X(T)\ge0`$. More precisely, in ANY orientation MF2 the fixed
R/C boundary directions give

```math
\mathop{\rm out}_{D[X]}(T)=\lambda_X(T).\tag{MF12}
```

A y-to-x path exists iff EVERY T containing y and avoiding x has
$`\lambda_X(T)\ge1`$. The forward implication follows by crossing the
path. Conversely, if x is not reached from y, its reachable set
T is such a shore with outgoing count zero. Thus this path property
is independent of the chosen prescribed-error orientation.

Combining MF10--MF12, every MF5 region at MF1 has a tight shore

```math
y\in T,\qquad x\notin T,\qquad \lambda_X(T)=0,
\qquad \rho_A(R\cup T)=-1.\tag{MF13}
```

In particular x and y cannot coincide. The union of all y-reachable
vertices in any particular D[X] supplies a certificate; the complete
family of zero-lambda shores, and the existence of a separator in
MF13, are independent of D. No nesting or laminarity of different
regions' certificates is asserted.

This leaves a genuine structural object: arbitrary-size one-to-one
boundary regions can persist only with the specified tight internal
separation. Contracting that shore, transferring its physical response,
or forcing a path by criticality remains unproved. No ordinary graph
replacement, upper order bound, or transfer of the old Psi minimum
has been made.

## Written-proof review and remaining scope

The author wrote and read the complete MF1–MF13 draft. The coordinating
reviewer read the entire proof, reopened TI2's full capacity/reachability
argument and the UB boundary inequalities, and passed. Its requested
explicit support premise $`V(J)=P_R\cup P_U\cup Q\cup T`$ was then
added. The five-flow reviewer read the entire proof and that exact
amendment at SHA-256
`bee4900fb15945adf7491ee043eed0daa82f1769c9b40bc3902d7069e2fce2f1`,
reopened TI2, UB, ECX's original monochromatic-core premise and the
Gamma EC2–EC3 cuts, and passed. Both reviews checked all new negative
shores, endpoint errors, owner incidences and the tight-separator
criterion. The different optimization order remains explicit.

This integration adds mathematical typesetting and durable links while
retaining the complete argument. The author, coordinating reviewer and
five-flow reviewer each read the entire saved proof and both navigation
diffs and passed. The three physical hashes, five local proof targets,
scoped Markdown, repair idempotence, inline delimiters, control bytes,
EOF and whitespace were checked. No numerical experiment, new external theorem,
ordinary graph replacement or Lean formalization is claimed. Tight-shore
absorption, existence of a transfer path and the original-order bound
remain open.
