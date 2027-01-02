# Weighted nonzero moments force middle-island inequalities

**Partial research (2026-12-01).** At a new minimum of the order of the
complete negative-family middle, every connected physical middle island
whose boundary ends in the two extreme cores satisfies

```math
t_1+h\ge3.
```

Here $`t_1`$ counts outside vertices with exactly one edge into the island,
and $`h`$ is the cycle rank of its entire induced graph. The proof retains
all physical currents and constructs a nonzero weighted moment for the
entire internal pool, including overlapping cycles. The cactus certificate
sometimes gives a stronger bound. No violating island, upper cycle-rank
bound or original graph-order bound is forced.

This uses a **new middle-first minimum** in the corrected allocation
class. It does not inherit the objectives of the
[earlier joint allocation minimum](GLOBAL-NEGATIVE-INTERFACE-FOREST.md#8-the-flexible-graph-is-a-forest-at-a-joint-minimum).
The complete-family source is the
[actual allocation identity](GLOBAL-NEGATIVE-INTERFACE-FOREST.md#5-saturated-cycles-force-interface-edges-to-be-bridges).
Sections 1–5 prove the physical return and forest certificate;
Sections 6–8 retain the sharper cactus bonus; Sections 9–11 prove
nonvanishing of an appropriately weighted moment for the entire pool.

## 1. The new source and its literal boundary profile

Let G be the original connected simple cubic minimum counterexample to
a nowhere-zero five-flow. We use its nonempty finite class of tuples
$`(A,p,q,x)`$, with A a bisection, $`p\ne q`$, and

```math
\begin{gathered}
x(v,e)\in\{0,1,2,3\},\qquad x(v,e)+x(w,e)=3\quad(e=vw),
\\ \sum_{e\ni v}x(v,e)=d_A(v)+\mathbf1_{v=p}-\mathbf1_{v=q},
\\ d_A(v)=\begin{cases}2,&v\in A,\\7,&v\notin A.\end{cases}
\end{gathered} \tag{WF1}
```

Thus A is the low-demand set. Write $`U=A`$ and $`S=V(G)\setminus A`$.
The initial tuple supplied by the [corrected allocation](GLOBAL-NEGATIVE-INTERFACE-FOREST.md#2-one-integral-allocation-serves-the-entire-family) shows nonemptiness. In the full class
we allow either colour at each pole: its permitted totals are 3 or 8 at
p, and 1 or 6 at q.

For any shore T put $`\sigma_A(T)=\sum_{v\in T}d_A(v)-3e_G(T)`$.
Summing the allocations gives

```math
\sum_{\substack{e\in\delta_G(T)\\v\in e\cap T}}x(v,e)
=\sigma_A(T)+\mathbf1_{p\in T}-\mathbf1_{q\in T}. \tag{WF2}
```

In particular $`\sigma_A\ge-1`$. The nonflow assumption and the saved
balanced-valuation criterion make its negative family $`\mathcal B(A)`$ nonempty.
Let $`D_x`$ have arc $`v\to w`$ exactly when $`x(v,vw)>0`$. By WF2, its negative
shores are exactly the outgoing-closed sets containing p and avoiding q.
Consequently

```math
\begin{gathered}
R=\bigcap\mathcal B(A)=\mathop{\mathrm{Reach}}_{D_x}(p),
\\ C=V(G)\setminus\bigcup\mathcal B(A)=\mathop{\mathrm{Anc}}_{D_x}(q),
\\ Z=V(G)\setminus(R\cup C).
\end{gathered} \tag{WF3}
```

Choose a tuple minimizing $`|Z|`$ over the full finite class WF1. No later
objective is needed. In particular a competing tuple need not preserve
the number of negative shores or the number of flexible edges.

Let X be a nonempty subset of Z such that every physical edge of
$`\delta_G(X)`$ ends outside X in $`R\cup C`$. All components, vertices and
incidences of $`G[X]`$ remain literal. An outside vertex meeting X is called
a terminal; its number of edges into X is its port count.

Every R-terminal lies in U and has at most two edges leaving R.
Indeed R is negative, and removing v from R gives

```math
\sigma_A(R-v)=-1-d_A(v)+3d_R(v)\ge-1.
```

For a boundary vertex, $`d_R(v)\le2`$, so $`d_A(v)=7`$ is impossible; $`d_A(v)=2`$
requires $`d_R(v)\ge1`$. Dually put $`W=V(G)\setminus C`$. It is negative. For a
C-terminal v,

```math
\sigma_A(W+v)=-1+d_A(v)-3e(v,W)\ge-1.
```

Thus $`d_A(v)=7`$ and $`e(v,W)\le2`$. Every terminal therefore has one or two
ports. A two-port terminal has its third edge inside its own core.
The edge ends in that core may belong to p or q; they are not discarded.

WF2 on the extreme negative shores gives the boundary allocations

```math
(x_R,x_X)=(0,3),\qquad(x_C,x_X)=(3,0). \tag{WF4}
```

At a two-port R-terminal the third allocation is 2, or 3 if the
terminal is p. At a two-port C-terminal it is 1, or 0 if it is q.
In particular these statements include both possible pole occurrences.
An ordinary X vertex cannot meet both R and C: its three allocations
would include 3 and 0 and hence total between 3 and 6, not 2 or 7.

## 2. Actual terminal states and arbitrary internal nonzero currents

For each two-port terminal v with distinct neighbours $`x_v,y_v\in X`$,
allow the following three states. The inactive state leaves both old
edges unchanged. The two active states have terminal-end allocations

```math
\begin{aligned}
v\in R:&\quad (0,0)\longmapsto(2,3)\ \text{or }(3,2),
\\ v\in C:&\quad (3,3)\longmapsto(1,0)\ \text{or }(0,1).
\end{aligned} \tag{WF5}
```

The third, core edge is unchanged. An active R-terminal changes demand
two to seven; an active C-terminal changes seven to two. At p the same change is
$`3\to8`$, and at q it is $`6\to1`$. Thus the two correction errors are retained
exactly. Every one-port boundary edge is kept unchanged.

Use the outward current $`j(v,e)=2x(v,e)-3`$ in $`\mathbb F_5`$. Each allocation value
0,1,2,3 gives a distinct nonzero current; opposite ends give negatives.
For each terminal choose the order of its two active states so their
current changes at X are respectively

```math
b_v=\mathbf e_{x_v}-\mathbf e_{y_v},\qquad -b_v. \tag{WF6}
```

For example at an R-terminal the first state (2,3) changes its own
currents by (-1,+1), hence the X-end currents by (+1,-1).
For a C-terminal the two states give the reversed order, which we
rename. These are actual unit incidence columns, not just their images
after any component contraction.

Let F be any chosen pool of physical internal edges of X. Give each
e in F a fixed orientation, let $`a_e=\mathbf e_{\rm tail}-\mathbf e_{\rm head}`$, and write its old
oriented current as f_e in $`\mathbb F_5^*`$. On e allow any new current g_e in $`\mathbb F_5^*`$.
All internal edges outside F remain unchanged. Set $`\delta_e=g_e-f_e`$.
If s_v is 0,+1,-1 according to the terminal state, the complete
internal conservation condition is

```math
\sum_{e\in F}\delta_e a_e+\sum_{v\ {\rm two\!-\!port}}s_vb_v=0
\quad\text{in }\mathbb F_5^X. \tag{WF7}
```

Physical edges are used once. Different terminals may meet the same
vertex of X; their changes are all included in this single equation.
No independence of their endpoints is assumed.

Any solution of WF7 determines a tuple in the original class WF1.
Convert its nonzero currents back to the unique allocations 0,1,2,3.
At every vertex of X the allocation total is still 2 modulo 5 and
lies in [0,9], hence is either 2 or 7. All other ordinary vertices
either stay unchanged or have the exact terminal change WF5. The two
pole corrections are unchanged. Summing all allocation totals gives

```math
7|V(G)|-5|A'|=3|E(G)|=\frac92|V(G)|.
```

so $`|A'|=|V(G)|/2`$. This proves the new bisection, rather than assuming
a balanced collection of active terminals or a prescribed interior flip.

## 3. Complete negative-family return

We prove that WF7 cannot have a solution with any active terminal.
Every old positive arc internal to R or internal to C is unchanged.
The old p-to-R and C-to-q paths stay inside these cores. Therefore
every new negative shore contains R and avoids C.

Let $`\mathcal B_0`$ be the old negative shores disjoint from X. More explicitly
$`\mathcal B_0`$ consists of the outgoing-closed sets in the unchanged induced
digraph on $`V(G)\setminus X`$ which contain R and avoid C. These descriptions
agree: the only possible outgoing arcs from an included outside
vertex into X would start in R, whose old boundary allocations are 0.
Conversely removing X from any old negative shore leaves a member
of $`\mathcal B_0`$. Consequently

```math
\bigcap\mathcal B_0=R,\qquad\bigcup\mathcal B_0=W\setminus X. \tag{WF8}
```

Write H=$`D_{x'}[X]`$. Let P be the active R-terminals and Q the active
C-terminals, and let X_P and X_Q be their full sets of port neighbours
in X. Every new negative shore has the exact form

```math
\left\{B\cup T:
\begin{array}{l}
 B\in\mathcal B_0,\quad T\subseteq X\text{ is outgoing-closed in }H,
 \\ X_P\subseteq T,\quad T\cap X_Q=\varnothing
\end{array}\right\}. \tag{WF9}
```

For the forward inclusion, a new negative shore contains R and
avoids C. The outside arcs force its outside part into $`\mathcal B_0`$. Both
new terminal-end allocations at P are positive, forcing X_P inside.
Both new X-end allocations at Q are positive, forcing X_Q outside.
Its inside part is H-closed.

Conversely those conditions check every edge of the cut. All outside
edges are governed by $`\mathcal B_0`$. All inside edges are governed by H.
An inactive R port points only into the included R, and an inactive
C port points only from the excluded C. At active ports the two
conditions on X_P,X_Q ensure closure in both possible states WF5.
The pole memberships are fixed; WF2 then makes the shore negative.
This proves the full family, not only some retained witnesses.

Put $`L=\mathop{\mathrm{Reach}}_H(X_P)`$ and $`J=\mathop{\mathrm{Anc}}_H(X_Q)`$, allowing either set to be empty.
The new negative family is nonempty by the nonflow assumption, so
$`L\cap J`$ is empty. Its inside closed-set interval has intersection L
and union $`X\setminus J`$: both L and $`X\setminus J`$ themselves are allowed closed sets.
Using WF8 and the independent product WF9 gives

```math
R'=R\cup L,\qquad C'=C\cup J,\qquad
Z'=Z\setminus(L\cup J). \tag{WF10}
```

If any terminal is active, at least one seed set, and hence $`L\cup J`$,
is nonempty. This contradicts the minimum of $`|Z|`$. We conclude:

```math
\text{No solution of WF7 activates a two-port terminal, for any pool }F.
\tag{WF11}
```

There is no rooted-support or interior-colour premise in this return.
It uses a new middle-first minimum, not GI12's different objective.

## 4. The weighted group-algebra obstruction

Now take F to be a spanning forest of $`G[X]`$. Let n=$`|X|`$, let c be the
number of components of $`G[X]`$, and let t be its number of two-port
terminals. The forest columns a_e are independent and span the
componentwise zero-sum subspace of $`\mathbb F_5^X`$, of dimension n-c.

In the quotient by that subspace, each b_v is the difference of the
two component basis vectors containing its actual ports. Let $`r_c`$
be the rank of these actual quotient columns. Thus $`0\le r_c\le c-1`$.
The full column space V of all a_e,b_v has dimension

```math
r=n-c+r_c. \tag{WF12}
```

In the group algebra $`\mathbb F_5[V]`$, write $`\mathsf X^w`$ for the basis element at w.
Its augmentation ideal I has $`I^{4r+1}=0`$: after choosing a basis
v_1,...,v_r, this algebra is

```math
\mathbb F_5[u_1,\ldots,u_r]/(u_1^5,\ldots,u_r^5),
\qquad u_i=\mathsf X^{v_i}-1.
```

For a forest edge use the following WEIGHTED sum over its four
permitted new nonzero currents:

```math
Q_e=-\sum_{g\in\mathbb F_5^*}g\,\mathsf X^{(g-f_e)a_e}
=\mathsf X^{(1-f_e)a_e}(\mathsf X^{a_e}-1)^3\in I^3. \tag{WF13}
```

The equality is literal: the four coefficients of $`(Y-1)^3`$ in
increasing order are -1,3,-3,1, which in $`\mathbb F_5`$ are -1,-2,-3,-4.
Thus every permitted physical state has a nonzero coefficient;
the unchanged state g=f_e has coefficient -f_e.

For a two-port terminal use

```math
P_v=\mathsf X^{b_v}+\mathsf X^{-b_v}-2
=\mathsf X^{-b_v}(\mathsf X^{b_v}-1)^2\in I^2. \tag{WF14}
```

Its two active states have coefficient 1 and its inactive state
has coefficient -2. The actual b_v is nonzero even when its
component-quotient column is zero.

The identity coefficient of the product $`Q=\prod_e Q_e\prod_v P_v`$
is the weighted sum of precisely the solutions of WF7. WF11
excludes all terms using an active terminal. With every terminal
inactive, independence of the forest incidence columns forces
$`\delta_e=0`$ on every edge. There is exactly one remaining term,
with nonzero coefficient

```math
[\mathsf X^0]Q=\left(\prod_{e\in F}(-f_e)\right)(-2)^t\ne0. \tag{WF15}
```

But Q belongs to $`I^{3(n-c)+2t}`$. Nilpotence therefore forces

```math
3(n-c)+2t\le4(n-c+r_c),\qquad
2t\le n-c+4r_c. \tag{WF16}
```

No positivity, generic nonvanishing coefficient, or non-Eulerian
interpretation of a star-free support was assumed. Forest incidence
independence supplies the exact coefficient WF15.

## 5. Literal degree ledger and scope

Let $`t_1`$ be the number of one-port terminals, equivalently their
number of physical edges into X. Let $`h=e_G(X)-n+c`$ be the cycle rank
of the actual induced middle graph. Since G is cubic and the
boundary terminals have only one or two ports,

```math
t_1+2t=3n-2e_G(X)=n+2c-2h. \tag{WF17}
```

Combining WF16 and WF17 gives

```math
t_1+2h\ge3c-4r_c. \tag{WF18}
```

For connected X, $`r_c=0`$, so $`t_1+2h\ge3`$. This excludes connected tree
islands with $`t_1\le2`$ and connected unicyclic islands with $`t_1=0`$,
without a restriction on their orders. For disconnected X the
actual component-incidence rank is retained; one must not replace
it by zero merely because the original graph is connected.

This preliminary forest inequality uses the new middle-first minimum.
The next sections strengthen its certificate while preserving the same
source and full physical return. No older allocation objective is imported.

## 6. A physical spanning cactus and its exact affine states

Let n=$`|X|`$, c be the number of components of $`G[X]`$, t and $`t_1`$ the
numbers of two- and one-port terminals, $`h=e_G(X)-n+c`$, and $`r_c`$ the
component-column rank from WF12. Take any physical spanning cactus
F contained in $`G[X]`$ with the same components as $`G[X]`$. Thus each
edge lies on at most one simple cycle; let its cycles be C_1,...,C_k.
It has n-c+k edges, and its incidence columns have rank n-c.

Such a pool can be built from any chosen collection of vertex-disjoint
physical cycles: contract the cycles and add a spanning forest in each
original component. Conversely in our cubic graph the cycles of a cactus
cannot share a vertex, since that would require four physical incidences.
All edges omitted from F are retained unchanged in the allocation.

Fix arbitrary orientations and write the old current on e as f_e in $`\mathbb F_5^*`$.
When all terminal states are inactive, the permitted changes on F are
exactly its affine nonzero circulation states. Every bridge of F has
change zero. On each cycle C, choose a cyclic orientation and put

```math
a_i=\epsilon_i f_{e_i}\in\mathbb F_5^*.
```

where epsilon_i compares that cyclic orientation to the fixed orientation.
The new cyclic currents are $`a_i+z_C`$, with one independent z_C in $`\mathbb F_5`$
for each cycle, subject to $`a_i+z_C\ne0`$ on every cycle edge.  (WC1)

This statement follows either by deleting bridges and successively
removing the cycles, or from the cycle-incidence basis of a cactus.
Bridge currents therefore remain their actual old currents, even when
the bridge joins two retained cycles.

At every vertex of C there is exactly one third physical edge. It may
belong to F, lie outside F, or leave X for a terminal. In all cases its
current is unchanged in a star-free cactus circulation: a cactus bridge
has change zero, and a nonpool edge was fixed. The old current on this
third edge is nonzero. Since this is an ordinary vertex, its old
conservation equation is

```math
-a_{i-1}+a_i+j_{\rm third}=0.
```

and hence $`a_{i-1}\ne a_i`$. In particular

```math
\begin{gathered}
s_C=|\{a_i:i\in C\}|\ge2,
\\ m_C=|\{z:a_i+z\ne0\text{ for every }i\}|=5-s_C\le3.
\end{gathered} \tag{WC2}
```

The allowed set is nonempty because it contains z=0. This uses every
third physical incidence; no suppressed owner or deleted boundary
current is being treated as zero.

## 7. One distinguished edge supplies a nonzero cycle moment

For an ordinary edge with incidence column a, old current f, and an
integer j in {1,2,3}, define the weighted actual-state factor

```math
Q_{e,j}=\sum_{g\in\mathbb F_5^*}g^j\mathsf X^{(g-f)a}.
```

Every physical state still has a nonzero weight. In the augmentation
ideal I of the actual full column group algebra, one has

```math
Q_{e,j}\in I^{4-j}. \tag{WC3}
```

To check this directly, put $`Y=\mathsf X^a=1+u`$, where $`u^5=0`$. The coefficient
of $`u^\ell`$ is $`\sum_{g\in\mathbb F_5^*}g^j\binom{g-f}{\ell}`$. For $`\ell<4-j`$ this
is a sum of powers $`g^d`$ with $`1\le d\le3`$ and is zero in $`\mathbb F_5`$. At $`\ell=4-j`$
the leading term is $`g^4/\ell!`$, whose sum is $`-1/\ell!\ne0`$. Thus its
order is exactly 4-j when a is nonzero. For the bound only membership
in $`I^{4-j}`$ is needed. Negative signs in WF13 were a harmless common
scalar; we use the positive weights here.

On a cycle C give every edge exponent 1 except a distinguished edge
e_*, whose exponent j will be chosen. For each of its m_C allowed
shifts z let

```math
w_z=\prod_{e\in C}g_e(z)\in\mathbb F_5^*,\qquad
u_z=g_{e_*}(z)\in\mathbb F_5^*.
```

The values u_z are pairwise distinct, since $`g_{e_*}(z)=f_{e_*}+\epsilon_*z`$. The cycle coefficient with exponent j is exactly

```math
M_j=\sum_{z\ {\rm allowed}}w_z u_z^{j-1}. \tag{WC4}
```

The m_C by m_C matrix $`(u_z^{j-1})`$ for $`1\le j\le m_C`$ is Vandermonde
and invertible. The vector (w_z) has all entries nonzero. Therefore
at least one $`j_C\in\{1,\ldots,m_C\}`$ satisfies $`M_{j_C}\ne0`$.
Relative to using exponent 1 on every edge, this choice loses only
j_C-1 units of augmentation order, with

```math
j_C-1\le m_C-1=4-s_C. \tag{WC5}
```

There is no assertion that the original first moment M_1 is nonzero.
The weighting is selected from actual admissible states of this cycle.
It changes the algebraic certificate, not the old source allocation.

## 8. The entire coefficient and the strengthened inequality

Choose such a distinguished edge and exponent on every cactus cycle.
All other edges of F have exponent 1. Keep the terminal factor

```math
P_v=\mathsf X^{b_v}+\mathsf X^{-b_v}-2\in I^2.
```

from WF14. By WF11, any identity-coefficient contribution with an
active terminal is impossible as a physical assignment. When all
terminals are inactive, WC1 splits the remaining states into the
independent cycle shifts, with every bridge unchanged. Consequently
the full identity coefficient is

```math
(-2)^t\left(\prod_{e\ {\rm bridge\ of}\ F}f_e\right)
\prod_C M_{j_C}\ne0. \tag{WC6}
```

Thus no cancellation between different cycles or their connecting
bridges has been omitted. The full column rank is still
$`r=n-c+r_c`$, since F spans the original induced components.

Its augmentation order is at least

```math
3(n-c+k)-\sum_C(j_C-1)+2t
\ge3(n-c)+\sum_C(s_C-1)+2t.
```

Since $`I^{4r+1}=0`$, the nonzero coefficient WC6 forces

```math
3(n-c)+\sum_C(s_C-1)+2t\le4(n-c+r_c). \tag{WC7}
```

Using the literal degree ledger $`t_1+2t=n+2c-2h`$ yields

```math
t_1+2h-\sum_C(s_C-1)\ge3c-4r_c. \tag{WC8}
```

Each retained cycle gives a guaranteed credit of at least one:

```math
t_1+2h-k\ge3c-4r_c. \tag{WC9}
```

All cycles and their third edges are physical; k is not the number
of cycles in a quotient. For a connected unicyclic island, taking its
whole graph as the cactus gives $`t_1\ge s_C\ge2`$. More generally if
$`G[X]`$ itself is a connected cactus, then $`t_1+h\ge3`$.

The argument proves no lower bound on a cycle packing and no upper
bound on h or $`|X|`$. The original first moment for an overlapping-cycle pool is not asserted
to be nonzero. The following sections instead choose weights for the entire
pool. No finite-core theorem or skew-completion nonvanishing follows.

## 9. A fixed physical elimination order

Let F=$`G[X]`$. All physical edges outside F have their actual old
nonzero currents fixed. Temporarily keep every terminal inactive.
Let $`\Omega`$ be the set of assignments of nonzero currents to F that
conserve current at every vertex of X with these fixed exterior
currents. It contains the actual old assignment f.

We construct a topological elimination order, independent of the
chosen solution. The residual graph always consists of undeleted
vertices and unassigned edges of F. Every removed physical edge has
already had its current specified, so it supplies a fixed incidence
at each of its remaining endpoints. Any edge originally outside F
also supplies a fixed incidence. Every vertex of X is ordinary;
its full three-incidence conservation equation has zero right side.

First remove any isolated residual vertex, checking its equation.
For any bridge e of a residual component, its current is forced.
Indeed summing conservation over either component left by deleting
e determines its outward value as minus the sum of the already fixed
physical boundary currents of that shore. Assign this value and
delete e. If a forced value is zero, that branch has no member of
$`\Omega`$. Repeat until no residual bridge remains. All these choices
of vertices and bridges can be made by a fixed combinatorial order;
they do not depend on their current values.                    (FP1)

If a nontrivial residual component remains, it has a degree-two
vertex v. To see this, it has no degree-one vertex since there are
no bridges. If all its vertices had degree three, all three of each
vertex's ORIGINAL physical incidences would lie in that component.
It would be a component of the connected graph G, hence all of G.
This is impossible because X is disjoint from the nonempty R and C.
Thus a nontrivial residual component has degree two somewhere.

At such a vertex v the third original physical incidence is already
fixed and nonzero on any valid branch. Call its outward current c_v.
Choose one residual edge as its parameter edge, with outward current
z, and orient it outward from v. The other current is forced to be

```math
-c_v-z.
```

The two residual currents are nonzero exactly when

```math
z\in D_v=\mathbb F_5^*\setminus\{-c_v\}. \tag{FP2}
```

Thus there are exactly three candidate parameter values; subsequent
constraints may eliminate some of them. Choose z, assign both edges,
and remove v and its two residual edges. Then resume FP1.
We can fix the order of these degree-two vertices and parameter
edges from the residual graph alone.

A nontrivial bridgeless subcubic component has no cut vertex. If
deleting a vertex v separated it into at least two components, each
would have at least two physical edges to v, since one such edge
would be a bridge. That would require degree at least four.
In particular deleting the chosen degree-two vertex keeps its
component connected and lowers its cycle rank by exactly one.
Bridge deletion and isolated-vertex deletion do not change total
cycle rank. Hence the elimination uses exactly

```math
h=|E(F)|-|V(F)|+c.
```

distinct parameter edges e_1,...,e_h.                     (FP3)

For every valid solution all other edge currents are determined
successively by these parameters and the fixed exterior currents.
The graph sequence and the selected parameter edges are fixed.
Their candidate domains can depend on earlier parameter values,
but each has size three by FP2. Every discarded incidence remains
in the conservation equations as an assigned, nonzero current.

## 10. A low-degree polynomial isolates the actual old solution

Run the fixed elimination order on the actual old solution f.
Let f_i be its outward current on parameter edge e_i, and let
D_i be the three-element set FP2 encountered on this old branch.
For a variable z define

```math
p_i(z)=\prod_{a\in D_i\setminus\{f_i\}}(z-a).
```

This polynomial has degree two and $`p_i(f_i)\ne0`$. Put

```math
p(g)=\prod_{i=1}^h p_i(g_{e_i}). \tag{FP4}
```

where the orientations of the selected edges are the ones fixed
in FP2. Orient other physical edges arbitrarily.

For any g in $`\Omega`$ different from f, choose the first parameter
edge on which g differs. All earlier parameters, every forced
bridge value and every previously fixed incidence then coincide
with their old values. Therefore g_{e_i} belongs to the same D_i
but differs from f_i. Its factor p_i vanishes. If no parameter
differs, FP3 forces g=f. Thus

```math
p(g)=0\quad(g\in\Omega\setminus\{f\}),\qquad p(f)\ne0. \tag{FP5}
```

No claim that $`\Omega`$ is a Cartesian product was used. Only the
first differing parameter is compared with the old branch.

The base physical weight $`w(g)=\prod_{e\in F}g_e`$ is nonzero on every
g in $`\Omega`$. Hence

```math
\sum_{g\in\Omega}w(g)p(g)=w(f)p(f)\ne0. \tag{FP6}
```

Expand FP4 into monomials in its h distinct parameter-edge currents.
Each exponent $`\alpha_i`$ is in $`\{0,1,2\}`$. By FP6 at least one monomial
has a nonzero weighted moment. There are therefore exponents

```math
\begin{gathered}
j_e=1\quad\text{on nonparameter edges},
\\ j_{e_i}=1+\alpha_i\in\{1,2,3\},\qquad
\sum_{e\in F}(j_e-1)\le2h.
\end{gathered}
```

such that

```math
M=\sum_{g\in\Omega}\prod_{e\in F}g_e^{j_e}\ne0. \tag{FP7}
```

This is a change of certificate weights only. The old source,
physical exterior currents, allowed allocations and terminal
states have not been changed.

## 11. Full-pool augmentation and the physical inequality

Use the same full column space V and terminal columns as WF12.
Since the entire F spans its components, its dimension is

```math
r=|X|-c+r_c.
```

For each internal physical edge use

```math
Q_{e,j_e}=\sum_{g\in\mathbb F_5^*}g^{j_e}\mathsf X^{(g-f_e)a_e}
\in I^{4-j_e}.
```

as proved directly in WC3 by the $`\mathbb F_5`$ power sums. Use
$`P_v=\mathsf X^{b_v}+\mathsf X^{-b_v}-2\in I^2`$ at each two-port terminal.
The identity coefficient of their entire product sums the actual
conservative assignments from WF7. By WF11 no such assignment
has an active terminal. Its remaining states are exactly $`\Omega`$.
Therefore

```math
[\mathsf X^0]\left(\prod_eQ_{e,j_e}\prod_vP_v\right)
=(-2)^tM\ne0. \tag{FP8}
```

The product has augmentation order at least

```math
\begin{aligned}
\sum_e(4-j_e)+2t
&=3|E(F)|-\sum_e(j_e-1)+2t
\\ &\ge3(|X|-c+h)-2h+2t
\\ &=3(|X|-c)+h+2t.
\end{aligned}
```

The nilpotence $`I^{4r+1}=0`$ thus forces

```math
3(|X|-c)+h+2t\le4(|X|-c+r_c). \tag{FP9}
```

Finally use the exact cubic boundary ledger from WF17,

```math
t_1+2t=|X|+2c-2h.
```

Substitution in FP9 gives the claimed full-pool inequality

```math
\boxed{t_1+h\ge3c-4r_c}. \tag{FP10}
```

For connected X, $`r_c=0`$. Thus $`t_1+h\ge3`$, excluding in particular
tree islands with $`t_1\le2`$, unicyclic islands with $`t_1\le1`$, and
bicyclic islands with $`t_1=0`$, regardless of their orders.
The sharper cactus credit $`\sum_C(s_C-1)`$ remains separately available
when it exceeds the generic full-pool credit h.

This uses all physical ordinary-vertex equations and requires a
proper island with fixed nonzero exterior currents. It is not a
generic nonvanishing claim for the first weighted moment. It does
not bound the cycle rank, force a violating island, or prove a
finite-core theorem. The new middle-first objective remains
separate from GI12 and the private-flow-family objectives.

## Written-proof review and remaining scope

The author, coordinating reviewer and independent three-flow reviewer
read the complete WF1–18 proof at SHA-256
`e44f6c93c612735daff18e531202b7afe99c6591e0543af611535eae17b9a5c4`
and passed, reopening the actual GI allocation and complete-family
identities. All three also read and passed the complete WC1–9
continuation at
`b91fafb364bab4e395f9b9270b846c2bfd15a5c5ce5cf71b49108a81c6c564f8`.
The cactus Vandermonde extension originated in the coordinating
reviewer's proposed construction and then received full written reviews.

All three read and passed the complete FP1–10 full-pool proof at
`10c4bc70759c4e5b6126d25259307a3d784a115262f1ead7b61cba5f33531aa6`.
They checked the fixed elimination topology, forced bridges, nonzero
third incidences, exact parameter count, first-difference isolation
and weighted augmentation calculation. No Cartesian-product assumption
on the conditional current domains is used.

This integration retains all three complete arguments with mathematical
typesetting and durable dependency links. The author read the entire saved
proof and complete README navigation diff, checked every dependency heading target, and passed scoped Markdown,
delimiter, control-byte, EOF and whitespace checks. The coordinating and
independent three-flow reviewers each read all 746 saved proof lines and
the complete README diff and passed. The three-flow reviewer also verified
both physical hashes and all three actual dependency heading targets plus
the incoming navigation link. Only this review receipt changed afterward.

The new minimum, both pole corrections, every physical exterior
incidence and the exact complete negative family are retained. The
middle need not be nonempty; no violating island is forced. No
upper bound on residual cycle rank or original order follows, and
no old GI12 or private-family objective is transferred. These new
steps use no external theorem, case census, numerical experiment
or Lean formalization.
