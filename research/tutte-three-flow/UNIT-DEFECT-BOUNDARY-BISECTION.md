# A unit-defect orientation for the missing boundary

The retained seven-owner source has a near-bisection whose target
outdegree constraints fall short by at most one on every cut. Its
negative shores have connected extremal core and exterior. The
physical graph joining them is bipartite and subcubic. Every balanced
set of $`k+k`$ support vertices spans at most $`3k-2`$ edges: one
more edge would give an explicit repair of the missing boundary. At
that threshold, a simultaneous exchange preserves the weak class and
imposes exact conditions on every new negative shore. Monochromatic components
have at most two independent cycles, with a stricter allowance at
the charged owners.

This is a global orientation and cut formulation. It does not force
a repairing component, bound the remaining graph, or discharge the
[upstream conditional gates](PROPER-SEVEN-PATH-ELIMINATION.md#8-exact-consequence-and-the-upstream-implication-gates).

Keep the [exact source](SEVEN-OWNER-BOUNDARY-RESPONSE.md#1-exact-source-data)
$`\Gamma`$: it is simple, has odd order $`n`$, has five majority
owners $`M`$ and two minority owners $`N=\{p,q\}`$, and has degree
four at those seven owners and degree five elsewhere. The missing
boundary $`\beta_M`$ is $`+1`$ on $`M`$, $`-1`$ on $`N`$, and
zero elsewhere. Its negative is also missing, while every balanced
[six-entry vector extends](SEVEN-OWNER-BOUNDARY-RESPONSE.md#4-a-fixed-phase-ratio-contradicts-the-original-phase-minimum).
All shores and edge counts below refer to this fixed graph.

## 1. Exact orientation demands and a weak witness

An orientation realizing $`\beta_M`$ has outdegree either one or
four at each vertex outside $`N`$, and either zero or three at
$`N`$. It is therefore equivalent to a set $`A`$ of size
$`(n-1)/2`$ with target outdegrees

```math
d_A(v)=1+3\mathbf1_A(v)-\mathbf1_N(v). \tag{UB1}
```

At a degree-five vertex the divergence is $`2d_A-5=\pm3`$;
at a majority owner it is $`-2`$ or $`4`$; at a minority owner it
is $`-4`$ or $`2`$. These are exactly the permitted integer
outdegrees for the given modulo-three boundary. Since
$`m=(5n-7)/2`$, the equality $`\sum_vd_A(v)=m`$ holds exactly
for the stated size of $`A`$.

For $`S\subseteq V(\Gamma)`$, put

```math
\rho_A(S)=\sum_{v\in S}d_A(v)-e_\Gamma(S). \tag{UB2}
```

The target orientation exists if and only if $`\rho_A(S)\ge0`$
for every $`S`$. To see integrality directly, match every physical
edge to one of its endpoints, with capacity $`d_A(v)`$ at vertex
$`v`$, and use its matched endpoint as its tail. Hall's capacity
condition is equivalent to $`e_\Gamma(S)\le d_A(S)`$ for all
$`S`$. Total capacity is $`m`$, so all capacities are attained.
Equivalently, this is an integral bipartite flow problem with one
node for each edge and one for each vertex. No set $`A`$ has all
these residuals nonnegative, since $`\beta_M`$ is absent.

Nevertheless a set of the stated size satisfies

```math
\rho_A(S)\ge-1\quad\text{for every }S. \tag{UB3}
```

Choose distinct $`a,b\in M`$. Use the balanced six-entry response
$`\beta_6`$ that changes $`\beta_M(a)`$ to zero and
$`\beta_M(b)`$ to $`-1`$. Let $`D`$ be a unit-current orientation
realizing it. Its outdegree at $`a`$ is two, at $`b`$ it is zero
or three, and elsewhere it has the original target alternatives.
Thus

```math
d_A=d_D-\mathbf1_a+\mathbf1_b
```

has the form UB1, with $`a\notin A`$, and total $`m`$.
It determines $`|A|=(n-1)/2`$. For every shore,

```math
\rho_A(S)=\mathop{\mathrm{out}}_D(S)
 -\mathbf1_{a\in S}+\mathbf1_{b\in S}\ge-1. \tag{UB4}
```

There is a negative shore, or UB2 would realize the missing boundary.
This construction works for each ordered pair of distinct majority
owners; it does not provide one common orientation or set for all
pairs.

Let $`\mathcal U`$ be the nonempty class of all sets $`A`$ of size
$`(n-1)/2`$ satisfying UB3. Every member has a negative shore.
The following arguments apply to any member of this class.

## 2. Extremal negative shores and their boundary colours

The exact uncrossing identity is

```math
\rho_A(S)+\rho_A(T)
=\rho_A(S\cap T)+\rho_A(S\cup T)+e(S\setminus T,T\setminus S).
\tag{UB5}
```

If $`S,T`$ are both negative, UB3 forces their intersection and
union to be negative and the final edge term to vanish. Their
intersection is nonempty and their union is proper, since
$`\rho_A(\varnothing)=\rho_A(V)=0`$. Let $`R`$ be the intersection
of all negative shores, $`W`$ their union, and $`C=V\setminus W`$.
Both $`R,C`$ are nonempty. Every negative shore contains $`R`$
and avoids $`C`$.

The graphs $`\Gamma[R]`$ and $`\Gamma[C]`$ are connected.
If $`R`$ had two or more components, each proper component would
have nonnegative residual by minimality, and their sum would
contradict $`\rho_A(R)=-1`$. If $`C`$ has components $`C_i`$,
maximality of $`W`$ gives

```math
\rho_A(W\cup C_i)=-1+\rho_A(C_i)-\delta(C_i)\ge0.
```

Thus $`\rho_A(C_i)-\delta(C_i)\ge1`$ for each component.
But $`\rho_A(V)=0`$ and $`\rho_A(W)=-1`$ imply
$`\rho_A(C)-\delta(C)=1`$. Summing shows that $`C`$ has one
component.

For $`v\in R`$, minimality gives

```math
\deg_{\Gamma[R]}(v)\ge d_A(v)+1. \tag{UB6}
```

If $`v\in A`$, the right side equals its whole degree or exceeds
it: it is five at ordinary degree-five vertices, five at majority
degree-four owners, and four at minority degree-four owners.
Every vertex of $`R`$ incident with an edge leaving $`R`$ is
therefore outside $`A`$.

For $`v\in C`$ incident with an edge to $`W`$, maximality gives

```math
d_A(v)\ge\deg_\Gamma(v,W)+1.
```

An unselected vertex has $`d_A(v)\le1`$, so such a vertex belongs
to $`A`$. In particular, the support graph $`H`$ consisting of all
physical edges between $`R`$ and $`C`$ is bipartite, with sides
$`R\setminus A`$ and $`C\cap A`$. It may be empty.

Every $`H`$ degree is at most three. On the $`R`$ side, UB6 gives

```math
\deg_H(v)\le\deg_\Gamma(v)-d_A(v)-1=3-\mathbf1_M(v).
```

On the $`C`$ side,

```math
\deg_H(v)\le d_A(v)-1=3-\mathbf1_N(v).
```

Thus majority owners on the $`R`$ side and minority owners on the
$`C`$ side have support degree at most two; all others have degree
at most three.

## 3. A cubic support component repairs every cut

Suppose $`H`$ has a nonempty three-regular subgraph with parts
$`P\subseteq R\setminus A`$ and $`Q\subseteq C\cap A`$.
Since $`H`$ has maximum degree three, this subgraph is a union of
whole cubic components. Its parts have equal size. Define

```math
A'=(A\setminus Q)\cup P.
```

Its size remains $`(n-1)/2`$. For any shore $`S`$, put
$`\Delta=|Q\cap S|-|P\cap S|`$. Then

```math
\rho_{A'}(S)=\rho_A(S)-3\Delta. \tag{UB7}
```

If $`\Delta\le0`$, the residual cannot decrease. An old negative
shore contains all $`P`$ and no $`Q`$, so its
$`\Delta=-|P|`$ and its new residual is positive.

If $`\Delta\gt0`$, some vertex of $`P`$ is outside $`S`$ and some
vertex of $`Q`$ is inside $`S`$. Hence $`S\cap R`$ is a proper
subset of the minimum negative shore, while $`S\cup R`$ contains
a vertex outside $`W`$. Neither is negative. UB5 gives

```math
\rho_A(S)\ge1+e(S\setminus R,R\setminus S).
```

Let $`c`$ count the chosen cubic-subgraph edges from $`Q\cap S`$
to $`P\setminus S`$, and $`d`$ those from $`P\cap S`$ to
$`Q\setminus S`$. Its degree sum gives $`c-d=3\Delta`$.
All $`c`$ edges occur in the uncrossing term, so

```math
\rho_{A'}(S)\ge1+c-3\Delta=1+d\ge1.
```

Every residual is now nonnegative. UB2 then realizes the missing
boundary, a contradiction. Consequently $`H`$ has no cubic
component. Together with its maximum degree three, this says that
$`H`$ is two-degenerate. This augmentation does not force a cubic
component or bound the remaining two-degenerate graph.

A single supporting-edge exchange preserves $`\mathcal U`$.
For $`xy\in E(H)`$, with $`x\in R\setminus A`$ and
$`y\in C\cap A`$, swap $`x,y`$. The only decreasing shores have
$`y\in S`$ and $`x\notin S`$. The same uncrossing gives

```math
\rho_A(S)\ge1+e(S\setminus R,R\setminus S)\ge2,
```

while the swap lowers the residual by exactly three. All other
shores do not decrease. The new set therefore still satisfies UB3.
No extremal improvement follows without a separate objective.

## 4. Monochromatic excess and the remaining question

For an unselected set $`S`$, UB3 reads

```math
e(S)\le|S|-|S\cap N|+1.
```

For a selected set $`S`$, apply UB3 to its complement and use
$`\rho_A(V)=0`$ to obtain

```math
e(S)\le|S|-|S\cap M|+1. \tag{UB8}
```

Every connected monochromatic component has cyclomatic number at
most two. Each minority owner on the unselected side, or majority
owner on the selected side, removes one unit of that allowance.
There is at most one bicyclic component of either colour: the
union of two such components violates its corresponding inequality.
Their vertex counts, path lengths and support graph order remain
unbounded by this argument.

The formulation uses every edge of $`\Gamma`$ and the actual
six-entry extension theorem. A global forcing argument or a
response-preserving compression of the mixed region is still needed.
No missing-vector extension or finite-core conclusion is inferred.

## 5. An exact identity for balanced support exchanges

Fix $`A\in\mathcal U`$ and its $`R,W,C,H`$ from Section 2. Choose
nonempty sets $`P\subseteq R\setminus A`$ and $`Q\subseteq C\cap A`$
with $`|P|=|Q|=k`$. Let $`J`$ be any physical bipartite subgraph of
$`H`$ on these vertices. Define its nonnegative degree deficits by

```math
\eta(v)=3-\deg_J(v),\qquad
 t=\sum_{v\in P}\eta(v)=\sum_{v\in Q}\eta(v)=3k-|E(J)|.
```

The equality follows from bipartiteness. Write $`\eta(X)`$ for the
sum of these deficits over $`X`$. Flip all chosen vertices and, for any
shore $`S`$, record its residual change:

```math
 A'=(A\setminus Q)\cup P,\qquad
 d=|Q\cap S|-|P\cap S|,\qquad
 \rho_{A'}(S)=\rho_A(S)-3d. \tag{NX1}
```

Suppose $`d\gt0`$. The shore $`S`$ contains a vertex of $`Q`$
and omits one of $`P`$. For **every** old negative shore $`B`$,
its intersection $`I=S\cap B`$ omits a vertex of $`R`$, while
its union $`U=S\cup B`$ contains a vertex outside $`W`$. Neither
is old negative. This also covers the empty intersection and whole
union, whose residual is zero. The exact uncrossing identity gives

```math
 \rho_A(S)=1+\rho_A(I)+\rho_A(U)+e(S\setminus B,B\setminus S).
 \tag{NX2}
```

Let $`c`$ count $`J`$ edges from $`Q\cap S`$ to $`P\setminus S`$,
and $`b`$ those from $`P\cap S`$ to $`Q\setminus S`$. Since
$`P\subseteq B`$ and $`Q\cap B=\varnothing`$, the $`c`$ edges
are in the final term of NX2. Degree summation yields

```math
 c-b=3d-\eta(Q\cap S)+\eta(P\cap S).
```

Write $`e(S\setminus B,B\setminus S)=c+r_B`$, where $`r_B\ge0`$.
Combining these equalities gives

```math
\begin{aligned}
 \rho_{A'}(S)={}&1+\rho_A(I)+\rho_A(U)+b+r_B
 \\ &-\eta(Q\cap S)+\eta(P\cap S).
\end{aligned}\tag{NX3}
```

All terms other than the explicitly subtracted deficit are nonnegative.

## 6. One missing incidence still permits full augmentation

For $`d\gt0`$, NX3 gives $`\rho_{A'}(S)\ge1-t`$. For
$`d\le0`$, NX1 shows that the residual cannot decrease. An old
negative shore contains all $`P`$ and avoids all $`Q`$, so its
$`d=-k`$ and new residual $`-1+3k`$ are positive.

Thus $`t\le1`$ would make every new residual nonnegative. The exact
capacity criterion UB2 would realize $`d_{A'}`$ and hence the missing
boundary, a contradiction. Applying this to all physical edges between
$`P`$ and $`Q`$ proves

```math
 e_H(P,Q)\le3k-2
 \quad\text{for every nonempty balanced choice }|P|=|Q|=k.
 \tag{NX4}
```

Besides cubic components, this excludes a balanced support component
whose degree sum is deficient by only one incidence on each side. It
does not bound components with two or more missing incidences.

## 7. Two missing incidences give an exact weak exchange

For $`t=2`$, the same argument gives $`\rho_{A'}(S)\ge-1`$ for
every shore, so $`A'\in\mathcal U`$. Its negative family is
nonempty because the boundary is still missing. Every old negative
shore strictly improves.

If $`S`$ is new negative, it must have $`d\gt0`$: a nondecreasing
old nonnegative shore cannot be negative, and no old negative remains
so. Equality at $`-1`$ in NX3 forces, for **every** old negative
shore $`B`$,

```math
\begin{gathered}
 \eta(Q\cap S)=2,\qquad \eta(P\cap S)=0,\qquad b=r_B=0,
 \\ \rho_A(S\cap B)=\rho_A(S\cup B)=0,\qquad
 \rho_A(S)=3d-1. \tag{NX5}
\end{gathered}
```

In particular $`S`$ contains every positive-deficit vertex of $`Q`$
and avoids every positive-deficit vertex of $`P`$. Its entire physical
difference-crossing edge set against each old negative $`B`$ consists
exactly of the chosen $`J`$ edges from $`Q\cap S`$ to
$`P\setminus S`$. There are no additional $`\Gamma`$ edges between
those two difference shores.

This is a legal simultaneous colour exchange through an almost-cubic
support patch. It does not show that the new negative family is smaller,
or that the same patch lies between the new extremal cores.

The support may be empty. Even when nonempty, these inequalities do not
force a balanced set with $`t\le1`$. At the level of abstract degree
conditions, arbitrarily large cubic bipartite graphs with two matching
edges removed have $`t=2`$; this is not an asserted realization as a
support graph of the conditional source. Moreover the exterior
$`\Gamma`$ incidences at $`P\cup Q`$ can be numerous. They are not
the four missing incidences of $`J`$. No bounded-boundary replacement,
bounded width, or finite core follows from NX4–NX5 alone.

A [component-matching normal form](MONOCHROMATIC-COMPONENT-MATCHING.md)
uses these same weak demands to orient every monochromatic component,
then cancel root errors along physical matched edges. Exactly two
component defects remain, with their locations determined by the excess
components and the exact matching deficiency. Their sizes and a useful
change of the near-bisection remain open.

## Written-proof review

The coordinating and independent five-flow reviewers passed the
complete actual UB1–UB8 proof. They checked the saved six-entry
interface, exact outdegrees and cardinality, capacity integrality,
uncrossing, boundary colours, cubic augmentation and monochromatic
excess. Both reviewers then read and passed the entire saved proof
and its navigation at the reviewed hashes. Scoped Markdown, local
targets, control bytes and whitespace checks passed. The final change
records only those completed reviews. No numerical test, formal
verification or conjecture resolution is claimed.

The coordinating and independent five-flow reviewers also passed the
complete actual NX1–NX5 continuation. They checked the identity against
every old negative shore, the deficit-one augmentation, the exact
deficit-two equality conditions and the retained exterior incidences.
Both reviewers then read and passed all added saved proof sections,
the lead and README navigation at the reviewed hashes. Scoped Markdown,
local targets, control bytes and whitespace checks passed. The final
change records these reviews and the agreed lead precision only.
