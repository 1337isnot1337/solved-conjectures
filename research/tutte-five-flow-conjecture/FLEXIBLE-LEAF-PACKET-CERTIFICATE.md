# Flexible leaves give an exact componentwise packet certificate

**Partial research (2026-11-30).** At the joint negative-family and
flexible-edge minimum, a legal allocation packet can add a flexible edge
only at an old flexible leaf, except at the two correction poles. Its
graphic-closure certificate consequently reduces to a path/cycle test
away from at most two exceptional components. A pole-free connector cycle
meeting the negative interface must contain odd flexible paths of both
leaf colours. **Existence of a legal packet with this certificate, and
bounds on the remaining core parameters, are not proved.**

This sharpens the saved [simultaneous-bypass and graphic-closure criterion](GLOBAL-NEGATIVE-INTERFACE-FOREST.md#9-an-undirected-closure-test-supplies-the-final-bypasses).
It uses the same original simple cubic minimum counterexample and the
same [joint allocation minimum](GLOBAL-NEGATIVE-INTERFACE-FOREST.md#8-the-flexible-graph-is-a-forest-at-a-joint-minimum).

Let $`A`$ be a unit-defect bisection, $`p,q`$ its distinct correction
poles and $`x`$ an integral end allocation. Opposite ends of every edge
sum to three, and vertex totals are

```math
\sum_{e\ni v}x_v(e)=d_A(v)+\mathbf1_p(v)-\mathbf1_q(v),
\qquad
d_A(v)=\begin{cases}2,&v\in A,\\7,&v\notin A.\end{cases}
```

Choose $`(A,p,q,x)`$ lexicographically minimizing the number of negative
shores and then the number of flexible edges. Write $`J_A`$ for the union
of all negative-cut boundaries. The saved argument makes
$`F=\{e:\text{the end allocations are }1,2\}`$ a forest. Away from
$`p,q`$ its degree is one or two. The remaining edges are saturated,
with end allocations zero and three.

A legal packet is a union of vertex-disjoint genuine directed
$`D_+`$ cycles, using every physical edge at most once. The
[saved traversal convention](GLOBAL-NEGATIVE-INTERFACE-FOREST.md#6-a-reachability-certificate-for-general-cycle-packets)
allows a traversal exactly when its old tail allocation is not one.
Its three edge classes are

```math
M:0\longmapsto3,\qquad
L:2\longmapsto0,\qquad
N:3\longmapsto1.
```

The head changes by the opposite amount. Thus $`M`$ swaps saturated
ends, $`L`$ changes flexible ends to saturated ends, and $`N`$ does the
reverse. The updated flexible graph is $`F'=(F\setminus L)\cup N`$.
The saved sufficient condition for all old reachability to persist is
that every $`L`$ edge has its endpoints connected in $`F'`$. A packet
crossing $`J_A`$ would then strictly remove negative shores.

## 1. Added flexible edges attach at ordinary flexible leaves

At an ordinary selected vertex the possible old allocation multisets are
$`(2,0,0)`$ and $`(1,1,0)`$. At an ordinary unselected vertex they are
$`(3,3,1)`$ and $`(3,2,2)`$.

If its flexible degree is two, a selected vertex has two flexible
allocations one and one saturated allocation zero. Both flexible
$`D_+`$ arcs enter it, and an $`N`$ arc on its saturated edge also
enters it. A directed packet through that vertex therefore cannot use
$`N`$. At an unselected degree-two vertex, both flexible $`D_+`$ arcs
and the saturated $`N`$ arc leave it, giving the dual exclusion. Also,
two $`N`$ arcs at any ordinary vertex both enter if it is selected, or
both leave if it is unselected. Hence

```math
v\notin\{p,q\},\ d_N(v)>0
\quad\Longrightarrow\quad d_F(v)=1,\qquad d_N(v)\le1. \tag{LC1}
```

The packet need not avoid the poles. In the graph $`B=F\cup N`$, every
ordinary vertex has degree at most two. At a pole the complete list of
old allocation multisets is

```math
\begin{aligned}
p\in A &: (3,0,0),\ (2,1,0),\ (1,1,1),
\\p\notin A &: (3,3,2),
\\q\in A &: (1,0,0),
\\q\notin A &: (3,3,0),\ (3,2,1),\ (2,2,2).
\end{aligned}
```

For flexible degree zero, the packet contributes at most two $`N`$
edges. For flexible degree two, only one saturated edge remains.
Flexible degree three permits no $`N`$ edge. In every degree-one case,
the two saturated incidences have equal values, so their $`N`$ arcs
have the same direction and at most one is used. Therefore

```math
d_B(v)\le2\quad(v\notin\{p,q\}),\qquad
d_B(p),d_B(q)\le3. \tag{LC2}
```

## 2. The closure test is componentwise connectedness

For every component $`Q`$ of $`B`$, the graph $`F'[V(Q)]`$ is exactly
$`Q\setminus L`$. Consequently

```math
\begin{gathered}
\text{every }L\text{ edge has its endpoints connected in }F'
\\\Longleftrightarrow
\text{every component }Q\text{ of }B\text{ remains connected in }Q\setminus L.
\end{gathered} \tag{LC3}
```

If all removed-edge endpoints are connected, replace every removed edge
of a $`Q`$ path by its endpoint path in $`Q\setminus L`$. This proves
connectedness. The converse is immediate, and no path in $`F'`$ can
connect different components of $`B`$.

A pole-free component of $`B`$ is a path or a cycle. Its exact rule is

```math
\begin{cases}
L\cap E(Q)=\varnothing,&Q\text{ a path},
\\|L\cap E(Q)|\le1,&Q\text{ a cycle}.
\end{cases} \tag{LC4}
```

In particular, each removed edge in such a component lies on a cycle
containing precisely that one removed edge. A cycle with no $`L`$
edge is allowed and remains present in $`F'`$.

For a component with at least one edge, let $`n_i(Q)`$ count its
degree-$`i`$ vertices. Its cycle rank satisfies

```math
\beta(Q)=|E(Q)|-|V(Q)|+1
=1+\frac{n_3(Q)-n_1(Q)}2\le2.
```

Only the poles can contribute to $`n_3(Q)`$. A component containing
one pole has cycle rank at most one, and a component containing both
has cycle rank at most two. Whenever LC3 holds,

```math
|L\cap E(Q)|\le\beta(Q). \tag{LC5}
```

This rank bound is not sufficient at a pole component: deleting even one
bridge fails. Its exact test remains connectedness of $`Q\setminus L`$.
At most two components are exceptional in this way; an isolated pole
component satisfies the test trivially.

## 3. Interface connector cycles require odd paths of both leaf colours

A pole-free component of $`F`$ is a path with at least two vertices.
At an internal vertex its flexible incidences are one and one if
selected, or two and two if unselected. Consecutive internal colours
therefore alternate. A leaf's unique flexible allocation is two if
selected and one if unselected. On a path with at least three vertices,
each leaf has its neighbor's colour. A two-vertex component instead
has opposite colours. It follows that

```math
\text{the two leaves have opposite colours}
\quad\Longleftrightarrow\quad
\text{the flexible path has even order}. \tag{LC6}
```

Let $`Q`$ be a pole-free cycle component of $`F\cup N`$. It consists
of whole $`F`$ paths joined cyclically by $`N`$ edges at their leaves.
Each $`N`$ edge joins an old unselected leaf of allocation three to an
old selected leaf of allocation zero. It is directed that way in the
old positive-allocation digraph $`D_x`$.

If every $`F`$ path in $`Q`$ has even order, each contracted path has
one incoming and one outgoing $`N`$ edge. The connector cycle is then
directed. Flexible edges are bidirected in $`D_x`$, so every vertex of
$`Q`$ lies in one old reachability strongly connected component and
has the same negative-shore membership profile. Thus $`Q`$ contains
no edge of $`J_A`$.

Let $`o_A(Q)`$ count odd $`F`$ paths with selected leaves, and let
$`o_{\overline A}(Q)`$ count those with unselected leaves. The $`N`$
edges match selected and unselected leaves perfectly; each even path
contributes one of each, while each odd path contributes two of the
same colour. Therefore

```math
Q\text{ pole-free},\quad E(Q)\cap N\cap J_A\ne\varnothing
\quad\Longrightarrow\quad o_A(Q)=o_{\overline A}(Q)\ge1. \tag{LC7}
```

This uses $`D_x`$ only to compare old membership profiles. It does not
replace the requirement that the actual packet be directed in $`D_+`$.

A packet crossing an old negative cut has an $`M`$ exit and an $`N`$
entry, because flexible $`L`$ edges cannot cross that cut. It therefore
has an $`N`$ edge in $`J_A`$. Under graphic closure, the component of
$`B`$ containing that edge can be a pole-free path with no $`L`$ edge,
a pole-free cycle as in LC4 and LC7, or one of the at most two pole
components. The path alternative is not excluded by the certificate.
No bound on the number of these paths or cycles, odd flexible paths,
middle atoms or extremal shores follows.
The remaining task is to construct a legal packet satisfying the test,
or obtain a global consequence from its failure.

## Written-proof review

On November 30, 2026, the coordinating and independent three-flow
researchers read and passed the complete actual LC1–LC7 draft. Their
checks covered the ordinary and pole allocation multisets, leaf
restriction, exact componentwise closure test, cycle-rank bound,
path parity and old-interface conclusion. Both then read and passed the
complete saved proof and both navigation diffs at the reviewed file
hashes. Scoped Markdown, local targets, control-byte, EOF and whitespace
checks passed. The final change records only these review receipts.
No enumeration, numerical test or formal verification is claimed.

A subsequent actual review of the matching projection found that the
closing summary omitted the path alternative already allowed by LC4.
That summary now retains all three cases. LC1–LC7 are unchanged.
The coordinating and independent three-flow researchers each read and
passed the exact saved correction; this final change records those
completed reviews only.
