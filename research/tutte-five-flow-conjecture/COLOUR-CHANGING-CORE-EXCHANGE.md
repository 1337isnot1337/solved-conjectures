# A colour-changing exchange across the common negative core

For an original minimum five-flow counterexample, a bisection with cut
residuals at least minus one admits an exact colour-changing exchange
whenever an edge joins its common negative core to the exterior of every
negative shore. The new negative family is identified completely. Minimizing
monochromatic edges within this nonempty, exchange-closed class restricts
every such edge to at most two monochromatic incidences at its endpoints.
A grouped exchange around a cycle of these edges would eliminate every
negative shore. Consequently all edges between the two extremal regions
form a disjoint union of paths.

This continues the [single-unit cut obstruction](ONE-UNIT-CUT-OBSTRUCTION.md).
It changes the bisection itself. The remaining path components do not yet
give a general elimination of negative shores, a response-preserving
contraction, or a bound on the graph's order.

## 1. Exact class and negative-shore family

Let $`G`$ be the original simple cubic minimum counterexample to the integer
five-flow conjecture, with $`n=|V(G)|`$. For a bisection $`A`$, put

```math
\sigma_A(S)=7|S|-5|A\cap S|-3e_G(S).
```

Suppose $`\sigma_A(S)\ge-1`$ for every shore $`S`$. Its whole-set and
empty-set residuals are zero. Write $`\mathcal B_A`$ for the family of
negative shores; every member has residual $`-1`$. It is nonempty by the
[balanced-valuation criterion](ONE-UNIT-CUT-OBSTRUCTION.md#1-a-private-integer-flow-leaves-at-most-one-unit-of-deficit)
and the assumption that $`G`$ has no five-flow.

The graphic identity is

```math
\sigma_A(S)+\sigma_A(T)
=\sigma_A(S\cap T)+\sigma_A(S\cup T)
 +3e_G(S\setminus T,T\setminus S). \tag{E1}
```

For two negative shores, E1 forces their intersection and union to have
residual $`-1`$, and their difference regions to be nonadjacent. In particular

```math
R_A=\bigcap\mathcal B_A,\qquad W_A=\bigcup\mathcal B_A
```

are themselves negative, with nonempty $`R_A\subseteq W_A\subsetneq V(G)`$.
The [saved component argument](ONE-UNIT-CUT-OBSTRUCTION.md#2-all-negative-shores-uncross-at-once)
makes $`G[R_A]`$ and $`G[V(G)\setminus W_A]`$ connected.

Every negative shore $`S`$ has only selected-to-unselected boundary edges.
Indeed, if an unselected $`x\in S`$ had an exterior neighbor, then

```math
\sigma_A(S\setminus\{x\})=-1-7+3d_S(x)\le-2.
```

If a selected $`y\notin S`$ had an interior neighbor, then

```math
\sigma_A(S\cup\{y\})=-1+2-3d_S(y)\le-2.
```

Both contradict the assumed residual bound. Thus every negative shore is
a union of entire monochromatic components. This applies to the whole
family, not only its two extrema.

Call $`A`$ **edge-supported** when some edge $`pq`$ has
$`p\in R_A`$ and $`q\notin W_A`$. Then $`p\in A`$ and $`q\notin A`$.
This class is nonempty: the saved private-flow construction for an edge
$`uv`$ gives a bisection whose every negative shore contains $`u`$ and
omits $`v`$, so $`uv`$ supports it. The restriction is explicit: an
arbitrary unit-defect bisection need not have such an edge.

## 2. The exchange and its complete new family

Fix an edge $`pq`$ supporting $`A`$, with $`p\in A`$, and set

```math
A'=(A\setminus\{p\})\cup\{q\}.
```

This is a different bisection. For every shore $`T`$ containing $`q`$
and omitting $`p`$, apply E1 with $`R_A`$. Their intersection omits $`p`$
and so is not negative; their union contains $`q`$ and so is not negative.
The edge $`pq`$ joins their difference regions. Consequently

```math
\begin{aligned}
\sigma_A(T)-1
&=\sigma_A(T\cap R_A)+\sigma_A(T\cup R_A)
  +3e_G(T\setminus R_A,R_A\setminus T)\ge3,
\\ \sigma_A(T)&\ge4.
\end{aligned}
\tag{E2}
```

The residual change is exactly

```math
\sigma_{A'}(T)=\sigma_A(T)+5\mathbf1[p\in T]-5\mathbf1[q\in T].
\tag{E3}
```

E2 proves $`\sigma_{A'}\ge-1`$. Every old negative shore contains $`p`$
and omits $`q`$, so becomes residual four. Conversely, the complete new
negative family is

```math
\mathcal B_{A'}=
\{T:q\in T,\ p\notin T,\ \sigma_A(T)=4\}. \tag{E4}
```

If this family were empty, $`A'`$ would give a five-flow. Under the standing
counterexample assumption it is nonempty, and $`pq`$ supports $`A'`$ with
its roles reversed: $`q\in R_{A'}`$ and $`p\notin W_{A'}`$. Thus the
exchange stays inside the edge-supported class.

For **every** $`S\in\mathcal B_A`$ and $`T\in\mathcal B_{A'}`$, E1
has left side $`-1+4=3`$. The intersection omits $`p`$, the union contains
$`q`$, and $`pq`$ joins the difference regions. All lower bounds are attained:

```math
\sigma_A(S\cap T)=\sigma_A(S\cup T)=0,\qquad
E_G(S\setminus T,T\setminus S)=\{pq\}. \tag{E5}
```

The same intersection and union have residual zero for $`A'`$, by E3.
Empty intersections and full unions are allowed. These are simultaneous
identities for two explicitly related witnesses; independently constructed
prescribed-pair witnesses are not identified with each other.

## 3. A nonvacuous extremal consequence

Choose $`A`$ minimizing the number $`m_A`$ of monochromatic edges over the
finite nonempty edge-supported class. Let $`d_A^{\mathrm{mono}}(v)`$ count
monochromatic incidences at $`v`$. For any edge $`pq`$ from $`R_A`$ to
$`V(G)\setminus W_A`$, the edge $`pq`$ remains bichromatic after the
exchange. The other four endpoint incidences toggle their monochromatic
status. Hence

```math
m_{A'}-m_A=4-2\bigl(d_A^{\mathrm{mono}}(p)+d_A^{\mathrm{mono}}(q)\bigr).
\tag{E6}
```

Since $`A'`$ stays in the class, minimality yields the restriction

```math
d_A^{\mathrm{mono}}(p)+d_A^{\mathrm{mono}}(q)\le2
\quad\text{for every edge }pq\text{ from }R_A\text{ to }V(G)\setminus W_A.
\tag{E7}
```

There is at least one such edge by the class definition. This changes
$`A`$ at both vertices, and E6 measures an actual change in monochromatic
edges. However, E7 only restricts an extremal obstruction. When the sum
equals two, the swap preserves this objective; when it is smaller, the
swap increases it. No termination or improvement is asserted in those cases.

## 4. What cyclic-six connectivity says about the exchanged cores

Take $`S=R_A`$ and $`T=R_{A'}`$ in E5, and put $`I=S\cap T`$ and
$`U=S\cup T`$. Both cores are connected. Their difference regions have
exactly the edge $`pq`$ between them. If $`I`$ were empty and $`U=V(G)`$,
then $`pq`$ would be a bridge. Thus at least one of $`I`$ and
$`V(G)\setminus U`$ is nonempty.

For any nonempty proper zero-residual shore $`Z`$,

```math
3|\delta_G(Z)|=5\bigl(2|A\cap Z|-|Z|\bigr),
```

so its cut size is a positive multiple of five. In a cyclically
six-edge-connected cubic graph, a five-cut has a forest shore. The cubic
forest identity $`|\delta_G(X)|=|X|+2c(X)`$, where $`c(X)`$ counts
components, makes that shore a three-vertex tree. The residual identity
then says either that $`Z`$ is a selected three-vertex path, or that its
complement is an unselected three-vertex path.

Since $`p\in A\setminus I`$, the second alternative cannot occur for
$`I`$. Since $`q\in U\setminus A`$, the first cannot occur for $`U`$.
Therefore each nonempty exchanged barrier has the following form:

* $`I`$ is a selected three-vertex path, or $`|\delta_G(I)|\ge10`$.
* $`V(G)\setminus U`$ is an unselected three-vertex path, or
  $`|\delta_G(U)|\ge10`$.

The empty-barrier exceptions remain. These statements do not eliminate
either alternative. Cyclic-six connectivity therefore does not make E5
a contradiction or bound the barriers' orders. Contracting them still
requires their [complete charged response](ONE-UNIT-CUT-OBSTRUCTION.md#4-the-allocation-defect-and-the-missing-augmentation).

## 5. A grouped cycle exchange forces a linear supporting forest

Use any bisection $`A`$ satisfying Section 1's unit residual bound; it need
not be edge-supported or extremal. Put $`C=V(G)\setminus W_A`$ and retain
all edges between $`R_A`$ and $`C`$. Every such edge joins a selected
vertex in $`R_A`$ to an unselected vertex in $`C`$.

If a shore $`T`$ omits a vertex of $`R_A`$ and contains a vertex of $`C`$,
then for every old negative shore $`S`$, neither $`S\cap T`$ nor
$`S\cup T`$ is negative. Equation E1 therefore gives

```math
\sigma_A(T)\ge1+3e_G(S\setminus T,T\setminus S).
\tag{E8}
```

Suppose the retained edges contain a simple cycle. Write its selected
vertices as $`P=\{p_1,\ldots,p_k\}\subseteq R_A`$ and its unselected
vertices as $`Q=\{q_1,\ldots,q_k\}\subseteq C`$. Flip all its vertices:

```math
A'=(A\setminus P)\cup Q,\qquad
d_T=|Q\cap T|-|P\cap T|,\qquad
\sigma_{A'}(T)=\sigma_A(T)-5d_T.
\tag{E9}
```

The new set is a bisection. If $`d_T\le0`$ and $`T`$ was nonnegative,
its residual cannot decrease. If $`T`$ was negative, it contains all
of $`P`$ and none of $`Q`$, so $`d_T=-k`$ and its new residual is
$`-1+5k>0`$.

If $`d_T>0`$, the shore omits some $`p_i`$ and contains some $`q_i`$,
so E8 applies. On the chosen cycle, let $`a_T`$ count edges from
$`Q\cap T`$ to $`P\setminus T`$, and let $`b_T`$ count edges from
$`P\cap T`$ to $`Q\setminus T`$. The cycle degree balance gives
$`a_T-b_T=2d_T`$. All $`a_T`$ edges cross the two difference regions
in E8, for every old negative $`S`$. Thus

```math
\sigma_{A'}(T)\ge1+6d_T-5d_T=1+d_T>0.
\tag{E10}
```

Every shore now has nonnegative residual. The balanced-valuation
criterion supplies a nowhere-zero five-flow, contradicting the choice
of $`G`$. This is a grouped augmentation, so the graph of edges
between $`R_A`$ and $`C`$ is acyclic.

That graph also has maximum degree two. If a vertex $`p\in R_A`$ had
all three edges into $`C`$, connectedness of $`G[R_A]`$ would force
$`R_A=\{p\}`$, whose residual is two. Similarly, a degree-three
vertex $`q\in C`$ forces $`C=\{q\}`$. Complement symmetry then gives

```math
\sigma_A(W_A)=\sigma_{V(G)\setminus A}(\{q\})=2,
```

again contradicting negativity. Therefore the supporting edges form a
linear forest, possibly empty. This conclusion requires no cyclic-six
or monochromatic-edge optimization hypothesis. It bounds neither the
remaining path lengths nor the orders of the two extremal regions.
A subsequent [optimization over all unit-defect bisections](BOUNDED-SUPPORT-PATHS.md)
bounds each supporting path by five vertices. That conclusion uses a
larger optimization class than Section 3 and does not bound the regions.

## Written-proof review

On November 30, 2026, the coordinating researcher and independent
three-flow researcher passed the complete actual scratch proof, including
the edge-supported class, complete new negative family, simultaneous E5
identities, extremal quantifier and cyclic-six exceptions. The argument
uses the saved cut identity, private-flow construction and balanced-valuation
criterion; no new external theorem is invoked. Both researchers also
passed saved Sections 1–4 and their navigation and README integration.
Both independently passed the actual grouped-cycle scratch proof added
in Section 5, followed by the saved Section 5 and revised lead/README
integration.
No numerical test or Lean verification was run. The conditional cycle
augmentation does not supply a general augmentation or finite-core bound.
