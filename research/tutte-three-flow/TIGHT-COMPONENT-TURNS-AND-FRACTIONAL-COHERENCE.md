# Tight-component turns and fractional coherence

**Reviewed partial research, December 1, 2026.** In the full physical
orientation fiber, an extreme fractional coherent-path obstruction
must contain an actual path with multiple net turns across the new
tight components. Merely separating many tight components is not
enough. This gives a conditional integrality criterion, not a bound
on the number of exceptional paths.

## 1. The component conservation matrix is integral

Use [FC1--8](FRACTIONAL-COHERENCE-AND-TIGHT-COMPONENTS.md) on a
loopless physical multigraph $`H`$ with fixed outgoing totals
$`d`$ and feasible orientation $`D_0`$. Here EVERY free edge has
both endpoints allowed, and every candidate path has both coherent
directions allowed. Fixed physical edges may have been removed only
after subtracting their actual outgoing contributions from $`d`$.
Paths are simple and edge-disjoint; they may share vertices.

Fix feasible $`x`$ and a feasible endpoint allocation. Let
$`\mathscr C`$ be the strongly connected components of its
positive-arc graph. A positive-capacity two-ended edge joining
different components allocates all its capacity to exactly one end:
otherwise its two positive arcs would merge the components. Orient
it in that direction. Orient zero-capacity original or macro edges
arbitrarily. Edges within one component have quotient incidence zero.
Write $`a_e\in\mathbb Z^{\mathscr C}`$ for the incidence column
of an original edge and $`a_P^*`$ for its path's macro edge, using
outgoing-minus-incoming signs. Define

```math
w_P=\frac12\left(\sum_{e\in P}a_e-a_P^*\right).
\tag{FT1}
```

This is an INTEGER vector. Modulo two, signs do not matter. At each
component the number of original path incidences is congruent to
the number of its path endpoints there, which is the macro-edge
incidence parity. Its coordinate sum is zero. This also covers an
endpoint pair in one component and any repeated visits to a component.

The fractional compression preserves the integer divergence at every
physical vertex: its capacity-degree falls by $`2x_P`$ for an
interior passage while its outgoing demand falls by $`x_P`$; at
a path endpoint both quantities are unchanged. Put

```math
s_C=\sum_{v\in C}(2d(v)-\deg_H(v)).
```

Within-component arcs cancel. Component conservation is therefore

```math
\sum_{P}x_Pw_P=b,\qquad
b=\frac12\left(\sum_{e\in E(H)}a_e-s\right)
\in\mathbb Z^{\mathscr C}. \tag{FT2}
```

For the last integrality assertion compare the chosen quotient
orientations with $`D_0`$: the latter's quotient divergence is
exactly $`s`$, and reversing any original edge changes its column
by twice an integer incidence vector. Arbitrary directions chosen
for zero-capacity edges cancel in FT2, because their corresponding
path has $`x_P=1`$, or their macro has $`x_P=0`$.

## 2. Extremality forces independent turn columns

Let $`\mathcal I=\{P:0<x_P<1\}`$. For these paths all original
and macro capacities are positive, so their quotient directions and
$`w_P`$ have no zero-capacity choice. If $`Y`$ is any union of
components that is outgoing-closed, all positive crossing arcs point
into $`Y`$. The full two-ended path penalty is

```math
\gamma_P(Y)=\frac{|\delta_P(Y)|-
 \mathbf1[\text{exactly one endpoint of }P\text{ lies in }Y]}2
             =-\sum_{C\subseteq Y}w_P(C),\qquad P\in\mathcal I.
\tag{FT3}
```

The first equality follows by counting the components of $`P[Y]`$;
the second follows from the incoming quotient directions. FC proves
that the tight cuts are precisely these outgoing-closed unions.
At an extreme point their coefficient rows restricted to
$`\mathcal I`$ have full column rank: a kernel perturbation would
preserve every tight equality and both strict bounds on those
variables, and sufficiently small perturbations preserve all
remaining inequalities. FT3 consequently implies

```math
\{w_P:P\in\mathcal I\}\text{ is linearly independent over }
\mathbb R. \tag{FT4}
```

After the variables equal to zero or one are moved to the right,
FT2 gives an integer right-hand side for this independent column
system. This uses component conservation, not only a rank estimate.

## 3. Each fractional obstruction has a multiple-turn path

Call a nonzero column ordinary if it is $`e_C-e_{C'}`$ or its
negative for two distinct components. Independent ordinary columns
are the incidence columns of a forest: any undirected cycle gives
a signed dependence, while tree columns are independent. An
equation with that forest matrix and integer right-hand side has
integer edge values, by successively removing leaves.

Build an incidence bipartite graph whose nodes are the fractional
paths and the components where their $`w_P`$ coordinate is nonzero.
No path node is isolated by FT4. Every connected component containing
fractional paths must contain a nonordinary column. Otherwise its
columns form a forest and its block of FT2 forces all those
$`x_P`$ to be integers, contradicting $`0<x_P<1`$. **FT5**

An integral zero-sum column that is nonzero and nonordinary has either
a coordinate of absolute value at least two, or at least four nonzero
coordinates. Consequently every connected fractional obstruction
contains a candidate path with

```math
\max_C|w_P(C)|\ge2
\quad\text{or}\quad
|\{C:w_P(C)\ne0\}|\ge4. \tag{FT6}
```

These are physical path-incidence conditions on the actual tight
components. If a path visits each component in a single interval,
its FT1 coordinates have absolute value at most one: an internal
interval has at most two crossing path incidences, while an endpoint
interval has one path incidence and the macro incidence. In this
case FT6 requires at least four components with nonzero net turns.

In particular, an extreme point is integral if every one of its
fractional paths visits each tight component in a single interval
and has nonzero FT1 coordinates on at most three components. More
generally every fractional block is attached to an exceptional path
of FT6. Independent ordinary columns can still form arbitrarily long
trees around such an exceptional column; no bound on the total
fractional coordinates follows from this lemma alone. No condition
in FT6 has yet been excluded by the original private-row family.

## Written-proof review

The author, coordinating reviewer and five-flow reviewer read and
passed the complete FT1--6 workpad at
`fcf4111ca25ec92a593f0e04dd4f67cd3ba609d37f1de9132e1fb3b30b771ca6`.
The author checked component conservation against the actual FC
network and tight-cut definition. The five-flow reviewer reopened
FC1--9, including the positive-arc SCC and extremality arguments.
The coordinating reviewer checked the complete proof, including the
integer right-hand side. The parity, tight-row identity, independent
columns and forest integrality argument were checked. The full
all-two-endpoint assumption and absence of an original-source bound
on exceptional paths remain explicit. No Lean verification or new
external theorem is imported.
