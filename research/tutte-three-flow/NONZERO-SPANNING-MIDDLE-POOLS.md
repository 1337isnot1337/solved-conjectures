# Forced nonzero physical middle pools with overlapping cycles

**Reviewed partial research, December 1, 2026.** At the same middle-first
minimum, a connected deletion order constructs a physical spanning pool
whose signed identity coefficient is exactly one. The pool may contain
overlapping cycles. Its explicit credit strengthens the whole-star
inequality without assuming that the full induced pool has a nonzero
coefficient or changing the source orientation.

The credit depends on the actual deletion degrees and edge directions.
It is not yet bounded below strongly enough to force a violating island
or bound the original graph order.

## 1. The actual source gives a connected deletion order

Keep the [conditional seven-owner source](SEVEN-OWNER-BOUNDARY-RESPONSE.md#1-exact-source-data),
its absent $`\beta_M`$ and the [middle-first minimum and complete whole-star return](GLOBAL-MIDDLE-BINARY-RESPONSE.md#1-the-full-physical-boundary-and-arbitrary-binary-reversals).
Let $`X\subseteq Z`$ be nonempty with its entire physical boundary ending
in $`R\cup C`$. Owners are allowed, as is $`X=Z`$. Write

```math
\begin{gathered}
n=|X|,\qquad c=\mathop{\rm comp}(\Gamma[X]),
\qquad h=e_\Gamma(X)-n+c,\qquad o=|X\cap(M\cup N)|.
\end{gathered}
```

Let $`t`$ count the triple terminals, $`b_{\rm low}`$ the physical incidence
count at one- and two-port terminals, and $`r_c`$ the rank of the actual
triple-terminal component columns in
[AR10](GLOBAL-MIDDLE-BINARY-RESPONSE.md#4-a-whole-star-inequality-from-a-literal-spanning-forest).
These quantities refer to the full original induced graph.

The graph $`\Gamma`$ is simple and connected, with maximum degree five.
Every cut whose two shores have at least two vertices has size at least
five, by the [actual EC3 cut bound](GAMMA-BOUNDARY-RIGIDITY.md#7-the-strengthened-cut-profile).
Its exceptional four-cuts are owner singleton stars.

**Connected deletion (SP1).** Every proper connected induced subgraph
$`H=\Gamma[Y]`$ with at least two vertices has a non-cut vertex of degree
at most four in $`H`$.

If $`H`$ has no cut vertex, some vertex has an original edge outside
$`Y`$, since $`\Gamma`$ is connected and $`Y`$ is proper. Its $`H`$-degree
is at most four. Otherwise take a leaf block $`B`$ with its unique cut
vertex $`a`$. If it is a bridge, its other endpoint is a non-cut vertex
of $`H`$ of degree one. Otherwise $`|B|\ge3`$, and every vertex of
$`B\setminus\{a\}`$ is a non-cut vertex of $`H`$.

If all those vertices had $`H`$-degree five, they would have no original
edge outside $`H`$ and no $`H`$-neighbor outside $`B`$. Thus their original
cut would consist only of edges to $`a`$. Since $`a`$ has an $`H`$-edge
outside $`B`$, that cut would have size at most $`\deg_\Gamma(a)-1\le4`$.
Its shore has at least two vertices, and its complement contains $`a`$
and a vertex outside $`Y`$. This contradicts EC3. Hence some vertex of
$`B\setminus\{a\}`$ has $`H`$-degree at most four. No owner singleton
was used as a nonsingleton shore.

Apply SP1 successively in each component of $`\Gamma[X]`$, deleting a
non-cut vertex until one remains. Each residual component is a proper
induced subgraph of $`\Gamma`$, and the remaining vertices of the original
component stay connected. Let $`d_i`$ be the residual degree at step
$`v_i`$, and $`n_j`$ the number of degree-$`j`$ steps. Exactly the last
vertex of each component has degree zero; all other degrees are in
$`\{1,2,3,4\}`$. Therefore

```math
n_0=c,\qquad \sum_i d_i=e_\Gamma(X),\qquad
h=n_2+2n_3+3n_4.\tag{SP2}
```

The order can be fixed from the graph alone. No graph is contracted,
and no physical incidence is removed from the original source.

## 2. A spanning pool with an empty-only binary null response

Keep the actual corrected orientation $`D`$ from AR1. At step $`v_i`$
consider only its edges to later vertices in the same component. Select
edges for a pool $`F`$ as follows:

* At degree one, select its edge.
* At degree two, select both if they point the same way at $`v_i`$;
  otherwise select either one.
* At degree three or four, select any two pointing the same way at
  $`v_i`$. Such a pair exists by the two-direction pigeonhole principle.
* At degree zero, select none.

Every internal physical edge is considered once. Let $`a_2`$ count the
degree-two steps with two co-oriented edges, and put

```math
s=n_3+n_4+a_2,\qquad |F|=n-c+s.\tag{SP3}
```

The pool spans exactly the original $`c`$ components. In reverse deletion
order, each non-last vertex is joined by at least one selected edge to
the already connected set of later vertices. Every nonpool internal edge
is held at its old current, and every external port remains physical.

**Binary rigidity (SP4).** No nonempty binary subset of the oriented
incidence columns of $`F`$ sums to zero in $`\mathbf F_3^X`$.

Suppose such a subset $`J`$ existed. Choose its earliest incident vertex
in the deletion order of a component meeting $`J`$. No $`J`$-edge joins
it to an earlier vertex. Every incident $`J`$-edge thus belongs to the at
most two co-oriented edges selected there. Its integer divergence is
$`+1,+2,-1`$ or $`-2`$, never zero modulo three. This is a contradiction.
The argument also holds at every owner: it uses literal incidence and
does not substitute an ordinary-degree equation for an owner equation.

Consequently the ambient group algebra gives

```math
[X^0]\prod_{e\in F}(1-X^{a_e})=1,\tag{SP5}
```

where $`a_e`$ is the old $`D`$ incidence column. The empty subset is the
only null subset. Equivalently, fixing every nonpool edge at its old
nonzero $`\mathbf F_3`$ current leaves the old current as the unique
assignment on $`F`$ with the same vertex boundary. This is a response
statement for this pool, not a replacement graph for $`\Gamma`$.

## 3. The physical whole-star inequality

Since $`F`$ spans the original induced components, its columns together
with all actual triple-terminal columns span a space of dimension
$`r=n-c+r_c`$. At the same middle-first minimum,
[AR7](GLOBAL-MIDDLE-BINARY-RESPONSE.md#2-the-entire-new-negative-family)
excludes every binary null support using any triple terminal. Hence the
identity coefficient of the product over $`F`$ and all $`t`$ terminal
factors is one by SP5. Every factor lies in the augmentation ideal $`I`$,
where $`I^{2r+1}=0`$. It follows that

```math
n-c+s+t\le2(n-c+r_c),\qquad
 t+s\le n-c+2r_c.\tag{SP6}
```

The complete AR degree ledger is

```math
3t+b_{\rm low}=3n+2c-2h-o.
```

Substitution gives

```math
\boxed{b_{\rm low}+o+2h-3s\ge5c-6r_c.}\tag{SP7}
```

This holds for every connected deletion order from SP1 and every
permitted pair choice, with $`s`$ evaluated in that order and the actual
old orientation. In particular $`s\ge n_3+n_4`$ gives the weaker,
orientation-independent guaranteed credit

```math
b_{\rm low}+o+2h-3(n_3+n_4)\ge5c-6r_c.\tag{SP8}
```

For connected $`X`$, $`r_c=0`$ and the right side is five. Every original
owner, mandatory port and omitted internal edge remains in the formula.
The full $`h`$ is not replaced by the selected pool's cycle rank $`s`$.
The number of internal edges fixed outside $`F`$ is exactly

```math
e_\Gamma(X)-|F|=h-s=(n_2-a_2)+n_3+2n_4\ge0.\tag{SP9}
```

Thus a degree-four step fixes two edges, a degree-three step one, and
an oppositely oriented degree-two step one. A co-oriented degree-two
step fixes neither. Successive vertex conservation forces every pool
current to its old value. This directly supplies SP5 without assuming
that the entire induced middle has a nonzero unweighted coefficient.

## 4. Overlapping cycles and the remaining forcing step

The construction permits overlapping cycles. For a purely algebraic
illustration, orient $`K_4`$ on $`1,2,3,4`$ from smaller to larger. In
that deletion order retain

```math
12,13;\qquad23,24;\qquad34.
```

These five edges form two triangles sharing edge $`23`$. Each deleted
vertex has co-oriented retained later edges, so their signed identity
coefficient is one. They have rank three and cycle rank two, whereas
every simple cactus on four vertices has cycle rank at most one. This
shows a strict possible pool-size improvement beyond the cactus
restriction. It does not claim this orientation occurs inside the
actual boundary-critical $`\Gamma`$. The six-edge top coefficient of
full $`K_4`$ is zero, consistent with its lack of proper three-colorings.

A directed cycle, conversely, contributes only a tree to this particular
construction: its first degree-two step has opposite incident directions.
The earlier NP even-cycle certificate can be stronger there. These
certificates may be used separately; SP7 is not asserted to dominate
every earlier cactus instance.

The new conclusion is a guaranteed nonzero physical pool with an explicit
credit from residual branching, even when cycles overlap. A sufficient
lower bound on that credit from the full source, forcing a violating
island or bounding all remaining graph order, is still missing. No
old Psi-first minimum, external Alon–Tarsi existence theorem or ordinary
graph replacement is imported.

## Written-proof review

The author, coordinating reviewer and independent five-flow reviewer
read and passed the complete SP1–SP9 draft at SHA-256
`7fbc3c330aeefc23fc90e77fa8c35489d2584d15c7cb7fa4a41c8b472e0581e1`.
Both reviewers reopened the actual EC3 proof; the five-flow reviewer also
reopened AR1–AR7 and its owner return. They checked the leaf-block argument,
spanning pool, empty-only binary response, exact rank and full induced
cycle-rank ledger, retaining the overlapping-cycle example's limited scope.
The author and both reviewers read the complete saved proof and the full
README navigation diff and passed them. The final change records those
completed reviews only. No numerical experiment, formal verification or
finite-core theorem is claimed.
