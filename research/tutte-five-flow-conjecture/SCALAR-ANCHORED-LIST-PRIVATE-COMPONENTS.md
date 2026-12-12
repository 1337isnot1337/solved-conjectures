# Four scalar pencils with a common marked-root budget

**Reviewed partial research, December 1, 2026.**
The actual list-critical graph has an ordinary nowhere-zero flow.
Using it as one fixed reference gives a simultaneous normalization
of every unmarked-edge private witness. For six forbidden values,
the four scalar pencils have at most two extra support components
in total. At least two fixed pencils are connected for every private
index, with fixed marked roots. This is a support restriction, not
a graph-order bound or a list-repair theorem.

## 1. The actual lists and one fixed ordinary flow

Use the connected simple cubic graph $`Q`$ and actual lists from
[SF6–8](SATURATED-FOREST-AND-LIST-FLOW-CORE.md#3-private-rows-bound-every-path-and-preserve-its-exact-list).
Fix an orientation of all its physical edges. For each edge $`a`$,
write

```math
A_a=\mathbb F_5^*\setminus F_a,\qquad
D=\{a:F_a\ne\varnothing\},\qquad q=\sum_a|F_a|.
```

Every $`A_a`$ is nonempty. There is no conserved list flow, whereas
SF8 supplies an ordinary nowhere-zero conserved flow $`t`$ on $`Q`$.
Fix this $`t`$ throughout. For every unmarked edge $`e\notin D`$,
the actual SF7 family gives a conserved flow with unique zero $`e`$
and all other values in their lists. Let $`\Omega_e`$ be the finite
nonempty set of all such flows. No rescaling of a member of
$`\Omega_e`$ is assumed to preserve its lists.

For each $`\lambda\in\mathbb F_5^*`$, define its bad marked edges

```math
B_\lambda=\{a:\lambda t_a\in F_a\}.
\tag{SA1}
```

Every $`B_\lambda`$ is nonempty, since otherwise $`\lambda t`$
would be a list flow. For each forbidden incidence $`(a,v)`$ with
$`v\in F_a`$, precisely one scalar, $`\lambda=v/t_a`$, puts
$`a`$ in $`B_\lambda`$. Consequently

```math
\sum_{\lambda\in\mathbb F_5^*}|B_\lambda|=q,\qquad q\ge4.
\tag{SA2}
```

The sets need not be disjoint as sets of edges: different forbidden
values on one edge can belong to different scalars. All counts in
SA2 retain those forbidden incidences.

## 2. One optimization works for all four scalars

At a vertex $`v`$, compare the complete outward three-entry rows of
a flow $`f`$ and the fixed flow $`t`$. Put

```math
M_t(f)=\#\{v:f(v)=\alpha t(v)
                  \text{ for some }\alpha\in\mathbb F_5^*\}.
\tag{SA3}
```

For each unmarked $`e`$, choose $`f_e\in\Omega_e`$ maximizing
$`M_t`$. The choices can be made simultaneously, since the same
fixed reference is used and the finite choices are independent.
Equivalently, maximize $`\sum_{e\notin D}M_t(f_e)`$ over their
product. This objective is separate from the earlier original-graph
private-family and original-allocation minima.

Fix $`e`$ and a nonzero scalar $`\lambda`$, and let
$`h=f_e-\lambda t`$. Its support is the spanning graph of its
nonzero physical edges; isolated vertices are ignored when counting
components. The edge $`e`$ belongs to this support, because
$`h_e=-\lambda t_e\ne0`$. Every edge of $`B_\lambda`$ also belongs:
$`f_e`$ obeys its list there, while $`\lambda t`$ does not.

**SA4.** Every edge-containing component $`C`$ of this support meets
$`B_\lambda`$. Suppose it did not. Every physical edge crossing the
vertex boundary of $`C`$ has $`h=0`$. Copy $`\lambda t`$ onto all
physical edges internal to $`C`$, including any internal edge where
$`h=0`$, and leave all other values at $`f_e`$. Boundary values agree,
so the result is conserved at every vertex of $`Q`$.

The copied internal values obey every list: $`C`$ has no edge in
$`B_\lambda`$. They are all nonzero. If $`C`$ contains $`e`$, this
removes the unique zero and gives a list flow, a contradiction. If
it does not contain $`e`$, it avoids both endpoints of $`e`$, since
$`h_e\ne0`$. The copy therefore remains in $`\Omega_e`$.

In the latter case it strictly increases SA3. All rows at vertices
of $`C`$ become proportional to $`t`$, and all other rows are
unchanged. To see strictness, $`C`$ is a proper vertex set: some
edge of the nonempty $`B_\lambda`$ belongs to another support
component. Connectivity of $`Q`$ gives a physical boundary edge
at some $`v\in C`$. Its nonzero current satisfies
$`f_e=\lambda t`$, whereas $`v`$ has a nonzero incident
$`h`$-edge. If the old complete row were proportional to $`t`$,
the boundary coordinate would force proportionality scalar
$`\lambda`$, contradicting that nonzero $`h`$-edge. Thus at
least this old row was not counted by SA3. Maximality is contradicted.

This proof uses the same $`f_e`$ and same objective for every
$`\lambda`$. It neither rescales the old private flow nor assumes
that a scalar multiple of a list flow remains admissible.

## 3. The total component budget and common roots

Let $`c_{e,\lambda}`$ count the edge-containing components of
$`\mathop{\mathrm{supp}}(f_e-\lambda t)`$. Every such component
is bridgeless: a bridge with nonzero current in a conserved support
would contradict conservation summed over one of its shores.
SA4 assigns a different bad edge to each component, so

```math
1\le c_{e,\lambda}\le |B_\lambda|,
\qquad
\sum_{\lambda\in\mathbb F_5^*}
       (c_{e,\lambda}-1)\le q-4.
\tag{SA5}
```

The component containing $`e`$ is the main component in each
pencil. Thus SA5 bounds the total number of other components in
all four pencils for this same private flow.

In the actual six-deficit case, the four positive integers
$`|B_\lambda|`$ have sum six. Their multiset is either
$`\{3,1,1,1\}`$ or $`\{2,2,1,1\}`$. At least two fixed scalars
therefore have singleton bad sets. For each such scalar write
$`B_\lambda=\{d_\lambda\}`$. For EVERY unmarked index $`e`$,
the chosen private flow then satisfies

```math
\mathop{\mathrm{supp}}(f_e-\lambda t)
\text{ is connected and bridgeless, and contains }e,d_\lambda.
\tag{SA6}
```

These scalars and marked roots are independent of $`e`$; two roots
may be the same physical marked edge. Moreover $`\lambda t`$ itself
is a nonzero-forbidden private witness at $`d_\lambda`$: it is
nonzero everywhere and violates only that edge's list. Thus SA6
uses two or more fixed actual permitted single-violation references,
not arbitrarily chosen external vectors.

The construction differs from
[GF's private/private normalization](GLOBAL-PRIVATE-FLOW-FAMILY.md#3-symmetric-copies-cancel-every-third-witness-contribution):
the reference $`t`$ is everywhere nonzero, its four scalings can
violate the lists, and those exact violations pay for the remaining
components. No scaled-copy argument discards them. The conclusion
does not bound component size, cycle rank, the number of private
indices, or the order of $`Q`$. Further forcing must use the shared
marked roots and actual physical constraints, rather than replacing
SA5 by a finite-order assertion.

## Written-proof review

The author, coordinating reviewer and independent three-flow reviewer
each read and passed the entire SA1–6 proof at
`11ef8c1ef1db7fea8481d481e0b79c6b1259918d7ebedc19a2c5e9c93d32140e`.
The author and three-flow reviewer reopened the exact SF6–8 source
and full GF component-copy calculation. The reviews checked the
literal lists in both copy cases, strict boundary-row gain, common
four-scalar objective, forbidden-incidence count and fixed roots.
The author and three-flow reviewer read the final durable conversion
and complete navigation addition. Reversing only the lead, relative
links and review-record changes reproduces the exact fully reviewed
proof hash. Scoped Markdown, repair-idempotence, exact dependency
headings and Pandoc checks passed. No numerical theorem verification,
formal verification, external theorem or core-order bound is claimed.
