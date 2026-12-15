# A choice between a path and a common induced graph with movable attachments

[ProofAtlas 407](https://www.proofatlas.ai/open-problems/#problem-top500-omission-w045049-edge-reconstruction-conjecture)
· [Issue 2444](https://github.com/1337isnot1337/solved-conjectures/issues/2444)
· [First layer and signed equation](README.md) · [Path reduction](REDUCTION.md)

Let $G,H$ be a hypothetical nonisomorphic pair with equal edge decks,
at least four edges, and original isolates stripped. In each graph
write $L$ for the vertices of minimum degree $d$, $K$ for the graph
induced on the others, $T$ for the vertices of degree $d$ in $K$,
and $W$ for the remaining vertices of $K$. By the first-layer bound
all degrees in $K$ are at least $d$. Let $q$ count edges between $L$
and $W$.

**Theorem for positive $q$.** If either graph has $q>0$, both do.
They can be labelled so that they agree everywhere except between
$L$ and $W$. For any given incidence between $L$ and $W$ we can
obtain the opposite type just by moving its $W$ end to another vertex
of the same degree in $K$. The [symmetry bounds](#symmetry-bound)
below apply to the common graph after erasing these incidences.

## What stays fixed in a move

The multiset of unordered pairs of endpoint degrees is determined
by the edge deck, by subtracting the degree histograms of the cards.
In particular for every $j>d$ the number of edges from $L$ to
vertices of degree $j$ is fixed.

Suppose $a$ is low (belongs to $L$) and $ay$ is an edge with $y$
of degree $j\ge d+2$. In the card without $ay$, the other type
must join $a$ to some $z$ of current degree $j-1$, distinct from $y$.
The low set and $K$ are unchanged. If $r_v$ counts low neighbors
before the move, the change in the number of low edges to degree $j$
is $r_z+1-r_y$. Thus $r_z=r_y-1$ and $y,z$ have the same degree
in $K$. This argument works for completions of either type.

In particular an edge from $L$ to $W$ always allows such a move,
since its nonlow endpoint has degree at least $d+2$. This proves
the move assertion whenever either value of $q$ is positive.
It also shows that $q=0$ in one graph implies $q=0$ in both.

## Symmetry bound

Assume $q>0$. Let $B$ be the common graph with all $L$ to $W$
edges erased, marking $L$ as a set. The induced $K$ determines
$T,W$. Let $A$ be the group induced on $K$ by the automorphisms
of this marked $B$. Write $p$ for the number of vertices of $L$
with an erased incidence. We have the following bounds.

* $|A|\ge p$.
* If in both types the $p$ affected low vertices have pairwise
  distinct full neighborhoods, then $|A|\ge 2^{p-1}$.
* For each subset $S$ of $T$, let $m_S$ count affected low vertices
  whose neighbors in $B$ are exactly $S$. Then
  $|A|\prod_S m_S!\ge 2^{q-1}$.

In particular these use only the symmetries of $K$ that preserve
the multiset of low attachments to $T$. No labelling of low vertices
is required for the first two inequalities.

### Signed polynomials

Index possible erased incidences by pairs $av$ with $a\in L$,
$v\in W$. On sets $E$ of $q$ incidences put $h(E)=f(B+E)$,
with the [signed weights](README.md#the-signed-equation-on-paths),
requiring the specified low set. Use zero unless $B+E$ has precisely
that low set. For any set $D$ of $q-1$ incidences,
```math
 \sum_{E\supset D}h(E)=0.
```
If a summand is nonzero, the move rule applied to its deleted
incidence places **every** completion in this slice of the
signed card equation. Summing over larger $D$ gives the same
identity for all $|D|\lt q$.

Fix a supported set $E_0$. Inclusion and exclusion gives
```math
 \sum_{E\cap E_0=J} h(E)=(-1)^{q-|J|}h(E_0)
 \qquad (J\subseteq E_0).
```
Thus at least $2^{q-1}$ labelled completions of either sign occur.
Those of one sign are a single orbit of the marked automorphisms
of $B$, since every isomorphism preserves the low set, $K$, and
the erased edge class. For each action on $K$, permuting low
vertices of identical fixed neighborhood contributes at most
$\prod_S m_S!$ choices. Unaffected vertices contribute no choices.
This proves the third bound.

Now forget the labels of the affected vertices of $L$. A row is
the **full** neighborhood in $K$ of one such vertex. A multiset
$M$ of $p$ rows, with the fixed unaffected neighborhoods, determines
the graph up to permutations of the low labels. Hence the two
row-multiset orbits under $A$ are disjoint. Put
$w(M)=\sum_{E:M(E)=M}h(E)$, where $M(E)$ lists the rows.
This weight is constant and nonzero on each orbit, with opposite
signs and equal total absolute mass across the two orbits.

For any multiset $J$ of fewer than $p$ rows,
```math
 \sum_M w(M)\prod_R\binom{M_R}{J_R}=0,
```
where $R$ ranges over row types and subscripts denote multiplicities.
Indeed each choice counted in the product prescribes complete
neighborhoods for fewer than $p$ affected vertices. Sum first
over the choices of those labelled vertices and their prescribed
rows. Incompatible prescriptions have no contributions. Otherwise
requiring the indicated incidences fixes those rows, since each
must have full degree $d$. There is an unprescribed affected
vertex, so fewer than $q$ incidences were specified and the
preceding signed identity applies.

The products of these binomial polynomials span all polynomials
of degree below $p$ in the multiplicities. Therefore a uniformly
random element of $A$ applied to the first or second row multiset
gives the same moments up to order $p-1$ for every linear
combination of multiplicities. Choose one such combination
injective on this finite set, for example place values in base
$p+1$. If $|A|\lt p$, Newton's identities would recover the same
multiset of $|A|$ values in both cases, contradicting disjointness.
This proves the first bound, including when rows coincide.

When all rows are distinct in each completion, the last binomial
identity simply sums over sets containing $J$. The same inclusion
and exclusion on a reference set of $p$ rows forces at least
$2^{p-1}$ row sets of each sign, proving the second assertion.

These conditions leave open graphs with sufficient symmetry. The [scope correction](AUDIT.md) explains why the hypothesis on $q$ matters.
