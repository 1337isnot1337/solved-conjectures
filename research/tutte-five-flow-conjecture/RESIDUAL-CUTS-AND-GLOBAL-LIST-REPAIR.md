# Three blocked cycle increments despite global list repair

**Reviewed partial research, December 1, 2026.**
The one-step residual cuts at a single violated list entry can coexist
at arbitrarily high girth and cyclic edge-connectivity. This remains
true with exactly six forbidden values on three disjoint two-edge
stars. A global scalar change repairs the first construction; a
second construction blocks all four scalars of its reference while
an explicit nonproportional flow still repairs every list.
Thus these cuts alone do not capture the absent-list-flow hypothesis
or the full private family in [SF6–8](SATURATED-FOREST-AND-LIST-FLOW-CORE.md#3-private-rows-bound-every-path-and-preserve-its-exact-list).
The construction does not realize that full source.

## 1. The exact one-cycle test

Fix orientations and nonempty lists $`A_a\subseteq\mathbb F_5^*`$.
Suppose a conserved nowhere-zero flow $`g`$ obeys every list except
one edge $`b=u v`$. Orient $`b`$ from $`u`$ to $`v`$.
For $`q\ne0`$ with $`g_b+q\in A_b`$, delete $`b`$ and put a
directed arc from $`x`$ to $`y`$ on every other physical edge
$`a=xy`$ for which its current in that outward direction plus
$`q`$ belongs to its list in that direction. The reversed list is
$`-A_a`$. Both, one or neither direction may occur.

**RC1.** A simple-cycle circulation with value $`q`$ on $`b`$
repairs all lists if and only if this residual graph has a directed
$`v`$-to-$`u`$ path. A path, together with $`b`$, is a simple cycle;
the permitted arcs say exactly that each changed edge keeps its list.
Conversely, removing $`b`$ from a legal simple cycle gives the path.
Using $`b`$ in the reverse direction is included by replacing
$`q`$ with $`-q`$.

If no such path exists, its reachable set is a forward-closed shore
containing $`v`$ and excluding $`u`$. Any other forward-closed shore
with these memberships is also a certificate. At an unmarked edge
crossing outward from such a shore, its outward current must be
$`-q`$: adding $`q`$ is forbidden only because the result would
be zero. Different $`q`$ may have different shores. No common
laminar structure or list repair is inferred from these certificates.

## 2. An explicit flow and all three closed shores

Let $`P`$ be the Petersen graph on vertices $`0,\ldots,9`$, with
the following ascending orientations and currents:

```math
\begin{array}{c|rrrrrrrrrrrrrrr}
a&01&04&05&12&16&23&27&34&38&49&57&58&68&69&79
\\ g_a&1&3&1&3&3&2&1&3&4&1&2&4&2&1&3.
\end{array}
\tag{RC2}
```

Every current is nonzero. The integer outgoing-minus-incoming sums
at the ten vertices, in order, are

```math
(5,5,0,5,-5,5,0,0,-10,-5),
```

so $`g`$ is conserved over $`\mathbb F_5`$.
Initially use $`A_{49}=\{2,3,4\}`$ and the full nonzero list
elsewhere. Write $`b=49`$, so its only legal nonzero increments
are $`q=1,2,3`$.

**RC3.** All three residual graphs have a closed shore separating
the head $`9`$ from the tail $`4`$. The following table gives the
shore and every outward edge other than the deleted $`b`$; currents
are expressed in the displayed outward direction.

```math
\begin{array}{c|c|c|c}
q&S_q&\delta^+(S_q)\setminus\{b\}&
        \text{outward currents}
\\ 1&\{5,7,9\}&50,58,72,96&4,4,4,4
\\ 2&V(P)\setminus\{4\}&04,34&3,3
\\ 3&\{6,9\}&61,68,97&2,2,2.
\end{array}
\tag{RC3}
```

In each row the currents equal $`-q`$, so all outgoing residual
arcs are absent. Each shore contains $`9`$ and excludes $`4`$.
RC1 rules out every legal simple-cycle repair. In all three cuts,
the outward current on the deleted edge is $`-1=4`$; the full
cut sums are respectively $`5\cdot4`$, $`2\cdot3+4`$ and
$`3\cdot2+4`$, all zero modulo five. The small side is respectively
the path $`5-7-9`$, the singleton $`4`$, and the edge $`6-9`$.
None is a cycle-separating cut.

**RC4.** There is a list flow: $`2g`$ is conserved and nowhere zero,
and its root value is $`2\in A_b`$. This repair changes the complete
flow; it is not one constant increment around a simple cycle. The
example disproves the implication from all three blocked cycle
increments to the absence of a list flow.

## 3. Finite covers of arbitrarily high girth

We give an explicit finite construction so that the phenomenon does
not rely on the short cycles of $`P`$. Its bipartite double cover
$`B`$ has vertices $`(v,\epsilon)`$ with $`v\in V(P)`$ and
$`\epsilon\in\{0,1\}`$. For each base edge $`vw`$, insert
$`(v,0)(w,1)`$ and $`(w,0)(v,1)`$. This cover is connected:
the Petersen graph is connected and has an odd cycle.

**RC5.** Here is a specified three-edge-coloring of $`B`$. A color
$`i`$ matches $`(v,0)`$ to $`(p_i(v),1)`$, where

```math
\begin{aligned}
p_1&=(1,0,3,2,9,7,8,5,6,4),
\\ p_2&=(4,2,7,8,3,0,1,9,5,6),
\\ p_3&=(5,6,1,4,0,8,9,2,3,7).
\end{aligned}
\tag{RC5}
```

Each displayed row is a permutation, and for every $`v`$ its three
entries are exactly the three neighbors of $`v`$ in RC2. Hence these
are disjoint perfect matchings covering all edges. Let $`\sigma_i`$
be the involution swapping the endpoints of each color-$`i`$ edge.

Fix $`N\ge12`$. On the finite radius-$`N`$ ball of the three-colored
cubic tree, let $`\rho_i`$ swap every color-$`i`$ edge and fix any
unmatched boundary vertex. Equivalently use reduced words of length
at most $`N`$ in the letters $`1,2,3`$, adding or removing the first
letter. A nonempty reduced word of length at most $`N`$ in the
$`\rho_i`$ does not fix the empty word: its successive operations
trace a nonbacktracking tree path of that length. This is the same
finite permutation construction as [IB1–3](SATURATED-FOREST-AND-LIST-FLOW-CORE.md#11-explicit-cubic-blocks-of-arbitrarily-high-girth).

Let $`K_N`$ be the finite subgroup of

```math
\mathop{\mathrm{Sym}}(V(B))
\times\mathop{\mathrm{Sym}}(\mathcal B_N)
\times\mathbb Z/2\mathbb Z
```

generated by $`\tau_i=(\sigma_i,\rho_i,1)`$. Take its right
Cayley graph $`H_N`$, with edges $`\{h,h\tau_i\}`$.
The generators are distinct nonidentity involutions. Therefore
$`H_N`$ is finite, connected, simple, cubic and bipartite. A simple
cycle gives a reduced identity word in the generators; its
$`\rho`$ coordinate excludes every length at most $`N`$.
Thus its girth is greater than $`N`$. Left translations make it
vertex-transitive. The cut-atom proof in IB3 gives edge-connectivity
three. **RC6**

For a fixed vertex $`v_0\in V(B)`$, define

```math
\pi_B(h)=\alpha^{-1}(v_0),\qquad
h=(\alpha,\beta,\epsilon)\in K_N.
\tag{RC7}
```

Then $`\pi_B(h\tau_i)=\sigma_i\pi_B(h)`$. Thus $`\pi_B`$
is a color-preserving local bijection onto $`B`$. It is onto because
the $`\sigma_i`$ act transitively on the connected colored graph
$`B`$. Composing with $`B\to P`$ gives a graph covering
$`\pi:H_N\to P`$. Lift each base edge orientation and its RC2
current. The three incident values at every lifted vertex are
exactly the corresponding base row, so the lifted $`g`$ is conserved
and nowhere zero. **RC7**

**RC8.** These covers also have arbitrarily high cyclic
edge-connectivity. We use the precise theorem of Nedela and Škoviera:
in a finite connected cubic vertex-transitive graph, cyclic
edge-connectivity equals girth. Consequently no edge cut of size
at most $`N`$ in $`H_N`$ separates two cycles.
[Atoms of cyclic connectivity in cubic graphs, Theorem 17, p. 498](https://dml.cz/bitstream/handle/10338.dmlcz/132921/MathSlov_45-1995-5_3.pdf).
This is a cited external theorem, not a conclusion drawn merely
from ordinary edge-connectivity.

## 4. The same three obstructions in every cover

Choose any lift $`b=uv`$ of the oriented base edge $`49`$.
Exclude only $`g_b=1`$ initially. The following physical shores
lift RC3 without taking the full preimages of its base shores.

For $`q=2`$, take $`S_2=V(H_N)\setminus\{u\}`$. The two
other edges entering $`u`$ have currents $`3=-2`$.
For $`q=1`$, lift the unique path $`9-7-5`$ starting at $`v`$
and take its three vertices as $`S_1`$. Every outgoing edge except
$`b`$ has current $`4=-1`$. For $`q=3`$, lift $`9-6`$ from
$`v`$ and use its two vertices as $`S_3`$; every other outgoing
edge has current $`2=-3`$. These lifted vertices are distinct, and
there are no extra edges between them, because the corresponding
base vertex sets induce precisely the indicated trees.
Each shore excludes $`u`$ and contains $`v`$. Thus all three
residual graphs remain blocked by RC1. Their cut sizes are again
three, five and four, with the indicated tree sides. **RC9**

**RC10.** If desired, make the total deficit exactly six, with all
deficient edges forming three disjoint two-edge stars. At $`u`$,
mark $`b`$ and one other incident edge. Choose two further centers
at distance at least three from $`u`$ and from one another, and mark
two edges at each. Such centers exist for $`N\ge12`$: a radius-two
ball in a cubic graph has at most ten vertices, while the girth
bound embeds a radius-six cubic tree with $`190`$ vertices.
At each of the five additionally marked edges $`a`$, exclude just
$`3g_a`$. Retain the exclusion $`g_b=1`$ at the root.

The three two-edge stars are vertex-disjoint. Every list is nonempty;
there are six forbidden incidences; every vertex has incident deficit
at most two. The original $`g`$ still violates exactly the root,
and $`2g`$ obeys every list, since $`2g_a\ne3g_a`$ for every
nonzero $`g_a`$. Tightening the other lists cannot create any new
residual arc, so all three closed-shore certificates persist.
The weighted girth inequality from SF also holds, since even the
unweighted girth exceeds twelve. Every signed cut-list sum is all
of $`\mathbb F_5`$: each cut has at least three edges, and any two
subsets of $`\mathbb F_5`$ of size at least three have full sumset,
by the pigeonhole principle. Adding the remaining nonempty lists
keeps that sumset unchanged.

## 5. A variant in which every scalar is blocked too

**RC11.** The same geometry admits six forbidden incidences with
all four scalar multiples of $`g`$ blocked, while a nonproportional
flow repairs the lists. Take $`N\ge16`$ and $`v_0=(4,0)`$ in RC7.
The identity vertex is then a chosen root tail $`u`$. Orient the
three colored matchings from the parity-zero class to parity one,
and give them respectively the currents

```math
(h_1,h_2,h_3)=(2,1,2).
\tag{RC11}
```

Their sum is zero in $`\mathbb F_5`$, so this defines a conserved
nowhere-zero flow $`h`$. The parity agrees with the second coordinate
of $`\pi_B`$, since each generator changes both parities.
At $`u`$, the outward color order is the base order $`49,43,40`$.
Thus the three ratios $`h_a/g_a`$ are respectively $`2,3,1`$.
At every vertex mapping to $`(2,0)`$, the outward color order is
$`23,27,21`$, and all three ratios are one. These statements follow
directly from RC2 and RC5 and do not depend on an edge's fixed
orientation.

Choose two lifts $`w,w'`$ of $`(2,0)`$ at distance at least three
from $`u`$ and each other. To justify this choice with a coarse
explicit bound, the girth embeds a radius-eight cubic tree with
$`766`$ vertices. Every fiber of the covering onto the connected
$`20`$-vertex graph $`B`$ has the same size, hence at least $`39`$.
The union of any two radius-two balls has at most twenty vertices.
Choose $`w`$ outside the first ball and $`w'`$ outside their union.

At $`u`$ exclude $`g_b=1`$ on the $`49`$ lift and $`2g_a`$ on
the $`40`$ lift. At $`w`$ exclude $`3g_a,4g_a`$ on its respective
$`23,27`$ lifts. At $`w'`$ exclude $`2g_a,3g_a`$ on its respective
$`23,27`$ lifts. All other lists are full. This again gives three
disjoint two-edge stars and six singleton exclusions. The ratios
above prove that $`h`$ obeys every list. The flow $`g`$ violates
only $`b`$, whereas the numbers of violations of
$`g,2g,3g,4g`$ are exactly $`1,2,2,1`$.

RC9's three closed shores remain valid because their blocked outward
increments still produce zero; further exclusions cannot unblock
them. All geometric and signed-cut-sum conclusions of RC10 remain.
Thus blocking all global scalars of this one reference, as well as
every one-cycle repair at its sole violated edge, still does not
imply absence of a list flow. No assertion is made about preceding
cycle changes that avoid the root and alter the reference itself.

## 6. The exact limitation of this diagnostic

The construction separates simultaneous one-cycle failure from the
global list-flow question even under strong geometric assumptions.
The residual cuts need not be large, cyclic, or incompatible with one
another: all three are certified by tiny tree configurations. A
further argument must use more than those cut certificates, such as
the full private family, compatibility among independent references,
or legal moves with differing increments on their support. RC11
already retains the absence of a scalar repair of its one reference.

In particular these examples do not satisfy the actual absent-list
premise: $`2g`$ repairs RC10 and $`h`$ repairs RC11. No private-family normalization,
original minimum, original-graph lift or finite-core lower bound is
transferred to them. They do not refute the five-flow conjecture.

## Review and source scope

The author and independent three-flow reviewer each read the complete
RC1–11 construction at
`b9fb52a6a56875cbb33f048915867981d94dc9de94ef57e96e26b08e4138a5fd`.
They checked all ten vertex equations, all three cut tables, the
matching permutations, covering-map convention, size and fiber counts,
and the RC11 local ratios and scalar counts. The coordinating reviewer
independently checked the proof arithmetic and finite-cover construction,
using the cited cyclic-connectivity theorem.

The author and three-flow reviewer each read the primary paper's
definitions on p. 484 and the whole statement and vertex-transitive
proof of Theorem 17 on p. 498, including its explicit dependence on
the earlier atom theorem. The entire external dependency proof was
not independently audited. The durable conversion changes only the
lead status, relative links and this review record; the mathematical
body is unchanged. The displayed finite calculations support the
written proof, not an exhaustive numerical theorem. No formal
verification or full-source countermodel is claimed.
