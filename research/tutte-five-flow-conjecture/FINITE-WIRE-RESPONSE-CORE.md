# A finite wire-response core at fixed leaf deficiency

Assume **both poles are reversed** at the full allocation minimum. For
each pairing below, the complementary-current sector has an exact finite
algebraic representation depending only on the unmatched-leaf count
$`u`$. A cubic multigraph retains

```math
k=u+4+o\le\frac32u+4,\qquad b=\frac32k\le\frac94u+6
```

vertices and named open wires, where $`o`$ counts odd-order nonpole
components of $`B=F\cup N`$. All latent closed-wire constraints admit
an exact boundary-support quotient with at most

```math
V_{\mathrm{alg}}=b+2\cdot4^{4^b}
```

wire variables and at most $`V_{\mathrm{alg}}^2/2`$ signed constraints,
in addition to the $`k`$ literal core equations. No width or wire-length
hypothesis is needed.

This is a conditional **algebraic** core, not a bound on the original
graph. The theorem does not bound $`u`$, cover standard poles, preserve
extension counts or include sectors with nonzero current exchange at a
deleted pair. A four-port graph-tensor obstruction below also prevents
turning the compressed constraints directly into ordinary graph gadgets.

Use the [four-objective minimum](POLE-REVERSAL-SURPLUS-EXCLUSION.md#1-refine-the-minimum-while-retaining-both-original-objectives),
the [PT pole components](POLE-TRANSPORT-AND-TWO-CHAIN-ROUTING.md#2-the-two-pole-components-are-explicit),
one actual maximum matching $`N`$ of the
[physical leaf graph](PHYSICAL-LEAF-DEFICIENCY.md#2-the-exact-matching-deficiency),
and $`B=F\cup N`$. PT gives two disjoint pole edges and $`B`$ degree
one or two at every vertex. Every edge outside $`B`$ is saturated.

## 1. Components and exact endpoint constraints

At an ordinary vertex of $`B`$ degree two, the exterior allocation is
zero in colour $`S`$ and three in colour $`U`$. For successive tail
allocations $`y_i`$ along an oriented $`B`$ component,

```math
y_i-y_{i-1}=\begin{cases}
-1&\text{at }S,
\\1&\text{at }U.
\end{cases}
\qquad y_i\in\{0,1,2,3\}.\tag{PW1}
```

Every $`B`$ cycle contains only ordinary vertices. Summing PW1 gives
equal colour counts, hence even order. An ordinary $`B`$ path has
unmatched leaves at its ends. The first endpoint gives $`y_1=2`$ at
$`S`$ or $`1`$ at $`U`$; the last gives $`y_{n-1}=1`$ at $`S`$
or $`2`$ at $`U`$.

For an even-order path, pair only its interior vertices consecutively.
Opposite signs on each pair reset the height to its baseline
$`y_1\in\{1,2\}`$. Either orientation of each pair stays in
$`\{0,1,2,3\}`$, and the end conditions agree exactly when the endpoint
colours are opposite. Pairing **all** path vertices instead resets at
fictitious height zero or three and forces every pair to have the same
orientation. That stronger restriction is not used.

There are $`u/2`$ nonpole path components, the two pole-edge components
and some even cycles. A nonpole path with equal-colour endpoints has
odd order and colour imbalance three in their colour; a path with
opposite endpoints has even order and imbalance zero. Indeed PW1
telescopes over its interior, and the two endpoint contributions give
these exact totals. The two reversed pole edges contribute opposite
imbalances two and minus two. The bisection therefore has equally many
odd paths of each surplus colour. Thus $`o`$ is even, and $`u=2`$
implies $`o=0`$.

## 2. Physical pairings and simultaneous wire suppression

On every even $`B`$ cycle choose one of its two matchings of consecutive
vertices. On every even-order path retain its endpoints and pair all
interior vertices consecutively. On an odd-order path
$`v_1,\ldots,v_{2r+1}`$, retain its endpoints and one even-indexed
internal vertex $`v_{2j}`$; pair the interior vertices on each side
consecutively. Retain both ends of each pole edge. The resulting disjoint
physical pairs form $`P`$, covering every removed vertex once.

For a pair $`uv\in P`$, its other two $`B`$ incidences are its
$`B`$ ports, and its two incidences outside $`B`$ are its $`D`$
ports. Remove $`u,v,uv`$, join the two $`B`$ ports and separately
join the two $`D`$ ports. Perform these operations simultaneously as
port pairings. Every actual port remains distinct. Vertex-free closed
wires are recorded separately, not identified with a retained vertex.

An even path gives one $`B`$ edge between its endpoints. An odd path
gives two $`B`$ edges through its retained internal vertex. A pole
edge remains unchanged, and an even cycle gives a closed $`B`$ wire.
The $`D`$ wires are paths or circles in the old $`D`$ edges and pair
connections. An open wire with $`r`$ pair connections has $`r+1`$
old edges, hence an odd number of endpoint-current reversals. A closed
wire has equally many of each, hence an even number. Open endpoints
are therefore opposite, and closed propagation is consistent.

The retained graph $`K`$ is a cubic multigraph, with

```math
|V(K)|=u+4+o\le\frac32u+4.\tag{PW2}
```

Its retained internal vertices have $`B`$ degree two; every other
vertex has $`B`$ degree one. Loops, multiple edges and bridges are
allowed. No simplicity or bridgelessness transfer is asserted. In the
reversed $`u=2`$ case, $`K`$ has six vertices.

## 3. The restricted-magnitude lift

Give a $`B`$ wire opposite endpoint allocations $`a,3-a`$ with
$`a\in\{1,2\}`$, and a $`D`$ wire allocations $`b,3-b`$ with
$`b\in\{0,3\}`$. A closed wire carries either oriented value.
At a deleted pair, let $`a,b`$ be its outer allocations at $`u`$;
those at $`v`$ are $`3-a,3-b`$. The internal allocation $`x`$ at
$`u`$ is fixed by total two modulo five:

```math
\begin{array}{c|cccc}
(a,b)&(1,0)&(2,0)&(1,3)&(2,3)
\\\hline
x&1&0&3&2
\end{array}\tag{PW3}
```

The totals at $`u,v`$ are two and seven in opposite orders. Thus
these two typed wire responses are independent. The argument remains
local even when wires return to the same retained vertex or visit many
other pairs; internal pair edges have distinct variables.

If every retained vertex of $`K`$ has total two or seven under these
types, PW3 extends to an uncorrected allocation on $`G`$. The edge
current $`2x_{\mathrm{tail}}-3\pmod5`$ is nonzero, reverses at the
opposite end, and has vertex divergence $`2(2)-9=-5`$ or
$`2(7)-9=5`$. Hence

```math
\text{a typed uncorrected allocation on }K
\quad\Longrightarrow\quad
\text{a nowhere-zero }\mathbb F_5\text{-flow on }G.\tag{PW4}
```

An arbitrary five-flow on $`K`$ need not respect the types. Original
vertex minimality does not supply the required typed allocation.

The typed criterion is an exact signed-balance test. Give each retained
vertex colour $`c=0`$ for total two and $`c=1`$ for total seven. Then

```math
\begin{array}{c|c|c}
\text{degree in }B&\text{each }B\text{ allocation}&\text{each }D\text{ allocation}
\\\hline
1&2-c&3c
\\2&1+c&3c
\end{array}\tag{PW5}
```

Every $`D`$ edge requires opposite colours. A $`B`$ edge between
degree-one vertices also requires opposite colours; one between degrees
one and two requires equal colours. There are no $`B`$ edges joining
two degree-two vertices here. Label these requirements minus one and
plus one, respectively. A typed allocation exists exactly when the
label product on every cycle is plus one, including loops and parallel
two-edge cycles: propagate a colour in each component, with cycle
products giving path independence.

Since $`G`$ is a counterexample, every permitted pairing yields a
signed-unbalanced $`K`$, and hence a negative signed cycle of length
at most $`|V(K)|`$. Its wires may be arbitrarily long; this is not a
cut of $`G`$. For reversed $`u=2`$, all labels are negative, so each
six-vertex core is nonbipartite. It need not be an ordinary nonflow graph.

## 4. The full four-state wire sector

Orient every open and closed wire, with variable in
$`\Omega=\mathbb F_5^\times=\{1,-1,2,-2\}`$. At a deleted pair,
write the two outer currents at one vertex as $`\alpha x,\beta y`$,
where $`x`$ is its $`B`$ variable, $`y`$ its $`D`$ variable and
$`\alpha,\beta\in\{1,-1\}`$ record the physical orientations.
In the complementary-current sector the other two outer currents are
their negatives. The unique internal current is
$`-(\alpha x+\beta y)`$, so its nonzero condition is

```math
x\ne\sigma y,\qquad \sigma=-\beta/\alpha\in\{1,-1\}.\tag{CW1}
```

Every constraint joins a $`B`$ variable to a $`D`$ variable. Repeated
identical constraints can be discarded; both signs between the same
two variables remain distinct. They jointly require different magnitudes.

Each edge of $`K`$ is one individually named open variable, including
a loop with its two opposite signed currents at the vertex. Closed
wires are latent variables. Retain every literal core equation asserting
that the three outward currents sum to zero. The number of open variables is

```math
b=|E(K)|=\frac32k\le\frac94u+6.\tag{CW2}
```

A solution of CW1 and the core equations lifts by assigning its constant
current along each wire and the forced nonzero current at each deleted
pair. Conversely, any flow of $`G`$ in this complementary-current
sector propagates to those wire variables. This is a bijection for the
specified sector. An arbitrary flow of $`G`$ need not lie in it.

## 5. Exact support compression with no width hypothesis

For a finite CW1 network with $`b`$ named open variables, let
$`\mathcal R\subseteq\Omega^b`$ be the assignments that extend to
all latent variables. **Do not yet impose the core equations.** Put
$`r=|\mathcal R|\le4^b`$. For each $`\rho\in\mathcal R`$ choose
one full satisfying extension $`w_\rho`$. A latent variable $`z`$
has column

```math
c(z)=\bigl(w_\rho(z)\bigr)_{\rho\in\mathcal R}
\in\Omega^{\mathcal R}.\tag{CW3}
```

Identify latent variables exactly when they are in the same $`B/D`$
part and have equal columns. Never identify an open variable with any
other variable. Transfer every signed constraint with its sign and
discard identical duplicates only. Same-part identification creates no
constraint loop. The quotient response satisfies

```math
\mathcal R'=\mathcal R.\tag{CW4}
```

Every quotient solution lifts by copying the value of a class to its
members, proving $`\mathcal R'\subseteq\mathcal R`$. Conversely,
each chosen $`w_\rho`$ is constant on its column classes, descends
and satisfies all transferred constraints. This proves the other
inclusion. If $`\mathcal R`$ is empty, all latent columns are empty;
the first inclusion alone still proves equality. No nonemptiness or
core-feasibility assumption is used.

Each part has at most $`4^r`$ latent classes. Consequently

```math
\#\text{latent variables}\le2\cdot4^r\le2\cdot4^{4^b}.
\tag{CW5}
```

With $`n_B,n_D`$ total variables in the two parts, at most
$`2n_Bn_D\le V_{\mathrm{alg}}^2/2`$ signed constraints remain.
All named variables, orientations and core equations are unchanged.
Intersecting CW4 with those equations preserves feasibility of the
chosen wire sector exactly. In a counterexample each resulting
algebraic core is infeasible.

One can determine the response by finite enumeration, choose its
witnesses and form the quotient. No polynomial or fixed-parameter
running-time bound for this computation is claimed. The quotient
preserves support, not extension counts or weights. Neither original
graph order nor the unbounded parameter $`u`$ is controlled.

## 6. Exact eliminations and an extension obstruction

A latent variable incident to at most three distinct signed constraints
can be removed with those constraints without changing boundary support.
After the other values are fixed, at most three of its four values are
forbidden. This elimination can be iterated. Opposite signs at one
neighbor count separately and can forbid two values.

For a fixed open assignment, first check all open-open constraints.
Remove from each latent variable's list the values forbidden by open
neighbors. If every remaining list meets both magnitude classes
$`\{1,-1\}`$ and $`\{2,-2\}`$, choose each latent $`B`$ value
in the first and each latent $`D`$ value in the second. All latent
constraints hold regardless of sign. Either assignment of the two
magnitudes works, and the same sufficient test applies separately to
each latent connected component.

Unrestricted extension nevertheless fails. Take two open variables,
one in each part, with the same magnitude. On an arbitrarily long even
cycle of latent variables impose both signed inequalities from each
vertex to the opposite-part open variable. All latent values are forced
to the other magnitude. Give the cycle inequalities $`x\ne\sigma y`$
a sign product of minus one. Within a single magnitude this means
$`x=-\sigma y`$; multiplying around the even cycle is inconsistent.

Deleting any cycle constraint leaves a solvable parity path. Deleting
any anchor constraint permits its endpoint to use the anchor magnitude,
again breaking the cycle into a solvable path. Thus fixed-boundary
deletion-minimal obstructions have unbounded size. If the two open
magnitudes differ, assign each latent part the magnitude of the open
variable in its own part; every constraint then holds. The full response
of this family is exactly the requirement that the two open magnitudes
differ. Its support can be compressed despite its unbounded deletion
obstructions. No realization by an original minimum graph is asserted.

## 7. The ordinary graph-tensor obstruction

The saved [four-port integral span](ARITHMETIC-CHANNELS.md#the-integral-four-boundary-lattice)
and [boundary-type table](ARITHMETIC-CHANNELS.md#complete-classification-of-nonnegative-orthogonal-pairs)
place every ordinary four-port graph tensor in
$`\mathop{\mathrm{span}}\{S,D_1,D_2,D_3\}`$. Here $`S`$ imposes total
conservation and $`D_i`$ pairs opposite currents. The full two-vertex
pair tensor is $`E_j=S-D_j`$, where $`D_j`$ groups the two outer
ports at each vertex. The wire channel imposes a different pairing
$`D_i`$, joining the two $`B`$ ports and the two $`D`$ ports. Its
response is the pointwise product

```math
W=D_i(S-D_j),\qquad i\ne j.\tag{WG1}
```

This tensor is outside the graph-tensor span. A hypothetical expansion
$`W=bS+\sum_\ell c_\ell D_\ell`$ has $`b=0`$ from generic
boundaries. Single-active-pair boundaries force $`c_i=1`$ and all
other coefficients zero. Where both $`D_i,D_j`$ are active, the
expansion is then one while $`W`$ is zero.

Even the same **support** with different positive counts is impossible:
generic and other single-pair zeros force $`b=0`$ and
$`c_\ell=0`$ for $`\ell\ne i`$; the positive $`D_i`$-only value
forces $`c_i>0`$, contradicting the double-active zero. Thus the
support quotient cannot be realized automatically by ordinary four-port
gadgets. Original vertex minimality cannot be applied merely because
the algebraic network is smaller.

The omitted sectors are explicit. With four outer currents
$`f,g,f',g'`$, the full pair requires
$`f+g+f'+g'=0`$ and $`f+g\ne0`$. The wire sector sets
$`f+f'=g+g'=0`$. Outside it, the exchange
$`\delta=f+f'=-(g+g')`$ changes currents along wire segments.
Closed-wire balances and actual cyclic orders then matter. The
constant-wire quotient gives no obstruction to those additional sectors.

## 8. Exact effects of changing the pairings

Let $`\alpha`$ pair the ports of each original $`D`$ edge and
$`\beta_P`$ the two $`D`$ ports at each deleted pair. The $`D`$
wires are exactly the alternating paths and circles in
$`\alpha\cup\beta_P`$, with retained ports as endpoints. Repeated
owners and core loops retain their separate ports.

Changing the alternating pairing of an even $`B`$ cycle replaces
$`\beta_0`$ by $`\beta_1`$ on the same cyclic ports. Cut its old
$`\beta`$ connections first. The unchanged remainder pairs exposed
cycle ports and retained ports, with any closed components recorded.
Composing with either closure gives its exact wire response. Arbitrary
intermediate nonadjacent pairings are not thereby admissible.

Moving the retained vertex of an odd path from $`v_{2j}`$ to
$`v_{2j+2}`$ affects three internal $`D`$ ports $`t,a,b`$. The old
state retains $`t`$ and pairs $`a,b`$; the new pairs $`t,a`$ and
retains $`b`$. Also writing these letters for their colour signs, and
$`R`$ for the endpoint sign, the typed equations change from
$`t=R, a=-b`$ to $`b=R, t=-a`$. Exterior connections remain.

Equivalently the variable pairs are maximum matchings of the even cycles
and interior paths. An even interior path has its unique perfect
matching; an odd one exposes one surplus-parity position. No cycle-space
or matching principle forcing a balanced choice has been proved.

A [physical exchange continuation](PHYSICAL-WIRE-EXCHANGE-GRAPH.md)
retains the nonzero-exchange variables and all wire orders. It identifies
their full linear circulation space, allowing zero currents, and proves
that the touch graph has no cut below three; its three-cuts lift to
actual cyclic six-cuts. Nonzero correction and reducibility remain open.

## 9. Written-proof review and remaining scope

The full paired-wire proof and the full closed-wire compression proof
were independently read before combination. The coordinating and
three-flow researchers then read and passed the entire combined actual
proof. They checked the endpoint pairing, literal port suppression,
current signs, sector bijection, support quotient before core equations,
empty-response case, explicit bounds, anchor obstruction, support-level
graph-tensor obstruction and exact pairing transitions. The four-port
span and boundary table were actually reopened for that review.

The author reread the entire saved proof and both navigation changes.
Both independent reviewers then read the complete actual saved proof
and navigation diffs, verified all three physical hashes and five local
proof targets, and passed the package. Scoped Markdown, delimiter,
control-byte, EOF, link and whitespace checks passed. No new external
theorem, numerical test or formal verification is claimed. The
both-reversed reduction, an upper bound on $`u`$, nonzero-exchange
sectors and an ordinary bridgeless graph return remain unresolved.
