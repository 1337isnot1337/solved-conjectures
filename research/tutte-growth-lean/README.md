# Root messages on high-girth regular graphs

This is a partial Lean formalization for [the Tutte growth problem](https://github.com/1337isnot1337/solved-conjectures/issues/1937).
It covers finite identities and estimates used in the
[written proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/random-cluster-regular/signed.md).
**Update, 29 December 2026.** This folder stops at the root messages. [Farzan Ahmed Hossain’s formalization with Claude Sonnet 5.6](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/random-cluster-regular/FORMALIZATION.md) proves existence and sequence independence of the limit, including the boundary cases with the hypotheses given there. An explicit formula for the limit lies outside that formalization.

## One edge at a time

The graph has a finite vertex type, a setoid for possible earlier contractions and
a finite set of unordered edges. For each subset of edges take the classes generated
by those edges and the setoid. A class $`X`$ gets a monomial $`m_X`$ equal to the product
of its vertex weights. The term of a subset $`F`$ is

```math
w^{|F|} \prod_X (1+c m_X).
```

At a root $`v`$, write $`W_0`$ for the sum with its class factor replaced by one and
$`W_1`$ for the sum with that factor replaced by the class monomial. Set
$`\rho=W_1/W_0`$. The other classes retain their factors. Individual summands can be negative.

[Hull.lean](Conjectures/TutteGrowth/Hull.lean) proves positivity of $`W_0`$ and bounds
$`\rho`$ by the convex hull of zero and the possible root monomials. The assumptions are
$`w>0`$, $`c>-1-w`$, the sign condition `Star` and an anchor in every component away
from the root. For negative $`c`$ each class monomial must be at most one. For positive
$`c`$ each must be nonnegative. An anchor has a uniformly positive class factor
for every edge subset. The case $`c=0`$ is excluded here.

[Root.lean](Conjectures/TutteGrowth/Root.lean) compares the graph with one more edge
$`vu`$ to two problems on the graph without it. In one problem multiply the weight of
$`u`$ by $`(c+w)/c`$ and call the ratio at $`v`$ the marked ratio. In the other set the
weight of $`v`$ to zero and call the ratio at $`u`$ the pinned ratio $`t`$. The map is

```math
 f(t)=\frac{1+(c+w)t}{1+w+ct}.
```

The exact difference between the new ratio and the marked ratio times $`f(t)`$ equals

```math
 \frac{w(1-1/c)}{1+w+ct}\frac{R}{P}.
```

Here $`P`$ is the sum with both endpoints pinned. The sum $`R`$ uses only subsets
connecting them, with the monomial of their common class in place of its factor.
The proof bounds the signed sum before taking an absolute value. The edge step
requires `Star` on the smaller graph, anchors away from the two roots
and a nonzero marked denominator.

[Decay.lean](Conjectures/TutteGrowth/Decay.lean) gives an exact product for a bridge.
More generally suppose that $`0\le z\le 1`$, $`K\ge 1`$ and all vertex weights have
absolute value at most $`z`$ except for at most $`M`$ weights bounded by $`Kz`$.
If every connecting class contains at least $`L`$ vertices, the absolute difference
above is bounded by

```math
 \frac{|w(1-1/c)| K^M z^L}{1+w+\min(c,0)}.
```

The estimate counts vertices in the connecting class, so no sum over the number
of paths appears. Turning graph girth into all the separation and sign hypotheses
needed at successive deletions still requires proof.
[TreeMap.lean](Conjectures/TutteGrowth/TreeMap.lean) proves an exact difference
formula for $`f`$, monotonicity and the interval bounds for $`z f(t)^k`$.

## Choosing the tree limit

Suppose $`w>0`$, $`-1-w<c\le 1`$ and $`0<z<1`$. For $`k`$ children with the
same incoming ratio $`t`$, the outgoing ratio is $`z f(t)^k`$. Start with any
value in the unit interval at the leaves. Even if this value changes with the depth,
the ratio at the root tends to the unique fixed point in that interval.

[FixedPoint.lean](Conjectures/TutteGrowth/FixedPoint.lean) proves uniqueness.
At every positive fixed point, $`\log t-k\log f(t)=\log z`$. The derivative of the
left side has the sign of

```math
 Q(t)=(1+w+ct)(1+(c+w)t)-kw(1+w+c)t.
```

For $`0<x<y\le 1`$,

```math
 yQ(x)-xQ(y)=(y-x)(1+w-c(c+w)xy)>0.
```

Two fixed points would give a zero of the derivative between them. Since the
left side of the logarithmic equation reaches zero at one, the derivative would
have to become positive again. The inequality rules this out.

[Iteration.lean](Conjectures/TutteGrowth/Iteration.lean) bounds every such iteration
by the ones started at zero and one. The two bounds are monotone and converge to
fixed points, hence to the same value.

At $`z=1`$ uniqueness can fail. [Field.lean](Conjectures/TutteGrowth/Field.lean)
proves that the least fixed point tends to the least endpoint fixed point as the
field increases to one. Each finite lower iterate is continuous there. Taking
their supremum gives the lower bound, and monotonicity in the field gives the upper
bound. When $`-1-w<c<-1`$ and $`k\ge 2`$, the least fixed point $`r`$ stays below
$`-1/c`$ even at the endpoint. In particular $`1+cz f(r)^{k+1}>0`$.

## The local limit

Let $`G`$ be a finite connected simple $`d`$-regular graph with all weights
equal to $`z`$. Fix $`w>0`$, $`-1-w<c\le 1`$ with $`c\ne 0`$, and $`0<z<1`$.
Write $`r`$ for the unique solution in $`[0,1]`$ of
$`r=z f(r)^{d-1}`$ for $`d\ge 1`$. Then, uniformly over all vertices,

```math
 \rho(v) \longrightarrow z f(r)^d \qquad (\mathop{\mathrm{girth}}(G)\longrightarrow\infty).
```

[Regime.regular_limit](Conjectures/TutteGrowth/Girth.lean) gives a single
girth threshold for each tolerance, independent of the graph and its order.
It uses Mathlib's extended girth, which is infinite for forests. One can take
$`K=\max(1,|(c+w)/c|)`$ in the hypotheses. At degree zero the ratio is just $`z`$.

Here is why the same two scalar iterations still give bounds. After deleting
an edge the root can stay in place or move across that edge. In the first
case the other endpoint gets a mark. In the second case the old root is pinned
to zero. [Marks.lean](Conjectures/TutteGrowth/Marks.lean) tracks the marked
vertices and the components that no longer contain the root. At each step the
available radius decreases by one. Within that radius a small class meets at
most one mark, and the product of a large class is small by the weight bound.

[Stability.lean](Conjectures/TutteGrowth/Stability.lean) bounds each step's
error even for an incoming ratio outside the unit interval.
[Comparison.lean](Conjectures/TutteGrowth/Comparison.lean) first fixes a depth
and shows that the root ratio lies arbitrarily close to the interval obtained
from the two extreme boundary values. The required radius may depend on that
depth and the number of marks.
[Limit.lean](Conjectures/TutteGrowth/Limit.lean) chooses the depth using
scalar convergence and then the radius using the finite-depth result.
This proves the local statement for fixed interior fields. A limit for the
normalized logarithm of the graph sum requires a separate integration argument.

## Finite graph identities

[Polynomial.lean](Conjectures/TutteGrowth/Polynomial.lean) uses Mathlib connected
components to count components in each spanning subgraph. It proves the
rank-nullity conversion between the Tutte polynomial and the random-cluster sum.
At the origin the terms cancel in pairs if the graph has an edge. For a bridge
the cancellation holds along the axis $`x=0`$. The bridge theorem explicitly
requires membership in the edge set.

There is also a finite obstruction to the unrestricted angular maximization in
[the written comparison](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/random-cluster-regular/limit.md).
At $`d=4`$, $`q=17/16`$ and $`w=1`$, the angle $`\pi/2`$ gives $`4097/289`$.
Every nonempty finite simple 4-regular graph has normalized random-cluster
value at most $`17/4`$. The file also proves the derivative of the Bethe
expression and a change of parameter. [Components.lean](Conjectures/TutteGrowth/Components.lean)
identifies the classes generated by an edge set with the connected components
of the spanning subgraph. At field one, the partition sum used in the local
limit is exactly the random-cluster polynomial at $`q=1+c`$.

## Pressure at a fixed field

Write $`P_G(z)=|V|^{-1}\log Z_G(z)`$, where every vertex has weight $`z`$.
Differentiating the product for each edge set counts each class once per
vertex in that class. [Derivative.lean](Conjectures/TutteGrowth/Derivative.lean)
sums the result over all edge subsets. The calculation of $`Z'_G`$ does not
require positive factors.

For $`d\ge 3`$ under the hypotheses of the local limit above, let
$`x=z f(r)^d`$. Then $`1+cx>0`$. At any fixed $`0<z<1`$ the partition sum
is positive once the girth is large enough and
[the derivative](Conjectures/TutteGrowth/Slope.lean) satisfies

```math
 P'_G(z)\longrightarrow \frac{c}{z}\frac{x}{1+cx}.
```

Separately, if $`|c|<1`$ and $`w\ge0`$, the
[endpoint bound](Conjectures/TutteGrowth/Endpoint.lean) holds on every
nonempty finite simple graph for $`0\le z\le1`$,

```math
 |P_G(z)-P_G(1)|\le \frac{|c|}{1-|c|}(1-z).
```

This follows by summing a bound for each class and using the fact that the
classes partition the vertices. The slope limit is pointwise in the field.
The passage from slopes to pressure, the exceptional vertices allowed in
essentially large-girth sequences and control of the signed endpoint still
require separate arguments.

## Reproduction

From a checkout with the pinned Mathlib dependencies built, run

```sh
cd lean
lake env python3 -B ../research/tutte-growth-lean/check.py
```

The check uses an empty temporary build directory. It compiles the candidate with
warnings as errors, audits the declarations in the entire import closure including
private ones, then replays the same closure with the pinned kernel checker.
The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.
The candidate does not change the accepted package or its verification status.

OpenAI Codex and Cinna Davis continued the formalization begun by Claude Opus 5.6.
Claude wrote the first five modules through the connection bound. OpenAI Codex
checked and corrected those files, added the single-edge recursion, the error estimates
and the convergence proofs for trees and graphs, then ran the audit and replay. The polynomial, angular
and one-class endpoint calculations began with Gemini 4 Neon in Antigravity.
OpenAI Codex repaired them and added the component comparison, the finite
derivative and the slope limit. The written result has its own authorship record.
If you use this formalization, please cite the repository and the relevant commit.
