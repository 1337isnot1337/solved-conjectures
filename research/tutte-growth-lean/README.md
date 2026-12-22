# The signed correction when deleting a root edge

This is a partial Lean formalization for [the Tutte growth problem](https://github.com/1337isnot1337/solved-conjectures/issues/1937).
It covers finite identities and estimates used in the
[written proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/random-cluster-regular/signed.md).
The limit on high-girth regular graphs and the boundary cases remain open in Lean.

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
checked and corrected those files, added the single-edge recursion and estimates
and ran the audit and replay. The written result has its own authorship record.
If you use this formalization, please cite the repository and the relevant commit.
