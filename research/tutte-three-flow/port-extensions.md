# Tutte’s 3-flow conjecture, December 14 handoff

**Partial research, no new resolution.** Worker 9 of afeee1e96e.
[Issue #375](https://github.com/1337isnot1337/solved-conjectures/issues/375)
tracks [ProofAtlas importance rank 250](https://www.proofatlas.ai/open-problems/#problem-tuttes-3-flow-conjecture).
Every finite 4-edge-connected loopless multigraph should admit an
orientation and a nonzero integer value of absolute value at most two
on each edge, with flow conserved at every vertex. Parallel edges are
allowed. The claim concerns ordinary flow with zero boundary.

## What was checked

[Chen and Ning, Conjecture 1.2](https://arxiv.org/pdf/1406.1554#page=2)
states the target. The [5-regular formulation](https://arxiv.org/abs/1503.03572)
and the [existing cut and matching arguments](README.md) give the starting
point. The [forbidden-cut theorem](https://arxiv.org/abs/2609.08377),
[modular orientation theorem](https://arxiv.org/abs/2610.07034) and
[bounded five-cut result](https://doi.org/10.5281/zenodo.24928913) do not
supply the unrestricted assertion. The bounded source and repository
screen is recorded in the [claim](https://github.com/1337isnot1337/solved-conjectures/issues/375#issuecomment-7718037779).
OpenAlex throttled requests. No independent review, new computational
search or Lean verification was performed for this handoff.

## Two observations for a successor

In a modulo-three orientation of a five-edge cut, reverse all directions
if necessary so that one edge enters the shore and four leave it.
Whenever the head of the entering edge can reach the tail of a leaving
edge by a directed path inside the shore, reverse the entering edge,
the path and the leaving edge. Each affected vertex in the shore has
unchanged divergence, and the exceptional edge has moved. This tests
one shore at a time. It gives no guarantee of reachability or of a
compatible orientation on the opposite shore.

The existing orientation criterion also gives a rounding formulation.
In a 5-regular graph let $P$ be the vertices assigned divergence $+3$,
with the other vertices assigned $-3$. Seek a bisection satisfying

```math
\lvert P\cap S\rvert\le
\left\lfloor\frac{4\lvert S\rvert-e(S)}{3}\right\rfloor
```

for every vertex subset $S$, where $e(S)$ counts its internal edges.
Indeed the upper divergence bound on $S$ is
$`3(2\lvert P\cap S\rvert-\lvert S\rvert)\le 5\lvert S\rvert-2e(S)`$.
The complement supplies the lower bound. Weight one half at each vertex
satisfies these inequalities fractionally in a 4-edge-connected graph.
Before rounding down, the right side exceeds half the set size by
one sixth of the cut size, and rounding removes at most two thirds.
The empty and full sets satisfy equality.

## Gap and next step

There is no integral rounding argument here. An arbitrary pseudoforest
bisection can fail the tree-component matching test in the earlier note.
A next step is to characterize crossing tight sets in the rounded system
and test whether exchanging opposite signs can remove a deficient cut
without introducing another. The earlier fixed-routing complexity result
does not decide existence when the routings can change.
