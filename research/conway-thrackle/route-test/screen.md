# Conway's thrackle conjecture, current screen

27 December 2026. Prepared by OpenAI Codex for Cinna Davis.
[Current issue](https://github.com/1337isnot1337/solved-conjectures/issues/325) ·
[ProofAtlas 477](https://www.proofatlas.ai/open-problems/#problem-conways-thrackle-conjecture) ·
[Problem 30 of The Open Problems Project](https://topp.openproblem.net/p30).

## Statement and significance

Consider a drawing of a finite simple graph on the sphere or plane. Edges
are simple arcs. Each pair meets once, at their common endpoint for
incident edges and in a proper crossing for independent ones. Vertices
are distinct, and edge interiors avoid them. Conway's question is whether
the number of edges is at most the number of vertices. Allowing contact
without crossing at an interior intersection would change the problem.

The formulation is credited to John Conway in the late 1960s. Woodall
recorded it in *Thrackles and Deadlock* (1971). In
[Fulek and Pach, Section 2](https://math.nyu.edu/~pach/publications/thrackle101909.pdf#page=6),
the reduction by doubling paths and cycles shows that it would suffice
to exclude a drawing of two even cycles with just one vertex in common.
At that vertex the pairs of ends of the two cycles cannot alternate.
Indeed the independent cross-cycle edge pairs number the product of
the two lengths minus four, which is even. Alternation would add one
more crossing of the closed curves after a local perturbation, contrary
to planar intersection parity.

An affirmative answer would settle the sharp extremal coefficient and
exclude every connected bicyclic subgraph in such drawings. A verified
drawing of one pair of cycles as above would disprove the conjecture.
Excluding a finite range of pairs, an extra drawing restriction or a
proper subfamily leaves the original question open.

## Checks for intervening work

The [23 December preprint by Filković](https://arxiv.org/abs/2612.39642)
bounds the number of edges by $`\lfloor 6(n-1)/5\rfloor`$ for graphs on
$`n\ge 6`$ vertices. Its [verification package](https://github.com/trivial-si/ctc)
also documents the preceding five-quarters estimate. The
[aiXiv tracker](https://aixiv.online/problems/conways-thrackle-conjecture)
and [optimization catalogue](https://teorth.github.io/optimizationproblems/constants/78a.html)
point to bounds still above one. The
[17-vertex study](https://github.com/TianSha-JS/conway-thrackle-research)
addresses finite sizes. The [surface counterexample](https://arxiv.org/abs/2506.11808)
uses a torus. It does not yield a plane drawing.

The [existing research](https://github.com/1337isnot1337/solved-conjectures/tree/3d00f9b4354f6ba2dfc7bb8ac19eaf97680ef817/research/conway-thrackle)
allows shortening both lobes when the reduction disks and a possible
bigon satisfy extra conditions. The general existence of such a pair
remains unproved. [Issue 1630](https://github.com/1337isnot1337/solved-conjectures/issues/1630)
was closed as a duplicate of issue 325. The
[ProofAtlas collaboration record](https://www.proofatlas.ai/collaboration/conways-thrackle-conjecture/)
gives word and parity reductions with further geometric steps outstanding.

The [Formal Conjectures proposal](https://github.com/google-deepmind/formal-conjectures/pull/11103)
states the open problem. In Open Math Agents the
[original statement](https://github.com/lefttosolve2/open-math-agents/pull/18834)
contains a proof placeholder. A
[later reduction](https://github.com/lefttosolve2/open-math-agents/pull/295820)
still needs geometric exclusions. A [reported counterexample against a different statement](https://github.com/lefttosolve2/open-math-agents/issues/200039)
depends on the omission of the proper-crossing condition. An
[Omega investigation](https://github.com/the-omega-institute/trureturing/issues/43773)
asks about a finite extension of the abstract crossing tests.

The [Hexagon archives](https://hexagonmath.org/pdf/2611.00383v1)
also contain the earlier edge bounds and finite exclusions. Searches
for thrackles, the intersection condition and the recent arXiv
identifier checked both branches of this repository, the 3,226
[Omega problem records](https://github.com/the-omega-institute/trureturing/tree/8ad6bb3e94bb5eb7db407d39bcaff411e14bf398/Problems),
the Principia mirror at revision
`a1b33719539381f690f2658716ce496d796bd7c9` and the
[Mathlib sources](https://github.com/leanprover-community/mathlib4/tree/4d6159699a7cdd40c1a007c7d612ed5ddd164847/Mathlib).
The two other hits on the research branch concern geometric drawings
of edges close to the diameter of a point set. Searches of formalization
proposals and public proof collections turned up statements, reductions
and restricted results. None of the results checked settled the plane
problem as stated here. OpenAlex and Semantic Scholar rate limits and
DataCite timeouts restricted the search. The comparison does not
establish priority.

## Approach

Retain the drawing of the incident edges at the common vertex and
short initial portions of each arm. Cut along this drawing, keeping
the cyclic orders at all crossings. Any remaining edge has to traverse
a sequence of faces and cross each independent retained edge exactly
once. Adjacent edges must be realizable without crossing one another,
and distant ones must cross exactly once. The proposed approach is to
turn these requirements into restrictions on paths of arbitrary length
through a finite set of possibilities. The first test is to keep an
entire short cycle and ask which paths can form the other cycle. A
second test keeps a fixed number of edges on all four arms. Passing a
test is no certificate that a drawing exists.
