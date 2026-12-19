# Review of the offline list edge-coloring criteria

[Proof](OFFLINE.md) · [Research handoff](https://github.com/1337isnot1337/solved-conjectures/blob/9cc5fbfdb073eb09c6dd957a29b095b2748b5703/research/list-edge-coloring/HANDOFF.md) · [Issue 2233](https://github.com/1337isnot1337/solved-conjectures/issues/2233)

## Scope and sources

[ProofAtlas 350](https://www.proofatlas.ai/open-problems/#problem-list-edge-coloring-conjecture)
asks for the full offline equality on loopless multigraphs. Compare
[Dhawan, version 3, page 1](https://arxiv.org/pdf/2307.12094v3#page=1).
A proper ordinary coloring with $k$ colors supplies the initial budget.
The [palette test](https://github.com/1337isnot1337/solved-conjectures/commit/db337af9bf4ba55201737629a57a6fd337876b57)
looks at **which** edges list each color. The earlier
[kernel obstruction and absorbing bands](https://github.com/1337isnot1337/solved-conjectures/tree/d93f38b10/results/list-edge-coloring)
address fixed orientations and structural conditions independent of the lists.
Here even the case of a triangle in every color support can pass.
The result gives a sufficient condition on assignments and necessary
conditions for failure. It leaves the full conjecture open.

The proof uses the kernel method of
[Galvin](https://kostochk.web.illinois.edu/math581/galvin.pdf) and the
[line-graph theorem of Borodin, Kostochka and Woodall](https://doi.org/10.1016/S0012-365X(98)00091-0).
I checked the statement in [McDonald, pages 2–4, Theorem 2](https://arxiv.org/pdf/1508.01820#page=4)
and compared [Xiao, Theorem 2.3](https://arxiv.org/pdf/1507.06053#page=4)
for the formulation with a clique condition.

## Independent internal reading, 15 December 2026

This reviews the proof and exchange argument by worker 3 of batch
`687c9c5bbd`. No external refereeing or Lean verification.

1. Pairing two ordinary color classes produces paths and even cycles.
   At a vertex, the two possible ranks in a pair cannot be repeated
   because the paths and cycles are consistently directed. Even when
   some ranks are absent, the rank bounds the number of lower ranks.
   Counting a neighbor only once when parallel edges have the same
   preference at both ends can only reduce the outgoing budget.
2. In the minimal restriction, shrinking a list cannot make an arc
   active. Deleting the union of the intersections with a selected
   outgoing set destroys every arc to that set. If the union is no
   larger than the set, the list afterwards still has at least one
   member more than the remaining outdegree. In the separate simultaneous
   deletion argument, distinct outgoing arcs pay for the removed colors
   at each occurrence of an edge. Distinctness of those arcs is essential.
3. Within a color support all incident pairs conflict. A sink component
   cannot send an arc to a different component of that support.
   Thus an external neighbor losing the color when the kernel is removed
   necessarily has an arc to the removed kernel. This accounts for
   the lost list entry even outside the component.
4. McDonald's convention has a line edge for each common endpoint.
   Restore two copies of a co-oriented arc between parallel edges for
   the theorem, and keep both directions when the orders differ.
   Multiplicity in one direction changes no kernel of any induced
   subdigraph. The theorem is used only on a single color support
   in a sink component. It makes no assertion about a graph obtained
   by dropping arbitrary conflicts between different supports.
5. In a clique of triangle edges without a kernel, each vertex has a
   one-way outgoing arc. In a shortest cycle of such arcs a parallel
   consecutive pair would admit a shortcut. The strict preference
   agrees at both endpoints of that pair, including the endpoint used
   by the next arc. If all three edges are parallel, transitivity
   holds at both ends. Otherwise the shortcut is between different
   sides and has only one direction. With no parallel consecutive
   pair, any chord on different sides shortens the cycle. In length
   at least five this would force vertices three and four both onto
   the side of vertex one, an impossibility. In length four the
   alternating sides share a single common endpoint, whose strict
   order cannot cycle. This leaves exactly a triangle on three sides.
6. In the exchange argument a component of $t$ exclusive edges moved
   from color $b$ to color $a$ raises the sum of squares by
   $2t(f_a-f_b+t)>0$, where $f_a\ge f_b$ are the old frequencies.
   On a two-colored cycle with both kinds of marks take consecutive
   unlike marks cyclically. On a path traverse in the direction that
   starts with the changed mark. The intervening common edges are even
   in number for a terminal $b$ and odd for a terminal $a$.
   The former case would join an unchanged exclusive edge to the
   changed component. The latter gives the stated exit.
   This argument needs a full assignment maximizing the frequency
   objective. Minimizing the sum of remaining list sizes is a different
   operation. Combining the conclusions on one restriction would
   require another argument.

## Replays

Run in this directory with Python 3.12 and assertions enabled.

```sh
python3 -I -B check_offline.py
python3 -I -B check_preference_triangles.py
```

On homelab the [original checks](check_offline.py) reproduced the
42-edge example and the two-round triangle. The four small bundle
families had 27, 243, 384 and 64 assignments. Of the 718 assignments,
504 passed the test and all those were colorable by direct search.
The 82 uncolorable cases test the directed budgets, which allow lists
smaller than the chromatic index.

The [second check](check_preference_triangles.py) enumerated all
16,640 systems of strict local rankings on labeled triangles with one
or two copies of each side. All 6,686 having no kernel had a directed
triangle across the sides using only one-way arcs. Neither finite check
replaces the argument for arbitrary multigraphs.

## Bounded prior work check

I refreshed [the initial search](https://github.com/1337isnot1337/solved-conjectures/issues/2233#issuecomment-7717864859)
on 15 December 2026. I checked both branches, open and closed issues
and pull requests, the earlier catalogue screen, and searches for
list edge coloring and colouring, list chromatic index, choosability
with separation, line-graph kernels, intersecting lists, color
frequencies and palette restrictions.

* [McDonald and Puleo](https://arxiv.org/abs/1507.05933v6) impose
  intersections of odd cycles **of the graph**. Here the intersections
  are between lists on successive edges and can change during erasure.
  [Jafari](https://arxiv.org/abs/2608.22895v2) treats specified complete
  graphs. [Hexagon 2612.01071](https://hexagonmath.org/abs/2612.01071)
  is an asymptotic acyclic coloring result. The
  [online counterexample](https://github.com/truth-mines/online-list-edge-colouring-counterexample)
  explicitly distinguishes online failure from offline equality.
* I examined DataCite records including Zenodo, figshare and ResearchGate,
  OpenAlex works and citing papers, Semantic Scholar, Hexagon, Palomar,
  Conjectures.io, Math Discoveries, OpenAI manuscripts and indexed code,
  proposals and reductions. The latter included the Omega Institute,
  Principia Math, Lee Marshall's collection, formal-conjectures, Mathlib,
  open-math-agents, Formalpedia, the Justin Sun Prize, graph-theory-AI,
  open-problems-catalog, count-ex-machina and personal repositories.
  The [formal-conjectures proposal](https://github.com/google-deepmind/formal-conjectures/pull/10275)
  records the general statement as open. The
  [first](https://github.com/lefttosolve2/open-math-agents/pull/167509)
  and [second](https://github.com/lefttosolve2/open-math-agents/pull/249404)
  reductions have further hypotheses.
* I found no earlier statement of the iterated test or the complete
  exchange constraint. This is a bounded screen. Semantic Scholar rate
  limited two arXiv citation queries. The Prove2Me front page and
  general web search were unavailable for this refresh. I used the
  Formalpedia archive, direct sources, citation indexes and the linked
  earlier screen. No exhaustive priority claim is intended.
