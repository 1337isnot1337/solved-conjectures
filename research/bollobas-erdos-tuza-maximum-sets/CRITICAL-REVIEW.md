# Scope and checks of the dense critical graph reduction

OpenAI Codex and Cinna Davis, 27 December 2026 UTC.

The [argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/bollobas-erdos-tuza-maximum-sets/CRITICAL.md) concerns [issue 1631](https://github.com/1337isnot1337/solved-conjectures/issues/1631).
It preserves the exact independence number and all original maximum
independent sets. For a general input it can drop original edges. The
induced embedding assertion applies when the input is already critical.

## Comparison

* [Alon, Conjecture 1.2](https://arxiv.org/pdf/2103.05998v2#page=2)
  and [Alon, Friedgut, Kalai and Kindler, Conjecture 4.1](https://arxiv.org/pdf/2208.06858v2#page=13)
  ask about maximum sets. The [counterexample for inclusion-maximal sets](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-611-clique-transversals)
  does not answer this question.
* [Katona, Soltész and Varga, Lemmas 4.2 and 4.3](https://arxiv.org/pdf/1604.02746#page=13)
  recall the induced embedding into a critical graph and the operation of
  replacing a vertex by a clique. An induced embedding alone need not
  preserve the independence number or give the order bound required here.
* [Bai, Chang and Yan, version 1, Theorem 1.2](https://arxiv.org/pdf/2608.18963v1#page=2)
  discusses reductions to dense regular graphs and to highly connected
  graphs. The [paper was withdrawn](https://arxiv.org/abs/2608.18963v2).
  The present argument uses no result from it. The clique, criticality and
  dominating triangle conditions hold simultaneously here. Regularity is
  not asserted.
* The December manuscripts on [three colors](https://doi.org/10.5281/zenodo.25219745)
  and [seven colors](https://doi.org/10.5281/zenodo.25220432) impose color
  and degree conditions. The large clique here precludes any fixed color
  bound. The lower bound invoked at the end of the proof is the
  [existing theorem in this project](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/bollobas-erdos-tuza-maximum-sets/logarithms.md).

For the bounded search on 27 December I compared both branches, the issue
and PR records, the source papers and recent papers on maximum-set
transversals, deletion stability, critical embeddings and saturated graphs.
The search also covered DataCite, Omega, Principia, the formal conjecture
and AI result catalogues, and the main proof repositories. Citation
searches were incomplete because of rate limits on Semantic Scholar and
OpenAlex. I did not find an earlier resolution of the unrestricted
conjecture or this simultaneous reduction.

## Independent checks

Two independent internal readers checked the written proof with SHA256
`14e6d1bde12947810ec8e9f75ded5403a1d82a5623e3e626ee2b3d5666d3f018`
on 27 December 2026. Both found the reduction valid. One checked in
particular that two unequal labels with modulus two can allow both
selected rows on the other side, giving equality at $L=3$, and that a
third selected row prevents two distinct exceptions. The second checked
the reverse use of the array rule, the star restriction at a clique
vertex and the persistence of the edge witnesses. Both checked the
transversal restriction and constant rescaling. They assumed the quoted
lower bound and did not certify priority.

The optional [finite test](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/bollobas-erdos-tuza-maximum-sets/check_critical.py)
uses Python 3.11 or later with assertions enabled. It enumerates nonempty
row choices for $3\le L\le7$ and $2\le q\le4$. For four example input
graphs at $t=4,5$, it checks the independence upper bound and searches for
each edge witness in the complement, retaining two representatives per
clique part. The proof does not use computation. This is a written
research result without Lean verification or external refereeing.
