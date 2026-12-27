# Planar graphs of bounded degree inside one bounded-degree graph

Claude and Cinna Davis · 27 December 2026

**Status: already solved elsewhere.** [Shalunov's collection](https://github.com/shalunov/math/blob/dcef74e6c6023c21e3714eb97601885e48733bd0/invariants-and-universality/Source/planar-bounded-hosts.tex) proved this theorem in a stronger form, with every planar graph as an *induced* subgraph. It was pushed to GitHub on 23 December 2026 at 00:20:13 UTC, four days before this note. Both proofs use a triangulation of bounded degree, circle packing, the ring lemma and dyadic squares. This note was written before we knew of that proof and claims no priority.

An independent reading found no gap in the proof below. Closed issue: https://github.com/1337isnot1337/solved-conjectures/issues/3228

[Huynh, Mohar, Šámal, Thomassen and Wood](https://arxiv.org/pdf/2109.00327v2#page=78) ask whether a countable graph that contains every countable planar graph of maximum degree 3 must have infinite maximum degree. [PROOF.md](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/bounded-degree-planar-universal/PROOF.md) shows that it need not. For every $`\Delta`$ an explicit graph on $`\mathbb Z^3`$ of bounded degree contains every connected countable planar graph of maximum degree at most $`\Delta`$.

[check.py](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/bounded-degree-planar-universal/check.py) tests the construction on random planar graphs. The proof does not depend on it. `python3 -I check.py 20 map` builds the triangulations of Lemma 1 for 20 seconds. `python3 -I check.py 35 pack` also computes circle packings and tests the rounding step. Author runs on 27 December passed for 7,301 triangulations and 69 packings.
