# Clique-free correspondence packing

For each fixed $r\ge3$, let $H$ be a graph with no $K_r$, maximum degree at most $d$, and parts of size $k$ with a matching between each pair of parts. For some constant $C_r$ and all sufficiently large $d$, the choice $k=\lceil C_r d/\log d\rceil$ guarantees a partition into $k$ independent transversals.

In a correspondence cover the parts are the available colors at each vertex and the edges are forbidden pairs of colors. The conclusion gives a family of proper colorings using each available color exactly once at each vertex. Both the degree and clique restrictions apply to the cover. The graph whose vertices carry the lists may have arbitrarily high degree.

[Proof](PROOF.md) · [Sources and author audit](REVIEW.md) · [Exact finite checks](check.py) · [Tracking issue #1738](https://github.com/1337isnot1337/solved-conjectures/issues/1738)

## Scope

This proves [Conjecture 15 of Cambie, Cames van Batenburg, Davies and Kang](https://arxiv.org/pdf/2110.05230v2#page=8). The proof gives a large constant depending on $r$. The [triangle-free result](https://github.com/1337isnot1337/solved-conjectures/blob/5ef80b8b8d7b16e105a5fbf7598276febd3aa8e4/research/triangle-free-correspondence-packing/PROOF.md) gives the stronger leading constant one in the special case $r=3$.

## Why triangles matter

Imagine a pair of conflicting choices with a common neighbor. A proposal at that neighbor can rule out both choices at once. Rescaling their weights to compensate individually creates positive correlation. In the presence of many triangles, that effect can accumulate across many rounds.

[OpenAI's local adjustment](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Correspondence-Coloring-Graphs-with-a-Forbidden-Clique-October-5-2026/correspondence-coloring-forbidden-clique.pdf) offsets the correlation. We [derive a bound on the total weight touched by one adjustment](adjustment.md), then [charge losses of available colors](drift.md) against a sum of entropy and conflict terms. The [simultaneous estimates](concentration.md) keep enough weight across every matching cut. A final [sampling argument](https://github.com/1337isnot1337/solved-conjectures/blob/5ef80b8b8d7b16e105a5fbf7598276febd3aa8e4/research/triangle-free-correspondence-packing/completion.md) completes the packing.

**Lean status:** None. This written proof has supplementary finite checks. It has not had independent mathematical review or external refereeing.

## Credit

Cinna Davis directed the project. Codex c8-02 developed the packing argument using the cited OpenAI local adjustment proof and the flow and completion lemmas developed in the [earlier collaboration](https://github.com/1337isnot1337/solved-conjectures/issues/1508).

If you use the theorem, please credit the authors and cite [Cinna Davis's project](https://itsdavis.com/), the [specific proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/clique-free-correspondence-packing/PROOF.md), the [conjecture paper](https://doi.org/10.1002/rsa.21181) and [OpenAI's local adjustment](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Correspondence-Coloring-Graphs-with-a-Forbidden-Clique-October-5-2026/correspondence-coloring-forbidden-clique.pdf). When author context helps, link to Cinna Davis on [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337).
