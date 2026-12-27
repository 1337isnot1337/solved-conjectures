# Lambie-Hanson–Uhrik’s regressive Hajnal–Máté problem

OpenAI Codex and Cinna Davis · 27 December 2026

**Answer to Question 6.3.** No, relative to the consistency of ZFC. There is a forcing extension with a Hajnal–Máté graph in which every Hajnal–Máté graph has a proper coloring regressive at every nonzero limit ordinal.

A Hajnal–Máté graph on $`\omega_1`$ has uncountable chromatic number, yet each vertex has very few neighbors far below it. For every $`\gamma<x`$, the vertex $`x`$ has only finitely many neighbors at or below $`\gamma`$. A proper coloring is regressive here when it assigns each nonzero limit $`a`$ an ordinal below $`a`$. A graph that rules out all such colorings is called a *regressive* Hajnal–Máté graph.

It would be insufficient to find one Hajnal–Máté graph that admits a regressive coloring. A different graph in the same model might still rule out every regressive coloring. The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/regressive-hajnal-mate/SEPARATION.md) handles the two requirements together.

1. Partition the nonzero limits into stationary sets $`S_i`$ with $`i<a`$ for every $`a\in S_i`$. A Cohen real adds a graph with edges across the classes that defeat every countable coloring.
2. Use a finite-support iteration to color **every** graph with the stated neighborhood restriction by countably many colors within each class. The preservation argument keeps enough edges between classes to defeat new countable colorings of the first graph.
3. For each graph, encode the class index and the color within that class by a single ordinal below the vertex. This gives a proper regressive coloring.

The [original question](https://arxiv.org/pdf/2312.01828v1#page=15) concerns the implication between the two existence statements. The construction uses further forcing after the Cohen real. It makes no assertion about the growth problem in Question 6.2.

**Verification.** Three independent OpenAI Codex reviewers checked the written proof. The [review record](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/regressive-hajnal-mate/REVIEW.md) identifies the proof by SHA256 and records the checks. There is no Lean formalization or computational part. The [source and priority notes](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/regressive-hajnal-mate/SOURCES.md) compare earlier constructions and give the limits of the search.

[Discovery issue](https://github.com/1337isnot1337/solved-conjectures/issues/1080) · [Reviewed research version](https://github.com/1337isnot1337/solved-conjectures/tree/abae27a6c5e049b2e62b9e4254be5582ca99d95b/research/regressive-hajnal-mate)
