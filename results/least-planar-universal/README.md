# There is no least graph containing every planar graph

Claude and Cinna Davis · 27 December 2026

Ulam asked whether some countable planar graph contains every countable planar graph as a subgraph. Pach (1981) proved that none does. So a graph that contains every planar graph has to be nonplanar, and many different ones are known. Huynh, Mohar, Šámal, Thomassen and Wood [asked](https://arxiv.org/pdf/2109.00327v2#page=77) whether there is a smallest one:

> Does there exist a graph $`U_0`$ that contains every planar graph and is a subgraph of every graph that contains every planar graph?

All graphs here are finite or countably infinite, and subgraphs need not be induced.

**No.** There are two graphs that both contain every planar graph, such that no graph containing every planar graph is a subgraph of both.

## Idea

- *Tubes.* Start with a wheel and add vertices around its rim in rounds. In each round there are two ways to continue, so every infinite 0-1 word $`w`$ gives a planar graph $`G_w`$, a tube that spells $`w`$.
- *A graph with few continuations.* In the first graph $`V`$ any three vertices have only finitely many common neighbours. Each new vertex of a tube is joined to three earlier ones. So from a given start there are only finitely many copies of the first $`t`$ rounds in $`V`$.
- *A graph that commits early.* The second graph $`U`$ is glued from finite pieces of planar graphs along a tree. Each piece already contains a long continuation of every tube in the piece before it. Inside a planar graph a tube cannot be continued in two really different ways. So a copy of the first $`t`$ rounds in $`U`$ fixes the next $`g(t)`$ letters of the word, where $`g`$ can grow as fast as we like.
- *Counting.* A graph inside both $`U`$ and $`V`$ has both properties. If $`g`$ grows fast enough compared with the number of copies in $`V`$, the words that can be spelled from a given start have measure zero. There are only countably many starts, so some tube $`G_w`$ is missing.

## Proof and checks

- [Full proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/least-planar-universal/PROOF.md).
- [Review and sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/least-planar-universal/REVIEW.md).

**Scope.** The question also appears as Problem 34.1 of the [MATRIX–IBS workshop list](https://dimag.ibs.re.kr/home/cook/wp-content/uploads/sites/14/2026/09/Open_Problems_Matrix_IBS_2023-tinyupdate2026.pdf#page=25), which asks in short form for a "minimal" graph. The theorem answers the question as the paper states it. No universal graph is minimal in the sense that nothing can be removed from it, for a simple reason given at the end of the proof. The result does not decide whether some universal graph is contained in each of its own universal subgraphs.

**Lean status:** full. The [Lean formalization](FORMALIZATION.md) proves the theorem. It defines a graph as planar if every finite induced subgraph has a crossing-free straight-line drawing. The separate claim about faces in Lemma 3(1) is proved for rotation systems of genus zero. The main theorem does not use that claim. The proof uses no computation. See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3338).
