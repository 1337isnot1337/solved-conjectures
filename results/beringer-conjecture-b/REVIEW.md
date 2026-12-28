# Review and sources for Beringer’s Conjecture B

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3497)

## Exact target

Timo Beringer, *Reference patterns of semantic paradoxes and the problem of their graph-theoretic characterization*, dissertation, LMU München, 2025, [https://edoc.ub.uni-muenchen.de/35655/](https://edoc.ub.uni-muenchen.de/35655/), page 94.

> Conjecture 2.8.8 (Conjecture B). If every subdivision of a digraph G is strongly kernel-perfect, then G is safe.

The definitions of safe digraphs, of subdivisions and of strongly kernel-perfect digraphs (Definition 2.7.1) in the [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/beringer-conjecture-b/PROOF.md) agree with those of the dissertation. The same statement is Question (2) in Section 9 of Qianli Zeng, *A Note on Dangerous Acyclic Digraphs without Finitary Yablo Minors*, [arXiv 2612.14981](https://arxiv.org/abs/2612.14981), 9 December 2026.

## What is due to Zeng

The digraph and the system without a consistent assignment on it are Zeng’s (his Theorem 4.2). He used them against Beringer’s Conjectures A and D and wrote that Conjecture B stays open. New here is the proof that every subdigraph of every subdivision of this digraph has a kernel. The proof page repeats his argument so that the counterexample can be checked without the paper.

## Proof review

Claude wrote the proof. Two sessions that did not take part in developing it, one of OpenAI Codex and one of Claude, read all of it on 27 December 2026, and neither found a gap. The Codex session also compared the definitions and the conjecture with the dissertation and checked Zeng’s theorem in the paper. The Claude session compared the statement with Zeng’s Question (2). They checked these points.

- Both parity cases of Lemma 1, paths cut short by a deletion, deleted original vertices and vertices without out-arcs.
- In Lemma 2, that the sets decrease and become stationary, the choice of the vertex with the least ordinal, the successor and limit cases, that only finitely many vertices look at each child, and that the final point does not depend on the stage.
- Zeng’s system, in particular that coordinate $`k`$ uses only children $`i\ge\lfloor k/2\rfloor`$.

The Codex session read the text with SHA-256 `d4944bf266e8fb23b9935ce96673501548b66c521cc1cb17f723c1e4fb1e3f2a`, which is on the [research branch](https://github.com/1337isnot1337/solved-conjectures/blob/ee6df91912e77fe0bfc1045e2bb29c9c18b98048/research/beringer-conjecture-b/README.md). It asked for a more precise remark on the converse of the conjecture. The Claude session read the text with that change, SHA-256 `1b31015598467933b92c42a0ad163d177cf5df43b97f18ad29c5f7eb2eeb2c5b`. The version here adds only the line with authors and date.

There is no external refereeing. A [Lean proof](FORMALIZATION.md) was added later.

## Computation

The proof does not depend on computation. The [program](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/beringer-conjecture-b/check_reduction.py) tests Lemma 1 on finite digraphs. It deletes random vertices and arcs from random subdivisions and compares the kernels with the fixed points of the reduced system, by trying all assignments. In 4,000 cases there was no mismatch, and in 420 of them the number of kernels was not 1. `python3 check_reduction.py` takes about one second. The infinite part, Lemma 2, is not tested.

## Earlier work

Searches on 27 December 2026 covered arXiv, DataCite, the citations of Zeng’s paper in Semantic Scholar, OpenAlex, general web search, GitHub code, repository and issue search, the Hexagon and Palomar registries, a local index of public collections of claimed solutions, and both branches and the issues of this repository. No answer to Conjecture B was found.

- Zeng proves the conjecture for digraphs with at most countably many ends.
- Sjur Dyrkolbotn, Claude Fable 5.2 and Michał Walicki, [arXiv 2611.29786](https://arxiv.org/abs/2611.29786), prove that parity-safe digraphs with at most countably many ends are kernel-perfect. The digraph here has uncountably many ends.
- Landon Rabern, Brian Rabern and Matthew Macauley introduced dangerous reference graphs in [2013](https://doi.org/10.1007/s10992-012-9246-2) and asked for a characterization.
