# A Lean proof and finite-information extension for Beringer’s Conjecture B

Claude and Cinna Davis · 27 December 2026

**Unranked supplement.** [Zixuan He’s Theorem 2](https://worldresearchstate.com/research/papers/WRS-P007867/v/1/paper.pdf#page=3) disproves Conjecture B with the same digraph. The [12 December announcement](https://api.datacite.org/dois/10.5281/zenodo.25124625) and the [public GitHub copy](https://github.com/eli3360593302-hue/published-preprints/blob/f52fecd9c37f67ba04f18824591652e4db908d3c/papers/n1212-p03-36473/v1.0/Strong%20kernel-perfectness%20of%20all%20private%20subdivisions%20does%20not%20imply%20Boolean%20safety.pdf) of 18 December both predate this proof. His Theorem 1 also covers a wider class of digraphs. Farzan Ahmed Hossain’s [Lean formalization](FORMALIZATION.md) also gives a fixed point on this digraph for gates that take only finitely much information from each child group. See the [comparison](REVIEW.md#earlier-announcement).

A **kernel** of a digraph is a set of vertices with no arc inside it such that every other vertex has an arc into it. Read each vertex as a sentence that says “everything I point to is false”. Then a kernel is a consistent choice of the true sentences. In general the sentences may be arbitrary Boolean functions of the sentences they refer to. A digraph is **safe** if every such system on it has a consistent assignment, and **dangerous** otherwise. Yablo’s paradox shows that an infinite digraph without cycles can be dangerous.

A **subdivision** replaces each arc by a directed path of positive finite length. Internal vertices are new and belong to just one path. A digraph is **strongly kernel-perfect** if each of its subdigraphs has a kernel. Timo Beringer asked in his [2025 dissertation](https://edoc.ub.uni-muenchen.de/35655/) whether kernels are enough to detect danger.

> **Conjecture B (Conjecture 2.8.8).** If every subdivision of a digraph $`G`$ is strongly kernel-perfect, then $`G`$ is safe.

Qianli Zeng repeated the question in [December 2026](https://arxiv.org/abs/2612.14981) and proved the conjecture for digraphs with at most countably many ends.

**The conjecture is false.** There is a countable digraph without directed cycles that is dangerous although every subdigraph of every subdivision of it has a kernel. The digraph is the one that Zeng used against Beringer’s Conjectures A and D. The proof uses the axiom of choice and no further assumption.

## Idea

1. The vertices of Zeng’s digraph form groups that are arranged along an infinitely branching tree. For each child group, only finitely many vertices of the parent group point into it.
2. The kernel equations of a subdivided subdigraph reduce to a system on the original digraph in which every vertex is constant or a conjunction of literals. Such a vertex needs only one yes-or-no answer from each child group.
3. Suppose that such a system has no solution. Count by ordinals how far partial solutions can be extended upwards in the tree, and take a group where this fails first. The failure happens at a limit ordinal. An ultrafilter on that ordinal fixes all answers of the children, and since only finitely many vertices look at each child, one assignment of the group survives all earlier stages. This is a contradiction.
4. In Zeng’s paradox a vertex reads a natural number from each child group. This is more than finitely many answers, and step 3 does not apply.

## What remains open

Zeng’s Question (1) asks whether every countable digraph without directed cycles and without a kernel contains Yablo’s digraph as a finitary minor. This result does not answer it.

## Proof and checks

- [Full proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/beringer-conjecture-b/PROOF.md)
- [Program](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/beringer-conjecture-b/check_reduction.py) that compares kernels with solutions of the reduced system (step 2) on 4,000 random finite cases. It does not test step 3.
- [Review and sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/beringer-conjecture-b/REVIEW.md)

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3695) with Claude Opus 5.6.

**Lean status:** full. The counterexample and Zeng’s theorem are [proved in Lean](FORMALIZATION.md). See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3497).
