# Circuits have unique representations in circuit systems of matroids

**Earlier manuscript.** [Open Math, 27 November 2026](https://github.com/kolinhuang0427/open-math-results/blob/5697c5af6a422ea6ded896ee2808414308178443/targets/dochtermann-2609.13361-conj7.5/PROOF.md#L7-L19) already states both conclusions. See [the published entry](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/circuit-systems-unique-union/README.md) for the status of this later proof and formalization.

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026

**Answer.** [Conjectures 7.4 and 7.5](https://arxiv.org/pdf/2609.13361#page=22) of Dochtermann, Huang, Mawhinney, Oh and Xu are true. In a circuit system every circuit is the unique union of exactly one subfamily. If the unique union of the whole system is a circuit, then no element lies in three of its circuits.

## Background

The *unique union* of some sets consists of the elements that lie in exactly one of them. A matroid of corank $`g`$ has a *circuit system* if it has $`g`$ circuits such that every nonempty subfamily has a dependent unique union. The model is a graph. The edge sets at all vertices but one form such a system for the cographic matroid. [Corry, Dochtermann, McClain, Perkinson and Yi](https://arxiv.org/abs/2509.11460) introduced these systems and proved Stanley’s conjecture on pure O-sequences for the matroids that have one.

## Results

Let $`C_1,\ldots,C_g`$ be a circuit system of a matroid $`M`$, and let $`C_S`$ be the unique union of the $`C_i`$ with $`i\in S`$.

| Statement | Status |
| --- | --- |
| Conjecture 7.4: every circuit $`D`$ equals $`C_S`$ for exactly one $`S`$ | **proved** |
| Conjecture 7.5: if $`C_{[g]}`$ is a circuit, the elements in at least three $`C_i`$ form an independent set | **proved**, and there are no such elements |
| If $`C_{[g]}`$ is a circuit, then $`M`$ is cographic up to coloops, and the $`C_i`$ are the edge sets at the vertices of a graph | **proved** |
| Question 7.6: is $`S\mapsto C_S`$ injective for connected $`M`$? | **no**, by Example 6.8 of the paper itself |

## Idea of the proof

In the graph model $`C_{[g]}`$ is the edge set at the last vertex, call it 0. Remove the vertex 0. The rest is connected, and it has blocks arranged like a tree. One can remove a second vertex that is a neighbour of 0 and not a cut vertex, and then use induction.

The proof does the same without a graph. Removing the vertex 0 becomes the contraction of the circuit $`D=C_{[g]}`$, and the blocks become the connected components of $`M/D`$. A theorem of Corry et al. orders these components. The first component contains a suitable $`C_v`$. The last component, for the ordering that belongs to $`v`$, shows that every element of $`C_v`$ lies in at most one other circuit.

The complete argument is in the [proof](PROOF.md).

## Verification

This is a written proof without Lean verification. A [program](check.py) checks the statements for all matroids of corank at most four and for random ones of corank five and six. The [audit](AUDIT.md) records the sources, the search for earlier answers and the checks.
