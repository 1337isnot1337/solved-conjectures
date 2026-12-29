# Erdős–Hajnal–Szemerédi independence-ratio problem

**Related work.** Two restrictions in [Erdős 75](https://www.erdosproblems.com/75) matter. The [finite coloring estimate in the proof of Theorem 2.3 by Avart, Łuczak and Rödl](https://www.impan.pl/shop/en/publication/transaction/download/product/88526#page=5) gives a near-linear guarantee that allows the fraction to tend to zero. The [construction in Appendix A](https://arxiv.org/pdf/2601.22401v3#page=37) allows [more vertices](https://arxiv.org/pdf/2601.22401v3#page=39). The independence claim here concerns a fixed positive fraction on a graph of order $`\aleph_1`$. The shared Lean proof covers the CH construction.

[Yi Yu’s 3 December criterion](https://doi.org/10.5281/zenodo.24766677) concerns the chromatic number of induced type graphs, extending [the Specker case](https://doi.org/10.5281/zenodo.24733797). The criterion does not estimate independent sets in finite subgraphs.

[Adam Henriksson’s 9 December draft](https://zenodo.org/records/25021901/files/Erdos_075.pdf#page=1) gives an independent set of size at least $`n/(2(1+\lfloor\log_2 n\rfloor))`$ and a weighted version. [Przemek Chojecki reported on 12 April](https://www.erdosproblems.com/forum/thread/75#post-5344) that he obtained the [Specker graph argument](https://www.ulam.ai/research/erdos75.pdf) with GPT-5.4 Pro. [The Open Math Agents proof](https://github.com/lefttosolve2/open-math-agents/blob/6f4821596c99a2d13fe9a782681ad4d7bd0c7bec/proofs/Erdos75.erdos_75.lean#L274-L297) treats the near-linear question using the Specker graph. In both bounds the guaranteed fraction can tend to zero. The 1982 question asks for a single positive lower bound valid at every size.

**Lean status:** partial. The [continuum tree graph and its consequence under CH](FORMALIZATION.md) are proved in Lean with the standard axioms, with CH as an explicit hypothesis; the forcing direction is not formalized.

The [1982 question, Problem 2 on page 120](https://users.renyi.hu/~p_erdos/1982-11.pdf#page=4) asks for a graph of order and chromatic number $\aleph_1$ with a uniform positive independence fraction on all finite vertex sets.

**The question is independent of ZFC if ZFC is consistent.** The [CH construction](continuum-tree.md) has an independent set of size at least $(n+1)/3$ on every nonempty finite set of size $n$. The [iteration proof](iteration.md) constructs a model in which every graph of the specified order with a uniform positive independence fraction is countably colorable. Both directions start with the consistency of ZFC.

The [first forcing proof](coloring.md) shows that the Proper Forcing Axiom already implies the negative answer. The [source and proof audit](coloring-audit.md) explains the distinction from the weaker near-linear question discussed under [Erdős 75](https://www.erdosproblems.com/75). The iteration and the PFA consequence are written arguments. Lean verifies the tree construction and its consequence under CH.

## Other set-theoretic hypotheses

If Baire space contains a nonmeager set of size $\aleph_1$, the [Baire tree construction](baire.md) gives both required cardinals and an independent set of size at least $(n+1)/3$ in each nonempty induced subgraph on $n$ vertices. The assumption holds under CH and in some models with larger continuum. Every finite induced subgraph in the construction is a Burling graph. Under the Proper Forcing Axiom the [pseudotree argument](special.md) excludes even graphs whose finite subgraphs merely embed as subgraphs of finite Burling graphs.

The [original tree construction](continuum-tree.md) always gives order the continuum and chromatic number $\aleph_1$. When CH fails this construction has more vertices than the question permits.

## Earlier necessary conditions

A graph of cardinality at most the continuum is countably colorable if its finite subgraphs have bounded vector chromatic number. Finite graphs can have bounded Hall ratio and arbitrarily large vector chromatic number.

The finite separation uses Hall ratio at most $`4+\varepsilon`$ and a vector chromatic lower bound of order $`\sqrt{\log\log n}`$. [Erdős, Hajnal and Szemerédi](https://users.renyi.hu/~p_erdos/1982-11.pdf)

## Proofs

- [The countable-coloring criterion](PROOF.md)
- [Separation of Hall ratio and vector chromatic number](vector-hall.md)
- [Obstructions for finite order-type constructions](order-types.md)
- [Monotone weights on a tree of separators](ordered-weights.md)
- [Ordered repetitions and the graph on free ultrafilters](repetitions.md)

[Scope, attribution and author checks](tree-audit.md) · [Finite tree checks](check_trees.py) · [Finite repetition checks](check_repetitions.py)

**Review of the fixed-fraction question.** On 22 December 2026, [Plasma AI’s GPT-6 reviewer](https://github.com/plasma-ai/erdos/blob/14395a4a7365b2a9884b34bd8436f879cf6b9974/wiki/problems/graph_coloring/E0075/claims/evidence/verify/whole_claim/report.md) tried to refute the CH construction, the forcing iteration and their joint consistency conclusion relative to ZFC. The reviewer found no refutation. A [separate GPT-6 grader](https://github.com/plasma-ai/erdos/blob/14395a4a7365b2a9884b34bd8436f879cf6b9974/wiki/problems/graph_coloring/E0075/claims/evidence/verify/whole_claim/grade.md) accepted that assessment. The [reviewed text](https://github.com/plasma-ai/erdos/blob/14395a4a7365b2a9884b34bd8436f879cf6b9974/wiki/problems/graph_coloring/E0075/claims/evidence/assets/whole_claim/subject.md) includes the properness argument but excludes the separate consequence under the Proper Forcing Axiom. This was an AI review of the written argument. No human referee report is recorded here.

[Discussion and checks](https://github.com/1337isnot1337/solved-conjectures/issues/836) · [Original research files](https://github.com/1337isnot1337/solved-conjectures/tree/17fbd24838da0aff7b8081d6338b5e03d601893b/research/erdos-hajnal-szemeredi-independence).

If you use these results, please credit the authors of the original problem and the proof you use, and cite [Cinna Davis’s site](https://itsdavis.com/) and [the specific result or proof you used](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-hajnal-szemeredi-independence).

## Prove2Me submissions

A uniform bound on finite vector chromatic numbers gives countable colorability. This obstruction uses a stronger hypothesis than a uniform bound on the Hall ratio.

- [Countable coloring for graphs injecting into the reals](../../integrations/prove2me/missions/erdos-hajnal-szemeredi-independence/goal.lean) · [Lean proof](../../integrations/mission-proofs/formalpedia/Solutions/hex_7f/hex_22/Sol_Prove2MeErdosHajnalVectorColoring_finite_vector_bound.lean) · [@N3thunt3r69](https://prove2.me/submissions/b656fa4f-549e-4fa3-b6d9-53e6a88ccd6f) · 2026-12-18. @N3thunt3r69 formalized the repository’s continuum obstruction argument using countably many sign tests on finite approximants. [Source](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/erdos-hajnal-szemeredi-independence/PROOF.md)

The submitted proof establishes the vector-coloring obstruction. The [shared Lean module](FORMALIZATION.md) separately proves the construction assuming CH. Neither relative consistency argument is formalized here.

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.

## External Lean proof of a mission statement

[Hall ratio at most 4+ε with growing vector chromatic number](../../integrations/prove2me/missions/erdos-hajnal-szemeredi-independence/hall-separation.lean) · [Lean proof](../../integrations/mission-proofs/hall_separation.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. This is the finite separation of Hall ratio and vector chromatic number, not the 1982 independence question. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).
