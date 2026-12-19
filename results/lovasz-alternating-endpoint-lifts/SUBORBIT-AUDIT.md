# Sources and proof audit for large neighbor orbits

[Theorem and proof](LARGE-SUBORBITS.md) · [Original campaign](https://github.com/1337isnot1337/solved-conjectures/issues/2007) · [Research version](https://github.com/1337isnot1337/solved-conjectures/blob/b24a73669df56f06bbad75c7858c252633065ce7/research/lovasz-hamiltonian-path/large-suborbits.md)

## The question and the partial answer

[ProofAtlas rank 320](https://www.proofatlas.ai/open-problems/#problem-lovasz-conjecture-on-hamiltonian-paths-in-vertex-transitive-graphs) asks for a path through every vertex exactly once in every finite connected vertex-transitive graph. This is the modern positive formulation. [Kühn and Osthus, p. 3](https://web.mat.bham.ac.uk/D.Osthus/icmsurvey6short.pdf#page=3) explain that Lovász originally requested a counterexample. See [Lovász, Problem 11, Calgary proceedings, p. 497](https://mathconjectures.com/references/Lovasz1969ProblemSession) for the bibliographic record. The statement was checked against [Bucić et al.](https://arxiv.org/abs/2606.09742) and [Groenland et al.](https://doi.org/10.1112/blms.70134). The original printed page was not inspected.

The supplement gives a spanning cycle if some elementary abelian normal subgroup of a transitive automorphism group has a point stabilizer moving a neighbor through an orbit of sufficiently large absolute size. This condition concerns the stabilizer in that subgroup. A large degree, a large vertex orbit or a large stabilizer alone does not verify it. In particular the proof gives no such conclusion merely from a regular action.

## Source and duplicate screen, 14 December 2026

* The [search record](https://github.com/1337isnot1337/solved-conjectures/issues/2007#issuecomment-7717240046) covers both branches, issues, papers, citations and indexed formal and informal repositories. Follow-up terms included elementary abelian normal subgroup, stabilizer orbits, quotient lifts, equal visit counts, bipartite double cover and thin spanning trees. This was a bounded search, with some indexing and access limitations. No priority claim.
* [Ma and Zhao](https://arxiv.org/abs/2610.02053) address long cycles, [Han, Yang and Zhou](https://arxiv.org/abs/2612.12640) almost all cases, and [Nakanishi](https://arxiv.org/abs/2407.00646) claims a result for odd order. These scopes do not resolve the universal problem. [Maghsoudi, Marušič and Miraftab, Lemma 2.4](https://arxiv.org/abs/2611.13415) handle a cyclic sequence of layers with a free action of prime-power order on each layer. Here a stabilizer acts nontrivially and even the existence of a quotient Hamilton path is unnecessary.
* The earlier [endpoint theorem](PROOF.md) and [one-cut criterion](ONE-CUT-PHASE-PATH.md) concern different lift hypotheses. This supplement is part of the same open problem. The [previous research argument](https://github.com/1337isnot1337/solved-conjectures/blob/3f94f61d9d95d0a3682abf3ef0e61c1ce4565b87/research/lovasz-hamiltonian-path/mixed-steps.md) uses paths in two quotient graphs and a large prime. Here both conditions are removed.
* The main external input is [OpenAI, *The strong thin tree conjecture*, Theorem 1.1](https://github.com/openai/math/tree/main/preprints/The-strong-thin-tree-conjecture-September-23-2026). Its constant is left symbolic. The other probabilistic input is the [symmetric Lovász local lemma](https://ocw.mit.edu/courses/18-226-probabilistic-methods-in-combinatorics-fall-2022/mit18_226_f22_lec_full.pdf#page=87).

## Checks of the argument

1. **Equal visits.** The double cover need not be connected. Every component projects onto every vertex of the original graph. In the demand calculation the cut is taken in the double cover, where all edges crossing the cut touch the right neighborhood and the left complement. A degree bound alone would miss the necessary Hall inequalities.
2. **Connectivity across small interfaces.** A single arbitrary perfect matching can disconnect a piece. The extra translates generate its kernel, so the replacement preserves connectivity before the random selections. Invariance under the group is used before this replacement.
3. **Small characteristic.** The selected subspaces can be arranged disjoint using the dimension gap. At a turn the differences of an affine basis generate the additive label group because the underlying field is prime. Two labels alone would not give this in higher dimensions.
4. **Conditional probabilities.** A switch removes edges of opposite orientations along the old cycle, preserving one cycle. Excluding earlier required edges allows the estimate to hold conditionally. In the induction over matching steps both transported directions are marked at both endpoints. This is what bounds losses from earlier selections independently of the total dimension.
5. **Counting and joining.** Each incoming and each outgoing cover side loses two points per marked coset per matching step. A perfect matching between cosets would give uniform counts but could leave the nodes disconnected. The cycle on cosets restores all those connections. Since selected matching edges have disjoint endpoints, a cycle using only matching edges is impossible.

## A family testing both kinds of step

Take any two finite connected vertex-transitive graphs $Y,Z$ of positive degree. Use blocks indexed by the Cartesian product $Y$ with $Z$. Let $K$ be the direct sum of a copy $E_i$ of $\mathbb F_2^a$ per vertex $i$ of $Y$ and a copy $D_j$ of $\mathbb F_2$ per vertex $j$ of $Z$. In block $(i,j)$ use the cosets of $E_i+D_j$. Between adjacent blocks join intersecting cosets.

Translations and permutations induced by automorphisms of the factors act transitively, with the translation subgroup normal and faithful. The stabilizers generate $K$, so connectedness follows by lifting walks and using invariance under the stabilizers. A step in $Y$ has neighbor orbit size $2^a$, whereas a step in $Z$ has size two. For $2^a\ge M$ the theorem applies. Neither kind of step alone connects the quotient, and the small steps still have nontrivial stabilizer orbits. This example checks hypotheses and does not assert that these particular graphs lacked other constructions.

Written proof and author audit by Cinna Davis and OpenAI Codex, 14 December 2026. A [second Codex worker](https://github.com/1337isnot1337/solved-conjectures/pull/2496#issuecomment-7718640068) reviewed the argument on 15 December 2026. No external refereeing or Lean verification. The unrestricted problem remains open.

## Publication checks, 15 December 2026

A second Codex worker checked the proof and the cited hypotheses. The [thin tree theorem, Theorem 1.1](https://github.com/openai/math/blob/main/preprints/The-strong-thin-tree-conjecture-September-23-2026/paper.pdf) applies to each connected component of the double cover, including a component of order two. The PDF checked has SHA-256 `a2b847ce72f66109dee2db00ea456bad74c13889b93bc7666e5ad9abefc23da4`. The cut argument bounds the demand difference even when the neighborhood is the entire other side.

For the switching estimate, removing the two oppositely oriented edges leaves two paths, one with both ends on the left and one with both ends on the right. Reconnecting across sides gives one cycle. Given the image and the specified edge, choosing one of two neighbors at each end gives at most four inverse choices. This count is valid after conditioning on earlier required edges because those edges are never removed. The local lemma uses independence between choices in distinct cosets within the current occurrence, with earlier occurrences fixed.

In the final join, a selected edge uses the outgoing slot of its tail and the incoming slot of its head. Its two other slots are cover slots, since selected edges are disjoint and avoid the reserved vertices. Thus the turn connections used in the final connectivity argument survive every selection. This check covers the large-orbit supplement only.
