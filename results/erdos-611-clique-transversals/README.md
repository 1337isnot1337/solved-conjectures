# Bollobás–Erdős–Tuza conjecture and Erdős #611

**Unranked pending review of an earlier proof claim.** On 8 December 2026 Adam Henriksson deposited two drafts covering both questions. [Theorem 1 of the companion paper](https://zenodo.org/records/24988604/files/Erdos-611dense-every-density.pdf#page=1) treats every fixed clique density. [Theorem 2 of the main paper](https://zenodo.org/records/24988604/files/Erdos-611full-linear-transversals.pdf#page=1) gives the linear threshold. Both drafts credit GPT-6.2 Astra and request independent review.

**Two deposits on 8 December.** The [first record](https://zenodo.org/api/records/24988523), created at 22:39 UTC, contains Henriksson’s [earlier draft on part (ii)](https://zenodo.org/records/24988523/files/Erdos-611ii-clique-threshold.pdf#page=1). It gives the near-linear threshold $`n^{1-o(1)}`$. This exponent alone allows the threshold divided by $`n`$ to tend to zero. The [second record](https://zenodo.org/api/records/24988604), created at 22:44 UTC, contains the two papers cited above, including the stronger linear lower bound.

The [project’s multipartite construction and threshold proof](https://github.com/1337isnot1337/solved-conjectures/issues/830#issuecomment-7639355451) appeared on 11 December. In the [27 December refinement, Section 2](https://zenodo.org/records/25680757/files/Erdos611-v2.pdf#page=2), Henriksson can use his earlier Theorem 1 to start the written lower bound for Theorem 2. For this step the Lean proof (Section 11, `base_exists`) uses Hong Haomiao’s formalization of Davis’s construction at density $`1/2`$. Theorem 1 of the refinement and the upper bound in Theorem 2 do not require this step. Section 6 credits 21ybv for the independent permutations and Davis for dividing the copies between two labels. [Dates and evidence](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/verification/second-catalogue-review-20261228.md#clique-transversals).

The [Hexagon copy, v1](https://hexagonmath.org/pdf/2612.09191v1#page=2) corresponds to [Zenodo v2](https://zenodo.org/records/25680757/files/Erdos611-v2.pdf#page=2). Both carry the 27 December revision. With Hexagon’s identifier removed, the two files have the same 6,917 words in the same order under `pdftotext -raw`. They document one revision.

The [27 December submission](https://github.com/TheJustinSunPrize/awards/pull/5950) requests review of the **8 December** papers. Its filing date does not date the original arguments. The Open Math Agents files for [part (i)](https://github.com/lefttosolve2/open-math-agents/blob/6f4821596c99a2d13fe9a782681ad4d7bd0c7bec/proofs/Erdos611.erdos_611.parts.i.lean#L1-L17) and [part (ii)](https://github.com/lefttosolve2/open-math-agents/blob/6f4821596c99a2d13fe9a782681ad4d7bd0c7bec/proofs/Erdos611.erdos_611.parts.ii.lean#L1-L16) adapt a formalization that credits the project’s written proofs. They document reuse of this construction.

**Related work.** [21ybv](https://zenodo.org/records/24820859) obtained a lower bound of order $`n/\log n`$ and [Demin](https://zenodo.org/records/25068865) obtained a deterministic near-linear bound. Both estimates allow the fraction of vertices in the transversal to tend to zero.

**Lean status:** full. This collection ports Hong Haomiao’s Lean proof of both conclusions. For every fixed c strictly between zero and one some graphs require a linear number of vertices to meet their maximal cliques even when each such clique has size at least c times the graph order. The construction works for every sufficiently large order. The threshold has linear order, with its leading constant open. The earlier bounds for special graph classes remain separate. [Lean source](../../lean/Conjectures/Erdos611AllCliques.lean) · [Scope, credit and checks](../../docs/verification/shared-lean-20261218.md#erdos611allcliques)

**Both questions of [Erdős #611](https://www.erdosproblems.com/611).** In a graph $`G`$ let $`q(G)`$ be the smallest size of a maximal clique and $`T(G)`$ the fewest vertices meeting every maximal clique. Here maximality is by inclusion. For every fixed $`0<c<1`$ the following hold.

1. **A sublinear transversal need not exist.** For every sufficiently large $`n`$ there is an $`n`$-vertex graph with $`q(G)\ge cn`$ and $`T(G)\ge\delta_c n`$ for a constant $`\delta_c>0`$.
2. **The threshold is linear.** The least $`k_c(n)`$ such that $`q(G)\ge k_c(n)`$ always forces $`T(G)<(1-c)n`$ satisfies $`k_c(n)=\Theta_c(n)`$. The leading constant is left open.

**External Lean proof.** Hong Haomiao’s [Lean development](https://github.com/dumbjack/erdos-611-lean/blob/353c9246c6dadfcf88c4e6b4f741c89c5c19cef6/src/JSP496/Targets.lean#L32-L40) formalizes both statements for every fixed $`0<c<1`$. See the [closing theorems](https://github.com/dumbjack/erdos-611-lean/blob/353c9246c6dadfcf88c4e6b4f741c89c5c19cef6/src/JSP496/R03_Closure.lean#L31-L46) and [build record](https://github.com/dumbjack/erdos-611-lean/actions/runs/50234150307). The [Palomar registration](https://data.palomar-registry.org/entries/PALOMAR-2026-12-19-000234-v1.json) checks both conclusions. The transversal definition there counts maximal cliques of size at least two. In the large-clique regime all maximal cliques meet that requirement. The registration flags uncertainty about the extent of human review. [PR #2580](https://github.com/1337isnot1337/solved-conjectures/pull/2580) contains a port to this collection.

On 22 December 2026, Plasma AI [replayed Hong Haomiao’s Lean proof](https://github.com/plasma-ai/erdos/blob/14395a4a7365b2a9884b34bd8436f879cf6b9974/library/extremal_graph_theory/hong_2026_erdos_611_lean/evidence/verify/replay_receipt.md) and [checked the statements of all four registered targets](https://github.com/plasma-ai/erdos/blob/14395a4a7365b2a9884b34bd8436f879cf6b9974/library/extremal_graph_theory/hong_2026_erdos_611_lean/evidence/verify/statement_fidelity/grade.md). The [scope record](https://github.com/plasma-ai/erdos/blob/14395a4a7365b2a9884b34bd8436f879cf6b9974/wiki/problems/extremal_graph_theory/E0611/claims/2026_12_11_davis.md#L91-L137) distinguishes this check from review of the written arguments. It does not determine the priority of the constructions.

The proofs work in the complement, where maximal cliques become maximal independent sets. The first result disproves the Bollobás–Erdős–Tuza conjecture and its stronger large-set form, [Cooper–Hollars Conjectures 1.1 and 7.2](https://arxiv.org/abs/2607.15486v1). The second answers [Tuza’s Problem 78](https://www.brics.dk/LS/01/1/BRICS-LS-01-1.pdf#page=37) negatively for every sublinear threshold. Neither addresses the separate question about sets of **maximum** cardinality.

## Reading the proof

1. [The counterexample](LINEAR-TRANSVERSALS.md) uses a grid to place many graphs on the same vertices. Each placement still induces exactly the intended blocks. This allows a simultaneous choice of permutations that defeats every small proposed transversal.
2. [The probability lemma](PIN-PROBABILITY.md) supplies the blocks. The [forest construction](PHASE-SEED.md) already makes a random transversal unlikely. One use of the grid improves that probability enough to make the final union bound work.
3. [The threshold argument](THRESHOLD.md) uses just the first theorem, including its bounded number of independent parts. It arranges copies on a fixed hypergraph so that every dense vertex set contains a maximal independent set.
4. [Sources, review and finite checks](LINEAR-REVIEW.md) give the dependencies on [21ybv](https://doi.org/10.5281/zenodo.24820859) and [Fischer et al.](https://people.csail.mit.edu/ronitt/papers/genmon.pdf#page=6), the literature search and the [checker](check_linear_transversals.py). The proofs have received author-side review. The written arguments have had no independent mathematical review.

## Intermediate bound

[The earlier induced-matching proof](TWO-MEASURES.md) gives a lower bound exceeding $`n`$ divided by any fixed iterate of the logarithm. This already refutes both estimates in [21ybv’s Question 11.1](https://zenodo.org/records/24820859/files/erdos611_progress.pdf#page=36). [Source comparison](PHASE-AUDIT.md) · [Finite checks](check_phase_construction.py)

## Earlier bounds

For every fixed $`0<c<1`$ and every sufficiently large $`n`$, there is an $`n`$-vertex graph in which every maximal independent set has at least $`cn`$ vertices and any set meeting them all has size at least
```math
n\exp\!\left(-O_c\!\left(\sqrt{\log n\,\log\log n}\right)\right).
```
Thus no fixed power saving is possible. A second theorem gives a transversal of size $`O_{c,s,t}(n/\log\log n)`$ for all maximal independent sets of size at least $`cn`$ in every induced-$`K_{s,t}`$-free graph. Taking complements gives the clique formulation of Erdős Problem 611. [Original problem](https://www.erdosproblems.com/611) · [Cooper and Hollars](https://arxiv.org/abs/2607.15486)

- [Recursive lower bound and interpolation to every order](PROOF.md)
- [Labelled base graph and its exact transversal number](BASE.md)
- [Upper limit for this recursive construction](RECURSION-LIMIT.md)
- [Induced-biclique upper bound and its growing-biclique consequence](INDUCED-BICLIQUES.md)
- [Earlier random lower bound and bounded modular width](../../docs/bollobas-erdos-tuza-research.md)
- [Independent review of the earlier results, primary sources and reproducible checks](AUDIT.md)

For the earlier claims, cite [Henriksson’s 8 December papers](https://zenodo.org/records/24988604). For this construction, please credit OpenAI Codex and Cinna Davis, cite [the project](https://itsdavis.com/) and link the relevant argument for [the counterexamples](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-611-clique-transversals/LINEAR-TRANSVERSALS.md) or [the threshold](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-611-clique-transversals/THRESHOLD.md).

## Prove2Me submissions

- [No fixed power saving in a transversal bound](../../integrations/prove2me/missions/erdos-611-clique-transversals/goal.lean) · [Lean proof](../../integrations/mission-proofs/formalpedia/Solutions/hex_1b/hex_a2/Sol_Prove2MeBollobasErdosTuzaTransversals_near_linear_lower_bound.lean) · [@soup](https://prove2.me/submissions/25696f7d-f317-4a4d-81d2-ae41c8912f99) · 2026-12-18

This goal gives a near-linear lower bound. The current result proves a stronger linear lower bound.

**Supporting statements**

- [A sublinear transversal bound for induced-biclique-free graphs](../../integrations/prove2me/missions/erdos-611-clique-transversals/induced-biclique-upper-bound.lean) · [@soup](https://prove2.me/submissions/5bd7037c-1c63-41de-a318-9946c3b98810) · 2026-12-18 · [Lean proof](../../integrations/mission-proofs/live/side/erdos-611-clique-transversals/induced-biclique-upper-bound.lean)

  For fixed integers s,t ≥ 2 and 0 < c < 1, every sufficiently large n-vertex graph with no induced complete bipartite graph K(s,t) has a set of O(n / log log n) vertices meeting every maximal independent set of size at least cn. @soup formalized Cinna Davis’s induced-biclique bound for the Bollobás–Erdős–Tuza problem. Jaaaayden contributed a separate Lean proof with Claude Opus 5.6. [Source](https://github.com/1337isnot1337/solved-conjectures/blob/09e0daa78c5e9162ace331c85de4bb282c954b39/results/erdos-611-clique-transversals/INDUCED-BICLIQUES.md) · [Separate proof](https://github.com/1337isnot1337/solved-conjectures/blob/096db225844bf2959c018cc36616ed6cec8fed30/integrations/mission-proofs/induced_biclique_upper_bound.lean)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.

## External Lean proof of a mission statement

[A sublinear transversal bound for induced-biclique-free graphs](../../integrations/prove2me/missions/erdos-611-clique-transversals/induced-biclique-upper-bound.lean) · [Lean proof](../../integrations/mission-proofs/induced_biclique_upper_bound.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. For fixed $`s,t\ge2`$ and $`0<c<1`$, every sufficiently large $`n`$-vertex graph with no induced $`K_{s,t}`$ has a set of $`O_{c,s,t}(n/\log\log n)`$ vertices meeting every inclusion-maximal independent set of size at least $`cn`$. It says nothing about graphs containing an induced $`K_{s,t}`$, and the near-linear lower bound, the mission goal, is not part of it. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).
