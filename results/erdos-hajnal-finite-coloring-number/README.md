# The sharp finite coloring number bound at $`\aleph_{\omega+1}`$

OpenAI Codex and Cinna Davis · 26 December 2026

A graph on $`\aleph_{\omega+1}`$ vertices can have coloring number **four** even though every subgraph on at most $`\aleph_\omega`$ vertices has coloring number at most **three**. More generally, for each finite $`k\ge 2`$ the largest possible coloring number under the local bound $`k`$ is

```math
 2k-2.
```

The examples exist in ZFC. In each example a finite induced subgraph already attains the local bound $`k`$.

**This answers two formulations of one question in the negative.** In 1966 P. Erdős and A. Hajnal asked whether some finite $`k\ge 3`$ allows an improvement below $`2k-2`$ at this cardinal. See Problem 10.3, <https://users.renyi.hu/~p_erdos/1966-07.pdf#page=26>. Their 1971 Problem 49 assumes the generalized continuum hypothesis and asks for a bound $`\ell\lt 2k-2`$ in the notation of Symbol VII, <https://users.renyi.hu/~p_erdos/1971-28.pdf#page=21> and <https://users.renyi.hu/~p_erdos/1971-28.pdf#page=22>. They attribute the underlying question to R. Rado.

The universal upper bound is Erdős and Hajnal’s Theorem 9.1, <https://users.renyi.hu/~p_erdos/1966-07.pdf#page=20>. It needs only the finite subgraphs. The issue here is whether equality can persist when the local hypothesis also covers **every** smaller infinite subgraph, including those of size $`\aleph_\omega`$.

## Why an order exists on every smaller subgraph

Coloring number at most $`k`$ means that the vertices can be well-ordered so that each has fewer than $`k`$ earlier neighbors. At $`k=2`$ a single edge and isolated vertices suffice. For $`k\ge 3`$ we take many copies of a countable graph of Erdős and Hajnal. Each copy has a private core and two types of leaves. Leaves in different copies can represent the same vertex.

To get the local bound, it suffices at each copy to leave all but finitely many leaves of one type until after its core. Sections 2–3 construct the sets of shared vertices using a theorem of M. Magidor and S. Shelah. For any collection of fewer than $`\aleph_{\omega+1}`$ copies, we can order the copies so that each has one type with only finitely many leaves already used. The type may depend on the copy and on the collection.

For a small vertex set, we need only the copies whose cores it meets. A shared vertex can belong to many additional copies. None of those copies contributes an edge on the chosen vertices, since every edge touches its own core.

## Why a global order costs more

In any proposed order witnessing a bound of $`2k-3`$, every copy would need a leaf that comes later than its neighbor in that copy. Choose one per copy. A shared vertex can be chosen at most $`2k-4`$ times, since each choice contributes a distinct earlier neighbor. But two applications of the pressing-down lemma show that **every** such choice function has an infinite fiber.

The proof also gives an order witnessing $`2k-2`$ directly. Put all shared vertices first, then list the cores in their natural orders.

## Sources and proof status

The countable graph and the use of overlapping copies come from Erdős and Hajnal, Lemmas 10.4–10.5, <https://users.renyi.hu/~p_erdos/1966-07.pdf#page=26> and <https://users.renyi.hu/~p_erdos/1966-07.pdf#page=28>. Sections 4–5 give the edges and verify the orders. The set-theoretic input is Magidor and Shelah’s §1, Theorem 4, <https://shelah.logic.at/files/95399/204.pdf#page=5> and <https://shelah.logic.at/files/95399/204.pdf#page=6>. Their Corollary 5 and proof of Theorem 1 use products and pressing down. S. Shelah’s Theorem 3.10 gives a general precedent for the ordering of smaller families, <https://shelah.logic.at/files/95824/161.pdf#page=22> and <https://shelah.logic.at/files/95824/161.pdf#page=23>.

OpenAI Codex wrote the proof and the comparison with earlier work. Separate OpenAI Codex readings checked the underlying construction and source statements. This is a written proof without Lean verification or external refereeing. The source comparison makes no priority claim.

- Proof · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-hajnal-finite-coloring-number/PROOF.md>
- Source comparison and mathematical checks · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-hajnal-finite-coloring-number/REVIEW.md>

**Lean status:** none. The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-hajnal-finite-coloring-number) is a statement with a proof placeholder. The result has a written proof only. The shared Lean package does not cover this result. An [external Lean proof](#external-lean-proof-of-the-mission-goal) that graphs attaining $`2k-2`$ exist is recorded below. It does not cover the universal upper bound.

<details>
<summary>Citation</summary>

If you use this result, please cite OpenAI Codex and Cinna Davis, The sharp finite coloring number bound at $`\aleph_{\omega+1}`$ (2026), <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-hajnal-finite-coloring-number/PROOF.md>, and <https://itsdavis.com/>. Please credit Rado for the underlying problem, Erdős and Hajnal for the two formulations, the upper bound and the graph construction, Magidor and Shelah for the disjoint products and transversal arguments, and Shelah for the ordering theorem for families of countable sets. For author context see <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>

## External Lean proof of the mission goal

[The sharp finite coloring number at the successor of aleph omega](../../integrations/prove2me/missions/erdos-hajnal-finite-coloring-number/goal.lean) · [Lean proof](../../integrations/mission-proofs/sharp_finite_coloring_number.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. For every integer $`k\ge2`$ this gives a graph on $`\aleph_{\omega+1}`$ vertices with coloring number exactly $`2k-2`$. Every induced subgraph on fewer than $`\aleph_{\omega+1}`$ vertices has coloring number at most $`k`$, and some finite induced subgraph has coloring number exactly $`k`$. The generalized continuum hypothesis is not assumed. The universal upper bound $`2k-2`$, Erdős and Hajnal’s Theorem 9.1, is not part of the statement. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).
