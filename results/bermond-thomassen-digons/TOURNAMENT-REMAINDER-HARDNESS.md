# Tournament remainder after maximum digon deletion: a sharp missing-degree boundary

**Status:** complete result about a certificate for Bermond–Thomassen. Not a result about the complexity of unrestricted cycle packing or a resolution of the conjecture. Direct written self-audit only; no independent review, Lean formalization, or priority claim.

For a digraph $`D`$, let $`J`$ be its digon graph and $`Q`$ its missing-pair graph. An edge of $`J`$ means both directions occur. An edge of $`Q`$ means neither occurs. The **tournament-remainder problem** asks whether some maximum-cardinality matching of $`J`$ leaves a tournament after deleting its endpoints.

**Theorem.** The tournament-remainder problem is polynomial when $`\Delta(Q)\le1`$. It is NP-complete when $`Q`$ is a disjoint union of paths on at most three vertices, even when $`J`$ is a disjoint union of triangles and isolated vertices, $`D`$ is strongly connected, and
```math
\delta^+(D)=\delta^-(D)=2k-1,\qquad k=\nu(J)+1.
```
The same hardness holds for deletion of a matching with no maximality requirement: any matching leaving a tournament is automatically maximal, and on these instances every maximal matching of $`J`$ is maximum.

## Polynomial side

If $`Q`$ is a matching plus isolates, its components are cliques, and the [component–block flow test](COMPONENT-BLOCK-FLOW.md) applies to the graph of missing pairs induced on vertices that some maximum matching of $`J`$ can leave unmatched. Hall's condition in that test is equivalent to the existence of a tournament remainder. The problem is in NP in general: verify the matching, compare its size with the polynomial-time maximum matching number, and verify the induced remainder.

## Source problem and occurrence bounds

Start from 3-SAT. Use the cyclic-copy transformation of [Tovey](https://doi.org/10.1016/0166-218X(84)90081-7), included here for the sign-specific degree bound. For a variable with $`d`$ occurrences, replace the occurrences by different variables $`x_1,\ldots,x_d`$ of the same respective signs. For $`d\ge2`$, add all cyclic implications $`\neg x_i\vee x_{i+1}`$, with index $`d+1`$ interpreted as 1. If one copy is true, the directed implication cycle makes all of them true; otherwise all are false. When $`d=1`$ no implications are needed. Satisfiability is therefore unchanged. Every copy appears once in an original clause and, when it belongs to a nontrivial cycle, once positively and once negatively in the added clauses. Each sign of each copy occurs at most twice. All clauses have two or three literals. Variables with no occurrences can be dropped. Restrict to nonempty 3-SAT instances.

## Digon and missing-pair gadgets

Create a triple for each copy variable and each clause. Let $`m`$ denote the total number of triples. Make all three pairs within a triple digons. No other pair will be a digon. A maximum matching therefore takes one edge per triple, so it leaves one survivor from each triple and $`k=m+1`$.

A variable triple contains the choices true and false, plus one dummy. A ternary clause triple has one vertex per literal. A binary clause triple uses two literal vertices and one dummy.

For each literal vertex, mark exactly one missing pair: the pair with the variable choice that falsifies that literal. For each dummy also mark a missing pair to its own distinct core sentinel, defined below; no sentinel is a literal vertex or a variable choice.

These are all the missing pairs. A literal vertex has degree one in $`Q`$, and the only possible common neighbors of two literal vertices in $`Q`$ are the variable choice vertices. The degree of any such choice vertex is at most two by the separate sign-occurrence bound. The dummy–sentinel edges are isolated in $`Q`$, as sentinels are distinct and have no other marked pairs. Thus $`Q`$ is a disjoint union of isolated vertices, isolated edges, and paths on three vertices.

## Exact two-sided degree floor and strong connectivity

Take a core of $`q=4m+3`$ vertices carrying the cyclic regular tournament: on labels modulo $`q`$, orient $`u\to u+i`$ for $`1\le i\le 2m+1`$. Its directed cycle of step one makes it strongly connected. Partition the core into $`B_-`$ of size $`2m+1`$ and $`B_+`$ of size $`2m+2`$. Choose all sentinels inside $`B_+`$, which has enough room because there is at most one dummy per triple.

Orient every unmarked pair between a triple vertex and a core vertex from the core when its core endpoint is in $`B_-`$, and toward the core when its core endpoint is in $`B_+`$. Orient each remaining unmarked pair between different triples in either single direction. Marked pairs have neither arc. This does not create any additional digons. Every triple vertex receives from all $`2m+1`$ vertices of $`B_-`$, and sends to at least $`2m+1`$ vertices of $`B_+`$ (at most one of these pairs is marked). It also has two out-neighbors and two in-neighbors inside its own triple. Each core vertex has both degrees at least its $`2m+1`$ internal degree. Every vertex in $`B_-`$ has in-degree exactly $`2m+1`$, and every vertex in $`B_+`$ has out-degree exactly $`2m+1`$, since no arcs in the respective additional direction occur. Both minimum degrees are therefore exactly $`2m+1=2k-1`$. The core is strong, and each triple vertex sends to and receives from the core, proving strong connectivity of $`D`$. The construction has $`7m+3`$ vertices and polynomial encoding size.

## Correctness

If the formula is satisfiable, retain the selected truth value in each variable triple and one true literal in each clause triple. Delete the digon on each complementary pair. No dummy survives. No literal vertex survives with its falsifying choice. All core vertices survive, but no remaining missing pair meets the core, because each such pair would have to meet a dummy. The surviving digraph has no missing pairs and no digons, so is a tournament.

Conversely, all sentinels survive any digon deletion, since none is incident to a digon. A tournament remainder cannot retain a dummy, which would remain nonadjacent to its sentinel. Read the truth assignment from the variable survivors. Each clause survivor is a literal, and its missing edge to the falsifying choice cannot remain, so that literal is true. Thus every clause is satisfied. This proves NP-hardness on the stated class.

Each constructed digraph has $`k`$ disjoint directed cycles regardless of satisfiability: take one digon in every triple and a directed cycle entirely in the core. Consequently the reduction cannot prove hardness or impossibility of ordinary cycle packing. It rules out an unrestricted efficient detector of this particular certificate unless P=NP, already one degree above the polynomial matching case.

## Audit and attribution

Tovey's SAT transformation and its occurrence accounting are explicitly credited. The Gallai–Edmonds and Hall machinery is credited in the separately linked positive result. A targeted search for the specific digon-deletion tournament criterion with a missing-pair degree-two bound did not verify an earlier identical theorem; priority remains uncertain. The proof uses only the graph of arc presence, not numerical testing. Both directions of the reduction, the fact that sentinels cannot be matched, and the equality in the two minimum-degree floors were directly checked.

Supplementary checks compared the original SAT instance with independent survivor search on 193 deterministic inputs, including the unsatisfiable all-eight-clauses example on three variables. On the corresponding digraphs, 37,777 vertices were checked in both degree directions and 166 instances had a missing-pair path of length two. The checks do not substitute for the proof.

Research provenance: [exact research receipt](https://github.com/1337isnot1337/solved-conjectures/blob/36929ee54badb21c6eae32d74844fee42f221c8f/research/bermond-thomassen-tournament-remainder-hardness.md), blob `47227022ebc8f13e261cfcddeac664743521c64e`.
