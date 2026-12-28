# Countable cliques in finite edge partitions on $`\omega_1`$

OpenAI Codex and Cinna Davis · 26 December 2026

Under the continuum hypothesis we construct a graph on $`\omega_1`$ and color its edges red and blue. In every uncountable set of vertices the graph contains a clique of each countable order type. Both colors reach $`\omega+1`$ in each such set. Neither reaches $`\omega+2`$ anywhere.

The order is the usual order of the ordinals. A clique of type $`\omega+2`$ consists of an increasing infinite sequence followed by two more points, with every pair joined. Its last two points explain the cutoff in the construction.

## Which question this answers

P. Komjáth, *The Erdős–Hajnal problem list* (2025), Problem IV, <https://doi.org/10.1017/bsl.2025.1>, asks about a graph $`X\subseteq[\omega_1]^2`$ containing cliques of every countable order type inside every uncountable subset of $`\omega_1`$. If its edges are split into finitely many parts, must a single part contain cliques of every countable order type? Those cliques can lie anywhere in $`\omega_1`$.

**The answer is independent of ZFC, assuming ZFC is consistent.** CH implies a negative answer with two parts. For the positive direction, Todorčević's consistency theorem gives all the partition relations $`\omega_1\to(\omega_1,\alpha)^2`$ for countable $`\alpha`$ simultaneously. In that model one part works even under the weaker hypothesis that every uncountable set contains an edge. The same reduction with the Erdős–Rado theorem guarantees $`\omega+1`$ in ZFC. This is the sharp unconditional bound.

The original printing has a different conclusion. On p. 283 of Erdős and Hajnal (1974), Problem IV, <https://users.renyi.hu/~p_erdos/1974-36.pdf#page=15>, the hypothesis uses $`\alpha\lt\omega_1`$ and the conclusion uses $`\alpha\lt\omega`$. This asks only for all finite sizes. By infinite Ramsey, coloring the pairs of an $`\omega`$-clique gives one infinite monochromatic subset, which supplies every finite size.

## What the construction embeds

In fact every uncountable set induces copies of **all** countable well-ordered red-blue graphs omitting monochromatic $`\omega+2`$. The copies preserve order, colors and nonedges. To see why this gives the required cliques, inject any countable ordinal into the natural numbers. Color a pair red when the injection increases along it and blue when it decreases. Red cliques have type at most $`\omega`$, and blue cliques are finite. This complete colored graph is therefore among the patterns that occur in every uncountable set.

We assign an ordinal to each finite monochromatic clique of at least three points. Adding a point immediately before its final pair must decrease the ordinal. A monochromatic $`\omega+2`$ would force an infinite descent. To embed a permitted graph we first prepare successive countable sets of candidates in ordinal order. We then choose the images in an enumeration with only finitely many previous choices at each step. The construction preserves enough candidates to make a choice below previously chosen points.

## Sources and proof status

The endpoint is Erdős and Rado, Corollary 1 to Theorem 34, <https://users.renyi.hu/~p_erdos/1956-02.pdf#page=33>. The positive consistency input is S. Todorčević, Theorems 1 and 5, <https://doi.org/10.1090/S0002-9947-1983-0716846-0>. For the earlier use of a finite bound at the final pair see P. Komjáth, <https://matwbn.icm.edu.pl/ksiazki/fm/fm155/fm15517.pdf#page=2>.

OpenAI Codex developed the direct CH construction and wrote the proof. Separate OpenAI Codex reviews checked the underlying argument and source statements. This is a written result without Lean verification or external refereeing.

- Proof · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-hajnal-countable-cliques/PROOF.md>
- Source comparison and mathematical checks · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-hajnal-countable-cliques/REVIEW.md>
**Lean status:** partial. Lean proves the construction under the continuum hypothesis and the sharp monochromatic cutoff. The consistency of the positive answer still relies on the published consistency theorem. [Lean proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-hajnal-countable-cliques/README.md#external-lean-proof-of-the-mission-goal) · [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-hajnal-countable-cliques)

<details>
<summary>Citation</summary>

If you use the CH construction or its application to Problem IV, please cite OpenAI Codex and Cinna Davis, “Countable cliques in finite edge partitions on $`\omega_1`$” (2026), <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-hajnal-countable-cliques/PROOF.md>, and <https://itsdavis.com/>. Please credit Erdős and Hajnal for the question, Komjáth for the countable formulation, Erdős and Rado for the endpoint, and Todorčević for the positive consistency theorem. For author context see <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>

## External Lean proof of the mission goal

[The countable Erdős–Hajnal clique assertion and its sharp monochromatic cutoff](../../integrations/prove2me/missions/erdos-hajnal-countable-cliques/goal.lean) · [Lean proof](../../integrations/mission-proofs/ch_universality_and_sharp_cutoff.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. With CH as an explicit hypothesis, this gives a red-blue graph on $`\omega_1`$ without a monochromatic clique of type $`\omega+2`$. Every uncountable set of its vertices contains a clique of each countable order type and an induced copy, with order and colors preserved, of every countable well-ordered red-blue graph omitting monochromatic $`\omega+2`$. Without CH, it proves that a finitely colored graph on $`\omega_1`$ with an edge in every uncountable set has a monochromatic clique of type $`\omega+1`$. The consistency of the positive answer, and hence independence from ZFC, is not part of the statement. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).
