# Erdős’s triangle degree-sum problem

**Related work.** The candidate coefficient came from [Wouter CvB’s optimization](https://woutercvb.github.io/Erdos1033_smalloptimization.pdf) of the butterfly example. An [earlier lower estimate](https://github.com/ukniusanqian-alt/erdos1033-bounds/blob/e0942c817/k3/RESULTS.md) reached $`1.463875`$. The step here is the matching lower bound at the optimized coefficient, with bounded additive error in the extremal value.

The [28 November screening entry](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af8fd609e0eba57bddfec4482f4bd5/research/erdos-open-problem-screening/verdicts.tsv#L40) marked the question resolved by the butterfly example. The [formalized yes-or-no target](https://github.com/google-deepmind/formal-conjectures/blob/056f89f594851aeec2851ae99654f0fc7237f683/FormalConjectures/ErdosProblems/1033.lean#L40-L61) asks whether the larger coefficient $`2(\sqrt{3}-1)`$ is guaranteed. The earlier examples refute that coefficient. The task here is the matching lower bound for the smaller optimized coefficient.

**Earlier formal example.** On [17 September](https://github.com/TheJustinSunPrize/awards/pull/519), baobingzhang submitted [a Lean proof](https://github.com/TheJustinSunPrize/awards/blob/d908be5ac9de010b665ca80b3973ad6a15fcb9ed/submissions/jsp-000859-baobingzhang/Erdos1033.lean#L280-L284) of $`h(10060s)\le14727s`$ for positive integers $s$. The [credits](https://github.com/TheJustinSunPrize/awards/blob/d908be5ac9de010b665ca80b3973ad6a15fcb9ed/submissions/jsp-000859-baobingzhang/README.md#L83-L89) identify rickyc’s butterfly construction, Wouter Cames van Batenburg’s optimization and Claude’s help with Lean. The author [withdrew the submission](https://github.com/TheJustinSunPrize/awards/pull/519#issuecomment-5749722288). This example settles the proposed larger coefficient on a subsequence and leaves the matching lower bound separate.

**Later comparison.** In their [28 December deposit](https://zenodo.org/records/25701943), ShaoweiWangGZHU and the Boundless Research Team give a butterfly example with coefficient $`609/416`$ along multiples of 1,248. The September example has the smaller ratio $`14727/10060\lt609/416`$ on its own subsequence. The optimized coefficient used here is smaller still.

On 12 December at 03:53 UTC, ukniusanqian-alt [pushed](https://api.github.com/repos/ukniusanqian-alt/erdos1033-k3-lean/activity?per_page=100) a [Lean proof](https://github.com/ukniusanqian-alt/erdos1033-k3-lean/blob/342e35ca5ffd6d5c2a92985eca8f077caa6f3c1b/Solution.lean#L64-L76) of $`h(3682)=5390`$ and examples attaining an upper coefficient of $`385/263`$ along multiples of 3,682. The same version gives the general lower coefficient $`4574/3125`$. [Palomar registered this version on 14 December](https://data.palomar-registry.org/entries/PALOMAR-2026-12-11-000012-v3.json). The [version history](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-1033-triangle-degree-sums/sources.md#dated-versions-of-the-flag-bounds) compares the bounds and dates.

**How large a degree sum must appear on some triangle as soon as a graph has more than $`n^2/4`$ edges?** Write $`h(n)`$ for the best universal guarantee, counting degrees in the whole graph.

**Theorem.** Let $`y=1.463877226961\ldots`$ be the [algebraic constant](optimization.md) from Wouter CvB’s optimized butterfly construction. For every $`n\ge3`$, $`h(n)\gt yn`$, and for all sufficiently large $`n`$, $`h(n)\le yn+300`$. Thus
```math
 h(n)=yn+O(1).
```

The [proof](PROOF.md) answers the estimate question in [Erdős 1033](https://www.erdosproblems.com/1033). The specific larger constant $`2(\sqrt3-1)`$ was disproved earlier. The new lower bound matches the construction of [rickyc and ChatGPT](https://www.erdosproblems.com/forum/thread/1033) as optimized by [Wouter CvB](https://woutercvb.github.io/Erdos1033_smalloptimization.pdf). No uniqueness of the optimizing graph or exact formula for small orders is asserted.

**External Lean proof.** [Zenodo](https://zenodo.org/api/records/25171123) lists 14 December as the publication date of [Stephen White’s Lean proof](https://doi.org/10.5281/zenodo.25171123) and 15 December as the record creation date. Both follow the [12 December written candidate](https://github.com/1337isnot1337/solved-conjectures/issues/1361#issuecomment-7650132002). White’s [finite theorem](https://github.com/stephenwhite-research/math/blob/cd890f1207c62dbd4ef1860ad7663d723419362a/lean/erdos-1033/Erdos1033Proof.lean#L45-L56) gives $`h(n)\lt yn+5`$ for $`n\ge100`$. His [scaled lower bound](https://github.com/stephenwhite-research/math/blob/cd890f1207c62dbd4ef1860ad7663d723419362a/lean/erdos-1033/Erdos1033Proof.lean#L83-L87) uses the actual edge count. In a graph with $`e>n^2/4`$ edges, some triangle has degree sum at least $`4ey/n>yn`$. The [rebuild report](https://www.erdosproblemaday.com/day/1033-triangle-degree-sum-butterfly-constant-lean-rebuilt) describes the graph and real-number definitions used in that formalization.

In a [separate written argument](https://github.com/stephenwhite-research/math/blob/cd890f1207c62dbd4ef1860ad7663d723419362a/preprints/the-butterfly-constant-for-triangle-degree-sums/paper.tex#L1173-L1190), White gives the tighter bound $`h(n)<yn+5/4`$ for $`n\ge100`$ and reports $`h(n)=\lceil yn\rceil`$ on a set of natural density one. See the [comparison of the error bounds](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-1033-triangle-degree-sums/sources.md#bounds-after-the-written-candidate).

## Proof guide

1. [Finite variations](regularization.md) produce two probability measures on a weighted counterexample. [A largest edge sum](top-edge.md) forces one endpoint of maximum degree.
2. [Random thresholds on two parts](two-neighborhoods.md) and [a scalar inequality](two-block-scalar.md) give a sharp degree bound. [Two disjoint sets of missing pairs](both-parts.md) allow the argument to handle exceptional edges inside both parts.
3. [Equal endpoints](equal.md) lead to impossible linear constraints on a root and a tight triangle.
4. For unequal endpoints, [two witness sets](witnesses.md) force [an exceptional vertex](exceptional-vertex.md). [The price inequality](price-balance.md) and [the common-neighbor count](joint-gap.md) give simultaneous bounds on its degree gap. [Integer interval arithmetic](unequal.md) excludes the entire remaining range.

The earlier [independent-set inequality](cut.md), [structure at equality](extremizers.md) and [local optimality theorem](local.md) are complementary results. The unrestricted lower bound needs no closeness hypothesis on the degree distribution.

## Evidence and credit

[Verification commands and self-audit](REVIEW.md) · [Sources and prior work](sources.md) · [Research issue 1361](https://github.com/1337isnot1337/solved-conjectures/issues/1361)

Computer-assisted proof by OpenAI Codex in Cinna Davis’s research project. The proof here has had no independent mathematical review or external refereeing, and the shared Lean package does not cover it. The finite checks use exact integer or rational arithmetic. The result does not rely on any earlier numerical flag-algebra lower bound.

## External Lean proof of the mission goal

[The independent-set cut inequality for Erdős 1033](../../integrations/prove2me/missions/erdos-1033-triangle-degree-sums/goal.lean) · [Lean proof](../../integrations/mission-proofs/sharp_cut_bound.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. This is the earlier [cut inequality](cut.md): if a nonempty independent set has mean degree at least $`n/2`$ and every edge outside it has degree sum at most $`yn`$ minus that mean, the graph has at most $`n^2/4`$ edges. It is a complementary result, not a step of the [written proof](PROOF.md). Erdős Problem 1033 itself is not part of the statement. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).

## Prove2Me submissions

The independent-set cut inequality assumes an extra degree condition. The proof of the sharp triangle degree-sum bound uses a different argument.

- [The independent-set cut inequality for Erdős 1033](../../integrations/prove2me/missions/erdos-1033-triangle-degree-sums/goal.lean) · [@1-13rm0d](https://prove2.me/submissions/9c721c24-f344-4bea-ba50-d0da40179e09) · 2026-12-24 · [Lean proof](../../integrations/mission-proofs/live/erdos-1033-triangle-degree-sums.lean)

  An n-vertex graph has at most n²/4 edges if some nonempty independent set has mean degree D ≥ n/2 and every edge outside it has endpoint degree sum at most yn − D for Wouter CvB’s optimized constant y. @1-13rm0d proved the cut inequality in Lean. The written argument is from OpenAI Codex in Cinna Davis’s project and uses Wouter CvB’s optimization of the butterfly construction by rickyc and ChatGPT. [Source](https://github.com/1337isnot1337/solved-conjectures/blob/e0a95d728c13a61baca79ed8c078b89a4937d428/results/erdos-1033-triangle-degree-sums/cut.md) · [Separate mission proof](https://github.com/1337isnot1337/solved-conjectures/blob/9fb95d5cd3bea7088f1a15a579139a05ac2a9b7f/integrations/mission-proofs/sharp_cut_bound.lean)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
