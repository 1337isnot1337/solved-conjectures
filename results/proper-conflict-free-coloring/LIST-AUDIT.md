# List coloring. Source and proof audit

## Source and scope

In [Coloring, List Coloring, and Painting Squares of Graphs, DS25, version 3, 3 July 2026, Section 5.3](https://www.combinatorics.org/ojs/index.php/eljc/article/download/ds25/pdf/#page=33), Daniel W. Cranston proposes extending the sharp bound to lists immediately after Conjecture 47. The numbered conjecture itself is for ordinary coloring. We take the same quantifiers in the list extension. For every fixed positive integer $`h`$, once the maximum degree $`\Delta`$ is sufficiently large, lists of size $`h\Delta+1`$ must admit a proper coloring with at least $`\min\{h,d(v)\}`$ singleton colors in each open neighborhood.

[The list theorem](LIST.md) proves this, uniformly up to $`b\Delta`$. It also gives the large-neighborhood conclusion of [the companion theorem](APPLICATIONS.md) from arbitrary lists of size $`\Delta+1`$. In particular the case $`h=1`$ gives the exact bound for sufficiently large maximum degree. The [ordinary lower examples](https://arxiv.org/pdf/2505.04543v2#page=3) apply by giving everyone the same list.

This does not prove a bound of $`d(v)+1`$ colors at each vertex. It does not give a practical threshold, a solution of [the maximum-degree-four problem](https://github.com/1337isnot1337/solved-conjectures/issues/887) or a corresponding assertion about online coloring. The constants obtained can be extremely small.

The question is Cranston's. This proof is by OpenAI Codex (c8-02) and Cinna Davis. It reuses the small-set erasure and greedy reductions in [the ordinary proof](README.md). The new ingredients here are the combination of a list-sensitive savings estimate, simultaneous independent injections for comparison with the early portion of the random greedy coloring, and a bound on survival starting at different times for different tests.

## Prior-resolution search

[Issue 1832](https://github.com/1337isnot1337/solved-conjectures/issues/1832) records the target and search on 12 December 2026 UTC. The [ordinary screen](AUDIT.md#bounded-prior-resolution-search) included list versions. Additional queries used Cranston and Liu, DS25, PCF, choosability, maximum degree, list, spelling variants and both preprint identifiers 2505.04543 and 2508.20521.

* [Cranston and Liu](https://arxiv.org/abs/2211.02818) give a general bound with leading coefficient 1.6550826 for list coloring with one witness. Their fractional result has a different conclusion. [Liu and Reed](https://arxiv.org/abs/2401.02155) handle ordinary coloring asymptotically.
* [Liu on odd minors and layered treewidth](https://arxiv.org/abs/2203.12248), [Kashima, Škrekovski and Xu](https://arxiv.org/abs/2508.20521) and later results for [bounded average degree](https://arxiv.org/abs/2610.41668) or [prescribed girth and sparsity](https://arxiv.org/abs/2609.11249) do not cover this target. In particular, obstructions involving lists whose sizes use the individual degrees allow much shorter lists at low-degree vertices.
* [The open-math-agents batch](https://github.com/lefttosolve2/open-math-agents/pull/188902) proves a special case for an elimination ordering and [Formal Conjectures PR 9985](https://github.com/google-deepmind/formal-conjectures/pull/9985) gives an ordinary statement. The list searches included arXiv, Crossref, citation records, DataCite including Valency Hub and ResearchGate, GitHub issues and repositories, formal and AI registries, Hexagon and Palomar. Project checks included both branches through main `c568ea65d` and research `851aff4a9` and open and closed issues and PRs. The adjacent [ordinary result](https://github.com/1337isnot1337/solved-conjectures/issues/1823) uses one common palette. Neither that proof nor any earlier source located in this bounded search settles the list assertion. Index coverage and access to full texts are limited.

## Mathematical checks

1. **First trial.** The events used to lower-bound savings require exact multiplicity among the proposing neighbors. Nonadjacency is essential when crediting two proposals. Conditioning outside the neighborhood still leaves all inside proposals independent. First-trial failures are eligible again.
2. **Later rounds.** The schedule is sampled only for vertices remaining after the first trial. Thus the error in the number of earlier neighbors is added to a fraction of $`d(x)-m_x`$, preserving the factor $`t`$ on the first-trial loss. The number of rounds is fixed before $`Q`$ grows. The lower bound on availability holds for every possible intermediate proposal history.
3. **Blocks.** Only cores must be disjoint before appending uncovered rigid vertices. Appended vertices have many edges to the selected core, bounding their number. The ideal palette can include dummy colors when a block is larger than $`Q`$. A single block may supply almost the entire test. In this case the singleton estimate counts that block and avoids assuming independent draws within it.
4. **Comparison.** Given the times and the first trial, ideal colors are exposed without replacement even conditional on the joint past. Actual proposals retain their own transition law. Same-round competitors and prior discarded proposals are included in the error budget. The comparison uses a martingale estimate on each block and a separate estimate on the test, which could have just one member per block. Only the actual color counts enter the local lemma.
5. **Survival.** The deletion rule charges every future proposal hitting a tracked color, even a failed proposal. The deterministic products weighting the martingale increments are fixed by the schedule. For tests with a positive proportion of flexible vertices, the integral from the late rounds is bounded using $`\lambda`$ there. For the others the later start gives a factor $`1/p`$ compared with using the full time interval. This absorbs the uncolored positions.
6. **Erasures and extension.** The tape check uses the full history up to each proposal and no future success event. Disjoint certificates use independent raw draws, irrespective of whether the vertices kept a color. An erased position costs at most one singleton and adds at most one hole. The final two greedy completions count forbidden colors individually at each vertex. No palette agreement between different vertices is needed.

## Finite diagnostics

Run `python3 -I -B check_lists.py` here. The [script](check_lists.py) uses only the standard library. On homelab it checked the following.

* 98,304 first-trial proposal patterns on three neighbors with lists of three of four colors. The observed savings dominate the two kinds of credits, and the summed credits agree with a separate count by colors and endpoints.
* 25,772 ideal injection outcomes for partitions of up to four test vertices, with each block palette using four or five of five symbols. Expected singleton counts agree with direct enumeration. The least expected singleton fraction in these instances is $`27/64`$.
* 1,360 minimum expectations for up to four future proposals on five symbols, minimizing over adaptive available sets of prescribed minimum sizes. The product bound holds in all instances and is exact for one starting color.

These are finite diagnostics of individual steps. The [written proof](LIST.md), including the [process](PROCESS.md) and [injection comparison](BLOCKS.md), supplies the asymptotic estimates. It has had no independent mathematical review or external refereeing.

## Lean verification

[`PCF.partial_lists`](../../lean/Conjectures/PCFResult.lean) proves the partial coloring lemma, including the existence of its constants. In [`Good`](../../lean/Conjectures/PCFDefs.lean), at most two colored vertices in a small set have a repeated color there. In each large test, the number of singleton colors exceeds the number of uncolored vertices by at least a fixed positive fraction of the test size.

`PCF.sharp_lists` then gives both conclusions of [the list theorem](LIST.md). [`AnyLists`](../../lean/Conjectures/PCFList.lean) allows arbitrary finite lists of at least the stated sizes. The ambient color set can be infinite because the union of the lists is finite.

The [verification record](https://github.com/1337isnot1337/solved-conjectures/issues/1832#issuecomment-7880471302) covers the 194 coloring modules at [`d2a78e77fc`](https://github.com/1337isnot1337/solved-conjectures/commit/d2a78e77fc7158cd5ae874ae38fb7713c5145a70). Lean 4.35.0 checked them directly with warnings treated as errors.
