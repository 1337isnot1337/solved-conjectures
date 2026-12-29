# Erdős’s Sidon subset problem

**Partial result.** Suppose every four points of a finite set of $N$ real numbers determine at least five distinct positive distances. Then some subset of at least $95N/174$ points has all unordered pair sums distinct, including the sums of points with themselves.

**Sharp bound.** The [22 December Palomar record](https://data.palomar-registry.org/entries/PALOMAR-2026-12-22-000012-v1.json) gives $`5/9`$ and an example attaining it. [Xiru An’s formalization](https://github.com/dawncx0825/JSP-000621-Lean/blob/055473060a851ca4e2678ac83b52ac126492bbfb/JSP621/Solution.lean#L20-L29) adapts [Peilin Liu’s lower-bound argument](https://github.com/TheJustinSunPrize/awards/pull/5819) and uses the [construction by Christopher Gilson and Open Problems Lab](https://erdosproblemaday.com/day/757-reader-five-ninths-refereed) for the upper bound. The earlier fraction here falls short by $`5/522`$.

[Liu’s first manuscript](https://github.com/peilinliu66-dev/number-theory-notes/blob/db012ce289bc6803402d1827601ba7cb976285fb/JSP-000621.pdf) is dated 14 December. [An’s account](https://github.com/TheJustinSunPrize/awards/pull/5822) identifies a missing marked-centre case in that version and describes how the Lean proof handles it. Liu also posted [version 3](https://github.com/peilinliu66-dev/number-theory-notes/blob/408ba48498f5bb07c29dd7352c6378887fac37f5/JSP-000621.pdf) on 15 December. The registered challenge and solution hashes match [An’s source tree](https://github.com/dawncx0825/JSP-000621-Lean/tree/f4981ca3ad523b0a8f2f2b0bc46b4b1da95ed0c7). We did not replay the build.

[Adam Henriksson’s 8 December draft](https://zenodo.org/records/24988464/files/Erdos-757-sidon-subsets.pdf#page=1) gives $`\lceil(7N+3)/13\rceil`$. Its additive term matters for finite sets. The leading coefficients satisfy $`7/13\lt95/174\lt5/9`$.

**Earlier finite examples.** [Karam Gill, Theorem 1.1](https://zenodo.org/records/24521014/files/Erdos_757_Sidon_Extremizers%20%282%29.pdf#page=1) constructs integer $`(4,5)`$-sets of size $`12+9k`$ with largest Sidon subset of size $`7+5k`$ for every integer $`k\ge0`$. At $`k=2`$ the resulting upper bound, together with the Henning–Yeo lower bound used by Ma and Tang, gives $`f(30)=17`$. The [November deposit](https://zenodo.org/records/24521014) predates our lower bound. These ratios approach $`5/9`$ from above.

**Related transversal bound.** [Jamar Johnson’s Theorem 1](https://zenodo.org/records/25128825/files/reflection-gain.pdf#page=1) treats finite sets of integers with at most two representations of each positive difference. For a prescribed sum $s$, it gives a Sidon subset taking one element from each two-element reflection pair and at least $`\sqrt{k}/14`$ of the $k$ elements $x$ whose reflection $`s-x`$ is absent. This fixes the sum and controls the unpaired contribution. The proportion above concerns the whole set.

Make each three-term arithmetic progression an edge. Deleting a smallest set that meets all edges leaves a largest Sidon subset. Our [first proof](PROOF.md) establishes [Turcotte’s I11 conjecture](https://github.com/hturcotte1/Erdos-757/blob/19e4584ad10efc9dcff1c781035a97eaeb098fc4/results/FINAL_REPORT.md) by proving $11\tau\le3n+2m$ for sparse linear triple systems avoiding the specified five-edge configuration. Here $\tau$ counts the points in a smallest transversal, $n$ counts points and $m$ counts edges. The resulting $6/11$ improves [Rahim Iqbal’s reported 7/13](https://github.com/teorth/optimizationproblems/pull/706) by $1/143$.

The [degree-three estimate](FORTY-TWO.md) yields $23N/42$ if no point is in more than three progressions. The [transfer to unrestricted degree](TRANSFER.md) uses the eight-point exclusion of Open Problems Lab and gives $(131N+79c)/240$, where $c$ counts components containing edges. The [simultaneous covering argument](CENTRES.md) raises this to $(95N+57c)/174$ by reserving points on discarded edges before choosing several centres to omit at once.

**General transversal theorem.** The [second proof](GENERAL.md) establishes [Amin Ouahchi’s proposed inequality, Section 8](https://github.com/aminouahchiao-lab/erdos-757-8-15-Proposed-Improved-Bound/blob/c820c6797cb36e4bc1f39d9a0bd1597b78195f92/paper.tex), $11\tau\le3n+2m+c$, for all finite linear triple systems avoiding the same configuration. This includes regular systems for which the sparsity assumption fails. The component term is sharp. In any connected equality case, there is a minimum transversal through any two prescribed points.

- [Main Sidon bound](CENTRES.md), [first transfer](TRANSFER.md) and [degree-three estimate](FORTY-TWO.md)
- [Sparse transversal theorem and Sidon application](PROOF.md)
- [General theorem](GENERAL.md) and [additional checks](check_general.py)
- [Sources and prior results](SOURCES.md)
- [Verification record](REVIEW.md) and [finite checks](check_thirty_three.py)
- [Research discussion and parallel approaches](https://github.com/1337isnot1337/solved-conjectures/issues/1345)

The proofs use finite case checks. They have had author checks only, with no independent review and no Lean formalization.

<details>
<summary>Citation</summary>

If you use this bound, please credit its authors and cite [Cinna Davis](https://itsdavis.com/) and the [Sidon bound](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-757-sidon-subsets/CENTRES.md), [general](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-757-sidon-subsets/GENERAL.md) or [sparse proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-757-sidon-subsets/PROOF.md). Cite the [original sources](SOURCES.md) for their respective results. When author context helps, link Cinna Davis’s [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337) profiles.

</details>
