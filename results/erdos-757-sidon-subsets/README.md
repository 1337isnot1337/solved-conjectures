# Erdős’s Sidon subset problem

**Partial result.** Suppose every four points of a finite set of $N$ real numbers determine at least five distinct positive distances. Then some subset of at least $7N/13$ points has all unordered pair sums distinct, including the sums of points with themselves.

The lower bound increases [Ouahchi’s lower bound of 8/15](https://github.com/aminouahchiao-lab/erdos-757-8-15-Proposed-Improved-Bound/blob/c820c6797cb36e4bc1f39d9a0bd1597b78195f92/paper.tex) by $1/195$. The [self-similar construction](https://erdosproblemaday.com/day/757-reader-five-ninths-refereed) bounds the constant from above by $5/9$. The sharp value in [Erdős Problem 757](https://www.erdosproblems.com/757) remains open.

Make each three-term arithmetic progression an edge. Deleting a smallest set that meets all edges leaves a largest Sidon subset. The proof bounds the number of deletions. In particular, it shows that a connected equality case of maximum degree three with a point on just one edge must have either three or ten points. That restriction forces the structure around points on three edges in a hypothetical smallest counterexample.

- [Proof of the transversal theorem and its application](PROOF.md)
- [Sources and prior results](SOURCES.md)
- [Verification record](REVIEW.md) and [finite checker](check_local.py)
- [Research discussion and parallel approaches](https://github.com/1337isnot1337/solved-conjectures/issues/1345)

The written proof has a self-audit and finite checks. There is no Lean formalization of the improvement. It has not had independent mathematical review.

<details>
<summary>Citation</summary>

If you use this bound, please credit its authors and cite [Cinna Davis](https://itsdavis.com/) and the [specific proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-757-sidon-subsets/PROOF.md). Cite the [original sources](SOURCES.md) for their respective results. When author context helps, link Cinna Davis’s [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337) profiles.

</details>
