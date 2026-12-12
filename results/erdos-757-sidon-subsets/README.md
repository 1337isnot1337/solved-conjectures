# Erdős’s Sidon subset problem

**Partial result.** Suppose every four points of a finite set of $N$ real numbers determine at least five distinct positive distances. Then some subset of at least $13N/24$ points has all unordered pair sums distinct, including the sums of points with themselves.

The gain over [Rahim Iqbal’s reported 7/13](https://github.com/teorth/optimizationproblems/pull/706) is $1/312$. The [self-similar construction](https://erdosproblemaday.com/day/757-reader-five-ninths-refereed) bounds the constant from above by $5/9$. The sharp value in [Erdős Problem 757](https://www.erdosproblems.com/757) remains open.

Make each three-term arithmetic progression an edge. Deleting a smallest set that meets all edges leaves a largest Sidon subset. The proof gives $24\tau\le6n+5m+c$ for sparse linear triple systems avoiding the specified five-edge configuration. It classifies the near-equality cases with a point on just one edge and checks the resulting finite attachments.

- [Proof of the transversal theorem and its application](PROOF.md)
- [Sources and prior results](SOURCES.md)
- [Verification record](REVIEW.md) and [finite checks](check_twenty_four.py)
- [Research discussion and parallel approaches](https://github.com/1337isnot1337/solved-conjectures/issues/1345)

The written proof includes finite case checks and a self-audit. There is no Lean formalization of the improvement. It has not had independent mathematical review.

<details>
<summary>Citation</summary>

If you use this bound, please credit its authors and cite [Cinna Davis](https://itsdavis.com/) and the [specific proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-757-sidon-subsets/PROOF.md). Cite the [original sources](SOURCES.md) for their respective results. When author context helps, link Cinna Davis’s [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337) profiles.

</details>
