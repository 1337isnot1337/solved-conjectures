# Erdős–Faudree–Ordman’s clique-partition ratio problem

**Partial theorem.** A graph whose edges require at least nine covering
cliques cannot asymptotically beat the four-clique construction. For
$`n`$-vertex graphs in that range, the upper limit of the largest ratio

```math
 \frac{\mathrm{cp}(G)}{n^2\,\mathrm{cc}(G)}
```

is at most $`19/1080\lt1/56`$. Here $`\mathrm{cp}`$ requires a partition
of the edges and $`\mathrm{cc}`$ allows overlaps. For each fixed $`q`$,
a cover by $`q`$ cliques gives
$`\mathrm{cp}(G)\le(1/8+q/270+o(1))n^2`$.

The [original question](https://mathweb.ucsd.edu/~erdosproblems/erdos/newproblems/CpOverCc.html)
asks for the best constant over all graphs. The proof gives examples
strictly exceeding $`1/56`$ at infinitely many orders. Whether a larger
constant works infinitely often remains [open](https://github.com/1337isnot1337/solved-conjectures/issues/990).

The main step is a weighted four-cycle inequality. Rescaling the
positive support to prescribed row and column sums makes the two
ways of choosing opposite corners equally likely. This bounds paths
through each covering clique even when some cross edges are missing.

- [Written proof](PROOF.md)
- [Sources, attribution and review](REVIEW.md)
- [Exact arithmetic checks](verify.py)

The argument has no Lean formalization, independent review or external
refereeing. The finite checks illustrate the argument and are optional
for the proof.

<details>
<summary>Citation and sources</summary>

If you use this bound, please credit the authors named in the
[research record](REVIEW.md) and cite [Cinna Davis](https://itsdavis.com/),
the [specific proof](https://itsdavis.com/solved-conjectures/results/erdos-faudree-ordman-clique-ratio/proof/)
and the [original paper](https://doi.org/10.1016/0012-365X(88)90197-5).
When author context is useful, you can link to Cinna Davis on
[GitHub](https://github.com/1337isnot1337) and [X (Twitter)](https://x.com/1337isnot1337).

</details>
