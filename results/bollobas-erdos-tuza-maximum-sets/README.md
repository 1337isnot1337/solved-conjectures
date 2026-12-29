# Density Folkman numbers and hitting maximum independent sets

## Hàn–Rödl–Szabó Conjecture 1

**Counterexample.** For each fixed integer $r\ge2$ there is a $K_{k+1}$-free graph on $k(\log(2k))^{O(1)}$ vertices in which every fraction $1/r$ of the vertices contains a $k$-clique. This contradicts the proposed $k^{2-o(1)}$ lower bound. In particular both the density and the ordinary vertex Folkman numbers have exponent one in $k$.

* [Precise statement, proof and scope](density-folkman.md) · [Source review and checks](lines-review.md) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1751)
* [A graph with few colors](coloring.md) uses the [routing lemma](routing.md) below to preserve an exact optimum under deletions.
* [Overlapping copies on a generalized quadrangle](lines.md) give an $n$-vertex graph with $\alpha(G)=k$ and $n-h(G)\le C n^{2/3}k^{1/3}(\log(2k))^A$ for all $2\le k\le n$. Equivalently this is a uniform upper bound for the Erdős–Rogers function $f_{k,k+1}(n)$. Here $h(G)$ is the least number of vertices meeting every maximum independent set.
* [Coloring checks](check_coloring.py) · [Incidence and lifting checks](check_lines.py)

This disproof (`density-folkman.md`, `lines.md`, `coloring.md`, `routing.md`) is proved unconditionally in Lean 4 ([Lean entry point](../../lean/Conjectures/DensityFolkman.lean), [formalization scope](FORMALIZATION.md)) using only the standard axioms, alongside the author checks above.

## What happens at a fixed independence ratio?

**Partial result on the Bollobás–Erdős–Tuza conjecture.** For every fixed $0<c<1/2$ and every sufficiently large $n$, there are graphs of order $n$ with

```math
 \alpha(G)\ge cn,\qquad h(G)\gg \frac{n}{(\log n)^{75}} .
```

Here $h(G)$ is the least number of vertices whose removal lowers the independence number. This rules out every upper bound of the form $O_c(n^{1-\varepsilon})$ with fixed $\varepsilon>0$, even at a single such density. The conjecture that $h(G)=o(n)$ for each fixed positive density [remains open](https://github.com/1337isnot1337/solved-conjectures/issues/1631).

A group of replacement vertices can earn one extra vertex by ruling out a particular part of the original optimum. To prevent two groups from taking credit for the same loss, the graph routes their claims to outputs that must be strictly ordered. Each route that stops early costs a vertex where it stops. The graph has to preserve its optimum even if someone deliberately deletes vertices of this checking network.

1. [The theorem and its proof](logarithms.md) apply the amplification lemma twice, starting from a family of Alon.
2. [Amplification](amplification.md) assembles the graph and proves the upper bound and deletion resistance.
3. [The network](routing.md) enforces distinctness and accounts for incomplete routes.
4. [Assignment](assignment.md) finds and certifies replacements after every allowed deletion.
5. [Sources, mathematical review and reproduction](network-review.md) include the [network checks](check_network.py) and [assignment checks](check_assignment.py).

## Regular graphs

The [degree threshold](regular.md) gives a sharp transition for upper bounds with a fixed power saving. For regular graphs the transition occurs at independence ratio $1/4$. Below it the logarithmic-loss construction works even at degree at least $n/2$. At the boundary we get $O((n\log(2n))^{2/3})$, improving to $O_\rho(\sqrt n\log(2n))$ at degree at least $\rho n$ for fixed $\rho>0$. At that degree density and any fixed ratio above $1/4$, a weighted count of tuples gives a constant bound.

See the [comparison with Alon and with the questions in the withdrawn Bai–Chang–Yan manuscript](regular-review.md) and [degree and tuple checks](check_regular.py).

## Earlier constructions

The [three-layer construction](proof.md) and [packing lemma](packing.md) give the exponent $27/50$. [Balanced evaluations](iteration.md) give all powers below $3/5$, and [a shared partition](buckets.md) gives all powers below $2/3$, with density depending on the exponent. The [source audit](audit.md) and [shared partition review](progress.md) include the earlier finite checks.

This concerns **maximum-cardinality** independent sets. For inclusion-maximal sets see [Erdős #611](https://www.erdosproblems.com/611). Preservation under [random sampling](https://github.com/1337isnot1337/solved-conjectures/issues/1452) is a separate question.

**Later work.** [21ybv, Theorem 4](https://zenodo.org/records/25219745/files/three-colour-maximum-independent-sets.pdf#page=5) gives a near-linear lower bound for hitting maximum independent sets in three-colourable graphs under a connectivity condition. [Section 4.4](https://zenodo.org/records/25219745/files/three-colour-maximum-independent-sets.pdf#page=7) adapts [this project’s routing network](https://github.com/1337isnot1337/solved-conjectures/blob/3472283f9c4e798e799de6b7ba50ed04da109dad/results/bollobas-erdos-tuza-maximum-sets/routing.md). In a [second paper, Theorem 1](https://zenodo.org/records/25220432/files/seven-colour-maximum-independent-sets.pdf#page=1), 21ybv fixes a colour bound, a lower bound on the independence ratio and a minimum degree condition. Below the degree threshold the examples require $`\Omega(n/(\log n)^{4+\varepsilon})`$ vertices to hit all maximum independent sets. The [acknowledgments](https://zenodo.org/records/25220432/files/seven-colour-maximum-independent-sets.pdf#page=7) credit this project’s routing and amplification ideas. The threshold at independence ratio $1/4$ above is for regular graphs. The many-colour examples need not be regular.

The earlier [maximal-clique paper](https://doi.org/10.5281/zenodo.24820859) by the same author is an input to the [separate proof for Erdős 611](../erdos-611-clique-transversals/LINEAR-REVIEW.md).

**Lean status:** Complete and unconditional for Hàn–Rödl–Szabó Conjecture 1, the uniform hitting and Erdős–Rogers bounds, the coloring lemma and the routing lemma ([Lean entry point](../../lean/Conjectures/DensityFolkman.lean), [formalization scope](FORMALIZATION.md)). The separate open-question partial supplements above (`logarithms.md`, `regular.md`, `proof.md`) remain written with self-review and finite checks only.
