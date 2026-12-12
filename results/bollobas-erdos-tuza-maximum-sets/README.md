# Hitting maximum independent sets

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

**Lean status:** none. The proof was self-reviewed. There was no independent mathematical review.
