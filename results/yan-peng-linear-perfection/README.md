# Exact Lagrangian density for large linear triple systems

**Lean status:** none.

Every sufficiently large linear triple system on $`t`$ vertices has normalized Lagrangian density

```math
\frac{(t-2)(t-3)}{(t-1)^2}.
```

In a linear system two different triples meet in at most one vertex. In a Steiner triple system every pair is in exactly one triple. For every sufficiently large **Steiner triple system**, the same formula gives its ordinary Turán density. The quantifier includes every prescribed system of that order.

This proves the triple case of [Yan and Peng, Conjecture 1.5(1)](https://arxiv.org/pdf/1810.13077v1#page=4). The conjecture covers all fixed uniformities at least three. The proof reduces each higher uniformity to an embedding statement with a fixed fraction of spare vertices. That input remains open in the unrestricted higher-uniformity case.

## Reading the proof

Start with the [theorem and reduction](EXACT.md). At an optimum the square roots of pair completion probabilities are distances between points. This gives [a partition into cells](CELLS.md) when there are too few separated points to use the spare-vertex theorem. [Weighted counting](ROUNDING.md) and [selection of stars](SELECTION.md) produce the required number of vertices. The [spanning lemma](NEAR.md) embeds the pattern even when there is no spare vertex left.

The proof uses two earlier results from this project, the [quadratic range theorem](QUADRATIC.md) and the [embedding theorem with spare vertices](ROBUST.md). The latter originally gave a [first-order estimate](ASYMPTOTIC.md). The earlier results and their checks are included here. The separate [sparse perfection theorem](https://github.com/1337isnot1337/solved-conjectures/blob/51c0780f7fec0b31152f4ca7630132cce845cf6e/research/yan-peng-sparse-perfection/PROOF.md) addresses [Conjecture 1.12](https://arxiv.org/pdf/2209.13250v1#page=5), allowing arbitrary intersections under a smaller edge bound.

## Verification

[Source, attribution and self-audit](EXACT-AUDIT.md) · [Earlier audit](AUDIT.md) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1648)

This is a written proof with finite checks. It has had no independent mathematical review, external refereeing or Lean verification. This entry is a partial result on the general conjecture and adds no solved-conjecture row.

```bash
python3 results/yan-peng-linear-perfection/exact_check.py
python3 results/yan-peng-linear-perfection/quadratic_check.py
python3 results/yan-peng-linear-perfection/robust_check.py
```
