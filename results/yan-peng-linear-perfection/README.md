# Yan–Peng’s linear hypergraph conjecture

**Lean status:** none.

Fix $`r\ge3`$. For every sufficiently large $`t`$, every linear $`r`$-uniform hypergraph $`F`$ on $`t`$ vertices has normalized Lagrangian density

```math
\pi_\lambda(F)=\frac{(t-1)_r}{(t-1)^r}.
```

Here linear means that each pair occurs in at most one edge. The right side is the probability of getting distinct vertices in $`r`$ independent uniform draws from a set of $`t-1`$ vertices. The threshold for $`t`$ may depend on $`r`$ and is uniform over the choice of $`F`$.

This is [Yan and Peng, Conjecture 1.5(1)](https://arxiv.org/pdf/1810.13077v1#page=4). If every pair occurs exactly once, so that $`F`$ is a Steiner system $`S(2,r,t)`$, the **ordinary Turán density** has the same value. The disjoint-union assertion in part (2) is separate.

## Proof

Start with the [statement, definitions and proof](GENERAL.md). The three main steps are as follows.

1. A [list selection theorem](PAIR.md) handles forbidden choices on intersecting blocks using bounds on single assignments and pairs.
2. An [embedding theorem with spare vertices](SPARE.md) applies the list theorem after placing a small initial set of vertices to handle difficult pairs.
3. The [exact threshold argument](EXACT.md#reduction-in-all-uniformities) converts a strict excess over the clique value into either a host with spare vertices or a [spanning embedding](NEAR.md). The latter includes arbitrarily small positive excesses.

The [earlier triple proof](EXACT.md) uses a [special embedding theorem](ROBUST.md). Both routes use the [quadratic range](QUADRATIC.md).

## Evidence and scope

[Source, prior work, attribution and self-audit](GENERAL-AUDIT.md) · [Triple case audit](EXACT-AUDIT.md) · [Earlier checks](AUDIT.md) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1648)

This written proof has had no independent mathematical review, external refereeing or Lean verification. The following standard-library scripts check finite calculations used in the argument. The asymptotic theorem rests on the written proof.

```bash
python3 results/yan-peng-linear-perfection/full_check.py
python3 results/yan-peng-linear-perfection/exact_check.py
python3 results/yan-peng-linear-perfection/quadratic_check.py
python3 results/yan-peng-linear-perfection/robust_check.py
```
