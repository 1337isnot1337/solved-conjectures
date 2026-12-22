# Yan and Peng’s sparse hypergraph conjecture

**Resolution.** For each fixed $`r\ge3`$, every sufficiently large $`t`$-vertex $`r`$-uniform hypergraph with at most $`c_r t^{r/(r-1)}`$ edges is Lagrangian-perfect, for some $`c_r>0`$. This proves [Yan and Peng’s Conjecture 1.12](https://arxiv.org/pdf/2209.13250v1#page=5), which asks for the conclusion when the number $`m`$ of edges is sufficiently large and $`t\ge(r-1)m+1`$. The exponent in the stronger bound is optimal.

[Proof](PROOF.md) · [Embedding lemma](PACKING.md) · [Exact Turán numbers](EXTENSIONS.md) · [Sources and self-audit](AUDIT.md) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1633)

## What the theorem says

Assign probabilities to the vertices of any finite host hypergraph. Draw $`r`$ vertices independently. Repetition counts as failure. If the host contains no copy of the pattern $`F`$ above, the chance of drawing an edge is at most

```math
d_{t-1}=\prod_{i=0}^{r-1}\left(1-\frac{i}{t-1}\right).
```

Uniform probabilities on a clique with $`t-1`$ vertices attain the bound. The best host without such a clique has the same maximum as that clique with one edge deleted.

The main proof counts how much probability is lost to repeated draws. The closer the weights are to uniform on about $`t`$ vertices, the fewer missing edges the host can afford. More diffuse weights allow us to select extra vertices for embedding $`F`$. The embedding argument uses those extra choices to accommodate patterns of arbitrarily large maximum degree.

## Extensions and scope

Cover each previously uncovered pair of $`F`$ by one new edge, using separate new vertices for each pair. For this extension we also prove that the unique extremal graph for all sufficiently large orders is the complete balanced $`(t-1)`$-partite $`r`$-graph. In fact high minimum degree already forces the partition. No hypothesis on isolated vertices or leaves is needed.

The examples establishing the sharp power of $`t`$ have a dense clique inside the pattern. The proof leaves the leading constant undetermined. The separate conjecture for all sufficiently large **linear** hypergraphs, in which two distinct edges intersect in at most one vertex, allows quadratically many edges and is outside the proved range.

## Verification

The [Lean proof](../../lean/Conjectures/YanPengSparsePerfection.lean) gives the sparse bound and Yan and Peng’s Conjecture 1.12. Lean also proves optimality of the exponent, the second value and its asymptotic gap, and the [exact Turán theorem](../../lean/Conjectures/YanPengStableResult.lean) including uniqueness up to isomorphism. See the [formalization scope](FORMALIZATION.md) and [Lean 4.35.0 check record](https://github.com/1337isnot1337/solved-conjectures/issues/1633#issuecomment-7880825453).

The [self-audit](AUDIT.md) records the mathematical checks. The [optional Python checks](sparse_check.py) test identities and finite examples using exact arithmetic. Run from the repository root with Python 3.10 or later.

```sh
python3 results/yan-peng-sparse-perfection/sparse_check.py
```
