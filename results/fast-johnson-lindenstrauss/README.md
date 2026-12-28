# Fast Johnson–Lindenstrauss embeddings without parameter restrictions

**Written proof, 12 December 2026.** [Issue #1726](https://github.com/1337isnot1337/solved-conjectures/issues/1726) · [Source and proof audit](audit.md) · [Small submatrices](power.md) · [Embedding proof](embedding.md)

**Lean status:** full. A finite distribution chosen before the data preserves every pair of distances and squared distances with probability at least 5/6. Lean checks the dimension and arithmetic cost, the submatrix bound and restricted isometry at every sparsity. [Lean theorems](../../lean/Conjectures/FastJLEmbeddings.lean) · [Scope, credit and checks](../../docs/verification/shared-lean-20261218.md#fastjlmain)

**Theorem.** Let $`n\ge2`$, $`d\ge1`$ be integers and $`0\lt\varepsilon\lt1`$. There is a data-oblivious random linear map $`\Phi:\mathbb R^d\to\mathbb R^k`$ with

```math
 k\le C\min(d,\varepsilon^{-2}\log n)
 \qquad\text{and application time}\qquad
 O(d\log(2k)).
```

For every fixed set of $`n`$ points in $`\mathbb R^d`$, with probability at least $`5/6`$ the same map satisfies

```math
 (1-\varepsilon)\|x-y\|_2^2
 \le \|\Phi x-\Phi y\|_2^2
 \le (1+\varepsilon)\|x-y\|_2^2
```

for all pairs in the set. All constants are universal. The time is the arithmetic cost per vector. In particular the Euclidean distances themselves are preserved within relative error $`\varepsilon`$.

This answers the unrestricted fast application question discussed by [Fandina, Høgsgaard and Larsen, ICML 2023, p. 9690](https://proceedings.mlr.press/v202/fandina23a/fandina23a.pdf#page=2). The construction uses Walsh transforms on blocks of increasing size with permutations and signs between layers. It also gives the usual restricted isometry dimension for all sparsities, addressing the parameter range raised by [Jain, Pillai, Sah, Sawhney and Smith, Section 5](https://arxiv.org/pdf/2003.10069#page=20). It uses a different algorithm from their two specific walks. The proof has no independent mathematical review or refereeing.

**Dimension and speed.** [Vishesh Jain, Theorem 1.1](https://arxiv.org/pdf/2608.13782v2#page=2) gives the sharp dimension bound for a given set of points, with a linear embedding. The dimension can be smaller than the bound above when $`\varepsilon`$ is small. The additional requirement here is a distribution fixed before seeing the points with application cost $`O(d\log(2k))`$.

## Proof in two steps

These steps describe the written construction. The [Lean proof](../../docs/verification/shared-lean-20261218.md#fastjlmain) chooses a single rotation that satisfies every support bound before drawing the block signs. It uses a different sequence of scales. Both costs count the arithmetic to apply the resulting map to one vector and exclude setup.

1. [Small submatrices](power.md). Build an orthogonal circuit of order $`N`$ in $`O(N\log(2N))`$ operations. With high probability every $`s`$ by $`s`$ submatrix has norm at most $`C(s/N)^{1/128}`$. A sparse set of wires between consecutive layers admits a partition that bounds the number of wires at one end or the other. The proof uses this partition to reduce the support size from $`s`$ to $`s^2/N`$ at each scale, treating the two ends of the circuit together.
2. [Embedding proof](embedding.md). Independent signs and nine compositions improve the exponent above $`1/4`$. This gives a subgaussian estimate for each scalar pairing after three additional sign matrices. A single successful circuit is shared across the input blocks. Fresh signs on each block make the norm error a sum with conditionally subgaussian increments up to a stopping time.

The choices of supports and the stopping time are analysis tools. To apply the sampled map one only runs fixed linear operations. The constants in this existence result are large. No practical crossover dimension, optimal bit count or space bound is asserted.

## Restricted isometry consequence

For $`1\le s\le d`$ and $`0\lt\delta\lt1`$ the same construction gives a matrix with $`k=O(\min(d,\delta^{-2}s\log(ed/s)))`$ rows and application time $`O(d\log(2k))`$ that with probability at least $`5/6`$ preserves squared norms within relative error $`\delta`$ on **all** $`s`$-sparse vectors.

Indeed, take the origin and a Euclidean $`1/4`$-net of the unit sphere on every $`s`$-element support. As in [the net estimate](power.md#light-vectors), at most $`1+(9ed/s)^s`$ points suffice. Apply the theorem with $`\varepsilon=\delta/2`$. On each support the symmetric compression of $`\Phi^T\Phi-I`$ now has quadratic form bounded in modulus by $`\delta/2`$ on the net. Approximating a unit eigenvector for its largest absolute eigenvalue loses at most half its norm, so the norm is at most $`\delta`$. This is a consequence of the same construction and is counted with it.

## Credit and checks

The [audit and reproduction notes](audit.md#reproducible-finite-checks) explain what the [exact checks](check.py) cover. If you use this result, please credit the authors of the original questions and cite [Cinna Davis](https://itsdavis.com/), [this repository](https://github.com/1337isnot1337/solved-conjectures) and the specific [circuit](power.md) or [embedding proof](embedding.md) you use. This argument was developed in the project with OpenAI Codex.
