# Lean formalization of the chromatic Turán theorems

The edge theorem, the spectral theorem, the theorem on paths of missing pairs, the structure theorem and the finite reductions are proved in Lean, with two exceptions. The written theorems say that all choices allowed by the enlargement order give isomorphic graphs; Lean fixes one choice and proves that it is the unique maximizer. The [structure theorem](STRUCTURE.md) also asserts an algorithm that computes the threshold and the lists of descriptions. Lean proves that the threshold and the finite lists exist, but not that they are computable. No published theorem is assumed.

The namespace is `ChromaticTuranSecondLayer`. The [main Lean source](../../lean/Conjectures/ChromaticTuranSecondLayer.lean) imports the submodules named below.

## Definitions

All graphs are finite simple graphs in the sense of Mathlib's `SimpleGraph`. The theorems for large order quantify over vertex sets in `Type`, which covers every finite graph up to isomorphism.

- `Admissible r s G` says that `G` has no clique of order $`r+1`$ and that its chromatic number is at least $`s`$.
- `rho G` is the largest real eigenvalue of the adjacency matrix, and `edges G` is the number of edges.
- `SpecMax r s G` and `EdgeMax r s G` say that `G` is admissible and maximizes `rho` or `edges` among all admissible graphs on the same vertex set.
- `blow H w` replaces each vertex `c` of `H` by an independent set of size `w c`.
- `Extremal r k n` is the extremal graph. It is the join of $`r-k`$ path blocks whose numbers of exceptional vertices, given by `len r k`, sum to $`k`$ and are as equal as possible. Every part starts with $`\lfloor(n-k)/r\rfloor`$ vertices. The function `stage` gives the written order in which parts receive one more vertex. Ties are broken by the number of the block.
- `edgeValue r k n` is the following integer, where $`t_r(m)`$ is Mathlib's `SimpleGraph.turanNumber m r`.

```math
t_r(n+k)-kn+k-\binom{k}{2}-\max\{0,4k-2r,16k-10r\}
```

## Edge and spectral theorems

- `edge_theorem` covers $`k\ge1`$ and $`4k\le3r`$. For all sufficiently large $`n`$, every admissible graph with $`s=r+k`$ has at most `edgeValue r k n` edges, and `Extremal r k n` attains this number.
- `spectral_theorem` covers $`k\ge2`$ and $`4k\le3r`$. For all sufficiently large $`n`$ a graph on $`n`$ vertices is a spectral maximizer if and only if it is isomorphic to `Extremal r k n`. Every spectral maximizer is also an edge maximizer with `edgeValue r k n` edges.
- `simultaneous_maxima` states the result for graphs on `Fin n` without naming the extremal graph. One admissible graph has the stated number of edges and an eigenvalue $`\rho`$. Every admissible graph has at most as many edges, all its eigenvalues are at most $`\rho`$ in absolute value, and it has an eigenvalue of absolute value $`\rho`$ only when it is isomorphic to the first graph.

The thresholds depend only on $`r`$ and $`k`$. The range $`2r\ge3k`$ of the first edge and spectral notes is contained in $`4k\le3r`$.

**Lean excerpt**

```lean
theorem spectral_theorem (r k : ℕ) (hk : 2 ≤ k) (h : 4 * k ≤ 3 * r) :
    ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V], n₀ ≤ Fintype.card V → ∀ G : SimpleGraph V,
      (SpecMax r (r + k) G ↔ Nonempty (G ≃g Extremal r k (Fintype.card V))) ∧
      (SpecMax r (r + k) G → EdgeMax r (r + k) G ∧ (edges G : ℤ) = edgeValue r k (Fintype.card V))
```

The submodule [Written](../../lean/Conjectures/ChromaticTuranSecondLayer/Written.lean) compares the Lean blocks with the written ones.

- `pentagon_block` identifies the cells of the one-edge block with the cycle on five vertices.
- `three_part_block` identifies the cells of the two-edge block with the written three-part block, given by its seven removed edges and the neighbors of its two additional vertices. The cells of the four-part block are defined directly by the table in [the path note](PATHS.md).
- `blockCount_small` and `blockCount_large` compute the number of blocks of every kind in the ranges $`3k\le2r`$ and $`2r\le3k`$.
- `edgeValue_small`, `edgeValue_two`, `edgeValue_three_two` and `edgeValue_four_three` give the edge formula of the first note and the README examples for $`k=2`$ and for $`(r,k)=(4,3)`$.

## Sharp leading costs

For a graph with a distinguished $`r`$-clique, `costL` and `costW` are the costs $`L`$ and $`W`$ of the structure theorem. Their minima over all finite admissible graphs with a distinguished clique are `minL r s` and `minW r s`.

- `cost_lower` proves $`L\ge k`$ and $`W\ge k(2r-3)`$ for $`s=r+k`$.
- `minL_eq_iff` and `minW_eq_iff` prove for $`r\ge2`$ that each bound is attained by the minimum exactly when $`k\le r-1`$.
- `forest_realized` proves that every forest on $`r`$ vertices with $`k`$ edges is the graph of missing pairs of an admissible graph attaining both bounds.
- `costL_add_degrees` says that the cost $`L`$ plus the degree sum of the distinguished clique is $`r-1`$ times the number of vertices. This is the relation between $`L_*`$ and the quantity of Tyomkyn and Uzzell.

## Structure theorem

Here $`r\ge2`$ and $`s`$ are arbitrary fixed integers, and $`n`$ is the number of vertices.

- `spec_structure` proves that above a threshold every spectral maximizer has $`r`$ pairwise adjacent repeated classes, boundedly many other vertices, part sizes within a bounded distance of $`n/r`$, and minimum cost $`W_*`$. Spectral maximizers exist, and the maximum satisfies the following estimate with a constant depending on $`r`$ and $`s`$.

```math
\max\rho=\frac{r-1}{r}\,n-\frac{W_*}{r(r-1)}+O_{r,s}(1/n)
```

- `edge_structure` proves the corresponding structure, with minimum cost $`L_*`$, for every edge maximizer that is saturated and whose repeated classes are pairwise joined. Such an edge maximizer exists. The edge maximum satisfies the following estimate.

```math
\max e=\frac{r-1}{2r}\,n^2-\frac{n}{r}L_*+O_{r,s}(1)
```

- `spectral_list` gives a threshold and, for each residue of $`n`$ modulo $`r`$, a finite nonempty list of descriptions. A description `Desc r` is a fixed graph with an ordered $`r`$-clique and integers $`b_1,\ldots,b_r`$. Clique vertex $`i`$ is replaced by an independent set of size $`\lfloor n/r\rfloor+b_i`$. Above the threshold these sizes are positive, and the spectral maximizers are exactly the graphs given by the list.
- `edge_list` gives one description for each residue that yields an edge maximizer at every order above the threshold.

The proof of `spectral_list` replaces quantifier elimination. By the implicit function theorem, the largest eigenvalue divided by $`a=\lfloor n/r\rfloor`$ is an analytic function of $`1/a`$ near zero. Two such functions are equal or have a strict order for all large $`a`$.

## Finite reductions

- `exists_framed` gives a finite admissible graph with a distinguished clique, using iterated Mycielski graphs.
- `cost_test` covers a base without a clique of order $`r+1`$ and with a distinguished $`r`$-clique. The base extends to a finite admissible graph whose further vertices all see exactly $`r-1`$ clique vertices if and only if the auxiliary graph `testGraph` needs at least $`s`$ colors. The written random construction is replaced by a product with a triangle-free graph of large chromatic number.
- `isCostL_iff` and `isCostW_iff` turn this into a finite test. A number $`L`$ is a cost exactly when a base with at most $`r+L`$ vertices has cost $`L`$ and passes the test, and likewise for $`W`$.
- `list_bound` and `single_bound` are the list bound and the bound for vertices without twins, with the written functions $`H_r(d)`$ and $`B(r,b,D)`$.
- `few_singles` is the explicit density estimate for vertices without twins.

## Not covered

- The structure theorem's algorithm is not formalized. In particular Lean has no computable function that returns the threshold and the lists from $`r`$ and $`s`$. The thresholds and bounds are existential statements. The computability of the minimum costs, of witnesses attaining them and of the constant term is likewise not stated. Lean proves the finite test for each cost value and the existence of a first witness.
- The assertion in the written theorems that all choices within one step of the enlargement order give isomorphic graphs is not proved. Lean fixes one choice and proves that it is the unique maximizer.
- The intermediate spectral expansion to order $`1/n`$ and the displayed resolvent differences are not separate theorems. Lean compares expansions of the resolvent with explicit error bounds instead.
