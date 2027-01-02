# Lean formalization of the bounds for Ramsey numbers of degenerate graphs

The module proves the main theorem of the [written result](README.md), the [two further estimates](LAYERS.md) and the [core lemma](CORE.md). All theorems are in the namespace `SudakovDegenerateRamsey`. No published theorem is assumed.

[Lean source](../../lean/Conjectures/SudakovDegenerateRamsey.lean)

## Definitions

- `ramsey H` is the least $`N`$ such that every graph $`G`$ on $`N`$ vertices contains a copy of $`H`$ in $`G`$ or in its complement. This is $`r(H,H)`$. The theorem `ramsey_spec` shows that the least value is attained.
- `EvenPathPackings.DegenerateLE H d` says that every nonempty subgraph of $`H`$ has a vertex of degree at most $`d`$. `EvenPathPackings.degeneracy H` is the least such $`d`$.
- $`H`$ is any simple graph on a finite vertex type with $`n`$ vertices. Logarithms are binary, and $`h=\lceil\log(d+1)\rceil`$ is `Nat.clog 2 (d + 1)`.

## Main theorem

`exists_subquadratic_bound` gives one absolute constant $`C\gt0`$ such that for every $`d\ge1`$ and every $`d`$-degenerate graph $`H`$ on $`n\ge1`$ vertices

```math
r(H,H)\le n\,2^{C d^{3/2}(\log(2d))^2}.
```

`ramsey_le_subquadratic` has the explicit constant $`C=16\cdot10^{20}`$. `ramsey_le_subquadratic_clog` has the exponent $`4\cdot10^{20}d^{3/2}h^2`$.

**Lean excerpt**

```lean
theorem exists_subquadratic_bound : ∃ C : ℝ, 0 < C ∧ ∀ (W : Type*) [Fintype W] [Nonempty W]
    (H : SimpleGraph W) (d : ℕ), 1 ≤ d → DegenerateLE H d →
    (ramsey H : ℝ) ≤ Fintype.card W *
      (2 : ℝ) ^ (C * ((d : ℝ) ^ (3 / 2 : ℝ) * Real.logb 2 (2 * d) ^ 2))
```

## The order and the maximum degree in the exponent

Let $`d\ge1`$, let $`H`$ be $`d`$-degenerate on $`n\ge1`$ vertices, and let $`\Delta`$ be its maximum degree.

`ramsey_le_order` is the bound (A), with $`L=\log(2n)`$.

```math
r(H,H)\le n\,2^{20200\,(dh^2+h(dL^2)^{1/3})}
```

`ramsey_le_maxDegree` is the bound (B), with $`X=\log(2\Delta+2)`$.

```math
r(H,H)\le n\,2^{201000000\,(dh^4+h^2\sqrt{dX})}
```

The consequences of (A) are also proved.

- `logb_ramsey_order`: let $`n\ge2`$ and $`d=\max(1,d(H))`$ for the degeneracy $`d(H)`$. If $`dh^3\le\log(2n)`$, then $`\log r(H,H)`$ lies between $`\tfrac15(d(H)+\log n)`$ and $`80801(d(H)+\log n)`$.
- `ramsey_eq_rpow`: for a family of $`d`$-degenerate graphs with $`d\ge1`$ and $`dh^3=o(\log n)`$ along a filter, $`r(H,H)=n^{1+o(1)}`$.
- `ramsey_eq_rpow_of_log_cube` has the same conclusion from $`d(\log(2d))^3=o(\log n)`$.
- `ramsey_eq_rpow_of_loglog` has the same conclusion from $`n\to\infty`$ and $`d=o(\log n/(\log\log n)^3)`$.

## Lower bounds

- `card_le_ramsey`: $`r(H,H)\ge n`$.
- `two_pow_degeneracy_lt`: $`2^{d(H)}\lt4\,r(H,H)^2`$ if the degeneracy $`d(H)`$ is positive.
- `degeneracy_add_logb_le`: $`d(H)+\log n\le5\log r(H,H)`$ if $`n\ge2`$.
- `two_pow_lt_ramsey_complete`: $`2^d\lt4\,r(K_{d+1},K_{d+1})^2`$ for $`d\ge1`$. 
- `linear_exponent_necessary`: if $`r(H,H)\le n\,2^x`$ for every $`d`$-degenerate graph $`H`$ on $`n=d+1`$ vertices, then $`x\gt d/2-1-\log(d+1)`$. An exponent linear in $`d`$ is therefore necessary.

## The core lemma

`core_lemma_explicit` is the lemma of the core page for every $`d\ge1`$, with $`\xi=2^{-10^{16}d^2}`$ and $`q=d+1`$ colours. Let $`U`$ be a set of $`m`$ host vertices with $`m\ge\xi^{-198}`$. Let $`H`$ be a $`d`$-degenerate graph with between 1 and $`\xi^{198}m`$ vertices and a proper colouring by $`q`$ colours. In every two-colouring there are a colour and sets $`A_i\subseteq U`$ of size at least $`\xi m`$. Each tuple of length at most $`12d`$ from the other sets has a common neighbour in $`A_i`$, and the sums of the $`128d`$-th powers of the defects are at most $`\xi^{9000000d}m^r`$.

The structure `CoreLaw` contains the finite distribution of embeddings. Each vertex of colour $`i`$ goes to $`A_i`$. The reserves $`R_i\subseteq A_i`$ are pairwise disjoint, avoid the embedding and contain at least the fraction $`1/(4q)`$ of each common neighbourhood in $`A_i`$ of a tuple of length at most $`12d`$ from the other sets. The field `test` is the comparison with uniform tuples, with the factor $`\xi^{-100d}`$.

`core_lemma` has general parameters: $`q\ge2`$, $`b\ge192d`$ and $`0\lt\xi\le2^{-20qb}`$, with powers $`192d`$ of the defects and the bound $`\xi^bm^r`$.

## Differences from the written proof

- `sparse_cut` is the sparse-cut recursion, and `exists_layers` gives the target layers with bounded edge span.
- The proof of the main theorem has two cases. If all degrees are at most $`2^{300R}`$ with $`R=10^{20}d^2`$, the integer form `ramsey_le_of_degree` of (B) applies. Otherwise `embeds_core` uses the core lemma or a clean family. The written proof has a single argument for both cases.
- `exists_layers` supplies the layers in both cases. The bound on the edge span matters only for (B). The numerical parameters differ from the written ones, and all $`d\ge1`$ are treated directly.

## Not covered

Sudakov's conjecture, with an exponent linear in $`d`$, remains open and is not claimed. The comparison with the exponent $`O(d\chi(H))`$ of Chen and Lin is not formalized. The script `verify.py` is not part of the Lean proof.
