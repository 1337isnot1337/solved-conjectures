# Lean formalization of the last binary extension theorem

The module [`RyserBrualdiSteinPartial`](../../lean/Conjectures/RyserBrualdiSteinPartial.lean) formalizes result 2 of the [landing page](README.md), the [last binary extension](README.md#last-binary-extension) theorem, together with its counting and packing consequences and the cyclic example of prime order. It contains no `sorry`, no custom axiom and no `native_decide`. Every main theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.

## Definitions

- `IsLatin M` says that $M : \beta \to \beta \to \beta$ is bijective in every row and every column. A Latin square of order $n$ is the case $\beta$ = `Fin n`; the development works over an arbitrary finite type $\alpha$ with $m = \lvert\alpha\rvert$.
- `coord L k v` is the row ($k=0$), column ($k=1$) or symbol ($k=2$) of the cell $v$.
- `IsTwoPlex L D` says that the finite set $D$ of cells meets every row, every column and every symbol in exactly two cells.
- `plexGraph L D` is the graph on the cells of $D$ in which distinct cells are adjacent when they share a row, a column or a symbol. Connectivity is Mathlib's `SimpleGraph.Connected`.
- `binaryExtension L B` replaces every cell $v=(r,c)$ by a block $B_v$ on `ZMod 2`, with separate fibres over rows, columns and symbols: $E((r,x),(c,y)) = (L(r,c), B_v(x,y))$. Every Latin square of order two is allowed as a block; `latin_two_eq` proves each has the form $z=x+y+t_v$.
- `IsPartialTransversal M T` requires the cells of $T$ to lie in distinct rows, distinct columns and to carry distinct symbols. `IsNearTransversal M T` adds that $T$ has $n-1$ cells, where $n$ is the order.
- `IsBlockNearTransversal L B D w T` says that $T$ is a partial transversal of the extension using exactly one cell in each block over $`D\setminus\{w\}`$ and no cell in any other block.

## Main theorems

Throughout, $D$ is a 2-plex with connected graph, $w \in D$ and every $B_v$ is Latin.

- `card_blockNearTransversals`: there are exactly $2^{m+1}$ selections $T$ with `IsBlockNearTransversal L B D w T`.
- `IsBlockNearTransversal.isNearTransversal`: every such selection is a near-transversal of the extension, which has order $2m$.
- `exists_four_disjoint_blockNearTransversals`: four such selections are pairwise disjoint and together cover every cell of every block over $`D\setminus\{w\}`$.
- `card_blockNearTransversals_all` and `le_card_nearTransversals`: different omitted cells give different selections, so there are exactly $2m\cdot 2^{m+1}$ of them as $w$ ranges over $D$. The extension therefore has at least that many near-transversals. This is the README count with $b=Q=1$.
- `exists_nearTransversal_of_connected_twoPlex`: if a Latin square has a connected 2-plex (connectivity forces $D$, hence the order, to be nonempty), every binary extension is a Latin square with a near-transversal.
- `twoDiagonals_connected_twoPlex` and `binaryExtension_cyclic_prime`: for every prime $p$, including $p=2$, the diagonals $y=x$ and $y=x+1$ of the cyclic square $(x,y)\mapsto x+y$ on `ZMod p` form a connected 2-plex. Every binary extension of that square has four pairwise disjoint near-transversals, which together cover every cell of every block over the diagonals except $(0,0)$, and at least $2p\cdot 2^{p+1}$ near-transversals.

**Lean excerpt**
```lean
theorem card_blockNearTransversals (hD : IsTwoPlex L D) (hconn : (plexGraph L D).Connected)
    (hw : w ∈ D) (hB : ∀ v, IsLatin (B v)) :
    Nat.card {T : Finset ((α × ZMod 2) × (α × ZMod 2)) // IsBlockNearTransversal L B D w T} =
      2 ^ (Fintype.card α + 1)
```

The proof follows the written argument. The selections correspond bijectively to solutions over `ZMod 2` of the edge equations, one for each row, column or symbol line not through $w$, and the block equations $x+y+z=t_v$. A dual vector annihilating the coefficient map is constant along the edges of the connected graph and vanishes at $w$, so the map is surjective. Rank–nullity then gives a solution space of dimension $3(2m-1)-3(m-1)-(2m-1)=m+1$. The four disjoint selections shift the row, column and symbol bits by $a$, $b$ and $a+b$.

The theorems do not assume that the base square $L$ is Latin; only the 2-plex property is used. The Latin hypothesis enters only where the extension itself is claimed to be a Latin square.

## Not covered

- The [affine transfer theorem](TRANSFER.md), which partitions affine blocks over a connected 2-plex into connected 2-plexes for $q \ge 3$, together with its matrix-product and section-avoidance arguments.
- The [Hamiltonian lifts](CYCLES.md) and the binary and ternary Hamiltonian constructions.
- The tower theorem (result 3) with intermediate affine or Hamiltonian steps, the general bound $4bQ$ with $Q>1$, and the consequences for nilpotent and odd-order solvable group tables.
- The packing of $\lfloor p/2\rfloor$ disjoint 2-plexes in the cyclic square.

Compile with `lake env lean -DwarningAsError=true Conjectures/RyserBrualdiSteinPartial.lean` from `lean/`, or `lake build Conjectures.RyserBrualdiSteinPartial`.
