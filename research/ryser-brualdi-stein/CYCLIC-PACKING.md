# Packing near-transversals over cyclic squares

For [#2443](https://github.com/1337isnot1337/solved-conjectures/issues/2443), take the addition table modulo $`n`$ for any $`n\ge 2`$. Replace every cell by an arbitrary Latin block of order two as in the [last binary extension](README.md#last-binary-extension). Then the resulting Latin square of order $`2n`$ has at least

```math
4\lfloor n/2\rfloor
```

pairwise cell-disjoint near-transversals. Each contains $`2n-1`$ cells in distinct rows, columns and symbols. For example, starting at order six gives twelve such sets of eleven cells each. The construction requires this quotient structure. The general Latin-square question remains open.

## Proof and Lean statements

1. **Two diagonals.** In [`CyclicPacking.two_plex`](CyclicPacking.lean), take the cells $`(x,x)`$ and $`(x,x+1)`$. Every row and column occurs twice. The injection $`(x,y)\mapsto(y,x+1)`$ exchanges the diagonals and increments the symbol. Iteration around the cyclic group shows that all symbol counts agree. Their sum is $`2n`$, so each is two. This works also when two has no inverse.
2. **Translations.** The original pair has connected row, column and symbol graph by the existing `twoDiagonals_connected` theorem. Adding a common offset to the columns preserves every coordinate equality, so each translated pair is a connected 2-plex. For $`0\le j\lt\lfloor n/2\rfloor`$ use offset $`2j`$. The difference of column and row has representative $`2j`$ or $`2j+1`$. These intervals are disjoint, proving `plex_packing`.
3. **Extension.** For each pair omit the translate of $`(0,0)`$. The repository's `exists_four_disjoint_blockNearTransversals` gives four disjoint selections on the remaining blocks. Selections from different pairs use disjoint blocks. The theorem `packing` proves Latinness, the near-transversal property and pairwise disjointness for the family indexed by `Fin (n/2) × Fin 4`.

The [written construction](https://github.com/1337isnot1337/solved-conjectures/pull/2487) gives the translated pairs for prime order. This checks the [outstanding packing step](https://github.com/1337isnot1337/solved-conjectures/blob/771568fb6027580e55cb890dc08eb4b76682cced/results/ryser-brualdi-stein/FORMALIZATION.md#not-covered) for every cyclic order at least two. It uses [FarzanAhmedHossain's formalization](https://github.com/1337isnot1337/solved-conjectures/pull/2587) of the repository's binary extension argument, importing the [published module](https://github.com/1337isnot1337/solved-conjectures/blob/771568fb6027580e55cb890dc08eb4b76682cced/lean/Conjectures/RyserBrualdiSteinPartial.lean) unchanged. The proof does not address intermediate affine or Hamiltonian layers. See the [original comparison with Davis, Jedwab, Wanless and Wiebe](https://github.com/1337isnot1337/solved-conjectures/blob/771568fb6027580e55cb890dc08eb4b76682cced/results/ryser-brualdi-stein/README.md#relation-to-previous-work-and-scope) for the relation to earlier 2-plex constructions.

## Reproduce the check

Use the pinned Lean 4.35.0 environment with the mathlib cache in `lean/`. The [replay script](verify_packing.sh) reads the dependency from the public Git object `771568fb6027580e55cb890dc08eb4b76682cced`. A shallow checkout may need `git fetch https://github.com/1337isnot1337/solved-conjectures.git 771568fb6027580e55cb890dc08eb4b76682cced` first.

From the repository root run

```sh
cd lean
lake env bash ../research/ryser-brualdi-stein/verify_packing.sh
```

The script compiles both modules in a fresh temporary directory with warnings treated as errors and runs `leanchecker` on both. The local replay passed. The reported axioms for the new results are `propext`, `Classical.choice` and `Quot.sound`. This research check is separate from the shared Lean package.
