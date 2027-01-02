# Gyárfás’s nearly bipartite graph conjecture

**Theorem.** Suppose every set of $2t$ vertices of a finite graph contains an independent set of size $t$, for every nonnegative integer $t$. Deleting at most five vertices makes the graph bipartite.

This gives the sharp bound asked for in [András Gyárfás’s *Fruit Salad*, Conjecture 1](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v4i1r8/pdf#page=2). A [modification of his five-by-five grid](PROOF.md#sharpness) requires all five deletions. It subdivides every ordinary grid edge once. The [source note](PROOF.md#why-the-subdivision-convention-matters) explains why subdividing just the horizontal edges fails.

**Verification.** Written proof with an essential finite computation. The [source audit and reproduction record](AUDIT.md) gives the checks performed by the authors. No independent review. **Lean status:** partial. The [Lean formalization](FORMALIZATION.md) proves the sharpness example, the bound for subdivided Möbius grids and the finite calculations. It does not prove the five-vertex bound for all graphs. [Research discussion](https://github.com/1337isnot1337/solved-conjectures/issues/808) · [Research version](https://github.com/1337isnot1337/solved-conjectures/tree/9df603501e25c9f79cf5063070d4de9be6f3c723/research/gyarfas-nearly-bipartite).

## Reading the proof

Start with the [full argument](PROOF.md). Two features of a hypothetical counterexample are incompatible. Its odd cycles force a large projective embedding, but none of its subdivisions of the complete graph on four vertices can have all six paths odd.

1. The [projective reduction](core.md) keeps actual path parities. The [face-width argument](finite.md) gives a minor with 66 edges.
2. [Cutting along the eleven-edge circuits](eleven.md) excludes every possible signing of this minor. The issue in returning to the original graph is that a branch vertex may move inside a contracted tree, changing a path parity.
3. [Splitting the boundary vertices](splits.md) tracks those changes. Only one local pattern survives the path tests. The [exchange argument](PROOF.md#exchanging-a-split-with-a-crossing) reverses the order of two edges of different parity and rules it out.

## Reproduce the finite checks

From the repository root, with ordinary Python assertions enabled, run

```sh
python3 results/gyarfas-nearly-bipartite/check_eleven.py
python3 results/gyarfas-nearly-bipartite/check_splits.py
```

The [first verifier](check_eleven.py) checks the 2,048 unsplit words and the [second](check_splits.py) checks the interval inequalities, split configurations and path lists. Both use only the standard library.

The earlier [Möbius grid theorem](grids.md) has its own [path certificate](grid-paths.json) and [verifier](check_grid.py). Run `python3 results/gyarfas-nearly-bipartite/check_grid.py` to check this special case.

If you use this result, please credit Gyárfás for the problem and example and the authors of the proof you use. Cite [Cinna Davis’s site](https://itsdavis.com/) and [the proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/gyarfas-nearly-bipartite/PROOF.md) or the specific source you used. When author context helps, link to Cinna Davis on [GitHub](https://github.com/1337isnot1337) or [X](https://x.com/1337isnot1337).

For the partial Lean proof, please credit [Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) with Claude Opus 5.6 ([#4028](https://github.com/1337isnot1337/solved-conjectures/pull/4028)).
