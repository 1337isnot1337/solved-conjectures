# Bollobás–Eldridge–Catlin: an obstruction to a fixed double-cell routing

**Status:** A proved obstruction to upgrading the weighted interface test for an *arbitrary prescribed signed grid*. The graphs themselves pack. This is not a counterexample to BEC or to an interface theorem allowing the grid to be chosen. Direct written self-audit only; no independent review, Lean or priority claim.

For every integer $`N\ge5`$, construct graphs H and F of order $`N^2-1`$, both with maximum degree N−1. The source partition has two parts of order N+1, three parts of order N−1, and N−5 parts of order N. The target partition has one part of order N−1 and N−1 parts of order N.

Make F the disjoint union of the cliques on its parts. In each of the two overfull H parts take a clique of order N and a single vertex isolated inside its part. Make every other H part a clique. Join the two isolated vertices by the only exterior edge of H. The maximum exterior degree is one. In either overfull part the internal complement is a spanning star, so every internal nonedge includes the isolated vertex and the complement matching number is exactly one.

## A legal signed grid that forces a conflict

Start with the all-ones N×N grid. Choose a neutral target column j, which has order N. Double its cells in the two overfull source rows with source orientation. Remove two cells in column j in two different underfull source rows. Remove the cell at the third underfull row and the underfull column. The row and column counts are exactly the specified part sizes. Both oriented double slots have the required nonedge choices.

Every assignment that respects this signed grid maps both isolated source vertices into column j: both must belong to the nonedge pair used in their respective doubled cell. They are adjacent in H, and the entire target part at column j is a clique. Hence no grid-respecting packing exists. The exterior degree is one, so an unweighted reciprocal-part-size exterior cap is at most $`1/(N+1)`$ and tends to zero.

## A different grid packs these very graphs

Choose distinct neutral target columns j and k. Double the cells of the first and second overfull source rows in columns j and k, respectively. Remove one cell in each of those columns, using two different underfull rows, and remove the same third underfull intersection as before. This is again a legal signed grid. Assign any internal nonedge to each double on the source side and fill the remaining positions bijectively in each part. There is no internal–internal clash, because the only repeated cells are source-nonedges. The sole H exterior edge now crosses two different parts of F, which has no exterior edges. Thus this assignment packs H and F.

This separates the role of large internal complement matching capacity in [the enlarged-pool proof](ENLARGED-NONEDGE-POOLS.md) from a necessary condition on the underlying graphs. With forced endpoints, the choice of double-cell carrier can matter even at vanishing exterior load.

**Attribution and prior art.** The conjecture is due to [Bollobás–Eldridge](https://doi.org/10.1016/0095-8956(78)90030-8) and independently Catlin. The example concerns the signed-grid proof architecture, not classical unstructured packing. The contemporaneous [Kim–Liu asymptotic theorem](https://arxiv.org/abs/2612.10346) does not require a prescribed grid. No novelty claim is made.

[Research provenance](https://github.com/1337isnot1337/solved-conjectures/blob/e36a9622e39dadf68a7394a634bb578c2650d5f4/research/bec-fixed-double-grid-obstruction.md). [Audit](AUDIT.md#forced-nonedge-carriers).
