# Verification and self-audit

The original author audit and finite checks below concern the [large-order proof](PROOF.md). The [all-orders argument](ALL-ORDERS.md) has its own [audit](ALL-ORDERS-AUDIT.md). The [owner's temporary exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264) allowed publication without an independent review at the time. No external refereeing is claimed.

## Lean proof

[`ABSS.packing`](../../lean/Conjectures/ABSSResult.lean) uses a common finite vertex set. It supplies a permutation taking every edge of the triangle-free graph to a nonedge of the second graph. The positive degree bounds $`D,d`$ may be in either order. One absolute constant works for every graph order. [`ABSS.balanced`](../../lean/Conjectures/ABSSOuterEstimate.lean) deduces the bound $`c\sqrt{n\log n}`$ on both maximum degrees for all sufficiently large $`n`$.

For all sufficiently large $`d`$ and $`n\ge 2d^5`$, `ABSS.explicit_packing` allows forbidden degree at most $`10^{-13}n\log(d)/d`$. Here $`d`$ bounds the degree of the triangle-free graph. The host version, `ABSS.embedding`, assumes minimum degree at least $`(1-10^{-13}\log(d)/d)n`$.

Both proofs in Lean use `ABSS.nibble`. This argument tracks a weighted conflict count with either graph on the row side. It uses linearized weight updates and random cuts to bound the number of rejected proposals. A random permutation distributes the remaining labels among small blocks for the final matching step. This gives a different completion from the [directed rotations](ROTATIONS.md) in the written all-orders proof.

The [first verification report](https://github.com/1337isnot1337/solved-conjectures/issues/1812#issuecomment-7882739361) records strict Lean elaboration of 222 modules with warnings as errors. The [subsequent check](https://github.com/1337isnot1337/solved-conjectures/issues/1791#issuecomment-7882897652) covers the version shared with the bounded-codegree proof. Lean reported only `propext`, `Classical.choice` and `Quot.sound` for `ABSS.nibble` and the four conclusions above. The optimal packing constant remains unknown.

## Reproduce the finite checks

From this directory run the following with ordinary Python 3.12 or newer. The script uses only the standard library.

```sh
python3 check.py
```

On 11 December 2026 the run gave

```text
C4 x 2: 6561 outcomes, 32 common-row identities, 0/32 adjacent-cell factorizations fail
C3 x 2: 729 outcomes, 24 common-row identities, 10/24 adjacent-cell factorizations fail
Power margins and finite product checks passed.
```

The example has two disjoint copies of the indicated cycle. Corresponding vertices form groups of size two, with conditional proposal masses $1/4,3/4$ in one row and $3/4,1/4$ in the other. Each vertex proposes with probability $1/3$. Across groups a pair of labels is forbidden if the sum of their integer indices is divisible by three. The script enumerates all proposals with integer probability numerators. It compares the joint probabilities before cutoff and removal with the product of the two survival probabilities across each edge, and checks the common-row formula separately. The triangles test what happens when the disjointness needed in Section 4 is removed.

The exact rational comparisons also check the selected exponent margins, including row and column errors, concentration norms and the subdivision estimates. These comparisons do not supply constants hidden in the asymptotic notation or test the theorem at finite degree.

## Points checked in the argument

1. **Arbitrary order.** A union bound over all vertices would not be uniform in the order of the graph. The initial permutation lemma uses the probability of a test failure conditional on a single slot. In subsequent arguments there are polynomially many neighbors per group and no bound on the number of groups. Each round is a separate application of the local lemma with the input state fixed.
2. **Different independence requirements.** The square coloring separates the closed neighborhoods of rows of one group. The product estimate uses the open neighborhoods of *adjacent* rows in different groups. These sets are disjoint by triangle-freeness, even though each contains the other endpoint. The accepted proposals are not independent. The product calculation includes the error for a removal witnessed by a proposal that itself blocks a cell.
3. **Capping and column normalization.** The potential beyond the cap is nonpositive. Setting such a cell to zero respects the lower bound, even when its previous weight was near the cap. A column sum involves a different weighted exposure from a row sum. This is why the three-object statistic $J$ is tracked. For products in one row, the intersection correction includes equal columns. Its sum uses the two directions of the initial forbidden-degree bound. The excess normalized by the original group size is divided by the square of the surviving fraction when both means are changed to current sizes.
4. **Rejections and residual degrees.** Provisional retention simplifies concentration, but rejected proposals return both rows and labels. Controlling only the total number of returns would allow too large an increase on the small set of forbidden partners of one label. The tuple estimate in [the concentration argument](CONCENTRATION.md) controls these subsets individually. Counting returns at the neighbors of a fixed row separately allows the residual guest degree to shrink. We need both estimates when applying [the completion lemma](COMPLETION.md).
5. **Subdivision.** The codegree conditions are first transferred to the smaller row blocks and then averaged over their label blocks. The forbidden-pair counts in a single parent group are sampled without replacement. Splitting the multiplicities into layers allows a tail estimate for each layer without assuming independence between layers. Independence of the final perfect matchings is used only between blocks.
6. **Quantifiers.** All inequalities are for sufficiently large degree. In particular the slack in the power of the degree absorbs fixed constants and powers of its logarithm, even in the small blocks. The proof gives no useful numerical starting degree. It proves existence of a bijection and makes no running-time claim.

[Main proof](PROOF.md) · [Source and prior work](SOURCES.md) · [Research record](https://github.com/1337isnot1337/solved-conjectures/issues/1455)
