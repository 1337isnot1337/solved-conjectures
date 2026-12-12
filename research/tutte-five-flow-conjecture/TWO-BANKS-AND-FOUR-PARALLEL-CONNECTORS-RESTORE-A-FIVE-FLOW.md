# Two banks and four parallel connectors restore a five-flow

**A smallest bridgeless cubic counterexample cannot consist of two banks joined by four parallel paired connectors.** Together with the previous reductions, this excludes every nontrivial connected paired-connector network of maximum degree four covered by the scalar reassembly theorem. The remaining structural question is whether a smallest counterexample must admit such a decomposition. [Scalar reassembly](REASSEMBLING-FIVE-FLOWS-THROUGH-A-NETWORK-OF-PAIRED-CONNECTORS.md). [Doubled cycles](A-TRANSVERSE-CURRENT-RESTORES-FIVE-FLOWS-AROUND-A-DOUBLED-CYCLE.md). [Five-bank complete network](A-TRIANGLE-OF-TRANSVERSE-CURRENTS-RESTORES-THE-FIVE-BANK-COMPLETE-NETWORK.md).

Each connector has two adjacent cubic vertices. Both banks supply one contact at each vertex. The ordinary closure of a bank joins its two contacts at each connector by a marked wire. Use nonzero outward currents in $`\mathbb F_5`$. In a word with pairs $`(x_i,y_i)`$ the flux at connector $`i`$ is $`x_i+y_i`$. An ordinary word has all four fluxes zero. Its four first currents specify it up to common scaling when normalized to start with one.

At a smallest counterexample both ordinary caps are flowable. Opening any two marked wires in a cap leaves it connected. At those four ends, either crossed pairing can be attached to two new cubic vertices joined by an edge, giving a smaller bridgeless graph and hence a five-flow. The small-shore proofs use cyclic edge connectivity at least six and girth at least eleven. They apply to a bank with four marked wires independently of the number of other banks. [Smaller closures](A-TRANSVERSE-CURRENT-RESTORES-FIVE-FLOWS-AROUND-A-DOUBLED-CYCLE.md#why-the-smaller-closures-work-at-a-minimum).

## Ordinary support in a failure

After ordering the two banks, every ordinary flow on $`A`$ has one magnitude on all four marks and every ordinary flow on $`B`$ has two marks of each magnitude. Swap the contacts at individual connectors to put one ordinary word of $`A`$ at $`1111`$. Every ordinary word of $`B`$ must use all four signed residues, since a missing residue would give a compatible scalar. Reorder the labels to put a chosen ordinary word of $`B`$ at $`1234`$. [Four-parallel signed-ratio restriction](REASSEMBLING-FIVE-FLOWS-THROUGH-A-NETWORK-OF-PAIRED-CONNECTORS.md#what-every-ordinary-bank-flow-would-have-to-satisfy).

The only possible ordinary words of $`A`$ are $`1111,1441`$. The signs on each common-magnitude pair of $`1234`$ must agree in the first bank to keep all four relative scalars forbidden. If $`1441`$ occurs, the only possible ordinary words of $`B`$ are $`1234,1324`$, by the same scalar test.

Write the six ordinary weights of $`B`$ in lexicographic order on the words starting with one. They have the form $`a,b,a,b,c,c`$. For any two chosen indices close the other wires. The four-port response is a linear combination of the constant and the three pair partitions. On through words the signed ratios $`2,3`$ therefore have equal weights. For six weights $`a,b,c',d,e,f`$ in lexicographic order, the pairs $`(1,2)`$ and $`(3,4)`$ give $`a+b=c'+d`$ and $`-a+b+c'-d=0`$. Hence $`a=c'`$ and $`b=d`$. Pair $`(1,3)`$ then gives $`e=f`$. Denote the three common weights by $`\lambda_j`$, one for each partition of the marks into two magnitude pairs.

## Activating two connectors

Choose two marks $`i,j`$ and normalize their fluxes to $`+1,-1`$, with the other two fluxes zero. Normalize each bank this way, then negate the second word for installation. The two words join exactly when their first currents differ at **all four** coordinates. At the active coordinates the choices form a grid indexed by $`p\in\{2,3,4\}`$ and $`r\in\{1,2,3\}`$. The two other first currents have four possible values each. Each bank uses a subset of these 144 words.

If the two wires have a fixed signed ratio $`\pm1`$ in all ordinary flows, all nine grid cells have an extension. With the other two wires closed, the four-port count has the form $`C(1-P)+tQ'`$, where $`P`$ is the through pairing and $`Q'`$ the signed-ratio pairing. Here $`t>0`$ by the ordinary cap, and $`C>0`$ by the smaller crossed two-vertex closure requiring $`Q'=0`$. [Four-port activation](A-TRANSVERSE-CURRENT-RESTORES-FIVE-FLOWS-AROUND-A-DOUBLED-CYCLE.md#activating-one-link).

For the all-distinct bank $`B`$, let $`\lambda`$ be the weight of the magnitude partition pairing $`i,j`$, and put $`d`$ equal to the sum of the other two weights. In the through sector fixed currents with different magnitudes have count $`d`$, equal currents have count zero and opposite currents have count $`2\lambda`$. The two other pairings on the normalized grid are $`R=\mathbf1_{r=p-1}`$ and $`Q=\mathbf1_{r=-p}`$, equal and opposite respectively in through words. Thus the four-port expansion on the grid is

```math
                         C-dR+(2\lambda-d)Q.
```

An $`R`$-only cell and the unique $`R=Q=1`$ cell give $`C\ge d`$ and $`C\ge2d-2\lambda`$. If the three partition weights are unequal, choose a pair in a least-weight partition. Then $`d>2\lambda`$ and $`C>d`$. All eight cells away from the intersection have positive counts. Some ordinary word has different magnitudes on $`i,j`$, since at least one other partition weight is positive. By scaling that word and ordering the active pair it can be put at $`1234`$ with $`i,j`$ first and second.

## Two finite product tests

The following tests apply to any pointwise nonnegative responses in the eight-port partition span. Their grid hypotheses concern the supports of the two individual banks.

- In the first test the allowed ordinary words are $`1111,1441`$ on $`A`$ and $`1234,1324`$ on $`B`$, with $`1111`$ and $`1234`$ positive. Activate coordinates one and four. If both banks occupy all nine grid cells, some two words are compatible.
- In the second test the sole ordinary word on $`A`$ is $`1111`$. The ordinary words of $`B`$ are all-distinct, with $`1234`$ positive. Activate coordinates one and two. If $`A`$ occupies all nine cells and $`B`$ occupies the eight away from the intersection of $`Q,R`$, some two words are compatible.

Use a Boolean variable for each of the 144 words on each bank. Prohibit simultaneous selection of each compatible pair, and require at least one selection in each prescribed occupied cell. The remaining clauses come from single-bank identities. For each identity the certificate gives an integer $`D>0`$ and signed weights such that for every one of the 715 partition indicators $`T`$,

```math
             D T(w_0)=\sum_{u\text{ in the flux sector}}c_uT(u)
                         +\sum_{z\text{ ordinarily forbidden}}k_z T(z).
```

Here $`w_0`$ is a positive ordinary word on the indicated bank. Therefore some variable with $`c_u>0`$ is true. Relabeling this implication by any symmetry preserving the bank's hypotheses gives another valid clause. The exact verifier checks the identities on the individual partition columns and replays both Boolean contradictions by integer unit propagation. Independent bank supports enter through the prohibitions on simultaneously selecting compatible words. The linear identities on a single joint table alone admit the entire failed zero set. [Joint-table witness](THE-JOINT-PARTITION-TABLE-ADMITS-THE-FOUR-CONNECTOR-ZERO-SET.md).

The two retained proofs use 145 and 726 native identities and 10,582 and 74,826 Boolean lemmas, respectively. The standard-library verifier reconstructs the clauses from the port words and checks both empty-clause derivations. [Complete verifier](verify_four_parallel_product_repair.py). [Integer identities](four_parallel_product_identities.json.xz). [Boolean proof checker](four_connector_rup.py). [Nine-cell proof](four_connector_two_support.rup.xz). [Eight-cell proof](four_connector_three_support.rup.xz).

## The remaining transposition

If $`A`$ has two ordinary words, activate coordinates one and four. Both signed ratios are fixed, so the first product test restores the graph. Suppose $`A`$ instead has the sole word $`1111`$. Its response occupies all nine cells for any pair. Unequal partition weights on $`B`$ supply the eight cells of the second test by choosing a least-weight partition. It remains to consider three equal weights. They are positive, and $`d=2\lambda`$. Now the transverse count on **each** pair is $`C-dR`$. If $`C>d`$ on even one pair, it gives all nine cells, and there is an ordinary $`B`$ word with different magnitudes on that pair. The second test applies again. Thus in a failure every pair has $`C=d`$ and all its $`R`$ cells have zero count.

Transpose the second ends of any two marked wires in the cap of $`B`$, leaving the other two wires closed. A word of this new cap that was through before the transposition has equal first currents on the chosen pair, impossible at $`B`$. In all other words the two fluxes are nonzero and opposite, and the transposed wiring requires exactly $`R=1`$. These words also have zero count. Every such transposed cap would therefore lack a five-flow.

At least one transposition gives a smaller bridgeless graph. The four marked edges form a simple graph on their owners. A marked loop yields a physical triangle via its connector, and parallel marks yield a physical six-cycle via their two distinct connectors. Four pairwise incident edges of a simple graph must share a site, since a triangle has only three edges. Degree three therefore gives two marked wires with disjoint owners. Transpose these two, which introduces no loop.

For any set $`U`$ of old vertices in the bank, its physical boundary size equals its boundary size in the new cap plus twice the number of complete new marks inside $`U`$. Each new marked edge accounts for one physical contact at each endpoint. If the cap were disconnected, choose a component with at most two complete marks. If it had a bridge, choose a side with at most two complete marks, or at most one other complete mark when the bridge itself is marked. The physical boundary then has size at most five. Its complement has at least the eight connector vertices. Cyclic edge connectivity and cubic degrees force $`U`$ to induce a forest on at most three sites. It is connected, because two forest components have boundary at least six. With two complete new marks, either one is untouched or both transposed marks are present. The former yields a short cycle using the tree and the three-edge return through the old connector, and the latter needs four distinct owners. With one complete mark the width is at most three and $`U`$ must be a singleton, impossible without a marked loop. With no complete mark the width is at most one, contrary to three-edge connectivity. The new cubic cap is connected, bridgeless and smaller. Its five-flow contradicts the zero count.

The same small-shore count gives the ordinary caps needed for the general network statement when a bank has at most four marks. With two complete marks on the lighter side of a disconnection or bridge there must be at least four marks altogether, giving eight connector vertices outside. With at most one complete mark the cut has width at most three and the complement contains at least two connector vertices. In either case the complement is too large to be a cubic forest shore of that width. Every complete original mark in the small tree gives the short return just used. Thus every ordinary cap is connected, bridgeless and smaller, as required in the scalar reduction.
