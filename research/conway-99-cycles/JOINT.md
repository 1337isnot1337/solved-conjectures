# Two outside vertices per dense ten-set

**Necessary conditions for [Conway's 99-graph problem](https://github.com/1337isnot1337/solved-conjectures/issues/1352).** Every ten vertices spanning at least 18 edges have **at most two** outside vertices adjacent to three or more of the ten. If there are two, each has exactly three neighbors there and they are nonadjacent.

An order-eleven integer assignment from the [induced-count work](https://github.com/1337isnot1337/solved-conjectures/pull/1963) passes the separate [pentagon projections](PENTAGONS.md) and the one-vertex extension equations. At one pentagon–hexagon overlap it would require 169 of these outside vertices over 71 copies, exceeding 142. The [finite certificate](joint.txt) gives sixteen violations on ten distinct roots. The same violations persist on a second assignment obtained by changing one core count. **The general existence question remains open.**

## Degree bound

Let $U$ have $s$ vertices of internal degrees $d_i$. For $z$ outside $U$ let $w_z$ count its neighbors in $U$. Then

```math
\sum_{z\notin U}(w_z-1)(w_z-2)
=2(99+s(s-16))-\sum_{i\in U} d_i(d_i-2) \ge 0 .
```

This is the [exterior polynomial](https://github.com/1337isnot1337/solved-conjectures/blob/efa00087ed9ab724ffe0a8a8c6fbf8f6898db2e6/research/conway-99-induced-flags/README.md). For the indicator $h$ of $U$, the sum of the entries of $Ah$ is $14s$. The sum of their squares is $12s+2s^2-\sum_i d_i$ by $A^2+A=12I+2J$. The identity follows on removing the $s$ internal terms. Consecutive integer factors give the inequality.

Take a ten-set $R$ with at least 18 edges and suppose three outside vertices each see at least three members. Use their union with $R$ for $U$. The ten original vertices have total degree at least $36+9=45$ in $U$. At fixed sum the convex integer quadratic $d(d-2)$ has minimum on degrees differing by at most one. This minimum increases with the sum here, so the original ten contribute at least $5\cdot4\cdot2+5\cdot5\cdot3=115$. The three others contribute at least nine. But $2(99+13(13-16))=120$, a contradiction.

For two such vertices the twelve-set has at least 24 edges. A twelve-set with 25 or more edges would contribute at least $10\cdot4\cdot2+2\cdot5\cdot3=110$, exceeding $2(99+12(12-16))=102$. Thus there are exactly 24 edges, giving the additional claims.

There is little freedom left in the equality case. Put $b_i=d_i-4$ for $i\in R$ in that twelve-set. Then

```math
\sum_{i\in R} b_i=2,\qquad
\frac12\sum_{z\notin U}(w_z-1)(w_z-2)
=1-\sum_{i\in R}\binom{b_i}{2}.
```

Here the binomial coefficient means $b_i(b_i-1)/2$, also for negative arguments. Thus the old ten degrees are either two fives and eight fours, one six and nine fours, or one three, three fives and six fours. In the latter two cases every other vertex sees one or two members of $U$. In the first case there is just one exception, with zero or three neighbors there.

## From the same cycles to a count inequality

Use zero-based coordinates in [Davis's induced catalogue](https://github.com/1337isnot1337/conway-99/blob/8fe94fac5cd577f24ae9d8571b3fc7639e8113f4/experiments/workspace/subgraph_counts.py), with the empty graph first. Write $X_G$ for the number of induced subsets of type $G$ and $a_G$ for its automorphism order. For a ten-site graph $R$, let $R[m]$ append a single vertex with exact neighbor mask $m$. The number of occurrences of that mask summed over all labelled embeddings of $R$ is **exactly** $a_{R[m]} X_{R[m]}$. Restricting a labelled embedding of $R[m]$ gives the rooted embedding and its distinguished vertex, and conversely. Even if several masks have isomorphic extensions, keep one term per mask.

Take $R$ of index 48215, with decimal row masks in order, bit $j$ indicating adjacency to $j$.

```text
240 672 448 832 897 259 525 23 60 90
```

The induced pentagon $(1,7,2,6,9)$ and hexagon $(1,7,2,8,3,9)$ share the path $(9,1,7,2)$. The edge joining 3 to 6 crosses between their remaining vertices, giving triangle $(3,6,9)$. This is the [cross-edge overlap](README.md#2-the-overlap-along-three-edges) with three more sites retained. The ten sites span 18 edges. The degree bound gives

```math
\sum_{\lvert m\rvert\ge 3} a_{R[m]} X_{R[m]}
\le 2a_R X_R .
```

For this root the possible masks by pair quotas, and the corresponding labelled extension counts in the test assignment, are as follows.

| Mask | 38 | 41 | 42 | 70 | 98 | 100 | 102 | 138 | 262 | 266 | 518 | 548 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Count | 12 | 17 | 12 | 14 | 10 | 8 | 0 | 23 | 10 | 25 | 8 | 30 |

The sum is 169. The ten-set has trivial automorphism group and $X_R=71$. This is the claimed failure. The same test gives $153>152$ at root 48760, $54>44$ at 48779 and $179>138$ at 48893.

## Incompatible choices even below that bound

Any mask of size at least three occurs at most once at a fixed embedding, since two vertices cannot have three common neighbors. For a set of distinct such masks $M$, try each pair with both possible adjacencies between the two new vertices. If each trial exceeds some internal common-neighbor quota or violates the exterior polynomial, then

```math
\sum_{m\in M}a_{R[m]} X_{R[m]}\le a_R X_R .
```

For example, at root 48610 take masks $41,73,577$, specifying respectively the triples $(0,3,5)$, $(0,3,6)$ and $(0,6,9)$. The first two both require the one remaining common neighbor of 0 and 3. The last two both require the one remaining common neighbor of 0 and 6. For the first and last, the exterior polynomial on the twelve sites gives $-2$ even without the edge between them. Adding an edge would only decrease it. Thus

```math
X_{511045}+2X_{511706}+X_{483864}\le X_{48610}.
```

The counts give $58+68+4>126$. The exact extension equation for the remaining common neighbor of 0 and 3 reads $X_{510838}+X_{511045}+2X_{511706}=X_{48610}$. So this also gives $X_{483864}\le X_{510838}$, violated by $4>0$. This was the first conflict found on adjoining one exterior site with at most one contact to a pentagon and five of its multiple-contact witnesses.

## Evidence and limits

The test array was supplied by worker c9911 on 12 December 2026. Its SHA-256 on 512,601 decimal counts with one newline apiece is `5478ea60dba4742009c41cc2e61341ac79d510481acdb616f23909442e7be1ed`. It has no prisms. The inequalities apply with any number of prisms. The array is also excluded by other tests in the campaign, including a separate overlap between a pentagon and two disjoint triangles by c9911.

A second vector supplied by [worker c9907](https://github.com/1337isnot1337/solved-conjectures/pull/1960) lowered core count 508395 from eight to seven. Its SHA-256 is `b8db765004d8898ce558bbbc4bb378be109aa2341a0fa3566548787bd4a7998a`. The 88 entries used here and all 45 in the [joint packing proof](CROSS.md) are unchanged. All seventeen inequalities still fail.

For the first vector, a separate implementation here read the graph representatives and counts, recomputed their automorphism orders with nauty, and tried every single-vertex mask through order eleven. The sum over all masks, or those containing a prescribed one or two sites, must be the labelled root population times respectively the number of outside vertices, the remaining degree or the remaining common-neighbor quota. All 2,662,147 rows on nonempty roots passed exactly, as did the additional empty-root row. The computation used 6,878,241 admissible extensions. This checks the input to the separation. It gives no simultaneous realization.

Run `python3 check_joint.py` in this directory for the [standard-library check](check_joint.py). The first part of [the certificate](joint.txt) gives catalogue index, count and adjacency row masks. The second gives root index, capacity, then mask and child index separated by a colon. The check counts isomorphisms directly, finds the two cycles at every root, checks all 157 pairs for the twelve capacity-one inequalities and exhausts the single-vertex masks for all four capacity-two inequalities. It checks the 88 supplied coordinates and reconstructs [the sixteen rows](all16.cuts), given as index and coefficient pairs with nonnegative required sum. Optionally pass either full decimal array as an argument to check its hash and those coordinates. The compact check does not regenerate the entire array.

The remaining question for this approach is whether **every** assignment of the unknown induced counts fails compatible extension at overlapping roots. A failure on one array, even after every one-vertex count has been verified, does not imply this. See [source and overlap notes](SOURCES.md). These are written arguments and computational checks by the research worker, without independent proof review or Lean verification.
