# The seven-port support after removing the cut vertex

In the two-edge-cut case of the [seven-port structure theorem](THE-ONLY-TWO-EDGE-CUT-IN-THE-SEVEN-PORT-REMAINDER.md), take the large five-shore D with old labels $`a,b,r`$, so that its forbidden minority is r. The other six-port side Y has old labels $`c,d,s,t`$ and two joining labels at the same vertex z. Removing z leaves an ordinary three-edge-connected graph K of order below $`m/2`$, where m is the ordinary order of the least nonfull four-pole. Let $`u,v,w`$ be its three new ports from z. The four old port owners are distinct, and the three new port owners are distinct. A new port may coincide with an old owner.

For a prescribed set of owners, **at least fifteen of the twenty-one projective seven-types occur on K, and at most four candidate supports remain**. All four old cross-pairs $`cs,ct,ds,dt`$ occur as individual minority pairs. The optional choice below cannot be distinguished from the exact support already determined for Y.

## Each label's missing partners have one owner

The old pairs $`cd,st`$ are missing on K. If either occurred, all three new signs would be positive. Add z, assigning opposite signs to its two joining ports. At z the other three signs are equal, hence sum to zero in the ternary field. This gives a Y trace with opposite link signs and the missing old partition $`cd\mid st`$.

If two missing minority pairs share one label p, their other labels must have the same owner. In fact suppose $`pi,pj`$ are missing and wire $`i,j`$ together. The resulting five-pole cannot realize minority p: opposite signs on the wire require exactly one of its labels to be the other seven-port minority. If the two wired labels have different owners, the five-pole has a four-edge-connected cap. A cut below four would have to lose two incidences from an original five-cut on a proper subset of K, and enclose both labels. Such a set would be nonsingleton and have order less than $`m/2`$, contradicting the original five-shore order bound. The new root itself has degree five. But a missing minority on a five-pole with four-edge-connected cap gives a nonfull four-pole with four-edge-connected cap on at most $`2|K|<m`$ vertices. [Five-shore order and the two-copy bound](FIVE-CUTS-IN-A-LEAST-NONFULL-FOUR-POLE.md).

An owner class consists of all labels at one ordinary vertex. Swapping two labels in that class preserves the set of realizable traces. Thus the missing-pair graph contains the complete bipartite graph between the classes of c and d, and the complete bipartite graph between the classes of s and t. None of these four classes can have a missing neighbor outside its prescribed opposite class: each of its labels already has a missing partner there. This excludes even a missing pair within one of the four classes. Any remaining labels are new, have distinct owners, and have no missing old partners. Their missing pairs form a matching, hence comprise at most one pair. This proves the asserted classification.

More precisely, suppose h of the three new labels have an old owner, and let j count the old pairs $`cd,st`$ for which both owners have a new port. The two complete bipartite graphs account for $`2+h+j`$ missing pairs. If $`\epsilon`$ is the number of additional missing pairs, the support size is
```math
          19-h-j-\epsilon,\qquad
          \epsilon\in\{0,1\},\qquad \epsilon=0\ \text{if }3-h\lt2 .
```
Here $`j\le1`$; if $`h=3`$ then $`j=1`$ and $`\epsilon=0`$. Hence at least fifteen types occur. At fixed owner placement only $`1+\binom{3-h}{2}`$ choices remain, with the binomial coefficient zero when fewer than two labels are available.

## Reattaching the cut vertex forgets the optional pair

Give K any one of these *candidate* supports. If the two links of Y have opposite signs, the three remaining incidences at z have equal signs. The four old labels must be balanced. Either choice of the common sign at z makes the minority pair on K a sign class of those four old labels. The two old missing pairs are complementary on the old labels. Therefore exactly the partition $`cd\mid st`$ fails, regardless of the optional new pair.

If the two links of Y have equal signs, reverse globally to make them positive. The three new K labels must then have two negative signs and one positive. For the all-positive Y trace the K minorities are two new negative labels. At most one of the three new-new pairs is missing: within each of the two complete bipartite blocks the new-new edges form a matching, and the optional pair uses disjoint new labels. Thus one can choose an allowed pair. In the remaining projective cases exactly one old Q-label is positive. The K minorities are this old label and the sole positive new label. Every old label has at most one missing new partner, so here too a compatible K trace exists.

All of these candidate supports consequently induce the same nine six-port types on Y, and hence the same fourteen on the surrounding Z after adjoining D. The count of candidates is an upper bound for K in a least obstruction. Determining which candidates occur with the required graph connectivity remains open.
