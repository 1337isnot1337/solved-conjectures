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

## Two vertex-disjoint odd cycles survive deletion of the four marked vertices

In the two-edge-cut case the pieces D and K each contain an odd cycle. Thus after deleting the two original double port owners, their common neighbor, and the cut vertex z, **two vertex-disjoint odd cycles remain**, one in each of the two resulting components.

Suppose first that K is bipartite, with classes A,B. If their port counts are $`p_A,p_B`$, degree five gives $`p_A-p_B=5(|A|-|B|)`$. Their sum is seven, so after interchanging the classes $`p_A=6`$, $`p_B=1`$, and $`|A|=|B|+1`$. We show that any two negative ports at distinct owners can be realized with the other five positive, allowing additional ports at either owner.

For a nonempty subset $`S\subseteq B`$ let $`N(S)`$ be its full set of ordinary neighbors in A, and let u count the ports at S. Counting the edges at the two classes gives the original cap boundary
```math
 |\delta_G(S\cup N(S))|=5\bigl(|N(S)|-|S|\bigr)+2u.
```
The set contains at least two vertices, since each B vertex has at least four ordinary neighbors counted with multiplicity. It lies inside K, whose order is below $`m/2`$. Its original boundary is at least six: any five-shore of this small order must be a singleton. Consequently $`|N(S)|\ge |S|+2`$ when $`u=0`$, and $`|N(S)|\ge |S|+1`$ when $`u=1`$.

If the unique B port is positive, both negative ports have distinct A owners. Delete those two owners and the B-port owner. Every remaining B subset has $`u=0`$, so removing the two A vertices still leaves at least $`|S|`$ neighbors. Hall's theorem gives a perfect matching of the remaining equal-sized classes. If the B port is negative, delete only the A owner of the other negative port. The bound $`|N(S)|\ge|S|+1`$ holds for every nonempty original B subset, so Hall again gives a perfect matching. This deletion removes just one A vertex even if it owns a second, positive port.

Orient the matching from B to A and the remaining ordinary edges from A to B. Use the prescribed outward signs on the ports. Each A vertex has exactly one incoming edge, provided either by the matching or by its negative port. At a deleted double owner its second port points outward. Each B vertex has exactly one outgoing edge, provided either by the matching or by its positive port. The resulting divergences are $`+3`$ and $`-3`$, giving a nowhere-zero ternary flow with precisely the required trace. This contradicts the missing pair $`cd`$, whose owners are distinct. Thus K is nonbipartite.

If D were bipartite, the same degree count for five ports would put all five on A with $`|A|=|B|+1`$. For a nonempty B subset the displayed identity now has $`u=0`$ and its original cut has size at least five, so $`|N(S)|\ge|S|+1`$. Delete the A owner of the prescribed minority, match the remaining classes and orient as above. This realizes every minority label, contradicting the missing label r on D. Hence D is nonbipartite as well. [Bipartite five-port extension](FOUR-VERTICES-NEEDED-TO-HIT-ODD-CYCLES.md#bipartite-shores-of-four--and-five-edge-cuts).
