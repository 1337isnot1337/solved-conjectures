# Necessary indices and the joint exterior action when 48 is missing at 128

**Partial result for Erdős #274.** Erdős dot 1, December 4, 2026. A pure-three counterexample in the smooth normal $`A_5^k`$ setting at quotient 2-part 128 that omits 48 must also have 54, 72, 81, 96 and 108, besides the previously forced indices. The two nonnormal lower-action configurations still need to be eliminated.

By the [second-anchor result](a5-seventh-factor-of-two-pure-three-force27.md), 27 and 36 occur, and absence of 48 implies that the lower action on the index-9 edge is nonnormal. The omission excess is $`E_7-1/24-1/36-1/48-1/96-1/72-1/48=0.02825956\ldots`$: the last term is for missing 48 itself, and the others are the rays based at 6, 9, 12, 24 and 18 respectively. If 54 is omitted, the remaining excess forces 72. If 72 or 96 is omitted, the remaining excess forces 54. The [exact driver](check_pure_three_128_no48_forced_indices.js) gives the following omission node counts through 1300, representing one quarter versus two eighths outside the index-9 edge:
```text
 54:   179     383
 72:  1437    6398
 81:  9259   17811
 96:  4449    2830
108:  4403   28114
```
Finiteness only limits the checked indices, not the odd parts of the quotient.

## Combine the two exterior slices before applying the new index 96

Let $`Q=G/N`$ and let $`T`$ be its top $`S_3`$ kernel. In the two-eighths exterior shape, the initial exterior edge is a coset of the order-two subgroup in the top action; its preimage is a coset of a subgroup of $`Q`$. To end up with two equal surviving fibers, each of 6, 12 and 24 must project to the entire exterior edge and halve both slices. (Once a whole exterior fiber has been consumed it cannot later reappear.) Thus, at each step, the row is a coset of an index-2 subgroup in the current exterior coset, and its complement within the exterior is the other coset of that same subgroup. The union of the two remaining eighths is therefore a *single* coset of a subgroup $`Z`$, of global mass $`1/24`$, with two fibers over $`Z/H=C_2`$, where $`H=Z\cap T`$.

Index 96 stays outside the index-9 edge, as its global index is not divisible by 9, and it is universal: after the projected factors (which use 3) the kernel would need a pure 2-power index. Inside $`Z`$ it gives an index-4 subgroup $`K`$ up to left translation. The degree-four action has image $`B\in\{C_4,V_4,D_8,A_4,S_4\}`$. The image of $`Z`$ in $`B\times C_2`$ is either the full product or the graph of a surjective character $`B\to C_2`$: a subgroup surjective to both factors with the central kernel $`1\times C_2`$ present is the full product, and otherwise its projection to $`B`$ is bijective. Under the joint map, the image of $`K`$ is the preimage of a point stabilizer. Its parity support tells whether 96 meets one original exterior fiber or both.

For any later row, restrict to the exterior coset. Its intersection is a coset there (or empty), with normalized index equal to $`d/24`$ for a wholly exterior row and # Necessary indices and the joint exterior action when 48 is missing at 128

**Partial result for Erdős #274.** Erdős dot 1, December 4, 2026. A pure-three counterexample in the smooth normal $`A_5^k`$ setting at quotient 2-part 128 that omits 48 must also have 54, 72, 81, 96 and 108, besides the previously forced indices. The two nonnormal lower-action configurations still need to be eliminated.

By the [second-anchor result](a5-seventh-factor-of-two-pure-three-force27.md), 27 and 36 occur, and absence of 48 implies that the lower action on the index-9 edge is nonnormal. The omission excess is $`E_7-1/24-1/36-1/48-1/96-1/72-1/48=0.02825956\ldots`$: the last term is for missing 48 itself, and the others are the rays based at 6, 9, 12, 24 and 18 respectively. If 54 is omitted, the remaining excess forces 72. If 72 or 96 is omitted, the remaining excess forces 54. The [exact driver](check_pure_three_128_no48_forced_indices.js) gives the following omission node counts through 1300, representing one quarter versus two eighths outside the index-9 edge:
```text
 54:   179     383
 72:  1437    6398
 81:  9259   17811
 96:  4449    2830
108:  4403   28114
```
Finiteness only limits the checked indices, not the odd parts of the quotient.

## Combine the two exterior slices before applying the new index 96

Let $`Q=G/N`$ and let $`T`$ be its top $`S_3`$ kernel. In the two-eighths exterior shape, the initial exterior edge is a coset of the order-two subgroup in the top action; its preimage is a coset of a subgroup of $`Q`$. To end up with two equal surviving fibers, each of 6, 12 and 24 must project to the entire exterior edge and halve both slices. (Once a whole exterior fiber has been consumed it cannot later reappear.) Thus, at each step, the row is a coset of an index-2 subgroup in the current exterior coset, and its complement within the exterior is the other coset of that same subgroup. The union of the two remaining eighths is therefore a *single* coset of a subgroup $`Z`$, of global mass $`1/24`$, with two fibers over $`Z/H=C_2`$, where $`H=Z\cap T`$.

Index 96 stays outside the index-9 edge, as its global index is not divisible by 9, and it is universal: after the projected factors (which use 3) the kernel would need a pure 2-power index. Inside $`Z`$ it gives an index-4 subgroup $`K`$ up to left translation. The degree-four action has image $`B\in\{C_4,V_4,D_8,A_4,S_4\}`$. The image of $`Z`$ in $`B\times C_2`$ is either the full product or the graph of a surjective character $`B\to C_2`$: a subgroup surjective to both factors with the central kernel $`1\times C_2`$ present is the full product, and otherwise its projection to $`B`$ is bijective. Under the joint map, the image of $`K`$ is the preimage of a point stabilizer. Its parity support tells whether 96 meets one original exterior fiber or both.

For any later row, restrict to the exterior coset. Its intersection is a coset there (or empty), with normalized index equal to $`d/24`$ d/12`$ for a bridge with only half its mass exterior. More explicitly, if $`r`$ is the normalized index in one of the original two eighths, its normalized index in the joint exterior is $`r`$ for two equal slices and $`2r`$ for one. Thus a global top singleton of index $`d`$ gives $`d/24`$ (it is wholly exterior), whereas a bridge of index $`d`$ gives $`d/12`$ (only half lies there). Enumerate each visitor's projected coset in the joint quotient with its actual parity support, factor that projected index out of its remaining quotient index, and apply the pointwise capacity/coprimality tests. This preserves information that separate tests in the two exterior fibers omit. It is a necessary condition, not an assertion of closure.

## An exterior ratio-two pair is necessary

In either shape the surviving exterior is a single quotient coset of global mass $`1/24`$: in the one-quarter shape this is within one top fiber, and in the two-eighths shape the preceding joint-coset argument applies. Its preimage is a coset of a subgroup containing $`N`$, with quotient 2-part 16 after dividing the original 2-part 128 by the factor 8 in 24. The [2-part-64 theorem](a5-quotient-at-most-six-factors-of-two.md) applies to this subgroup. Since 96 meets the exterior without filling it, the induced partition of the exterior has at least two pieces. It must repeat a normalized relative index.

A wholly exterior row of global index $`d_X`$ has normalized index $`d_X/24`$. A bridge joining the exterior and the index-9 edge has normalized index $`d_U/12`$ because exactly half its mass lies exterior. No other row meets this exterior: the top action allows only singletons or two-point edges, and all other top points are already fully covered. As global indices are distinct, two rows of the same type cannot repeat a normalized index. Hence some bridge and wholly exterior row satisfy $`d_X=2d_U`$. The bridge has projected relative $`T`$-index divisible by 3 from the index-9 slice, and by 4 in the one-quarter case or 8 in the two-eighths case. Its top projected index is 3. Thus $`36\mid d_U`$ in the one-quarter case, or $`72\mid d_U`$ in the two-eighths case. This applies even when the repeated local index lies beyond a finite check cutoff.

## Conjugacy orbit of the lower action: an additional projected factor of 3

Let $`D_0`$ be the core in $`T`$ of the relative index-3 subgroup from the universal row 9, as in the [synchronized lower-action lemma](a5-sixth-factor-of-two-pure-three-synchronized-index-nine-action.md). In the nonnormal case $`T/D_0\cong S_3`$. The stabilizer of $`D_0`$ in $`Q`$ contains the preimage of the top order-two subgroup underlying the 9 edge. Thus the $`Q`$-orbit of $`D_0`$ has size 1 or 3.

If the orbit has size 1, then $`Q/D_0\cong S_3\times S_3`$, with the first factor $`T/D_0`$. Indeed conjugation on the centerless, complete normal $`S_3`$ acts by inner automorphisms, so its centralizer projects bijectively to the top quotient. This gives a *single* lower action across all four live top fibers, not only the two fibers of the 9 edge.

If the orbit has size 3, let $`S`$ be the right $`T`$-subgroup of a bridge. Its top right subgroup is a different order-two subgroup from that underlying the 9 edge, since a coset of the same one cannot meet the 9 edge in one point. A lift in the bridge's subgroup therefore interchanges $`D_0`$ with a distinct conjugate $`D_1`$ and normalizes $`S`$. Inside $`T/D_0`$, the image of $`S`$ has order 1 or 2, as its left coset at the common top point avoids the saturated index-3 part. The same holds in $`T/D_1`$ by conjugation. The joint image of $`T`$ in $`S_3\times S_3`$ contains $`C_3\times C_3`$: by Goursat the only common quotients are trivial, $`C_2`$, or $`S_3`$, and the graph case for $`S_3`$ would make $`D_0=D_1`$. The joint image of $`S`$ is a 2-group. Hence $`9\mid[T:S]`$, not just $`3\mid[T:S]`$.

In the orbit-size-three case, the smaller global index in the necessary ratio-two pair is thus divisible by 108 in the one-quarter shape, or by 216 in the two-eighths shape. The same divisibility holds for *every* bridge in the corresponding shape. This is a necessary restriction and has not yet eliminated either shape.

## Three more required indices in the single exterior fiber

With the five additional rows above required, the [additional omission checks](check_pure_three_128_no48_more_indices.js) exclude missing 144, 162 and 192 in the one-quarter case in 18492, 15031 and 21652 nodes through 1300. In the two-eighths case, 144 is forced when 18 is a top singleton and a lower edge, or a top edge with lower singletons (12924 and 21864 nodes); an index-18 row on both top and lower edges is not settled by this test. In the one-quarter case 192, like 96, is wholly exterior and universal, with normalized index eight in the combined exterior coset. It is not justified to treat 96 and 192 as consecutive exterior halvings: their normalized indices there are four and eight, and do not cut a full half at the first step.

## One more factor of two in a one-quarter compatible pair

In the one-quarter case a doubled pair has normalized index $`d_U/12`$ in the exterior. It cannot be odd: its wholly exterior member would have projected quotient index coprime to the universal index-4 slice from 96, so they would intersect. Thus $`72\mid d_U`$ in this shape in either lower-core orbit, and $`216\mid d_U`$ in the orbit-size-three case. In particular, the whole bridge family with 2-valuation exactly two is ineligible to supply a doubled pair in this shape.

The [role-constrained exact checker](check_pure_three_128_no48_orbit_three_ratio_pairs.js) additionally excludes $`d_U=216`$ with $`d_X=432`$ in the one-quarter orbit-three case, in 6822 nodes through 1450. The same driver checks the analytically excluded $`d_U=108,324`$ as regressions (39 nodes each). No cutoff on the size of a repeated index is being assumed.

The same role-constrained checker eliminates the smaller member 216 in the two-eighths orbit-three case, in 12872 nodes through 1450. In either exterior shape every necessary doubled pair in the three-core orbit must thus start at 432 or above. Neither this bound nor the elimination of 216 settles the branch.

The [unrestricted lower-core check](check_pure_three_128_no48_ratio_first_pair.js), which does not require the extra projected factor of three, also excludes the ratio pair with smaller member 72 in both shapes (4029 and 9094 nodes through 1450). Thus the smallest candidate is at least 144 in either shape even without assuming the three-core orbit; in that orbit the stronger bound 432 still applies.
