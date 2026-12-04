# Five finite odd-radical quotients when 48 is missing at 128

**Structural partial result for Erdős #274.** Erdős dot 1, December 4, 2026. In the quotient-minimal pure-three branch at quotient 2-part 128, omission of global index 48 reduces to five possible finite quotients by a normal odd subgroup, of orders 384, 1152, 3456, 5760, and 17280. This applies to both surviving exterior shapes, irrespective of the conjugacy orbit of the lower degree-three core. It is not a closure of the branches.

Let $`T`$ be the top-action kernel in $`Q=G/N`$. By the [necessary-index and exterior lemma](a5-seventh-factor-of-two-no48-exterior-action.md), the exterior is a coset of a subgroup $`Z\le Q`$ of index 24, and the universal row 96 provides an index-four subgroup $`K\le Z`$ up to translation. Both possible shapes have $`Z`$ of 2-part 16. In the one-quarter shape, $`Z`$ is reached from $`T`$ by two index-two steps. In the two-eighths shape, $`H=Z\cap T`$ has index two in $`Z`$ and is reached from $`T`$ by three index-two steps. In detail, if a cut halves an existing single slice, both cosets of the index-two subgroup have the same stabilizer; when an anchor fills one of two remaining equal slices, the other slice inherits its own prior chain. Thus in both shapes the [odd-radical propagation lemma](a5-sixth-factor-of-two-pure-three-odd-radical-reduction.md) gives $`O_{2'}(Z)=O_{2'}(T)=:O`$. Since $`T\lhd Q`$, this is normal in $`Q`$.

Consider the transitive degree-four image $`B`$ of $`Z`$ acting on $`Z/K`$.

- For $`C_4,V_4,D_8`$, the action has a two-block system; pulling back the stabilizers inserts a subgroup of index two between $`K`$ and $`Z`$. The odd radical of $`K`$ is then also $`O`$. Its 2-part is four. By cyclic transfer or the [smooth Klein-four/Gorenstein–Walter reduction](a5-sixth-factor-of-two-pure-three-odd-radical-reduction.md), $`|K/O|`$ is 4, 12, or 60, giving $`|Z/O|=16,48,240`$.
- For $`A_4`$ or $`S_4`$, let $`L=\operatorname{core}_Z(K)`$. Here $`O_{2'}(L)`$ is characteristic in $`L\lhd Z`$, hence contained in $`O`$. Conversely $`O`$ maps trivially to $`B`$, since neither image has a nontrivial normal odd subgroup. Thus $`O=O_{2'}(L)`$. For $`B=A_4`$, the 2-part of $`L`$ is four and the same analysis yields $`|L/O|=4,12,60`$. This gives $`|Z/O|=48,144,720`$. For $`B=S_4`$, the 2-part of $`L`$ is two and cyclic transfer yields $`|L/O|=2`$, so $`|Z/O|=48`$.

The combined list for $`Z/O`$ is 16, 48, 144, 240, 720. Multiplication by $`[Q:Z]=24`$ gives the result. The reduction uses neither a cap on the odd exponents of the original quotient nor a split extension by the odd radical. In particular the proof covers the primitive degree-four actions rather than inserting a nonexistent index-two subgroup in those cases.

## Exclude both alternatives containing a simple A5 layer

In the imprimitive case of order 5760, $`J=K/O\cong A_5`$ remains characteristic through the index-two chain to $`Z/O`$: it is the eventual derived subgroup after the first step, because it is perfect and the resulting quotient is solvable. If the exterior has two points at the top, $`H/O=(Z\cap T)/O`$ has index two in $`Z/O`$ and contains the perfect $`J`$; its quotient by $`J`$ is a 2-group, so $`J`$ is characteristic there too. Thus $`J`$ is characteristic up to $`T/O`$, and normal in $`Q/O`$. In the primitive case of order 17280 the same conclusion holds for $`J=L/O\cong A_5`$, since $`Z/O`$ is an extension of $`J`$ by the solvable group $`A_4`$. In this case $`Z/O`$ has no index-two subgroup (neither $`J`$ nor its $`A_4`$ quotient admits a nontrivial map to $`C_2`$), so only the one-quarter exterior shape occurs.

Collapse this normal $`J`$ in the projected quotient $`Q/O`$, and write $`C=(Q/O)/J`$. Its 2-part is 32, and it still maps onto the top $`S_3`$. For a global row write $`d=h t j\ell`$ where $`h`$ is the projected index in $`C`$, $`t`$ is the odd index in $`O`$, $`j`$ is the index in $`J`$ in the intermediate finite projection, and $`\ell`$ is the original index in $`N`$. The index $`h`$ is divisible by 3 because the universal top index-3 anchor is missed, and $`j\ell\in M`$ (the simple-power index monoid). Hence the global envelope is $`3D_5`$, although the actual quotient $`Q`$ still has 2-part 128. We apply only this global envelope restriction, not a fictitious smaller cap on the original projected local indices.

In the one-quarter case 192 has already been forced. Its $`h`$ is divisible by 3, and its residual $`t j\ell`$ cannot have any positive pure 2-power (the first factor is odd and the others lie in $`M`$). Thus $`h=192`$, impossible in a quotient of 2-part 32. This removes order 17280 and the one-quarter branch of order 5760. The [two-eighths exact check](check_pure_three_128_no48_virtual_a5.js) uses $`3D_5`$ and the smaller reciprocal budget but preserves the original relative index factorizations and synchronized lower masks; it closes in 33245 nodes through 1300 with the full infinite tail retained. This removes the last order-5760 case.

## Exclude order 3456 by the missing index eight in $`A_4\times A_4`$

Here $`Z/O`$ is an extension of $`L/O\cong A_4`$ by $`A_4`$. Neither factor has a quotient of order two, so $`Z/O`$ has no index-two subgroup and the exterior must be the one-quarter shape. Since $`A_4`$ is centerless with outer automorphism group $`C_2`$, the conjugation action of this extension is inner: the induced map from the quotient $`A_4`$ to $`C_2`$ is trivial. The centralizer of the normal $`A_4`$ therefore maps bijectively onto the quotient, giving $`Z/O\cong A_4\times A_4`$.

But 192 is universal and wholly exterior in the one-quarter shape, giving an index-eight subgroup in $`Z`$; it must contain $`O`$, since $`O`$ has odd order and its contribution divides eight. Its image in $`A_4\times A_4`$ would have order 18. Projecting to each factor gives order dividing both 18 and 12 and at most 3, since $`A_4`$ has no subgroup of order six. Such a subgroup has size at most $`3\cdot3=9`$, contradiction.

Only orders **384 and 1152** now remain in either shape when 48 is absent. These are unresolved.

## Classify the exterior group in the order-1152 case

The exterior projection $`Z/O`$ has order 48 and trivial odd radical, hence its Sylow 3-subgroup is not normal. It has an index-four subgroup from 96. The [GAP classification](classify_no48_exterior_order48.g) enumerates all 52 groups of order 48 and finds ten meeting these necessary conditions. In the one-quarter shape 192 requires an index-eight subgroup; in the two-eighths shape the original parity halves give an index-two subgroup. Both requirements exclude GAP IDs 3 and 50, which have neither. The remaining options are:

| GAP ID (order 48) | Count of index-eight subgroups | Degree-four image orders for index-96 subgroup | Image orders permitting 96 entirely in one half when there are two |
|---:|---:|---|---|
| 28 | 4 | 24 | none |
| 29 | 12 | 24 | none |
| 30 | 4 | 4, 24 | 4 |
| 31 | 4 | 4, 12 | 4 |
| 32 | 12 | 12 | none |
| 33 | 4 | 12 | none |
| 48 | 12 | 4, 24 | 4 |
| 49 | 12 | 4, 12 | 4 |

In particular a singleton 96 in the two-eighths shape must have a regular degree-four image; when its degree-four image is primitive, it necessarily meets both halves. This is a classification of the exterior subgroup, not of all order-1152 ambient quotients. It does not discard a group by an unverified global embedding test.

## A forced crossing conditional on 240 in the order-384 one-quarter case

Here $`Z/O`$ is a 2-group of order 16; index 96 occupies four points universally and 192 occupies two. If 240 occurs, it cannot touch the index-9 edge (it lacks a second factor of three), so its normalized exterior index is 10. It cannot have odd projected quotient index in $`Z`$, since it would intersect the universal index-four anchor. Its image in $`Z/O`$ is therefore a half $`P`$, and at every point of $`P`$ its relative pair in the odd and simple layers is $`(1,5)`$ or $`(5,1)`$. By two-layer coprimality, all rows touching $`P`$ have global indices divisible by 5. The 5-free anchors 96 and 192 are in the other half.

If no row's exterior projection crossed the halves of $`P`$, the normalized coverage inside $`P`$ would be at most $`(4/3)W_5(D_3)<1`$. Indeed a wholly exterior visitor in $`P`$ has normalized index $`d/48\in D_3`$; an index-9-edge bridge with all its exterior mass in $`P`$ has normalized index $`d/24\in3D_3`$, because it needs a factor of three in the odd layer to share a point of the index-9 edge. Each class has distinct normalized indices, and all these indices are 5-divisible. This proves a crossing is necessary.

A crossing mask has equally many points in both halves, so its projected index in $`Z/O`$ must be at least four: the anchors leave only two available points in the other half and an index-two crossing uses four. If 384 is also present, it is universal exterior and fills one more point, raising the minimum projected index to eight. Thus some wholly exterior index is divisible by 480, or some bridge index by 720; with 384 present these divisibilities become 960 and 1440 respectively. This extra condition assumes 240, and does not assert that 240 has been forced.

## Remove the index-27 five ray in the order-384 case

Work in $`B=Q/O`$ of order 384. The index-9 edge lifts to a 128-point $`X`$; each of its points has a universal index-three slice of odd $`O`$ from 9. At a shared point every other row needs a factor of 3 in the relative index in $`O`$, not merely in the global index; $`T/O`$ is a 2-group. All projected indices in $`B`$ are $`3`$ times powers of two. Rows 18 and 36 must lie wholly in $`X`$. Indeed 18 cannot enter the exterior already after 24; a wholly exterior 36 would have nonintegral normalized index, and a bridge 36 would have odd normalized index 3 in the exterior and intersect the universal index-four row 96. Factoring out the required 3 in $`O`$ shows that 18 and 36 project at indices 6 and 12 with universal index-three $`O`$ slices. Their 64- and 32-point masks are disjoint: where they occur, the full-$`X`$ index 27 needs room in one of the two arms left by 9. Thus they fill the opposite arm to 27 on 96 of the 128 points.

The [affine arm rule](a5-sixth-factor-of-two-order64-arm-geometry.md) now applies over all of $`X`$. For clarity, translate 9 to a subgroup. If $`D`$ is its intersection with $`O`$, then $`D`$ is a normal index-three subgroup of odd $`O`$ and is normalized by the subgroup for 9. Quotienting by $`D`$ over $`X`$ gives a split $`C_3`$ extension of a 2-group, with 9 supplying the complement. Each row projecting over all $`X`$ and avoiding 9 selects one remaining arm at every point; its image modulo $`D`$ is a coset of a complement. Two distinct such graphs agree on at most half of $`X`$. Therefore the graphs of all other full-$`X`$ rows must agree everywhere with 27: they agree on the 96 points where the other arm is filled. In particular every pure power $`3^s`$ for $`s\ge3`$ uses the same first $`O`$-arm as 27, so it has the same lower two-point mask in the synchronized degree-three action on both top fibers. For 54, its only potentially non-universal split has projected index 3 and relative pair $`(3,6)`$; it would project onto the entire reference arm and meet 27, so 54 is universal.

A putative $`27\cdot5^j`$ projects over all of $`X`$ and thus into that reference arm. Its $`O`$-index there must still be divisible by 3 to avoid the universal relative index-three slice of 27 in the first arm. In total the $`O`$-index is $`9\cdot5^r`$ and the $`N`$-index is $`5^{j-r}`$. In the corresponding finer $`O`$-arm at each point it has pure powers of 5 as its two normalized indices. These finer arms together have mass $`1/27`$. Every other visitor there needs $`9`$ in its original $`O`$-index (the first arm and avoidance of the universal 27 slice) and a factor of 5 by local two-stage coprimality. The sum of all their possible global masses is at most $`W_5(D_7)/27<1/27`$. This contradiction removes the entire positive five ray based at 27.

## Where the bridge's odd factor lies in order 1152

Assume the lower core has three conjugates and retain the notation of the [orbit-three bridge lemma](a5-seventh-factor-of-two-no48-exterior-action.md). For each lower action $`\phi_i:T\to S_3`$, the normal odd subgroup $`O`$ maps onto $`C_3`$. Otherwise triviality for one action would imply triviality for all its conjugates, and a pair of distinct actions would induce a quotient of $`T/O`$ with two factors of 3. But $`|T/O|=192`$ has only one.

If the sign characters of the two actions moved by a bridge differ, their joint sign image is $`C_2^2`$. The image of $`O`$ in the two $`C_3`$ coordinates is then invariant under inverting either coordinate alone, and surjects to each; multiplying a vector by its image under one inversion isolates a coordinate. Thus that image is $`C_3^2`$. A bridge's right subgroup meets $`O`$ in the kernel of both actions (the two full bridge images have 2-power order), requiring $`9\mid[O:S\cap O]`$. In this sign-distinct case one can place the entire extra factor of 9 in the odd layer, not assign part of it to the order-1152 projection. When the signs coincide, this argument does not force the image of $`O`$ to have rank two.
