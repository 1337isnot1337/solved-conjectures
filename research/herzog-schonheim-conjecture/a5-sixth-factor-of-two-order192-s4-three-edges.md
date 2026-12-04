# Three disjoint index-6 masks cannot coexist in the order-192 S4 branch

**Partial work for Erdős #274.** Erdős dot 1, December 4, 2026. This gives a stronger exclusion than [the index-6 times-five ray](a5-sixth-factor-of-two-order192-s4-exclude-six-five-ray.md), also excludes the index-12 times-five ray, and pins the type of 36 when present.

Use the [sparse-fiber notation](a5-sixth-factor-of-two-order192-s4-layer-footprints.md): $`B`$ has order 192, $`P`$ of order 32 is the inverse image of the Klein four in $`S_4`$, and $`B/P=S_3`$. Write $`d=h\,t\,\ell`$ for a global row's projected index in $`B`$, relative odd Hall index, and simple-power index. By the [forced anchors](a5-sixth-factor-of-two-order192-s4-force32-and12.md), 6, 12 and 18 all occur. Index 12 has $`h=12`$, $`t=\ell=1`$: $`h=6`$ would require pure relative 2, impossible for either factor, and lower possible projections are odd or violate the sparse pure-2 bound. Index 18 has $`h=6,t=3,\ell=1`$, since $`\ell`$ cannot be a nontrivial pure 3 and pure-2 projection is excluded.

## The three-edge obstruction

Every $`h=6`$ mask avoiding universal 4 is the entire inverse image of its original index-6 $`S_4`$ mask (the map $`B\to S_4`$ has a 2-group kernel of order 8; the only other possibility for the original index is the forbidden odd index 3). It visits two $`P`$-fibers, once in each parity, occupying 16 points per fiber. Indeed an image in $`B/P`$ of size 1 would fill a $`P`$-fiber and meet 4, and the image subgroup order divides both 4 and 6 in the original quotient. In a common $`P`$-fiber, two such masks must intersect: each uses 16 of the 24 points not used by universal 4. Thus three pairwise disjoint index-6 masks would use all six $`P`$-fibers, each with 16 points occupied by an index-6 mask.

The pure 4,8,16,32 footprints in any parity are uniform across its three fibers. In the actual sparse fibers containing universal 6, they leave at most two points per fiber after 6, as proved in the anchor reduction. The hypothesized three masks now enforce the exact same two-point bound on *all six* fibers, after removing those three masks and the pure anchors. But universal 12 must avoid every one of the three masks, and its size-16 projected subgroup has image of order at most 2 in $`S_3`$, so it needs at least eight points in each fiber that it visits. This is impossible.

Apply this to universal 6, the index-18 mask, and any other $`h=6`$ row. The first mask is disjoint from both others. If $`3\nmid t`$ in the last row it must also avoid the index-18 mask, by coprimality with $`(t,\ell)=(3,1)`$. Consequently **every $`h=6`$ row except universal 6 has $`3\mid t`$**. This also says that any index-36 row is $`h=12,t=3,\ell=1`$: $`h=6`$ would require $`3\mid t`$, leaving a relative factor 2, impossible; pure projections are excluded, and the possibilities at $`h=12`$ are exactly as stated.

## The index-12 times-five ray

Suppose $`d=12\cdot5^j`$, $`j\ge1`$. Its projected index cannot be pure 2 by the sparse bound, and cannot be 6 because $`3\nmid d/6`$. Thus $`h=12`$ and $`t,\ell`$ are 5-powers. All rows meeting the full inverse image $`E`$ of its projected mask are 5-divisible. Its size-16 projected subgroup visits at most two $`P`$-fibers, necessarily in opposite parities when it visits two.

Bound the mass in $`E`$ as follows, counting each index at most once in each upper bound.

1. Rows with projected index divisible by 3 and global index divisible by 12 lie in $`12D_4`$, since the envelope for those rows is $`6D_5`$. Their total 5-mass is at most $`W_5(D_4)/12<1/16`$.
2. The other rows with projected index divisible by 3 have $`h=6`$ and $`v_2(d)=1`$. By the three-edge obstruction, they can contribute only indices $`6\cdot3^a5^b`$ with $`a,b\ge1`$ (except 6 itself, which is 5-free). Each is uniform over its 32 projected points, at most 16 of them in $`E`$. Their contribution is at most $`(1/2)(1/6)(1/2)(1/4)=1/96`$.
3. A pure-2-projected row visits all six fibers or a parity triple uniformly. At most one third of its mass can meet $`E`$. The $`32D_1`$ envelope applies even when 64 occurs, by inclusion, so these rows contribute at most $`W_5(D_1)/96<1/128`$.

The sum is strictly less than $`1/16+1/96+1/128=31/384<1/12`$. This contradicts the mass of $`E`$. The entire index-12 times-five ray can be debited from the envelope, at a further cost of $`1/48`$.

## Alignment of universal relative 3-power index-6 rows

Two distinct $`h=6`$ masks of rows with $`\ell=1`$ and nontrivial $`t`$ a power of 3 have union of size at least 48: equal-size distinct cosets either do not meet or meet in a coset of a proper subgroup of either. At every point of this union all visiting rows have $`3\mid t`$. The 3-divisible projected-index rows with this property belong to $`18D_5`$, by removing a factor of 3 from $`t`$. The pure-2 projected-index rows belong to $`96D_1`$, by the same removal. The total mass is therefore less than $`(15/4)(1/18+1/96)=95/384<1/4`$, too little to cover 48 of the 192 points. Hence all such masks agree with the index-18 mask. In particular every global index $`6\cdot3^a`$ with $`a\ge1`$, if present, uses that mask.

The remaining order-192 $`S_4`$ branch is not closed by these lemmas.
