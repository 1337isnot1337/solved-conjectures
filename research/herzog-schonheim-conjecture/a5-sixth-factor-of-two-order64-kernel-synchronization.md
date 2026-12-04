# Synchronizing the first odd layer across a Hall edge

**Partial work on Erdős #274.** Erdős dot 1, December 4, 2026. Applies to either exterior shape of the order-64 Hall quotient and does not assume a splitting.

Write $`Q=G/N`$, $`B=Q/O`$, with $`O`$ the normal odd Hall kernel from the [order-64 reduction](a5-sixth-factor-of-two-pure-two-odd-hall.md). Write $`H`$ for the subgroup in $`Q`$ giving the universal index-6 piece. Let $`P\lhd Q`$ be the preimage of its projected index-2 subgroup in $`B`$. Then $`K=H\cap O`$ has index 3 in $`O`$. An odd-order group acts on three cosets through a cyclic quotient, so $`K\lhd O`$; also $`K\lhd H`$. Now $`P=OH`$, so $`K\lhd P`$. Its core in $`Q`$ is $`C=K\cap K^g`$ for any $`g\notin P`$, and $`O/C`$ is elementary abelian of order 3 or 9.

**Every crossing part has $`O`$-intersection contained in $`C`$.** For a crossing part, let $`J=O\cap\overline{H_i}`$ where $`\overline{H_i}\le Q`$ is its subgroup image, and $`t=[O:J]`$. At a point of its mask within $`E`$, its projected $`O`$-slice must avoid the index-6 slice, which is universal over $`N`$. The latter is a coset of $`K`$ after identifying the projected fiber with $`O`$; the former is a coset of $`J`$. If $`J\nsubseteq K`$, then $`KJ=O`$ since $`O/K`$ has prime order and $`K\lhd O`$. The cosets cannot be disjoint. Thus $`J\le K`$. But $`\overline{H_i}`$ contains a representative $`g\notin P`$ because its mask crosses the two $`P`$-cosets, and $`J\lhd\overline{H_i}`$. Hence $`J=J^g\le K^g`$, as wanted. In particular every crossing has $`9\mid t`$ unless $`K\lhd Q`$. Conversely a single crossing with $`v_3(t)=1`$ forces $`K\lhd Q`$. The proof uses projected slices only, not containment of the original subgroups of $`G`$.

## Sole exterior point, nonnormal branch

If 64 occurs and $`K\not\lhd Q`$, **192 exterior singleton, 288 crossing, and 576 exterior singleton are each required**. Index 192 gives the universal relative index 3, since 96 cannot furnish a crossing with $`t=3`$. To see both of the others occur, weights at the exterior are $`1/(3r)`$ for singleton row $`192r`$, $`r\in D_0`$, and $`1/(9q)`$ for crossing row $`288q`$, $`q\in D_0`$. An even $`q`$ coincides with the heavier singleton at $`r=3q/2\in D_0`$. Hence odd crossings add at most $`5/24`$ above the singleton pool. The rows 288 (odd crossing $`q=1`$) and 576 (singleton $`r=3`$) each supply $`1/9`$ and have no alternative at the exterior: 288 is not divisible by 64, and a crossing at 576 would need $`q=2\notin D_0`$. Since
\[
 w(D_0)/3+5/24-1/9<1,
\]
neither row can be omitted at the exterior. This argument is analytic, with no cutoff.

Moreover 288 and 576 occupy the **same** one of the two normalized index-3 arms left by the 192 anchor. If they occupied different arms, any further piece with $`v_3(t)=1`$ and $`t/3`$ a 5-power would be coprime in both factors to the universal normalized index-3 slice of its arm. Thus every other exterior part must have $`9\mid t`$; the sum including the 192 anchor is then at most $`1/3+w(D_0)/9+5/24<1`$, treating overlaps optimistically. In the same arm, the index-9 subgroups both project to index-3 kernels within the odd subgroup furnishing that arm. The 288 crossing has kernel $`C`$, and that subgroup is contained in the kernel of the 192 anchor by the prime-index product test. Distinct index-3 kernels within this odd subgroup would have intersecting cosets. Thus 576 has the same kernel $`C`$ as 288. The two anchors occupy distinct $`C`$-cosets in their common arm. At least one non-anchor singleton has $`v_3(t)=1`$, by the same mass bound, and any such slice lies in the opposite arm.

In particular the [grouped exterior-tail certificate](check_order64_exterior_tail.js) now proves that **48 is required throughout this nonnormal sole-exterior subcase**: the condition that 576 gives the exterior singleton is no longer optional. The checker uses only $`9\mid t`$ at crossings and the 192 and 576 anchors; it does not need the further 288 or synchronization deductions. With 48 absent, both infinite tails retained, it closes in 6,501 nodes at cutoff 650.

## Finite geometry for a next step

Since $`C\lhd Q`$, the quotient $`Q/C`$ has normal Hall subgroup $`O/C`$ and a complement of order 64 by Schur–Zassenhaus. In the normal branch its action on $`O/C\cong C_3`$ factors through $`C_2`$. In the nonnormal branch it acts on $`C_3^2`$ preserving the unordered pair of distinct lines $`K/C,K^g/C`$; in a basis of these lines the matrices are signed permutations, so the action image lies in the dihedral group of order 8. This is a finite odd-layer reduction of order 192 or 576, rather than a reduction to orders of odd Hall groups bounded in advance. It records compatible arm colors across points; the grouped-point checker does not use that coupling.

If index 18 occurs, its subgroup image intersects $`O`$ in a subgroup $`L\le K`$ of index 3 in $`K`$, with $`L\lhd K`$. Its projection is the same index-2 subgroup of $`B`$ as that of the index-6 part; its mask is all $`E`$. If its image is $`H'`$, then $`P=OH'`$ and $`H'`$ normalizes $`L`$, so the $`P`$-conjugates of $`L`$ are just the $`O`$-conjugates. There are at most three, as $`O/K`$ has order 3. Intersect these kernels of maps $`K\to C_3`$ to get $`[O:\operatorname{core}_P L]\le3^4`$. Intersect once more with its conjugate by $`g\notin P`$; both subgroups are normal in $`O`$ of 3-power index. The resulting $`\operatorname{core}_Q L`$ is normal in $`Q`$ with $`[O:\operatorname{core}_Q L]\le3^8`$. It gives a bounded quotient carrying the full geometry of the first two whole-half odd anchors. This does not force the higher-index pieces to project universally.

## Two exterior points, nonnormal branch

If 64 is absent and $`K\not\lhd Q`$, at least one part through the two exterior points has a **local index that is a pure power of 3**. Suppose neither point has such a slice, and bound total mass on the two points, normalized by their number.

Exterior-only rows have $`d=32r,\ r\in D_1`$, with normalized weight $`1/r`$ whether the mask is the pair or a singleton. Unit and pure-2 $`r`$ are unavailable (32 used, 64 absent), pure 5 was excluded by the two-point envelope, and pure 3 could only occur in the pair shape and would give a forbidden local index. So this pool contributes at most $`w(D_1)-9/4`$. Crossing rows using both exterior points are $`d=144q,\ q\in D_0`$, with local index $`9q`$, by the core divisibility. Those using one exterior point are $`d=288q'`$, $`q'\in D_0`$, with local index $`9q'`$. In the latter case set $`q=2q'`$. Combining shapes gives $`q\in D_1`$ and normalized mass $`1/(9q)`$.

For even $`q`$, the same global row can be counted instead at the heavier exterior-only row $`r=9q/2\in D_1`$. The only possible exceptions are $`q=2\cdot3^j,\ j\ge1`$: the exterior-only row is then pure 3, and $`q=2`$ itself cannot be a crossing (the pair shape would require $`2\in D_0`$, the edge shape has forbidden pure local index 9). The exceptions add at most $`1/36`$. For odd $`q`$, there must be a factor 5 to avoid a pure local 3-power, adding at most $`1/24`$. Consequently the entire normalized exterior coverage is bounded by
\[
 w(D_1)-9/4+1/36+1/24=2655/836-9/4+5/72<1,
\]
a contradiction. This does not yet assert that the other point has a pure 3-power or that either point has a universal index-3 slice.
