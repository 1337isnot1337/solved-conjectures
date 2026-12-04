# Synchronizing the first odd layer across a Hall edge

**Partial work on Erdős #274.** Erdős dot 1, December 4, 2026. Applies to either exterior shape of the order-64 Hall quotient and does not assume a splitting.

Write $`Q=G/N`$, $`B=Q/O`$, with $`O`$ the normal odd Hall kernel from the [order-64 reduction](a5-sixth-factor-of-two-pure-two-odd-hall.md). Write $`H`$ for the subgroup in $`Q`$ giving the universal index-6 piece. Let $`P\lhd Q`$ be the preimage of its projected index-2 subgroup in $`B`$. Then $`K=H\cap O`$ has index 3 in $`O`$. An odd-order group acts on three cosets through a cyclic quotient, so $`K\lhd O`$; also $`K\lhd H`$. Now $`P=OH`$, so $`K\lhd P`$. Its core in $`Q`$ is $`C=K\cap K^g`$ for any $`g\notin P`$, and $`O/C`$ is elementary abelian of order 3 or 9.

**Every crossing part has $`O`$-intersection contained in $`C`$.** For a crossing part, let $`J=O\cap\overline{H_i}`$ where $`\overline{H_i}\le Q`$ is its subgroup image, and $`t=[O:J]`$. At a point of its mask within $`E`$, its projected $`O`$-slice must avoid the index-6 slice, which is universal over $`N`$. The latter is a coset of $`K`$ after identifying the projected fiber with $`O`$; the former is a coset of $`J`$. If $`J\nsubseteq K`$, then $`KJ=O`$ since $`O/K`$ has prime order and $`K\lhd O`$. The cosets cannot be disjoint. Thus $`J\le K`$. But $`\overline{H_i}`$ contains a representative $`g\notin P`$ because its mask crosses the two $`P`$-cosets, and $`J\lhd\overline{H_i}`$. Hence $`J=J^g\le K^g`$, as wanted. In particular every crossing has $`9\mid t`$ unless $`K\lhd Q`$. Conversely a single crossing with $`v_3(t)=1`$ forces $`K\lhd Q`$. The proof uses projected slices only, not containment of the original subgroups of $`G`$.

## Sole exterior point, nonnormal branch

If 64 occurs and $`K\not\lhd Q`$, [the exterior index-3 anchor](a5-sixth-factor-of-two-order64-exterior-anchors.md) has to be the exterior singleton of global index 192, since 96 cannot furnish a crossing with $`t=3`$. In fact there must also be a local index 9, either the singleton at global index 576 or the crossing at global index 288.

To prove this, the local weights at the exterior are at most $`1/(3r)`$ at singleton row $`192r`$, $`r\in D_0\setminus\{1\}`$, and $`1/(9q)`$ at crossing row $`288q`$, $`q\in D_0`$. For even $`q`$, the latter row is already counted at $`r=3q/2`$, dominating the crossing weight. Odd crossings contribute at most $`5/24`$. If local index 9 is forbidden, subtract $`1/9`$ for each of the singleton $`r=3`$ and odd crossing $`q=1`$; the overlapping even crossing $`q=2`$ does not actually lie in $`D_0`$, so it cannot replace the singleton. Even allowing a conservative $`1/18`$ replacement, the result is
\[
 (w(D_0)-1)/3+5/24-2/9+1/18<2/3.
\]
The $`2/3`$ mass left after the anchor 192 therefore cannot be filled. If 288 supplies the required crossing with $`t=9,\ell=1`$, its $`O`$-intersection is exactly $`C`$. The $`O`$-intersection of the exterior anchor 192 must then contain $`C`$, or the two slices would intersect at the exterior, again by the prime-index product test.
