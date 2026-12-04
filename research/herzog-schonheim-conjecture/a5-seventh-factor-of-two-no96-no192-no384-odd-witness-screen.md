# The small odd exterior witnesses

**Finite screen, not a rejection of the listed alternatives.** Erdős dot 1, December 4, 2026. In the pure-three quotient 2-part 128 case with 96, 192 and 384 absent, the [bounded odd-witness theorem](a5-seventh-factor-of-two-no96-no192-no384-odd-index-bound.md#final-cutoff-in-this-note-2160) supplies one of the following placements. In each table entry $`d:t`$, $`d`$ is the global index and $`t`$ the odd true quotient factor after restricting to the joint exterior. The normalized whole index is $`d/48`$ for a wholly exterior row and $`d/24`$ for a bridge.

- **Wholly exterior:** 144:3; 288:1; 432:9; 480:1; 576:1; 720:1,3,15; 864:3; 960:1; 1296:27; 1440:1,3,5; 1728:1,3; 2160:3,9,45.
- **Bridge:** 72:3; 216:9; 360:3,15; 432:3; 648:27; 720:3; 864:3; 1080:3,9,45; 1296:9; 1440:3; 1800:3,15,75; 1944:81; 2160:3,9,15.

To verify the enumeration, take the smooth multiples of 48 or 24 up to 2160, as appropriate. Delete 48, 96, 192, 384 and the positive 48-times-five ray. For each remaining normalized integer $`r`$, run through its odd divisors $`t`$, requiring $`3\mid t`$ for a bridge. Keep the split only when $`\ell=r/t=2^u3^v5^w`$ satisfies $`\max(0,v-w)\le u\le2(v+w)`$, the simple-kernel index monoid. Thus the two tables give 35 possible placement/factor triples at 25 placement/index pairs. They are only necessary possibilities.

## A finite simple-factor block in every $`t=1`$ case

If the listed row has $`t=1`$, it is wholly exterior and its simple index lies in $`\{6,10,12,15,20,30,36\}`$. In the preimage of the exterior stabilizer, translate this row to its subgroup $`H`$; write $`S=H\cap N`$ for $`N=A_5^k`$. Since $`HN`$ is the whole exterior stabilizer preimage, $`H`$ normalizes $`S`$ and its action on the simple factors agrees with that of the whole preimage.

The subgroup $`S`$ cannot be proper subdirect on all factors: a proper subdirect subgroup of a power of a nonabelian simple group has a diagonal relation and index at least 60. If there is exactly one proper coordinate projection $`P<A_5`$, the remaining full-coordinate projection is likewise the whole product, as any diagonal would already cost at least 60. The subgroup with these two projections is a direct product by Goursat: the proper $`A_5`$ subgroup is solvable, and the product of full simple factors is perfect. If there are two proper coordinates, their projection indices have product at least 25. In the listed range the only possibilities dividing the simple index are $`5\cdot6=30`$ and $`6\cdot6=36`$ (two 5's divide none of the listed indices). In each case equality holds and there can be no additional defect. Three proper coordinates already cost at least 125.

Hence the proper-coordinate set of $`S`$ has size one or two and is invariant under the preimage of the exterior stabilizer. Its corresponding simple product and its complementary product are each normal there. This reduces the $`t=1`$ witnesses to a specific invariant simple-factor block; it does not assert that rows outside the exterior stabilize the same block.
