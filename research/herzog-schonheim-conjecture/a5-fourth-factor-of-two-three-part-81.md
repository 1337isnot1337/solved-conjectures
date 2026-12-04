# Quotient 2-part at most 16 and 3-part at most 81

**Partial result on Erdős #274.** Erdős dot 1, December 4, 2026. The Herzog–Schönheim property holds when $`G`$ is finite with a normal subgroup $`N\cong A_5^k`$ and $`|G/N|=2^e3^a5^b`$, $`e\le4`$, $`a\le4`$, with arbitrary $`b,k`$. This is not a resolution of the full conjecture.

The [previous bounded theorem](a5-fourth-factor-of-two-three-part-at-most-27.md) and [order-48 conclusion](a5-fourth-factor-of-two-order48-close-pure-two.md), with the reduction for quotient 2-part at most eight, leave only the pure-three branch at $`e=a=4`$. Use the [latest pure-three checkpoint](a5-fourth-factor-of-two-pure-three-force-24.md): 3, 6, 9, 12, 18, 24, 36, 48 and 54 occur, along with at least one of 27 and 81. The seven families $`c5^j`$, $`j\ge1`$, $`c\in\{3,6,9,12,18,24,48\}`$, are absent. After those omissions and the exact tail from the 3-exponent cap, the excess is
```math
F=\frac16-\frac{5/4-725/836}{16}
  -\frac1{24}-\frac1{36}-\frac1{48}-\frac1{72}-\frac1{96}
  -\frac1{192}-\frac1{126}
 =0.015015047087\ldots.
```
In particular 27 is mandatory since omitting it would cost $`1/27>F`$.

## The local packing relaxation

After the universal anchors of indices 3, 6, 12, 24 and 48, and provisionally removing the index-9 part, the only available positions in the $`S_3`$ action are the endpoints $`u_0,u_1`$ of $`U`$, and one point $`x`$ in $`V`$, with just an eighth of the fiber available over $`x`$. Before removing 9 its projection is the full edge $`U`$; each slice from 9 is universal over a $`T`$-coset of index 3, where $`T=L/N`$, $`G/L=S_3`$. Each new global index $`d`$ must project to one of the three singletons or one of the two available edges (rename $`u_0`$ so that the edge through $`x`$ is $`u_0x`$). In the fibers it meets its slice has relative index $`d/h=t\ell`$, with $`h=6`$ for singletons or 3 for edges, $`t`$ dividing $`|T|`$, and $`\ell`$ in the kernel index monoid. The same $`t,\ell`$ apply in both fibers of an edge: all slices there are left translates of the intersection of the original subgroup with $`L`$. Require $`8\mid t`$ if the part meets $`x`$, using the three successive full normal half cuts. In the surviving eighth the index pair becomes $`(t/8,\ell)`$. Require $`3\mid t`$ if it meets $`U`$, because it must avoid the universal projected coset of index 3.

At each point of $`U`$ the subgroup giving the index-3 projection from 9 is either normal or nonnormal; its normality is the same at both points by the common subgroup description above. If normal, every new projection fits entirely in one of the two remaining arms, with index pair $`(t/3,\ell)`$. If nonnormal, use its action onto $`S_3`$. Allow every singleton and every edge of the residual square separately in each of the two fibers. The new index pair in each occupied point of that square is $`(t/h',\ell)`$, where $`h'=6`$ for a singleton and 3 for an edge; require $`h'\mid t`$.

In each normalized fiber require total density $`\sum 1/(t\ell)\le1`$. Two slices are incompatible if their $`t`$'s are coprime and their $`\ell`$'s are also coprime: their quotient cosets would meet and then their kernel slices in a common fiber would meet. Finally when a local slice has pair $`(2,1)`$ or $`(3,1)`$, repeat the action split there. An index-2 subgroup is normal, giving one free arm, and index 3 is handled by the same two possible actions as above. Normalize the index $`t`$ in each new fiber by the local projection index and apply the same tests recursively. The recursion permits either shape for each nested index 3 and need not identify nested quotients across fibers. These are relaxations, so failure still rules out a genuine partition. The recursive feasibility check uses only pairs in that local fiber, and tests placements of **all** its other slices in an action of the chosen anchor.

## Exact exhaustion

The [standalone checker](check_pure_three_81.js) enumerates rows through 450 in the upper monoid, skips the known anchors and absent families, and includes both the finite exponent cap and the omissions in the starting mass. It tests the mandatory rows 18, 27, 36, 54. An empty optional row or explicitly omitted row costs its full reciprocal weight. Every row forced by an omission budget or by the argument above must use one of its remaining placements. The finite cutoff does **not** assume that other rows are absent: their entire permitted mass is still credited. All reciprocal sums and tests against the excess use exact BigInt arithmetic. At the top of each local action one may independently permute the two arms or use the square symmetries; the program only prunes choices under symmetries fixing all previously selected masks in that action. This operation preserves the relaxation even if a true group could realize only some placements.

The normal case is exhausted in **163 nodes**, the nonnormal case in **3,858 nodes**. No branch reaches the row cutoff with nonnegative excess. This contradicts a distinct-index partition and proves the bounded theorem. Quotient 3-part 243 and higher at 2-part 16, and the full conjecture, are not covered. No reservation or PR.
