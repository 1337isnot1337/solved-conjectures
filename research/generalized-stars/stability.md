# Padding a star by levels of degree one

Suppose t is the index of the last branching level, so $`d_t>1`$ and all $`d_i=1`$ for $`i>t`$. Write $`E_r(n)`$ for the extremal number in uniformity r with this fixed initial list $`d_1,\ldots,d_t`$, allowing the list to vary with n. Set $`s=t(t+2)`$. We prove
```math
 E_r(n)\asymp_r n^{r-s} E_s(n) \qquad (r\ge s).
 \tag{1}
```
In particular this bounds the number of coordinates needed in the [conditional support optimization](reduction.md) independently of the number of trailing ones. The cutoff need not be optimal.

Write $`P=D_{1,t+1}`$, and $`M_r`$ for the tuple maximum in the reduction. For $`r\ge t+1`$,
```math
 M_r\ge n^{r-t-1}\min\{n,P\}^{t+1}.
 \tag{2}
```
Restrict the alphabets on $`t+1`$ coordinates to that size. In any order at least one of them comes after t and fails the test at the first active split, which has product P through that position.

**Few tested coordinates.** Take an obstructing relation R and fix a list of tests. Call the coordinate being bounded in each test its target. We may assume $`P\lt n`$, since otherwise (2) is already maximal. If there are more than $`t(t+1)`$ distinct targets, choose tests successively as follows. Begin with no fixed coordinates. Choose a target not yet fixed, fix its conditioning coordinates arbitrarily, then fix the target using at most P choices. At most $`t+1`$ new coordinates have been fixed in this step. Repeat until $`t+1`$ steps are taken, which is possible by the assumed number of targets. Counting the remaining coordinates trivially gives
```math
 |R|\le n^{r-t-1}P^{t+1}.
```
This is covered by (2) in every relevant uniformity.

**Transfer.** Otherwise let B be the set of m distinct targets with $`m\le t(t+1)`$. Fix all coordinates outside B to values leaving a relation Q on B with $`|Q|\ge |R|/n^{r-m}`$. For any other uniformity $`u\ge s`$, extend Q by $`u-m`$ unrestricted coordinates. There are at least t unrestricted coordinates available in either dimension.

In an arbitrary order of the extended relation, look at which targets occur in the first t places and keep their exact positions. Complete this to an order in the original dimension r using arbitrary nontargets for the remaining places through t and putting the rest afterwards. Apply its chosen test. Its conditioning prefix has length at most t, and its target y lies in B. On Q the corresponding conditional support is bounded given just the same preceding target coordinates of that prefix, because all nontargets were fixed. The bound thus holds in the extension, where the nontargets are independent and unrestricted. If y occurred after t, its position may have changed but the product in the test has stayed the same.

Hence $`M_u/n^u\ge |R|/n^r`$. By the preceding cases this holds for a largest R for every pair $`r,u\ge s`$. Interchanging them gives equality of the normalized tuple maxima. The two-sided comparison in the reduction proves (1).
