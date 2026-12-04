# Synchronize the degree-three index-9 action across the two top fibers

**Partial work for Erdős #274.** Erdős dot 1, December 4, 2026. This is an exact necessary mask constraint for the nonnormal degree-three action in the remaining pure-three cases. It also yields two additional restrictions on a bridge from the $`A_4`$ exterior in order 576.

Let $`Q=G/N`$ and let $`T`$ be the kernel of the top $`S_3`$ action. Translate the universal index-9 part to a subgroup $`K`$ of $`Q`$; its top image is the order-two subgroup underlying $`U`$. Write $`D=K\cap T`$, an index-three subgroup of $`T`$, and $`D_0=\mathrm{core}_T(D)`$. Then $`D_0\lhd TK`$ since $`K`$ normalizes $`D`$ and $`T`$. In the nonnormal case $`T/D_0\cong S_3`$, and $`(TK)/D_0`$ extends it by $`C_2`$. This extension is a direct product: $`S_3`$ is centerless and all its automorphisms are inner, so the centralizer of the normal $`S_3`$ maps bijectively to the quotient $`C_2`$. The subgroup $`K/D_0`$ is $`A\times C_2`$ for an order-two subgroup $`A\le S_3`$, since its other element over the outer factor normalizes $`A`$ and $`N_{S_3}(A)=A`$.

Consider a remaining row whose top projection is the entire edge $`U`$. Its image in $`S_3\times C_2`$ is a left coset of a subgroup surjecting onto $`C_2`$, disjoint from $`A\times C_2`$. At either top point its lower mask is thus a coset of the *same* right subgroup $`L\le S_3`$. Its size is one or two (a three-point coset of $`C_3`$ cannot avoid $`A`$).
 
* If $`|L|=2`$, a lift $`(x,1)`$ of the nonidentity outer element normalizes $`L`$ and therefore has $`x\in L`$. The two lower masks are exactly the same two-point edge in common $`S_3`$ coordinates.
* If $`|L|=1`$, that lift has $`x^2=1`$. The two singleton positions are equal or have opposite parities. Distinct singleton positions of the same parity are impossible.

This uses that $`K`$ is universal over $`N`$ and over its action core: projected intersection with $`K/D_0`$ would give intersection with the actual index-9 row. Permutations of the free square preserving the parity bipartition preserve these tests when applied simultaneously to the two lower fibers. Independent permutations of the two lower fibers are no longer used after this synchronization.

## Bridge from the order-576 exterior

For the [order-576 $`A_4`$ exterior](a5-sixth-factor-of-two-pure-three-order576-force192.md), let $`\phi:T\to S_3`$ or $`C_3`$ be the lower index-three action, and use $`O`$ for the odd radical. The exterior is a coset of $`H`$ with $`H/O=A_4`$. For a bridge from that exterior to $`U`$, its right $`T`$-subgroup $`S`$ is contained in $`H`$. Its image in the lower action is the same subgroup $`\phi(S)`$ at both of its top points (the slice cosets are left translates). The sign of $`\phi`$ on $`H`$ is trivial, since $`O`$ is odd and $`A_4`$ has no index-two subgroup. Moreover $`\phi(H)`$ has order divisible by 3 because $`[T:H]=8`$. Thus $`\phi(H)`$ is cyclic order three, and a bridge must have trivial $`\phi(S)`$: a full coset of this cyclic subgroup at $`U`$ intersects the forbidden mask of 9. Its lower $`U`$ mask is a singleton.

There are two cases for the action on the odd normal subgroup:
 
* If $`\phi(O)=1`$, the map on $`H/O=A_4`$ is its quotient by the Klein four. A bridge's exterior projected subgroup lies in this Klein four; in particular its projected index in $`A_4`$ cannot be four, whose subgroup would have order three.
* If $`\phi(O)=C_3`$, then $`S\cap O`$ lies in the index-three kernel of $`\phi|_O`$. Therefore the bridge's relative odd index in $`O`$ is divisible by 3.

These restrictions are independent of whether the action at $`U`$ is the normal or nonnormal type. They are necessary conditions, not assumptions about a split extension by the entire odd subgroup.
