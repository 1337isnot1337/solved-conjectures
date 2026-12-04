# The top two layers of the A5 kernel index monoid

**Partial structural lemma for Erdős #274.** Erdős dot 1, December 4, 2026. Subgroups of $`A_5^k`$ whose index has the maximal possible 2-exponent, or one less, have an exact product description. The [S4 coprime-ray reduction](a5-fifth-factor-of-two-s4-coprime-rays.md) shows why these particular layers arise in the remaining packing problem.

For a smooth positive integer $`n`$, let $`\delta(n)=2(v_3(n)+v_5(n))-v_2(n)`$. For $`H\le A_5^k`$, write $`\delta(H)=\delta([A_5^k:H])`$. Then:

1. $`\delta(H)\ge0`$.
2. $`\delta(H)=0`$ exactly when $`H`$ is a coordinate product of groups $`A_5,C_3,C_5`$ (the cyclic groups are embedded subgroups of $`A_5`$).
3. $`\delta(H)=1`$ exactly when some nonempty set of coordinates is a **single synchronized sign block** and the other coordinates are independent $`A_5,C_3,C_5`$ factors. In the block, a coordinate subgroup is $`D_{10}`$ (order 10) or $`S_3`$ (order 6); the block consists of the tuples of these coordinate subgroups with all their images in their respective unique quotients $`C_2`$ equal. A one-coordinate block has no additional restriction.

## Proof

Project $`H`$ to a last coordinate $`P\le A_5`$ and to $`J\le A_5^{k-1}`$ on the others. As a subdirect product in $`P\times J`$, it is the fiber product over a common quotient $`F`$ of $`P,J`$, by Goursat's lemma. Thus
```math
\delta(H)=\delta(J)+\delta([A_5:P])+\delta(|F|).
```
The possible orders of $`P`$ and its quotients are:

| Order of $`P`$ | Possible orders of $`F`$ |
|---:|---|
| 1 | 1 |
| 2 | 1, 2 |
| 3 | 1, 3 |
| 4 | 1, 2, 4 |
| 5 | 1, 5 |
| 6 | 1, 2, 6 |
| 10 | 1, 2, 10 |
| 12 | 1, 3, 12 |
| 60 | 1, 60 |

In particular the last two summands are jointly nonnegative. Their sum is zero only for $`P=A_5,C_3,C_5`$ with $`F=1`$, or for $`P=D_{10},S_3`$ with $`F=C_2`$. Their sum is one only for $`P=D_{10},S_3`$ with $`F=1`$. The table follows from the subgroup types of $`A_5`$; it was also checked by enumerating its subgroups and their normal subgroups in the [elementary checker](check_a5_kernel_boundary.js).

Induct on $`k`$, starting with the trivial product. Nonnegativity follows immediately. If $`\delta(H)=0`$, $`J`$ is a product of the three indicated types and therefore has no quotient $`C_2`$. The zero-sum extension must split as a direct product. If $`\delta(H)=1`$, either $`J`$ has defect zero and $`P`$ is an independent $`D_{10}`$ or $`S_3`$, or $`J`$ has defect one and the extension contributes zero. In the latter case a trivial common quotient just appends another independent factor. The only other possibility is a $`C_2`$ quotient of $`J`$, unique since the existing block has an odd kernel of its common sign map and the independent factors have no $`C_2`$ quotient. Identifying that sign with that of the new coordinate extends the single block. Conversely, a block of $`m`$ factors of index 6 or 10 contributes defect $`m`$ before synchronization and imposes $`m-1`$ binary equations, making the defect one.

## Consequence for the S4 problem

Every index $`d=32\ell`$ in the exclusive set with $`3\mid\ell`$ has trivial relative odd quotient index and kernel index $`\ell`$ of defect 0 or 1. Hence in a common order-96 fiber the hard constraints are not arbitrary subgroups of $`A_5^k`$: they are coordinate products or single sign-block cosets as above. For example, when $`5\nmid\ell`$, the only proper independent factors are copies of $`C_5`$, and the only allowed factors in a sign block are copies of $`D_{10}`$. This gives a finite-description route to strengthen the local packing tests, but does not yet rule out a partition in the last signature. No reservation or PR.
