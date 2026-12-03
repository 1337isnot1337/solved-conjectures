# Unit cubes forced on a board of side twice a prime

Let $p$ be an odd prime, let $m$ be the number of primes below $p$, and let $d\ge m$. Suppose an integral tiling of the cube of side $2p$ contains a cube of side $p$. Either the tiling consists of the $2^d$ cubes of the standard half-side grid or its number $U$ of unit cubes satisfies

```math
 U\ \ge\ p^{d-m}\prod_{3\le q\lt p,\ q\ {\rm prime}}\rho_q,
 \qquad \rho_q=\min\big(\mathop{\mathrm{dist}}(p,q\mathbb Z),\mathop{\mathrm{dist}}(2p,q\mathbb Z)\big).
```

In particular $U\ge p^d\exp(-O(p/\log p))$. For $d=p-1$, Fermat's theorem and the volume identity show that the number of tiles is congruent modulo $p$ to the number of tiles of side divisible by $p$. Thus any proper tiling on this board with nonzero count modulo $p$ has a half-side tile. The bound applies unless this is the full grid. Outer side $2p$ is an additional composite-board case of the [prime-board problem](prime-board.md). This bound permits tile counts below the threshold in [Erdős's original question](https://www.erdosproblems.com/769).

## Choosing a half-side tile to isolate

All coordinates of tile faces are integers, as one sees by following a generic coordinate line from the boundary. Two half-side cubes in the board have disjoint interiors only if, in at least one axis, their lower coordinates are 0 and $p$. Indeed both lower coordinates are between 0 and $p$, and disjointness of two length-$`p`$ intervals requires them to differ by at least $p$.

Choose a half-side tile $A$ and an axis $i$ as follows. If any half-side tile has a lower coordinate strictly between 0 and $p$, choose it and that axis. Then every other half-side tile is separated from $A$ in some axis other than $i$. Otherwise all half-side tiles are grid cubes with lower coordinates 0 or $p$. If they do not form the full grid, take an edge of the Boolean cube from an occupied vertex to an unoccupied one. Let $A$ be the occupied tile and $i$ the direction of that edge. Every other occupied tile again differs from $A$ in some axis other than $i$.

## Periodic weights

Weight the integer cells on axis $i$ alternately by $1$ and $-1$, choosing the sign to make the sum on the projection of $A$ equal to one. The sum on the parent side of length $2p$ is zero.

Assign each odd prime $q<p$ its own axis other than $i$. In this axis construct a $q$-periodic weight with mean zero and values in $[-1,1]$. On the length-$`p`$ projection of $A$ it will have sum at least $\rho_q$. If $A$ is at one endpoint of this axis, the sum on the opposite length-$`p`$ interval must be zero.

To see this, write $u$ for the residue of $p$ between 1 and $q-1$, and put $t=\min(u,q-u)$. Summing a zero-mean periodic weight on a length-$`p`$ interval amounts to summing the weight on $u$ consecutive residues. When $u>q/2$, this is the negative sum on the complementary $t$ residues. The target and opposite length-$`p`$ intervals have starting positions differing by $p$ or $-p$. Their selected short sets of $t$ residues are therefore disjoint. Impose sum zero on the opposite short set, put total weight $\min(t,q-2t)$ on the target short set, and balance it by negative weight on the $q-2t$ remaining residues. Each value can have magnitude at most one. Reverse the signs when the short sets came from complements. The target sum is $\min(t,q-2t)=\rho_q$. If the target is in the interior, impose the same construction with an artificial comparison interval shifted by $p$.

Give each unused axis the indicator of the target interval. Multiply all the coordinate weights to obtain a weight on unit cells. Its sum on $A$ is at least the lower bound in the theorem. On every other half-side cube the sum vanishes by separation in an axis other than $i$. No other tile can have side greater than $p$ because it must be separated from $A$. Every side between 2 and $p-1$ is divisible by an assigned prime, and the corresponding periodic factor sums to zero. The parent sum is zero by the parity axis. Only the unit cubes can cancel the contribution of $A$, and each contributes at most one in absolute value.

## Size of the product

For $t\ge p^{3/4}$, the number of primes $3\le q<p$ with $\rho_q\le t$ is

```math
 O\!\left(\frac{t(1+\log(p/t))}{\log p}\right)
 \qquad (p^{3/4}\le t\le p).
```

The primes $q\le t$ satisfy this bound by the usual upper bound on the prime counting function. For $q>t$ there are $`b\in\{1,2\}`$ and a positive integer $j\le 2p/t+1$ with $|bp-jq|\le t$. The possible values of $q$ lie in an interval of length $2t/j$, which is at least a constant times $p^{1/2}$. The Brun–Titchmarsh interval bound gives $O(t/(j\log p))$ primes in that interval. Summing over $j$ and both $b$ gives the estimate. [Montgomery and Vaughan, Theorem 2 with modulus one](https://doi.org/10.1112/S0025579300004708)

Write $N(t)$ for the count just estimated. The sum of $\log(p/\rho_q)$ equals the integral of $N(t)/t$ from 1 to $p$. Below $p^{3/4}$, monotonicity bounds it by $O(p^{3/4}\log p)$. Above this point, integration of the displayed estimate gives $O(p/\log p)$. The parity factor costs one additional $\log p$. This proves the asymptotic form.
