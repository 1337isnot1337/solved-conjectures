# The exact sparse relation space seen by one arc of conjugates

Let $`P`$ be the minimal polynomial of a reciprocal algebraic unit with $`M(P)\le B`$. Assume it is reduced, meaning two distinct conjugates never differ by multiplication by a root of unity. Write $`n=\deg P`$. For any fixed open disk centered on the unit circle of radius $`0<r\le1/4`$, and all sufficiently large $`n`$ depending only on $`B,r`$, the following holds. Choose any set $`E`$ of at most $`c r n`$ distinct integer exponents, with no bound on their absolute values. Then
```math
 \left\{(c_e)\in\mathbb C^E:
       \sum_{e\in E}c_e z^e=0\ \text{at every conjugate in the disk}\right\}
 =
 \left\{(c_e)\in\mathbb C^E:
       \sum_{e\in E}c_e z^e=0\ \text{at every conjugate}\right\}.
 \tag{1}
```
Here $`c>0`$ is absolute, and the degree threshold is independent of the center and of $`E`$. The same assertion holds for all roots with argument in an arc of length $`r`$ in turns. The global space has a basis over the rationals, found by taking the remainders of the monomials modulo $`P`$. Thus any exact complex relation on one such disk already gives a rational relation with the same allowed support. Indeed the original complex polynomial itself vanishes globally. This identifies the precise restriction on a proposed sparse local relation; its existence at exponent width $`O(n)`$ for a general sequence tending to one is open. [Gap from local relations of bounded width](a-linear-degree-multiple-from-the-roots-on-one-short-arc.md).

## Root counts in each Galois block

Use the high-degree [independent alternating actions on the minimal blocks](independent-alternating-actions-on-all-blocks.md). There are $`t`$ blocks of $`b`$ reciprocal pairs each, with $`n=2bt`$ and $`t\ll_B(\log(3n))^{212}`$. In the independent-sign case, use the full $`2b`$-root set of each block. In the coherent-sign case, use its two natural $`b`$-root halves separately. In either case these root sets partition the full set and the Galois group permutes them transitively. Call one such set $`T`$ and put $`m=|T|`$. We first prove that a disk as above contains at least $`c_0 r m`$ of its roots uniformly over all $`T`$.

Write $`L=\log M(P)`$ and $`\Delta_T=\prod_{z\ne z'\in T}(z-z')`$, where the ordered-pair product determines its sign. The product of $`\Delta_T`$ over the partition is a nonzero rational integer. Hadamard's inequality on the ordinary Vandermonde gives
```math
 \log|\Delta_T|\le m\log m+2(m-1)\sum_{z\in T}\log^+|z|.
```
Bounding every other factor therefore gives $`-\log|\Delta_T|\le n\log n+2nL`$. Reflect into the disk by setting $`w=z/\max(1,|z|)^2`$, and set $`\rho=e^{-1/n}`$. The scalar inequalities
```math
 |z-z'|\le\max(1,|z|)\max(1,|z'|)|1-w\overline{w'}|,
 \qquad |1-u|\le e^{1/n}|1-\rho u|\quad (|u|\le1)
```
follow by squaring, treating the inside and outside cases separately for the first one. Expanding the logarithm after damping yields
```math
 \sum_{k\ge1}\frac{\rho^k}{k}\left|\sum_{z\in T}w^k\right|^2
 =-\sum_{z,z'\in T}\log|1-\rho w\overline{w'}|
 \ll_B n\log(2n).
 \tag{2}
```
Indeed the $`m`$ diagonal terms are at most $`m\log(1/(1-\rho))`$, the off-diagonal terms are at most $`-\log|\Delta_T|+2(m-1)L+m^2/n`$.

For a subarc $`I`$ of length $`s\le1/4`$ in turns, place a smooth bump $`0\le\psi\le1`$ in it, scaled from a fixed smooth bump of integral greater than zero. Its constant Fourier coefficient is $`\asymp s`$ and $`|\widehat\psi(k)|\ll s(1+|k|s)^{-3}`$. In particular $`\sum_{k\ge1}k|\widehat\psi(k)|^2\ll1`$ and $`\sum_{k\ge1}k|\widehat\psi(k)|\ll1/s`$. Writing $`u=z/|z|`$ gives $`|u^k-w^k|\le k|\log|z||`$. Since the product has unit norm, $`\sum_{z\in T}|\log|z||\le2L`$. Replacing $`u^k`$ by $`\rho^{k/2}w^k`$ therefore costs at most $`(2L+m/(2n))k`$ in the power sum. Cauchy–Schwarz in (2) now gives
```math
 \#\{z\in T:\arg z/(2\pi)\in I\}
 \ \ge\ c_1 m s-C_B\left(\sqrt{n\log(2n)}+1/s\right).
 \tag{3}
```
Angles are taken modulo one. For a disk, apply (3) on an arc of length $`c_2r`$ centered at its direction and discard roots with $`|\log|z||>r/4`$; there are at most $`8L/r`$ such roots in total. Those retained are indeed in the disk by the triangle inequality, for absolute $`c_2`$ sufficiently small. Since $`m\ge b=n/(2t)`$, (3) proves the asserted lower bound. It also allows shrinking radii whenever $`b r\ge C_B(\sqrt{n\log(2n)}+1/r)`$ with sufficiently large $`C_B`$.

## A basis that fits into the disk

Let the row indexed by a root $`z`$ be $`(z^e)_{e\in E}`$ and write $`s`$ for the global row rank. For the next argument the number of exponents need not be bounded provided this rank obeys the stated bounds. Vanishing of minors is invariant under Galois, so conjugation preserves the vector matroid on the rows. The Galois average of the indicator of any basis is the constant vector with entries $`s/n`$, by transitivity. Consequently for every set of roots $`A`$,
```math
 (s/n)|A|\le\mathop{\mathrm{rank}}_{\mathrm{rows}}(A).
```

Assume $`s\le n/2`$ and put $`h=\lceil s/t\rceil`$. A second matroid allows at most one root of each reciprocal pair and at most $`h`$ roots in each block. It is the direct sum over blocks of truncated partition matroids. Within a block its rank on a subset is the minimum of $`h`$ and the number of represented pairs. Both quantities are at least $`(s/n)`$ times the subset size, because each pair has size two and the block size is $`n/t`$. Applying the two rank inequalities on complementary subsets, Edmonds' matroid intersection theorem gives a common independent set of size $`s`$. It is a global row basis using distinct pairs and at most $`h`$ labels in any block. [Edmonds, *Matroid Intersection*](https://www.sciencedirect.com/science/article/pii/S0167506008708173).

Suppose $`h\le b-2`$. In a block with independent signs, if the disk hits at least $`h`$ distinct reciprocal pairs, inject the selected labels into those pairs. In a block with coherent signs, if each oriented half has at least $`h`$ roots in the disk, send each selected root to a root of its own half there, using distinct target labels. This is possible greedily because fewer than $`h`$ labels have been used at any preceding step. In either case at least two positions are free when completing to a permutation of even sign. In the independent-sign case prescribe the needed root exchanges on the occupied labels and achieve even sign-change parity at an unused label. The signed action contains these maps independently on all blocks. In the coherent case the lifts of the blockwise alternatings may be taken with no orientation changes: modulo the kernel of signs the block-constant sign pattern gives a homomorphism from the perfect product of alternating groups to an abelian group and hence is trivial. This explains why orientations can be prescribed simultaneously in the coherent case.

The conjugated basis still has rank $`s`$ and is now entirely inside the disk, proving (1). The preliminary root bound gives all the required counts whenever $`s\le c r n`$ for an absolute sufficiently small $`c`$ and large $`n`$. In the independent case count each pair at most twice. The proof works for a shrinking disk under the stated sufficient condition after decreasing $`c`$. It controls the exact nullspace; a bound on the condition number of its row matrix would require additional estimates.

## Zero counts for arbitrary subsets

There is also an exact restriction without any angular hypothesis. Suppose a complex Laurent polynomial $`Q`$ has at most $`k\le b-2`$ terms, with arbitrary exponents. In the coherent case each natural half is either entirely zero for $`Q`$ or contains at most $`k-1`$ of its zeros. In the independent-sign case each full block is either entirely zero or its zeros occupy at most $`k-1`$ reciprocal pairs.

Indeed inside one half the alternating group sends any ordered list of at most $`k`$ labels to any other. A basis of its rows has size at most $`k`$. If at least $`k`$ of its roots are zeros, a translate of this basis lies among the zeros. Thus the coefficient vector annihilates every row in that half. For independent signs apply the one-block instance of the common-basis argument to its row matroid. It is transitive under the signed block group. A basis of size at most $`k`$ therefore exists among distinct pairs; even sign changes and an even permutation send it into any selection of roots using at least $`k`$ pairs. This proves the dichotomy.

In particular, after removing every fully vanishing root set $`T`$, at most $`2t(k-1)`$ zeros remain in total. For a Salem polynomial with one primitive block and the independent even sign action, vanishing on $`k`$ arbitrarily positioned distinct pairs, meaning at least one chosen root in each, suffices for divisibility by $`P`$ whenever $`k\le b-2`$. This last statement concerns holes at exact zeros even when the exponent width is unbounded.
