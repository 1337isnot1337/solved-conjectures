# BEC cut reserves for prescribed cut families

**Status:** A concentration lemma for extending the spectral pointwise argument, plus a limitation of a direct rotation shortcut. It provides no unrestricted BEC packing theorem. Direct written self-audit; no independent review, Lean or priority claim.

Keep the degree and spectral regime of the [pointwise-reserve theorem](https://github.com/1337isnot1337/solved-conjectures/blob/65ec2a86fc6de677b9ab93600e18f09a3f9f9eac/research/bec-spectral-pointwise-reserves.md), but discard the robust lower cut assumption. Augment the source as there and retain the same definitions of high rows and columns, tentative map, D and $`\gamma`$. There is a useful replacement for the cut assumption if the cuts are prescribed in a small enough family.

## Uniform bound on a prescribed family

Let $`\mathcal C`$ be a deterministic family of pairs $`(S_0,T_0)`$ of source and target subsets, respectively, such that

~~~math
\log|\mathcal C|=o\!\left(\frac{n\gamma^{12}}{(D+1)^2}\right).
~~~

Fix a constant $`\tau>0`$. There is a legal fixing step giving the earlier pointwise candidate reserves and, simultaneously for each pair of this family, a positive candidate density on $`S=S_0\cap X,T=T_0\cap U`$ if both residual sets have size at least $`\tau\gamma^2n`$. The conclusion holds for every residual bijection; X,U are the remaining source and target sets. The density is at least a positive constant times $`\gamma^2`$.

To prove this, write $`S_0^+`$ and $`T_0^+`$ for the high rows and high columns in the original pair. Test only original pairs with $`|S_0^+|\ge \tau\gamma^2n/2`$ and $`|T_0|\ge\tau\gamma^2n`$. Spectral control gives $`|T_0^+|\ge |T_0|/2`$ for large n since the total number of low columns is at most $`4n\|A_F-(b/n)J\|^2/b^2=o(\gamma^8n)`$. For a uniform tentative map let G count pairs in $`S_0^+\times T_0^+`$ with exactly two contributors, whose two target images are nonadjacent. The hypergeometric argument of the preceding pointwise proof gives $`\mathbb E G\ge c|S_0^+||T_0|`$ with an absolute c>0.

Under a transposition in the tentative permutation only rows adjacent to a swapped source label can change; also the only columns affected neighbor one of the swapped target labels. Thus at most $`4ab`$ cells change. Using n exposure steps, bounded differences shows failure of half the expected lower bound with probability $`\exp(-\Omega(n\gamma^8))`$ for each tested original pair. Union bound over the family and intersect with the earlier high-probability pointwise events and the conflict-degree bound.

Given a successful tentative map, count good cells with both contributors fixed and with neither cell endpoint fixed. For each cell the joint contributor fixing probability is at least $`\gamma^2`$. The cell row and the inverse image of its column are both distinct from the contributors. Requiring the thinning flags of those endpoints to fail costs a factor at most four, even if the two endpoints correspond to the same source vertex. So the conditional expected count of surviving repeat cells is $`\Omega(\gamma^2|S_0^+||T_0|)`$.

Changing one priority can alter at most $`D+1`$ fixing statuses. The status of v affects at most n good cells as a row mask, n as a column mask, and ab as a contributor, since a contributing cell has source adjacent to v and target adjacent to its image. A flag affects just one status. The sum of squared ranges is $`O((D+1)^2n^3)`$. The probability of losing half the expectation lower bound is consequently

~~~math
\exp\!\left(-\Omega\!\left(\frac{n\gamma^{12}}{(D+1)^2}\right)\right).
~~~

Another union bound gives the repeat cells on all tested original pairs for the same fixing.

For an actual cut, if at least half of S are low, the constant term of the spectral raw multiplicity estimate already has a fixed density deficit. Otherwise $`|S_0^+|\ge |S|/2`$ and $`|T_0|\ge|T|`$, so the simultaneous repeat cells give at least $`\Omega(\gamma^2|S||T|)`$ credit on $`S\times T`$. These repeats arise solely from fixed placements and survive any residual bijection. The raw spectral error on this cut is $`o(\gamma^2|S||T|)`$, yielding the claimed positive candidate density.

For example, under $`a\ge(\log n)^{16}`$ a family of size $`n^{O(a+b)}`$ meets the entropy bound, since $`a+b=O(n/a)`$ at this degree product. The family must be specified before the tentative map and fixing.

## Why counting only local candidate neighborhoods is not enough

The [three-image rotation](https://arxiv.org/html/2612.10346v1) for a bad source x uses two candidate neighborhoods under the residual bijection $`\psi`$: the set A of target candidates for x, and the set B of source candidates for $`\psi(x)`$, both trimmed to exclude moving an H-neighbor of x. In a rotation taking x to $`\psi(z_1)`$, $`z_1`$ to $`\psi(z_2)`$ and $`z_2`$ to $`\psi(x)`$, legality requires $`z_1\in\psi^{-1}(A)`$ and $`z_2\in B`$, and a candidate entry from $`z_1`$ to $`\psi(z_2)`$. The cut needed by the lemma is therefore

~~~math
\psi^{-1}(A)\times\psi(B),
~~~

not $`B\times A`$.

For given fixed placements, x and $`\psi(x)`$, the local information defining A and B involves only images of at most a neighbors and preimages of at most b neighbors. But the transport of A and B to the cut involves the rest of the residual bijection. Permuting the unrestricted residual positions can keep every one of these local assignments unchanged while changing $`\psi(B)`$ over a binomial number of possibilities, when B retains an intermediate-sized subset of those positions. Thus a count of the local assignments alone does not justify reducing the rotation's cut family to $`n^{O(a+b)}`$. An additional stability lemma on the minimizing bijection or a different rotation argument is needed. The fixed-family lemma above is not by itself a proof for arbitrary spectral hosts.

**Follow-up:** The [spectral host theorem](https://github.com/1337isnot1337/solved-conjectures/blob/efe8377640a62981e6752f0d66afbc0547d22d84/research/bec-exact-packing-spectral-hosts.md) obtains all cuts by operator-norm concentration before imposing residual endpoint masks. It bypasses the transport gap; it does not turn the local-neighborhood count above into a valid cut count.
