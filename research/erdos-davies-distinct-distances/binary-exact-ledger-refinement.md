# Binary recentering preserves the near-floor ledger

**Partial result** for [Erdős–Davies #657](https://www.erdosproblems.com/657), [issue #1182](https://github.com/1337isnot1337/solved-conjectures/issues/1182). This supplies the missing counting step after a nontrivial split in the [first-order classification](global-dimer-rigidity.md).

Assume the tight regular-site model there, with $`N\to\infty`$, $`n=Nm`$, $`\rho\le1/(10N^2)`$, and $`\sigma/n=o(1)`$. Along a sequence where the common dimer amplitude $`\lambda`$ stays bounded below, there are two extracted point sets $`P^+,P^-`$ with the following properties:
* Each has $`(1/2-o(1))n`$ points, in equally populated groups on the same $`N-o(N)`$ site indices. The extraction only removes points from the original set.
* Each is within $`o(\rho)`$ of the corresponding vertices of an exact regular polygon (allowing the missing sites), after adjusting common center, radius, and phase.
* The number of exact distances of each extracted set is at most $`n/2+o(n)`$, hence is $`|P^\pm|+o(|P^\pm|)`$. No count of approximate or merged labels is substituted for the exact one.

## 1. Choose equally sized cores and exact circle centers

By the first-order classification and its negligible alternating term, there are $`N-o(N)`$ good sites, each with at least $`(1/2-o(1))m`$ points within $`o(\rho)`$ of either of its two fitted centers. Here the error and the population loss can be chosen uniform over good sites, by selecting the thresholds slowly. The two centers are separated by $`\asymp\rho`$, so the two cores are disjoint. At all good sites trim both core sizes to the same integer $`b`$ with $`b/m=1/2-o(1)`$. This statement does not need $`m\to\infty`$: take the actual minimum core size over good sites, which is at least $`(1/2-o(1))m`$ and at most $`m/2`$, with no extra rounding loss.

For a fixed common translation $`v`$ and radial/tangential corrections $`R,T`$ in normalized coordinates, the core centers can be chosen as
```math
 z_i^\pm=\rho v+(1+\rho R)\mathcal R_{\rho(T\pm\lambda)}w_i,
```
where $`\mathcal R_\phi`$ is rotation. The use of exact rotation instead of its linearization incurs only $`O(\rho^2)`$ error, allowed in $`o(\rho)`$. Write the uniform radius of these cores as $`r=o(\rho)`$ and their angular phase gap as $`d=2\rho\lambda\asymp\rho`$. Both comparison circles have exactly the same center and radius $`1+\rho R`$.

## 2. For most old offsets, the mixed-phase edges cannot use a same-phase label

Take offsets $`k`$ with $`\theta=2\pi k/N`$ in $`[\gamma,\pi-\gamma]`$, where $`\gamma\to0`$ slowly enough that $`\gamma\gg r/\rho+\rho`$. For $`k`$ in this range, the comparison distance for a same-phase edge is $`2(1+\rho R)\sin(\theta/2)`$; the two mixed-phase directions have reference distances given by replacing $`\theta`$ with $`\theta+d`$ or $`\theta-d`$. By the mean value theorem, their gaps from the same-phase center are $`\gtrsim \gamma d`$. All actual distances differ from their own reference values by at most $`2r`$. Thus the same-phase labels are disjoint from the mixed-phase labels within every such old offset bin. This does not require separating the two phase-internal palettes from each other: both stay in the same central band.

Fix such an offset. Write $`L_k`$ for the full original palette in that unsigned bin, so $`|L_k|=2m+E_k`$. There exists a site $`i`$ with $`i,i+k,i-k`$ all good, since at most three translates of the $`o(N)`$ bad indices are forbidden. One pin in its positive core sees $`2b`$ exact labels to the two negative cores, all distinct by the hypothesis of the conjecture and all outside the same-phase band. Therefore the entire same-phase palette of either extracted set in this bin has at most $`2m+E_k-2b`$ labels. The same $`2b`$ witnesses work for both bounds.

## 3. Sum the exact bounds and account for all discarded angle ranges

There are $`N/2-O(\gamma N+1)`$ good-angle unsigned bins. The remainder consists of $`O(\gamma N+1)`$ bins, including the internal bin and the unpaired diameter bin if present. At all noninternal bins the full original counts are at most $`2m+E_k`$, with $`\sum_k E_k\le\sigma`$; for the internal bin the analogous excess over $`m-1`$ is also part of the original ledger. All these bins, good and bad, are disjoint in the exact original distance space. Hence each extracted set has at most
```math
 (N/2)(2m-2b)+O((\gamma N+1)m)+\sigma=n/2+o(n)
```
distinct distances. The opposite inequality $`\Delta(P^\pm)\ge |P^\pm|-1`$ follows from one pin. This proves the claimed preservation of the surplus scale.

## Scope

This establishes one exact-ledger refinement despite arbitrary label sharing within an unsigned offset. It can be used on either phase, not on their union with doubled sites. The old classification was stated for fully populated site grids; the extracted sets have $`o(N)`$ holes. An iteration needs to propagate the estimates through such holes, keep enough points when each nontrivial refinement halves the population, and handle the alternative of a single very small core with no normalized split. One successful refinement is not a contradiction. This does not resolve #657.
