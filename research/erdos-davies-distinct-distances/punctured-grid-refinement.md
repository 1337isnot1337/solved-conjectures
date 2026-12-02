# The regular-site refinement survives missing sites

**Partial result** for [Erdős–Davies #657](https://www.erdosproblems.com/657), [issue #1182](https://github.com/1337isnot1337/solved-conjectures/issues/1182). This extends the [centroid](global-centroid-spectrum.md), [dimer](global-dimer-rigidity.md), and [exact counting](binary-exact-ledger-refinement.md) steps to the inputs produced by the previous refinement.

Let $`I\subseteq\mathbb Z/N`$ be the occupied indices, with $`N\to\infty`$ and $`|I|=N-o(N)`$. Each occupied site has exactly $`m\ge2`$ points in a ball of radius $`\rho\le 1/(10N^2)`$ about the unit regular vertex, and the set $`P`$ is isosceles-free. Assume $`\Delta(P)=|P|+o(|P|)`$. All previous normalized moment conclusions remain true for occupied sites. After passing to a subsequence where the parameters in the classification converge, $`P`$ contains a subset $`P'`$ of at least $`(1/2-o(1))|P|`$ points, with:
* equally populated groups on all but $`o(N')`$ vertices of an exact regular $`N'`$-gon, at relative error $`\rho'=o(\rho)`$ after a similarity;
* $`N'=N`$, or $`N'=N/2`$ for even $`N`$;
* $`\Delta(P')=|P'|+o(|P'|)`$.

The result is nonvacuous also when a site has only one point after refinement. Once a sequence reaches that size on almost all vertices, the existing [sparse two-grid obstruction](sparse-phase-stability.md) is a separate route; no such termination is asserted here.

## 1. The exact ledger is still referenced to the full grid

For every unsigned offset $`k`$ there is an index $`i`$ with all sites $`i,i+k,i-k`$ occupied: the three sets of forbidden indices together have size $`o(N)<N`$. The same reasoning covers the even antipode with only two necessary sites. As in the full grid, distinct distances at a pin show that each disjoint old unsigned bin has baseline $`B_k=2m`$, or $`m`$ at the even antipode. The internal bin has baseline $`m-1`$. Write $`E_k`$ for the nonnegative excesses, including the internal bin. Then
```math
 \sum_k E_k=\Delta(P)-(Nm-1)=o(Nm).
```
In particular no estimate across bins loses the cost of holes twice. For good triples of site indices the rows use the entire stated baseline; rows at the remaining triples are not compared.

## 2. Extend the moment identities across holes in average norm only

For each offset $`k`$, the fraction of invalid indices $`i`$ (one of the three sites absent) is at most $`3(N-|I|)/N=o(1)`$ uniformly. Fill missing normalized centroid and later moment data by zero before applying the operators. This is only an auxiliary vector extension, not the insertion of any point or label. The filled vectors are uniformly bounded, so dropping/adding invalid contributions costs $`o(1)`$ in any fixed finite mean-power norm, uniformly in $`k`$.

For centroid means, compare all valid rows at a given offset with one valid reference, with error $`O(\min(1,E_k/m)+\rho)`$ after normalization as before. On invalid indices the extended operator and reference are uniformly bounded. Subtracting the full-grid mean can only decrease the mean squared deviation from that reference. The original Fourier estimate now gives the same list of surviving centroid modes with normalized $`o(1)`$ RMS error on occupied sites. For radial concentration choose one macroscopic $`k`$ with $`E_k=o(m)`$; at all but $`o(N)`$ sites its two receivers are present. At those sites the earlier fixed-$`k`$ centroid identity gives $`o(1)`$ normalized radial variation within the site; the remaining sites cost $`o(1)`$ in mean by boundedness.

For second moments, let $`M_i`$ be the mean normalized tangential square at site $`i`$, setting it to zero on holes. Whenever a triple is valid, the previous second-order expansion and global row comparison apply exactly as before. One can regard any missing sites as auxiliary point distributions with $`u=x=0`$ solely to define site averages in the extended formula. For either parity class of offsets, invalid indices cost $`o(1)`$ in the mean over $`(i,p,k)`$ because the normalized quantities are bounded. Subtracting a site or a global mean retains an $`o(1)`$ error, by the triangle inequality and averaging. Thus the same averaged operators on the completed index grid prove radial collapse, $`\mathbb E|u^2-\lambda^2|=o(1)`$, and $`|S|\lambda=o(1)`$, where expectations can again be taken just over occupied sites. Neither Fourier inverse acts on a punctured domain.

## 3. Refine in both branches of the classification

If $`\lambda`$ tends to a positive limit, the balanced split and the earlier binary ledger proof apply. In the witness step the union of translates of the bad indices now includes the original holes; it still has size $`o(N)`$. No other modification is needed. The chosen child has $`N'=N`$, about half the points, and the promised finer scale.

If $`\lambda\to0`$, the mean absolute internal residual is $`o(1)`$. Discard $`o(N)`$ poor sites and trim to a uniform number $`b=(1-o(1))m`$ of points at the others, all within $`o(\rho)`$ of their fitted centroid positions. This is possible by Markov's inequality twice, followed by taking the actual minimum integer count. For odd $`N`$, or $`S=o(1)`$, all fitted positions are within $`o(\rho)`$ of one exact regular $`N`$-gon (replace the linear phase by the corresponding rotation); retain all good sites. The point loss is $`o(|P|)`$; the original upper bound on distances therefore proves the near-floor upper bound for the retained set as well.

In the remaining case $`N`$ is even and there is a nonnegligible alternating centroid correction. Keep just the even sites. Their fitted shift $`T+S`$ is constant and their reference polygon has $`N'=N/2`$ vertices. Again an exact rotation incurs only $`O(\rho^2)`$ uniform error. The set has $`(1/2-o(1))|P|`$ points. Its distances occur only in the parent bins of even offset (including zero). The sum of those bin baselines is $`(N/2)m-1`$: it is exactly the degree of a pin when all even sites are present and the odd sites absent. Adding at most the parent's total excess $`o(Nm)`$ proves the claimed near-floor upper bound. In all cases one pin supplies the matching lower bound up to one. Dividing by the new reference radius, $`1+O(\rho)`$, leaves the new normalized radius $`o(\rho)`$.

## Scope and remaining obstacle

This permits any **fixed** number of refinements along subsequences on which the applicable moment parameters converge. It does not give a bound uniform in the number of refinements. Halving populations repeatedly and knowing only an asymptotic surplus cannot by itself force a singleton termination, and repeated one-core collapse can remove arbitrarily little mass at each stage while the geometric scale shrinks. A contradiction would need a quantitative stopping rule, an invariant lower bound on the remaining surplus, or an argument obtaining a finer-scale contradiction without iterating. The tight regular-site assumption is still not proved for general sets. #657 remains unresolved.
