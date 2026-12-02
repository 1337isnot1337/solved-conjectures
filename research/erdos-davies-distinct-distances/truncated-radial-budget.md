# A truncated radial-error budget

**Partial result** for [Erdős–Davies #657](https://www.erdosproblems.com/657), [issue #1182](https://github.com/1337isnot1337/solved-conjectures/issues/1182). The [mean radial-width estimate](mean-radial-angular-collisions.md) can be dominated by a small number of far outliers. They instead contribute only their point mass, not their full radial error times the frequency.

With diameter one, take any proposed circle with center $`o`$ and radius $`R\in[1/3,2/3]`$. Write $`e_p=||p-o|-R|`$, $`\delta=(\Delta-n+2)/n`$, and $`M_k`$ for the $`k`$-th angular Fourier coefficient about $`o`$, assigning an arbitrary angle at $`o`$. Set
```math
 b(K)=\delta+\frac1n\sum_p\min(1,K e_p).
```
For sufficiently large $`n`$ and sufficiently small $`\delta`$, with absolute thresholds, the following estimates hold uniformly in the proposed circle:
```math
 |M_k|\ll b(|k|)\quad (k\ne0),\qquad
 \Pr(\mathop{\mathrm{dist}}_{\mathbb T}(\Theta,\Phi)\le 1/K)
 \ll K^{-1}+b(K)^2\quad(K\ge2).
```
Here $`\Theta,\Phi`$ are independent angular draws from the original set, including radial outliers.

## Proof of the spectral estimate

Suppose a sequence of ratios $`|M_k|/b(k)`$ is unbounded. Choose an extremal positive mode within a factor two of the supremum on each set. Then $`b(k)=o(|M_k|)`$, so $`\delta\to0`$ and $`\mathop{\mathrm{avg}}\min(1,e_p)\to0`$. The proposed centers stay bounded relative to the sets (some point has $`e_p=o(1)`$), so all $`e_p`$ in this sequence are uniformly bounded. It follows that $`\mathop{\mathrm{avg}}e_p\to0`$. Under the [near-floor circle limit](finite-near-floor-limits.md), the proposed circles approach the limiting true circle in centroid-normalized coordinates, as in the [mean-width proof](mean-radial-angular-collisions.md#1-an-averaged-radial-estimate). In particular their angular laws converge weakly to uniform. At each bounded $`k`$, the Chebyshev proof for fixed modes from that note gives $`|M_k|=O_k(\delta+\mathop{\mathrm{avg}}e_p)=O_k(b(k))`$; for the last equality use uniform boundedness of each $`e_p`$. Thus the selected $`k`$ tends to infinity.

With the same fixed smooth even cutoff vanishing near the antipode as in the mean-width proof, let $`F_k`$ denote the ideal angular test averaged at each pin. The clipped chord-inverse test in distance units is both bounded by one and $`O_\psi(k)`$-Lipschitz. For the pair $`(p,q)`$ the numerical test error is consequently bounded by
```math
 C_\psi\min(1,k(e_p+e_q))
 \le C_\psi\big[\min(1,k e_p)+\min(1,k e_q)\big].
```
Average over the two endpoints, and use the exact pinned palette comparison to get
$`\|F_k-\int F_k\|_{L^1(\mu)}=O_\psi(b(k))=o(|M_k|)`$ at the chosen mode.

The extremal-mode argument still controls the cutoff's Fourier window. For any $`a`$ with $`k+a\ne0`$,
```math
 b(|k+a|)\le (1+|a|/k)b(k),\qquad
 |M_{k+a}|\le2(1+|a|/k)|M_k|.
```
The inequality uses $`\min(1,\lambda x)\le\lambda\min(1,x)`$ at $`\lambda\ge1`$, and monotonicity otherwise. In the Fourier expansion of $`B_k-F_k`$, $`B_k(\theta)=\mathop{\mathrm{Re}}(M_ke^{-\mathrm{i}k\theta})`$, remove the constant term $`a=-k`$. For every fixed finite truncation factor out the large unimodular exponential: the remaining Gram matrix converges to the identity by weak angular uniformity, while the coefficient ratios are bounded by $`2+o(1)`$ times the cutoff coefficients. The rest of the expansion is uniformly bounded by the absolutely summable weighted Fourier tail of the smooth cutoff. Hence the centered $`L^2(\mu)`$ norm of $`B_k-F_k`$ is at most $`(2\|\psi\|_2+o(1))|M_k|`$, with $`\psi`$ the omitted antipodal window. Combining in $`L^1`$ with the exact row estimate and making the fixed window small, most pins lie within an arbitrarily small fixed phase tolerance of two solutions for $`\cos(k\theta-\arg M_k)=|M_k|`$, as in the earlier proof.

The radial trimming is also valid with the new budget: $`\Pr(e_p>c_*/(2k))\le O(b(k))=o(1)`$ for fixed small $`c_*`$. Thus, after a sufficiently small fraction of deletions, the survivors fit two concentric regular $`k`$-gons within $`c_*/k`$, still have diameter at least $`1/2`$, and have distance ratio below the [uniform two-grid gap](log-free-angular-spectrum.md#1-a-grid-gap-that-survives-small-trimming). This contradiction proves the spectral estimate. Fejér averaging as before, with $`\sum_{1\le j<K}|M_j|^2\ll K b(K)^2`$ by monotonicity, proves the collision estimate.

## Microscopic annulus corollary

Along any near-floor sequence with $`\delta\to0`$, for every proposed circle in the allowed radius range,
```math
 \sqrt n\, b(n) \longrightarrow\infty .
```
Otherwise take a subsequence with $`b(n)=O(n^{-1/2})`$. Only $`O(\sqrt n)`$ pins then have $`e_p>1/n`$. Divide angles into $`\lceil 2\pi n\rceil`$ equal bins: the collision estimate at $`K=n`$ gives an $`O(n)`$ bound on the sum of squares of the bin populations. The remaining thin-annular subset of $`n-O(\sqrt n)`$ points therefore occupies $`\Omega(n)`$ bins. One point per such bin contradicts the [annular offset-dispersion obstruction](annular-packing.md#annular-application), since it is a linear-sized subset with $`O(n)`$ distances, radial error $`O(1/n)`$, and injective angular bin labels.

In particular if $`\delta=O(n^{-1/2})`$, a slab of radial width $`O(n^{-3/2})`$ about any proposed circle must omit $`\omega(\sqrt n)`$ points. Even extremely far outliers cannot rescue this regime if there are only $`O(\sqrt n)`$ of them. Also they cannot all be localized in a fixed number of angular arcs of total width $`O(n^{-1/2})`$, measured about the original centroid: the [arc discrepancy theorem](global-phase-from-local-gaps.md) would put only $`O(\sqrt n)`$ points in those arcs. This is a joint condition on palette deficit, radial spread and angular localization. It is not an unrestricted lower bound on $`\Delta`$.
