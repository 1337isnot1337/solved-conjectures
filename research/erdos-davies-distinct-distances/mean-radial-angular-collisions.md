# Mean radial width and angular collision bounds

**Partial result** for [Erdős–Davies #657](https://www.erdosproblems.com/657), [issue #1182](https://github.com/1337isnot1337/solved-conjectures/issues/1182). The [log-free angular estimate](log-free-angular-spectrum.md) used maximum radial error. It in fact uses only mean error, with no uniform bound on the radial outliers. Combining this with angular-bin dispersion gives a new annular thinness versus palette-slack restriction.

## 1. An averaged radial estimate

Work in diameter-one coordinates. Let $`o`$ be any proposed circle center and $`R\in[1/3,2/3]`$ a proposed radius. Set
```math
 \bar h=\frac1n\sum_{p\in A}\big||p-o|-R\big|,\qquad
 \delta=(\Delta-n+2)/n .
```
Let $`\mu`$ be the polar angular measure about $`o`$ and $`M_k`$ its $`k`$-th Fourier coefficient. Assign any fixed angle to a point at $`o`$, if present. Then, for $`n`$ sufficiently large and $`\delta`$ sufficiently small, uniformly in the circle,
```math
 |M_k|\le C(\delta+|k|\bar h),\qquad k\ne0 .                 \tag{1}
```
In particular one can choose the center and radius to minimize mean radial deviation rather than sup deviation.

Here are the modifications of the [log-free argument](log-free-angular-spectrum.md). Along a sequence of failed uniform bounds, $`\delta\to0`$ and $`\bar h\to0`$ since the normalized ratio is unbounded and $`|M_k|\le1`$. The circle centers remain in a bounded region relative to the configuration: at least one point has radial error at most $`\bar h`$. Normalize the sets temporarily by their centroids. Every limiting circle from the [near-floor theorem](finite-near-floor-limits.md) must equal the limiting proposed circle, because the limiting mean radial error is zero. Thus the proposed centers differ from the true centroids by $`o(1)`$, $`R\to1/2`$, and the angular laws about the proposed centers converge weakly to uniform. This last assertion also follows directly after deleting the vanishing mass of points far from the proposed circle; the angle map is continuous away from the center. For bounded $`k`$, one should not use a discrepancy bound about the proposed center. Instead first establish a fixed-mode estimate by the argument below.

Fix the same smooth even cutoff $`w=1-\psi`$ vanishing near the antipode as in the earlier proof. Let $`F_k(\theta)=\int w(\phi-\theta)\cos(k(\phi-\theta))\,d\mu(\phi)`$, and $`B_k(\theta)=\mathop{\mathrm{Re}}(M_ke^{-\mathrm{i}k\theta})`$. At a pin $`p`$, compare the exact row tested at the clipped inverse chord to its ideal angular row. The row error is bounded by $`C_\psi k(e_p+\bar h)`$, where $`e_p=||p-o|-R|`$: the test as a function of true distance is $`C_\psi k`$-Lipschitz, and the error of representing a given pair by the ideal chord is at most $`e_p+e_q`$. This pair inequality is valid even at $`p=o`$, using the arbitrarily assigned angle and the triangle inequality. The tested *exact* rows are within $`O(\delta)`$ of a constant, since their self-augmented lists omit only $`\Delta-n+1`$ entries. Averaging now gives
```math
 \|F_k-\textstyle\int F_k\,d\mu\|_{L^1(\mu)}
 \le C_\psi(\delta+k\bar h).                               \tag{2}
```
Only an $`L^1`$ bound is required for trimming.

Select $`k\ge1`$ attaining at least half the supremum of $`|M_k|/(\delta+k\bar h)`$. Then $`\delta+k\bar h=o(|M_k|)`$, and for every $`a`$ with $`k+a\ne0`$,
```math
 |M_{k+a}|\le 2|M_k|(1+|a|/k).
```
As before, expand $`B_k-F_k`$ in the smooth Fourier window and remove its constant term $`a=-k`$. One need not prove $`k\to\infty`$. In the finite truncation, after factoring out $`e^{-\mathrm{i}k\theta}`$, weak convergence gives the fixed Gram matrix tending to the identity. Using $`1+|a|/k`$ here would lose the small-window norm if $`k`$ stayed bounded. Instead in that case choose the mode by the same extremal criterion and handle the bounded-mode subsequence as follows.

For **each fixed positive integer $`k`$** one has $`|M_k|=O_k(\delta+\bar h)`$. Indeed use test polynomials in squared distance of degree $`k`$, so no antipodal cutoff is required. The Chebyshev test $`T_k(1-d^2/(2R^2))`$ has $`O_k(1)`$ supremum and Lipschitz bounds on $`0\le d\le \max(1,2R)`$, uniformly in the allowed $`R`$. Comparing the actual tested values to the ideal chord, and then comparing exact rows, proves
```math
 \|B_k-\textstyle\int B_k\,d\mu\|_{L^1(\mu)}
 \le C_k(\delta+\bar h).
```
For fixed $`k`$, weak uniform convergence implies, uniformly in the phase $`\varphi`$, that the mean absolute value of $`\cos(k\theta-\varphi)`$ tends to $`2/\pi`$. The centering value in $`B_k/|M_k|`$ is $`|M_k|\to0`$. Thus the left hand side is at least $`c|M_k|`$, proving the fixed-mode bound. An extremal violating mode must therefore satisfy $`k\to\infty`$.

Now the finite Fourier window bound is exactly as in the previous proof: the factor $`1+|a|/k`$ tends to $`1`$ in each fixed truncation, and the uniformly bounded tails in units of $`|M_k|`$ are dominated by $`\sum_{|a|>L}2(1+|a|)|\widehat\psi(a)|`$. Consequently
```math
 \limsup \frac{\|(B_k-F_k)-\int(B_k-F_k)\,d\mu\|_{L^2(\mu)}}{|M_k|}
 \le 2\|\psi\|_{L^2(d\theta/(2\pi))}.
```
Use this in $`L^1`$ by Cauchy–Schwarz, and (2) for the centered $`F_k`$. Choose the fixed antipodal window small enough, then apply Markov to retain all but an arbitrarily small fixed fraction of pins with
```math
 \big|\cos(k\theta-\arg M_k)-|M_k|\big|\le t
```
for a sufficiently small fixed $`t>0`$. In addition discard the $`o(n)`$ pins with radial error $`>c_*/(2k)`$, by $`k\bar h\to0`$. The survivors fit two concentric $`k`$-gons around $`o`$ within $`c_*/k`$. They have diameter at least $`1/2`$ by weak uniformity and the small fraction discarded, and their distance ratio is below the [center-independent two-grid gap](log-free-angular-spectrum.md#1-a-grid-gap-that-survives-small-trimming) if that fraction was chosen sufficiently small. This contradiction proves (1).

## 2. Angular collision consequences

For any integer $`K\ge2`$, sample two independent angles $`\Theta,\Phi`$ from $`\mu`$. The Fejér polynomial
```math
 \mathcal F_K(x)=\frac1K\left(\frac{\sin(Kx/2)}{\sin(x/2)}\right)^2
   =\sum_{|j|\lt K}(1-|j|/K)e^{\mathrm i jx}
```
is nonnegative and is $`\gg K`$ at circular separation at most $`1/K`$. Taking its expectation against $`\Theta-\Phi`$ gives
```math
 \Pr\big(\mathop{\mathrm{dist}}_{\mathbb T}(\Theta,\Phi)\le 1/K\big)
 \ll \frac1K\left(1+\sum_{1\le k\lt K}|M_k|^2\right)
 \ll K^{-1}+\delta^2+K^2\bar h^2 .                           \tag{3}
```
The second estimate follows by summing (1), with the mixed term absorbed by two squares. In terms of an angular width $`r\to0`$, taking $`1/K`$ comparable to $`\max(r,\bar h^{2/3})`$ and at least $`r`$ bounds the collision probability by $`C(r+\delta^2+\bar h^{2/3})`$.

**Annular corollary.** Along any near-floor sequence with $`\delta\sqrt n`$ bounded, for every choice of the proposed circles above,
```math
 n^{3/2}\bar h\longrightarrow\infty .
```
Otherwise take a subsequence with $`\bar h=O(n^{-3/2})`$. By Markov, all but $`o(n)`$ points lie within radial error $`1/n`$ of the proposed circle. Divide angles into $`B=\lceil 2\pi n\rceil`$ equally spaced half-open bins of width $`\le 1/n`$. Applying (3) with $`K=n`$ bounds the sum of squared bin populations of the *whole* set by $`O(n)`$, since two points in the same bin contribute to that event. Thus the thin annular subset occupies $`\Omega(n)`$ distinct bins by Cauchy–Schwarz. Choose one point per such bin. This is a subset of linear size, so it still has $`O(n)`$ distances. The proof in [annular packing](annular-packing.md#annular-application) contradicts this for $`B=\Theta(n)`$: away from the two endpoint angles a fixed exact distance gives only $`O(1)`$ possible directed bin offsets, and $`\Omega(n^2)`$ segments have angles in that bulk by injectivity of the bin labels. Those segments would occupy $`O(n)`$ cells, violating group-offset dispersion. The argument is unchanged by the constant factor $`B/n`$ or by using a radius bounded above and below.

This gives a tradeoff between very small palette slack and mean annular width without any assumptions on the occupancy pattern or on radial outliers. It does not show that general near-floor sets have mean width that small or that their palette slack is $`O(n^{-1/2})`$.
