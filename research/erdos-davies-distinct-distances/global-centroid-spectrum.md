# Global offset palettes rigidify the cluster centroids

**Partial result** for [Erdős–Davies #657](https://www.erdosproblems.com/657), [issue #1182](https://github.com/1337isnot1337/solved-conjectures/issues/1182). The [branch profile comparison](branch-profile-exchange.md) was local. The crucial additional input here is that every row at every site draws from the **same global** palette in each unsigned-offset bin.

Assume the [tight regular-site model](pooled-branch-overlap.md), with $`N\ge5`$ sites, $`m`$ points per site, unit regular vertices $`w_i`$, and radius $`\rho\le 1/(10N^2)`$. Put $`n=Nm`$, $`\sigma=\Delta-(n-1)`$. Write the cluster centroids $`a_i=w_i+\rho(x_i w_i+y_i Jw_i)`$, where $`J`$ rotates by $`+\pi/2`$. Then there are a plane vector $`v`$ and real $`R,T,S`$, with $`S=0`$ for odd $`N`$, such that
```math
 \frac1N\sum_i
 \left|a_i-w_i-\rho\big(v+Rw_i+(T+S(-1)^i)Jw_i\big)\right|^2
 \le C\rho^2\big(\sigma/n+\rho^2\big).
```
In particular at first order, only a translation, a common radial shift, a common rotation, and (when $`N`$ is even) an alternating angular displacement survive.

## 1. Compare the global row means

Write $`c=\cos\theta`$, $`s=\sin\theta`$, $`\theta=2\pi k/N`$. Each row from site $`i`$ to the pooled $`i+k,i-k`$ sites has $`2m`$ distinct lengths (or $`m`$ at the antipodal offset). All such rows use one palette global to $`k`$. Write $`E_k`$ for that palette's excess over the row size. Disjointness of the unsigned bins, and the $`m-1`$ lengths in any internal row, give $`\sum_{1\le k\le\lfloor N/2\rfloor}E_k\le \sigma`$. The squared-distance range in each bin is $`O(\rho)`$, by comparison with its reference chord. Thus any two row means differ by at most $`C\rho\min(1,E_k/m)`$, since their equally sized lists differ on each side by at most $`E_k`$ labels.

Average the row mean over pins at site $`i`$. Taylor expansion of the exact squared distances, subtracting the reference squared chord and dividing by $`\rho`$, yields
```math
 U_k(i)=(1-c)(2x_i+x_{i+k}+x_{i-k})+s(y_{i+k}-y_{i-k})
```
up to uniform $`O(\rho)`$. This formula follows by taking $`2(w_i-w_j)\cdot((a_i-w_i)-(a_j-w_j))/\rho`$ for each branch and averaging the two; the remaining term in each squared distance is at most $`4\rho^2`$. At the antipodal offset the two formal branches coincide, so the same formula holds with just one actual receiver site. At $`k=0`$ the displayed operator is identically zero; this does not use internal rows. The operator at $`N-k`$ agrees with that at $`k`$. Consequently, writing $`\overline U_k=N^{-1}\sum_i U_k(i)`$,
```math
 N^{-2}\sum_{i,k}|U_k(i)-\overline U_k|^2
 \le C\left(\frac{\sigma}{n}+\rho^2\right).
```
Here the squares of the capped quantities $`\min(1,E_k/m)`$ are at most $`E_k/m`$; no pointwise smallness of $`E_k`$ is required.

## 2. Coercivity of the discrete Fourier multipliers

Use normalized discrete Fourier transforms in $`i`$ and call the coefficients of $`x,y`$ at frequency $`l`$ respectively $`X,Y`$. For $`l\ne0`$, the coefficient of $`U_k`$ at $`l`$ is
```math
 A_l(\theta)X+B_l(\theta)Y,\quad
 A_l=2(1-\cos\theta)(1+\cos(l\theta)),\qquad
 B_l=2i\sin\theta\sin(l\theta).
```
All subsequent norms in $`\theta`$ average over the $`N`$ grid angles.

* If $`l\notin\{0,\pm1\}`$, the mean of $`A_l`$ is $`2`$ and the mean of $`B_l`$ is zero, by discrete orthogonality. Hence the norm of the expression controls $`|X|`$. Unless $`l=N/2`$ for even $`N`$, the two real cosines in $`B_l/i=\cos((l-1)\theta)-\cos((l+1)\theta)`$ are orthogonal: their frequencies coincide up to sign only at $`2l=0\bmod N`$ or $`2=0\bmod N`$. They each have norm at least $`1/\sqrt2`$. Thus the triangle inequality, with $`|A_l|\le8`$, controls $`|Y|`$ as well. For even $`N`$, $`B_{N/2}=0`$ so this one tangential mode is not controlled.
* At $`l=\pm1`$, the expression equals $`2\sin^2\theta\,(X\pm iY)`$. The norm of $`2\sin^2\theta`$ is bounded below (its mean is one). The kernel is exactly the two real degrees of freedom of a translation: for $`x_i=v\cdot w_i,\ y_i=v\cdot Jw_i`$ the relation is $`X\pm iY=0`$; conversely all real-valued pairs in the kernel are of this form.
* At $`l=0`$ both constant modes were removed when subtracting $`\overline U_k`$.

Parseval and these uniform bounds show that the squared mean distance of $`(x,y)`$ to the listed modes is $`O(\sigma/n+\rho^2)`$, proving the assertion. The factors are stable as $`N`$ grows; there is no small eigenvalue as the mode approaches an excluded one.

## Scope and next use

This controls centroids even without a split hypothesis or assumptions on branch distributions. The even-$`N`$ alternating term is a real degeneracy at this order, not a Fourier estimate loss. Higher moments could test whether the internal spreads of the actual sites can coexist with the aligned centroids; the current estimate does not imply that any vertices are exactly on concentric circles or exact regular orbits. It requires the tiny regular-site decomposition and does not resolve #657.
