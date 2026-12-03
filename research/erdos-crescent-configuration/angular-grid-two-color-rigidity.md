# Nearly full thin angular grids force similarity for every continuous leading profile

**Erdős #217, issue #1188. Partial geometric obstruction.** For a nearly full regular angular grid, the crescent spectrum forces all but a vanishing fraction of angular step bands to use exactly two actual distances. This removes the analyticity hypothesis of [first-order rigidity](analytic-angular-grid-perturbations.md) for such grids: every fixed continuous leading displacement profile must be an infinitesimal similarity. The two-color conclusion itself does not require any displacement profile.

## Most isolated step bands have exactly two colors

Let $`n`$ be the original point count. After deleting $`o(n)`$ exceptions, suppose the vertices are indexed by distinct labels $`i`$ of a nominal regular $`N`$-gon, where $`N/n\to1`$. Their maximum complex displacement from $`e^{2\pi i i/N}`$ is $`o(1/N)`$. Write $`d_n=N-\#\{\text{retained labels}\}=o(n)`$. A band with step $`k`$ is the set of retained unordered edges $`\{i,i+k\}`$, subscripts taken modulo $`N`$. For $`1\le k<N/2`$, the full regular grid has $`N`$ such unordered edges, and deleting $`d_n`$ labels removes at most $`2d_n`$ of them. Thus each of these bands has at least $`N-2d_n=n-o(n)`$ retained edges, uniformly.

For $`k/N`$ in any fixed compact subinterval of $`(0,1/2)`$, adjacent projected chord lengths differ by at least a positive constant times $`1/N`$, by the derivative of $`2\sin(\pi u)`$. Projected lengths are strictly ordered by $`k`$, and all actual length errors are $`o(1/N)`$. It follows that each such band is isolated: a retained edge in it cannot share an actual color with a retained edge from any other step. By choosing a cutoff $`\delta_n\downarrow0`$ slowly enough, all bands with $`k/N\in[\delta_n,1/2-\delta_n]`$ are isolated, and their number is $`N/2-o(n)=n/2-o(n)`$.

A band using just one color has original rank at least $`N-2d_n`$, since its retained edge count is that large. Because original ranks are distinct and a color is counted in at most one of the isolated bands, only $`o(n)`$ of those bands can be one-color bands. Let $`b`$ be the number of isolated bands, $`b_1`$ the number using one color, and $`b_{\ge3}`$ the number using at least three. These bands together require at least $`2b-b_1+b_{\ge3}`$ colors. There are only $`n-1`$ colors, so $`b_{\ge3}=o(n)`$. In particular for each fixed $`t\in(0,\pi)`$ there is a sequence of isolated two-color steps $`k_n`$ with $`2\pi k_n/N\to t`$: otherwise a fixed-width neighborhood of some $`t`$ would contain linearly many failed steps. This argument does not claim that the two original ranks in each band sum to its retained size when points were removed.

## Continuous profiles yield an exact two-variable chord identity

Now suppose the retained samples obey
```math
 R_i=1+h_n u(x_i)+o(h_n),\qquad
 \phi_i=x_i+h_n v(x_i)+o(h_n),\qquad x_i=2\pi i/N,
```
with fixed continuous $`2\pi`$-periodic $`u,v`$ and $`h_n>0,\ h_n=o(1/N)`$, all errors uniform. For $`t_n=2\pi k_n/N`$, subtract the common projected squared chord from the actual squared length $`|z_{i+k_n}-z_i|^2`$ and divide by $`2h_n`$. The result differs uniformly by $`o(1)`$ from
```math
 L(x_i,t_n)=(1-\cos t_n)[u(x_i)+u(x_i+t_n)]
              +\sin t_n[v(x_i+t_n)-v(x_i)]
```
by the cosine-rule expansion in the preceding checkpoint. For a two-color step all these normalized actual lengths take at most two values. Only $`2d_n=o(n)`$ of the full grid's starting indices lack a retained forward edge in this step. Thus starting positions with retained edges become dense around the entire circle. By uniform continuity and $`t_n\to t`$, the image of $`L(\cdot,t)`$ has at most two points: if it contained three distinct values, pick three respective angles and approximate all of them by retained edge starts for each sufficiently large $`n`$. Three disjoint value neighborhoods would then force three colors. Continuity on the connected circle now shows that $`L(\cdot,t)`$ is constant.

This holds for every $`t\in(0,\pi)`$. Subtracting the equality $`L(x,t)=L(x-t,t)`$ gives exactly
```math
 (1-\cos t)[u(x+t)-u(x-t)]
       +\sin t[v(x+t)+v(x-t)-2v(x)]=0 .
```
No analytic zero-set assertion is needed. To solve the equation for continuous profiles, convolve $`u,v`$ in $`x`$ with a smooth periodic approximate identity. The identity commutes with this convolution. For smooth profiles its cubic and quintic Taylor coefficients imply $`u'+v''=0`$ and $`v''''+v''=0`$, as derived in [the analytic checkpoint](analytic-angular-grid-perturbations.md#the-only-solutions-are-infinitesimal-similarities). Each smoothed pair therefore has the form
```math
               u(x)=c+a\cos x+b\sin x,\quad
               v(x)=d-a\sin x+b\cos x .
```
These pairs lie in a fixed finite-dimensional subspace closed in the uniform norm. Uniform convergence of the approximate identities puts the original continuous profiles in the same subspace.

## Scope

This gives an obstruction after exact similarity normalization if the nontrivial residual profiles are relatively compact in the uniform topology and the grid occupancy tends to one. It allows increasingly complex smooth descriptions when their normalized deviations remain uniformly equicontinuous. The current counting proof does not force two-color bands at a fixed occupation fraction below one. It also does not control residuals that oscillate on vanishing angular scales, or force a nearly full thin grid from a general circle limit. The full conjecture remains open.
