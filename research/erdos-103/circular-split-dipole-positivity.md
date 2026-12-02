# Split-metric tests and a symmetric larger-cable positivity theorem

Partial result for [Erdős #103](https://www.erdosproblems.com/103), [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1. The result supplies a stronger planar test than the [triple Schur signs](five-dipole-triple-test-obstruction.md). Symmetry is a hypothesis of the larger positivity theorem, not a property of arbitrary optimizers.

## Inverse dipole response is a sum over signed circular intervals

Let $`L`$ be the conductance Laplacian of the connected plane contact network, and let $`B`$ have columns $`e_{a_i}-e_{b_i}`$, where $`a_0,\ldots,a_{m-1},b_0,\ldots,b_{m-1}`$ are consecutive terminals in circular order. The inverse of the fixed-difference response $`S`$ is the current-to-voltage matrix $`R=B^{\mathsf T}L^+B`$: injecting currents $`Bz`$ produces potential differences $`Rz`$. For boundary terminal resistances $`\rho_{uv}=(e_u-e_v)^{\mathsf T}L^+(e_u-e_v)`$, this is
```math
 R_{ij}=\tfrac12(\rho_{a_i b_j}+\rho_{b_i a_j}
                    -\rho_{a_i a_j}-\rho_{b_i b_j}).
```
By [Forcey's circular split theorem, Theorems 3.7 and 4.2](https://www.math.uakron.edu/~sf34/kron.pdf#page=9), $`\rho_{uv}`$ is a nonnegative weighted sum of separation indicators of circular splits in this boundary order. For each split choose its smaller terminal interval $`I`$ (either half when tied), so its length $`k`$ is at most $`m`$. Substitution above gives
```math
 R=\sum_I w_I s_I s_I^{\mathsf T},
 \qquad (s_I)_i={\bf1}_{a_i\in I}-{\bf1}_{b_i\in I},\qquad w_I\ge0 .
```
An interval of length $`k\le m`$ includes at most one of the two terminals of each pair. Its signed indicator $`s_I`$ therefore consists of $`k`$ ones in consecutive positions of the **signed** circular indexing, with a sign flip when a label is shifted across the end of the half-cycle. This is a necessary condition; no assertion of an electrical realization is made from it.

## Regular matching with rotation-equivariant inverse response

Assume the oriented diameter directions are $`D_i=(\cos(i\pi/m),\sin(i\pi/m))`$ up to global rotation, that the cable conductances $`\mu_i=\mu`$ are all the same, and that $`R`$ commutes with shifting the cable indices by one with a sign flip at the end. This last hypothesis concerns the response and does not require the sites themselves to be rotated copies. Then $`S-\mu I\succeq0`$ for every $`m\ge2`$.

Indeed, the signed shift diagonalizes on the orthonormal complex modes
```math
 u_p(i)=m^{-1/2}e^{i p i\pi/m},\qquad p=1,3,\ldots,2m-1.
```
The normalized inverse response $`A=\mu R`$ commutes with the shift and so is diagonal in the same basis. Equilibrium gives $`A D=D`$, hence the eigenvalues at $`p=1,2m-1`$ are one. Each length-$`k`$ interval contributes to the diagonal modal energy a nonnegative weight times
```math
 \frac1m\left|\sum_{j=0}^{k-1}e^{i p j\pi/m}\right|^2 .
```
For every $`k\le m`$ this is maximized at $`p=1,2m-1`$. To see it, write $`x_0=\pi/(2m)`$, and reduce $`p x_0`$ by reflection into $`x\in[x_0,\pi/2]`$; the comparison is between $`|\sin(kx)|/\sin x`$ and its value at $`x_0`$. For $`k=1`$ it is constant. For $`k\ge2`$ the positive first lobe on $`0<x<\pi/k`$ is strictly decreasing, by logarithmic differentiation and strict decrease of $`t\cot t`$ for $`0<t<\pi`$. On $`x\ge\pi/k`$ the ratio is at most $`1/\sin(\pi/k)\le k/2`$, while its value at $`x_0`$ is at least $`2k/\pi>k/2`$ since $`kx_0\le\pi/2`$. At $`x=\pi/k`$ the ratio is zero. Thus all eigenvalues of $`A`$ are at most one. Inverting the positive definite matrix proves the assertion. If any interval of length at least two has positive weight, all modes outside the two coordinate lists have eigenvalue strictly below one. Otherwise $`A`$ is diagonal, and $`AD=D`$ forces $`A=I`$.

## Rejecting the specific abstract five-cable countermodel

For $`m=5`$, equal $`\mu`$ and the regular directions, even without equivariance the normalized inverse response satisfies $`u_5^*A u_5\le u_1^*A u_1`$: the above modal energy comparison holds on each interval, without needing the modes to be eigenvectors. Equilibrium makes the right-hand side one. The abstract example from the triple-sign obstruction has $`W D=D`$ and $`W u_5=(1-1/200)u_5`$, so $`W^{-1}`$ violates this necessary inequality. In the convention $`W=\mu^{-1}S`$ for equal cable weights, it is therefore not realizable by a disk network. The same conclusion holds for its specified normalization $`\mu_i=1`$. Since this example itself commutes with the signed shift, the symmetric theorem also rules it out directly.

For non-equivariant networks the interval comparison only controls individual Fourier diagonal entries; it does not control their off-diagonal couplings. Irregular directions and unequal cable weights introduce additional issues. General PSD and the full packing conjecture remain open.
