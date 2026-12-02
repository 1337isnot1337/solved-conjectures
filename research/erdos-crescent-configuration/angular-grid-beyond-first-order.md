# Removing exact similarities rules out analytic families and bounded Fourier bandwidth

**Erdős #217, issue #1188. Partial geometric obstruction.** The [analytic first-order obstruction](analytic-angular-grid-perturbations.md) excludes thin-grid perturbations whose normalized leading profile is not an infinitesimal similarity. Its residual loophole can be closed for (i) any fixed jointly real-analytic one-parameter family sampled on the grid, and (ii) arbitrary varying coefficients in any fixed finite Fourier bandwidth. The required angular grid remains an assumption, not a conclusion.

Write the nominal grid points as $`e^{ix_i}`$, $`x_i=2\pi i/N`$, with at most one vertex per grid label and $`N=O(n)`$. The first-order obstruction applies equally to a complex expansion
```math
                        z_i=e^{ix_i}+h_n W(x_i)+o(h_n)
```
with $`h_n=o(1/N)`$, where $`W`$ is real-analytic as a complex-valued function of $`x`$. Indeed its radial and angular deviations are the real and imaginary parts of $`e^{-ix}W(x)`$ at that order. The conclusion in complex form is that $`W(x)=a+b e^{ix}`$ for constants $`a,b\in\mathbb C`$. Uniform approximation in the expansion may fail on $`o(n)`$ vertices, by the pin-loss bound in the previous checkpoint.

## Varying Fourier polynomials of bounded degree

Suppose the vertices are exact samples of
```math
                   Z_n(x)=\sum_{k=-K}^K c_{k,n}e^{ikx},
             \qquad \|Z_n-e^{ix}\|_\infty=o(1/N),
```
where $`K\ge1`$ is fixed, though the coefficients can vary arbitrarily with $`n`$. Each coefficient difference from $`e^{ix}`$ is $`o(1/N)`$, by its Fourier integral. In particular $`c_{1,n}\ne0`$ for large $`n`$. Apply the exact Euclidean similarity $`z\mapsto (z-c_{0,n})/c_{1,n}`$. It preserves the crescent property and general position. The new sampled family is $`e^{ix}+P_n(x)`$, where $`P_n`$ has zero coefficients at frequencies 0 and 1 and
```math
                    h_n=\|P_n\|_\infty=o(1/N).
```
If $`P_n=0`$, the samples are concyclic and cannot have size at least four. Otherwise take a subsequence along which $`P_n/h_n`$ converges uniformly to a Fourier polynomial $`W`$ of the same bounded degree. This uses boundedness of every normalized coefficient and finite-dimensional compactness. It gives $`\|W\|_\infty=1`$ and zero frequencies 0 and 1. The normalized expansion satisfies the first-order obstruction. It requires $`W=a+b e^{ix}`$, contradicting the two zero coefficients and norm one.

This also works if the normalized samples differ from the exact Fourier family by $`o(h_n)`$ uniformly after removing $`o(n)`$ outliers. In the case where the family itself is a similarity, one must still control the actual residual; arbitrary samples close to a similarity are not covered without a nonzero normalized analytic profile.

## Fixed analytic one-parameter families

Suppose instead that $`Z(x,\tau)`$ is $`2\pi`$-periodic in $`x`$, jointly real-analytic in a neighborhood of the compact circle at $`\tau=0`$, and $`Z(x,0)=e^{ix}`$. Take exact samples of $`Z(x,\tau_n)`$ with $`|\tau_n|=o(1/N)`$. Normalize the *family*, not just its leading jet, by
```math
 S(x,\tau)=\frac{2Z(x,\tau)-Z(0,\tau)-Z(\pi,\tau)}
                         {Z(0,\tau)-Z(\pi,\tau)} .
```
For small $`\tau`$ the denominator is nonzero. This is an exact similarity at each parameter and it gives $`S(0,\tau)=1,\ S(\pi,\tau)=-1`$, whether or not either anchor label is occupied.

If all Taylor coefficients in $`\tau`$ of $`S-e^{ix}`$ vanish, then by analytic continuation and compactness $`S=e^{ix}`$ on a strip about $`\tau=0`$, so the samples are concyclic. Otherwise let $`k\ge1`$ be the first nonzero order and let $`W(x)`$ be its coefficient. Uniform Taylor expansion on the compact circle gives
```math
                S(x,\tau_n)=e^{ix}+\tau_n^k W(x)+O(|\tau_n|^{k+1}).
```
Parameters $`\tau_n=0`$ themselves give only concyclic samples. On a subsequence with constant sign of $`\tau_n`$, the expansion is of the required form at positive scale $`h_n=|\tau_n|^k=o(1/N)`$, with profile $`W`$ or $`-W`$. The first-order obstruction requires $`W=a+b e^{ix}`$. But the exact anchor identities give $`W(0)=W(\pi)=0`$, so $`a=b=0`$, again a contradiction.

## Limit of the method

The key hypothesis is compactness of the first non-similarity deviations after division by their actual size, in a topology whose limits are analytic. Increasing Fourier bandwidth or smooth deviations flat in the family parameter need not satisfy that hypothesis. Neither argument excludes irregular near-grid perturbations, supplies the required regular grid from an arbitrary circle limit, or resolves the full conjecture.
