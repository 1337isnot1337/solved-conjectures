# Thin angular grids cannot use a fixed number of Fourier modes, even at growing frequencies

**Erdős #217, issue #1188. Partial geometric obstruction.** Suppose a sequence of crescents of size $`n\to\infty`$, after deleting $`o(n)`$ exceptions and applying similarities, consists of samples on distinct labels of the regular $`N`$-direction grid, with $`N/n\to1`$. The retained vertices are $`o(1/N)`$ from their corresponding nominal unit-circle points. There is no such sequence if their complex coordinates are exact samples of one Fourier polynomial per configuration with at most $`K`$ nonzero discrete modes, for fixed $`K`$. The mode indices can vary arbitrarily with $`n`$, including frequencies of order $`N`$. No equicontinuity or fixed bandwidth is needed.

Let $`z_i=\sum_{a\in S_N}c_a e^{2\pi iai/N}`$ on the full nominal grid $`i\in\mathbb Z/N\mathbb Z`$, with $`|S_N|\le K`$. Values at missing grid labels are not required to be actual vertices. Let $`d_n=o(n)`$ be the number of missing nominal labels. By [two-color band rigidity](angular-grid-two-color-rigidity.md), there are $`n/2-o(n)`$ isolated steps $`1\le k<N/2`$ whose retained edges use exactly two actual colors. For each such $`k`$, define on all labels
```math
            F_k(i)=|z_{i+k}-z_i|^2 .
```
Its discrete Fourier spectrum is contained in $`S_N-S_N`$, so it has at most $`K^2`$ frequencies. Let $`a,b`$ be the two distinct squared lengths observed on retained edges in that band.

## Fourier sparsity extends the two values across missing labels

On every label with both endpoints retained, the grid function $`G=(F_k-a)(F_k-b)`$ vanishes. Its possible support in label space thus has size at most $`2d_n`$. Its Fourier support has size at most $`(K^2+1)^2`$: each factor uses at most $`K^2+1`$ frequencies and multiplication adds the frequency indices. A nonzero grid function on $`N`$ labels satisfies
```math
 |\mathop{\mathrm{supp}}G|\,|\mathop{\mathrm{supp}}\widehat G|\ge N.
```
For completeness with a unitary discrete transform, $`\|\widehat G\|_\infty\le N^{-1/2}\|G\|_1\le N^{-1/2}|\mathop{\mathrm{supp}}G|^{1/2}\|G\|_2`$; bound its squared $`\ell^2`$ norm by the spectral size times that squared sup norm and use Parseval. Here $`2d_n(K^2+1)^2=o(N)`$, so $`G=0`$ on the entire grid. It follows that $`B=(F_k-a)/(b-a)`$ is a nonconstant zero-one function on $`\mathbb Z/N\mathbb Z`$, with Fourier support at most $`K^2+1`$.

## A sparse zero-one spectrum has bounded period

If a Fourier coefficient of $`B`$ at frequency $`j`$ is nonzero, the same is true at every frequency $`j'`$ of the same order $`d=N/\gcd(j,N)`$ (using order one for frequency zero). Indeed the unnormalized coefficient is the value of the integer polynomial $`\sum_i B(i) X^i`$ at a primitive $`d`$-th root of unity. The primitive roots have the same minimal polynomial over the rationals, so the polynomial either vanishes at all of them or at none. Hence every order $`d`$ occurring in the Fourier support satisfies $`\varphi(d)\le K^2+1`$.

The elementary bound $`\varphi(d)\ge\sqrt{d/2}`$ follows by prime factorization: each odd prime power $`p^a`$ contributes $`p^{a-1}(p-1)\ge \sqrt{p^a}`$, and the power of 2, if present, loses at most a factor $`\sqrt 2`$. Thus all occurring orders are at most $`2(K^2+1)^2`$. Let $`L_K`$ be the least common multiple of the positive integers through this bound. Every occurring character is unchanged on adding $`L_K`$ to a grid label, so $`B`$ is too. It has period $`g=\gcd(N,L_K)`$ on the cyclic grid. Each of its two level sets on the full $`N`$-label grid consequently has size $`qN/g`$ for some integer $`0\le q\le g`$.

## The original ranks cannot all fit those quantized sizes

For an isolated band, the retained occurrence count of either color differs from its full $`N`$-label level size by at most $`2d_n`$. None of its retained occurrences are in another step band. Its original rank adds at most $`3o(n)`$ edges incident on deleted vertices, because every fixed color has degree at most three at every vertex in general position. Thus its original rank lies within $`o(n)`$, uniformly in the two-color bands, of one of the values $`qN/g`$. The denominator $`g`$ divides the fixed integer $`L_K`$; even the common finer grid of values $`qN/L_K`$ yields only a fixed number of reference sizes. Their $`o(n)`$-neighborhoods contain only $`o(n)`$ distinct integer ranks, but the isolated two-color bands use $`n-o(n)`$ distinct ranks. This is a contradiction.

The exact Fourier hypothesis is important: a tiny unmodeled error may turn each of two almost constant chord levels into many exact distances or destroy the exact zero-one identity on the retained labels. This result rules out a class of rapid perturbations but not arbitrary thin grids or the full conjecture.
