# D1 — Independent reading of the definitions

The namespace is `Prove2MeErdosPolynomialSampling`. All lengths and degree parameters are natural numbers, including zero. Write $`I_k=\{0,\ldots,k-1\}`$, with $`I_0=\varnothing`$. A complex tuple of length $`k`$ is a function on $`I_k`$. The norm of a complex number is its usual real modulus.

## IsUnitTuple

For every length $`m`$ and every complex tuple $`x`$ of length $`m`$, this means that $`|x_i|=1`$ for every $`i\in I_m`$. Entries may coincide. The empty tuple qualifies.

## IsSamplingMinimum

Fix any $`n`$, any complex tuple $`w`$ of length $`n+1`$, and any real number $`a`$. There is no restriction here on the moduli or distinctness of the samples $`w_j`$.

For a tuple $`z`$ of length $`n`$ having all entries on the unit circle, form
```math
P_z(t)=\prod_{i\in I_n}(t-z_i),\qquad
M_w(z)=\max_{j\in I_{n+1}} |P_z(w_j)|.
```
The polynomial is monic with each indexed factor included once, so repeated roots count with multiplicity. Take the modulus of the product at each sample. There is no additional scale factor, averaging or power applied to this modulus.

The predicate says that $`a`$ is the least element of the set of all real numbers $`M_w(z)`$ obtained this way. In detail, a real $`r`$ enters the set if there exists such a tuple $`z`$ for which every sample modulus is at most $`r`$ and some sample modulus equals $`r`$. The number $`a`$ must itself enter the set and must be at most every member of it. Thus both extrema require attainment, with a single tuple used across all samples in each maximum. Ties are allowed. For $`n=0`$, the unique empty root tuple gives the empty product $`1`$ at the sole sample, so exactly $`a=1`$ qualifies.

## IsRegularDesign

For every natural $`N`$ and every complex tuple $`w`$ of length $`N`$, two conditions must hold together.

1. For all $`j,k\in I_N`$, equality $`w_j=w_k`$ implies $`j=k`$.
2. There exists one complex number $`u`$ of modulus one such that $`w_j^N=u`$ for every $`j\in I_N`$.

For positive $`N`$ these are all the distinct $`N`$-th roots of a common unit complex number in any order. The phase is free. For $`N=1`$ the sole entry can be any unit complex number. For $`N=0`$ the empty tuple qualifies since injectivity and the indexed equations are vacuous and one can choose $`u=1`$.

## sharpValue

For every natural $`n`$, set $`N=(n\text{ converted to a real number})+1`$. The real value is
```math
N\sin\!\left(\frac{\pi}{2N}\right).
```
The sine uses radians, the full product $`2N`$ is the denominator, and the outside multiplier is $`N`$. Here $`N\ge 1`$, and at $`n=0`$ the value is $`1`$. This definition is marked noncomputable.
