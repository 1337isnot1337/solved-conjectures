# From one heavy binary fiber to the entire prime-cycle entropy profile

In $`\mathbb F_p`$ let $`x\ne0`$ and let $`\mu_N`$ be the law of $`\sum_{j=0}^{N-1}b_jx^j`$ for independent fair bits. Write $`S_N`$ for its support and $`Y=\log p`$. The Rényi entropies $`H_q(\mu_N)`$ range from $`\log |S_N|`$ at order zero to $`-\log\max_a\mu_N(a)`$ at order infinity, with Shannon entropy at order one. All logarithms are natural.

Inspect a single width $`n`$ as $`p,n\to\infty`$. Put $`E=-\log\max_a\mu_n(a)`$ and $`\theta=E/n`$. Suppose $`\theta\to0`$ and $`\varphi(\mathrm{ord}_p x)>n`$. Among the signed polynomials vanishing at $`x`$ choose one of shortest span $`s`$, trim its initial zeros and normalize to be monic. Write $`w`$ for the number of its nonzero coefficients. Assume
```math
              s\log(2+s)+E\log(2+w)=o(Y).                               \tag{1}
```
One sufficient condition using only the observed atom and width is $`E\log(2+n)=o(Y)`$. In particular at $`n\asymp\log p`$ it suffices that $`\theta\log(2+n)\to0`$. A short return exists because a collision-free window has $`\theta=\log2`$. The first $`s`$ fair bits have distinct values, so convolution with the remaining bits gives $`s\log2\le E`$.

There is a unique irreducible factor $`P`$ of the chosen signed polynomial with $`P(x)=0\bmod p`$. Its roots are nontorsion algebraic units, its degree $`d`$ is at most $`s`$, and $`H=\log M(P)\le\theta+O(\theta^2)`$. For every width $`N\ge0`$, simultaneously for $`0\le q\le\infty`$,
```math
 \frac{H_q(\mu_N)}{Y}
    =\min\{NH/Y,1\}
       +O\!\left(H+\frac{d\log(5+5Y/H)+H}{Y}\right).                  \tag{2}
```
The error tends to zero. In particular let $`T`$ be the first width at which there are at least $`\sqrt p`$ distinct subset sums. Then
```math
 \sup_{N\ge0,\ 0\le q\le\infty}
 \left|\frac{H_q(\mu_N)}{\log p}-\min\{N/(2T),1\}\right|\longrightarrow0.
                                                                         \tag{3}
```
Both axes in (3) can be read directly in the prime cycle. For any fixed $`0<a<1`$, the first width at which $`|S_N|\ge p^a`$ and the first width at which every atom is at most $`p^{-a}`$ are each $`(2a+o(1))T`$. The terminal value one in (3) corresponds to entropy $`\log p-o(\log p)`$.

## Finding the factor from the observed atom

Let $`F`$ be the trimmed return. It has leading and constant coefficients of absolute value one. Jensen's inequality and Parseval give $`M(F)\le\sqrt w`$. The squarefree part $`B`$ of $`F`$ is monic integral of degree at most $`s`$ and $`M(B)\le M(F)`$. The Vandermonde determinant and the Euclidean column norm bound give $`|\mathop{\mathrm{disc}}B|\le s^s M(F)^{2s-2}`$ (with value one in degree one). Indeed the row at a root $`z`$ has norm at most $`\sqrt{\deg B}\max(1,|z|)^{\deg B-1}`$. By (1) and $`w\le s+1`$, the nonzero discriminant is smaller than $`p`$. Hence the distinct irreducible factors cannot both have $`x`$ as a root modulo $`p`$. At least one does. A cyclotomic factor $`\Phi_j`$ of degree at most $`s<n<\varphi(\mathrm{ord}_p x)`$ is impossible. If $`p\mid j`$ then $`\varphi(j)\ge p-1`$. Otherwise its roots modulo $`p`$ have order $`j`$. Thus its marked factor is a unit polynomial with $`H>0`$.

Fix a complex root $`\alpha`$ of $`P`$. At width $`k`$ every nonzero native difference has nonzero integral norm of absolute value at most $`k^d e^{(k-1)H}`$, by multiplying the bounds at its conjugates. A modular collision forces $`p`$ to divide the norm. Thus the entire binary partition, including its atom probabilities, is the native one whenever this bound is below $`p`$. For native fair bits the largest atom at every width $`k`$ is at most $`e^{-kI(H)}`$, with
```math
 v=\sqrt{1-e^{-2H}},\qquad I(H)=v\,\mathrm{arctanh}(v)-H.
```
The function $`I`$ is increasing, $`I(H)=H+O(H^2)`$ near zero, and $`I(H)/H\gg1/(1+H)`$ for all $`H>0`$. [Finite-width Gaussian atom estimate](the-sharp-lehmer-bound-and-signed-polynomial-gcds.md#a-bound-on-the-largest-binary-word-fiber)

Set $`A=d\log(5+5Y/H)`$. Then $`A=o(Y)`$. Indeed $`d\log(2+d)=o(Y)`$ by (1), which implies $`d\log(2+Y)=o(Y)`$ by splitting at $`d=\sqrt Y`$. Dobrowolski's degree bound gives $`H\gg(\log(2+d))^{-3}`$, so adding $`\log^+(1/H)`$ inside this estimate costs $`o(Y)`$. Also $`H\le(\log w)/2=o(Y)`$. The norm test therefore holds through $`J=\lfloor Y/(2H)\rfloor`$ for large primes. If $`n\ge J`$, monotonicity of the negative log largest atom under convolution gives $`E\ge JI(H)\gg Y/\log(2+w)`$, contrary to (1). Thus $`n<J`$, the complete observed partition lifts, and $`I(H)\le\theta`$. This forces $`H\le\theta+O(\theta^2)`$ as claimed. If several shortest signed polynomials were available, the partition equality shows that $`P`$ divides each one, so their marked factor is the same. [Dobrowolski's degree bound](https://doi.org/10.4064/aa-34-4-391-401)

## Following the same source to later widths

Put $`N_0=\lfloor(Y-A)/H\rfloor`$, positive eventually. All signed relations through that width are precisely the integer multiples of $`P`$ among the signed word differences. Indeed $`N_0\le Y/H`$, and the norm bound remains strictly below $`p`$. Convolution after $`N_0`$ cannot increase the largest atom. Consequently
```math
                    H_\infty(\mu_N)\ge I(H)\min\{N,N_0\}.              \tag{4}
```
For the upper bound count the native binary sums in embedding coordinates. At modulus $`r`$ each coordinate has absolute value at most $`N\max(1,r)^{N-1}`$. Partition real coordinates, and real and imaginary parts at complex places, into half-open intervals of length $`1/2`$. Two different algebraic integers in one cell would give an integer norm of modulus strictly between zero and one. Counting cells, and then reducing modulo $`p`$, gives
```math
             H_0(\mu_N)\le\min\{Y,NH+d\log(2+4N)\}\qquad(N\ge1).       \tag{5}
```
For $`N\le Y/H`$, the extra term in (5) is at most $`A`$. Above that width use the upper bound $`Y`$. In (4) the floor costs at most $`H`$, and replacing $`I(H)`$ by $`H`$ costs $`O(HY)`$ uniformly since $`N_0\le Y/H`$. All Rényi entropies lie between these two bounds. This proves (2), including $`N=0`$ separately.

For $`q\le2`$ one can replace the $`O(H)`$ term in (2) by $`O(H^2)`$ using the native bound $`H_2\ge N(H-O(H^3))`$ through $`N_0`$ and monotonicity of collision entropy under convolution afterwards. For support alone the error term even has order $`O(H^{-3/2}\exp(-\pi/(2(e^H-1))))`$ in place of $`O(H)`$. The native binary support rate is at least $`H-O(H^{-1/2}\exp(-\pi/(2(e^H-1))))`$, and subadditivity makes the same rate a lower bound at every finite width. [Binary collision estimate, equation (5)](biased-binary-differences-and-the-largest-polynomial-residue-class.md) · [Binary support estimate with alphabet parameter one](the-sharp-lehmer-bound-and-signed-polynomial-gcds.md#several-consecutive-digits)

Write $`\eta`$ for the error bound in (2). Apply it at $`T`$ and $`T-1`$ using $`q=0`$. The threshold exists by (4) for large primes, and $`TH/Y=1/2+O(\eta+H/Y)`$. Replacing $`NH/Y`$ by $`N/(2T)`$ inside the minimum changes the curve by $`O(\eta+H/Y)`$ uniformly even above the threshold. The fixed-$`a`$ hitting times follow from this uniform estimate and monotonicity. The derivation supplies a measured time scale for an exceptional cycle. A positive lower bound on $`H`$ independent of the initial multiplier is still needed for Lehmer's conjecture.
