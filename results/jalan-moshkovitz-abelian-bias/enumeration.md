# The case where the group can be enumerated

Let $H$ be abelian of order $N>1$ and let $0<\epsilon<1$ be dyadic. In time polynomial in $N$ and $1/\epsilon$, we can find a symmetric subset of bias at most $\epsilon$ with at most $O((\log N)/\epsilon^2)$ elements. We use this only where $N$ is bounded by a polynomial in the desired output bound. This elementary conditional-expectation argument is included to ensure distinctness without numerical assumptions.

Set $L=\lceil\log_2 N\rceil$ and $m=\lceil4096 L/\epsilon^2\rceil$. Take the whole group if $N\le m$. Otherwise, regard the orbits $O$ of negation as independently selected with probability $r=m/N$, with indicators $I_O$. Write $n=\sum_O I_O |O|$.

Use one test vector $b_O=|O|$ for size. For each nontrivial character use rational numbers $b_O$ with
```math
 |b_O|\le|O|,\qquad
 \left| b_O-\sum_{x\in O}\chi(x)\right|\le\epsilon |O|/32 .
```
The orbit sum is real. Rational approximation to the cosine of a rational multiple of $2\pi$ followed by clipping to $[-1,1]$ suffices per point. For instance use the alternating series for $\pi/4$ with $O(1/\epsilon)$ terms and the cosine Taylor series on a bounded interval, carrying rational arithmetic.

For both signs of every vector take the potential
```math
 \frac{\prod_O(1\pm u b_O I_O)}{\prod_O(1\pm u b_O r)},
 \qquad u=\epsilon/64 .
```
Each has expectation one. Choose the indicators successively to keep the conditional expectation of their sum from increasing, which amounts to substituting $r$ for every unchosen indicator. Products are rational of polynomial bit length. The final sum is at most $2N$.

For either sign the natural logarithm of one potential is at least
```math
 \pm u\sum_O b_O(I_O-r)-2u^2 n ,
```
by $\ln(1+x)\ge x-x^2$ for $|x|\le1/2$, $\ln(1+x)\le x$ and $b_O^2\le2|O|$. The size vector forces $m/2\le n\le2m$, since outside this interval an appropriate sign would give a logarithm greater than $um/4>\ln(2N)$.

If a character violated the bias bound, its centered rational sum would have absolute value at least $\epsilon n-\epsilon(n+m)/32\ge\epsilon m/4$, using that the full character sum vanishes. One sign would therefore give log at least $u\epsilon m/4-4u^2m\ge u\epsilon m/8>\ln(2N)$. Thus the selected union of orbits has the required bias.
