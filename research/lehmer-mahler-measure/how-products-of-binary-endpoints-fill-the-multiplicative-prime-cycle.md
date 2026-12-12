# How products of binary endpoints fill the multiplicative prime cycle

Let $`P`$ be the monic irreducible polynomial of a nontorsion algebraic unit $`\alpha`$, of degree $`d`$ and logarithmic Mahler measure $`H=\ln M(P)`$. At an odd prime $`p`$ put $`Q=\ln p`$ and $`n=\lceil\log_2p\rceil`$. Allow the polynomials to vary and assume
```math
                H\longrightarrow0,\qquad d\ln(2n)=o(nH).
```
At any root $`x`$ of $`P`$ modulo $`p`$, take the endpoint $`X=\sum_{i<n}B_i x^i`$ of independent fair bits, and let $`\mu`$ be its law conditional on $`X\ne0`$. For every integer $`k\ge1`$, let $`\nu_k`$ be the law on $`\mathbb F_p^\times`$ of the product of $`k`$ independent samples from $`\mu`$. Uniformly in $`k`$, in the reducing root, and in the Rényi order $`0\le s\le\infty`$, with Shannon entropy at $`s=1`$,
```math
             H_s(\nu_k)=(1+o(1))\min\{knH,Q\}.                            \tag{1}
```
In particular multiplying about $`(\ln 2)/H`$ independent nonzero words gives largest atom $`p^{-1+o(1)}`$. No prime or order exclusions enter the count. The conclusion applies to any sequence satisfying the displayed assumptions; the existence of nontorsion units with $`H\to0`$ remains open.

## Entropy of one word and reduction of products

Write $`K=\mathbb Q(\alpha)`$ and $`\mathcal S`$ for the set of length-$`n`$ ordinary binary sums in $`K`$. For all $`a\in\mathcal S`$ and embeddings $`\sigma`$ one has $`|\sigma a|\le n\max(1,|\sigma\alpha|)^{n-1}`$. Set
```math
          W=d\ln n+(n-1)H=(1+o(1))nH.
```
For a nonzero word value this implies $`1\le |N_{K/\mathbb Q}a|\le e^W`$ and $`-W\le\ln|\sigma a|\le W`$ at every embedding. The latter lower bound follows by bounding the product at all the other embeddings. Embedding coordinates in half-unit cells gives $`|\mathcal S|\le\exp(W+O(d))`$, since two different algebraic integers in a cell would have a nonzero integral difference norm of modulus below one. The largest native binary atom is at most $`e^{-nI(H)}`$, where $`I(H)=H+O(H^2)`$. Consequently the probability of native zero is at most this quantity. Conditioning on a nonzero value leaves largest atom at most $`\exp[-(1-o(1))nH]`$. Here $`nH\to\infty`$ by the degree hypothesis. [Native largest-fiber estimate](the-sharp-lehmer-bound-and-signed-polynomial-gcds.md#a-bound-on-the-largest-binary-word-fiber) · [Embedding count](from-one-heavy-binary-fiber-to-the-entire-prime-cycle-entropy-profile.md#following-the-same-source-to-later-widths)

The difference of two products of $`k`$ native words has absolute norm at most $`2^d e^{kW}`$. If this difference is nonzero and the reductions agree, its norm is divisible by $`p`$. Indeed the resultant with the monic minimal polynomial is this norm and the polynomials share $`x`$ modulo $`p`$. Thus all product equalities are exactly the native ones for
```math
                    kW+d\ln2\lt Q.                                           \tag{2}
```
This also identifies native zero with modular zero at width $`n`$. In particular the conditioning used in (1) agrees at every reduction. We bound the number of *ordered factorizations into nonzero endpoint values*, allowing every permutation of the factors.

## How many native factorizations one value admits

For a fixed nonzero product $`z\in K`$ of $`k`$ word values, factor its principal ideal in the full ring of integers $`\mathcal O_K`$. The log of its absolute ideal norm is at most $`kW`$. We show that uniformly for $`1\le k\le Q/W`$ the number of ordered tuples of nonzero native word values with this product is $`\exp(o(kW))`$.

First count the prime ideals of norm at most $`L=\exp(\sqrt{\ln(2n)})`$. For a rational prime $`\ell`$ and prime ideals above it, partition their residue images of $`\alpha`$ by their monic irreducible polynomials over $`\mathbb F_\ell`$. In the product of residue fields the image of $`\mathbb F_\ell[\alpha]`$ has dimension the sum of the degrees of the distinct polynomials, by the Chinese remainder theorem. The full residue algebra has dimension the sum of the residue degrees. The difference bounds the number of repeated occurrences of residue polynomials and is at most $`v_\ell([\mathcal O_K:\mathbb Z[\alpha]])`$. Indeed the quotient of these residue spaces is a quotient of $`\mathcal O_K/(\mathbb Z[\alpha]+\ell\mathcal O_K)`$, as reduction from the maximal order onto the product of all the residue fields is surjective.

For the distinct polynomials represented at norm at most $`L`$, a polynomial of degree $`f`$ requires $`\ell^f\le L`$. Summing the crude counts $`\ell^f`$ over such $`f`$ and $`\ell`$ costs $`O(L^2)`$ in total. The repeated ones cost at most $`O(\ln|\mathrm{disc}\,P|)`$ by the order-index identity. Hadamard's inequality on the Vandermonde rows gives $`|\mathrm{disc}\,P|\le d^d M(P)^{2(d-1)}`$. Thus the number $`J`$ of small prime ideals satisfies
```math
                 J\ll L^2+d\ln(2d)+dH=o(W).                               \tag{3}
```
Here $`d\le n`$ eventually, and Dobrowolski's bound gives $`1/H\ll(\ln(2d))^3`$. This makes $`L^2=o(nH)`$ and $`\ln(2k)=O(\ln\ln(3n))`$ in the range under consideration. [Dobrowolski's lower bound](https://doi.org/10.4064/aa-34-4-391-401)

The sum of the exponents of the small ideals in $`(z)`$ is at most $`kW/\ln2`$. Distributing these exponents across $`kJ`$ slots in the ordered factors, even allowing every distribution of that total or less, gives log count $`O(kJ\ln(2+W/J))=o(kW)`$ by stars and bars. With $`J=0`$ there is nothing to assign. At norms above $`L`$ the total multiplicity is at most $`kW/\ln L`$. Assign each of these copies to one of the $`k`$ ordered factors at log cost at most $`kW\ln k/\ln L=o(kW)`$. Hence only $`\exp(o(kW))`$ ordered ideal factorizations can occur.

It remains to count possible generators for each assigned ideal. The logs of the embedding moduli of every word generator lie in $`[-W,W]^d`$. Two generators of the same ideal have unit ratio. If this ratio is nontorsion, the two vectors have sup distance at least $`c/[d(\ln(2d))^3]`$, again by Dobrowolski: summing the positive embedding logs of the ratio gives at least its own log Mahler measure, including repeated embeddings when its field is smaller. A packing by cubes now gives at most $`\exp(O(d\ln(2n)))`$ classes up to roots of unity. The roots of unity in a field of degree $`d`$ are cyclic of order at most $`2d^2`$, since $`\varphi(m)\ge\sqrt{m/2}`$ for every $`m`$. Thus even after multiplying the generator count across all $`k`$ ideals the additional log cost is $`O(kd\ln(2n))=o(kW)`$. This proves the claimed representation bound.

## The saturation time and multiplicative characters

Before (2) ceases to hold, each tuple of independent conditioned words has probability at most $`\exp[-(1-o(1))knH]`$. Summing over the native factorizations preserves this bound since $`W\sim nH`$. This lower bound on min-entropy is uniform. For every $`k`$, the support bound from one word gives
```math
 H_0(\nu_k)\le\min\{\ln(p-1),\,k(W+O(d))\}.
```
Take $`k_0=\lfloor(Q-d\ln2-1)/W\rfloor`$. Then $`k_0\to\infty`$ and $`k_0nH=(1+o(1))Q`$ since $`W=o(Q)`$. For $`k\ge k_0`$ convolution on $`\mathbb F_p^\times`$ cannot increase the largest atom. The lower entropy bound at $`k_0`$ and the support upper bound therefore prove (1) for every $`k`$ and every indicated entropy order.

Finally put $`\widehat\mu(\chi)=\sum_{y\ne0}\mu(y)\chi(y)`$ for a multiplicative character. For every $`0\le\theta\le1`$,
```math
 \#\{\chi:|\widehat\mu(\chi)|^2\ge e^{-\theta nH}\}
                         \le p^{\,\theta+o(1)} .                           \tag{4}
```
Indeed orthogonality gives $`\sum_\chi|\widehat\mu(\chi)|^{2k_0}=(p-1)\sum_y\nu_{k_0}(y)^2=\exp(o(Q))`$ by (1). Each character in (4) contributes at least $`\exp(-\theta k_0 nH)`$ to the left side, uniformly in $`\theta`$.
