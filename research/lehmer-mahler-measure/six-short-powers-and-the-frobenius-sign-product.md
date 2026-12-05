# Six short powers of a small Mahler unit at every rational prime

Let $`\alpha`$ be a nontorsion algebraic unit, $`K=\mathbb Q(\alpha)`$, $`d=[K:\mathbb Q]`$ and $`h=\log M(\alpha)`$. Choose at most six distinct integer exponents in a window of width $`E`$. Put $`L=Eh/d`$. If
```math
                       \max(h,L)\lt 1/6400,
```
the corresponding powers of $`\alpha`$ extend together to an integral basis of $`O_K`$. In particular they are linearly independent modulo $`pO_K`$ at **every** rational prime, with ramification allowed. In characteristic two alone, a dependence on at most six powers requires $`L\ge1/4608`$, with no additional hypothesis on $`h`$.

The improvement from five to six terms uses Frobenius. The sign product at one set of exponents can exceed its target on the complex unit circle. A binary relation supplies a second sign product at the doubled exponents, and their product has a uniform margin. [Five-power theorem, angular coefficient bounds and the single-product obstruction](primitive-lattices-from-five-short-powers-of-a-small-mahler-unit.md).

## A simultaneous inequality on the complex polydisk

Use the 32 sign vectors $`\varepsilon\in\{-1,1\}^6`$ with first sign positive. On the closed unit polydisk in six complex variables,
```math
 \left(\prod_{k=1}^2\prod_{\varepsilon}
          \left|\sum_{j=1}^6\varepsilon_j w_j^k\right|\right)^{1/64}
              \le 2e^{-1/256}.
```
The joint product inside the root is the modulus of a polynomial, so it suffices to prove this on the distinguished boundary. Here the proof uses finite integer interval arithmetic in five angles. The [standalone certificate verifier](verify_six_sign_doubling.cpp) uses outward-rounded dyadic intervals throughout. Compile with `c++ -std=c++17 -O3 verify_six_sign_doubling.cpp -o /tmp/verify_six_sign_doubling` and run `/tmp/verify_six_sign_doubling`.

For completeness, let $`Q_{k,\varepsilon}`$ denote the squared modulus of the sign sum. The quantity to bound is the sum of its logs over all 64 factors. A zero factor proves the bound at that point. A common rotation, independent changes of sign, and permutations preserve the product. Thus one angle can be zero and the remaining five can be ordered on a circle of circumference $`\pi`$. Put a largest empty gap last. Reflection lets the first gap be at most the gap immediately before that last gap. The verifier discards only cells inconsistent with these weak inequalities, so coincidences and ties are included.

At each cell center choose a positive height $`a_{k,\varepsilon}=2^{j/16}`$ for every factor and apply
```math
             \log Q\le\log a + Q/a-1 .
```
The right-hand side summed over a cell is bounded using its value and gradient at the center. Each varying term is a multiple of $`\cos(k(\theta_i-\theta_j))`$. Its coefficient is twice the sum of $`\varepsilon_i\varepsilon_j/a_{k,\varepsilon}`$ over the signs, which the verifier computes by a Walsh transform. The absolute Taylor remainder for this cosine is at most half the square of the change in its argument. The verifier adds the gradient bound after summing over signs and both powers. It computes the dyadic angle table by half-angle identities, $`2^{1/16}`$ by four square roots, and encloses $`\log2`$ by the positive series for $`2\mathop{\rm arctanh}(1/3)`$.

A cell is certified only when the upper endpoint is strictly below $`128\log2-1/2`$. The numbers of admissible cells visited at depths zero through seven are $`1,6,46,325,3523,51235,258441,1936`$. The numbers certified at those depths are $`0,0,0,1,379,38829,258331,1936`$. Every child of an uncertified cell is tested. The resulting bound on the log of the **squared** product gives the stated exponent after division by $`128`$.

## Passage to the maximal order

Translate the exponents by a common integer so that Translate the exponents 0\le e_i\le E`$. This multiplies all columns by a unit. Suppose first that some subset of $`k\le6`$ columns has a binary dependence. Discard coefficients zero modulo two. Then the ordinary sum of the remaining powers belongs to $`2O_K`$, and so does the sum of their squares by Frobenius. All independent changes of sign in either sum preserve divisibility by two. If one of these signed sums vanishes in characteristic zero, it is an integer polynomial relation of width at most $`2E`$ on at most six powers. The coefficient bound gives $`2L\ge1/(64\cdot6^2)`$ in that case. [Coefficient correlation inequality (1)](a-coefficient-correlation-bound-for-every-multiple-of-a-small-measure-factor.md).

Otherwise each signed sum and its doubled-exponent counterpart has absolute norm at least $`2^d`$. At each embedding with $`z=\sigma(\alpha)`$ put $`w_i=z^{e_i}/\max(1,|z|)^E`$. Use zeros in unused slots. Repeated factors then occur with the indicated multiplicities. Removing the normalization over every embedding costs $`M(\alpha)^{96E}`$ because there are 32 factors at each of exponents one and two. Hence
```math
               2 \le e^{3L/2}\,2e^{-1/256},
               \qquad L\ge 1/384 .
```
The two alternatives give the stated unconditional binary bound.

Under the hypothesis $`\max(h,L)<1/6400`$, the same coefficient inequality gives rational independence. If an odd prime divides the index of the lattice of powers in its saturation, center the coordinates of a nonzero order-$`p`$ coset after multiplying by each nonzero scalar mod $`p`$. Some lift $`c`$ has squared Euclidean norm at most $`6(p+1)/(12p)\le2/3`$. It represents a nonzero algebraic integer. Applying the normalized squared-norm inequality from the five-column argument with $`k\le6`$ gives
```math
 1\le e^{2L}\frac23
 \left[1+5\left(\frac{15}{2}\sqrt{\max(h,L)}+2\max(h,L)\right)+24L\right]
 \lt \frac{3200}{3199}\frac23
 \left[1+5\left(\frac{15}{160}+\frac{2}{6400}\right)+\frac{24}{6400}\right]
 \lt 1 .
```
Here $`e^x\le1/(1-x)`$ for $`0\le x<1`$. This excludes every odd index prime, and the binary bound excludes two. The saturated free subgroup is a direct summand of $`O_K`$, proving the integral basis statement. [Odd-prime averaging and squared-norm inequality (3)](primitive-lattices-from-five-short-powers-of-a-small-mahler-unit.md#odd-primes).

## A lower bound from the coefficients modulo a prime

Let $`P`$ be the minimal polynomial of $`\alpha`$ and let $`Q`$ be any integer polynomial divisible by $`P`$. If its reduction modulo a rational prime $`p`$ is nonzero and has at most six terms in exponent width $`E`$, evaluating at $`\alpha`$ supplies a dependence in $`O_K/pO_K`$. Consequently
```math
                 \log M(\alpha)\ge\frac{1}{6400\max(1,E/d)} .
```
At two the stronger bound is $`d/(4608E)`$. In particular every nontorsion unit whose minimal polynomial has at most six odd coefficients satisfies $`\log M(\alpha)\ge1/4608`$, irrespective of its degree or of the number and size of its even coefficients. Here the two end coefficients are odd, so $`E=d`$.

This also bounds classes with arbitrarily many odd coefficients. Suppose the exponents of the odd coefficients form at most three disjoint arithmetic progressions with the same positive difference $`m`$. The same argument works for their symmetric difference. In characteristic two, multiplying one progression by $`1+X^m`$ leaves just its two ends, with the last exponent increased by $`m`$. Thus $`(1+X^m)P`$ has at most six terms after reduction and gives
```math
                 \log M(\alpha)\ge \frac{d}{4608(d+m)} .
```
One can take $`m\le d`$ whenever some progression has at least two terms. Singleton progressions already satisfy the preceding bound. In particular the entire class has a uniform gap of $`1/9216`$ in logarithmic measure. For three consecutive runs of odd coefficients the displayed estimate uses $`m=1`$. An established stronger constant applies to the special case where all coefficients are odd. [Borwein, Dobrowolski and Mossinghoff, Lehmer’s problem for polynomials with odd coefficients](https://annals.math.princeton.edu/2007/166-2/p02).

## What this implies for the dimension

Take the consecutive powers from zero through $`N-1`$ with $`(N-1)h/d<1/6400`$ and $`h<1/6400`$. Write $`r_p`$ for the dimension of the residue algebra generated by the image of $`\alpha`$ in $`O_K/pO_K`$. Two different coefficient vectors supported on at most three of these coordinates have distinct images since their difference has support at most six. Thus
```math
          p^{r_p}\ge \sum_{i=0}^3 (p-1)^i\binom Ni.
```
For each fixed $`p`$ this raises the necessary rank to at least $`3\log_p(d/h)-O_p(1)`$ on any putative sequence with $`h\to0`$. The general upper bound $`r_p\le d`$ allows this growth.

The same pointwise Frobenius argument has an explicit limit at seven. Take three entries equal to one, two equal to a primitive cube root $`\omega`$, and two equal to $`\omega^2`$. Squaring permutes this multiset, as does every iterate of squaring. Across the 64 projective signs the squared sign sums take the values $`1,3,7,9,13,19,21,25`$ with multiplicities $`16,12,16,7,6,4,2,1`$. Indeed if $`a,b,c`$ are the signed counts in the three groups, the squared modulus is $`a^2+b^2+c^2-ab-bc-ca`$. Their product is larger than $`4^{64}`$. Any normalized geometric mean of these products over doubling iterates therefore exceeds two at this point. A separate calculation proves that even independent uniform phases exceed the same threshold at seven terms. [Seven-term Haar bound and its univariate specializations](seven-haar-phases-already-exceed-the-frobenius-norm-threshold.md).
