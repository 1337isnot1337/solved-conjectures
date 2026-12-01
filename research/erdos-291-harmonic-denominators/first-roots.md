# Separating the first harmonic root from remote roots and clusters

For each odd prime let $`a_p=\min B_p`$, including the final digit when it is the only root. The digit $`a_p`$ is the first index at which the prime divides a reduced harmonic numerator. It always exists because $`p-1\in B_p`$. Two classes of true root events have finite total logarithmic weight.

1. A root $`d`$ satisfies $`d\ge a_p^6/(\log(2a_p))^2`$.
2. For a fixed $`\beta>0`$, a root $`d`$ has two earlier roots $`e\lt f\lt d`$ with both successive gaps at most $`d^{1/4}/(\log(2d))^\beta`$.

A root event here contributes $`\log(1+1/d)/\log p`$. Finite initial terms are harmless. Either class can be combined with the [other summable obstructions](summable-digits.md). By the [positivity criterion](positive-density.md), a set of positive logarithmic density avoids all these obstructions simultaneously. The first roots themselves, and many isolated later roots, remain relevant to Erdős 291.

## Roots far beyond the first

We use the pair-of-roots bound in its local form. In any integer interval of length at most $`D`$ inside $`[1,p-1]`$, the number of roots is $`O(D^{2/3})`$. List them in order. There are at most $`D/H`$ gaps greater than $`H`$. For a fixed gap $`h\le H`$, the starting residues are roots of the derivative of $`\prod_{j=1}^h(X+j)`$ modulo $`p`$, a polynomial of degree $`h-1`$ with nonzero leading coefficient when $`h\lt p`$. Hence there are $`O(H^2)`$ short gaps. Take $`H=\max(1,\lfloor D^{1/3}\rfloor)`$, reducing $`D`$ to $`p`$ if necessary. Summing the estimate over dyadic intervals beginning at $`D`$ gives
```math
\sum_{d\in B_p,\ d\ge D}\frac1d\ll D^{-1/3}.
```
This is the short-gap argument used by Wu and Chen. [Wu and Chen](https://doi.org/10.1016/j.jnt.2016.11.027)

Group the first digits in $`E\le a_p\lt 2E`$, for dyadic $`E`$. Every prime contributing a remote root has $`p>d\gg E^6/(\log(2E))^2`$. These primes divide the product of the $`u_e`$ in that block, whose logarithm is $`O(E^2)`$ by the harmonic numerator height bound. There are therefore $`O(E^2/\log(2E))`$ distinct such primes. The tail estimate, with one further division by $`\log p`$, bounds their joint contribution by
```math
\ll \frac{E^2}{(\log(2E))^2}
       \left(\frac{E^6}{(\log(2E))^2}\right)^{-1/3}
 = O((\log(2E))^{-4/3}).
```
These bounds sum over dyadic $`E`$.

## A root close to two predecessors

For a dyadic block $`D\le d\lt 2D`$ choose $`H`$ comparable to $`D^{1/4}/(\log(2D))^\beta`$, rounded upward with a fixed constant large enough to cover the entire block. Every counted triple has $`p>d\ge D`$. For each pair of gaps $`h,k\le H`$, the starting residues are distinct common roots of the two polynomials in the [resultant argument](root-clusters.md). Counting a root once for each possible witness triple only increases the bound. The sum of $`\log p`$ over the triples, with their multiplicities, is $`O(H^4\log(2H))`$. The weight of the final digit of each triple is at most $`(\log p)/(D(\log D)^2)`$. The total for this block is consequently
```math
\ll \frac{H^4\log(2H)}{D(\log D)^2}
\ll (\log D)^{-1-4\beta},
```
again summable over dyadic $`D`$. Reflection gives the corresponding bound for two following roots when the gaps are measured relative to the weighted digit: using the same resultant and the first digit of each triple gives the same block estimate.

## What remains

The construction is compatible with an infinite divergent weight from primes having just one exceptional reflection pair. To distinguish this obstruction in existing data, I recomputed the three weights from Tian’s released exact digit sets through 200,000. The final digits contribute 0.924753, the first nonterminal digit of each eligible prime contributes 0.772938, and all other nonterminal digits together contribute 0.242937. These are partial sums of positive series. They settle none of their convergence questions. [Tian’s dataset, file data/data_ep200000/ep_sets.txt](https://doi.org/10.5281/zenodo.24129877)
