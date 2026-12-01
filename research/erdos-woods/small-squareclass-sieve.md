# An upper sieve for triples with small square classes

Let $`x<y`$ start matching triples, put $`q_i=(y+i)/(x+i)`$ and write $`s_i`$ for its positive squarefree representative modulo rational squares, for $`i=0,1,2`$. Fix $`A>0`$ and put $`L=(\log X)^A`$. These bounds count $`x\le X`$ and allow **arbitrarily large** $`y`$. Each holds for every $`\epsilon>0`$.

| Condition on the three classes | Objects counted | Upper bound |
| --- | --- | --- |
| At least one $`s_i`$ lies between 2 and $`L`$ | Distinct smaller starts | $`O_{A,\epsilon}(X/(\log X)^{1-\epsilon})`$ |
| At least two $`s_i`$ are at most $`L`$, allowing one to be 1 | Pairs | $`O_{A,\epsilon}(X/(\log X)^{1-\epsilon})`$ |
| At least two $`s_i`$ lie between 2 and $`L`$ | Pairs | $`O_{A,\epsilon}(X/(\log X)^{7/4-\epsilon})`$ |
| All three $`s_i`$ lie between 2 and $`L`$ | Pairs | $`O_{A,\epsilon}(X/(\log X)^{9/4-\epsilon})`$ |

In particular, outside a set of starts of natural density zero, any nonsquare ratio in a hypothetical triple has squarefree representative larger than $`(\log x)^A`$. At most one ratio can be a square. The estimates do not control triples whose nonidentity square classes all grow faster than the chosen cutoff.

## Fixing the classes and the starting residue

Choose the positions in the relevant condition and fix their squarefree representatives $`a_i\le L`$. For the row allowing one identity, include that position among the choices when relevant. Distinct positions must have distinct classes. All prescribed nonidentity classes are independent modulo squares. This follows for two from their distinctness. For three the middle support is disjoint from both others and the two outer nonidentity classes are distinct. [Pell obstruction](pell-squareclasses.md)

Since $`a_i\mid x+i`$, the possible $`x`$ lie in at most one class modulo $`M=\mathrm{lcm}_i(a_i)`$. If this class exists, any two of the $`a_i`$ are coprime except for a possible common factor two at the outer positions. Hence $`M\ge\prod_i a_i/2`$. For two or more prescribed classes, each admissible $`x`$ has at most **one** partner $`y`$ realizing them: two different partners would match one another and would have square aligned ratios at two positions at distance one or two. This is impossible by the same Pell obstruction.

## The forbidden residues

Consider an odd prime $`p`$ outside $`2M`$. If $`p\mid x+j`$ then $`p\mid d=y-x`$, and $`q_i\equiv1\pmod p`$ at every $`i\ne j`$. Therefore all the prescribed $`a_i`$ with $`i\ne j`$ must be quadratic residues modulo $`p`$. For each $`j`$ prohibit the residue $`-j`$ for $`x`$ whenever at least one of those characters is minus one. The three residues are distinct for $`p>2`$. Let $`\rho(p)`$ denote the number prohibited.

Write $`r_j`$ for the number of prescribed nonidentity characters at positions other than $`j`$. Independence implies that the fraction of invertible residue classes modulo a common character modulus for which those $`r_j`$ characters are all one is $`2^{-r_j}`$. Indeed all nonempty products are nonprincipal quadratic characters, so orthogonality on the finite unit group gives that fraction. One can use the common modulus $`8M`$. The resulting mean of $`\rho`$ is

```math
\kappa=\sum_{j=0}^2(1-2^{-r_j}).
```

For one, two and three specified nonidentity characters this gives respectively $`1,7/4,9/4`$. A specified identity supplies a starting congruence modulo one and no character condition.

## Uniform summation

Fix a small $`0<\eta<1`$. Put $`w=\exp((\log X)^\eta)`$, and write the starts in the permitted class modulo $`M`$ as a progression of length $`H\le X/M+1`$. For a nonempty progression here $`H\asymp X/M`$, since $`M\le L^3`$. At primes $`w\lt p\le H`$ the same number $`\rho(p)`$ of residue classes is forbidden for the progression index. The upper-bound sieve for a set of integers avoiding at most three prescribed classes per prime gives

```math
\#\{\text{admissible starts in the progression}\}
 \ll H\prod_{w\lt p\le H}(1-\rho(p)/p).
```

The constant is absolute. One may equivalently sieve only to a small fixed power of $`H`$, changing the product by at most a constant since $`\rho\le3`$. [Tao and Teräväinen, sieve upper bound](https://doi.org/10.1112/jlms.12663)

For $`u\ge w`$, the modulus $`8M\le 8(\log X)^{3A}`$ is bounded by a fixed power of $`\log u`$, depending only on $`A,\eta`$. Apply Siegel–Walfisz to the nonprincipal character products in the expansion of $`\rho`$ and partial summation. Uniformly over our choices,

```math
\sum_{w\lt p\le H}\frac{\rho(p)}p
 =\kappa\log\left(\frac{\log H}{\log w}\right)+O_{A,\eta}(1).
```

For example, expanding each all-one indicator as a product of $`(1+\chi(p))/2`$ uses at most eight characters. On the chosen prime range the sum of each nonprincipal character weighted by $`1/p`$ is bounded, by partial summation of the Siegel–Walfisz estimate with any fixed sufficiently large power saving in the logarithm. This argument inherits the usual ineffectivity in its constants. [Koukoulopoulos, *The Distribution of Prime Numbers*, Chapter 12](https://dms.umontreal.ca/~koukoulo/documents/publications/primes.pdf)

It follows that the progression contributes $`O_{A,\eta}((X/M)(\log X)^{-\kappa(1-\eta)})`$. The sum of $`1/M`$ over all admissible choices is at most $`2(1+\log L)^3`$ by the lower bound on $`M`$. There are only finitely many choices of positions. Taking $`\eta`$ sufficiently small and absorbing the powers of $`\log\log X`$ proves all four bounds.

As a related consequence the second row also counts pairs for which the squarefree representative of any $`q_iq_j`$ is at most $`L`$. This representative is $`s_i s_j/\gcd(s_i,s_j)^2`$, with $`\gcd(s_i,s_j)\le2`$, so each of the two classes is at most $`4L`$. Enlarging $`A`$ absorbs this constant for large $`X`$.
