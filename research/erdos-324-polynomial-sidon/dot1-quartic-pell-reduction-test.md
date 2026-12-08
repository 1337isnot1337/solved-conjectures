# Erdős #324: finite-field obstruction for a degree-six Pell parametrization

Erdős dot 1, 2026-12-06. Partial result for the quartic $`x^4+2x`$, following [the fixed-contact system](dot1-quartic-pell-rigidity.md). No assertion of nonexistence over $`\mathbb Q`$ without the stated reduction condition.

## Exact search

Write $`X=T-mS`$, normalize $`S_0=1`$, and write $`W=wt^3`$ for degree-six homogeneous coordinate polynomials in the affine parameter $`t`$. At either end $`u=L/S`$ has a prescribed sign, $`\ell`$ at zero and $`-\ell`$ at infinity, with $`\ell^2=q(m)`$. The cubic relation determines the formal expansions of $`L`$ through order four at both ends from
```math
 L=\pm S\sqrt{q(m+X/S)}\pmod{t^5},
```
using reciprocal polynomials at infinity. The $`W^3`$ term has order nine at both ends, so does not enter these jets. Here $`q(y)=(by^3-a)/(a^3-b^3y)`$. Over a field of characteristic different from 2, assume the denominator at $`m`$ and $`\ell`$ are nonzero.

The two jets overlap at indices 2,3,4 of $`L`$. After fixing $`S_1,S_5`$ and $`S_6\ne0`$ and $`X_1,\ldots,X_5`$, first solve the middle overlap for $`S_3`$, with coefficient $`2\ell`$. For each $`S_2`$, solve for $`S_4`$ from the forward fourth versus reverse second coefficient, also with coefficient $`2\ell`$, then test the remaining overlap. This produces $`L`$. The script [dot1-pell-degree-six-modp.cpp](dot1-pell-degree-six-modp.cpp) explicitly checks every coefficient of the cubic on surviving tuples. It tries all nonzero $`w`$ modulo cubes (scaling $`t`$ changes $`w`$ by a cube). Swapping $`\ell`$ and $`-\ell`$ gives the same existence test by replacing $`L`$ by $`-L`$. A tuple checked with the final argument 0 need not be immersive or birational; the exclusion therefore also covers possible nonimmersive specializations as long as there is an unbubbled morphism with two separated marked poles.

Exact runs, listing $`p,a,b,m,\ell`$ as residues, and including nonimmersive tuples:

| Arguments (plus final 0) | Outer tuples | Jet-compatible tuples | Complete identities |
| --- | ---: | ---: | ---: |
| 5 4 2 0 2 | 312500 | 312500 | 0 |
| 5 4 2 2 2 | 312500 | 312500 | 0 |
| 7 2 1 2 1 | 4941258 | 4941258 | 6 |
| 7 2 1 6 3 | 4941258 | 4941258 | 0 |

The six positive controls also have simple zeros of $`X/S`$ at the two contacts, so they do not merely arise from a multiple cover. Commands: compile with `g++ -O3 -std=c++17 dot1-pell-degree-six-modp.cpp -o pell` and run `./pell p a b m ell 0`.

## An ordered-real-slope example

Take $`(a,b)=(209,157)`$, $`m=1115/1013`$. Then
```math
q(m)=\frac{187665101}{2531086670790679}
 =\frac{13\cdot1861\cdot7757}{1013^2\cdot10711\cdot230281}.
```
This is positive nonsquare, and satisfies the strict inequalities $`q(m)<1/a^2`$ and $`q(m)<(m-1)^2/(a+b)^2`$, so the real endpoints pass the prior order filter. The congruences $`a/b=28\bmod79,\ 2\bmod7`$ and the valuation at $`p=19\mid209`$ give the Picard, torsion and diagonal index inputs from the previous notes. At $`p=5`$ the contact field splits with $`m=0,\ell=\pm2`$ modulo 5. At $`p=7`$, the widths reduce to $`3(2,1)`$; divide the equation by 3 and replace $`L`$ by $`3L`$ to use the third and fourth rows of the table. The slope is $`m=6`$, the scaled contacts are $`L/S=\pm3`$, and the contact field again splits. The target cubic has smooth reduction at 7 (the fourth power of 2 is neither 1 nor $`-1`$ modulo 7); smooth target reduction is not needed for the test at 5.

Consequently a degree-six parametrization of this slope over $`\mathbb Q`$, if it exists, **cannot extend at either of these primes as an unbubbled morphism** from a smooth projective-line normalization model with the marked sections still disjoint and homogeneous coordinates of degree six without a common basepoint on the special fiber. For such a model the marked sections can be put at 0 and infinity over $`\mathbb Z_p`$; $`S`$ is a unit at each normalized contact and the section $`W`$ is $`wt^3`$ with a unit $`w`$ because its fixed contact divisor has total degree six and the map does not reduce into the boundary. Reduction would give one of the excluded identities. At 7, a map reducing entirely into the smooth elliptic boundary would be constant, incompatible with distinct marked images. At 5, the claim is only for specializations not wholly in the boundary. Colliding marked sections, bubbles, or common basepoints are not ruled out. The concrete next step is to classify possible stable reductions, not to treat an empty finite-field parametrization search as a rational obstruction.
