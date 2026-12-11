# A two-scale calculation for the infinite question

[Cilleruelo, p. 2, after (1.2)](https://matematicas.uam.es/~franciscojavier.cilleruelo/Papers/quasi-Sidon%20-%20greedy%20-%20solo%20A-A.pdf#page=2) asks about a *single* infinite increasing sequence of positive integers. If its first $`n`$ terms have $`(1/2+o(1))n^2`$ distinct sums, must $`\limsup a_n/n^2=\infty`$? The [interval construction](few-differences.md) does not make the sets for successive cutoffs nested.

This note records an intermediate calculation for [the ongoing work](https://github.com/1337isnot1337/solved-conjectures/issues/1366). It deals with two roles, when an observed sum has revealed an unordered pair of **distinct** scale indices. One wants to tell which role used which index, still packing almost all of the available group. The same space and the same maps will work for every such pair. We also quantify why these maps alone cannot handle uncertainty in the smaller index.

## Two possible assignments

Let $`p\equiv3\pmod4`$ be prime, let $`g`$ generate $`\mathbb F_p^\times`$, and write $`C=\mathbb Z/(p-1)\mathbb Z`$. In
```math
G=C\times\mathbb F_p\times\mathbb F_p^2\times\mathbb Z/2\mathbb Z
```
put $`M_i=(i,i^2)`$ and $`D_i=(1,2i)`$ for each index $`i\in\mathbb F_p`$. Define
```math
 X_i(a,b)=(a,b,M_i b+D_i g^a,a\bmod 2),\qquad Y_i(c,d)=(c,d,M_i d+D_i g^{-c},0)
```
for $`a,c\in C`$ and $`b,d\in\mathbb F_p`$.

**Claim.** Fix distinct indices $`i,j`$. The two maps taking ordered inputs to $`X_i+Y_j`$ and $`X_j+Y_i`$, jointly, are injective after discarding inputs with $`a+c=0`$. Their images together occupy the fraction $`(p-2)/p`$ of $`G`$.

Write the observed sum as $`(s,w,t,e)`$. For $`h(z)=z_2-(i+j)z_1`$ we have
```math
h(M_i)=h(M_j)=-ij,\qquad h(D_i)=-h(D_j)=i-j .
```
For the assignment $`X_i+Y_j`$ this gives
```math
h(t)+ijw=(i-j)(1-g^{-s})g^a .
```
When $`s\ne0`$ the other assignment recovers the negative of the first candidate for $`g^a`$. Multiplication by $`-1`$ shifts the exponent by the odd number $`(p-1)/2`$. Thus $`e`$ selects just one assignment. Knowing $`a`$ determines $`c=s-a`$, and then $`w=b+d`$ and the first component of $`t`$ determine $`b,d`$ since $`i-j\ne0`$. The image size is $`2(p-1)(p-2)p^2`$.

## What if only the larger index is known?

Take three distinct indices $`i,j,k`$ and consider the intersection between the retained images of $`X_i+Y_k`$ and $`X_k+Y_j`$. Its fraction of $`G`$ is **exactly**
```math
\frac{(p-2)(p-1)}{4p^2}.
```
Indeed, fix $`s\ne0,w,e`$. The two equations for the candidate powers of $`g`$ are independent affine forms in $`t`$, as their linear parts have respective slopes determined by $`i+k`$ and $`j+k`$. For each form exactly $`(p-1)/2`$ of the field values give a nonzero power with exponent parity $`e`$. Once the power is available the remaining equations always have a solution. This gives $`((p-1)/2)^2`$ possible vectors $`t`$ out of $`p^2`$. The excluded value $`s=0`$ accounts for the remaining factor $`(p-2)/(p-1)`$.

In particular one cannot just test all possible smaller indices in this construction and expect a negligible loss. It also does not address equal indices, the passage to integer coordinates, or the required simultaneous density at all cutoffs. [The finite check](check_scales.py) tests both counts.
