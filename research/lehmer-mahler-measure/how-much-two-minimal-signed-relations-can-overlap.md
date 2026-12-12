# How much two minimal signed relations can overlap

Consider the powers $`x^i`$ of a nontorsion complex number $`x\ne0`$, or the sites $`0\le i<n`$ of a multiplier $`x\in\mathbb F_p^\times`$ of order at least $`n`$ with $`n\le C\log p`$. A circuit is an inclusion-minimal support of a nonzero relation with coefficients in $`\{-1,0,1\}`$. If a nonempty proper subset of a circuit and the signs on that subset are prescribed, the number of completions by $`j`$ new sites is at most
```math
                      U_j=\exp(Aj^5\log(2j)),\qquad j\ge1.\qquad (1)
```
Here $`A`$ is absolute over the complex numbers and depends only on $`C`$ over a prime field. The bound depends on the number of missing terms even when the prescribed part is arbitrarily large. It also holds when minimality is only required for subsums with the prescribed signs. In either case the new terms represent the negative sum of the prescribed terms. This target is nonzero, and no nonempty subset of the new terms sums to zero.

For two sets of equal size $`s`$, their Johnson distance is the number of sites in either set absent from the other. For any $`s`$-set $`S`$ and $`1\le J<s`$, the number of size-$`s`$ circuit supports at distance at most $`J`$ from $`S`$ is at most
```math
                             3^s U_J.\qquad (2)
```
Each site of $`S`$ has three possibilities in a signed circuit, the two signs and absence. At least one site of $`S`$ remains. Apply (1) for each assignment, using one possibility when no term is missing. Thus any family of $`D`$ size-$`s`$ circuit supports contains at least $`D/(3^s U_J)`$ members with every pair at distance greater than $`J`$. Successively choose a support and delete its radius-$`J`$ ball.

## A prescribed sum of powers

Fix nonzero coefficients $`a_1,\ldots,a_j`$ and a nonzero target $`y`$ in the given field. Count labeled exponent tuples satisfying
```math
                   a_1x^{v_1}+\cdots+a_jx^{v_j}=y\qquad (3)
```
for which no nonempty subsum of the left side vanishes. Repeated exponents are permitted. Over the complex numbers allow all integer exponents. The group $`\langle x\rangle^j`$ has rank $`j`$ and the coefficients in the unit equation are $`a_i/y`$. For $`j\ge2`$ the characteristic-zero unit equation bound is $`(8j)^{4j^4(j+r+1)}`$ in multiplicative rank $`r`$. Each tuple of powers determines its exponents. For $`j=1`$ there is at most one solution. Allowing all choices of signs multiplies the bound by at most $`2^j`$, absorbed in (1). [Amoroso and Viada, Theorem 6.2](https://doi.org/10.1215/00127094-2009-056).

In characteristic $`p`$ let each $`v_i`$ range over its own integer interval of length $`n_i\le\mathop{\mathrm{ord}}(x)`$. For an absolute $`A_0`$ the number of nondegenerate solutions of (3) is at most
```math
          \exp(A_0j^5\log(2j))\prod_{i=1}^j(1+n_i/\log p).\qquad (4)
```
The coefficients, target and starting positions are arbitrary. This gives (1) for a logarithmic window.

To prove (4) put $`r=j+1`$, $`K=r!`$ and $`m=\lfloor\log p/(4r\log(2K))\rfloor`$. When $`m<2`$ use the trivial bound $`\prod_i n_i`$, since $`\log p<8r\log(2K)`$. Otherwise divide each interval into cells of length at most $`m`$ and fix the starts $`h_i`$ of one choice of cells. For every solution in them introduce the polynomial row
```math
                  (T^{v_1-h_1},\ldots,T^{v_j-h_j},-1).
```
At $`T=x`$ all rows annihilate the column $`(a_1x^{h_1},\ldots,a_jx^{h_j},y)`$. Let $`l<r`$ be their rank there and choose a pivot minor $`D_0`$ of order $`l`$ nonzero at $`x`$, using $`D_0=1`$ at rank zero. Every minor of order $`l+1`$ has degree at most $`rm`$ and sum of absolute coefficients at most $`K`$.

If any larger minor is nonzero as a polynomial, their primitive rational gcd has an irreducible factor $`D`$ vanishing at $`x`$ modulo $`p`$. To see this, write $`M`$ for the largest degree of the nonzero minors of order $`l+1`$, and $`G`$ for their primitive gcd of degree $`g`$. A nonzero constant minor is impossible since $`K<p`$. The integer coefficient columns of all monomial shifts of these minors up to degree $`2M-1`$ have rational rank $`2M-g`$. After division by $`G`$ the cofactors have gcd one and largest degree $`h=M-g`$. If $`h>0`$ choose two rational linear combinations of degree $`h`$ that are coprime by avoiding the roots of the first in choosing the second. Their shifts span degrees below $`2h`$ by the Sylvester determinant. Shifts of a degree-$`h`$ cofactor supply each remaining leading degree through $`2M-1-g`$. At $`h=0`$ a nonzero constant cofactor suffices. The rank of the original shifts persists modulo $`p`$ by Hadamard's inequality since $`K^{2M}<p`$. The leading coefficient of $`G`$ divides a nonzero input leading coefficient and stays nonzero modulo $`p`$. If $`G(x)\ne0`$ every reduced shift would be divisible by $`G(T)(T-x)`$, contradicting the rank. Factoring $`G`$ gives $`D`$.

Choose a complex root $`\beta`$ of $`D`$, or a transcendental complex $`\beta`$ if all minors of order $`l+1`$ vanish identically. Specialization $`\beta\mapsto x`$ extends over $`\mathbb Z[\beta,1/D_0(\beta)]`$, and the rows at $`\beta`$ have rank $`l`$. Lift each free coordinate of the modular kernel column to an integer and solve the pivot equations over this ring. The resulting column $`(\gamma_1,\ldots,\gamma_j,\gamma_*)`$ annihilates every row and reduces to the prescribed column, so all its coordinates are nonzero. The lifted equation with coefficients $`\gamma_i/\gamma_*`$ is nondegenerate for every solution, since a vanishing subsum would specialize to one in (3). The multiplicative group of the power tuples has rank at most $`j`$. Distinct offsets in each cell give distinct powers of $`\beta`$ even if $`\beta`$ is torsion, since its order is then a multiple of the order of $`x`$. The same characteristic-zero bound applies throughout this choice of cells. There are at most $`\prod_i(1+n_i/m)`$ choices. Since $`1/m\le8r\log(2K)/\log p`$ their number is absorbed by (4).

## Separated circuits when few sites are dissociated

Let $`b`$ be the largest size of a set with all its binary subset sums distinct in a width-$`n`$ list of powers. Fix any subset $`V`$ of its sites, an order on $`V`$, an integer $`k\ge0`$ and a real $`t\ge1`$. With at most $`10b(k+t+1)`$ exceptional sites $`v\in V`$, the following holds after any deletion of at most $`k`$ other sites chosen specifically for $`v`$. For some $`2\le s\le b+1`$, among the remaining size-$`s`$ circuits having last site $`v`$ one can find more than
```math
                         \frac{t^{s-1}}{3^s U_J}\qquad (5)
```
supports at pairwise distance greater than $`J`$ for each $`1\le J<s`$. The size $`s`$ may depend on the deletions. The same $`s`$ works for all $`J`$.

Suppose $`m_0`$ sites have deletion sets leaving at most $`t^{s-1}`$ circuits with last site there at every size $`s`$. Sample just these sites at density $`z=1/[4(k+t+1)]`$. Delete one site for each sampled pair consisting of a site and one it forbade, and one for each sampled circuit avoiding the deletion set of its last site. The expected number of deletions is at most $`m_0kz^2+m_0\sum_{s\ge2}t^{s-1}z^s\le m_0z(1/4+1/3)`$. The remainder has no circuit, hence $`b\ge5m_0z/12`$. Every circuit minus one site is dissociated, giving the asserted bound on $`s`$. The other sites have more than $`t^{s-1}`$ circuits at some size, and (2) proves (5).

For example take $`t=(n/b)^{1-\epsilon}`$ and $`k=\lfloor t\rfloor`$ with fixed $`0<\epsilon<1`$ as $`n/b\to\infty`$. Only $`O(n(b/n)^\epsilon)`$ sites are exceptional. At every other site, after the deletions, put $`L=(s-1)\log t`$. For sufficiently small fixed $`c>0`$ one can take $`J=\min(s-1,\lfloor c(L/\log(2+L))^{1/5}\rfloor)`$ in (5) and retain at least $`\exp(L/2)`$ pairwise separated supports for all sufficiently large $`n/b`$. Indeed $`s\log3=o(L)`$ and $`AJ^5\log(2J)\le L/4`$. The separation grows with $`n/b`$ since fixing just the last site and its sign bounds the number of circuits of each fixed size by (1). By (2) the full family also requires at least $`\exp(L/2)`$ Johnson balls of this radius to cover it, even with arbitrary centers. The estimate permits sizes $`s`$ tending to infinity and gives no absolute lower bound for $`b/n`$.
