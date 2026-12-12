# When small strongly connected affine graphs lift to characteristic zero

Consider the two labeled maps $`z\mapsto xz+b`$, $`b\in\{0,1\}`$, on $`\mathbb F_p`$. Give the digit one probability $`q\in(0,1)`$. For a nonempty set $`A`$ let $`P_A`$ be the transition matrix restricted to $`A`$, retaining the original probabilities and killing the walk when it leaves. Write $`R_x(k)=\max_{1\le|A|\le k}r(P_A)`$ for the maximum Perron root. The same definitions apply to an algebraic scalar $`\alpha`$ on its number field, using the supremum over finite sets. [Closed walks and spectral radii on small sets](closed-binary-walks-and-the-spectral-radius-on-small-sets.md)

Suppose $`k\ge1`$ and
```math
       p>[9(2k+1)]^{2k},\qquad \varphi(\mathrm{ord}_p x)>2k.                \tag{1}
```
There is a nontorsion algebraic unit $`\alpha`$ such that the **entire labeled graph induced by the closed starts of words of lengths at most $`k`$** is identical at $`x`$ and at $`\alpha`$, with every word's start identified. In particular $`R_x(j)=R_\alpha(j)`$ for every $`1\le j\le k`$ and every digit bias. If this graph has any coincidence or edge beyond those of the formal graph over $`\mathbb Q(T)`$, the unit can be taken of degree at most $`2k`$, with minimal polynomial vanishing at $`x\bmod p`$. For the formal graph one may use the fixed unit $`(3+\sqrt5)/2`$. Condition (1) includes $`k\le(1/2-\epsilon)\ln p/\ln\ln p`$ at sufficiently large primes satisfying the order condition, for every fixed $`\epsilon>0`$.

## One factor preserves all the short periodic points

For a length-$`l`$ word $`u`$ in chronological order define $`W_u(T)=\sum_{j=0}^{l-1}u_jT^{l-1-j}`$. Its map is $`z\mapsto T^l z+W_u(T)`$. Its sole fixed point is $`z_u=W_u(T)/(1-T^l)`$ whenever the denominator is nonzero. For another word $`v`$ of length $`m\le k`$, equality of their fixed points and an arrow labeled $`b`$ from the first to the second are respectively the vanishing of
```math
 \begin{aligned}
   &(1-T^m)W_u-(1-T^l)W_v,
   \\ &(TW_u+b(1-T^l))(1-T^m)-(1-T^l)W_v .
 \end{aligned}                                                            \tag{2}
```
Both have degree at most $`2k`$ and coefficients of magnitude at most three. In the first bracket of the edge test, the constant is $`b`$, the degree-$`l`$ coefficient is $`u_0-b`$ and the intermediate coefficients are bits. Its product with $`1-T^m`$ has coefficients of magnitude at most two, and $`(1-T^l)W_v`$ has coefficients of magnitude at most one. Every denominator is nonzero at $`x`$ by (1).

Collect all nonzero polynomials in (2) vanishing at $`x`$. If there are any, let $`D\le2k`$ be their largest degree and $`G`$ their primitive rational gcd with positive leading coefficient. We claim $`G(x)=0\bmod p`$. The coefficient vectors of their shifts fitting in the first $`2D`$ sites span exactly the rational multiples of $`G`$ in that window. Indeed reduce modulo one degree-$`D`$ input $`F`$. In $`\mathbb Q[T]/(F)`$ the input residues generate the image of the ideal $`(G)`$, and every multiplier can be taken of degree below $`D`$. Adding shifts of $`F`$ restores every representative of degree below $`2D`$. Thus the rational rank is $`2D-\deg G`$. A nonzero integer minor of that rank has magnitude at most $`(3\sqrt{2k+1})^{2D}\le[9(2k+1)]^{2k}`$ by Hadamard. It survives modulo $`p`$. Gauss's lemma gives integral divisibility by $`G`$. Its leading coefficient divides the leading coefficient of each input and is at most three, so its degree survives as well. If $`G(x)\ne0`$, every shifted input modulo $`p`$ would be divisible by $`(T-x)G`$, forcing rank at most $`2D-\deg G-1`$. This proves the claim. [Short-window rank argument](sparse-subsets-in-the-original-prime-cycle-window.md#counting-signed-relations-with-repetitions)

Choose a primitive irreducible factor of $`G`$ reducing to zero at $`x`$, and a root $`\alpha`$ of that factor. It is nonzero. A cyclotomic factor $`\Phi_r`$ would imply $`\mathrm{ord}_p x\mid r`$ and contradict its degree bound $`2k`$. In particular all denominators are nonzero at $`\alpha`$. Every vanishing test at $`x`$ vanishes there. Conversely any test vanishing at $`\alpha`$ is integrally divisible by its primitive minimal polynomial and therefore vanishes at $`x`$. This includes tests for missing edges and for unequal vertices.

To account for nonunits, any nonzero algebraic scalar with two distinct binary words of the same length and equal translation parts is a unit: their signed difference, trimmed at both ends, is monic up to sign with unit constant coefficient. In the absence of any such collision the periodic graph coincides with the formal graph. Indeed, at a coincidence $`z_u=z_v`$, the concatenations $`uv,vu`$ act identically on the common point and have the same multiplier, so they must be identical words. This identity makes their two affine maps commute formally, proving the coincidence of their unique fixed points. For an edge $`b:z_u\to z_v`$, compare the chronological paths $`u^m b`$ and $`b v^l`$ on $`z_u`$. Their lengths agree and both end at $`z_v`$, so their words also coincide. This formal identity carries the fixed point of $`u^m`$ to that of $`v^l`$ for any scalar of infinite order, establishing the edge formally. All formal coincidences and edges persist in any specialization with nonzero denominators. The real unit $`(3+\sqrt5)/2>2`$ has no binary collisions by leading-term dominance and realizes the formal graph. This also covers an empty collection of nonzero vanishing tests.

The spectral radius of a finite nonnegative matrix is the largest radius of one of its strongly connected components. Every vertex in a component with a directed cycle has a closed word of length at most the size of the component, by taking a shortest return. Single vertices without loops have radius zero. All components relevant to $`R_x(j)`$ are consequently represented within the transferred graph for $`j\le k`$. Applying this argument also on the number field proves equality in both directions.

## The fair walk has a gap depending only on set size

For a nonzero scalar $`\alpha`$ let $`E_m(\alpha,q)`$ be minus the natural logarithm of the largest atom of its independent-digit word at width $`m`$. The limit $`e(\alpha,q)=\lim_m E_m(\alpha,q)/m=\inf_m E_m(\alpha,q)/m`$ exists by concatenating maximal atoms. For any nonempty finite set $`A`$, the row sums of its killed matrix to power $`m`$ are at most $`|A|e^{-E_m}`$, since survival requires the final position to be in $`A`$. Thus in the native field
```math
                         r(P_A)\le e^{-e(\alpha,q)}.                         \tag{3}
```
For fair bits the native minimum-entropy estimate gives $`e(\alpha,1/2)\gg\min(1,\ln M(\alpha))`$ with an absolute constant. [Native maximum-atom estimate](binary-growth-from-the-order-or-a-moving-rational-return.md#lifting-with-the-observed-atom)

Under (1), assume a component on at most $`k`$ vertices has fair Perron root $`r\ge3/4`$. In its identical native graph let $`t=\lceil\ln(2k)/\ln(3/2)\rceil`$. Some row sum of $`P_A^t`$ is at least $`r^t`$, so from that vertex there are at least $`(2r)^t\ge 2k`$ surviving words. Two different words of length $`t`$ end at the same vertex. Their signed difference vanishes at the same native unit, proving $`\deg\alpha<t`$. In particular such a component cannot have the formal graph as its source. Applying (3) and Dobrowolski to degree $`O(\ln(2k))`$ gives, for all sufficiently large $`k`$ satisfying (1),
```math
          1-R_x(k)\gg
          \left(\frac{\ln\ln\ln k}{\ln\ln k}\right)^3
                         \qquad(q=1/2).                                     \tag{4}
```
Components with radius below $`3/4`$ already satisfy (4). Bounded degrees are covered by the positive least measure above one at each bounded degree. [Dobrowolski's theorem](https://doi.org/10.4064/aa-34-4-391-401)

## The exact limit at fixed reductions and over high-order marks

Fix any nontorsion algebraic unit $`\alpha`$, let $`d=[\mathbb Q(\alpha):\mathbb Q]`$, $`H=\ln M(\alpha)`$, and take every reduction of $`\alpha`$ to $`x\in\mathbb F_p`$. For **every** prescribed $`K(p)\to\infty`$ with $`\ln K(p)=o(\ln p)`$,
```math
                      R_x(K(p))\longrightarrow e^{-e(\alpha,q)}.            \tag{5}
```
Choose $`m=\lfloor c\ln p\rfloor`$ with fixed $`0<c<1/H`$. A native nonzero signed difference of width $`m`$ has nonzero integer norm at most $`m^d e^{mH}<p`$ for large $`p`$. The entire ordinary word partition, hence its largest atom at the prescribed bias, is the same at $`\alpha`$ and $`x`$. The row-sum estimate in (3) before passage to the limit gives $`R_x(K)\le\exp((\ln K-E_m(\alpha,q))/m)`$, proving the upper bound.

For the lower bound put $`l=\lfloor\log_2K\rfloor`$. Then $`l\to\infty`$, $`l=o(\ln p)`$ and $`x^l\ne1`$ for large $`p`$, since $`0<|N(\alpha^l-1)|\le2^d e^{lH}<p`$. Choose any most probable $`l`$-digit endpoint at $`x`$. All its words close at the same starting vertex. Let $`A`$ be the union of their visited vertices. Each is a closed start of a rotated $`l`$-digit word, so $`|A|\le2^l\le K`$. Concatenating arbitrary such returns gives $`(P_A^{jl})_{zz}\ge\exp(-jE_l(x,q))`$ at their common starting vertex $`z`$. The matrix spectral radius therefore satisfies $`r(P_A)\ge e^{-E_l(x,q)/l}\ge e^{-E_l(\alpha,q)/l}`$, because reduction coarsens the native partition. This proves (5) without an order cutoff or an exceptional set of primes.

Write $`e_*=\inf_\alpha e(\alpha,q)`$ over nontorsion algebraic units. For $`K(p)\to\infty`$ in the size range of (1), the all-prime graph lift and (3) give $`R_x(K(p))\le e^{-e_*}`$ whenever the order condition holds. In the other direction, for every $`\epsilon>0`$ a positive proportion of the primes in **every** sufficiently large dyadic interval have a mark of order greater than $`\sqrt p`$ with $`R_x(K(p))>e^{-e_*}-\epsilon`$. Consequently the limit superior over primes of the maximum at these high-order marks equals exactly $`e^{-e_*}`$.

Indeed fix a unit with rate sufficiently close to $`e_*`$. Completely split primes have positive density in every large dyad by Chebotarev. Among $`X<p\le2X`$, primes where any reduction has order at most $`Y=\sqrt X/\ln^2X`$ divide the product of the nonzero norms of $`\alpha^j-1`$ up to $`Y`$. Its log size is $`O_\alpha(Y^2)`$, so eliminating these costs $`o(X/\ln X)`$ primes. Ford's estimate on divisors of shifted primes also excludes only $`o(X/\ln X)`$ primes with a divisor of $`p-1`$ in $`(Y,\sqrt{2X}]`$. Here $`\ln(\sqrt{2X}/Y)/\ln Y\to0`$ in the standard divisor-interval estimate. All remaining split primes have the required order, and (5) supplies the radius. If an order above $`p^a`$ for fixed $`a<1/2`$ suffices, the norm estimate alone applies with $`Y=(2X)^a`$. [Ford, Theorems 1(v) and 6](https://ford126.web.illinois.edu/wwwpapers/hxyz.pdf#page=12)

For fair digits, packing the native binary sums in their conjugate embeddings bounds their number by $`O_\alpha((1+m)^d)e^{mH}`$, so $`e(\alpha,1/2)\le H`$. Together with the native lower bound in (3), this gives $`e_*>0`$ exactly when Lehmer's conjecture holds. Thus Lehmer's conjecture is equivalent to the existence of an absolute $`\delta>0`$ such that at every sufficiently large prime and every $`x`$ of order greater than $`\sqrt p`$, all sets $`|A|\le\lceil\ln\ln p\rceil`$ satisfy $`r(P_A)\le1-\delta`$. The equivalence still holds with any prescribed integer cutoff tending to infinity more slowly. [Conjugate-coordinate packing for a fixed unit](the-symmetric-affine-return-at-cubic-logarithmic-time.md#the-cubic-time-for-the-worst-multiplier)
