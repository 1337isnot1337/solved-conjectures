# A confluent Vandermonde bound for integral moments with cyclotomic padding

Let $`P\in\mathbb Z[X]`$ be monic irreducible of degree $`n`$ with $`h=\log M(P)>0`$. Assume that for a root $`\alpha`$ the field $`\mathbb Q(\alpha^p)`$ has degree $`n`$ at each prime $`p`$ used below. For the asymptotic result it suffices to assume this at all primes. Let $`U`$ be a squarefree product of cyclotomic polynomials, including the empty product. Suppose there are complex weights $`w_z\ne0`$ at all roots of $`PU`$ with
```math
            \sum_z w_z z^j\in\mathbb Z\quad(j\ge0),\qquad
            \sum_z |w_z|\le W.
```
Write $`k=\deg U`$, $`C=1+k/n`$ and $`W_0=\max(1,W)`$. For fixed $`C_0\ge1`$ and $`C\le C_0`$ one has
```math
          h\gg_{C_0}
          \left(\frac{\log\log(e^e W_0)}{\log(e^e W_0)}\right)^3.      \tag{1}
```
The bound is uniform in the orders of the roots of $`U`$. In particular a construction of such moments for a class of units with $`W\le h^{-D}`$ and $`k=O(n)`$ would give a uniform gap on that class for every fixed $`D`$. The existence of such measures for all small reciprocal units remains open.

Matveev proved a Dobrowolski bound in terms of the normalized discriminant defect for a single algebraic number satisfying the prime-degree condition. For $`U=1`$ the integral moments bound this defect by $`W`$. With cyclotomic padding the powered supports can share or lose torsion points. We bound the discriminant of each overlap before adding the new nodes to the confluent Vandermonde. [Matveev, *A relationship between the Mahler measure and the discriminant of algebraic numbers*](https://www.mathnet.ru/eng/mzm1729).

## The discriminant of an active support

For a finite Galois-stable set $`E`$ of distinct algebraic integers write $`F_E(X)=\prod_{z\in E}(X-z)`$ and $`\Delta(E)=|\mathrm{disc}(F_E)|`$, with $`\Delta(\varnothing)=1`$. Suppose all points of $`E`$ carry nonzero weights with total variation at most $`W`$ and integral power moments. Then
```math
                         \Delta(E)\ge (|E|/W)^{|E|}.                    \tag{2}
```
Indeed $`B(X)=F_E(X)\sum_{z\in E}w_z/(X-z)`$ is a polynomial of degree less than $`|E|`$ with integer coefficients by expansion at infinity. Thus $`w_z=B(z)/F_E'(z)`$, so Galois acts equivariantly on the weights. The absolute resultant of $`F_E`$ and $`B`$ is a positive integer equal to $`\Delta(E)\prod_{z\in E}|w_z|`$. The arithmetic-geometric mean inequality gives (2).

Put $`S=\{z:P(z)U(z)=0\}`$ and $`b=|S|=Cn`$. For each prime $`p`$ push the measure forward by $`z\mapsto z^p`$, adding weights at colliding points and discarding zero sums. The resulting active support $`T_p`$ is Galois-stable by equivariance. It still satisfies (2), since its moments are the original moments at multiples of $`p`$ and its total variation is at most $`W`$. All $`n`$ roots of the monic minimal polynomial $`P_p`$ of $`\alpha^p`$ survive. Each has one preimage and is distinct from every torsion point. We have $`\log M(P_p)=ph`$ by the degree hypothesis. Thus $`P`$ and the $`P_p`$ at distinct primes are distinct irreducibles, and all intersections among $`S`$ and the $`T_p`$ consist of roots of unity.

## Accounting for shared nodes

Fix an ordered list of $`s`$ distinct primes $`p_1,\ldots,p_s`$ satisfying the hypothesis and an integer $`L\ge1`$. Give each node of $`S`$ multiplicity $`L`$. At step $`i`$ let $`H_i`$ be the intersection of $`T_{p_i}`$ with all previously included nodes and add each node of $`T_{p_i}\setminus H_i`$ once. Put $`r_i=|T_{p_i}|`$, $`c_i=|H_i|`$ and $`e_i=r_i-c_i`$. Then $`n\le r_i\le b`$. Define
```math
               N=bL+\sum_i e_i,\qquad J=bL^2+\sum_i e_i.
```
The finite estimates with the actual dimension and with its uniform upper bound are
```math
 2nL\sum_i\log p_i
 \le J\log(N/n)+(bL^2+\textstyle\sum_i r_i)\log W_0
             +2N(L+\textstyle\sum_i p_i)h,                              \tag{3}
```

```math
 2L\sum_i\log p_i
 \le C(L^2+s)\log\!\big(C(L+s)W_0\big)
             +2C(L+s)(L+\textstyle\sum_i p_i)h .                       \tag{4}
```

Take the monomial columns of degrees $`0,\ldots,N-1`$ evaluated at all nodes. At a node of multiplicity $`L`$ take derivative orders $`0,\ldots,L-1`$ divided by their factorials. The absolute determinant $`V`$ is the product of all pairwise distances, each raised to the product of the two multiplicities. This follows by taking divided differences in the ordinary Vandermonde and letting the repeated evaluation points coalesce. Thus the initial nodes give $`\Delta(S)^{L^2/2}`$. At step $`i`$ the internal pairs of new nodes and one copy of their cross product with $`H_i`$ give exactly $`\sqrt{\Delta(T_{p_i})/\Delta(H_i)}`$. The remaining factors include $`L`$ copies of $`|\mathrm{Res}(P,P_{p_i})|`$ because the roots of $`P`$ are outside $`H_i`$ and those of $`P_{p_i}`$ are new. All other cross factors have product at least one. Indeed, partition the old and new nodes by membership in the Galois-stable supports and by multiplicity, splitting off the distinguished root sets of $`P`$ and $`P_{p_i}`$. The remaining cross products are absolute resultants of disjoint monic integral polynomials raised to nonnegative integer powers.

Reduction modulo $`p`$ gives $`P_p\equiv P\pmod p`$ since its coefficients are the elementary symmetric functions of the $`p`$th powers of the original roots, with their prescribed signs. Thus $`P_p(\alpha)\in p\mathbb Z[\alpha]`$ has nonzero norm divisible by $`p^n`$. Together these estimates give
```math
  2\log V\ge L^2\log\Delta(S)
       +\sum_i\big(\log\Delta(T_{p_i})-\log\Delta(H_i)\big)
       +2nL\sum_i\log p_i.                                              \tag{5}
```
Every node of $`H_i`$ has modulus one, so Hadamard gives $`\Delta(H_i)\le c_i^{c_i}`$, with the empty contribution equal to one. For $`r\ge n`$ and $`0\le c\le r`$ one has $`r\log r-c\log c\ge(r-c)\log n`$, using $`0\log0=0`$. For $`c\le n`$ compare each logarithm directly to $`\log n`$. For $`n<c\le r`$ use the increase of $`x\log(x/n)`$. Applying (2) to (5) now gives
```math
 2\log V\ge J\log n-(bL^2+\textstyle\sum_i r_i)\log W_0
                       +2nL\sum_i\log p_i .
```

A row of divided derivative order $`j`$ at $`z`$ has Euclidean norm at most $`\sqrt N\,N^j\max(1,|z|)^{N-1}`$. The sum of $`\log^+|z|`$ over all nodes with their multiplicities equals $`(L+\sum_i p_i)h`$ because every omitted shared node has modulus one. Hadamard gives
```math
              2\log V\le J\log N+2N(L+\textstyle\sum_i p_i)h.
```
Indeed $`J=N+bL(L-1)`$. The coefficient of $`\log n`$ in the lower estimate is exactly $`J`$ even when every new cyclotomic support overlaps the old one. Comparison gives (3), and $`N/n\le C(L+s)`$, $`J\le b(L^2+s)`$, $`r_i\le b`$ give (4).

## Choosing the primes and the multiplicity

Take $`L\ge2`$ and the first $`s=L^2`$ primes. Since $`p_i\ge i+1`$, the largest half of the list gives $`\sum_i\log p_i\ge (L^2/2)\log L`$. The estimate $`p_i\le8i\log(2i)`$ gives $`L+\sum_i p_i\le20L^4\log(2L)`$. Thus
```math
     L\log L\ge4C\log(2CL^2W_0)
                 \quad\Longrightarrow\quad h\ge\frac{1}{320CL^3}.      \tag{6}
```
Indeed the left side of (4) is at least $`L^3\log L`$, its first term is at most $`2CL^2\log(2CL^2W_0)`$ and its second is at most $`80CL^6\log(2L)h`$. We used $`\log(2L)\le2\log L`$. The prime upper bound above follows from Rosser and Schoenfeld for $`i\ge6`$, and directly for the first five primes. [Rosser and Schoenfeld, Theorem 3 and its corollary](https://doi.org/10.1215/ijm/1255631807).

For $`C\le C_0`$ put $`Y=\log(e^e W_0)`$. An integer of size $`L\asymp_{C_0}Y/\log Y`$ with a sufficiently large implied constant satisfies (6). Indeed $`L\log L`$ then dominates $`4C(\log W_0+\log(2C)+2\log L)`$ for large $`Y`$, and a larger constant covers bounded $`Y`$. This proves (1).

For growing $`C`$ one can use the actual dimension in (3). At a prime $`p`$ only original torsion orders divisible by $`p`$ can contribute new nodes. A primitive orbit of order divisible by $`p`$ has at most $`\varphi(m)/(p-1)`$ distinct $`p`$th powers if its order is $`m`$. Thus $`N\le bL+ns+k\sum_i1/(p_i-1)`$. For $`L\ge C`$ and $`s=L^2`$ this is $`O(nL^2)`$. The resulting degree cost is $`1+k/n\gg_D h^{-1/3}`$ as $`h\downarrow0`$ when $`W\le h^{-D}`$. [Frobenius and cyclotomic padding in an integral moment certificate](frobenius-and-cyclotomic-padding-in-an-integral-moment-certificate.md).

## A finite overlap calculation

Take $`P=X^2-3X+1`$, $`U=\Phi_3\Phi_6\Phi_9`$ and weight one at every root of $`PU`$. Newton sums give integral moments, and all positive powers of the larger real root generate the quadratic field. With $`L=2`$ take the primes $`2,3`$ in that order. The squared torsion support has orders three and nine, both already present. Cubing gives orders one, two and three, of which only three was present. Hence $`b=12`$, $`(r_1,c_1)=(10,8)`$ and $`(r_2,c_2)=(6,2)`$, giving $`N=30`$ and $`J=54`$. The two powered polynomials are $`X^2-7X+1`$ and $`X^2-18X+1`$, with base resultants $`16`$ and $`225`$. From the discriminant products in (5), the quotient of $`V^2`$ by its asserted multiplicative lower bound is exactly
```math
                   2^{28}3^{22}5^{14}11^4 17^{12}19^8 5779^8 .
```
