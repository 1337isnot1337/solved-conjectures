# Growth between any two fixed orders at prescribed sizes

OpenAI Codex and Cinna Davis

The [exponent theorem](PROOF.md) gives the order of growth for small excess. We complete the range of input sizes, keeping an equality constraint on the smaller sumset. An extra issue arises for bounded starting size. With just one starting point, prescribing the smaller sumset means prescribing the cardinality of an iterated sumset of a single set.

## 1. Statement

Fix integers $`1\le r\lt h`$. Call a pair of integers $`(m,D)`$ attainable if finite nonempty sets $`A,B`$ in a torsion-free abelian group satisfy
```math
 |A|=m,\qquad |A+rB|=m+D .
```
Let $`M_{r,h}(m,D)`$ be the maximum of $`|A+hB|-|A+rB|`$ over such pairs of sets. The reduction to the integers in [§1 of the exponent proof](PROOF.md#1-a-general-upper-bound) applies here.

**Theorem 2.** For every attainable pair with $`D\gt0`$,
```math
 M_{r,h}(m,D)
 \asymp_{r,h}
 \begin{cases}
   D^{2-r/h},& D\le m,
   \\ m^{2-r/h}(D/m)^{h/r},& D\ge m .
 \end{cases}
 \tag{1}
```
For $`D=0`$ the maximum is zero. Every pair with $`m\ge1`$ and $`D\ge r`$ is attainable apart from at most finitely many exceptions depending on the orders. There is no attainable pair with $`0\lt D\lt r`$.

The constants in (1) are uniform over the sizes, with no assertion of uniformity in $`r,h`$. The upper estimate in both ranges is exactly the order in [bound (2)](PROOF.md#1-a-general-upper-bound). The same proof gives the assertions about $`D\lt r`$. The construction in [§2 there](PROOF.md#2-thin-bases-and-isolated-starts) handles $`r\le D\le m`$. We prove the lower bound for $`D\ge m`$, first for large $`m`$ and then for bounded $`m`$ and large $`D`$. For the remaining finitely many attainable pairs with $`D\gt0`$, any realizing sets give at least $`h-r`$ by $`|S+B|\ge |S|+|B|-1`$ and $`|B|\ge2`$.

## 2. A box and coordinate directions

Write $`[0,L]`$ for an integer interval. In a free abelian group with coordinate vectors $`e_1,\ldots,e_s`$, put
```math
 B_0=\bigcup_{i=1}^s [0,L_i]e_i
```
for positive integers $`L_i`$. When useful we work in a larger group with one further coordinate reserved for separating translates, always zero on $`B_0`$.

A nonnegative vector $`x`$ is in $`qB_0`$ exactly when $`\sum_i\lceil x_i/L_i\rceil\le q`$. For a fixed set of $`j`$ positive coordinates the positive ceilings can be chosen in $`\binom qj`$ ways by taking their partial sums in $`\{1,\ldots,q\}`$. Each such choice gives the product of the corresponding $`L_i`$ as the number of vectors. Thus
```math
 |qB_0|=\sum_{j=0}^q\binom qj E_j(L_1,\ldots,L_s),
 \tag{2}
```
where $`E_j`$ is the elementary symmetric polynomial, $`E_0=1`$ and $`E_j=0`$ for $`j\gt s`$.

Suppose $`r`$ specified axes have a common length $`L`$. On these axes put $`v_i=L+1-a_i`$ for integers $`1\le a_i\le L`$, and set the other coordinates of $`v`$ to zero. Then
```math
 |rB_0\cap(v+rB_0)|=\prod_{i=1}^r a_i ,
 \tag{3}
```
numbering the specified axes first. A common vector must be positive on all $`r`$ of them. This uses all $`r`$ summands on the unshifted side and confines it to the box with $`v_i\le x_i\le L`$ there and zero elsewhere. Conversely every vector in the box works on both sides.

## 3. All $`D\ge m`$ for large $`m`$

Take $`s=h`$, put $`k=\lceil m^{1/h}\rceil`$ and $`\rho=D/m\ge1`$, and take all lengths equal to
```math
 L=\lfloor c k\rho^{1/r}\rfloor .
```
Here $`c\gt0`$ is a sufficiently small constant depending just on $`r,h`$. Set $`B=B_0`$, $`S=|rB|`$. For all sufficiently large $`m`$, uniformly in $`\rho`$,
```math
 S\asymp_{r,h} L^r,\quad |hB|\ge(L+1)^h,\quad
 L\asymp_{r,h} k\rho^{1/r}.
 \tag{4}
```
These follow from (2) and by choosing one summand on each axis.

Choose a nested family $`C_0\subset\cdots\subset C_m`$ of subsets of $`[0,k-1]^h`$ with $`|C_j|=j`$. With $`m-t`$ points in the box and $`t`$ singletons at distinct positive levels of the extra coordinate, the order-$`r`$ count is
```math
 U(t)=|C_{m-t}+rB|+tS .
```
We may take $`C_0=\varnothing`$. Since any vector in $`rB`$ has at most $`r`$ positive coordinates,
```math
 U(0)\le k^h+\sum_{j=1}^r\binom hj k^{h-j}(rL)^j
 \le m+D/2 .
 \tag{5}
```
Indeed the coordinates exceeding $`k-1`$ have at most $`rL`$ possible values each. For the second inequality, $`k^h=m+o(m)`$, and the sum is at most $`k^h\rho\sum_{j=1}^r\binom hj(rc)^j`$. Choose $`c`$ to make the latter sum of coefficients at most $`1/8`$ and then take $`m`$ large. On the other hand $`U(m)=mS\gt m+D`$ by (4), since $`S/\rho\gg_{r,h}k^r`$.

The increments of $`U`$ lie in $`[0,S]`$. Removing a point of the core costs at most its $`S`$ translates, which are replaced at a new level. For the least $`t`$ with $`U(t)\ge m+D`$ we obtain
```math
 t\ge D/(2S)\gg_{r,h} k^{h-r},\qquad
 0\le F=U(t)-(m+D)\lt S .
```
In particular $`t`$ tends to infinity uniformly for $`D\ge m`$.

Write $`F`$ as a sum of a bounded number of products of $`r`$ integers between $`1`$ and $`L`$. First take $`\lfloor F/L^r\rfloor=O_{r,h}(1)`$ copies of $`L^r`$. Write the remainder in base $`L`$. Each nonzero digit term $`aL^j`$ takes $`j`$ factors $`L`$, one factor $`a`$, and $`r-j-1`$ factors $`1`$.

For each product, place two of the isolated starts at a common new level with difference $`v`$ as in (3). The two starts remain distinct. Give different pairs different levels and keep them apart from the box and remaining singletons. This decreases $`U(t)`$ by exactly $`F`$ at order $`r`$, as required. At least $`t/2`$ singletons are still isolated for all sufficiently large $`m`$. All other levels have nonnegative growth because $`0\in B`$. By (4) the growth between the two orders is at least
```math
 (t/2)(|hB|-S)\gg_{r,h} k^{h-r}L^h
 \asymp_{r,h}m^{2-r/h}\rho^{h/r}.
```

## 4. Prescribing the smaller iterated sumset

We need a construction that works even with no spare starts for pairs. We show that for every sufficiently large integer $`T`$ there is a set $`B`$ with
```math
 |rB|=T,\qquad |hB|\gg_{r,h} T^{h/r}.
 \tag{6}
```
It also provides a specified block of $`r`$ axes, of common length $`L\asymp_{r,h}T^{1/r}`$, on which (3) remains valid for $`B`$.

For $`r=1`$ take $`h`$ axes with lengths differing by at most one and summing to $`T-1`$. Choose the first as the specified block. Assume henceforth $`r\ge2`$. Put $`p=r-1`$. Use $`s=h+r^2+2`$ axes, partitioned as follows.

* Reserve $`h`$ axes for the lower bound on $`|hB|`$.
* Reserve one block of $`r`$ axes for (3), and $`p`$ other blocks of $`r`$ axes each.
* The last two axes have lengths $`L+u,L-u`$ with $`0\le u\lt L`$. All other axes have length $`L`$.

Form $`B_0`$ as in §2. To it adjoin $`p`$ points $`z_1,\ldots,z_p`$, one in each of the $`p`$ other blocks. Each $`z_i`$ is positive on its whole block and zero elsewhere. Its first coordinate in that block is either $`L`$ or $`L+1`$. Its remaining $`r-1`$ coordinates are between $`1`$ and $`L`$.

Count $`rB`$ first by fixing the multiplicities of the added points, allowing repetitions. Before correcting overlaps this gives
```math
 P(L,u)=\sum_{j=0}^r\binom{p+j-1}j |(r-j)B_0|.
 \tag{7}
```
A fixed multiplicity vector of total $`j`$ contributes a translate of $`(r-j)B_0`$, with $`0B_0=\{0\}`$.

**Overlap calculation.** Suppose equal vectors arise with different multiplicities. Choose $`i`$ for which the first representation uses $`z_i`$ more often. After subtracting the common copies, the other side has to supply positive coordinates on the entire block of $`z_i`$ without using that point. The other added points vanish there. This requires $`r`$ axis summands, so the other representation was unmodified, with no added points and no copies cancelled. The vector is supported on this block and every coordinate there is at most $`L`$. Its first coordinate forces exactly one $`z_i`$, of first coordinate $`L`$, on the first side and precludes any other added point.

Conversely when the first coordinate is $`L`$, every vector in that block with first coordinate $`L`$ and other coordinates between the corresponding entries of $`z_i`$ and $`L`$ can be obtained both ways. The difference from $`z_i`$ uses at most $`r-1`$ axis summands. These overlaps are disjoint among the blocks. Thus the correction to subtract in (7) for point $`i`$ is
```math
 0\ \text{ if } z_{i,1}=L+1,\qquad
 \prod_{\ell=2}^r(L+1-z_{i,\ell})\ \text{ if } z_{i,1}=L .
 \tag{8}
```
Here the subscripts refer to coordinates within its own block.

**Choice of the lengths.** By (2) the right side of (7) is symmetric and of degree at most one in each separate axis length. Its dependence on the last two lengths is through their sum and product. Consequently
```math
 P(L,u)=P(L,0)-u^2 Q(L)
```
where $`P(L,0)`$ has degree $`r`$ in $`L`$ and $`Q(L)`$ has degree $`r-2`$, both with positive leading coefficients. Indeed in $`|rB_0|`$ the $`E_r`$ term contains products of $`r`$ axes including the last two. Every summand of (7) has nonnegative coefficients in the lengths.

Choose the least positive integer $`L`$ with $`P(L,0)\ge T`$. Then $`L\asymp_{r,h} T^{1/r}`$ and the excess over $`T`$ is $`O_{r,h}(L^{r-1})`$ by the difference between consecutive polynomial values. Take
```math
 u=\left\lfloor\sqrt{\frac{P(L,0)-T}{Q(L)}}\right\rfloor .
```
For large $`T`$ this is $`O_{r,h}(\sqrt L)`$, so the lengths are positive. The remaining error satisfies
```math
 0\le P(L,u)-T\lt (2u+1)Q(L)
       =O_{r,h}(L^{r-3/2})\lt L^{r-1}.
```
Its base-$`L`$ expansion uses at most $`p=r-1`$ digits. Give each digit a separate block. For a zero digit choose first coordinate $`L+1`$. For a positive term $`aL^j`$, choose the first coordinate $`L`$ and set the $`r-1`$ factors in (8) to $`j`$ copies of $`L`$, one $`a`$ and the rest $`1`$. This realizes the exact correction.

Now $`|rB|=T`$ and the first $`h`$ reserved axes give $`|hB|\ge(L+1)^h`$. Finally (3) holds on the reserved block. To be positive on all its axes, any point of $`rB`$ needs all $`r`$ summands on those axes since none of the added points uses them. This proves every assertion of (6).

## 5. Bounded starting size

Fix any $`m`$ smaller than the threshold in §3 and let $`D`$ be large. Apply §4 with
```math
 T=\left\lceil\frac{m+D}{m}\right\rceil,\qquad
 F=mT-m-D,\qquad 0\le F\lt m .
```
Start with $`m`$ singletons at distinct levels of the extra coordinate. If $`F\gt0`$ then $`m\ge2`$ and $`F\le L`$ for large $`D`$. Place two at a common level with displacement (3), using factors $`F,1,\ldots,1`$ on the reserved axes. This gives precisely $`m+D`$ at order $`r`$. Regardless of the correction, $`A+hB`$ contains at least one translate of $`hB`$. Thus
```math
 |A+hB|-|A+rB|\ge |hB|-mT\gg_{r,h} T^{h/r}.
```
Here $`h/r\gt1`$ and $`m`$ ranges over a fixed finite set determined by $`r,h`$. This has the required order, proves attainability in the remaining unbounded range, and finishes the proof of (1).

[Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3206)
