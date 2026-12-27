# A threshold independent of both multiplicities

For the local calculation in [quantum Laurent positivity](https://github.com/1337isnot1337/solved-conjectures/issues/3042), we strengthen the [linear bound](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/uniform.md). We assume the same graded character, numerical hard Lefschetz and duality inputs.

**Theorem.** There exists an absolute integer $`K`$ with the following property. Take the alphabets $`[2]_v,[3]_v`$ in either order with multiplicities $`2A,3B`$ respectively, with either type on each side. At parameter $`v^2`$ or $`v^3`$, for any number $`k\ge K`$ of arrows per pair the [two-alphabet formula](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/shuffle.md) has output $`W`$ satisfying
```math
 (v^2-1+v^{-2})W\in\mathbb N[v^{\pm1}] .
```
We do not give the value of $`K`$. The point is that it does not depend on $`A,B`$.

## Setup

Otherwise take a sequence of failures with $`k\to\infty`$. Use both sign twists, apply the [reflections](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/hook-extension.md) to reduce the counts, and orient them, as in the linear bound. Write $`a=dL\ge b=eM`$ for the two counts, $`\{d,e\}=\{2,3\}`$. Pass to a fixed orientation. Both $`L,M`$ tend to infinity by the [one-sided result](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/one-side.md). We have
```math
 L\le kb/2,\qquad M/(ka)=o(1),\qquad dL-L-M\ge L/3 .
```
Use $`D=kab-a-b+1`$, $`\delta=d\binom L2+e\binom M2`$. As in the linear bound, a failure requires a central exponent at degree $`r=\delta+t\le D/2`$ with
```math
 t\to\infty,\qquad t\le \tfrac d2 L(kb-L).
```
Indeed the cut threshold there is at least a positive constant times $`kM`$, since the proof of this particular estimate uses only $`L/b\le k/2`$, $`M/a=O(1)`$ and $`k\to\infty`$.

The two current images have already been accounted for by the length-two adjoint in degree $`r`$ and the length-three adjoint in degree $`r-1`$. We need contributions at least
```math
 U_t=[z^t]\frac{1-z}{(z)_L(z)_M},
 \qquad (z)_j=\prod_{i=1}^j(1-z^i).
```
We will count a supply $`J_r`$ of still available central contributions in degree $`r`$ itself. The choice will depend on the range of $`t`$. Both choices are nonnegative combinations of multiplicities, hence nondecreasing up to the middle.

## Alternation and cuts

Use the [polynomial quotient](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/cyclic-quotient.md) **before** removing the translation parameter. Divide the $`x`$ variables into $`d`$ blocks of lengths $`L_i=L+O(1)`$ and the $`y`$ variables into $`e`$ blocks of lengths $`M_j=M+O(1)`$. Alternate within every block. After the two sign twists this computes the weight space of these occupancies in the Schur–Weyl description. Indeed the coefficient at a tensor of prescribed colors must alternate under permutations fixing that tensor, and it determines every coefficient on the orbit.

In a block of length $`l`$ take distinct nonnegative exponents. Subtracting $`0,\ldots,l-1`$ from their increasing list, then reversing, gives a partition with at most $`l`$ rows. Its size will be called the excess. If the partition fits in $`m`$ rows and $`h`$ columns, the chosen exponents include $`0,\ldots,l-m-1`$ and are all less than $`l+h`$. Different lists of subsets give linearly independent alternants in the polynomial ring by disjoint monomial supports.

We show independence in the quotient by excluding these supports from the alternated ideal. A cut product has $`u`$ selected sources and $`w`$ selected opposite sinks with
```math
 u,w\ge1,\qquad u/a+w/b\ge1 .
```
Every selected source is paired with every selected sink by a factor $`(x_i-y_j)^k`$. We can check each product separately, even for balanced relations. Before full alternation we may first alternate the multiplier within the selected and unselected parts of each block, since the product is invariant there. In particular its exponents are distinct among the selected variables of each block. We apply the following consequences to any monomial of the expansion that could give the chosen exponents up to block permutations.

1. If all blocks on the two sides have excess partitions of widths at most $`h,g`$ respectively, the total degree supplied by the product satisfies
```math
 kuw\le u(L+h+O(1))-u^2/d+w(M+g+O(1))-w^2/e
 \le (L/b+M/a)uw+u(h+O(1))+w(g+O(1)).                \tag{1}
```
In fact, for $`c`$ selected variables in a block of length $`l`$ and width $`h`$, take the largest possible $`c`$ distinct exponents below $`l+h`$ and subtract $`\binom c2`$ for the multiplier. This gives $`c(l+h-c)`$. Sum and use Cauchy–Schwarz and the cut inequality.

2. If each source block includes $`0,\ldots,s-1`$, write $`R_x=a-u\le aw/b`$. At least $`ds-R_x`$ selected sources carry these low exponents. In a block with $`j`$ such selected sources the product can supply them at most $`j(s-j)`$ degrees by the same argument. There are $`s-j`$ unselected sources among these positions. If the sink exponents are all at most $`G`$, the factors on the low selected sources therefore force
```math
 kw(ds-R_x)\le sR_x+wG .                                \tag{2}
```
There is also the reversed inequality with the roles of the two sides exchanged.

Each alternating family counted below starts in degree at least $`\delta`$ and has degrees at most $`r`$. If it gives $`N`$ independent vectors in the designated weights or types, then
```math
 J_r\ge N/(t+1)^2 .                                     \tag{3}
```
Indeed the translation parameter contributes one polynomial variable. At any degree through $`r`$ the dimension in the family’s weights or types before removing translation is the sum of the corresponding dimensions after removal through that degree. The first possible degree is at least $`\delta`$ by block alternation. Monotonicity now gives (3) by summing over the degrees once more.

## When $`t/M^2`$ is bounded

Take the occupancies $`(A+2,A-2)`$ on the length-two alphabet and $`(B,B,B)`$ on the length-three alphabet. Use their joint weight dimension for $`J_r`$. Only length-two partitions of difference at least four can occur in this weight, and each has weight multiplicity one. For any such even difference $`j`$, the central coefficient of $`(v^2-1+v^{-2})[j+1]_v`$ is one, with all other coefficients nonnegative. On the length-three alphabet the chosen weight specializes to one. Hence this dimension indeed supplies at least as many available contributions as claimed. Neither the length-two rectangle nor its adjoint occurs. The minimum degree in these weights is $`\delta+4`$.

We give the count with all partition sizes measured in boxes. Put $`T=\lceil\sqrt t\rceil`$. Fix a sufficiently small constant $`\eta>0`$ and put $`f=\lceil\eta T\rceil`$. The constant may depend on an upper bound for $`t/M^2`$ on this subsequence. Start with every pair of partitions of total size at most $`t`$ with at most $`L,M`$ rows, respectively. There are at least $`U_t`$ such pairs. From each diagram delete the first $`f`$ rows and the first $`f`$ columns, or all that exist. Record the deleted rows and then the deleted columns on what remains.

The remaining total size is at most $`(1-\eta/2)t`$. In each original diagram every box lies in the first $`T`$ rows or the first $`T`$ columns, since a larger square would exceed $`t`$. The first $`f`$ rows contain at least a fraction $`f/T`$ of the first $`T`$ rows by monotonicity, with the same assertion for columns. Take the larger of the two deleted counts. Also each remaining diagram has width and height at most $`t/f`$.

In each remaining diagram split its rows alternately between two blocks on that side. This is injective since sorting the two lists together recovers the diagram. On the side of length parameter $`Q=L`$ or $`M`$ each of the two lists has at most $`\lceil\max(0,Q-f)/2\rceil`$ rows. The fifth block is available for a free partition in a square of side
```math
 j=\lfloor\sqrt{\eta t/8}\rfloor.
```
This leaves room for the degree shift four for large $`t`$. Since $`T=O(M)`$ and $`M=O(L)`$, take $`\eta`$ small enough that $`j`$ is at most one quarter of either length parameter. All five blocks have widths $`O_\eta(T)`$ and include an initial segment of consecutive exponents of length at least $`(1/2+\sigma)Q`$ for some fixed $`\sigma>0`$ along this subsequence, for large $`t`$. To see the uniform margin, if $`Q\le 8T/\eta`$ use the saving $`f/2-O(1)`$ in the row bound, and otherwise use the height bound $`t/f`$.

No such monomial survives in an alternated cut product. Indeed take a further subsequence along which $`u/a,w/b`$ converge if any cut is possible. If both limits are positive, divide (1) by $`kuw`$. The right side is at most $`1/2+o(1)`$. If $`w/b\to0`$, take $`s=\lfloor(1/2+\sigma)L\rfloor`$ in (2) and divide by $`kaw`$. The left side tends to $`1/2+\sigma`$, the right side is bounded by $`s/(kb)+G/(ka)\le(1/2+\sigma)/2+o(1)`$. If $`u/a\to0`$ use the reversed inequality with $`s=\lfloor(1/2+\sigma)M\rfloor`$. Now the corresponding right side is at most
```math
 s/(ka)+(L+O_\eta(T))/(kb)\le1/2+o(1).
```
This proves independence.

Let $`P_i(t)`$ count partitions of size at most $`t`$ into at most $`i`$ rows. For each fixed remaining pair there are at most $`P_f(t)^4`$ records of the deleted rows and columns, which suffice to reconstruct the original pair. Consequently
```math
 N\ge U_t\,\binom{2j}j /P_f(t)^4 .
```
The box estimate in the linear bound gives $`\log P_f(t)\le O(\eta\log(1/\eta))\sqrt t`$ for every fixed small $`\eta`$ and all sufficiently large $`t`$, with an absolute implied constant. The logarithm of the binomial coefficient is at least a positive absolute constant times $`\sqrt{\eta t}`$ for large $`t`$. Choose $`\eta`$ sufficiently small and (3) gives $`J_r\ge U_t`$.

## When $`t/M^2\to\infty`$

Use the same $`J_r`$ as in the one-sided estimate. The source blocks have lengths $`L`$. Fix the sink partition $`\rho=(M+2,M-2)`$ for $`e=2`$ or $`(M+1,M,M-1)`$ for $`e=3`$. Use only the sink Vandermonde in each block of lengths $`\rho_i`$. Their product has the untwisted Specht type $`\rho^T`$ by the Specht polynomial construction. Its nonzero vector after block alternation counts one dimension per copy of this type, since the multiplicity of the specified weight in the twisted type $`\rho`$ is one. We count the full balanced source weight. As in the one-sided estimate the sink Schur value pays for this weight, disjointly from the two current allocations.

Put $`\epsilon=1/100`$ and $`\theta=1/1000`$. Choose
```math
 m=\min\{\lfloor(1-\theta)L\rfloor,
             \lfloor\sqrt{2(1-\epsilon)t/d}\rfloor\},\qquad
 h=\lfloor2(1-\epsilon)t/(dm)\rfloor .
```
In each source block keep the first $`L-m`$ exponents, followed by the choices of $`m`$ positions in the next $`m+h`$ with the prefix condition of the linear bound. Thus every prefix of length $`j`$ in the full interval of length $`H=L+h`$ contains at least $`jL/H`$ exponents. The rotation argument gives at least $`\binom{m+h}m/(m+h)`$ choices per block with excess at most $`mh/2`$, so the total degree is at most $`r`$ for large $`t`$.

For some absolute $`\tau>0`$ we have $`H\le(1-\tau)kb`$ eventually. When the square-root choice gives $`m`$, use $`h\le m+2`$ and $`m\le\sqrt{(1-\epsilon)L(kb-L)}`$ as in the one-sided bound. In the capped case $`h\le(1-\epsilon)L(kb-L)/m`$ and $`m/L\to1-\theta>1-\epsilon`$, so $`L\le kb/2`$ again gives the claim.

For a possible cut with $`w/b\to0`$, use (2) with $`s=\lfloor\theta L\rfloor`$, $`G=M+1`$. After division by $`kaw`$ the left side tends to $`\theta`$, whereas the right side is at most $`\theta/2+o(1)`$. Otherwise pass to a subsequence with $`w/b`$ bounded below by a positive constant. At least a fixed positive fraction of the $`u`$ selected sources have exponent less than $`(1-\tau/2)kw`$. Indeed, if this prefix exhausts the interval this is automatic. Otherwise it contains at least
```math
 \frac{(1-\tau/2)kw\,a}{H}
 \ge \frac{1-\tau/2}{1-\tau}\frac{aw}{b}
```
exponents by rounding its length up. At most $`aw/b`$ sources are unselected. Thus the factors on the selected sources must supply at least a fixed positive fraction of $`kuw`$ degrees to sinks. But by the sink part of (1) alone, with zero added width, the sinks can receive at most
```math
 w(M+O(1))-w^2/e\le (M/a)uw+O(w)=o(kuw).
```
This contradiction proves independence here as well.

It follows that
```math
 J_r\ge \binom{m+h}m^d\big/((m+h)^d(t+1)^2).
```
For completeness we check that the change of cap preserves the entropy estimates of the linear bound. We have $`U_t\le P_L(t)P_M(t)`$ and $`\log P_M(t)=o(\sqrt t)`$. In the square-root case $`h\ge m`$, so the lower bound has logarithm at least $`2\log(2)\sqrt{2d(1-\epsilon)t}-O(\log(t+1))`$. This still exceeds the unrestricted partition bound $`\pi\sqrt{2t/3}`$ by a positive multiple of $`\sqrt t`$.

In the capped case write $`x=t/L^2`$. Then $`x\ge1`$ eventually. For bounded $`x`$, Stirling's estimate gives a logarithmic lower bound divided by $`L`$ of at least
```math
 2(1-\theta) F(0.99x)-o(1),\qquad F(y)=(1+y)\log(1+y)-y\log y .
```
Indeed before weakening, the argument of $`F`$ is $`2(1-\epsilon)x/(d(1-\theta)^2)`$ and the multiplier $`d(1-\theta)`$. Use monotonicity and concavity. This exceeds the box upper estimate $`2+\log(x+1/2)+o(1)`$. The gap is positive at one and its derivative times $`x`$ is bounded below by
```math
 1.98(1-\theta)x/(1+0.99x)-x/(x+1/2)>0
```
for $`x\ge1`$. Finally for $`x\to\infty`$ the two logarithms satisfy
```math
 \log J_r\ge dm\log x-O(L+\log(t+1)),\qquad
 \log U_t\le (L+M)\log x+O(L).
```
Here use $`\binom{m+h}m\ge(1+h/m)^m`$ and the box bound as before. The leading gap $`dm-L-M`$ is at least $`L/4`$ eventually. This proves $`J_r\ge U_t`$ also in the last case.

Every proposed sequence of failures has a subsequence covered by the proof. This proves the theorem. It still leaves the local problem for bounded $`k`$ and both counts unbounded.
