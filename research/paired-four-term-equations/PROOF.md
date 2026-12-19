# Two uniform ranges for commonness of paired four-term equations

This is a partial result on [Dong, Mani, Pham and Tidor, Question 11](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v33i4p46/pdf#page=13). See the [audit](AUDIT.md) for the source match and existing results.

Divide out the common factor, exchange variables within pairs to remove signs and reorder the pairs. Thus $`1\le a\le b`$ are coprime. Set $`r=b/a`$ and consider
```math
 ax+by=ax'+by',\qquad x,y,x',y'\in[n].
```

Let $`r_0`$ be the unique root greater than 3 of $`13r^3-60r^2+38r-11=0`$. It lies strictly between $`157/40`$ and 4.

**Theorem.** If $`1\lt r\lt r_0`$ then the equation is uncommon over the integers. If $`r\ge16`$ then the equation is common over the integers. The latter conclusion holds for every sufficiently large $`n`$, with no divisibility condition. The case $`r=1`$ was known to be common. The [ratio-four supplement](RATIO-FOUR.md) adds a counterexample inside $`r_0\le r\lt16`$. The [integer-ratio supplement](INTEGER-RATIOS.md) handles all integer ratios in this interval. The [two-cut argument](STRIPS.md) improves the common range to $`r\ge233/40`$ for arbitrary denominators. The [packet argument](PACKETS.md) gives uncommonness throughout $`1\lt r\le101/25`$.

## 1. The quadratic variation

Let the two color probabilities be $`(1\pm f)/2`$ for $`f:[n]\to[-1,1]`$. Sum their respective fourfold products over all ordered solutions and multiply by 8. This gives the solution count plus $`Q(f)+R(f)`$, where $`Q`$ sums the six pair products and
```math
 R(f)=\sum_{v}\left(\sum_{ax+by=v} f(x)f(y)\right)^2\ge0.
```
Thus commonness in Definition 4 of the paper is equivalent to $`Q`$ being positive semidefinite at every sufficiently large $`n`$. If $`Q(f)\lt0`$, scaling by a sufficiently small positive constant accommodates both the probability constraint and the quartic term.

Write $`n=bN+s`$, $`0\le s\lt b`$, $`F(j)=\sum_{i\le j} f(i)`$ over $`i\in[n]`$, and $`M=F(n)`$. Put
```math
 D_1=\sum_{d\in\mathbb Z}(n-a|d|)_+\sum_i f(i) f(i+bd),
 \qquad
 D_2=\sum_{d\in\mathbb Z}(n-b|d|)_+\sum_i f(i) f(i+ad)
```
with $`f`$ extended by zero, and $`v_+=\max(v,0)`$. These are precisely the contributions of $`x,x'`$ and $`y,y'`$, since $`x-x'=bd`$ and $`y'-y=ad`$. Both forms are nonnegative. On each residue class they use the triangular kernel, which for integral width $`L`$ is the Gram matrix of intervals of length $`L`$ through their overlap sizes. Fractional widths interpolate the adjacent integer widths, after factoring out the slope.

The four remaining pairs contribute the cross term. At fixed $`d`$ the sum factors, with the sum of the two values on each side of a difference. For difference $`h\ge0`$ this latter sum is
$`F(n-h)+M-F(h)`$, unchanged under reflection $`i\mapsto n+1-i`$. Therefore the cross term depends only on the symmetric part of $`f`$. Each $`D_i`$ is reflection-invariant and splits orthogonally between the symmetric and antisymmetric parts. For a lower bound on $`Q`$ we can restrict to symmetric $`f`$. Then $`F(n-h)=M-F(h)`$, so
```math
 Q=D_1+D_2+4M^2+8\sum_{d=1}^N (M-F(ad))(M-F(bd)).
 \tag{1}
```
The term at $`d=N`$ is zero when $`s=0`$.

## 2. Uncommonness by a chain of frequencies

For this section only, $`f`$ is a bounded symmetric function on $`[0,1]`$, piecewise continuous and of zero integral. Its primitive $`F`$ is antisymmetric about $`1/2`$, extended by zero outside the interval. With grid values $`f(j/n)`$, the limit of $`b Q/n^3`$ is
```math
 \mathcal Q(F)=
 \frac{2}{r}\int F^2+
 r^2\int_{\mathbb R}(F(u)-F(u-1/r))^2\,du
 +8\int_0^1 F(t)F(t/r)\,dt .
 \tag{2}
```
Here the first integral is over $`[0,1]`$. To justify the cross term one may use the unsymmetrized finite expression before (1). Riemann sums converge to the symmetric formula with mean zero even though reflection on $`[n]`$ shifts the argument by $`1/n`$. Equivalently take the samples at $`(j-1/2)/n`$, choosing values at the finitely many breaks symmetrically. For $`D_1`$ the limit is the integral of $`f(u)f(v)`$ against $`1-|u-v|/r`$, by summing over differences. The constant term vanishes and integrating the distance kernel gives $`2\int F^2/r`$, since $`\int_{u\le x\lt v} f(u)f(v)\,du\,dv=-F(x)^2`$. For $`D_2`$ the kernel is $`r(1-r|u-v|)_+`$. This is $`r^2`$ times the length of overlap of two intervals of length $`1/r`$, giving the second term. All these limits are ordinary Riemann sums in the difference parameter and the starting position.

Suppose $`r>1`$. For an integer $`K\ge2`$ put $`L=a^K b`$ and
```math
 W(t)=\sum_{j=0}^{K-1}(-1)^j\sin(2\pi L r^j t).
```
Every frequency and each frequency divided by $`r`$ is integral. Thus $`W`$ is antisymmetric about $`1/2`$ and has period $`1/r`$. For any fixed symmetric piecewise constant $`g`$ on $`[0,1]`$, set $`F=gW`$ on that interval, extended by zero. Use only breakpoints at $`1/r,1-1/r`$ when taking a nonconstant $`g`$. At these points all sines vanish, so $`F`$ is continuous and its derivative is an admissible test after scaling.

More generally we can multiply $`L`$ by any positive integer $`m`$. With $`K`$ fixed, as $`m\to\infty`$, $`W^2`$ averages to $`K/2`$ on every subinterval and $`W(t)W(t/r)`$ averages to $`-(K-1)/2`$. Indeed each equal-frequency pair gives half the interval length with the indicated sign and the unequal frequencies have integrals tending to zero. Using periodicity in the second term, then letting $`K\to\infty`$, gives
```math
 \lim_{K\to\infty}\lim_{m\to\infty}\frac{2\mathcal Q(gW)}{K}
 =\frac2r\int g^2+r^2\int_{\mathbb R}(g(u)-g(u-1/r))^2\,du
 -8\int_0^1 g(t)g(t/r)\,dt ,
 \tag{3}
```
where $`g`$ too is extended by zero.

* Taking $`g=1`$ on the interval gives $`2/r+2r-8`$, negative for $`1\lt r\le3`$.
* For $`3\le r\lt r_0`$, take $`g=x`$ on the two end intervals of length $`1/r`$, with height 1 between them. The shifted difference has integral of its square equal to $`2(x^2+(1-x)^2)/r`$. Also $`g(t/r)=x`$ almost everywhere. Thus (3) is
```math
 \frac2r\left(1+\frac{2(x^2-1)}r\right)
 +2r(x^2+(1-x)^2)-8x\left(1+\frac{2(x-1)}r\right).
```

With $`x=5/6`$, multiplying by $`9r^2`$ gives $`13r^3-60r^2+38r-11`$. Its derivative is positive for $`r\ge3`$. The polynomial at $`157/40`$ is $`-7391/64000`$ and at 4 is 13. This proves strict negativity in the claimed range.

Fix $`K`$, then $`m`$ sufficiently large to obtain a strictly negative value in (2). This uses only finitely many frequencies. After fixing these and taking a sufficiently small fixed positive multiple of the derivative as the perturbation, the negative quadratic term dominates the quartic one for all sufficiently large $`n`$. Indeed there are $`O_{a,b}(n^3)`$ solutions and the derivative is bounded. This even gives a fixed relative saving.

## 3. Finite-grid reductions for the common range

Assume $`r\ge16`$ and $`n`$ sufficiently large depending on $`a,b`$. Return to the discrete notation in (1), with $`f`$ symmetric. Define
```math
 X_d=F(ad),\qquad Y_d=F(bd)-M/2 \quad(1\le d\le N).
```
For step $`b`$ use residue totals $`m_h=\sum_{j=0}^N f(h+bj)`$ for $`1\le h\le b`$, with zero padding, and prefixes $`P_h(d)=\sum_{j=0}^{d-1} f(h+bj)`$. For each cut between two consecutive positions, the pairs crossing that cut account for one unit of distance. Summing gives
```math
 D_1=\left(n-\frac{aN}{2}\right)\sum_h m_h^2
       +2a\sum_h\sum_{d=1}^N(P_h(d)-m_h/2)^2.
 \tag{4}
```
Indeed the signed distance sum for one class is $`2\sum_{d=1}^N P_h(d)(m_h-P_h(d))`$. Consecutive differences of the centered prefixes give $`f`$. Using $`(u-v)^2\le2u^2+2v^2`$ and the two endpoint values $`\pm m_h/2`$, we obtain
```math
 \sum_i f(i)^2\le \frac{2}{a}D_1 .
 \tag{5}
```
Here $`n-aN/2\ge a/2`$ suffices for the endpoints.

Put $`S=\sum_{h>s}m_h`$. Reflection gives $`2\sum_d Y_d=S`$. In fact the coefficient of $`f(i)`$ in $`\sum_{d=1}^N F(bd)`$ is $`N-\lfloor(i-1)/b\rfloor`$, and together with the reflected coefficient this is $`N+\mathbf 1_{\{h>s\}}`$ for $`i\equiv h\bmod b`$ with $`1\le h\le b`$. Thus the cross term in (1) equals
```math
 4(N+1)M^2-4M\left(\sum_d X_d+S\right)+8\sum_d X_d Y_d .
```
Completing the square and using Cauchy on the $`N+1`$ summands in the parentheses gives
```math
 Q\ge (1-o(1))D_1+D_2-\|X\|_2^2+8\langle X,Y\rangle .
 \tag{6}
```
Indeed $`S^2\le b\sum_h m_h^2=o(1)D_1`$ by (4). In the rest of the proof all errors are uniform in $`f`$ for fixed $`a,b`$ as $`n\to\infty`$.

## 4. A weighted estimate on chains

Here is a bound used for $`D_2`$. On a path with $`p\ge1`$ interior values $`u_1,\ldots,u_p`$ and endpoints $`u_0=-w/2,\ u_{p+1}=w/2`$, give the first and last edges weight $`1/5`$ and all other edges weight 1. Let $`E`$ be the sum of the squared increments times these weights. Then
```math
 \sum_{i=1}^p u_i^2\le \frac{p^2+18p+1}{8}E,\qquad
 w^2\le(p+9)E .
 \tag{7}
```

For a proof, write the increments as $`\Delta_j=u_j-u_{j-1}`$ and the edge weights as $`c_j`$. Then $`u_i`$ is half the sum of the increments through edge $`i`$ minus half the sum after it. As a linear map from the vector $`(\sqrt{c_j}\Delta_j)_j`$, the rows have Gram matrix
```math
 K_{i\ell}=\frac{p+9}{4}-\frac{|i-\ell|}{2}.
```
The absolute row sum is greatest in a central row. Moving from row $`i`$ to $`i+1`$ for $`i\le p/2`$ adds $`|(p+9)/4-i/2|`$ and removes $`|(p+9)/4-(p-i)/2|`$, giving a nonnegative difference. In the center all entries are nonnegative and the sum of distances is at least $`(p^2-1)/4`$. Hence the largest eigenvalue is at most the first constant in (7), by the absolute row sum bound. The second estimate is Cauchy's inequality with $`\sum_j 1/c_j=p+9`$.

## 5. Two uses of the short-step term

Linearly interpolate $`G(j)=F(j)-M/2`$ on $`[0,n]`$. We prove
```math
 D_2\ge \frac{8r}{5}\|X\|_2^2,\qquad
 \int_0^n G(u)^2\,du\le 0.292\,b\left(D_2-\frac{8r}{5}\|X\|_2^2\right).
 \tag{8}
```

For the step $`a`$, take the $`a`$ residue sequences of lengths $`m`$, each in its original order. In this section $`m`$ denotes a length, not a residue sum. On one such sequence use prefixes $`P(j)`$, from $`P(0)=0`$ to $`P(m)=w`$, constant outside $`[0,m]`$. For $`L=N,N+1`$ let
```math
 W_L(j)=P(j)-P(j-L),\qquad
 E_L=\sum_{\mathrm{classes}}\sum_{j=1}^{m+L-1} W_L(j)^2 .
```
The overlap of length-$`L`$ windows at separation $`|d|`$ is $`(L-|d|)_+`$. Consequently
```math
 D_2=b\left((1-s/b)E_N+(s/b)E_{N+1}\right).
 \tag{9}
```

In each class give windows $`1\le j\le L`$ and $`m\le j\le m+L-1`$ weight $`1/5`$, leaving all others at weight 1. They are disjoint sets for large $`n`$. Denote the resulting energy, summed over classes, by $`E'_L`$. The first $`N`$ windows of the first set in each class are ordinary prefixes. At length $`d\le N`$ their sum over classes is $`F(ad)`$. Reflection gives the same sum of squares at the other end. Cauchy yields
```math
 b E'_L\le b E_L-\frac{8r}{5}\|X\|_2^2.
 \tag{10}
```
Averaging proves the first part of (8).

For the second part, partition $`1,\ldots,m-1`$ in a given class into chains with step $`L`$. Each chain has an incoming edge from a nonpositive index and an outgoing edge to an index at least $`m`$. Center the prefixes by subtracting $`w/2`$. The chain energies are exactly the contributions to $`E'_L`$, including the two end weights. Each chain has at least one interior value for large $`n`$, and at most
$`\lceil(m-1)/L\rceil\le r+1`$, since $`m\le\lceil n/a\rceil`$, $`L\ge N`$ and $`r`$ is fixed. For nonintegral $`r`$ use $`(m-1)/L\le r+o(1)`$ and the fixed gap to the next integer. For integral $`r`$ the ceiling is at most $`r+1`$ eventually.

Apply (7) and sum. The two extra centered values at $`0,m`$ have total square $`w^2/2`$ per class, bounded by $`(r+10)/(2L)`$ times that class's energy by averaging the second estimate of (7) over the $`L`$ chains. We get
```math
 \sum_{\mathrm{classes}}\sum_{j=0}^m (P(j)-w/2)^2
 \le\left(\frac{r^2+20r+20}{8}+o(1)\right)E'_L .
 \tag{11}
```

At each integer $`0\le i\le n`$, $`G(i)`$ is the sum of the centered prefixes from the $`a`$ classes at their respective lengths through position $`i`$. Each such prefix is used at most $`a`$ times, including the endpoints. By Cauchy and convexity on each interpolation interval, the integral of $`G^2`$ is at most $`a^2`$ times the left side of (11). For $`r\ge16`$,
```math
 \frac{r^2+20r+20}{8r^2}\le\frac{596}{2048}\lt 0.292 .
```
Using (10) and averaging with (9) proves (8), since $`a^2 r^2=b^2`$.

## 6. Sampling the long-step prefixes

Extend $`G`$ by $`G(u+n)=-G(u)`$, consistently since $`G(0)=-G(n)`$. For any $`\lambda>0`$,
```math
 \|Y\|_2^2\le
 \frac{\coth(\lambda b/2)}{2\lambda}
 \int_0^n\big(G'(u)^2+\lambda^2G(u)^2\big)\,du .
 \tag{12}
```
Indeed the sample points $`bd`$ for $`1\le d\le N`$ have cyclic gaps at least $`b`$, including the last gap of $`b+s`$. Their intervals of radius $`b/2`$ are disjoint up to endpoints on the circle of length $`n`$, and the energy density is periodic. On a half interval of length $`b/2`$, measuring $`u`$ away from its sample, the least energy with initial value $`v`$ is attained by
$`v\cosh(\lambda(b/2-u))/\cosh(\lambda b/2)`$.
This function has zero derivative at the free end and second derivative equal to $`\lambda^2`$ times itself, so integration by parts cancels the cross term with any difference vanishing at the sample. Its energy is $`\lambda\tanh(\lambda b/2)v^2`$. Summing both halves proves (12).

Let $`B=D_2-(8r/5)\|X\|_2^2\ge0`$. Take $`\lambda b=21/2`$ and use (5) and (8), observing that $`\int_0^n G'^2=\sum_i f(i)^2`$. We have
```math
 \|Y\|_2^2\le
 1.001\left(\frac{2r}{21}D_1+0.292\frac{21}{4}B\right)
 \le 0.096\, r (D_1+B).
 \tag{13}
```
Here $`\coth(21/4)\lt1.001`$ follows from $`e^{21/2}>2001`$, and the second inequality uses $`r\ge16`$.

Finally (6) and completion of a square give
```math
 Q\ge (1-o(1))D_1+B-\frac{16}{8r/5-1}\|Y\|_2^2 .
```
Since $`16\cdot0.096=1.536\lt 8/5-1/16`$, (13) makes this nonnegative for every sufficiently large $`n`$. The argument is uniform over the entire finite vector space of real perturbations. This finishes the positive range and the theorem.

[Source and checks](AUDIT.md) · [Exact checker](check_pairs.py) · [Overview](README.md)
