# Four-valued binary Niho decimations

**Partial classification for [issue 1856](https://github.com/1337isnot1337/solved-conjectures/issues/1856).** We classify the maximal fourth value, exclude a second infinite family of possible exceptions, give a necessary parity test and bound possible exceptions for rational exponents. The infinite statements have written proofs. The [bounded check](SIEVE.md) uses a short [C++ program](parity.cpp). No Lean verification or independent review is claimed.

## Target and results

Let $`q=2^m`$, $`E=\mathbb F_{q^2}`$, $`n=q+1`$ and $`U=\{u\in E^\times:u^n=1\}`$. Let $`d=1+s(q-1)`$ be coprime to $`q^2-1`$. Assume the Walsh sum
```math
 W_d(a)=\sum_{x\in E}(-1)^{\mathop{\mathrm{Tr}}_{E/\mathbb F_2}(x^d-ax)}
```
takes exactly four values for $`a\in E^\times`$. This is the equal-period binary cross-correlation shifted by one. The conjecture asks whether necessarily
```math
 s\equiv\frac{2^k}{2^k\pm1}\pmod n,\qquad \nu_2(k)\lt\nu_2(m).
```
The known direction and this question appear in [Helleseth and Li, Theorem 4(5) and Open Problem 3, pp. 13–14](https://arxiv.org/pdf/2407.16072v1#page=13), attributed to [Dobbertin, Felke, Helleseth and Rosendahl](https://doi.org/10.1109/TIT.2005.862094). See also [Helleseth's slides](https://people.math.carleton.ca/~finitefields/Files/TH_slides.pdf#page=33). We use the [Ranto–Rosendahl restriction](https://doi.org/10.1109/TIT.2006.885455) in the form on [p. 15 of the survey](https://arxiv.org/pdf/2407.16072v1#page=15). The four values must be
```math
 -q,\quad 0,\quad q,\quad tq,\qquad t=2^j,\quad j>0,\quad 2j\mid m.
```
Write $`r=1-2s\bmod n`$. This is the exponent induced by $`d`$ on $`U`$.

**Theorem.** Each of the following conditions suffices for the predicted classification.

1. $`t=\sqrt q`$. In this case $`r\equiv\pm\sqrt q\pmod n`$.
2. $`r\equiv\pm2^l\pmod n`$ for some $`l`$. In fact this forces $`t=\sqrt q`$.
3. $`m\le24`$, with a computer-assisted exclusion of the remaining candidates.

In particular the conjecture holds for every $`m=2p`$ with $`p`$ prime, without computation. Indeed $`j`$ can then only be $`1`$ or $`p`$. The case $`j=1`$ was settled previously. [Cui, Luo and Xiang, Theorem 2](https://arxiv.org/abs/2605.01786) identify the locally APN case and [Wang and Zhang, Theorem 3.2](https://arxiv.org/abs/2611.27312) classify it. The Walsh spectrum with a general nonzero coefficient of $`x^d`$ reduces to ours by scaling $`x`$, since $`d`$ is invertible. The zero linear coefficient contributes zero. For $`m=2`$ one can also check $`s\bmod 5`$ directly. Only $`2,4`$ remain after removing the two linear powers and the nonunit exponent.

## The projective graph and its two coordinates

Use the projective graph of [Wang and Zhang, Definition 2.6](https://arxiv.org/pdf/2611.27312#page=5),
```math
 K=\{[X:X^d]_{\mathbb F_q}:X\in E^\times\}
   =\{[u:u^r]_{\mathbb F_q}:u\in U\}\subset\mathop{\mathrm{PG}}(3,q).
```
Each one-dimensional $`\mathbb F_q`$-space in $`E`$ meets $`U`$ once. On each such space the map is homogeneous of degree one over $`\mathbb F_q`$. If $`M`$ of these spaces make $`\mathop{\mathrm{Tr}}_{E/\mathbb F_q}(X^d-aX)`$ zero, then summing on the spaces gives $`W_d(a)=q(M-1)`$. Every plane is given by
```math
 \mathop{\mathrm{Tr}}_{E/\mathbb F_q}(aX+bY)=0 .
```
For $`ab\ne0`$ scale by a $`d`$-th root of $`b`$. When a coefficient is zero, exactly one graph point is on the plane. Thus **every plane meets the graph in 0, 1, 2 or $`t+1`$ points**.

Write $`\bar X=X^q`$. On the quadric $`X\bar X=Y\bar Y`$ the pair
```math
 z=Y/X,\qquad w=Y/\bar X
```
parametrizes all of $`U\times U`$, since $`X/\bar X=w/z`$ fixes $`X`$ up to ground-field scale. The sections by planes have equations
```math
 b z w+a w+\bar a z+\bar b=0 .
```
For $`a\bar a=b\bar b`$ they are unions of a row and a column. Every such union occurs by choosing $`a/b`$ and $`\bar a/b`$ to be the desired values, possible since $`b^{q-1}`$ runs over $`U`$. Otherwise they are the graphs of projectivities of the line. Indeed $`v\mapsto1/(1+v)`$ sends $`U`$ to infinity and the affine coset $`x^q=x+1`$, which becomes the usual projective line after a translation. In this chart each nonsingular equation gives a fractional linear map preserving the line, hence a ground-field projectivity by its action on three points. Distinct planes give distinct maps, since the coefficient matrices can be proportional only by a scalar fixed by conjugation. There are $`q^3+q^2+q+1-(q+1)^2=q^3-q`$ such planes, the full group size.

On $`K`$ the coordinates are $`(u^{r-1},u^{r+1})`$. Nonempty row and column sizes are the odd coprime integers $`g_-=\gcd(r-1,n)`$ and $`g_+=\gcd(r+1,n)`$. If either exceeds one, every occupied row and occupied column meet in a graph point, since otherwise their union has even size at least four on $`K`$. This gives a full rectangle. If one size is one the other is $`n`$, contradicting the plane bound. Otherwise there are empty rows and empty columns. Pairing each with an occupied line of the other kind forces both sizes to equal $`t+1`$, again impossible.

Consequently $`r,r-1,r+1`$ are all units modulo $`n`$, and the graph is the permutation
```math
 w=z^e,\qquad e=\frac{r+1}{r-1}=\frac{s-1}{s}\pmod n .
```
The target is equivalent to $`e\equiv\pm2^k\pmod n`$. Indeed $`s=1/(1-e)`$, and one can invert the power of two by replacing $`k`$ by $`2m-k`$ modulo $`2m`$. For $`g=\gcd(k,m)`$ both $`2^k\pm1`$ are units precisely when $`m/g`$ is even. If it is odd, $`2^g+1`$ is a common factor of $`n`$ and $`2^{2k}-1`$. If it is even, any such factor divides $`2^{2g}-1`$ and $`n`$, hence divides two.

## Projection and the maximal fourth value

Move any matched pair to infinity by choosing projective charts on the two lines. The remaining graph $`(x,F(x))`$ is a permutation of $`\mathbb F_q`$. A line of nonzero finite slope corresponds to a projectivity matching infinity, so has 0, 1 or $`t`$ finite matches. Horizontal and vertical lines meet once. Every secant therefore contains exactly $`t`$ points.

Suppose $`q=t^2`$, $`t\ge4`$. The secants give an affine plane of order $`t`$ on the graph. Through any point there are $`(q-1)/(t-1)=t+1`$ secants. For a point outside a given secant, exactly $`t`$ of these meet it on the graph, leaving a unique parallel. By [Rigby, *Affine subplanes of finite projective planes*, Theorem 6.2](https://doi.org/10.4153/CJM-1965-093-1), the affine plane extends inside the ambient Desarguesian plane to a projective subplane of order $`t`$. Write $`L`$ for its deleted line.

Each point outside the subplane lies on exactly one extended subplane line. Two are impossible by intersection, and counting gives equality since
```math
 (t^2+t+1)(t^2-t)=(q^2+q+1)-(t^2+t+1).
```
Neither coordinate direction is on a secant. If such a direction is in the subplane it belongs to $`L`$, and otherwise its unique subplane line must be $`L`$. So $`L`$ is the actual line at infinity. After translating a graph point to zero, the graph is an $`\mathbb F_t`$-linear space. To see this, take two independent graph points as coordinate vectors. Together with the origin and their two directions they identify the subplane with the standard subplane by the field coordinatization of a Desarguesian subplane. Equivalently, parallels give a grid with the same coordinate set on both axes by projection along the diagonal, and joins and parallels realize addition and multiplication on that set.

Choose the pair $`(0,0)`$ as the new infinity by inversion in both coordinates. Both $`F`$ and $`G(x)=1/F(1/x)`$ extended by $`G(0)=0`$ are now $`\mathbb F_t`$-linear. More generally, whenever this holds with $`q=t^h`$, write them as linearized polynomials
```math
 F(x)=\sum_{i=0}^{h-1} a_i x^{t^i},\qquad
 G(x)=\sum_{i=0}^{h-1} b_i x^{t^i}.
```
These polynomials give all linear maps by dimension and the root bound. In $`F(x)G(1/x)=1`$ the nonzero frequencies $`t^i-t^k`$ are distinct modulo $`q-1`$ for $`t>2`$. Their range has width less than $`q-1`$ and the exact power of $`t`$ dividing a positive difference recovers its smaller index. Thus each off-diagonal $`a_i b_k`$ vanishes and both maps use just one common exponent. In the square case that exponent must be $`t`$, as the graph is not a line.

Returning to $`U`$ gives $`z^e=M(z^t)`$ with $`M`$ fractional linear over $`E`$. A fractional linear map agreeing on $`U`$ with a power permutation $`v\mapsto v^c`$ is $`v`$ or $`1/v`$. Indeed, choose $`1\le c\le q`$ and compare the four terms of $`(\gamma v+\delta)v^c=\alpha v+\beta`$ modulo $`v^n-1`$. Unless $`c=1`$ or $`q`$ the four frequencies are distinct. Hence $`e\equiv\pm t`$, giving $`r\equiv\mp t`$ by $`t^2\equiv-1\pmod n`$. For $`t=2`$ and $`q=4`$ the direct check above gives the same conclusion.

## Rational exponents

The [height restriction](HEIGHT.md) converts equality of correlations into a point-count problem for a surface. For $`t\ge4`$ each counterexample must satisfy $`q(t-3)\le9[3(a+b-3)]^{13/3}`$ whenever one of $`\pm e,\pm e^{-1}`$ is $`b/a`$ modulo $`n`$ with $`1\le a\lt b`$ coprime and both units. In particular the conjecture holds for every fixed rational parameter over sufficiently large fields.

## A criterion for the remaining case

For any $`t\ge4`$, a counterexample must determine at least $`(q+3)/2`$ directions in **every** projection. Otherwise, by [Ball, Theorem 1.1](https://web.mat.upc.edu/simeon.michael.ball/direction.pdf), the graph after translation is $`\mathbb F_t`$-linear. Indeed the largest common power of two dividing all intersections in secant directions is either one (a tangent in one such direction) or $`t`$ (no such tangent). The former gives the large direction bound. Multiplication by $`u\in U`$ and by $`u^e`$ on the two lines acts transitively on the matched pairs, so linearity holds up to translation for the second projection as well. The same inversion argument proves the classification.

The [secant product identity and the exclusion for $`r`$ a signed power of two](PRODUCT.md) and the [parity test and bounded computation](SIEVE.md) apply even without the direction bound. What remains in this approach is the case $`m>24`$, $`1\lt j\lt m/2`$, neither $`r`$ nor $`e`$ a signed power of two. The [source and overlap record](AUDIT.md) states the checks and their limits.
