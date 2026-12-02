# Integral lattice minima and expansive polynomials along a Salem axis

Let $`\lambda`$ be a Salem number of degree $`n=2d`$, let $`S`$ be its minimal polynomial, and write $`h=\log\lambda`$. There are absolute $`c,h_0>0`$ such that, whenever $`0<h<h_0`$, the following bounds hold.

* In an integral Lorentz realization of $`S`$ with no auxiliary factors, the squared length of every nonzero lattice vector in the positive definite metric along the entire axis is at least $`\exp(c h^{-1/3}\log(1/h))`$. If the characteristic polynomial is $`S(X)(X+1)`$, the same bound with a different absolute $`c`$ holds for all vectors outside the extra line. In particular the distance to every integral hyperplane of bounded normal norm with active Salem component is $`\gg h^{-1/3}\log(1/h)`$.
* In a Lorentz model with a bounded first cusp pairing and arbitrary finite-order complement, every period $`N`$ of its active finite-order part for the cusp difference satisfies $`N\gg n h^{-4/3}\log(1/h)`$. The constants here may depend on the cusp-pairing bound.
* For every Salem number there is a monic expansive integral polynomial $`B`$ of degree $`n`$ with $`B(0)>0`$ satisfying $`(X-1)S=XB-B^*`$. Every such polynomial has $`B(0)-1\ge \tfrac12\exp(c h^{-1/3}\log(1/h))`$. A short positive certificate of this kind would be enough even if its constant coefficient grew as any fixed power of $`1/h`$. Existence with the size bound required for a gap remains open.

The discriminant theorem used here is Matveev's. The deductions below identify the geometric and expansive-polynomial quantities it controls. [Matveev, *A relationship between the Mahler measure and the discriminant of algebraic numbers*](https://www.mathnet.ru/eng/mzm1729). [Guichard and Verger-Gaugry, existence and expansivity, Theorems 1.1 and 2.5](https://arxiv.org/pdf/1402.6681).

## The discriminant bound in the geometric inequality

Put $`\Delta=|\mathop{\mathrm{Disc}}S|`$ and $`D=n/\Delta^{1/n}`$. Along a sequence with $`h\to0`$, one has $`D\to\infty`$: the two-block Vandermonde estimate gives $`D\ge(p/2)\exp(-(2-1/n)(p+1)h)`$ for every prime $`p`$. First take the sequence limit for fixed $`p`$, then let $`p`$ grow. The Salem field satisfies $`\mathbb Q(\lambda^j)=\mathbb Q(\lambda)`$ for every positive $`j`$: the expanding conjugate has strictly greater modulus than all the others, so its $`j`$th power has only one preimage among the conjugates. Matveev's discriminant estimate gives $`h\ge c_0(\log\log D/\log D)^3`$ at sufficiently large $`D`$ in this case. With $`u=\log D`$ and $`v=(c_0/h)^{1/3}`$, this gives $`u\ge v\log u`$. For large $`u,v`$ we first get $`u\ge v`$, then $`u\ge v\log v`$. Thus
```math
\log D\ \ge\ c\, h^{-1/3}\log(1/h).
\tag{10}
```
Here $`\Delta`$ is the polynomial discriminant, including the square of the index of the power order in the maximal order. [Matveev's theorem](https://www.mathnet.ru/eng/mzm1729). [Elementary two-block determinant](bounded-compatible-mark-gap.md#the-determinant-estimate-when-powers-do-not-collide).

Use an integral Lorentz isometry $`C`$ with Salem primary summand $`V_S`$, an integral vector $`a`$ of nonzero projection $`a_S`$ on that summand, and let $`g_a`$ be the order of $`(\mathbb Z[C]a_S+(L\cap V_S))/(L\cap V_S)`$. The covolume and arithmetic-geometric mean calculation on the power order, applied to the absolute spectral weights of $`J(a,C^j a)`$, gives
```math
D \ \le\ g_a^{1/n}\min_{y\ {\rm on\ the\ axis}} K_y(a,a),
\qquad K_y(a,a)=J(a,a)+2J(a,y)^2 .
\tag{11}
```
The same bound holds with the smaller index of the trace denominator ideal. For pure $`S`$ the factor $`g_a`$ is one. For characteristic polynomial $`S(X)(X+1)`$, $`g_a^{1/n}\le |S(-1)|^{1/n}\le 2e^{h/n}`$. Equations (10) and (11) give the asserted estimates, using $`\min K_y(a,a)=q\cosh(2\,\mathop{\mathrm{dist}}(a^\perp,\mathrm{axis}))`$ when $`q=J(a,a)>0`$. This allows the hyperbolic dimension to grow with $`n`$. [Denominator ideal and geodesic minimum](integral-cusp-gluing-and-toral-periods.md#a-positive-definite-lattice-along-the-geodesic).

For a null $`b`$ with $`m=-J(b,Cb)>0`$, take $`a=(C-I)b`$. Its absolute spectral mass is $`2m`$. If the active cyclotomic part has period $`N`$, then $`g_a`$ divides $`|\mathop{\mathrm{Res}}(S,X^N-1)|\le2^n e^{Nh}`$. Consequently
```math
\frac{Nh}{n}+\log(4m)\ \ge\ \log D .
\tag{12}
```
In particular a bounded $`m`$ and $`N=O(n h^{-4/3})`$ already exclude $`h\to0`$. For a cover by $`k`$ periods one may replace $`Nh/n+\log 2`$ by $`(h/n)\sum_j N_j+k\log 2`$ in the same argument. [Active cyclotomic factors and quotient of the fixed-point module](integral-cusp-gluing-and-toral-periods.md#the-determinant-and-the-period).

## Exact value of the first cusp pairing from an expansive polynomial

Write $`S(X)=X^d p(X+X^{-1})`$, set $`t=\lambda+\lambda^{-1}`$, let $`F=\mathbb Q(t)`$ and put $`R=\mathbb Z[t]`$. List the roots of $`p`$ as $`t_1<\cdots<t_{d-1}<2<t_d`$, with all $`t_i>-2`$. Then
```math
\min_B \big(B(0)-1\big)=\min_{(L,C,b)}\big(-J(b,Cb)\big).
\tag{13}
```
On the left $`B`$ ranges over monic expansive integral polynomials of degree $`2d`$, with positive constant term and $`(X-1)S=XB-B^*`$. On the right $`L`$ has signature $`(n,1)`$, $`C`$ is an integral isometry with $`\chi_C=S(X)(X-1)`$, $`b`$ is integral and null, and its projection onto the fixed positive line has squared norm strictly greater than one. In fact the two sets of values coincide. The constructed lattice is even and generated by the orbit of a primitive $`b`$. The hyperbolic space has dimension $`n`$.

Write
```math
B(X)=S(X)+(X+1)X^{d-1}A(X+X^{-1}),\qquad A\in\mathbb Z[Y],\quad \deg A\le d-1 .
```
Indeed $`B-S`$ is reciprocal with respect to formal degree $`2d-1`$ by the association equation, so it is divisible by $`X+1`$ and its quotient has the displayed trace form. Conversely this formula satisfies the equation. The expansivity criterion requires $`B(1)S(1)<0`$ and $`(z-1)z^{1-2d}B(z)S'(z)<0`$ at each unit-circle root $`z`$ of $`S`$. The latter quantity equals $`(z-z^{-1})^2 A(t_i)p'(t_i)`$. Write $`v=A(t)/p'(t)`$ and $`v_i=A(t_i)/p'(t_i)`$. Since $`p(2)<0`$, the two tests become
```math
 v_i>0\quad(i\lt d),\qquad
 \sum_i\frac{v_i}{2-t_i}=\frac{A(2)}{p(2)}<-\frac12 .
\tag{14}
```
The second inequality gives $`v_d>0`$. The coefficient of $`1/Y`$ in $`A(Y)/p(Y)`$ gives $`\sum_i v_i=B(0)-1`$. The monogenic codifferent is $`R^\vee=p'(t)^{-1}R`$, so (14) is an exact test on $`v\in R^\vee`$. [Expansivity criterion, Theorem 2.5](https://arxiv.org/pdf/1402.6681#page=14).

Put $`u=v/(2-t)`$ and $`c_*=-2\mathop{\mathrm{Tr}}_{F/\mathbb Q}u>1`$. On $`E\oplus\mathbb Q`$, where $`E=\mathbb Q(\lambda)`$, set
```math
J((f,s),(g,r))=\mathop{\mathrm{Tr}}_{E/\mathbb Q}(u f\bar g)+c_*sr,\quad
C(f,s)=(\lambda f,s),\quad b=(1,1).
```
The involution takes $`\lambda`$ to $`\lambda^{-1}`$. Compact embeddings of $`u`$ are positive, the two real embeddings form a boost plane, and $`c_*>0`$. This gives the Lorentz signature and a cone-preserving isometry. The mark is null. Let $`T_j(t)=\lambda^j+\lambda^{-j}`$ and take the orbit lattice $`L=\mathbb Z[C]b`$. For $`j\ge1`$ the moments are
```math
J(b,C^j b)=\mathop{\mathrm{Tr}}_F\big(u(T_j(t)-2)\big)
 =-\mathop{\mathrm{Tr}}_F\left(v\frac{T_j(t)-2}{t-2}\right)\in\mathbb Z .
```
The quotient is a monic integer polynomial of degree $`j-1`$ by the Chebyshev recurrence. The first $`n+1`$ orbit vectors form a rational basis and generate an invariant integral lattice by the monic unit recurrence. All basis vectors are null, giving evenness and primitivity of the first. At $`j=1`$ the quotient is one, hence $`-J(b,Cb)=\mathop{\mathrm{Tr}}_F v=B(0)-1`$.

Conversely decompose the orbit correlations of a cusp on the right of (13) over $`E`$ and the fixed line. Symmetry under inversion gives $`J(b,C^j b)=\mathop{\mathrm{Tr}}_F(uT_j(t))+c_*`$ for some $`u\in F`$, by the nondegenerate trace pairing on $`E`$ and invariance of the functional under the field involution. The compact conjugates of $`u`$ are positive since a nonzero rational projection onto the irreducible Salem summand is cyclic and all its compact eigenspaces are positive definite. The projection is nonzero by nullity and $`c_*>1`$. Put $`v=(2-t)u`$. The monic polynomials $`(T_j-2)/(t-2)`$ for $`1\le j\le d`$ are an integral basis of $`R`$. The integral correlations show that $`v\in R^\vee`$. It obeys (14) since $`\mathop{\mathrm{Tr}}_F u=-c_*/2`$. Substituting its integral numerator $`A`$ produces an expansive $`B`$ and proves (13).

Here $`a=(C-I)b`$ has zero fixed component and lies integrally in the Salem summand. Its spectral weights are positive with sum $`2(B(0)-1)`$. Therefore $`D\le2(B(0)-1)`$ by (11), proving the lower bound for every unpadded positive expansive association. Padding the association changes the projection index and is outside (13).

## Optimizing over all irreducible Lorentz models

Let $`H(S)`$ be the infimum of $`\min_y K_y(a,a)`$ over integral Lorentz realizations with characteristic polynomial $`S`$ and nonzero integral marks $`a`$, where $`y`$ ranges over the axis. Let $`I(p)`$ be the smallest positive leading coefficient of an integer polynomial of degree $`d-1`$ strictly interlacing $`p`$. For $`1<\lambda\le2`$,
```math
D\le H(S),\qquad \frac12 I(p)\le H(S)\le 2 I(p).
\tag{15}
```
Both minima are attained. In particular finding an integral vector short in some irreducible realization is equivalent, up to an absolute factor, to finding a low-leading-coefficient interlacer. The endpoint inequality in (14) is the extra condition imposed by expansivity.

Set $`O=\mathbb Z[\lambda]=R+R\lambda`$. This is a direct sum of free $`R`$-modules since $`\lambda^2=t\lambda-1`$ and $`\lambda\notin F`$. For any irreducible realization and mark, the moment functional on $`O`$ has the form $`f\mapsto\mathop{\mathrm{Tr}}_E(vf)`$ for $`v\in F`$, by inversion symmetry. Since $`\mathop{\mathrm{Tr}}_{E/F}O=2R+tR`$, integrality is equivalent to $`2v,tv\in R^\vee`$. Every compact trace embedding of $`v`$ is positive, while the sign at $`t_d`$ can be either. Conversely every nonzero $`v`$ with these properties gives an integral Lorentz realization on $`O`$, via $`J(f,g)=\mathop{\mathrm{Tr}}_E(v f\bar g)`$, multiplication by $`\lambda`$ and mark one. The minimum along its axis is exactly $`2\sum_i |v_i|`$ by the boost-plane calculation in (11). This proves the exact formula
```math
 H(S)=2\min\left\{\sum_i |v_i|:\ v\in F,\quad
 2v,tv\in R^\vee,\quad v_i>0\ \ (i\lt d)\right\}.
\tag{16}
```
The set contains one and lies in the lattice $`\tfrac12 R^\vee`$, so bounded sublevels are finite. For $`\eta\in R^\vee`$ write $`\eta=A(t)/p'(t)`$ with integral $`A`$ of degree less than $`d`$. Positivity at all embeddings is equivalent to strict interlacing with positive leading coefficient, by signs at the ordered roots. The leading coefficient is then $`\mathop{\mathrm{Tr}}_F\eta`$. Thus $`I(p)`$ is exactly the least trace of a totally positive element of $`R^\vee`$. This standard interlacer description also follows directly by partial fractions. An admissible element exists, for example $`\eta=1`$ with numerator $`p'`$.

Taking $`v=\eta`$ gives the upper bound in (15). For its other direction, if $`v_d>0`$ use $`\eta=2v`$. If $`v_d<0`$ use $`\eta=(2-t)v`$. In the latter case $`2v,tv\in R^\vee`$ and the factor changes sign exactly at the exterior trace root. Moreover $`|2-t_i|\le4`$ for $`\lambda\le2`$, so $`\mathop{\mathrm{Tr}}_F\eta\le4\sum_i |v_i|`$. These two constructions give $`I(p)\le2H(S)`$. The remaining inequality $`D\le H(S)`$ is (11).

For an explicit distinction between interlacing and expansivity, take $`p(Y)=Y^2-4Y+1`$. Its roots are $`2\pm\sqrt3`$, and $`S=X^4-4X^3+3X^2-4X+1`$ is Salem: the quadratic $`X^2-tX+1`$ is irreducible over $`F`$ by its negative discriminant at the compact trace place. The monic $`A=Y-1`$ interlaces, so $`I(p)=1`$. Any candidate at $`B(0)=2`$ has $`A=Y+\ell`$. Compact positivity forces $`\ell\le-1`$, while the endpoint test requires $`A(2)>3/2`$. No such integer exists. At $`B(0)=3`$ the numerator $`A=2Y-1`$ passes both tests and yields $`B=X^4-2X^3+4X^2-3X+3`$. Here the fixed component in (13) has squared norm $`-2A(2)/p(2)=2`$ and the first cusp pairing is $`-2`$.

An independent reader checked the discriminant theorem's field condition, both directions of (13), the two signs in the expansivity test, and the optimization in (15)–(16). In the quartic example exact field arithmetic gives $`\mathop{\mathrm{Tr}}_F v=2`$, $`\mathop{\mathrm{Tr}}_F u=-1`$ and $`XB-B^*=(X-1)S`$.
