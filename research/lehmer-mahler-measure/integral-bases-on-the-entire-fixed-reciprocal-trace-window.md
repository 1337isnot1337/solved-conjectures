# Integral bases on the entire reciprocal trace window

Let $`\alpha`$ be a power-reduced reciprocal algebraic unit of degree $`d=2n`$ and let $`H=\log M(\alpha)`$. Thus distinct conjugates of $`\alpha`$ have nontorsion quotient. Put $`E=\mathbb Q(\alpha)`$, $`t=\alpha+\alpha^{-1}`$ and $`F=\mathbb Q(t)`$. Use $`g(z)=\log\max_{y+y^{-1}=z}|y|`$ and $`G(u)=\sum_{\sigma:F\hookrightarrow\mathbb C}g(\sigma u)`$ for the unshifted trace $`u`$.

Fix $`B,V>0`$, take $`H\le B`$, and let $`n`$ be sufficiently large in terms of $`B,V`$. There are two arithmetic restrictions on the whole window $`0<G(u)\le V`$.

* The traces from every positive level generate independent primitive summands of $`\mathcal O_F`$. All integral moment prescriptions on these summands extend to a single trace-dual element. For a primitive Salem number, one choice from each signed pair of traces extends to an integral basis of the maximal real order.
* Form the product of the discriminant factors $`4-u^2`$ at every integral point in the window and the differences and sums of **every** pair at different levels. Even after allowing this whole product as a denominator to depth $`n^{1/2-\epsilon}`$ for fixed $`\epsilon>0`$, the window has exactly the same points. This includes the denominators for simultaneous Lagrange interpolation on any choice of one trace per level. The number of positive levels can still grow as the primitive measure tends to one.

A signed midpoint from two levels gives an explicit independent trace with small total excursion. Its denominator ideal has log norm at least $`n\log 2-o(n)`$. A separate volume estimate guarantees an independent trace on any prescribed denominator ideal of sufficiently large norm and keeps the compact real embeddings inside the segment.

## Saturated progressions and a finite height bound

Let $`E=K(\theta)`$ be an extension of number fields, where $`\theta`$ is integral. Write $`q=[K:\mathbb Q]`$, $`D=[E:K]`$, $`d=qD`$ and $`H_\theta=d h(\theta)`$ for the total logarithmic height over $`E`$. At a prime ideal $`\mathfrak p`$ of $`\mathcal O_K`$ and depth $`a\ge1`$, let $`k_{\mathfrak p,a}`$ be the least degree of a monic polynomial over $`\mathcal O_{K,\mathfrak p}`$ taking $`\theta`$ into $`\mathfrak p^a\mathcal O_{E,\mathfrak p}`$. Here the last ring denotes localization at the multiplicative set of the **base** prime. We have $`1\le k_{\mathfrak p,a}\le D`$. For arbitrary positive depths $`a_{\mathfrak p}`$ put $`k_{\mathfrak p}=k_{\mathfrak p,a_{\mathfrak p}}`$. Then
```math
 \sum_{\mathfrak p} a_{\mathfrak p}(D/k_{\mathfrak p}-1)\log N\mathfrak p
 \le q\log D+2(1-1/D)H_\theta-\frac{\log N\mathfrak d_{E/K}}{D}.
 \tag{1}
```
To prove it, take a monic witness $`f`$ of degree $`k=k_{\mathfrak p}`$ and a uniformizer $`\pi`$ of the base discrete valuation ring. The local integers contain the $`D`$ triangular basis elements
```math
 \theta^r\big(f(\theta)/\pi^{a_{\mathfrak p}}\big)^v,
 \qquad 0\le vk+r\lt D,\qquad 0\le r\lt k.
```
Their determinant relative to the powers of $`\theta`$ has valuation $`-a_{\mathfrak p}\sum_{i=0}^{D-1}\lfloor i/k\rfloor`$. Thus the valuation of the index ideal of $`\mathcal O_K[\theta]`$ in $`\mathcal O_E`$ is at least the negative of this number. Twice the floor sum is at least $`D^2/k-D`$, as follows by writing $`D=vk+r`$ with $`0\le r<k`$. This uses only the leading terms, including at ramified primes. Triangular local integral bases and degree-wise maximal monic polynomials are treated in the integral-basis literature. [Poteaux and Weimann, Section 3](https://weimann.users.lmno.cnrs.fr/integral_bases.pdf).

The power-order discriminant equals the relative field discriminant times the square of the index ideal. For each complex embedding of $`K`$, its absolute value is a squared Vandermonde on $`D`$ conjugates. The row at $`z`$ has Euclidean norm at most $`\sqrt D\max(1,|z|)^{D-1}`$. Multiplying Hadamard's bounds over all embeddings gives an absolute discriminant norm at most $`D^d\exp(2(D-1)H_\theta)`$. This proves (1). In the absolute case the same inequality at depth one follows by Cauchy–Schwarz on the Jordan columns of the reduction. [The full integral centralizer identity](all-prime-centralizer-counts-of-the-integral-power-operator.md).

A power progression with first exponent $`a_0`$ and nonzero spacing $`\ell`$ on a power-reduced unit $`\alpha`$ has the following consequence. If its $`m+1`$ terms are linearly dependent over $`\mathbb F_p`$ in $`\mathcal O_E/p\mathcal O_E`$, then
```math
 2(1-1/d)m|\ell|H\ \ge
 \ d\log p-m\log\big(dp/\lvert\mathop{\mathrm{disc}}E\rvert^{1/d}\big).
 \tag{2}
```
Indeed multiply by the unit $`\alpha^{-a_0}`$ and use (1) for $`\theta=\alpha^\ell`$, $`K=\mathbb Q`$. This element still generates $`E`$ and has total height $`|\ell|H`$. The nonzero reduced relation can be made monic, so $`k_{p,1}\le m`$. In particular, if $`m|\ell|\le Cd`$ and $`m\log(dp)\le(1-\delta)d\log p`$, a relation forces $`H\ge\delta\log p/(2C)`$. All primes and all coefficients are allowed. For an arbitrary integral generator of degree $`d`$, its powers starting at exponent zero form a primitive integral lattice through every degree strictly below $`d\log2/(\log(2d)+2H_\theta)`$, by applying (1) at every prime. This uses dense supports of growing length. [Complementary saturation for a fixed number of arbitrarily spaced powers](every-fixed-number-of-short-powers-extends-to-an-integral-basis.md).

There is also an exact fractional interpolation conclusion. If $`R\in\mathbb Q[T]`$ has degree at most $`m`$ and $`(4-t^2)R(t)\in\mathcal O_F`$, then
```math
  m+2<\frac{n\log2}{\log(4n)+2H}\qquad\Longrightarrow\qquad R\in\mathbb Z[T].
 \tag{3}
```
Otherwise clearing the rational coefficients with their least positive denominator and reducing at a prime dividing it gives a nonzero $`\bar f\in\mathbb F_p[T]`$ and a relation $`(4-t^2)\bar f(t)=0`$ in $`\mathcal O_E/p\mathcal O_E`$. Substitution $`T=X+X^{-1}`$ is injective over $`\mathbb F_p`$. Clearing negative powers gives a nonzero relation of degree at most $`2(m+2)`$ on $`\alpha`$, against (1). Thus the full lattice index in the [rational interpolation bound](rational-interpolation-of-reciprocal-traces-in-a-fixed-window.md#simultaneous-denominator-bound-for-polynomial-interpolation) equals one in (3). This includes its whole degree range at bounded measure in sufficiently large degree, since Dobrowolski gives $`H^{-1}=O(\log^3(2d))`$. [Dobrowolski, Theorem 1](https://doi.org/10.4064/aa-34-4-391-401).

## A primitive summand for every level and every torsion twist

In the relative norm-one torus write $`\alpha=\xi\eta^b`$ with $`\eta`$ the primitive generator on its multiplicative line, $`b\ge1`$ and $`\xi`$ in its relative torsion group $`\mu`$. Put $`h_0=d h(\eta)=H/b`$, $`K=\mathbb Q(\mu)`$, $`q=[K:\mathbb Q]`$ and $`J=\lfloor V/h_0\rfloor`$. The integral points of positive excursion at most $`V`$ are exactly
```math
 u_{j,\zeta}=\zeta\eta^j+\zeta^{-1}\eta^{-j},
 \qquad 1\le j\le J,\quad \zeta\in\mu .
```
The relative involution over $`F`$ restricts on $`K`$ to complex conjugation. Normality of $`K/\mathbb Q`$ and the two-height bound give $`q\ll h_0^2\log^{26}(12n^2)`$. In particular $`q\ll_B\log^{26}(2d)`$ and $`(J+b)\ll_{B,V}\log^{13}(2d)`$. [Classification of the window](integral-splittings-of-a-salem-trace-and-the-number-of-relative-traces.md#counting-distinct-levels-for-the-full-lehmer-problem). [Bound for normal subfields](rational-interpolation-of-reciprocal-traces-in-a-fixed-window.md#a-bound-for-galois-subfields).

Apply (1) with $`\theta=\eta`$ over $`K`$. It gives uniformly
```math
 k_{\mathfrak p,1}\ge
 \frac{D\log2}{q\log D+2h_0+\log2}
 \gg_B\frac{d}{\log^{53}(2d)}.
 \tag{4}
```
Whenever $`2L<\min_{\mathfrak p}k_{\mathfrak p,1}`$ the Laurent powers $`\eta^{-L},\ldots,\eta^L`$ span over $`\mathcal O_K`$ precisely the intersection of their $`K`$-span with $`\mathcal O_E`$. Indeed any nonintegral coefficient has negative valuation at some base prime. Multiplying by a suitable power of its uniformizer and by $`\eta^L`$ would give a nonzero polynomial relation modulo that prime of degree at most $`2L`$. The same bound ensures independence over $`K`$.

Let $`S_J=\sum_{|j|\le J}K\eta^j`$ and $`K^+=K\cap\mathbb R`$. Taking fixed elements of the relative involution gives
```math
 \mathcal O_F\cap S_J
  =\mathcal O_{K^+}\ \oplus
  \ \bigoplus_{j=1}^J
  \{c\eta^j+\bar c\,\eta^{-j}:c\in\mathcal O_K\}.
 \tag{5}
```
Each summand on the right indexed by $`j\ge1`$ is exactly the additive group generated by the traces on level $`j`$, since $`\mathcal O_K=\mathbb Z[\mu]`$. The intersection on the left is primitive as an abelian subgroup. Thus the sum of the positive-level groups is itself primitive. A choice of integral bases for them extends to an integral basis of $`\mathcal O_F`$.

The identity (5) persists with $`\mathcal O_F`$ on the left replaced by $`(4-t^2)^{-1}\mathcal O_F`$. In Laurent coordinates over $`K`$, $`4-t^2=2-\xi^2Z^{2b}-\xi^{-2}Z^{-2b}`$ has unit extreme coefficients. Use (4) at $`L=J+2b`$ on its product with any Laurent polynomial of radius $`J`$. Integrality of all product coefficients then implies integrality of the original coefficients by descending from the extreme term. Consequently arbitrary integer-valued additive prescriptions on the groups in (5) are realized by $`u\mapsto\mathop{\mathrm{Tr}}_{F/\mathbb Q}(wu)`$ for one $`w\in(4-t^2)\mathcal O_F^\vee`$, where $`\mathcal O_F^\vee`$ is the codifferent. For Salem inputs the two signs on each level give one basis direction. The dual construction supplies signed weights; it gives no positivity bound for those weights.

## Allowing the grid denominators to growing depth

Form a nonzero $`\Delta\in\mathcal O_F`$ as the product of all $`4-u_{j,\zeta}^2`$ and all $`u_{j,\zeta}\pm u_{k,\zeta'}`$ for $`j<k`$, taking both signs and all twists. An empty product is one. For fixed $`B,V`$ we have
```math
 \log|N_{F/\mathbb Q}\Delta|\ll_{B,V}\sqrt d\,\log^{131}(2d).
 \tag{6}
```
Indeed $`w=|\mu|`$ satisfies $`\varphi(w)=q`$ and $`w\le2q^2`$ by the prime-power product for Euler's function. Thus there are $`wJ\ll_{B,V}\log^{65}(2d)`$ traces. For $`a=\zeta\eta^j`$ and $`b'=\zeta'\eta^k`$ with $`j<k`$, the identity
```math
 (a+a^{-1})-(b'+b'^{-1})=(a-b')(1-(ab')^{-1})
```
reduces the norm to those of two factors of the form $`1-\omega\eta^l`$ with $`\omega\in\mu`$ and $`0<|l|\le2J`$. Replacing $`b'`$ by $`-b'`$ treats the sum. Likewise $`4-(a+a^{-1})^2=-(a-a^{-1})^2`$. All the units $`\omega\eta^l`$ generate $`E`$ by power reduction, and their total heights are at most $`2V`$. Uniformly for each one, its endpoint norm has logarithm $`O_V(\sqrt d\log(2d))`$ by the confluent Vandermonde estimate. Taking norms of elements of $`F`$ via $`E`$ and summing over the factors proves (6). Pairs at the same level can contribute a purely cyclotomic difference, for example the rational factor two for opposite Salem signs. [Endpoint norm estimate](how-short-a-cycle-must-be-to-exceed-the-mahler-rate.md#the-value-at-one-of-a-powered-polynomial).

For every fixed $`\epsilon>0`$ and every nonnegative integer $`a\le d^{1/2-\epsilon}`$,
```math
 \{u\in\Delta^{-a}\mathcal O_F:0\lt G(u)\le V\}
 =
 \{u_{j,\zeta}:1\le j\le J,\ \zeta\in\mu\}
 \tag{7}
```
for sufficiently large degree. To see the denominator cost directly, write $`\mathfrak d(u)`$ for the denominator ideal of $`u\in F`$ and choose $`\beta+\beta^{-1}=u`$. At a finite place the product of the larger root moduli contributes exactly $`\log^+|u|_v`$ in the local quadratic Mahler measure. At an infinite place it contributes $`g(\sigma u)`$. Counting the two roots gives the exact identity $`2n h(\beta)=\log N\mathfrak d(u)+G(u)`$, also when the quadratic splits. If $`\beta,\eta`$ are independent, their joint degree is at most $`4n`$ and Pontreau's bound gives
```math
 h_0\big(\log N\mathfrak d(u)+G(u)\big)
 \ge \frac{4\cdot10^{-42}n}{\log^{26}(12n)} .
```
For $`u\in\Delta^{-a}\mathcal O_F`$ and $`G(u)\le V`$, (6) contradicts this inequality. A dependent $`\beta`$ with positive excursion is already a unit on the relative line, proving (7). This argument also applies to any denominator ideal of log norm below the displayed two-height threshold minus $`V`$.

Finally, take any one of the traces on each level. The determinant of the evaluation map sending a polynomial of degree below $`J`$ with coefficients in $`\mathcal O_F`$ to its values on those $`J`$ points is their Vandermonde product. Its absolute norm is the order of the additive cokernel and divides $`|N_{F/\mathbb Q}\Delta|`$. Thus (6) bounds the entire interpolation cokernel.

The powers do give explicit independent short traces when dyadic denominators are allowed. Take any two distinct levels and any representatives $`u,v`$. Both $`(u+v)/2`$ and $`(u-v)/2`$ have excursion at most $`V`$. At each embedding the sublevel sets of $`g`$ are closed confocal ellipses, with the segment at level zero. The larger power's ellipse contains $`\pm u,\pm v`$ there, since a torsion twist has no effect on the larger inverse-pair modulus. Convexity gives the assertion. One sign has positive excursion. If either trace has a nonreal image somewhere, one signed midpoint is nonreal there. Otherwise, at an expanding embedding of $`\eta`$, both traces are real with absolute value greater than two, and their signs can be aligned.

All these midpoints incur almost the full dyadic denominator, even after allowing the choice of pair or sign at each prime. Write $`\mathfrak b`$ for the greatest common divisor of their denominator ideals, with the minimum valuation at every prime; assume at least two levels occur. The denominator of $`c/2`$ for integral $`c`$ is $`(2)/(2,c)`$. Every numerator $`u\pm v`$ divides $`\Delta`$, so the least common multiple of the ideals $`(2,u\pm v)`$ divides $`(\Delta)`$. Hence
```math
 n\log2-\log|N\Delta|\le\log N\mathfrak b\le n\log2 .
 \tag{8}
```
In particular every midpoint is nonintegral in sufficiently large degree, and its inverse-pair roots are multiplicatively independent of the unit $`\eta`$. For Salem inputs the positive untwisted midpoint stays strictly inside the compact interval at every compact site, has native value greater than two, and generates $`F`$ by its unique expanding trace place. Its reciprocal lift has full degree $`2n`$. The finite part of its height is essential.

This dyadic cost is optimal among field-valued convex weights. More generally choose $`r\ge2`$ representatives $`u_i`$ from distinct levels, and nonzero weights $`c_i\in F`$ that are positive real at every embedding and sum to one. Put $`C_0=1`$ and $`C_k(x+x^{-1})=x^k+x^{-k}`$ for $`k>0`$. Form the moments
```math
 z_k=\sum_i c_i C_k(u_i),\qquad 0\le k\lt r .
```
Let $`\mathfrak b_z`$ be the least common multiple of their denominator ideals. Then
```math
 \log N\mathfrak b_z\ge n\log r-\log|N\Delta|.
```
Indeed the common denominator $`\mathfrak q`$ of the weights satisfies $`(N\mathfrak q)^r\prod_i|N c_i|\ge1`$. At every embedding AM–GM gives $`\prod_i\sigma(c_i)\le r^{-r}`$, hence $`N\mathfrak q\ge r^n`$. The monic Chebyshev evaluation determinant at the $`u_i`$ is the Vandermonde product. By Cramer's rule $`\mathfrak q`$ divides the product of its determinant ideal and $`\mathfrak b_z`$. This proves the bound, and equal weights give $`N\mathfrak b_z\le r^n`$. With two levels it applies to the single weighted average since $`z_0=1`$. With the first $`r`$ levels and $`r(r-1)h_0\le V`$, all the moments have excursion at most $`V`$ by the same convex-ellipse argument. Thus the estimate tests the full sequence of moments on a growing number of levels of every hypothetical near-one family.

There is a stronger additive conclusion at greater depth. Every factor defining $`\Delta`$ has a unit extreme Laurent coefficient in $`\mathcal O_K`$; in the sums and differences this uses $`j<k`$. Its Laurent radius is $`O_{B,V}(\log^{143}(2d))`$ by the preceding count. Thus for $`0\le a\le d^{1-\epsilon}`$ one may apply (4) at radius $`J+a\deg_{\mathrm{rad}}\Delta`$, where $`\deg_{\mathrm{rad}}`$ is the largest absolute Laurent exponent. The coefficient argument for (5) gives
```math
 (\Delta^{-a}\mathcal O_F)\cap S_J=\mathcal O_F\cap S_J .
```
In particular all compatible integer moment prescriptions on the window still have simultaneous witnesses in $`\Delta^a\mathcal O_F^\vee`$ at this depth.

## When a transverse short point really does appear

For every integral ideal $`\mathfrak a\ne0`$ of $`F`$ and $`0<V<2n`$, the following bound guarantees a point $`z\in\mathfrak a^{-1}`$ with $`0<G(z)\le V`$ whose inverse-pair roots are multiplicatively independent of the original unit:
```math
 \log N\mathfrak a>\tfrac12\log|\mathop{\mathrm{disc}}F|+2n\log(2n/V).
 \tag{9}
```
Indeed put $`r=(V/(2n))^2<1`$. In signature $`(r_1,r_2)`$ the product of real intervals of radius $`r`$ and complex disks of radius $`r`$ has volume $`2^{r_1}\pi^{r_2}r^n`$. The Minkowski covolume of $`\mathfrak a^{-1}`$ is $`2^{-r_2}\sqrt{|\mathop{\mathrm{disc}}F|}/N\mathfrak a`$. Under (9), Minkowski's theorem supplies nonzero $`x\in\mathfrak a^{-1}`$ with $`|\sigma x|\le r`$ everywhere. Its absolute norm is less than one, so it is nonintegral. At least one of $`2+x,2-x`$ has positive excursion, since both could lie on the segment at every embedding only for $`x=0`$. Both have excursion at most $`n\sqrt r`$. Indeed
```math
 \cosh g(z)=(|z-2|+|z+2|)/4,\qquad |g(z)-g(w)|\le\sqrt{|z-w|}.
```
The second inequality follows from the first since $`\mathop{\mathrm{arcosh}}(1+y)\le\sqrt{2y}`$ and the derivative of $`\mathop{\mathrm{arcosh}}`$ decreases. Nonintegrality of $`2\pm x`$ makes a multiplicative dependence on a unit impossible.

An existing level gives a sharper bound that preserves every compact real trace place. Suppose $`h_0\le V/8`$ and choose a positive integral trace $`w`$ with $`V/8\le G(w)\le V/4`$. Then for a constant $`C_V`$ the bound
```math
 \log N\mathfrak a>\tfrac12\log|\mathop{\mathrm{disc}}F|
       +r_2\log(2+r_2)+C_V n
 \tag{10}
```
suffices. At each embedding write $`z=\sigma w=2\cosh(\rho+i\theta)`$ with $`\rho=g(z)\ge0`$. Set $`b=2\rho`$ at real places and $`b=2\rho+V/(8r_2)`$ at complex places. Then $`\sum_{\sigma} b\le3V/4`$, counting complex places twice.

For $`b>0`$ the boundary ellipse has semiaxes $`2\cosh b,2\sinh b`$. After scaling to the unit disk the squared distance of $`z`$ from the origin is
```math
 (\cosh\rho/\cosh b)^2\cos^2\theta
  +(\sinh\rho/\sinh b)^2\sin^2\theta .
```
Its deficit below one is at least $`c_V(\sinh^2\rho+\sin^2\theta)=c_V|4-z^2|/4`$. Indeed $`1-(\cosh\rho/\cosh(2\rho))^2\gg_V\sinh^2\rho`$ throughout $`0\le\rho\le V`$, while $`\sinh\rho/\sinh b\le1/2`$. Separate $`\sin^2\theta\ge1/2`$ and its complement. It follows that a symmetric perturbation of horizontal radius $`c'_V|4-z^2|`$ and, at complex places, vertical radius $`c'_V\sinh(b)|4-z^2|`$ stays inside the ellipse. Take $`c'_V>0`$ sufficiently small that the perturbation has modulus strictly below one. At a real compact site $`b=0`$ use the stated horizontal interval alone, since $`2-|z|=(4-z^2)/(2+|z|)`$. All compact real images remain strictly inside $`(-2,2)`$.

The product of the $`|4-z^2|`$ factors, counting both real coordinates at complex places, is $`|N_{F/\mathbb Q}(4-w^2)|\ge1`$. At complex places $`\sinh b\ge V/(8r_2)`$. The volume of the perturbation box and Minkowski's theorem now give a nonzero $`x\in\mathfrak a^{-1}`$ under (10). Its nonintegrality follows from the strict modulus bounds. Both $`w\pm x`$ have excursion at most $`V`$, and at least one has positive excursion by convexity of the zero segment and $`G(w)>0`$. This proves (10). For a Salem field one can take $`w=\eta^j+\eta^{-j}`$ with positive native value. The chosen sign then gives a transverse trace with its native value above two and all its compact images inside the segment. Its inverse-pair roots have degree $`2n`$.

Taking $`\mathfrak a=(\Delta)^a`$ in (9) or (10) forces a transverse point at finite depth whenever $`\Delta`$ is a nonunit. This gives upper and lower bounds on the denominator budget of interpolation on the given power levels. The upper bounds retain the field discriminant; they supply no degree-independent bound on the number of integral levels.

For a finite check, take $`\beta`$ with minimal polynomial $`X^d+pX+1`$, where $`p\ge3`$ is prime and $`p\nmid d`$. Perron's criterion on the reciprocal polynomial gives irreducibility for $`d\ge2`$. Reduction at $`p`$ is separable. The element $`\theta=1+p\beta`$ has norm one and local index valuation $`d(d-1)/2`$, since the powers of $`\beta`$ are a local integral basis. In that basis the leading coefficient of a monic degree-$`k<d`$ polynomial evaluated at $`\theta`$ is $`p^k`$. Thus $`k_{p,a}=\min(a,d)`$, attained by $`(X-1)^a`$ when $`a<d`$. For the first three signed powers of Lehmer's number the evaluation determinant on the three positive representatives has absolute norm three, and the full product $`\Delta`$ has norm $`3^{12}`$. All six signed midpoints between distinct positive representatives have denominator ideal exactly $`(2)`$. [Exact prime-power and interpolation verifier](verify_fixed_window_integral_bases.gp).
