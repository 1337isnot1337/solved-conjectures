# How a periodic rounding background fills the prime field with binary words

Let $`F(T)=c_0+c_aT^a+c_LT^L`$ be a signed trinomial with $`0<a<L`$ and all three coefficients equal to $`\pm1`$. Suppose it has a nontorsion irreducible factor $`P`$, taken monic, and let $`H=\ln M(P)`$. At every prime where $`P`$ has a root $`x`$, the first width $`N_p(x)`$ at which the **ordinary binary** sums of $`1,x,\ldots,x^{n-1}`$ represent all of $`\mathbb F_p`$ satisfies

```math
                     N_p(x)=\frac{\ln p}{H}+O_F(1).                      \tag{1}
```

There are no exceptional primes in this fixed-trinomial statement. Below we also bound the error for varying trinomials. The proof converts bounded integer digits to binary with a bounded number of extra positions at the two ends. A bilateral inverse of the recurrence controls those positions.

More generally let $`P`$ be a monic irreducible nontorsion unit polynomial, let $`F=A P`$ be integral with $`P\nmid A`$, and set $`B=\|F\|_1`$. Assume $`B\ge3`$ and at least two coefficients are nonzero. At every root of $`P`$ modulo every prime, digits $`0,\ldots,B-2`$ cover the field by width

```math
                         \frac{\ln p}{H}+O_F(1).                          \tag{2}
```

The estimate allows conjugates on the unit circle. With $`u`$ such conjugates the box count gives the lower bound $`(\ln p-u\ln\ln p)/H-O_F(1)`$ as $`p`$ grows. For a trinomial every unit-circle root is torsion by the equilateral-triangle identity. Thus $`u=0`$ for its nontorsion factor and $`B-2=1`$. An earlier periodic rounding estimate gives the native Mahler growth rate for the corresponding alphabet. Here the target is every residue on a finite interval of consecutive powers. [Native periodic estimate](compressing-the-shortest-binary-return-in-a-prime-cycle.md#the-shortest-return-provides-the-full-polynomial-test) · [Cyclic binary surjection for a trinomial](why-signed-trinomials-attain-the-mahler-rate-for-binary-sums.md) · [Schmidt on symbolic representations of toral automorphisms](https://arxiv.org/abs/1508.03154)

## A periodic sequence separated from rounding ties

Use the shift $`(Sv)_j=v_{j-1}`$ on two-sided sequences. Put $`c=(B-2)/2`$. There is a bounded periodic real sequence $`w^0`$ such that

```math
 F(S)w^0+c\mathbf{1}\in\mathbb Z^{\mathbb Z},\qquad
       \inf_{j\in\mathbb Z}\mathop{\mathrm{dist}}(w^0_j,\tfrac12+\mathbb Z)>0.       \tag{3}
```

For even $`B`$ take $`w^0=0`$. For odd $`B`$, $`F(1)`$ is odd, so the constant $`-c/F(1)`$ solves the integrality condition. On the torus of $`m`$-periodic sequences translate this constant by the kernel of $`P(S)`$. Its order is $`D_m=\prod_{P(z)=0}|z^m-1|`$ by the integer determinant. There are arbitrarily large $`m`$ with $`D_m\gg_P e^{mH}`$. The tuple of neutral phases recurs arbitrarily close to its value at $`m=1`$ by compactness of the torus. No neutral conjugate is a root of unity, so every neutral factor stays bounded away from zero on that subsequence. Off-circle factors supply the exponential term.

By cyclic symmetry the kernel image at each coordinate has the same order $`k`$. The first $`d=\deg P`$ coordinates determine a kernel element by the recurrence and its unit end coefficients. Thus $`k^d\ge D_m`$. Take $`m`$ with $`k>m`$. At each coordinate the translated finite set is uniform on a translate of the order-$`k`$ subgroup. At most a fraction $`m/k`$ has any coordinate equal to a half-integer modulo one. A remaining point and periodic real representatives give (3). Denote its clearance by $`\delta`$.

Put $`y^0=F(S)w^0+c\mathbf{1}`$, let $`v^0`$ be the nearest-integer rounding of $`w^0`$ and set $`b^0=y^0-F(S)v^0`$. Whenever $`F(S)w+c\mathbf{1}`$ is integral, one can round $`w`$ to nearest integers $`v`$ so that

```math
               b=c\mathbf{1}+F(S)(w-v)\in\{0,\ldots,B-2\}^{\mathbb Z}.        \tag{4}
```

The only forbidden integers in the closed range are its extremes $`-1,B-1`$. Either requires ties at every nonzero coefficient in that row, with all weighted errors of the same sign. For mixed coefficient signs round every tie in the same direction. If all signs agree, choose two exponents with difference $`e>0`$ and round ties in opposite directions at sites separated by $`e`$, alternating on each arithmetic progression modulo $`e`$. Both extremes are excluded in every row. In particular $`b^0`$ has the required digits.

## Replacing a finite word by digits on a common interval

View a polynomial as its finitely supported coefficient sequence. Suppose $`y`$ is integral, supported on $`[0,n-1]`$ and of height at most a fixed $`q`$. For each root $`z`$ of $`P`$ choose an inverse of $`T-z`$. For $`|z|<1`$ expand $`1/(T-z)`$ in negative powers of $`T`$. For $`|z|>1`$ expand it in nonnegative powers. These coefficient sequences decay exponentially away from zero. For $`|z|=1`$ use the sequence with coefficient $`-z^{-j-1}`$ at $`j\ge0`$ and zero otherwise. Its convolution with $`y`$ vanishes left of the support, and at $`j\ge n-1`$ its value is exactly $`-z^{-j-1}y(z)`$.

Combine these inverses with the partial fraction coefficients $`1/P'(z)`$ of $`1/P`$ to give a real sequence $`G`$. Then $`P(S)G`$ is the unit impulse at zero. For the off-circle part of $`G*y`$, geometric summation bounds either tail at distance $`R`$ from the support by $`C_Pq e^{-c_P R}`$, independently of $`n`$. If neutral roots occur, impose $`|y(z)|\le\eta`$ there. Choose $`\eta>0`$ so that $`\eta\sum_{|z|=1}1/|P'(z)|<\delta/2`$, summing over roots of $`P`$. For an appropriate $`R=O_F(1+\ln(q+1))`$, we have $`|(G*y)_j|<\delta`$ outside $`[-R,n-1+R]`$.

Apply (4) to $`w=w^0+G*y`$. Its integral input is $`y^0+A(S)y`$. The rounded $`v`$ agrees with $`v^0`$ outside the indicated interval by (3). We obtain the finite Laurent polynomial identity

```math
                      b-b^0=A y-F(v-v^0).                                \tag{5}
```

The difference is supported on $`I=[-R,n-1+R+\deg F]`$. The background digits on $`I`$ are the same for every input. Restrict $`b,b^0`$ to $`I`$ and multiply by $`T^R`$. At any root $`x`$ of $`P`$ modulo $`p`$ the resulting word for $`b`$ has value equal to a fixed translate of $`x^R A(x)y(x)`$. This works simultaneously for all inputs with the stated restrictions. Without neutral roots every word of height $`q`$ qualifies.

## Representatives with small neutral conjugates

Write $`O=\mathbb Z[\alpha]`$ for a root $`\alpha`$ of $`P`$, and $`J=\ker(O\to\mathbb F_p)`$ at the specified root $`x`$. In the embedding space take a product of intervals and complex discs with radii $`S_n(|z|)=\sum_{i<n}|z|^i`$ off the unit circle and $`\eta`$ on it. The product of all radii, counting complex places twice, is $`D\asymp_F e^{nH}`$. Divide each coordinate by its radius. The ideal lattice now has covolume $`c_Pp/D`$. Each nonzero element has absolute norm divisible by $`p`$, hence length at least $`(p/D)^{1/d}`$ in the scaled coordinates. Minkowski's second theorem bounds the last successive minimum and hence the covering radius by $`C_P(p/D)^{1/d}`$. Once $`e^{nH}\ge C_Fp`$, every coset has a representative in the box.

Every order point in this box has a word of width $`n\ge d`$ and height $`q=O_F(1)`$ representing it exactly. The centered unit cube on one block of $`d`$ powers contains a fixed ball in the embeddings by the power basis. Adding disjoint complete blocks gives a product of intervals and complex discs of radii $`\gg_P S_n(|z|)`$, including at the neutral places. A fixed dilation covers the prescribed box. A real word for an order point differs from an integral power-basis representative by a real multiple of $`P`$. Rounding the cofactor coefficientwise adds at most $`\|P\|_1/2`$ to digit height. This preserves the values at all conjugates, including the small neutral values needed in (5). [Power boxes and the scaled ideal lattice](which-reductions-admit-a-polynomially-weak-cut-on-a-prescribed-number-of-vertices.md#shapes-of-the-lifted-sets)

When $`A(x)\ne0`$, (5) covers the field at width $`n+O_F(1)`$. The remaining primes divide the nonzero integer $`\mathop{\mathrm{Res}}(A,P)`$. They can be absorbed in the constant since every nonzero mark has finite binary coverage time. This proves (2). For its lower side, all digit words lie in embedding boxes whose product of radii is $`O_F(e^{nH}n^u)`$. A fixed fine mesh separates order points by their nonzero integer norm. Coverage requires $`p\ll_F e^{nH}n^u`$. This gives the stated bound, and (1) follows for trinomials.

The argument also bounds the support before coverage. The scaled order lattice has covering radius $`O_P(D^{-1/d})`$ by the same minimum argument with index one. Counting its cells shows that the box contains $`\gg_F D`$ order points for large $`n`$. Within each residue class the points are separated by $`\gg_P(p/D)^{1/d}`$, giving at most $`O_F(1+D/p)`$ points per class by packing. Equation (5) and a bounded shift in width give at least $`c_F\min(p,e^{nH})`$ distinct digit sums at every width. Small widths and the finitely many excluded primes can be absorbed in $`c_F`$. For signed trinomials the upper bound has $`u=0`$, so $`|S_{n,1}(x)|\asymp_F\min(p,M(P)^n)`$ at every width and every reducing prime.

## Root separation and periodic backgrounds for varying trinomials

Let $`F=T^L+\varepsilon T^a+\eta`$ with $`0<a<L`$ and $`\varepsilon,\eta\in\{-1,1\}`$. Put $`g=\gcd(a,L)`$, and suppose $`F(x)=0`$ in $`\mathbb F_p`$ with $`\mathop{\mathrm{ord}}_p(x)>6g`$. Write $`P`$ for the monic noncyclotomic factor, $`A=F/P`$ and $`H=\ln M(P)`$. Ljunggren's factorization gives $`A=1`$ or $`A=T^{2g}\pm T^g+1`$, so $`A(x)\ne0`$ by the order assumption. Also $`\ln\theta\le H\le\tfrac12\ln3`$ with $`\theta`$ the plastic number. [Signed-trinomial factorization and support](why-signed-trinomials-attain-the-mahler-rate-for-binary-sums.md)

There are absolute $`c,c'>0`$ such that every root $`z`$ of $`P`$ has $`|\ln|z||>c/L^2`$, and on each circle $`\ln|z|=\pm c/L^2`$ one has $`|F(z)|\ge c'/L`$. Let $`z=e^{t+i\psi}`$ with $`|t|\le c/L^2`$ and $`|F(z)|\le c_1/L`$ for sufficiently small absolute $`c,c_1`$. The signed unit phases $`\varepsilon e^{ia\psi},e^{iL\psi}`$ sum to within $`O((c+c_1)/L)`$ of $`-\eta`$. They lie within that same order of an oriented exact equilateral pair. Indeed if $`|\eta+u+v|\le e`$ with $`|u|=|v|=1`$, then $`||\eta+u|^2-1|\le 2e+e^2`$, pinning the real part of $`\eta u`$ near $`-1/2`$ where the angular derivative of the cosine is bounded away from zero. The equation determines the other phase.

Choose the nearest $`\psi_0`$ giving the prescribed exact $`L`$th phase. Its distance from $`\psi`$ is $`O((c+c_1)/L^2)`$. The $`a`$th phase at $`\psi_0`$ is a $`6L`$th root of unity within $`O((c+c_1)/L)`$ of its prescribed sixth root. Distinct $`6L`$th roots are separated by at least $`2/(3L)`$. Thus both phases are exact and $`F(e^{i\psi_0})=0`$. Put $`U=\varepsilon e^{ia\psi_0}`$ and $`V=e^{iL\psi_0}`$. The derivative of $`F(e^{i\psi_0+h})`$ at zero has modulus $`|aU+LV|\ge\sqrt3 L/2`$, and its second derivative is $`O(L^2)`$ for $`|h|\le1/L`$. Taylor's estimate gives $`|F(z)|\gg L|t+i(\psi-\psi_0)|`$ in this range of $`t,\psi`$. Every zero under consideration lies on the unit circle, and at either boundary $`|F(z)|\gg c/L`$. This proves both assertions.

The coefficients $`K_i`$ of the bilateral Laurent series of $`1/P`$ satisfy $`|K_i|\ll L e^{-c|i|/L^2}`$. Indeed $`A`$ is bounded on both circles, and Cauchy's integral formula bounds the positive or negative coefficient on the corresponding outer or inner circle. Choose a dyadic period $`m\asymp C L^2\ln(2L)`$ with sufficiently large absolute $`C`$. The order of the periodic kernel of $`P`$ is at least
```math
             M(P)^m(1-e^{-cm/L^2})^{\deg P}\ge\tfrac12\theta^m.
```
Every coordinate has the same projection order $`k`$, and the first $`\deg P`$ coordinates determine each periodic solution of the homogeneous recurrence modulo one. Thus $`k\ge(\theta^m/2)^{1/L}>4m`$. In any translate of this kernel, at each site the probability of lying within $`1/(8m)`$ of a half-integer is at most $`1/(4m)+1/k`$. The union bound gives a periodic background with margin $`1/(8m)`$.

For the lower bound, if $`n\ge d=\deg P`$, in each embedding the radius of the binary word box is at most $`CL^2\max(1,|z|)^n`$ by the radial gap. Adding a centered cell of the integral power basis of $`\mathbb Z[T]/P`$ fits in twice these radii because the first $`d`$ powers already occur in the word. In real and complex coordinates the covolume is $`2^{-r_2}|\mathop{\mathrm{disc}}P|^{1/2}\ge2^{-d}`$, where $`r_2`$ counts complex pairs. Consequently $`\ln Y_n(P)\le nH+O(L\ln(2L))`$, and surjectivity implies $`\ln p\le\ln Y_n(P)`$. If coverage occurs with $`n<d`$, the binary count gives $`\ln p\le L\ln2`$ directly. This proves the necessary width bound $`N_p(x)\ge(\ln p)/H-O(L\ln(2L))`$.

## A shorter buffer at every eligible prime

For trinomials satisfying the preceding order condition, the uniform width bound is
```math
                   N_p(x)=\frac{\ln p}{\ln M(P)}+O(L\ln(2L))
```
with an absolute constant. Hence the exact leading term holds on all primes and marks of order greater than $`6\gcd(a,L)`$ whenever $`L=o(\ln p/\ln\ln p)`$. We use the radial gap $`c/L^2`$ and a periodic background with margin at least $`1/(8m)`$, where $`m\asymp L^2\ln(2L)`$, proved above. The lower bound there already has error $`O(L\ln(2L))`$.

Choose $`h\in\{a,L\}`$ with $`x^{6h}\ne1`$. Such a choice is possible at each eligible mark, since otherwise its order divides $`6\gcd(a,L)`$. For an integer input word of coefficient height $`q\ge1`$ put
```math
     J=2L(q+1),\qquad s=\lceil C_0\ln J\rceil,\qquad
     B(T)=(T^{6h}-1)^s,\qquad G(T)=B(T)/P(T).
```
Using the bilateral Laurent coefficients of $`G`$ in the rounding construction multiplies the input value by $`A(x)B(x)`$. Both factors are nonzero, so the entire signed input image still covers the field when it did so before multiplication. We show that $`G`$ requires a buffer of only $`O(L\ln J)`$ sites.

Take a small absolute $`a_0>0`$. Inside $`|\ln|\zeta||\le a_0/L`$ each root $`\zeta`$ of $`P`$ obeys
```math
   |\zeta^{6h}-1|\le C L|\ln|\zeta||\le\tfrac12,
          \qquad |P'(\zeta)|\gg L.
```
Indeed replacing the two nonconstant terms in $`F(\zeta)=0`$ by their unit phases costs $`O(L|\ln|\zeta||)`$. The equilateral-pair estimate above puts each phase that close to a sixth root, giving the first bound for both choices of $`h`$. The same phases make an angle within $`O(a_0)`$ of $`120`$ degrees. Thus $`|\zeta F'(\zeta)|=|a\varepsilon\zeta^a+L\zeta^L|\gg L`$. Since $`F=AP`$ and $`A`$ is bounded on this whole band, the derivative estimate follows.

Choose two contours with logarithmic radii $`t_+\in[a_0/(2L),a_0/L]`$ and $`t_-\in[-a_0/L,-a_0/(2L)]`$. In each interval we can avoid the log moduli of every root of $`F`$ by at least $`a_0/(10L^2)`$, since there are at most $`L`$ roots. We claim that $`|F(z)|\gg1/L`$ on both contours. For $`|F(z)|`$ and $`a_0`$ sufficiently small, the two phases are again close to an equilateral pair. Then $`f(w)=F(ze^{w/L})`$ has $`|f'(0)|\gg1`$ and $`|f''(w)|\ll1`$ for $`|w|\le1`$. On the circle of radius $`2|f(0)|/|f'(0)|`$, the linear term dominates the constant and quadratic remainder. Rouché supplies a root of $`F`$ at logarithmic radial distance $`O(|F(z)|/L)`$ from $`z`$. The choice of the contours proves the claim; values of $`|F(z)|`$ bounded below by a constant satisfy it directly.

Remove from $`G`$ the sum $`E(T)`$ of its simple pole parts at the roots $`\zeta`$ of $`P`$ between these two contours. Each numerator $`B(\zeta)/P'(\zeta)`$ has modulus $`O(2^{-s}/L)`$. The bilateral coefficients of $`1/(T-\zeta)`$ on the unit circle have absolute sum $`1/||\zeta|-1|\ll L^2`$ by the radial gap. There are at most $`L`$ terms. Consequently the entire Laurent coefficient norm of $`E`$ is $`O(L^2 2^{-s})`$. On the two contours the same bound holds for $`|E|`$ by the separation of their radii from the pole moduli. There $`|1/P|=|A/F|\ll L`$ and $`|B|\le(1+e^{6a_0})^s`$. The function $`G-E`$ is analytic throughout the closed annulus and bounded by $`J^{C_1}`$ on its boundary, with $`C_1`$ depending only on the absolute $`C_0`$. Cauchy's coefficient estimates therefore yield, for the coefficients $`G_i`$,
```math
       \sum_{|i|>R}|G_i|
          \ll L^2 2^{-s}+L J^{C_1}\exp[-a_0R/(2L)].
```
Choose $`C_0`$ sufficiently large first, then $`R=\lceil C_2 L\ln J\rceil`$ with sufficiently large absolute $`C_2`$. Multiplying the last display by $`q`$ gives less than $`1/(8m)`$.

Let $`D_{n,q}(x)`$ denote the field image of signed integer words with width $`n`$ and height $`q`$. For an input $`y`$ on $`[0,n-1]`$, use $`w=w^0+G*y`$ in the rounding proof. Its nearest-integer sequence agrees with the background rounding outside $`[-R,n-1+R]`$. The binary output difference there and inside is given globally by the finite word $`ABy-F(v-v^0)`$. After shifting it by $`R`$ and adding the background bits in this window, the binary image of length at most $`n+2R+L+6hs`$ contains a translate of $`x^R A(x)B(x)D_{n,q}(x)`$. The extra width is $`O(L\ln J)`$. At $`q=1`$ the ternary covering theorem supplies every residue as soon as $`(n-L+1)H>\ln p+d\ln(6dL)`$. The additional binary positions prove the assertion. [Every-prime ternary covering bound](how-a-short-recurrence-controls-coverage-at-each-reduction.md#signed-trinomials-and-binary-support)

## Small-order reductions and the whole binary support profile

The estimate $`N_p(x)=(\ln p)/H+O(L\ln(2L))`$ holds for **every root of the noncyclotomic factor**, including when $`x^{6g}=1`$. Write $`F(T)=F_0(T^g)`$, $`\ell=L/g`$ and $`t=x^g`$. From the cyclotomic cofactor above $`P(T)=P_0(T^g)`$, with $`P_0=F_0/A_0`$ and $`A_0`$ either one or one of the Eisenstein quadratics $`Y^2\pm Y+1`$. In the small-order case $`t^6=1`$. For $`t=\pm1`$ the nonzero odd integer $`F_0(\pm1)`$ has absolute value at most three, so $`p\le3`$. Primes two and three have bounded binary coverage time at every mark.

Otherwise $`t`$ has order three or six. Lift it to a complex root $`\xi`$ of the corresponding Eisenstein quadratic, using the map $`\mathbb Z[\xi]\to\mathbb F_p`$ sending $`\xi`$ to $`t`$. If $`F_0(\xi)\ne0`$, its norm is a multiple of $`p`$ and has magnitude at most nine. Otherwise $`A_0`$ is the minimal polynomial of $`\xi`$ and $`P_0(\xi)=F_0'(\xi)/A_0'(\xi)`$ is nonzero by squarefreeness. It maps to zero at $`t`$, so $`p\le|N(P_0(\xi))|\ll\ell^2`$ by the derivative formula. In both cases $`p\ll\ell^2`$.

Every residue can be represented by $`i+jt`$ with $`0\le i,j\le C\sqrt p`$ for an absolute $`C`$. The reduction ideal in the Eisenstein lattice has index $`p`$ and every nonzero norm is divisible by $`p`$. Its covering radius is $`O(\sqrt p)`$ by the two-dimensional successive-minima bound, so centered coefficient boxes of that size cover, as do their translates. Among the positions that are multiples of $`g`$, the powers $`t^j`$ repeat with period at most six. A binary word on $`O(g\sqrt p)=O(L)`$ consecutive positions realizes the whole box. This proves the upper bound at the remaining marks. For bounded $`p`$ one can also adjoin a new nonzero power at each step, increasing any proper nonempty sumset by at least one.

There is a bound on every intermediate binary support, uniform in prime, polynomial and width. With $`S_{n,1}(x)`$ the original binary sumset,

```math
           \ln|S_{n,1}(x)|=\min\{nH,\ln p\}+O\big(L\ln(2L)\big).          \tag{6}
```

Each binary word difference $`W`$ has $`|N(W(\alpha))|\le (C L^2)^d M(P)^n`$ by the radial separation above. When $`nH<\ln p-C' L\ln(2L)`$ every equality at $`x`$ is already an equality at $`\alpha`$, since any nonzero norm divisible by $`p`$ would be too large. At those widths the native binary support is at least $`M(P)^n`$ by the cyclic encoding theorem and at most $`M(P)^n\exp(O(L\ln(2L)))`$ by the box count. Monotonicity gives (6) at the intervening widths and full coverage gives it beyond them. If $`\ln p=O(L\ln(2L))`$ the estimate is immediate. The first collision between two *distinct native values* occurs no later than the first integer $`n`$ with $`nH>\ln p`$, by the native lower bound. Both that collision and full coverage therefore occur within $`O(L\ln(2L))`$ positions of $`(\ln p)/H`$.

## The reciprocal case at Lehmer's number

For Lehmer's degree-ten polynomial $`P=T^{10}+T^9-T^7-T^6-T^5-T^4-T^3+T+1`$ the identity

```math
        (T^5-T^4+T^2-T+1)P=T^{15}-T^{13}-T^5-T^4+1
```

has coefficient one-norm five on the right. Thus (2) gives complete coverage with digits $`0,1,2,3`$ at every reducing prime by width $`(\ln p)/\ln M(P)+O_P(1)`$.

Five is the smallest possible one-norm of an integral multiple here. For any nontorsion reciprocal factor, expand the nonzero coefficients of a putative nonzero multiple of one-norm at most four into signed monomials, keeping equal exponents with the same sign. At a root $`\alpha`$ their values $`v_i`$ satisfy both $`\sum v_i=0`$ and $`\sum v_i^{-1}=0`$ by reciprocity. With four terms the monic polynomial with roots $`v_i`$ has vanishing first and third elementary symmetric coefficients. It is even, so two of the signed powers are opposite. With three terms the first and second coefficients vanish, so the three values are distinct and their ratios are cube roots of unity. With two terms the powers are again opposite. In each case distinct exponents would make $`\alpha`$ torsion, and equal exponents with the same sign cannot furnish the required pair. One term cannot vanish. The binary trinomial argument therefore has a genuine restriction on the annihilating polynomial. A uniform lower bound for binary growth across reciprocal polynomials of increasing degree remains open.
