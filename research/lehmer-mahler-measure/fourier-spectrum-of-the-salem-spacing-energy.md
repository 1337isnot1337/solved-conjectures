# Fourier spectrum of the angular spacing energy

Let $`m`$ distinct points $`z_i=\exp(2\pi i x_i/m)`$ lie on the unit circle in cyclic order, with real lifts $`x_1<\cdots<x_m<x_1+m`$. Put $`x_{i+m}=x_i+m`$. Normalize the consecutive gaps $`g_i=x_{i+1}-x_i`$ to have mean one, write $`s_i=g_i-1`$, and use the unitary discrete Fourier transform $`\widehat s_l=m^{-1/2}\sum_j s_j\exp(-2\pi i jl/m)`$. Define the deficit relative to equally spaced points by
```math
E_m=\log m-\frac1m\log\prod_{i\lt j}|z_i-z_j|^2 .
```
For $`m\ge2`$, if $`\kappa\le g_i\le K`$ then
```math
\frac{2}{K^2}\sum_{l=1}^{m-1} w_{m,l}|\widehat s_l|^2
 \ \le\ E_m\ \le
\ \frac{\pi^4}{8\kappa^2}\sum_{l=1}^{m-1} w_{m,l}|\widehat s_l|^2,\qquad
 w_{m,l}=\frac{l(m-l)}{m^3\sin^2(\pi l/m)} .
\tag{17}
```
Each side needs only its own gap bound. This positive operator has a dimension-independent spectral tail. Writing $`r=\min(l,m-l)`$ gives
```math
\frac{1}{2\pi^2 r}\le w_{m,l}\le\frac1{4r}.
\tag{18}
```
Keeping the frequencies $`r\le J`$ therefore gives rank at most $`2J`$ and an error in operator norm at most $`1/(4(J+1))`$. If two of the $`m`$ sample points nearly coincide, the nonlinear energy can diverge even though the gap vector is bounded. A second estimate below deals with the logarithmic cost of small gaps directly.

For the $`m=n-2`$ unit-circle conjugates of a Salem number of degree $`n`$ and length $`h=\log\lambda`$, a hypothetical family with $`h\to0`$ satisfies
```math
E_m\ \ge\ c\,h^{-1/3}\log(1/h).
\tag{19}
```
In particular a lower bound on the normalized gaps forces the weighted Fourier energy in (17) to grow at that rate. Bounded operator norm of the tail alone does not bound its value on the gap vector, whose squared norm is $`\sum_j(g_j-1)^2`$ and can grow with $`m`$. This operator is determined entirely by the conjugate angles. [Discriminant bound from Matveev's theorem](matveev-bound-along-the-salem-axis.md#the-discriminant-bound-in-the-geometric-inequality).

## Linearizing at the equally spaced configuration

Choose $`\epsilon_i=x_i-i`$ and extend it periodically. Set $`x_i(u)=i+u\epsilon_i`$ for $`0\le u\le1`$. The product of squared distances on the unit grid is $`m^m`$, by the discriminant of $`X^m-1`$. For the directed arc joining $`i`$ to $`i+k`$ put $`\eta_{i,k}=\epsilon_{i+k}-\epsilon_i`$. In the logarithm of the product, its contribution is $`\log(2\sin(\pi(k+u\eta_{i,k})/m))`$, since the directed pairs count each unordered pair twice. Its first derivative at $`u=0`$ sums to zero over $`i`$. Taylor's formula with integral remainder gives the exact expression
```math
 E_m=\frac{\pi^2}{m^3}\sum_{i,k}\eta_{i,k}^2
   \int_0^1\frac{1-u}{\sin^2(\pi(k+u\eta_{i,k})/m)}\,du ,
 \qquad 1\le k\le m-1 .
\tag{20}
```
The lengths of the forward and backward arcs at $`u`$ lie between $`\kappa`$ and $`K`$ times their respective grid lengths, as follows by summing consecutive gaps. For $`0\le t\le m`$,
```math
\frac2m\min(t,m-t)\le\sin(\pi t/m)\le\frac{\pi}{m}\min(t,m-t).
```
Thus the varying sine is between $`2\kappa/\pi`$ and $`\pi K/2`$ times the grid sine. After integration, (20) bounds $`E_m`$ by $`2/K^2`$ and $`\pi^4/(8\kappa^2)`$ times $`m^{-3}\sum_{i,k}\eta_{i,k}^2/\sin^2(\pi k/m)`$.

Parseval's identity gives $`\sum_i\eta_{i,k}^2=4\sum_l\sin^2(\pi lk/m)|\widehat\epsilon_l|^2`$, and $`|\widehat s_l|^2=4\sin^2(\pi l/m)|\widehat\epsilon_l|^2`$. Furthermore
```math
 \sum_{k=1}^{m-1}\frac{\sin^2(\pi lk/m)}{\sin^2(\pi k/m)}=l(m-l).
```
Indeed include $`k=0`$ with value $`l^2`$ and use discrete orthogonality on the geometric sum of $`l`$ unit phases. These identities prove (17); the elementary sine bounds give (18).

## A bound allowing exceptional small gaps

Put $`B=\min_a\max_i|\epsilon_i-a|`$ and $`L=m^{-1}\sum_i\log^+(1/g_i)`$. An absolute constant $`C`$ gives
```math
 E_m\le C(1+B)(1+L).
\tag{21}
```
Let $`E_{m,k}`$ be the average over $`i`$ of the logarithm of the grid chord at distance $`k`$ divided by the actual chord from $`i`$ to $`i+k`$. Then $`E_m=\sum_k E_{m,k}`$ and $`E_{m,k}=E_{m,m-k}`$. Consider $`1\le k\le m/2`$. If $`k\ge4(1+B)`$, then $`|\eta_{i,k}|\le2B`$. Both complementary arcs throughout the interpolation are at least half their grid lengths. Formula (20) at this $`k`$ gives $`E_{m,k}\le C B^2/k^2`$. The sum over these $`k`$ is $`O(1+B)`$.

For the other $`k`$, let $`t`$ be the actual forward arc length in mean spacings. The log of the chord ratio is at most
```math
 \log(\pi/2)+\log^+(k/t)+\log^+\big((m-k)/(m-t)\big).
```
By arithmetic-geometric mean, $`\log^+(k/t)`$ is bounded by the mean of $`\log^+(1/g_j)`$ over the $`k`$ gaps in the forward arc. The complementary estimate holds for the backward arc. Averaging over $`i`$ bounds each term's average by $`L`$. There are at most $`4(1+B)`$ such values of $`k`$ in the half range. This proves (21).

## The contribution of the expanding pair

Let $`U`$ be the set of the $`m=n-2`$ circular conjugates and $`w=\lambda+\lambda^{-1}-2>0`$. Integrality of the nonzero $`S(1)`$ gives $`\prod_{z\in U}|1-z|\ge1/w`$. For $`|z|=1`$ the exact pair of distances satisfies
```math
|\lambda-z|\,|\lambda^{-1}-z|=w+|1-z|^2.
```
Also $`(\lambda-\lambda^{-1})^2=w(w+4)`$. In the discriminant product the factors involving the real conjugates therefore contribute at least $`(w+4)/w^3`$, which exceeds one for sufficiently small $`h`$. Consequently
```math
 \log D\le\log n-\frac{m}{n}\log m+\frac{m}{n}E_m\le 2+E_m .
```
Here $`D=n/|\mathop{\mathrm{Disc}}S|^{1/n}`$ and $`m=n-2\ge2`$. The bound for the first two terms follows from $`\log(1+2/m)\le2/m`$ and $`2\log m/n\le1`$. Applying (10) and decreasing its absolute constant proves (19).

If all circular conjugates can be matched in order to a rotated equally spaced grid within a bounded number of mean spacings, then (19) and (21) force $`\log^+(1/g_i)`$ to have mean $`\gg h^{-1/3}\log(1/h)`$. If instead the least normalized gap is $`\kappa>0`$, put $`R^2=m^{-1}\sum_i(\epsilon_i-\overline\epsilon)^2`$. The Fourier energy in (17) is at most $`R^2`$ because it equals $`\sum_{l\ne0}4l(m-l)|\widehat\epsilon_l|^2/m^3`$. This gives
```math
 R\ \ge\ c\,\kappa\, h^{-1/6}\sqrt{\log(1/h)} .
\tag{22}
```
These statements apply in every Salem degree. They describe the angular irregularity required of a sequence approaching one. No general bound on the normalized gaps or the matching displacement has been established here.

## A nonzero tail on an actual sequence of reciprocal units

Replacing a circular configuration by all $`k`$th roots of its points repeats its normalized gaps $`k`$ times. The nonconstant Fourier frequencies are multiples of $`k`$. For the monic polynomial $`f`$ having the original $`m`$ unit roots, the derivative of $`f(X^k)`$ at a zero $`z`$ has modulus $`k|f'(z^k)|`$. Thus its discriminant has modulus $`k^{km}|\mathop{\mathrm{Disc}}f|^k`$, which cancels the change from $`\log m`$ to $`\log(km)`$ in the energy.

This occurs among irreducible nontorsion reciprocal integer polynomials of bounded measure. Take $`S_0=X^4-X^3-X^2-X+1`$ with exterior root $`\lambda_0`$. The trace $`t`$ has minimal polynomial $`Y^2-Y-3`$, with one conjugate $`t_1=(1-\sqrt {13})/2\in(-2,2)`$ and one above two. The negative discriminant of $`X^2-tX+1`$ at $`t_1`$ proves irreducibility over $`F=\mathbb Q(t)`$. The two circular roots have squared mutual distance $`4-t_1^2`$. Their energy is the positive constant $`\log2-\tfrac12\log(4-t_1^2)`$.

Every $`S_0(X^{2^j})`$ is irreducible. If $`\lambda_0=a^2`$ in $`E=\mathbb Q(\lambda_0)`$, the involution over $`F`$ gives $`a\bar a=\pm1`$. Then $`(a+\bar a)^2=t\pm2`$, whereas $`N_{F/\mathbb Q}(t+2)=3`$ and $`N_{F/\mathbb Q}(t-2)=-1`$ are nonsquares. Inductively, for $`j\ge1`$ suppose $`X^{2^j}-\lambda_0`$ is irreducible over $`E`$. The norm to $`E`$ of its positive real root is $`-\lambda_0`$, negative in the chosen real embedding of $`E`$. A square cannot have that norm. Adjoining one more square root doubles the degree. Since a root above $`\lambda_0`$ generates a field containing $`E`$, this proves the asserted irreducibility over $`\mathbb Q`$.

The measures of these polynomials equal $`\lambda_0`$. Their circular gaps alternate between two fixed positive numbers independently of $`j`$, and the only nonzero gap frequency is $`l=m/2=2^j`$. The nonlinear energy remains the positive constant above. The quadratic energy in (17) is also independent of $`j`$ and positive: the nonzero Fourier coefficient grows as $`\sqrt m`$ and $`w_{m,m/2}=1/(4m)`$. Every fixed low-frequency cutoff eventually sees zero. For $`j>0`$ these polynomials have more than one exterior conjugate. In this reciprocal example the lost energy is bounded away from zero in absolute terms.

Equidistribution and gaps in a fixed positive interval also allow the quadratic energy to tend to infinity entirely in moving frequencies for point configurations. For example choose $`m=k^2`$ for $`k\ge3`$ and $`g_i=1+b\cos(2\pi ki/m)`$ with fixed $`0<b<1`$. Its only gap-deviation frequencies are $`k`$ and $`m-k`$, its squared gap-deviation norm is $`m b^2/2`$, and (18) gives quadratic energy of order $`k`$. Cumulative gap displacements are $`O_b(m/k)`$ by the geometric sum, so dividing by $`m`$ gives convergence to the uniform angular distribution. The two-sided bound (17) gives the same order of growth for the nonlinear energy.

## Escape from fixed frequencies for pure Salem numbers

In a pure Salem family with full signed permutation Galois group, every fixed set of low frequencies can capture a vanishing fraction of the quadratic energy. Use the [explicit quartic seed family](trivial-linear-periods-with-full-salem-galois-group.md). For primes $`b>7`$ with $`b\equiv2\bmod105`$, put $`M=2b-3`$, $`F=X^4-X^3-1`$, $`G_M=X^M F+F^*`$, and take the irreducible Salem polynomial $`P_M=G_M/(X+1)`$. The $`M+2`$ unit roots of $`G_M`$ are simple. The circular conjugates of $`P_M`$ consist of those roots with $`-1`$ removed, leaving $`m=M+1`$ points.

On the unit circle $`F/F^*`$ is smooth, never vanishes and has modulus one. Choose a real lift $`\phi(\theta)`$ of its argument with bounded periodic derivative, using angles in radians. Circular roots of $`G_M`$ are the preimages of $`-1`$ under the map with lifted argument $`M\theta+\phi(\theta)`$. For large $`M`$ its derivative lies in $`[M-C,M+C]`$ with fixed $`C`$. Consecutive preimages, including the wrap-around pair, differ by $`2\pi`$ in lifted argument. Their angular distances are $`2\pi/M+O(M^{-2})`$. Removing one point merges exactly two adjacent gaps. In the normalization of (17) the vector is therefore
```math
s=e_a+u,\qquad \max_i|u_i|=O(1/m),\qquad \|u\|_2=O(m^{-1/2}),
```
where $`a`$ is the position of the merged gap and $`e_a`$ is a coordinate unit vector. The change from $`M`$ to $`m=M+1`$ is absorbed in the error.

Write $`Q_m(s)=\sum_{l\ne0}w_{m,l}|\widehat s_l|^2`$. Since $`|\widehat{e_a}_l|=m^{-1/2}`$ at every frequency, (18) gives $`Q_m(e_a)\asymp(\log m)/m`$. Also $`Q_m(u)=O(1/m)`$ by Parseval and bounded operator norm. The triangle inequality in the weighted Fourier seminorm gives $`Q_m(s)/Q_m(e_a)\to1`$. On frequencies $`0<\min(l,m-l)\le J`$, the energy is $`O((1+\log(2J))/m)`$, using the restricted $`e_a`$ bound and the full bound for $`u`$. Thus
```math
 Q_m(s)\asymp\frac{\log m}{m},\qquad
 \frac{\sum_{0<\min(l,m-l)\le J} w_{m,l}|\widehat s_l|^2}{Q_m(s)}
 \longrightarrow 0
 \quad\text{if }\log(2J)=o(\log m).
\tag{23}
```
Capturing any fixed positive proportion along this family requires $`J\ge m^c`$ for some $`c>0`$ depending on the proportion. The consecutive gaps stay between fixed positive constants, so the nonlinear energy is also of order $`(\log m)/m`$ by (17). The measures tend to the Pisot root of $`X^4-X^3-1`$, above one. This rules out a relative fixed-frequency principle for the whole full-symmetry Salem class. A bound restricted to the diverging-energy regime of (19) remains possible.

In fact the fraction has a uniform asymptotic for $`1\le J\le\lfloor m/2\rfloor`$:
```math
 \frac{Q_{m,\le J}(s)}{Q_m(s)}
    =\frac{\log J}{\log m}+O\big((\log m)^{-1/2}\big),\qquad
 E_m=\frac{\log m+O(1)}{m}.
\tag{24}
```
For $`1\le l\le m/2`$, the exact weight is $`1/(\pi^2 l)+O(1/m)`$ uniformly: $`x(1-x)/\sin^2(\pi x)-1/(\pi^2x)`$ extends continuously to zero. Therefore $`mQ_{m,\le J}(e_a)=(2/\pi^2)\log J+O(1)`$, with the possible unpaired middle term absorbed. Adding $`u`$ changes any restricted energy by at most $`O(\sqrt{\log m}/m)`$, by the quadratic cross term and $`Q_m(u)=O(1/m)`$. For any subset of at most $`J`$ individual frequencies, the same estimates bound the captured fraction above by $`\log(2J)/\log m+O((\log m)^{-1/2})`$: at most two terms have each distance from zero, and their leading harmonic weights decrease with that distance. This proves the cutoff fraction formula, including convergence to $`\gamma`$ for $`J=\lfloor m^\gamma\rfloor`$ with $`0<\gamma<1`$.

Let $`f`$ be the monic polynomial on all $`m+1`$ circular roots of $`G_M`$. Before deletion the gap deviations are uniformly $`O(1/m)`$, so Parseval, (17) and (18) bound their full deficit by $`O(1/m)`$. Thus $`\log|\mathop{\mathrm{Disc}}f|=(m+1)\log(m+1)+O(1)`$. Deleting $`-1`$ divides the discriminant in modulus by $`|f'(-1)|^2`$. The construction gives $`G'_M(-1)=M+10`$ and the two real factors at $`-1`$ have product $`(1+\lambda)(1+\lambda^{-1})`$ bounded above and below on this family. Hence $`\log|f'(-1)|=\log m+O(1)`$, proving the energy formula.

## Positive absolute energy beyond every sublinear cutoff

Put
```math
 A(Z)=Z^2+Z+2,\qquad B(Z)=\frac{2Z^2+Z+1}{Z^2+Z+2},\qquad
 G_k(X)=X A(X^k)-A^*(X^k),\quad S_k=G_k/(X-1).
```
For every sufficiently large $`k`$ divisible by six, $`S_k`$ is an irreducible Salem polynomial of degree $`2k`$, with expanding root tending to two. For its $`m=2k-2`$ circular conjugates,
```math
 Q_m(s)\asymp1,\qquad E_m\asymp1,\qquad Q_{m,\le J}(s)\ll J/m
 \quad (1\le J\le m/2).
\tag{25}
```
Thus a fixed positive amount of the spacing energy lies at frequencies proportional to the degree. Every sublinear low-frequency cutoff misses it. The measures stay away from one.

Both zeros of $`A`$ have modulus $`\sqrt2`$. The quotient $`B=A^*/A`$ on the unit circle has a lifted argument $`\beta`$ with $`\beta(0)=0`$, $`\beta(v+2\pi)=\beta(v)+4\pi`$, and derivative between two fixed positive constants. It is a degree-two Blaschke product, and each zero $`a`$ in the disk contributes $`(1-|a|^2)/|e^{iv}-a|^2`$ to the derivative. Thus the unit roots of $`G_k`$ are the $`2k-1`$ simple solutions on one circuit of $`\beta(k\theta)-\theta\in2\pi\mathbb Z`$ when $`k`$ is large. This includes one. Since $`G'_k(1)=4-2k<0`$, there is a root greater than one. Antireciprocity supplies its inverse, exhausting the degree. Dividing by $`X^{2k}`$ gives $`(X-2)+(X-1)X^{-k}+(2X-1)X^{-2k}`$, whose signs at $`2-\epsilon`$ and $`2`$ give convergence to two for every fixed $`0<\epsilon<1`$.

To check irreducibility, let $`x`$ be a root of unity of order $`q`$ among the zeros and set $`z=x^k`$. Then $`x=B(z)`$. Write $`R=A^*(z^2)A(z)^2`$, $`T=A(z^2)A^*(z)^2`$. For odd $`q`$ the squaring automorphism gives $`R=T`$. Direct multiplication gives
```math
 R-T=-2(z-1)^3(z+1)(z^2+z+1)^2 .
```
The only odd-order possibilities are $`z=1`$ or a primitive cube root. In the latter case $`x=B(z)=z^2`$, contrary to $`z=x^k`$ and $`3\mid k`$. For $`q\equiv2\bmod4`$, the automorphism of exponent $`2+q/2`$ takes $`x`$ to $`-x^2`$ and $`z`$ to $`z^2`$ since $`k`$ is even. Thus $`R=-T`$. The integral polynomial $`(R+T)/2`$ reduces modulo two to $`(z+1)^8`$. The odd-order $`z`$ must reduce to one and hence equal one: for any odd order $`e>1`$ the cofactor $`(Z^e-1)/(Z-1)`$ has odd value at one. If $`4\mid q`$, the automorphism of exponent $`1+q/2`$ fixes $`z`$ and negates $`x`$, impossible. Thus a torsion root must be $`x=B(1)=1`$. Any irreducible factor missing the expanding root would have all its roots in the closed unit disk and be cyclotomic by Kronecker's theorem. The single division by $`X-1`$ gives the irreducible Salem polynomial.

The derivative bounds give $`\kappa\le g_i\le K`$ with absolute positive constants before and after removing one. Also $`\beta(v)-2v`$ is bounded and periodic, so the ordered arguments before deletion satisfy $`(2k-1)\theta_i/(2\pi)=i+O(1)`$ after a cyclic choice of the first index. Deleting one root changes this displacement bound by $`O(1)`$ in the new normalization. Thus $`\sum_i(\epsilon_i-\overline\epsilon)^2=O(m)`$. The identity in (22) gives $`Q_{m,\le J}\le(4J/m^2)\sum_i(\epsilon_i-\overline\epsilon)^2=O(J/m)`$, and the full energy is bounded.

For a lower bound, consider each cell $`\theta=(2\pi j+v)/k`$ with $`0\le v<2\pi`$ for which $`2\pi j/k`$ is close to $`\pi`$. Its two preimages solve $`\beta(v)-v/k=2\pi j/k\bmod 2\pi`$. At level $`\pi`$ the limiting roots are $`v_1=\arccos(-1/3)`$ and $`v_2=2\pi-v_1`$, since $`B(z)=-1`$ gives $`3z^2+2z+3=0`$. Their difference is strictly less than $`\pi`$. Monotonicity and the lower derivative bound show that for a fixed neighborhood of $`\pi`$ and large $`k`$, both roots remain interior to the cell, and their difference remains bounded away from $`\pi`$ on the smaller side. Their normalized gap is $`m(v_2-v_1)/(2\pi k)`$ using the two actual cell roots, hence is bounded away from one. There are $`\gg k`$ such cells and deletion at angle zero does not affect them. Therefore $`\sum_i s_i^2\gg m`$. Every nonconstant mode has $`w_{m,l}\gg1/m`$ by (18); the mean mode vanishes. Parseval gives $`Q_m\gg1`$, and finally (17) gives the claimed two-sided bounds on $`E_m`$.

An independent reader checked the normalization of (17), the small-gap estimate, the discriminant transfer and both pure Salem constructions. The two torsion identities in the final construction were also checked by exact expansion, and exact irreducibility and real-root counts agreed in all twenty degrees $`12,24,\ldots,240`$. For comparison, numerical circular spacings at degrees $`48,240,768`$ put fractions approximately $`0.504,0.217,0.091`$ of $`Q_m`$ in the lowest four pairs of frequencies.
