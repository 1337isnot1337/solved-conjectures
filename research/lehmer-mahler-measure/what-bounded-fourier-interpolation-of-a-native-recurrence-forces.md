# What bounded Fourier interpolation of a native recurrence forces

Let $`P`$ be the minimal polynomial of a nontorsion algebraic unit $`\beta`$ of degree $`d`$. Write $`K=\mathbb Q(\beta)`$ and $`O=\mathbb Z[\beta]`$. Consider a nonzero integral recurrence $`f(j)=\mathrm{Tr}_{K/\mathbb Q}(\eta\beta^j)`$ on $`\mathbb Z`$. We compare the cost of interpolating a window of its values with the fraction of order points represented by binary sums. A bounded cost on $`2d+\lceil\epsilon d\rceil`$ sites also forces a positive lower bound for $`\ln M(P)`$ depending only on the cost and $`\epsilon>0`$. The existence of such windows uniformly in the degree remains open.

Let $`\tau_L(f;a)`$ be the infimum of total variations of complex circle measures satisfying $`f(a+j)=\int z^j\,d\mu(z)`$ for $`0\le j<L`$. Modulating a measure by a character preserves its variation, so this convention also measures the cost of interpolating the exponents in $`[a,a+L-1]`$. By Hahn–Banach and the Riesz representation theorem, $`\tau_L(f;a)`$ is the supremum of $`|\sum c_jf(a+j)|`$ over polynomials $`\sum_{j=0}^{L-1}c_jz^j`$ of circle supremum norm at most one. The functional is complex-linear in the test coefficients, and its representing measure may be complex.

Let $`A_N`$ be the $`d`$ by $`N`$ integer matrix of coordinates of $`1,\beta,\ldots,\beta^{N-1}`$ in the power basis. For $`N\ge d`$ write $`D_{N-d}=\det(A_NA_N^*)`$, where $`D_0=1`$. By complementary primitive minors this is also the Gram determinant of the first $`N-d`$ coefficient shifts of $`P`$. For every $`N\ge d`$ and every $`a\in\mathbb Z`$,
```math
 \tau_{N+d-1}(f;a)\ge\sqrt{\frac dN}\,
 \big|N_{K/\mathbb Q}(e)\big|^{1/d}D_{N-d}^{1/(2d)},
 \qquad e=P'(\beta)\eta\in O.                                      \tag{1}
```

**Integrality.** The sequence is integral precisely when $`\eta`$ belongs to the trace dual of $`O`$. Its first $`d`$ values test a basis, and all negative powers also belong to $`O`$. The dual is $`P'(\beta)^{-1}O`$. Indeed, Lagrange interpolation gives $`\sum_{P(z)=0}z^j/P'(z)`$ as the top power-basis coefficient of $`T^j`$ modulo $`P`$. For $`0\le j<d`$ this coefficient is zero except for a final one, and for every $`j\ge0`$ it is integral by monic division. The matrix $`\big(\mathrm{Tr}(\beta^{i+j}/P'(\beta))\big)_{0\le i,j<d}`$ is therefore integral and anti-triangular with determinant $`\pm1`$, giving the asserted basis of the dual. Every bilateral integral solution of $`P(S)f=0`$, where $`S`$ is the forward shift, arises by matching the first $`d`$ entries and propagating in both directions. A nonzero solution has minimal annihilator $`P`$ by irreducibility.

**Hankel volume.** Form the $`N`$ by $`d`$ matrix $`H=(f(a+i+j))_{0\le i<N,\,0\le j<d}`$, and denote its first $`d`$ rows by $`K_0`$. Expanding in the power basis gives $`H=A_N^\top K_0`$. Let $`Z_{ij}=z_i^j`$ for the roots $`z_i`$ of $`P`$ and $`0\le j<d`$, and let $`v_i`$ be the corresponding conjugates of $`\beta^a\eta`$. Then $`K_0=Z^\top\mathrm{diag}(v_i)Z`$, with ordinary transpose. Since $`|\det Z|^2=|\mathrm{disc}(P)|=|N_{K/\mathbb Q}(P'(\beta))|`$ and $`|N_{K/\mathbb Q}(\beta)|=1`$, we have $`|\det K_0|=|N_{K/\mathbb Q}(e)|`$, a positive integer independent of $`a`$. In particular,
```math
 \sqrt{\det(H^*H)}=|\det K_0|\sqrt{\det(A_NA_N^*)}
                  =|N_{K/\mathbb Q}(e)|\sqrt{D_{N-d}}.
```
Put $`w_n(z)=(1,z,\ldots,z^{n-1})^\top`$. The interpolation identity $`H=\int w_N(z)w_d(z)^\top\,d\mu(z)`$ shows that the sum of its singular values is at most $`\sqrt{Nd}\,\|\mu\|`$. Indeed the nuclear norm of each rank-one integrand is $`\sqrt{Nd}`$, since $`w_d(z)^\top`$ is the adjoint of $`\overline{w_d(z)}`$. Taking the geometric mean of the $`d`$ singular values and then the infimum over $`\mu`$ proves (1). A polynomial filter multiplies $`e`$ by its value at $`\beta`$. Dividing by common content while retaining a nonzero integral sequence still leaves a nonzero numerator in $`O`$, with absolute norm at least one.

## Comparison with the one-band occupancy criterion

Let $`S_m`$ be the set of native binary sums $`\sum_{j=0}^{m-1}b_j\beta^j`$, with $`b_j\in\{0,1\}`$, and let $`K_m`$ count the order points in their convex hull in power-basis coordinates. At $`N=2d`$, the occupancy estimate $`K_{2d}/|S_{2d}|\le\sqrt{D_d}`$ and (1) show that one nonzero native window of length $`3d-1`$ with $`\tau_{3d-1}\le M`$ gives $`K_{2d}/|S_{2d}|\le(\sqrt2 M)^d`$. Thus a uniform $`M`$ for these witnesses throughout any fixed positive logarithmic Mahler measure interval of power-stable units would imply Lehmer's conjecture. Power stability means that each positive power generates $`K`$. Taking $`N=d+\lceil\epsilon d\rceil`$ instead suffices for any fixed $`0<\epsilon\le1`$, by the occupancy criterion at that shorter width. [The one-band criterion and shorter widths](how-binary-occupancy-in-one-interval-controls-mahler-measure.md#congruences-between-powers-and-their-binary-zonotopes).

For $`L\ge d`$ the lattice of length-$`L`$ integral native windows is $`A_L^\top\mathbb Z^d`$, since any $`d`$ integer initial values are possible. Its covolume in its real span is $`\sqrt{D_{L-d}}`$. Minkowski's theorem gives a nonzero window $`v`$ with Euclidean norm at most $`\sqrt d\,D_{L-d}^{1/(2d)}`$. In orthonormal coordinates the ball of radius $`\sqrt d`$ contains a cube of volume $`2^d`$. Interpolation costs at most $`\|v\|_2`$, since the density $`\sum_j v_jz^{-j}`$ against normalized Haar measure represents the data. If $`K_{2d}/|S_{2d}|\le e^{Cd}`$, then $`\sqrt{D_d}\le K_{2d}\le e^{Cd}4^d`$. Fischer's determinant inequality on successive shift blocks gives $`D_{2d-1}\le D_dD_{d-1}\le D_d^2`$, since the final monic coefficient makes every successive squared orthogonal distance at least one. Thus occupancy gives a nonzero $`3d-1`$ site window of norm at most $`16e^{2C}\sqrt d`$. This comparison retains a square-root degree loss.

Along a hypothetical family of power-stable units with $`\ln M(\beta)=H_0\to0`$, the Frobenius resultant argument selects a power in any prescribed fixed positive interval such that $`\ln D_d\ge(sd/2)\ln2`$, where $`s\ln2=\ln(1/H_0)+O(1)`$ with an interval-dependent constant. At that power every nonzero native window of length $`3d-1`$ has norm at least $`|N_{K/\mathbb Q}(e)|^{1/d}2^{s/4}/\sqrt2`$ by (1), uniformly over starting sites. For $`1\le k\le d`$, monotonicity of the successive Gram prediction ratios gives $`D_k\ge D_d^{k/d}`$. The divergence thus persists for windows at every fixed scale $`(2+\epsilon)d`$ with $`\epsilon>0`$. The chosen power is the same for every native recurrence. [Frobenius determinant estimates](how-binary-occupancy-in-one-interval-controls-mahler-measure.md#congruences-between-powers-and-their-binary-zonotopes).

The interval periodicity theorem excludes all active nontorsion recurrences once the ratio of the window length to $`d`$ exceeds a constant depending only on the norm bound. At width $`d`$, starting at zero, the element $`\eta=1/P'(\beta)`$ instead gives one terminal impulse, of norm one. [Periodicity of an active recurrence](how-many-integer-toeplitz-prefixes-can-encode-a-binary-endpoint.md#a-finite-test-for-periodicity-of-an-active-recurrence).

## A bounded multiple from one window

Fix $`M\ge1`$ and $`\epsilon>0`$. Suppose a nonzero integral native recurrence interpolates with norm at most $`M`$ on $`L=2d+\lceil\epsilon d\rceil`$ consecutive sites. Then $`P`$ has a nonzero integer polynomial multiple $`Q`$ of degree at most $`d+\lceil\epsilon d\rceil`$ with at most $`J(M,\epsilon)`$ nonzero coefficients and bounded coefficient length $`\ell(Q)=\sum_j|q_j|\le C(M,\epsilon)`$. The constants are independent of the degree, the coefficients of $`P`$ and the number of expanding roots.

Take an odd subwindow of length $`L'\ge L-1`$ and translate it to its center. Its record is a signed sum of at most $`s=\max(1,\lceil F(M)\rceil)`$ arithmetic-coset indicators, allowing singletons and repetitions. Put $`t=\epsilon d/(4s)`$. For every periodic term of period $`q\le t`$, use a filter factor $`S^q-1`$. Their product $`R`$ has degree $`b\le st\le\epsilon d/4`$ and coefficient length at most $`2^s`$. Since $`P`$ is irreducible and nontorsion, it is coprime to $`R`$ and $`g=R(S)f`$ retains minimal annihilator $`P`$. The filter retains $`L'-b`$ consecutive sites and annihilates every short period there. Each remaining term meets at most $`1+L'/t`$ original sites, and each hit contributes to at most $`2^s`$ retained sites. The filtered record therefore has at most
```math
 u=\left\lceil 2^s s\left(1+\frac{4s(3+\epsilon)}{\epsilon}\right)\right\rceil
```
nonzero sites, each of modulus at most $`2^sM`$. This includes the empty filter and $`t<1`$. [Arithmetic-coset extension on a finite interval](how-many-integer-toeplitz-prefixes-can-encode-a-binary-endpoint.md#an-extension-bound-for-integer-fourier-coefficients-on-an-interval).

Translate the retained window to start at zero and set $`N=L'-b-d+1`$. Then $`N\ge d+3\epsilon d/4`$ and $`N-1\le d+\lceil\epsilon d\rceil`$. The $`d`$ by $`N`$ Hankel matrix $`E_{ij}=g(i+j)`$ has entries supported on at most $`u`$ antidiagonals indexed by a set $`T`$. Its rational kernel consists precisely of coefficient vectors of multiples of $`P`$ of degree below $`N`$. Indeed, $`d`$ successive zero values of $`Q(S)g`$ imply that the whole sequence vanishes by forward and backward propagation, and $`P`$ is the minimal annihilator of $`g`$. In particular $`T`$ is nonempty.

Choose $`t_0\in T`$ and put $`U=T-t_0`$. The sumset $`kU`$ has size at most $`(k+1)^u`$ by counting multiplicities, with $`0U=\{0\}`$. Choose an integer $`K`$ such that $`(1+\epsilon/2)^K>(K+1)^u`$. There is a $`k<K`$ such that $`B=kU`$ satisfies $`|B+T|\le(1+\epsilon/2)|B|`$; otherwise successive growth would contradict the size bound. Also $`|B|\le J=(K+1)^u`$. For the columns indexed by $`(a-B)\cap[0,N-1]`$, the possible occupied rows lie in $`(T+B-a)\cap[0,d-1]`$. Summing these two sizes over integer translates $`a`$ gives $`N|B|`$ and $`d|T+B|`$, respectively. Since $`N|B|>d|T+B|`$, some translate has more columns than possible occupied rows.

Among those at most $`J`$ columns, choose a minimally dependent subcollection of size $`h+1`$. When $`h\ge1`$, its rank is attained on $`h`$ rows, whose signed maximal minors give a nonzero integer kernel vector. Each coefficient is at most $`(2^sM\sqrt J)^h`$ by Hadamard's inequality. A zero column instead gives a unit vector. Thus the nonzero multiple $`Q`$ obtained from this vector satisfies $`\ell(Q)\le J\max(1,2^sM\sqrt J)^J`$.

**Individual Mahler measure bound.** The coefficient-correlation estimate gives
```math
 \ln M(P)\ge\frac{d}{64\deg Q}
       \left(\frac{\max_j |q_j|}{\sum_j |q_j|}\right)^2
       \ge \frac{1}{64(2+\epsilon)J^2}.
```
Here $`\deg Q\le(2+\epsilon)d`$ and the multiple has at most $`J`$ terms. This bound applies directly to the individual polynomial without selecting powers or fixing a height interval. The constants are ineffective in $`M`$ through $`F(M)`$. The earlier coefficient-correlation criterion also allows complex multiples of arbitrary scale. Its scale-invariant ratio is bounded above by the squared coefficient length of this integral $`Q`$, since $`\sum_j|q_j|^2\ge1`$. The construction here uses the integral native interpolation hypothesis to produce $`Q`$. [Coefficient-correlation estimate, equation (1)](a-coefficient-correlation-bound-for-every-multiple-of-a-small-measure-factor.md).

## When the recurrence retains a scalar orbit modulo a prime

If $`f(a+j)\equiv c x^j\pmod p`$ for $`0\le j<L`$, with $`c\ne0`$ in $`\mathbb F_p`$ and the multiplicative order of $`x`$ at least $`L`$, these $`L`$ integers are distinct. Hence $`\tau_L(f;a)\ge\max_j|f(a+j)|\ge(L-1)/2`$. Dividing common content prime to $`p`$ only changes the nonzero scalar. An unrestricted native witness may have a different reduction.

There is a stronger same-prime divisibility on a window of at least $`2d-1`$ sites, valid at every order. If $`f(a+j)\equiv c x^j\pmod p`$ on its first $`2d-1`$ sites, subtract $`x^j`$ times the first column of $`K_0`$ from column $`j`$ for each $`1\le j<d`$, using an integer representative of $`x`$. Each of the resulting $`d-1`$ columns is divisible by $`p`$, so $`p^{d-1}\mid\det K_0`$, including at ramified primes. More generally, rank $`r`$ modulo $`p`$ forces $`p^{d-r}\mid\det K_0`$ by column reduction. Thus (1) gives
```math
 \tau_{N+d-1}(f;a)\ge p^{1-1/d}\sqrt{\frac dN}\,D_{N-d}^{1/(2d)}.
```
Dividing all observed values by $`p`$ divides the interpolation norm by $`p`$, leaving the factor $`p^{-1/d}`$. The divided values can be nonintegral, in which case the integral interval theorem does not apply.
