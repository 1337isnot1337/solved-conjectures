# How fast centered binary returns fall at multiples of the original width

At an odd prime $`p`$ put $`Q=\ln p`$ and $`n=\lceil\log_2p\rceil`$. For the endpoint of independent fair bits at the first $`j`$ powers of $`x\in\mathbb F_p^\times`$, let $`u_j`$ be the probability that two independent words agree, and set $`v_j=u_j-1/p`$. There are absolute constants $`c,C>0`$ such that, for all sufficiently large primes, every multiplier of order $`q>\sqrt p`$ and every integer $`k\ge2`$,
```math
                v_{kn}\le C v_n
             \exp\!\left[-\frac{c\sqrt k}{(\ln(2k))^{3/2}}\right].       \tag{1}
```
In particular $`v_{kn}\ll_A k^{-A}v_n`$ for every fixed $`A>0`$. The positive sum of the odd multiples is comparable to its first term. This controls the undamped physical scattering measurement on the original $`n+1`$ angular samples, including when the word collision probability is close to stationarity.

Use centered representatives $`y_j(h)=([h x^i]_p/p)_{0\le i\lt j}`$ for the phases of a frequency $`h`$. The scaled tape lattice and transmission are
```math
 \Lambda_j=\mathbb Z^j+p^{-1}(1,x,\ldots,x^{j-1})\mathbb Z,\qquad
 F_j(h)=\prod_{i=0}^{j-1}\cos^2(\pi h x^i/p).
```
Any integer representatives of the powers give the same lattice. Each lattice point of norm below $`1/2`$ is centered and determines one frequency uniquely. By Fourier inversion $`pv_j=\sum_{h\ne0}F_j(h)`$. Since $`F_{a+b}(h)=F_a(h)F_b(x^ah)`$, the centered returns are nonnegative and decreasing.

## Counting short tapes with independent windows

Choose $`3\le d\le\lfloor n/8\rfloor`$, put $`m=n+d-1`$, and fix $`b=1/8`$. Use just the radius $`s=\eta/\sqrt d`$, where $`\eta>0`$ is a sufficiently small absolute constant. Suppose some nonzero $`m`$-tape of norm at most $`s`$ has $`d`$ independent consecutive $`n`$-windows. Each is a length-$`n`$ lattice vector of norm at most $`s`$. In their $`d`$-dimensional span $`W`$, the lattice $`\Gamma=\Lambda_n\cap W`$ has covering radius at most $`\rho=\sqrt d\,s/2`$. Indeed, write any point in this basis of short windows. Round each coefficient independently to a neighboring integer with the correct mean. The mean squared error of the rounded vector is at most a quarter of the sum of the squared window norms.

In each coset of $`\Gamma`$ in $`\Lambda_n`$ meeting the radius-$`s`$ ball, subtract a representative in that ball. Its inner count is at most $`|\Gamma\cap B(2s)|`$, where $`B(t)`$ is the Euclidean ball about zero. Adding $`\Gamma\cap B(b-s)`$ to the representative gives points in the outer radius-$`b`$ ball in the same coset. Voronoi cells centered in $`B(2s)`$ lie in $`B(2s+\rho)`$, and the cells centered in $`B(b-s)`$ cover $`B(b-s-\rho)`$ in $`W`$. Their equal volumes give
```math
 \frac{|\Gamma\cap B(b-s)|}{|\Gamma\cap B(2s)|}
       \ge\left(\frac{b-s-\rho}{2s+\rho}\right)^d\ge e^{16d}.           \tag{2}
```
The last bound fixes $`\eta`$ once. It also excludes the independent case at $`d=\lfloor n/8\rfloor`$ once $`n`$ is sufficiently large: the entire outer ball has at most $`p\le2^n`$ points.

The same $`W`$ works for every coset at the chosen radius. On the outer ball $`F_n`$ is bounded below by an absolute positive constant since $`-2\ln\cos(\pi t)\ll t^2`$ for $`|t|\le b`$. The nonzero inner tape gives $`pv_n\gg1`$, so the origin is absorbed when bounding the outer count. Taking the first $`n`$ coordinates injects the short $`m`$-tapes into the inner ball. By (2) there are $`O(e^{-16d}pv_n)`$ nonzero frequencies with $`\|y_m(h)\|_2\le s`$. On the rest, retain one factor $`F_m(h)\le F_n(h)`$ and use $`F_m(h)\le e^{-\pi^2s^2}`$ on the remaining copies, since $`-2\ln\cos(\pi t)\ge\pi^2t^2`$.

For $`r=\lfloor kn/m\rfloor\gg k`$, discard the incomplete block and apply Hölder over the $`r`$ complete $`m`$-blocks. Each block dilation permutes the nonzero frequencies. Hence $`pv_{kn}\le\sum_{h\ne0}F_m(h)^r`$. The two parts of this sum give
```math
                    v_{kn}\ll v_n(e^{-16d}+e^{-c k/d}).                 \tag{3}
```

## Gluing dependent windows

Suppose every nonzero $`m`$-tape of norm at most $`s`$ has dependent $`n`$-windows. Trim the zero end coefficients of a rational dependence between its $`d`$ windows. This gives an invertible recurrence of order $`1\le g\lt d`$ on $`n+g`$ consecutive centered sites. Its order is positive because the tape has no zero entries. Extend these sites in both directions by the recurrence. The extension generates under shifts a cyclic rational space of dimension $`1\le t\le g`$ with primitive integral characteristic polynomial $`D`$, scaled from the monic rational one. Its first $`t`$ shifts form a basis, and any $`t`$ consecutive evaluations determine a vector in the space.

Consider any such extension on $`M\ge2t`$ observed sites of total norm at most $`s`$. Multiply the tape by $`p`$ and form the square matrix $`U`$ of the initial $`t`$-windows of its first $`t`$ shifts. Take the same windows $`V`$ advanced by $`L=M-2t+1`$. The matrix $`U`$ is nonsingular. All columns reduce modulo $`p`$ to one line. Each coefficient of $`\det(YU-V)`$ is divisible by $`p^{t-1}`$, since it is a sum of determinants of integral columns on that line modulo $`p`$. Over the rationals the pencil determinant is proportional to the characteristic polynomial of the $`L`$th power of the shift. Its primitive part is, up to sign, $`\mathrm{Res}_T(D(T),T^L-Y)`$. Indeed, in every prime characteristic the nonzero reduction of $`D`$ cannot vanish on any root of the monic polynomial $`T^L-Y`$ over the rational function field in $`Y`$. The root product gives Mahler measure $`M(D)^L`$, including the leading coefficient to power $`L`$. Every pencil column has norm at most $`2ps`$ on $`|Y|=1`$. Hence
```math
                    M(D)^{M-2t+1}\le p(2s)^t.                           \tag{4}
```
On the initial trimmed window $`M=n+g`$ we have $`L\ge n-t+1`$. Thus $`M(D)\ge2`$ would give $`M(D)^L\ge2p\,2^{-t}`$, impossible by (4). Its leading and constant coefficients are units. Since $`D`$ annihilates the observed sequence, $`D(x)=0\bmod p`$. An irreducible marked factor $`P`$ can be taken monic, with $`M(P)\lt2`$ and $`\deg P\lt d`$. The list is finite for fixed $`d`$ because $`\|P\|_1\le2^{\deg P} M(P)`$. A cyclotomic factor $`\Phi_j`$ would have $`q\mid j`$, hence $`\deg\Phi_j\ge\varphi(q)`$. Here $`\varphi(q)\ge\sqrt{q/2}>n`$ at sufficiently large high-order primes. For $`d=3`$ the only possible marked factors are $`T^2-T-1`$ and $`T^2+T-1`$. [End-window determinant for common recurrences](counting-nearly-lossless-affine-channels-at-a-fixed-transmission-level.md#bounding-the-count-and-the-measure-by-one-determinant)

Take $`T=\lceil C_0 n(\ln(2d))^3\rceil`$ for a sufficiently large absolute $`C_0`$. If a nonzero $`T`$-tape had norm at most $`s`$, every $`m`$-slice would satisfy the preceding dependence condition. Its trimmed interval omits at most $`d-1`$ entries in total. The bilateral extensions of adjacent slices agree on at least $`n-d`$ consecutive entries, more than $`2d`$. Their difference obeys the product of their invertible recurrences, of order at most $`2(d-1)`$. Agreement on the overlap forces equality everywhere. The intervals together cover at least $`T-2d`$ consecutive entries of the original tape. Thus one extension, with the same minimal $`D`$ from any slice, agrees throughout this long middle interval.

The marked factor is a nontorsion algebraic unit of degree below $`d`$. Dobrowolski's bound, with the finitely many small degrees absorbed in the constant, gives $`\ln M(D)\gg(\ln(2d))^{-3}`$. But (4) on the long interval gives $`(T-4d)\ln M(D)\le Q`$, contrary to the choice of $`C_0`$. For fixed $`d`$, positivity of the minimum over the finite noncyclotomic list suffices here. [Dobrowolski's lower bound](https://doi.org/10.4064/aa-34-4-391-401)

Consequently $`F_T(h)\le e^{-\pi^2s^2}`$ for every nonzero frequency. Retain the first $`n`$ sites and apply this contraction to each whole subsequent $`T`$-block. An incomplete block changes the bound by at most an absolute factor. This yields
```math
                  v_{kn}\ll v_n\exp\!\left[
                            -\frac{c k}{d(\ln(2d))^3}\right].           \tag{5}
```
Choose $`d`$ to be $`\lfloor\sqrt k/(\ln(2k))^{3/2}\rfloor`$ clipped to $`[3,\lfloor n/8\rfloor]`$. For bounded $`k`$ monotonicity suffices. If the upper cap is inactive and $`k`$ is large, all the exponents in (3) and (5) are at least a constant times $`\sqrt k/(\ln(2k))^{3/2}`$. At the upper cap (2) excludes the independent case, and taking a smaller $`d`$ only strengthens (5). This proves (1). For the finitely many smaller primes, $`\max_{h\ne0}F_n(h)\lt1`$ at each mark, so (1) extends after adjusting the absolute constant over that finite set.

The proof also covers $`\varphi(q)\ge(2+\epsilon)Q/\ln Q`$ for each fixed $`\epsilon>0`$ once $`p`$ is sufficiently large in terms of $`\epsilon`$. Lower the upper cap on $`d`$ to $`\min(\lfloor n/8\rfloor,\varphi(q))`$. Cyclotomic factors of degree below $`d`$ remain excluded. If the new cap $`d=\varphi(q)`$ is active, a nonzero $`d`$-square minor of the independent centered windows is an integer multiple of $`1/p`$: multiply the columns by $`p`$ and use the common modular line. Hadamard would give $`1\le p s^d`$. But $`d(\tfrac12\ln d-\ln\eta)>Q`$ at that cap by the totient hypothesis. Hence only (5) is needed there as well.

## The undamped scattering measurement

The physical first-return scattering entry $`S_{00}`$ determines $`U(z)=1/(1-z S_{00}(z))=\sum_{j\ge0}u_jz^j`$. Subtract the known stationary pole to obtain $`V(z)=U(z)-1/[p(1-z)]`$. Its coefficients are $`v_j`$ and its series converges absolutely on the circle at each prime by contraction on nonzero frequencies. Put $`\theta_j=\pi j/n`$ and give the two endpoints of the angular grid half weight, indicated by a prime on the sum. Finite cosine orthogonality gives
```math
 v_n\le
 \frac1n\sum_{j=0}^{n}{}'(-1)^j\,\Re V(e^{i\theta_j})
       =\sum_{\ell\ge0}v_{(2\ell+1)n}
       \ll v_n .                                                        \tag{6}
```
The upper bound follows by summing (1). The value at zero angle is the continuous value after pole subtraction. Adding $`1/p`$ makes the result comparable to the unconditional binary collision probability $`u_n`$. Thus a uniform power saving in this measured sum with its stationary floor is equivalent to one for the original binary word. The remaining question is that saving at the first block. [Physical scattering and the first-return resolvent](what-the-physical-first-return-channel-remembers-at-long-times.md#the-elastic-phase-and-the-delay-at-the-physical-input)
