# How much the large Fourier frequencies expand under addition

Let $`p`$ be an odd prime, $`Q=\ln p`$, $`n=\lceil\log_2 p\rceil`$, and let $`x\in\mathbb F_p^\times`$. At a frequency $`h`$ the squared Fourier weight of the binary word is
```math
 F_n(h)=\prod_{i=0}^{n-1}\cos^2(\pi h x^i/p).
```
Suppose $`x`$ is a root modulo $`p`$ of a monic irreducible unit polynomial $`P`$ of degree $`d`$ and logarithmic Mahler measure $`H`$. Consider any sequence with $`p,d\to\infty`$, $`H`$ bounded and $`d^{3/2}\ln(2d)=o(Q)`$. This includes $`d\le\sqrt Q`$. All estimates apply at every such reduction, including primes dividing the discriminant. At the threshold of the positive Abel trace at $`3/4`$, every nonempty set $`A`$ of frequencies satisfying $`F_n(h)>(3/4)^n/2`$ on $`A`$ obeys
```math
 \frac1d\ln\frac{|A+A|}{|A|}
 \ \ge\ \frac{\ln |A|}{Q}\ln2-h_2(3/4)-o(1),                         \tag{1}
```
where $`h_2(t)=-t\ln t-(1-t)\ln(1-t)`$, extended continuously to the endpoints. For $`|A|=p^{1-o(1)}`$ the lower bound tends to $`\ln2-h_2(3/4)=0.130812\ldots`$. The degree is the correct scale for a bound uniform over subsets when $`H\to0`$, as the geometric digit box below shows. [The finite Abel trace and its frequency threshold](one-positive-abel-trace-at-three-quarters-detects-slow-binary-subset-sums.md)

## Cutting the phase coordinates into semicircles

More generally assume $`d\le n`$ and that the cosine average on $`A`$ satisfies
```math
 \frac1{n|A|}\sum_{h\in A}\sum_{i\lt n}\cos(2\pi hx^i/p)\ge z,\qquad 0\le z\le1 .
```
Write $`z_0=\max(0,z-d/n)`$, $`h_0=h_2((1+z_0)/2)`$. There is an integer box with side length at most $`S`$, where one can take $`S=C d^2 e^{2H}\|P\|_1 p^{1/d}`$ for an absolute $`C`$. The resulting finite inequality is
```math
 \ln\frac{|A+A|}{|A|}
 \ \ge\ \frac{\ln2}{\ln S}\big(\ln|A|-d h_0-d\ln2\big)-d h_0 .        \tag{2}
```

Let $`X`$ be uniform on $`A`$ and $`b_i=|\mathbb E e^{2\pi i Xx^i/p}|`$. These numbers have average at least $`z`$. Some complete block of $`d`$ consecutive sites has average at least $`z_0`$, by partitioning into disjoint blocks and dropping a remainder of fewer than $`d`$ sites. For a circle variable $`Y`$ and $`b=|\mathbb E e^{2\pi iY}|`$, there is a partition into two half-open semicircles whose probabilities differ by at least $`b`$. Indeed $`g(t)=\mathbb E\,\mathrm{sgn}\cos(2\pi(Y-t))`$ has first Fourier coefficient of modulus $`2b/\pi`$. Since $`g`$ is real, this coefficient has modulus at most $`\|g\|_\infty\int_0^1|\cos(2\pi t)|\,dt=2\|g\|_\infty/\pi`$. For the finite distributions here we may choose endpoints away from all atoms.

Make this choice on each site of the selected block. By entropy subadditivity and concavity, the joint partition has Shannon entropy at most $`\sum_i h_2((1+b_i)/2)\le d h_0`$. One cell contains a subset $`A'`$ of size at least $`|A|e^{-d h_0}`$. In each of its chosen semicircles lift the phases to a real interval of length $`1/2`$ inside $`[-1,1]`$. Two pairs from $`A'`$ have the same modular sum if and only if their lifted vectors have the same sum. A modular equality makes the difference at each coordinate an integer strictly between $`-1`$ and $`1`$. Conversely agreement at the first site detects the modular pair sum because $`x\ne0`$.

## An integer box for the lifted vectors

Let $`\alpha`$ be a root of $`P`$, $`K=\mathbb Q(\alpha)`$, $`O=\mathbb Z[\alpha]`$ and $`I=\ker(O\to\mathbb F_p,\alpha\mapsto x)`$. Use the trace pairing, writing $`I^\vee=\{t\in K:\mathrm{Tr}(tI)\subseteq\mathbb Z\}`$. If the block starts at $`a`$, its lifted coordinates $`y_i`$, $`0\le i<d`$, have the form $`y_i=\mathrm{Tr}(t\alpha^i)`$ for a unique $`t\in K`$, since the coordinates are rational and the trace pairing of the power basis is nonsingular. Modulo one they agree with $`hx^a x^i/p`$, so $`t\in I^\vee`$.

Write $`R_\sigma=\max(1,|\sigma\alpha|)`$, counting both members of every complex pair. Lagrange interpolation in the power basis gives
```math
 |\sigma(P'(\alpha)t)|\le d\|P\|_1 R_\sigma^{d}.
```
Indeed $`\sigma(P'(\alpha)t)`$ is the pairing of $`(y_0,\ldots,y_{d-1})`$ with the coefficient vector of $`P(T)/(T-\sigma\alpha)`$. Each coefficient is a sum of coefficients of $`P`$ times powers of $`\sigma\alpha`$ of exponent below $`d`$.

In the usual real and complex embedding coordinates the covolume of $`I/P'(\alpha)`$ is $`2^{-r_2}p/\sqrt{|\mathrm{disc}\,P|}`$, where $`r_2`$ counts complex pairs. This follows from $`[O:I]=p`$, the discriminant of the power basis, and $`|N(P'(\alpha))|=|\mathrm{disc}\,P|`$. Minkowski's theorem on the product of intervals and complex disks supplies a nonzero $`v\in I/P'(\alpha)`$ with
```math
 |\sigma v|\le C p^{1/d}e^{2H}R_\sigma^{-2d}\quad\text{for all }\sigma .
```
The product of these radii, with both complex embeddings counted, is $`C^d p`$ since $`\prod_\sigma R_\sigma=e^H`$. The elements $`v,\alpha v,\ldots,\alpha^{d-1}v`$ are independent and lie in $`I/P'(\alpha)`$. Pairing them with $`P'(\alpha)t`$ gives integer coordinates of absolute value at most $`C d^2\|P\|_1 p^{1/d}e^{2H}`$. The map is injective and additive by nondegeneracy of the trace, so increasing the absolute constant gives the claimed side bound $`S`$ for $`A'`$ and preserves all its pair-sum equalities.

For a finite subset of an integer box, compress each coordinate fiber to the interval beginning at zero of the same size. This cannot increase the size of its sumset with itself. On a fixed output fiber, two nonempty input fibers of sizes $`u,v`$ contributed at least $`u+v-1`$ sums before compression, and their compressed sums are nested initial intervals. Earlier compressions are preserved by the nesting of fibers along a compressed coordinate. The final set $`U`$ is a downset with $`|U|=|A'|`$. For each $`w\in U`$ and $`J\subseteq\{i:w_i>0\}`$, the point $`2w-1_J`$ belongs to $`U+U`$. Rounding each coordinate upwards after division by two recovers $`w`$, and parity recovers $`J`$. For $`w`$ uniform on $`U`$, it follows that
```math
 \frac{|U+U|}{|U|}\ge 2^{\mathbb E|\mathrm{supp}(w)|},\qquad
 \ln|U|\le d\ln2+\mathbb E|\mathrm{supp}(w)|\ln S .
```
The entropy inequality specifies the support first and then its nonzero entries. Combining the two estimates with the retained cell size proves (2).

For bounded $`H`$ one has $`\ln\|P\|_1\ll\sqrt d\,\ln(2d)`$, with the constant depending only on the bound on $`H`$. Reflect exterior roots through the unit circle, obtaining $`w_i`$ in the closed disk. The reflected-discriminant inequality with $`\tau=e^{-1/d}`$ bounds $`\sum_{k\ge1}\tau^k|\sum_i w_i^k|^2/k`$ by $`O(d\ln(2d)+dH)`$. Its proof uses $`|\mathrm{disc}\,P|\ge1`$. On the circle, $`|P(e^{it})|=e^H\prod_i|1-e^{-it}w_i|`$. Replacing each $`w_i`$ by $`\tau w_i`$ costs at most $`d\ln(2/(1+\tau))=O(1)`$ in the upper logarithmic bound. Expand the smoothed logarithm and apply Cauchy–Schwarz with $`\sum_{k\ge1}\tau^k/k\ll\ln(2d)`$. Each coefficient is bounded by the circle supremum, which proves the claim. [Reflected-discriminant estimate in the proof of (6)](recovering-a-common-integer-recurrence-from-one-narrow-orbit.md)

Under the hypotheses of (1) this gives $`\ln S=(1+o(1))Q/d`$. The arithmetic-geometric mean inequality gives a cosine average at least $`(3/2)2^{-1/n}-1=1/2-o(1)`$ at each frequency passing the product threshold. Substituting in (2) proves (1).

## Energy and Shannon entropy

Fix $`\gamma>h_2(3/4)/\ln2`$ and assume $`|A|\ge p^\gamma`$ inside the product threshold of (1). There is a $`c_\gamma>0`$ such that for all sufficiently large parameters in that theorem
```math
 E_+(A)\le e^{-c_\gamma d}|A|^3,\qquad
 \mathrm H(X+X')-\mathrm H(X)\ge c_\gamma d .                            \tag{3}
```
Here $`E_+(A)`$ counts ordered equal pair sums, $`X,X'`$ are independent and uniform on $`A`$, and entropy is in nats. If $`E_+(A)=|A|^3/K_0`$, the polynomial Balog–Szemerédi–Gowers theorem in any abelian group gives $`A_0\subseteq A`$ of size at least $`(2K_0)^{-C}|A|`$ and doubling at most $`(2K_0)^C`$, for an absolute $`C`$. If $`\ln(2K_0)\le c d`$, this subset has size $`p^{\gamma-o(1)}`$ or larger and still satisfies the same pointwise threshold. For sufficiently small $`c=c(\gamma)`$, (1) contradicts its doubling upper bound. Finally the collision probability of $`X+X'`$ is $`E_+(A)/|A|^4`$, whose negative logarithm is at most its Shannon entropy. [Green and Tao, Theorem 1.6](https://arxiv.org/pdf/math/0701585#page=2)

## A matching box using the original powers

Let $`0<\delta\le1/16`$ and $`n\ge d`$. Put $`L=\lfloor c\delta\,p^{1/d}e^{-(n+d)H/d}/d^2\rfloor`$ with an absolute $`c>0`$. Whenever $`L\ge2`$ there is a nonzero $`h\in\mathbb F_p`$ for which
```math
 B=\left\{h\sum_{j\lt d}c_jx^j:\ 0\le c_j\lt L\right\},\qquad
 |B|=L^d,\qquad |B+B|=(2L-1)^d .                                    \tag{4}
```
Every $`b\in B`$ has $`\|b x^i/p\|_{\mathbb R/\mathbb Z}\le\delta`$ simultaneously for $`0\le i<n`$, and therefore $`F_n(b)\ge\cos^{2n}(\pi\delta)>(3/4)^n/2`$.

The trace dual $`I^\vee`$ has covolume $`2^{-r_2}/(p\sqrt{|\mathrm{disc}\,P|})`$, since $`O^\vee=O/P'(\alpha)`$ and $`[I^\vee:O^\vee]=p`$. Apply Minkowski's theorem again to obtain $`0\ne w\in I^\vee`$ with $`|\sigma w|\le C p^{-1/d}e^{(n+d)H/d}R_\sigma^{-(n+d)}`$. The map $`u\mapsto\mathrm{Tr}(wu)\bmod1`$ on $`O`$ factors through $`O/I=\mathbb F_p`$, so equals $`h\,u(x)/p\bmod1`$ on any polynomial representative. For $`b`$ in (4), all ordinary traces $`\mathrm{Tr}(w\alpha^i\sum_j c_j\alpha^j)`$ have magnitude at most $`\delta`$ by the embedding bounds. If two words give the same $`b`$, the differences of their first $`d`$ traces are integers of magnitude at most $`2\delta<1`$ and hence zero. The power basis and $`w\ne0`$ then give identical words. This injectivity also proves $`h\ne0`$. The same argument with digits through $`2L-2`$ works because differences of the first $`d`$ traces have magnitude at most $`4\delta<1`$. Every such digit vector is the sum of two original ones, proving the exact sumset size.

In particular, if $`H\to0`$ under (1) and $`\ln(1/\delta)=o(Q/d)`$, then $`\ln L=(1+o(1))Q/d`$. One may let $`\delta\to0`$. The box has $`p^{1-o(1)}`$ frequencies, and $`\ln(|B+B|/|B|)=(\ln2+o(1))d`$. This attains the leading constant in (2) for $`z=\cos(2\pi\delta)\to1`$. Addition on the box also preserves the distribution of the sum of two independent uniform digit vectors. In one coordinate the triangular sum has probabilities $`k/L^2`$ twice for $`1\le k<L`$, and $`1/L`$ once. Its Shannon entropy exceeds $`\ln L`$ by $`1/2+o(1)`$, since $`-2\int_0^1 t\ln t\,dt=1/2`$. The entropy gain of the box is therefore $`(1/2+o(1))d`$. These examples locate the degree-scale limitation of an expansion bound that holds for every subset of the large Fourier frequencies.
