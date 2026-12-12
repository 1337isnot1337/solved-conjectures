# How long a multiplicative orbit stays inside the central arc

Let $`x\in\mathbb F_p^\times`$ have order $`q\ge p^\gamma`$ for fixed $`0\lt\gamma\lt1`$. Choose any coset $`\mathcal O`$ of the group it generates. A site $`h\in\mathcal O`$ is inside when $`\|h/p\|\le1/5`$, where the norm is distance to the nearest integer. Let $`R(t)`$ be the fraction of starts whose first $`t`$ sites $`h,xh,\ldots,x^{t-1}h`$ are all inside. Write $`L(t)=\ln(2+t)\ln\ln(3+t)`$. At every sufficiently large prime, simultaneously for all such orbits and all integers $`t\ge1`$,
```math
 R(t)\le C_\gamma e^{-c_\gamma L(t)}.                                      \tag{1}
```
There are exits on every orbit. Their successive cyclic gaps $`g_h=\min\{j\ge1:x^jh\text{ is an exit}\}`$ satisfy
```math
 \max_h \ln g_h\le (2\ln2+o(1))\frac{\ln p}{\ln\ln p}.
                                                                            \tag{2}
```
The bound on the right of (1) decays faster than any inverse power of $`t`$. At the original binary width $`n=\lceil\log_2 p\rceil`$ there is a stronger estimate $`R(n)\le C_\gamma\exp[-c_\gamma n(\ln\ln n/\ln n)^3]`$. Indeed a dissociated list of $`b`$ sites in that window has $`b\gg n(\ln\ln n/\ln n)^3`$, and its positive Riesz product gives the exponential saving in $`b`$ also on the prescribed coset. The fixed power saving in $`p`$ at this width remains open. [Rank at logarithmic width](three-fixed-block-constructions-for-every-prime-cycle.md#an-unconditional-product-at-logarithmic-width) · [The prescribed-coset bound](how-one-half-circle-records-binary-power-sum-growth.md) · [Collision mass on the central arc](how-much-fair-binary-collision-mass-stays-away-from-the-fourier-zeros.md)

## Measuring the time between exits

Use the deterministic shift $`e_h\mapsto e_{xh}`$ on the orbit, with an incoming and outgoing channel at each exit. Give one time step the phase $`e^{i\theta}`$. A wave entering at $`h`$ travels to its next exit after exactly $`g_h`$ steps. Hence its unitary first-return scattering matrix and Wigner–Smith time-delay matrix are
```math
 S(e^{i\theta})e_h=e^{ig_h\theta}e_{x^{g_h}h},\qquad
 Q(\theta)=-i S(e^{i\theta})^*\,\partial_\theta S(e^{i\theta}),
 \qquad Q(\theta)e_h=g_h e_h .
```
Each gap contains $`(g_h-t)_+`$ surviving starts of length $`t`$. For every $`\theta`$,
```math
 qR(t)=\mathop{\mathrm{Tr}}(Q(\theta)-tI)_+,\qquad
 \frac1q\sum_{h\ {\mathrm{exit}}}g_h e^{c'_\gamma L(g_h)}\le C'_\gamma .
                                                                            \tag{3}
```
The second inequality holds with a sufficiently small positive $`c'_\gamma`$. Indeed the fraction of orbit time in gaps of length at least $`2t`$ is at most $`2R(t)`$. Sum this tail over dyadic ranges and use (1). In particular all fixed moments of the delay are uniformly bounded under sampling by elapsed time. They are also uniformly bounded under uniform sampling of exit sites. In fact for a sufficiently large fixed $`t=t(\gamma)`$ one has $`R(t)\le1/2`$. The identity $`q(1-R(t))=\sum_h\min(g_h,t)`$ shows that exits occupy at least $`1/(2t)`$ of the sites. These channels describe the arc opening of the multiplicative shift. The walk obtained by deleting one state of the binary difference process has its own scattering matrix.

## An explicit higher additive energy estimate

Put $`e_p(v)=\exp(2\pi i v/p)`$ and $`U_A(h)=|A|^{-1}\sum_{a\in A}e_p(ha)`$. Use the uniform measure on all $`p`$ frequencies for $`\mathbb E_p`$. The orthogonality identity for $`\mathbb E_p|U_A|^J`$, $`J=2^{k+1}`$, counts equal sums of $`J/2`$ terms on each side, divided by $`|A|^J`$. We use Shkredov's explicit bound for this moment. If $`|A|=|B|=t`$, $`|AB|\le Mt`$ with $`1\le M\le2`$, and
```math
 2^{16k}M^{2^{k+1}} C_*^2(\log_2 t)^8\le t,\qquad k\ge2,
```
it implies, with an absolute constant $`C`$,
```math
 \mathbb E_p|U_A|^J
 \le \frac{\exp[C(2^k+k+\ln\ln(3+t))]}p
 +\exp[C(2^k+k^2+k\ln\ln(3+t))]\,t^{-(k+1)/2}.                         \tag{4}
```
Here $`C_*`$ is the absolute incidence constant in that theorem. Its displayed bound uses the additive energy $`\mathsf E^+(A)\le t^3`$, since three of the four entries determine the fourth. The logarithms in the source's prefactors only involve $`t`$. [Shkredov, *Some remarks on the asymmetric sum–product phenomenon*, Theorem 23, equation (57)](https://arxiv.org/pdf/1705.09703#page=17)

For $`A=B=\{1,x,\ldots,x^{t-1}\}`$ with $`t\le q`$, one has $`M\le2`$. On a surviving start $`\Re U_A\ge c_0=\cos(2\pi/5)>0`$. For large $`t`$ choose $`k=\lfloor\log_2(\ln t/\ln\ln t)\rfloor`$. The size condition in (4) holds since its left side has logarithm $`o(\ln t)`$. Multiplication by $`c_0^{-J}`$ costs $`\exp(O(2^k))`$. Thus the fraction of survivors among all field elements is at most
```math
 p^{-1}t^{o(1)}+
 \exp\!\left[-\left(\frac1{2\ln2}-o(1)\right)\ln t\,\ln\ln t\right].     \tag{5}
```
Both errors in the exponents tend to zero with $`t`$, uniformly in $`p,x`$.

For any fixed $`\epsilon>0`$ take $`t=\lceil\exp((2\ln2+\epsilon)\ln p/\ln\ln p)\rceil`$. This is less than $`q/2`$ eventually. A run of $`2t`$ consecutive inside sites would produce at least $`t`$ distinct surviving starts of length $`t`$. But by (5) the total number in the whole field is at most $`t^{o(1)}+o(1)\lt t`$. This also excludes an orbit with no exit. Since $`\epsilon`$ was arbitrary this proves (2).

## From all starting points to one prescribed orbit

Apply (4) a second time with $`A=B=\langle x\rangle`$ and fixed $`k_0=\lceil2/\gamma\rceil`$. Every nonzero Fourier coefficient of this subgroup repeats on $`q`$ frequencies. Thus for $`\xi\ne0`$,
```math
 |U_A(\xi)|^{2^{k_0+1}}
 \le(p/q)\mathbb E_p|U_A|^{2^{k_0+1}}\le p^{-\gamma+o_\gamma(1)}.
```
The inequality on the right follows from $`p q^{-(k_0+3)/2}\le p^{-\gamma}`$. In particular the nontrivial additive character means of each coset have modulus at most $`p^{-\delta_\gamma}`$, where $`\delta_\gamma=\gamma/2^{k_0+2}`$ suffices.

Return to the length-$`t`$ set of powers. The Fourier coefficients of $`|U_A|^J`$ are nonnegative and sum to one by expansion, so replacing the field mean by the mean on the specified coset adds at most $`p^{-\delta_\gamma}`$. The same moment test as in (5) therefore bounds $`R(t)`$ by its right side plus $`p^{-\delta_\gamma}t^{o(1)}`$. At a nonempty run (2) gives $`\ln t\ln\ln t\le(2\ln2+o(1))\ln p`$ for $`t`$ tending to infinity. Consequently (1) holds, for example with any fixed $`0\lt c_\gamma\lt\delta_\gamma/(2\ln2)`$ and an adjusted $`C_\gamma`$. Smaller bounded values of $`t`$ are covered by increasing that constant. All estimates apply to the observed prime and orbit.

## The exponential rate at a fixed algebraic unit

Let $`P`$ be the minimal polynomial of a fixed nontorsion algebraic unit $`\alpha`$, write $`d=\deg P`$ and $`H=\ln M(P)>0`$, and take any fixed aperture $`0\lt\rho\lt1/2`$ with $`\rho\sum_j|P_j|\lt1`$. Use $`\rho`$ in place of $`1/5`$ to mark inside sites. At every sufficiently large prime reducing $`\alpha`$ to $`x`$, the longest gap among all nonzero cycles satisfies
```math
 \max_{h\ {\mathrm{exit}}} g_h=\frac{\ln p}{H}+O_{P,\rho}(1).                \tag{6}
```
Moreover, when the cycles are pooled by their lengths, the uniform exponential moment of the delay is finite for each fixed $`s\lt H`$ and is unbounded already at $`s=H`$ as $`p\to\infty`$. These statements apply to the golden ratio at $`\rho=1/5`$.

Here is the count at width $`t\ge 2d`$. Put $`O=\mathbb Z[\alpha]`$, $`I=\ker(O\to\mathbb F_p)`$ and let $`I^\vee`$ denote its dual for the field trace. Every centered surviving phase sequence satisfies the recurrence of $`P`$ over the reals, since the integer carry has magnitude less than one. It is therefore uniquely of the form $`v_j=\mathop{\mathrm{Tr}}(\xi\alpha^j)`$ for $`\xi\in I^\vee`$ and $`0\le j\lt t`$. Indeed the first $`d`$ phases specify a real trace functional on the power basis. Modulo one it agrees with the character of $`O/I`$ defined by the start, hence belongs to the dual lattice. Conversely, keeping these traces inside $`[-\rho,\rho]`$ gives a surviving start. Distinct such vectors cannot represent the same start, by uniqueness of the centered first $`d`$ phases. A whole nonzero cycle cannot survive because its periodic real recurrence sequence is annihilated by the coprime polynomials $`P(T)`$ and $`T^q-1`$.

In each real or complex embedding $`\sigma`$ scale $`\sigma\xi`$ by $`r_\sigma=\max(1,|\sigma\alpha|^{t-1})`$. The set where all $`t`$ trace values have magnitude at most $`\rho`$ lies between two fixed balls in the scaled space. The inner ball follows by the triangle inequality. For the outer ball, invert the fixed Vandermonde matrix on the first and last $`d`$ consecutive traces. Their bounds control $`|\sigma\xi|`$ and $`|\sigma\xi|\,|\sigma\alpha|^{t-d}`$, which suffice after changing a fixed constant. The scaled lattice has covolume comparable to $`e^{tH}/p`$ and shortest nonzero length at least $`c_P(e^{tH}/p)^{1/d}`$. In fact the unscaled dual has index $`p`$ over $`O^\vee`$, and a fixed positive integer $`a`$ has $`aO^\vee\subseteq O`$. Then $`a\xi I\subseteq O`$ implies $`p|N(a\xi)|\ge1`$ for $`\xi\ne0`$, by the covolume of the image ideal. The product of all scale factors with multiplicities is $`e^{(t-1)H}`$. Minkowski's second theorem also bounds the covering radius by $`C_P(e^{tH}/p)^{1/d}`$. [Trace-lattice norm and covolume](when-repeated-fair-binary-words-have-the-homogeneous-gaussian-profile.md#the-size-of-the-gaussian-term)

Packing and covering the fixed balls show that there are $`O_{P,\rho}(1+p e^{-tH})`$ surviving field elements and $`\gg_{P,\rho}p e^{-tH}`$ when $`p e^{-tH}`$ is sufficiently large. The latter count supplies a nonzero start at $`t=\lfloor\ln p/H\rfloor-C_{P,\rho}`$. The upper count at $`t=\lfloor\ln p/H\rfloor`$ bounds the number of extra sites in any run, since every extra site gives a distinct start at this width. This proves (6).

For the moment statement let $`R_*(t)`$ be the fraction of all nonzero starting elements surviving $`t`$ sites. The counts and (6) give $`R_*(t)\ll_{P,\rho}e^{-Ht}`$ for all $`t`$ and $`R_*(t)\gg_{P,\rho}e^{-Ht}`$ through $`\lfloor\ln p/H\rfloor-C_{P,\rho}`$ for $`t\ge 2d`$. Under uniform sampling of a nonzero orbit site, let $`G`$ be the length of its gap. Applying the first identity of (3) on every cycle gives $`R_*(t)\le\Pr(G\ge t)\le t R_*(t-1)+R_*(t)`$. Summation by parts for $`e^{sG}`$ now gives both assertions, including divergence at $`s=H`$.

The growth at the critical parameter has order two. Write $`L=\lfloor\ln p/H\rfloor`$. Uniformly for $`H/2\le s\le3H/2`$,
```math
       \mathbb E e^{sG}\asymp_{P,\rho}
                \sum_{j=0}^{L}(1+j)e^{(s-H)j}.                          \tag{6a}
```
Indeed the number of gaps of length $`g`$ divided by $`p-1`$ is $`R_*(g-1)-2R_*(g)+R_*(g+1)`$. Weight this by $`w_g=g e^{sg}`$ and sum. The boundary term is $`w_1 R_*(0)`$, and each $`R_*(j)`$ for $`j\ge1`$ has coefficient $`w_{j+1}-2w_j+w_{j-1}=2e^{sj}[j(\cosh s-1)+\sinh s]`$. The preceding upper and lower counts stop within a fixed number of sites of $`L`$. Adding or removing this many final terms changes the sum by only a fixed factor in the stated parameter interval. Thus at $`s=H`$ the moment has order $`(\ln p)^2`$. For $`s\lt H`$ tending to $`H`$ with $`(H-s)L\to\infty`$ its order is $`(H-s)^{-2}`$.

## The exponential moment needed at the binary width

Return to aperture $`1/5`$, put $`n=\lceil\log_2p\rceil`$, and sample a site uniformly on one prescribed nonzero coset. Let $`G`$ be the length of the gap containing that site, assigning each gap its beginning exit and its following inside sites. Lehmer's conjecture is equivalent to the existence of constants $`c,C>0`$ such that, at every sufficiently large prime and on every coset of every $`x`$ with $`q>\sqrt p`$,
```math
                  \mathbb E\exp\!\big(c\min(G,2n)\big)\le C.             \tag{7}
```
Unconditionally, put $`D(v)=(\ln(e^e+v)/\ln\ln(e^e+v))^3`$ and $`G_n=\min(G,2n)`$. On every coset with $`q\ge p^\gamma`$ one has
```math
                  \mathbb E\exp\!\big(c_\gamma G_n/D(G_n)\big)
                          \le C_\gamma .                                \tag{8}
```

To see this, let $`b_t`$ be the largest size of a subset of the first $`t`$ powers having distinct binary subset sums. For $`1\le t\le n`$ choose such a list with $`r=\min(b_t,\lfloor\delta_\gamma\log_2p/2\rfloor)`$ sites. The product of $`1+\cos(2\pi ha/p)`$ over its elements $`a`$ has field mean one, by dissociation. Its Fourier coefficients are nonnegative and sum to $`2^r`$. Its coset mean is therefore at most $`1+2^r p^{-\delta_\gamma}`$. Each factor is at least $`1+\cos(2\pi/5)`$ at every surviving start. Since $`b_t\le t\le n`$, this gives $`R(t)\le C_\gamma e^{-c_\gamma b_t}`$. The unconditional rank estimate applies to every such width, giving $`b_t\gg t/D(t)`$. By (3) the probability of $`G\ge2t`$ is at most $`2R(t)`$. Summing on dyadic ranges up through the truncation proves (8), since $`D(2t)\asymp D(t)`$ and $`t/D(t)\gg\sqrt t`$. [Uniform rank estimate at widths up to the logarithm](three-fixed-block-constructions-for-every-prime-cycle.md#an-unconditional-product-at-logarithmic-width)

Write $`Y_t`$ for the number of distinct binary sums of the first $`t`$ powers. The all-prime binary support criterion for Lehmer gives $`\ln Y_n\gg n`$ at all the marks in (7). Splitting into $`\lceil n/t\rceil`$ blocks gives $`Y_n\le Y_t^{\lceil n/t\rceil}`$ and hence $`\ln Y_t\gg t`$. The binary Sauer bound $`Y_t\le\sum_{j\le b_t}\binom tj`$ forces $`b_t\gg t`$. The same argument now proves (7). Conversely (7) gives $`R(n)\le\Pr(G\ge n)\le C e^{-cn}`$ on every coset. Averaging over the nonzero field elements and adding the zero start gives a uniform field survival proportion $`O(e^{-cn}+p^{-1})`$. At this fixed aperture the restricted Fourier mass is at least $`u^{C_0}`$ for an absolute $`C_0`$, where $`u`$ is the original binary collision probability. Its weight at each frequency is at most one. Hence $`u\le p^{-c'}`$ for a fixed $`c'>0`$ and $`Y_n\ge1/u`$ proves the binary support criterion. [All-prime support criterion](one-positive-abel-trace-at-three-quarters-detects-slow-binary-subset-sums.md) · [Restricted collision mass, formula (1)](how-much-fair-binary-collision-mass-stays-away-from-the-fourier-zeros.md)

## The leading coefficient of the exponential moment

There is a positive number $`\bar a=\bar a(P,\rho)`$ such that along every sequence of reducing primes $`p\to\infty`$ and real $`s\to H`$,
```math
 \mathbb E e^{sG}\ \sim
     (2\cosh H-2)\bar a\sum_{j=1}^{L} j e^{(s-H)j}.                      \tag{9}
```
The expectation still samples elapsed time on all nonzero cycles. For example, if $`(s-H)L\to\tau\in\mathbb R`$ then the moment divided by $`L^2`$ tends to $`(2\cosh H-2)\bar a\int_0^1 y e^{\tau y}\,dy`$. If $`s\lt H`$ and $`(H-s)L\to\infty`$, multiplying the moment by $`(H-s)^2`$ gives the limit $`(2\cosh H-2)\bar a`$.

To compute $`\bar a`$, use ordinary real embedding coordinates, one plane per complex pair, and put $`D_0=\mathrm{covol}(O^\vee)`$ in these coordinates. Split the trace parameter into contracting, neutral and expanding parts $`c,v,e`$. In the expanding part multiply each embedding by $`(\sigma\alpha)^{t-1}`$, including its phase. Denote the vector of neutral conjugates by $`\omega`$ and the closure of its integer powers in the neutral torus by $`K`$. With no neutral conjugate $`K`$ is a singleton. Write $`C_j(c),U_j(v),E_j(e)`$ for the sums of the respective coordinates times $`(\sigma\alpha)^j`$, adding the conjugate entry for each complex pair. The exact constraint at site $`j`$ in the scaled body is
```math
             |C_j(c)+U_j(v)+E_{j-(t-1)}(e)|\le\rho .
```
For $`w\in K`$ define the convex body $`B(w)`$ by imposing both families of constraints
```math
 |C_j(c)+U_j(v)|\le\rho,\qquad |E_{-j}(e)+U_{-j}(wv)|\le\rho
                       \qquad(j\ge0).
```
Here $`wv`$ denotes coordinatewise multiplication. Then $`\bar a`$ is the normalized Haar mean on $`K`$ of $`a(w)=e^H\mathrm{vol}(B(w))/D_0`$.

We verify the limiting body. If $`t\to\infty`$ with $`\omega^{t-1}\to w`$, each fixed number of left and right constraints converges to the corresponding family displayed above. Conversely, among indices at least $`J`$ from both ends, the contracting and expanding contributions are $`O_P(e^{-c_PJ})`$ on the fixed coordinate ball. The maximum neutral contribution is bounded by the supremum from the left family, since each phase in $`K`$ is approached at arbitrarily large indices where the contracting contribution tends to zero. Taking $`J\to\infty`$ proves that the maximum of the finite absolute trace values converges to the larger of the two limiting suprema. The convergence is uniform on bounded sets by equicontinuity. The limiting supremum depends continuously on $`w`$, since changing $`w`$ changes each right-hand linear form by a uniformly Lipschitz amount there. The fixed inner and outer ball bounds therefore give continuous positive volume and show that the finite body's volume is $`\mathrm{vol}(B(\omega^{t-1}))+o(1)`$.

The scaled dual has covolume $`D_0 e^{(t-1)H}/p`$. Its covering radius tends to zero whenever $`\ln p-tH\to\infty`$. The fixed inball and convexity bound the relative volume of the boundary cells by a constant times this radius, by enclosing those cells between homothetic copies. Consequently
```math
 R_*(t)=e^{-Ht}\big[a(\omega^{t-1})+o(1)\big]
     \qquad(t\to\infty,\ \ln p-tH\to\infty).
```
Removing the zero start costs $`o(e^{-Ht})`$ in this range. To apply (6a)'s exact summation identity, use the weights $`w_j=j e^{(s-H)j}`$ for $`1\le j\le L`$. They are unimodal and their largest term is $`o(\sum_j w_j)`$ whenever $`s\to H`$. Indeed a maximizing index tends to infinity and, for any fixed number of preceding indices, their relative weights tend to one. Thus any fixed initial or terminal strip contributes negligibly, also for the boundedly many terms beyond $`L`$ allowed by (6). In the remaining terms the displayed asymptotic for $`R_*`$ applies with arbitrarily small relative error by enlarging those strips. The term with $`2\sinh s`$ in the summation identity is negligible by the same initial-strip argument. The weighted mean of $`a(\omega^{j-1})`$ tends to its Haar mean: for a nonconstant character of $`K`$ the geometric partial sums are bounded, so summation by parts costs at most a constant times the maximal weight. Approximate the continuous function $`a`$ uniformly by finite sums of characters. This proves (9).

For the golden ratio $`\varphi`$ the coordinate plane is real, $`D_0=1/\sqrt5`$, and $`B(w)=[-\rho,\rho]^2`$ because each of the two one-sided suprema occurs at its boundary index. Thus $`\bar a=4\rho^2\varphi\sqrt5`$. At $`\rho=1/5`$ and $`s=H=\ln\varphi`$ the limit of $`L^{-2}\mathbb E e^{HG}`$ is $`(2\varphi\sqrt5/25)(\sqrt5-2)`$.
