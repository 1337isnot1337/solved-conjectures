# The critical Abel radius of the binary scattering integral

Let $`B`$ be the fair binary transition $`v\mapsto xv+d`$ on $`\mathbb F_p`$, with $`d=0,1`$, and remove the physical vertex zero to obtain $`K`$. Use all external ports in a unitary completion of $`K`$. Write $`S_j`$ for the scattering coefficient of degree $`j`$, $`I_j=\|S_j\|_{\mathrm{HS}}^2`$ for its intensity, $`n=\lceil\log_2p\rceil`$ and $`u_n`$ for the collision probability of two independent binary words at time $`n`$. Define the positive scattering integral at radius $`r`$ by
```math
 \mathcal D_n(r)=\sum_{j\ge1}j r^{2j} I_{n+j}
 =\frac1\pi\int_{|z|\lt r}
   \left\|\frac{d}{dz}\left[z^{-n}\left(S(z)-\sum_{i=0}^nS_i z^i\right)\right]\right\|_{\mathrm{HS}}^2\,dA(z).
```
At $`r=1`$ take the increasing limit. Orthogonality of the angular harmonics gives this Dirichlet integral. The closed binary return to the physical hole defines
```math
 G=G_{p,x}=\sum_{t\ge0}\big((B^t)_{00}-1/p\big).
```
For every fixed $`\kappa>0`$ the following holds uniformly over $`\mathrm{ord}_p(x)\ge\kappa\ln p`$. One has $`2-o(1)\le G\ll_\kappa1`$. Uniformly for $`0\le a\le\ln n`$ as $`p\to\infty`$,
```math
 \mathcal D_n(e^{-a/(2p)})=
             p u_n-1+\frac{1}{(1+aG/2)^2}+o_\kappa(1).                  \tag{1}
```
In particular the difference between the two scattering integrals at radii $`1`$ and $`\exp[-(\ln n)/(2p)]`$ tends to one. The latter integral measures $`p u_n-1`$ with vanishing **absolute** error. The subtracted unit of mass has an explicit time distribution. Its normalized time $`t=j/p`$ has limiting density $`4tG^{-2}e^{-2t/G}`$ along each sequence where $`G`$ converges, with $`G`$ in the density denoting its limit. Every individual contribution to this late mass tends to zero. [The Dirichlet integral, (2a)](the-second-singular-value-of-the-delayed-affine-scattering-matrix.md#recovering-the-internal-singular-values-from-physical-scattering) · [The finite positive scattering tail](the-binary-collision-count-as-a-positive-tail-of-physical-scattering.md)

## Mixing and hitting the opening

Choose $`L=L(p)=O_\kappa(n(\ln(2n))^{C_\kappa})`$ large enough that each entry of $`B^L`$ differs from $`1/p`$ by at most $`\eta_p/p`$, with $`\eta_p=o(1)`$ uniformly. The relative pointwise mixing estimate gives this by taking, for example, target error $`1/n`$ and extending to a common width by convolution. Each column is a translate of the law from zero. If $`\Pi`$ is the projection onto constants, the maximum row sum of absolute values of $`B^L-\Pi`$ is at most $`\eta_p`$. Each entry of $`B^{kL+i}-\Pi`$ is therefore at most $`\eta_p^k/p`$ in absolute value for $`k\ge1`$, $`0\le i<L`$. [Pointwise mixing, equation (7)](how-much-information-the-next-binary-power-adds.md#pointwise-mixing-and-the-effect-of-a-linear-order-cutoff)

Write $`q=\mathrm{ord}_p(x)`$. Before one order cycle the ordinary forward kernel satisfies $`\max_{v,w}(B^t)_{vw}\ll t^{-3/2}+1/p`$. This follows by integrating the size of the sets of frequencies with small squared phase sum, using the distinct powers and Cauchy–Davenport. After $`q`$ the maximum cannot increase. Thus $`u_n\le\max_{v,w}(B^n)_{vw}\ll_\kappa n^{-3/2}`$. At times $`J\le t<L`$, the sum of absolute centered returns is $`O_\kappa(J^{-1/2}+Lq^{-3/2}+L/p)`$ for $`1\le J\le\min(q,L)`$. At later times their sum is at most $`L\eta_p/[p(1-\eta_p)]`$. In particular they are uniformly summable, and $`Lq^{-3/2}=o(1)`$. The no-digit path gives $`(B^t)_{00}\ge2^{-t}`$, so summing to $`L-1`$ and then bounding the remaining absolute tail proves the stated bounds on $`G`$. [Ordinary binary kernel estimate](the-second-singular-value-of-the-delayed-affine-scattering-matrix.md#comparing-transmission-before-and-after-opening-the-graph)

Let $`\tau`$ be the first hitting time of zero for the closed chain started in its uniform stationary law, allowing $`\tau=0`$. For $`0<z<1`$, first passage and stationarity give
```math
 \mathbb E z^\tau=\frac{1}{p(1-z)\sum_{t\ge0}(B^t)_{00}z^t}
   =\frac1{1+p(1-z)V(z)},\qquad
 V(z)=\sum_{t\ge0}\big((B^t)_{00}-1/p\big)z^t.
```
Indeed the probability of occupying zero at each time is $`1/p`$. Decomposing by the first visit convolves its time law with the return law. Uniform summability implies $`V(e^{-s/p})=G+o(1)`$ at each fixed $`s>0`$. On every subsequence with $`G\to g`$, the Laplace transforms of $`\tau/p`$ converge to $`(1+sg)^{-1}`$. Hence $`\Pr(\tau>\lfloor tp\rfloor)\to e^{-t/g}`$ uniformly for $`t\ge0`$, by monotonicity, continuity and the vanishing tail of the limit.

## The part of the scattering signal at times of order the prime

Write $`Y_j=\|K^j\|_{\mathrm{HS}}^2`$ and $`d_j=Y_j-Y_{j+1}`$. The positive scattering identity gives $`I_{j+1}=d_j-d_{j+1}`$. It also gives $`(p-2n)u_n\le Y_n\le(p-1)u_n`$, hence $`Y_n=p u_n+o(1)`$ by the short kernel estimate. All $`d_j`$ are nonnegative and decreasing. Extend $`K^j`$ by zero to the full space, including extending the internal identity by the projection off the hole. Put $`S_j^{\mathrm{surv}}=\langle\mathbf{1},K^j\mathbf{1}\rangle/p=\Pr(\tau>j)`$.

At width $`L`$, the full kernel gives $`Y_L\le p u_L\le1+\eta_p`$. Also $`S_L^{\mathrm{surv}}\ge1-(L+1)/p`$ by the union bound on stationary visits. Thus
```math
 \|K^L-\Pi\|_{\mathrm{HS}}^2=Y_L+1-2S_L^{\mathrm{surv}}=o(1).
```
At every $`j\ge2L`$, replace the two outside factors of $`K^L K^{j-2L} K^L`$ by $`\Pi`$. The Hilbert–Schmidt error is at most $`2\|K^L-\Pi\|_{\mathrm{HS}}`$ by contractivity. The resulting rank-one matrix is $`S_{j-2L}^{\mathrm{surv}}\Pi`$. Along $`G\to g`$ this proves $`Y_j=e^{-2j/(pg)}+o(1)`$ uniformly for $`j\ge2L`$.

To see where the missing mass goes, put $`J=4L`$ and consider the positive measures on scaled time
```math
              \nu_p=\sum_{j\ge J} j I_{n+j}\,\delta_{j/p}.
```
Their total mass is $`Y_{n+J-1}+(J-1)d_{n+J-1}=1+o(1)`$ by telescoping. Indeed $`Jd_{n+J-1}`$ is bounded by a constant times $`Y_{n+2L}-Y_{n+J-1}=o(1)`$. For smooth $`\phi`$ supported on a compact subset of $`(0,\infty)`$, twice summing by parts and using $`j\phi(j/p)=p\,[(j/p)\phi(j/p)]`$ gives
```math
 \int \phi\,d\nu_p
 \longrightarrow \int_0^\infty e^{-2t/g}(t\phi(t))''\,dt
 =\int_0^\infty \frac{4t}{g^2}e^{-2t/g}\phi(t)\,dt.                   \tag{2}
```
The finite second differences of $`t\phi(t)`$ are $`O_\phi(p^{-2})`$ over $`O_\phi(p)`$ indices, so the uniform $`o(1)`$ error in $`Y`$ contributes $`o(1)`$. The limiting density integrates to one. Vague convergence and convergence of total masses therefore give weak convergence with no loss at either endpoint. Since the limit has no atom, the largest single weight in $`\nu_p`$ tends to zero. Subsequence extraction gives this last conclusion uniformly over the specified orders.

## Removing the Abel factor

Since $`\mathcal D_n(1)=Y_n`$, its difference from $`\mathcal D_n(e^{-a/(2p)})`$ weights each intensity at delay $`j`$ by $`1-e^{-aj/p}`$. Through $`j<J`$ the difference is at most
```math
                    (aJ/p)Y_n\ll_\kappa aL n^{-3/2}=o(1)
```
uniformly for $`0\le a\le\ln n`$. On the late measure (2) the integral of $`e^{-at}`$ tends to $`(1+ag/2)^{-2}`$ for each fixed $`a`$. Monotonicity and continuity give uniform convergence on compact sets of $`a`$. For $`a\to\infty`$, first bound by the integral at fixed large $`a_0`$ and then let $`a_0\to\infty`$. Thus the late deficit is $`1-(1+aG/2)^{-2}+o(1)`$ uniformly in the asserted range, by extracting subsequences of $`G`$. This proves (1).

For example, at high-order reductions of any fixed algebraic unit with a positive real conjugate, $`G\to2`$. At each fixed width the all-zero word is the only binary word returning to zero for all sufficiently large reducing primes. A nonzero binary polynomial is strictly positive at the real conjugate and its nonzero norm has only finitely many prime divisors. Uniform summability then gives the claim. At Lehmer's explicit Salem number and at its square the same limiting late density is $`t e^{-t}`$, although their logarithmic-width collision rates differ. [The two ordinary returns and their collision rates](the-binary-collision-count-as-a-positive-tail-of-physical-scattering.md#indistinguishable-short-echoes-at-the-zero-port)

The power saving needed for Lehmer concerns $`\mathcal D_n(\exp[-(\ln n)/(2p)])`$ itself. Equation (1) identifies which part of the positive scattering mass survives this regularization. A uniform bound $`O(p^{1-c})`$ for some $`c>0`$ at every mark of order above $`\sqrt p`$ on a density-one set of primes remains open. [Finite cyclic collision criterion](one-prescribed-sign-sequence-detects-all-slow-finite-power-sums.md)
