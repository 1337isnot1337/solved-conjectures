# Counting decaying Fourier coefficients at reductions of a Salem number

Fix a Salem number with minimal polynomial $`P`$ of degree $`d`$, Mahler measure $`M<2`$, and $`u=d-2`$ roots on the unit circle. The estimates below hold for every sufficiently large prime at which $`P`$ has a root $`y`$, and for every such root. Put $`n=\lfloor\log_2p\rfloor`$, $`m=n-4`$, $`Q(T)=1-T^2-T^3`$. Choose uniformly among binary polynomials $`F`$ of degree below $`n`$ satisfying $`F(q)=1`$ for the positive root $`q`$ of $`Q`$. Write $`f(\xi)=\mathbb E e^{2\pi i\xi F(y)/p}`$. The following annuli of **actual finite-group Fourier coefficients** contain an explicitly asymptotic number of frequencies. All source-dependent constants can depend on $`P`$.

Use the centered bulk coordinates $`x_t`$ of $`\xi Q(y)y^{t+1}/p`$, for $`0\le t<m`$. Consider frequencies having a real recurrence representation
```math
                 x_t=\sum_{P(\lambda)=0} z_\lambda\lambda^t,
                 \qquad z_{\bar\lambda}=\bar z_\lambda .                \tag{1}
```
Use $`v_\lambda=z_\lambda`$ at the contracting root and at unit roots, and $`v_\lambda=z_\lambda\lambda^{m-1}`$ at the expanding root. Define the window $`\mathcal W`$ by $`|v_\lambda|\le r`$ at every root, for a sufficiently small **fixed** $`r>0`$ depending only on $`P`$. Let $`h=h_n\to0`$ with $`mh^2\to\infty`$. For each fixed $`0<a<b<\infty`$,
```math
 \#\{\xi\in\mathcal W : am h^2< -\ln|f(\xi)|\le bm h^2\}
  =(C_{P,r}+o(1))\,\frac{p\,h^u}{M^{m-1}}(b^{u/2}-a^{u/2}).          \tag{2}
```
For instance $`h=m^{-1/4}`$ gives Fourier magnitudes between $`e^{-b\sqrt m}`$ and $`e^{-a\sqrt m}`$. Their number grows exponentially since $`M<2`$. The radius in the original phase coordinates of the stable and unstable directions stays fixed. Only the neutral amplitudes in this count shrink.

There is also a Mellin moment of the same finite graph. At every fixed $`s>0`$,
```math
 \frac{M^{m-1}}{p h^u}\sum_{\xi\in\mathcal W}|f(\xi)|^{s/(mh^2)}
     \longrightarrow C_{P,r}\,\Gamma(1+u/2)s^{-u/2}.                  \tag{3}
```
The moment weights the rescaled negative logarithm of each coefficient by $`e^{-s t}`$. The identity includes the tail beyond every finite annulus. At ordinary fixed positive moment order $`s`$, one instead has
```math
            \frac1p\sum_{\xi\in\mathcal W}|f(\xi)|^s
                      \asymp_{P,r,s} M^{-(m-1)}m^{-u/2}.                \tag{4}
```
At $`s=2`$ this is the contribution of the specified window to the collision probability of two independent accepting paths. Uniform control over all high-order prime multipliers would still be needed for Lehmer's conjecture.

## The local prime lattice

On the initial $`d`$ real coordinates the allowable lifts form the lattice $`\Gamma=\mathbb Z^d+\mathbb Z(1,y,\ldots,y^{d-1})/p`$, of determinant $`1/p`$. The multiplier on this line is $`\xi Q(y)y`$ and parametrizes the entire line: $`P`$ and $`Q`$ are coprime and only finitely many primes divide their resultant. Pass to the coefficients $`z_\lambda`$ in the real basis with one real coordinate at each real root and real and imaginary parts at one member of each complex pair. The initial window is a real Vandermonde matrix $`V`$ times these coordinates. Let $`c_P=1/|\det V|`$. Normalizing the expanding coordinate yields a lattice of determinant $`c_P M^{m-1}/p`$. Dividing the $`u`$ real neutral coordinates further by $`h`$ gives determinant
```math
                           \Delta=c_P M^{m-1}/(p h^u).
```
It tends to zero exponentially. The companion acting on the $`d`$ consecutive sites preserves $`\Gamma`$, since the modular generating row, viewed as a column of initial sites, is multiplied by $`y`$ modulo $`p`$. In the normalized coordinates its matrix is fixed, diagonal at the real roots and a rotation at each nonreal pair. These coordinate scalings commute with it. For a shortest nonzero vector of the normalized lattice its first $`d`$ companion iterates are independent: in the original rational coordinates this is irreducibility of $`P`$. A rational matrix of $`d`$ columns independent over $`\mathbb Q`$ has nonzero determinant over $`\mathbb R`$. Minkowski's first theorem makes the shortest length $`O_d(\Delta^{1/d})`$. The iterates span a sublattice with a covering parallelepiped of diameter $`O_P(\Delta^{1/d})`$. The full lattice therefore has covering radius of this order. Its Voronoi cells have volume $`\Delta`$ and diameter tending to zero. In any fixed bounded Jordan domain the number of points times $`\Delta`$ converges to its volume.

For small fixed $`r`$, each lattice point in the window gives $`|x_t|\le d r<1/2`$ for the whole tape. It is therefore the centered orbit of its corresponding prime frequency, by the recurrence and the congruence on its first $`d`$ sites. Different such lattice points give different frequencies, since those first sites are centered. This gives an exact parametrization of $`\mathcal W`$ including its boundaries. More generally any prime tape with $`\max_t |x_t|<1/\|P\|_1`$ satisfies the real recurrence: each recurrence value is an integer strictly below one in absolute value. The real representation need only be imposed in order to specify the window precisely.

## The quadratic form on the neutral coordinates

Let $`S(\theta)>0`$ be the stationary digit covariance density of the fixed positive-expansion graph and put
```math
    B(v)=2\pi^2\sum_{|\lambda|=1}|v_\lambda|^2
                       \frac{S(\arg\lambda)}{|Q(\lambda)|^2} .
```
Sum over both members of each conjugate pair. This is a positive definite real quadratic form on the $`u`$ real neutral coordinates. The constant in (2) and (3) is
```math
     C_{P,r}=c_P^{-1}(2r)^2\,\mathop{\mathrm{vol}}_{\mathbb R^u}\{v:B(v)\le1\}.
```
[Covariance and explicit formula for the spectral density](the-prime-circle-laplacian-for-uniform-positive-plastic-expansions-of-one.md#spectrum-of-the-digit-covariance-as-the-dimension-grows)

Here is the estimate needed at bounded hyperbolic amplitudes. Write $`\nu=\max_{|\lambda|=1}|v_\lambda|`$. Uniformly in the entire window,
```math
                       -\ln |f(\xi)|=m B(v)+O_P(r^2+m\nu^4).            \tag{5}
```
Indeed the signed centered value at the original site zero is $`x_{-1}=\sum_\lambda z_\lambda\lambda^{-1}=O_P(r)`$. The constant term of $`P`$ is a unit, so the modular recurrence recovers this site from the following $`d`$ sites. For small enough $`r`$ the real number $`x_{-1}`$ is already centered. The phase lift with coordinates $`x_{j-1}`$ for $`0\le j\le m`$ is then exact for the integral coefficients of $`(F-1)/Q`$, up to a constant phase independent of $`F`$.

Let $`c_l`$ be the Laurent coefficients of $`1/Q`$ on the unit circle. Moving this quotient phase to the digit coefficients gives the weights $`b_i=\sum_{j=0}^m c_{j-i}x_{j-1}`$, before multiplying by $`2\pi`$. They have the form
```math
        b_i=\sum_{|\lambda|=1}\frac{z_\lambda\lambda^{i-1}}{Q(\lambda)}+e_i,
                       \qquad \sum_{0\le i\lt n}|e_i|=O_P(r).              \tag{6}
```
The stable and the end-normalized unstable tapes have bounded geometric sums of absolute values. For each unit root, complete the finite Laurent convolution to the whole integer line. Its tails summed over digit sites cost $`O_P(r)`$ since $`\sum_l(1+|l|)|c_l|<\infty`$ and $`n-m=4`$. This proves (6).

The actual digit covariance has uniformly summable absolute rows. Its difference from the stationary Toeplitz covariance has **sum of absolute entries** bounded independently of $`n`$ by the boundary estimate in the linked note. Replacing $`b`$ by its neutral term in the quadratic form costs $`O_P(r^2)`$ by (6), and replacing the covariance by the Toeplitz one costs the same. At a displacement $`k`$, the sum of two neutral harmonics is a bounded geometric sum unless their roots have product one. In that case it is $`(n-|k|)`$ times the corresponding unit phase. The covariances are exponentially summable with a first moment. The resulting variance times $`2\pi^2`$ is $`m B(v)+O_P(r^2)`$, since $`n-m`$ is bounded.

For the fourth-order remainder use the uniform logarithmic derivative estimate (3) of the small-phase note. The absolute product of four weights is at most one fourth the sum of their fourth powers. Fix one index and sum the decaying kernel over the other three; there are only polynomially many at a given diameter. Thus the fourth-order error is $`O(\sum_i|b_i|^4)=O_P(m\nu^4+r^4)`$ by (6). Odd Taylor terms at zero have zero real part, and the zero-free polydisk contains this entire segment for sufficiently small $`r`$. This proves (5). [Logarithmic derivative bound and zero-free neighborhood](how-small-phases-accumulate-along-positive-plastic-expansions.md#complex-digit-weights-in-a-fixed-neighborhood-of-zero)

## Summing the coefficients

For $`r`$ fixed sufficiently small, (5) and positive definiteness give
```math
       c_P' m\nu^2-C'_P r^2\le -\ln|f(\xi)|\le C'_P(m\nu^2+r^2).
```
Consequently any rescaled energy at most $`b`$ restricts $`v/h`$ on the neutral directions to a bounded set when $`mh^2\to\infty`$. On every such set (5) gives $`-\ln|f(\xi)|/(mh^2)=B(v/h)+o(1)`$ uniformly. The stable and unstable coordinates range over $`[-r,r]^2`$. Comparing fixed Euclidean shells on either side of the level boundaries and using the lattice count gives (2), including the ball count with $`a=0`$ when the zero energy is included. The boundaries have zero volume.

For (3), the normalized sum on a bounded rescaled region converges to the integral of $`e^{-sB}`$ times the area of the two fixed intervals and $`1/c_P`$. For the tail, Voronoi cells of diameter $`o(1)`$ bound $`\Delta`$ times the number of points in the shell $`k\le\nu/h<k+1`$ by $`O_{P,r}((k+2)^u)`$, uniformly in $`k`$. The preceding lower energy estimate bounds the weight on this shell by $`O_{P,r,s}(e^{-c_P' s k^2})`$. Summing this convergent majorant and integrating the quadratic form gives (3). For (4), instead rescale the neutral coordinates by $`m^{-1/2}`$. Its normalized lattice still has exponentially small covering radius. The same Gaussian majorant gives the upper bound. The points with $`\nu\le m^{-1/2}`$ have energy $`O_{P,r}(1)`$ and positive limiting normalized count, giving the lower bound.

## A fixed-ratio annulus in which each summand tends to zero

The annuli can also have fixed ratio in magnitude while their two radii shrink to zero. Use the same window except that the two real boundary amplitudes now range in $`[-r_n,r_n]`$, with $`r_n=m^{-1/8}`$. Keep the bound $`r`$ fixed on the neutral coordinates. Let $`T=T_n\to\infty`$ with $`T=o(\sqrt m)`$, and define
```math
 L_n=\frac{(2r_n)^2}{c_P}\mathop{\mathrm{vol}}\{B\le1\}\,
         \frac{p}{M^{m-1}m^{u/2}}\,\frac u2 T^{u/2-1}.
```
For any fixed $`a<b`$, the number with $`T+a< -\ln|f(\xi)|\le T+b`$ in this window is $`(b-a+o(1))L_n`$. Moreover, for every fixed $`s>0`$ the **ordinary powers** of these coefficients satisfy
```math
 \frac{e^{sT}}{L_n}
       \sum_{\substack{\xi\ \text{in the window}\\T+a< -\ln|f(\xi)|\le T+b}}
              |f(\xi)|^s
           \longrightarrow \int_a^b e^{-s x}\,dx .                     \tag{7}
```
Each original summand tends to zero. There are exponentially many of them, and (7) gives their total including its leading factor. For $`s=2`$, division of the unnormalized sum by $`p`$ gives this annulus's contribution to the actual collision probability.

For the proof the coarse lower energy estimate first restricts $`\nu`$ to $`O_P(\sqrt{T/m})`$ on the annulus and its fixed enlargements. In (5) the boundary error $`O_P(r^2)`$ can use the maximum of the actual amplitudes in place of $`r`$. Thus (5) differs from $`m B(v)`$ by $`O_P(r_n^2+T/m+T^2/m)=o(1)`$. In lattice coordinates divide the boundary amplitudes by $`r_n`$ and multiply the neutrals by $`\sqrt m`$. The covering radius is still exponentially small by the same determinant calculation and the commuting coordinate rescalings. The scaled region is a fixed boundary square times the ellipsoidal shell $`T+a<B\le T+b`$. Thickening it by a Voronoi cell changes each energy endpoint by $`O_P(\sqrt T)`$ times the cell diameter, hence by $`o(1)`$, and changes the area of the square by a factor $`1+o(1)`$. Its neutral volume is
```math
 \mathop{\mathrm{vol}}\{B\le1\}\big[(T+b)^{u/2}-(T+a)^{u/2}\big]
   =\mathop{\mathrm{vol}}\{B\le1\}\,\tfrac u2 T^{u/2-1}(b-a+o(1)).
```
The same formula absorbs the two $`o(1)`$ shifts of the endpoints coming from the Fourier estimate. This proves the count for every fixed subinterval of $`[a,b]`$. Integrating the continuous weight $`e^{-s x}`$ on that interval against these normalized counts gives (7).
