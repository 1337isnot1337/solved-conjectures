# The unit-circle mass of the small-measure jet resonances

Let $`p`$ be an odd prime and $`y=x+\varepsilon`$ in $`\mathbb F_p[\varepsilon]/(\varepsilon^2)`$, with $`x\ne0`$. The difference of two fair binary words has transition $`D`$ given by multiplication by $`y`$ and addition of $`0,1,-1`$ with probabilities $`1/2,1/4,1/4`$. Let $`K`$ be its principal submatrix after deleting the physical origin. Eigenvalues are counted with algebraic multiplicity.

In each dyadic interval $`X<p\le2X`$ put $`Q=\ln X`$ and prescribe $`D_*=o(Q/\ln(2Q))`$. Outside one set of $`o(X/\ln X)`$ primes, consider any sequence of reductions $`P(x)=0`$ of monic irreducible nontorsion units of degree $`d\le D_*`$ and log Mahler measure $`H=\ln M(P)\to0`$. No multiplicative order assumption is needed. Write $`m=Q/H`$. For every fixed angular interval $`I`$ of length $`|I|`$ in radians and every sufficiently small fixed $`a>0`$, let $`N(a,I)`$ count the eigenvalues of $`K`$ with $`|\lambda|>e^{-a}`$ and $`\arg\lambda\in I`$. There are absolute $`c,C,a_0>0`$ such that, for $`0<a<a_0`$,
```math
 \frac{|I|}{2\pi}
 \ \le\ \liminf\frac{N(a,I)}m
 \ \le\ \limsup\frac{N(a,I)}m
 \ \le\ \frac{|I|}{2\pi}+C e^{-c/a}.                                   \tag{1}
```
The full circle is allowed. Its normalized count tends to one on taking $`a\downarrow0`$ after the prime limit. For the disk $`|\lambda-e^{i\varphi}|<\eta`$ at any fixed angle, the same liminf and limsup bounds are
```math
       \frac{2\arcsin(\eta/2)}{\pi},
       \qquad \frac{2\arcsin(\eta/2)}{\pi}+C e^{-c/\eta},               \tag{2}
```
respectively, for sufficiently small fixed $`\eta>0`$. In particular the scale $`(\ln p)/H`$ is necessary at a **fixed** aperture along every such sequence. The existence of the moving units in this statement would disprove Lehmer's conjecture. The established line law in a shrinking disk identifies the individual gap and resolves radial displacements on the scale $`H`$. Here (1) identifies the angular density on the entire circle. [The scaled first-jet line and gap](the-scaled-resonance-line-for-a-punctured-value-and-derivative-walk.md) · [Finite tests and the outer upper bound](bounding-the-outer-jet-resonances-from-a-scalar-prefix-at-one-stride.md)

The statements also hold when the origin row is multiplied by any complex $`\omega`$ satisfying $`|\omega|\le1`$ and $`-\ln|1-\omega|=o(m)`$. This includes every fixed imperfect opening and even $`|1-\omega|=p^{-B}`$ for fixed $`B`$.

## A block bound at every small excess over the native time

For a root $`\alpha`$ of $`P`$, a native first-jet character observes $`e_i=(\alpha^i,i\alpha^{i-1})`$. Set $`A_T=\pi^2\sum_{i\lt T}\|\chi(e_i)\|_{\mathbb R/\mathbb Z}^2`$. For the finite characters the Fourier product $`F_T`$ is at most $`e^{-A_T}`$. If $`Q\le HT\le2Q`$, the number of marked derivative-visible characters with $`A_T\le sT`$ for this source is at most
```math
 (8d/v)^{2d}(T+1)^d
 \exp\!\left(2Q+HT-[\gamma-t(s+\pi^2 v)]T\right),                       \tag{3}
```
where $`0<v<1`$ is the box tolerance. For scalar nontrivial characters the corresponding bound is $`(8d/v)^d\exp(2Q-[\gamma_1-t(s+\pi^2 v)]T)`$. The Gaussian exponent is $`\gamma=b^{-1}\ln(D_\sigma/D_{\sigma e^{-2bH}})`$, with $`\sigma^2=tb/2`$ and $`D_\sigma=\sum_{j\in\mathbb Z}e^{-j^2/(2\sigma^2)}`$. For $`\gamma_1`$ replace $`2bH`$ by $`bH`$. These estimates include ramified and index primes. [Gaussian and trace-ideal packing, (2)–(4)](the-scaled-resonance-line-for-a-punctured-value-and-derivative-walk.md#separating-the-two-coordinates-at-different-scales)

Take $`b=\lceil1/(4H)\rceil`$ and restrict to $`0<H<H_0`$ for a fixed small absolute $`H_0`$. For $`0<\delta\le1/4`$ set
```math
 T_\delta=\lceil(1+\delta)m\rceil,\qquad
 t=C_1H\ln(2/\delta),\qquad
 s_\delta=c_1\frac{\delta}{\ln(2/\delta)},\qquad v=c_2\delta^2 .
```
Both squared Gaussian parameters in either ratio are at least $`cC_1\ln(2/\delta)`$. By Poisson summation the error in the continuous Gaussian log ratio, after division by $`b`$, is $`O(H e^{-cC_1\ln(2/\delta)})`$. Choose $`C_1`$ large enough that $`\gamma\ge2H-H\delta/8`$ and $`\gamma_1\ge H-H\delta/8`$. Then choose $`c_1,c_2>0`$ small enough that $`t(s_\delta+\pi^2v)\le H\delta/8`$. The exponential in either count is at most $`\exp[(1-\delta/2)Q]`$.

Use all dyadic $`\delta=2^{-j}`$ between $`b_X=\max((\ln(2Q))^{-1/4},(D_*\ln(2Q)/Q)^{1/4})`$ and $`1/4`$. Dobrowolski gives $`H^{-1}\ll(\ln(2+D_*))^3`$. The logarithmic prefactors in (3) are $`O(D_*\ln(2Q))=o(b_X Q)`$. The bounded-measure polynomial count gives $`e^{O(D_*+\ln(2+D_*))}`$ sources, and there are $`O(\ln(2Q))`$ scales. Exclude the primes occurring in any bad character, at most $`O(Xe^{-cb_X Q})`$ in all. On the resulting common set, for every nonprincipal character,
```math
                             F_{T_\delta}\le e^{-s_\delta T_\delta}.    \tag{4}
```
[Degree and bounded-measure polynomial count](how-many-algebraic-sources-can-explain-a-small-dissociated-rank.md)

## The radial upper bound and a positive real lower bound

Put $`u_j=D^j(0,0)`$, $`v_j=u_j-p^{-2}`$ and $`V(z)=\sum_{j\ge0} v_jz^j`$. The $`v_j`$ are decreasing and nonnegative. The relative determinant of the physical opening is
```math
 J_\omega(z)=\omega(1-z)+(1-\omega)J_0(z),\qquad
 J_0(z)=p^{-2}+(1-z)V(z).
```
The centered closed determinant has no zeros in $`|z|<e^{s_{1/4}}`$ by (4), so zeros of $`J_\omega`$ there are precisely the reciprocal nonzero eigenvalues. With $`w=u+i\theta`$, use the periodic subharmonic functions $`m^{-1}\ln|J_\omega(e^w)|`$. [Physical cofactor identity](how-many-jet-resonances-can-approach-the-unit-circle.md#counting-the-outer-eigenvalues)

For an absolute $`u_0>0`$, the subsequential limits in local $`L^1`$ on $`|\mathrm{Re}\,w|<u_0`$ satisfy
```math
 \begin{aligned}
 W(u,\theta)&=0 && (u\le0),
 \\ W(u,\theta)&\le u+C u e^{-c/u} && (0\lt u\lt u_0),
 \\ W(u,0)&\ge u && (0\lt u\lt u_0).
 \end{aligned}                                                          \tag{5}
```
For the upper bound fix $`0<u<s_{1/4}/4`$. A block estimate gives $`v_{aT+i}\le e^{-a s_{1/4}T}v_i`$ at $`T=T_{1/4}`$ for $`0\le i<T`$. Thus at radius $`e^u`$ the tail starting at $`T`$ is at most $`T e^{uT}/(e^{(s_{1/4}-u)T}-1)`$. Up to the smallest $`T_\delta`$ use $`v_j\le1`$. In each remaining interval $`T_\delta\le j<T_{2\delta}`$ monotonicity and (4) give
```math
                 m^{-1}\ln(v_j e^{u j})
                  \le u+2u\delta-c_1\delta/\ln(2/\delta)+o(1).
```
The excess over $`u`$ can be positive only at $`\delta\le2e^{-c_1/(2u)}`$, and is at most $`4u e^{-c_1/(2u)}`$. The $`O(T)`$ terms and the cofactor prefactors cost $`o(1)`$ after taking the normalized logarithm. The smallest dyadic scale tends to zero. The bounds are locally uniform as upper bounds and also bound the functions at $`u=0`$ by $`o(1)`$. At $`u<0`$ use the ordinary return series $`U=1/(1-F)`$, where $`F`$ is the first-return series. Here $`J_\omega=(1-z)(1-\omega F)/(1-F)`$ is bounded above and away from zero on compact subsets, since $`|F(z)|\le |z|`$. This supplies local subharmonic compactness and gives $`W=0`$ up to $`u=0`$ by upper semicontinuity and the upper bound there.

For the lower bound take $`j=\lfloor(1-b_X)m\rfloor`$. The native first-jet binary support is at most $`(Cj)^{3d}e^{2Hj}`$. This follows by counting algebraic integers in the boxes for the value and derivative. Reduction preserves native collisions. Since $`d\ln(Cj)=o(b_X Q)`$, Cauchy–Schwarz gives $`v_j\ge e^{-2Hj-o(b_X Q)}-p^{-2}`$, with the first term exceeding $`p^{-2}e^{b_XQ}`$. At $`z=e^u>1`$ positivity gives $`|J_0(z)|\ge(z-1)z^jv_j-p^{-2}`$. Its normalized log has liminf at least $`u`$, since $`H\to0`$ and $`j/m\to1`$. The same holds for $`J_\omega`$ by $`m^{-1}\ln|1-\omega|\to0`$. Hartogs' upper-limit lemma at the positive real witness gives the last line of (5) for every subsequential limit. [Native support and nonnegative centered returns](the-scaled-resonance-line-for-a-punctured-value-and-derivative-walk.md#a-common-sieve-and-the-native-coefficients)

## Propagating the density around the circle

Let $`W`$ satisfy (5) on the cylinder $`w=u+i\theta`$, $`\theta\bmod 2\pi`$, and set $`\mu=(2\pi)^{-1}\Delta W`$. For $`0<A<u_0`$ put $`\epsilon_A=C e^{-c/A}`$ with the constants in (5). Then
```math
                  h_A(u,\theta)=(1+\epsilon_A)u-W(u,\theta)
                         \quad(0\lt u\lt A)
```
is nonnegative and superharmonic. It may be infinite on a polar set. At $`(A/2,0)`$ it is at most $`A\epsilon_A`$.

First propagate a small disk average horizontally. Use disks of radius $`r=A/20`$ with centers on $`u=A/2`$, consecutive centers separated by at most $`r/2`$. If the mean of $`h_A`$ on one disk is $`M`$, its overlap with the next has a point with $`h_A\le C_2 M`$ because the overlap has area comparable with $`r^2`$. The disk from that point of radius $`2r`$ contains the next disk and stays in the strip. Its mean is bounded by the value at its center. This bounds the next mean by $`C_3 M`$ with an absolute $`C_3`$. The starting disk mean is at most $`A\epsilon_A`$. Consequently at all angles within a fixed $`\theta_0>0`$ of the starting angle the disk means are $`O(A e^{-c/(2A)})`$. Choose $`\theta_0`$ so that $`C_3^{2\theta_0/r+2}e^{-c/A}\ll e^{-c/(2A)}`$. On a slightly shorter open arc this bounds the integral of $`|W-u|`$ over every slab $`t<u<2t`$ by $`O(t^2 e^{-c_3/t})`$ for small $`t`$. Indeed $`|W-u|\le h_A+A\epsilon_A`$, disks cover the angular interval with $`O(1/A)`$ members, and a fixed finite set of comparable choices of $`A`$ covers $`[t,2t]`$ in the radial coordinate.

The initial exponent can be recovered at any interior angle $`\theta_1`$ of an established arc. Fix $`A`$ small enough that $`|\theta-\theta_1|\le A/4`$ is in its interior. For $`A/3<y<2A/3`$, $`0<t<y/4`$, compare $`h_A`$ with the harmonic extension of its nonnegative top data at $`u=y`$ and zero bottom data on $`0<u<y`$. The strip top Poisson kernel on the real angular line is
```math
              \frac{\sin(\pi t/y)}
              {2y[\cosh(\pi(\theta-\phi)/y)+\cos(\pi t/y)]}.
```
This formula follows from the upper half-plane Poisson kernel by the exponential conformal map. Periodize by summing its translates by $`2\pi`$. The resulting kernel is at least $`c_4t/A^2`$ for $`|\theta-\theta_1|,|\phi-\theta_1|\le A/4`$. The comparison applies first to continuous top data bounded by $`h_A(y,\cdot)`$, by the minimum principle on the cylinder. Increasing approximation gives the same lower bound for its lower semicontinuous top values. The bottom liminf is nonnegative. Integrating in $`|\theta-\theta_1|\le A/4`$ and over $`t\in[t_0,2t_0]`$ yields
```math
 \frac{c_5 t_0^2}{A}\int_{|\phi-\theta_1|\le A/4}h_A(y,\phi)\,d\phi
       \le C_4 A\epsilon_A t_0^2+O_{A,\theta_1}(t_0^2 e^{-c_6/t_0}).
```
The right side uses the already established slab estimate on the arc. Taking $`t_0\downarrow0`$ and integrating over the indicated $`y`$ shows that the disk of radius $`A/20`$ centered at $`(A/2,\theta_1)`$ has mean $`O(A\epsilon_A)`$. The constant is absolute, independently of the previous arc and its error exponent. Restart the disk chain at $`\theta_1`$. Each application extends the established arc by at least $`\theta_0/4`$ by taking $`\theta_1`$ a fixed distance just inside its endpoint. Finitely many steps cover the circle. Summing the resulting bounds on dyadic slabs gives absolute $`c_7,C_7>0`$ with
```math
      \int_0^a\int_0^{2\pi}|W(u,\theta)-u|\,d\theta\,du
                    \le C_7 a^2 e^{-c_7/a} \qquad(0\lt a\lt a_0).      \tag{6}
```

Finally put $`u_+=\max(u,0)`$. Against a smooth angular test $`\phi`$ multiply by a radial cutoff $`\psi(u/a)`$ supported on $`|u|<2a`$, equal to one on $`|u|\le a`$ and between zero and one. Pairing the Laplacian of $`W-u_+`$ against this product costs $`O_\phi(e^{-c/a})`$ by (6), including the $`a^{-2}`$ cutoff derivatives. Letting $`a\downarrow0`$ identifies the restriction of $`\mu`$ to $`u=0`$ as $`d\theta/(2\pi)`$. With $`\phi=1`$, positivity and the same cutoff then bound the remaining mass of $`0<u<a`$ by $`C e^{-c/a}`$. There is no mass on $`u<0`$. Subharmonic convergence gives vague convergence of the zero measures along each convergent subsequence of potentials. Portmanteau bounds for open and closed angular regions prove (1), since angular endpoints have zero circle mass. The arc cut out of the unit circle by the disk in (2) has length $`4\arcsin(\eta/2)`$; the rest of that disk is within $`u\le-\ln(1-\eta)`$. Reciprocation changes the sign of the angle and preserves the uniform measure. This proves (2).
