# Which centered period adjoints detect a shell of geodesic returns?

Use the principal unit-marked Salem packet over a totally real field of even degree and its totally definite quaternion algebra split at all finite places. The proper quaternion records $`i`$ have genus probabilities $`\pi_i`$ and marked spinor components $`c(i)\in C`$. Fix one admissible positive shell parameter $`k`$ of UT2. With $`y=\lambda-\lambda^{-1}`$, $`\delta=y^2`$, $`\mathfrak a=yO_E\cap F`$ and $`\xi=\delta k(k+1)\gg0`$, set
```math
 n_i=\#\{z\in\mathfrak a M_i:N_B(z)=\xi\},\qquad
 \mu=\mathbb E_\pi n,\qquad \sigma^2=\mathbb E_\pi(n-\mu)^2 .
```
Each vector counted here is a distinct incoming foot at distance cosine $`H=1+2k_0`$ from the target. Source records are summed, including possible nonidentity lifts of the target. The mean is $`\sigma_1((k(k+1))/\mathfrak r)/M>0`$ in the mass notation of UT1. [Shell parametrization and exact mean](saturated-unit-orthogonal-perpendiculars.md).

**Every shell with positive variance occurs as the principal binary slice of an actual unsmoothed centered period adjoint.** More precisely, there exists an output $`g`$ with
```math
       (\mathcal T_{\rm c}^*g)_{1,i}=n_i-\mu .
                                                                       \tag{SCA1}
```
On each spinor component the fraction of this slice's squared norm on records incident to the shell satisfies
```math
 \frac{\mathbb E_\pi[|n_i-\mu|^2\mathbf1_{n_i>0}\mid c(i)=s]}{\sigma^2}
 \ \ge\ \frac{\sigma^2}{\mu^2+\sigma^2}
 \ \ge\ 1-\frac{\mu}{2}.                                               \tag{SCA2}
```
The last bound is particularly effective for a shell of small mean. The statement concerns the principal slice of the joint adjoint. Its other binary slices can also carry energy.

## Recovering the shell on the original scalar section

Let $`Qb=\sum_i\pi_i b_i\Theta_{i,0}`$ on the quaternion-centered input space $`1^\perp`$. Take the finite diagonal element $`m(t)=\mathrm{diag}(t,t^{-1})`$ with fractional ideal $`\mathfrak t=\mathfrak a^{-1}`$. In relative cusp coordinates the quaternion finite seed is the indicator of $`2\widehat M_i`$. Its diagonal translate is a nonzero class-independent scalar times the indicator of $`2t^{-1}\widehat M_i`$. The Fourier index $`4\xi`$ counts precisely $`2z`$ with $`N_B(z)=\xi`$ and $`z\in\mathfrak t^{-1}M_i=\mathfrak a M_i`$. Its effective norm ideal is $`\mathfrak t^2(\xi)=(k(k+1))/\mathfrak r`$. Consequently the coefficient of $`Qb`$ equals a common nonzero scalar times $`\sum_i\pi_i b_i n_i`$.

The finite change of chart is on the original scalar modular quotient. Strong approximation writes $`m(t)=\gamma_f u`$ for a rational $`\gamma\in\mathrm{SL}_2(F)`$ and an element $`u`$ of a level fixing the scalar sections, shrinking the common level to remove a finite line phase if necessary. Equivalently one may first clear denominators by a base scalar $`d`$, replacing $`\mathfrak t`$ by $`d\mathfrak t`$ and $`\xi`$ by $`d^{-2}\xi`$. Rescaling the vectors gives the same count and effective norm ideal. These are the diagonal convention of MR1 and the literal quaternion coefficient of DCQ3. [Diagonal chart on the original quotient](physical-split-prime-rows-on-the-genus-mean.md#where-a-finite-diagonal-probe-sits-in-the-original-quotient). [Quaternion counts and fractional ideals at a cusp](centered-quaternion-coefficients-across-diagonal-cusps.md).

On the principal input slice the product map is $`Qb\mapsto\widetilde H_1Qb`$, with the binary probability normalization of AC6. The principal scalar binary factor has nonzero unit-index coefficient $`2/L`$ by AC2. If the product vanishes in the physical output norm, its holomorphic section vanishes on the entire connected archimedean chart. The binary factor is nonzero on an open set, so the identity theorem implies $`Qb=0`$ throughout that chart. Strong approximation on the common level gives the same identity at $`m(t)`$. In particular $`\sum_i\pi_i b_i n_i=0`$. Thus $`n-\mu`$ is orthogonal to the kernel of the centered principal slice map. Its input dimension is finite, so its orthogonal kernel complement is its adjoint range. The adjoint of the slice map is restriction of the actual joint adjoint to that slice, with a fixed scalar if the slice uses conditional probability. Rescaling $`g`$ absorbs this scalar and proves (SCA1). [Physical product AC6 and principal coefficient AC2](all-binary-genus-covariance.md).

## A bound for every output and any finite set of shells

Let $`p_i=(\mathcal T_{\rm c}^*g)_{1,i}`$ be **any** principal slice and let $`n_1,\ldots,n_j`$ be the uncentered counts of finitely many shells. Define $`E`$ as the union of their incident targets. Their Gram matrix and their inner products with $`p`$ are unchanged when restricted to any component with its conditional probability. Indeed the Fourier coefficient above is a linear functional on the finite-dimensional span of the scalar quaternion theta sections. Its row vector therefore lies in the span of their evaluation rows, and the adjoint values lie in the corresponding span with centering. The two-test identity, its polarization and its one-test form give the claimed inner products, with conjugates taken consistently. [One- and two-test identities on every geometric component](spinor-component-energy-of-the-quaternion-period.md).

Equip the full label space with its genus probability inner product. Let $`\Pi`$ be the orthogonal projection onto the span of the *uncentered* counts $`n_1,\ldots,n_j`$. In the conditional norm on each component, the vector $`(\Pi p)|_s`$ is the projection of $`p|_s`$ onto the restrictions of the same counts. This follows by testing the residual against each count and using the equality of the Gram matrices. Its conditional squared norm is $`\|\Pi p\|_\pi^2`$. Since every vector in that span vanishes off $`E`$, one obtains the unsmoothed estimate
```math
       \mathbb E_\pi[|p|^2\mathbf1_E\mid c(i)=s]\ \ge
                                   \ \|\Pi p\|_\pi^2.                     \tag{SCA3}
```
For (SCA1) and one shell the right side equals $`\sigma^4/(\mu^2+\sigma^2)`$. The full conditional slice energy is $`\sigma^2`$. Also each counted vector is nonzero and occurs with its negative, so $`n_i^2\ge2n_i`$ and $`\mu^2+\sigma^2\ge2\mu`$. This proves (SCA2).

If the arithmetic family satisfies the ultraparallel-lift hypothesis of TS3, a shell with height $`H`$ bounds the **individual** embedded collar on every incident record. Write $`B`$ for its target and $`A`$ for the other lift. The pure primitive translation on $`A`$ of length $`L`$ takes $`B`$ to a distinct lift of $`B`$ itself. The two transported tangents agree, so TS3 gives their distance cosine $`f(H)=2\sinh^2(L/2)(H^2-1)-1>1`$. Hence the embedded radius of $`B`$ is at most $`\tfrac12\mathop{\mathrm{arcosh}} f(H)`$ even if the record of $`A`$ is omitted from a choice of tubes. For the finite union use the largest shell height. Thus the conditional energy of a principal slice on targets with larger embedded radii is at most $`\|p\|_\pi^2-\|\Pi p\|_\pi^2`$. The geometric implication uses genuine self-translates, whereas the original shell can contain pairs with different record labels. [Translation to a self-return at the second endpoint, TS3](transferring-parallel-perpendiculars-to-self-returns.md#the-translation-and-its-fibers).

At the full lattice stabilizer there is also an unconditional individual radius bound $`\mathop{\rm arcosh}H`$ for each incident target, obtained by doubling the original perpendicular with the normal involution of its other endpoint. This applies for arbitrary positive transverse separation. [Doubling and Fourier projections for individual collars](individual-collars-from-quaternion-fourier-coefficients.md).

## Cost of realizing a prescribed slice

The existence in (SCA1) gives a direction. If $`Dg=(\mathcal T_{\rm c}^*g)_{1,\cdot}`$ with conditional genus norm on this slice, the least squared output norm realizing a nonzero centered shell $`b`$ is $`\langle b,(DD^*)^\dagger b\rangle_\pi`$, where the dagger is the Moore–Penrose inverse on the slice range. Rescaling to a unit output preserves (SCA2) and scales the absolute energy by the reciprocal of that least cost. The argument supplies no uniform bound on this inverse, on the fraction of total joint energy in the principal slice, or on projections of arbitrary outputs onto the shell span.
