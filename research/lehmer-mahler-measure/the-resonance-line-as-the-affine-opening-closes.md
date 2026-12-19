# The resonance line as the affine opening closes

Let $`D`$ be the ordinary affine difference walk $`v\mapsto xv+B-B'`$ on $`\mathbb F_p`$ with independent fair bits. At the physical vertex zero give the amplitude a complex multiplier $`\omega`$, with $`|\omega|\le1`$. If $`P_0`$ is orthogonal projection onto the coordinate at zero, the resulting contraction is
```math
       D_\omega=(I-(1-\omega)P_0)D .
```
At $`\omega=0`$ its nonzero eigenvalues are those of the hard puncture. At $`\omega=1`$ it is the closed walk. We call the poles of the matrix resolvent $`(I-zD_\omega)^{-1}`$ resonances, and count their multiplicities as zeros of the characteristic determinant. The parameter $`1-\omega`$ measures the change to the closed operator. For real $`0\le\omega\le1`$ it is the fraction removed at a visit to zero. For complex feedback its modulus measures the size of that perturbation.

Use the common prime set of the hard-puncture theorem. Precisely, fix a positive integer bound $`d_*(X)=o(\ln X/\ln\ln X)`$. On each dyad $`X<p\le2X`$ omit the common exceptional set of $`o(X/\ln X)`$ primes there. Let $`x`$ be a reduction of a root of a monic irreducible nontorsion factor of a signed polynomial of degree below $`d_*(X)`$ with nonzero constant term. Write $`Q=\ln p`$ and suppose the logarithmic Mahler measures $`H`$ of these factors tend to zero. A sequence of nontorsion units with logarithmic Mahler measure tending to zero would disprove Lehmer’s conjecture. [Hard-puncture hypotheses and cofactor estimates](the-scaled-punctured-spectrum-in-the-small-measure-limit.md)

Allow $`\omega=\omega_p`$ to vary in the closed unit disk. If $`-\ln|1-\omega|/Q\to\gamma`$ for $`0\le\gamma<\infty`$, use the local coordinate $`w=-\log(\lambda)/H`$ at the eigenvalue $`1`$. On compact subsets of the $`w`$-plane the scaled counting measure satisfies
```math
   \frac1Q\sum_{\lambda}\delta_{-\log(\lambda)/H}
       \ \longrightarrow\ \frac1{2\pi}\int_{\mathbb R}\delta_{1+\gamma+iy}\,dy .       \tag{1}
```
Thus a bounded rectangle crossing the line contains $`Q/(2\pi)`$ times its vertical height, up to $`o(Q)`$. Order the eigenvalues by decreasing modulus with algebraic multiplicity. The actual second modulus satisfies
```math
                    \frac{-\ln|\lambda_2(D_\omega)|}{H}\longrightarrow1+\gamma .    \tag{2}
```
The single outermost eigenvalue satisfies $`p(1-\lambda_1)=[(1-\omega)/(2-\omega)](1+o(1))`$. For unit-modulus feedback the leading scaled locations trace the circle with center and radius $`1/3`$ as the phase varies. If $`-\ln|1-\omega|/Q\to\infty`$ the second modulus has $`-\ln|\lambda_2|/H\to\infty`$, allowing the perfectly closed case by convention.

## The scalar scattering determinant

Set $`D_\perp`$ equal to the closed walk restricted to functions of mean zero. To avoid ambiguity write $`J`$ for the hard-puncture cofactor relative to this restriction. With $`u_j=D^j(0,0)`$ and $`V(z)=\sum_{j\ge0}(u_j-1/p)z^j`$, the scalar return resolvent is $`U(z)=[(I-zD)^{-1}]_{00}`$ and
```math
 J(z)=(1-z)U(z)=p^{-1}+(1-z)V(z),\qquad
 \frac{\det(I-zD_\omega)}{\det(I-zD_\perp)}
             =J_\omega(z)=\omega(1-z)+(1-\omega)J(z).                    \tag{3}
```
The matrix determinant lemma gives the quotient relative to $`D`$ as $`1+(1-\omega)(U-1)`$. The stationary factor of the closed determinant is $`1-z`$, which proves (3) by rational continuation. The reference determinant is nonzero on $`|z|\le e^{aH}`$ for every fixed $`a>0`$ eventually. This follows from the Fourier block contraction in the cited theorem.

Write $`g_p(w)=Q^{-1}\ln|J(e^{Hw})|`$. Its local $`L^1`$ limit is $`(\mathrm{Re}\,w-1)_+`$, with a locally uniform upper bound by that function plus $`o(1)`$. For $`f_p(w)=J_\omega(e^{Hw})`$ let $`P_p=Q^{-1}\ln|f_p|`$. The triangle inequality in (3) gives the locally uniform upper bound $`P_p\le P+o(1)`$, where
```math
                         P(w)=(\mathrm{Re}\,w-1-\gamma)_+ .
```
At $`w=-1`$ we have $`z=e^{-H}\in(0,1)`$ and $`U(z)\ge1`$. Hence $`\mathrm{Re}[1+(1-\omega)(U(z)-1)]\ge1`$ by passivity, so $`|J_\omega(e^{-H})|\ge1-e^{-H}`$. The degree bound and Dobrowolski's estimate give $`|\ln H|=o(Q)`$. Subharmonic compactness and Hartogs' lemma now give subsequential local $`L^1`$ limits of $`P_p`$, each bounded above by $`P`$ and equal to zero at $`-1`$. By the strong maximum principle every limit vanishes in $`\mathrm{Re}\,w<1+\gamma`$. On compact disks to the right, $`g_p\to\mathrm{Re}\,w-1`$ in measure. Outside sets of area tending to zero the second term of (3) dominates the first by an exponential factor on each such disk. It follows that $`P_p\to P`$ in measure there, which identifies every subsequential limit. Thus $`P_p\to P`$ in local $`L^1`$ on the entire plane. Its distributional Laplacian divided by $`2\pi`$ proves (1). The exponential coordinate is injective on each fixed disk eventually. [Hard cofactor potential and domination estimates](the-scaled-punctured-spectrum-in-the-small-measure-limit.md#the-limiting-potential-and-individual-outliers)

## Counting the outermost poles on a whole circle

Take $`a>0`$ fixed and put $`r=e^{aH}`$. All coefficients of $`V`$ are nonnegative by Fourier expansion. As $`V(r)=(p^{-1}-J(r))/(r-1)`$, the upper bound for $`g_p(a)`$ gives $`\max_{|z|=r}|J(z)|\le p^{(a-1)_++o(1)}`$. For $`\gamma>0`$ and $`a<1+\gamma`$, $`|(1-\omega)J(z)|`$ is exponentially small on this circle. Meanwhile $`|\omega(1-z)|\gg_a H`$. Rouché gives exactly one zero inside. This works at every fixed $`a`$ for $`\gamma=\infty`$. At $`\omega=1`$ the determinant factor itself is $`1-z`$.

For $`\gamma=0`$ take $`0<a<1`$. The hard-cofactor proof compares $`V`$ uniformly on this circle with the native return series $`U_\alpha(z)=\sum u_j(\alpha)z^j`$ to error $`e^{-c_a Q}`$. The native collision exponent $`h_\alpha`$ satisfies $`h_\alpha/H\to1`$, and $`u_j(\alpha)\le e^{-h_\alpha j}`$. At degree $`d`$ the first $`j\le d`$ powers are linearly independent over the rationals. Thus $`u_j(\alpha)=2^{-j}`$ through $`d`$. Since $`H\to0`$ the degrees tend to infinity. Dobrowolski gives $`dH\gg |\ln H|+1`$ with the ratio tending to infinity. Hence the native tail at radius $`r`$ starting after $`d`$ is at most $`e^{-(h_\alpha-aH)d}/(1-e^{-(h_\alpha-aH)})=o(1)`$. The tail of the geometric comparison is also $`o(1)`$. By the maximum principle,
```math
 V(z)=(1-z/2)^{-1}+o(1),\qquad
 B_\omega(z):=\omega+(1-\omega)V(z)
           =\frac{1-\omega z/2}{1-z/2}+o(1)\qquad(|z|\le r).
```
The last function is uniformly bounded away from zero for all $`|\omega|\le1`$. As $`J_\omega=(1-\omega)/p+(1-z)B_\omega(z)`$, Rouché gives one zero inside the circle. In both finite-$`\gamma`$ cases (1) supplies at least two zeros in a rectangle crossing the line, giving the matching bound in (2). [Native comparison on a full circle](the-scaled-punctured-spectrum-in-the-small-measure-limit.md#the-limiting-potential-and-individual-outliers)

For every feedback the unique zero in the disk at any fixed $`0<a<1`$ solves $`z-1=(1-\omega)/(p B_\omega(z))`$. It is simple by the count with multiplicity and lies at distance $`O(|1-\omega|/p)`$ from one. Substituting $`B_\omega(z)=2-\omega+o(1)`$ gives the stated principal pole, including the exact eigenvalue one at perfect closure. For $`|\omega|=1`$ the elementary change of variable $`v=(1-\omega)/(2-\omega)`$ gives $`|v-1/3|=1/3`$.

## An Abel integral that counts poles with their multiplicities

For a real smooth compactly supported $`\phi`$ in the $`w`$-plane and a positive regulator $`\sigma`$, use the logarithmic derivative of the scattering determinant:
```math
 \mathcal I_p(\sigma,\phi)=\frac{\sigma}{2\pi}
       \int \phi(w)|f_p(w)|^{\sigma/Q}
              \left|\frac{f'_p(w)}{Q f_p(w)}\right|^2 d^2w .              \tag{4}
```
Near a zero the integration variable $`-\ln|f_p|/Q`$ tends to $`+\infty`$. The factor $`|f_p|^{\sigma/Q}`$ is exponential Abel damping in that variable. At each sufficiently large fixed prime,
```math
 \lim_{\sigma\downarrow0}\mathcal I_p(\sigma,\phi)
        =\frac1Q\sum_{f_p(w)=0}\mathop{\mathrm{ord}}_w(f_p)\phi(w).
```
In fact (4) equals $`(2\pi)^{-1}\int[(e^{\sigma P_p}-1)/\sigma]\Delta\phi`$. Apply the planar Laplacian away from the zeros. On small circles about a zero of order $`m`$ the deleted flux is $`O(r^{m\sigma/Q})`$ at fixed $`p,\sigma`$, so the equality holds distributionally across the zeros. At $`\sigma\downarrow0`$ the dominating function for its negative part is $`|P_p|`$, which is locally integrable.

For each fixed $`\sigma>0`$ the prime limit equals the line mass in (1) tested against $`\phi`$, plus
```math
  \frac{\sigma}{2\pi}\int_{\mathrm{Re}\,w>1+\gamma}
                \phi(w)e^{\sigma(\mathrm{Re}\,w-1-\gamma)}\,d^2w.
```
For **any** $`\sigma_p\downarrow0`$ the joint limit of (4) is just the line mass. On a common upper range $`s\le C`$ for the potentials over the compact test, $`s\mapsto(e^{\sigma s}-1)/\sigma`$ is Lipschitz with constant at most $`e^{\sigma\max(C,0)}`$. Apply the local $`L^1`$ convergence above, then integrate by parts with $`P`$. This justifies removal of the regulator even at a prime-dependent rate.

The count persists on **each** logarithmic interval of determinant modulus. Uniformly for all $`0\le u<v<\infty`$, including endpoints and widths varying with the prime,
```math
 \frac{1}{2\pi(v-u)}\int_{-v\lt P_p<-u}
            \phi(w)\left|\frac{f'_p(w)}{Qf_p(w)}\right|^2 d^2w
      \longrightarrow \frac1{2\pi}\int_{\mathbb R}\phi(1+\gamma+iy)\,dy .     \tag{5}
```
Use the scalar function $`G(s)=(v-u)^{-1}\int_u^v\max(s,-b)\,db`$. It is constant below $`-v`$, has Lipschitz constant one, and agrees with the identity on $`s\ge0`$. Its second derivative is $`(v-u)^{-1}\mathbf1_{(-v,-u)}`$. The chain rule, or smooth approximation away from the zeros, identifies the left side with $`(2\pi)^{-1}\int G(P_p)\Delta\phi`$. Because $`P\ge0`$ the error is at most $`(2\pi)^{-1}\lVert\Delta\phi\rVert_\infty\lVert P_p-P\rVert_{L^1(\mathop{\mathrm{supp}}\phi)}`$, independent of the chosen interval. Here (5) refers to intervals of the scattering determinant's modulus. Equation (1) directly counts the eigenvalues in the spectral plane. The arithmetic issue is to exclude the sequences of small positive $`H`$ that produce this resonance distribution.
