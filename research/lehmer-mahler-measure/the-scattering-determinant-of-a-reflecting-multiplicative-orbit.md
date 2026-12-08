# Counting scattering resonances of long multiplicative runs

Fix a prime $`p`$, a multiplier $`x`$ of order $`q`$, and a coset of $`\langle x\rangle`$ in $`\mathbb F_p^\times`$. Join consecutive sites under multiplication by $`x`$. Mark a site $`h`$ as inside if $`\|h/p\|\le\rho`$, where the norm is the distance to the nearest integer. Suppose the cycle has at least one exit. Let $`g`$ run through its successive exit-to-exit lengths, with one entry for every gap. Thus $`\sum_g g=q`$, and the fraction of starts with $`t`$ consecutive inside sites is $`R(t)=q^{-1}\sum_g(g-t)_+`$ for integer $`t\ge1`$. The same formulas hold on a union of cycles on writing $`q`$ for their total length.

Fix a reflection amplitude $`0<a<1`$ and put $`\kappa=-\ln a`$. On the two orientations of every edge, propagate a wave forward at an inside site. At an exit reverse the incoming wave and multiply its amplitude by $`a`$. Call the resulting matrix on the $`2q`$ directed edges $`U_a`$. The loss at each incoming direction is realized by its own exterior channel, using the unitary two-channel matrix with rows $`(a,\sqrt{1-a^2})`$ and $`(\sqrt{1-a^2},-a)`$. This is a reflecting open version of the multiplicative orbit. The binary affine walk with a single state deleted has a different determinant. Directed-edge evolution and scattering determinants are standard for open quantum graphs. [Kottos and Smilansky, *Quantum graphs: a simple model for chaotic scattering*](https://arxiv.org/abs/nlin/0207049)

## An exact circle integral at the binary width

During a round trip across a gap of length $`g`$ a wave uses $`2g`$ directed edges and undergoes two reflections. These directed cycles partition the edge basis, including for adjacent exits. The internal eigenvalues, counted with their multiplicities, and the determinant in the inverse spectral variable are therefore
```math
 \lambda_{g,k}=e^{-\kappa/g}e^{\pi i k/g}\quad(0\le k\lt2g),\qquad
 D(z)=\det(I-zU_a)=\prod_g(1-a^2 z^{2g}).
```
For each gap, transmission through its endpoint channels is nonzero. The external scattering response between the two ends contains a nonzero constant times $`z^g/(1-a^2z^{2g})`$ by the round-trip series. Thus the reciprocal eigenvalues are actual poles of channel responses. For every $`\sigma>0`$, the circular log-determinant integral is
```math
 \frac1{2\pi}\int_0^{2\pi}\ln|D(e^{\sigma+i\phi})|\,d\phi
    =2\sum_g(\sigma g-\kappa)_+ .
```
Indeed the circular mean of $`\ln|1-b e^{ik\phi}|`$ is $`\ln^+ b`$ for $`b>0`$ and each positive integer $`k`$. At $`b=1`$ the logarithmic singularities are integrable and the same value is obtained by a radial limit. In particular the integral divided by $`2q\sigma`$ at $`\sigma=\kappa/t`$ equals $`R(t)`$ exactly. The right derivative of the circular mean, divided by $`2q`$ at this point is the normalized number of eigenvalues of modulus at least $`e^{-\kappa/t}`$. The corresponding left derivative counts the strict inequality. The possible jump consists of the eigenvalues for gaps of length exactly $`t`$.

Put $`n=\lceil\log_2 p\rceil`$ and use $`\rho=1/5`$. Lehmer's conjecture is equivalent to a uniform bound $`p^{-\delta}`$ for some $`\delta>0`$ on the normalized integral at $`t=n`$, at every sufficiently large prime and every $`x`$ with $`q>\sqrt p`$. The same equivalence holds for the normalized count in the strict exterior annulus $`|\lambda|>e^{-\kappa/n}`$. Indeed the fraction $`F`$ of the $`2q`$ eigenvalues there satisfies
```math
 R(n)\le F=q^{-1}\sum_{g>n}g\le(n+1)R(n).
```
One prescribed coset per multiplier suffices. For the forward implication the binary support criterion yields linearly many dissociated positions and the positive cosine test bounds $`R(n)`$ on every such coset. Conversely write $`Y_n`$ for the number of distinct binary subset sums of the first $`n`$ powers. Their collision probability is at least $`1/Y_n`$. The compact Fourier test gives $`R(n)\ge Y_n^{-C}-p^{-\eta}`$ on each coset with this order bound, for absolute $`C,\eta>0`$. A power saving for one coset therefore forces a power lower bound for $`Y_n`$. Each coset has exits at these orders for sufficiently large primes. [Binary-width equivalence and gap estimates](the-time-delays-of-a-multiplicative-orbit-leaving-the-central-arc.md#the-exponential-moment-needed-at-the-binary-width) · [Compact Fourier test on a coset](how-much-fair-binary-collision-mass-stays-away-from-the-fourier-zeros.md#a-compactly-supported-fourier-test)

Even the positive real ray in that annulus gives the same power-saving criterion. Each gap longer than $`n`$ contributes exactly one positive eigenvalue. If $`B`$ is their number then $`B/(2q)\le F\le 2g_{\max}B/(2q)`$. The uniform gap bound gives $`g_{\max}=p^{o(1)}`$ at these orders. The current unconditional upper bound for $`R(n)`$ is $`\exp[-c n(\ln\ln n/\ln n)^3]`$. The fixed positive exponent $`\delta`$ remains open. Dyatlov and Jin obtain annular upper bounds for open quantum baker maps with arithmetic Cantor trapped sets. Here the round-trip calculation identifies the arithmetic orbit statistic that would have to supply a uniform upper bound. [Uniform gap bound](the-time-delays-of-a-multiplicative-orbit-leaving-the-central-arc.md) · [Dyatlov and Jin, *Resonances for open quantum maps and a fractal uncertainty principle*](https://arxiv.org/abs/1608.02238)

## The limiting mass in a sector one mode wide

There is a nonzero limiting measure even in sectors narrowing around the positive real axis on the scale of one angular spacing. Take a fixed Salem source from the Coxeter family in the critical-delay calculation, $`0<\rho<1/6`$, $`H=\ln\alpha`$, $`L=\lfloor\ln p/H\rfloor`$, and pool the nonzero cycles, so $`q=p-1`$. Take reducing primes tending to infinity with the source fixed. For every internal eigenvalue define $`g(\lambda)=\kappa/(-\ln|\lambda|)`$ and take $`\arg\lambda`$ in $`(-\pi,\pi]`$. For any continuous compactly supported function $`f`$ on $`[0,\infty)\times\mathbb R`$, one has
```math
 \lim_{p\to\infty}\frac1{qL}
   \sum_\lambda e^{H g(\lambda)}
      f\left(\frac{g(\lambda)}L,\frac L\pi\arg\lambda\right)
 =\mathcal A\sum_{k\in\mathbb Z}\int_0^1 f(u,k/u)\,du .                \tag{1}
```
Here $`\mathcal A`$ is the positive critical delay coefficient of that source. Values assigned to the integrands at $`u=0`$ do not affect the integrals. The atom at zero angle from each gap survives this scaling. Other angles are indexed by $`k`$ and their locations depend on the radial coordinate. [Critical delay coefficient and source family](the-critical-delay-mass-in-growing-salem-degree.md)

To see this, write $`d_g`$ for the number of gaps of length exactly $`g`$, divided by $`q`$. Then $`d_g=R(g-1)-2R(g)+R(g+1)`$ for $`g\ge1`$, with $`R(0)=1`$. The fixed-source survivor calculation gives $`R(t)=O(e^{-Ht})`$, $`g_{\max}=L+O(1)`$ and, when $`t`$ and $`L-t`$ both tend to infinity,
```math
 e^{Ht}R(t)=a_t+o(1).
```
Here $`a_t`$ is a continuous function evaluated along a uniquely ergodic rotation on the neutral torus and the finite set of residues visited, with mean $`\bar a=\mathcal A/(2\cosh H-2)`$. On the interior range, $`e^{Hg}d_g=e^H a_{g-1}-2a_g+e^{-H}a_{g+1}+o(1)`$. The right side before the error has mean $`\mathcal A`$. Also $`e^{Hg}d_g`$ is uniformly bounded, including at the ends. Summing against a continuous test of $`g/L`$ shows that $`L^{-1}\sum_{g\ge1} e^{Hg}d_g\,\delta_{g/L}`$ converges weakly to $`\mathcal A`$ times Lebesgue measure on $`[0,1]`$. One may partition an interior interval into a fixed number of subintervals, use the rotation mean on each, and then send the mesh to zero. The two end strips of relative length $`\epsilon`$ cost $`O(\epsilon)`$.

For a gap with $`g/L=u`$, the angles in the scaling of (1) have coordinates $`k/u`$ for integers $`-g<k\le g`$. On the support of the test only boundedly many $`k`$ occur, since $`g_{\max}/L\to1`$. For each nonzero $`k`$ the angular support keeps $`u`$ away from zero. For $`k=0`$ one just uses the test $`f(u,0)`$. The weak convergence proves (1). For example, in a radial band $`u_0\le g/L\le u_1`$ with $`0<u_0<u_1\le1`$, the critical sum on the positive real ray divided by $`qL`$ tends to $`\mathcal A(u_1-u_0)`$. Every macroscopic radial band contributes positive mass at a fixed source. Across this family the same coefficient satisfies $`\ln\mathcal A=-\tfrac12 d\ln d+O_\rho(d)`$ as the Salem degree $`d`$ grows.
