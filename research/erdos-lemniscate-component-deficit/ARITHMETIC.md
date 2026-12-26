# Harmonic measure and the component deficit in every degree

OpenAI Codex and Cinna Davis · 26 December 2026

## 1. An estimate for each degree

Let $`T=\bigcup_{i=1}^s\Gamma_i`$ be the union of the boundaries of $`s\ge1`$ pairwise disjoint **closed Jordan domains**. Assume that the boundaries are regular real-analytic curves and that $`\mathop{\mathrm{cap}}(T)=1`$. We place all zeros on the curves. For a monic polynomial $`P`$ of degree $`n`$ with these zeros, repetitions allowed, let $`N_{\lt}(P)`$ and $`N_{\le}(P)`$ count the connected components of $`\{|P|\lt1\}`$ and $`\{|P|\le1\}`$, respectively. Write

```math
\Delta_n^\star(T)=n-\max_P N_\star(P),\qquad \star\in\{\lt,\le\}.
```

Let $`\omega`$ be the equilibrium probability of $`T`$, or harmonic measure from infinity. Define

```math
p_i=\omega(\Gamma_i),\qquad
\kappa_n=\max_{1\le i\le s}\mathop{\mathrm{dist}}(np_i,\mathbb Z).
```

**Theorem 3.** For both choices of sublevel and every integer $`n\ge1`$,

```math
\boxed{\quad 1+\Delta_n^\star(T)\asymp_T 1+\sqrt{n\kappa_n}.\quad}
\tag{A1}
```

The comparison constants depend only on $`T`$. In each degree the construction gives one polynomial with distinct zeros and $`n-N_{\le}(P)\le C_T(1+\sqrt{n\kappa_n})`$, hence the same bound on $`n-N_{\lt}(P)`$.

In particular the loss is bounded along a sequence of degrees if and only if $`n\kappa_n`$ is bounded there. On a single curve this holds in every degree. If all masses are rational with least common denominator $`q`$, the loss is bounded on multiples of $`q`$ and has order $`\sqrt n`$ on the remaining degrees, where $`\kappa_n\ge1/q`$. The additive ones in (A1) allow zero loss. The estimate does not decide exact separation in the bounded range.

The theorem numbering continues that of *The component deficit of polynomial lemniscates on two ovals*, <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-lemniscate-component-deficit/PROOF.md>. We refer to this paper as the companion. Its Theorem 2, (14), gives the required lower bound and an upper bound $`C_T\sqrt n`$. Here we sharpen the upper bound when $`\kappa_n`$ is small.

### Earlier work

Paul Erdős asked about bounded and sublinear loss in *Extremal problems on polynomials* (1976), §2, pp. 347–348, <https://users.renyi.hu/~p_erdos/1976-12.pdf#page=1> and <https://users.renyi.hu/~p_erdos/1976-12.pdf#page=2>.

Jaime Nistal with OpenAI Codex proved sublinear loss for open components on every compact set of capacity one. Their proof perturbs equilibrium to obtain positive potential on most of the mass. The strict inequalities on the separating circles give the same conclusion for closed components. See Theorem 1.1, Proposition 4.2 and Lemma 5.1, <https://conjectures.nist.al/papers/ghra-capacity-one/paper.pdf#page=2>, <https://conjectures.nist.al/papers/ghra-capacity-one/paper.pdf#page=4> and <https://conjectures.nist.al/papers/ghra-capacity-one/paper.pdf#page=6>.

Paul Erdős, Fritz Herzog and George Piranian asked about exact separation in *Metric properties of polynomials*, Problem 6, p. 139, <https://users.renyi.hu/~p_erdos/1958-05.pdf#page=15>. The variant at <https://lefttosolve.com/p/Erdos1042.erdos_1042.variants.universal> asks for all $`n`$ open components infinitely often for every closed set of transfinite diameter one contained in no closed unit disk. Theresa Barton (@tbarton16) submitted a two-circle counterexample, <https://github.com/lefttosolve2/open-math-agents/pull/16365>. Cameron Lyons (@Cameron-Lyons) gave a shorter proof, <https://github.com/lefttosolve2/open-math-agents/pull/126047>.

Moving all the zeros of one component in their one-zero displacement argument already gives a square-root obstruction in odd degrees on suitable symmetric circles. This extension is detailed in <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-lemniscate-component-deficit/REVIEW.md>. Section 2 of the companion adapts the method to two polynomial ovals.

Vilmos Totik used precisely $`\kappa_n`$ in *Chebyshev polynomials on a system of curves*, (1.3) and Theorem 1.4, <https://publicatio.bibl.u-szeged.hu/4415/1/Chebyshevoncurves.pdf#page=3> and <https://publicatio.bibl.u-szeged.hu/4415/1/Chebyshevoncurves.pdf#page=4>. His (2.24) bounds an integer discrepancy using a small excess of the Chebyshev norm, <https://publicatio.bibl.u-szeged.hu/4415/1/Chebyshevoncurves.pdf#page=10>. In our capacity-one setting, a monic polynomial of positive degree with every zero on the curves has norm at least $`1+c_T`$ by Totik's *Polynomials with zeros on systems of curves*, Theorem 1.1, <https://publicatio.bibl.u-szeged.hu/5841/1/minimalonsystems.pdf#page=2>.

For example, on $`|Q|=1`$ with $`Q(z)=z^2-100`$, the polynomial $`Q^m+1`$ has all $`2m`$ open components and supremum norm two. See Subhajit Ghosh and Koushik Ramachandran, Proposition 2.3 and (41), <https://arxiv.org/pdf/2312.13673#page=5> and <https://arxiv.org/pdf/2312.13673#page=17>, and Section 3 of the companion for this example.

Totik's proof of Theorem 1.3 in *Chebyshev polynomials on a system of curves* also supplies systems of circles with $`\kappa_n\ge c_s n^{-1/(s-1)}`$ for all $`n`$ when $`s\ge2`$, <https://publicatio.bibl.u-szeged.hu/4415/1/Chebyshevoncurves.pdf#page=11> and <https://publicatio.bibl.u-szeged.hu/4415/1/Chebyshevoncurves.pdf#page=12>.

### Lower bound and plan of the construction

Let $`M`$ be the largest number of zeros in one open component, counted with multiplicity, and $`k_i`$ the number on $`\Gamma_i`$. Equations (2) and (13) of the companion give

```math
N_{\le}(P)\le N_{\lt}(P)\le n+1-M,\qquad
\kappa_n\le\max_i|k_i-np_i|\le C_T M^2/n .
```

Therefore $`1+n-N_\star(P)\ge M\ge\max\{1,\sqrt{n\kappa_n/C_T}\}`$. Taking the minimum over $`P`$ proves the lower bound in (A1).

For the converse we first construct a measure of mass $`n`$ with integer mass on each curve. Its logarithmic potential will be positive off one short arc per curve and in a neighborhood whose width grows with the distance from that arc. We then replace each unit of mass by a zero. Far from the exceptional arc the positive margin can be of order $`1/n`$. To preserve it we compute the contribution of a circular grid exactly and estimate only the error in transporting that grid to our curves. Close to the arc the transport has larger derivatives, and there we need a stronger lower bound for the potential.

## 2. Prescribing the mass on each curve

We use the coordinates and identities of Section 4 of the companion, from the start of “Boundary coordinates and measures” through the definition of the indicator measures following (16). Let $`\phi_i`$ map the disk conformally onto the interior of $`\Gamma_i`$. The maps are univalent on slightly enlarged disks with disjoint images. Use the original angle $`\theta`$ in $`\phi_i(e^{\mathrm i\theta})`$ and normalized angular measure $`d\lambda(\theta)=d\theta/(2\pi)`$. Write $`b_i`$ for the strictly positive real-analytic density of $`\omega`$ on this circle relative to $`d\lambda`$. With the sign convention

```math
U_\sigma(z)=\int_T\log|z-a|\,d\sigma(a)
```

we have $`U_\omega=G\ge0`$, where $`G`$ is the exterior Green function with pole at infinity, extended by zero on the closed domains.

For smooth real boundary data $`H`$ let $`V`$ denote the continuous function harmonic off $`T`$, including at infinity, with trace $`H`$. Put $`\nu_H=(2\pi)^{-1}\Delta V`$. By (15) of the companion its angular density is the exterior radial derivative of $`V\circ\phi_i`$ minus the interior one, both taken in the direction of increasing radius at radius one. Equation (16) and its preceding flux calculation give

```math
\nu_H(T)=0,\qquad U_{\nu_H}=V-V(\infty),\qquad
V(\infty)=\int_T H\,d\omega .
\tag{A2}
```

Write $`\nu_j=\nu_{\mathbf1_{\Gamma_j}}`$ and $`b_{ji}`$ for its real-analytic density on curve $`i`$. We have $`\sum_j\nu_j=0`$ by linearity. Reciprocity gives

```math
\nu_H(\Gamma_j)=\int U_{\nu_j}\,d\nu_H
=\int U_{\nu_H}\,d\nu_j=\int H\,d\nu_j .
\tag{A3}
```

Indeed both measures have total mass zero, and their bounded densities and the local integrability of the logarithm justify the interchange.

### The scale of the exceptional arcs

Work first with large $`n`$. Choose integers $`k_i`$ with sum $`n`$ and $`|k_i-np_i|\le s\kappa_n`$. If $`\kappa_n\lt1/s`$, rounding to nearest integers works since their sum differs from $`n`$ by an integer of magnitude less than one. Otherwise round down and then round up enough of the nonintegral entries to achieve the sum. In particular $`k_i\asymp_T n`$. Set

```math
E=\max\{\kappa_n,1/n\},\qquad
\delta=D\sqrt{AE/n},\qquad
N=n\delta=D\sqrt A\max\{1,\sqrt{n\kappa_n}\}.
\tag{A4}
```

We choose a large $`D`$ to ensure positivity of the density, then a large $`A`$ depending also on $`D`$ to control discretization, and finally take $`n`$ large enough that $`\delta`$ is small. Constants denoted by $`c_T,C_T`$ may change from line to line. Until the final count they are uniform for large $`D,A`$ and small $`\delta`$. In particular $`N`$ can have a large fixed lower bound without tending to infinity.

We use the Poisson kernel for radius $`e^{-b}`$ and a signed sum of these kernels,

```math
\begin{aligned}
L_b(\theta)&=\frac{\sinh b}{\cosh b-\cos\theta}
=\sum_{\ell\in\mathbb Z}e^{-b|\ell|}e^{\mathrm i\ell\theta},\qquad b>0,
\\ B_\delta&=J L_\delta-\sum_{r=1}^\infty 2^{-r/2}L_{2^r\delta},
\qquad J=1+\sum_{r=1}^\infty 2^{-r/2}.
\end{aligned}
\tag{A5}
```

For fixed $`\delta`$ the series defines a real-analytic function by normal convergence on smaller strips in $`|\Im\theta|\lt\delta`$. Its mean is one and its $`L^1(d\lambda)`$ norm is bounded independently of $`\delta`$. By summability of the weights and the Poisson approximation to the identity, $`B_\delta\,d\lambda`$ converges weakly to unit mass at zero.

### Solving for the amplitudes

Choose boundary values

```math
H_i(\theta)=H(\phi_i(e^{\mathrm i\theta}))
=AE\big(1-c_i B_\delta(\theta)\big).
```

We claim that $`c_T\le c_i\le C_T`$ can be chosen so that

```math
\int H\,d\omega=0,\qquad
\int H\,d\nu_j=k_j-np_j\quad(1\le j\le s).
\tag{A6}
```

Keep the first equation and the equations with $`j\lt s`$. The last follows by summation. After division by $`AE`$ the coefficient rows for $`(c_i)`$ are

```math
\left(\int B_\delta b_i\,d\lambda\right)_i,\qquad
\left(\int B_\delta b_{ji}\,d\lambda\right)_i\quad(1\le j\lt s),
```

with right-hand sides $`1`$ and $`-(k_j-np_j)/(AE)`$. The rows converge to the respective densities at zero.

For $`s>1`$ the matrix $`B=(b_{ji}(0))_{j,i=1}^s`$ has zero column sums and strictly positive off-diagonal entries. Indeed the harmonic extension of $`\mathbf1_{\Gamma_j}`$ is positive in the connected exterior by the strong maximum principle. On $`\Gamma_i`$ for $`i\ne j`$ its derivative into the exterior is positive by Hopf's boundary point lemma, while the interior solution vanishes. Thus $`I+\epsilon B`$ is strictly positive and column stochastic for small $`\epsilon>0`$. By the Perron–Frobenius theorem its eigenvalue one is simple with a strictly positive right eigenvector. Hence $`B`$ has a one-dimensional kernel spanned by a positive vector, and the only row relation up to scale is summation. The positive row $`(b_i(0))_i`$ normalizes this vector uniquely. The limiting system is therefore invertible and has a strictly positive solution for right-hand side $`(1,0,\ldots,0)`$.

For $`s=1`$ the single coefficient tends to $`b_1(0)>0`$. Since $`|k_j-np_j|/(AE)\le s/A`$, continuity gives the asserted uniform bounds for all large $`A`$ and small $`\delta`$.

It follows from (A2), (A3) and (A6) that the signed measure

```math
\mu=n\omega+\nu_H
\quad\text{satisfies}\quad
\mu(\Gamma_i)=k_i,\qquad U_\mu=nG+V .
\tag{A7}
```

We will prove positivity of $`\mu`$ in Section 4.

## 3. A lower bound on both sides of each curve

Write $`d(t)=\mathop{\mathrm{dist}}(t,2\pi\mathbb Z)`$ for real $`t`$. There are constants $`B_0>1`$ and $`b_0>0`$ depending only on $`T`$ such that, for $`R_0=d(\theta)\ge B_0\delta`$ and $`|y|\le b_0\sqrt{\delta R_0}`$,

```math
V(\phi_i(e^{\mathrm i\theta-y}))
\ge c_T AE\left(1+\frac{\sqrt\delta}{R_0^{3/2}}\right).
\tag{A8}
```

For $`y\ge0`$ the interior Poisson extension replaces each $`L_b`$ by $`L_{b+y}`$. Choose $`r\ge1`$ with $`R_0\le2^r\delta\lt2R_0`$. In the extension of $`-B_\delta`$ this term contributes at least

```math
2^{-r/2}L_{2^r\delta+y}(\theta)
\ge c\,\frac{\sqrt\delta}{R_0^{3/2}} .
```

Indeed $`2^{-r/2}\ge\sqrt{\delta/(2R_0)}`$ and $`L_b(\theta)\ge c/R_0`$ for $`R_0\le b\le3R_0`$, by (A5) and $`R_0\le\pi`$. The only negative term has magnitude at most

```math
J L_{\delta+y}(\theta)
\le C\frac{\delta+y}{R_0^2}
\le C(B_0^{-1/2}+b_0)\frac{\sqrt\delta}{R_0^{3/2}},
```

using $`1-\cos\theta\ge cR_0^2`$ and $`\delta+y\le1`$ for small $`\delta`$. Taking $`B_0`$ large and $`b_0`$ small proves (A8) inside, since the coefficients $`c_i`$ are bounded below.

In the outer collar use logarithmic radius $`v`$ and put

```math
W_i(\theta,v)=V(\phi_i(e^{v+\mathrm i\theta}))
              -V(\phi_i(e^{-v+\mathrm i\theta})),
\qquad 0\le v\le a,
```

with $`a>0`$ fixed and small. This difference is harmonic in the open cylinder and vanishes at $`v=0`$. We need the bound $`|W_i|\le C_T AE`$ on the whole collar. At $`v=a`$ the reflected interior term satisfies this bound by the bounded Poisson kernel there and $`\int |H_i|\,d\lambda\le C_T AE`$. For the exterior term take the harmonic extension of $`|H|`$ to the exterior, which dominates $`|V|`$ there by the maximum principle. Its value at infinity is $`\int |H|\,d\omega\le C_T AE`$ by (A2), extended to continuous data by uniform approximation and the maximum principle. Harnack's inequality from infinity to the fixed compact rim in the exterior on the sphere gives the desired bound at $`v=a`$. Now use the maximum principle on the collar.

Odd reflection across $`v=0`$ and the interior gradient estimate give $`|W_i(\theta,v)|\le C_T AE |v|`$ for $`0\le v\le a/2`$. For negative $`y`$ in (A8), take $`v=-y\le b_0\sqrt{\pi\delta}`$. The constant term in the interior estimate absorbs the resulting $`O_T(AE\sqrt\delta)`$ error. This proves (A8) outside as well.

We also need the boundary derivative $`w_i(\theta)=\partial_v W_i(\theta,0)`$. It extends holomorphically to a fixed strip with $`|w_i|\le C_T AE`$. To see this, take the Fourier series in $`\theta`$ on the reflected cylinder. Each nonzero mode $`\ell`$ is proportional to $`\sinh(|\ell|v)`$ and the zero mode is linear in $`v`$. The bound at $`v=a/2`$ gives

```math
|\widehat w_i(\ell)|\le C_T AE |\ell| e^{-a|\ell|/2}
\quad(\ell\ne0),\qquad
|\widehat w_i(0)|\le C_T AE .
\tag{A9}
```

Here $`\widehat g(\ell)=\int g(\theta)e^{-\mathrm i\ell\theta}\,d\lambda(\theta)`$.

## 4. Coordinates adapted to the measure

### Equilibrium angle and the density

Change first to equilibrium angle $`t`$ by the increasing lift

```math
t=\tau_i(\theta)=p_i^{-1}\int_0^\theta b_i(\alpha)\,d\alpha,\qquad
\psi_i(t)=\phi_i(\exp(\mathrm i\tau_i^{-1}(t))).
```

The integral uses ordinary angular length. The lift fixes zero and has period increment $`2\pi`$, and $`\omega`$ on this curve becomes $`p_i\,d\lambda(t)`$. Since $`b_i`$ is strictly positive and real analytic, the inverse lift is analytic in a fixed strip. The $`\psi_i`$ are holomorphic embeddings modulo $`2\pi`$ there, with disjoint images after shrinking the strip. Otherwise a sequence of collisions in shrinking strips would have a subsequence converging modulo periods, contradicting injectivity on the real circles or local injectivity at a limit point.

Fix a curve, suppress its index when convenient and put $`k=k_i`$. Denote the density of $`\mu`$ on this curve relative to $`k\,d\lambda(t)`$ by $`F'(t)`$. We claim that it extends holomorphically to a region of varying width and satisfies

```math
\begin{aligned}
|\Im t|&\lt c_T(\delta+d(\Re t)),
\\ |F'(t)-1|&\le \frac{C_T AE}{n(\delta+d(\Re t))^2}
=\frac{C_T}{D^2}\frac{\delta^2}{(\delta+d(\Re t))^2}.
\end{aligned}
\tag{A10}
```

For the proof, let $`\Lambda`$ be the Fourier multiplier $`|\ell|`$ in the original angle. The interior radial derivative at one is $`\Lambda H_i`$, and reflection changes its sign. Since $`\partial_v=\partial_r`$ at $`r=1`$, the jump formula of the companion gives the density of $`\nu_H`$ relative to $`d\lambda(\theta)`$ as

```math
g_i=-2\Lambda H_i+w_i .
\tag{A11}
```

For $`b\ge\delta`$ the continuation of $`\Lambda L_b`$ is given by

```math
\Lambda L_b(\theta)=-\partial_b L_b(\theta)
=\sum_{\pm}\frac{e^{-b\pm\mathrm i\theta}}{(1-e^{-b\pm\mathrm i\theta})^2}.
```

We use this rational expression beyond the strip of convergence of the Fourier series. For $`\theta=x+\mathrm i y`$, $`|y|\lt c(\delta+d(x))`$, its modulus is at most $`C/(\delta+d(x))^2`$ if $`c`$ is small. For $`b\le1`$ this follows from

```math
|1-e^{-b\pm\mathrm i x}|^2
=(1-e^{-b})^2+2e^{-b}(1-\cos x)\asymp (b+d(x))^2.
```

The change in the unsquared factor is at most $`C c(b+d(x))`$. For $`b\ge1`$ take $`|y|\lt1/2`$ and use $`\delta+d(x)\le1+\pi`$. Absolute summability of the weights in (A5) now gives local uniform convergence of the continued series for $`\Lambda B_\delta`$ in this region. Together with (A9) this bounds $`|g_i(\theta)|`$ by $`C_T AE/(\delta+d(x))^2`$.

Writing $`\sigma_i=\tau_i^{-1}`$ we have

```math
F'(t)=\frac{np_i}{k}+\frac{g_i(\sigma_i(t))\sigma_i'(t)}{k}.
```

On the real axis $`d(\sigma_i(t))\asymp_T d(t)`$ because the derivative is bounded above and away from zero and the lift fixes every multiple of $`2\pi`$. The inverse lift has bounded derivative in a fixed smaller strip. Thus a vertical displacement $`|\Im t|`$ moves its value by at most $`C_T|\Im t|`$. With a smaller width constant in (A10) the image lies in the region just used, and $`\delta+d(\Re\sigma_i(t))\asymp_T\delta+d(\Re t)`$. Finally $`np_i/k-1=O_T(E/n)`$, which proves (A10).

Choose $`D`$ so large that $`|F'-1|\le1/4`$ throughout (A10) on every curve. In particular $`\mu`$ is positive.

### Inverting the mass coordinate

The region in (A10) retracts vertically onto the real line, so $`F'`$ has a holomorphic primitive $`F`$ with $`F(0)=0`$. On the real line $`F`$ is increasing and $`F(t+2\pi)=F(t)+2\pi`$ by (A7). The lift identity continues throughout the region. Since

```math
\int_{-\pi}^{\pi}\frac{\delta^2}{(\delta+|t|)^2}\,dt\le 2\delta,
```

we have $`F(t)-t=O_T(\delta)`$ on the real line. Let $`f`$ be its real inverse.

For every real $`x`$, put $`S=\delta+d(x)`$. On a disk $`|w-x|\lt \alpha S`$ with $`\alpha>0`$ independent of $`x,n`$, the inverse extends holomorphically with

```math
|f(w)-w|\le C_T\delta,\qquad
|f'(w)-1|\le C_T\frac{\delta^2}{S^2},\qquad
|f''(w)|\le C_T\frac{\delta^2}{S^3}.
\tag{A12}
```

Indeed $`d(f(x))\asymp_T d(x)`$ since the real inverse fixes $`2\pi\mathbb Z`$ and is bi-Lipschitz. In a disk of radius $`c S`$ about $`f(x)`$ with $`c`$ sufficiently small, (A10) applies and $`\delta+d(\Re t)\asymp_T S`$. Integrating over segments puts every difference quotient of $`F`$ in that disk within $`1/4`$ of one. Thus $`F`$ is injective there and its image contains a disk of radius $`c S/2`$ about $`x`$, by the argument principle on the boundary. Invert $`F'`$ for the derivative estimate, apply Cauchy's estimate on a smaller disk for the second derivative, and integrate from $`x`$ for the displacement, using $`\delta^2/S\le\delta`$.

Overlapping disks centered on the real axis overlap on a real interval, so the local inverses agree. They give a single inverse on their union, with $`F(f(w))=w`$ and $`f(w+2\pi)=f(w)+2\pi`$. In particular $`f`$ is injective modulo periods. We may shrink $`\alpha`$ so its values lie in the fixed strip for $`\psi_i`$.

## 5. Zeros and surrounding rectangles

Continue on the fixed curve. Take a uniform grid in the mass coordinate $`w`$,

```math
h=2\pi/k,\quad x_j=jh,\quad I_j=[x_j-h/2,x_j+h/2],
\quad 0\le j\lt k .
```

Use real lifts on cells across a period cut. We have $`h\asymp_T 1/n\asymp_T\delta/N`$, so $`h/\delta`$ can be made uniformly small by choosing $`A`$ large. Write $`\langle g\rangle_j=h^{-1}\int_{I_j}g(t)\,dt`$. The change of variable $`w=F(t)`$ gives $`dw/h=kF'(t)\,d\lambda(t)`$. Thus $`f`$ maps uniform probability on $`I_j`$ to the unit of mass in the corresponding equilibrium-angle interval. Put one zero at

```math
\psi_i(a_j),\qquad a_j=\langle f\rangle_j .
\tag{A13}
```

These means lie strictly between the images under $`f`$ of the two endpoints. Taking the monic product over all cells of all curves gives a polynomial $`P`$ of degree $`n`$ with distinct zeros on $`T`$.

Equal-mass subdivision and centers of mass occur in Vilmos Totik, (2.10)–(2.11), <https://publicatio.bibl.u-szeged.hu/4415/1/Chebyshevoncurves.pdf#page=7>, and Vilmos Totik and Tamás Varga, proof of Proposition 3.1, (3.4)–(3.6), <https://publicatio.bibl.u-szeged.hu/5034/1/widom.pdf#page=5>. Here we take the mean in the equilibrium angle. This keeps each zero on the curve and cancels the linear term when integrating smooth functions of that angle.

For $`R_j=d(x_j)\ge B_1\delta`$ consider the closed rectangle

```math
|\Re w-x_j|\le h/2,\qquad
|\Im w|\le \gamma\sqrt{\delta R_j}
\tag{A14}
```

and its image under $`w\mapsto\psi_i(f(w))`$. Take $`\gamma>0`$ small and $`B_1`$ large, depending only on the preceding geometric constants. These choices may be tightened in Section 6. The ratio of the height above the real line to $`R_j`$ is at most $`\gamma/\sqrt{B_1}`$, so (A12) applies throughout. For $`w=x+\mathrm i y`$ in the rectangle write $`R=d(x)`$ and $`\theta=\sigma_i(f(w))`$. Then

```math
R\asymp_T R_j,\qquad d(\Re\theta)\asymp_T R_j,\qquad
|\Im\theta|\le C_T \gamma\sqrt{\delta R_j}.
```

Indeed $`|x-x_j|\le h/2`$, the two real lifts are bi-Lipschitz and fix zero, and the complex displacement from the real value at $`x`$ is at most $`C_T|y|`$ by the derivative bounds. Thus $`d(\Re\theta)\ge B_0\delta`$ and $`|\Im\theta|\le b_0\sqrt{\delta\,d(\Re\theta)}`$ with these choices. Since $`\psi_i(f(w))=\phi_i(e^{\mathrm i\theta})`$, (A7) and (A8) give

```math
U_\mu(\psi_i(f(w)))\ge c_T AE\left(1+\frac{\sqrt\delta}{R^{3/2}}\right).
\tag{A15}
```

Each image is a closed Jordan domain containing its zero in its interior, by (A13) and injectivity modulo periods. Their interiors are disjoint, including across curves by the fixed disjoint collars. Neighbors may share an edge. Only $`O_T(1+n\delta)`$ zeros have no rectangle, by the grid spacing and the cutoff $`R_j\lt B_1\delta`$. It remains to prove $`|P|>1`$ on the image boundaries.

## 6. Comparing the product with a circular grid

Let $`w=x+\mathrm i y`$ be on the perimeter of (A14), $`z=\psi_i(f(w))`$ and $`R=d(x)`$. We prove the uniform estimate

```math
\begin{aligned}
\log|P(z)|&=U_\mu(z)+\log|1-e^{\pm\mathrm i k w}|+\mathcal E(w),
\\ |\mathcal E(w)|&\le C_T\left(
h+\frac{h\delta}{R^2}
+\frac{h\delta^2}{R^3}\left(1+\log\frac{R}{h}\right)\right),
\end{aligned}
\tag{A16}
```

where the sign is $`+`$ for $`y\ge0`$ and $`-`$ for $`y\lt0`$.

### Removing the smooth terms

For the other curves the functions $`v\mapsto\log|z-\psi_m(v)|`$, $`m\ne i`$, have uniformly bounded second derivative in the real equilibrium angle $`v`$. The same is true of

```math
v\longmapsto\log\left|
\frac{\psi_i(f(w))-\psi_i(v)}{e^{\mathrm i f(w)}-e^{\mathrm i v}}
\right|.
```

The quotient extends across the diagonal and is nonzero on a fixed smaller strip modulo periods by conformality and injectivity of the fixed parametrization. Compactness gives the uniform derivative bound. By (A12) each mass interval has angular diameter $`O_T(1/n)`$. Taylor expansion about its mean (A13) costs $`O_T(n^{-2})`$ per cell, or $`O_T(h)`$ in total for these smooth terms.

It remains to compare two singular kernels, with the variables $`v,t`$ real,

```math
J_w(v)=\log|e^{\mathrm i f(w)}-e^{\mathrm i v}|,\qquad
K_w(t)=\log|e^{\mathrm i w}-e^{\mathrm i t}|.
```

For the circular grid the roots of unity and the circular mean of the logarithm give

```math
\begin{aligned}
\sum_{\ell=0}^{k-1}K_w(x_\ell)&=\log|e^{\mathrm i k w}-1|,
\\ \sum_{\ell=0}^{k-1}\langle K_w\rangle_\ell
&=k\int K_w\,d\lambda=k\log^+|e^{\mathrm i w}|.
\end{aligned}
\tag{A17}
```

Here $`\log^+r=\max(0,\log r)`$. The mean follows from Jensen's formula off the circle and by continuity at the circle. For the latter, $`|r e^{\mathrm i x}-e^{\mathrm i t}|^2=(r-1)^2+2r(1-\cos(x-t))`$ gives an integrable logarithmic majorant for $`r`$ near one. Subtraction gives exactly the signed-exponent term of (A16). On the perimeter $`w`$ is never a grid point. At $`y=0`$ the integral singularities are at cell endpoints and are integrable.

By the change of variables defining $`f`$, we must now bound the sum over $`\ell`$ of

```math
D_\ell=J_w(a_\ell)-\langle J_w\circ f\rangle_\ell
       -K_w(x_\ell)+\langle K_w\rangle_\ell .
\tag{A18}
```

Write $`r_\ell=d(x_\ell-x)`$. Fix a small $`\beta>0`$ in terms of the disk constant $`\alpha`$ in (A12). Reduce $`\gamma`$ and increase $`B_1`$ if necessary so that $`|y|/R`$ and $`\delta/R`$ are sufficiently small for the following comparisons. All choices are independent of $`A`$ once $`h/\delta`$ is small enough.

### Nearby cells

Suppose $`r_\ell\le\beta R`$. Choose the lift with $`|x_\ell-x|=r_\ell`$. The cell and $`w`$ lie in a disk as in (A12) centered at $`x`$, with distance at least $`c_T R`$ to its boundary. For real $`t`$ on this cell, the difference $`J_w(f(t))-K_w(t)`$ has second derivative bounded by $`C_T\delta^2/R^4`$, including after removal of a common singularity. To see this, factor the quotient of exponential differences as

```math
\frac{e^{\mathrm i f(w)}-e^{\mathrm i f(t)}}{e^{\mathrm i w}-e^{\mathrm i t}}
=
e^{\mathrm i(f(w)+f(t)-w-t)/2}
\frac{f(w)-f(t)}{w-t}
\frac{\mathop{\mathrm{sinc}}((f(w)-f(t))/2)}
     {\mathop{\mathrm{sinc}}((w-t)/2)}.
```

Here $`\mathop{\mathrm{sinc}}v=\sin(v)/v`$, with all removable singularities filled in. The first factor has constant modulus for real $`t`$. In a complex neighborhood of the cell of radius $`c_T R`$ the divided difference is $`1+O_T(\delta^2/R^2)`$ by segment integration of (A12). The two sinc arguments differ by $`O_T(|w-t|\delta^2/R^2)`$ and stay in a fixed small disk where sinc is bounded away from zero, by taking the neighborhood and $`\beta`$ small. Thus the product of the last two factors is $`1+O_T(\delta^2/R^2)`$. For large $`B_1`$ its principal logarithm is holomorphic and bounded by $`C_T\delta^2/R^2`$.

Cauchy's estimate for the second derivative of this logarithm gives the assertion upon taking real parts. Midpoint quadrature for the difference now costs at most $`C_T h^2\delta^2/R^4`$ per cell. There are $`O_T(R/h)`$ such cells.

This accounts for (A18) with $`f(x_\ell)`$ in place of $`a_\ell`$. By Taylor expansion of $`f`$ and symmetry of the cell,

```math
|a_\ell-f(x_\ell)|\le C_T h^2\delta^2/R^3 .
```

The chord from $`e^{\mathrm i f(w)}`$ to $`e^{\mathrm i f(x_\ell)}`$ has length at least $`c_T(r_\ell+|y|)`$ by the local difference quotient bound and the exponential formula above. On vertical edges $`r_\ell\ge h/2`$, and on horizontal edges $`|y|=\gamma\sqrt{\delta R_j}\ge h`$ for large $`A`$. Thus the shift is small compared with this chord, since $`h\delta^2/R^3\le C_T h/\delta`$. The derivative of the log modulus along the shift gives

```math
|J_w(a_\ell)-J_w(f(x_\ell))|
\le C_T\frac{h^2\delta^2}{R^3(r_\ell+|y|)} .
```

Grouping grid points in distance intervals of length $`h`$ gives a sum of reciprocals at most $`C_T h^{-1}(1+\log(R/h))`$. Including the midpoint errors, we obtain

```math
\sum_{r_\ell\le \beta R}|D_\ell|
\le C_T\frac{h\delta^2}{R^3}\left(1+\log\frac{R}{h}\right).
\tag{A19}
```

### Distant cells

Suppose $`r_\ell>\beta R`$. Set $`\eta_\ell=\delta^2/(\delta+d(x_\ell))^2`$. The comparison in these cells uses cancellation between the two second-order Taylor terms. On $`I_\ell`$ we have $`f'=1+O_T(\eta_\ell)`$ by (A12) and $`h\le\delta`$. If $`X,X'`$ are independent uniform points of this cell, then

```math
\mathop{\mathrm{Var}} f(X)
=\tfrac12\mathbb E\big(f(X)-f(X')\big)^2
=\frac{h^2}{12}+O_T(h^2\eta_\ell).
\tag{A20}
```

Indeed the corresponding identity for $`X`$ gives $`h^2/12`$, and the real difference quotients change its integrand by a relative $`O_T(\eta_\ell)`$.

For the function $`(\zeta,v)\mapsto\log|e^{\mathrm i\zeta}-e^{\mathrm i v}|`$ every real partial derivative of order $`m=1,2,3`$ is $`O_T(r_\ell^{-m})`$ throughout the comparisons below. In fact the chord at $`(w,x_\ell)`$ has length at least $`c_T r_\ell`$ by the identity used in (A17). Passing from $`w`$ to $`f(w)`$ and from $`x_\ell`$ to $`a_\ell`$ moves the arguments by $`O_T(\delta)`$ by (A12) and averaging. Points in either cell interval are within $`O_T(h)`$ of the respective mean. Since $`r_\ell>\beta R`$ and $`R\ge B_1\delta/2`$, taking $`B_1`$ large keeps the chord bounded below by a constant times $`r_\ell`$ along all these segments. Differentiation gives the asserted bounds and, in particular,

```math
|J_w''(a_\ell)-K_w''(x_\ell)|\le C_T\delta/r_\ell^3 .
```

Expand the two cell averages about their respective means. The first moments vanish and the third absolute central moments are $`O_T(h^3)`$. It follows that

```math
\begin{aligned}
D_\ell&=-\tfrac12 J_w''(a_\ell)\mathop{\mathrm{Var}} f(X)
       +\tfrac12 K_w''(x_\ell)h^2/12+O_T(h^3/r_\ell^3),
\\ |D_\ell|&\le C_T\left(\frac{h^2\eta_\ell}{r_\ell^2}
                 +\frac{h^2\delta+h^3}{r_\ell^3}\right).
\end{aligned}
```

Comparing decreasing functions with their integrals on the grid gives

```math
\sum_\ell\eta_\ell\le C(1+\delta/h),\qquad
\sum_{r_\ell>\beta R}r_\ell^{-3}\le\frac{C_T}{h R^2},
```

since $`\beta R\ge h`$. Hence

```math
\sum_{r_\ell>\beta R}|D_\ell|
\le C_T\frac{h\delta}{R^2}.
\tag{A21}
```

Together with (A19), the smooth terms and (A17), this proves (A16).

## 7. Strict separation

On each perimeter put $`u=R/\delta\ge1`$. Since $`AE/\delta=N/D^2`$, the positive lower bound (A15) and error estimate (A16) read

```math
\begin{aligned}
U_\mu(z)&\ge c_T\left(AE+\frac{N}{D^2}u^{-3/2}\right),
\\ |\mathcal E(w)|&\le C_T\left(\frac1n+\frac{u^{-2}}{N}
                 +\frac{u^{-3}}{N}(1+\log(Nu))\right).
\end{aligned}
\tag{A22}
```

Here we used $`h\asymp_T1/n`$ and $`R/h\asymp_T Nu`$. The first error divided by $`AE`$ is $`O_T(1/A)`$. The other two divided by $`Nu^{-3/2}/D^2`$ are together at most

```math
C_T\frac{D^2}{N^2}\left(u^{-1/2}+u^{-3/2}(1+\log N+\log u)\right)
\le C_T'\frac{1+\log(D\sqrt A)}{A}.
```

This uses $`N\ge D\sqrt A`$, the decrease of $`(1+\log N)/N^2`$ there and boundedness of $`u^{-3/2}\log u`$ for $`u\ge1`$.

On vertical edges $`kx=2\pi j\pm\pi`$. The circular term in (A16) is $`\log(1+e^{-k|y|})\ge0`$. On horizontal edges $`k|y|\ge c_T N\sqrt u`$, so the term is at least $`-2e^{-c_T N\sqrt u}`$ for large $`A`$. Dividing this possible loss by the same positive term $`Nu^{-3/2}/D^2`$ gives at most

```math
\frac{2D^2}{N}u^{3/2}e^{-c_T N\sqrt u}
\le \frac{2D^2}{N}e^{-c_T N}
\qquad(c_T N\ge3).
```

For the fixed $`D`$ chosen in Section 4 we can therefore fix $`A`$ so large that the combined losses are less than half the lower bound in (A22), uniformly in $`u`$ and $`N`$. Taking $`n`$ large enough for the collar and mass estimates, we obtain $`\log|P|>0`$ along every retained image perimeter. This argument also applies when $`\kappa_n=0`$ and $`N=D\sqrt A`$ remains fixed.

A connected subset of $`\{|P|\le1\}`$ containing a retained zero cannot meet the exterior of its surrounding Jordan curve, since it misses that curve. The disjoint interiors therefore give different closed components for the retained zeros, and also different open components. By the count after (A15),

```math
n-N_{\le}(P)\le C_T(1+n\delta)
\le C_T'\big(1+\sqrt{n\kappa_n}\big).
```

For the finitely many remaining degrees take any distinct zeros on $`T`$ and enlarge the constant. This proves Theorem 3.
