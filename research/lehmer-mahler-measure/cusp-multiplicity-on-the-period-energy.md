# How many rational cusp regions meet the period energy?

Let $`F`$ be totally real of degree $`d`$, let $`D`$ be its absolute discriminant and let $`C_u(z)`$ count rational lines of normalized height at least $`u`$ in the adapted maximal Hilbert modular quotient. We use its pullback on finite covers. In a chart about a line of normalized height $`y`$, set $`\beta=(y/D)^{1/d}`$. At the cutoff $`u=c^d/D`$, with $`c>0`$ fixed, define
```math
 b_c(\beta)=\sqrt{2\pi e}\left(\sqrt{\beta/c-\beta^2}-0.1275\right),
 \qquad 0<\beta<1/c .                                                   \tag{CM1}
```
On each compact subinterval where $`b_c(\beta)>0`$, uniformly in the point, the cusp class and the field,
```math
 \sqrt D\,(b_c(\beta)-o(1))^d \ \le\ C_u(z)
                         \le\ 1+C^d\sqrt D .                            \tag{CM2}
```
Here $`d\to\infty`$, and $`C`$ depends only on $`c`$ and the subinterval. The lower bound counts only lines whose determinant ideal relative to the displayed line has norm one. In particular it counts lines distinct from that line. [Normalized cusp height and the full covering cutoff AH2–AH4](haar-mass-and-fourier-cost-of-lowering-the-adapted-cusp.md).

In the even-degree Salem construction with bounded measure and growing root discriminant, the identity-cusp energy concentrates at $`\beta_*=\exp(1-\gamma)/(4\pi)`$. At the full covering cutoff $`c=\pi/4`$ one has $`b_c(\beta_*)>1.018`$. A fixed neighborhood of this height therefore has more than $`1.01^d\sqrt D`$ lines at each point for all sufficiently large degrees. This includes every horizontal coordinate and every height shape in that neighborhood. For every fixed $`c>0`$ with $`c<\beta_*/(\beta_*^2+0.1275^2)`$ the same reasoning bounds multiplicity above and below by $`\sqrt D`$ times constants to the degree there. The upper endpoint for $`c`$ exceeds $`3.91`$. [Cusp height law EL1–EL10](where-the-adapted-cusp-energy-lives.md).

## Slopes at a given rational line

Choose a determinant-one basis in which the maximal lattice is $`I e_1\oplus J e_2`$ and the given line is $`F e_1`$. Set $`\mathfrak a=IJ^{-1}`$. Its translations have width $`\mathfrak a`$, and the physical imaginary parts $`v_j`$ have product $`Y=yN\mathfrak a`$. Every other rational line is uniquely $`(s,1)`$ for $`s\in F`$. Write $`\mathfrak b_s`$ for the integral denominator ideal of $`s`$ relative to $`\mathfrak a`$, so $`\mathfrak b_s^{-1}=O_F+s\mathfrak a^{-1}`$. The content of $`(s,1)`$ is $`sI^{-1}+J^{-1}=J^{-1}\mathfrak b_s^{-1}`$. With horizontal position $`x`$, formula AH4 and $`NI\,NJ=D`$ give
```math
 U_s(z)y
    =\frac{1}{(N\mathfrak b_s)^2}
       \prod_{j=1}^d\left(1+\frac{(s_j-x_j)^2}{v_j^2}\right)^{-1}.
                                                                         \tag{CM3}
```
In particular every $`s\in\mathfrak a`$ has denominator ideal one. No generator of the cusp width ideal is needed.

There is an exact horizontal average, valid for every field and every choice of heights. Let $`V_d(t)`$ be the Euclidean volume of $`\{w:\prod_j(1+w_j^2)\le1/t\}`$ for $`t>0`$, taking zero for $`t\ge1`$. Averaging over the translation torus at fixed shape gives
```math
 \langle C_u\rangle_x
  =\mathbf{1}_{y\ge u}+
    \frac{y}{\sqrt D}\sum_{N\mathfrak b\le(uy)^{-1/2}}
          \varphi_F(\mathfrak b)\,V_d(uy(N\mathfrak b)^2).               \tag{CM4}
```
Here $`\varphi_F(\mathfrak b)=N\mathfrak b\prod_{\mathfrak p\mid\mathfrak b}(1-1/N\mathfrak p)`$. Modulo $`\mathfrak a`$, the slopes with denominator dividing $`\mathfrak b`$ form the group $`\mathfrak a\mathfrak b^{-1}/\mathfrak a`$ of order $`N\mathfrak b`$. Ideal Möbius inversion gives the indicated number with exact denominator. For one residue class, translates of a fundamental horizontal cell tile $`\mathbb R^d`$. Changing coordinates to $`w_j=(s_j-x_j)/v_j`$ multiplies volume by $`Y`$, and the horizontal covolume is $`\sqrt D N\mathfrak a`$. This proves CM4 including for a torus with a smaller period lattice on a finite cover. In particular the answer is independent of the shape and cusp class.

## Counting at each horizontal position

Put $`\Lambda=\mathop{\rm diag}(v_j^{-1})\mathfrak a`$ under the real embeddings. Its covolume is $`\sqrt D/y`$. Its Euclidean dual is $`\mathop{\rm diag}(v_j)\mathfrak D^{-1}\mathfrak a^{-1}`$, with $`\mathfrak D`$ the different. The product of the absolute coordinates of a nonzero dual vector is at least $`Y/(D N\mathfrak a)=\beta^d`$. Its Euclidean norm is therefore at least $`\sqrt d\,\beta`$. By the Euclidean transference bound of Aggarwal and Stephens-Davidowitz, the covering radius of $`\Lambda`$ is at most $`\sqrt d\,k_d/\beta`$ for absolute $`k_d=0.1275+o(1)`$. This bound is uniform in the shape. [Aggarwal and Stephens-Davidowitz, Theorem 1.2](https://arxiv.org/pdf/1907.09020).

Take $`R=\sqrt{1/(c\beta)-1}`$. For each unit-denominator slope whose scaled displacement $`w`$ satisfies $`|w|\le\sqrt d R`$, the arithmetic–geometric mean inequality gives $`\prod_j(1+w_j^2)\le(1+R^2)^d=1/(uy)`$. Equation CM3 then puts its line in $`C_u`$. The Voronoi cells of the lattice points in any such ball cover the concentric ball of radius $`\sqrt d(R-k_d/\beta)`$ when this is positive. Dividing the smaller volume by the covolume yields at least
```math
 \frac{y}{\sqrt D}\frac{\pi^{d/2}d^{d/2}}{\Gamma(1+d/2)}
                         (R-k_d/\beta)^d
```
distinct slopes for every center. Since $`y/\sqrt D=\sqrt D\,\beta^d`$, Stirling's formula gives the lower bound in CM2.

For the upper bound, a slope of denominator $`\mathfrak b`$ belongs to $`\mathfrak a\mathfrak b^{-1}`$ and $`A=N\mathfrak b\le(uy)^{-1/2}`$. The corresponding scaled lattice has covolume $`\sqrt D/(yA)`$ and contains $`\Lambda`$, so its covering radius is at most $`L\sqrt d`$ with $`L=k_d/\beta`$. For each of its centers $`w`$ contributing to CM3 and each displacement $`h`$ in its Voronoi cell, $`\prod_j(1+h_j^2)\le(1+L^2)^d`$. The scalar inequality $`1+(w_j+h_j)^2\le2(1+w_j^2)(1+h_j^2)`$ puts the translated cell in a set of volume at most $`V_d(uyA^2/[2(1+L^2)]^d)`$. Since $`V_d(t)\le\pi^d/t`$ by integrating $`\prod_j(1+w_j^2)^{-1}`$, disjoint cells give at most $`[2\pi(1+L^2)]^d/(u\sqrt D A)`$ points at this denominator. The norm cutoff is at most a constant to the degree in the stated band, and $`\sum_{N\mathfrak b\le X}(N\mathfrak b)^{-1}\le X\zeta_F(2)\le X\zeta(2)^d`$. Adding the original line proves CM2.

## A larger lower bound using the full shape of the slope region

Write $`k=0.1275`$ and put
```math
 B_c(\beta)=4\pi\beta\left[
 (c\beta)^{-1/2}\exp\{-\mathop{\rm arsinh}(k/(2\beta))\}-1
 \right]_+ .                                                           \tag{CM5}
```
Where this quantity is positive, it can replace $`b_c(\beta)`$ in the lower bound of CM2. In particular $`B_{\pi/4}(\beta_*)>1.46`$.

For real $`z,h`$, the largest singular value of the shear taking $`(z,1)`$ to $`(z+h,1)`$ is $`\exp(\mathop{\rm arsinh}(|h|/2))`$. Concavity of the inverse hyperbolic sine on the positive half-line and Cauchy–Schwarz give
```math
 \prod_j(1+(w_j+h_j)^2)\le
 \exp\{2d\,\mathop{\rm arsinh}(L/2)\}\prod_j(1+w_j^2)
 \quad\text{when }|h|\le L\sqrt d .
```
Set $`L=k_d/\beta`$ and $`\tau=c\beta\exp\{2\mathop{\rm arsinh}(L/2)\}`$. Every point in the region defining $`V_d(\tau^d)`$ belongs to a Voronoi cell of the translated width lattice whose center satisfies CM3 with $`U_s\ge u`$. There are at least $`(y/\sqrt D)V_d(\tau^d)`$ such centers.

For fixed $`0<\tau<1`$ one has $`\liminf V_d(\tau^d)^{1/d}\ge4\pi(\tau^{-1/2}-1)`$. To see this let the $`w_j`$ be independent Cauchy variables with scale $`0<a<\tau^{-1/2}-1`$ and density $`p_a(w)=a/(\pi(a^2+w^2))`$. The mean of $`\log(1+w^2)`$ is $`2\log(1+a)`$. Indeed differentiating $`\mathbb E\log(1+a^2 X^2)`$ for a standard Cauchy $`X`$ gives $`2/(1+a)`$ by partial fractions, and its limit at zero is zero. It follows also that $`\mathbb E[-\log p_a(w)]=\log(4\pi a)`$ by scaling and the case $`a=1`$. By the law of large numbers, probability tending to one lies in the product region with joint density at most $`\exp[-d(\log(4\pi a)-\epsilon)]`$ for each $`\epsilon>0`$. Let $`\epsilon\downarrow0`$ and $`a\uparrow\tau^{-1/2}-1`$. This proves CM5 since $`y/\sqrt D=\sqrt D\,\beta^d`$. For varying $`\tau`$ converging to an interior value, use monotonicity at fixed neighboring values. Subsequence compactness gives uniform lower bounds on closed subintervals of positive $`B_c`$.

## The multiplicity-weighted Gram on the entire embedded cusp

Assume the Salem field hypotheses of EL1, including $`d\to\infty`$ and $`D^{1/d}\to\infty`$. Let $`C`$ be its embedded identity patch, where $`y=DY>1`$ and $`Y`$ is the physical height product in the original basis. For $`p>0`$ denote its multiplicity-weighted Gram by $`G_C^{[p]}=hL\,\mathcal T^*1_C C_u^p\mathcal T`$, and write $`G_C`$ for the unweighted Gram. For either operator norm or trace $`\Phi`$, for each fixed $`0<p<4`$ and fixed $`c>0`$,
```math
 \Phi(G_C^{[p]})\le C_{B,c,p}^{\,d}D^{p/2}\Phi(G_C),
 \qquad u=c^d/D .                                                       \tag{CM6}
```
This also accounts for the frequencies at atypically low physical heights.

For $`1\le y\le1/u`$ put $`X=(uy)^{-1/2}`$ and $`H=(y/u)^{1/2}`$. For a slope with denominator norm $`A\le X`$, choose nonnegative integers $`k_j`$ with $`2^{k_j}\le\max(1,|w_j|)<2^{k_j+1}`$. Then $`2^{\sum k_j}\le X/A`$. There are at most $`(1-2^{-1/2})^{-d}(X/A)^{1/2}`$ choices, by the geometric series. The corresponding points of $`\mathfrak a\mathfrak b^{-1}`$ lie in a translated box of half-widths $`v_j2^{k_j+1}`$. Its product of half-widths divided by the ideal norm is at most $`2^d yAX/A=2^dH`$. Since $`1\le H\le c^{-d}D`$ eventually in this range, all three cases of GI1 give at most $`C_c^d\sqrt H`$ points per box. [Translated fractional-ideal box bound GI1](gaussian-interpolation-for-short-perpendiculars.md#primal-and-dual-estimates).

Take $`\eta=1/\log d`$. The sum of $`(X/A)^{1/2}`$ over integral ideals with $`A\le X`$ is at most $`X^{1+\eta}\zeta_F(1+\eta)`$. Here $`X\le c^{-d/2}\sqrt D`$, $`D^{1/d}\le4B^2d`$, and $`\zeta_F(1+\eta)\le C_B^d`$. The result is at most $`C_{B,c}^dX`$. Adding the given line gives
```math
 C_u(z)\le1+C_{B,c}^d\sqrt H X
       \le1+C_{B,c}'{}^d\sqrt D\,Y^{-1/4}.                             \tag{CM7}
```
When $`y>1/u`$ the determinant inequality makes the given line the unique counted line, so the last bound holds there too. Raising to power $`p`$ and using the negative height moment EL9 with $`q=p/4<1`$ proves CM6 by positivity and the triangle inequality for the norm or trace. [Moving field Euler bound SM4](second-moment-of-realized-rank-one-returns.md). [Negative height moments EL9](where-the-adapted-cusp-energy-lives.md#the-lower-height-tail).

For the lower side let $`I(x)=\sup_{s>-2}(sx-\log m(s))`$, where $`m(s)=\Gamma(2+s)/(4\pi)^s`$. For every fixed $`p>0`$ and every $`x`$ with $`B_c(e^x)>0`$,
```math
 \liminf\left(\frac{\Phi(G_C^{[p]})}{D^{p/2}\Phi(G_C)}\right)^{1/d}
          \ge B_c(e^x)^p e^{-I(x)} .                                   \tag{CM8}
```
Indeed restrict to a fixed narrow band $`|d^{-1}\log Y-x|\le\delta`$ where CM5 bounds the multiplicity pointwise. After taking this lower bound outside the integral the remaining band is horizontally invariant. By horizontal Parseval its Gram dominates the unit-ideal Gram times the conditional probability of that band for a product of $`d`$ independent gamma variables of shape two and rate $`4\pi`$, conditioned on the original cutoff $`Y>1/D`$. The tilted law of mean log $`x`$ gives a degree-root lower limit of at least $`e^{-I(x)-|s|\delta}`$, where $`(\log m)'(s)=x`$. The band lies above the cutoff eventually. Comparison of the unit-ideal and full Grams costs $`\exp(o_B(d))`$ for both choices of $`\Phi`$, by EL6. Let $`\delta\downarrow0`$ to obtain CM8. The same comparison holds for the actual principal binary input with constant quaternion coefficient by its unit Gram lower bound and the full cusp operator upper bound. [Unit ideal and full Gram comparison EL6–EL7](where-the-adapted-cusp-energy-lives.md#a-height-bound-for-every-input).

For $`c=\pi/4`$, $`p=1`$ and $`s=1/2`$, the tilted values are $`x=8/3-\gamma-2\log2-\log(4\pi)`$ and $`e^{-I(x)}=(3/8)e^{-x/2}`$. Substitution into CM8 gives a lower bound greater than $`1.72`$. Thus both the top eigenvalue and the trace of the full embedded cusp Gram increase by at least $`1.72^d\sqrt D`$ eventually when the rational regions are counted with multiplicity. CM6 bounds the increase by $`C_B^d\sqrt D`$. This determines the discriminant power of that contribution for the actual period synthesis. The multiplicity changes the Gram. The energy outside this embedded cusp and the unweighted global lower bound needed for a Mahler gap remain open.

## Eigenvalues after weighting by the actual line count

The endpoint $`p=4`$ in CM6 holds with an exponential constant. In fact the height-weighted Gram satisfies
```math
 \mathrm{tr}\,G_{C,-1}\le C_B^d(\kappa'/L)D^{-2},
 \qquad G_{C,-1}=hL\,\mathcal T^*1_CY^{-1}\mathcal T .                \tag{CM9}
```
Here $`\kappa'`$ is the compact mass and $`L`$ the axis length. Use $`q=1-1/\log d`$ in the explicit pure binary trace estimate before EL10. The gamma moment $`m(-q)`$ stays bounded, the retained unweighted unit fraction tends to one, and the divisor Euler sum is at most $`\zeta_F(1+1/\log d)^4\le C_B^d`$ by SM4. Since $`Y\ge1/D`$, raising the weight from $`Y^{-q}`$ to $`Y^{-1}`$ costs at most $`D^{1/\log d}\le C_B^d`$. For the mixed output use $`Y^{-1}\le D`$ directly with FC1. Combining the estimates costs at most two in squared Hilbert–Schmidt norm. This proves CM9 since the unweighted unit trace is bounded by FC1. The same proof gives a bound of $`C_B^d\Phi(G_C)`$ for either the negative first moment norm or its trace, by the unit comparison and the unit eigenvalue lower bound in PF6. Now CM7 proves CM6 at $`p=4`$. The endpoint estimate retains an exponential constant without identifying its sharp degree-root.

For $`0<p<4`$, let $`\lambda_j^{[p]}`$ be the eigenvalues of $`G_C^{[p]}`$ in decreasing order, extended by zero. For every fixed $`\epsilon>0`$,
```math
 \lambda_j^{[p]}\le C_{B,c,p,\epsilon}^{\,d}\frac{\kappa'}{L}
                D^{-2+p/2}\, j^{-2+p/4+\epsilon} .                    \tag{CM10}
```
To see this, let $`Q`$ project away from the first $`m`$ input eigenvectors of the unweighted Gram $`G_C`$. Write $`e_Q`$ for the nonnegative sum of squared synthesized forms for an orthonormal basis of its range, times $`hL`$. Put $`A=(\kappa'/L)D^{-2}`$. The unweighted tail FC2 gives $`\int_Ce_Q\le C^d A m^{-1+\delta}`$ for $`0<\delta<1`$, while CM9 gives $`\int_C Y^{-1}e_Q\le C_B^d A`$. Hölder at $`q=p/4`$ bounds $`\int_CY^{-q}e_Q`$ by the product of these bounds to the powers $`1-q`$ and $`q`$, respectively. Apply CM7 to the trace on the same range. The variational principle then gives
```math
 \sum_{j>m}\lambda_j^{[p]}
 \le C^d D^{p/2} A\,m^{-(1-p/4)(1-\delta)} .
```
Summing from $`\lfloor j/2\rfloor+1`$ to $`j`$ and using monotonicity proves CM10 for sufficiently small $`\delta`$. CM6 and FC1 handle $`j=1`$. In particular the actual count $`p=1`$ retains a rank-independent eigenvalue bound with power $`-7/4+\epsilon`$ on the whole embedded cusp even though the counting weight depends on horizontal position. [Unweighted trace and eigenvalue tails FC1–FC2](full-fourier-spectrum-of-the-adapted-cusp.md).
