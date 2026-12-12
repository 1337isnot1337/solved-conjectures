# How one exact gap length detects slow binary collisions

At an odd prime $`p`$ choose $`x\in\mathbb F_p^\times`$ and put $`n=\lceil\log_2 p\rceil`$. Let $`u_j`$ be the collision probability of fair binary subset sums on $`1,x,\ldots,x^{j-1}`$ and put $`v_j=u_j-1/p`$, with $`u_0=1`$. A single time coefficient of the original binary transition has squared intensity between $`c v_{m-1}^5`$ and $`v_{m-1}`$ at every time $`m\ge1`$. It is also the expected fraction of resonances on one circle in a reflecting model, divided by $`m`$. There is an explicit mirror set, fixed before $`x`$ is chosen, for which that circle alone detects slow growth at the binary width. For fixed Salem and Pisot units below $`3/2`$, the usual unmodified central arc already gives a sharp count on every circle up to a bounded distance from the longest run.

## Two prescribed ends of a transmitted word

Write $`f(h)=\cos^2(\pi h/p)`$, $`F_j(h)=\prod_{0\le i<j}f(x^ih)`$ and $`\langle A\rangle=p^{-1}\sum_h A(h)`$. Fourier inversion gives $`v_j=p^{-1}\sum_{h\ne0}F_j(h)`$. Translation in the time index gives
```math
 \Delta^2 u_{m-1}:=u_{m-1}-2u_m+u_{m+1}
 =\left\langle (1-f(x^{-1}h))F_{m-1}(h)(1-f(x^{m-1}h))\right\rangle,
 \qquad
 2^{-9}v_{m-1}^5\le\Delta^2u_{m-1}\le v_{m-1}.                         \tag{1}
```
Indeed, write $`w=v_{m-1}`$. For each of the two end dilations $`a`$, at most $`pw/4`$ nonzero residues satisfy $`\|ah/p\|<w/8`$, where the norm is distance to the nearest integer. Removing both sets leaves at least $`pw/2`$ of the $`F_{m-1}`$ mass. There each end sine has absolute value at least $`w/4`$. This proves (1) even when $`pw<1`$.

For the forward binary affine transition choose the Fourier convention $`T e_h=a(h)e_{xh}`$ with $`a(h)=(1+e^{2\pi ih/p})/2`$. For a contraction $`A`$ put $`D_A=(I-A^*A)^{1/2}`$. The block unitary with rows $`(A,D_{A^*})`$ and $`(D_A,-A^*)`$ has the exterior transfer function
```math
 S_A(z)=-A^*+zD_A(I-zA)^{-1}D_{A^*},\qquad
 S_{A,m}=[z^m]S_A(z)=D_A A^{m-1} D_{A^*}.
```
The Hilbert–Schmidt norm sums the transmitted energies from an orthonormal basis of exterior inputs. Its value on the two original transitions is
```math
 p^{-1}\|S_{T,m}\|_{\mathrm{HS}}^2=\Delta^2u_{m-1},\qquad
 2^{-10}v_{m-1}^6\le p^{-1}\|S_{D,m}\|_{\mathrm{HS}}^2\le v_{m-1},       \tag{2}
```
where $`D e_h=f(h)e_{xh}`$ is the binary difference transition. For $`T`$ the squared row and column defect factors are exactly the two end factors in (1). For $`D`$ they are $`1-f^2\ge1-f`$ and the middle weight is $`F_{m-1}^2`$. On the retained set in the proof of (1), Cauchy–Schwarz gives normalized squared middle mass at least $`w^2/4`$. This proves (2). These exterior channels use all the defect directions of the original transitions. Deleting one physical state gives a different scattering matrix. [The elastic channel at one deleted state](what-the-physical-first-return-channel-remembers-at-long-times.md#the-elastic-phase-and-the-delay-at-the-physical-input)

In the auxiliary reflecting shift, the independent mirror at site $`h\ne0`$ is present with probability $`1-f(h)`$. Frequency zero is transparent. Each step has attenuation $`e^{-\tau}`$ with $`\tau=1/n`$, and each reflection carries a further factor $`e^{-1}`$. A gap of precisely $`m`$ steps between mirrors supplies $`2m`$ eigenvalues, with multiplicity, at radius $`a_m=e^{-\tau-1/m}`$. When $`m<\mathop{\mathrm{ord}}_p(x)`$, its expected normalized multiplicity on this one circle is $`m\Delta^2u_{m-1}`$ by independence at the two ends and the intervening sites. At $`m=n`$ it is $`p^{-o(1)}`$ along a sequence exactly when $`u_n=p^{-o(1)}`$. Indeed $`u_{n-1}/2\le u_n\le u_{n-1}`$ by adding the last independent bit. The same criterion holds for either deterministic time coefficient (2). [Reflecting graph and exact gap multiplicities, (5)–(6a)](reading-binary-collisions-at-finitely-many-physical-scattering-angles.md#a-positive-annular-integral-for-the-binary-collision-probability)

## A deterministic mirror set for all multipliers

Put $`t=\lfloor p/(32(n+1))\rfloor`$. In this graph a nonzero site $`h`$ is a mirror if $`\|h/p\|>1/5`$ or the centered residue of $`(1+h)^{-1}`$ belongs to $`[-t,t]`$. Declare $`h=-1`$ a mirror. The rule uses only $`p`$. Let $`C_x(J,l)`$ count nonzero starts of length $`l`$ whose mirror positions are exactly $`J\subseteq\{0,\ldots,l-1\}`$. Write $`r=|J|`$, $`\mu=(t+1)/p`$, and let $`R`$ be the fraction of all starts satisfying $`\|x^i h/p\|\le1/10`$ for every $`i\notin J`$ in this window. For all sufficiently large primes, $`1\le l\le n+1`$ and $`\mathop{\mathrm{ord}}_p(x)\ge l`$,
```math
 \frac{C_x(J,l)}p\ge \tfrac12\mu^r R-C(l+1)(r+1)p^{-1/2},
 \qquad R\ge u_l^{C_0},                                                   \tag{3}
```
with absolute constants. In particular at a slow mark $`u_n=p^{-o(1)}`$, every prescribed pattern with $`r\le(1/2-\epsilon)\ln p/\ln n`$ and any such $`l`$ occurs at least $`p^{1-r\ln n/\ln p-o(1)}`$ times, simultaneously for all patterns and marks along the sequence. Here $`\epsilon>0`$ is fixed.

To prove (3), let $`B`$ be the set counted by $`pR`$. Its normalized autocorrelation $`G(h)=|B\cap(B+h)|/|B|`$ has mean $`R`$, takes values in $`[0,1]`$ and vanishes unless all prescribed passing sites belong to the full arc of radius $`1/5`$. Its Fourier coefficients are nonnegative and sum to one. The all-list central-arc bound at radius $`1/10`$ on the complete window gives $`R\ge u_l^{C_0}`$. [Collision mass on all the prescribed central arcs](how-much-fair-binary-collision-mass-stays-away-from-the-fourier-zeros.md#a-compactly-supported-fourier-test)

Use normalized Fourier coefficients and denote their absolute sum by $`\|\cdot\|_{\mathcal A}`$. For $`I_j=\{0,\ldots,j\}`$ write $`H_j(v)=|I_j\cap(I_j+v)|/|I_j|`$. Then $`\|H_j\|_{\mathcal A}=1`$ and $`\langle H_j\rangle=(j+1)/p`$. At each prescribed mirror test the reciprocal with $`H_t`$, supported on the extra mirror interval. At an unwanted mirror interval its indicator is bounded by $`2H_{2t}`$, of mean $`2(2t+1)/p`$. The maps $`h\mapsto(1+x^ih)^{-1}`$ have distinct simple poles for the whole window. For any sublist of $`s`$ maps the normalized mean of $`G`$ times the product of their tests equals the product of the means, with error $`O((s+1)p^{-1/2})`$ when all tests have Fourier norm one except possibly one of norm two. In the Fourier expansion any active reciprocal frequency gives a private simple pole, even after adding the linear character from $`G`$. The complete rational character-sum bound gives this error. With no active reciprocal frequency, orthogonality gives the main term. Giving a reciprocal value zero at its pole changes a normalized sum by at most $`2s/p`$. [Distinct-pole Weil bound, (3)](when-products-of-nearly-lossless-frequencies-are-uniform-at-every-residue.md#counting-lists-of-fractional-linear-maps)

Multiply $`G`$ by the $`r`$ required tests. Subtract their product with the majorant at each unwanted site, keeping $`G`$ in each term. This bounds the desired indicator from below, apart from the single zero start. The main term is $`R\mu^r[1-(l-r)2(2t+1)/p]\ge R\mu^r/2`$. The total error gives (3). In the growing-pattern assertion, $`u_l\ge u_n/2`$ and $`r\ln(32+o(1))=o(\ln p)`$, so the square-root error is smaller than the main term by a fixed power of $`p`$.

Take $`l=n+1`$ and $`J=\{0,n\}`$. At $`\mathop{\mathrm{ord}}_p(x)>n`$ the exact multiplicity at radius $`a_n`$ is $`2n C_x(J,n+1)`$. For the upper bound all the interior sites must lie in the central arc. Choose a largest subset of its $`n-1`$ power directions with distinct binary subset sums, of size $`b`$. The product of $`1+\cos(2\pi x^i h/p)`$ over them has mean one by dissociation, and is at least $`(1+\cos(2\pi/5))^b`$ on the interior event. If $`u_n\le p^{-\eta}`$ for fixed $`\eta>0`$, the interior binary law has at least $`1/(2u_n)`$ support points. Sauer–Shelah bounds this support by $`\sum_{j\le b}\binom{n-1}{j}`$, so $`b\gg_\eta n`$. Together with (3) this proves that the deterministic normalized multiplicity $`n C_x(J,n+1)/p`$ is $`p^{-o(1)}`$ exactly on slow sequences. A uniform power saving for either quantity gives a uniform power saving for the other. [Dissociated rank and the support bound](one-prescribed-sign-sequence-detects-all-slow-finite-power-sums.md)

## Exact gaps for the unmodified central arc

Fix $`0<\rho<1/2`$. Now place mirrors only at $`\|h/p\|>\rho`$. Let $`\alpha`$ be any nontorsion algebraic unit of degree $`d`$, with $`H=\ln M(\alpha)>0`$, and let $`x`$ be any reduction at $`p`$. Put $`b=\min(1,H/d)`$. With constants depending only on $`\rho`$, the following bound holds for the number $`N_m`$ of exact gaps of length $`m`$:
```math
 \begin{gathered}
 m\ge d,\qquad mb\ge C_\rho\ln(2/b),\qquad
 \ln p-mH\ge d\ln(C_\rho d/b)
 \\ \Longrightarrow\quad N_m\ge p e^{-mH}(c_\rho b/d)^d.
 \end{gathered}                                                           \tag{4}
```
A unit has a contracting conjugate $`\beta_-`$ and an expanding conjugate $`\beta_+`$ with $`|\beta_-|\le e^{-b}`$ and $`|\beta_+|\ge e^b`$, since the positive and the negative log moduli each have total magnitude $`H`$. Take $`\eta=b\min(\rho,1/2-\rho)/100`$ and $`A=\rho+6\eta`$. On the real character torus of $`O=\mathbb Z[\alpha]`$ choose the trace trajectory
```math
 s_i=A\mathop{\mathrm{Re}}(\beta_-^i)+A\mathop{\mathrm{Re}}(\beta_+^{i-m}),
 \qquad 0\le i\le m.
```
For a complex place use one half of the displayed coefficient in each conjugate coordinate. At each endpoint its own term equals $`A`$, while the other has absolute value at most $`A e^{-mb}<\eta`$. On interior indices the bound $`A(e^{-ib}+e^{-(m-i)b})`$ is largest at $`1`$ or $`m-1`$, by convexity, and is at most $`\rho-4\eta`$ by the first length condition, increasing $`C_\rho`$ as needed. Thus the desired two exits and all the interior passes hold with a margin exceeding $`2\eta`$.

Scale every trace coordinate by $`D_\sigma=\max(1,|\sigma\alpha|^m)`$. In these coordinates perturb the chosen character by at most $`\eta/(2d)`$ at each place. All $`m+1`$ phase variations are at most $`\eta`$. This box projects injectively to the torus: two points representing the same character have integral first $`d`$ trace differences of modulus below one, and these determine a trace functional on the power basis. Its normalized Haar measure is at least $`(c\eta/d)^d e^{-mH}`$, since the unscaled trace-dual covolume in ordinary real and complex coordinates is $`2^{-d_2}/\sqrt{|\mathrm{disc}(O)|}\le1`$, where $`d_2`$ counts the conjugate pairs. The scaled Voronoi cells of the $`p`$ modular characters have phase radius at most $`(d/2)(e^{mH}/p)^{1/d}\le\eta`$ by the norm and dual-lattice transference estimate. Every cell meeting this box has a successful center, so $`N_m`$ is at least $`p`$ times its Haar mass. This applies also at index and ramified primes. In particular $`\mathop{\mathrm{ord}}_p(x)>m`$ under (4), since $`p\mid N(\alpha^q-1)`$ for $`q=\mathop{\mathrm{ord}}_p(x)`$ and $`|N(\alpha^q-1)|\le2^d e^{qH}`$. [Trace box and modular covering radius, (3)](how-a-real-conjugate-forces-escape-from-the-central-arc.md#a-finite-estimate-without-a-lower-bound-on-the-observation-time)

For a fixed Salem or Pisot unit $`1<\alpha<3/2`$ take $`\rho=1/5`$. Its single real expanding place gives the upper bound $`O_\alpha(p e^{-mH})`$ on exact gaps by counting all interior survivors. The two-exit construction gives the matching lower bound. Consequently there is $`C_\alpha`$ such that for every sufficiently large reducing prime and $`C_\alpha\le m\le(\ln p)/H-C_\alpha`$, the unmodified graph satisfies
```math
       \#\{\lambda:|\lambda|=e^{-\tau-1/m}\}
                        \asymp_\alpha m p\,e^{-mH}.                       \tag{5}
```
At the binary width this is $`\asymp_\alpha n p^{1-\log_2\alpha}`$ on a single circle, including Lehmer's Salem number and the plastic number. [All-prime upper count on the original central arc, (6)](how-a-real-conjugate-forces-escape-from-the-central-arc.md#longest-runs-and-the-required-number-of-windows)
