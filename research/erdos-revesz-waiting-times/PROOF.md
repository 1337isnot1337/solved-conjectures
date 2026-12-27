# Waiting for a new site in a transient random walk

OpenAI Codex and Cinna Davis · 26 December 2026

## 1. The waiting time and a containment probability

Let $`S`$ start at zero and have independent increments uniform on the $`2d`$ coordinate unit vectors with either sign in $`\mathbb Z^d`$, where $`d\ge3`$. Write $`S[i,j]`$ for its set of positions from time $`i`$ through $`j`$, rounding finite endpoints down. All logarithms are natural. For $`a\in\{0,1\}`$ define

```math
 W_j^{(a)}=\min\{k\ge1:S_{j+k}\notin S[a,j]\},\qquad
 M_n^{(a)}=\max_{a\le j\le n} W_j^{(a)} .
```

The endpoint of a wait can exceed $`n`$. Erdős and Révész used $`a=1`$ in Question 20 (1987), <https://users.renyi.hu/~p_erdos/1987-26.pdf#page=6>, and $`a=0`$ in their limsup problem (1991), <https://real-j.mtak.hu/5468/1/StudScientMath_26.pdf#page=319>. We suppress the superscript when $`a=0`$. Define the discovery times and the maximum of the first $`n`$ discovery gaps by

```math
 D_0^{(a)}=a,\qquad
 D_{k+1}^{(a)}=D_k^{(a)}+W_{D_k^{(a)}}^{(a)},\qquad
 A_n^{(a)}=\max_{0\le k\lt n}(D_{k+1}^{(a)}-D_k^{(a)}).
```

All these times are finite almost surely by transience. Let $`P`$ be the transition matrix, $`B_r`$ the open Euclidean ball about zero of radius $`r`$, and $`|\mathbb S^{d-1}|`$ the area of the unit sphere. Put

```math
 g=\sum_{j\ge0}P^j(0,0),\quad
 c=\frac{(d-2)|\mathbb S^{d-1}|}{2d},\quad
 \lambda=\lambda_1(-\Delta/(2d),B_1)
```

with Dirichlet boundary condition. Define

```math
\begin{aligned}
 I&=\min_{r>0}\{2gc\,r^{d-2}+\lambda/r^2\}
    =dgc\,r_*^{d-2},\qquad
 r_*=\left(\frac{\lambda}{(d-2)gc}\right)^{1/d},
 \\ C_d&=(d-2)^{2/(d-2)} I^{-d/(d-2)},\qquad
 B(n)=C_d\frac{(\log n)^{d/(d-2)}}{(\log\log n)^{2/(d-2)}} .
\end{aligned}
```

Here $`B(n)`$ is used for large $`n`$. The expression minimized in $`I`$ diverges at both ends and its derivative has the sign of $`(d-2)gc\,r^d-\lambda`$.

**Theorem.** Almost surely, for both starting indices $`a`$,

```math
 M_n^{(a)}\sim B(n),\qquad
 \limsup_{n\to\infty}\frac{W_n^{(a)}}{B(n)}=1,\qquad
 A_n^{(a)}\sim B(n).
 \tag{1}
```

For either maximum $`Z_n`$ and every $`p>0`$ we have $`\mathbb E|Z_n/B(n)-1|^p\to0`$ and $`\mathbb E Z_n^p\sim B(n)^p`$.

Let $`X,Y`$ be independent copies of $`S`$. Write

```math
 q_k(t)=\Pr\{Y[0,t]\subseteq X[0,k]\},\qquad q(t)=q_\infty(t).
```

At a deterministic time $`j`$ reversal of the past gives $`\Pr(W_j>t)=q_j(t)`$. This representation and the limiting law with tail $`q`$ appear in Adrián Vázquez Velasco’s *kiwi-math-slopdrop*, S0194, §4, <https://github.com/aadrianvv/kiwi-math-slopdrop/blob/69279361e565ff31d9214a0658c08e4cbc53d80b/results/analysis-probability-and-optimization/s0194-erdos-revesz-planar-fresh-range-joint-beta-law/erdos-revesz-next-new-site-rayleigh-log-law.md#L72-L75>. To study long waits, we need the following estimates as $`R\to\infty`$. Set

```math
 T_R=R^d\log R,\quad H_R=R^{d-2}\log R,\quad
 k_R=\lfloor R^{2d+12}\rfloor,\quad
 \alpha=\frac{d-2}{d},\quad h(t)=d^{-2/d}t^\alpha(\log t)^{2/d}.
```

**Containment estimate.** We have

```math
 \lim_{R\to\infty}\frac{\log q(T_R)}{H_R}
 =\lim_{R\to\infty}\frac{\log q_{k_R}(T_R)}{H_R}=-I .
 \tag{2}
```

Since $`h(T_R)/H_R=(\log T_R/(d\log R))^{2/d}\to1`$ and $`T_R`$ increases continuously for $`R>1`$, this gives $`-\log q(t)\sim I h(t)`$. The second limit supplies independent trials with the same exponential cost.

**Starvation time.** Give a unit of food at each first visit, including time zero. Let $`L_s`$ be the step completing the first run of $`s`$ consecutive visits without food, using the same infinite walk for all positive integers $`s`$. Then

```math
 \log L_s\sim I h(s)\quad\text{almost surely},\qquad
 \log\mathbb E L_s\sim I h(s).
 \tag{3}
```

The two terms in $`I`$ come from covering a ball with $`X`$ and keeping $`Y`$ inside it. Li, Shi and Xu stated the corresponding unrestricted cost for covering a prescribed cube in (0.11) and the paragraph after it, <https://arxiv.org/pdf/2411.16398#page=4>. The excursion argument in §3 and the trace chain in §5 adapt our work on the largest covered cube, including the last-exit estimate for late returns. We give the arguments here. For an upper bound on containment we cannot presume the past has covered a ball. Sections 3–4 instead use the eigenvalue of the actual range, which can have holes. Section 5 proves the matching bound within the time limit $`k_R`$, and §6 derives (1) and (3).

## 2. Energy estimates

For a finitely supported real function $`f`$ on the lattice let

```math
 D(f)=\langle f,(1-P)f\rangle
 =\frac1{2d}\sum_{\{x,y\}:|x-y|=1}(f(x)-f(y))^2 .
```

Each edge occurs once. Let $`D_U`$ keep only edges with both endpoints in $`U`$. For a nonempty finite $`A`$ let $`P_A`$ be the restriction of $`P`$ to $`A\times A`$ and let $`\Lambda(A)`$ be the minimum of $`D(f)/\|f\|_2^2`$ over nonzero functions supported in $`A`$, extended by zero. Put $`\Lambda(\varnothing)=+\infty`$. Since $`|\langle f,P_A f\rangle|\le\langle |f|,P_A|f|\rangle`$, the operator norm of $`P_A`$ is $`1-\Lambda(A)`$ and a minimizer can be taken nonnegative. This also handles possible negative eigenvalues.

Write $`G(x)=\sum_{j\ge0}P^j(0,x)`$. We use

```math
 G(x)\sim c^{-1}|x|^{2-d},\qquad
 \sup_x P^j(0,x)\le C(1+j)^{-d/2},\qquad
 P^j(0,x)+P^{j+1}(0,x)\ge c_A j^{-d/2}
```

where the last estimate holds for fixed $`A`$, $`|x|\le A\sqrt j`$ and large $`j`$. The sum of two times accounts for period two. We also use elliptic Harnack on a fixed interior fraction of a box. See Lawler and Limic, *Random Walk: A Modern Introduction*, Theorems 4.3.1, 2.1.3 and 6.3.9, respectively, <https://www.math.uchicago.edu/~lawler/srwbook.pdf#page=81>, <https://www.math.uchicago.edu/~lawler/srwbook.pdf#page=27> and <https://www.math.uchicago.edu/~lawler/srwbook.pdf#page=131>. The covariance matrix here is $`I_d/d`$. Constants denoted by $`C`$ may change from line to line.

### A cube with a zero of the function

Let $`Q`$ be a lattice cube with $`m`$ sites per side and let $`\bar f_Q`$ denote its counting average. If $`f(z)=0`$ anywhere in $`Q`$, then

```math
 \sum_{x\in Q}f(x)^2\le C m^d D_Q(f).
 \tag{4}
```

When the distance of $`z`$ to the complement tends to infinity, uniformly under that condition,

```math
 |f(z)-\bar f_Q|^2\le (g+o(1))D_Q(f).
 \tag{5}
```

For both statements use the walk that holds on proposed steps outside $`Q`$. Let $`L`$ be the identity minus its transition matrix, so $`\langle f,Lf\rangle=D_Q(f)`$. On coordinates $`0\le j<m`$ the one-dimensional orthonormal vectors are the constant $`m^{-1/2}`$ and

```math
 (2/m)^{1/2}\cos\big(\pi k(j+1/2)/m\big),\qquad 1\le k\lt m .
```

Substitution, including at the two ends, gives tensor product eigenvectors $`\phi_k`$ of $`L`$ with eigenvalues $`\mu_k=d^{-1}\sum_i(1-\cos(\pi k_i/m))\ge c'|k|^2/m^2`$. Thus $`\sum_Q(f-\bar f_Q)^2\le C m^2D_Q(f)`$. Cauchy–Schwarz on the nonconstant modes bounds the left side of (5) by $`D_Q(f)`$ times

```math
 \sum_{k\ne0}\frac{\phi_k(z)^2}{\mu_k}
 =\int_0^\infty\big((e^{-tL})(z,z)-m^{-d}\big)\,dt .
```

The integrand lies between zero and one. For $`t\ge1`$ it is at most

```math
 C m^{-d}\sum_{k\in\mathbb Z^d\setminus\{0\}} e^{-c'|k|^2t/m^2}
 \le C' t^{-d/2}.
```

For $`t\le m^2`$ sum the product of one-dimensional Gaussian bounds. For larger $`t`$ the nonzero modes give a bound $`C m^{-d}e^{-c''t/m^2}`$. This integrable majorant bounds the multiplier uniformly, including at corners. At a zero it bounds $`\bar f_Q^2`$ by $`C D_Q(f)`$, which together with the variance estimate proves (4).

At an interior site the rate-one Poisson walk agrees with the unrestricted walk until it attempts to leave. For fixed $`t`$ the probability of enough jumps to reach the exterior tends uniformly to zero as the margin grows. Thus dominated convergence gives the limiting integral $`\int_0^\infty e^{-t}\sum_{j\ge0}t^j P^j(0,0)/j!\,dt=g`$. This proves (5). The same proof works for rectangular boxes with side lengths comparable to $`m`$, using the corresponding length in each coordinate and $`|Q|^{-1}`$ for the constant mode in the heat kernel.

### Two continuum inequalities

Write $`\mathcal D(v)=(2d)^{-1}\int_{\mathbb R^d}|\nabla v|^2`$. For every bounded measurable $`E`$ of positive volume and $`\xi>0`$ there exists a bounded density $`p\ge0`$ vanishing off $`E`$ such that

```math
 \sup_u\int c^{-1}|u-v|^{2-d}p(v)\,dv\le1,\qquad
 \int p\ge c\left(\frac{|E|}{|B_1|}\right)^{(d-2)/d}-\xi .
 \tag{6}
```

To see this, minimize $`\mathcal D(v)+b\int_E(1-v)^2`$ for $`b>0`$ on the completion of smooth compactly supported tests in the gradient norm. Sobolev embedding into $`L^{2d/(d-2)}`$ gives local $`L^2`$ control. Coercivity, weak lower semicontinuity and strict convexity yield a unique minimizer, with $`0\le v\le1`$ by truncation. Its Euler equation is

```math
 -\Delta v/(2d)=p,\qquad p=b\,1_E(1-v).
```

The fundamental solution is $`c^{-1}|x|^{2-d}`$. Its convolution with $`p`$ is continuous by local integrability of the kernel and boundedness of $`p`$ with bounded support. The gradient is locally bounded and decays as $`O(|x|^{1-d})`$ at infinity. Cutting off at radius $`L`$ costs $`O(L^{2-d})`$ in squared gradient error, and mollification then puts the potential in the same completion. Uniqueness of the weak solution there identifies it with $`v`$. Continuity gives the potential bound everywhere. Testing the equation by $`v`$ gives $`\mathcal D(v)=\int pv`$, so the minimum equals $`\int p`$. For the Sobolev inequality and fundamental solution see J. K. Hunter, *Notes on Partial Differential Equations*, Theorem 3.28 and equation (2.12), <https://www.math.ucdavis.edu/~hunter/pdes/ch3.pdf#page=19> and <https://www.math.ucdavis.edu/~hunter/pdes/ch2.pdf#page=16>.

Let $`B_r`$ have volume $`|E|`$. For clipped compactly supported competitors, symmetric decreasing rearrangement lowers the energy by Pólya–Szegő. It increases $`\int_E(2v-v^2)`$ when $`E`$ is replaced by $`B_r`$, since $`2v-v^2`$ increases on $`[0,1]`$ and each superlevel intersection has volume at most the smaller of the two volumes. By density and truncation the minimum for $`E`$ therefore dominates that for $`B_r`$. This argument needs no global $`L^2`$ bound on the minimizer. See A. Burchard, *A Short Course on Rearrangement Inequalities*, Theorem 4.7, <https://www.math.toronto.edu/almut/rearrange.pdf#page=36>.

As $`b\to\infty`$ the ball minima increase to $`cr^{d-2}`$. Indeed $`\min(1,(r/|x|)^{d-2})`$ is an admissible test with this energy and zero penalty. A weak limit of minimizers along any sequence tending to infinity equals one on $`B_r`$ almost everywhere since the penalized integral is bounded. Along almost every ray a function in this space equal to one on the ball has a locally absolutely continuous radial representative tending to zero along a subsequence at infinity by Sobolev integrability. Cauchy–Schwarz from $`r`$ to infinity with $`\int_r^\infty s^{1-d}ds=r^{2-d}/(d-2)`$ gives radial energy at least $`(d-2)r^{d-2}`$ per direction before the factor $`1/(2d)`$. Integrating and using weak lower semicontinuity gives the matching bound. Taking $`b`$ sufficiently large proves (6).

For every nonnegative compactly supported $`v\in H^1(\mathbb R^d)`$ of $`L^2`$ norm one we also have

```math
 \mathcal D(v)\ge\lambda\left(\frac{|B_1|}{|\{v>0\}|}\right)^{2/d}.
 \tag{7}
```

Indeed its rearrangement is supported on the closed ball of volume $`|\{v>0\}|`$. It belongs to $`H^1_0`$ of the open ball by slightly shrinking the support and then mollifying inside. Pólya–Szegő and the scaled Dirichlet Rayleigh principle give (7).

## 3. Fully visited cubes chosen from the range

Take a bounded density $`p`$ from (6) with $`F=\int p>0`$. Form cells $`C_x^R=x/R+[0,1/R)^d`$ and weights $`w_x=R^{d-2}\int_{C_x^R}p`$. Then

```math
 \sum_x w_x=F R^{d-2},\qquad
 w_*=\|w\|_\infty\le\|p\|_\infty R^{-2},\qquad
 \sup_y\sum_x G(x-y)w_x\le1+o(1).
 \tag{8}
```

For the last assertion fix $`\eta>0`$. On $`|x-y|>\eta R`$ the quantity $`R^{d-2}G(x-y)`$ agrees with $`c^{-1}|v-y/R|^{2-d}`$ for $`v\in C_x^R`$ up to relative error $`o(1)+O(1/(\eta R))`$, uniformly in $`y`$. The remaining sum is at most $`Cw_*(1+\eta R)^2`$ by summing the Green bound over shells. Apply (6), then let $`\eta\downarrow0`$.

Fix $`0<\delta<1/4`$. Partition the lattice into disjoint cubes with $`m=\lfloor R^{(2-\delta)/d}\rfloor`$ sites per side. Let $`\mathcal U`$ be the union of **all** partition cubes fully visited by $`X`$ in its infinite lifetime. For fixed $`0<\theta<1`$ we claim

```math
 \limsup_{R\to\infty}\frac1{H_R}\log\sup_y
 \Pr_y\left\{\sum_{x\in\mathcal U}w_x\ge\theta F R^{d-2}\right\}
 \le-2g(1-\delta)^3\theta F .
 \tag{9}
```

Here $`y`$ is the starting point of $`X`$. We bound the probability in (9) using the weighted occupation of the entire walk. Set $`L_x=\sum_{j\ge0}1_{\{X_j=x\}}`$ and $`V=\sum_x w_xL_x`$. In the expansion of $`V^k`$, sorting the times weakly and multiplying by $`k!`$ only overcounts ties. Summing the nonnegative time increments by the Markov property, starting with the last increment, gives $`\mathbb E_y V^k\le k!\|Gw\|_\infty^k`$. Hence for every fixed $`0<s<1`$ and large $`R`$,

```math
 \sup_y\mathbb E_y e^{sV}\le[1-s(1+o(1))]^{-1}.
 \tag{10}
```

Call an error negligible if the limsup of its log probability divided by $`H_R`$ is $`-\infty`$ uniformly in the start. We show that, outside such an error, the event in (9) implies $`V/H_R\ge 2g(1-\delta)^3\theta F-o(1)`$.

### Conditioning for separated sites

All positive-weight sites lie in a deterministic box of side $`O(R)`$. Color them by the residues of their coordinates modulo $`10\ell`$, with $`\ell`$ a large integer fixed below. Work with one color at a time. About each center $`x`$ of that color draw closed lattice cubes of sup radii $`\ell`$ and $`3\ell`$. On first entering any inner cube, keep the entrance vertex, follow the path to its first exit from the corresponding outer cube, and keep the exit vertex. Hide the intervening path and its duration. Resume the search at the exit. The outer cubes are separated and only finitely many such segments occur almost surely, by transience.

Condition on the exterior strings, the entrance and exit sites, and the final event that no further inner cube is entered. For any given record, the probability of a compatible list of hidden paths factors as the product of their path probabilities times an exterior factor. The latter includes the final escape probability and is the same for all compatible lists. Summing independently over each path, including its length, normalizes each factor by the probability of its specified exit. Thus the hidden paths are independent given the record. No duration or total time has been fixed.

If the starting point lies in an inner cube, include that cube in this procedure but discard its center from the estimates for this color. For all remaining centers the entrances have sup distance $`\ell`$ from the center. Every visit to a retained center occurs within its own assigned segments.

For segment $`i`$ assigned to $`x`$, denote its conditional hit probability by $`p_i`$ and its number of visits to $`x`$ by $`N_i`$. Write $`u,z`$ for its entrance and exit vertices, $`\tau`$ for the first outer exit, $`T_x`$ for the first hit of $`x`$ including time zero and $`H_z(v)=\Pr_v(X_\tau=z)`$. Then

```math
 p_i=\Pr_u(T_x<\tau)\frac{H_z(x)}{H_z(u)}
 \le C\frac{G(u-x)}g\le C'\ell^{2-d}.
```

Indeed $`H_z`$ is nonnegative harmonic throughout the interior, and Harnack compares its values on the inner cube uniformly for attainable exits. The unrestricted hitting probability is $`G(u-x)/g`$ by restarting at $`x`$.

Let $`r_\ell=\Pr_x(T_x^+<\tau)`$ for the first strictly positive return. From $`x`$ the joint probability of $`k\ge1`$ visits before exit and exit at $`z`$ equals

```math
 r_\ell^{\,k-1}\Pr_x(\tau\lt T_x^+,X_\tau=z).
```

Consequently, given a hit, the visit count remains geometric even with the specified exit. Its mean $`g_\ell=(1-r_\ell)^{-1}`$ increases to $`g`$. Conditional on the record, $`\mathbb E N_i=g_\ell p_i`$ and $`\mathbb E N_i^2=(2g_\ell^2-g_\ell)p_i`$. Choose $`\ell`$ so that $`g_\ell\ge(1-\delta)g`$ and $`-\log(1-p_i)\le p_i/(1-\delta)`$ uniformly.

### How many covered centers can have low hit probabilities?

Call a retained center deficient when $`\sum_{i\text{ at }x}p_i<2(1-\delta)^2\log R`$. Given the record, its miss probability is $`\prod_{i\text{ at }x}(1-p_i)\ge R^{-2+2\delta}`$. Misses of distinct centers of this color are conditionally independent.

Consider **each fixed union** of partition cubes meeting the support box. Given the record its deficient centers are determined. If there are at least $`R^{d-\delta/2}`$ of this color, full coverage of the union requires that all of them be hit. There are $`O((R/m+1)^d)=O(R^{d-2+\delta})`$ candidate cubes. Summing over all their subfamilies bounds the conditional probability that some fully covered union contains that many deficient centers by

```math
 \exp\{O(R^{d-2+\delta})-R^{d-2+3\delta/2}\}.
 \tag{11}
```

This error is negligible even after averaging over the record. Restricting $`\mathcal U`$ to the cubes meeting the box loses no weight. Thus its deficient centers of this color carry weight $`O(R^{d-2-\delta/2})`$ outside a negligible error. We have never conditioned on which union is covered.

### From conditional means to actual occupation

Let $`W=\sum_i w_{x_i}N_i`$ use **every** segment at a retained center $`x_i`$ of this color, including centers outside $`\mathcal U`$. Let $`M`$ be its conditional mean. The sum of the conditional second moments of these weighted summands is at most $`2g w_* M`$. Conditional independence and $`e^{-v}\le1-v+v^2/2`$ for $`v\ge0`$ imply

```math
 \mathbb E(e^{-tW}\mid\text{record})\le \exp(-tM+g t^2w_*M).
```

Taking $`t=\varepsilon/(2gw_*)`$ yields
$`\Pr(W<(1-\varepsilon)M\mid\text{record})\le\exp(-\varepsilon^2 M/(4g w_*))`$.
Use $`\varepsilon=1/\log R`$ for $`M\ge H_R/\log R`$. The magnitude of the exponent divided by $`H_R`$ is then at least a constant times $`R^2/(\log R)^3`$. For smaller $`M`$ use $`W\ge0`$.

Sum the unconditional error probabilities over the fixed number of colors. Their conditioning records need not be independent. Outside the errors the actual sums over disjoint colors add to at most $`V`$ and are together at least $`1-1/\log R`$ times the sum of their conditional means, up to $`o(H_R)`$. Every nondeficient retained center contributes at least $`2g(1-\delta)^3w_x\log R`$ to its own mean. Hence the sum of the means is at least

```math
 2g(1-\delta)^3\log R
 \left(\sum_{x\in\mathcal U}w_x-O(R^{d-2-\delta/2})-O(R^{-2})\right).
```

The last term accounts for at most one discarded center per color. This proves the required lower bound on $`V`$. Exponential Markov with (10), followed by $`s\uparrow1`$, proves (9).

The proof of (9) only uses (8), with $`w_*\le C R^{-2}`$, and the bound on the number of candidate cubes. It holds uniformly for nonnegative weights supported on a bounded number of boxes of side $`O(R)`$ with arbitrary translations, provided (8) holds uniformly with fixed $`F>0`$. The same count in (11) applies to the cubes meeting any of those boxes.

## 4. Low eigenvalues of the range

Fix $`K,b>0`$, put $`D_R=[-KR,KR]^d\cap\mathbb Z^d`$ and set $`J(b)=2gc(\lambda/b)^{(d-2)/2}`$. We will prove

```math
 \limsup_{R\to\infty}H_R^{-1}\log\sup_y
 \Pr_y\{\Lambda(X[0,\infty)\cap D_R)\le b/R^2\}\le-J(b).
 \tag{12}
```

### A finite family of tests for the possible eigenfunctions

For $`f\ge0`$ supported in $`D_R`$ with $`\|f\|_2=1`$ and $`R^2D(f)\le b`$, put $`v_R=R^{d/2} f(x)`$ on $`C_x^R`$. These functions have bounded common support for $`R\ge1`$. For a translation by $`h e_i`$ with $`|h|\le1/R`$,

```math
 \|\tau_{h e_i}v_R-v_R\|_2^2
 =R|h|\sum_x|f(x+e_i)-f(x)|^2\le 2db|h|/R.
```

Indeed, only a fraction $`R|h|`$ of each cell crosses its boundary in that direction. Splitting a translation into whole grid steps and remainders gives a uniform $`L^2`$ modulus $`C_{d,b}(|h|+\sqrt{|h|})`$. By the Kolmogorov–Riesz theorem every sequence with $`R\to\infty`$ has a strongly convergent subsequence in $`L^2`$. See Hanche-Olsen and Holden, Theorem 5, <https://arxiv.org/pdf/0906.4883#page=3>.

The scaled forward differences $`R(v_R(\cdot+e_i/R)-v_R)`$ have sum of squared norms $`2d R^2D(f)`$. Passing to a further weakly convergent subsequence and moving each difference onto a smooth test function as a negative backward difference identifies the limits with the distributional derivatives of the strong limit $`v`$. Thus $`v\ge0`$, $`\|v\|_2=1`$, its support is in $`[-K,K]^d`$ and $`\mathcal D(v)\le b`$. The set of all such continuum functions is itself compact in $`L^2`$ by the same criterion, using $`\|\tau_h v-v\|_2\le |h|\|\nabla v\|_2`$ and weak lower semicontinuity.

Fix $`\delta,\theta`$ as in (9) and $`\xi>0`$ small. For each $`v`$ in this compact set, (7) gives $`|\{v>0\}|\ge |B_1|(\lambda/b)^{d/2}`$. Choose $`\eta>0`$ sufficiently small that (6) on $`E=\{v>\eta\}`$ supplies a density $`p`$ with $`F=\int p\ge c(\lambda/b)^{(d-2)/2}-2\xi>0`$. This uses continuity from below of the volumes as $`\eta\downarrow0`$.

Suppose now that $`f`$ is supported in the range of $`X`$. Every partition cube outside $`\mathcal U`$ contains a zero of the extended $`f`$. The cubes are disjoint, so (4) gives

```math
 \int_{\bigcup_{x\notin\mathcal U} C_x^R} v_R^2
 \le C m^d D(f)\le C b R^{-\delta}.
 \tag{13}
```

On this same region the integral of $`p`$ is at most

```math
 \frac{2\|p\|_\infty}{\eta^2}
 \big(\|v_R-v\|_2^2+C b R^{-\delta}\big)
```

since $`p`$ vanishes where $`v\le\eta`$. In a sufficiently small fixed open $`L^2`$ ball about $`v`$ this is at most $`(1-\theta)F`$ for all large $`R`$. Thus the event in (9) holds for the weights of this $`p`$.

Take a finite subcover by these neighborhoods before sending $`R`$ to infinity. They contain every eligible $`v_R`$ for all sufficiently large $`R`$, since otherwise a subsequential limit would belong to one of the open neighborhoods. If the compact set is empty, the same argument rules out all such $`v_R`$ eventually. On the event in (12), take for $`f`$ a normalized nonnegative ground state. Applying (9) to the finite list of deterministic densities and letting $`\theta\uparrow1`$, $`\delta\downarrow0`$ and $`\xi\downarrow0`$ proves (12).

### Localization and confinement

Put $`t=\lfloor T_R\rfloor`$ and $`A=X[0,\infty)\cap[-t,t]^d`$. A walk from zero cannot leave this window by step $`t`$. By Cauchy–Schwarz and the killed operator norm,

```math
 \Pr(Y[0,t]\subseteq A\mid X)
 =\langle 1_{\{0\}},P_A^t1_A\rangle
 \le (2t+1)^{d/2}e^{-t\Lambda(A)}.
 \tag{14}
```

To transfer (12) to this larger window, sample a fixed nonzero smooth bump supported in $`(-1,1)^d`$ at mesh $`1/(KR)`$ and normalize the resulting lattice array $`w`$ in $`\ell^2`$. Its squared differences in each coordinate sum to $`O((KR)^{-2})`$ by the derivative bound and the Riemann sum for its norm. The translates $`w_z(x)=w(x-z)`$ satisfy $`\sum_z w_z(x)^2=1`$. For a nonnegative ground state $`f`$ of norm one on $`A`$, expansion on each edge gives

```math
 \begin{aligned}
 \sum_z D(w_z f)
 &=D(f)+\frac1{2d}\sum_{\{x,y\}:|x-y|=1}
 f(x)f(y)\sum_z(w_z(x)-w_z(y))^2
 \\ &\le D(f)+C/(KR)^2 .
 \end{aligned}
```

Here $`\sum_{\{x,y\}:|x-y|=1} f(x)f(y)\le d`$ by $`2uv\le u^2+v^2`$. Since $`\sum_z\|w_z f\|_2^2=1`$, some nonzero piece has Rayleigh quotient at most $`\Lambda(A)+C/(KR)^2`$. Its support lies in the range intersected with $`z+D_R`$. At most $`O((t+KR+1)^d)`$ translates meet the window. If $`R^2\Lambda(A)\le b`$, apply (12) with $`b+C/K^2`$ to this list, translating the starting point in each application. The logarithm of the number of translates is $`o(H_R)`$. First take the limsup in $`R`$ and then let $`K\to\infty`$ to obtain (12) for $`A`$. This argument also works for any fixed multiple of the window size.

Divide the possible values of $`R^2\Lambda(A)`$ below a fixed cutoff $`L>I`$ into intervals $`[j\varepsilon,(j+1)\varepsilon)`$, allowing the last interval to reach past $`L`$. In each interval (14) gives a confinement cost of at least $`j\varepsilon`$ on the scale $`H_R`$, up to $`o(1)`$, since $`t/R^2\sim H_R`$. The probability of the interval costs at least $`J((j+1)\varepsilon)`$ on that scale by (12). Their sum is at least

```math
 j\varepsilon+2gc\left(\frac{\lambda}{(j+1)\varepsilon}\right)^{(d-2)/2}
 \ge I-\varepsilon
```

by using $`r^2=\lambda/((j+1)\varepsilon)`$ in the minimum for $`I`$. This includes the first interval. Above $`L`$ use (14) alone. Summing finitely many bounds and sending $`\varepsilon\downarrow0`$ proves the upper bound in (2) for $`q`$, hence also for $`q_{k_R}\le q`$.

## 5. Covering a ball within a polynomial time limit

Fix $`r>0`$ and put $`K_R=RB_r\cap\mathbb Z^d`$. We first prove

```math
 \liminf_{R\to\infty}H_R^{-1}\log\Pr_0\{K_R\subseteq X[0,k_R]\}
 \ge-2gc\,r^{d-2}.
 \tag{15}
```

### Enlarging the set for the pinning estimate

For fixed $`\eta>0`$ choose finitely many open axis-parallel cubes centered in $`\overline B_r`$, with closures in $`B_{r+\eta}`$, whose concentric half-cubes cover $`\overline B_r`$. Compactness gives such a choice. The overlap graph is connected since otherwise the components would separate the connected closed ball into disjoint nonempty relatively open sets. Dilate the cubes by $`R`$ and intersect with the lattice. Let $`U`$ be their union, $`V=|U|\asymp R^d`$. Each lattice box has side lengths comparable to $`R`$, and each pair corresponding to overlapping open cubes shares at least a constant times $`R^d`$ sites for large $`R`$.

We claim $`\sum_U(f-\bar f_U)^2\le C R^2D_U(f)`$. This holds on individual boxes by §2. On a pair of overlapping boxes the squared difference of the means is bounded by twice the sum of their variances divided by the intersection size, hence by $`C R^{2-d}D_U(f)`$. Chain along the fixed connected graph, bound the deviations from one reference mean on all boxes, and use optimality of the global mean.

Each $`x\in K_R`$ lies in some box $`Q`$ with margin at least a fixed positive multiple of $`R`$. The global variance bound gives $`|\bar f_Q-\bar f_U|\le C R^{1-d/2}\sqrt{D_U(f)}`$ by averaging on $`Q`$. If $`f(x)=0`$, (5) therefore gives

```math
 |\bar f_U|\le\big(\sqrt{g+o(1)}+C R^{1-d/2}\big)\sqrt{D_U(f)}.
```

Since $`R^2=o(V)`$, adding the variance and $`V\bar f_U^2`$ yields uniformly in $`x\in K_R`$

```math
 \sum_U f^2\le (g+o(1))V D_U(f)\qquad(f(x)=0).
 \tag{16}
```

### The cost of successive returns

Write $`T_U^+=\inf\{j\ge1:X_j\in U\}`$, $`e_U(u)=\Pr_u(T_U^+=\infty)`$ for $`u\in U`$ and $`C_U=\sum_{u\in U}e_U(u)`$. Starting at zero in $`U`$, summing over the last visit time and site gives $`1=\sum_{u\in U}G(u)e_U(u)`$. The Green asymptotic bounds $`G(u)`$ below uniformly on $`U\subset RB_{r+\eta}`$ by $`(c^{-1}-o(1))((r+\eta)R)^{2-d}`$, using positivity on each bounded set. Hence

```math
 C_U\le(c+o(1))(r+\eta)^{d-2}R^{d-2}.
 \tag{17}
```

Set $`J=\lceil R^8\rceil`$. Define a substochastic return matrix on $`U`$ by

```math
 A(u,v)=\Pr_u(T_U^+\le J,\ X_{T_U^+}=v),\qquad
 a_u=\sum_v A(u,v),\qquad Z=\sum_u a_u .
```

Reversing each first-return path preserves its weight and length, so $`A`$ is symmetric. Every site has an internal neighbor for large $`R`$, hence $`a_u>0`$. If the first return is finite and later than $`J`$, the **last** visit is also later than $`J`$. Consequently

```math
 \begin{aligned}
 0\le1-a_u-e_U(u)&=\Pr_u(J\lt T_U^+<\infty)
 \\ &\le\sum_{j>J}\sum_{v\in U}P^j(u,v)e_U(v)
 \le C C_U J^{1-d/2}.
 \end{aligned}
```

The inequality allows paths that already returned by $`J`$. Counting last visits supplies the factor $`e_U(v)`$, essential here in dimension three. As $`V J^{1-d/2}=O(R^{8-3d})=o(1)`$, summation gives $`\sum_u(1-a_u)=(1+o(1))C_U`$ and $`Z\sim V`$.

### The trace chain and the remaining targets

Normalize the rows to get $`Q(u,v)=A(u,v)/a_u`$. This Markov chain is reversible in the weights $`a`$ and has stationary law $`\pi(u)=a_u/Z`$. For $`f(x)=0`$ at any $`x\in K_R`$,

```math
 \langle f,(1-Q)f\rangle_a
 =\tfrac12\sum_{u,v\in U}A(u,v)(f(u)-f(v))^2\ge D_U(f)
```

by keeping only one-step returns along internal edges. Also $`\|f\|_a^2\le\sum_U f^2`$. By (16) the operator norm of $`Q`$ killed at $`x`$ is at most $`1-1/((g+o(1))V)`$, using entrywise nonnegativity and self-adjointness as in §2. The probability that the stationary chain misses $`x`$ through $`m`$ transitions is the inner product in $`\pi`$ of $`1_{U\setminus\{x\}}`$ with the killed matrix power applied to the same indicator. It is at most $`\exp(-m/((g+o(1))V))`$.

Fix $`0<\rho<1`$ and let $`m=\lceil(2+\rho)g V\log R\rceil`$. The expected number of missed sites in $`K_R`$ is $`O(R^{d-2-\rho/2})`$. With probability tending to one, at most $`N=\lceil R^{d-2-\rho/4}\rceil`$ sites are missed. On a stationary trace path $`Z_0,\ldots,Z_m`$ the expected cost of the conditioning satisfies

```math
 \mathbb E_\pi\sum_{i=0}^{m-1}(-\log a_{Z_i})
 =\frac mZ\sum_{u\in U}(-a_u\log a_u)
 \le\frac mZ\sum_u(1-a_u)
 \le(1+o(1))m C_U/V .
```

By Markov's inequality the probability of both the miss bound and cost at most $`(1+\rho)m C_U/V`$ is at least $`\rho/(1+\rho)-o(1)`$. Averaging over the initial site selects a deterministic $`u_*\in U`$ for which the same two requirements have probability bounded below by a positive constant depending on $`\rho`$.

From $`u_*`$, the ordinary walk realizes a particular trace and all $`m`$ returns within the individual limits $`J`$ with probability $`\prod_{i<m}A(Z_i,Z_{i+1})`$. This is the trace-chain probability times $`\prod_{i<m}a_{Z_i}`$. Summing over the qualifying traces thus gives probability at least a positive constant times $`\exp(-(1+\rho)m C_U/V)`$, using at most $`mJ`$ steps. We impose no fixed time for the last return.

Reach $`u_*`$ from zero along a fixed path of length $`O(R)`$. Its negative log probability is $`O(R)=o(H_R)`$, also when $`d=3`$. After the last trace return, order the at most $`N`$ missed targets deterministically from the trace. From the last return site or any preceding target, the next target is at distance $`O(R)`$. By the two-time bound of §2 the probability of a hit within $`\lceil R^2\rceil+1`$ steps is at least $`c'R^{-d}`$, using at least half the sum of the two endpoint probabilities. Restart at successive hitting times. The extra negative log probability is $`O(N\log R)=o(H_R)`$. The total number of steps is bounded by

```math
 O(R)+O(R^{d+8}\log R)+O(NR^2)=o(R^{2d+12}).
```

Dividing the total negative log cost by $`H_R`$ and using (17) gives a limsup at most $`(1+\rho)(2+\rho)gc(r+\eta)^{d-2}`$. Send $`\rho,\eta\downarrow0`$ to prove (15).

### Confinement of the independent walk

Sampling any nonzero smooth test compactly supported in $`B_r`$ at $`x/R`$, the norm and differences are Riemann sums. The lattice Rayleigh quotient times $`R^2`$ tends to $`\mathcal D(v)/\|v\|_2^2`$ for that test $`v`$. Taking the infimum gives $`\Lambda(K_R)\le(\lambda/r^2+o(1))R^{-2}`$. Normalize a nonnegative ground state $`f`$ to have maximum one at $`y`$. Then

```math
 (P_{K_R}^{\,t}1)(y)\ge(P_{K_R}^{\,t} f)(y)=(1-\Lambda(K_R))^t .
```

Reach $`y`$ from zero by a fixed coordinate path with nondecreasing absolute coordinate values, staying in the ball at negative log cost $`O(R)`$. Require another $`t=\lfloor T_R\rfloor`$ steps inside. Since $`T_R R^{-4}=o(H_R)`$, the negative log cost of confinement is at most $`(\lambda/r^2+o(1))H_R`$. Independence and (15) now give

```math
 \liminf_{R\to\infty}H_R^{-1}\log q_{k_R}(T_R)
 \ge -2gc\, r^{d-2}-\lambda/r^2.
```

Choose $`r=r_*`$. This lower bound also holds for $`q`$, completing (2).

## 6. From independent paths to the original walk

At a fixed $`j`$, the path $`S_{j-i}-S_j`$ for $`0\le i\le j`$ has reversed, negated independent increments. It is a simple walk independent of the translated future. In particular

```math
 \Pr(W_j>t)=q_j(t)\le q(t).
```

For $`a=1`$ the reversed length is $`j-1`$. More generally the process $`\widetilde S_i=S_{i+1}-S_1`$ has the original walk law, and $`W_j^{(1)}(S)=W_{j-1}(\widetilde S)`$, $`M_n^{(1)}(S)=M_{n-1}(\widetilde S)`$, $`A_n^{(1)}(S)=A_n(\widetilde S)`$. It suffices to prove the conclusions for $`a=0`$, then intersect the two probability-one events.

### Long waits on disjoint blocks

The definitions give $`\log B(n)\sim\alpha^{-1}\log\log n`$ and

```math
 \frac{I h(B(n))}{\log n}\longrightarrow
 I C_d^\alpha(d-2)^{-2/d}=1,\qquad
 \frac{h(uB(n))}{h(B(n))}\longrightarrow u^\alpha\quad(u>0).
```

For $`u>1`$ the union bound and (2) yield

```math
 \Pr(M_n>uB(n))\le(n+1)n^{-u^\alpha+o(1)}.
 \tag{18}
```

For $`0<u<1`$ solve $`T_R=uB(n)`$ and put $`k=k_R`$, $`t=\lfloor T_R\rfloor`$. Divide the first $`n`$ increments into disjoint full blocks of $`k+t`$ increments and a remainder. In each block split after the first $`k`$ increments, reverse those increments and change their signs, and use the next $`t`$ increments in their original order. Translate both paths to start at zero. If the latter path lies in the range of the former, every one of the next $`t`$ sites has already been seen before or at the split. The actual wait there exceeds $`t`$ and hence exceeds $`uB(n)`$ regardless of the history before the block.

These sufficient events depend on disjoint sets of increments and have probability $`q_k(t)=n^{-u^\alpha+o(1)}`$ by (2). The block length is at most a fixed power of $`\log n`$, so there are $`n^{1+o(1)}`$ trials. Therefore

```math
 \Pr(M_n\le uB(n))\le\exp(-n^{1-u^\alpha+o(1)}).
 \tag{19}
```

Both error bounds are summable at $`n=2^l`$. Apply Borel–Cantelli for countably many $`u`$ approaching one from either side. Monotonicity of $`M_n`$ and eventual monotonicity of $`B`$, with $`B(2n)/B(n)\to1`$, give the full limit for $`M_n`$. This bounds the individual limsup from above. Indices $`j_n\le n`$ attaining $`M_n`$ tend to infinity since each fixed wait is finite and $`M_n\to\infty`$. Then $`W_{j_n}/B(j_n)\ge M_n/B(n)`$ eventually, proving the reverse bound.

### Discovery times

On $`[D_k,D_{k+1})`$ the wait at $`j`$ equals $`D_{k+1}-j`$. Thus $`A_n=M_{D_{n-1}}`$, including the entire gap that ends at $`D_n`$.

Here is a proof of the linear range law needed for this change of index. Extend the independent increments to all integer times. Mark each time when the current site differs from every site in its infinite past. The marks depend only on differences and form a stationary ergodic process, as a factor of the two-sided independent shift. By reversal their mean is $`\Pr_0(T_0^+=\infty)=1/g`$, since the lifetime count at zero is geometric. These marks minorize the discovery indicators of the forward walk. For fixed $`m`$ the marks requiring avoidance only of the previous $`m`$ positions majorize the forward discovery indicators from step $`m`$ on. They too are stationary ergodic and their means decrease to $`1/g`$. Apply the ergodic theorem and then let $`m\to\infty`$ to obtain $`|S[0,n]|/n\to1/g`$ almost surely. Since $`|S[0,D_n]|=n+1`$, we have $`D_n/n\to g`$. Therefore $`B(D_{n-1})/B(n)\to1`$ and (1) follows.

### Moments

From (2) and the increasing logarithmic factor in $`h`$, for some $`c_0>0`$, all large $`n`$ and all $`x\ge1`$,

```math
 q(xB(n))\le\exp(-c_0 x^\alpha\log n).
```

Consequently $`\Pr(M_{n^4}>xB(n))\le(n^4+1)n^{-c_0 x^\alpha}`$. For $`c_0 x^\alpha\ge10`$ this is bounded by $`2\exp(-c_0 x^\alpha\log(2)/2)`$. Integration against $`p x^{p-1}`$, bounding the probability by one on the remaining finite interval, gives uniformly bounded moments of every order $`p>0`$ for $`M_{n^4}/B(n)`$.

The first exit time from $`[-n,n]^d`$ dominates $`D_n`$ because reaching a coordinate of absolute value $`n+1`$ forces at least $`n+2`$ distinct sites. From any point inside, the probability of staying for $`\lceil C n^2\rceil`$ steps is at most the probability of ending inside, at most $`C'(2n+1)^d(Cn^2)^{-d/2}\le1/2`$ for large fixed $`C`$. Iteration gives $`\Pr(D_n>v)\le2e^{-c'v/n^2}`$. Hence $`\mathbb E[D_n^p1_{\{D_n>n^4\}}]=o(1)`$ by integrating the tail above $`n^4`$ and adding the boundary term. On $`D_n\le n^4`$ we have $`A_n\le M_{n^4}`$, and always $`A_n\le D_n`$. The normalized maxima thus have bounded moments also at orders higher than $`p`$. Uniform integrability and (1) give both moment conclusions.

### Inverting the maximum

With food at every newly visited site, the first run of $`s`$ revisits starts just after a discovery. Thus $`L_s=s+\min\{j:W_j>s\}`$. For fixed $`0<\varepsilon<1`$ set $`n_\pm=\lfloor\exp((1\pm\varepsilon)Ih(s))\rfloor`$. Direct substitution gives $`B(n_\pm)/s\to(1\pm\varepsilon)^{1/\alpha}`$. Almost surely $`M_{n_-}\le s<M_{n_+}`$ eventually. Since $`\log s=o(h(s))`$, letting $`\varepsilon\downarrow0`$ proves the first part of (3).

Also $`\mathbb E L_s\ge n_-\Pr(L_s\ge n_-)`$ and this probability tends to one. For the upper bound use the blocks of (19) with $`T_R=s`$. Each block has length $`k_R+s`$ polynomially bounded in $`s`$ and succeeds with probability $`q_{k_R}(s)=\exp(-(I+o(1))h(s))`$. A successful block forces starvation by its end. The number of blocks up to and including the first success is geometric with expectation $`1/q_{k_R}(s)`$. Thus $`\mathbb E L_s\le(k_R+s)/q_{k_R}(s)`$. Taking logarithms proves (3).

For the comparison with previous work and the scope of the mathematical checks, see <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-revesz-waiting-times/REVIEW.md>.
