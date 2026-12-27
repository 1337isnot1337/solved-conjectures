# Visit profiles of a transient walk and the largest partially covered cube

OpenAI Codex and Cinna Davis · 26 December 2026

A walk that visits half the sites of a large cube can leave quite different numbers of visits in different parts of it. Which spatial distributions of visits can we see if we search the walk up to time $`n`$? How much freedom remains if the cube is nearly as large as possible?

Theorem 1 gives the set of joint profiles of occupation and local visit counts. A bound on the length of the observed time interval becomes a bound on the total mass of the limiting occupation measure. Theorem 2 shows that every nearly largest qualifying cube has the same profile, including outside the cube. Section 8 counts distinct centres below the largest scale.

## 1. A limit set for the visit counts

Let $`S_0=0`$ and let the increments of $`S`$ be independent and uniform on the $`2d`$ signed coordinate vectors of $`\mathbb Z^d`$, with $`d\ge3`$. Use $`P_y,E_y`$ for the law and expectation starting at $`y`$. Norms of points are Euclidean. Put

```math
 Q=[-1,1]^d,\quad v=2^d,\quad g=\sum_{i\ge0}P_0(S_i=0),\quad
 R_n=(\log n)^{1/(d-2)}\qquad(n\ge2).
```

All logarithms are natural. Let $`D^{1,2}`$ be the completion of $`C_c^\infty(\mathbb R^d)`$ in gradient norm, realised in $`L^{2d/(d-2)}`$ by Sobolev's inequality. For nonnegative $`h\in D^{1,2}`$ define

```math
 E(h)=\frac{1}{2d}\int_{\mathbb R^d}|\nabla h|^2,\qquad
 M(h)=\int_{\mathbb R^d} h^2\in[0,\infty].
```

Take all nonempty finite $`K\subset\mathbb Z^d`$ and all $`V`$ on $`K`$ with values in $`\mathbb Q_{\ge0}\cup\{\infty\}`$, extended by zero. With $`e^{-\infty}=0`$ put

```math
 c(V)=\sum_{u\in K}(1-e^{-V(u)})\, E_u\exp\left(-\sum_{j\ge1} V(S_j)\right).
```

Transience makes the number of visits to $`K`$ finite almost surely. If $`V`$ is infinite throughout $`K`$, then $`c(V)`$ is the walk capacity of $`K`$. For the singleton $`\{0\}`$ it is the probability of no return, $`1/g`$, by renewal.

For $`r>0`$, a lattice centre $`z`$ and an interval $`I`$ of integer times define

```math
 \mu=r^{-d}\sum_{i\in I}\delta_{(S_i-z)/r},\qquad
 \nu_V=r^{-d}\sum_{x\in\mathbb Z^d}
 \left(1-\exp\left(-\sum_{i\in I}V(S_i-z-x)\right)\right)\delta_{x/r}.
```

Write $`\nu_*`$ for the infinite singleton test at zero. It puts mass $`r^{-d}`$ at each distinct site visited, in the displayed coordinates. Set

```math
 \Gamma_r(z,I)=(\mu,(\nu_V)_V),\qquad
 \mathcal P(h)=\left(h^2\,dx,\ \big((1-e^{-c(V)h^2})\,dx\big)_V\right).
```

Use product vague convergence of positive Radon measures, testing each coordinate against continuous functions of compact support. This space is metrizable and second countable. For instance take a countable uniformly dense family on each of an exhaustion of compact supports, including cutoffs equal to one on successive balls.

**Theorem 1.** Almost surely, simultaneously for $`0<b\le\infty`$,

```math
 \left\{\Gamma_{R_n}(z,I):z\in\mathbb Z^d,\ I\subseteq\{1,\ldots,n\}
 \text{ an interval},\ |I|\le bR_n^d\right\}
 \ \longrightarrow\quad
 \left\{\mathcal P(h):E(h)\le1,\ M(h)\le b\right\}.             \tag{1}
```

At $`b=\infty`$ allow infinite mass. Every sequence of choices as $`n\to\infty`$ has a convergent subsequence, and all limits lie in the set on the right. Every neighbourhood of each point on the right is met for every sufficiently large $`n`$. Equivalently the closures converge in Hausdorff distance in any compatible metric on the common compact closure. The same limit holds using **only** intervals of length $`\lfloor bR_n^d\rfloor`$ for finite $`b`$, or **only** the whole interval $`\{1,\ldots,n\}`$ for $`b=\infty`$.

Here is the local law encoded by (1). For a finite set $`K`$, start walks from $`u\in K`$ with weights $`e_K(u)=P_u(S_j\notin K\text{ for all }j\ge1)`$. The resulting finite measure on paths integrates $`1-\exp(-\sum_{j\ge0}V(S_j))`$ to $`c(V)`$. Indeed, expand by the last effective mark as in §3. The weight for visiting $`u`$ at the marked time, summed over times, is $`\sum_x e_K(x)G(x,u)=1`$ for $`u\in K`$, by symmetry of the Green function $`G(x,u)=\sum_{j\ge0}P_x(S_j=u)`$ and the last exit from $`K`$ of a walk started at $`u`$. A Poisson process of these walks with the measure multiplied by $`w`$ therefore gives the count vector on $`K`$ with Laplace transform $`e^{-w c(V)}`$. This is the discrete visit law of random interlacements at level $`w`$.

In particular (1) determines the spatial average of **every** finite pattern of counts. Weight the grid anchors $`x/r`$ by $`r^{-d}\phi(x/r)`$ for $`\phi\ge0`$ continuous with compact support. The mass of this grid tends to $`\int\phi`$. Subtracting $`\nu_V(\phi)`$ gives the generating function of the weighted count vectors at arguments $`e^{-V(u)}`$. Each first moment is bounded by the occupation integral of a constant times a cutoff on a slightly larger compact, by shifting the corresponding offset. Thus the finite measures on count vectors are tight. The transforms on a dense set identify every subsequential law, which is the mixture just described with $`w=h^2(x)`$ and weight $`\phi(x)\,dx`$. No independence of neighbouring counts is assumed.

### Relation to earlier results

The unrestricted cost of one coverage threshold is due to A.-S. Sznitman, Corollary 5.11 and Remark 5.12, <https://arxiv.org/pdf/1906.05809#page=50> and <https://arxiv.org/pdf/1906.05809#page=51>, and A. Chiarini and M. Nitzschner, (6.25), <https://arxiv.org/pdf/2312.17074v2#page=41>. The latter authors describe the expected spatially varying interlacement level, even outside the domain. Their tilt also gives a finite duration for approximating the unrestricted scalar cost. Our argument treats the joint spatial law, arbitrary prefixes and a prescribed duration. Section 6 returns to the scalar problem. The connections, including the reduction of individual transform tails to earlier bulk estimates, are detailed in <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-revesz-partial-cube-profiles/REVIEW.md>.

## 2. The occupation upper bound for all prefixes

For §§2–4 use $`z=0`$, $`I=[0,N)`$ on the integers, with $`0\le N\le\infty`$ and arbitrary starting site unless specified. Write $`s=r^{d-2}`$. Constants may depend on $`d`$.

We use the standard periodic local central limit theorem. Write $`p_j(x,y)=P_x(S_j=y)`$. Then $`\sup_{x,y}p_j(x,y)\le C(1+j)^{-d/2}`$. For displacement $`O(\sqrt j)`$ of the permitted parity, the kernel is twice the Gaussian density with covariance $`j\,\mathrm{Id}/d`$ at that displacement, up to $`o(j^{-d/2})`$ uniformly. See G. Lawler and V. Limic, Theorem 2.1.3, (2.8), <https://www.math.uchicago.edu/~lawler/srwbook.pdf#page=27>. Exactly one of two consecutive times has the required parity.

For $`L\ge1`$ the expected total visits $`T`$ to any translate of $`LQ`$ are at most $`CL^2`$, uniformly in the start. Sum $`\min(1,CL^d(i+1)^{-d/2})`$ over times $`i`$, splitting at $`L^2`$. Ordering the indices in each moment, allowing ties, and iterating the Markov property gives $`E_y T^k\le k!(CL^2)^k`$. The exponential series yields $`P_y(T\ge uL^2)\le2e^{-cu}`$. Apply this at $`L=r2^j`$ and sum in $`j`$. Except on an event of probability at most $`Ce^{-cAs}`$, $`A\ge1`$, all prefixes satisfy

```math
 \mu(2^j Q)\le A(1+j)2^{2j}\qquad(j\ge0).                    \tag{2}
```

This gives vague precompactness. The same estimates with a larger constant hold in the limit by testing inside the next cube. Each $`\nu_V`$ is dominated by the rescaled grid.

Let $`P`$ be the transition operator. For smooth $`u>0`$ equal to one off a compact set, write $`u_r(x)=u(x/r)`$. Multiplication of one-step factors $`u_r(S_{i+1})/Pu_r(S_i)`$ gives the positive mean-one martingale

```math
 \frac{u_r(S_N)}{u_r(S_0)}\prod_{i=0}^{N-1}\frac{u_r(S_i)}{Pu_r(S_i)}.
```

On (2), its logarithm divided by $`s`$ is

```math
 \mu\left(-\frac{\Delta u}{2du}\right)+o(1),                  \tag{3}
```

uniformly in $`N`$. Taylor expansion gives error $`O_u(r^{-4})`$ per contributing step before division by $`s`$, and (2) bounds their number by $`O_{u,A}(r^d)`$. The endpoint logarithm is bounded. For $`N=\infty`$ use transience and the pathwise limit. The martingale maximal inequality bounds the probability of any prefix satisfying (2) and exceeding $`a`$ in the integral in (3) by $`\exp[-s(a-o(1))]`$.

### The dual bound when total mass can be infinite

Suppose a positive Radon measure $`m`$ satisfies (2) up to a constant and all the integrals in (3) with $`\mu=m`$ are at most $`a\ge0`$. We show that $`m=h^2\,dx`$ with $`E(h)\le a`$. The growth assumption matters. Lebesgue measure alone would pass the integral tests at $`a=0`$, since $`\int -\Delta u/u=-\int|\nabla\log u|^2`$.

The set of these squared densities with $`E(h)\le a`$ is vaguely compact by Sobolev, weak compactness in $`D^{1,2}`$ and local Rellich compactness in $`L^2`$. It is convex. The gradient of $`(\theta h_1^2+(1-\theta)h_2^2)^{1/2}`$ satisfies the norm inequality for the vector $`(\sqrt\theta h_1,\sqrt{1-\theta}h_2)`$, so its energy is at most the corresponding average. If $`m`$ is outside the set, strict separation gives a real compactly supported continuous test and then, by uniform approximation on a common compact set, a smooth test $`W`$ with

```math
 \int W\,dm>a,\qquad
 \int W f^2\le(1-\kappa)E(f)\quad(f\in D^{1,2})               \tag{4}
```

for some $`0<\kappa<1`$. Indeed before rescaling, $`B=\sup_{E(f)\le1}\int W f^2`$ is finite and nonnegative, and separation gives $`\int W\,dm>aB`$. Multiply by a factor just below $`1/B`$ if $`B>0`$, or sufficiently large if $`B=0`$. This includes $`a=0`$.

Solve $`-\Delta u/(2d)=Wu`$ with $`u=1+w`$, $`w\in D^{1,2}`$. For $`w`$ the right side of the weak equation after moving $`Ww`$ to the left is $`W`$. Sobolev and compact support give boundedness, and (4) gives coercivity, so Lax–Milgram applies. Elliptic regularity gives smoothness. Testing with the negative part of $`u`$, which belongs to $`D^{1,2}`$ by truncation, and using (4) shows $`u\ge0`$. It cannot vanish identically since $`w`$ belongs to the critical Lebesgue space. The local Harnack inequality gives $`u>0`$.

The Newton potential of the smooth compactly supported source $`2dWu`$ lies in $`D^{1,2}`$, hence equals $`w`$ by uniqueness. In particular $`w=O(|x|^{2-d})`$ and $`\nabla w=O(|x|^{1-d})`$ at infinity. Multiply $`w`$ by a smooth cutoff in $`[0,1]`$ equal to one up to radius $`L`$ and zero beyond $`2L`$, with derivatives of orders one and two bounded by $`C/L`$ and $`C/L^2`$. Adding one again gives an admissible positive test. Its potential in (3) equals $`W`$ inside the ball and is $`O(L^{-d})`$ on the annulus. The annular integral is $`O(L^{2-d}\log L)=o(1)`$ by (2). This contradicts (4).

Conversely integration by parts gives $`\int(-\Delta u/u)h^2=\int|\nabla h|^2-\int|\nabla h-h\nabla\log u|^2`$, first for smooth compactly supported $`h`$, then by approximation. A countable family of tests suffices by $`C^2`$ approximation on successive compact supports of $`u-1`$, preserving positivity.

## 3. From occupation to local patterns

Fix $`V`$, a real $`\phi\in C_c(\mathbb R^d)`$ and smooth nonnegative kernels $`k_\delta`$ of integral one supported in the ball of radius $`\delta`$. For every $`\lambda>0`$,

```math
 \lim_{\delta\downarrow0}\limsup_{r\to\infty}s^{-1}\log\sup_y P_y\left\{\exists N\le\infty:
 \left|\nu_V(\phi)-\int\phi(x)\big(1-e^{-c(V)(k_\delta*\mu)(x)}\big)dx\right|>\lambda\right\}=-\infty .
 \tag{5}
```

The union is over all finite prefixes and the entire walk. Both measures in the comparison use the chosen prefix.

We use the method of conditioning on a skeleton of positions at diffusive time intervals. For its development in the Wiener sausage and range problems see the work of M. van den Berg, E. Bolthausen and F. den Hollander, P. Phetpradap's thesis <https://researchportal.bath.ac.uk/files/187959919/UnivBath_PhD_2011_P.Phetpradap.pdf#page=1>, and D. Erhard and J. Poisat, Proposition 4.1 and §4.1, <https://arxiv.org/pdf/2309.02822#page=16> and <https://arxiv.org/pdf/2309.02822#page=17>. To handle arbitrarily late returns we start a fresh piece each time the walk returns to the test region after the preceding piece. The number of pieces controls the concentration estimate.

### 3.1. One bridge

Under $`P_{a,b}`$, condition a walk from $`a`$ to end at $`b`$ after $`\ell`$ steps. Count times $`0,\ldots,\ell-1`$. Put

```math
 L(z)=\sum_{i\lt\ell}P_{a,b}(S_i=z),\qquad
 q(z)=E_{a,b}[1-\exp\{-\textstyle\sum_{i\lt\ell} V(S_i-z)\}].
```

For any fixed $`H`$, uniformly over possible endpoints with $`|b-a|\le H\sqrt\ell`$,

```math
 \sum_z |q(z)-c(V)L(z)|+\sum_z q(z)^2=o_H(\ell),\qquad
 \lim_{\tau\downarrow0}\limsup_{\ell\to\infty}\ \sup_{|w|\le\tau\sqrt\ell}
 \frac{\|L(\cdot+w)-L\|_1}{\ell}=0.                 \tag{6}
```

Here shifts are integral. The periodic local limit estimate of §2 gives $`p_\ell(a,b)\ge c_H\ell^{-d/2}`$ at large $`\ell`$ for these endpoints. On bulk indices $`\gamma\ell\le i\le(1-\gamma)\ell`$ with fixed $`0<\gamma<1/2`$, each bridge marginal $`p_i(a,z)p_{\ell-i}(z,b)/p_\ell(a,b)`$ is bounded by $`C_{\gamma,H}\ell^{-d/2}`$. Its mass outside $`|z-a|\le D\sqrt\ell`$ goes to zero uniformly as $`D`$ grows, by comparison to the unconditioned marginal. On this compact scaled region, compare the mass at $`z+w`$ at time $`i`$ to that at $`z`$ at time $`i+e`$, where $`e=0`$ for even coordinate sum of $`w`$ and 1 otherwise. The two parity supports agree. For $`|w|=o(\sqrt\ell)`$ the difference is $`o_{\gamma,H,D}(\ell^{-d/2})`$ uniformly by the local central limit theorem and continuity of the scaled Gaussian factors. Summing and shifting the time index costs at most two extra marginal masses. The endpoints discarded have total mass $`O(\gamma\ell+1)`$. First sending $`D`$ to infinity and then $`\gamma`$ to zero proves the translation assertion by the sequential criterion.

We have $`0\le q\le1`$ and $`q(z)\le\sum_{u\in K}L(z+u)`$. The bulk part of this bound is uniformly $`O_{\gamma,H,K}(\ell^{1-d/2})=o(1)`$. The remainder has sum $`O_K(\gamma\ell+1)`$. Multiplying by $`q`$ and using $`\sum q\le |K|\ell`$ gives the square bound.

For the first assertion use the identity

```math
 1-e^{-\sum_i v_i}=\sum_i(1-e^{-v_i})\exp\{-\sum_{j>i}v_j\},\qquad v_i=V(S_i-z).
```

Discard endpoint indices $`i`$ at summed cost $`O_K(\gamma\ell+1)`$. In the future factor first retain only the next $`m`$ steps. The sum over $`z`$ of the expected error for a bulk $`i`$ is bounded by

```math
 C_{K,\gamma,H}\sum_{j>m}j^{-d/2}.
```

Indeed an error requires $`S_{i+j}-S_i\in K-K`$, and a specified displacement $`y`$ in $`j`$ steps has bridge probability $`p_j(0,y)p_{\ell-j}(0,b-a-y)/p_\ell(a,b)`$ with $`\ell-j\ge\gamma\ell`$. For fixed $`m`$, given $`S_i=x`$, on the compact scaled region the next $`m`$ steps have density relative to the unconditioned walk

```math
 p_{\ell-i-m}(S_{i+m},b)/p_{\ell-i}(x,b)=1+o(1)
```

uniformly on admissible paths by the same periodic local limit theorem. The integrated error outside that region is arbitrarily small by the bulk tail bound. For the unconditioned future, the error from extending the first $`m`$ steps to infinity is bounded by $`C_K\sum_{j>m} j^{-d/2}`$ by the same return estimate. Consequently in summed absolute error $`o(\ell)`$, taking $`\ell\to\infty`$, then $`D`$ and $`m`$ large and $`\gamma`$ small, we can replace $`q`$ by

```math
 \sum_{u\in K} L(z+u)(1-e^{-V(u)})E_u\exp\{-\textstyle\sum_{j\ge1}V(S_j)\}.
```

The translation assertion finishes (6). For arbitrary endpoints the first sum and the square sum in (6) are bounded by $`C_K\ell`$, and the translation error by $`2\ell`$.

### 3.2. Pieces selected at returns

Choose $`L_0`$ large enough that $`\mathrm{supp}\phi`$ and its 2-neighbourhood lie inside $`L_0 Q`$. For small fixed $`\varepsilon>0`$ put $`\ell=\lfloor\varepsilon r^2\rfloor`$. Take a piece of $`\ell`$ steps starting at the first visit to $`r L_0 Q`$, then at the first visit at or after the previous endpoint, and repeat until there is no next visit. Count each piece's start but exclude its endpoint. Omitted gaps give no contributions to either term in (5) for $`\delta\le1`$ and $`r`$ large. One incomplete piece can be discarded at error $`\le C_{\phi,K}\ell/r^d=o(1)`$ by summing over all translated patterns affected, and by the Lipschitz bound $`c(V)`$ for the exponential transform. This also covers a prefix ending in a gap.

Condition on the total number of pieces, their start and end times and sites, and the initial path and gaps outside their interiors. Transience makes the list finite almost surely. The interiors are independent bridges. Indeed the search for a new start begins at the preceding endpoint, imposing no constraint on the preceding interior. Multiplication of step probabilities gives a product of bridge weights, with the probability of no further return depending only on the last endpoint. We integrate out this final tail. In particular, we never condition the bridges on staying inside an enlarged cube.

We bound the probability of an atypical list under the original walk law, before conditioning. Let $`J=\lceil As/\varepsilon\rceil`$, $`A\ge1`$. The probability that $`J`$ pieces exist is at most

```math
 2e^{-c_{L_0}As}+e^{-cJ}.
```

Indeed with conditional probability at least $`3/4`$ at each start, the entire piece stays in $`r(L_0+1)Q`$, by the maximal inequality for the coordinates for sufficiently small $`\varepsilon`$. The probability of $`J`$ starts with fewer than half the pieces staying is at most $`e^{-cJ}`$ by conditional Bernoulli domination. Unavailable trials can be declared successes, or the bound obtained by successive conditional exponential moments. Otherwise use the occupation bound of §2 on at least $`J\ell/2`$ visits. Also at each start, the chance of displacement $`>H\sqrt\ell`$ is at most $`C e^{-cH^2}`$ by bounded increments. For fixed $`0<\eta<1`$, the probability of at least $`\eta J`$ such pieces among the first $`J`$ positions of the list is at most $`2^J(Ce^{-cH^2})^{\eta J}`$ for $`H`$ large, by iterating at the selected starts (missing trials count as good displacements).

### 3.3. Conditional concentration

Take a list of fewer than $`J`$ pieces with fewer than $`\eta J`$ large displacements. For each initial segment of $`m`$ pieces the conditional mean of $`\nu_V(\phi)`$ on their union is

```math
 r^{-d}\sum_z \phi(z/r)\left(1-\prod_{i\le m}(1-q_i(z))\right).
```

Here $`q_i,L_i`$ denote the bridge quantities for piece $`i`$. Changing one bridge changes the statistic by at most $`2\|\phi\|_\infty |K|\ell/r^d`$. Since $`J(\ell/r^d)^2=O(A\varepsilon/s)`$, for any fixed positive tolerance the probability of exceeding that tolerance about the mean is at most $`2\exp(-c_{\lambda,\phi,K}s/(A\varepsilon))`$ by bounded differences. For the good displacements use (6), and for the others its crude bound. Together with the telescoping product bound $`0\le\prod e^{-q_i}-\prod(1-q_i)\le\sum q_i^2/2`$ and the Lipschitz property of $`1-e^{-t}`$ on $`[0,\infty)`$, these estimates place the displayed mean within $`o(1)+C_{\phi,K} A\eta`$ of

```math
 r^{-d}\sum_z\phi(z/r)\big(1-e^{-c(V)U(z)}\big),\qquad U(z)=\sum_{i\le m} L_i(z).
```

The $`o(1)`$ here is at fixed $`H`$, $`A`$ and $`\varepsilon`$. Put $`U_r(x)=U(\lfloor rx\rfloor)`$, with coordinatewise floor. The last display differs by $`o(1)`$ from the integral with $`U_r`$, by uniform continuity of $`\phi`$. The translation estimate in (6) gives

```math
 \limsup_{\delta\downarrow0}\limsup_{r\to\infty}
 \|k_\delta*U_r-U_r\|_1\le C A\eta .
```

Indeed a continuous shift of magnitude at most $`\delta`$ on the step functions is bounded in integrated absolute error by the largest discrete shift error for $`|w|\le \delta r+\sqrt d`$, by splitting into fractional cells, with the normalization $`r^{-d}`$. For fixed $`\delta`$ the conditional mean of $`k_\delta*\mu`$ for these pieces differs from $`k_\delta*U_r`$ in $`L^1`$ by $`o(1)`$, by translation continuity of the kernel within a grid cell and bounded total mass $`J\ell/r^d`$.

Finally $`\|k_\delta*(\mu-E[\mu\mid\text{exterior}])\|_{L^1(\mathrm{supp}\phi)}`$, here using only the $`m`$ pieces, has conditional mean at most

```math
 |\mathrm{supp}\phi|\,\|k_\delta\|_\infty \sqrt m\,\ell/r^d=o(1)
```

at fixed $`\delta`$, by pointwise variance. Its bounded differences are at most $`2\ell/r^d`$ in each piece, independently of $`\delta`$. This gives the same exponential concentration bound. Multiplying this norm by $`c(V)\|\phi\|_\infty`$ bounds the error in the smoothed functional. Taking the union over at most $`J`$ possible prefixes costs $`\log(J+1)=o(s)`$. To get any specified exponential rate in (5), first take $`A`$ large, then $`\eta`$ small enough for the prescribed error, $`H`$ large enough for the bad-displacement bound, and $`\varepsilon`$ sufficiently small for both concentration and list bounds. Then every sufficiently small fixed $`\delta`$ works as $`r\to\infty`$. This proves (5).

## 4. The rate at a fixed centre

For $`a\ge0`$ and $`0<b\le\infty`$ write

```math
 \mathcal K(a,b)=\{\mathcal P(h):E(h)\le a,\ M(h)\le b\}.
```

The rate $`J_b`$ is $`E(h)`$ at $`\mathcal P(h)`$ with $`M(h)\le b`$, and $`+\infty`$ everywhere else. In particular **a profile with $`M(h)>b`$ costs infinity**, even if its energy is small. There is no mass restriction for $`b=\infty`$. These sublevels are compact by §2, local $`L^2`$ convergence and lower semicontinuity of total mass. The map from $`h^2`$ to each pattern density is Lipschitz on $`[0,\infty)`$.

### 4.1. Upper bound

For every open neighbourhood $`O`$ of $`\mathcal K(a,b)`$,

```math
 \limsup_{r\to\infty}s^{-1}\log\sup_y P_y\{\Gamma_r(0,[0,N))\notin O
                   \text{ for some }N\le b r^d\}\lt -a.       \tag{7}
```

This includes $`N=\infty`$ when $`b=\infty`$. Increase $`a`$ slightly to $`a'>a`$ with $`\mathcal K(a',b)\subset O`$, possible by nested compactness. Choose $`A`$ in (2) so that the exceptional probability has rate greater than $`a'`$. Impose the countable occupation inequalities of (3) with bound $`a'`$. For each $`V`$ and each of a countable determining set of tests $`\phi`$, impose the approximations of (5) at errors tending to zero, with corresponding fixed widths tending to zero and exceptional rates greater than $`a'`$.

Together with (2), finitely many of these conditions force membership in $`O`$ for all large $`r`$. Otherwise choose violating prefixes along $`r\to\infty`$ satisfying successively longer initial lists. Pass to a vaguely convergent subsequence using (2) and grid domination. By §2 its limiting occupation is $`h^2\,dx`$ with $`E(h)\le a'`$ and $`M(h)\le b`$. For fixed widths, convolution converges uniformly on compact sets by equicontinuity and (2). Sending the widths to zero now identifies every pattern integral by local $`L^1`$ convergence to $`h^2`$ of the smoothed densities. The limit lies in $`\mathcal K(a',b)\subset O`$, a contradiction. The finite union bound gives (7), since the martingale tests have upper logarithmic rate at most $`-a'`$. Applying (7) to the complement of a closed set at every $`a`$ below its infimum cost gives the closed-set upper bound, with the trivial bound at cost zero.

### 4.2. Lower bound and a deterministic length

For any open neighbourhood $`U`$ of $`\mathcal P(h)`$ with $`M(h)\le b`$, put $`N=\lfloor b r^d\rfloor`$ if $`b`$ is finite and $`N=\infty`$ otherwise. Then

```math
 \liminf_{r\to\infty}s^{-1}\log P_0\{\Gamma_r(0,[0,N))\in U\}\ \ge -E(h).       \tag{8}
```

For every fixed $`U`$ and error $`\zeta>0`$, the construction also gives a deterministic length $`l=O(r^d)`$ at which the probability is at least $`\exp(-(E(h)+\zeta)s)`$ for all large $`r`$. We can take $`l\le b'r^d`$ with some finite $`b'<b`$.

It suffices to approximate finitely many tests. Approximate $`h`$ in energy and locally in $`L^2`$ by nonnegative smooth functions of compact support. Indeed the gradient error from differentiating a cutoff at distance $`L`$ is bounded in $`L^2`$ by a constant times the critical Lebesgue norm of $`h`$ on the receding annulus, by Hölder. Then mollify. For finite $`b`$ use global $`H^1`$ approximation and decrease the amplitude slightly for strict mass slack. In a cube $`D=(-L,L)^d`$ containing the support in its interior, add a small positive multiple of the Dirichlet ground state

```math
 \psi(x)=\prod_{j=1}^d\cos\big(\pi x_j/(2L)\big),
```

extended by zero. This also approximates the zero profile. It now suffices to realise $`f>0`$ in $`D`$, equal to a positive multiple of $`\psi`$ in a boundary collar, with $`0<m=\int f^2<b`$ and energy arbitrarily close to $`E(h)`$.

Set $`r'=\lfloor Lr\rfloor/L`$, $`B=r'D\cap\mathbb Z^d`$ and $`F(x)=f(x/r')`$, zero off $`B`$. Use the tilted transition matrix and initial law

```math
 \widetilde P(x,y)=P(x,y)F(y)/PF(x),\qquad
 \pi(x)=F(x)PF(x)/\sum_z F(z)PF(z).
```

The edge weights $`\pi(x)\widetilde P(x,y)`$ are proportional to $`F(x)P(x,y)F(y)`$, so the chain is reversible. Its ordinary spectral gap, one minus the second largest eigenvalue, is at least $`c_f r^{-2}`$. In fact $`f/\psi`$ is bounded above and below by positive constants on $`D`$. This compares both the stationary laws and the edge weights with those for the pure ground state, hence the variances by minimisation over constants and the Dirichlet forms by their edge sums. The killed walk on $`B`$ has the product sine basis with eigenvalues

```math
 d^{-1}\sum_{j=1}^d\cos(k_j\pi/(2Lr')),\qquad 1\le k_j\lt 2Lr',
```

by the one-dimensional sine addition formula. The pure transform divides these by the top eigenvalue. Changing one index from one to two gives the second largest, proving the asserted order of the gap.

Take $`m_r=\lfloor mr^d\rfloor`$ steps in stationarity. For uniformly bounded observables the variance of the time average is $`O_f(r^2/m_r)=o(1)`$. Indeed on a nonconstant normalised eigenfunction of eigenvalue $`\lambda`$ the numerator of the variance before division by $`m_r^2`$ is

```math
 m_r+2\sum_{j=1}^{m_r-1}(m_r-j)\lambda^j .
```

For $`\lambda\ge0`$ use the geometric sum and the gap. For $`\lambda<0`$ the off-diagonal sum is nonpositive by pairing consecutive terms. This includes $`-1`$, so period two causes no loss.

Uniformly on $`B`$,

```math
 r^2\log(PF/F)(x)=\frac{\Delta f}{2df}(x/r')+o(1).
```

The right side is bounded. On compact subsets of $`D`$ use Taylor expansion and $`r'/r\to1`$. In a smaller boundary collar the ratio equals the exact ground-state eigenvalue $`\cos(\pi/(2Lr'))`$, including sites adjacent to the boundary. By Riemann summation $`\sum FPF\sim mr^d`$, and $`\pi`$ at scale $`r`$ converges to $`f^2\,dx/m`$. Hence the occupation measure of the first $`m_r`$ positions converges in tilted probability to $`f^2\,dx`$.

**The likelihood is for the restriction of the original law.** Put $`H=\{S_0,\ldots,S_{m_r}\in B\}`$, meaning that every position through step $`m_r`$ lies in the open lattice cube. With common initial law $`\pi`$, multiplication along paths gives the following identity on the finite path $`\sigma`$-field $`\sigma(S_0,\ldots,S_{m_r})`$.

```math
 \frac{dP_\pi(\,\cdot\,\cap H)}{d\widetilde P_\pi}
 =L_{m_r}=\frac{F(S_0)}{F(S_{m_r})}
       \prod_{i=0}^{m_r-1}\frac{PF(S_i)}{F(S_i)} .
```

The tilted chain stays in $`B`$. The original law may exit, and dominates its displayed restriction. Ground-state comparison bounds the absolute endpoint logarithm by $`C_f+d\log r`$. Since $`m_r/(r^2s)\to m`$, the variance estimate and integration by parts with zero boundary values give, in tilted probability,

```math
 s^{-1}\log L_{m_r}\ \longrightarrow\quad
 \int_D \frac{f\,\Delta f}{2d}\,dx=-E(f).
```

On an event of tilted probability $`1-o(1)`$ the desired occupation tests hold and $`L_{m_r}\ge e^{-(E(f)+\xi)s}`$ for any fixed $`\xi>0`$. Integration proves the lower bound for this mixture of starting sites.

Choose a starting site $`y\in B`$ with original success probability at least the mixture value. Reach $`y`$ from zero in $`k=\lceil r^2\rceil`$ or $`k+1`$ steps, choosing the permitted parity. The periodic local limit theorem gives probability at least $`c_Lr^{-d}`$, with logarithmic cost $`o(s)`$ even for $`d=3`$. The approach adds $`O(r^{2-d})`$ to bounded tests. Pad by one step if necessary to obtain the deterministic length $`l=k+1+m_r`$. Since $`m<b`$, this leaves the stated slack.

For any longer prescribed horizon, including infinity, continue with an ordinary walk. Conditional on the path up to the end of the core, §2 bounds the expected extra visits on each fixed scaled compact by $`O(r^2)`$, uniformly in the endpoint. The chance of staying within any fixed positive test tolerance is therefore $`1-o(1)`$ **conditional on success**, so the cost bound survives.

Finally choose sufficiently small fixed widths in (5) to approximate the required pattern tests at $`f^2`$ and make the exceptional rates exceed $`E(f)+1`$. The smoothed integrals are continuous in the occupation measure for fixed widths. Use the preceding lower bound on a sufficiently small occupation neighbourhood, then subtract the exceptional probabilities under the original law, taking $`0<\xi<1/2`$. Sending the energy and likelihood errors to zero proves (8) and the deterministic length assertion. Changing $`[0,N)`$ to $`[1,N]`$ changes each fixed test by $`O(r^{-d})`$, since each position affects at most $`|K|`$ anchors. For infinite time just delete time zero.

## 5. Scanning all translates and intervals

The entrance and independent block arguments here and in §§7–8 adapt those of OpenAI Codex and Cinna Davis for completely covered cubes, <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-revesz-covered-cube-centres/PROOF.md>. Their deadline argument and dimension split appear in <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-revesz-covered-cube-centres/DEADLINE.md>. For the present signed spatial tests we must also control visits made outside a successful block.

### 5.1. Upper inclusion in (1)

First take $`n=2^k`$ and $`r=R_n`$. For any open $`O`$ containing $`\mathcal K(1,\infty)`$, there is a finite list of tests and a positive tolerance such that matching some member of this compact set to within that tolerance on those tests implies membership in $`O`$. Indeed cover the compact set by finitely many basic neighbourhoods with doubled tolerances still inside $`O`$. Use their combined tests and the smallest tolerance. Denote the open set of such matches by $`O'`$.

Enclose all test supports in a fixed spatial cube with room for every offset divided by $`r`$. If an interval misses its translate at scale $`r`$, all tests match the zero profile. Otherwise discard the part before its first visit to the enlarged cube. None of the test values changes. Union over the deterministic index $`i\le n`$ of that visit and the $`O(r^d)`$ possible offsets $`z-S_i`$. At each pair condition on the walk through $`i`$. Subsequent increments are fresh and (7) applies to $`O'`$ for all possible remaining lengths at once. The total probability of any violation is bounded by

```math
 C n r^d e^{-(1+\xi)s}
```

for some $`\xi>0`$ and all large $`k`$. This is summable on dyadics since $`s=\log n`$.

Take a countable shrinking neighbourhood basis of the compact set and apply Borel–Cantelli. Any sequence of choices along dyadics then has a subsequence tending to a point of the set. For intermediate horizons use the next dyadic horizon. Replacing a scale $`r`$ by $`\lambda r`$ maps each coordinate $`\sigma`$ to the measure testing $`\phi`$ as $`\lambda^{-d}\sigma(\phi(\cdot/\lambda))`$. This map is jointly continuous along vaguely convergent sequences when $`\lambda\to1`$, by uniform convergence on a common compact support and local mass bounds. The relevant ratios tend to one uniformly. Each finite time restriction gives $`M(h)\le b`$ by lower semicontinuity. For bounded $`n`$ all choices also have precompact closure by the uniform bound on the number of visits. This gives the upper assertion and common compactness in (1).

### 5.2. Lower inclusion, even for the whole path

Fix a profile with $`E(h)<1`$ and, for finite $`b`$, $`M(h)<b`$. Take a basic neighbourhood, tighten its tolerances and add an occupation cutoff equal to one on an enlargement of all supports. By §4.2 at $`n=2^k,\ r=R_n`$, there is a deterministic length $`l=O(r^d)`$, with $`l\le b'r^d`$ for some $`b'<b`$, whose success probability $`p_r`$ on these tests is at least $`n^{-\theta}`$ for some $`\theta<1`$. Use consecutive disjoint blocks of $`l`$ increments through time $`n`$. Take the centre immediately before each block and count positions $`1,\ldots,l`$ relative to it. The successes are independent since each depends only on those increments. Their mean number $`m_k=\lfloor n/l\rfloor p_r`$ grows at least as a positive power of $`n`$. By the variance bound they number at least $`m_k/2`$ except on summably small events.

Condition on the increments of one block alone. Relative to its centre the reversed past has ordinary walk law from zero, by symmetry. The future is a fresh walk from the relative endpoint. By §2 the chance that visits outside the block to the translated enlarged test cube exceed $`\eta r^d`$, even using the entire future, is at most $`Ce^{-c_\eta s}`$. The expected number of successes spoiled this way is at most $`Cm_k e^{-c_\eta s}`$. Markov's inequality at $`m_k/2`$ and dyadic summability give an unspoiled success eventually.

Each extra visit changes the scaled tests by $`O(r^{-d})`$. Take $`\eta`$ sufficiently small. Any longer interval containing this block still works, including the entire path up to any horizon in $`[n,2n]`$, or an interval padded to the exact prescribed length inside that horizon. Such padding is possible eventually by the strict time slack and $`R_n^d=o(n)`$. The cutoff and grid bounds control the small change of scale uniformly as in §5.1.

Use all pairs of a basic open set from a countable basis and a positive rational mass allowance, together with infinite allowance. Whenever possible choose one profile in that set with strict energy and mass bounds, omitting the latter at infinity. At finite $`b`$ any strictly feasible profile admits a rational allowance below $`b`$ and above its mass. A block found with that allowance works under any larger budget by the same padding argument. Every boundary profile is approximated by reducing amplitude, including at $`b=\infty`$ when its mass can remain infinite. Thus the assertion holds simultaneously. Compactness of the target gives the Hausdorff formulation by finite covers. This proves Theorem 1.

## 6. The cost of covering a fraction of one cube

For $`0<p<1`$, $`0<t\le\infty`$ define

```math
 F(w)=1-e^{-w/g},\qquad
 I_p(t)=\inf\left\{ E(h): h\ge0,\ h\in D^{1,2},\quad
                 M(h)\le t,\quad v^{-1}\int_Q F(h^2)\ge p\right\}.
 \tag{9}
```

The infimum of the empty set is infinite. Write $`A(h)=v^{-1}\int_Q F(h^2)`$. The unrestricted problem and its Euler equation already occur in Chiarini and Nitzschner, Remarks 3.3–3.5 and Proposition 3.6, <https://arxiv.org/pdf/2312.17074v2#page=12> and <https://arxiv.org/pdf/2312.17074v2#page=13>. See also Sznitman's Remark 5.10, <https://arxiv.org/pdf/1906.05809#page=48>. We include the arguments to fix the function class and the role of the mass constraint.

### 6.1. Feasibility, uniqueness and continuity

Put $`t_0=-vg\log(1-p)`$. Jensen's inequality requires at least $`t_0`$ mass in $`Q`$. If $`t=t_0`$, equality forces $`h^2`$ to be a positive constant there and zero outside. This violates local $`H^1`$ by slicing across a face. Thus $`I_p(t)=\infty`$ for $`t\le t_0`$. For $`t>t_0`$ choose a slightly larger constant density on $`Q`$ and cut its square root off smoothly just outside. Both constraints have strict slack. The cost is finite and positive, the latter by Sobolev and $`F(w)\le w/g`$. Compactness from §2 gives a minimiser $`h_{p,t}`$, with $`A(h_{p,t})=p`$ by amplitude scaling.

For two minimisers, average their squared densities and take the square root. This preserves the mass bound and cannot increase energy by §2. If the densities differ on a set of positive measure in $`Q`$, strict concavity of $`F`$ gives coverage greater than $`p`$, allowing an energy decrease by scaling down. If they agree on $`Q`$, take the arithmetic mean of the two nonnegative functions. This preserves coverage, respects the mass bound and strictly lowers energy unless the functions coincide in $`D^{1,2}`$. This proves uniqueness in the nonnegative relaxed class, addressing the range functional of Remark 6.5, <https://arxiv.org/pdf/2312.17074v2#page=42>. In a signed class at least the two global signs are possible. A strict smooth approximation problem need not attain its infimum.

The cost is nonincreasing in $`t`$ and jointly continuous in $`p,t`$ on its finite domain, including $`t=\infty`$ with the extended topology. Lower semicontinuity follows by compactness, which also forces divergence on approach to the infeasible boundary $`t=t_0`$. For the upper bound mix the minimising density with a small proportion of a strictly feasible density. Energy increases by arbitrarily little by convexity, and coverage has strict slack by concavity. For finite $`t`$ this gives strict mass slack as well. At infinity cut off far away as in §4.2 for finite mass with arbitrarily small energy error. These competitors work throughout a neighbourhood of the parameters. Smooth approximation preserves the strict margins.

### 6.2. The probability and the conditional profile

For $`N=\lfloor tr^d\rfloor`$ with the convention $`N=\infty`$ at $`t=\infty`$,

```math
 \lim_{r\to\infty} r^{2-d}\log P_0\left\{
   \frac{|\{S_i:1\le i\le \lfloor tr^d\rfloor\}\cap rQ|}{|rQ\cap\mathbb Z^d|}\ge p\right\}
     = -I_p(t),                                              \tag{10}
```

Indeed the event requires singleton mass at least $`pv+o(1)`$ on $`Q`$. For the upper bound condition on $`S_1`$ and use the uniformity in the starting point in (7). Apply (7) to the complement of the closed condition $`\nu_*(Q)\ge pv-\epsilon`$, then let $`\epsilon\downarrow0`$ using compact sublevels. This also covers infinite cost. For the lower bound at finite cost use (8) with the strict competitors of §6.1 on the open interior of $`Q`$. Every finite-cost trace has density, so the boundary has zero mass. The same slack absorbs grid rounding and the initial-site convention.

When the cost is finite, conditional on the event in (10), $`\Gamma_r(0,[1,N])`$ tends in probability to $`\mathcal P(h_{p,t})`$. Missing any fixed neighbourhood has conditional probability at most $`e^{-c r^{d-2}}`$ for some $`c>0`$ and large $`r`$. Indeed adding the closed complement to the upper constraint leaves a positive cost gap even for sufficiently small $`\epsilon>0`$. Otherwise compactness would give another minimiser. Divide the upper estimate by (10). This reasoning uses the rate $`J_t`$, including the mass bound.

### 6.3. When the time constraint ceases to matter

Write $`h=h_{p,\infty}`$ and $`t_*=M(h)`$. The functional $`A`$ is differentiable on $`D^{1,2}`$, since the scalar map $`u\mapsto F(u^2)`$ has bounded second derivative and restriction to $`Q`$ is continuous into $`L^2`$. Its derivative along $`h`$ is strictly positive. Taking absolute values preserves coverage and energy, so signed variations are allowed for the equality constraint $`A=p`$. The Lagrange multiplier equation is

```math
 -\Delta h=C\,\mathbf 1_Q h e^{-h^2/g},\qquad C>0,
```

where the sign follows by testing against $`h`$. The source is bounded, compactly supported, nonnegative and nonzero. Its Newton potential is the unique $`D^{1,2}`$ solution. In particular $`h`$ is positive, harmonic off $`Q`$, and comparable to $`|x|^{2-d}`$ at infinity. Thus the tail integral of $`h^2`$ is comparable to $`\int_2^\infty u^{3-d}\,du`$, and $`t_*<\infty`$ exactly for $`d\ge5`$.

For $`t\ge t_*`$ we have the unrestricted cost. For $`t_0<t<t_*`$ the energy is strictly greater by uniqueness. Cutting off the unrestricted minimiser far away preserves coverage and gives a finite-mass competitor of lower energy than the current constrained minimiser. Mixing in a sufficiently small positive proportion of its density improves the energy under any increased allowance. If the present minimiser had unused mass, the same mixing would already improve it at $`t`$. Thus $`M(h_{p,t})=t`$ throughout this interval and the cost decreases strictly up to $`t_*`$.

## 7. The largest partially covered cubes

P. Erdős and P. Révész, *Problems and Results on Random Walks* (1987), §3.2, pp. 63–64, <https://users.renyi.hu/~p_erdos/1987-26.pdf#page=5> and <https://users.renyi.hu/~p_erdos/1987-26.pdf#page=6>, give a planar example of essential coverage at the origin. Question 18 transfers Questions 15–17 to essential coverage. We consider the volume question (16) and the speed of escape (17(b)) for $`d\ge3`$. We continue the coordinate-square convention to translated cubes. The paper gives no tie rule or time-window restriction.

Fix $`0<p<1`$ and $`0<b\le\infty`$. Take $`z\in\mathbb Z^d`$, $`l\in\mathbb Z_{\ge0}`$. The cube $`z+lQ`$ has geometric side $`2l`$, with $`2l+1`$ lattice points along each side. A witness consists of $`z,l`$ and an interval $`I`$ of consecutive indices in $`\{1,\ldots,n\}`$ satisfying

```math
 |I|\le bR_n^d,\qquad
 |\{S_i:i\in I\}\cap(z+lQ)|\ge p(2l+1)^d .
```

The inequality counts distinct sites. Exact equality could fail for every radius, even for $`p=1/2`$, since the denominator is odd. At $`b=\infty`$ one can always use the entire path from time 1 through $`n`$. For finite $`b`$ the maximum allowed length is $`\min(n,\lfloor bR_n^d\rfloor)`$. Let $`D_n(p,b)`$ be the largest qualifying $`l`$, set to zero if there is no witness. Every nonempty allowed interval gives a radius-zero witness, and the number of visits bounds the possible radii. Take all centres of witnesses at the maximum, with no requirement that a centre itself be visited.

Define

```math
 C_{p,b}(a)=a^{d-2} I_p(b/a^d),\quad a>0,\qquad
 C_{p,b}(\rho)=1 .                                        \tag{11}
```

For finite $`b`$ the cost is finite for $`0<a<(b/t_0)^{1/d}`$, and infinite beyond and at that endpoint. It increases continuously and strictly from zero to infinity on the finite part, by §6 and the factor $`a^{d-2}`$. For infinite $`b`$ it is $`a^{d-2}I_p(\infty)`$. Thus $`\rho=\rho(p,b)`$ is well defined and $`\rho_\infty=\rho(p,\infty)=I_p(\infty)^{-1/(d-2)}`$.

Equivalently, $`\rho`$ is the **largest** $`a>0`$ for which some nonnegative $`H\in D^{1,2}`$ satisfies

```math
 E(H)\le1,\qquad M(H)\le b,\qquad \int_{aQ} F(H^2)\,dx\ge p(2a)^d .
```

Indeed $`h(x)=H(ax)`$ has energy $`a^{2-d}E(H)`$, mass $`a^{-d}M(H)`$ and the same coverage fraction in $`Q`$. Scaling back a minimiser of (9) gives the converse. At $`a=\rho`$ the only such $`H`$ is $`H_{p,b}(x)=h_{p,b/\rho^d}(x/\rho)`$, and $`E(H_{p,b})=1`$. In particular $`\rho(p,b)\le\rho_\infty`$. For finite $`b`$, equality holds exactly when $`b\ge\rho_\infty^d t_*`$, possible precisely for $`d\ge5`$.

**Theorem 2.** Almost surely, simultaneously for $`0<p<1`$ and $`0<b\le\infty`$,

```math
 \frac{D_n(p,b)}{R_n}\longrightarrow\rho,\qquad
 \frac{(2D_n(p,b)+1)^d}{R_n^d}\longrightarrow v\rho^d,\qquad
 |z|=n^{1/2+o(1)}
 \tag{12}
```

where the last assertion holds uniformly over every tied maximising centre $`z`$. More generally, along **any** sequence of witnesses $`(z_n,l_n,I_n)`$ with $`l_n/R_n\to\rho`$, the same escape estimate holds and

```math
 \Gamma_{R_n}(z_n,I_n)\longrightarrow
     \mathcal P(H_{p,b}).                                    \tag{13}
```

This includes the full interval in the unrestricted question. For example, in any fixed positive-volume subbox of $`Q`$ at the cube's own scale, the occupied fraction tends to the average there of $`F(h_{p,b/\rho^d}^2)`$. In the unrestricted case the equation in §6 rules out a constant density throughout $`Q`$. Equation (13) also describes all finite count patterns in bounded regions outside the cube whose boundaries have Lebesgue measure zero. The parameters are fixed as $`n`$ varies.

### 7.1. Radius and profile

First bound *all* feasible radii by a constant depending on $`p`$ times $`R_n`$, even without a deadline. The qualifying fraction can decrease when a cube shrinks. For each integer $`l\ge1`$ union over a first visit to the cube and all $`(2l+1)^d`$ offsets at that visit. At least $`p(2l+1)^d`$ visits are necessary, whose probability starting at the entrance is at most $`2e^{-c p l^{d-2}}`$ by §2. Sum

```math
 2n\sum_{l\ge B R_n}(2l+1)^d e^{-c p l^{d-2}}
```

over dyadic $`n`$. This is finite for sufficiently large $`B`$, by absorbing the polynomial and the tail sum into half the exponent. Monotonicity of unrestricted coverage in the horizon and comparison with smaller rational fractions suffice for the simultaneous bound.

For any positive subsequential limit $`a`$ of feasible scaled radii, pass to a convergent profile by (1). Its singleton mass on $`aQ`$ is at least $`pva^d`$, by squeezing between fixed cubes of radii $`a\pm\epsilon`$ and using the null limiting boundary. Thus $`C_{p,b}(a)\le E(H)\le1`$, so $`a\le\rho`$. Conversely, for $`0<a<\rho`$ the strict competitors of §6 and scaling give energy below one, coverage strictly above $`p`$ on $`aQ`$ and strict mass slack if $`b`$ is finite. The lower inclusion in (1) and the same squeeze realise radius $`\lfloor aR_n\rfloor`$ eventually. This proves both size limits. At $`a=\rho`$ every limiting profile is the unique one identified above. Precompactness then proves (13) for every choice, also along subsequences.

### 7.2. Escape of every maximising centre

For $`0<\beta<1/2`$, restrict the scan in §5.1 to $`|z|\le n^\beta`$ and use the smaller sublevel $`\mathcal K(2\beta,\infty)`$. A relevant deterministic index $`i`$ must satisfy $`|S_i|\le n^\beta+O(R_n)`$, and

```math
 \sum_{i\le n}P_0\{|S_i|\le n^\beta+O(R_n)\}\le C n^{2\beta}
```

by §2. Condition at $`i`$ and sum over the $`O(R_n^d)`$ offsets. The dyadic bound is now $`C R_n^d n^{2\beta}e^{-(2\beta+\xi)s}`$, still summable. Interpolation as before shows that every such limit has energy at most $`2\beta`$. Rational $`\beta`$ suffice. The profile in (13) has energy one, excluding every smaller distance exponent eventually. For the other direction, the bounded-increment maximal inequality gives $`\max_{i\le n}|S_i|\le n^{1/2+\epsilon}`$ eventually for every $`\epsilon>0`$. Each witness has a visited point within $`\sqrt d\,l`$ of the centre. This proves the claimed speed uniformly, since any violating subsequence of witnesses would give the same contradiction.

For comparison, at the fixed transient origin the largest qualifying radius stays bounded almost surely by $`\sum_{l\ge1}2e^{-c p l^{d-2}}<\infty`$ and hence stabilises by monotonicity in $`n`$. An empty qualifying set is allowed. Time zero is excluded.

## 8. The number of distinct centres

For fixed $`a,\beta>0`$ and the same fixed $`p,b`$, count in $`Z_n`$ the **distinct** centres within $`|z|\le n^\beta`$ which qualify at exactly $`l=\lfloor aR_n\rfloor`$. Put $`\tau=\min(1,2\beta)`$. Almost surely

```math
 C_{p,b}(a)\lt\tau\quad\Longrightarrow\quad
 \frac{\log Z_n}{\log n}\to\tau-C_{p,b}(a),\qquad
 C_{p,b}(a)>\tau\quad\Longrightarrow\quad Z_n=0\ \text{eventually}. \tag{14}
```

We make no assertion about existence at equality.

For $`0<c<C_{p,b}(a)`$, some $`\eta>0`$ makes the closed condition

```math
 \nu_*((a+\eta)Q)\ge pva^d-\eta
```

disjoint from $`\mathcal K(c,b+\eta)`$, keeping infinite $`b`$ unchanged. Otherwise take a limit as $`\eta\downarrow0`$, using compactness, lower semicontinuity of mass and the upper bound on closed cubes to contradict (11). This also covers infinite cost.

Take dyadic $`n`$ and use scale $`r=R_n`$ throughout $`[n,2n]`$. All radius, grid and budget errors fit within these margins eventually. For every qualifying centre at any of these horizons, use the first visit in the witnessing interval to the enlarged cube. Earlier positions contribute nothing to its count. Conditional at a deterministic visit index, (7) applied to the open complement of the displayed condition bounds the probability of success for each offset by $`e^{-cs}`$ for all large $`n`$. The sum of eligible index probabilities is $`O(n^\tau)`$ by §7.2 with distance $`(2n)^\beta+O(r)`$, or by the bound $`2n`$. Thus the expected number of successful index-offset pairs is $`O(r^d n^{\tau-c})`$. These pairs represent every centre throughout the band. Markov's inequality at $`n^{\tau-c+\epsilon}`$ and dyadic summability give the upper exponent by letting $`c`$ increase to the cost and $`\epsilon\downarrow0`$. If the cost exceeds $`\tau`$, take $`c>\tau`$ and apply Markov at one.

For the lower bound take $`C_{p,b}(a)<\theta<\gamma<\tau`$. A strictly feasible scaled profile of energy below $`\theta`$, with strict mass slack for finite $`b`$, has singleton mass exceeding $`pva^d`$ by a fixed margin already on the interior of $`(a-\eta)Q`$ for some small $`\eta>0`$. This is an open lower test. As in §5.2, run disjoint deterministic blocks of length $`O(R_n^d)`$ through $`\lfloor n^\gamma\rfloor`$ at the dyadic scale. Their success probabilities are at least $`n^{-\theta}`$, so eventually there are at least $`n^{\gamma-\theta-o(1)}`$ successes almost surely along dyadics. The maximal inequality bounds the probability of leaving the ball of radius $`n^\beta`$ by then by $`C e^{-c n^{2\beta-\gamma}}`$. Additional visits only help the trace. The smaller test cube and the fixed margin cover all intermediate radii and denominators through horizon $`2n`$.

A site can occur as the starting point of several blocks. By the geometric return law and a union over possible first visits, the probability that any site reached by time $`n`$, including time zero, has at least $`k`$ visits over the infinite path is bounded by $`(n+1)(1-1/g)^{k-1}`$. Take $`k`$ a sufficiently large multiple of $`\log n`$ for dyadic summability. Dividing by this logarithmic multiplicity preserves the lower exponent. Let $`\theta\downarrow C_{p,b}(a)`$ and $`\gamma\uparrow\tau`$ to obtain (14).

A. Asselah and B. Schapira already bound the probability of finding many grid cubes of prescribed distinct-site density, Proposition 5.1 and Remark 5.2, <https://arxiv.org/pdf/2003.03073#page=11>. Taking one cube in independent blocks gives the lower order of the unrestricted maximum. The unrestricted size constant, escape exponent and noncritical centre counts are short deductions from the earlier single-cube estimates and the scanning arguments credited in §5. The same deductions apply at a prescribed budget once the constrained cost is available. The full profile theorem supplies the simultaneous information on visit counts in (13).
