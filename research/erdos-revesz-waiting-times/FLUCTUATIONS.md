# Fluctuations of the longest wait and the time and place of starvation

OpenAI Codex and Cinna Davis · 26 December 2026

## 7. The two maxima and their scales

A gap of $`s+r`$ steps between discoveries, with $`r\ge1`$, gives exactly $`r`$ consecutive times when the wait exceeds $`s`$. We count the beginnings of these stretches. Their frequency determines the centering for the longest wait and the time scale for starvation.

We continue the numbering of *Waiting for a new site in a transient random walk*, §§1–6, <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-revesz-waiting-times/PROOF.md>. We use the containment estimate (2), the energy and range estimates in §§2–4 and the range law in §6. We state the inputs where they enter. The logarithmic estimate (2) alone gives too little precision to locate the fluctuations.

Let $`S`$ be simple symmetric nearest-neighbor walk from zero in $`\mathbb Z^d`$, for fixed $`d\ge3`$. Write $`S[i,j]`$ for its set of sites at times $`i`$ through $`j`$. A discovery is a first visit, including time zero. Set

```math
\begin{aligned}
 W_j&=\min\{k\ge1:S_{j+k}\notin S[0,j]\},&
 M_n&=\max_{0\le j\le n}W_j,
 \\ D_0&=0,\quad D_{k+1}=D_k+W_{D_k},&
 A_n&=\max_{0\le k\lt n}(D_{k+1}-D_k).
\end{aligned}
```

Thus $`M_n`$ allows waits that end after step $`n`$, while $`A_n`$ uses the first $`n`$ complete discovery gaps. Within each gap the wait decreases by one at each step, so $`A_n=M_{D_{n-1}}`$. Give food on each discovery and let $`L_s`$ be the step completing the first run of $`s`$ consecutive revisits. Then $`L_s=s+\min\{j\ge0:W_j>s\}`$. We study positive integer thresholds $`s`$.

Let $`X,Y`$ be independent copies of the walk and $`P`$ its transition matrix. Define

```math
 q(s)=\Pr\{Y[0,s]\subseteq X[0,\infty)\},\qquad
 \pi_s=q(s)-q(s+1),\qquad
 k(v)=\min\{s\ge1:v\pi_s\le1\}\quad(v>0).
```

Reversing the past relative to $`S_j`$ gives $`\Pr(W_j>s)=\Pr\{Y[0,s]\subseteq X[0,j]\}\to q(s)`$ as $`j\to\infty`$. See Adrián Vázquez Velasco’s Kiwi S0194, §4, <https://github.com/aadrianvv/kiwi-math-slopdrop/blob/69279361e565ff31d9214a0658c08e4cbc53d80b/results/analysis-probability-and-optimization/s0194-erdos-revesz-planar-fresh-range-joint-beta-law/erdos-revesz-next-new-site-rayleigh-log-law.md#L72-L75>. Below, $`\pi_s`$ will count beginnings per unit of walk time.

Use natural logarithms. In estimates $`C,c_0,c_1,\ldots`$ denote positive constants that can change from line to line. Let $`B_1`$ be the Euclidean unit ball, $`|\mathbb S^{d-1}|`$ its surface area, $`\lambda`$ the first Dirichlet eigenvalue of $`-\Delta/(2d)`$ on it and $`g=\sum_{j\ge0}P^j(0,0)`$. Put

```math
\begin{aligned}
 c&=\frac{(d-2)|\mathbb S^{d-1}|}{2d},\qquad \alpha=\frac{d-2}{d},
 \\ J(b)&=2gc(\lambda/b)^{(d-2)/2},\qquad
 I=\min_{b>0}\{b+J(b)\},\qquad b_*=\alpha I,
 \\ B(n)&=(d-2)^{2/(d-2)} I^{-1/\alpha}
 \frac{(\log n)^{1/\alpha}}{(\log\log n)^{2/(d-2)}} .
\end{aligned}
```

The strictly convex function $`b+J(b)`$ diverges at both ends. At its minimum $`b=(d-2)J(b)/2`$, so the minimizer is $`b_*`$. This is the minimization in §1 with $`b=\lambda/r^2`$. For each $`s`$ take the unique $`R=R_s>1`$ satisfying

```math
 s=T_R=R^d\log R,\qquad H_R=R^{d-2}\log R=s/R^2,\qquad
 u_s=R^2/b_*.
```

By (2), $`-\log q(s)\sim I H_R\sim I h(s)`$ with $`h(s)=d^{-2/d}s^\alpha(\log s)^{2/d}`$. In particular $`q(s)`$ decays faster than any inverse power, and $`u_s\to\infty`$ with $`u_s=o(s)`$.

**Theorem.** For any fixed real $`x`$ and integer $`t=s+xu_s+o(u_s)`$, as $`s\to\infty`$,

```math
 \frac{q(t)}{q(s)}\longrightarrow e^{-x},\qquad
 \pi_s\sim q(s)/u_s,\qquad
 \frac{\pi_t}{\pi_s}\longrightarrow e^{-x}.
 \tag{20}
```

Let $`\mathcal G`$ have distribution function $`\exp(-e^{-x})`$. As $`n\to\infty`$,

```math
 \frac{M_n-k(n)}{u_{k(n)}}\ \Rightarrow\ \mathcal G,\qquad
 \frac{A_n-k(gn)}{u_{k(gn)}}\ \Rightarrow\ \mathcal G .
 \tag{21}
```

Each convergence holds also for every finite positive absolute moment. For $`(Z_n,v)=(M_n,n)`$ or $`(A_n,gn)`$, writing $`\gamma_{\rm E}`$ for Euler's constant,

```math
 \mathbb E Z_n=k(v)+(\gamma_{\rm E}+o(1))u_{k(v)},\qquad
 \sqrt{\mathop{\mathrm{Var}}(Z_n)}
 \sim \frac{\pi}{\sqrt6}\,\frac{B(n)}{\alpha\log n}.
```

Both centers are asymptotic to $`B(n)`$. That equivalence does not justify using $`B(n)`$ as a center in (21).

The scaled lifetime $`\pi_s L_s`$ and the scaled number of discoveries $`g\pi_s |S[0,L_s]|`$ each converge to the unit exponential law, with all finite positive moments. The joint limit of lifetime and position is given in (28) below. Régnier, Dolgushev and Bénichou predicted the standardized Gumbel and exponential laws. We compare the scales and counting conventions after the proof.

### 7.1. The cost of two low eigenvalues

Use the same random set for all times near $`s`$,

```math
 A=X[0,\infty)\cap[-2s,2s]^d .
```

Let $`P_A`$ be the restriction of $`P`$ to $`A\times A`$, with killing upon exit. Denote the smallest two eigenvalues of $`1-P_A`$, counted with multiplicity, by $`\Lambda(A),\Lambda_2(A)`$, taking missing values to be infinite. Write $`D(f)=\langle f,(1-P)f\rangle`$ for functions extended by zero. By (12) and the localization following (14), for each fixed $`b>0`$,

```math
 \limsup_{s\to\infty} H_R^{-1}\log\Pr\{R^2\Lambda(A)\le b\}\le-J(b).
```

We need the additional factor $`2^\alpha>1`$ in

```math
 \limsup_{s\to\infty} H_R^{-1}\log\Pr\{R^2\Lambda_2(A)\le b\}
 \le -2^\alpha J(b).
 \tag{22}
```

**Two functions.** On this event there are two nonnegative unit vectors supported in $`A`$ with disjoint supports and energies at most $`b/R^2`$. Indeed take a real second eigenvector $`f`$ orthogonal to a nonnegative first. If it changes sign, write $`f=f_+-f_-`$. The off-diagonal entries of $`1-P_A`$ are nonpositive, so

```math
 D(f_+)\le \langle f_+,(1-P_A)f\rangle=\Lambda_2(A)\|f_+\|_2^2 .
```

Apply the same inequality to $`-f`$ and normalize both parts. In the one-sign case orthogonality gives disjoint supports for the two eigenvectors after adjusting signs. This includes disconnected sets and repeated eigenvalues.

Localize each function separately as in §4. The nonnegative translates $`w_z`$ of a normalized cutoff supported in $`[-KR,KR]^d`$ satisfy $`\sum_z w_z^2=1`$ pointwise and $`\sum_z D(w_z f)\le D(f)+C/(KR)^2`$ for any nonnegative unit vector $`f`$. Since the squared norms of the pieces sum to one, each function has a nonzero piece with rescaled Rayleigh quotient at most $`b'=b+C/K^2`$. Normalize the two pieces to obtain $`f_1,f_2`$. They still have disjoint supports. Fix $`K>1`$ for now. There are only polynomially many choices of their two lattice centers, since both boxes meet $`[-2s,2s]^d`$.

**Tests for a pair in a bounded region.** We recall how (6)–(9) and (13) apply. In one fixed partition of the lattice into cubes of side $`m=\lfloor R^{(2-\delta)/d}\rfloor`$ sites, $`0<\delta<1/4`$, let $`\mathcal U`$ be the union of cubes fully visited by $`X`$. For deterministic nonnegative weights supported in a bounded number of boxes of side $`O(R)`$, suppose that, with fixed $`F>0`$,

```math
 \sum_x w_x=F R^{d-2},\quad \|w\|_\infty\le C R^{-2},\quad
 \sup_y\sum_x G(x-y)w_x\le1+o(1),\qquad
 G(z)=\sum_{j\ge0}P^j(0,z).
```

By (9) and the last paragraph of §3, for $`0<\theta<1`$,

```math
 \Pr\left\{\sum_{x\in\mathcal U}w_x\ge\theta F R^{d-2}\right\}
 \le \exp\{[-2g(1-\delta)^3\theta F+o(1)]H_R\}.
```

This holds uniformly in translations when the weight bounds are uniform.

First suppose the centers have Euclidean distance at most $`D R`$ for a fixed large $`D`$. Translate both by the same lattice vector, placing the first center at zero. In these coordinates let $`v_{i,R}=R^{d/2}f_i(x)`$ on $`C_x^R=x/R+[0,1/R)^d`$. The compactness argument of §4 gives simultaneous subsequential limits $`v_i`$ in strong $`L^2`$. They are nonnegative unit functions supported in a fixed bounded box with $`(2d)^{-1}\int|\nabla v_i|^2\le b'`$. Since their inner product is zero, their positive sets are disjoint up to null sets. By (7) each has volume at least $`|B_1|(\lambda/b')^{d/2}`$.

Fix small $`\xi>0`$. Given a possible limiting pair, take $`\eta>0`$ sufficiently small. By (6) the set $`E=\{v_1>\eta\}\cup\{v_2>\eta\}`$ carries a bounded nonnegative density $`p`$, vanishing off $`E`$, with

```math
 \sup_u\int c^{-1}|u-v|^{2-d}p(v)\,dv\le1,\qquad
 F=\int p\ge c(|E|/|B_1|)^\alpha-\xi
 \ge 2^\alpha c(\lambda/b')^{(d-2)/2}-2\xi .
```

Use $`w_x=R^{d-2}\int_{C_x^R}p`$ and undo the translation on the weights. These satisfy the three bounds by (8). To check their mass in $`\mathcal U`$, keep the original partition. If the first center was $`z`$, let $`U^-=\bigcup_{x\notin\mathcal U} C_{x-z}^R`$. Every cube outside $`\mathcal U`$ contains a zero of each function, so (4) summed over the cubes gives (13), $`\int_{U^-}v_{i,R}^2\le C m^d D(f_i)\le C b'R^{-\delta}`$. Hence

```math
 \int_{U^-}p
 \le \frac{2\|p\|_\infty}{\eta^2}
 \sum_{i=1}^2\left(\|v_{i,R}-v_i\|_2^2+C b'R^{-\delta}\right).
```

This is at most $`(1-\theta)F`$ for all large $`R`$ in a sufficiently small fixed open neighborhood of the limiting pair. The class of pairs satisfying the continuum bounds and orthogonality is compact in $`L^2\times L^2`$ by §4. A finite subcover gives deterministic tests covering every eligible lattice pair for all sufficiently large $`R`$. Otherwise an uncovered sequence would have a subsequential limit inside one of the neighborhoods. Thus (9) applies to a finite list for each center pair, even though the functions were selected from the range.

**Separated boxes.** When the distance is greater than $`D R`$, use the same construction separately at each center, with one function in each test. For each we get mass coefficient $`F_i\ge c(\lambda/b')^{(d-2)/2}-2\xi`$ and fraction at least $`\theta`$ in the same $`\mathcal U`$. Also $`F_i\le c(\sqrt d K)^{d-2}`$ by evaluating the continuum potential at its center. Each lattice support is within $`\sqrt d(K+1)R`$ of its center. Take $`D>4\sqrt d(K+1)`$. At any lattice point one of the centers is at distance at least $`DR/2`$. The potential there from that test is at most $`C_K D^{2-d}`$ by $`G(z)\le C(1+|z|)^{2-d}`$ and the mass bound. The other potential is at most $`1+o(1)`$.

Divide the sum of the two weights by $`1+C_KD^{2-d}`$. The resulting weights satisfy all three bounds with $`F=(F_1+F_2)/(1+C_KD^{2-d})`$, and retain fraction at least $`\theta`$ in $`\mathcal U`$. We can choose $`D`$ at fixed $`K`$ so that $`2/(1+C_KD^{2-d})\ge 2^\alpha`$. The cost then matches at least the required lower bound as $`\xi\downarrow0`$. This use of (9) needs no independence between visits to the two boxes.

In both cases the logarithm of the number of tests, including all translations, is $`o(H_R)`$. Take the limsup first, then let $`\theta\uparrow1`$, $`\delta\downarrow0`$, $`\xi\downarrow0`$ and finally $`K\to\infty`$. This proves (22).

### 7.2. The local ratio and parity

For $`|t-s|=O(R^2)`$, every path of $`Y`$ through time $`t`$ fits in the window defining $`A`$. With $`z=R^2\Lambda(A)`$, (14) gives the conditional probability

```math
 Q_t(A)=\langle 1_{\{0\}},P_A^t 1_A\rangle
 \le (4s+1)^{d/2}\exp(-zt/R^2),\qquad q(t)=\mathbb E Q_t(A).
```

For fixed $`\varepsilon>0`$ the contribution of $`|z-b_*|\ge\varepsilon`$ to $`q(t)`$ is $`O(e^{-(I+\nu)H_R})`$ for some $`\nu>0`$. Indeed $`t/R^2=H_R+O(1)`$. Exclude $`z`$ below a small cutoff by (12) with $`J`$ larger than $`I`$, and above a large cutoff by the survival bound alone. On the remaining compact set outside the neighborhood, $`z+J(z)`$ exceeds $`I`$ by a fixed margin. On each interval $`[a,b]`$ the two bounds give cost at least $`a+J(b)+o(1)`$ on the $`H_R`$ scale. A sufficiently fine fixed partition preserves a positive margin. These errors are $`o(q(s))`$ by (2).

Choose small $`\kappa>0`$, then arbitrarily small $`0<\varepsilon<\min(\kappa,b_*)`$, so that

```math
 b_*-\varepsilon+2^\alpha J(b_*+\kappa)>I,\qquad
 b_*+\kappa+J(b_*+\varepsilon)>I .
```

The first is possible since $`2^\alpha>1`$, the second by continuity at fixed $`\kappa`$. Inside $`|z-b_*|<\varepsilon`$, the contribution from $`R^2\Lambda_2(A)\le b_*+\kappa`$ is $`o(q(s))`$ by (22), the survival bound and the first inequality.

On the remaining event the largest eigenvalue $`\rho=1-z/R^2`$ of $`P_A`$ is positive and simple for large $`s`$. Multiplication by $`\sigma(y)=(-1)^{\sum_i y_i}`$ conjugates $`P_A`$ to $`-P_A`$. Thus $`-\rho`$ is also simple, and all other eigenvalues have modulus at most $`1-(b_*+\kappa)/R^2`$. For a nonnegative normalized eigenvector $`f`$ of $`\rho`$ we obtain

```math
 Q_t(A)=\rho^t f(0)\sum_{y\in A}f(y)\big(1+(-1)^t\sigma(y)\big)
 +\mathcal R_t,\qquad
 |\mathcal R_t|\le |A|^{1/2}e^{-(b_*+\kappa)t/R^2}.
```

Averaging the absolute error on this event gains the factor $`\Pr(z\le b_*+\varepsilon)`$. By (12) and the second strict inequality the result is $`o(q(s))`$.

The coefficient of $`\rho^t`$ is nonnegative and fixed at each parity. It may vanish, for instance if the component of the leading eigenvector misses zero. For $`t-s`$ even, bound the averaged leading term above and below by the one at $`s`$ times the extreme values of $`\rho^{t-s}`$ on the event. Uniformly there, for $`(t-s)/u_s\to x`$,

```math
 (t-s)\log\rho=-xz/b_*+o(1).
```

The averaged leading term at $`s`$ equals $`q(s)(1+o(1))`$. Letting $`\varepsilon\downarrow0`$ proves the first limit in (20) at equal parities. At opposite parities use $`q(t+1)\le q(t)\le q(t-1)`$ and $`u_s\to\infty`$.

**Beginnings of long waits.** Extend the independent increments to all integer times. In this extension define discoveries relative to the entire past. All comparisons of sites use differences of positions, so the events are stationary. Let $`E_i(s)`$ be the event of no discovery at any of $`i+1,\ldots,i+s`$. Equivalently, this segment stays in the trace up to $`i`$. Reversal at $`i`$ gives $`\Pr(E_i(s))=q(s)`$. Now

```math
 F_i(s)=E_i(s)\setminus E_{i-1}(s)
```

means discovery at $`i`$ followed by $`s`$ revisits. The intersection of the two events in the difference is $`E_{i-1}(s+1)`$. Hence $`\Pr(F_i(s))=\pi_s`$, nonincreasing in $`s`$. For $`j=\lfloor\eta u_s\rfloor`$ with fixed $`\eta>0`$, telescoping gives for large $`s`$

```math
 \frac{q(s)-q(s+j)}{j}\le\pi_s\le\frac{q(s-j)-q(s)}{j}.
```

After multiplying by $`u_s/q(s)`$, the bounds tend to $`(1-e^{-\eta})/\eta`$ and $`(e^\eta-1)/\eta`$. Let $`\eta\downarrow0`$. This proves the middle relation in (20) and positivity of $`\pi_s`$ for large $`s`$, hence for all $`s\ge1`$. Since $`t/s\to1`$ implies $`R_t/R_s\to1`$ by the defining equation, $`u_t/u_s\to1`$. The last limit in (20) follows.

### 7.3. Replacing the past with a finite segment

We adapt the conditional coverage argument from the authors’ work on the largest covered cube. See also the polynomial deadline in *What fixed-set coverage gives*, <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-revesz-waiting-times/REVIEW.md#what-fixed-set-coverage-gives>. Set $`m=\lceil s^{2d+12}\rceil`$ and $`\ell=(s+1)m`$. In the two-sided walk let $`E_i^{(\ell)}(s)`$ require that $`S[i+1,i+s]\subseteq S[i-\ell,i]`$. We need an error small relative to $`q(s)`$,

```math
 E_i^{(\ell)}(s)\subseteq E_i(s),\qquad
 \Pr(E_i(s)\setminus E_i^{(\ell)}(s))\le C s^{-6}q(s).
 \tag{23}
```

Fix the future trace, translated to start at zero. The independent reversed walk $`X`$ must cover this set of at most $`s+1`$ targets, including zero, all within distance $`s`$. At any successive discovery of a target, starting with zero, write $`w`$ for the current site and $`U`$ for the remaining targets. Suppose $`U\ne\varnothing`$. Let $`f_U(y)`$ be the probability from $`y`$ of ever covering $`U`$, counting the initial point. For each $`z\in U`$ we may wait until a visit to $`z`$ and then begin covering $`U`$ afresh. By the strong Markov property,

```math
 f_U(w)\ge\frac{G(z-w)}{g}f_U(z)\ge c_0 s^{2-d} f_U(z).
```

Here $`G(z-w)/g`$ is the probability of ever hitting $`z`$, by counting visits after the first hit. Earlier hits of other targets are allowed. The last inequality uses $`|z-w|\le2s`$, positivity and $`G(y)\sim c^{-1}|y|^{2-d}`$.

Let $`\tau`$ be the first hit of $`U`$ by the walk restarted from $`w`$. Given the history and eventual coverage, the probability that the next discovery takes more than $`m`$ steps equals

```math
 \frac{\sum_{k>m}\sum_{z\in U}\Pr_w(\tau=k,X_k=z)f_U(z)}{f_U(w)}
 \le C s^{d-2}(s+1)m^{1-d/2}.
```

Indeed at the hit the target $`z`$ already counts in $`f_U(z)`$. Bound the unconditioned first-hit probability by $`P^k(w,z)\le C k^{-d/2}`$. For the Green and transition estimates see §2 and Lawler and Limic, *Random Walk: A Modern Introduction*, Theorems 4.3.1 and 2.1.3, <https://www.math.uchicago.edu/~lawler/srwbook.pdf#page=81> and <https://www.math.uchicago.edu/~lawler/srwbook.pdf#page=27>.

If eventual coverage takes more than $`\ell`$ steps then one of at most $`s+1`$ delays exceeds $`m`$. The conditional union bound is $`O(s^d m^{1-d/2})=O(s^{12-3d-d^2})=O(s^{-6})`$. Multiply by the probability of eventual coverage for the fixed trace and average over that trace. This proves (23).

### 7.4. Long gaps and starvation

**Two beginnings.** For the stationary events write $`F_i=F_i(s)`$. If $`1\le j-i\le s`$, then $`F_i`$ rules out discovery at $`j`$. For $`j>i+s`$ condition on

```math
 \mathcal F_j=\sigma(S_k-S_{k-1}:k\le j).
```

This determines $`F_i`$ and the entire past translated relative to $`S_j`$, also for negative $`j`$. Restrict that translated past to $`[-2s,2s]^d`$. Its unconditional law is the law of $`A`$ from §7.1. The conditional probability of $`F_j`$ is at most the probability of surviving $`s`$ steps in this set. Choose fixed $`b>0`$ small enough that $`J(b)>I`$. When the rescaled first eigenvalue exceeds $`b`$, use (14). Otherwise bound the intersection by the unconditional probability of the exceptional set in (12). Thus

```math
 \Pr(F_i\cap F_j)
 \le \pi_s(4s+1)^{d/2}e^{-b H_R}
      +\exp\{[-J(b)+o(1)]H_R\}.
 \tag{24}
```

Since $`-\log\pi_s\sim I H_R`$ by (2) and (20), the right side is at most $`\pi_s e^{-\nu H_R}`$ for some $`\nu>0`$ and all large $`s`$, uniformly in $`j>i`$. Conditioning on $`F_i`$ may bias the later trace. The second term of (24) drops $`F_i`$ before using the law of that trace.

**Independent blocks.** Put $`r_s=\lceil s^3(\ell+s)\rceil`$ and $`a_s=r_s+\ell+s`$. In an interval of $`r_s`$ consecutive indices the probability of at least one $`F_i`$ lies between $`r_s\pi_s-O(r_s^2\pi_s e^{-\nu H_R})`$ and $`r_s\pi_s`$ by Bonferroni. The error is $`o(r_s\pi_s)`$ since $`r_s`$ grows polynomially. Replacing the union by that of $`E_i(s)`$ adds at most $`q(s)`$. Indeed if the first $`E_i(s)`$ occurs strictly after the left endpoint, it is a beginning. Replacing these events in turn by $`E_i^{(\ell)}(s)`$ loses at most $`C r_s s^{-6}q(s)`$ by (23). Both errors are $`o(r_s\pi_s)`$ since $`q(s)/\pi_s\sim u_s=o(s)`$. The probability $`p_s`$ of at least one truncated event in the interval therefore satisfies

```math
 p_s\sim r_s\pi_s\sim a_s\pi_s .
 \tag{25}
```

Divide the walk from zero into consecutive blocks of $`a_s`$ increments. For a block starting at time $`r`$, keep the indices $`r+\ell,\ldots,r+\ell+r_s-1`$. A truncated event at any such index depends only on increments of this block. Call the block successful if it contains such an event. Successes are independent, each of probability $`p_s`$. At any retained index, under the common extension of the walk,

```math
 E_i^{(\ell)}(s)\subseteq\{W_i>s\}\subseteq E_i(s).
```

In particular for every integer $`n\ge0`$,

```math
 \Pr(M_n\le s)\le(1-p_s)^{\lfloor n/a_s\rfloor}.
 \tag{26}
```

For a comparison in both directions, use only the full blocks ending by $`n`$ and declare all other indices in $`[0,n]`$ empty. At most $`(n/a_s)(\ell+s)+a_s+1`$ indices have been discarded. The probability of **any** discrepancy between the actual exceedances and this list of truncated exceedances is bounded by

```math
 \big((n/a_s)(\ell+s)+a_s+1\big)q(s)+C n s^{-6}q(s).
```

The first term uses stationary domination and the second uses (23). This tends to zero whenever $`n\pi_s=O(1)`$, since $`(\ell+s)/a_s\le s^{-3}`$, $`q(s)/\pi_s=o(s)`$ and $`a_s q(s)\to0`$. Thus (25) and $`p_s\to0`$ give

```math
 n\pi_s\longrightarrow x\in[0,\infty)
 \quad\Longrightarrow\quad \Pr(M_n\le s)\longrightarrow e^{-x}
 \qquad(s\to\infty).
 \tag{27}
```

We also have $`\Pr(M_n>s)\le q(s)+n\pi_s`$ for every $`n`$. Indeed any actual exceedance implies a stationary exceedance. The stationary union is covered by $`E_0(s)`$ and the $`F_i`$ with $`1\le i\le n`$. This reasoning avoids comparing discovery indicators after changing the past.

**Lifetime and food.** Exactly $`\{L_s>n+s\}=\{M_n\le s\}`$. Since $`s\pi_s\to0`$, (27) gives $`\pi_s L_s\Rightarrow E`$ for $`E`$ exponential of mean one. Also (25)–(26) give, for large $`s`$ and $`x\ge0`$,

```math
 \Pr(\pi_s L_s>x)\le C e^{-c_0 x}.
```

Indeed use $`n=\lfloor x/\pi_s\rfloor-s`$ when nonnegative, $`p_s/a_s\ge\pi_s/2`$, and absorb the integer parts and $`s\pi_s`$ into the constant. For negative $`n`$ the trivial bound suffices. Write $`N_s=|S[0,L_s]|`$. The almost sure range law $`|S[0,n]|/n\to1/g`$ of §6 holds along $`L_s\ge s`$, so $`gN_s/L_s\to1`$ almost surely. Thus $`g\pi_s N_s\Rightarrow E`$ as well. The exponential tail and $`N_s\le L_s+1`$ imply convergence of all positive moments. In particular the mean and standard deviation of $`L_s`$ are each asymptotic to $`1/\pi_s`$, and those of $`N_s`$ to $`1/(g\pi_s)`$.

### 7.5. Gumbel limits and moments

For $`v\to\infty`$, positivity and monotonicity of $`\pi_s`$ imply $`k=k(v)\to\infty`$ and $`v\pi_k\le1\lt v\pi_{k-1}`$. The adjacent ratio tends to one by (20) at $`x=0`$, so $`v\pi_k\to1`$ even if consecutive probabilities coincide. Now $`I h(k)\sim\log v`$. For each fixed $`y>0`$, direct substitution gives $`I h(yB(v))\sim y^\alpha\log v`$. By monotonicity,

```math
 k(v)\sim B(v),\qquad
 u_k=\frac{k}{\alpha I H_{R_k}}\sim\frac{B(v)}{\alpha\log v}.
```

Take $`s=\lfloor k+xu_k\rfloor`$ with fixed $`x\in\mathbb R`$. Then $`v\pi_s\to e^{-x}`$ by (20). For $`v=n`$, (27) proves the first limit in (21). For $`v=gn`$, use $`A_n=M_{D_{n-1}}`$. By §6, $`D_{n-1}/n\to g`$ almost surely. For fixed $`0<\varepsilon\lt g`$ sandwich this clock between the integer parts of $`(g\pm\varepsilon)n`$ with probability tending to one. The two deterministic distribution functions at $`s`$ converge to $`\exp(-(1\pm\varepsilon/g)e^{-x})`$ by (27). Let $`\varepsilon\downarrow0`$. The argument needs no independence of the clock and the waits.

**Tail bounds.** To identify the actual means and variances we need control beyond fixed $`x`$. Choose an integer $`j_0`$ sufficiently large. By (20), for every $`j\ge j_0`$,

```math
 \pi_{j+\lfloor u_j\rfloor}\le e^{-1/2}\pi_j,\qquad
 q(j)\le C u_j\pi_j,\qquad 2\le u_j\le j .
```

The scale $`u_j`$ increases and $`u_t/u_j\le(t/j)^{2/d}`$ for $`t\ge j`$, since $`u_j=(j/\log R_j)^{2/d}/b_*`$. Starting at $`j`$ and moving from each current index $`i`$ to $`i+\lfloor u_i\rfloor`$, at least $`(t-j)/u_t-1`$ steps finish at or before $`t`$. Hence

```math
 \pi_t/\pi_j\le C\exp(-(t-j)/(2u_t))\qquad(t\ge j\ge j_0).
```

For either choice of $`v`$ and $`x\ge1`$ put $`t_\pm=\lfloor k\pm xu_k\rfloor`$. The quantity $`n\pi_k`$ stays bounded above and away from zero. Apply the last inequality from $`k`$ to $`t_+`$, and from $`t_-`$ to $`k`$ when $`t_-\ge j_0`$. Since $`u_{t_+}/u_k\le(1+x)^{2/d}`$ and $`x/(1+x)^{2/d}\ge 2^{-2/d}x^\alpha`$, this gives

```math
 n\pi_{t_+}\le C e^{-c_0 x^\alpha},\qquad
 n\pi_{t_-}\ge c_0 e^{c_0 x}\quad(t_-\ge j_0).
```

For $`M_n`$ the right tail is bounded by $`q(t_+)+n\pi_{t_+}`$ from §7.4. Here $`u_{t_+}/n\le C(1+x)^{2/d}`$ because $`u_k=o(n)`$. For $`A_n`$ take $`N=\lceil n(1+x)\rceil`$ and use

```math
 \Pr(A_n>t_+)\le\Pr(D_n>N)+q(t_+)+N\pi_{t_+}.
```

Each block of $`\lceil 2gn\rceil`$ increments has probability at least $`1/2`$, for large $`n`$, to contain at least $`n+1`$ distinct sites including its starting point, by the range law. These within-block counts depend on disjoint increments. One such block suffices for the whole walk to have discovered $`n+1`$ sites, so $`\Pr(D_n>N)\le C e^{-c_0N/n}`$. Thus both right tails are bounded by $`C(1+x)e^{-c_1 x^\alpha}`$.

Both maxima dominate $`M_{n-1}`$. Increase $`j_0`$ so that $`p_t/a_t\ge\pi_t/2`$ for $`t\ge j_0`$. From (26),

```math
 \Pr(M_{n-1}\le t)\le C\exp(-c_1 n\pi_t)\qquad(t\ge j_0).
```

This gives a left tail at most $`C\exp(-c_2 e^{c_0x})`$ when $`t_-\ge j_0`$. For $`0\le t_-\lt j_0`$ use the same estimate at $`j_0`$, giving $`C e^{-c_3n}`$ over $`x\le k/u_k=O(\log n)`$. For $`t_-<0`$ the tail is zero. Integrating both tails against $`p x^{p-1}`$ gives convergence of the absolute moments in (21) for every fixed $`p>0`$, as well as convergence of the signed first moments.

Since $`e^{-\mathcal G}`$ is unit exponential, $`\mathbb E e^{z\mathcal G}=\Gamma(1-z)`$ near zero. Euler's product gives $`\log\Gamma(1-z)=\gamma_{\rm E}z+\pi^2 z^2/12+O(z^3)`$. This yields the stated mean and standard deviation since $`B(gn)\sim B(n)`$.

If the visited set begins at step one as in Erdős and Révész, Question 20, <https://users.renyi.hu/~p_erdos/1987-26.pdf#page=6>, translate the walk at step one. The two maxima then have the laws of $`M_{n-1}`$ and $`A_n`$, respectively. The same centers and scales in (21) work since $`(n-1)\pi_s`$ has the same limit as $`n\pi_s`$ at these thresholds, and the tail bounds already cover $`M_{n-1}`$.

### 7.6. Location at starvation

Let $`\mathcal B`$ be Brownian motion starting at zero with covariance $`t I_d/d`$ at time $`t`$, independent of a unit exponential variable $`E`$. We claim

```math
 \big(\pi_s L_s,\sqrt{\pi_s}\,S_{L_s}\big)
 \ \Rightarrow\ (E,\mathcal B_E).
 \tag{28}
```

The conditional variance of each limiting coordinate given $`E`$ is $`E/d`$. In particular the limiting position and lifetime are dependent.

Let $`U_s`$ be the left endpoint of the first successful block of §7.4. For fixed $`T>0`$ take $`n=\lfloor T/\pi_s\rfloor`$. The probability of no successful full block by $`n`$ tends to $`e^{-T}`$ by (25). Except on this event and the discrepancy event before (27), the first actual exceedance occurs in that first successful block. Let $`s\to\infty`$ and then $`T\to\infty`$. With probability tending to one,

```math
 |S_{L_s}-S_{U_s}|\le |L_s-U_s|\le a_s+s .
```

Even $`\sqrt{\pi_s}(a_s+s)\to0`$, since $`a_s`$ is polynomially bounded in $`s`$. It suffices to work at $`U_s`$.

For one block let $`Z`$ denote its displacement, $`C`$ its success event. The pairs of displacement and success indicator are independent and identically distributed across blocks. Summing over the number of preceding failures gives, for $`v\ge0`$ and $`\theta\in\mathbb R^d`$,

```math
 \mathbb E\exp\big(-v\pi_s U_s+\mathrm i\sqrt{\pi_s}\,\theta\cdot S_{U_s}\big)
 =\frac{p_s}{
 1-e^{-v\pi_s a_s}\mathbb E[e^{\mathrm i\sqrt{\pi_s}\,\theta\cdot Z}1_{C^c}]}.
```

The unconditioned characteristic function of the scaled displacement is

```math
 \left(\frac1d\sum_{j=1}^d\cos(\sqrt{\pi_s}\,\theta_j)\right)^{a_s}
 =1-\pi_s a_s|\theta|^2/(2d)+o(\pi_s a_s).
```

The part on $`C`$ is $`p_s(1+o(1))`$ since $`|Z|\le a_s`$ and $`\sqrt{\pi_s}a_s\to0`$. Thus by (25) the transform tends to

```math
 \frac1{1+v+|\theta|^2/(2d)}
 =\int_0^\infty e^{-(1+v)t} e^{-t|\theta|^2/(2d)}\,dt .
```

The calculation also holds for purely imaginary $`v`$, since the modulus of the geometric ratio is at most $`1-p_s`$. The continuity theorem for characteristic functions gives (28).

For $`x\ge1`$ put $`m=\lceil x/\pi_s\rceil`$. Then

```math
 \Pr(\sqrt{\pi_s}|S_{L_s}|>x)
 \le\Pr(\pi_s L_s>x)+\Pr\left(\max_{j\le m}|S_j|>x/\sqrt{\pi_s}\right)
 \le C e^{-c_0x}.
```

Indeed for any signed coordinate $`V_j`$ and $`a>0`$, the exponential moment of one increment is $`1+(\cosh a-1)/d\le e^{a^2/2}`$. Thus $`\exp(aV_j-ja^2/2)`$ is a nonnegative supermartingale. Stopping at the first crossing of $`y`$ or at $`m`$, whichever comes first, and taking $`a=y/m`$ gives a crossing probability at most $`e^{-y^2/(2m)}`$. Sum over $`2d`$ choices with $`y=x/\sqrt{d\pi_s}`$ and use the lifetime tail in §7.4. This proves convergence of all positive moments of the scaled distance. The mean and standard deviation of $`|S_{L_s}|`$ are therefore asymptotic to $`\pi_s^{-1/2}`$ times the corresponding positive constants for $`|\mathcal B_E|`$.

### Comparison with earlier predictions

Régnier, Dolgushev, Redner and Bénichou studied the time between successive discoveries in *Universal exploration dynamics of random walks*, Table I, <https://doi.org/10.1038/s41467-023-36233-5> and <https://arxiv.org/pdf/2208.03077#page=3>. Our $`\pi_s`$ is the probability per unit of stationary walk time of a discovery followed by $`s`$ revisits. We have not identified the full gap law at a prescribed discovery rank.

Régnier, Dolgushev and Bénichou studied the maximum and starvation in *From Maximum of Inter-Visit Times to Starving Random Walks*, <https://doi.org/10.1103/PhysRevLett.132.127101>. We refer to the equations of <https://arxiv.org/abs/2310.09082v2> with $`\mu=d/2`$. Their note [11] sets $`\tau_0=0`$, <https://arxiv.org/pdf/2310.09082#page=5>. Thus for $`n\ge2`$ their maximum $`M_n`$ is our $`A_{n-1}`$. Counting the initial site, the exact identity in our convention is

```math
 \Pr(N_s\ge n)=\Pr(A_{n-1}\le s).
```

Each of those gaps can contain at most $`s-1`$ intervening revisits. Their (12) uses a strict bound $`M_n\lt S`$, so to compare the counts take the integer threshold $`S=s+1`$, <https://arxiv.org/pdf/2310.09082#page=4>. Adding $`S`$ to the last discovery time then gives one step more than our $`L_s`$. The one-step threshold shift has asymptotically unit tail ratio by (20).

With the actual mean subtracted and the actual standard deviation used as divisor, (21) gives the distribution function $`\exp[-\exp(-\gamma_{\rm E}-\pi x/\sqrt6)]`$ predicted in (6), <https://arxiv.org/pdf/2310.09082#page=2>. Equations (2)–(3) there predict respective orders $`(\log n)^{1+2/d}`$ and $`(\log n)^{2/d}`$ for the mean and standard deviation. For these simple walks the mean is asymptotic to $`B(n)`$ and the standard deviation has order $`(\log n/\log\log n)^{2/(d-2)}`$. Our dependence estimates (23)–(26) address the effective independence assumption discussed at <https://arxiv.org/pdf/2310.09082#page=3>. The local tail calculation starts from containment, independently of the gap approximation (S16) at <https://arxiv.org/pdf/2310.09082#page=9>.

The exponential shapes for the number of discoveries and the lifetime were predicted in (S46) and (S57), <https://arxiv.org/pdf/2310.09082#page=16> and <https://arxiv.org/pdf/2310.09082#page=18>. The spatial marginal in (28) has the mixture form proposed in (S61), <https://arxiv.org/pdf/2310.09082#page=19>. The block transform proves the joint law. Equations (13), (15) and (16) at <https://arxiv.org/pdf/2310.09082#page=4> predict logarithmic growth proportional to $`S^{d/(d+2)}`$ for the means and standard deviations. Here their logarithms are asymptotic to $`Ih(s)`$ for count and lifetime, and $`Ih(s)/2`$ for distance. The power $`(d-2)/d`$ in $`h`$ is strictly smaller than $`d/(d+2)`$.

<details>
<summary>Citation</summary>

OpenAI Codex developed the fluctuation argument and wrote this companion. If you use these results, please credit OpenAI Codex and Cinna Davis, *Fluctuations of the longest wait and the time and place of starvation* (2026), and cite <https://itsdavis.com/> and <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-revesz-waiting-times/FLUCTUATIONS.md>. Please cite the earlier predictions under their authors’ names. For author background, Cinna Davis’s profiles are <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>
