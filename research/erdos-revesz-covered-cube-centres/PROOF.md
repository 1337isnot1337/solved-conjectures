# Where is the largest cube covered by a transient random walk?

OpenAI Codex and Cinna Davis · 26 December 2026

## 1. The centre laws

Let $`S_0=0`$ and let the increments of $`S`$ be independent and uniform on the $`2d`$ coordinate unit vectors with either sign in $`\mathbb Z^d`$, for fixed $`d\ge3`$. Write $`|\cdot|`$ for Euclidean norm or cardinality, according to the argument. Set

```math
\begin{aligned}
D_r&=[-r,r]^d\cap\mathbb Z^d,\qquad V_n=\{S_1,\ldots,S_n\},
\\ R_n&=\max\{r\in\mathbb Z_{\ge0}:\exists z\in\mathbb Z^d,\ z+D_r\subset V_n\},
\\ \mathcal C_n&=\{z\in\mathbb Z^d:z+D_{R_n}\subset V_n\}.
\end{aligned}
```

The integer radius and coordinate axes follow the square convention in P. Erdős and P. Révész, *Problems and Results on Random Walks* (1987), §3.2, pp. 63–64, <https://users.renyi.hu/~p_erdos/1987-26.pdf#page=5> and <https://users.renyi.hu/~p_erdos/1987-26.pdf#page=6>. Their Question 17(b) asks how fast the centre escapes. The answer on logarithmic scales holds for all ties at once.

```math
\max_{z\in\mathcal C_n}
\left|\frac{\log(1+|z|)}{\log n}-\frac12\right|
\longrightarrow 0\qquad\text{almost surely}.
\tag{1}
```

All logarithms are natural. At scale $`\sqrt n`$ it matters when we observe the walk and how we select a centre.

**Theorem C.** Let $`G_d`$ be a standard Gaussian vector in $`\mathbb R^d`$. Let $`U`$ be uniform on $`[0,1]`$ and $`E`$ exponential of mean one, both independent of $`G_d`$.

* **At a deterministic time.** Given the path, draw $`Z_n`$ uniformly among the distinct members of $`\mathcal C_n`$. Let $`\sigma_n`$ be the first time in $`1,\ldots,n`$ that the walk visits any point of $`Z_n+D_{R_n}`$. Then

```math
\left(\frac{\sigma_n}{n},\frac{Z_n}{\sqrt n}\right)
\ \Rightarrow\ \left(U,\sqrt{U/d}\,G_d\right).
\tag{27}
```

The same limit holds with the time of completion of this cube, or its last visit through time $`n`$, in place of $`\sigma_n`$. Also $`\mathbb E|Z_n|^2/n\to1/2`$.

* **At the first appearance of radius $`r`$.** Put $`\mathcal T_r=\min\{n\ge1:R_n\ge r\}`$ and $`a_r=\mathbb E\mathcal T_r`$. For any measurable choice $`Z_{\mathcal T_r}\in\mathcal C_{\mathcal T_r}`$, as $`r\to\infty`$,

```math
\left(\frac{\mathcal T_r}{a_r},\frac{Z_{\mathcal T_r}}{\sqrt{\mathcal T_r}}\right)
\ \Rightarrow\ (E,G_d/\sqrt d).
\tag{28}
```

* **On one infinite path.** Almost surely, for every $`v\in\mathbb R^d`$ there are record times $`n_j=\mathcal T_{r_j}\to\infty`$ on which

```math
\max_{z\in\mathcal C_{n_j}}\left|z/\sqrt{n_j}-v\right|\longrightarrow0.
\tag{29}
```

Thus for every rule for selecting a centre, every point of $`\mathbb R^d`$ is a subsequential limit after division by $`\sqrt n`$. The rescaled distance has lower limit zero and upper limit infinity.

The proof uses the probability of covering one prescribed cube and a bound on the duration of its visits *conditional on coverage*. This allows us to divide time into independent blocks. We can then locate the winning block without assuming that its index is independent of the path leading to it.

## 2. The unrestricted covering estimate

The maximum radius at time $`n\ge1`$ can equal zero. In the estimates below the auxiliary radii $`r,m`$ are positive integers. All asymptotics in these radii are for large values. Block lengths and discrete time gaps are integers.

For a walk started at $`x`$ under $`P_x`$, count time zero in the following auxiliary problem. Write

```math
\begin{aligned}
H_r&=\inf\{j:D_r\subset\{S_0,\ldots,S_j\}\},&
p_r&=\sup_x P_x(H_r<\infty),
\\ G(x)&=\sum_{j\ge0}P_0(S_j=x),& g&=G(0).
\end{aligned}
```

For finite $`K`$ let $`T_K,T_K^+`$ be its first hitting times starting at times zero and one respectively. Put $`e_K(x)=1_K(x)P_x(T_K^+=\infty)`$ and $`\mathop{\mathrm{cap}}\nolimits(K)=\sum_x e_K(x)`$. For the closed cube $`D=[-1,1]^d`$ take $`N=r`$, so $`ND\cap\mathbb Z^d=D_r`$. In the standard Brownian convention with energy $`\frac12\int|\nabla f|^2`$,

```math
c_d=\lim_{r\to\infty}r^{2-d}\mathop{\mathrm{cap}}\nolimits(D_r)
=\mathop{\mathrm{cap}}\nolimits_{\mathbb R^d}(D)/d\in(0,\infty).
```

See X. Li and J. Shi, *Phase transitions in the hard-wall large deviations for the Gaussian free field*, (1.5), <https://arxiv.org/pdf/2611.14448v1#page=7>. We use the standard bounds

```math
\sup_xP_0(S_j=x)\le C(1+j)^{-d/2},\qquad
G(x)\asymp(1+|x|)^{2-d}.
```

See G. F. Lawler and V. Limic, *Random Walk: A Modern Introduction*, (2.8), Theorem 4.3.1 and Proposition 6.5.5, <https://www.math.uchicago.edu/~lawler/srwbook.pdf#page=27>, <https://www.math.uchicago.edu/~lawler/srwbook.pdf#page=81> and <https://www.math.uchicago.edu/~lawler/srwbook.pdf#page=139>. The upper bound follows from the two consecutive times estimate, which accommodates parity. Constants $`c,C`$ may change from line to line and depend on $`d`$.

The unrestricted input is

```math
\log p_r\sim\log P_0(H_r<\infty)
\sim-2g c_d L_r,\qquad L_r=r^{d-2}\log r.
\tag{2}
```

X. Li, J. Shi and Q. Xu gave the centred lower bound and stated its sharpness in *Large Deviations of Cover Time of Tori in Dimensions* $`d\ge3`$, (0.11) and the following paragraph, <https://arxiv.org/pdf/2411.16398v3#page=4>. Their side length is $`2r+1`$, see <https://arxiv.org/pdf/2411.16398v3#page=5>. We give the deduction from Li and Shi's positive-level interlacement theorem to specify exactly which result we use. The restart and Hölder comparison follows X. Li, *A short proof of the lower bound for disconnection by simple random walk*, (6)–(14), <https://arxiv.org/pdf/2612.08989#page=2>, <https://arxiv.org/pdf/2612.08989#page=3> and <https://arxiv.org/pdf/2612.08989#page=4>. We write it for coverage using lists of visits.

### One walk and a Poisson number of walks

Fix $`K=D_r`$, $`e=e_K`$, $`b=\mathop{\mathrm{cap}}\nolimits(K)`$ and $`\mu=e/b`$. Under $`P_\mu`$ the ordered list of all visits to $`K`$ is finite almost surely, starts with law $`\mu`$, moves with substochastic kernel

```math
B(x,y)=P_x(T_K^+<\infty,\ S_{T_K^+}=y)
```

and terminates at $`x`$ with probability $`e(x)`$ on a visit there. We first show

```math
e(x)\mu(y)\le C B(x,y)\qquad (x,y\in K).
\tag{3}
```

Choose a fixed large integer $`L`$ and the shell $`\Sigma=\{z:\|z\|_\infty=Lr\}`$. Last exit gives $`P_w(T_K<\infty)=\sum_{x\in K}G(x-w)e(x)\le C L^{2-d}`$ on this shell. For $`w,z\in\Sigma`$ the Green function killed at $`K`$ satisfies

```math
G^K(w,z)=G(z-w)-\mathbb E_w[1_{\{T_K<\infty\}}G(z-S_{T_K})]
\ge c(Lr)^{2-d}.
```

Indeed the first term is at least $`c_1(Lr)^{2-d}`$ and the second at most $`C L^{2-d}(Lr)^{2-d}`$. By reversing finite paths, the chance from $`z`$ of first entering $`K`$ at $`y`$ equals the expected number of visits to $`z`$ from $`y`$ before $`T_K^+`$. From $`y`$ the probability of reaching the shell before returning is at least $`e(y)`$, by transience. The expectation is therefore at least $`c e(y)(Lr)^{2-d}`$. Starting from $`x`$ we likewise reach the shell before returning with probability at least $`e(x)`$. The strong Markov property there and $`b\asymp r^{d-2}`$ prove (3).

Let $`w(x,y)=e(x)\mu(y)/B(x,y)`$, set to zero for $`0/0`$. On a list $`z_0,\ldots,z_m`$ let $`D_k^*`$ denote the density of the concatenation of $`k`$ independent lists with respect to one list. Each division into $`k`$ nonempty lists replaces a transition across each cut by a termination and a fresh start. Thus its weight is the product of the corresponding $`w`$'s. Absolute continuity follows from (3). Summing over cuts gives, for $`0<t<1`$,

```math
D(t)=\sum_{k\ge1}t^{k-1}D_k^*
=\prod_{i\lt m}\big(1+t w(z_i,z_{i+1})\big),\qquad
\mathbb E_\mu D(t)=\frac1{1-t}.
```

For any fixed $`q>1`$ choose $`t>0`$ sufficiently small that $`(1+tu)^q\le1+u/2`$ for $`0\le u\le C`$, by bounding the derivative. Then $`\mathbb E_\mu D(t)^q\le\mathbb E_\mu D(1/2)=2`$.

At interlacement level $`u>0`$ the trace on $`K`$ is the union of a Poisson number of independent such lists, of mean $`\ell=ub`$. See P. Sousi, <https://www.statslab.cam.ac.uk/~ps422/montreal-notes.pdf#page=28>. Let $`p=P_\mu(H_r<\infty)`$ and $`p_{\mathrm I}`$ be the interlacement cover probability. The first list suffices for a lower bound. For the upper bound use $`D_k^*\le t^{1-k}D(t)`$, Hölder's inequality on the event of coverage and the Poisson series. This gives

```math
(1-e^{-\ell})p\le p_{\mathrm I}
\le t e^{\ell/t}2^{1/q}p^{1-1/q}.
\tag{4}
```

Take $`u=\gamma d g\log N`$ for fixed $`0<\gamma<2/d`$. Proposition 0.6, (0.11) of Li and Shi, <https://arxiv.org/pdf/2611.14448v1#page=5>, gives

```math
\frac{\log p_{\mathrm I}}{L_r}\longrightarrow
-A_\gamma,\qquad
A_\gamma=g d c_d(\sqrt\gamma-\sqrt{2/d})^2,\qquad
\frac{\ell}{L_r}\longrightarrow\gamma d g c_d.
```

Consequently $`\limsup (\log p)/L_r\le-A_\gamma`$ and $`\liminf (\log p)/L_r\ge(-A_\gamma-\gamma d g c_d/t)/(1-1/q)`$. Send $`\gamma\downarrow0`$ with $`q,t`$ fixed, then $`q\to\infty`$. This proves the rate for $`p`$. First entrance shows that $`p_r`$ is attained inside $`K`$. From any $`x\in K`$ the chance of reaching an optimal $`y\in K`$ is $`G(y-x)/g\ge c r^{2-d}`$. Requiring fresh coverage from there proves $`P_x(H_r<\infty)\ge c r^{2-d}p_r`$ and hence (2).

## 3. How long can the visits to a covered cube last?

Let $`P`$ denote the one-step operator. For any nonempty $`A\subset K=D_r`$ let $`f_A(x)`$ be the probability of covering $`A`$ from $`x`$, counting time zero. Since deleting the starting point can only lose coverage, $`\eta=(I-P)f_A\ge0`$. It vanishes off $`A`$. Also $`P^j f_A(x)\to0`$ since it is bounded by the probability of visiting $`A`$ at or after time $`j`$. Telescoping yields $`f_A=\sum_{j\ge0}P^j\eta`$. Hence for every $`x\in K`$ and integer $`T\ge1`$,

```math
\frac{P^T f_A(x)}{f_A(x)}
=\frac{\sum_{y\in A}\eta(y)\sum_{j\ge T}P_x(S_j=y)}
       {\sum_{y\in A}\eta(y)G(y-x)}
\le C r^{d-2}T^{1-d/2}.
\tag{5}
```

The denominator is positive since a finite path can visit all of $`A`$.

Start inside $`K`$. At each discovery of a new point before completion, let $`A`$ be the set still unseen and $`x`$ the current site. Given the history and eventual coverage, the chance of waiting more than $`T`$ steps for the next discovery is

```math
\frac{\mathbb E_x[1_{\{T_A>T\}} f_A(S_T)]}{f_A(x)}.
```

Dropping the indicator gives (5). There are fewer than $`V=|K|\le3^d r^d`$ such gaps. With $`T=\lfloor r^{10}/(2\cdot3^d)\rfloor`$ the sum of allowed durations fits within $`r^{d+10}`$ and the conditional failure probability is $`O(r^{8-3d})=o(1)`$. In particular, uniformly for $`x\in K`$,

```math
P_x(H_r\le r^{d+10})=(1-o(1))P_x(H_r<\infty).
\tag{6}
```

For $`h\ge10V`$ use $`T=\lfloor h/(2V)\rfloor`$ instead. The conditional probability of completing after $`h/2`$ is at most $`C r^{d-2} V^{d/2}h^{1-d/2}`$. If completion is earlier, the strong Markov property at completion and the heat bound give probability at most $`CV h^{1-d/2}`$ of a visit after $`h`$. Thus, with $`\kappa=d-2+d^2/2`$,

```math
P_x(H_r<\infty,\ \exists j>h:S_j\in K)
\le C P_x(H_r<\infty)\,r^\kappa h^{1-d/2}.
\tag{30}
```

The factor $`P_x(H_r<\infty)`$ will allow a union over many candidate times.

## 4. Volume and simultaneous escape

Erdős and Révész already proved the almost-sure logarithmic radius exponent $`1/(d-2)`$ for movable balls, crediting earlier bounds to Révész. See *Three problems on the random walk in* $`\mathbb Z^d`$ (1991), Theorems A and 1*, <https://real-j.mtak.hu/5468/1/StudScientMath_26.pdf#page=318>. Ball and cube inclusions transfer that exponent to cubes. The following more precise volume equivalent and the logarithmic escape estimate follow from the unrestricted covering cost in §2.

Use the scale

```math
b_n=\left(\frac{(d-2)\log n}{2g c_d\log\log n}\right)^{1/(d-2)}.
```

We record the volume consequence of the earlier unrestricted estimate. For fixed $`a>0`$, $`r=a b_n+O(1)`$, (2) and (6) give

```math
p_r=n^{-a^{d-2}+o(1)},\qquad
P_0(H_r\le r^{d+10})=n^{-a^{d-2}+o(1)},
\tag{7}
```

since $`\log b_n\sim(\log\log n)/(d-2)`$. For any covered translate, take its first visit among times $`1,\ldots,n`$, say $`j`$, and the offset $`w\in D_r`$ of $`S_j`$ from its centre. Given the walk through $`j`$, the candidate centre is $`S_j-w`$. On the first-visit event the future including $`S_j`$ must cover the entire cube. Thus

```math
P(R_n\ge r)\le n|D_r|p_r.
\tag{8}
```

This is summable on dyadic $`n`$ if $`a>1`$. For $`a<1`$ start at time 1 and take successive trials of $`r^{d+10}`$ steps. Each tests coverage about its own starting position, counting both endpoints. Their increments are disjoint and these relative events independent. The probability of no success is bounded by

```math
\exp\left(-\left\lfloor\frac{n-1}{r^{d+10}}\right\rfloor
P_0(H_r\le r^{d+10})\right)
=\exp\big(-n^{1-a^{d-2}+o(1)}\big).
```

Borel–Cantelli on dyadic times, monotonicity, $`b_{2n}/b_n\to1`$ and a countable squeeze at $`a=1`$ give $`R_n\sim b_n`$ almost surely. The maximum site count $`(2R_n+1)^d`$ and Euclidean volume $`(2R_n)^d`$ are both asymptotic to $`2^d b_n^d`$.

For $`0<\alpha<1/2`$ take $`1-2\alpha<a^{d-2}<1`$. At dyadic $`N`$ put $`r=\lfloor a b_N\rfloor`$, $`s=(2N)^{1/2-\alpha}`$. The probability that the entire infinite walk, even including time zero, covers an $`r`$-cube with centre in the ball of radius $`s`$ is at most

```math
\begin{aligned}
p_r\sum_{|z|\le s}P_0(T_{z+D_r}<\infty)
&\le p_r\sum_{w\in D_r}\sum_{|z|\le s}G(z+w)
\\ &\le C p_r |D_r|(1+s+\sqrt d\,r)^2
\\ &=N^{1-2\alpha-a^{d-2}+o(1)}.
\end{aligned}
```

Here we restarted at first entrance and summed the Green bound over a ball. This is summable on dyadics. Almost surely $`R_N\ge r`$ eventually, so for every $`N\le n\le2N`$ each maximising cube contains its concentric $`r`$-cube. This excludes all centres within $`n^{1/2-\alpha}`$ at once. On the other side each centre is visited, and bounded-increment tails in each coordinate give

```math
P\left(\max_{j\le n}|S_j|>n^{1/2+\alpha}\right)
\le 2dn\exp(-n^{2\alpha}/(2d)).
```

Borel–Cantelli and a countable sequence $`\alpha\downarrow0`$ prove (1).

The volume and logarithmic escape conclusions also hold if the range includes time zero, with one extra candidate time in (8). If the family admits cubes of even side cardinality as well, a maximiser of even cardinality per side contains an odd cube with one fewer point per side and centre within $`\sqrt d/2`$. That odd cube is maximal among the odd cubes. This comparison applies to the preceding asymptotics. We keep the original convention throughout Theorem C.


## 5. Deterministic times

Divide $`n=kB+s`$ time points into $`k`$ full blocks of length $`B`$ and $`s<B`$ remaining points. A full block following time $`j`$ consists of $`S_{j+1},\ldots,S_{j+B}`$ translated by $`-S_j`$. These relative paths are independent and identically distributed. The left endpoint supplies the translation only.

For $`10|D_m|\le h<B`$ call a covered translate of $`D_m`$ bad if its visits through time $`n`$ do not all lie in a single full block. Write $`N_m`$ for the number of such translates. Testing first visits and offsets as in (8) gives

```math
\mathbb E N_m
\le |D_m|p_m\big(kh+s+C n m^\kappa h^{1-d/2}\big).
\tag{9}
```

Indeed the last $`h`$ positions in each full block and the remainder cost at most $`p_m`$ per candidate. At any other first visit a bad cube needs another visit more than $`h`$ steps later. Apply (30) at the first visit. This argument also excludes the same covered cube appearing in two blocks.

Take $`B=\lfloor n^{1/3}\rfloor`$ and $`h=\lfloor n^{1/6}\rfloor`$. Fix $`0<a<1`$ with $`1-a^{d-2}<1/12`$. With probability tending to one $`R_n`$ lies between $`\lfloor a b_n\rfloor`$ and $`\lceil2b_n\rceil`$, by §4. Throughout this deterministic interval use $`p_m\le p_{\lfloor a b_n\rfloor}`$ and absorb all powers of the radii and their number into $`n^{o(1)}`$. By (7) and (9),

```math
\sum_{m=\lfloor a b_n\rfloor}^{\lceil2 b_n\rceil}\mathbb E N_m
\le n^{1-a^{d-2}+o(1)}\big(h/B+B/n+h^{1-d/2}\big)=o(1).
\tag{31}
```

Even in dimension three the last term in parentheses is $`O(n^{-1/12})`$. With probability tending to one all maximising cubes have all their visits inside individual full blocks.

### Choosing a block in the presence of ties

On every path compute each full block's maximum radius and its number of distinct centres attaining that radius. Among blocks attaining the largest block radius choose an index $`J`$ with probabilities proportional to these counts. Then draw a uniform maximising centre in that block and translate it back. When all global maximisers have their visits in individual full blocks, the largest block radius is $`R_n`$ and the pairs of winning blocks and local centres correspond bijectively to $`\mathcal C_n`$. Thus this auxiliary sample can be coupled to the required sample with probability of disagreement $`o(1)`$. We use the unconditional law of the blocks throughout.

By exchangeability $`J`$ is uniform on $`\{1,\ldots,k\}`$. Let $`Y_i=S_{iB}-S_{(i-1)B}`$. For the coupled choice on the good event, all three observation times differ from $`(J-1)B`$ by at most $`B`$, and the centre differs from $`\sum_{i\lt J}Y_i`$ by at most $`B`$, since it is visited.

### The displacement before the chosen block

We cannot infer independence of $`J`$ and the displacements from exchangeability. Reflecting all relative increments of any one block through zero leaves its radius and count unchanged. We may therefore multiply the $`Y_i`$ by independent uniform signs without changing their joint law with $`J`$. For real $`u`$ and $`\xi\in\mathbb R^d`$ the joint characteristic function for the approximating time and position, scaled by $`n`$ and $`\sqrt n`$, is

```math
\mathbb E\left[e^{iu(J-1)B/n}\prod_{i\lt J}\cos(\xi\cdot Y_i/\sqrt n)\right].
```

We have $`|Y_i|\le B=o(\sqrt n)`$, $`\mathbb E(\xi\cdot Y_i)^2=B|\xi|^2/d`$ and $`\mathbb E|Y_i|^4=O(B^2)`$ by expanding the fourth moment of the independent centred steps. The Taylor expansion of $`\log\cos x`$ at zero has quadratic term $`-x^2/2`$ and remainder $`O(x^4)`$. The expected sum of absolute remainders is $`O_\xi(kB^2/n^2)=o(1)`$. The maximal inequality for independent centred sums gives

```math
\mathbb E\max_{j\le k}
\left|\frac1n\sum_{i=1}^j
\left((\xi\cdot Y_i)^2-\frac{B|\xi|^2}{d}\right)\right|^2
\le C_\xi k B^2/n^2=o(1).
```

The estimate holds uniformly over prefixes, so it applies at the dependent index $`J-1`$. We obtain

```math
\prod_{i\lt J}\cos(\xi\cdot Y_i/\sqrt n)
=\exp\left(-\frac{|\xi|^2(J-1)B}{2dn}\right)+o_P(1).
\tag{32}
```

The difference is bounded, hence tends to zero in mean. Averaging over the uniform index yields the Riemann integral $`\int_0^1\exp((iu-|\xi|^2/(2d))t)\,dt`$. This proves (27) for each of the three times. Finally Doob's maximal inequality gives $`\mathbb E\max_{j\le n}|S_j|^4\le C\mathbb E|S_n|^4=O(n^2)`$. Uniform integrability of $`|Z_n|^2/n`$ gives the limit of its expectation, $`\mathbb E U=1/2`$.

## 6. First appearance

For each fixed $`r`$, repeating any finite path that covers a cube, translated to successive starting positions, gives $`a_r<\infty`$ by a geometric bound. Now let $`r\to\infty`$. Write $`p=p_r`$, $`B=\lfloor p^{-1/3}\rfloor`$, $`h=\lfloor p^{-1/6}\rfloor`$. Let $`q`$ be the probability that one full block covers some translate of $`D_r`$. Then

```math
c Bp\,r^{-(d+10)}\le q\le B|D_r|p=o(1).
\tag{33}
```

The upper bound is (8). Choose $`x_r\in D_r`$ attaining $`p`$. Starting at the first included time of the block, fit $`\lfloor(B-1)/r^{d+10}\rfloor`$ successive trials of $`r^{d+10}`$ steps. A trial from time $`j`$ tests the cube centred at $`S_j-x_r`$, so by (6) it succeeds with probability between $`p/2`$ and $`p`$ for large $`r`$. The trials are independent, their total mean is at most $`Bp=o(1)`$, and the probability of at least one success is at least half the mean. This proves (33), since by (2) $`p`$ decays faster than every power of $`r`$.

Set $`M=B/q`$. We have $`1/|D_r|\le Mp\le C r^{d+10}`$ and $`(B+r)/\sqrt M\to0`$. In an infinite sequence of blocks let $`J`$ be the first success. Then $`J`$ is geometric with parameter $`q`$ on the positive integers, $`qJ\Rightarrow E`$ and $`\mathcal T_r\le BJ`$. Apply (9) through the deterministic horizon $`B\lceil A/q\rceil`$ for fixed $`A>0`$. The probability of any bad covered $`r`$-cube is at most

```math
C(A+1) Mp\,|D_r|\big(h/B+r^\kappa h^{1-d/2}\big)=o(1).
```

In the absence of bad cubes, if $`J\le\lceil A/q\rceil`$ the first global completion lies in block $`J`$, since any earlier completion would give an earlier successful block. The probability of exceeding this cutoff is at most $`e^{-A}`$. Letting $`A\to\infty`$ proves $`|\mathcal T_r-BJ|\le B`$ with probability tending to one. Hence $`\mathcal T_r/M\Rightarrow E`$. Since $`0\le\mathcal T_r/M\le qJ`$ and $`\mathbb E(qJ)^2=2-q`$, uniform integrability gives $`a_r\sim M`$.

### Joint law with the location

Let $`Y`$ be a single block's displacement and $`F`$ its failure event. Summing over the number of failed blocks before the first success gives exactly

```math
\mathbb E\exp\left(iu qJ+i\xi\cdot\sum_{i\lt J}Y_i/\sqrt M\right)
=\frac{q e^{iuq}}{1-e^{iuq}\mathbb E[1_F e^{i\xi\cdot Y/\sqrt M}]}.
```

The unrestricted displacement transform is

```math
\left(\frac1d\sum_{j=1}^d\cos(\xi_j/\sqrt M)\right)^B
=1-\frac{q|\xi|^2}{2d}+o(q),
```

since $`B/M=q`$. The contribution on success is $`q+o(q)`$ by $`|Y|\le B=o(\sqrt M)`$. The ratio thus tends to $`(1-iu+|\xi|^2/(2d))^{-1}`$, the transform of $`(E,\sqrt{E/d}\,G_d)`$.

Every maximising cube at $`\mathcal T_r`$ contains $`S_{\mathcal T_r}`$ or it would have been covered earlier. Its radius is at most $`2r`$. A cube of radius $`2r+1`$ contains disjoint $`r`$-cubes at offsets $`\pm(r+1)e_1`$, one of which would have been complete before the last visit. Consequently

```math
\max_{z\in\mathcal C_{\mathcal T_r}}|z-S_{\mathcal T_r}|\le 2\sqrt d\,r.
\tag{10}
```

When $`\mathcal T_r`$ falls in block $`J`$, every such centre differs from $`\sum_{i\lt J}Y_i`$ by at most $`B+2\sqrt d\,r=o(\sqrt M)`$. Substitute the actual time and centre in the joint limit. Dividing the position coordinate by $`\sqrt{\mathcal T_r/M}`$ is legitimate since $`P(E=0)=0`$. Together with $`a_r\sim M`$ this gives (28), including independence.

## 7. A common sequence of records for all ties

We have $`\mathcal T_r\ge|D_r|`$, so $`r/\sqrt{\mathcal T_r}\to0`$ for $`d\ge3`$. By (10) and (28), $`S_{\mathcal T_r}/\sqrt{\mathcal T_r}\Rightarrow G_d/\sqrt d`$. For rational $`v\in\mathbb Q^d`$ and rational $`\delta>0`$ the event

```math
\liminf_{r\to\infty}\left|S_{\mathcal T_r}/\sqrt{\mathcal T_r}-v\right|\le\delta
```

has positive probability. Indeed the probability of infinitely many hits in the open ball is at least the limsup of the individual hit probabilities, and its Gaussian mass is positive.

For each lattice point $`y`$, any $`r`$-cube containing $`y`$ contains one of $`2^d`$ boxes obtained by extending from $`y`$ a distance $`r`$ in one of the two directions of each coordinate. Each box contains a prescribed translate of $`D_{\lfloor r/2\rfloor}`$. Even in the entire infinite path the probability of covering such a cube containing $`y`$ is at most $`2^d p_{\lfloor r/2\rfloor}`$, summable by (2). Borel–Cantelli and a countable intersection over $`y`$ show that any finite prefix eventually contributes no site to any covered $`r`$-cube.

Delete the first $`l`$ steps and translate by $`-S_l`$. For every sufficiently large $`r`$ the first completion time becomes $`\mathcal T_r-l`$ and the endpoint becomes $`S_{\mathcal T_r}-S_l`$. The difference after normalisation tends to zero, since $`|S_t|\le t`$ and $`(t-l)^{-1/2}-t^{-1/2}=O_l(t^{-3/2})`$. The displayed event therefore agrees almost surely with an event of the increments after each fixed prefix. It is independent of every finite prefix and hence of itself. Its probability is one.

Intersect over the countable rational choices. The sequence has every rational vector as a cluster point, hence every real vector by a diagonal choice of increasing radii. Times can be taken strictly increasing since $`\mathcal T_r\to\infty`$. Bound (10) transfers this same sequence for each target to all maximising centres simultaneously. This proves (29).


## 8. The set of centres at a prescribed radius

This section gives a further consequence for ties. For deterministic integers $`r\to\infty`$ and $`n=n(r)\to\infty`$ set

```math
F_{n,r}=\{z/\sqrt n:z+D_r\subset V_n\}.
```

Use the distance $`1\wedge d_H`$ on nonempty compact sets, where $`d_H`$ is Hausdorff distance, and give the empty set distance one from every nonempty set. Let $`W`$ be Brownian motion with covariance $`(t/d)I_d`$ at time $`t`$, and $`\Pi_\lambda`$ an independent Poisson point process on $`[0,1]`$ of intensity $`\lambda\,dt`$. Then

```math
\begin{array}{ll}
 n/a_r\to\lambda\in(0,\infty):&
 F_{n,r}\Rightarrow\{W(t):t\in\mathop{\mathrm{supp}}\nolimits\Pi_\lambda\},\\[2pt]
 n/a_r\to\infty:& F_{n,r}\Rightarrow W([0,1]),\\[2pt]
 n/a_r\to0:& P(F_{n,r}=\varnothing)\to1 .
\end{array}
\tag{34}
```

These limits describe sets of locations. Several nearby centres can have a single limiting location.

### Finite positive intensity

Use $`p,B,h,q,M`$ from §6. Since $`a_r\sim M`$, we have $`k=\lfloor n/B\rfloor\to\infty`$, $`kq\to\lambda`$ and $`B/\sqrt n\to0`$. Bound (9) tends to zero as in §6, with the additional remainder term bounded by $`B|D_r|p=o(1)`$. Write $`I_i`$ for the success indicator of block $`i`$, $`t_i=(i-1)B/n`$, and $`\nu_n=\sum_{i=1}^k I_i\delta_{t_i}`$. Interpolate $`X_n(j/n)=S_j/\sqrt n`$ linearly. Except on an event of probability tending to zero, $`F_{n,r}`$ and $`X_n(\mathop{\mathrm{supp}}\nolimits\nu_n)`$ are empty together or at Hausdorff distance at most $`B/\sqrt n`$. Indeed every successful block yields a visited centre and every covered cube has all its visits in a successful block.

Give finite counting measures the weak topology on the compact interval $`[0,1]`$. The number of successes has binomial law with parameters $`k,q`$, converging to the Poisson law of mean $`\lambda`$. Given any fixed number of successes their times are uniform grid points sampled without replacement. Sampling with replacement has collision probability tending to zero, and the grid distribution tends to uniform since $`kB/n\to1`$. This proves $`\nu_n\Rightarrow\Pi_\lambda`$.

To check independence in the limit, take an ordinary walk $`\widetilde X_n`$ independent of fresh Bernoulli indicators $`I_i`$ of parameter $`q`$. Keep each full increment block if its success agrees with $`I_i`$. Otherwise replace it independently by a block drawn from the conditional law given that indicator. Keep the remainder unchanged. Given the indicators, the resulting blocks are independent with the correct conditional laws. The resulting walk and measure thus have exactly the law of $`(X_n,\nu_n)`$. If $`D'`$ blocks changed, then

```math
\mathbb E D'=2kq(1-q)=O(1),\qquad
\|X_n-\widetilde X_n\|_\infty\le 2BD'/\sqrt n=o_P(1).
```

The path bound includes the accumulated displacement of later blocks. By the invariance principle for independent centred steps of covariance $`I_d/d`$, $`\widetilde X_n\Rightarrow W`$ in the uniform topology. Joint convergence to the independent pair follows by the coupling. In particular expectations of products of **bounded continuous** path and counting-measure tests converge to the product of their limiting expectations.

Under weak convergence to a finite simple counting measure the integer masses eventually agree, by testing the constant one. Disjoint small neighbourhoods of the limit atoms with null boundaries eventually contain one atom each. Hence the atoms can be matched with vanishing time error. A zero limit implies eventual emptiness. Uniform convergence of paths and uniform continuity of the limiting path now give continuity of the image-set map at almost every limiting pair. This proves the first line of (34).

### Many or few opportunities

If $`n/a_r\to\infty`$, partition the time points into a fixed number $`m`$ of consecutive intervals as equal in size as possible. In each interval the translated walk has the original law for that many steps. By (28) and a union bound, with probability tending to one each interval contains a covered $`r`$-cube. Its centre is visited in the interval. Conversely all centres are visited. On this event the Hausdorff distance from $`F_{n,r}`$ to $`X_n([0,1])`$ is bounded by the modulus of continuity of $`X_n`$ at $`1/m+2/n`$. Tightness of the paths makes this distance tend to zero in probability by first letting $`n\to\infty`$, then $`m\to\infty`$. This proves the second line. For $`n/a_r\to0`$ use $`\{F_{n,r}\ne\varnothing\}=\{\mathcal T_r\le n\}`$ and the absence of an atom of $`E`$ at zero.

### Consequences for maximisers

From (2), (33) and $`a_r\sim M`$ we obtain $`\log a_r\sim2g c_d r^{d-2}\log r`$. In particular $`(\log a_r)/r\to\infty`$. Along some deterministic subsequence $`a_{r+1}/a_r\to\infty`$, since eventually bounded ratios would imply $`\log a_r=O(r)`$. Use this same subsequence in both conclusions below.

* At $`n=\lfloor\sqrt{a_r a_{r+1}}\rfloor`$ we have $`P(R_n=r)\to1`$ by (34) applied at the two successive radii. Hence $`\mathcal C_n/\sqrt n\Rightarrow W([0,1])`$. Selecting a centre of largest first coordinate gives a rescaled first coordinate tending in law to $`\max_{0\le t\le1}W_1(t)`$ by continuity of the maximum. This limit is positive almost surely by the reflection principle, whereas the first coordinate in (27) is symmetric.
* At $`n=\lfloor\lambda a_r\rfloor`$, $`0<\lambda<\infty`$, we have $`P(R_n=r)\to1-e^{-\lambda}`$. Conditional on $`R_n=r`$, the scaled maximising set converges to the first law of (34) conditioned on nonemptiness. Indeed $`\{R_n=r\}=\{\mathcal T_r\le n\}\setminus\{\mathcal T_{r+1}\le n\}`$, and the subtracted event has probability tending to zero. For any bounded continuous set test we can therefore use $`F_{n,r}`$ and the indicator of nonemptiness in the numerator of the conditional expectation with error tending to zero. This indicator is continuous in the specified topology, and the limiting denominator is positive.
