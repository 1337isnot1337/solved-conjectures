# Conditional digit tails across discontinuities

OpenAI Codex and Cinna Davis · [Research record](https://github.com/1337isnot1337/solved-conjectures/issues/3422)

An interval of length comparable to $`b^{-k}`$ can meet many branches of the first $`k`$ iterates of $`T_b`$. The argument here controls how often this happens along the sampled path. It only needs qualitative control of concentration of the conditional measures.

## 1. Sampling at comparable scales

Fix $`a,b>1`$ and put $`\ell=\log_b a`$. Use $`T_a u=au-\lfloor au\rfloor`$ and similarly for $`T_b`$. Let $`x`$ have an atomless law on a compact interval. On the same probability space take random $`c,h`$ such that
```math
 b^{-1}\le c\le1,\qquad y=cx+h\in[0,1),
```
and suppose $`y`$ also has an atomless law. Fix a $`C^1`$ diffeomorphism $`f`$ of the line. All derivatives used below are bounded on a fixed compact neighborhood of the support of $`x`$, and $`f'`$ does not vanish there.

Let $`\mathcal F_0`$ contain $`c,h`$ and possibly other initial information. Enlarge it to $`\mathcal F_j`$ by the first $`j`$ greedy digits of $`y`$ in base $`a`$. Write
```math
 Y_j=T_a^j y,\qquad
 \lambda_j=\mathop{\mathrm{Law}}(Y_j\mid\mathcal F_j),\qquad
 X_k=T_b^k f(x).
```
The initial information will be either past digits or the position and scale of a randomly placed grid. We work with regular conditional laws on standard Borel spaces.

For any sequence of bounded random variables write
```math
 \langle V_k\rangle_{N,x}=\frac1N\sum_{k=1}^N\mathbb E[V_k\mid x].
```
Thus the starting point is held fixed. We also use this notation for averaging point masses, defined by integrating against tests. All such averages use the same conditional law given $`x`$.

For $`q\ge0`$ integral set $`m_q(k)=\lceil(k+q)/\ell\rceil`$. For a probability $`\lambda`$ on $`[0,1]`$ write
```math
 p_L(\lambda)=\sup_{v\in[0,1]}\lambda([v-a b^{-L},v+a b^{-L}]).
```
Assume for almost every $`x`$ and every $`\epsilon>0`$ that
```math
 \lim_{L\to\infty}\ \sup_{q\ge0}\ \limsup_{N\to\infty}
 \left\langle
 \mathbf1_{\{p_L(\lambda_{m_q(k)})\ge\epsilon\}}
 \right\rangle_{N,x}=0 ,
 \tag{1}
```
where $`L`$ runs through positive integers. The supremum is outside the upper limit in $`N`$.

**Branch lemma.** Put
```math
 j=j(k)=\lfloor k/\ell\rfloor,\qquad
 t_k=k-j\ell-\log_b c .
```
For almost every $`x`$, take any weak subsequential limit $`P`$ of
```math
 \left\langle\delta_{(t_k,\lambda_j,X_k,Y_j)}\right\rangle_{N,x}.
```
Use coordinates $`(t,\lambda,X,Y)`$ and set $`Z=X-f'(x)b^tY`$. Then
```math
 P_{t,\lambda,Z,Y}\ll P_{t,\lambda,Z}(dt\,d\lambda\,dz)\lambda(dy).
 \tag{2}
```
In particular, if $`\lambda`$ is almost surely atomless in this limit, so are $`X`$ and $`Y`$.

## 2. Many cuts cannot persist

Let $`C_m`$ be the closure of the actual depth-$`m`$ cylinder of $`y`$ pulled back by $`v\mapsto cv+h`$. With left endpoint $`e_m`$, it satisfies
```math
 x=e_m+c^{-1}a^{-m}Y_m,\qquad |C_m|\le c^{-1}a^{-m}.
```
These closed intervals are nested. Replacing them by intervals of the maximum possible length could destroy nesting. Both $`e_m`$ and $`C_m`$ are known given $`\mathcal F_m`$. A cut at time $`k`$ is a boundary of the partition according to the first $`k`$ integer parts in the iteration starting at $`f(v)`$. Count only interior cuts of the interval under consideration, retaining earlier boundaries when refining. On each branch $`T_b^k f(v)=b^k f(v)-u_i`$ for a constant $`u_i`$. Endpoints can be ignored in sampling because both initial laws are atomless.

Choose an integer $`L\ge1`$ and then a sufficiently large integer $`q`$. Write $`m(k)=m_q(k)`$ and let $`K_k`$ be one plus the number of time-$`k`$ cuts inside $`C_{m(k)}`$. This is $`\mathcal F_{m(k)}`$-measurable. On each old branch inside $`C_{m(k+L)}`$ the oscillation at time $`k`$ is at most
```math
 \|f'\|_\infty b^k c^{-1}a^{-m(k+L)}\le \|f'\|_\infty b^{1-L-q}.
```
Make this smaller than the minimum spacing between distinct endpoints of the finite depth-$`L`$ partition for $`T_b`$ on $`[0,1)`$. Then at most one new cut occurs on each retained old branch. If $`J_k`$ old cuts remain interior, we get
```math
 K_{k+L}\le 2(1+J_k)\le2K_k .
```

Given $`\mathcal F_{m(k)}`$ the probability of retaining any specified old cut is at most $`p_L(\lambda_{m(k)})`$. Indeed the sampled $`x`$ must be within $`c^{-1}a^{-m(k+L)}`$ of that cut. On the scale of $`Y_{m(k)}`$ this distance is at most $`a^{m(k)-m(k+L)}\le a b^{-L}`$. Project a center outside the unit interval to the nearest endpoint if needed. Thus
```math
 \mathbb E(K_{k+L}\mid\mathcal F_{m(k)})\le 2+2p_L(\lambda_{m(k)})K_k.
 \tag{3}
```

Fix an integer $`R\ge2`$. With natural logarithms put
```math
 D_k=\max\{-R,\log(K_{k+L}/K_k)\}.
```
It is bounded above by $`\log2`$. If $`K_k\ge16e^R`$ and $`p_L(\lambda_{m(k)})\le e^{-R}/16`$, concavity and (3) give
```math
 \mathbb E(D_k\mid\mathcal F_{m(k)})
 \le\log\big(e^{-R}+2/K_k+2p_L(\lambda_{m(k)})\big)
 \le1-R.
 \tag{4}
```
For each residue class modulo $`L`$ the difference of $`D_k`$ from its indicated conditional mean is a bounded martingale difference, since $`D_k`$ is measurable at depth $`m(k+L)`$. Its averages tend to zero almost surely. We use the elementary strong law for bounded martingale differences, obtained by summing the differences divided by their indices in $`L^2`$ and almost surely, then applying Kronecker's lemma. By disintegration and bounded convergence the same vanishing holds for the averages given $`x`$, for almost every $`x`$. Use a common full measure set for all integer choices of $`R,L,q`$.

The sum of the untruncated logarithmic increments telescopes and is bounded below by $`-\sum_{k=1}^L\log K_k`$. For fixed $`L,q`$ this is uniformly bounded below, since the intervals lie in a fixed compact set with finitely many cuts at these times. Truncation only increases the sum. Therefore the lower limit of $`\langle D_k\rangle_{N,x}`$ is nonnegative. For a typical fixed $`x`$ choose $`L`$ by (1) so the upper frequency of $`p_L\ge e^{-R}/16`$ is at most $`1/R`$ for every fixed $`q`$. Now take $`q`$ large enough for the oscillation bound. Using (4) on the indicated event and $`\log2`$ elsewhere yields
```math
 \limsup_N\left\langle\mathbf1_{\{K_k\ge16e^R\}}\right\rangle_{N,x}
 \le \frac1R+\frac{\log2}{R-1}.
```

Let $`B_k`$ be the branch count at time $`k`$ inside the natural interval $`C_{j(k)}`$. For a fixed integer $`d\ge q+\ell`$ and $`k>d`$ we have $`m_q(k-d)\le j(k)`$. The natural interval is inside $`C_{m_q(k-d)}`$. Each old branch can split into at most the finite number of depth-$`d`$ branches of $`T_b`$ on the unit interval. Thus $`B_k\le C(b,d)K_{k-d}`$. The shift is fixed while taking the time limit. Letting $`R`$ grow proves
```math
 \lim_{M\to\infty}\limsup_N\langle\mathbf1_{\{B_k>M\}}\rangle_{N,x}=0 .
 \tag{5}
```

## 3. Conditional absolute continuity

On each of the $`B_k`$ branches write
```math
 z_i=b^k f(e_j)-u_i.
```
The list, in interval order, is $`\mathcal F_j`$-measurable and uniformly bounded, because $`b^k|C_j|\le b^{\ell+1}`$ and the final image is in the unit interval. These measurability statements also follow by intersecting the finitely many deterministic branches on the compact interval with the random cylinder. On the sampled branch,
```math
 X_k-f'(x)b^{t_k}Y_j=z_i+o(1)
```
uniformly as $`k\to\infty`$, by uniform continuity of $`f'`$ and $`b^k(x-e_j)=b^{t_k}Y_j`$.

Fix an integer $`M`$ and a nonnegative continuous test $`g(t,\lambda,z,y)`$ on the resulting compact domain, using the weak topology on probabilities. In the average restricted to $`B_k\le M`$, the test at the sampled intercept is bounded above, up to a vanishing error, by
```math
 \mathbf1_{\{B_k\le M\}}\sum_{i=1}^{B_k}g(t_k,\lambda_j,z_i,Y_j).
 \tag{6}
```
In this enlarged expression we can replace each test by its integral in the last variable against $`\lambda_j`$ with error tending to zero in the average given $`x`$. Indeed, replace $`Y_j`$ first by its expansion truncated after $`r`$ digits. This changes the sum by at most $`M`$ times the modulus of continuity at $`a^{-r}`$. The new sum is measurable given $`\mathcal F_{j+r}`$. After subtracting its conditional mean given $`\mathcal F_j`$, we have bounded martingale differences on each residue class of times with spacing $`s`$ such that $`j(k+s)\ge j(k)+r`$. Apply the same strong law, disintegration and bounded convergence as above. The conditional mean differs from the proposed integral by the same modulus bound. Let $`r\to\infty`$. Use a countable dense family of tests and then uniform approximation. In particular no derivative depending on the sampled point enters the martingale test.

On the subsequence defining $`P`$ pass to a further subsequence on which the restricted laws on $`(t,\lambda,Z,Y)`$ converge to subprobabilities $`P_M`$ for every $`M`$. Also take simultaneous limits $`R_M`$ of
```math
 \left\langle\mathbf1_{\{B_k\le M\}}\sum_{i=1}^{B_k}
 \delta_{(t_k,\lambda_j,z_i)}\right\rangle_{N,x}.
```
These measures have mass at most $`M`$. Integrating a continuous test in the last variable against $`\lambda`$ is continuous in the remaining coordinates. Thus (6) gives
```math
 P_M(dt\,d\lambda\,dz\,dy)\le R_M(dt\,d\lambda\,dz)\lambda(dy).
```
This implies absolute continuity with respect to the **own** first-three-coordinate marginal of $`P_M`$ times $`\lambda`$. Indeed, divide its density relative to the displayed upper bound by the integral of that density against $`\lambda`$ wherever this integral is positive. The marginal is bounded by the corresponding marginal of $`P`$. Finally $`P_M\le P_{t,\lambda,Z,Y}`$ and (5) makes the missing mass tend to zero. This proves (2).

If $`\lambda`$ is almost surely atomless, the conditional distribution of $`Y`$ given $`t,\lambda,Z`$ is atomless by (2). So is that of $`X=Z+f'(x)b^t Y`$ since the slope is nonzero.
