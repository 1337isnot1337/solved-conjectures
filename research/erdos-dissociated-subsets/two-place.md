# A constant additive loss for Erdős's dissociated-subset problem

**Working proof, 11 December 2026.** This is partial progress on [Erdős #963(ii)](https://www.erdosproblems.com/963), tracked at [#1101](https://github.com/1337isnot1337/solved-conjectures/issues/1101). See the [source and scope notes](screening.md). No independent review or formal verification is claimed.

Let $d(A)$ be the largest size of a subset of $A$ with all subset sums distinct. Equivalently, the chosen numbers have no nonzero relation with coefficients in $`\{-1,0,1\}`$.

**Theorem.** For every set of $n\ge1$ distinct real numbers,
```math
 d(A)\ge \lfloor\log_2 n\rfloor-6.
```

This removes the dependence of the additive loss on $n$ in [Plasma AI's L213 estimate](https://erdosproblems.ai/wiki/theory/number_theory/L213_triple_log_dissociated_subset). That estimate can give a better numerical result. The exact floor conjecture remains open.

The construction uses three real multipliers and a random congruence. Within each binary level we choose a number that incurs as little rounding error as possible. A small total error makes the roundings preserve **every** ternary relation on the chosen set. The congruence then precludes any such relation. Three coordinates give a summable contribution from pairs with small reduced ratio.

## Reduction to positive integers

We prove that $m=2^R$ distinct positive integers contain a dissociated subset of size at least $R-5$, for integers $R\ge0$.

A finite real set maps injectively to the integers by a rational linear functional on its rational span followed by clearing denominators. Indeed we can choose rational coefficients off the finitely many hyperplanes given by pair differences. Every original ternary relation survives, so a dissociated subset in the image lifts. Take absolute values of nonzero images and remove repetitions to get a positive set $P$ of size at least $`\lfloor n/2\rfloor`$. Any dissociated subset of $P$ lifts by choosing a sign for each element. For $n\ge2$ apply the positive bound to $2^R$ elements, where $R=\lfloor\log_2 n\rfloor-1$. For $n=1$ the bound is immediate.

For $R\lt60$ the binary tree argument of [L22](https://erdosproblems.ai/wiki/research/erdos_963/proof_sketch) suffices. Split the positive integers by successive residues modulo powers of two until all are separated. After suppressing unary vertices the tree has a pivot leaf $a$ at depth at least $R$. Pick one companion from the opposite branch at each of $R$ splits along this path. The differences from $a$ have distinct valuations. Discard those with valuations in $`[v_2(a),v_2(a)+5]`$. A ternary relation on the remaining set has the form
```math
 sa+\sum_b e_b(b-a)=0,\qquad |s|\le R+1\le60,
```
where $s$ is the coefficient sum. If $s\ne0$, the valuation of $sa$ lies in the discarded interval. Thus all nonzero terms have distinct valuations, which is impossible for a zero sum. If $s=0$ the same argument eliminates the companion terms, leaving the pivot coefficient zero as well. Including the pivot gives at least $R-5$ elements.

## A random integer label

From now on take $R\ge60$, $k=R-5$, and write $P$ for our $m=2^R$ positive integers. Choose independent real numbers $t_1,t_2,t_3$ uniformly in $[0,1)$ and independent $U,B,C$ uniformly modulo $2^k$, independent also of the reals. For $a\in P$ put
```math
 q_i(a)=\lfloor at_i+1/2\rfloor,\qquad
 e(a)=2\max_{1\le i\le3}|at_i-q_i(a)|,\qquad
 F(a)=Ua+q_1(a)+Bq_2(a)+Cq_3(a).
```
For each $1\le l\le k$ take the class $F(a)\equiv2^{l-1}\pmod {2^l}$. These classes are disjoint.

For each class take the minimum of $e(a)$ there, using 1 if empty. If every class is occupied and the sum of minima is less than 2, the minimizers are dissociated. Indeed, any ternary relation would force its corresponding sum of $q_i$ to be an integer of absolute value less than 1, for each $i$. Hence the labels satisfy the relation modulo $2^k$. The first nonzero coefficient gives a contradiction by reduction modulo the corresponding $2^l$.

## A two-point estimate

Fix $L=2^l$ and $c=L/2$. For $0\lt x\le1$ let $X$ count the $a$ with $F(a)\equiv c\pmod L$ and $e(a)\lt x$.

**Removing a common factor.** For any positive integer $g$, write $gt_i=K_i+v_i$ with $K_i$ integral and $0\le v_i\lt1$. The $v_i$ are independent uniforms on $[0,1)$, independent of the $K_i$, which are independent uniforms on $`\{0,\ldots,g-1\}`$. On multiples of $g$ the rounding errors are unchanged if we divide the inputs by $g$ and use the multipliers $v_i$. The labels are then given by the same formula with
```math
 U'=gU+K_1+BK_2+CK_3 .
```
Conditional on $B,C,K_2,K_3$ and all the $v_i$, this is uniform modulo $L$. Indeed $gU+K_1$ runs uniformly over $gL$ consecutive integers when using representatives for $U$ modulo $L$. Applying this with $g=a$ proves
```math
 \mathbb E X=mp,\qquad p=x^3/L.
```

**One rounding.** For distinct $a,b$ use $g=\gcd(a,b)$ and, interchanging them if necessary, let $M=a/g \gt N=b/g$. For one reduced coordinate suppress the index, write $q(j)=\lfloor jv+1/2\rfloor$ and set $W=Mq(N)-Nq(M)$. Write $G$ for both rounding errors being less than $x/2$ in absolute value. For every positive integer $h$ and integer $w$,
```math
 \Pr(G,\ W\equiv w\pmod h)\le x^2/h+x/M. \tag{1}
```

Conditional on the centered error $u=Mv-q(M)$, the nearest integer to $Mv$ is uniform modulo $M$. This follows by taking the $M$ equal-length inverse branches on the circle. Thus $W$ modulo $M$ is uniform since $N$ is a unit. For the other error to be small, $W$ must belong to an open interval of length $Mx$ centered at $Nu$, since the other error equals $`(Nu-W)/M`$. It contains at most $Mx/h+1$ integers in the prescribed class. Multiply the resulting conditional bound by $\Pr(|u|\lt x/2)=x$ to get (1). We also have $|W|\lt Mx$ on $G$.

**Eliminating the label variables.** Use independent copies $G_i,W_i$ in the three reduced coordinates. The congruences require
```math
 W_1+BW_2+CW_3\equiv (M-N)c\pmod L .
```
This follows by eliminating $U'$. At least one of $M,N$ is odd. Imposing the hit for that one fixes $U'$ uniquely, and the displayed congruence is then equivalent to the other hit. Put $H=\gcd(W_2,W_3,L)$. The sum $BW_2+CW_3$ is uniform on the multiples of $H$ modulo $L$. Therefore conditional on all reduced roundings the probability of both congruences is exactly
```math
 \frac{H}{L^2}\,\mathbf 1_{W_1\equiv (M-N)c\pmod H}.
```

**Opposite parity.** When $M,N$ have opposite parity and all three errors meet both thresholds, a simultaneous hit forces $H\le 2Mx$. Indeed, if $H\gt2Mx$ then $W_2=W_3=0$ by the size bound, so $H=L$. But $W_1$ cannot be congruent to $L/2$ modulo $L$ when $|W_1|\lt L/2$.

Let $J=L$ for two odd numbers, and take $J$ to be the largest power of two at most $\min(L,2Mx)$ for opposite parity. If this gives no positive integer, simultaneous hits are impossible. Otherwise, with $\rho=1/(Mx)$, apply (1) first to coordinate 1 conditionally on coordinates 2 and 3. Terms with $H\gt J$ contribute zero. The two-point probability is at most
```math
 \frac{x^2}{L^2}\mathbb E\big[\mathbf1_{G_2\cap G_3}(1+\rho\min(H,J))\big].
```
Writing $j=\log_2 J$, expand $\min(H,J)=1+\sum_{s=1}^j 2^{s-1}\mathbf 1_{2^s\mid H}$. Using (1) in both remaining coordinates, the two-point probability divided by $p^2$ is at most
```math
 (1+\rho)^3+\rho\sum_{s=1}^j 2^{s-1}(2^{-s}+\rho)^2
 \le 1+\tfrac72\rho+(3+j)\rho^2+J\rho^3 .
```
For opposite parity $J\rho^3\le 2\rho^2$. Thus only pairs with both reduced entries odd need a cubic term.

## Variance and the cost of filling the levels

Sum over ordered distinct pairs. For each $M\ge2$ at most $2m(M-1)$ pairs have that reduced maximum. Choose the larger element, the smaller reduced entry, and the order. Consequently
```math
 \sum_{a\ne b}\frac1M\le3m^{3/2},\qquad
 \sum_{a\ne b}\frac1{M^2}\le m(1+2\log m).
```
Split at $\sqrt m$ and $m$ respectively, using at most $m^2$ pairs beyond each cutoff. Here $\log$ is natural.

For odd $M\ge3$ exactly half of the $\varphi(M)$ reduced smaller choices are odd, by pairing $N$ with $M-N$. Thus
```math
 \sum_{\substack{a\ne b\\ M,N\ \mathrm{odd}}}\frac1{M^3}
 \le m\sum_{\substack{M\ge3\\M\ \mathrm{odd}}}\frac{\varphi(M)}{M^3}
 \lt \frac9{50}m .
```
Indeed for $M=3,5,\ldots,19$ the totients are $2,4,6,6,10,12,8,16,18$. Their weighted sum is below $31/200$. Bound the tail by
```math
 \sum_{i\ge10}\frac1{(2i+1)^2}
 \le\sum_{i\ge10}\frac1{4i(i+1)}=\frac1{40}.
```

Adding the diagonal contribution at most $mp$, then dividing by $`(mp)^2`$, gives
```math
 \frac{\mathop{\mathrm{Var}} X}{(\mathbb E X)^2}
 \le \frac{A}{x}+\frac{D}{x^2}+\frac{T_L}{x^3},\qquad
 A=12\cdot2^{-R/2},\quad D=4R^2\,2^{-R},\quad T_L=\frac{59L}{50m}.
```
In particular the constant in $T_L$ includes both the diagonal and the last pair sum.

Write $Z$ for this class's minimum, or 1 when empty, and $I$ for its emptiness indicator. By Cauchy–Schwarz, $\Pr(X=0)\le V/(1+V)$ where $V$ is the displayed upper bound. The map $v\mapsto v/(1+v)$ on nonnegative numbers is subadditive, as is immediate by using the larger denominator for both summands. Integrating the tail from 0 to 1 and bounding emptiness at 1 gives
```math
 \begin{aligned}
 \mathbb E Z &\le A(1+\log(1/A))+2\sqrt D+
             \frac{2\pi}{3\sqrt3}T_L^{1/3}-\frac{T_L}{2(1+T_L)},
 \\ \mathbb E I &\le A+D+T_L .
 \end{aligned}
```
For the first two integrals use the minimum of 1 and the respective term. For the third extend to infinity and substitute $x=T_L^{1/3}y$, using the elementary integral of $1/(1+y^3)$ over the positive half-line. For $x\ge1$ the integrand $T_L/(x^3+T_L)$ is at least $T_L x^{-3}/(1+T_L)$, giving the subtracted term. Ties at the endpoint have probability zero.

Sum over all classes. All contributions from $A,D$ together are bounded by $20R^2 2^{-R/2}\lt 1/1000$ for $R\ge60$, by substitution and monotonicity. The largest $T_L$ is $T=59/1600$, and the others halve successively. Since $1-1/(2(1+T))\lt13/25$, we have
```math
 \sum_{\rm classes}\mathbb E(Z+I)
 \le \frac1{1000}+\frac{26T}{25}
 +\frac{2\pi}{3\sqrt3}\frac{T^{1/3}}{1-2^{-1/3}}
 \lt 2 .
```
For instance the three quantities $2\pi/(3\sqrt3)$, $T^{1/3}$ and $2^{-1/3}$ are below $1.21$, $0.333$ and $0.794$, respectively.

For some choice the sum of $Z+I$ is therefore below 2. Any empty class alone contributes 2. All classes are occupied and the sum of their minima is below 2, as required. This proves the positive case and the theorem.

The accompanying [exact arithmetic checks](checks.py) test the constants and a finite form of (1) and the two-label calculation. They are not premises of the proof.
