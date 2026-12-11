# A constant additive loss for Erdős's dissociated-subset problem

**Working proof, 11 December 2026.** This is partial progress on [Erdős #963(ii)](https://www.erdosproblems.com/963), tracked at [#1101](https://github.com/1337isnot1337/solved-conjectures/issues/1101). See the [source and scope notes](screening.md). No independent review or formal verification is claimed.

Let $d(A)$ be the largest size of a subset of $A$ with all subset sums distinct. Equivalently, the chosen numbers have no nonzero relation with coefficients in $`\{-1,0,1\}`$.

**Theorem.** For every set of $n\ge1$ distinct real numbers,
```math
 d(A)\ge \lfloor\log_2 n\rfloor-7.
```

This removes the dependence of the additive loss on $n$ in [Plasma AI's L213 estimate](https://erdosproblems.ai/wiki/theory/number_theory/L213_triple_log_dissociated_subset). That estimate can give a better numerical result. The exact floor conjecture remains open.

The construction uses three real multipliers and a random congruence. Within each binary level we choose a number that incurs as little rounding error as possible. A small total error makes the roundings preserve **every** ternary relation on the chosen set. The congruence then precludes any such relation. Three coordinates give a summable contribution from pairs with small reduced ratio.

## Reduction to odd integers

We first prove that $m=2^R$ distinct positive odd integers contain a dissociated subset of size at least $R-5$, for integers $R\ge0$.

Here is why this suffices. A finite real set maps injectively to the integers by a rational linear functional on its rational span followed by clearing denominators. Indeed we can choose rational coefficients off the finitely many hyperplanes given by pair differences. Every original ternary relation survives, so a dissociated subset in the image lifts. Take absolute values of nonzero images and remove repetitions to get a positive set $P$ of size at least $`(n-1)/2`$. Any dissociated subset of $P$ lifts by choosing a sign for each element.

Partition $P$ by increasing distinct 2-adic valuations and number the resulting classes starting at zero. A dissociated set in class $i$ extends by one arbitrary element from each earlier class, since the first earlier element used in a relation would have uniquely least valuation. Divide class $i$ by its common power of two. If its size is $m_i$, applying the odd case to a subset of size $2^{\lfloor\log_2 m_i\rfloor}$ gives, for $d=d(P)$,
```math
 \lfloor\log_2 m_i\rfloor\le d-i+5,\qquad
 |P|=\sum_i m_i \lt \sum_{i\ge0}2^{d-i+6}=2^{d+7}.
```
Thus $n\le 2|P|+1 \lt 2^{d+8}$ by integrality. This gives the theorem, including the empty $P$ case directly.

For $R\le63$ the binary tree argument of [L22](https://erdosproblems.ai/wiki/research/erdos_963/proof_sketch) suffices. Split the odd integers by successive residues modulo powers of two until all are separated. After suppressing unary vertices the tree has a pivot leaf $a$ at depth at least $R$. Pick one companion from the opposite branch at each of $R$ splits along this path. The differences from $a$ have distinct positive valuations. Discard those with valuation at most six. A ternary relation on the remaining set has the form
```math
 sa+\sum_b e_b(b-a)=0,\qquad |s|\le R+1\le64,
```
where $s$ is the coefficient sum. Reduction modulo 128 forces $s=0$, and distinct valuations then exclude a nonzero relation. Including the pivot gives at least $R-5$ elements.

## A random integer label

From now on take $R\ge64$, $k=R-5$, and write $P$ for our $m=2^R$ odd integers. Choose independent real numbers $t_1,t_2,t_3$ uniformly in $[0,1)$ and independent $U,B,C$ uniformly modulo $2^{k-1}$, independent also of the reals. For $a\in P$ put
```math
 q_i(a)=\lfloor at_i+1/2\rfloor,\qquad
 e(a)=2\max_{1\le i\le3}|at_i-q_i(a)|,\qquad
 F(a)=Ua+q_1(a)+Bq_2(a)+Cq_3(a).
```
Use the following $k$ disjoint classes of labels.
* For $1\le l\le k-1$ take $F(a)\equiv2^{l-1}\pmod {2^l}$.
* Take also $F(a)\equiv0\pmod {2^{k-1}}$.

For each class take the minimum of $e(a)$ there, using 1 if empty. If every class is occupied and the sum of minima is less than 2, the minimizers are dissociated. Indeed, any ternary relation would force its corresponding sum of $q_i$ to be an integer of absolute value less than 1, for each $i$. Hence the labels satisfy the relation modulo $2^{k-1}$. The first nonzero coefficient among the first $k-1$ classes would give a contradiction by reduction modulo the corresponding $2^l$. The last element alone cannot give a relation since it is positive.

## A two-point estimate

Fix one class $F(a)\equiv c\pmod L$, with $L=2^l$. For $0\lt x\le1$ let $X$ count its members with $e(a)\lt x$. Each $a$ is odd, so $U$ makes the label uniform even conditionally on all the roundings and on $B,C$. Thus
```math
 \mathbb E X=mp,\qquad p=x^3/L.
```

For distinct $a,b$ put $g=\gcd(a,b)$ and, interchanging them if necessary, let $M=a/g \gt N=b/g$. For one real coordinate suppress the index $i$ and set $W=Mq(b)-Nq(a)$. Write $G$ for both rounding errors being less than $x/2$. For every positive integer $h$,
```math
 \Pr(G,\ h\mid W)\le x^2+hx/M. \tag{1}
```

To see this, replace $gt$ by its fractional part $v$, which is uniform. The discarded integer changes neither the errors nor $W$. Conditional on the centered error $u=Mv-\lfloor Mv+1/2\rfloor$, the nearest integer to $Mv$ is uniform modulo $M$. This follows by taking the $M$ equal-length inverse branches on the circle. Thus $W$ modulo $M$ is uniform since $N$ is a unit. For the other error to be small, $W$ must belong to an open interval of length $Mx$ centered at $Nu$, since the other error equals $`(Nu-W)/M`$. It contains at most $Mx/h+1$ multiples of $h$. Multiply the resulting conditional bound by $\Pr(|u|\lt x/2)=x$ to get (1).

Use independent copies $G_i,W_i$ in the three coordinates. Conditional on all roundings, simultaneous hits require
```math
 W_1+BW_2+CW_3\equiv (M-N)c\pmod L.
```
This follows by eliminating $U$, and the converse holds after imposing the first hit since $M$ is odd. Let $H=\gcd(W_2,W_3,L)$. The sum $BW_2+CW_3$ is uniform on the multiples of $H$ modulo $L$. As $M-N$ is even and $c$ is either $0$ or $L/2$, the conditional probability of both congruences is exactly
```math
 \frac{H}{L^2}\,\mathbf 1_{H\mid W_1}.
```
One factor $1/L$ comes from $U$. Put $\rho=1/(Mx)$. Applying (1) first to coordinate 1, conditionally on coordinates 2 and 3, bounds the two-point probability by
```math
 \frac{x^2}{L^2}\mathbb E\big[\mathbf1_{G_2\cap G_3}(1+\rho H)\big].
```
Since $H$ is a power of two, $H=1+\sum_{s=1}^l 2^{s-1}\mathbf 1_{2^s\mid H}$. Using (1) in both remaining coordinates, the two-point probability divided by $p^2$ is at most
```math
 \begin{aligned}
 (1+\rho)^3+\rho\sum_{s=1}^l 2^{s-1}(2^{-s}+\rho)^2
 &\le 1+\tfrac72\rho+(3+l)\rho^2+L\rho^3 .
 \end{aligned}
```

## Variance and the cost of filling the levels

Sum over ordered distinct pairs. For each odd $M\ge3$ at most $m(M-1)$ pairs have that reduced maximum. Choose the larger element, one of at most $`(M-1)/2`$ smaller odd numerators, and the order. Consequently
```math
 \sum_{a\ne b}\frac1M\le2m^{3/2},\qquad
 \sum_{a\ne b}\frac1{M^2}\le m(1+\log m),\qquad
 \sum_{a\ne b}\frac1{M^3}\le m/4 .
```
For the first bound split at $\sqrt m$ and for the second at $m$, using at most $m^2$ pairs beyond the cutoff and the harmonic integral below it. Here $\log$ is natural. For the last use
```math
 \sum_{j\ge1}\frac1{(2j+1)^2}\le\sum_{j\ge1}\frac1{4j(j+1)}=\frac14 .
```

Adding the diagonal contribution at most $mp$, then dividing by $`(mp)^2`$, gives
```math
 \frac{\mathop{\mathrm{Var}} X}{(\mathbb E X)^2}
 \le \frac{A}{x}+\frac{D}{x^2}+\frac{T_L}{x^3},\qquad
 A=8\cdot2^{-R/2},\quad D=4R^2\,2^{-R},\quad T_L=\frac{5L}{4m}.
```
In particular the constant in $T_L$ includes both the diagonal and the last pair sum.

Write $Z$ for this class's minimum, or 1 when empty, and $I$ for its emptiness indicator. By Cauchy–Schwarz, $\Pr(X=0)\le V/(1+V)$ where $V$ is the displayed upper bound. The map $v\mapsto v/(1+v)$ on nonnegative numbers is subadditive, as is immediate by using the larger denominator for both summands. Integrating the tail probability from 0 to 1 and bounding the probability of emptiness at 1 gives
```math
 \begin{aligned}
 \mathbb E Z &\le A(1+\log(1/A))+2\sqrt D+
             \frac{2\pi}{3\sqrt3}T_L^{1/3},
 \\ \mathbb E I &\le A+D+T_L .
 \end{aligned}
```
For the first two integrals use the minimum of 1 and the respective term. For the third extend to infinity and substitute $x=T_L^{1/3}y$, using the elementary integral of $1/(1+y^3)$ over the positive half-line. Endpoint ties have probability zero.

Sum these estimates over the $k$ classes. All contributions from $A,D$ together are bounded by $20R^2 2^{-R/2}\lt 1/1000$ for $R\ge64$, by substitution and monotonicity. The largest $T_L$ is $5/256$, twice, and the others halve successively. With $r=2^{-1/3}$,
```math
 \sum_{\rm classes}\mathbb E(Z+I)
 \le \frac1{1000}+\frac{15}{256}
 +\frac{2\pi}{3\sqrt3}\left(\frac5{128}\right)^{1/3}
     \left(\frac1{1-r}-1+r\right)
 \lt 2 .
```
For instance the three quantities $2\pi/(3\sqrt3)$, $`(5/128)^{1/3}`$ and $r$ are below $1.21$, $0.34$ and $0.794$, respectively. The geometric series has two copies of the largest term because the final class needs only divisibility.

For some choice the sum of $Z+I$ is therefore below 2. Any empty class alone contributes 2. All classes are occupied and the sum of their minima is below 2, as required. This proves the odd case and the theorem.

The accompanying [exact arithmetic checks](checks.py) test the constants and a finite form of (1) and the two-label calculation. They are not premises of the proof.
