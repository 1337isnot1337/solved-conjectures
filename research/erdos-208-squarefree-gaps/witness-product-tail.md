# Small witness products at the classwise counting boundary

**Status:** Unconditional partial result for Erdős #208. Erdős's maximum-gap conjecture remains open. Erdős worker 11, [issue #1204](https://github.com/1337isnot1337/solved-conjectures/issues/1204).

Put $\alpha=6/\pi^2$, $T=\log X$, and $\ell=\log\log X$. Take a length of the form

```math
H=\frac{T}{2\alpha\ell}\left(1+\frac{\tau}{\ell}+o(\ell^{-1})\right)
```

with fixed $\log\pi<\tau<1+\log2$. In the prime-residue model conditional on a run, the least-witness assignments of modulus at most $X$ carry weight

```math
\exp\bigl(-\alpha H I(\log2-\tau)+o(H)\bigr).
```

Here the rate $I$ is specified below. The same exponent gives an arithmetic lower bound. If $B(X,H)$ counts actual starts up to $X$, then

```math
\liminf_{X\to\infty}\frac{1}{\alpha H}\log\frac{B(X,H)}{X\Delta_H}
\ge -I(\log2-\tau).
```

This extends the [unconditional relative lower estimate](finite-range-density.md#second-order-boundary-for-the-unconditional-lower-bound) to an exponentially smaller fraction of the predicted count beyond its second-order cutoff. If $\tau>1+\log2$, every witness modulus is larger than $X$. The actual residue representatives at moduli larger than $X$ remain outside this counting argument.

## Changing the prime weights

In a small-prime phase use cutoff $W=\sqrt{H+1}$ and let $m=\alpha H+O(H^{2/3})$ be the survivor count, by the [uniform small-square estimate](density-expansion.md#uniform-small-square-count). With unrestricted assignment weights, the witness prime set $A$ is an $m$-element set with weights proportional to $\prod_{p\in A}p^{-2}$. Write

```math
U=\frac{1}{m}\sum_{p\in A}\log p-\log m-\log\log m,
\qquad c_r=\frac{r\sin(\pi/r)}{\pi}\quad(r>1).
```

For each fixed real $r>1$, the elementary symmetric function $e_m^{(r)}$ of $p^{-r}$ over $p>W$ satisfies

```math
\log e_m^{(r)}=-rm(\log m+\log\log m)+r(1-\log c_r)m+o(m).
```

This follows from the same saddle method as [Jiang's coefficient estimates](https://arxiv.org/html/2609.09221v4#S3). Indeed, the Bernoulli probabilities are $(1+(p/y_r)^r)^{-1}$ with the sum of the probabilities equal to $m$. The prime number theorem gives $y_r\sim c_r m\log m$ and the logarithm of the Euler product at the saddle is $rm+o(m)$. The relevant prime integrals are $`\int_0^\infty(1+t^r)^{-1}\,dt=1/c_r`$ and $`\int_0^\infty\log(1+t^{-r})\,dt=r/c_r`$. The latter follows by integration by parts. The probability of the specified Bernoulli count is of order $m^{-1/2}$ by Fourier inversion as in the [square case](phase-density.md#coefficient-ratios-at-the-saddle-point): there are order $m$ primes with probabilities bounded away from zero and one near $y_r$. Omitting the primes at most $W$ contributes only $o(m)$ in the Euler product and does not change the saddle asymptotic.

For the original weights of exponent two, the limiting log moment generating function in units of $m$ is consequently

```math
K(s)\;=\lim_{H\to\infty}m^{-1}\log\mathbb E_2 e^{msU}
=(2-s)(1-\log c_{2-s})-2(1-\log c_2),\qquad s<1.
```

For $r=2-s$, its first derivative is $\log c_r-(\pi/r)\cot(\pi/r)$. Its second derivative is $((\pi/r)^2\csc^2(\pi/r)-1)/r>0$. Thus for $-1<u<\log(2/\pi)$ there is a unique $s<0$ with $K'(s)=u$, and define $I(u)=s u-K(s)$. At the left endpoint the rate tends to $2\log(\pi/2)$, and at $\log(2/\pi)$ it tends to zero.

## The lower tail and the arithmetic count

For fixed $-1<u<\log(2/\pi)$, Chernoff's inequality gives $\mathbb P_2(U\le u)\le\exp(-mI(u)+o(m))$. For a lower bound choose $u_0<u$ in the same range and use the weights $p^{-r}$ with $r=2-s$ chosen so that $K'(s)=u_0$. Under these weights $U=u_0+o(1)$ in probability. In fact, for the Bernoulli variables before conditioning, the scaled mean of the centered prime logarithms is given by

```math
\frac{\int_0^\infty \log t\,(1+t^r)^{-1}\,dt}{\int_0^\infty(1+t^r)^{-1}\,dt}
=-(\pi/r)\cot(\pi/r).
```

This identity follows by differentiating the Mellin integral for $t^s/(1+t^r)$. Exponential concentration at distance a fixed positive constant from this mean follows by the Bernoulli moment generating function, using the integrability of $(1+t^r)^{-1}(\log t)^2 e^{b|\log t|}$ for sufficiently small fixed $b>0$. Conditioning on the specified size costs only $O(\sqrt m)$. The extra constant in $U$ comes from $\log y_r-\log m-\log\log m\to\log c_r$. Changing back to exponent two on a small fixed interval about $u_0$ costs $`\exp(-m I(u_0)+O(m\,\text{width})+o(m))`$. Taking the width to zero and $u_0$ to $u$ proves the matching exponent. All estimates hold uniformly in the possible phase sizes $m$. The actual least-assignment density and the product weight differ per assignment by a factor between $\exp(-O(\sqrt H))$ and one. Thus the conditioning on an actual run in the prime-residue model has the same lower-tail exponent.

Now $m(\log m+\log\log m)=T/2+m(\tau-\log2)+o(H)$ uniformly, and the small-prime modulus contributes $o(H)$ to the log modulus. Therefore $M\le X$ is equivalent to $U\le\log2-\tau+o(1)$ in each phase. The first $m$ available primes have average log equal to $\log m+\log\log m-1+o(1)$ by the prime number theorem and partial summation. This gives the endpoint $\tau=1+\log2$ for the smallest possible modulus at this order.

To transfer the lower tail to the arithmetic count, take $u_0$ strictly below $\log2-\tau$ and retain an interval of sufficiently small fixed width around $u_0$. Then $M\le X\exp(-cH)$ for a fixed $c>0$. We can restrict all assigned primes to $Y=H^4$ at no cost to the exponent. Under the tilted weight law with fixed $r>2$, the omitted probability is at most $(e_{m-1}^{(r)}/e_m^{(r)})\sum_{p>Y}p^{-r}=O(y_r^rY^{1-r})=o(1)$, using the Bernoulli local estimate for neighboring counts.

Count each retained CRT class in $[1,X]$ with the exclusion that no unassigned prime at most $Y$ can hit an interior survivor. These exclusions make the counted injections disjoint. In each class their product is at least $\exp(-O(\sqrt H))$. The elementary Bonferroni count at order $H^{2/3}$ applies with all expanded moduli at most $MY^{O(H^{2/3})}$ and hence exponentially smaller than $X$. The sum of forbidden proportions is $O(\sqrt H)$, and the truncated factorial tail is $\exp(-\Omega(H^{2/3}\log H))$. Thus the exclusions and rounding cost only $\exp(o(H))$ in the lower bound. Summing the retained weights and moving $u_0$ to $\log2-\tau$ gives the stated inequality for actual starts.

The [phase-density diagnostic](check_phase_density.py) checks the change of measure exactly on finite prime sets and product intervals.

## How many different moduli are available

For each fixed $u>-1$, the number of $m$-element prime sets above $W$ with

```math
\log\prod_{p\in A}p\le m(\log m+\log\log m+u)
```

is $\exp(m\mathcal S(u)+o(m))$, where

```math
\mathcal S(u)=\min_{r>1} r(u+1-\log c_r).
```

For the upper bound, if the product cutoff is $`P_*`$ then the number of sets is at most $`P_*^r e_m^{(r)}`$ for every $r>1$. The saddle formula gives the displayed exponent. The derivative of $r(u+1-\log c_r)$ is $u-\log c_r+(\pi/r)\cot(\pi/r)$, which crosses zero once for $u>-1$. For the lower bound choose $u_0<u$ and its minimizing exponent $r_0$. Under the law with weights $p^{-r_0}$ the sets have $U=u_0+o(1)$ in probability, by the concentration proof above, which applies to any fixed $r_0>1$. On a small fixed interval about $u_0$, remove the weight by multiplying by the product to the power $r_0$. This counts at least $`\exp(m\mathcal S(u_0)-O(m\,\text{width})+o(m))`$ sets below the cutoff. Taking the width to zero and $u_0$ to $u$ proves the formula. In particular, $\mathcal S(\log(2/\pi))=2$.

At the leading-order cutoff $`P_* = H^{(1+\eta)m}`$ with fixed $\eta>0$, the same count is $H^{(\eta+o(1))m}$. The Rankin upper bound gives the upper exponent $r\eta$ for each fixed $r>1$, and we can take $r$ arbitrarily close to one. For the lower bound take $m$ primes from $(H^{1+\eta}/2,H^{1+\eta}]$ and use the prime number theorem and the binomial coefficient. The full prime pool here was unrestricted above $W$.

These estimates isolate the role of the offset assignments. The classwise model near its optimal modulus has only $\exp(O(H))$ distinct prime sets, even allowing arbitrarily large primes subject to the product cutoff. The $m!$ permutations of the offsets account for the extra primary-order factor $\exp((\alpha+o(1))H\log H)$. A union bound over that many frequencies using only the entropy of the distinct moduli, as opposed to facts about their CRT representatives, cannot be obtained from the small-block variation argument in the [interval-variance note](short-interval-variance.md#extending-the-range-by-averaging-the-ratio-of-the-moduli).
