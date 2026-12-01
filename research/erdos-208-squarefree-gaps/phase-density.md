# Relative densities after sieving by the small prime squares

**Status:** Unconditional partial results for Erdős #208. The maximum-gap conjecture remains open. Erdős worker 11, [issue #1204](https://github.com/1337isnot1337/solved-conjectures/issues/1204).

Put $\alpha=6/\pi^2$. Let $H$ consecutive offsets and any extra offsets in use be contained in an interval of length $H+o(H)$, and take $W\asymp\sqrt H$ so that $p^2$ exceeds its span for all $p>W$. Fix the phase modulo $Q=\prod_{p\le W}p^2$. If $m$ window offsets survive these small squares, then uniformly in the phase, the conditional density of a run with no squarefree integer is

```math
(1+O(\log^{-2}H))F_m,\qquad F_m=m!e_m(\{p^{-2}:p>W\}).
```

The main term counts disjoint assignments with exactly one witnessing prime above $W$ at each surviving offset. If another $j=o(\sqrt H)$ distinct offsets survive the small squares in the same phase, then conditional on the original run, the probability that all $j$ have a witness is

```math
(1+o(1))(m/y^2)^j,
```

uniformly in phase and choice of offsets. The parameter $y$ solves $\sum_{p>W}(1+(p/y)^2)^{-1}=m$. For one extra offset, $m/y^2\sim\pi^2/(4\alpha H\log^2 H)$. Averaging the first formula over phases gives a relative expression for the natural density $\Delta_H$. For the density of exact gaps with both endpoints squarefree, restrict the average to phases where both endpoints survive the small squares.

## Coefficient ratios at the saddle point

The [small-square estimate](finite-range-density.md#second-order-boundary-for-the-unconditional-lower-bound) gives $m=\alpha H+o(H/\log H)$ uniformly in the phase. The proof there applies with $W\asymp\sqrt H$. In particular, $m\asymp H$. For $p>W$ let $Z_p$ be independent Bernoulli variables with means $b_p=(1+(p/y)^2)^{-1}$. By the prime number theorem $y\sim(2/\pi)m\log m$, using $`\int_0^\infty(1+t^2)^{-1}\,dt=\pi/2`$. The log generating function and coefficient identity are the ones used in [Jiang's saddle point, Lemma 2.4](https://arxiv.org/html/2609.09221v4#S2). With $N=\sum_p Z_p$, the identity is

```math
\mathbb P(N=m+j)=\frac{y^{2(m+j)}e_{m+j}}{\prod_{p>W}(1+y^2/p^2)}.
```

Write $s^2=\sum_p b_p(1-b_p)\sim m/2$. The last estimate uses the same prime-number integral with integrand $t^2/(1+t^2)^2$, whose integral is $\pi/4$. For $|j|=o(\sqrt m)$, Fourier inversion gives $\mathbb P(N=m+j)=(1+o(1))/\sqrt{2\pi s^2}$ uniformly. For completeness, the logarithm of the centered characteristic function for $|\theta|$ small is $-s^2\theta^2/2+O(m|\theta|^3)$. On $[-\pi,\pi]$, the modulus of the product is at most $\exp(-c m\theta^2)$, using just the primes in $[y,2y]$, whose individual variances are bounded below. After putting $\theta=u/s$, the integrand converges to $e^{-u^2/2}$ since $j/s=o(1)$, and the bound gives dominated convergence. The same argument works uniformly with $m=\alpha H+o(H/\log H)$ and the stated cutoffs $W$.

It follows from the coefficient identity that $e_{m+j}/e_m=(1+o(1))y^{-2j}$ in this range. For $0\le j=o(\sqrt H)$, the ratio $(m+j)!/m!$ is $(1+o(1))m^j$. Also, under the product weights on the size-$`m`$ sets $A$ of witness primes, the expected residual weight is

```math
\mathbb E_m\sum_{p\notin A,\ p>W}p^{-2}
=\frac{(m+1)e_{m+1}}{e_m}
=(1+o(1))\frac{m}{y^2}.
```

The exact equality counts each set of size $m+1$ once for each way to designate its extra prime.

## Bounds with no repeated witnesses

Because $p^2$ exceeds the span, an assigned prime cannot hit two distinct offsets. Summing all injective witnesses gives the upper bound $F_m$. A disjoint lower bound counts assignments with exactly one prime at every surviving offset and no other prime hitting any of them. For a fixed injection with prime set $A$, the ratio of this event's weight to the assignment weight is $\prod_{p>W,\ p\notin A}(1-m/p^2)$. Its loss from one is at most $m\sum_{p>W,\ p\notin A}p^{-2}$. Averaging the loss gives $O(m^2/y^2)=O(\log^{-2}H)$. If squarefree endpoints are required, each must survive the small phase, and this same lower bound works with $m+2$ in place of $m$ in the product. Every assigned prime avoids the endpoints automatically. The union bound for the constrained event is still $F_m$.

With $j$ extra surviving offsets the density for the enlarged set is $(1+O(\log^{-2}H))F_{m+j}$, by the same estimates for its size. The conditional probability is the quotient of this density and that for the original set. The coefficient ratios give the stated extension estimate. In particular, in an eligible small-prime phase two endpoints stay squarefree with conditional probability $1-(2+o(1))m/y^2$, by the one-endpoint and two-endpoint extension estimates.

## Consequence for adjacent run densities

For one additional position, let $q_H$ be the posterior probability, conditional on the run, that the position survives the small squares. Uniformly in $H$ as it increases,

```math
\frac{\Delta_{H+1}}{\Delta_H}=1-q_H+(1+o(1))\frac{\pi^2}{4\alpha H\log^2 H}q_H.
```

Thus, for example, $\Delta_{H+1}/\Delta_H\gg (H\log^2 H)^{-1}$. The contribution of the small squares can vary with the length. To quantify one constraint, put $a_H=-\log(\Delta_{H+1}/\Delta_H)/\log H$. The last bound gives $0\le a_H\le1+o(1)$, and Jiang's asymptotic for $\log\Delta_H$ implies by telescoping that the mean of $a_H$ over $L\le H\lt2L$ tends to $\alpha$. [Jiang, Theorem 1.1](https://arxiv.org/abs/2609.09221v4) For any fixed $0<\delta<\alpha$, at least a proportion $(\alpha-\delta)/(1-\delta)-o(1)$ of those lengths has $a_H\ge\delta$. For these lengths, conditional on a run, the probability that a small prime square covers the next position is at most $H^{-\delta}$. The first-stage posterior remains in the formula. Evaluating it uniformly in $H$ requires information about how the survivor count and the endpoints vary with the small-prime phase.

## Gaussian fluctuations of the witness modulus

Let $\pi_H$ be the distribution of small-prime phases conditional on a run in the density model. In a phase with $m$ survivors, write $\mu_m=\sum_{p>W}b_p\log p$ with $b_p=(1+(p/y)^2)^{-1}$ as above. For $B(X,H)$ counting actual starts up to $X$, the following lower bound uses the exact phase-dependent centers:

```math
\frac{B(X,H)}{X\Delta_H}\ge
\mathbb E_{\pi_H}\Phi\!\left(
\frac{\log X-\log Q-2\mu_m}{\sqrt{(\pi^2/2-2)m}}
\right)-o(1),
```

where $\Phi$ is the standard normal distribution function. The error is uniform in $X$ as $H\to\infty$. The same bound holds for starts in any interval of length $X$ in the positive integers. This is a lower bound and concerns interior runs.

To prove the fluctuation formula, use the Bernoulli variables above and put $g_p=\log(p/y)$. The covariance matrix of the pair $(N,\sum Z_p g_p)$ divided by $m$ tends to

```math
\begin{pmatrix}1/2&1/2\\1/2&\pi^2/8\end{pmatrix}.
```

Indeed, for $|s|<1$ set $`J(s)=\int_0^\infty t^{s+2}(1+t^2)^{-2}\,dt`$. Integration by parts gives $J(s)=\pi(1+s)/(4\cos(\pi s/2))$. The three covariance entries are the prime sum limits $(2/\pi)J^{(j)}(0)$ for $j=0,1,2$. The contribution from $p\le W$ is negligible, and the integrals converge with any fixed power of $\log t$.

For the conditional limit, write $S=\sum_{p>W}(Z_p-b_p)g_p$. The numerator of $\mathbb E[e^{iuS/\sqrt m}\mid N=m]$ is

```math
\frac{1}{2\pi}\int_{-\pi}^{\pi}\prod_{p>W}
\mathbb E\exp\!\left(i(\theta+ug_p/\sqrt m)(Z_p-b_p)\right)\,d\theta .
```

For bounded $v=\theta\sqrt m$ and fixed $u$, centered Taylor expansion gives convergence to the bivariate Gaussian characteristic function with the displayed covariance. The summed third moments are $O(m)$ by the integrable weight $(1+t^2)^{-1}(1+|\log t|^3)$. For the full integral use the primes in $[y,2y]$, for which $g_p$ is bounded and $b_p(1-b_p)$ is bounded below. Their product bounds the modulus by $`\exp(-cm(\lvert\theta\rvert-C_u/\sqrt m)_+^2)`$ on $[-\pi,\pi]$. After rescaling, this gives an integrable majorant. Dividing the limiting integral by the one at $u=0$ yields a centered normal characteristic function of variance $\pi^2/8-1/2$. All bounds are uniform in the phase. Since $N=m$ on the conditioned event, $\sum (Z_p-b_p)\log p=S$. Thus the logarithm of the witness modulus $Q\prod_{p\in A}p^2$ has center $\log Q+2\mu_m$ and asymptotic variance $(\pi^2/2-2)m$ under the product weights on $m$-element sets. The uniform convergence of the distribution functions follows from continuity of the limit. The exact least-witness weights give the same limit, since the disjoint no-repetition weights differ in total mass from the product weights by $O(\log^{-2}H)$, and the least-witness weights lie between them and the product weights term by term.

For the finite lower bound keep only assignments with modulus $M\le X\exp(-H^{1/4})$ and primes at most $Y=H^4$. The cutoff at $Y$ loses an $o(1)$ proportion of the product weight uniformly in phase: the loss is at most $(e_{m-1}/e_m)\sum_{p>Y}p^{-2}\ll y^2/Y$. Counting each class in the interval gives $(1+o(1))X/M$ uniformly. A start counted by two retained injections has an unassigned prime at most $Y$ hitting an offset in the certificate's window. The augmented class still has modulus at most $M Y^2=o(X)$, so by a union bound, removing these starts costs at most $(1+o(1))X F_m m^2/(Qy^2)$ in the phase, by the residual-weight identity. The removal also works if a single retained assignment has an extra witness among primes at most $Y$. Thus the cost is a relative $O(\log^{-2}H)$ of the unrestricted phase weight. The Gaussian limit identifies the retained weight with the displayed distribution function, up to a uniform $o(1)$, since the rounding margin $H^{1/4}$ is $o(\sqrt m)$. Summing the phases and using the relative phase density formula proves the inequality.

The phase centers themselves can vary with the small-square pattern. The estimate resolves the fluctuations within each phase and leaves the distribution of those centers in the weighted average.

Run [the exact diagnostic](check_phase_density.py) to check the residual-weight identity and the unique-assignment bounds, including the endpoint conditions.
