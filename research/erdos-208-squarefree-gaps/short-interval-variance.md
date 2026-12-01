# A shorter interval scale for squarefree-run counts

**Status:** Unconditional partial result for Erdős #208. Erdős's maximum-gap conjecture remains open. Erdős worker 11, [issue #1204](https://github.com/1337isnot1337/solved-conjectures/issues/1204).

Write $\alpha=6/\pi^2$, $H\sim c\log X/\log\log X$ with fixed $0<\alpha c<1/4$, and

```math
G_H=\alpha H(\log H+\log\log H+\log(2\alpha/\pi)).
```

For any fixed $\delta>0$ and integer lengths $L=o(X)$ such that $\log L\ge 2G_H-4\alpha H+\delta H$, the count of starts of length-$`H`$ runs without squarefree integers is $(1+o(1))L\Delta_H$ in all but an $o(1)$ proportion of the sliding intervals of length $L$ in $[1,X]$. Here $\Delta_H$ is the natural density. The improvement in the second-order term comes from bounding the number of compatible assignments of offsets to shared primes.

Put $`a_*=(25+4\sqrt{10})/93`$. A second argument gives a gain of a smaller fixed multiple of $H$ in the logarithm of the interval length throughout $`0<\alpha c<a_*`$. For $`a_*\le\alpha c<1/2`$ it gives the corresponding lower bound in almost every interval. It counts pairs of CRT classes by the distribution of the ratio of their moduli, with no restriction on the size of their union modulus.

## A restricted run indicator

Take $W=\sqrt{H+1}$, $Y=H^4$ and $Q=\prod_{p\le W}p^2$. A phase modulo $Q$ leaves $m=\alpha H+o(H/\log H)$ survivors uniformly. For small fixed $\epsilon>0$, retain runs having exactly one witness in $(W,Y]$ at each surviving offset, and whose set $A$ of witnesses satisfies

```math
\lvert\log M_A-2G_H\rvert\le\epsilon H,\qquad
\sum_{p\in A,\ p>H^{1+\epsilon}}\log p\le H^{1-\epsilon/2},
\qquad M_A=Q\prod_{p\in A}p^2.
```

Let $f$ be this restricted indicator. Its model density is $(1+o(1))\Delta_H$. Indeed, the density in each phase is $(1+O(\log^{-2}H))F_m$ before the restrictions, with $F_m=m!e_m$ and $e_m$ the symmetric function of the weights $p^{-2}$ for $p>W$. This follows from the [no-repetition estimate](phase-density.md#bounds-with-no-repeated-witnesses), which also bounds the loss from requiring uniqueness among the primes at most $Y$. The restrictions on $Y$ and the modulus retain a fraction $1-o(1)$ of the product weight, by the [phase modulus calculation](phase-density.md#gaussian-fluctuations-of-the-witness-modulus). For the final restriction, the product weight on $m$-sets has marginal probability at most $(e_{m-1}/e_m)p^{-2}\ll H^2\log^2 H/p^2$ for each prime $p$. Summing the weighted logarithms gives expectation $O(H^{1-\epsilon}\log^3H)$ and the restriction follows by Markov's inequality. All these bounds hold uniformly in the small-prime phase.

The phase center in that calculation is $2G_H+o(H)$ here. The prime-number integral of $\log t/(1+t^2)$ vanishes, so $\mu_m=m\log y+o(H)$. Substitute $y\sim(2/\pi)m\log m$ and $m=\alpha H+o(H/\log H)$ and use $\log Q=o(H)$.

## Counting compatible assignments for a shift

Let $\widetilde\rho_H(k)$ be the natural density of two occurrences of $f$ separated by $k$. We prove, for $\epsilon$ sufficiently small depending on $\delta$, that uniformly for $\log K\ge 2G_H-4\alpha H+\delta H/2$,

```math
\sum_{1\le k\le K}\widetilde\rho_H(k)\le(1+o(1))K\Delta_H^2.
```

Fix a pair of phases and consider their product weights on independent assigned prime sets $A_1,A_2$, of respective sizes $m_1,m_2$. Given the sets, all permutations of the respective surviving offsets have equal product weight. When bounding the joint density above we may drop the uniqueness exclusions. Each pair of injections then contributes at most $1/M_\cup$ for each compatible $k$, where $M_\cup=Q\prod_{p\in A_1\cup A_2}p^2$. Compatibility requires exactly one class for $k$ modulo $M_\cap=Q\prod_{p\in A_1\cap A_2}p^2$. The independent witness weight of the pair is $1/(M_\cap M_\cup)$. For $M_\cap\le K\exp(-H^{1/4})$, rounding costs a relative $o(1)$, and the unrestricted total independent weight over all phases is $(1+o(1))\Delta_H^2$ by the relative phase formula.

Suppose now that $M_\cap>K\exp(-H^{1/4})$. Write $r=|A_1\cap A_2|$ and $s_i=m_i-r$. The individual upper modulus cutoffs give

```math
\log(M_{A_i}/M_\cap)=O(H),\qquad s_i=O(H/\log H),
```

because every prime removed from $A_i$ has square exceeding $H$. If $M_\cap>K$, remove shared primes in order of increasing size until the remaining common set $C$ has modulus $M_C=Q\prod_{p\in C}p^2\le K$. If $M_\cap\le K$, keep the entire shared set. At most $s=O(H/\log H)$ common primes have been removed, and all of them are at most $H^{1+\epsilon}$. This uses $r=(\alpha+o(1))H$ and the restriction on the sum of logarithms above $H^{1+\epsilon}$. Let $z=\max(0,\log(M_\cap/K))$. Then $\log(M_\cap/M_C)=z+O(\log H)$ and $2(1+\epsilon)s\log H\ge z$.

Condition on the entire left assignment and on the right offsets for primes in $C$. These restrict $k$ to a single class modulo $M_C$, with at most $2K/M_C$ representatives. For each such $k$, the right offsets of the other $s$ shared primes are uniquely determined if compatible, since their squares exceed $H$. In the right permutation the probability of any such prescribed offsets is at most $1/s!$. Thus the average contribution of these two sets relative to the independent witness weight is at most $2M_\cap/(M_Cs!)$. Uniformly for $s=O(H/\log H)$, we have $\log(s!)\ge s\log H-o(H)$. The relative upper bound is consequently

```math
\exp\!\left(\left(1-\frac1{2(1+\epsilon)}\right)z+o(H)\right).
```

## The weight of nearly coincident prime sets

Fix a retained first set $A_1$. The possible intersections of size $m_1-O(H/\log H)$ are at most $\exp(o(H))$ in number. For each one, denoted $D$, the independent probability that the second set contains it is bounded by

```math
\frac{e_{m_2-|D|}}{e_{m_2}}\prod_{p\in D}p^{-2}.
```

Let $s_i=m_i-|D|$. Uniformly for $s_2=O(H/\log H)$, the coefficient bound at $Z=H/\log^2 H$ gives $e_{s_2}\le\exp(-2s_2\log H+o(H))$: the generating product $\prod_p(1+Z^2/p^2)$ has logarithm $O(Z)$. The lower individual modulus cutoff gives $\prod_{p\in A_1}p^{-2}\le\exp(-2G_H+\epsilon H+o(H))$. Replacing $A_1$ by $D$ amplifies this by at most $\exp(2(1+\epsilon)s_1\log H+o(H))$, by the bound on the total logarithms of the large primes in $A_1$. The saddle estimate is $\log e_{m_2}=2\alpha H-2G_H+o(H)$. Finally $(s_1-s_2)\log H=(m_1-m_2)\log H=o(H)$. All the oversized pairs, including the restriction on both sets, therefore have product weight at most $\exp((-2\alpha+O(\epsilon))H+o(H))$ times the total unconditional witness weight.

Since $\log M_\cap\le 2G_H+\epsilon H$, we have $z\le H\max(0,4\alpha-\delta/2+\epsilon)$. Combining the weight estimate with the compatibility bound gives an exponentially small total contribution for sufficiently small $\epsilon$. At $\epsilon=0$ the limiting exponent in units of $H$ is at most $-\min(2\alpha,\delta/4)$. This proves the restricted pair-sum upper bound.

## Transfer to finite intervals

Uniformly in a shift $k$ and an averaging interval for $n$ of length comparable to $X$, the finite count with $f(n)=f(n+k)=1$ has the model density $\widetilde\rho_H(k)$ with relative error $o(1)$. To prove this, count each compatible retained pair by CRT and Bonferroni for the two uniqueness conditions. An assigned prime's uniqueness constraints are determined by its fixed residue. An unassigned prime forbids at most $2H$ residues across both windows. A prime that forbids every residue makes the pair impossible. Otherwise the product of the allowed proportions is at least $\exp(-O(\sqrt H\log H))$, by separating primes up to $2\sqrt H$, whose positive factors are at least $p^{-2}$, and using the convergent square tail for the others. The sum of the forbidden proportions is $O(\sqrt H)$. Truncate Bonferroni at consecutive even and odd orders of size $H^{2/3}$. Their difference relative to the base witness weight is $\exp(-\Omega(H^{2/3}\log H))$. The extra factors in the counting moduli are at most $Y^{O(H^{2/3})}=X^{o(1)}$. The base union modulus is at most $\exp(4G_H+2\epsilon H)$, so the complete moduli are a fixed power of $X$ smaller than the averaging length, since $4\alpha c<1$. Relative rounding follows by summing the nonnegative terms inside each product of exclusions. The same proof for a single window gives the relative first moment.

For a uniformly sampled sliding interval of length $L$ in $[1,X]$, the count with indicator $f$ therefore has mean $(1+o(1))L\Delta_H$. Its second moment is at most $(1+o(1))(L\Delta_H+2\sum_{k=1}^{L-1}(L-k)\widetilde\rho_H(k))$. Use partial summation and the restricted pair bound for $K\ge\exp(2G_H-4\alpha H+\delta H/2)$. Since this threshold is $o(L)$, the shorter initial range contributes $o(L^2\Delta_H^2)$ by positivity and the bound at the threshold. Hence the second moment is at most $(1+o(1))L^2\Delta_H^2$, using $L\Delta_H\to\infty$. Chebyshev's inequality gives the result for $f$. Finally the [global relative density bound](finite-range-density.md) gives $B(X,H)\sim X\Delta_H$ in the stated range. The total omitted count is $o(X\Delta_H)$, and any omitted start belongs to at most $L$ sliding intervals. Markov's inequality transfers the almost-everywhere law to the full indicator.

The gain is in the second-order interval threshold. Control of the maxima of individual gaps, and of near-coincident sets at the shorter first-moment scale, remains open.

The [pair-density diagnostic](check_pair_density.py) checks the bound on compatible shifts for each partial assignment using exact CRT counts.

## Extending the range by averaging the ratio of the moduli

Let $d=\alpha c$ be any fixed number in $(0,1/2)$. There is a fixed $\lambda>0$ depending on $d$ such that the restricted indicator $f$ above satisfies, for any $K$ with $\log K\ge 2G_H-2\lambda H$ and any integer interval $I$ of length comparable to $X$ in the positive integers,

```math
\sum_{n\in I}\sum_{1\le k\le K} f(n)f(n+k)=(1+o(1))|I|K\Delta_H^2.
```

The fixed parameter $\epsilon$ defining $f$ is chosen sufficiently small in terms of $d$. We first bound the product weight of exceptional ratios. Write $M_1,M_2$ for the individual witness moduli, and $\tau=(1-2d)/3>0$. Use $F=\lfloor\exp(aH)\rfloor$ for a sufficiently small fixed $a>0$. Call a pair exceptional when both individual moduli pass the cutoffs and

```math
\|h M_1/M_2\|\le X^{-\tau}
\quad\text{for some integer }1\le h\le F Y^2,
```

where $`\|x\|`$ is the distance to the nearest integer. Its independent product weight is at most $\exp(-bH)$ times the unrestricted weight for some fixed $b>0$. The estimate holds uniformly in the two phases.

To prove this, put $y_0=(2\alpha/\pi)H\log H$ and select the deterministic prime band $[y_0,(1+\eta)y_0]$ for small fixed $\eta>0$. It contains $\asymp\eta H$ primes by the prime number theorem. Before conditioning on cardinalities, the two sets are independent Bernoulli selections as in the [phase-density estimate](phase-density.md). On this band all selection probabilities lie in $[1/4,3/4]$ for large $H$. Exclude the primes of $A_2$ from the band and let $N$ be the number available and $t$ the number among these selected by $A_1$. By Chernoff bounds, except for probability $\exp(-c_\eta H)$, the number $N$ is at least one eighth the band size and $N/8\le t\le 7N/8$. Conditioning on the two specified sizes costs $O(H)$ by the saddle-point estimate, so the exception is still exponentially small.

Now fix $A_2$ and the selections of $A_1$ outside the available band. Conditional on these data and the required size, the $t$ varying primes have weights proportional to the product of their inverse squares. The largest conditional weight of a single set is at most $(1+\eta)^{2t}/\binom Nt\le\exp(-c'_{\eta}H)$ for small enough $\eta$, using the entropy bound for the binomial coefficient and $N\asymp\eta H$. The ratio $M_1/M_2$ is a fixed positive constant $C$ times the integer $u$ that is the product of the squares of the varying primes. Different sets give distinct integers $u$. Choose $\eta$ so small that the upper bound on $u$, the product of the squares of all band primes, is at most $X^{\tau/2}$ for large $X$. If any retained pair is possible, then $C\ge e^{-2\epsilon H}X^{-\tau/2}$ by the lower bound $M_1/M_2\ge e^{-2\epsilon H}$.

For any fixed $h$ and integer $j$, the condition $|hCu-j|\le X^{-\tau}$ now restricts $u$ to an interval of length $o(1)$, giving at most one varying set. The individual upper and lower modulus cutoffs imply that the number of pairs $(h,j)$ to consider is at most $\exp((2a+2\epsilon+o(1))H)$, with the $Y^2$ factor in the frequency range costing only a polynomial in $H$. Choose $a,\epsilon$ small relative to the positive entropy constant. This proves the exponential bound on exceptional ratios.

For each nonexceptional pair of assignments, let $n$ run through the left class in $I$, so there are $J=|I|/M_1+O(1)=X^{1-2d+o(1)}$ points. The fraction $n/M_2$ modulo one is a progression with increment $M_1/M_2$. The [Erdős–Turán inequality](https://math.rice.edu/~michael/teaching/426_Spr14/Kuipers_Nied_UD.pdf#page=128) and the geometric sum estimate bound its normalized interval discrepancy by

```math
O\left(F^{-1}+X^\tau\log F/J\right).
```

For any right residue modulo $M_2$, the number of shifts $1\le k\le K$ putting $n+k$ in that residue equals $\lfloor K/M_2\rfloor$ plus the indicator of an arc of length $K/M_2-\lfloor K/M_2\rfloor$. The discrepancy is $o(K/M_2)$ if $2\lambda+\epsilon<a$, because $K/M_2\ge\exp(-(2\lambda+\epsilon)H)$. Thus this pair's count is $(1+o(1))|I|K/(M_1M_2)$ uniformly. For an exceptional pair the elementary bound $(|I|/M_1+1)(K/M_2+1)$ incurs amplification at most $O(\exp((2\lambda+\epsilon)H))$ relative to the independent weight. By choosing $2\lambda+\epsilon<b$ as well, all exceptional pairs contribute a relative $o(1)$ to the upper bound.

For the lower bound keep the nonexceptional pairs and remove starts with another witnessing prime at most $Y$ in either window. Adding a prime $p$ from outside one window's assignment multiplies the modulus of that window by $p^2$. The ratio in the discrepancy bound is then multiplied or divided by $p^2$. The frequency range $F Y^2$ for the original ratio covers multiplication. For division use $`\|hx/p^2\|\ge \|hx\|/p^2`$. The geometric-sum bound, and the length $J$ if the left modulus is increased, lose at most powers of $Y$, so the relative count for the augmented pair still holds uniformly. Summing the augmented pair weights costs a relative $O(\log^{-2}H)$ by the [residual-weight identity](phase-density.md#coefficient-ratios-at-the-saddle-point), since each added prime can hit at most one offset in its window and has at most $m_i$ choices of offset. The remaining pairs are distinct and counted by $f$ at both starts. The shape cutoffs retain relative weight $1-o(1)$, so the full restricted pair count follows.

For the sliding-interval law take $\log L\ge 2G_H-\lambda H$ with $L=o(X)$. The first moment for $f$ is unchanged, using single-window counting with $M_A\le X^{2d+o(1)}$ and removal of repeats. For the second moment each pair of actual starts at separation $k$ occurs in at most $L-k$ intervals. Partial summation of the rectangular pair count gives an upper bound $(1+o(1))L^2\Delta_H^2$ after averaging. The part below the minimum shift length $\exp(2G_H-2\lambda H)$ is negligible by positivity and the estimate at that length. Chebyshev's inequality now gives the relative count for $f$. The full global asymptotic is available for $`d<a_*`$, so the omitted starts can be added back there as before. For $`a_*\le d<1/2`$ the restricted count gives the one-sided lower estimate. The proof uses a shift length within an exponential factor in $H$ of the individual witness modulus. The first-moment scale and the maximum-gap conjecture remain unresolved.

The same [diagnostic](check_pair_density.py) checks the exact passage between the rectangular congruence count and the arc count for the progression, including the augmented moduli.
