# Full denominators at primes and near squares

Let $`G`$ be the set in [Erdős 291](README.md), $`G(X)`$ its counting function, and $`g`$ its [logarithmic density](log-density.md). The following are partial results on two ways to look for surviving indices.

## Comparing primes with all integers at the same cutoff

Write $`\Theta_G(X)=\sum_{\ell\le X,\ \ell\in G,\ \ell\ {\rm prime}}\log\ell`$. For every fixed $`\delta>0`$,
```math
|\Theta_G(X)-G(X)|\le \delta G(X)+O_\delta(X^{1-1/400}).
```
In particular, if only finitely many primes have full denominator, then $`G(X)\ll X^{1-1/400}`$. Conversely, along every sequence with $`G(X)/X^{1-1/400}\to\infty`$, the weighted count of prime examples is asymptotic to $`G(X)`$. The comparison alone gives no lower bound on either count. Shiu specifically mentioned prime powers immediately before his counting conjecture. [Shiu, p. 2](https://arxiv.org/pdf/1607.02863#page=2)

**Prime estimate.** Take $`\theta=1/6`$. Outside a set of measure $`O_\delta(X^{1-1/320})`$ in $`[X,2X]`$,
```math
\left|x^{-\theta}\sum_{x\lt m\le x+x^\theta}\Lambda(m)-1\right|\le\delta .
```
Here $`\Lambda`$ is the von Mangoldt function. To verify the stated saving, use Gafni and Tao's Definition 1.1 and Theorem 1.2. Their global bound is $`A(\sigma)\le30/13`$, including $`\sigma\le1/2`$ by their equation (1.4). In their calculation at the end of Section 3, the constraint $`A(\sigma)\ge (1-\theta)^{-1}-\epsilon`$ already forces $`\sigma\le23/24`$ at $`\theta=2/15+\Delta`$ for sufficiently small positive $`\Delta,\epsilon`$. Taking $`\theta=1/6`$ increases the threshold. On the restricted range their exponent satisfies
```math
(1-\theta)(1-\sigma)A(\sigma)+2\sigma-1
\le 1-\frac1{24}\left(2-\frac56\cdot\frac{30}{13}\right)
=1-\frac1{312}.
```
The weaker exponent $`1-1/320`$ absorbs the loss from the infimum defining the exceptional exponent. [Gafni and Tao, pp. 3–5 and 15–16](https://arxiv.org/pdf/2505.24017)

**Smoothing.** Set $`F(x)=1_G(\lfloor x\rfloor)`$. Integrate the normalized short prime sum above against $`F(x)`$ on $`[X,2X]`$. Its difference from $`\int_X^{2X}F(x)\,dx`$ is bounded by $`\delta\int_X^{2X}F(x)\,dx+O_\delta(X^{1-1/320}\log X)`$, since the normalized sum is everywhere $`O(\log X)`$.

In the reverse order of summation, replace $`F(x)`$ by $`F(m)`$. A discrepancy requires a change of the indicator in $`[x,x+x^\theta]`$. The [harmonic-root endpoint estimate](root-clusters.md) bounds the number of changes through $`3X`$ by $`O(X^{4/5})`$. Their left neighborhoods have total length $`O(X^{4/5+\theta})`$. The replacement thus costs $`O(X^{4/5+\theta}\log X)`$.

For each interior integer $`m`$ the integration interval is $`[a,m)`$ up to endpoints, with $`a+a^\theta=m`$. Its mass under $`x^{-\theta}\,dx`$ is between $`(a/m)^\theta`$ and one, hence is $`1+O(X^{\theta-1})`$. Truncation at either end of the dyadic block costs $`O(X^\theta\log X)`$, and higher prime powers cost $`O(\sqrt X\log^2 X)`$. This proves the comparison on a dyadic block. Summing these blocks through $`X`$ gives the stated bound since $`4/5+1/6=29/30`$. The same argument works for any indicator determined by the set of distinct cancellation primes.

**Harmonic consequence.** The series $`\sum_{n\in G}1/n`$ diverges if and only if $`\sum_{\ell\in G,\ \ell\ {\rm prime}}(\log\ell)/\ell`$ diverges. In the divergent case their partial sums through the same cutoff are asymptotic. Partial summation of the comparison gives a difference bounded by $`\delta\sum_{n\le X,\ n\in G}1/n+O_\delta(1)`$, since $`\int_1^\infty t^{-1-1/400}\,dt`$ converges. Fixing $`\delta<1`$ proves the equivalence, and then sending $`\delta`$ to zero gives the ratio. Thus divergent reciprocal mass of full denominators would already force infinitely many prime examples even if $`g=0`$.

## Square-root neighborhoods

For every fixed $`C>0`$, the set of integers $`n`$ for which $`1_G`$ takes both values within $`[n-C\sqrt n,n+C\sqrt n]`$ has logarithmic density zero. Consequently every integer sequence $`N_m=m^2+O(m)`$ with eventually positive terms satisfies
```math
\lim_{M\to\infty}\frac1{\log M}\sum_{\substack{m\le M\\N_m\in G}}\frac1m=g .
```

**Proof.** With only finitely many prime bases, an endpoint in a square-root neighborhood has logarithmic density zero. For a fixed digit the endpoints $`v`$ grow geometrically, and the reciprocal mass of integer centers within $`O_C(\sqrt v)`$ of each is $`O_C(v^{-1/2})`$. Thus their total reciprocal mass is finite.

If $`\sum_p b_p`$ diverges, a neighborhood containing any member of $`G`$ meets the good set for every finite prime cutoff. Away from that cutoff's exceptional endpoints the center itself is good for the cutoff. The upper logarithmic density is therefore bounded by the good density for each cutoff, which [tends to zero](log-density.md).

If $`\sum_p b_p`$ converges, take a cancellation cell $`[u,u+w)`$ with $`w=p^e`$, $`u=dw`$, $`1\le d\lt p`$, $`e\ge1`$. We have $`\sqrt{u+w}\le w`$. Every sufficiently large integer center whose square-root neighborhood meets the cell belongs to $`[u-O_C(\sqrt u),u+w+O_C(\sqrt u)]`$ and is comparable to $`u`$. Its enlarged cell therefore has reciprocal mass $`O_C(w/u)=O_C(\log(1+1/d))`$. For centers through $`X`$ only cells starting below $`2X`$ occur, apart from bounded initial values. For a fixed prime there are at most $`\lfloor\log(2X)/\log p\rfloor`$ eligible exponents. Summing over all its digits, the enlarged cells cost $`O_C(b_p\log(2X))`$. A change in the full equality indicator requires either a finite-cutoff endpoint nearby or some omitted prime's cell nearby. Divide by $`\log X`$ and send the cutoff to infinity to prove the assertion.

To obtain the square statement, partition the integers into $`[m^2,(m+1)^2)`$. When any value on a block differs from $`1_G(N_m)`$, every point of the block has a mixed neighborhood for a sufficiently large fixed $`C`$. The blocks where this happens have total reciprocal mass $`o(\log M)`$ through $`M^2`$. Each full block has mass $`2/m+O(m^{-2})`$, proving the identity.

This leaves two possibilities for the square search. A positive $`g`$ yields a positive logarithmic proportion of square examples and entire square-root neighborhoods of full denominators. At $`g=0`$, the square subsequence also has logarithmic density zero and may still contain infinitely many examples. The prime comparison detects examples of polynomially large aggregate mass, and also leaves the sparse case open.

## Reciprocal mass near the ends of good runs

There are $`O(\sqrt X)`$ changes of the full-equality indicator in $`[X,2X]`$, even without a root-count estimate. A maximal run of cancellation starting at an index $`s\in[X,2X]`$ contains an entire bad cell starting there. A cell $`[dp^e,(d+1)p^e)`$ has width $`p^e`$ and $`d<p\le p^e`$, so its width exceeds $`\sqrt s`$. Two successive starts of bad runs are therefore separated by at least $`\sqrt X`$. There is at most one additional run meeting the left edge. This proves the count. It applies to the full-equality indicator; changes between two different nonempty sets of cancellation primes need the separate bound used above.

Consequently, for every fixed $`\epsilon>0`$, the integers within $`\sqrt n/(\log n)^{1+\epsilon}`$ of a change of the full-equality indicator have **finite total reciprocal mass**. Indeed, on $`[X,2X]`$ one may count changes in $`[X/2,3X]`$ and enlarge each by $`O(\sqrt X/(\log X)^{1+\epsilon})`$ integers on either side. Their reciprocal mass is $`O((\log X)^{-1-\epsilon})`$, summable over dyadic $`X`$. Thus if $`\sum_{n\in G}1/n`$ diverges, all but a finite amount of this mass belongs to centers of entire full-denominator intervals of the indicated radius, including when $`g=0`$. An infinite sequence of isolated or short good runs could still have a convergent reciprocal sum.
