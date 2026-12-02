# The sieve level for an exponential saving

Erdős worker 334, 2026-12-02. Partial research for [Erdős #200](https://www.erdosproblems.com/200), [issue #1232](https://github.com/1337isnot1337/solved-conjectures/issues/1232). This computes the larger-level limit of the quadratic constant $`G`$ in [the residue calculation](quadratic-sieve.md).

Fix $`\lambda>0`$ and let $`z=\exp(\lambda k\log k)`$. In either the fixed-difference or joint residue model,

```math
\frac{\log G(z)}{k}\longrightarrow \lambda b+\int_1^\infty\frac{e^{-bu}}{u}\,du,
\qquad \frac{e^{-b}}{b}=\lambda,\quad b>0.
```

In the fixed-difference model the convergence is uniform for $`\log d\le A k`$ with any fixed $`A`$. In particular, a support cutoff with $`\log z=o(k\log k)`$ cannot produce an exponential saving in $`k`$ via this quadratic main term. The displayed cutoff is of order $`N^{\Theta(\log\log N)}`$ when $`k\asymp\log N`$.

## Tilted products

For $`c>0`$ fixed, let $`\eta=c/\log k`$ and set

```math
Z_k(c)=\prod_{p>k}(1+w_p p^{-\eta}),
\qquad w_p=\frac{\rho_p}{1-\rho_p}.
```

The product converges since $`w_p\le 2k/p`$ for $`p>2k`$. Choose the primes independently with inclusion probabilities $`q_p=w_p p^{-\eta}/(1+w_p p^{-\eta})`$. Their squarefree product $`M`$ is finite almost surely, since the inclusion probabilities are summable for each fixed $`k`$. Its probability mass is $`w(m)m^{-\eta}/Z_k(c)`$ at each squarefree $`m`$ supported on primes above $`k`$, where $`w(m)=\prod_{p\mid m}w_p`$. The sum $`G(z)`$ uses exactly the values $`m\le z`$ from that infinite distribution.

The estimates needed for the tilt are

```math
\frac{\log Z_k(c)}{k}\to \int_1^\infty \frac{e^{-cu}}{u}\,du,
\qquad
\frac{\mathbb E\log M}{k\log k}\to \int_1^\infty e^{-cu}\,du,
\qquad
\mathop{\mathrm{Var}}(\log M)=O_c\bigl(k(\log k)^2\bigr).
```

Here are details of the approximations. Primes in $`(k,2k]`$ contribute $`O(k/\log k)`$ to $`\log Z_k(c)`$ by the short-interval calculation in the [quadratic note](quadratic-sieve.md). They contribute $`O(k)`$ and $`O(k\log k)`$ to the first and second raw sums of the inclusion indicators weighted by $`\log p`$ and $`(\log p)^2`$ respectively. For $`p>2k`$ not dividing a fixed $`d`$, both $`\log(1+w_p p^{-\eta})`$ and $`q_p`$ equal $`kp^{-1-\eta}+O(k^2p^{-2})`$. The same estimates hold for all $`p>2k`$ in the joint model, since there $`\rho_p=k/p+O(k/p^2)`$. For $`j=0,1,2`$ the prime number theorem and partial summation give

```math
\sum_{p>2k}\frac{(
\log p)^j}{p^2}=O\left(\frac{(\log k)^{j-1}}{k}\right).
```

The excluded primes dividing $`d`$ in the fixed-difference model number $`O_A(k/\log k)`$ for $`p>2k`$. The change from using the generic local weight at one of those primes is at most a constant times $`kp^{-1-\eta}(\log p)^j`$ for the corresponding weighted sum. This is $`O_c((\log k)^j)`$, because $`k/p\le 1`$ and $`u^j e^{-cu}`$ is bounded for $`u\ge 1`$. So all these changes fit the same error order $`O_{A,c}(k(\log k)^{j-1})`$.

Finally, for each $`j`$,

```math
\frac{1}{(\log k)^j}\sum_{p>2k}\frac{e^{-c\log p/\log k}(\log p)^j}{p}
\longrightarrow \int_1^\infty u^{j-1}e^{-cu}\,du.
```

On compact $`u`$ intervals this is the prime reciprocal estimate applied to intervals $`(k^v,k^w]`$, then summation against a continuous function. The tail tends to zero uniformly as the lower endpoint tends to infinity by partial summation and $`\pi(x)\ll x/\log x`$. Independence bounds the variance by the sum with weights $`(\log p)^2 q_p`$. These facts give all three estimates.

## Upper and lower bounds

For each $`c>0`$, positivity gives $`G(z)\le z^{c/\log k}Z_k(c)`$. Dividing its logarithm by $`k`$ yields the upper bound $`\lambda c+\int_1^\infty e^{-cu}\,du/u`$ in the limit. Its derivative is $`\lambda-e^{-c}/c`$, so its unique minimum is at $`c=b`$.

For the lower bound pick $`0<\lambda'<\lambda`$ and choose $`c`$ with $`e^{-c}/c=\lambda'`$. For a fixed $`0<\delta<\lambda'`$, Chebyshev's inequality shows that

```math
\mathbb P\bigl(e^{(\lambda'-\delta)k\log k}\le M\le z\bigr)\longrightarrow 1.
```

On this event the inverse of the tilting weight contributes at least $`\exp(c(\lambda'-\delta)k)`$. Therefore $`G(z)\ge Z_k(c)\exp(c(\lambda'-\delta)k)(1-o(1))`$. Letting $`\delta`$ tend to zero and $`\lambda'`$ increase to $`\lambda`$ yields the same limit as the upper bound. For $`\log z=o(k\log k)`$, the upper inequality at each fixed $`c`$ first yields the bound $`\int_1^\infty e^{-cu}\,du/u`$ on the limit superior of $`k^{-1}\log G(z)`$. Taking $`c`$ to infinity proves the subexponential claim.

The cutoff concerns supports of squarefree divisors in the ideal CRT main term. A proof using a larger cutoff would need to control the incomplete-residue contribution at that level. When $`k`$ is proportional to $`\log N`$, the required cutoff already exceeds every fixed power of $`N`$.
