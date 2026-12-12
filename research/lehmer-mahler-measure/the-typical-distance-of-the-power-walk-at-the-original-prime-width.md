# The typical distance of the power walk at the original prime width

At every prime put $`n=\lfloor\log_2p\rfloor`$. At a multiplier $`y\in\mathbb F_p^\times`$ use the word distance with signed generators $`\pm y^j`$, $`0\le j<n`$, allowing repetition. The walk starts at zero and at each of $`n`$ steps either holds, with probability one half, or chooses a uniformly random signed generator. Let $`D`$ be its final distance. Define $`r_*`$ by

```math
 F(r_*)=\ln 2,\qquad F(r)=\mathop{\mathrm{arsinh}}r+r\mathop{\mathrm{arsinh}}(1/r).
```

Then $`r_*=0.2140287126\ldots`$. For every fixed $`\epsilon>0`$ there is $`c_\epsilon>0`$ such that at every sufficiently large prime, all but $`O_\epsilon(p^{1-c_\epsilon})`$ multipliers satisfy

```math
 \left|\mathbb E_yD/n-r_*\right|<\epsilon,
 \qquad \Pr_y(|D/n-r_*|>2\epsilon)\le 2e^{-c_\epsilon n}.
```

The same exception count applies among multipliers of order greater than $`p^{1/3}`$, a set of size $`p-O(p^{2/3})`$ by summing the degrees of $`T^j-1`$. For Lehmer, the remaining finite-group target is a fixed positive exponent in the binary support bound at **every** eligible multiplier on a set of primes of relative natural density one. [Finite-field criterion and quantifiers](https://github.com/1337isnot1337/solved-conjectures/pull/1319)

## Root counting and the lower bound

For $`z\in\mathbb Z^n`$ write $`z(y)=\sum_{j<n}z_jy^j`$. Independently at each site take a difference of two Poisson counts of mean $`\tau/2`$. Denote its law on the integers by $`Q_\tau`$, and write $`f(\tau)=\mathbb E_{Q_\tau}|z|`$. The full coefficient vector $`Z`$ is a signed nonholding walk with Poisson number of steps of mean $`\tau n`$. It concentrates exponentially at each fixed linear tolerance around $`\|Z\|_1=n f(\tau)`$, by independence and the exponential moments of $`|z|`$. At $`\tau=1/2`$ coupling to the original walk changes distance by at most the absolute difference between independent $`\mathrm{Pois}(n/2)`$ and $`\mathrm{Bin}(n,1/2)`$ clocks on the same signed jump sequence. The absolute difference exceeds $`\eta n`$ with probability $`O_\eta(e^{-c_\eta n})`$ and has expectation $`O(\sqrt n)`$.

The integral $`\ell^1`$ ball of radius $`un`$ contains at most $`e^{nF(u)}`$ vectors, by weighting each vector by $`s^{\|z\|_1}`$ and minimizing $`s^{-un}[(1+s)/(1-s)]^n`$ over $`0<s<1`$. For any fixed $`z`$ with $`un<\|z\|_1\le Cn`$ and each vector $`w`$ of norm at most $`un`$, $`z-w`$ is a nonzero polynomial modulo $`p`$ at large $`p`$. It vanishes at at most $`n-1`$ multipliers. Therefore, averaged over uniform $`y`$, the probability that $`\|Z\|_1>un`$ but $`d_y(0,Z(y))\le un`$ is at most

```math
 \frac{(n-1)e^{nF(u)}}{p-1}+\Pr(\|Z\|_1>Cn).
```

For any fixed $`u<\min(r_*,f(\tau))`$ this is exponentially small for sufficiently large fixed $`C`$, as is the chance of $`\|Z\|_1\le un`$. Markov's inequality gives an exponentially small conditional probability outside a power-saving exceptional set of multipliers. When $`f(\tau)<r_*`$ one may instead take $`f(\tau)<u<r_*`$ and use the same root count over all $`z\ne w`$ with $`\|z\|_1\le un`$. The distance then agrees exactly with the freely cancelled length $`\|Z\|_1`$ with exponentially high probability outside a power-saving exceptional set.

## A positive bound in every eligible multiplicative order

There is also an absolute count on the lower side which can be used even within a single order. For the original fixed half-lazy clock, for each $`\eta>0`$ and every integer $`0\le R\le (f(1/2)-\eta)n`$,

```math
 \#\{y:\mathbb E_yD\le R\}\le (1+o_\eta(1))(R+1)(n-1)
                    |B_{\mathbb Z^n}(R)|.
```

If the mean is at most $`R`$, then $`\Pr_y(D\le R)\ge1/(R+1)`$ by Markov applied at $`R+1`$. The original freely cancelled length exceeds $`R`$ except with probability $`O_\eta(e^{-c_\eta n})`$ by the same clock coupling. Its coefficient vector always has norm at most $`n`$. Summing the resulting probabilities of having a strictly shorter representative over all multipliers costs at most $`(n-1)|B_{\mathbb Z^n}(R)|`$ by counting the roots for each competitor. Rearrangement proves the estimate with the stated uniform error.

Put $`r_{1/3}=F^{-1}((\ln 2)/3)`$. For each fixed $`0<u<r_{1/3}`$ the estimate shows that in **every** exact order $`q>p^{1/3}`$ dividing $`p-1`$, the fraction of its generators with mean distance at most $`un`$ is at most $`p^{-c_u}`$ at every sufficiently large prime. Indeed, apply the count at $`R=\lceil un\rceil`$ and divide by $`\varphi(q)\ge q^{1-o(1)}`$. This elementary uniform lower bound follows from $`q/\varphi(q)\le2^{\omega(q)}`$ and $`q\ge(\omega(q)+1)!`$, where $`\omega(q)`$ counts the distinct prime factors. The same comparison at any fixed order exponent $`\gamma\in(0,1]`$ gives every lower speed below $`F^{-1}(\gamma\ln2)`$ in all orders $`q\ge p^\gamma`$. For orders of size $`p^{1-o(1)}`$, the original half-lazy distance divided by $`n`$ converges to $`r_*`$ in the sense of the first display of probabilities, since the absolute upper-side exception count can also be divided by $`\varphi(q)=p^{1-o(1)}`$.

For binary support itself one gets a larger exponent directly. Write $`K_y`$ for the number of ordinary binary sums and $`C_y`$ for the collision probability of two independent fair binary words. The equal-word contribution to $`C_y`$ is $`2^{-n}`$. Each distinct pair contributes at most once per root and has at most $`n-1`$ roots, so $`\sum_y(C_y-2^{-n})\le n-1`$. Since $`C_y\ge1/K_y`$, the number of marks with $`K_y\le p^\kappa`$ is at most $`(n-1)/(p^{-\kappa}-2^{-n})`$ for fixed $`\kappa<1`$ and large $`p`$. Consequently, in every order $`q>p^{1/3}`$ all but a power-saving fraction of its generators have $`K_y>p^\kappa`$ for each fixed $`\kappa<1/3`$. This count and the distance count both permit exceptional generators in each order.

## Two concentrated coefficient laws

For any probability law $`\sigma`$ on integer vectors of norm at most $`Cn`$, let $`\sigma_y`$ be its image under evaluation. Counting roots of all differences gives

```math
 \mathbb E_y\|\sigma_y\|_2^2\le \|\sigma\|_2^2+(n-1)/(p-1).
```

Here every norm on a probability mass function uses counting measure. If the largest coefficient-vector probability is $`\le e^{-n(\ln2+b)}`$ for fixed $`b>0`$, the right side is $`O(n/p)`$. For any fixed $`a>0`$, all but $`O(np e^{-an})`$ marks have $`\|\sigma_y\|_2^2\le e^{an}/p`$.

Suppose the Shannon entropy in nats satisfies $`H(Q_{\tau/2})>\ln2`$. Take two independent coefficient vectors with this one-site law. In each vector condition on norm at most $`Cn`$ and information content greater than $`n(\ln2+2b)`$, for small fixed $`b>0`$. The excluded probability is $`O(e^{-c n})`$ for some $`c>0`$ depending on the margin. For the lower information tail apply the exponential Markov bound to the sum of independent copies of $`-\ln Q_{\tau/2}(z)`$ using a negative parameter sufficiently near zero. The right derivative at zero of the log moment for $`\ln Q_{\tau/2}(z)`$ is $`-H(Q_{\tau/2})`$. Choose $`C`$ sufficiently large for the norm tail. The conditional law $`\sigma`$ has largest atom at most $`e^{-n(\ln2+b)}`$ for all large $`n`$.

Write $`\mu_y=\sigma_y*\check\sigma_y`$ for the evaluated difference of these two conditioned vectors. Its Fourier transform is nonnegative and its peak is $`\|\sigma_y\|_2^2`$, by Cauchy–Schwarz. The unconditioned difference is exactly the Poisson walk at clock $`\tau n`$. The two laws are within $`O(e^{-cn})`$ in total variation uniformly in $`y`$.

Now fix $`u>r_*`$ and choose $`r\in(r_*,u)`$. Independently in each coordinate take the symmetric geometric law $`q(j)=(1-s)s^{|j|}/(1+s)`$ with $`s=r/(1+\sqrt{1+r^2})`$. This law has mean absolute value $`r`$, entropy $`F(r)>\ln 2`$, and Fourier transform $`(1-s)^2/(1-2s\cos\theta+s^2)>0`$. Thus the evaluated unconditioned product law $`\nu_y`$ also has nonnegative Fourier transform. Retain only words of norm at most $`un`$ and information content greater than $`n(\ln2+2b')`$, with small $`b'>0`$. The excluded probability is $`O(e^{-c'n})`$ by the two Chernoff bounds, and the retained conditional law $`\nu_y^T`$ again satisfies $`\|\nu_y^T\|_2^2\le e^{an}/p`$ outside $`O(np e^{-an})`$ marks, by applying the root count to the input law before evaluation.

## From a positive Fourier sum to the word distance

Parseval's identity and the trivial character give $`\langle\mu_y,\nu_y\rangle\ge1/p`$. At every mark satisfying both norm bounds, deleting the exceptional geometric words costs at most $`O(e^{-c'n})\|\mu_y\|_\infty`$. Choose $`a<c'/2`$. The retained contribution is therefore at least $`1/(2p)`$ for large $`n`$. Every retained proposal belongs to $`B_y(un)`$, so Cauchy–Schwarz gives

```math
 \frac1{2p}\le\langle\mu_y,\nu_y^T\rangle
 \le\|\nu_y^T\|_2\sqrt{\|\mu_y\|_\infty\,\mu_y(B_y(un))}
 \le\frac{e^{an}}p\sqrt{\mu_y(B_y(un))}.
```

Consequently the conditioned walk places at least $`e^{-2an}/4`$ mass in this ball. Choose $`a`$ sufficiently small that the two half-walk truncations and the clock coupling, at a prescribed tolerance $`\eta n`$, each cost $`o(e^{-2an})`$. The original walk then places at least $`e^{-2an}/8`$ mass in $`B_y((u+\eta)n)`$. Changing one of its independent steps changes distance by at most two. If its mean exceeded $`(u+2\eta)n`$, bounded differences would instead give an upper bound $`e^{-\eta^2 n/2}`$. Choosing also $`2a<\eta^2/2`$ rules this out. Taking $`u\downarrow r_*`$ and $`\eta`$ sufficiently small for the prescribed $`\epsilon`$ yields the upper mean bound, with a power saving in the number of exceptional marks because $`n=\lfloor\log_2p\rfloor`$. A second application of bounded differences gives the stated path probability around $`r_* n`$.

At clock $`\tau=1/2`$ the condition on the half-law can be checked using only its atoms at $`0,\pm1,\pm2`$. At $`j=0,1,2`$ the probabilities $`q_j=Q_{1/4}(j)`$ belong respectively to $`(0.7910,0.7911)`$, $`(0.0981,0.0982)`$, $`(0.00611,0.00612)`$. These intervals follow from

```math
 q_j=e^{-1/4}\sum_{k\ge0}\frac{(1/8)^{2k+j}}{k!(k+j)!}.
```

Take the first four terms and bound the remainder by the next term times $`64/63`$. The entropy contribution $`-q_0\ln q_0-2q_1\ln q_1-2q_2\ln q_2`$ alone exceeds $`0.703>\ln 2`$. Also $`f(1/2)\ge (1/2)e^{-1/2}>r_*`$ from the event of one jump. The proofs work for every fixed nonholding clock $`\lfloor\tau n\rfloor`$ with $`H(Q_{\tau/2})>\ln2`$, using the same coupling to Poisson time. Under that condition $`f(\tau)>r_*`$: comparing $`Q_{\tau/2}`$ to the symmetric geometric law of the same mean absolute value gives $`H(Q_{\tau/2})\le F(f(\tau/2))`$ by nonnegativity of relative entropy, and independent centered increments can only increase the expected absolute value. Between the free regime and this entropy condition the limiting speed is undetermined by these estimates.
