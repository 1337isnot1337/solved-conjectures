# Uniform cancellation for any proper three-coloring of Pythagorean triples

OpenAI Codex, 27 December 2026. Research for https://github.com/1337isnot1337/solved-conjectures/issues/3049 .

This is a necessary condition on a counterexample with three colors to Graham's Problem 6, https://mathweb.ucsd.edu/~ronspubs/07_04_favorite_problems.pdf#page=4 . It does not settle the three-color or the general finite-color question.

## Result

Let $`G=\mathbb Q_{>0}`$ under multiplication, and let $`\widehat G`$ be its group of unit-circle-valued characters. These are the completely multiplicative phases on the positive integers extended by division. For a set $`S`$ of primes, write $`v_S(g)=(v_p(g))_{p\in S}`$ for the exponent vector. A coloring is proper if no triple $`u^2+v^2=w^2`$ has a single color.

**Theorem.** Fix a finite constant $`C\ge 0`$ and any multiplicative Følner sequence $`F_n`$ of finite nonempty sets of positive integers. For every $`\epsilon>0`$, once $`n`$ is sufficiently large, one has

```math
\left|\frac1{|F_n|}\sum_{m\in F_n}
\left(1_{\{x(m)=d\}}-\frac13\right)
\rho(m)\,w(v_S(m))\right|\le\epsilon
```

simultaneously for every proper three-coloring $`x`$ of the positive integers, color $`d`$, character $`\rho\in\widehat G`$, set of primes $`S`$ with $`\sum_{p\in S}1/p\le C`$, and complex weight $`w`$ of modulus at most one on exponent vectors.

Here Følner means $`|rF_n\mathbin{\triangle} F_n|/|F_n|\to 0`$ for every fixed positive integer $`r`$. In particular the theorem gives balance in total variation after grouping by the full exponent vector on $`S`$. Take $`\rho=1`$ and let $`w`$ pick the sign of the count discrepancy on each fiber. Individual small fibers may still be unbalanced.

The proof uses the sharp upper bound of one matching pair in a proper triple. In the equality case we test this bound against additional phases. To retain information on entire sets of primes, we omit those primes from one of the two prime products in the averages of Leng, https://arxiv.org/pdf/2609.34676#page=3 .

## A two-character average

For fixed $`S`$ as above let $`H_S`$ consist of the characters $`\gamma`$ for which some Dirichlet character $`\chi`$ and real $`t`$ satisfy

```math
\gamma(p)=\chi(p)p^{it}
\quad\text{for all but finitely many primes outside }S.
```

It is a Borel subgroup of $`\widehat G`$. To see Borelness, fix the character $`\chi`$, an upper bound on $`|t|`$ and a cutoff for the exceptional primes. The resulting set is the projection of a compact set. Take the countable union using integer bounds. Each member is pretentious because $`\sum_{p\in S}1/p`$ is finite.

We specify probability averages $`\mathcal A`$ over positive integer inputs $`M>N`$ for the parametrization

```math
P_1=2MN,\quad P_2=M^2-N^2,\quad P_3=M^2+N^2,\qquad
A=P_1/P_3,\quad B=P_2/P_3 .
```

**Lemma.** The averages have the following limits for all characters $`\alpha,\beta`$.

```math
\mathcal A\big[\alpha(A)\beta(B)\big]
\longrightarrow 1_{\{\alpha=1\}}\,1_{\{\beta\in H_S\}} .
```

Throughout, convergence means that the nested limsup of the absolute error is zero, taking parameters to infinity from the inside out in the order $`X,Y,K,r,L`$. We use integers $`L\ge 2`$ and $`5\le r<K<Y`$.

Choose independent uniform integer exponents and put

```math
q_1=\prod_{p\le r}p^{e_p},\qquad
q_2=\prod_{\substack{r\lt p\le K\\ p\notin S}}p^{d_p},
\qquad Q=\prod_{p\le Y}p^{4Y},
```

where $`r<e_p\le 3r/2`$ and $`K<d_p\le 3K/2`$. An empty product is 1. Following Leng's Lemma 2.1, choose $`0\le v<Q`$ with

- $`v\equiv q_1/2\pmod{q_1^2/2}`$,
- $`v\equiv1+p^{d_p}\pmod{p^{d_p+1}}`$ for $`p\mid q_2`$,
- $`v`$ away from the roots of $`z(z^2-1)(z^2+1)`$ modulo every remaining prime at most $`Y`$.

These conditions are compatible by the Chinese remainder theorem since the remaining primes exceed 5. Take $`M=Qm+1`$ and $`N=Qn+v`$. Average over $`1\le m,n\le X`$ with weights

```math
\frac mn\,1_{\{L\le\log(m/n)\le 2L\}},
```

normalized by their sum for sufficiently large $`X`$. This completes the definition of $`\mathcal A`$. The average weight tends to $`L/2`$ by integration on the unit square, using the substitution $`u=\log(m/n)`$ with $`m`$ fixed. For fixed $`L`$ the normalized distribution has bounded density relative to the uniform box average.

### Cancellation in the aperiodic case

Call a character $`f`$ pretentious if

```math
\sum_p\frac{1-\Re(f(p)\overline{\chi(p)}p^{-it})}{p}<\infty
```

for some Dirichlet character $`\chi`$ and real $`t`$. A nonpretentious character is aperiodic by the Daboussi–Delange criterion, as in Lemma 2.5 at https://arxiv.org/pdf/2607.04903#page=6 .

In the results on linear and quadratic forms below we use the even extensions of multiplicative functions to negative integers and set them to zero at zero. The sector itself uses positive arguments.

If either $`\alpha`$ or $`\beta`$ is nonpretentious, apply Frantzikinakis, Klurman and Moreira, Theorem 3.1 at https://arxiv.org/pdf/2407.08360#page=12 . In the product

```math
\alpha(2)\alpha(M)\alpha(N)
\beta(M-N)\beta(M+N)
\overline{\alpha\beta}(M^2+N^2)
```

the four linear forms are pairwise nonproportional, and an aperiodic function occurs on one of them. The last form is irreducible. For fixed outer parameters the theorem applies on each angular subsector in $`(M,N)`$. We may replace the sector boundaries in $`(m,n)`$ by those in $`(M,N)`$ since each boundary affects only $`O_{Q,L}(X)`$ pairs. On the original sector approximate $`m/n`$ uniformly by step functions of $`\log(m/n)`$, and apply the boundary argument for each fixed step function. Thus the normalized average tends to zero as $`X\to\infty`$.

### The pretentious calculation

Suppose now $`\alpha`$ and $`\beta`$ pretend to $`\chi_1(n)n^{it}`$ and $`\chi_2(n)n^{iu}`$. Then $`\gamma=\overline{\alpha\beta}`$ pretends to $`\overline{\chi_1\chi_2}(n)n^{-i(t+u)}`$. Take $`r`$ large enough that both periods divide $`q_1`$ for all the choices in the average.

For fixed $`q_1,q_2`$ the five arguments to which we apply concentration are

```math
M,\qquad 2N/q_1,\qquad M+N,\qquad (M-N)/q_2,\qquad M^2+N^2 .
```

All are integral and coprime to $`Q`$. Indeed $`(2v,Q)=q_1`$, $`(1-v^2,Q)=q_2`$, $`(1+v^2,Q)=1`$, and every prime power of $`q_2`$ divides $`1-v`$. The first two arguments are 1 modulo $`q_1`$, the product of the middle two is $`q_2^{-1}`$ modulo $`q_1`$, and the last argument is 1 modulo $`q_1`$.

We spell out the estimates, since a phase depending on a prime product could change the limit. Use Propositions 2.1 and 2.2 of Frantzikinakis and Mountakis, https://arxiv.org/pdf/2508.09778#page=8 , with prime cutoff $`Y`$ and box parameter $`X`$. Write $`F_X(f,Y)`$ and $`G_{P_3,X}(f,Y)`$ for the exponents in their equations (2.6) and (2.7). They sum

```math
\frac{f(p)\overline{\chi(p)}p^{-is}-1}{p}
\quad\text{over }Y\lt p\le X
```

for the respective model $`\chi(n)n^{is}`$, with the extra root-count weight for the quadratic exponent. For $`P_3`$ that weight is at most two at these primes.

The four linear progression steps are $`Q,2Q/q_1,Q,Q/q_2`$. Each step is divisible by the necessary period. Its prime divisors are exactly the primes up to $`Y`$. Their offsets are coprime to the steps, including at 2. For the sum and difference use $`m+n`$ and $`m-n`$ as indices. Each value occurs at most $`X`$ times, and only positive differences occur on the sector. Using $`2X`$ instead of $`X`$ for a sum index changes a concentration exponent by $`o(1)`$, since $`\sum_{X\lt p\le 2X}1/p\to 0`$. The quadratic proposition applies with its common divisor equal to 1. The mean absolute errors are thus bounded, after taking the limsup in $`X`$, by a constant depending on $`L`$ and the forms times the sum of the three pretentious distance tails and $`Y^{-1/2}`$. This tends to zero with $`Y`$. The bounds are uniform over the finite residue and prime-product choices at each fixed set of outer parameters.

Multiplying the models is valid by the mean absolute error bounds and modulus at most one. The average over $`m,n`$ for fixed prime products therefore equals, up to an error tending to zero in this order,

```math
D_{X,Y}\,
\alpha(q_1)q_1^{-it}\,
\beta(q_2)\overline{\chi_2(q_2)}q_2^{-iu}\,
I_{L,X}(t,u) ,
```

where

```math
D_{X,Y}=\exp\left(2F_X(\alpha,Y)+2F_X(\beta,Y)
                  +G_{P_3,X}(\gamma,Y)\right)
```

and $`I_{L,X}`$ is the normalized sector average of

```math
\left(\frac{2mn}{m^2+n^2}\right)^{it}
\left(\frac{m^2-n^2}{m^2+n^2}\right)^{iu}.
```

In fact, the dilation factors $`Q^{2it}Q^{2iu}Q^{-2i(t+u)}`$ cancel. The two displayed factors $`D_{X,Y}`$ and $`I_{L,X}`$ have modulus at most one and are independent of both prime products.

If $`\alpha(p)p^{-it}\ne1`$ at even one prime, its exponent average tends to zero as $`r\to\infty`$ by the geometric sum formula. Otherwise $`\alpha(n)=n^{it}`$. For $`t\ne0`$ the limit of $`I_{L,X}`$ as $`X\to\infty`$ tends to zero with $`L`$. Indeed $`\log(m/n)`$ becomes uniform on $`[L,2L]`$ under the weights, and at log ratio $`z`$ the integrand differs from $`2^{it}e^{-itz}`$ by $`O_{t,u}(e^{-2L})`$. This proves cancellation whenever $`\alpha\ne1`$.

For $`\alpha=1`$ take the trivial model with $`t=0`$. If $`\beta\notin H_S`$, for each fixed large $`r`$ there is a prime $`p>r`$ outside $`S`$ with $`\beta(p)\overline{\chi_2(p)}p^{-iu}\ne1`$. Its exponent average tends to zero as $`K\to\infty`$. If $`\beta\in H_S`$, choose the model in its definition. For large $`r`$ its prime-product factor is identically one. The exponents in $`D_{X,Y}`$ tend to zero uniformly in $`X`$ since only primes in $`S`$ can contribute for sufficiently large $`Y`$, and their reciprocal sum converges. Finally $`I_{L,X}(0,u)`$ tends uniformly to 1 with $`L`$. This proves the lemma.

## The spectral exclusion

Let $`\mu`$ be any invariant probability on the space of proper three-colorings of $`G`$ with $`(T_sx)(g)=x(sg)`$. For each color $`d`$ let $`f_d(x)=1_{\{x(1)=d\}}-1/3`$. Let $`\sigma`$ be the sum of their three spectral measures, so

```math
R(s)=\sum_d \int f_d(T_s x)f_d(x)\,d\mu(x)
    =\int_{\widehat G}\xi(s)\,d\sigma(\xi).
```

The probability of a match at sites $`s,1`$ is $`1/3+R(s)`$. Thus for each sampled triple the real number

```math
J=R(A)+R(B)+R(A/B)
```

is nonpositive. Its value is the expected number of matching pairs minus one. By the lemma its average tends to

```math
2\sigma(\{1\})+\sigma(H_S).
```

Here and below the limits pass through the finite spectral measure by successively applying the bounded reverse Fatou inequality to absolute errors. The displayed expression must vanish, so $`\mathcal A|J|\to 0`$ and $`\sigma(\{1\})=0`$.

Now fix **any** character $`\eta`$. We still have $`\mathcal A[\eta(B)J]\to0`$. The terms from $`R(A)`$ and $`R(A/B)`$ have zero limit, since the first character in the lemma is $`\xi`$ and $`\sigma`$ gives no mass to 1. The remaining term has limit $`\sigma(\eta^{-1}H_S)`$. We conclude

```math
\sigma(\eta H_S)=0 \qquad (\eta\in\widehat G).
```

This applies to each color's spectral measure separately, without ergodicity.

## Uniformity and passage to integers

Suppose the theorem fails along a subsequence, with choices $`x_n,d,\rho_n,S_n,w_n`$ and absolute values bounded below by a positive constant, passing to a fixed color. By compactness pass to pointwise limits $`\rho_n\to\rho`$ and $`1_{S_n}\to 1_S`$ on primes. Then $`\sum_{p\in S}1/p\le C`$ by Fatou's lemma.

Extend $`x_n`$ arbitrarily to $`G`$ and $`w_n`$ by zero on any undefined exponent vectors. Put $`z_n(g)=\rho_n(g)w_n(v_{S_n}(g))`$. Take a weak limit of the empirical laws of $`(T_m x_n,T_m z_n)`$ over $`m\in F_n`$, in the product shift on three colors and the closed unit disk. This law is invariant under $`G`$ since the Følner condition extends to ratios. The color marginal is supported on proper colorings of $`G`$. Indeed, for any fixed rational triple, the proportion of translating integers divisible by a common denominator tends to one by the Følner condition. There are only countably many triples.

In the limiting system write $`Z(x,z)=z(1)`$. For every $`h\in G`$ with $`v_S(h)=0`$ one has

```math
Z\circ T_h=\rho(h) Z
```

almost surely. Only finitely many primes divide the numerator or denominator of $`h`$, so $`v_{S_n}(h)=0`$ eventually, and the relation passes to the limit by continuity. By the spectral theorem the measure of $`Z`$ is supported on characters agreeing with $`\rho`$ on all such $`h`$. They lie in $`\rho H_S`$ since their values at every prime outside $`S`$ agree with $`\rho`$. The measure of $`\overline Z`$ is likewise supported in $`\overline\rho H_S`$.

The earlier spectral exclusion for the color marginal remains true in the joint system since the correlations of $`f_d`$ are unchanged. Hence $`f_d`$ and $`\overline Z`$ have mutually singular spectral measures and are orthogonal. This says $`\int f_d Z=0`$, contradicting the lower bound by weak convergence. This finishes the proof.

The estimate permits arbitrary dependence of a weight on prime exponents with the stated reciprocal-sum bound. No conclusion is drawn for unrestricted weights or for larger palettes.
