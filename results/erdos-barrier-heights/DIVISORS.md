# Typical size of the divisor barrier height

For a nonnegative arithmetic function $`f`$ put

```math
H_f(n)=\max_{1\le h\lt n}\bigl(f(n-h)-h\bigr).
```

[Erdős, page 72](https://users.renyi.hu/~p_erdos/1979-23.pdf#page=2) raised the possibility that $`H_d(n)\to\infty`$ for the divisor function $`d`$. We determine its size up to constant factors in probability. Divergence along **every** sequence of integers remains open here.

## Theorem

Fix $`b>1`$. Suppose $`f`$ is nonnegative and multiplicative, with $`f(1)=1`$, $`f(p)=b`$ at every prime and

```math
b\le f(p^j)\le C(j+1)^C \qquad(j\ge1)
```

for some fixed $`C`$. Let $`\alpha>b`$ solve

```math
\alpha\log\alpha-\alpha+1=\alpha\log b,
\qquad
r=\frac{\log\alpha}{\log b},\qquad
\kappa=\alpha\log b,\qquad \beta=\frac1{2(r-1)} .
\tag{1}
```

This root exists and is unique since the difference of the two sides starts at $`1-b`$ at $`b`$, has positive derivative for larger arguments and tends to infinity. In particular $`r>1`$ and $`\alpha-1=(r-1)\kappa`$.

Write $`L=\log\log X`$, $`T=e^{\kappa L}L^{-\beta}`$. For $`n`$ uniform on the integers $`2\le n\le X`$, given any $`\varepsilon>0`$ there are constants $`0<c_1<c_2`$ such that for every sufficiently large $`X`$,

```math
\Pr\bigl(c_1 T\le H_f(n)\le c_2 T\bigr)>1-\varepsilon .
\tag{2}
```

This includes $`d(p^j)=j+1`$ at $`b=2`$, and $`f(p^j)=s+j`$ at $`b=s+1`$ for fixed $`s>0`$. In particular $`H_d(n)`$ tends to infinity in natural density. For these functions on integers at least three, $`\log H_f(n)`$ differs from $`\kappa\log\log n-\beta\log\log\log n`$ by a quantity bounded in probability, since $`n\ge\sqrt X`$ with probability tending to one.

**Earlier route to the lower bound.** The lower bound in (2) also follows from [Goudout, *Lois locales de la fonction ω dans presque tous les petits intervalles*, Theorem 1, p. 2](https://arxiv.org/pdf/1607.08666#page=2). Apply it on dyadic ranges to the integers with exactly $`t`$ distinct prime factors in windows of length $`N`$ as in Section 3. The [review](REVIEW.md#prior-work) records the deduction. No priority is claimed for the lower bound. Sections 2–4 give an elementary proof of it. The new part of (2) is the matching upper bound (4), with its exact power of $`\log\log X`$.

## 1. A one-point tail with its square-root factor

Let $`m`$ range over positive integers at most $`X`$. We claim uniformly for $`v\ge1`$ that

```math
\#\{m\le X:f(m)\ge v\}
\ll \frac{X e^{(\alpha-1)L}}{\sqrt L\,v^r}.
\tag{3}
```

Write $`m=st`$ uniquely with $`s`$ the product of the full prime powers in $`m`$ of exponent at least two and $`t`$ squarefree, coprime to $`s`$. Thus $`s`$ is squarefull. The hypothesis on prime powers gives

```math
\sum_{s\ \mathrm{squarefull}} \frac{f(s)^r}{s^{3/4}}\lt\infty
```

by the Euler product, since its local tails are $`O(p^{-3/2})`$. Also for $`Y\ge1`$,

```math
\sum_{m\le Y} f(m)^r
\le \sum_{s\le Y,\ s\ \mathrm{squarefull}}f(s)^r
\sum_{t\le Y/s}\alpha^{\omega(t)}
\ll Y(\log(2Y))^{\alpha-1}.
```

For the last bound expand $`\alpha^{\omega(t)}`$ as a divisor sum with coefficient $`(\alpha-1)^{\omega(d)}`$ on squarefree $`d`$, and use Mertens’ prime reciprocal estimate. Restricting this estimate to $`s>\sqrt X`$ at $`Y=X`$ saves $`X^{-1/8}`$. For $`s\le\sqrt X`$ and $`t<X^{1/4}`$ we have $`m<X^{3/4}`$. Markov's inequality therefore bounds both discarded parts by less than the right side of (3) for large $`X`$.

For $`t\ge X^{1/4}`$ write $`k=\omega(t)\ge1`$. For fixed $`s,k`$ the count of such squarefree $`t\le X/s`$ is at most

```math
\begin{aligned}
\frac4{\log X}
\sum_{\substack{u\le X/s,\ u\ \mathrm{squarefree}\\ \omega(u)=k-1}}
\sum_{p\le X/(su)}\log p
&\ll\frac{X}{s\log X}\frac{(L+C_0)^{k-1}}{(k-1)!}
\\ &\ll\frac{X e^{(\alpha-1)L}}{s\sqrt L}\alpha^{-k}.
\end{aligned}
```

Indeed each $`t`$ contributes at least $`\log t`$ before the prefactor. Use Chebyshev’s prime sum estimate and bound the reciprocal sum over $`u`$ by an elementary symmetric sum. The last line uses the maximum point mass $`O(L^{-1/2})`$ of a Poisson variable of mean $`\alpha(L+C_0)`$, immediate from Stirling’s formula. When $`f(m)\ge v`$ we require $`b^k\ge v/f(s)`$. Summing $`\alpha^{-k}`$ over this range costs $`O((f(s)/v)^r)`$. Summing over $`s`$ proves (3).

Now sum (3) at $`v=AT+h`$ over all $`h\ge1`$, with $`A\ge1`$. Each valid value $`m=n-h`$ has probability at most $`2/X`$. Thus

```math
\Pr(H_f(n)\ge AT)\ll \frac{e^{(\alpha-1)L}}{\sqrt L}(AT)^{1-r}= A^{1-r}.
\tag{4}
```

The cancellation of the powers of $`L`$ is the reason to retain the square-root factor in (3).

## 2. Sieving one or two shifts

Here and below small positive errors may be made arbitrarily small by choosing **fixed** cutoffs before $`X`$ grows. We give the sieve argument to specify that uniformity.

Fix $`0<\eta<1/10`$. For sufficiently large fixed $`U`$, set $`Y=X^{1/U}`$. Impose one residue class on $`n`$ modulo $`D\le X^{1/4}`$. For any set of primes $`5\le p\le Y`$ coprime to $`D`$, exclude $`\rho_p`$ residue classes at each, where $`1\le \rho_p\le2`$. Then the probability of meeting all these conditions is

```math
(1+\theta)\frac1D\prod_p(1-\rho_p/p),\qquad |\theta|\le\eta ,
\tag{5}
```

uniformly for large $`X`$.

Partition the primes into nonempty groups indexed by $`j\ge0`$, with $`Y^{2^{-j-1}}<p\le Y^{2^{-j}}`$. In each group $`\sum_p\rho_p/p`$ is bounded by an absolute constant $`K`$ by Mertens’ estimate, including the last small groups. For an integer $`R`$ let $`r_j=2(R+j)`$. If $`e_j`$ forbidden events occur in group $`j`$, put

```math
V_j=\sum_{i=0}^{r_j}(-1)^i\binom{e_j}{i},
\qquad B_j=\binom{e_j}{r_j+1}.
```

By Bonferroni, $`0\le\mathbf1_{\{e_j=0\}}\le V_j`$ with gap at most $`B_j`$. Thus the full avoidance indicator is bounded above by $`\prod_j V_j`$ and below by

```math
\prod_j V_j-\sum_j B_j\prod_{i\ne j}V_i .
```

In the independent residue model the group avoidance probabilities are bounded below by $`e^{-2K}`$, and $`\mathbb E B_j\le K^{r_j+1}/(r_j+1)!`$. Hence the two expectations differ from the product avoidance probability by relative error tending uniformly to zero as $`R\to\infty`$. Indeed for the upper bound the factor is at most $`\exp(\sum_j e^{2K}\mathbb E B_j)`$, and the correction term is bounded by that factor times the same sum.

For the integer interval, expand either polynomial, also requiring the specified class modulo $`D`$. Every squarefree product of selected primes is at most

```math
Q=Y^{\sum_{j\ge0}(r_j+1)2^{-j}}=Y^{4R+6}.
```

A given product $`d`$ occurs at most once in each polynomial, since the group sizes determine whether there is one excess group and which one it is. It prescribes at most $`2^{\omega(d)}\le d`$ classes modulo $`Dd`$. The Chinese remainder theorem gives the independent term times $`1/D`$ with additive probability error $`O(d/X)`$. The total error is $`O(Q^2/X)`$. Choose $`R`$ first and $`U`$ large enough that $`Q\le X^{1/8}`$. Since the main term in (5) is $`\gg X^{-1/4}(\log X)^{-2}`$ by Mertens’ estimate, the relative error from rounding tends to zero. This proves (5).

## 3. Many chances for a large divisor value

Choose a small fixed $`\xi>0`$ later and put

```math
N=\lfloor\xi T\rfloor,\qquad t=\lceil\log(2N)/\log b\rceil .
```

Take the primes $`\mathcal P=\{p:P_0<p\le Y\}`$, where $`P_0\ge5`$ and $`U`$ are large fixed numbers. Write

```math
\lambda=\sum_{p\in\mathcal P}\frac1p=L+O_{P_0,U}(1),\qquad
q=e^{-\lambda}\frac{\lambda^t}{t!}.
```

For each $`1\le h\le N`$ let $`A_h`$ require that exactly $`t`$ primes of $`\mathcal P`$ divide $`n-h`$ and that their product be at most $`X^{1/8}`$. Use literal divisibility even for nonpositive arguments. The exceptional inputs $`n\le N`$ have probability $`o(1)`$. For $`n>N`$, any success gives $`H_f(n)\ge b^t-N\ge N`$.

We will prove that for each $`0<\delta<1/10`$ one can choose $`P_0,U`$ independently of the fixed $`\xi\in(0,1)`$ so that, for $`S=\sum_{h=1}^N\mathbf1_{A_h}`$ and all sufficiently large $`X`$,

```math
(1-\delta)Nq\le\mathbb E S\le(1+\delta)Nq,\qquad
\mathbb E S(S-1)\le (1+\delta)(Nq)^2 .
\tag{6}
```

To use (5), fix the exact set of $`t`$ prime divisors at each of one or two shifts. At a selected prime require divisibility and check that any required nondivisibility there is consistent. Inconsistent choices contribute zero. For consistent choices the union of selected primes imposes one residue class modulo their product $`D\le X^{1/4}`$. Each remaining prime excludes one or two classes. Thus the actual probabilities are within factors $`1\pm\eta`$ of those in the model with independent uniform residues modulo the primes. The configurations with the product restrictions are disjoint, so the bounds can be summed.

### One shift

In the independent model the probability of an exact set $`B`$ is

```math
\prod_{p\in\mathcal P}(1-1/p)\prod_{p\in B}\frac1{p-1}.
```

The prefactor is $`\exp(-\lambda+O(1/P_0))`$. For the upper bound drop the product restriction and bound the sum over sets by $`(\lambda+O(1/P_0))^t/t!`$. Here and below $`t/\lambda\to\alpha`$ for every fixed $`\xi`$.

For the lower bound replace each $`1/(p-1)`$ by $`1/p`$. Draw $`t`$ primes independently with replacement using probabilities $`1/(\lambda p)`$. The probability of a collision is at most $`\binom t2\lambda^{-2}\sum_{p>P_0}p^{-2}=O_b(1/P_0)`$. The expected log of their product is

```math
\frac t\lambda\sum_{p\in\mathcal P}\frac{\log p}{p}\ll_b\log Y .
```

Thus the probability of exceeding the product cutoff is $`O_b(1/U)`$. Each allowed unordered set occurs in $`t!`$ orders, so the restricted reciprocal sum is at least $`(1-O_b(1/P_0+1/U))\lambda^t/t!`$. This proves the mean bounds in (6) for small enough $`\eta`$ and large enough $`P_0,U`$.

### Two shifts

Let $`h\ne j`$, $`d=|h-j|`$, and $`\sigma(d)=\sum_{p\in\mathcal P,\ p\mid d}1/p`$. The model probability of avoiding both shifts throughout is at most $`e^{-2\lambda+\sigma(d)}`$. At primes dividing $`d`$ a hit occurs at both or neither. Relative to avoidance a common hit has weight $`1/(p-1)`$. At the other primes each of the two separate hits has weight $`1/(p-2)`$. Write

```math
B=\sum_{\substack{p\in\mathcal P\\p\mid d}}\frac1{p-1}\le2\sigma(d),\qquad
A=\sum_{p\in\mathcal P}\frac1{p-2}=\lambda+O(1/P_0).
```

After comparison by (5), enlarge the model sum by dropping the product restrictions. Sum over the number $`k`$ of common hits and bound each symmetric sum by a power divided by a factorial, ignoring disjointness for this upper bound. This gives

```math
\begin{aligned}
\Pr(A_h\cap A_j)
&\le (1+\eta)e^{-2\lambda+\sigma(d)}
   \sum_{k=0}^t\frac{B^k}{k!}
   \left(\frac{A^{t-k}}{(t-k)!}\right)^2
\\ &\le (1+\eta)e^{-2\lambda+\sigma(d)}
   \frac{A^{2t}}{(t!)^2}\exp\bigl(Bt^2/A^2\bigr)
\\ &\le (1+\eta)q^2 \exp\bigl(C_b/P_0+C_b\sigma(d)\bigr).
\end{aligned}
```

The mean of the last factor is close to one. Indeed for any squarefree $`u`$ at most $`N^2/u`$ ordered pairs of distinct shifts have difference divisible by $`u`$, by summing $`2(N-ku)`$ for $`1\le k\le N/u`$ or by counting partners per shift. Expanding over prime divisors of each difference gives

```math
\frac1{N^2}\sum_{h\ne j}e^{C_b\sigma(|h-j|)}
\le \prod_{p\in\mathcal P}\left(1+\frac{e^{C_b/p}-1}{p}\right)
\le e^{O_b(1/P_0)} .
```

This proves the second bound of (6), without requiring uniform near-independence for individual differences.

## 4. The scale

With $`\xi`$ fixed we have

```math
t=\alpha L-\frac{\beta}{\log b}\log L+\frac{\log(2\xi)}{\log b}+O(1).
```

By Stirling’s formula, expanding $`-\lambda+t+t\log(\lambda/t)`$ about $`(\lambda,t)=(L,\alpha L)`$ with derivatives $`\alpha-1,-\log\alpha`$, respectively,

```math
\log q=-\kappa L+\left(r\beta-\tfrac12\right)\log L-r\log\xi+O_{b,P_0,U}(1).
```

The rounding in $`t`$ is bounded independently of $`\xi`$ and the Taylor remainder is $`O_{b,P_0,U}((1+\log L+|\log\xi|)^2/L)=o(1)`$ for fixed $`\xi`$. Since $`(r-1)\beta=1/2`$, this yields

```math
Nq\asymp_{b,P_0,U}\xi^{1-r},
```

with the starting point in $`X`$ allowed to depend on $`\xi`$. By Cauchy–Schwarz and (6),

```math
\Pr(S>0)\ge\frac{(\mathbb E S)^2}{\mathbb E S^2}
\ge \frac{(1-\delta)^2}{(1+\delta)(1+1/(Nq))}.
```

First choose $`\delta`$ small, then fix the sieve parameters, then choose $`\xi`$ small. The last bound is as close to one as desired for large $`X`$. With $`N\ge\xi T/2`$ and $`\Pr(n\le N)=o(1)`$, this gives the lower bound in (2). Combining with (4) finishes the proof.
