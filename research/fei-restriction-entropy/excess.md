# Entropy above a degree-dependent threshold

Let $`f`$ be a sign on a finite uniform cube, with $`\mu_S=\widehat f(S)^2`$, $`k=|S|`$, influence $`I=\sum k\mu_S`$ and variance $`V=1-\mu_\emptyset`$. All logarithms here are natural. We show

```math
 \sum_{S\ne\emptyset}\mu_S
       [\ln(1/\mu_S)-2k\ln k]_+
 \le 10(I-V).
 \tag{1}
```

Zero masses contribute zero. [Uyar, version 2, Section 7.7, (S2)](https://doi.org/10.5281/zenodo.25126903) proves a bound with threshold $`2k\log_2 k`$ in nats and upper bound $`19(I-V)`$ for fair inputs, including a finer degree profile there. The present bound reduces the degree coefficient to $`2`$ in natural logarithms and the coefficient on the total deficit to $`10`$. It is a partial bound for [issue 2389](https://github.com/1337isnot1337/solved-conjectures/issues/2389). The logarithm of the degree remains.

## Deletion with bounded densities

We adapt the [transport calculation](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/fei-restriction-entropy/selection.md). Put $`\alpha=7/3`$ and take $`0\le q_S\le\mu_S`$ on nonempty frequencies. In the potential use $`w_k=\alpha k`$, so

```math
 G=\sum_{S\ne\emptyset}\left[h(q_S)-\alpha k q_S\ln(q_S/\mu_S)\right],
 \qquad h(z)=-z\ln z .
```

For each deletion of bit $`i`$ and each nonempty $`T`$ avoiding it write

```math
 a=\widehat f(T),\quad b=\widehat f(T\cup\{i\}),\quad
 x=a^2,\quad y=b^2,\quad r=q_T,\quad s=q_{T\cup\{i\}},\quad t=|T|.
```

On fixing the bit to a uniform sign $`\sigma`$ take $`q'_T=(r+s)(a+\sigma b)^2/(x+y)`$, with zero output if the denominator vanishes. The mean output is $`r+s`$, and the new masses remain bounded by the new squared coefficients.

Write $`v=y/(x+y)`$, $`v'=s/(r+s)`$ when $`r+s>0`$, $`U`$ for the fair law and $`\gamma_\sigma=(a+\sigma b)^2/[2(x+y)]`$. The pair contribution to the drop $`D_iG`$ is, by the algebra in (4) of the transport calculation with $`u=\gamma`$,

```math
 E(r,s)-\alpha s\ln(s/y)
 +(r+s)\bigl[D(\gamma\Vert U)-\alpha t D(v'\Vert v)\bigr],
```

where $`E(r,s)=h(r)+h(s)-h(r+s)`$, $`D`$ is relative entropy and scalar arguments denote Bernoulli laws. The [two-point inequality](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/fei-restriction-entropy/README.md#the-effect-of-fixing-one-bit) gives $`D(\gamma\Vert U)\le2v`$. Put $`c=1-2/(\alpha t)>0`$. Then

```math
 2v\le-\alpha t\ln(1-v+cv)
 \le\alpha t D(v'\Vert v)-\alpha t v'\ln c
```

by the elementary logarithm bound and divergence from the Bernoulli law of parameter $`cv/(1-v+cv)`$. Thus the last term in the drop is at most $`C_t s`$, where $`C_t=-\alpha t\ln(1-2/(\alpha t))`$. The pair of zero total mass contributes zero.

Let $`b_0=\sum q_S`$, $`r_0=\sum_{k\ge2}q_S`$, $`q_i=q_{\{i\}}`$ and $`\tau=\sum_{k\ge2}\mu_S`$, where degree conditions in sums refer to $`S`$. A singleton erased down to the empty set loses its old potential. In $`\sum_i D_iG-G`$ all relative entropy terms outside the pair divergences cancel, since $`w_k=k\alpha`$.

Use the chain rule as in (5) of the transport calculation, adding mass four at the empty set. The entropy terms remaining after this step cost at most

```math
 \begin{aligned}
 h(4)-h(4+b_0)+\sum_i(h(4+q_i)-h(4))
 &= (1+\ln4)r_0+g(b_0)-\sum_i g(q_i),
 \\ g(x)&=(4+x)\ln(4+x)-4\ln4-(1+\ln4)x .
 \end{aligned}
```

Since $`g(0)=g'(0)=0`$ and $`0\le g''\le1/4`$ on the positive half-line, $`g(b_0)-g(b_0-r_0)\le r_0/4`$ using $`b_0\le1`$. Also $`g(x+y)-g(x)-g(y)\le xy/4`$ by integrating the second derivative. It follows that

```math
 g(b_0)-\sum_i g(q_i)\le \frac14\left(r_0+\sum_{i\lt j}\mu_{\{i\}}\mu_{\{j\}}\right).
```

The [homogenized degree-one calculation](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/fei-restriction-entropy/README.md#the-pairs-at-the-empty-set) gives $`4\sum_{i\lt j}\mu_{\{i\}}\mu_{\{j\}}\le(1+\sqrt5)^2\tau`$. Indeed its $`\|Q\|_2^2`$ includes these terms and satisfies $`\|Q\|_2\le\sqrt\tau(1+\sqrt{5(1-\tau)})`$. Using $`r_0\le\tau`$ we obtain

```math
 \sum_i D_iG-G
 \le\sum_{k\ge2} k C_{k-1}q_S
 +\left(1+\ln4+\frac14+\frac{(1+\sqrt5)^2}{16}\right)\tau
 \le\sum_{k\ge2} k C_{k-1}q_S+\frac{10}3\tau .
 \tag{2}
```

## Integrating and selecting

Keep bits independently with probability $`p`$, deleting the rest in uniform random order. Apply the random-order derivative argument in the transport calculation to the expected potential divided by $`p`$. The initial endpoint at $`p=0`$ is at most $`(1+\alpha)m\ln(I/m)`$ with $`m=\sum kq_S`$, by the same one-survivor Jensen argument. For $`m=0`$ this term is zero. The integral of the mean of $`\tau`$ against $`dp/p^2`$ is $`I-V`$ by binomial thinning of the actual squared coefficients. The degree terms integrate by (8) of the transport calculation. Consequently

```math
 G(f,q)\le (1+\alpha)m\ln(I/m)
 +\sum_{k\ge2} kq_S\sum_{j=1}^{k-1}\frac{C_j}{j}
 +\frac{10}3(I-V).
 \tag{3}
```

For every integer $`k\ge2`$ we have

```math
 k\left[\sum_{j=1}^{k-1}\frac{C_j}{j}-2\ln k\right]
 \le\frac{20}3(k-1).
 \tag{4}
```

For $`k=2,3`$ substitute $`C_1=(7/3)\ln7`$ and $`C_2=(14/3)\ln(7/4)`$. For $`j\ge2`$ the logarithm series gives $`C_j-2\le2/(\alpha j-2)\le3/(2j)`$. The sum of $`1/j^2`$ from two to infinity is at most $`2/3`$ by integrating $`1/x^2`$ over the unit intervals centered at the integers. Likewise $`\sum_{j=1}^{k-1}1/j\le\ln(2k-1)`$. The bracket in (4) is therefore at most $`2\ln2+C_1-2+1<5`$, sufficient for $`k\ge4`$. The numerical comparisons here and in (2) follow, for example, from $`0.69<\ln2<0.70`$, $`\ln3>1`$, $`\ln7<1.95`$, $`\ln(7/4)<0.57`$ and $`\sqrt5<2.24`$.

Finally choose $`q_S=\mu_S`$ at all singletons and all nonempty frequencies with $`\ln(1/\mu_S)>2k\ln k`$, omitting zero masses. Put $`q_S=0`$ elsewhere. The potential is now the sum of the selected entropy terms and $`m\ln(I/m)\le I-m`$ for $`m>0`$. A selected size $`k\ge2`$ costs at most $`(20/3)(k-1)`$ per unit mass by (4) after subtracting its threshold. Each omitted size costs at most $`(1+\alpha)k\le(20/3)(k-1)`$ through the endpoint term. No singleton is charged. Summing and adding the last term of (3) proves (1).
