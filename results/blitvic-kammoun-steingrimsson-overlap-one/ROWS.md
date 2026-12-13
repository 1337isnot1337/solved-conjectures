# A positive recurrence and quantitative log-convexity

Keep the notation of [the Hankel result](TAIL.md). This part also applies for $c=1,2$. Let $a,b\ge1$. For $u$ equal to either $a$ or $b$, put

```math
 B_n(u)=\binom{dn+2u+c}{u}.
```

The original counts, with no initial terms dropped, satisfy

```math
 \frac{M_{n+2}M_n}{M_{n+1}^2}
 \ge\max_{u\in\{a,b\}}\frac{B_{n+1}(u)}{B_n(u)}>1 .
 \tag{R1}
```

In particular **all** order-two Hankel minors are strictly positive, since the consecutive ratios strictly increase. The assertion also gives log-convexity after division by $`\prod_{j=0}^{n-1}B_j(u)`$ for either choice of $u$.

## A gamma integral

Use independent rate-one gamma variables $X,Y,G_1,\ldots,G_n$ with shapes $a+1,b+c+1,c,\ldots,c$, respectively. Then

```math
 M_n=\mathbb E\prod_{i=1}^n
 \frac{(X+G_1+\cdots+G_i)^a
       (Y+G_{i+1}+\cdots+G_n)^b}{a!b!}. \tag{R2}
```

For $n>0$, integrate out the two outside anchors in [the ordered integral](README.md) for $n+1$ occurrences. The lower outside integral gives $t_1^{a+c}/(a+c)!$ and the upper gives $(1-t_n)^{b+c}/(b+c)!$. The gaps between the $n$ remaining anchors have factors $(t_{i+1}-t_i)^{c-1}/(c-1)!$. In (R2) normalize the independent variables $X+G_1,G_2,\ldots,G_n,Y$ by their total. They have exactly this Dirichlet law on the gaps, up to the normalizing constant $\Gamma(a+b+2+c(n+1))$. The total is an independent gamma variable of that shape, whose moment of order $(a+b)n$ supplies the ratio of $\Gamma(dn+d+2)$ to that constant. This proves (R2). At $n=0$ the product is empty. Both the number and the roles of variables depend on $n$, so (R2) is not itself a Stieltjes representation.

Replace $X$ by $x$ on the right side and weight the integrand also by $`e^{-(z-1)(Y+\sum_iG_i)}`$ for $z>0$. Call the result $P_n(x,z)$. It has an expansion

```math
 P_n(x,z)=\sum_{k=0}^{an} t_{n,k}\frac{x^k}{k!} z^{-(b+c+1+dn-k)},
 \qquad t_{0,0}=1.
```

Prepend a gamma increment $G$ of shape $c$. Acting on $P_n(x+G,z)$ by $(-\partial_z)^b/b!$ supplies the new suffix power, which does not contain $G$. Multiply next by $`(x+G)^a e^{-(z-1)G}/a!`$ and average over $G$. This gives $P_{n+1}$. All differentiations are justified by exponential integrability locally at $z>0$. The derivative gives a factor $B=\binom{dn+2b+c-k}{b}$. Multiplication by the power and expansion of $(x+G)^{k+a}$ yield a factor $\binom{k+a}{a}$ and a gamma integral for each new degree $l$, with $G$ to power $k+a-l$ divided by $(k+a-l)!$.

Consequently for $u_n(k)=\binom{k+a}{a}t_{n,k}$,

```math
 M_n=\sum_k u_n(k),\qquad
 u_{n+1}(l)=\sum_{k=0}^{an} u_n(k)
 \binom{dn+2b+c-k}{b}\, C(k,l), \tag{R3}
```

where $C(k,l)=\binom{l+a}{a}h_{k+a-l}$ and $h_i=\binom{i+c-1}{c-1}$ for $i\ge0$, zero otherwise. The first identity uses $\mathbb E X^k/k!=\binom{k+a}{a}$ at $z=1$.

## Ordered rows

For vectors $v,w$ on nonnegative integer indices write $v\preceq w$ when $v_i w_j\ge v_j w_i$ for all $i\lt j$. The kernel $C$ has nonnegative minors of order two. Indeed the ratios $h_{i+1}/h_i=(i+c)/(i+1)$ decrease weakly for $i\ge0$, giving the claim on positive entries. If the upper-right entry vanishes the determinant is nonnegative, and positivity of both off-diagonal entries implies positivity of both diagonal entries. Column scaling is positive. Thus right multiplication by $C$ preserves $\preceq$ by the order-two Cauchy–Binet identity for the finitely supported rows used here.

We have $u_0\preceq u_1$ since $u_0$ is supported at zero. If $u_n\preceq u_{n+1}$, multiply these rows by their respective binomial factors in (R3). The ratio of the later factor to the earlier one on the common support is

```math
 \prod_{s=1}^b\left(1+\frac d{dn+b+c-k+s}\right),
```

increasing in $k$. Any extra support of the later row is to the right. This preserves the inequalities, and multiplying by $C$ yields $u_{n+1}\preceq u_{n+2}$. Hence the probability rows $u_n/M_n$ increase in likelihood-ratio order and therefore in stochastic order. The latter follows directly by pairing the terms $i\lt j$ in a difference of expectations of an increasing function.

Vandermonde convolution gives $\sum_l C(k,l)=\binom{k+2a+c}{a+c}$. Thus $M_{n+1}/M_n$ is the expectation under $u_n/M_n$ of

```math
 W_n(k)=\binom{k+2a+c}{a+c}\binom{dn+2b+c-k}{b}.
```

This increases with $k$ on $[0,an]$. Indeed comparison at $k$ and $k+1$ reduces to $(a+c)(dn+b+c-k)\ge b(k+a+1)$, whose left side minus right side at $k=an$ is $cd(n+1)-b>0$. Also $W_{n+1}(k)/W_n(k)$ is minimized at zero by the product above. Stochastic order applied to $W_{n+1}$ first, then this minimum ratio on $[0,an]$, proves (R1) for $u=b$. Reversing the order of anchors and replacing each by its complement exchanges $a,b$, giving the other inequality.
