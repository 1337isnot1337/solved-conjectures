# Stability after deleting a vanishing fraction of vertices

[Overview](README.md) · [Covering estimates](proof.md) · [Sources and checks](audit.md)

Use base-two logs for Ramsey exponents and $`\ln`$ for natural logs. Write $L,D$ for the lower and upper limits of $`(\log R(k,k))/k`$ and $m,M$ for the lower and upper limits of $B(n)$ from the overview. Thus $`0\lt L\le D\le M`$ and $`L\le m\le M`$. For an $n$-vertex graph define

```math
x=n/\chi(G),\quad y=\omega(G),\quad
b_p(G)=\frac{\log n}{x^{(1+p)/2} y^{(1-p)/2}},
\qquad
M_p=\limsup_{n\to\infty}\max_{|G|=n} b_p(G)
\quad(-1\lt p\lt1).
```

Here $x$ is the average size of a colour class in a minimum proper colouring. In particular $`\max b_0=B(n)`$ and $M_0=M$. The following results give two tests for the diagonal problem.

* **Deletion and stability.** Along any sequence with $`n\to\infty`$ and $`b_0(G)\to M`$, one can delete $o(n)$ vertices so that **every** induced subgraph $J$ of the remainder with $`\log |J|\sim\log n`$ has

```math
\alpha(J)\sim x,\qquad \omega(J)\sim y,\qquad
\chi(J)\sim |J|/x,\qquad \chi(\overline J)\sim |J|/y .
```

* **Growth and imbalance.** The function $`p\mapsto\ln M_p`$ is finite, even and convex. For every $`0\lt p\lt1`$,

```math
L\ \ge\ m(m/M_p)^{1/p}.
```

Consequently if the normalized chromatic ratio in Erdős 627 converges, failure of the diagonal limit forces a corner at zero, with right derivative at least $`\ln(M/L)>0`$. More precisely this derivative measures the largest persistent logarithmic imbalance of the two class sizes. We prove a two-sided obstruction on entire intervals of graph orders below.

## A preliminary extraction

Put $`a=(1+p)/2`$, $`b=1-a`$ and $`w_p(G)=(\log n)/(\alpha(G)^a\omega(G)^b)`$. Always $`w_p\le b_p`$ since $`x\le\alpha(G)`$. The Ramsey recurrence gives, for $`s=\min(\alpha,\omega)`$ and $`t=\max(\alpha,\omega)`$,

```math
\log n\le s\log(e(1+t/s)).
```

In particular, when $`|p|\le p_0\lt 1`$, we have

```math
w_p(G)\le \frac{\log(e(1+t/s))}{(t/s)^{(1-p_0)/2}}.
```

Thus $w_p$ is bounded, and if it is bounded away from zero then $`s,t=\Theta(\log n)`$, uniformly on this parameter range.

Fix a positive lower bound on $b_p(G)$ and keep $`|p|\le p_0`$. Then $`x,y\le(\log n)^C`$ for a fixed sufficiently large $C$, since both are at least one. Repeatedly remove independent sets of size greater than $`(1+1/\log n)x`$ until there is no such set. The remainder $H$ has at least $`n/(\log n)^{C+2}`$ vertices for large $n$. Otherwise the removed sets as colour classes followed by singletons would use at most

```math
\frac{\chi(G)}{1+1/\log n}+\frac{n}{(\log n)^{C+2}}\lt\chi(G)
```

colours. Hence $`\log |H|\sim\log n`$, $`\alpha(H)\le (1+o(1))x`$, $`\omega(H)\le y`$ and $`w_p(H)\ge (1-o(1)) b_p(G)`$. This proves that $b_p$ is uniformly bounded too. In this regime $`x,y=\Theta(\log n)`$, using the lower bounds on $`\alpha(H),\omega(H)`$ and the defining product bound on $`x^a y^b`$.

In particular

```math
M_p=\limsup_{n\to\infty}\max_{|G|=n}w_p(G).
```

There is a positive uniform lower bound on the maxima by taking a graph minimizing the largest homogeneous set. Complementing graphs in the last formula proves evenness. The formula uses an upper limit because extraction can change the order.

We also need $`\liminf_n\max_{|G|=n}w_0(G)=m`$. Indeed the maximum here is $`(\log n)/H(n)`$ for row two of the [common estimate](proof.md#a-common-estimate). For $`j=\lceil H(n)\rceil`$ we have $`n\gt q(j-1)`$ for all large $n$. Hence the maximum is at least $`(\log q(j-1))/j`$. The [product endpoint identity](proof.md#the-two-endpoints) gives $`\liminf_k(\log q(k))/k=m`$, while $`w_0\le b_0`$ gives the other direction.

## Keeping almost all vertices

Suppose $`b_0(G)\to M`$. Fix $`\epsilon>0`$ and peel off independent sets larger than $`(1+\epsilon)x`$. Let $r$ be the number of vertices removed and $H$ the remainder. Then

```math
\chi(H)\ge \chi(G)-\frac{r}{(1+\epsilon)x}
\ge \frac{\epsilon}{1+\epsilon}\chi(G).
```

In particular $`|H|\gg_\epsilon n/\log n`$ by the preliminary bounds on $x$. Hence $`\log|H|\sim\log n`$. The definition of $M$ and $`\omega(H)\le y`$ give

```math
\chi(H)\le \frac{(M+o(1))^2 |H|y}{(\log |H|)^2}
\le (1+o(1))\frac{n-r}{x},
```

since $`xy=(\log n)^2/(M+o(1))^2`$. Comparing proves $r=o(n)$ for fixed $`\epsilon`$. Use successive tolerances $1/j$, moving on only when the removed fraction is at most $1/j$ for all later indices at that tolerance. This gives one remainder per graph, of order $`n-o(n)`$ with $`\alpha(H)\le (1+o(1))x`$.

For any sequence $`J\subseteq H`$ of induced subgraphs with $`\log |J|\sim\log n`$,

```math
(1-o(1))xy\le\frac{(\log |J|)^2}{(M+o(1))^2}
\le \alpha(J)\omega(J)\le(1+o(1))xy.
```

The middle inequality uses the upper limit of the maxima of $w_0$. The two separate upper bounds force the two separate asymptotics. Finally $`\chi(J)\ge |J|/\alpha(J)`$, and the same upper bound as for $H$ holds with $J$ in place of $H$. Apply this also to the complement. This proves all four assertions, with the deletion made before choosing the subgraphs.

## Quantifying the obstruction

For each order $n$ take a maximizer of $w_0$ and orient by complementation so that $`\omega\ge\alpha`$. Write $`u=w_0`$ and $`v=\sqrt{\omega/\alpha}`$. Then $`u\ge m-o(1)`$ and $`uv^p=w_p\le M_p+o(1)`$ for each fixed positive $p$. Thus

```math
\frac{\log n}{\min_{|G|=n}\max(\alpha(G),\omega(G))}
\ge \frac{\log n}{\omega}=\frac{u}{v}
\ge u\left(\frac{u}{M_p+o(1)}\right)^{1/p}.
```

The lower limit on the left is $L$ by the same inverse argument in row one. This proves the growth bound.

Let $`\mathcal K`$ consist of all positive finite subsequential limits of the pairs $`(x/\log n,y/\log n)`$, with arbitrary graph choices. Then

```math
\ln M_p=\sup_{(X,Y)\in\mathcal K}
\left(-\tfrac12\ln(XY)+\tfrac p2\ln(Y/X)\right).
```

Each pair gives a lower bound. A sequence approaching $M_p$ has a convergent subsequence of such pairs by preliminary extraction, giving equality and attainment. For $p$ in a compact subinterval the maximizing pairs stay in one compact rectangle inside the positive quadrant, and the limit set there is closed by a diagonal selection. This proves convexity and

```math
\left.\frac{d^+}{dp}\ln M_p\right|_{p=0}
=\max_{\substack{(X,Y)\in\mathcal K\\ XY=M^{-2}}}
\tfrac12\ln(Y/X).
```

Indeed a maximizer at zero supplies a lower supporting line. Conversely the difference quotient for $p>0$ is at most the slope of a maximizing line at $p$. Pass to a subsequential limit of the maximizing pairs as $`p\downarrow0`$ and use continuity of a finite convex function at interior points. Evenness makes the left slope the negative of the right slope. When $m=M$ the growth bound yields the asserted lower bound on the right derivative.

In fact it suffices for the diagonal limit that the maxima of $b_p$ converge at parameters $`p_j\downarrow0`$ with $`\ln M_{p_j}-\ln M_0=o(p_j)`$. On a compact parameter interval about zero the logarithms of the finite-order maxima are uniformly Lipschitz for large orders. To see this, compare maximizing graphs at the two parameters and use the common bound on $`|\ln(y/x)|`$ from preliminary extraction. Convergence at the $p_j$ therefore gives convergence at zero, after which the growth bound forces $L=M$.

## Two opposite choices at the same order

Assume $`m=M`$ and $`L\lt M`$. Fix $`0\lt\beta\lt\ln(M/L)`$. There are constants $`c,\eta>0`$ and arbitrarily large $N$ such that for **every** integer $`n\in[N,N^{1+c}]`$ the following hold.

* Every graph with $`b_0(G)\ge(1-\eta)B(n)`$ satisfies $`|\tfrac12\ln(y/x)|>\beta`$.
* Both signs occur among such graphs. In fact a complementary pair achieves $`b_0=(1-o(1))B(n)`$ with opposite signs, uniformly as $N$ grows.

Choose $`\gamma>0`$ with $`(1+2\gamma)L\lt M e^{-\beta}`$. Along a sequence with $`\log r(k)/k\to L`$, use the orders between $`r(k)^{1+\gamma}`$ and $`r(k)^{1+2\gamma}`$. They contain intervals of the stated form. If the first claim failed for every fixed tolerance on arbitrarily late intervals, choose failures with tolerances tending to zero. Then $`b_0(G)\to M`$. The retained graph from the deletion theorem has more than $r(k)$ vertices, so $`\max(x,y)\ge(1-o(1))k`$. Consequently

```math
\exp\left(\left|\tfrac12\ln(y/x)\right|\right)
=\frac{\max(x,y)}{\sqrt{xy}}
\ge \frac{M-o(1)}{(1+2\gamma)L+o(1)}> e^\beta ,
```

a contradiction. For the second claim take a graph minimizing $`\alpha\omega`$ at order $n$ and its complement. Both have $`w_0\to M`$ by the inverse formula and $m=M$, so $`w_0\le b_0\le B(n)`$ implies $`x\sim\alpha`$ in each. Their signed logarithmic ratios therefore sum to $o(1)$, and the first claim keeps both away from zero.

The extra hypothesis $m=M$ in this last section is essential to the argument. Global upper-limit extraction by itself gives no information at orders where even the best normalized chromatic ratio stays well below $M$.

## A characterization at the diagonal upper exponent

Write $`\zeta(G)`$ for the cochromatic number of an individual graph, and $`h(G)=\max(\alpha(G),\omega(G))`$. The following assertions about **any** sequence of graphs of growing order $n$ are equivalent.

1. $`\zeta(G)\log n/n\to D`$.
2. There are induced subgraphs $H$ of order $`n-o(n)`$ with $`h(H)\le (1+o(1))(\log n)/D`$.
3. There are such subgraphs $H$ of order $`n-o(n)`$ in which every induced $J$ with $`\log|J|\sim\log n`$ satisfies

```math
h(J)\sim\frac{\log n}{D},\qquad
\zeta(J)\sim\frac{D |J|}{\log n}.
```

Here the sequence in the first condition need only approach the upper exponent. No convergence of the full Ramsey sequence is assumed.

To prove the first implication, fix $`\epsilon>0`$ and peel homogeneous sets of size greater than $`(1+\epsilon)n/\zeta(G)`$. If the fraction removed is $u$, the remainder $H$ has

```math
\zeta(H)\ge \zeta(G)(1-u/(1+\epsilon)).
```

Thus $`|H|\gg_\epsilon n/\log n`$. By the upper endpoint for $A$ we have $`\zeta(H)\le (D+o(1))|H|/\log |H|\le (1+o(1))(1-u)\zeta(G)`$. It follows that $u=o(1)$ for each fixed tolerance. Sending the tolerance slowly to zero as in the chromatic proof gives condition 2.

Under condition 2, the upper endpoint of the diagonal Ramsey exponents forces $`h(J)\ge(1-o(1))(\log |J|)/D`$, since $`|J|\le r(h(J))`$. The matching upper bound follows by inclusion in $H$. Now use $`|J|/h(J)\le\zeta(J)\le Z(|J|)`$. This proves condition 3, which implies condition 1 by taking $J=H$ and using monotonicity under restriction.

**Consequences for simultaneous extremizers.** The equality $D=M$ holds if and only if some sequence of graphs has $`b_0(G)\to M`$ and $`y/x\to1`$. The two cases follow from the deletion estimates.

* If $D=M$, take **any** sequence satisfying condition 1 and the subgraphs in condition 3. For all the indicated $J$ we have
  $`\alpha(J)\sim\omega(J)\sim(\log n)/D`$.
  Indeed their product is at least $`(\log |J|)^2/(M+o(1))^2`$ and both are bounded by $h(J)$. Consequently $`w_0(J)\to M`$ and $`b_0(J)\to M`$, and likewise for complements. Also $`|J|/\chi(J)\sim\alpha(J)`$ by the ratio of these two quantities $w_0(J)$ and $b_0(J)$. Sequences satisfying condition 1 exist by the upper endpoint for $A$.
* If $D\lt M$, every sequence with $`b_0(G)\to M`$ satisfies

```math
\liminf\left|\tfrac12\ln(y/x)\right|\ge\ln(M/D).
```

Indeed the earlier chromatic deletion gives $`\max(x,y)\ge(1-o(1))(\log n)/D`$ by applying the diagonal bound to the retained graph. Divide by $`\sqrt{xy}\sim(\log n)/M`$. This proves separation without assuming $m=M$ and completes the equivalence.

The deletion is significant. For example, start with witnesses of order $r(k)$ along a sequence attaining $D$ and add a disjoint clique of order $`\lfloor\sqrt{r(k)}\rfloor`$. The cochromatic exponent stays extremal by restriction and the upper bound on $Z$, whereas the untrimmed clique number is far above the logarithmic scale.
