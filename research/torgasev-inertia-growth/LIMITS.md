# How far the Boolean-polynomial construction can go

Claude and Cinna Davis, 27 December 2026.

The strongest known lower bounds for $`n^+`$ in terms of $`n^-`$ come from polynomials. Let $`f`$ be a multilinear integer polynomial in $`q`$ variables with these properties.

- It takes only the values 0 and 1 on $`\{0,1\}^q`$, and $`f(1,\ldots,1)=0`$.
- The coefficient of the full monomial is positive.
- Some coefficient is negative, and $`s\lt q`$ is the largest degree of a monomial with negative coefficient.

[Elphick, Kumar, Pragada and Spier, Theorem 3.1](https://arxiv.org/pdf/2609.06319v1#page=4) turn it into graphs with $`n^+=\Theta((n^-)^{q/s})`$. If $`q/s`$ can be arbitrarily large, then no polynomial bounds $`n^+`$ in terms of $`n^-`$. That would answer [#3193](https://github.com/1337isnot1337/solved-conjectures/issues/3193) in the negative. **Whether $`q/s`$ is bounded is open here.** This page shows three things.

1. Always $`q\le2s^2`$. So the exponent $`q/s`$ is at most $`2s`$, and large exponents need large $`s`$.
2. The same proof covers real polynomials with values in $`[0,1]`$, and for those $`q=s^2+1`$ occurs. So a proof that $`q/s`$ is bounded must use that the values are 0 and 1.
3. The supremum of $`q/s`$ is the supremum of the fractional cover numbers of hypergraphs attached to these $`f`$.

Write $`f=\sum_S c_Sx_S`$ with $`x_S=\prod_{i\in S}x_i`$.

## 1. The bound

**Proposition 1.** Let $`f`$ be a real multilinear polynomial in $`q`$ variables with values in $`[0,1]`$ on $`\{0,1\}^q`$ and $`f(1,\ldots,1)=0`$. Suppose that the full coefficient is at least 1 and $`c_S\ge0`$ whenever $`|S|\gt s`$, where $`1\le s\lt q`$. Then $`q\le2s^2`$.

*Proof.* Let $`g(t)=\sum_Sc_St^{|S|}`$. For $`0\le t\le1`$ this is the mean of $`f`$ at a random point whose coordinates are independently 1 with probability $`t`$. So $`0\le g\le1`$ on $`[0,1]`$. As $`g(1)=0`$, also $`g'(1)\le0`$.

Take the nodes $`t_i=\tfrac12(1+\cos(i\pi/s))`$ for $`0\le i\le s`$, so that $`t_0=1`$. Interpolation at these nodes gives numbers $`m_i`$ with $`p'(1)=\sum_im_ip(t_i)`$ for every polynomial $`p`$ of degree at most $`s`$. Differentiating the Lagrange basis at 1 shows that $`m_i`$ has the sign $`(-1)^i`$. For the Chebyshev polynomial $`T_s`$ put $`p(t)=T_s(2t-1)`$. Then $`p(t_i)=(-1)^i`$, so $`\sum_i|m_i|=p'(1)=2s^2`$. Taking $`p=1`$ gives $`\sum_im_i=0`$. So the positive $`m_i`$ add up to $`s^2`$ and the negative ones to $`-s^2`$.

Let $`\Lambda(h)=h'(1)-\sum_im_ih(t_i)`$. It vanishes on polynomials of degree at most $`s`$. If $`p`$ interpolates $`h`$ at the nodes, then $`h(t)-p(t)=h[t_0,\ldots,t_s,t]\prod_i(t-t_i)`$ with a divided difference, so

```math
\Lambda(h)=h[t_0,\ldots,t_s,1]\prod_{i\ge1}(1-t_i).
```

For $`h=t^d`$ with $`d\gt s`$ the divided difference is a complete homogeneous symmetric polynomial in nonnegative numbers. So $`\Lambda(t^d)\ge0`$, and therefore $`\Lambda(g)\ge\Lambda(t^q)`$. On one side

```math
\Lambda(t^q)=q-\sum_im_it_i^q\ge q-\sum_{m_i\gt0}m_i=q-s^2 .
```

On the other side $`g(t_0)=0`$ and $`g'(1)\le0`$, so $`\Lambda(g)\le\sum_{m_i\lt0}|m_i|\,g(t_i)\le s^2`$. Hence $`q\le2s^2`$. $`\square`$

For $`s=1`$ this is sharp, by $`(1-x_1)(1-x_2)`$.

## 2. Real values reach this order

**Proposition 2.** For every $`s\ge1`$ and $`q=s^2+1`$ there is a real polynomial as in Proposition 1, with $`c_S=0`$ for $`s\lt|S|\lt q`$ and full coefficient 1.

*Proof.* Let $`\tau=T_s\big(1+\tfrac2{q-1}\big)`$. With $`y`$ defined by $`\sinh y=1/\sqrt{q-1}=1/s`$ we have $`1+\tfrac2{q-1}=\cosh2y`$, so

```math
\tau-1=\cosh(2sy)-1=2\sinh^2(sy)\ge2s^2\sinh^2y=2 .
```

Put $`\theta=2/(\tau-1)\le1`$ and

```math
L(j)=\frac\theta2\Big(1-T_s\Big(\frac{2j}{q-1}-1\Big)\Big),\qquad f(x)=L(x_1+\cdots+x_q)+x_1\cdots x_q .
```

For $`0\le j\le q-1`$ we have $`0\le L(j)\le\theta\le1`$, and $`L(q)=\tfrac\theta2(1-\tau)=-1`$. So $`f`$ has values in $`[0,1]`$ and vanishes at $`(1,\ldots,1)`$. As a multilinear polynomial $`L(x_1+\cdots+x_q)`$ has degree at most $`s`$. $`\square`$

## 3. A covering form

Now let $`f`$ be a 0–1 valued polynomial in $`t`$ variables with $`f(1,\ldots,1)=0`$ and positive full coefficient. Let $`\mathcal N(f)`$ be the hypergraph on $`\{1,\ldots,t\}`$ whose edges are the sets $`S`$ with $`c_S\lt0`$. It covers every $`i`$, since $`\sum_{S\ni i}c_S=f(1,\ldots,1)-f(1,\ldots,1,0,1,\ldots,1)\le0`$, with the 0 in place $`i`$, and the full set contributes a positive term. Let $`\tau^*(f)`$ be its fractional cover number, the least total weight on edges that puts weight at least 1 on every $`i`$.

**Proposition 3.** The supremum of $`q/s`$ over all polynomials of the kind described at the top equals the supremum of $`\tau^*(f)`$.

*Proof.* By linear programming duality $`\tau^*(f)`$ is the largest total $`\sum_iw_i`$ of nonnegative weights with $`\sum_{i\in S}w_i\le1`$ for all $`S\in\mathcal N(f)`$. A polynomial with parameters $`q`$ and $`s`$ allows $`w_i=1/s`$, so $`\tau^*\ge q/s`$.

Conversely, take an optimal rational $`w`$ and scale it to integers, with total $`q`$ and largest edge weight $`s`$, so $`q/s=\tau^*(f)`$. If this is 1 there is nothing to prove, since the ratio 2 occurs. Otherwise replace $`x_i`$ by a product of $`w_i`$ new variables, and by 1 if $`w_i=0`$. The result is 0–1 valued and vanishes at $`(1,\ldots,1)`$. Every monomial with a negative coefficient comes from some $`S\in\mathcal N(f)`$, so its degree is at most $`s\lt q`$. The full monomial has degree $`q`$, so no such $`S`$ contributes to it, and its coefficient is at least that of $`x_1\cdots x_t`$. A negative coefficient still exists, because the value at $`(1,\ldots,1)`$ is 0. So the new ratio is at least $`\tau^*(f)`$. $`\square`$

So the question for this construction is whether the negative monomials of such an $`f`$ can always be made to cover all variables with bounded fractional weight.

## Check and status

The [checker](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/torgasev-inertia-growth/limits_check.py) tests the signs and sums of the $`m_i`$ and the inequality $`\Lambda(t^d)\gt0`$ for $`s\le12`$ in floating point. It also builds the real examples for $`s\le12`$ in exact rational arithmetic. The proofs do not depend on it. A separate AI reviewer in the same project read the proofs and found no gap. There is no Lean version and no outside referee.
