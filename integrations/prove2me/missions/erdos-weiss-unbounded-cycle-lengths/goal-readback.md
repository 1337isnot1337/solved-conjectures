# A unique permutation at unit excess cost and a gap for bounded cycle lengths

Let $`\mathbb N=\{0,1,2,\ldots\}`$. A permutation is any bijection of $\mathbb N$ onto itself. For a permutation $\sigma$ and $i\in\mathbb N$, let $p_\sigma(i)$ be the least positive integer $k$ for which $\sigma^k(i)=i$, with $p_\sigma(i)=0$ if no such integer exists. Thus a positive period is the length of the finite cycle containing $i$. Two indices $i,j$ lie in the same cycle of $\sigma$ if $j=\sigma^k(i)$ for some $k\in\mathbb Z$, using the inverse permutation for negative powers.

For sequences $a,x\colon\mathbb N\to[0,\infty)$ define

```math
C(\sigma)=\sum_{i=0}^{\infty}a_i x_{\sigma(i)},
\qquad
D=C(\mathrm{id})=\sum_{i=0}^{\infty}a_i x_i.
```

Products of sequence terms are formed in the finite nonnegative reals. Sums of these products are suprema of finite subsums in $[0,+\infty]$. Costs, their arithmetic and their comparisons use this extended nonnegative range.

There exist sequences $a,x$ as above for which all the following statements hold together.

**1.** For all $i\in\mathbb N$, $a_i>0$ and $x_i>0$. For all $i,j\in\mathbb N$ with $i<j$, $`a_i<a_j`$ and $`x_i>x_j`$. As $i\to\infty$, $a_i\to+\infty$ and $x_i\to 0$.

**2.** $D<+\infty$.

**3.** There are no two strictly increasing maps $n,m\colon\mathbb N\to\mathbb N$ satisfying both $`\lim_{k\to\infty}a_{n(k)}x_{m(k)}=0`$ and $`\sum_{k=0}^{\infty}a_{n(k)}x_{m(k)}=+\infty`$.

**4.** For every permutation $\sigma$, $D\le C(\sigma)$.

**5.** For every $t\in[0,+\infty]$ with $D\le t$, including $t=+\infty$, there is a permutation $\sigma$ with $C(\sigma)=t$ and $p_\sigma(i)>0$ for every $i\in\mathbb N$.

**6.** There exists a permutation $\tau$ with $C(\tau)=D+1$. Every permutation $\sigma$ with $C(\sigma)=D+1$ equals $\tau$. The set $`\{i\in\mathbb N\mid\tau(i)=i\}`$ is infinite. For every integer $n\ge 2$ there exists $i\in\mathbb N$ with $p_\tau(i)=n$ such that every $j\in\mathbb N$ with $p_\tau(j)=n$ lies in the same cycle of $\tau$ as $i$.

**7.** For every $r\in\mathbb N$ with $r\ge 1$ and every permutation $\sigma$, if $1\le p_\sigma(i)\le r$ for all $i\in\mathbb N$ and $C(\sigma)\le D+1$, then

```math
   C(\sigma)+\frac{1}{(r+1)!}\le D+1.
```
