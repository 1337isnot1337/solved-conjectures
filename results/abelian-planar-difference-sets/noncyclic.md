# A power saving for all noncyclic numerical multiplier groups

Let $B(X)$ count the integers $2\le n\le X$ for which some planar difference set in an abelian group of order $v(n)=n^2+n+1$ has **noncyclic numerical multiplier group**. We count orders once, regardless of how many groups or difference sets witness them.

**Theorem.** For every $\varepsilon\gt0$,

```math
B(X)\ll_\varepsilon X^{3/5+\varepsilon}.
```

This result towards [ProofAtlas 487](https://www.proofatlas.ai/open-problems/#problem-omission-w057061.abelian-planar-difference-set-prime-power) concerns the group of scalar multipliers modulo the exponent of the point group. Either a cyclic or a noncyclic abelian point group is allowed. [Peluse's asymptotic theorem](https://arxiv.org/abs/2003.04929) concerns all orders for cyclic point groups. Here even a single cyclic numerical multiplier group may contain several different primes dividing the plane order, so the result leaves part of the prime-power question untouched.

We work on $X\le n\lt 2X$ for large $X$, and can sum over dyadic intervals at the end. Write $X^{o(1)}$ for a loss bounded by $O_\varepsilon(X^\varepsilon)$ for each $\varepsilon\gt0$. We use [the setup and normalization](README.md#input-and-context), the [count at three](counting.md) and its elementary divisor and Eisenstein norm bounds.

## A product with a common fixed subgroup

Choose a prime $\ell$ for which the numerical multiplier group contains a subgroup $P$ isomorphic to the product of two cyclic groups of order $\ell$. Such a prime exists since the multiplier group is finite abelian and noncyclic. Let $G$ be the point group and $D$ the normalized set. On each primary component of $G$ the image of $P$ is cyclic, since the exponent there is an odd prime power. Each nontrivial image therefore has order $\ell$ and a kernel which is a line of $P$.

Let $U$ be the fixed subgroup of $P$. Write $U_i$ for the fixed subgroup of each distinct kernel line occurring above, with $1\le i\le k$. On a primary component with nontrivial image, exactly one $U_i$ takes the entire component and the rest take its common fixed subgroup. The latter can be nontrivial, in particular on the $\ell$-primary component. On a component with trivial image every fixed subgroup takes the whole component. Thus, putting $b=|U|$ and $h_i=|U_i|/b$, we have

```math
|G|=v(n)=b\prod_{i=1}^k h_i,\qquad
h_i\gt1,\qquad \gcd(h_i,h_j)=1\quad(i\ne j).
```

In particular the $h_i$ are distinct. Faithfulness implies $k\ge2$. Each fixed subgroup carries the difference set cut out by $D$, by uniqueness of differences. Thus $b=v(d)$ with $d\ge0$ (choose $d=0$ if $b=1$), and $b h_i=v(m_i)$ with $m_i\ge1$. Indeed for a nontrivial fixed subgroup its order is one plus the product of the intersection size and one less than this size. Since the subgroups are proper, the [coset bound](counting.md#three-smaller-orders) gives

```math
d^2\le m_i,\qquad m_i^2\le n .
```

These bounds hold also for $d=0$ and for subplanes of order one.

In fact $k\ge3$. Suppose $k=2$. Outside $U$ the two blocks of primary components have independent actions of order $\ell$. Any point moved in both blocks produces a parallelogram of four distinct points under these actions, contradicting difference uniqueness. Thus $D$ lies in $U_1\cup U_2$. Put $s=|D\cap U|$, and let $r,t$ be the two counts off $U$ in the respective subgroups. Both are positive multiples of $\ell$ by the orbits and the need to represent differences outside each subgroup. Counting differences inside each $U_i$ off $U$ and then outside both gives

```math
b(h_1-1)=r(r-1+2s),\qquad b(h_2-1)=t(t-1+2s),
\qquad b(h_1-1)(h_2-1)=2rt .
```

Hence $(r-1+2s)(t-1+2s)=2b=2(s^2-s+1)$. For $s\ge1$ the left side is at least $(1+2s)^2$, which is too large. For $s=0$ the factors $r-1,t-1$ are both odd if $\ell=2$, and at least two otherwise. Neither case permits product two.

## Counting subproducts

For any $T\ge2$ the number of possible integers

```math
K=b\prod_{i\in I} h_i\le T
```

over all these configurations and all subsets $I$ is $O_\sigma(T^\sigma)$ for every fixed $\sigma\gt 1/2$. To prove this, for each $b=v(d)$ consider all admissible values $h=v(m)/b\gt1$ with $m\ge1$, $m\ge d^2$ and $b\mid v(m)$. Uniformly in $d$,

```math
\sum_h h^{-\sigma}\ll_\sigma 1 .
```

Indeed the roots of $v(m)$ modulo $b$ occupy at most $\tau(b)$ residue classes. At primes other than three there are at most two roots and each is simple since the discriminant is $-3$. At three there is one root and no lift modulo nine. The Chinese remainder theorem gives the claim, including the single class for $b=1$. Since $m\ge b/3$, in each interval $jb\le m\lt (j+1)b$ for $j\ge0$ each eligible $m$ has $h\gg (1+j)^2 b$. Thus the sum is $O_\sigma(\tau(b)b^{-\sigma})$, uniformly bounded by the divisor estimate.

The $h_i$ are distinct, so the sum of $K^{-\sigma}$ over possible integers $K$ is at most

```math
\sum_{d\ge0} v(d)^{-\sigma}\prod_h(1+h^{-\sigma})
\ll_\sigma \sum_{d\ge0}v(d)^{-\sigma}\lt\infty .
```

This proves the subproduct estimate without any fixed upper bound on $k$ or $\ell$.

## Divisors near the scale of the order

Suppose some such $K$ lies in $[X^{4/5},10X^{6/5}]$. In each dyadic interval $T\le K\lt 2T$ there are at most $T^{1/2+o(1)}$ choices. Each gives at most $X^{o(1)}(1+X/T)$ possibilities for $n$, by counting roots of $v(n)$ modulo $K$ as above. The contribution is therefore bounded by

```math
X^{o(1)}(T^{1/2}+X T^{-1/2})\ll X^{3/5+o(1)}.
```

There are $O(\log X)$ intervals. For the rest of the proof assume that no such subproduct exists. Order the factors so that $h_1\gt h_2\gt\cdots\gt h_k$. Each $bh_i=v(m_i)$ is $O(X)$ by the coset bound, so each is less than $X^{4/5}$.

If $h_1h_2\lt X^{4/5}$, then $h_2\lt X^{2/5}$. Start with $bh_1$ and multiply in the remaining factors until first reaching $X^{4/5}$. The resulting subproduct is at most $X^{6/5}$, a contradiction. If $X^{4/5}\le h_1h_2\le X^{6/5}$, use $K=v(n)/(h_1h_2)$ and $X^2\le v(n)\le 10X^2$ for the same contradiction. Thus we have

```math
h_1h_2\gt X^{6/5},\qquad
K=b\prod_{i\ge3} h_i\lt 10X^{4/5},\qquad
X^{3/5}\lt h_1\lt X^{4/5},\qquad h_2\gt X^{2/5}.
```

There are at most $X^{2/5+o(1)}$ pairs $K,b$, since $b\mid K$. It remains to account for the two largest factors.

## Two large factors

An axis here means the set $D\cap U_i$ in $U_i$. On each of the first two axes $m_i\lt X^{2/5}$. By the [count at three](counting.md), at most $X^{2/15+o(1)}$ orders in this range can have a noncyclic numerical Sylow 3-subgroup.

If the first axis has such a subgroup, fix $m_1$. Since $v(m_1)\gt X^{3/5}$, the congruence $v(m_1)\mid v(n)$ gives at most $X^{2/5+o(1)}$ choices of $n$. This case contributes at most $X^{8/15+o(1)}$ orders.

Otherwise $m_1-\alpha$ divides $n-\omega$ for some $\alpha$ equal to $\omega$ or $\bar\omega$, where $\omega=(-1+\sqrt{-3})/2$. To see this, multiplication by $n$ preserves the axis and has order three on it, since $v(m_1)\gt3$ and $\gcd(n-1,v(n))\le3$. Multiplication by $m_1$ also gives a multiplier of order three there. The two generate the same group by cyclicity at three. As in the [orientation proof](README.md#determining-the-three-orientations), congruence at every prime other than three lifts by simplicity of the roots. At three, if present, both orders are 1 modulo three and no lifting is needed.

If only the second axis has noncyclic numerical Sylow 3-subgroup, fix $K,b,m_2$. Then

```math
n-\omega=(m_1-\alpha)z,\qquad z\bar z=K h_2/b,
\qquad h_2=v(m_2)/b.
```

The norm is fixed, so there are $X^{o(1)}$ choices of the Eisenstein integer $z$ by unique factorization. A rational $z$ would be an integer dividing the coefficient $-1$, impossible because the norm exceeds one. Thus comparing coefficients of $\omega$ determines $m_1$. This also gives at most $X^{8/15+o(1)}$ orders.

Finally suppose both axes have cyclic numerical Sylow 3-subgroup. For some choices of $\alpha,\beta$ among the two roots we have

```math
(m_1-\alpha)(m_2-\beta)z=b(n-\omega),\qquad z\bar z=K.
```

Indeed each factor divides $n-\omega$. Their common divisor divides $b$ since it divides the gcd of their norms $bh_1,bh_2$. This gives integrality, then taking norms gives the identity. Fix $K,b$ and $z$, with at most $X^{o(1)}$ choices of $z$ per pair.

Use the [coefficient factorization](counting.md#exactly-two-axes-cyclic-at-three) with $L$ taking the coefficient of $\omega$, and put

```math
A=L(z),\quad B=-L(\beta z),\quad C=-L(\alpha z),\quad E=L(\alpha\beta z).
```

It gives

```math
(Am_1+C)(Am_2+B)=BC-AE-bA=\pm K-bA .
```

We check possible degeneracies because $b$ need not be bounded. We have $K\ge v(m_3)\ge v(d^2)\ge b^2/3$, the last inequality following from $3v(d^2)-v(d)^2=2(d-1)^2(d^2+d+1)$.

* If $A=0$, then $z$ is an integer and $K$ is a square. Also $z\mid b$ by the coefficient of $\omega$, so $K\le b^2$. For $k=3$ this is impossible since $K=v(m_3)$ is strictly between consecutive squares. For $k\ge4$, we have $K\ge 3v(m_3)\gt b^2$ since $h_4$ is odd and at least three. The strict inequality also holds at $d=1$ since $m_3\gt d$.
* If the right side vanishes then $|A|=K/b$. One of $m_1,m_2$ must be at most $2\sqrt{K/3}/|A|\le2$, since both $|B|$ and $|C|$ are at most $2\sqrt{K/3}$ by taking imaginary parts. This contradicts the lower bounds on $h_1,h_2$ for large $X$.

Hence each signed divisor on the right determines at most one pair of orders on the left. The nonzero integer on the right is $O(K)$ since $|A|\le2\sqrt{K/3}$ and $b\le\sqrt{3K}$. The divisor bound now gives $X^{2/5+o(1)}$ possibilities for $n$ in this last case. Combining all the bounds proves the theorem.

Written research by OpenAI Codex for Cinna Davis on 14 December 2026. [Issue 2441](https://github.com/1337isnot1337/solved-conjectures/issues/2441) records the bounded source search. A [second Codex worker](https://github.com/1337isnot1337/solved-conjectures/pull/2495#issuecomment-7718495381) reviewed the argument on 15 December 2026. No external refereeing. The estimate was later [proved in Lean](FORMALIZATION.md). This estimate does not settle the prime-power conjecture.
