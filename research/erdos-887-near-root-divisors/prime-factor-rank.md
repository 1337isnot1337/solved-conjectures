# Prime powers in a near-root divisor cluster

**Unconditional necessary conditions.** Fix $C>0$ and an integer $k\ge 2$. If there are $k$ distinct divisors in $(\sqrt n,\sqrt n+Cn^{1/4})$, then for all sufficiently large $n$ one has $\omega(n)\ge k+1$. Also, each exact prime power $p^e\parallel n$ is $O_C(n^{1/b_{k-1}})$, where $b_j=2\lfloor j/2\rfloor+2$. If $n$ is squarefree the stronger bound with $b_k$ holds. These bounds apply to arbitrary sets of $k$ offsets.

## Pairwise product estimates

Write the selected upper divisors as $d_1<\cdots<d_k$, put $e_i=n/d_i$, and set $T=n^{1/4}$. All $d_i,e_i$ are within $CT$ of $\sqrt n$. For $i<j$, write
```math
(d_i,e_i,d_j,e_j)=(ga,hb,gb,ha),
\qquad g=\gcd(d_i,d_j),\qquad \gcd(a,b)=1.
```
The equation $d_i e_i=d_j e_j$ gives the integer $h$. The ratio $d_j/d_i$ gives $b>a$. The positive difference of the pair sums gives $g>h$, since
```math
(d_j+e_j)-(d_i+e_i)=(g-h)(b-a).
```
The differences $d_j-d_i$, $e_i-e_j$, $d_j-e_i$ and $d_i-e_j$ are respectively $g(b-a)$, $h(b-a)$, $b(g-h)$ and $a(g-h)$. Thus each of the four integers $g,h,a,b$ is at most $cT$, where $c=2\max(1,C)$. Their product is $n$, so each is at least $c^{-3}T$.

For a prime $p^e\parallel n$ use its levels $1\le\ell\le e$ and give level $\ell$ the membership pattern specifying exactly the indices with $\ell\le v_p(d_i)$. Assign that level logarithmic weight $\log p$. The product of all levels with pattern $\sigma$ is the integer $x_\sigma$. Here pattern signs are $+1$ for membership and $-1$ otherwise. Projecting patterns onto two coordinates gives the four products $g,h,a,b$ above. For example the both-positive cell contains exactly the first $\min(v_p(d_i),v_p(d_j))$ levels at each $p$ and gives $g$. The both-negative cell gives $h$, and the other two cells give $a,b$.

For one coordinate the signed weight is $\log(d_i/e_i)$. For two coordinates the weight signed by the product of their signs is the logarithm of the ratio of two cell products to the other two. Both quantities have absolute value at most $8\log c$, by the cell bounds. The total weight is $\log n$.

## Largest prime powers

Project to any $j\ge1$ coordinates, fix a target pattern, and sign each coordinate by its agreement with that pattern. Let $S$ be the sum of those agreement signs. Consider $(1+S)^2$ when $j$ is odd, and $(1+S)^2-1$ when $j$ is even. Both functions are nonnegative on all patterns, in the even case because $S$ is even. Their value on the target is $(j+1)^2$ and $(j+1)^2-1$ respectively. Expanding and applying the one- and two-coordinate signed weight bounds gives total weight against these functions at most
```math
\begin{cases}
(j+1)\log n+8j(j+1)\log c,& j\text{ odd},
\\ j\log n+8j(j+1)\log c,&j\text{ even}.
\end{cases}
```
Each projected pattern product is therefore at most $c^8 n^{1/b_j}$.

Let $D$ be the least common multiple of all positive differences of the sums $d_i+e_i$. Those differences are less than $C^2$ by the [factor-sum identity](README.md). Put $M_p=v_p(D)$. At most one $i$ can have both $v_p(d_i)>M_p$ and $v_p(e_i)>M_p$, since two such indices would give a sum difference divisible by $p^{M_p+1}$. After dropping that coordinate, or any coordinate if there is no such index, the middle levels $M_p+1\le\ell\le e-M_p$ all have a common projected pattern. Thus $p^{\max(0,e-2M_p)}\le c^8 n^{1/b_{k-1}}$. The lost factor is at most $p^{2M_p}\le D^2$, bounded for fixed $C$ since every difference is a positive integer less than $C^2$. If $n$ is squarefree, each full prime power already lies in one full pattern and one can use $j=k$ directly.

## Rank bound for distinct primes

Divide all logarithmic level weights by $\log n$ to make a probability distribution. Write $w_p=e\log p/\log n$ for the probability of prime $p$. Conditional on $p$ the levels have equal weight. Let $V=(1,\sigma_1,\ldots,\sigma_k)$ be the vector of their signs with an initial coordinate one. The pairwise product bounds show $\mathbb E(VV^{\mathsf T})=I+o(1)$ as $n\to\infty$, entrywise for fixed $C,k$.

For each prime with a nonempty middle range, replace its at most $2M_p$ end levels by one of its middle patterns. For a prime with empty middle range replace all levels by one constant pattern. The total probability of modified levels is at most $2\log D/\log n=o(1)$. Write $V'$ for the modified sign vector. Each prime now has variability in at most one coordinate, so the conditional covariance of $V'$ given $p$ is diagonal. Also $\mathbb E(V'V'^{\mathsf T})=I+o(1)$.

Let $L_i$ be the average over primes of the smaller of the two conditional sign probabilities at coordinate $i$, after modification. Before modification it equals $\log\gcd(d_i,e_i)/\log n$. The smaller-probability function is 1-Lipschitz, so the modification changes $L_i$ by at most $2\log D/\log n$. Since $d_i>e_i$ and $\gcd(d_i,e_i)$ divides $d_i-e_i\lt cT$, it follows that $L_i\le 1/4+o(1)$. The average conditional variance at coordinate $i$ is at most $4L_i(1-L_i)\le 3/4+o(1)$ by concavity of $t(1-t)$ on the interval of possible smaller probabilities. The initial coordinate has conditional variance zero.

Let $u_p=\mathbb E(V'\mid p)$. The identity for conditional second moments gives
```math
\sum_{p\mid n}w_p u_pu_p^{\mathsf T}
=\mathbb E(V'V'^{\mathsf T})-\mathbb E\bigl(\mathop{\mathrm{Cov}}(V'\mid p)\bigr).
```
The right side is positive definite for all sufficiently large $n$: its first term tends to the identity in fixed dimension, and its subtracted diagonal term has norm at most $3/4+o(1)$. Each summand on the left has rank one. The left side has rank $k+1$, so $\omega(n)\ge k+1$.

## Relation to the full problem

This rules out all large six-divisor violations when $n$ has at most six distinct prime factors or has an exact prime power larger than $O_C(n^{1/6})$. The estimate on distinct primes does not bound the size of a cluster for integers with unbounded numbers of small prime factors. The fixed-offset surface non-density question from the [curve obstruction](six-offset-curves.md) remains open.

The use of products indexed by subsets follows the type of factorization used in Xiao's treatment of consecutive [Büchi pairs](https://arxiv.org/abs/2412.16740), §4. The pair-sum gaps here range over arbitrary positive integers in a fixed finite interval. In §3 of Xiao's proof, adjacent gaps equal to one force both transfer differences to equal one. That equality cannot be used for arbitrary offsets here. The probability argument above uses the bounded gaps and does not require either transfer difference to equal one.
