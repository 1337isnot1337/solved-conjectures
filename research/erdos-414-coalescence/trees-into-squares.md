# Every finite rooted tree occurs in the ancestors of a square

**Partial theorem for Erdős 414.** Let $h(n)=n+\tau(n)$. Fix a finite rooted tree with $m\ge1$ nonroot vertices, with every edge directed from child to parent. For either prescribed parity there are $\gg_{\mathcal T}Y/(\log Y)^{2m}$ positive roots $s\le Y$ of that parity for which one can assign distinct positive integers to the vertices, assign $s^2$ to the root, and realize every edge by one application of $h$. All vertex labels are within a distance depending only on the tree and chosen parity below or at $s^2$.

In particular, squares of either parity have unbounded indegree, and some have complete binary trees of arbitrarily prescribed finite depth among their ancestors. Each such tree flows through a parity-changing square. These are embedded trees, so a vertex may have additional predecessors. The [two-deficit construction](square-predecessors.md) gives a sharper count for a single incoming edge. Li's dynamic gate requires an ancestor below the preceding square frontier. The bounded offsets here only give ancestors in the same preceding annulus for sufficiently large roots. [Full problem](https://www.erdosproblems.com/414) · [Li, Proposition 12.3](https://arxiv.org/abs/2606.17926)

## A sieve input with a degree-only bound

For each $D\ge1$ there is an integer $R(D)$ with the following property. If $P\in\mathbb Z[X]$ has degree $D$, positive leading coefficient and no fixed prime divisor, then for $\gg_D H/(\log H)^D$ integers $H\lt n\le2H$ the positive integer $P(n)$ has at most $R(D)$ prime factors counted with multiplicity. The threshold for $H$ may depend on $P$. In fact all its prime factors can be required to exceed $H^{\theta_D}$, for some $\theta_D>0$.

To recall the uniformity, the number $\rho(p)$ of roots modulo a prime is at most $D$ and is strictly smaller than $p$. For squarefree $d$, the remainder in counting $d\mid P(n)$ after the term $H\rho(d)/d$ is $O(\rho(d))$, by the Chinese remainder theorem. Through level $H^{1/2}$ the absolute errors sum to $H^{1/2+o(1)}$ since $\rho(d)\le D^{\omega(d)}$. The sieve dimension bound has constants depending only on $D$: majorize $\rho(p)$ by $\min(D,p-1)$ and use Mertens' product estimate. The lower-bound fundamental lemma with sieve limit $H^{\theta_D}$ for sufficiently small $\theta_D$ therefore gives a constant times $H\prod_{p\le H^{\theta_D}}(1-\rho(p)/p)\gg_D H/(\log H)^D$. Eventually $P(n)\le H^{D+1}$, giving the asserted $R(D)$. [Koukoulopoulos, *The Distribution of Prime Numbers*, Theorem 19.1](https://dms.umontreal.ca/~koukoulo/documents/publications/primes.pdf) · [Lagarias, fundamental lemma of the combinatorial sieve](https://websites.umich.edu/~lagarias/675notes/Estimate5-2015.pdf)

## Choosing the available scales

Set $T=2^{R(2m)}$. List every vector in $`\{1,\ldots,T\}^m`$ as a column $(t_{1j},\ldots,t_{mj})$. There are finitely many columns. We will choose one scale *after* the cofactors of all $m$ vertices have been seen.

For each column choose positive odd squarefree integers $A_j$ and $B_j=A_j+2$. All these integers have pairwise disjoint prime supports. Require that $A_j$ has between $T$ and $T+R(2)$ prime factors and $B_j$ has between 3 and $3+R(2)$. Require also that every support prime exceed $100(T+R(2)+m+3)$.

Here is a construction. For a new column designate $T$ fresh large primes to divide $A$ exactly once and three more to divide $A+2$ exactly once. Impose $A\equiv p\pmod{p^2}$ or $A\equiv p-2\pmod{p^2}$ respectively. At every prime up to the stated bound and every previously used prime, choose $A$ avoiding both 0 and $-2$ modulo that prime. This works at 2 by taking $A$ odd. In the resulting progression divide the two linear forms by their respective products of designated primes. Their product has no fixed prime divisor. At the specified primes this follows from the exact congruences, and at every remaining prime there are at most two roots. Apply the degree-two sieve input. Among the surviving values we may discard those for which either remaining linear factor is divisible by $p^2$ for a prime $p>H^{\theta_2}$. Each form is primitive, has size $O(H)$ on this parameter interval and contributes $O(H^{1-\theta_2}+\sqrt H)$ exceptions by summing $H/p^2+1$ up to $O(\sqrt H)$. Its coefficients are fixed during this limit. The surviving values meet all requirements. Finally $\gcd(A,A+2)=1$ because $A$ is odd.

Put $U_0=\prod_j A_j$ and $U_j=U_0 B_j/A_j$. For each row $i$ we construct a positive odd integer $g_i$ supported on these primes, such that

```math
 b_i=\frac{\tau(g_i U_0^2)}{U_0^2}\in\mathbb N,\qquad
 t_{ij}\frac{\tau(g_i U_j^2)}{U_j^2}=b_i\quad\hbox{for every column }j.
```

Moreover every $b_i$ is coprime to every support prime. The factorization identity is the part that lets a single scale work for all edges.

Fix a row and column, and write $t=t_{ij}$. Changing $U_0$ to $U_j$ adds 2 to the exponent of each prime of $B_j$ in $g_iU_0^2$, and subtracts 2 at each prime of $A_j$. There is no change at any other column. Assign the exponents of $g_i$ as follows.

- At two primes of $B_j$ put exponent $A_j-1$. Each contributes $(A_j+2)/A_j$ to the ratio of divisor counts.
- At the other $n\ge1$ primes of $B_j$ use exponents $2k-1$, once each for $k=n,\ldots,2n-1$. Their ratios are $(k+1)/k$ and their product is 2.
- At $t-1$ primes of $A_j$ use exponents $2k-1$ for $k=1,\ldots,t-1$. The baseline includes the extra $A_j^2$ from $U_0^2$. Their ratios when that factor is removed are $k/(k+1)$, with product $1/t$.
- At the remaining $n'\ge1$ primes of $A_j$ use exponents $2k-1$ for $k=n',\ldots,2n'-1$. Their ratios multiply to $1/2$.

The column contributes $(B_j/A_j)^2/t$ to the ratio of divisor counts, proving the second identity from the first. In the baseline divisor count the first two primes of each $B_j$ contribute exactly $A_j^2$. These factors cancel $U_0^2$ in the denominator. Every remaining factor in $b_i$ is a positive integer smaller than the chosen lower bound for support primes, by the bounds on the sizes of the supports. This proves both integrality and coprimality. The identities adapt the use of adjustable prime-power exponents in divisor-ratio arguments to a finite array of simultaneous equalities. [Eberhard, *Ratios of consecutive values of the divisor function*](https://arxiv.org/abs/2505.00727)

## Installing the tree and the exact valuations

Index the root by 0 and order the other vertices so that the parent $p(i)$ has smaller index than $i$. Write $e=1$ for odd roots and $e=2$ for even roots. Set $D_0=0$. Recursively choose positive integers $z_i$ and distinct increasing deficits

```math
 D_i=D_{p(i)}+\tau(e^2)b_i z_i .
```

For every support prime $p$, put $a=v_p(g_i)\ge1$ and impose $D_i\equiv1-p^a\pmod{p^{a+1}}$. At every prime $p\le2m$, including 2, impose $D_i\equiv0\pmod p$. At the small primes it suffices to take $z_i$ a multiple of their product, by induction on parents. At each support prime the coefficient $\tau(e^2)b_i$ is a unit. The Chinese remainder theorem therefore allows arbitrarily large $z_i$ satisfying all conditions. Take $D_i$ greater than all earlier deficits.

Next choose a different auxiliary prime $q_i$ for each row, outside the supports, larger than all deficits and $2m$, and congruent to 1 modulo $4\prod_i D_i$ (the product here runs over nonroot vertices). Dirichlet's theorem supplies these primes. Each $D_i$ is a nonzero square modulo $q_i$ by quadratic reciprocity, including the factor 2 when a deficit is even since the modulus is then divisible by 8. Put

```math
 g'_i=g_i q_i^{e^2z_i-1}.
```

We may take $z_i\ge2$. Choose a common arithmetic progression of positive odd $x$ as follows. At each support prime take $x\equiv1$ modulo the largest of the imposed powers $p^{v_p(g_i)+1}$. At every small prime take $x\equiv1\pmod p$. At $q_i$ choose a square root of $D_i+g'_i$ modulo $q_i^{e^2z_i}$. A simple root modulo $q_i$ lifts because $q_i$ is odd and $q_i\nmid D_i$. These conditions use disjoint primes.

It follows that $Q_i=(x^2-D_i)/g'_i$ is integral and coprime to $eU_0\prod_j B_j$ and to $g'_i$. At a support prime the valuation of the numerator is exactly $v_p(g_i)$, and at $q_i$ it is exactly $e^2z_i-1$. At a different $q_j$ the numerator is a unit since the distinct deficits are incongruent there. At each small prime it is a unit as well. Take the progression step to be the product of the indicated prime powers. In its integer parameter the $Q_i$ are integer polynomials, since the step is a multiple of each $g'_i$. Their product has no fixed prime divisor. At the primes of the step this follows from the unit checks for every row. At every other prime the leading coefficients are units, and at most $2m$ roots are prohibited, fewer than the prime.

## Selecting one scale for the entire tree

Apply the sieve with degree $2m$ to $\prod_i Q_i$ in the progression parameter. Take the parameter sufficiently large for all factors to be positive. For each surviving $x$ the vector $(\tau(Q_i))_{i=1}^m$ occurs in our list, since $\tau(n)\le2^{\Omega(n)}$. Select its column $j$ and write $u=eU_j$. Assign the label $u^2(x^2-D_i)$ to vertex $i$, including the root label $(ux)^2$. By the coprimalities and the scale identities,

```math
 \tau\big(u^2(x^2-D_i)\big)
 =\tau(g_iU_j^2)\,\tau(e^2)\,(e^2z_i)\,t_{ij}
 =u^2\tau(e^2)b_i z_i
 =u^2(D_i-D_{p(i)}).
```

Adding this increment gives exactly the assigned parent label. All labels are distinct, and $s=ux$ has the chosen parity. The finite list of scales and deficits bounds every distance to the square independently of $x$. To count roots, take a dyadic parameter interval of length comparable to $Y$ with a sufficiently small fixed proportionality constant so that every possible $ux$ is at most $Y$. Each root has at most one preimage $x$ per scale. The sieve lower bound yields the theorem.

**Dynamical gap.** A path of any prescribed finite depth can now end at a square. The starting labels depend on that depth and on the square. This supplies neither an ancestor from a prescribed older frontier nor a merger for two prescribed starting values.

[Exact sample checks for the simultaneous divisor identities](check_tree_scales.py)
