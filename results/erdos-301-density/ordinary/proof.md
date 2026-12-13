# A three-summand bound for reciprocal-free sets

[Sources and scope](README.md) · [Second moment](second-moment.md) · [Earlier density theorem](../proof.md)

For $`A\subseteq\{1,\ldots,N\}`$ forbid

```math
 \frac1{n_0}=\sum_{i=1}^k\frac1{n_i}
 \qquad(n_0,\ldots,n_k\in A\text{ distinct}).
```

**Theorem.** Forbidding just $k=3$ gives $`|A|\le (3/4+o(1))N`$. Forbidding $k=2,3$ gives

```math
 |A|\le\left(\frac{179}{240}+o(1)\right)N .
```

In the second assertion we only use the two-summand identities obtained by scaling $`1/6=1/10+1/15`$. The bound therefore applies to [Erdős 301](https://www.erdosproblems.com/301), which forbids every $`k\ge2`$. The ordinary limit and its numerical value remain open here.

The main point is that we can test a set against identities that look, **one denominator at a time**, like the forbidden repetition $`1/n=3/(3n)`$. The actual denominators in the test are distinct. We can keep the same prescribed small-prime valuations throughout. Large primes dividing precisely two denominators allow us to do this without putting too much weight on rare integers.

## 1. An interval inequality

Pass to any subsequence with limiting density and then to a further subsequence along which the following limits exist. For a half-open interval $I$ in $(0,1]$ and a condition $B$ on finitely many prime valuations, put

```math
 F(I,B)=\lim_{N\to\infty}
 \frac1N\#\{n\in A:n/N\in I,\ n\text{ satisfies }B\}.
```

First take rational endpoints and conditions given by finitely many divisibility tests and Boolean operations. This countable family suffices, and one may extend to all endpoints by the interval length bound. Write $\nu$ for the product law on prime valuations, with $`\nu(v_p=j)=(1-1/p)p^{-j}`$. Thus $`F(I,B)\le |I|\nu(B)`$ by periodicity.

We will prove that under the three-summand prohibition

```math
 L(I,B):=|I|\nu(B)-F(I,B)-F(I/3,B)\ge0.
 \tag{1}
```

In particular $`L(I,B)\le L(I,\ast)`$, where $\ast$ imposes no condition, by applying (1) to the complement. The divisibility condition on the last term is tested on the actual smaller integer.

First deduce the bounds. Take $`J=(1/3,1]`$ and the intervals $`J_h=9^{-h}J`$ for $`h\ge0`$. Together with their copies divided by three they partition $(0,1]$. The lengths of the $J_h$ sum to $3/4$. By (1) the limiting density is

```math
 \frac34-\sum_{h\ge0}L(J_h,\ast) .
```

The tail at large $h$ is controlled by the total remaining length. This gives the first bound.

Now take $`I_h=9^{-h}(1/18,1/15]`$ and $`j\in\{6,10,15\}`$. The intervals $j I_h$ are disjoint and contained in $J_h$. On writing $B_j$ for divisibility by $j$, we get

```math
 \sum_j F(j I_h,B_j)\le 2|I_h|,\qquad
 \sum_j F(j I_h/3,B_j)\le 2|I_h|/3.
```

Indeed the three integers $6m,10m,15m$ contribute at most two for each integer $m$ with $`m/N\in I_h`$, and likewise for $I_h/3$. Since $`\nu(B_j)=1/j`$,

```math
 L(J_h,\ast)\ge\sum_j L(jI_h,B_j)
 \ge 3|I_h|-2|I_h|-2|I_h|/3=|I_h|/3.
```

Summing saves $`(1/270)(9/8)=1/240`$.

## 2. The distribution we need

Fix $`P\ge5`$ above the primes used in $B$. Take $`0\lt\delta\lt1/100`$. We will construct, for large integers $H$, random positive integers $M_0,M_1,M_2,M_3$ with

```math
 \frac1{M_0}=\frac1{M_1}+\frac1{M_2}+\frac1{M_3},
 \qquad 3(1-5\delta)\le M_j/M_0\le3(1+5\delta)
 \quad(1\le j\le3).
 \tag{2}
```

All four are distinct. Their prime factors lie in $`(P,Z_H]`$ for a finite $Z_H$ tending to infinity. For each position $i$ let $\mu_{i,H}$ be the law of its prime valuations in that range, extended with independent $\nu$ coordinates elsewhere. We require two properties.

1. Its density relative to $\nu$ is bounded in $L^2(\nu)$ uniformly in $H$, with the bound allowed to depend on $P,\delta$.
2. On every fixed finite set of primes the law tends in total variation to $\nu_P$, the law $\nu$ conditioned on $`v_p\le1`$ for all $p>P$.

In fact this conditioning has probability $`\prod_{p>P}(1-p^{-2})`$ tending to one as $P$ grows. The two properties imply convergence of integrals of any **fixed** bounded measurable function to its integral under $\nu_P$. Approximate the function in $L^2(\nu)$ by bounded functions of finitely many coordinates and use Cauchy–Schwarz, also for the bounded density of $\nu_P$.

Here is how this proves (1). For each fixed $I$ there is a measurable function $`0\le f_I\le |I|`$ with $`F(I,B)=\int_B f_I\,d\nu`$ for all the conditions above. For example, on the partition by divisibility by the first $m$ integers, put the value $`F(I,C)/\nu(C)`$ on each positive-measure cell $C$. These functions are bounded in $L^2$ and each projects orthogonally to the preceding one by averaging on its cells. The squared norms increase to a finite limit, so by Pythagoras the functions are Cauchy. Their limit has the asserted properties.

Suppose $B$ has positive measure. Take $I=(a,b]$ strictly inside $(0,1)$ and $\delta$ small enough for the following intervals to lie in $(0,1]$. For fixed $H$ and a sample of the $M_i$, choose $g$ uniformly among the positive integers with

```math
 gM_0/N\in I/3,\qquad B(g),\qquad
 p\nmid g\quad(P\lt p\le Z_H).
```

For all sufficiently large $N$ these choices exist by periodicity. Each integer $gM_i$ is then uniform in its interval with $B$ and with valuations on $`(P,Z_H]`$ exactly as specified by $M_i$. Indeed those conditions on an integer recover $g$ by division by $M_i$. The interval for $i=0$ is $I/3$, and those for $i=1,2,3$ differ from $I$ in length of symmetric difference by $`O(\delta)`$. Replacing them by $I$ when evaluating individual inclusion probabilities costs $`O(\delta/|I|)`$ in the limit, uniformly in the valuation cell, by counting the cell on both intervals. Here $N$ tends to infinity first with $H$ fixed.

At most three of the four integers can lie in $A$. Average the individual probabilities, using the finite support for each $H$, to obtain

```math
 \frac{3}{|I|\nu(B)}\int_B f_{I/3}\,d\mu_{0,H}
 +\frac{1}{|I|\nu(B)}\sum_{i=1}^3\int_B f_I\,d\mu_{i,H}
 \le 3+O(\delta/|I|).
```

First let $H$ tend to infinity. Then let $P$ tend to infinity and $\delta$ tend to zero. This proves (1), also for endpoint intervals by approximation. Null conditions contribute zero directly.

**Disjoint identities.** These same properties also give a limitation of the [tree removal](../tree-removal.md) and [common-position removal](https://github.com/1337isnot1337/solved-conjectures/blob/83285432c65ed24e351b87a437da9a0d9ed38010/research/erdos-301-density/crossing/common.md) methods. For every $Y$ and all sufficiently large $N$ there are $`\gg N`$ disjoint identities (2) scaled into $[1,N]$ with a prime above $Y$ marking each of the six pairs of positions. The implied constant is absolute, and the threshold for $N$ can depend on $Y$. Indeed fix $P=5$, a fixed small $\delta$, $`I=(1/2,3/4]`$ and no condition $B$. The construction below has all six such primes for large $H$. Multiplying by $g$ as above preserves them. If a set of size at most $`\varepsilon N`$ meets all the identities, its four individual hit probabilities must sum to at least one. For a fixed $H$ each hit probability is $`O(\sqrt\varepsilon)+o_{N\to\infty}(1)`$ by the first property. To see this, enlarge the interval to $(0,1]$ in the numerator, paying a bounded factor for its original length. For each valuation cell use the fraction of its integers hit in $[1,N]$. These fractions lie in $[0,1]$ and their $\nu$ average is at most $`\varepsilon+o(1)`$ by periodicity on the finite collection of cells in the support, taking zero elsewhere. Apply Cauchy–Schwarz. The implied bound is independent of $H$, so small enough $\varepsilon$ is impossible. The union of a maximal disjoint family meets every identity, giving the claim.

## 3. Constructing the identities

Put $`T=2^H`$. All logarithms without a base are natural. Use six squarefree pairwise coprime integers $x_{ij}=x_{ji}$, one per pair of the four positions. Write

```math
 W=\prod_{i\lt j}x_{ij},\qquad U_i=\prod_{j\ne i}x_{ij}.
```

Independently for each prime $`P\lt p\le T`$, give it to any one specified pair with probability $`1/(3(p+1))`$ each, or to none with the remaining probability. Multiply the probability of an outcome by the following weight and renormalize.

* Each $x_{ij}$ must have a prime above $`T^{3/5}`$. Use a factor $`w(\log x_{ij}/\log T)`$ for each pair, where $`w(t)=\max(0,1-10|t-7/10|)`$. Thus each product is between $`T^{3/5}`$ and $`T^{4/5}`$ and has a unique prime above the lower cutoff.
* Require $`\omega(W)\ge (19/10)\log H`$, with $\omega$ counting distinct prime factors.

The normalizing expectation is bounded below for large $H$. Before weighting, $`\omega(W)`$ has mean $`2\log H+O_P(1)`$ and variance $`O(\log H)`$ by Mertens' prime sum, so its cutoff costs $o(1)$. For small fixed $\xi>0$, prescribe for each pair one prime in $`(T^{0.68},T^{0.70}]`$ and no other assigned primes above $T^\xi$, summing over all distinct choices of the six primes. This has probability bounded below. The product of the probabilities of no assignment above $T^\xi$ is bounded below by Mertens' estimate, and the sum of the assignment probabilities in the prescribed range stays positive even after excluding five primes. Independently, the expected sum of the logarithms of all assigned primes up to $T^\xi$ is $`O(\xi\log T)`$ by the prime sum weighted by $`(\log p)/p`$. With probability at least half this total is below $`0.02\log T`$ for small enough $\xi$. All six weights are then bounded below.

For any fixed finite set of primes above $P$ the initial law on their assignments changes by $o(1)$ in total variation. Indeed, omit the count cutoff at cost $o(1)$, and change the assignments on this fixed set. For large $H$ the large-prime tests are unaffected and the Lipschitz weights change by only $`O(1/H)`$.

Take a sufficiently large **fixed** integer $R$ as in the [sieve argument](second-moment.md). Choose $K$ uniformly among the integers from $RH$ through $(R+1)H$, independently of the pairs. Put $Q=2^K$. Take a uniform solution in positive integers $m_i$ to

```math
 U_0m_0=U_1m_1+U_2m_2+U_3m_3,\qquad
 1+(j-1)\delta\le\frac{U_j m_j}{Q}\le1+(j-1)\delta+\delta/2
 \quad (j=1,2,3)
 \tag{3}
```

in which all four $m_i$ are $T$-rough, meaning they have no prime factor at most $T$. The [count below](second-moment.md) gives at least

```math
 c_\delta\, \frac{Q^3}{H^4\prod_{i=0}^3 U_i}
 \tag{4}
```

solutions for every retained choice of the pair variables and $K$, with a positive constant. Put

```math
 M_i=\frac W{U_i}\prod_{j\ne i}m_j.
```

All are integers, and multiplying their reciprocals by $`W\prod_j m_j`$ gives the four quantities $U_i m_i$ in (3). Their separated ranges give distinctness and (2). A prime of $x_{ij}$ divides the two denominators **outside** the pair and neither of the others. Thus the six large primes give the six required marks. Take $`Z_H=T^{R+2}`$, which exceeds all the $m_i$. Each prime in $`(P,T]`$ occurs in any one $M_i$ exactly when assigned to one of three pairs. Before weighting, its inclusion probability is $`1/(p+1)`$, exactly the probability of exponent one conditional on exponent at most one. The finite-coordinate statement proved above now gives property 2.

## 4. Projecting to one denominator

Fix a position as root and rename the other three positions $1,2,3$ locally, keeping the signs from (3). For $`\{j,k,l\}=\{1,2,3\}`$ put

```math
 D_j=x_{kl},\qquad E_j=x_{\text{root},j},\qquad
 D=\prod_jD_j,\qquad E=\prod_jE_j .
```

Then $`U_{\text{root}}=E`$, $`U_j=D E_j/D_j`$ and $`M_{\text{root}}=D m_1m_2m_3`$. The independent reference law $\rho$ of $D$ before weighting includes each prime in $`(P,T]`$ with probability $`1/(p+1)`$. For fixed $D$ write $\pi_D(a)$ for the conditional probability of the six pair variables $`a=(D_j,E_j)_{j=1}^3`$ **before** weighting. The primes of $D$ choose their three labels uniformly. At each remaining prime each specified $E_j$ has probability $`1/(3p)`$. Consequently

```math
 \pi_D(a)=\frac{3^{-\omega(DE)}}{E}
 \prod_{\substack{P\lt p\le T\\p\nmid DE}}(1-1/p).
 \tag{5}
```

Write $V(a,K)$ for the triples $`m=(m_1,m_2,m_3)`$ that extend to solutions (3) under this relabeling, with roughness. The fourth variable is determined. By (4), the sampled probability at $(D,m)$ divided by the reference mass $`\rho(D)/(m_1m_2m_3)`$ is at most a constant times

```math
 G(D,m)=H^3\sum_a \pi_D(a) E\sum_K\mathbf1_{m\in V(a,K)} ,
 \tag{6}
```

where we sum only over retained $a$. Indeed the pair tilt is bounded, $K$ supplies a factor $`O(1/H)`$, and on a solution $`m_1m_2m_3\asymp Q^3/\prod_{j=1}^3 U_j`$. The key [second-moment estimate](second-moment.md) is

```math
 \sum_D\rho(D)\sum_m\frac{G(D,m)^2}{m_1m_2m_3}\ll_{P,\delta,R}1 .
 \tag{7}
```

To finish, the reference mass projects to at most a constant times $\nu$ on the primes in $`(P,Z_H]`$, restricting to triples that occur. On $`(P,T]`$ this is conditioning on squarefreeness. On $`(T,Z_H]`$ a given product $s=m_1m_2m_3$ has $\nu$ probability $`s^{-1}\prod_{T\lt p\le Z_H}(1-1/p)\gg_R 1/s`$ by Mertens' product formula. There are at most $`3^{3(R+2)}`$ ordered factorizations, since each prime exceeds $T$ and $`s\le Z_H^3`$. Apply Cauchy–Schwarz separately over the preimages of each valuation vector. The sum of squared projected probabilities divided by their $\nu$ masses is bounded by a constant times (7). This is property 1 and completes the deduction.
