# Transferring the upper limit to every size under local consistency

[Scope and checks](README.md) · [Sampling lemma](sampling.md) · [Original upper limit](../proof.md)

## 1. The optima

Write $[N]$ for the positive integers up to $N$. A relation is

```math
 \frac1{n_0}=\sum_{i=1}^k\frac1{n_i},
 \qquad k\ge2,\qquad n_i\in[N]\ \text{pairwise distinct}.
 \tag{1}
```

An admissible set contains no relation. Let $f(N)$ be the maximum size and let $C$ be the infimum of the [finite divisor bounds](../proof.md#1-the-finite-bounds), equal to $`\limsup f(N)/N`$ by the earlier proof.

The ordinary fractional relaxation $F(N)$ maximizes $`\sum_{n\le N}x_n`$ with $0\le x_n\le1$ and

```math
 \sum_{i=0}^k x_{n_i}\le k
 \tag{2}
```

for every relation. Its complementary problem minimizes the weight of a fractional vertex cover.

For a finite set of primes $S$, write $D(S)$ for all positive integers supported on $S$. Factor $n=ba$ with $a\in D(S)$ and $b$ divisible by no prime of $S$. The **fiber** at $b$ consists of these $ba$ in $[N]$. Define two more optima.

* $f_S(N)$ maximizes the size of a set that is admissible inside each fiber. Equivalently it forbids every relation in which all denominators, divided by their collective gcd, belong to $D(S)$.
* $G_S(N)$ imposes (2) on **all** relations and requires each fiber vector to be in the convex hull of incidence vectors of admissible subsets of that fiber. In other words the $x_n$ on a fiber must be actual inclusion probabilities for a random admissible choice there. The objective is again their total sum.

We will also prove the same limit as for $G_S$ under the stronger [coupling requirement](#4-couplings-of-whole-fibers) below.

**Theorem.** Let $`S=S_N\subseteq\{p:p\le N\}`$ contain every fixed prime eventually. Assume

```math
 \lim_{\epsilon\downarrow0}\ \liminf_{N\to\infty}
 \sum_{\substack{N^\epsilon\lt p\le N\\ p\notin S_N}}\frac1p
 =\infty .
 \tag{3}
```

Then

```math
 \lim_{N\to\infty}\frac{f_{S_N}(N)}N
 =\lim_{N\to\infty}\frac{G_{S_N}(N)}N=C .
 \tag{4}
```

Also $F(N)/N$ has an ordinary limit, equal to the infimum of the finite divisor bounds with fractional optimization on each divisor prefix. No equality of this last constant with $C$ is asserted.

For example (3) holds with all primes up to any $`N^{o(1)}`$ tending to infinity, by Mertens' prime sum. One may even add every larger prime except those in a single fixed reduced residue class by the prime number theorem in arithmetic progressions. Thus the first conclusion allows genuine crossings from primes of polynomial size. It applies also with the omitted primes chosen differently at every $N$.

The bounds $f\le G_S\le f_S$ follow by using point masses and by summing expected sizes, respectively. For each fixed integer $M$, eventually all prime factors of $M$ lie in $S$. Each scaled divisor block of $M$ then lies inside a fiber. The earlier divisor argument gives $`\limsup f_{S_N}(N)/N\le C`$. The same argument and the [comparison of smooth cutoffs](../proof.md#2-comparing-two-cutoffs) identify $`\limsup F(N)/N`$ with the fractional infimum. Indeed the maxima have increments in $[0,1]$ by restriction and extension by zero, and the bounds by sums of maxima still hold on splitting into disjoint fibers. These are the only properties needed in Sections 1–3 of that proof.

We construct the lower bounds from an arbitrary subsequential limit of optimal vectors. Section 6 gives an obstruction to a gap for the original integral problem.

## 2. The limiting data

Use either admissible indicators at sizes $X\to\infty$ with $f(X)/X\to C$, or optimal fractional vectors along a sequence attaining their upper limit. Denote either vector by $y$, extended by zero beyond $X$. Write $v(n)$ for the prime valuations and let $\nu$ give independent coordinates $`\nu(v_p=j)=(1-1/p)p^{-j}`$.

Along a subsequence there is a measurable function $`0\le h(t,v)\le1`$ on $`(0,1]\times\prod_p\mathbb Z_{\ge0}`$ such that for every interval $I$ and finite specification $B$ of exact valuations,

```math
 \lim_X \frac1X
 \sum_{\substack{n/X\in I\\v(n)\in B}}y_n
 =\int_{I\times B}h(t,v)\,dt\,d\nu(v).
 \tag{5}
```

Indeed take limits first at rational endpoints. The ordinary unweighted counts converge to product measure by periodicity. The limiting functional on simple cylinder functions is positive and dominated in absolute value by the $L^1$ norm, giving (5) by density and duality. Interval approximation allows arbitrary endpoints. The integral of $h$ equals the chosen upper limit.

At the same time extract the conditional laws of the vectors

```math
 (y_{bd})_{d\in L},\qquad L\subset D(S)\ \text{finite},
 \tag{6}
```

where $b$ is uniform with $b/X$ in a fixed interval of positive length in $(0,1]$, is free of $S$, and may have any finite selection of additional exact valuations away from $S$. These limits exist after further diagonal extraction by compactness on finite cubes, using rational endpoints first. Changing the interval costs at most the relative symmetric difference with respect to the shorter interval in the limit, by periodicity for the conditioning event. Thus all real endpoints work, with this bound independent of the event. All consistency identities for fixed finite partitions pass to the limit.

We record how to average these laws. For a fixed test of (6) by a bounded continuous function, fixed $S,L$ and interval, the conditional means as a function of the additional valuations come from a single bounded measurable function of the valuations outside $S$. The argument is exactly the dominated-functional argument for (5), now with $b$ free of $S$ and the interval fixed. In particular its average over the reference law of all those valuations gives the unconditional test mean. This observation lets us use the measurable-function conclusion of the sampling lemma.

## 3. Candidate marginals at size N

Fix $0<\lambda<1$, and for $0<z\le1$ put $J(z)=((1-\lambda)z,z]$. For the given $N,S$ and each base $b$ use the limiting law (6) with interval $J(b/N)$, coordinates $d$ such that $bd\le N$, and no additional conditioning. Denote this law by $\mu_b$. Its values lie in the appropriate local feasible set, since the constraints inside a fiber depend only on the ratios of its coordinates and are closed. In the indicator case it gives genuine random admissible subsets.

Let $x_{ba}$ be the mean at $a$ under $\mu_b$. For $t=n/N$, $a$ the $S$ part of $n$, and $v_S$ the valuations on $S$, we have the exact formula

```math
 x_n=h_S^\lambda(t,v(n)),\qquad
 h_S^\lambda(t,v)=\frac1{\lambda t}\int_{J(t)}
       \mathbb E_\nu[h(u,\cdot)\mid v_S](v)\,du .
 \tag{7}
```

Indeed changing from the variable in (6) to $a$ times that variable gives precisely the interval $J(t)$ and the exact $S$ part $a$. The corresponding cell has measure $`d_S/a`$, with $`d_S=\prod_{p\in S}(1-1/p)`$. Its positive measure makes (7) well defined even for the particular integer being tested. Here $N,S$ are fixed when taking the limit in $X$.

## 4. Couplings of whole fibers

We first work before the deletion needed for two summands. Let $`r=k+1\ge4`$. Use any list of bases $b_0,\ldots,b_k$, allowing repetitions as separate copies. Let $c_i$ be nonzero integer coefficients of collective gcd one with

```math
 \sum_i c_i/b_i=0.
 \tag{8}
```

Suppose at every prime at least two coefficients are units, with an even number at 2. There is **one coupling** of the $\mu_{b_i}$ respecting all of the following tests simultaneously for this coefficient vector.

In each copy $i$ use a nonempty subset of coordinates $d$ and put a minus sign on one coordinate across the entire list, plus signs on the others. Let $a_i'$ be the sum of the signed reciprocals $1/d$ in copy $i$. Whenever the vector $(a_i')$ is a nonzero multiple of $(c_i)$, the sum of the sampled entries over those coordinates is at most the number of entries minus one almost surely. For indicators this says that the chosen subsets cannot all occur. The coupling can change with the list and the line of coefficients. This is the extra requirement for the strengthened version of $G_S$.

To prove the assertion, apply the [sampling lemma](sampling.md) to (8), taking $P$ also above all primes of $S$. For each fixed outcome $(M_i)$ pick $g$ uniformly subject to

```math
 gM_0/X\in J(b_0/N),\qquad
 p\nmid g\quad(p\in S\ \text{or}\ P\lt p\le Z_H).
```

Take the joint vectors $`(y_{gM_i d})_d`$ in the prescribed coordinates. Any test as above is an actual reciprocal identity since $`\sum_i c_i/M_i=0`$. The underlying integers are all distinct because their parts outside $S$ are the distinct $gM_i$ in different copies, and the coordinates within a copy are distinct. Extension by zero respects the asserted inequality even if an integer exceeds $X$.

For fixed $H$ the outcomes are finite and all conditioning events have positive limiting density in their intervals. In copy $i$ the sampled base is uniform in the rescaled interval with the valuations on $`(P,Z_H]`$ exactly those of $M_i$, free of $S$. These conditions exactly recover $g$ by division. Replace this interval in its **marginal** by $J(b_i/N)$, at a cost $`O(\eta/\lambda)`$ on tests bounded by one in the limit, by (2) of the sampling lemma and periodicity. If the original interval extends past 1 use the same count on that excess. No replacement in the joint law is needed.

Take a subsequential joint limit in $X$, retaining the closed tests. For the replaced marginal, the average of any fixed continuous test is the integral of the bounded function of additional valuations from Section 2 against the prime law in the sampling lemma. Coordinates outside the specified range and outside $S$ use independent reference valuations. Letting $H$ tend to infinity thus gives the reference mean conditioned on squarefreeness at primes above $P$. This differs from the unconditioned mean by at most $`2\sum_{p>P}p^{-2}`$ on tests bounded by one. Now let $P$ increase and $\eta$ decrease to zero. Compactness of the finite product cubes, or successive subsequences on a countable dense set of continuous tests, gives the claimed coupling with exactly the marginals $\mu_{b_i}$.

Every relation with at least three summands therefore satisfies (2). Write $n_i=b_i a_i$. Use one coordinate $a_i$ per copy and clear the signed coefficients $`\pm1/a_i`$ to primitive integers. At primes in $S$ the bases are units, so (8) implies the local conditions by reduction modulo the prime. At other primes all coefficients are units, and $2\in S$ for large $N$. Taking expectations gives (2) even if some actual bases coincide. The use of different copies in this case only asserts the inequality on means.

**Two summands.** By the [uniform removal theorem](../tree-removal.md) one can delete $o(N)$ integers meeting every two-summand relation crossing fibers. Indeed all the splits on three positions are compatible, and $S_N$ eventually contains every prime up to each fixed cutoff. Set the corresponding entries to zero in all the local laws and their couplings. This preserves the tests. The remaining two-summand constraints are inside fibers and already hold. We now have feasible marginals for the claimed optimizations, using the indicator sequence for $G_S$ and the fractional sequence for $F$.

## 5. Recovering the mean

The valuation cells in (7) change with $N$. A separate estimate is essential because pointwise sampling of a limiting profile can be biased on rare cells.

For fixed $\epsilon>0$, call an integer good if it has a prime factor outside $S$ above $N^\epsilon$. For each $a\in D(S)$,

```math
 \frac1N\#\{n\le N:n\ \text{good with}\ S\ \text{part}\ a\}
 \ll \frac{d_S}{\epsilon a}.
 \tag{9}
```

Indeed write $n=amp$, exposing one such prime. For each $m$ free of $S$ the elementary prime-counting upper bound gives at most $`O(N/(am\epsilon\log N))`$ choices for $p$ when the range is nonempty. The sum of $1/m$ is bounded by
$`\prod_{p\le N,\ p\notin S}(1-1/p)^{-1}\ll d_S\log N`$ by Mertens' theorem.

The complementary proportion can be made arbitrarily small by choosing $\epsilon$ small and then taking $N$ large. In fact let $L$ be the sum in (3) before taking limits and let $Z$ count these distinct prime factors of a uniform integer up to $N$. Then $`\mathbb E Z=L+O(1/\log N)`$ by counting multiples, and $`\mathbb E Z^2\le L+L^2`$ by counting products. Chebyshev's inequality proves the assertion.

For any Lipschitz function $\Psi$ on $[0,1]$ we now claim, at fixed $\lambda$,

```math
 \lim_{N\to\infty}\frac1N\sum_{n\le N}\Psi(x_n)
 =\int\Psi(h^\lambda(t,v))\,dt\,d\nu(v),
 \qquad
 h^\lambda(t,v)=\frac1{\lambda t}\int_{J(t)} h(u,v)\,du .
 \tag{10}
```

The $o(N)$ zeroings have no effect. Ignore $t<\tau$ and integers that are not good, with arbitrarily small cost. Approximate $h$ in $L^1$ by a $[0,1]$-valued simple cylinder function $w$ using only finitely many primes. For large $N$ they belong to $S$. For $t\ge\tau$ the error replacing $h_S^\lambda$ by $w^\lambda$ is at most

```math
 \frac1{\lambda\tau}
 \mathbb E_\nu\left[\int_0^1 |h(u,\cdot)-w(u,\cdot)|\,du
               \ \middle|\ v_S\right].
```

On the good integers its empirical mean with denominator $N$ is $`O(\|h-w\|_1/(\epsilon\lambda\tau))`$ by (9). The reference-measure error has the same bound without the $1/\epsilon$. For $w^\lambda$ the ordinary limit on the full interval $[\tau,1]$ follows from periodicity and Riemann sums, since averaging makes the real-variable functions continuous there. The omitted integers cost at most their proportion times a constant. This proves (10) by choosing $\tau,\epsilon$ first, then the approximation.

Lebesgue differentiation gives $h^\lambda\to h$ almost everywhere as $\lambda\downarrow0$. Taking $\Psi(x)=x$ proves the matching lower bounds by dominated convergence, using for $F$ any choice of $S_N$ obeying (3). This proves the theorem.

## 6. What a failure of integral convergence requires

Use the indicator sequence in Section 2 and write

```math
 V(h)=\int h(t,v)(1-h(t,v))\,dt\,d\nu(v).
```

For every integer $K\ge3$,

```math
 0\le C-\liminf_{N\to\infty} f(N)/N
 \le 1/K + K V(h).
 \tag{11}
```

Indeed keep the integers $n>N/K$ with $x_n>1-1/K$ after the zeroings. In any relation on that interval the head satisfies $`k/N\le 1/n_0\lt K/N`$, so there are at most $K$ positions. Their total deficit would be strictly less than one, violating (2). The selected set is therefore admissible. Outside it the lost fractional mass is at most $N/K$ at the bottom and at most $`K\sum_n x_n(1-x_n)`$ elsewhere. Apply (10) twice, first sending $N$ to infinity and then $\lambda$ to zero.

Thus even one upper-limit sequence with a zero-one profile in (5) would prove ordinary convergence. More generally it suffices to have such profiles with arbitrarily small $V(h)$. If convergence fails there is a positive lower bound on $V(h)$ for **every** such sequence and subsequential profile. There is also a linear gap along a subsequence between $f$ and the optimum with whole-fiber couplings for every choice satisfying (3). We have not excluded such a gap. Separate couplings on lists of fibers need not be the marginals of a single joint law.
