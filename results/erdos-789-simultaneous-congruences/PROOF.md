# How far simultaneous congruences take Erdős 789

**11 December 2026.** [Original question, Erdős (1973), p. 130](https://users.renyi.hu/~p_erdos/1973-21.pdf#page=14) · [Problem 789](https://www.erdosproblems.com/789) · [Sources, scope and checks](REVIEW.md)

For positive integers a set is admissible when any two subsets with the same sum have the same size. The goal is to extract $`\gg\sqrt n`$ elements from every host of size $n$. Positivity gives the same lower-bound problem up to a constant, by removing zero, choosing the larger sign class and negating if needed.

This note gives an extraction criterion involving many primes at once, and determines the exact order of the worst-case guarantee for a class of modular arguments on a **fixed** list of integers. It includes arbitrary composite moduli. See the [later disproof of the general square-root bound](README.md).

## 1. What the congruences certify

Consider a list of nonzero integer labels, allowing repetitions. A selection has a modular certificate here if it can be partitioned into nonempty groups satisfying these conditions.

- For each group $G$ there is an integer modulus $`q_G\ge2`$. Its members have the same residue $`r_G`$ of additive order $`s_G=q_G/\gcd(q_G,r_G)>|G|`$.
- Every selected label outside $G$ is divisible by $`q_G`$.

In any signed zero sum with coefficients in $`\{-1,0,1\}`$, reduction modulo $`q_G`$ forces the coefficient sum on $G$ to vanish. This proves admissibility. Write $`\rho`$ for the largest size with such a certificate.

If the labels preserve every original signed zero relation of length at most $k$, then $`\rho\ge k`$ is sufficient for the problem on that host. Indeed any $k$ positions of the selection work. A certificate on the original integers themselves is the simplest case.

**Sharp limitation.** Among lists with $`0<|b|\le k^{2k}`$ and $`\rho<k`$, the maximum number of positions has order

```math
 k^2\frac{\log k}{\log\log k}.
```

The lower examples use distinct positive integers. They admit ordinary admissible subsets **larger** than $k$, with an unbounded size ratio. Thus the limitation applies even to simultaneous congruences of the specified kind and says nothing negative about the Erdős conjecture.

The height is the one in Lemma 2 of [Korsky's manuscript](https://drive.google.com/file/d/1w7arDZ57UIkNRGcTG1eTGdhVPeYkob3k/view). His single-prime argument already gives the upper bound. Section 3 recalls it for comparison. The construction in Section 4 supplies the other direction.

## 2. A square-root criterion from simultaneous primes

Let $`\mathcal P`$ be any nonempty finite set of primes in $(k,Ck]$, with $`k\ge2`$. Choose nonnegative weights $`w_p`$. For each label $b$ put

```math
 z_b=\sum_{p\in\mathcal P}w_p 2^{-v_p(b)} .
```

If $`\rho<k`$ then for every $`\lambda>0`$ we have

```math
 \sum_b \lambda z_b e^{-\lambda z_b}\le 2Ck^2 .                 \tag{1}
```

In particular if $`z_b\in[L,2L]`$ on $m$ positions, with $L>0$ arbitrarily small or large, then $`m\le e^2 Ck^2`$. Use $`\lambda=1/L`$ and the minimum $`2e^{-2}`$ on $`[1,2]`$. Hence comparable values on a fixed positive fraction give square-root extraction at the corresponding scale. No individual prime has to witness a large common valuation level.

**Proof.** For each $p$ independently choose an integer threshold $`T_p\ge-1`$ by

```math
 \Pr(T_p\lt v)=\exp(-\lambda w_p 2^{-v}),\qquad v=0,1,2,\ldots .
```

These are valid distribution functions since the right side increases to 1. A label is assigned to $p$ when $`v_p(b)=T_p`$ and $`v_q(b)>T_q`$ for every other prime $q$. There is at most one assignment. For any thresholds split the labels assigned to $p$ according to the nonzero residue of $`b/p^{T_p}`$ modulo $p$. Choose a largest class, capped at $`p-1`$ members. A threshold of $-1$ has no assigned labels.

The resulting groups satisfy Section 1 with modulus $`p^{T_p+1}`$. Under $\rho<k$ a class of size $k$ would already suffice since $p>k$. Thus there is no truncation, and the number assigned is at most $`Ck\rho<Ck^2`$.

Writing $`v=v_p(b)`$, independence gives

```math
 \Pr(b\text{ assigned to }p)
 =e^{-\lambda z_b}\big(\exp(\lambda w_p 2^{-v}/2)-1\big)
 \ge e^{-\lambda z_b}\lambda w_p 2^{-v}/2.
```

Sum over all positions and primes. This proves (1).

For example, take all permutations of the valuations $`0,1,\ldots,m-1`$ on $m$ primes and give each permutation equal multiplicity, using distinct extra factors coprime to the primes. Each prime splits the list into $m$ equal levels. With all thresholds zero **every** label is assigned to a unique prime. This gains the entire factor $m$ in the count of positions tested at once.

## 3. The single-prime upper bound

Suppose there are $N$ labels of absolute value at most $X$, with $`\rho<k`$. At a prime $p>k$, each valuation occurs at most $`k p`$ times. For $`k<p\le N/(2k)`$, at least half the positions have valuation at least $`\lfloor N/(2kp)\rfloor\ge N/(4kp)`$. Thus

```math
 \log X\ \ge\ \frac1N\sum_b\log|b|
 \ \ge\ \frac{N}{8k}\sum_{k\lt p\le N/(2k)}\frac{\log p}{p}.
```

By the classical Mertens estimate the sum is $`\log(N/(2k^2))+O(1)`$ when the interval is nonempty. Consequently for $`R=N/k^2`$ above an absolute constant,

```math
 \log X\gg kR\log(2R).
```

At $`X=k^{2k}`$ this implies $`R\ll\log k/\log\log k`$, by splitting at $`R=\sqrt{\log k}`$.

## 4. Layers that obstruct every certificate in Section 1

Take a sufficiently large integer $k$ and any integer $`1\le F\le k/8`$. Write

```math
 n=\lfloor k^2/16\rfloor,\quad D=\mathrm{lcm}(1,\ldots,k),\qquad
 U=\{u\in[1,n]\cap\mathbb Z:\text{all prime factors of }u\text{ are at most }k\}.
```

Deleting multiples of primes in $`(k,k^2]`$ costs at most $`(\log 2+o(1))n`$ integers by Mertens' reciprocal-prime estimate. In particular $`|U|\gg k^2`$. For $`0\le t<F`$ form

```math
 M_t=D^{4t}\prod_{k\lt p\le 2kF} p^{\lfloor 2kt/p\rfloor},
 \qquad A_t=M_t U,\qquad A=\bigcup_{t=0}^{F-1} A_t .
```

Each multiplier is at least $`D^4`$ times the previous one, and $`D\ge k(k-1)`$. Even the sum of all entries of all earlier layers is less than $`M_t`$ since $`n^2/(D^4-1)<1`$. The layers are disjoint. By the Chebyshev estimate $`\log D=O(k)`$ and Mertens' estimate,

```math
 |A|\asymp k^2 F,\qquad
 \log\max A\le \log n+4F\log D
    +2kF\sum_{k\lt p\le 2kF}\frac{\log p}{p}
 \ll kF\log(2F).
```

We prove $`\rho(A)<k`$.

**Different groups cannot occupy different layers.** For every prime $p$, each label in a later layer has valuation at least that of every label in any earlier layer. For $p>k$ this follows from the floor function. For $`p\le k`$ it holds strictly since

```math
 v_p(u)<2\log_p k<2(v_p(D)+1)\le4v_p(D).
```

Thus every earlier label divides every later label. If two groups used different layers, the modulus for the group containing a later label would divide an earlier label in the other group, hence also the later label. This contradicts the nonzero residue. With at least two groups the whole selection is therefore contained in one layer.

Within one layer divide through by its multiplier. An admissible set of size $m$ in $`[1,n]`$ satisfies $`m^2\le6n`$. Indeed its $r$-element subsets have at least $`r(m-r)+1`$ distinct sums, by moving the indices one step at a time from the first $r$ to the last $r$ while keeping the indices strictly increasing. These sets of sums are disjoint across sizes, and their total size is at most $`mn+1`$. Summing the lower bounds proves the estimate for $m>0$. Thus fewer than $k$ labels can be selected.

**Even one group cannot reach $k$.** Suppose its modulus is $q$, with common residue $r$ of order $`s=q/\gcd(q,r)>k`$. For any prime $p$ dividing $s$, all its labels have the same $p$-valuation, strictly below $`v_p(q)`$. If $`p\le k`$ this puts them in one layer. Otherwise that equal valuation occupies at most $`\min(F,1+p/(2k))`$ layers by the floor formula, which gives zero throughout if $`p>2kF`$.

Within any occupied layer, $`M_tu\equiv r\pmod q`$ puts $u$ in one class modulo $`q/\gcd(q,M_t)`$. This modulus is a multiple of $s$ since $`\gcd(q,M_t)`$ divides $r$. Hence at most $`1+n/s`$ elements per layer qualify. For $p>k$ the total is at most

```math
 \min(F,1+p/(2k))(1+n/s)
 \le F+n/k+n/(2k)\lt k,
```

using $`s\ge p`$. This contradiction proves the claim for arbitrary composite moduli too.

Choosing $`F=\lfloor c\log k/\log\log k\rfloor`$ with a sufficiently small absolute $`c>0`$ now gives $`\max A\le k^{2k}`$ and the asserted matching lower bound.

**Where the ordinary admissible sets are.** By Bertrand's postulate take a prime $`k<p<2k`$. In $U$ choose a largest nonzero residue class modulo $p$, capped at $`p-1`$ terms. This gives $`\gg k`$ admissible terms in every layer after scaling. Their union is admissible. In a signed zero relation, the contribution of the last participating layer is a multiple of its multiplier and has absolute value strictly below that multiplier by the bound on earlier layers. It must vanish separately. Descend through the layers. This gives $`\gg kF`$ terms in total.

The examples therefore separate the fixed-label congruence method from the original extraction question. They do not exclude changing the integer model, or combining congruences with the sizes of the integers as in the last paragraph.
