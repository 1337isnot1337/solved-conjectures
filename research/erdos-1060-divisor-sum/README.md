# Adaptive divisibility chains for the multiplicity of $`k\sigma(k)`$

**Later results, December 2026.** On the scale $`\log N/\log\log N`$, [Javi Lopez](https://github.com/Javilop/erdos-1060-divisor-fibers/blob/c2371be23e66d3a078640e1ae3a63158e5f60abd/README.md#L9-L16) reports a uniform coefficient of $`0.249+o(1)`$, improving the $`0.2628`$ bound below. [His verification notes](https://github.com/Javilop/erdos-1060-divisor-fibers/blob/c2371be23e66d3a078640e1ae3a63158e5f60abd/README.md#L37-L41) credit Codex and Claude and separate finite Lean checks from the written asymptotic argument. [Bennet Luis Koch](https://zenodo.org/records/25129565) gives a uniform coefficient of about $`0.2674`$ and a smaller one for odd targets.

[Brian Yu’s conditional disproof](https://github.com/spiderduckpig/erdos-1060-conditional/blob/8e161ef399a62454fc90a8935c9461296fa8a42f/README.md#L5-L27) would exclude both proposed bounds if a specified family of 60 polynomials takes simultaneous prime values often enough. His [Lean statement](https://github.com/spiderduckpig/erdos-1060-lean/blob/d2d6ae887e6930d9115d6980ce1487f8b807c705/Solution.lean#L57-L77) includes that hypothesis. Neither the new upper bound nor this implication settles the unrestricted question unconditionally. I compared the claims without replaying Lean or independently verifying the proofs.

[Version 2, Theorem 1](https://hexagonmath.org/pdf/2612.08060v2#page=1) gives a quantitative implication. Let $`f(n)`$ count solutions to $`k\sigma(k)=n`$, and $`g(X)`$ count positive inputs up to $`X`$ at which the sixty polynomials are all prime. If $`g(X)\ge X^\eta`$ for arbitrarily large $`X`$ and a fixed $`\eta>0`$, then the limsup of $`\log f(n)\log\log n/\log n`$ over $`f(n)>0`$ is at least $`\eta(\log 2)/248`$. The paper reports a Lean formalization of the implication and leaves the prime-value estimate open.

**12 December, sieve result.** The [ascending-pair estimate](SIEVE.md) gives the requested vanishing coefficient for a family of targets allowing many cubed primes and an unrestricted power of 2. The [audit](SIEVE-REVIEW.md) gives the source comparison and checks. The argument needs bounds on larger prime bases and exceptional exponents.

**12 December update.** [Testing which chain choices can supply every required valuation](CAPACITY.md) lowers the uniform coefficient to below 0.2628. The earlier proof below is used for its comparability lemma. [Exact checks](check_capacity.py)

**Partial theorem for [Erdős 1060](https://www.erdosproblems.com/1060), [issue 1560](https://github.com/1337isnot1337/solved-conjectures/issues/1560).** Write $\sigma(k)$ for the sum of positive divisors of $k$ and $f(N)$ for the number of positive integers $k$ with $`k\sigma(k)=N`$. All logarithms are natural. Define
```math
t=1/\sqrt2,\quad a=-\log t,\quad b=\tfrac12\log(t+t^2),\quad
\gamma=b(1-e^{-2b}).
```
Then
```math
\log\max(1,f(N))
\le \left(\frac a2+b-\frac{\gamma}{4}+o(1)\right)
\frac{\log N}{\log\log N}.
\tag{1}
```
The coefficient is about $0.26336318$. This gives neither of the proposed upper bounds. Erdős asks for a coefficient tending to zero and suggests a polylogarithmic bound.

The [September report archived by cubres](https://github.com/cubres/erdos-1060-research/blob/fc5ec4d6a77f8869ea5945bf72aa5ff752411cda/research/report-source.md), Lemmas A and B, Theorem A and Proposition A, gives $a/2+b$ (about $0.26740000$) and proves optimality within an independent chain construction with affine exponent costs and two aggregate budgets. We use its comparability lemma and chain tree. The change is to let earlier choices of chains lower the caps on later exponents. The proof keeps track of the divisor-sum factors that every choice on a chain must produce, even before the exponent on the chain is known.

## 1. A finite packing inequality

Put $`S_p(e)=1+p+\cdots+p^e`$. Let $P$ be a finite set of primes greater than $z\ge100$ such that
```math
\prod_{p\in P}\frac p{p-1}\le4.
```
Write $`w_p=\log p/\log z`$. Fix a positive integer $M$. Consider all nonnegative integer vectors $x=(x_p)_{p\in P}$ satisfying
```math
\prod_{p\in P}p^{x_p}S_p(x_p)=M.
\tag{2}
```
We allow $M$ to have prime factors outside $P$. Put $`d_p=v_p(M)`$, $`D=\sum_{p\in P}w_p d_p`$ and $`E(x)=\sum_{p\in P}w_p x_p`$.

**Packing inequality.** For any total order $\prec$ on $P$, put
```math
W_p(j)=\sum_{q\in P:\,p\prec q}w_q v_q(S_p(j)),
\qquad
F_\prec(x)=\sum_{p\in P}W_p(x_p).
```
Then
```math
\sum_{x\text{ satisfying (2)}}\exp\!\left(-aE(x)-bD+\gamma F_\prec(x)\right)\le1.
\tag{3}
```
In particular, averaging (3) over all orders gives
```math
\sum_{x\text{ satisfying (2)}}
\exp\!\left(-(a+\gamma/2)E(x)-(b-\gamma/2)D\right)\le1.
\tag{4}
```
Indeed $p\nmid S_p(j)$, so (2) yields
```math
D-E(x)=\sum_{p\in P}\sum_{q\in P,\ q\ne p}w_q v_q(S_p(x_p)).
```
Each summand appears in $F_\prec(x)$ with probability $1/2$. Apply Jensen's inequality to the exponential for each fixed solution.

### Why one chain per prime suffices

A chain is a nonempty set of positive integers totally ordered by divisibility. We put the **index** $x_p+1$ on a chain. For any tuple of such chains, at most one solution to (2) belongs to them all. Here is the comparability argument of the September report.

Cancel equal coordinates in two solutions. At a remaining prime write $u>v$ for the two exponents. Since $v+1$ divides $u+1$,
```math
Q_p=\frac{S_p(u)}{S_p(v)}=\frac{p^{u+1}-1}{p^{v+1}-1}
\quad\text{is an integer},\qquad
1\lt\frac{Q_p}{p^{u-v}}\lt\frac p{p-1}.
```
Let $A$ be the product of $p^{u-v}$ where the first solution has the larger exponent, and $B$ the product where the second does. Let $U,V$ be the corresponding products of $Q_p$. Thus $AU=BV$ with $A,B$ coprime. We have $U=cB$ and $V=cA$ for an integer $c$. If there is any difference at all, then
```math
1\lt c^2=\frac{UV}{AB}\lt\prod_{p\in P}\frac p{p-1}\le4,
```
which is impossible.

## 2. Choosing one chain

At a prime $p$ with current cap $d\ge0$ we will choose a random chain $C$ in $`\{1,\ldots,d+1\}`$. Write $m=\min C$. We require, for every integer $0\le j\le d$,
```math
\mathbb E\!\left[1_{\{j+1\in C\}}\exp(b W_p(m-1))\right]
\ge \exp\!\left(-a j w_p-bd w_p+\gamma W_p(j)\right).
\tag{5}
```
Only factors of $S_p(m-1)$ may be counted as certain on the left. This is why the distribution has to control the smallest index too.

For $j\ge1$,
```math
0\le W_p(j)\le\frac{\log S_p(j)}{\log z}
\le j w_p+\frac1{(p-1)\log z}\le1.01 j w_p.
\tag{6}
```
We have $0\lt b\lt0.1$ and $0\lt\gamma\lt0.02$. Use $t\lt0.708$, $1.208\lt e^{0.2}$ and $1-e^{-2b}\lt 2b$. In particular $a>1.01\gamma$ and $`t\exp(1.01\gamma)\lt0.73`$. For $d=0,1$ use the whole chain, for which (5) follows at once.

For $d\ge2$ write $r=e^{-bd}$ and $s=0.73$. Use the tree with parent $i/P^+(i)$ at index $i>1$, where $P^+$ denotes the largest prime factor. At each nonroot vertex $i\le d+1$ prescribe the following probability of visiting it on a single random path:
```math
\pi(i)=
\begin{cases}
r t^{i-1} & i\text{ prime},
\\ r s^{i-1} & i\text{ composite}.
\end{cases}
```
The root is visited with probability one. To check feasibility it suffices that the sum of the child probabilities never exceeds the parent probability. Choose each child with conditional probability given by the ratio and stop with any probability left over.

* At the root, the sum of $t^{i-1}$ over primes $i\le d+1$ is at most $e^{bd}$. For $d=2,3$ use $t+t^2=e^{2b}$. For $d=4,5$ use $t+t^2+t^4=e^{4b}$. For $d\ge6$ use $t+\sum_{h\ge1}t^{2h}=t+1\lt e^{6b}$.
* At $i=2$ the sum after dividing by $r$ is at most $`s^3+s^5/(1-s^4)\lt t`$, using 2 and all odd factors from 3 onwards.
* At $i\ge3$ the sum divided by $r$ is at most $`s^{2i-1}/(1-s^i)\le t^{i-1}`$. The ratio to $t^{i-1}$ is greatest at $i=3$, since $s^2/t\lt1$ and the denominator $1-s^i$ increases. The inequality at 3 is $`s^5/(1-s^3)\lt1/2`$.

Retain all visited nonroot indices. Independently retain index 1 with probability $r$. If the set is empty, use the singleton $`\{1\}`$. This last rule can only help at $j=0$.

For $j=0$, (5) follows from $r\ge e^{-bdw_p}$. If $j+1$ is prime, conditional on visiting it we have $m=j+1$ with probability $1-r$ and $m=1$ otherwise. The left side of (5) is at least
```math
r t^j\exp\!\left(b(1-r)W_p(j)\right)
\ge r t^j\exp\!\left(\gamma W_p(j)\right)
```
by Jensen's inequality and $d\ge2$. This suffices since $w_p\ge1$. If $j+1$ is composite the left side is at least $r s^j$. By (6),
```math
-a j w_p+\gamma W_p(j)
\le(-a+1.01\gamma)j w_p
\le(-a+1.01\gamma)j\lt j\log s.
```
This proves (5) in every case.

## 3. Passing information to later primes

Process the primes in order, with initial caps $d_q=v_q(M)$. At $p$ use the law in Section 2 with its **current** cap. After drawing the chain, decrease the cap at every later $q$ by $v_q(S_p(m-1))$. If a cap becomes negative, declare failure.

Fix a solution $x$. A prefix covers it if every chain so far contains the prescribed index $x_p+1$. On such a prefix, $m\mid x_p+1$ at each processed prime, so $S_p(m-1)$ divides $S_p(x_p)$. Equation (2) therefore implies that each remaining cap is at least the corresponding $x_q$. In particular there is no failure on a covering prefix.

Condition on any covering prefix. Let $U$ be the primes left and write $c_q$ for their current caps. By backward induction the conditional probability of covering the rest of $x$ is at least
```math
\exp\!\left(\sum_{q\in U}
  [-a x_q w_q-b c_q w_q+\gamma W_q(x_q)]\right).
\tag{7}
```
The empty case is exact. At the first remaining prime $p$, restrict to choices covering $x_p+1$. In the induction bound for $U$ with $p$ removed, the decrease in weighted caps contributes the multiplier $`\exp(b W_p(m-1))`$. All $W_q$ for later primes are unchanged. Taking expectations and using (5) with $d=c_p$ and $j=x_p$ gives (7). This argument needs no independence of the final tuple of chains.

At the start (7) is the summand of (3). Since every realised tuple covers at most one solution, summing proves (3).

## 4. The uniform bound

Take $`z=(\log N)/(\log\log N)^2`$ and $P$ the primes above $z$ dividing $N$. For sufficiently large $N$ the prime-product condition in Section 1 holds. Indeed, up to $\log N$ the product is $1+o(1)$ by Mertens' theorem since $\log z\sim\log\log N$. The remaining primes number at most $\log N/\log\log N$, and each contributes $O(1/\log N)$ to the logarithm.

First fix all exponents of $k$ at primes up to $z$. The logarithm of the number of possible choices is at most
```math
\pi(z)\log(1+\log_2 N)
=O(z)=o\!\left(\frac{\log N}{\log\log N}\right)
```
by the prime-counting upper bound. For a nonempty class, divide $N$ by the contributions $p^{x_p}S_p(x_p)$ of these fixed prime powers to obtain $M$. Every remaining factor of $k$ uses only primes in $P$, and the remaining exponent vector satisfies (2).

Put $Y=\log N/\log z$. Clearly $D\le Y$. Also $E(x)\le Y/2$, since the square of the remaining part of $k$ is at most $M$. Both coefficients of $E(x)$ and $D$ in the cost in (4) are positive. Thus (4) bounds each class by
```math
\exp\!\left(\left(\tfrac12(a+\gamma/2)+b-\gamma/2\right)Y\right).
```
Summing over the fixed exponents proves (1).

The gain in (4) is proportional to the weight of the interactions between large primes. This argument still pays a positive cost for a positive input exponent even if its divisor sum goes entirely to other large primes. Removing this remaining cost on the maximal-order scale is open.

See the [source check](SOURCES.md) and [finite checks](check.py). This is a written argument with supplementary calculations. There has been no independent mathematical review or Lean verification.
