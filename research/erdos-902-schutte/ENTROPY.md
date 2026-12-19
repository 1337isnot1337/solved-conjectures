# A two-round bound for Schütte's tournament problem

[Issue #1428](https://github.com/1337isnot1337/solved-conjectures/issues/1428) · [Rational checks](check_entropy.py) · [Earlier reversal-rank bound](RANK.md)

**Partial result, 11 December 2026.** Write $`f(k)`$ for the minimum
order of a tournament on at least $`k`$ vertices such that each set of
$`k`$ vertices is beaten by one vertex. Then

```math
 \liminf_{k\to\infty} \frac{f(k)}{k2^k}\ \ge\ 0.771 .
```

For a bipartite tournament require the same condition on both sides,
with a witness on the opposite side and at least $`k`$ vertices per side.
The lower coefficient for the sum of the two side sizes is $`1.542`$.

[Mukunda, Theorems 1.3 and 1.5](https://github.com/Vittal-Mukunda/erdos-902-schutte/blob/schutte-paper-v1/paper/schutte_lower_bounds.pdf)
obtains approximately $`0.769503`$ and twice that number. We use his
cross-level argument and strengthen it at the third level. The upper
bound of [Erdős](https://users.renyi.hu/~p_erdos/1963-08.pdf#page=2) has
order $`k^2 2^k`$. The order asked for in
[Erdős problem 902](https://www.erdosproblems.com/902) remains open.

## 1. The covering argument

Fix either kind of tournament. In the ordinary case take $`L=R=V`$.
In the bipartite case let $`L,R`$ be the two sides in either order.
Each target set in $`L`$ of size at most $`k`$ has a common dominator
in $`R`$ and vice versa, by extending to size $`k`$. Denote by
$`D(A)`$ the set of all common dominators of $`A\subseteq L`$ in
$`R`$, and write

```math
 m_j=\min_{A\subseteq L,\ |A|=k-j}|D(A)|,\qquad 0\le j\le k.
```

It suffices to consider tournaments with total order at most
$`k^2 2^k`$, since larger orders exceed the proposed lower bounds.
All logarithms here are natural. In particular for $`N=|L|`$ we have
$`\log N\le k\log 2+O(\log k)`$. Put $`\lambda=\log 2`$.

First $`m_1\ge k+1`$. If $`|A|=k-1`$ and $`|D(A)|\le k`$, a vertex
$`y`$ beating all of $`D(A)`$ would make $`D(A\cup\{y\})`$ empty.
This is the Szekeres–Szekeres observation recalled in Mukunda's Lemma 2.2.

For $`|A|=k-j`$ let $`W=D(A)`$. The sets

```math
 S_y=\{w\in W:y\to w\},\qquad y\in L,
```

cover all $`k`$-subsets of $`W`$. Each misses at least $`m_{j-1}`$
points for $`j\ge1`$, since $`W\setminus S_y`$ contains
$`D(A\cup\{y\})`$. For $`j\ge2`$, the parts missed by any two sets
have intersection of size at least $`m_{j-2}`$ by the same argument.
Here $`m_j`$ is nondecreasing. In particular the second statement
applies even if a vertex is repeated. Taking $`|W|=m_j`$ gives the
one-round bound

```math
 \binom{m_j}{k}\le N\binom{m_j-m_{j-1}}{k}\qquad(j\ge2).
\tag{1}
```

For $`x\ge1`$ write $`F(x)=x\log x-(x-1)\log(x-1)`$ with $`F(1)=0`$.
Define for $`y\ge0`$ and $`x-y\ge1`$

```math
 \Phi(x,y)=F(x)-F(x-y)
          =\int_0^1\log\frac{x-v}{x-y-v}\,dv .
```

This function decreases in $`x`$ and increases in $`y`$. Uniformly
for integral $`xk`$ with $`1\le x\le C`$ and fixed $`C`$, Stirling's
estimate gives

```math
 \log\binom{xk}{k}=kF(x)+O_C(\log k).
\tag{2}
```

Thus if $`\liminf m_{j-1}/k\ge b`$ and $`\Phi(a,b)\gt\lambda`$
then $`m_j\gt ak`$ for all large $`k`$. Indeed, along a contrary
subsequence (1) and (2) force
$`\Phi(m_j/k,m_{j-1}/k)\le\lambda+o(1)`$, contradicting monotonicity
and continuity. We use this first with

```math
 B=2.562,\qquad \Phi(B,1)\gt\lambda,
```

so $`m_2\gt Bk`$ for large $`k`$.

## 2. A bias estimate

Write $`H`$ for entropy in nats. Suppose $`X`$ is a random
$`k`$-subset of a set of size $`m\gt k`$, and let $`G`$ be a fixed
part of that set. Put $`q=|G|/m`$ and $`p=\mathbb E|X\cap G|/k`$.
Then

```math
 kF(m/k)-H(X)\ \ge\ \frac{2km}{m-k}(p-q)^2 .
\tag{3}
```

To see this, the entropy of the membership indicators is at most
the sum of their individual entropies. By concavity we can average the
membership probabilities separately inside and outside $`G`$.
Equivalently, take an independent uniform point and record the two
bits saying whether it belongs to $`X`$ and to $`G`$. The sum after
averaging is $`m`$ times the conditional entropy of the first bit given
the second. The unconditional entropy times $`m`$ is $`kF(m/k)`$.
The difference is $`m`$ times the mutual information of the bits.
Computing this in the other direction gives

```math
 kD(p\Vert q)+(m-k)D\left(\frac{mq-kp}{m-k}\ \middle\Vert\ q\right),
```

where $`D`$ is binary relative entropy. Since
$`D(s\Vert q)\ge2(s-q)^2`$, this proves (3). The last inequality
follows by the second derivative $`1/(s(1-s))\ge4`$ and continuity.
Empty or full parts are immediate.

## 3. Two rounds on the same set

We show that $`m_3\gt Mk`$ for large $`k`$, where

```math
 M=5.662,\qquad U=2.570,\qquad P=0.609 .
```

Suppose otherwise along a sequence. Take a minimizing $`A`$ for
$`m_3`$, write $`W=D(A)`$ and $`|W|=ak`$, so $`a\le M`$.
Uniformly choose a $`k`$-subset $`X`$ of $`W`$. Let $`Y`$ be a
deterministically chosen witness beating all of $`X`$. Write

```math
 S=S_Y,\quad Z=W\setminus S,\quad |Z|=zk .
```

In particular $`B\le z\le a-1`$. Given $`Y`$, sample a fresh uniform
$`k`$-subset $`X'`$ of $`Z`$, conditionally independent of $`X`$.
Let $`Y'`$ be a deterministic witness for $`X'`$ and put
$`G=S_{Y'}`$. We will compare three fractions,

```math
 g=\frac{|G|}{|W|},\qquad
 h=\frac{|G\cap S|}{|S|},\qquad
 p=\frac{\mathbb E[|X\cap G|\mid Y,Y']}{k}.
```

### The geometry forces a bias

With probability $`1-o(1)`$ we have both $`z\le U`$ and
$`|G\cap Z|\ge P|Z|`$. In fact, among the at most $`N`$ choices for
the first witness, any one with $`z\gt U`$ can cover a fraction at most
$`\exp(-k\Phi(M,U)+O(\log k))`$ of the possible samples by (2).
Here $`\Phi(M,U)\gt\lambda`$.

Conditionally on the first witness with $`z\le U`$, any possible
second witness with $`|G\cap Z|\lt P|Z|`$ covers a fraction at most

```math
 \exp\big(-k(F(U)-F(PU))+O(\log k)\big)
```

of the new samples. Indeed $`F(z)-F(Pz)`$ decreases in $`z`$ for
$`Pz\ge1`$, as seen from the integral for $`\Phi(z,(1-P)z)`$. We have
$`F(U)-F(PU)\gt\lambda`$. Both assertions follow by union bounds.

Since $`g\le(a-B)/a`$, on the stated event

```math
 g-h=\frac z{a-z}\left(\frac{|G\cap Z|}{|Z|}-g\right)
 \ge\frac B{M-B}\left(P-\frac{M-B}{M}\right)\gt0.050 .
\tag{4}
```

In particular $`\mathbb E(g-h)\ge0.050-o(1)`$.

### The entropy bounds forbid that bias

Set

```math
 e_1=\lambda-\mathbb E\Phi(a,z),\qquad
 e_2=\lambda-\mathbb E\Phi(z,1).
```

First, $`H(X\mid Y,Y')=H(X\mid Y)=H(X)-H(Y)`$. The first
equality uses the fresh sampling in the second round, the second
uses the deterministic choice in the first. Since $`H(Y)\le\log N`$,

```math
 \mathbb E F(a-z)-H(X\mid Y,Y')/k\le e_1+o(1).
```

Condition on $`Y,Y'`$ and apply (3) to the set $`S`$ and its part
$`G\cap S`$. If $`|S|=k`$ then $`X=S`$ and $`p=h`$, so that case
costs nothing. As $`|S|\le (M-B)k`$, we obtain

```math
 (\mathbb E(p-h))^2\le\mathbb E[(p-h)^2]
 \le \frac{M-B-1}{2(M-B)}(e_1+o(1))
 \le 0.339(e_1+o(1)).
\tag{5}
```

Next, given $`Y,Y'`$ the new sample lives in $`Z\cap G`$, which has
size at most $`(z-1)k`$. This uses the lower bound $`m_1\ge k+1`$ on
the part missed by both witnesses. By (2),

```math
 H(Y'\mid Y)
 = H(X'\mid Y)-H(X'\mid Y,Y')
 \ge k\,\mathbb E\Phi(z,1)-O(\log k).
```

Thus $`I(X;Y')\le I(Y;Y')\le ke_2+o(k)`$, since $`Y`$ is determined
by $`X`$, the second round depends on $`X`$ only through $`Y`$, and
$`H(Y')\le\log N`$. In fact the two mutual informations are equal.
It follows that

```math
 F(a)-H(X\mid Y')/k\le e_2+o(1).
```

This time condition only on $`Y'`$ and apply (3) on $`W`$ with part
$`G`$. The conditional sample fraction is $`\mathbb E[p\mid Y']`$.
Consequently

```math
 (\mathbb E(g-p))^2
 \le \mathbb E\big[(g-\mathbb E[p\mid Y'])^2\big]
 \le \frac{M-1}{2M}(e_2+o(1))
 \le 0.412(e_2+o(1)).
\tag{6}
```

The two allowances in (5) and (6) cannot both be large. For $`z\ge B`$
in our range,

```math
 \lambda-\Phi(a,z)
 \le \lambda-\Phi(M,z)
 \le 0.00267-0.389(z-B),\qquad
 \lambda-\Phi(z,1)\le 0.528(z-B).
```

For the first estimate use $`\lambda-\Phi(M,B)\lt 0.00267`$ and
$`F'(M-B)=\log((M-B)/(M-B-1))\gt0.389`$. For the second use
$`\lambda-\Phi(B,1)\lt0`$ and the decreasing derivative
$`\log((z-1)^2/(z(z-2)))`$ of $`-\Phi(z,1)`$, less than $`0.528`$
at $`B`$. Taking expectations gives
$`e_1+w e_2\le0.00267`$ for $`w=389/528`$.

By weighted Cauchy–Schwarz applied to (5) and (6),

```math
 (\mathbb E(g-h))^2
 \le (0.339+0.412/w)(e_1+w e_2+o(1))
 \le \frac{93291669}{38900000000}+o(1)
 \lt (0.049)^2+o(1).
```

This contradicts (4). The argument used only the two-round covering
conditions in Section 1 and the size bound on the set of witnesses.

## 4. Propagation

Apply (1) twice, using

```math
 \Phi(11.834,5.662)\gt\lambda,\qquad
 \Phi(24.172,11.834)\gt\lambda.
```

This gives $`m_5\gt24.172k`$ for all large $`k`$. For fixed
$`j\ge5`$ set $`a_j=(24.172+1/2)2^{j-5}-1/2`$. The integral for
$`\Phi(2b+1/2,b)`$ has a strictly convex integrand in $`v`$ with
value $`\log2`$ at $`v=1/2`$ for $`b\ge1`$. Hence
$`\Phi(2b+1/2,b)\gt\lambda`$. Induction using (1) gives
$`\liminf m_j/k\ge a_j`$ for each such fixed $`j`$.

In a tournament $`m_{j+1}\ge2m_j+1`$. Indeed in a minimizing set
$`D(A)`$ for $`m_{j+1}`$ every vertex has at least $`m_j`$
in-neighbors there by adding that vertex to $`A`$. Summing degrees
proves the inequality. Thus $`|V|\ge2^{k-j}m_j`$. First let $`k`$
go to infinity with $`j`$ fixed, then let $`j`$ go to infinity.
The resulting coefficient is $`(24.172+1/2)/32=0.771`$.

For completeness, in the bipartite case apply Mukunda's minimax argument.
Let $`v`$ be the value to $`R`$ in the zero-sum game where $`R`$ scores
one when its chosen vertex beats the vertex of $`L`$, zero otherwise.
By minimax there is a distribution on $`L`$ against which each vertex
of $`R`$ scores at most $`v`$. Add a target from this distribution
to an $`A`$ attaining $`m_{j+1}`$. The expected number of surviving
dominators is at most $`v m_{j+1}`$ and at least $`m_j`$, even if a
target repeats. Thus $`m_j\le v m_{j+1}`$. With sides reversed the
same reasoning gives $`m'_j\le (1-v)m'_{j+1}`$ for the corresponding
minima. Multiplying and using $`v(1-v)\le1/4`$ gives

```math
 |L|+|R|\ge2\sqrt{|L||R|}
 \ge 2^{k-j+1}\sqrt{m_jm'_j}.
```

The bounds through each fixed $`j`$ hold for both sides separately,
so the same limits give twice the coefficient.

## 5. Arithmetic and scope checks

All displayed terminating decimals are rationals. The logarithm
comparisons can be checked by summing the first 120 terms of

```math
 \log x=2\sum_{i\ge0}\frac{u^{2i+1}}{2i+1},
 \qquad u=\frac{x-1}{x+1}\quad (x\ge1),
```

with tail at most $`2u^{241}/(241(1-u^2))`$. The
[exact checker](check_entropy.py) uses this formula with rational
arithmetic, inverting arguments below one. Run
`python3 -I -B check_entropy.py` in this directory. It verifies the five
strict gaps over $`\log 2`$, the entropy constants and the final fraction.

**Self-audit.** The two samples are independent only conditionally on
the first witness. Equation (5) uses that conditioning. In (6) we must
forget the first witness and use the conditional mean of the sample
fraction. No independence of entries of a tournament is assumed. The
proof uses the one-round entropy estimate only for a fixed number of
levels before taking the limit. There is no uniform Stirling estimate
being asserted for exponentially large sets of dominators. The
bipartite size condition excludes the vacuous interpretation noted in
the [report on Mukunda's submission](https://www.erdosproblemaday.com/submission/gntmsr).

**Prior work.** I rechecked the [earlier venue record](README.md),
[Mukunda's paper and updates](https://github.com/Vittal-Mukunda/erdos-902-schutte),
[the problem and forum](https://www.erdosproblems.com/902), the primary
1963 paper, [Jeffries](https://arxiv.org/abs/2604.08790), and searches for
Schütte, paradoxical tournaments, domination numbers, the current
coefficients, entropy and common dominators. The
[order-122 calculation](https://github.com/ajghergich/math-is-hard/tree/main/results/erdos-902-order-122)
concerns five targets and [the Cayley search](https://github.com/arhancanli/quantavane-erdos-results)
concerns four. The [multi-tournament work](https://github.com/y22t19053/dice-combinatorics-2026)
varies a different parameter. I found no matching estimate in the
bounded 11 December searches. Index-only coverage, rate limits on
citation lists and missing endpoints leave priority uncertain.
This intermediate result has no independent review or Lean verification.
