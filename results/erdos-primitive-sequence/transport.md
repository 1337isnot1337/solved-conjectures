# When can a primitive set be dense at prescribed scales?

A set of positive integers is *primitive* if no distinct members divide one another. Write $`A(X)=|A\cap[1,X]|`$. On [p. 101 of his 1980 survey](https://users.renyi.hu/~p_erdos/1980-03.pdf#page=13) Erdős asks for a necessary and sufficient condition on strictly increasing exponents $`n_i`$ for one primitive set to satisfy $`A(2^{n_i})\gg 2^{n_i}`$ for every $`i`$. This is the last question in [Erdős Problem 892](https://www.erdosproblems.com/892).

Here is a test using just the supplied cutoffs and finite linear programs. It applies to **any** increasing sequence of integer cutoffs $`2\le X_1\lt X_2\lt\cdots`$. For Erdős's question use $`X_i=2^{n_i}`$ with positive integer exponents.

[Henriksson’s earlier Theorem 1](https://zenodo.org/records/24973807/files/Erdos-892-primitive-scales.pdf#page=1) has an equivalent matching formulation. The [source comparison](REVIEW.md#matching-and-transport) identifies its optimum with the transport gap used below.

## The criterion

Write $`u\prec v`$ if $`v`$ is a positive integer multiple of $`u`$ other than $`u`$ itself. Form any finite probability mixture of the uniform laws on $`[1,X_i]\cap\mathbb N`$. Take two random integers $`U,V`$ with that same marginal law, allowing arbitrary dependence.

**Theorem.** There is a primitive $`A`$ with $`\inf_i A(X_i)/X_i>0`$ if and only if there is a number $`\delta>0`$ such that every such mixture and coupling satisfies

```math
\Pr(U\not\prec V)\ge\delta.
```

Thus failure has a witness in the form of a sequence of finite couplings for which the second sample is a proper multiple of the first with probability tending to one. Independence of the samples would change the test.

More explicitly, for the first $`h`$ cutoffs put $`N=X_h`$. Choose nonnegative variables $`w_i`$ summing to one and put

```math
 \mu(u)=\sum_{i\le h:\,X_i\ge u}\frac{w_i}{X_i}
 \qquad(1\le u\le N).
```

Maximize $`\sum_{u\prec v} z_{uv}`$ subject to $`z_{uv}\ge 0`$ on proper divisibility pairs in $`[1,N]`$ and

```math
 \sum_{v:\,u\prec v}z_{uv}\le\mu(u),
 \qquad
 \sum_{u:\,u\prec v}z_{uv}\le\mu(v).
```

Let $`d_h`$ be one minus this maximum. The condition is

```math
 \inf_{h\ge1} d_h>0.
```

Indeed any coupling restricts to such a transport on the proper pairs, and any feasible transport extends to a coupling by matching the unused row and column masses. There are $`O(N\log N)`$ proper pairs by summing $`\lfloor N/u\rfloor-1`$. No unknown primitive set occurs in the test. It is an infinite uniform bound on finite optima, with size measured in the largest cutoff, which can be exponential in the input exponent. It makes no claim of a finite stopping rule.

## What the finite programs measure

Fix the weights. Make a bipartite network with left and right copies of $`[1,N]`$. Use the capacities $`\mu`$ from the source to the left and from the right to the sink. Put an arc of capacity two from $`u`$ on the left to $`v`$ on the right whenever $`u\prec v`$. The maximum flow is the maximum transported mass for these weights.

For $`S\subseteq [1,N]`$ write $`D(S)=\{v\le N:\exists u\in S,\ u\prec v\}`$. By max-flow min-cut, one minus the flow is

```math
 \max_S\big(\mu(S)-\mu(D(S))\big).
```

In fact no minimum cut crosses a capacity-two arc since cutting at the source costs one. With $`S`$ on the source side on the left, the cheapest choice on the right includes exactly $`D(S)`$.

The difference is at most $`\mu(S\setminus D(S))`$, and this last set is primitive. Conversely for any primitive $`B\subseteq[1,N]`$, take $`S=B\cup D(B)`$. Transitivity gives $`D(S)=D(B)`$, disjoint from $`B`$. Hence the deficiency is exactly the maximum mass of a primitive set.

This already proves necessity by restricting the given $`A`$ to $`[1,N]`$. For sufficiency suppose $`d_h\ge\delta>0`$ for every $`h`$. For every probability vector $`w`$ on the first $`h`$ cutoffs there is a primitive $`B\subseteq[1,N]`$ with

```math
 \sum_{i\le h} w_i B(X_i)/X_i\ge\delta.
```

The finite minimax theorem, with payoff matrix $`B(X_i)/X_i`$, gives a probability distribution on these primitive sets for which the expected density is at least $`\delta`$ at **each** of the first $`h`$ cutoffs. Put $`f_h(m)=\Pr(m\in B)`$, zero beyond $`N`$. On every finite strict divisibility chain the sum of $`f_h`$ is at most one. Pass to a coordinatewise convergent subsequence as $`h\to\infty`$ by diagonal selection in $`[0,1]^{\mathbb N}`$. Its limit $`f`$ obeys

```math
 0\le f\le1,\qquad
 \sum_{m\in C}f(m)\le1\quad\text{for every finite chain } C,\qquad
 \sum_{m\le X_i} f(m)\ge\delta X_i\quad\text{for every } i. \tag{1}
```

Every sum used to pass to the limit is finite. A distribution with large separate expectations does not by itself give a single primitive set meeting all the cutoffs. We now prove the needed conversion.

## Moving the mass below the cutoffs

The idea is to divide out a large prime so that we can later multiply by a smaller prime encoding a rank. The primes used for division must be fixed across all cutoffs. We remove bounded powers of two at the same time so that the final set can include 2.

Choose an integer $`b\ge0`$ with $`2^{-b-1}\le\delta/4`$. For a large integer $`s\ge2`$, put

```math
 P=\{p\text{ prime}:2^s\lt p\le 2^{s^2}\},\qquad
 R=\sum_{p\in P}\sum_{a=0}^b\frac1{2^a p},
 \qquad J=s^2+b.
```

We may and do take $`s`$ so large that

```math
 \prod_{p\in P}(1-1/p)\le\delta/8.
```

Indeed Mertens' product theorem gives a product asymptotic to $`1/s`$. We will impose one further condition on $`s`$ below. For fixed $`s`$ the integers divisible by no prime in $`P`$ form a periodic set of exactly this density by the Chinese remainder theorem. Thus for all sufficiently large $`X=X_i`$, at most $`\delta X/4`$ integers up to $`X`$ avoid $`P`$. At most $`\delta X/4`$ are divisible by $`2^{b+1}`$. As $`f\le1`$, at least $`\delta X/2`$ of its mass remains.

Define, independently of $`X`$,

```math
 g(m)=\frac{\mathbf 1_{\{m\ {\rm odd}\}}}{R}
 \sum_{p\in P}\sum_{a=0}^b \frac{f(2^a p m)}{2^a p}.
```

This is again in $`[0,1]`$ with sum at most one on every finite chain. For each fixed multiplier the image of a strict chain is a strict chain. Restriction to odd inputs and averaging preserve the bound.

For each remaining integer $`n\le X`$ choose a prime $`p\in P`$ dividing it and write $`n=2^a p m`$ with $`m`$ odd and $`0\le a\le b`$. Let $`j=\lfloor\log_2(2^a p)\rfloor`$. Then $`s\le j\le J`$, $`m\le X/2^j`$ and $`2^j/(2^a p)>1/2`$. Distinct $`n`$ use distinct triples $`(a,p,m)`$, so

```math
 \sum_{j=s}^J 2^j\sum_{m\le X/2^j}g(m)
 \ge \frac{\delta X}{4R}. \tag{2}
```

The sum contains at most $`J`$ terms. Put $`\eta=\delta/(8RJ)`$. For every sufficiently large $`X=X_i`$ there is some $`Y=X/2^j`$, with $`s\le j\le J`$, at which

```math
 \sum_{m\le Y}g(m)\ge 2\eta Y.
```

Set $`B=\{m:g(m)\ge\eta\}`$. Since $`g\le1`$, we get $`B(Y)\ge\eta Y`$ at each of these smaller cutoffs. The set $`B`$ is fixed even though $`j`$ may depend on $`X`$.

## Recovering a single primitive set

Every strict chain in $`B`$ has length at most $`K=\lfloor 1/\eta\rfloor`$. For $`m\in B`$ let $`r(m)`$ be the largest length of a chain in $`B`$ ending at $`m`$. Proper divisibility strictly increases this rank.

Take $`K`$ distinct primes $`q_1,\ldots,q_K`$ in $`(2^{s-1},2^s)`$ and require

```math
 K 2^{1-s}\le \eta/2.
```

These are the additional requirements on $`s`$. They hold for all sufficiently large $`s`$ since $`R\le 2\sum_{m\le 2^{s^2}}1/m=O(s^2)`$, so $`1/\eta=O_\delta(s^4)`$, and the prime number theorem gives $`\gg 2^s/s`$ primes in the interval. All parameters are fixed before considering how large $`X`$ must be.

Remove from $`B`$ every multiple of any $`q_j`$, leaving $`B'`$. At most $`K 2^{1-s}Y`$ integers up to $`Y`$ are lost. Form

```math
 A=\{2\}\cup\{m q_{r(m)}:m\in B'\}.
```

The products are odd and exceed 2. Each product has exactly one of the marking primes, appearing once. Divisibility between products therefore requires identical marking primes and divisibility between the original integers. Equal rank rules out proper divisibility, and equality of products forces equality of inputs. Thus $`A`$ is primitive and the marking map is injective.

For the choice of $`Y`$ obtained at $`X`$, every marked product from $`m\le Y`$ lies below $`2^sY\le X`$. Consequently

```math
 A(X)\ge B'(Y)\ge \eta Y/2\ge \eta\,2^{-J-1} X.
```

This holds at every sufficiently large prescribed cutoff. At each of the finitely many earlier ones $`A`$ contains 2, so the minimum of their density ratios is positive as well. This completes the proof.
