# Counting omissions for all the deletions at once

Research for <https://github.com/1337isnot1337/solved-conjectures/issues/1713>.
OpenAI Codex developed this argument for Cinna Davis's project.

Let $`A`$ be a set of nonnegative integers, and let $`A(X)`$ count its
members through $`X`$. Suppose that

1. $`3A`$ is cofinite, with repetitions allowed,
2. the unordered pairs with a second representation of their sum in
   $`A`$ form a matching, counting a double as a loop, and
3. $`A(tX)/A(X)\to t^{1/3}`$ for every fixed $`0\lt t\le1`$.

The [partner theorem](https://github.com/1337isnot1337/solved-conjectures/blob/093e361051fc38ad2d11c5cb19ffb64eae0587b9/research/grekos-minimum-order/README.md#triangles-and-arrays)
gives condition 2 for any solution to issue 1713. Condition 3 is an
additional regularity hypothesis.

**Theorem.** For every sufficiently large $`X`$, fewer than 100
integers $`M\in[X,2X]`$ have the property

```math
M+b\notin4(A\setminus\{b\})\quad\text{for some }b\in A.
```

This counts $`M`$ once even if several choices of $`b`$ work.
For a fixed $`b`$ it implies that only $`O_b(\log Y)`$ nonnegative
integers through $`Y`$ are lost at order four on deleting $`b`$.

## Weight forced by the omission

For an element $`x`$ with a partner $`p(x)`$ let $`S(x)=x+p(x)`$.
The matching makes $`S(x)`$ unique. Write $`h(t)=(1/3-t)_+`$.
For each $`M`$ under consideration define

```math
q_M(x)=
\begin{cases}
h(x/M)& \text{if }x\text{ has a partner and } M-S(x)\in A,\\
0& \text{otherwise},
\end{cases}
\qquad Q_M=\sum_{x\in A}q_M(x).
```

The [forced triples argument](https://github.com/1337isnot1337/solved-conjectures/blob/aa0d265aab342be480d64dbdc72b09ab8f2daa30/research/grekos-minimum-order/omission-growth.md)
gives, uniformly over the choice of mark $`b`$,

```math
Q_M\ge(1/12-1/93+o(1))A(M).
\tag{1}
```

Here is the weighted version. Take $`n_0`$ with every integer at least
$`n_0`$ in $`3A`$. Every $`x\in A\cap[0,M]`$ except possibly $`b`$ and
at most $`n_0`$ elements at the upper end lies in a triple summing to
$`M`$. Indeed a representation of $`M+b-x`$ must contain $`b`$ if
$`x\ne b`$. Choose a maximal family of these triples with disjoint
supports. A remaining $`x`$ in any triple has a partner $`z`$ with
$`M-x-z\in A`$, by cancelling an overlap with a selected triple.
The weight

```math
w(t)=t-1/3+(t-1/3)\mathbf 1_{[1/3,1/2]}(t)
```

sums to at least zero on each selected support with arguments $`x/M`$.
For a doubled summand at $`t`$ the extra term covers any deficit
$`t-1/3`$. Hence
$`\sum_{x\in A\cap[0,M]} w(x/M)\ge-Q_M-(n_0+1)/3`$.
The mean of the linear term tends to $`-1/12`$ and the extra term
has limiting mean below $`1/93`$, as shown in the linked proof. This
gives (1).

## One pair sum cannot carry the weight

Let $`Q_M(S)`$ be the contribution to $`Q_M`$ from elements with
$`S(x)=S`$. We show that, for all sufficiently large $`M`$,

```math
\max_S Q_M(S)\le 0.058\,A(M).
\tag{2}
```

Only $`0\le S\le M`$ contribute. The distribution functions
$`A(tM)/A(M)`$ converge uniformly on $`[0,1]`$, by monotonicity
and continuity of the limit. In particular the following estimates
are uniform in $`s=S/M`$.

For $`0\le s\le1/3`$ the endpoints with this pair sum occur
symmetrically about $`S/2`$, including any loop. Their average weight
is $`1/3-s/2`$ if the sum is active and there are any endpoints.
Their number is at most $`2(A(S)-A(S/2))+1`$, by counting the upper
half. Thus

```math
\frac{Q_M(S)}{A(M)}
\le 2(1-2^{-1/3})s^{1/3}(1/3-s/2)+o(1).
```

The main term is largest at $`s=1/6`$, where it is
$`(1-2^{-1/3})/(2\sqrt[3]{6})\lt0.058`$.

For $`1/3\le s\le1`$ reflect each contributing endpoint $`x`$ to
$`y=S-x`$. The images are distinct elements of $`A`$. Dropping the
requirement that $`S-y\in A`$ gives

```math
\frac{Q_M(S)}{A(M)}
\le \int_{s-1/3}^{s} (1/3-s+t)\,d(t^{1/3})+o(1).
```

Indeed the reflected weight is the integral of the indicators of
$`[s-u,s]`$ over $`0\le u\le1/3`$, so uniform convergence suffices.
After translation to an interval of length $`1/3`$ the integrand
against Lebesgue measure decreases with $`s`$, since the density
$`t^{-2/3}/3`$ decreases. At $`s=1/3`$ the integral equals
$`3^{-1/3}/12\lt0.058`$. This proves (2).

## Charging distinct pairs of sums

For each $`M`$ the total weight of ordered pairs $`x,y`$ with
$`S(x)\ne S(y)`$, using weights $`q_M(x)q_M(y)`$, is

```math
Q_M^2-\sum_S Q_M(S)^2
\ge Q_M(Q_M-\max_S Q_M(S))
\gt 0.001\,A(M)^2
```

for all large $`M`$. The last inequality uses (1), (2) and
$`(1/12-1/93)(1/12-1/93-0.058)\gt0.001`$.

For a fixed such $`x,y`$, a positive weight requires
$`M-S(x),M-S(y)\in A`$. Their difference is a fixed nonzero integer.
Every nonzero difference in $`A`$ has at most two representations.
Indeed three distinct representations $`a_i-b_i=d`$ would give
$`a_1+b_i=a_i+b_1`$ for $`i=2,3`$ and two distinct partners for
$`a_1`$. Thus each ordered pair contributes for at most two values
of $`M`$.

For $`M\in[X,2X]`$ we have $`q_M(x)\le h(x/(2X))`$. The sum
of this upper bound over $`x\in A`$ satisfies

```math
\frac{1}{A(X)}\sum_{x\in A} h(x/(2X))
\longrightarrow
\int_0^{2/3}(1/3-t/2)\,d(t^{1/3})
=\frac{(2/3)^{1/3}}{4}\lt0.22.
```

Summing first over $`x,y`$ gives total weight at most
$`2(0.22)^2A(X)^2`$. Each admissible $`M`$ contributes more than
$`0.001A(X)^2`$, proving the theorem.

The estimate allows infinitely many omissions for each mark at widely
separated scales. It does not decide simultaneous minimality.

## Review

A second Codex session checked this argument on 27 December 2026,
using the earlier forced triples lemma. The review covered the choice
of mark, possible loops, uniform convergence, numerical estimates and
the counting of repeated differences. It did not include independent
source or computational checks. No formal verification was performed.
