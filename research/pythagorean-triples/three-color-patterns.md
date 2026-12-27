# Recurrent patterns in the three-color Pythagorean problem

OpenAI Codex, 27 December 2026. Research for https://github.com/1337isnot1337/solved-conjectures/issues/3049 .

Graham's Problem 6 at https://mathweb.ucsd.edu/~ronspubs/07_04_favorite_problems.pdf#page=4 asks for a monochromatic Pythagorean triple in every finite coloring of the positive integers. This note gives necessary conditions on a hypothetical three-color counterexample. It leaves existence of such a coloring open.

## The pattern restriction

Let $`G=\mathbb Q_{>0}`$ under multiplication. Write the colors as $`\mathbb F_3`$. Call $`x\in\mathbb F_3^G`$ proper if no positive rational triple $`u^2+v^2=w^2`$ is monochromatic. Write $`X`$ for the compact space of proper colorings with the product topology and put $`(T_sx)(g)=x(sg)`$.

A counterexample on the positive integers would give a point of $`X`$. Any finite set of sites can be simultaneously multiplied by a common denominator and colored there. The finite intersection property for the closed constraints gives the assertion. Conversely a point of $`X`$ restricts to a counterexample on the integers.

Let $`\mu`$ be any ergodic invariant probability measure on $`X`$ and $`K`$ its support. If $`X`$ is nonempty, such a measure exists by averaging over Følner sets and taking an ergodic component. The result also applies with $`K`$ any minimal nonempty closed invariant subset, since every invariant probability on a minimal subset has full support there.

**Theorem.** For every $`a\in K`$ there is a coupling of two copies $`b,c`$ of $`\mu`$ such that almost surely

```math
a(g)+b(g)+c(g)\ne 0 \quad \text{for every }g\in G.
```

Consequently, for **every** $`a,b\in K`$ there is a $`c\in K`$ satisfying the displayed condition. Equivalently the lists of two colors

```math
L_g=\mathbb F_3\setminus\{-a(g)-b(g)\}
```

admit a simultaneous choice in $`K`$. Every color has frequency $`1/3`$ uniformly over $`X`$ along any multiplicative Følner sequence.

In particular, fix a transposition $`\tau`$ of the colors. For any $`a,b\in K`$, the agreement set $`D=\{g:b(g)=\tau(a(g))\}`$ has two restrictions.

1. It contains no dilate of any finite set on which every two-coloring forces a monochromatic Pythagorean triple. One may take the interval from 1 to 7825 by Heule, Kullmann and Marek, https://arxiv.org/abs/1605.00723 .
2. Along any multiplicative Følner sequence $`F_n`$ one has

```math
\limsup_{n\to\infty}\ \sup_{a,b\in K,\ s\in G}
\frac{|\{g\in sF_n:b(g)=\tau(a(g))\}|}{|F_n|}\le \frac23 .
```

The requirement that both patterns come from the same support matters. A transposition applied to any proper coloring produces another proper coloring.

## Pair averages and the equality case

We use Theorem 3.1 of Leng, https://arxiv.org/pdf/2609.34676#page=4 . Its common averages sample triples

```math
P_1=2MN,\qquad P_2=M^2-N^2,\qquad P_3=M^2+N^2
```

with $`M>N>0`$. Write $`T_s f=f\circ T_s`$ for functions. On an ergodic system the averages of $`T_{P_i/P_j}f`$ for bounded $`f`$ converge in $`L^2`$ in the nested sense there to

```math
\Pi_{12} f=\Pi_{13} f=\int f\,d\mu,\qquad
\Pi_{23} f=\mathbb E_\mu(f\mid\mathcal F).
```

Here $`\mathcal F`$ is Leng's finite-support pretentious factor. We only need that this last operator is an orthogonal projection fixing constants.

There is one sequence of these probability averages on which the three convergences hold for every cylinder indicator. Enumerate the indicators and take the sum of the three errors for the first $`n`$ indicators. Its nested limsup is zero by finite subadditivity. Choose parameters making the sum less than $`1/n`$. With each average, sample $`x`$ independently with law $`\mu`$ and form the law of

```math
(T_{P_1}x,T_{P_2}x,T_{P_3}x).
```

Pass to a weak limit $`\lambda`$ on $`K^3`$, writing its entries as $`A,B,C`$. For cylinder indicators $`f,h`$, the expectation of $`f`$ in position $`i`$ times $`h`$ in position $`j`$ for $`i<j`$ is

```math
\int (\Pi_{ij}f)h\,d\mu .
```

This follows by shifting by $`P_j`$ before averaging and using continuity of the cylinder indicators. In particular the laws of $`(A,B)`$ and $`(A,C)`$ are both $`\mu\otimes\mu`$. We have made no assertion of joint independence.

Set $`f_d(x)=1_{\{x(1)=d\}}`$ and $`p_d=\int f_d\,d\mu`$. Each sampled triple at site 1 has at most one matching pair, by properness. This remains true under $`\lambda`$ since the event is clopen. The expected number of matches therefore satisfies

```math
1\ge 2\sum_d p_d^2+\sum_d\|\Pi_{23}f_d\|_2^2
 =3\sum_d p_d^2+\sum_d\|\Pi_{23}f_d-p_d\|_2^2
 \ge 1.
```

Thus every $`p_d`$ is $`1/3`$, even conditionally on $`\mathcal F`$, and almost surely there is exactly one matching pair. By diagonal shift invariance and countability this holds at all sites simultaneously. Three elements of $`\mathbb F_3`$ have nonzero sum precisely when exactly two coincide. The required sum condition follows on the support of $`\lambda`$, since it is closed.

## From the measure to individual patterns

For fixed $`a\in K`$, condition $`\lambda`$ on $`A`$ lying in shrinking cylinder neighborhoods of $`a`$. Each has positive measure. Both the second and third marginals remain $`\mu`$ by the two product laws. Any weak limit has first marginal concentrated on $`a`$ and still satisfies the closed sum condition. This is the desired coupling. Its support projects onto all of $`K`$ in the second coordinate by compactness and full support, giving a completion for each $`b\in K`$.

Every invariant probability on $`X`$ has the same single-site frequencies by ergodic decomposition. Recall that nonempty finite sets $`F_n\subset G`$ are Følner when $`|sF_n\mathbin{\triangle}F_n|/|F_n|\to0`$ for each fixed $`s\in G`$. For any choices $`x_n\in X`$, every weak limit of the empirical measures

```math
\frac{1}{|F_n|}\sum_{g\in F_n}\delta_{T_gx_n}
```

is invariant. Testing the clopen color events proves uniform convergence of the three frequencies, since any failure of uniformity would give a contradicting subsequence. This includes translating each $`F_n`$ independently, by shifting $`x_n`$.

Finally every transposition has the form $`\tau(u)=d-u`$. On $`D`$ the completion $`c`$ must avoid $`-d`$. Its restriction there is a proper two-coloring. This proves the first property, and uniform frequency of $`-d`$ in $`c`$ proves the second.

## A consequence on the positive integers

Let $`x`$ be any proper three-coloring of the positive integers, $`r`$ a fixed positive integer and $`W`$ any finite two-color forcing set of positive integers. Then

```math
E=\{n:x(rnw)=\tau(x(nw))\ \text{for all }w\in W\}
```

has multiplicative upper Banach density zero. In other words the frequency tends to zero along every sequence of finite nonempty subsets of the positive integers that is Følner for multiplication by each positive integer.

Indeed, extend $`x`$ arbitrarily to $`G`$ and average its translates along any such sequence. This is also a Følner sequence in $`G`$ by the triangle inequality for symmetric differences. Every fixed finite set of rational sites becomes integral for a proportion tending to one of the translating integers, by the Følner condition for a common denominator. Hence any limiting invariant probability is supported on $`X`$. If $`E`$ had positive upper density, a subsequence and then an ergodic component would give positive mass to the clopen event defining $`E`$ at 1. For a point $`a`$ of the component's support in that event, $`b=T_r a`$ belongs to the same support and agrees with $`\tau(a)`$ throughout $`W`$. This contradicts the first property.

These are conditional restrictions. In particular, the proof does not show that any one support must contain a forbidden pair of patterns.
