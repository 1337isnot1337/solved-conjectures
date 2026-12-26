# Large nonforcing sets from a maximum cut

**Theorem.** In any nonempty finite simple graph $`G`$ of order $`n`$
and minimum degree at least five, the number of nonforcing sets of size
$`2n/5\le k\le n/2`$ is at least $`f_k=\binom{n-k}{k}`$.
This is the upper range of the [coefficient gap](degree-five.md).
It strengthens the path comparison of
[Boyer et al., Conjecture 2](https://arxiv.org/pdf/1801.08910#page=20)
in this range.

The [earlier whole-product estimate](https://github.com/FlareZ123/sniper/blob/45f5eec7cb99ce77184f13448005e822bca3db9c/problems/path-extremal-zero-forcing/im-results/whole-product-density-agent11.md)
covers the path comparison at degree five up to $`2n/5`$.
Here we count sets disjoint from forts. They may admit some initial forces.
We construct the forts by changing the smaller side of a maximum cut.

## From independent sets to forts

A *fort* is a nonempty set with no vertex outside it having exactly one
neighbor inside. An initially blue set disjoint from a fort cannot force
all vertices, since the first force entering the fort would require
just such a vertex.

Take a cut $`(A,B)`$ maximizing the number of crossing edges. Write
$`a=|A|\le b=|B|`$. Every vertex has at least three neighbors across
the cut, since otherwise moving it would increase the cut. In particular
$`A`$ is a fort. If $`a\le k`$, the $`\binom bk\ge f_k`$ subsets of $`B`$
of size $`k`$ suffice. Assume henceforth that $`a\ge k+1`$.

On $`A`$ form a simple graph $`H`$ by adding a triangle on three chosen
neighbors of each vertex in $`B`$. Thus $`|E(H)|\le3b`$. For any independent
$`m`$-set $`S`$ of $`H`$, with $`m\le k`$, every vertex in $`B`$ has at least
two neighbors in $`A\setminus S`$. Start with $`R=\varnothing`$ and,
while some $`v\in S`$ has exactly one neighbor in
$`(A\setminus S)\cup R`$, add to $`R`$ a neighbor of $`v`$ in $`B\setminus R`$.
Such a neighbor exists by the cut property. Each $`v`$ triggers at most
one addition, as its neighbor count then stays at least two.
Consequently $`|R|\le m`$ and $`(A\setminus S)\cup R`$ is a fort.
It is nonempty because $`a>k`$.

For each $`S`$ fix one resulting $`R`$. Adjoining any $`k-m`$ vertices
of $`B\setminus R`$ to $`S`$ gives a nonforcing set, from which $`S`$ is
recovered by intersection with $`A`$. Writing $`I_m`$ for the number of
independent $`m`$-sets in $`H`$, this yields at least

```math
\sum_{m=0}^k I_m\binom{b-m}{k-m}
\tag{1}
```

distinct nonforcing sets.

## Counting the small independent sets

Put

```math
D=1+\frac{6b}{a},\qquad r=\frac aD,\qquad M=\lceil n/14\rceil.
```

We have $`D\ge7`$ and $`r\le n/14\lt k`$, so $`r\le M\le k`$.
We claim that for every $`\lambda\ge0`$,

```math
F(\lambda):=\sum_{m=0}^{M} I_m\lambda^m\ \ge\ (1+D\lambda)^r.
\tag{2}
```

We use the classical clique count on the complement of $`H`$.
[Moon and Moser](https://real.mtak.hu/201267/) stated the general bound.
Hadžiivanov and Nikiforov proved it for every clique size. See
[Reiher, equation (1.1)](https://arxiv.org/pdf/1212.2454#page=3).
We give the argument since we need a bound on a truncated sum.

For an independent set $`U`$ let $`d(U)`$ count vertices outside $`U`$ that
can be added while preserving independence. For $`j\ge2`$ with $`I_j>0`$,
Cauchy–Schwarz and a double count give

```math
\frac{j^2 I_j^2}{I_{j-1}}
\le \sum_{|U|=j-1} d(U)^2
= \sum_{|S|=j}\sum_{v\in S}d(S\setminus\{v\})
\le a I_j+(j-1)(j+1) I_{j+1},
```

where the sums range over independent sets. Indeed,
$`\sum_{|U|=j-1}d(U)=jI_j`$. For fixed $`S`$, a vertex addable to $`S`$
is counted $`j`$ times in the inner sum. Every other vertex is counted
at most once. A vertex in $`S`$ must itself be deleted to be added back,
and an outside vertex can become addable only by deleting its sole
neighbor in $`S`$.

We deduce for all $`j\ge0`$ that

```math
(j+1)I_{j+1}\ge(a-jD)I_j.
\tag{3}
```

This holds immediately for $`j\ge r`$ since the right side is nonpositive.
For $`j\lt r`$ use induction, starting with $`I_0=1`$, $`I_1=a`$ and
$`2I_2/I_1=a-1-2|E(H)|/a\ge a-D`$. At $`2\le j\lt r`$ the preceding
bounds give $`I_{j-1},I_j>0`$, and the double count gives

```math
\frac{(j+1)I_{j+1}}{I_j}
\ge\frac{j(j I_j/I_{j-1})-a}{j-1}
\ge\frac{j(a-(j-1)D)-a}{j-1}=a-jD.
```

By (3) every coefficient of $`(1+D\lambda)F'(\lambda)-aF(\lambda)`$
below degree $`M`$ is nonnegative. The top coefficient is
$`(MD-a)I_M\ge0`$ since $`M\ge r`$. Thus

```math
\frac{d}{d\lambda}
\left(\log F(\lambda)-r\log(1+D\lambda)\right)\ge0
\qquad(\lambda\ge0).
```

Here $`F(\lambda)\ge F(0)=1`$, so the logarithms are defined.
The difference of logarithms is zero at $`\lambda=0`$, proving (2).

## Comparing with the path

Write $`p=k/n`$ and $`x=b/n-1/2`$, so $`2/5\le p\lt 1/2-x`$ and $`0\le x\lt 1/10`$.
For $`m\le M`$, every index in the following product is at most
$`M-1\lt n/14`$. Since $`(k-i)/(b-i)`$ decreases with $`i`$, we get

```math
\frac{\binom{b-m}{k-m}}{\binom bk}
=\prod_{i=0}^{m-1}\frac{k-i}{b-i}
\ge\lambda^m,\qquad
\lambda=\frac{2/5-1/14}{1/2+x-1/14}
=\frac{23/30}{1+7x/3}.
```

Equations (1) and (2) give at least $`\binom bk(1+D\lambda)^r`$
nonforcing sets. Since $`D=7+12x/(1/2-x)\ge7+24x`$,
we have $`1+D\lambda\ge191/30`$. Also

```math
\frac rn=\frac{(1/2-x)^2}{7/2+5x}
\ge\frac1{14}-\frac x2.
```

The last inequality follows by clearing the denominator, leaving
$`11x/28+7x^2/2\ge0`$.

To bound $`f_k`$, use a right-endpoint sum for
the decreasing integrand below to bound the logarithm of
$`\binom{n-k}{k}/\binom bk=\prod_{i=b+1}^{n-k}i/(i-k)`$. With natural
logarithms,

```math
\frac1n\log\frac{f_k}{\binom bk}
\le \int_{1/2+x}^{1-p}\log\frac{y}{y-p}\,dy
=:J(p,x).
```

The derivative with respect to $`p`$ is
$`\log((1-2p)^2/((1-p)(1/2+x-p)))`$, which is negative because
$`2(1-2p)/(1-p)\le2/3`$. At $`p=2/5`$, the integrand is at least
$`\log3`$ throughout $`[1/2,3/5]`$. Thus

```math
J(p,x)\le J(2/5,0)-x\log3
=\frac1{10}\log\frac{6^6}{5^5\,2^2}-x\log3
\le\left(\frac1{14}-\frac x2\right)\log\frac{191}{30}.
```

The last comparison follows from the two integer inequalities

```math
191^5 (5^5\,2^2)^7 > 30^5\,6^{42},\qquad
191\lt 30\cdot 3^2.
```

This proves $`f_k\le\binom bk(1+D\lambda)^r`$, as required.

## Checks and related work

Run `python3 -I -B check_large_sets.py` in this directory. The
[checker](check_large_sets.py) verifies the rational constants and
enumerates the construction for a maximum cut of a graph on 20 vertices.
In this example, adding one vertex to the fort can make a second
addition necessary. The checker also tests (2) for two disjoint seven-vertex
cliques, including an equality case and a case with $`I_M=0`$.
The [Lean proof](FortFiveHigh.lean) uses the same truncated sum. See the
[verification instructions](degree-five.md#verification).

For the full independence polynomial, [Sah, Sawhney, Stoner and Zhao,
Theorem 1.7](https://arxiv.org/pdf/1805.04021) prove a product lower
bound in terms of the degree sequence. [Lee and Seo, Theorem 1.1](https://arxiv.org/html/2602.02450v2#S1)
allow distinct weights at the vertices. For a common weight $`\lambda`$
their product bound implies $`(1+D\lambda)^{a/D}`$ for the full sum by
Jensen's inequality, since the average of $`1+\deg_H(v)`$ is at most
$`D`$ and

```math
\frac{\log(1+s\lambda)}{s}
=\int_0^\lambda \frac{dt}{1+st}
```

is nonincreasing and convex in $`s>0`$. Equation (2) retains this bound
using only the levels through $`M`$, where the binomial ratio in (1)
admits the uniform estimate used above.

Clear1nsight developed this argument with OpenAI Codex for
[issue 323](https://github.com/1337isnot1337/solved-conjectures/issues/323).
