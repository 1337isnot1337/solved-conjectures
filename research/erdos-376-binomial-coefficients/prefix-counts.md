# Counting completions of leading digit pairs

Let $B(X)$ count positive integers up to $X$ with every ternary digit at most 1 and every quinary digit at most 2. Write

```math
D=\log_3 2+\log_5 3>1.
```

The [integer interval lemma](two-base-windows.md) yields the following unconditional bounds. For some $\epsilon>0$ and all sufficiently large $X$,

```math
B(X)\gg (\log X)^{1+\epsilon}.
```

Along an unbounded sequence the stronger bound $B(X)\gg(\log X)^D$ holds. The elementary part of the argument alone gives $B(X)\gg (\log X)(\log\log X)^{D-1}$ for all sufficiently large $X$. These are estimates for two complete digit restrictions. Yu’s Theorem 2.4 gives a logarithmic lower bound for any two odd primes. [Yu](https://doi.org/10.1017/etds.2022.2)

## From a pair of prefixes to an integer

Take a ternary exponent $a$ and set $b=\lfloor a\alpha\rfloor$ for $\alpha=\log_5 3$. Thus $`r=3^a/5^b=5^{\{a\alpha\}}`$. Fix $K\ge1$ and $J=\lfloor K\alpha\rfloor$. Choose independently any ternary normalized prefix $x$ with leading digit 1 and $K$ further allowed digits, and any quinary normalized prefix $y$ with leading digit 2 and $J$ further allowed digits. Their sizes lie in $[1,3/2]$ and $[2,5/2]$. There are $2^K3^J$ pairs.

For $a\ge K+3$ and $b\ge J+3$, each pair produces an integer with precisely those prefixes if

```math
\left|\{a\alpha\}-\log_5(y/x)\right|\lt 3^{-K}/100.
```

Indeed $4/3\le y/x\le5/2$, so the target interval lies strictly inside the unit circle chart $(0,1)$. The derivative of $5^t$ there is at most $5\log 5$, hence $|rx-y|<3^{-K}/8$. In units of $5^b$, the two cylinder hulls start at $rx$ and $y$ and extend to the right by $(3^{a-K}-1)/(2\cdot5^b)$ and $(5^{b-J}-1)/(2\cdot5^b)$ respectively. Both widths exceed $3^{-K}/8$. For the first this follows from $r>1$ and $3^{a-K}\ge27$. For the second use $5^{-J}\ge3^{-K}$ and $5^{b-J}\ge125$.

The tail ratio $5^{b-J}/3^{a-K}$ equals $(3^K/5^J)/r$. It belongs to $[1/3,5]$ since $1\le3^K/5^J<5$ and the phase inequality puts $1<r<3$. Thus the exact integer difference lemma makes the hull overlap sufficient. Different pairs cannot produce the same integer at a given exponent, because that integer uniquely specifies both prefixes. Different ternary exponents give disjoint shells.

## Recurrence at the required resolution

If $h/q$ is a continued-fraction convergent to $\alpha$, each block of $q$ consecutive exponents meets every phase interval of length greater than $3/q$. The phases in the block are a common translate of $j\alpha$ for $0\le j<q$. They are within $1/q$ of the translated grid $jh/q$ since $|\alpha-h/q|<1/q^2$. The grid has spacing $1/q$.

Choose $K=\lfloor\log_3(q/1000)\rfloor$ for large $q$. Each prefix pair has a phase interval of length $2\cdot3^{-K}/100>3/q$. Every block of $q$ exponents large enough for the tail bounds therefore contributes at least $2^K3^J\gg q^D$ distinct integers. This uses the integer completion inside each pair of cylinders. Counting real crossings of prefix hulls alone would not suffice.

For $T=\lfloor\log_3 X\rfloor-1$, take the largest convergent denominator $q\le T/4$. The exponents between $T/2$ and $T$ contain $\gg T/q$ full blocks and lie above the tail cutoffs for large $T$. All their ternary shells lie below $X$. Consequently

```math
B(X)\gg Tq^{D-1}.
```

Choosing $X=3^{4q+1}$ as $q$ runs through convergent denominators gives the subsequence assertion. For the uniform elementary bound let $q'$ be the next denominator. Since $3^q$ and $5^h$ are distinct positive integers, $|q\alpha-h|\gg 3^{-q}$ for the convergent numerator $h$. The convergent inequality $|q\alpha-h|<1/q'$ gives $T/4<q'\ll3^q$. Thus $q\gg\log T$.

For the uniform power gain, apply the fixed-logarithm lower bound of Baker and Wüstholz to $q\log 3-h\log 5$. The bases are fixed rational numbers, the form is nonzero by unique factorization, and $h=O(q)$. This gives $|q\alpha-h|\gg q^{-C}$ for an absolute $C>0$. Hence $q\gg T^{1/C}$, which proves the stated bound with $\epsilon=(D-1)/C$. [Baker–Wüstholz](https://doi.org/10.1515/crll.1993.442.19)

A third fully prescribed prefix creates two independent coordinate differences for the tails. The one-dimensional interval-of-differences argument proves a common integer for two cylinders only.
