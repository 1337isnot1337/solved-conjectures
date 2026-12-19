# The cost of filling a tile-count residue

Let $p=n+1$ be an odd prime. Permit the trivial tiling temporarily, and write $m_r$ for the least tile count congruent to $r$ modulo $p$. Put $M=\max_r m_r$. The following partial result applies to arbitrary homothetic cube dissections. As $p$ tends to infinity,

```math
 M-p+1\ \le\ c(n)\ \le\ M+O\big(n^2(n/2+1)^n+(4\sqrt n+2)^n\big).
```

In particular the error is exponentially small on the scale $n^n$. Prather already suggested organizing the construction by these residues. We give a uniform bound on all remaining counts within each residue. [Prather, §2](https://arxiv.org/abs/1910.06206)

## The common divisors of short grid increments

For even $n$, take $B=\lceil 2\sqrt n\rceil$ and let $D$ be the gcd of the integers $a^n-1$ for $2\le a\le B$. Then

```math
 D=\prod_{q>B,\ q\ {\rm prime},\ q-1\mid n}q.
```

Every prime $q$ dividing $D$ exceeds $B$ (test $a=q$ otherwise). All positive integers up to $B$ are $`n`$th roots of unity modulo $q$. So are their negatives and their ratios.

There are more than $B^2/4$ coprime ordered pairs of positive integers at most $B$. Indeed the pairs with a common prime factor number at most $B^2\sum_{k=2}^{\infty} k^{-2}$, and this sum is strictly below $1/4+\int_2^\infty x^{-2} dx=3/4$. Their reduced fractions are distinct modulo any integer $Q>B^2$ coprime to all the denominators, since a nonzero cross determinant has absolute value less than $B^2$. Thus $q>B^2$ would give more than $n$ roots in a field, which is impossible. Also $q^2$ cannot divide $D$, since the unit group modulo the odd prime square is cyclic and has at most $n$ roots of $x^n=1$, whereas $q^2>B^2$.

It remains to identify the primes $B<q\le B^2$. For any nonzero residue $u$ modulo $q$, place the $B+1$ distinct residues $0,u,\ldots,Bu$ on a circle of circumference $q$. Two consecutive residues have clockwise gap at most $q/(B+1)<B$. Their difference gives $u=\pm a/b$ modulo $q$ for some $1\le a,b\le B$. Therefore the entire multiplicative group consists of $`n`$th roots, so $q-1\mid n$. The reverse implication follows from Fermat's theorem. This proves the formula.

## From the gcd to actual tilings

Replacing any one cube by an $a$-by-$`\cdots`$-by-$`a`$ grid adds $a^n-1$ tiles. Let $A=2^n-1$. In the cyclic group modulo $A$, the increments up to $B$ generate the multiples of $D$. Every such residue is a sum of at most $A/D-1$ increments. Indeed the directed graph of addition by the increments reaches the whole subgroup (in a finite group negatives are positive multiples), and a shortest path repeats no vertex.

For sufficiently large $n$, we have $B<p$. For each prime $q\mid D$ other than $p$, now also allow the increment $q^n-1$. It is $-1$ modulo $q$ and zero modulo every other prime divisor of $D$. Also $q\le n/2+1$, since $q-1$ is a proper divisor of $n$. For any given multiple $x$ of $p$, choose between zero and $q-1$ copies of each such increment so their sum $y$ agrees with $x$ modulo $D$. Next match $x-y$ modulo $A$ using the short increments. The total cost of these two stages is at most

```math
 T=(A/D-1)(B^n-1)+\sum_{q\mid D,\ q\ne p}(q-1)(q^n-1).
```

Whenever $x\ge T$, the remaining difference is a nonnegative multiple of $A$, itself an allowed increment. Thus every multiple of $p$ at least $T$ is obtainable using grids of side parameter strictly below $p$. The first term is at most $(4\sqrt n+2)^n$ and the sum is at most $n^2(n/2+1)^n$.

The numbers $m_r$ exist, for example by repeated subdivision into $p^n$ pieces, an increment congruent to $-1$ modulo $p$. For $k\ge M+T$ start with the least tiling in its residue and add the multiple $k-m_r$. In the other direction, if $M>p$ then $M-p$ fails to occur. If $M\le p$ the lower bound follows from $c(n)\ge1$. Allowing the trivial tiling has no effect on the eventual cutoff.

## Remaining geometric question

Regular subdivisions by parameters below $p$ preserve the residue of the count. The argument gives no small representative in a new residue and no lower bound on its first appearance. Resolving Erdős's strict inequality requires geometric control of those first tilings, including the possible transition window of size $T$ near $n^n$.
