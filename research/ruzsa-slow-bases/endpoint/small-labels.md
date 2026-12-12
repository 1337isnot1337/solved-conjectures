# Keeping the parabola denominators small

For the [representation theorem](solution.md) the denominators in a quadratic group must be **small positive integers**. This makes the ratio in the [coloring lemma](coloring.md) a short pattern. We choose the characteristic of the field, then use only groups of odd degree. This replaces the averaging over translates in [the original field calculation](../fields.md#1-parabola-families). The reciprocal-parabola method is due to [Cilleruelo, Ruzsa and Vinuesa, Section 3](https://arxiv.org/pdf/0909.5024#page=6).

## Prime selection

Let $`Y\to\infty`$, and let $s$ be a positive integer tending to infinity with $`\log s=o(\log\log Y)`$. Some prime $`Y\lt p\le2Y`$ has

```math
 \sum_{r=2}^{2s}
 \left|\sum_{\substack{1\le u,v\le s\\ u+v=r}}
 \left(\frac{uv}p\right)\right|
 \le s^{7/4}.
 \tag{1}
```

Here the symbol is the Legendre symbol. In fact a proportion tending to one of the primes in this interval work.

**Proof.** Square the left side and apply Cauchy–Schwarz to bound it by $`2s`$ times the sum of the squares of the inner sums. On expanding, each term of this last sum comes from $`u+v=u'+v'=r`$ and has value $`(uv u'v'/p)`$.

For $`h=uv u'v'`$ nonsquare, this is a nonprincipal real Dirichlet character in $p$ of modulus at most $`4s^4`$ up to omission of prime factors of $h$, all below $Y$. Indeed use the quadratic character of the squarefree part of $h$. By [Siegel–Walfisz, e.g. Satz 2.13.4(iii)](https://www.uni-ulm.de/fileadmin/website_uni_ulm/mawi.inst.zawa/lehre/13anazt/Skript.pdf#page=58), its mean over these primes is $`O((\log Y)^{-10})`$ uniformly. One may sum the progression estimate over the reduced classes and subtract the estimates at the two endpoints, since $`4s^4\le\log Y`$ eventually. There are $`O(s^3)`$ terms before the factor $`2s`$.

For a square product fix $`u,v`$ and let $D$ be the positive squarefree part of $`uv`$. Then $`u'v'=Dw^2`$, so

```math
 (u'-v')^2+D(2w)^2=r^2 .
```

Uniformly in $D$, this gives $`s^{o(1)}`$ choices. To see this, in $`x^2+Dy^2=r^2`$ remove the common divisor of $x,y$, which divides $r$. Write $`X^2+DY^2=R^2`$ for the resulting primitive equation, with $R$ dividing $r$. For $`R>1`$, $Y$ is a unit modulo $R$. Every prime dividing both $D$ and $R$ would divide $X$ and would occur to exactly the first power in $`X^2+DY^2`$, which is impossible. Thus $`X/Y`$ modulo $`R^2`$ is a square root of a unit, $`-D`$. There are at most $`2^{\omega(R)+1}`$ possibilities, with two roots at most at each odd prime power and four at most at the power of two. For any two solutions giving the same root the determinant $`X_1Y_2-X_2Y_1`$ is divisible by $`R^2`$. Its absolute value is at most $`R^2/\sqrt D`$ by the area bound for the vectors $`(X_i,\sqrt D Y_i)`$. They must be parallel or perpendicular and have the same length, giving at most four choices in the class. For $`R=1`$ there are at most four directly. Summing over $`R\mid r`$ costs at most a constant times the square of the divisor function of $r$, which is $`s^{o(1)}`$ since $`r\le 2s`$. The difference and the fixed sum determine the ordered pair.

There are therefore $`s^{2+o(1)}`$ square terms. Including the factor from Cauchy–Schwarz, the mean square of the left side of (1) is at most

```math
 s^{3+o(1)}+O(s^4(\log Y)^{-10})=o(s^{7/2}).
```

This proves the claim.

## Counts at odd degrees

Fix one of these primes, an odd positive integer $e$, $`K=\mathbb F_{p^e}`$ and $`\lambda\in K^\times`$. Use the points

```math
 (x,\lambda x^2/u),\qquad x\in K^\times,\quad 1\le u\le s.
```

All these points are different. A nonzero target $`(a,\lambda b)`$ has $`s^2+O(s^{7/4})`$ ordered representations, uniformly in $`e,\lambda`$. The zero target has none.

Indeed include the labelled zero temporarily and let $`\chi`$ be the quadratic character of $K$ with $`\chi(0)=0`$. For prescribed $`u,v`$, eliminating the second horizontal input gives the number of solutions

```math
 1+\chi(uv)\chi((u+v)b-a^2).
```

The leading coefficient is nonzero since $`p>2s`$. The restriction of $`\chi`$ to the prime field is the Legendre character by oddness of $e$. Grouping by $`u+v`$ thus bounds the sum of errors by (1). At a nonzero target removing the labelled zeros costs at most $`2s`$ solutions since the other point is determined. At the zero target both inputs must vanish before their removal.

## Separating the two roots

Suppose $`u\ne v`$ and the two solutions for the horizontal inputs are $`(x,y)`$ and $`(x',y')`$, with $`x\ne x'`$. Equality of first and second coordinates gives

```math
 x-x'=-(y-y'),\qquad
 (x+x')/u=(y+y')/v.
```

Consequently for some $`c\in K`$, $`t\in K^\times`$ the two pairs of normalized inputs are

```math
 (x/u,x'/u)=(c+vt,c-vt),\qquad
 (y/v,y'/v)=(c-ut,c+ut).
```

By the [coloring lemma](coloring.md) with $`H=s`$, the ordered colors of the two normalized inputs distinguish the solutions. This also applies after subtracting a common linear term from a sum, since that term depends only on the prescribed horizontal target. For $`u=v`$ we use just the upper bound of two. Equal labels will be rare in the [weighted estimate](solution.md).
