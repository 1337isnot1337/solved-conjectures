# The exceptional degree in characteristic seven

Use the notation and identities (1) and (2) of [the two-moment lemma](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/quadrangle-lift-eight-cycles/MOMENTS.md). Here $`q=7^m`$, $`P=7^a`$ with $`1\le a\lt m`$, $`Q=q/P`$ and $`N=q-P`$. We show that the monic polynomial of degree $`N`$ in the lemma cannot exist.

## Separating powers divisible by seven

Subtract the terms of degrees zero, one and two. This preserves the two identities because indices 1 and 2 have zero contribution in (1), including the underlying moments, and (2) is unchanged. Explicitly the linear term contributes zero to $`E`$, and the quadratic term adds a constant list, which does not change $`\mathcal H`$ on $`q-1`$ entries. For $`J`$ both terms add constants.

Suppose some nonzero term has degree not divisible by seven. Let $`R`$ be the largest such degree and write

```math
 R=PA+B,\qquad 0\le A\le Q-2,\quad 1\le B\lt P,\quad 7\nmid B.
```

Every monomial of degree divisible by seven has derivative $`A_r`$ zero for indices not divisible by seven, by the binomial digit rule. In (2) the index sum $`q+1`$ is not divisible by seven. Thus, if $`A\ge1`$, the coefficient of $`M^{N+R-q-1}=M^{R-P-1}`$ is forced to vanish and comes only from the two leading degrees $`N,R`$ in either order. No higher power of $`M`$ occurs and this exponent is below $`q`$. Dropping their common nonzero coefficient and sign gives

```math
0=\sum_{\substack{r+l=q+1\\r,l\ {\rm odd}}}
\binom Nr\binom Rl
=-B\sum_{\substack{2\le v\le A\\v\ {\rm even}}}\binom Av
=-B(2^{A-1}-1).
\tag{3}
```

Indeed $`r=P(Q-v)`$, $`l=Pv+1`$ with $`v`$ even, and $`\binom{Q-1}{Q-v}=-1`$ there. The value $`v=0`$ is excluded by $`r>N`$. It follows that $`A\equiv1\bmod3`$, since two has order three modulo seven. In particular $`A\le Q-3`$ when $`A\ge1`$.

## The leading mixed term

Use an integer $`H`$ with $`A\lt H\le Q-1`$, and $`1\le b\le B`$ prime to seven satisfying $`b\equiv H\bmod2`$ and $`\binom Bb\ne0`$ in the field. Set $`2k=PH+b`$. Then $`2k\le q-1`$, $`2k>R`$ and $`2k\le N+R`$. In (1) the coefficient of $`M^{N+R-2k}`$ is again forced to vanish. This exponent is between zero and $`q-1`$, and the extra terms have degree at most $`2N-2k-(q-1)\lt N+R-2k`$. In the primary sum, $`7\nmid 2k`$ excludes products between two terms with degrees divisible by seven. Thus the leading term again comes from degrees $`N,R`$.

Write $`r=Pv`$ for the index from degree $`N`$. Then $`l=P(H-v)+b`$. The binomial coefficients are $`(-1)^v`$ and $`\binom A{H-v}\binom Bb`$. In the field the minimum of $`r,l`$ reduces to zero for $`2v\le H`$ and to $`b`$ otherwise. After division by the nonzero common factors we obtain

```math
0=\sum_{v=1}^H (-1)^v\binom A{H-v}
\left(1+\mathbf1_{2\mid v}-b\mathbf1_{2v>H}\right).
\tag{4}
```

If $`A=0`$, only $`v=H`$ contributes. If $`B`$ has units digit at least three, use $`H=1,b=3`$. Otherwise $`B=R\ge3`$ has a nonzero digit in some position $`j\ge1`$. Take $`H=2,b=1+7^j`$. In each case (4) is nonzero.

Suppose $`A\ge1`$. The unrestricted alternating sum in (4) vanishes, the even part gives $`2^{A-1}=1`$ by (3), and the last sum is a partial alternating binomial sum. With $`h=\lfloor(H-1)/2\rfloor`$ this gives

```math
1=b(-1)^{H+h}\binom{A-1}h .
\tag{5}
```

If $`B>1`$, take $`H=Q-2,b=1`$ and $`H=Q-1`$ with $`b=2`$ if the units digit of $`B`$ is at least two, or $`b=1+7^j`$ for a nonzero higher digit otherwise. The two values of $`h`$ agree, while $`H`$ changes parity. The two multipliers $`b`$ are not negatives of one another modulo seven. This is impossible.

It remains that $`B=1`$. Use every odd $`H>A`$ through $`Q-2`$. Equation (5) requires

```math
(-1)^{h+1}\binom{A-1}h=1
\qquad
\left(\lceil A/2\rceil\le h\le (Q-3)/2\right).
\tag{6}
```

If there are two consecutive such indices, the identity $`(h+1)\binom{A-1}{h+1}=(A-1-h)\binom{A-1}h`$ forces $`7\mid A`$. If there is just one, $`A\le Q-3`$ and $`A\equiv1\bmod3`$ force $`A=Q-3`$. With $`h=(Q-3)/2`$ the left side is then

```math
(-1)^{h+1}\binom{Q-4}{h}
=-\frac{(h+1)(h+2)(h+3)}6
=\frac1{16}\ne1
```

in the field. The first equality follows from $`(1+X)^{Q-4}=(1+X^Q)/(1+X)^4`$.

Finally if $`A=7^s a_0`$ with $`s\ge1`$ and $`7\nmid a_0`$, put $`Q_0=Q/7^s`$. The low $`s`$ digits of $`A-1`$ all equal six. By the digit rule (6) becomes $`(-1)^{j+1}\binom{a_0-1}j=1`$ for every $`j=\lfloor h/7^s\rfloor`$. These indices range from $`\lfloor a_0/2\rfloor`$ through $`(Q_0-1)/2`$. Since $`a_0\lt Q_0`$ and $`a_0\equiv1\bmod3`$, we have $`a_0\le Q_0-3`$. Two consecutive indices now force $`7\mid a_0`$, a contradiction.

## Powers divisible by seven alone

All remaining terms have degrees divisible by seven. At $`M=0`$ the contribution of the leading term to $`\mathcal H(E)`$ is a multiple of $`C^N`$. No other product can contribute to this power as a function on the nonsquares. Indeed the two degrees would have to add to $`2N`$ or $`2N-(q-1)`$, and the latter is not divisible by seven.

As $`N`$ is even, $`(\sum_s E_{s,N})^2=C^N`$. In $`\sum_s E_{s,N}^2`$ the pairs of summation indices with sum $`N`$ contribute $`-(N-1)C^N`$. The sums $`N-L`$ and $`N+L`$ each occur $`N-L-1`$ times and contribute positively because $`C^L=-1`$. Thus the net coefficient is

```math
1-(N-1)+2(N-L-1)=N-2L=1
```

in characteristic seven. This final contradiction finishes the exceptional case.
