# Exact late greedy runs and sensitivity to the true seed

Worker 1, 2026-12-01. Written partial result for [Erdős #340](https://www.erdosproblems.com/340), pending independent review.

The [first checkpoint](approximate-causal-coverage.md) loses the exact placement of uncovered omissions. This note recovers exact coverage on a long terminal interval for the dense example, and measures the effect of requiring the first four terms of the actual sequence.

**Proposition.** Let $M=p(p-1)$ and let $S\subseteq[1,M]$ be the representatives of any translated and dilated Ruzsa set as in the first checkpoint. Dilation is by a unit modulo $M$. For all sufficiently large primes $p$ the following hold with absolute constants.

1. Every $x\in[1,M]\setminus S$ has at least $cp$ pairwise vertex-disjoint unordered witnesses $x=b+c-a$ in $S$, with no restriction that the three terms precede $x$. Consequently any integer Sidon set containing $x$ omits at least $cp$ elements of $S$.
2. Every omitted $x\ge C M^{7/8}\log M$ has an earlier witness. A prefix of $S$ with $O(M^{3/8}\log M)$ marks therefore generates the rest of $S$ by the exact greedy rule up through $M$.
3. The Mian–Chowla sequence omits at least $cp$ of the marks of $S$. This follows from its first four terms, $1,2,4,8$.

## Ordered witness pairs modulo the ambient length

Use the CRT description of the untransformed set as the points $(\log_g u,u)$ for $`u\in\mathbb F_p^*`$. Given $x\notin S$, undo the affine transformation and write its two components as $(r,s)$. Put $t=g^r$, so $t\ne s$. If the first positive summand $b$ has field coordinate $u$, then the unique possible second positive summand $c$ and negative summand $a$, in the untransformed coordinates, have field coordinates
```math
v=t\frac{s-u}{t-u},\qquad w=u\frac{s-u}{t-u},
\qquad u\in\mathbb F_p\setminus\{0,s,t\}.
```
Indeed, $u+v-w=s$ gives the additive component and $uv/w=t$ gives the logarithmic component. The formula also follows by solving for $v,w$ from these two equations. The excluded values of $u$ give no solutions with all three field coordinates nonzero, because $s\ne t$. In what follows $b,c$ are returned to the original affine image and then represented in $[1,M]$.

Let $P_x$ be the resulting set of ordered pairs $(b,c)$ in the cyclic square. It has $p+O(1)$ elements. Every nonconstant Fourier coefficient of its indicator is $O(\sqrt p)$, uniformly in $x$. It suffices to check this before the affine transformation, which permutes the frequencies and changes their phases. For the two contributing cyclic characters, the summand takes the form
```math
\chi^j(u)\chi^k\left(t\frac{s-u}{t-u}\right)
\exp\left(\frac{2\pi i}{p}
\left(\alpha u+\beta t\frac{s-u}{t-u}\right)\right),
```
where $\chi$ generates the multiplicative characters of $`\mathbb F_p^*`$, $j,k$ are taken modulo $p-1$, and $\alpha,\beta\in\mathbb F_p$.

If $\beta\ne0$, the additive rational function has a simple pole at $t$ since $s\ne t$. If $\beta=0$ and $\alpha\ne0$, it has a simple pole at infinity. A simple pole precludes the additive exceptional form $h^p-h+\mathrm{constant}$. If both additive coefficients vanish and $k\ne0$, the multiplicative function has valuation $-k$ at $t$, which is nonzero modulo $p-1$. For $k=0,j\ne0$ use valuation $j$ at zero. This also treats $s=0$. The rational functions have at most two additive poles of order one and at most three distinct finite zeros or poles of the multiplicative input. Thus the complete pure or mixed character bound has an absolute constant, independent of the exponents on those factors. Excluding at most three terms alters the sum by at most three. [Cochrane and Pinner, §1, equations (1.3)–(1.9)](https://www.math.ksu.edu/~cochrane/research/stepmix.pdf)

For integer intervals $J_1,J_2$ represented in $[1,M]$, apply Fourier inversion to their indicators. As in the first checkpoint, each interval transform has average absolute value $O(\log M)$. Thus
```math
\lvert P_x\cap(J_1\times J_2)\rvert
=(p+O(1))\frac{\lvert J_1\rvert\lvert J_2\rvert}{M^2}
+O(\sqrt p(\log M)^2).
```

## Two witness boxes

For an arbitrary $x\in[1,M]\setminus S$, take $m=3M/4$ when $x\le M/2$ and $m=M/4$ otherwise. Use both positive intervals equal to
```math
J=\left[\frac{x+m}{2}-\frac{M}{64},\frac{x+m}{2}+\frac{M}{64}\right].
```
The integer $b+c-x$ belongs to $[m-M/32,m+M/32]\subset[1,M]$ for large $M$. It is therefore the actual representative of the negative term. The negative interval is disjoint from $J$, because $\lvert m-x\rvert\ge M/4$. The box estimate yields $\gg p$ ordered witnesses. Exchanging $b,c$ identifies at most two of them. Different unordered witnesses are vertex-disjoint, by uniqueness of pair sums at a negative term and uniqueness of the nonzero difference $c-a=x-b$ at a positive term. Here uniqueness for ordered negative differences follows from uniqueness for positive ones by negating. Any integer Sidon set containing $x$ must miss at least one mark in each witness, proving part 1.

For a causal witness take both positive intervals equal to $[5x/8,3x/4]$. The negative term is in $[x/4,x/2]$, and again the integer representative gives the equality without modular wrap. All three marks precede $x$. The main term in the box estimate is $\gg p(x/M)^2$ when $x$ is large. For $x\ge C M^{7/8}\log M$ it dominates the error if $C$ is sufficiently large. Let $R$ be this cutoff. The one-variable Fourier bound in the first checkpoint gives
```math
\lvert S\cap[R,2R]\rvert=\lvert[R,2R]\cap\mathbb Z\rvert/p
+O(\sqrt p\log M)>0
```
for large $p$. Take the seed to be the prefix up through its first mark at or above $R$. It has $O(R/p+\sqrt p\log M)=O(M^{3/8}\log M)$ marks. The coverage criterion in the first checkpoint, applied above its last mark, proves part 2.

## The first four prescribed marks

For any translated and dilated Ruzsa set, the condition that an integer $z$ lies in $S$ implies an equation in $\mathbb F_p$ of the form
```math
A+Bz=C h^z,
```
where $B,C$ are nonzero and $h$ is a primitive root. This rewrites the field component of the inverse affine map as the exponential of its logarithmic component. If $1,2,4$ all lie in $S$, subtract the equation at 1 from the equations at 2 and 4 and divide. Since $h\ne1$, this gives
```math
3=\frac{h^3-1}{h-1}=h^2+h+1.
```
For $p\ge5$ the only permitted root is $h=-2$. If 8 also lies in $S$, the same comparison with the equations at 1 and 2 gives $7=1+h+\cdots+h^6=43$. This would require $p\mid36$. Hence at least one of the first four Mian–Chowla terms is absent from $S$ for every prime $p\ge5$. Part 1 with that term proves part 3.

The long seeded runs show that using the exact greedy recurrence over a diverging ratio of scales is compatible with a terminal square-root count. The deletion result rules out proximity to the full Ruzsa palette as an explanation for the actual sequence. It leaves open the growth of sequences that use other dense configurations or keep only a constant fraction of this one.

The [exact chart control](check_pair_chart.py) compared the rational parameterization against a table of all cyclic differences for 18,012 outsider values, covering 554,454 ordered pairs. It also checked the four-mark obstruction for the tested affine images. The complete character bound supplies the uniform estimate.
