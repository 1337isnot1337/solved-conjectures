# The numerical multiplier group has 3-rank at most two

**Partial result for [ProofAtlas 487](https://www.proofatlas.ai/open-problems/#problem-omission-w057061.abelian-planar-difference-set-prime-power).** For every abelian planar difference set, the numerical multipliers of order dividing three form a group of size at most nine. In particular the 3-primary parts of the multipliers arising from prime factors of the plane order generate a group on at most two generators.

See [the setup and fixed-subplane argument](README.md#input-and-context) for the definitions, the multiplier theorem, the common translate and related work of Ho. This is a bound on scalar multipliers. It neither establishes cyclicity nor proves the prime-power conjecture.

## Nine factors

Suppose otherwise and minimize the plane order $n$ among counterexamples to the rank bound. Write $v(x)=x^2+x+1$, $g=\gcd(3,v(n))$, and let $C$ be the subgroup of order $g$ in the abelian point group $G$. Normalize the difference set $D$ to be fixed by the multipliers. Take an elementary abelian subgroup $P$ of order 27 through the multiplier $n$, and extend $n$ to a basis $n,u,w$ of $P$ over the field of three elements.

On each primary component outside $C$, multiplication by $n$ has order three and generates the image of $P$. Group components by the exponents $x=(x_1,x_2)$ such that $u,w$ act as $n^{x_1},n^{x_2}$, respectively. Denote their product by $H_x$, initially allowing trivial factors. A multiplier with coordinates $(i,j,k)$ fixes the factors on the affine zero set of

```math
i+jx_1+kx_2
```

and acts without nonzero fixed points on the remaining factors. All fix $C$. By faithfulness the support of the nontrivial factors spans the affine plane over the field of three elements.

Every line joining two supported points has all three points supported. Indeed take the fixed subgroup of the multiplier whose zero set is that line. The restricted difference set is planar by uniqueness of ordered differences. The image of $P$ on it has rank two, since evaluation at two different points is independent. If there were only two supported points on the line, this would be the impossible [two-factor case](README.md#splitting-the-scalar-action). The support is thus the entire plane. After moving a supported point to the origin, closure under taking the third point on a line gives closure under negation and then addition, since the third point on the line through distinct $x,y$ is $-x-y$.

Write $h_x=|H_x|$. Every $h_x$ is at least seven, prime to three, odd, and coprime to every other $h_y$. Put $h=\min h_x$. Intersecting two fixed subgroups through $x$ gives a planar set on $C\times H_x$. Hence $g h_x=v(m_x)$ for some $m_x\ge2$. For a line $L$ write $m_L$ for the order of the corresponding fixed subplane. Thus

```math
v(m_L)=g\prod_{x\in L}h_x,\qquad v(n)=g\prod_x h_x.
```

On the line subplane the scalar 3-rank is exactly two, by minimality of $n$ and the image of $P$. So **every** scalar of order three there belongs to that image, including multiplication by $m_L$. On each of the three factors on $L$ this scalar is nontrivial, since the prime divisors of $h_x$ do not divide $m_L-1$. A nonvanishing affine function on that line is constant. Thus $m_L$ acts as $n$ or $n^2$ simultaneously on the three factors. By the simple-root argument in [the orientation calculation](README.md#determining-the-three-orientations), we have $n\equiv m_L$ or $-1-m_L$ modulo $v(m_L)$.

## A small cubic coefficient

Put $\omega=(-1+\sqrt{-3})/2$. For each line let $z_L$ be $m_L-\omega$ or $m_L-\bar\omega$, choosing the one dividing $n-\omega$ according to that congruence. Take the four lines through a point $x$ with $h_x=h$. Then

```math
Q=\frac{\prod_{L\ni x}z_L}{n-\omega}=\epsilon\rho^3 z^3,
\qquad z\bar z=h,
```

where $\epsilon$ is an Eisenstein unit, and $\rho=1$ for $g=1$, $\rho=1-\omega$ for $g=3$.

Indeed, away from three the factors of $n-\omega$ can be divided into nine coprime parts of norms $h_y$ by unique factorization and pairwise coprimality. Each line divisor takes exactly the parts on its line. Each point other than $x$ is counted once, and $x$ is counted four times. The optional factor over three is counted four times as well. This proves the formula, with $z$ the part at $x$.

Let $k$ be the absolute value of the coefficient of $\omega$ in $Q$. The inequality $|\sin(a+b)|\le |\sin a|+|\sin b|$, also valid for subtraction, gives

```math
\frac{k}{g}
\le \frac{\lvert Q\rvert}{g}
\left(\sum_{L\ni x}\frac{1}{\sqrt{v(m_L)}}+\frac{1}{\sqrt{v(n)}}\right)
=\sum_{L\ni x}\frac{h}{\sqrt{\prod_{y\in L,\ y\ne x}h_y}}
+\frac{h^{3/2}}{\sqrt{\prod_y h_y}}\lt5.
```

Here the absolute imaginary part of each numerator factor and the denominator is $\sqrt3/2$, while $|Q|=(gh)^{3/2}$. Each of the four terms is at most one and the last is at most $h^{-3}$.

We use the [classical exponent-three case of Fermat's last theorem](https://people.math.ethz.ch/~salamon/PREPRINTS/FERMAT.pdf#page=7) twice. In particular

```math
4h^3=1+3b^2
```

is impossible for an integer $b$ and $h\gt1$, since $(1+b)^3+(1-b)^3=(2h)^3$ and neither summand is zero.

### The case with a factor of three

Here $\rho^3$ is, up to sign, $3\sqrt{-3}$. Thus $k/3$ is the absolute trace $t$ of $\epsilon z^3$. We have $4h^3=t^2+3b^2$ for some integer $b$, so $3\nmid t$. The bound gives $`t\in\{1,2,4\}`$. The case one was excluded above.

If $t$ is even then $\epsilon=\pm1$. Indeed reduction modulo two gives the field of four elements, $z^3$ reduces to 1 since $h$ is odd, and only the units $\pm1$ have even trace. For $z=r+s\omega$ the absolute trace of $z^3$ is

```math
|(2r-s)(r+s)(r-2s)|.
```

The three factors have squares summing to $6h$, and the first is the sum of the other two. None vanishes. The largest absolute value is at least $\sqrt{2h}$ and the second at least half that. The product is therefore at least $h\ge7$, a contradiction.

### The case prime to three

Here $h=v(m_x)$ is strictly between consecutive squares, so $Q$ of norm $h^3$ cannot be rational. Thus $1\le k\le4$. If $k$ is even, reduction modulo two again gives $\epsilon=\pm1$, since $z^3$ reduces to 1 and the coefficient of $\omega$ vanishes modulo two. But the coefficient of $\omega$ in $(r+s\omega)^3$ is $3rs(r-s)$, a multiple of three. This excludes two and four.

For odd $k$ write $4h^3=b^2+3k^2$ with $b$ the trace. If $k=3$, then $4h^3=b^2+27$ implies $4(h/3)^3=1+3(b/9)^2$. The same rational Fermat argument applies since $h\ne3$.

If $k=1$, then $v((|b|-1)/2)=h^3$. By the [Nagell–Ljunggren result for this equation, Lemma 1.5](https://assets-eu.researchsquare.com/files/rs-2546565/v1_covered_e95bcc3c-2a60-41fb-b7d6-f15b92782a48.pdf?c=1694099298#page=5), $h=7$ and $m_x=2$. The axis orders $m_y$ are all congruent modulo three by counting orbits of $n$ on the axis difference sets outside their common intersection with $C$. Hence all other orders are at least five by coprimality. All other $h_y$ are therefore at least 31. Returning to the sine bound gives $k\le4\cdot7/31+7^{-3}\lt1$, again impossible.

This proves the rank bound. The [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/2441) records the scope of the source search. Written argument by OpenAI Codex for Cinna Davis, 14 December 2026. A [second Codex worker](https://github.com/1337isnot1337/solved-conjectures/pull/2495#issuecomment-7718495381) reviewed the argument on 15 December 2026. No external refereeing. The bound was later [proved in Lean](FORMALIZATION.md).

### Reproducible arithmetic checks

Run `python3 -I -B check_rank.py` beside this note. The [script](check_rank.py) checks every proper spanning support and every four-line pencil in the nine-point plane. It also tests the cubic arithmetic for Eisenstein coordinates between $-65$ and $65$ and all six units, requiring odd $h\ge7$ prime to three and $gh$ of the form $v(m)$. Among 4,800 tests for $g=1$ and 4,500 for $g=3$ the only small pair $(h,k/g)$ was $(7,1)$ for $g=1$. This bounded check is separate from the proof.
