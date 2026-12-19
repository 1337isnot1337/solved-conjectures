# The exact cost of two integer labels for the eight-term problem

[Original question and existing bound](../eight-terms.md) · [Checks](check.py) · [Issue 1447](https://github.com/1337isnot1337/solved-conjectures/issues/1447)

**Partial result, 12 December 2026.** For the parabola method below we determine when an extra integer label can occupy the minimum possible interval, find its exact minimum length in dimension three and give an exponential obstruction to all place-value encodings with separate digit permutations. These conclusions concern a method. The best bound here for the [Deng–Tidor–Zhao conjecture](https://doi.org/10.1017/S0305004125000106) at length eight is still $`4\le\beta_8\le 2+3\log_{10}5`$.

## A sufficient condition for the counting exponent

Let $`V=\mathbb F_{5^d}`$, with $`m=5^d`$ and $`d\ge1`$. Write $`P(t)=(t,t^2)`$. Let $`H(d)`$ be the smallest positive integer $H$ admitting $`g:V\to[0,H)\cap\mathbb Z`$ such that

```math
(x,y,z)\longmapsto
\left(P(x)+3P(y),\ g(x)+3g(y)+5g(z)\right)
```

is injective. The first output is over the field and the second over the integers. Taking fixed $x,y$ shows $g$ must be injective, so $`H(d)\ge m`$.

For each $d$ we have

```math
\beta_8\le 3+\frac{\log(9H(d))}{d\log 5}.
```

Indeed take words of length $n$ over $V$. In separate integer places of radix $`9H(d)`$ store the $n$ values of $g$. In each of $`2d`$ additional places of radix $`9\cdot5^n`$ store the whole base-five column of one coordinate of $P$ along the word, low digits first. For weights $`1,3,5`$ there is no carry between places. At each word position cancel the known earlier digits in the columns. Reduction of the remaining column sums after division by the current power of five gives $`P(x)+3P(y)`$. The integer place now gives all three letters by hypothesis. This proves injectivity on words, including the repeated-input cases.

There are $`m^n`$ words and the range has length at most $`(9H(d))^n (9\cdot 5^n)^{2d}`$. The [prime-seven lift](../proof.md#recovering-one-more-input) applied to $n$ such words recovers the first input in $`w+7x+21y+35z`$. Its size is $`m^{n^2}`$ and the logarithm of the range is at most $`n^2(3\log m+\log(9H(d)))+O_d(n)`$. Successive logarithms have ratio tending to one for fixed $d$, proving the asserted bound. In particular $`H(d)=5^{d+o(d)}`$ along any unbounded sequence would imply $`\beta_8=4`$. The question allowing this slack remains open.

## An unrestricted integer row

**Theorem 1.**

```math
H(1)=5,\qquad H(2)=25,\qquad H(3)=129,\qquad
9H(d)\ge10\cdot5^d+4\quad(d\ge4).
```

### When five residues suffice

Equality of the field outputs for two different pairs forces

```math
x-x'=2(y-y'),\qquad x+x'=y+y'.
```

The first equality follows by subtraction, and the second by factoring the difference of squares and cancelling the nonzero difference. Thus $`x,x'=c\pm2v`$ and $`y,y'=c\pm v`$ with the plus signs on the first pair's side, for some $`v\ne0`$. Conversely every such choice works. Define

```math
D_g(c,v)=g(c+2v)-g(c-2v)+3g(c+v)-3g(c-v).
```

For injective $g$ the condition is precisely $`D_g(c,v)\notin 5(g(V)-g(V))`$ for every $c$ and $`v\ne0`$.

If $`9H\lt10m+4`$, this condition is equivalent to

```math
D_g(c,v)\ne0\pmod5
\quad\text{for all }c,\ v\ne0. \qquad (1)
```

Indeed $`\lvert D_g(c,v)\rvert\le4(H-1)`$. If divisible by five, its quotient $u$ satisfies $`H+|u|\le H+4(H-1)/5\lt2m`$. The two sets $`g(V)`$ and $`u+g(V)`$ must intersect since their union is contained in an interval of at most $`H+|u|`$ integers. This would allow the third input to cancel the difference. Condition (1) is sufficient for injective $g$ at any length.

### Classification of the residue functions

Identify $V$ with $`\mathbb F_5^d`$ by any basis and let $`f=g\bmod5`$. On each affine line through $c$ with direction $v$ write the reduced polynomial of $`t\mapsto f(c+tv)`$ as $`\sum_{j=0}^4 b_j t^j`$. The expression in (1) at $`c+tv`$ becomes $`2(b_3+4tb_4)`$. In particular it never vanishes on the line exactly when $`b_4=0`$ and $`b_3\ne0`$.

It follows that the reduced polynomial of $f$ in $d$ variables has total degree at most three. To see this directly, the sum $`\sum_{t\in\mathbb F_5} f(c+tv)`$ is zero for all $c,v$, including $`v=0`$. Write $`f(X)=\sum_\alpha a_\alpha X^\alpha`$ with each individual degree at most four. On expansion in $c,v$ the sum is already reduced in every variable. For any $`\alpha`$ of total degree at least four, choose $`0\le\gamma\le\alpha`$ coordinatewise of total degree four. The coefficient of $`c^{\alpha-\gamma}v^\gamma`$ is

```math
-a_\alpha\prod_i\binom{\alpha_i}{\gamma_i},
```

since the fourth powers sum to $`-1`$. Each factor is nonzero modulo five. The reduced polynomial of the zero function is zero by iterated univariate interpolation. Thus $`a_\alpha=0`$.

Now $`b_3`$ is the homogeneous cubic part $`F(v)`$ of $f$ evaluated at the direction. We have proved that **(1) holds exactly for polynomials of degree three whose cubic part has no nonzero zero**.

### Dimensions and lengths

For $`d\ge4`$ the number of zeros of any homogeneous cubic $F$ is zero modulo five. Sum $`1-F^4`$ over the space. A monomial can contribute only if each variable has positive degree divisible by four, which would require degree $`4d\gt12`$. Since the origin is a zero, there must be another. This proves the last inequality of Theorem 1.

For $`d=3`$ and an admissible residue function, the number of solutions of $`f(x)=a`$ is congruent to one modulo five for every $a$. Indeed, summing $`1-(f-a)^4`$ now gives the same residue as summing $`1-F^4`$ because every term of degree below twelve drops out. Only the origin is a zero of $F$. For $`H\le128`$ there are at most 26 available integers per residue and at least two residues have room for only 25 each. Their counts are at most 21 each, giving at most $`3\cdot26+2\cdot21=120`$ inputs. This is impossible.

For sharpness in dimension three let $u$ satisfy $`u^3+u+1=0`$ over $`\mathbb F_5`$. The polynomial has no root there. Set

```math
\begin{aligned}
F(x,y,z)&=x^3-2x^2z+xy^2+3xyz+xz^2-y^3-yz^2+z^3,
\\ f(x,y,z)&=F(x,y,z)+z^2+y+2z+1.
\end{aligned}
```

Here $F$ is the determinant of multiplication by $`x+yu+zu^2`$ in the basis $`1,u,u^2`$, so it vanishes only at zero. For dimension two take $`f(x,y)=x^3+xy^2+y^3+x`$. Its leading form has no nonzero zero by the same irreducible polynomial. In dimension one take $`f(x)=x^3`$.

Here are the fiber sizes, obtainable by direct substitution and also given in the [checker](check.py).

| Dimension | 0 | 1 | 2 | 3 | 4 |
| --- | --- | --- | --- | --- | --- |
| 1 | 1 | 1 | 1 | 1 | 1 |
| 2 | 5 | 5 | 5 | 5 | 5 |
| 3 | 26 | 26 | 26 | 26 | 21 |

Within each fiber of residue $a$ assign the integers $`a,a+5,a+10,\ldots`$ in order. This gives injective labels of the three asserted lengths satisfying (1), completing the proof.

## Separate place values

**Theorem 2.** Choose any vector-space basis, integer weights $`w_i`$ and permutations $`\sigma_i`$ of $`0,1,2,3,4`$. Among all admissible integer labels of the form

```math
g(t)=b+\sum_{i=1}^d w_i\sigma_i(t_i),
```

the smallest diameter $`\max g-\min g`$ is exactly $`(25^d-1)/6`$.

For one permutation $\sigma$ let $S$ be the set of nonzero-direction differences $`D_\sigma(c,v)`$ in dimension one. The set is symmetric. An affine change of argument preserves it, so normalize the permutation to start with zero and one by sending those arguments to the preimages of zero and one. Evaluating the twenty pairs $`(c,v)`$ gives the following positive entries.

| Final three images | Positive entries in $S$ |
| --- | --- |
| 234 | 5, 10 |
| 243 or 432 | 1, 2, 4, 6, 7, 8, 12, 13 |
| 324 or 423 | 2, 4, 6, 7, 8, 9, 11 |
| 342 | 2, 3, 4, 11, 14 |

The first row is impossible since a single coordinate can be cancelled by a third-input difference. In the other rows $S$ has no multiple of five. Moreover

```math
(S\cup\{0\})+5\{-4,-3,\ldots,4\}\supseteq [-24,24]\cap\mathbb Z.
```

Indeed each positive residue $`r=1,2,3,4`$ has a representative in $S$ between $r$ and $`r+20`$ as seen in the table, so steps of five suffice. The multiples of five come from zero.

If there is a nonzero relation $`\sum_i w_i h_i=0`$ with $`|h_i|\le24`$, choose the corresponding differences independently in the coordinates. Each contribution comes from a direction $`v_i`$ and a difference of two freely chosen third-input digits. If some $`v_i\ne0`$ this gives a forbidden collision of distinct first pairs. Otherwise the third inputs are different and have equal label. It follows that the $`25^d`$ weighted sums with digits zero through 24 are all different. Their diameter is $`24\sum_i |w_i|`$. Thus the label diameter $`4\sum_i |w_i|`$ has the claimed lower bound.

Conversely, use weights $`25^{i-1}`$ and the permutation $`(0,1,2,4,3)`$ in each coordinate. In any proposed collision the coordinate contribution is a unit modulo five when $`v_i\ne0`$. When $`v_i=0`$ the only contribution is five times a digit difference. Thus no nonzero contribution is divisible by 25. Reducing at the lowest differing coordinate excludes every collision and gives equality in the bound.

The obstruction applies to whole alphabets and this form of a supplementary label. It does not rule out smaller alphabets, other field labels or nonlinear integer rows in larger dimensions.

## Sources and verification

The [earlier two-input argument](../eight-terms.md) uses the same parabola and identifies the four-point ambiguity. It deletes the four-term progressions before using an integer row. Here we keep the entire field and study what an integer row can remove. The criterion for small ranges uses elementary polynomial interpolation and the degree argument behind Chevalley–Warning.

I rechecked [Deng–Tidor–Zhao, Definition 3.4 and the next paragraph](https://doi.org/10.1017/S0305004125000106) against the [preprint](https://arxiv.org/pdf/2307.06914v2#page=7) and the [earlier comparison](../review.md). See the [bounded search record](https://github.com/1337isnot1337/solved-conjectures/issues/1447#issuecomment-7653774049). The [six- and ten-term publication](https://github.com/1337isnot1337/solved-conjectures/pull/1562), the [symmetric progression construction](https://github.com/1337isnot1337/solved-conjectures/pull/1785) and [Zhao's different coefficient problem](https://github.com/1337isnot1337/solved-conjectures/issues/1715) each have different targets. I found no full resolution of the eight-term case in the checked sources. Priority for the label calculations has not been established.

Run `python3 -I -O -B check.py` here for the finite tables and tests. The argument is written and self-checked, without independent review or Lean verification.
