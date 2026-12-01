# A divisor reduction for the candidate X⁴ + 2X

[Erdős #324 research](README.md) · [issue #1202](https://github.com/1337isnot1337/solved-conjectures/issues/1202)

For the quartic suggested in the [problem discussion](https://www.erdosproblems.com/forum/thread/324), there is an exact divisor parametrization of the possible collisions. It also gives an unconditional lower bound of order $`N^{3/5}`$ on the span of any collision with smallest input $`N\geq1`$. The method adapts [Garaev–Garayev–Konyagin, §8](https://arxiv.org/abs/2602.08807v2), which proves a short-interval theorem for pure fourth powers. Here the perturbation adds a nonzero term to the resultant.

## Exact divisor constraint

Suppose $`f(x)=x^4+2x`$ has a nontrivial collision at four distinct nonnegative inputs. By strict increase the two pairs must be the outer and inner pairs in increasing order. Put $`u`$ and $`v`$ for the sum and positive gap of the outer pair, and $`p`$ and $`q`$ for those of the inner pair. Strict convexity gives $`p\gt u`$. Since $`f(x)\equiv x\pmod2`$, write $`p=u+2a`$ with $`a\geq1`$. The pure fourth-power sum of the outer pair exceeds that of the inner pair by $`4a`$. Fourth powers are $`0`$ or $`1`$ modulo $`16`$, so $`4a`$ is congruent to one of $`-2,-1,0,1,2`$. This forces $`4\mid a`$.

Define $`L=a(u+a)`$ and $`r=3(v^2-q^2)/4-L`$. The gaps $`q,v`$ have the same parity, so $`r`$ is integral. Multiplying the original equality by eight gives

```math
(u+2a)^4+6(u+2a)^2q^2+q^4+32a=u^4+6u^2v^2+v^4.
```

If $`r\leq0`$ then $`v^2\leq q^2+4L/3`$. Substitution of this upper bound in the right-hand side leaves it smaller than the left-hand side. Indeed the difference is at least $`(16-16/9)L^2+(24-8/3)Lq^2+32a`$. Hence $`r\gt0`$.

Substituting $`v^2=q^2+4(L+r)/3`$ and expanding gives

```math
3q^2(8L-r)=2r^2+(9u^2+4L)r-16L^2-36a.
```

Write $`D=8L-r`$. If $`r\geq8L`$ then the right-hand side is at least $`144L^2+72u^2L-36a\gt0`$, whereas the left-hand side is nonpositive. Therefore $`D\gt0`$. Multiply the right-hand side by $`64a^2`$ and reduce it modulo $`D`$ using $`8L\equiv r`$ and $`8au\equiv r-8a^2`$. The terms of order $`a^2r^2`$ cancel, giving

```math
D\mid 9\bigl(r(r^2+64a^4)-256a^3\bigr).
```

The integer on the right is positive because $`a\geq4`$ and $`r\geq1`$. Thus for each allowed $`a,r`$ there are finitely many candidate divisors $`D`$. A divisor gives $`u=(D+r)/(8a)-a`$ and the displayed identity then determines $`q^2`$. Next $`v^2=q^2+4(L+r)/3`$. Retain candidates for which $`u`$ is a positive integer, the two gap squares are positive integer squares, and the two reconstructed pairs consist of nonnegative integers with four distinct inputs. The algebra reverses, so every retained candidate gives a collision. Bounding $`a,r`$ globally remains open.

## Span bound

We show $`v\gg u^{3/5}`$, which suffices since $`u`$ is at least twice the smallest input. Assume $`u`$ large and $`v\leq u^{3/5}`$. The identity for $`v^2`$ gives $`L\leq3v^2/4`$ and hence $`a\leq u^{1/5}`$ and $`L\leq2au`$. If $`r\geq L`$, the right-hand side of the equation for $`3q^2D`$ is at least $`9u^2L-16L^2-36a`$, which is at least $`7u^2L`$ for all sufficiently large $`u`$. Its left-hand side is at most $`24v^2L`$. This contradicts $`v\leq u^{3/5}`$. Thus $`r\lt L`$ and $`D\geq7L`$.

- If $`r\leq16a^2`$, the positive integer divisible by $`D`$ is $`O(a^6)`$. Since $`D\geq7au`$, this gives $`a\gg u^{1/5}`$ and $`v^2\gg au\gg u^{6/5}`$.
- If $`r\gt16a^2`$, the same integer is $`O(r^3)`$, so $`r^3\gg au`$. Also $`16L^2\leq64a^2u^2\lt4ru^2`$ and $`36a\leq ru^2`$ for large $`u`$. The equation for $`3q^2D`$ then gives $`q^2\gg ru/a`$. Thus $`v^2\gg u^{4/3}/a^{2/3}`$ as well as $`v^2\gg au`$. If $`a\geq u^{1/5}`$ use the latter, and if $`a\lt u^{1/5}`$ use the former. Both give $`v^2\gg u^{6/5}`$.

The expanded equality and its resultant were cross-checked by exact integer substitution on 28,500 parity-compatible tuples. A separate exact sort of the 200,010,000 pair sums for inputs from zero through 20,000 found no collision in that range. The uniform bound above controls the span of a possible collision, with no upper bound on its height.
