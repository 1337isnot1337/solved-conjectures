# An explicit span constant for X⁴ + 2X

[Erdős #324 research](README.md) · [Divisor reduction](perturbed-quartic-resultant.md) · [Issue #1202](https://github.com/1337isnot1337/solved-conjectures/issues/1202)

For any sequence of nontrivial nonnegative integer collisions for $`f(X)=X^4+2X`$ with outer sum $`u`$ tending to infinity, the outer gap $`v`$ satisfies

```math
\liminf \frac{v}{u^{3/5}} \geq
\frac{2}{\sqrt 3}\left(\frac{243}{544}\right)^{1/10}.
```

The statement allows the pair-sum difference to grow. At this scale the integer quotient in the divisor reduction stays bounded and is at least 60. The constant is a lower bound. Its optimality and the existence of any such integer collision remain open.

## Divisibility of the quotient

Write $`u+2a,q`$ for the inner sum and gap. Use $`4\mid a`$, $`L=a(u+a)`$, $`r=3(v^2-q^2)/4-L>0`$, $`D=8L-r>0`$, $`P=r^3+64a^4r-256a^3`$, and the positive integer $`k=9P/D`$ from the [divisor reduction](perturbed-quartic-resultant.md#exact-divisor-constraint). The two gap-square identities are

```math
192a^2q^2=(9r-16a^2)D+18r(r-8a^2)+k .
```

```math
192a^2v^2=(9r+16a^2)D+18r(r+8a^2)+k .
```

The value $`r`$ is even. If $`u`$ is odd, both gaps are odd and their squares are equal modulo eight. If $`u`$ is even, the two entries in each pair have the same parity. The outer and inner pure fourth-power sums are equal modulo 16, so the pairs have the same count of odd entries. Thus $`v/2,q/2`$ have the same parity, since the half sums differ by the even integer $`a`$. In this case $`r`$ is divisible by four.

We have $`3\mid D`$, since $`D=9L-3(v^2-q^2)/4`$. Both $`r`$ and $`D`$ are even, so the first gap-square identity shows $`12\mid k`$. If $`v_2(r)=1`$ then $`v_2(D)=1`$ and $`v_2(P)=3`$, hence $`v_2(k)=2`$. If $`4\mid r`$, the first gap-square identity instead gives $`16\mid k`$.

To rule out the three possibilities $`k=12,36,48`$, multiply the first square identity by $`k`$ and substitute $`kD=9P`$. Its right side becomes

```math
(9r^2+k)^2-144a^2r(r^2+k)+5184a^4r^2-9216a^6r
-20736a^3r+36864a^5 .
```

If $`k=12`$ or $`36`$, then $`r=2R`$ with $`R`$ odd. In the first case $`v_2(9r^2+k)=4`$, since $`9R^2+3\equiv4\pmod 8`$. In the second case the valuation is 3, since $`9(R^2+1)\equiv2\pmod4`$. The remaining terms have valuations greater than 8, using $`4\mid a`$ and $`4\mid r^2+k`$. But $`192a^2kq^2`$ has valuation at least 12, contradicting either valuation of the first term. The possibility $`k=24`$ already fails the two allowed valuation ranges for $`k`$.

If $`k=48`$, then $`4\mid r`$. When $`v_2(r)=2`$, write $`r=4R`$ with $`R`$ odd. Then $`v_2(9r^2+48)=6`$ because $`9R^2+3\equiv4\pmod8`$. When $`v_2(r)\geq3`$, the valuation is 4. In both cases the remaining terms have valuation greater than 12, using $`v_2(r^2+k)\geq4`$. The value $`192a^2kq^2`$ has valuation at least 14, again a contradiction. This proves $`k\geq60`$.

The quotient $`60`$ survives the full 2-adic equations. For $`a=4,\ r=10,\ k=60`$, the formulas give $`u=3461/5,\ q^2=-6051/5,\ v^2=12581/5`$. Both proposed squared gaps are $`1\bmod8`$ in $`\mathbb Z_2`$, and $`u`$ is odd. Choosing odd 2-adic square roots gives the parity needed to recover the inputs. This is a local check on the quotient and supplies no nonnegative integer solution.

## Scaling at a bounded value of the normalized span

Consider a sequence of collisions with $`v=O(u^{3/5})`$. From $`v^2-q^2=4(L+r)/3`$ we have $`a=O(u^{1/5})`$. The equation for $`3q^2D`$ in the divisor reduction gives $`r<L`$ for all sufficiently large $`u`$, because $`r\geq L`$ would make the right-hand side of that equation of order at least $`u^2L`$, whereas the left side is at most $`24v^2L`$. Thus $`D\asymp au`$ and the same equation gives

```math
9u^2r\leq24v^2L+16L^2+36a .
```

In particular $`r=O(a u^{1/5})`$. Since $`D\leq9P`$, we have $`au\ll r^3+a^4r\ll a^3u^{3/5}`$. Hence $`a\asymp u^{1/5}`$, $`r=O(a^2)`$, and $`k=O(1)`$. These estimates also give $`D/(8au)\to1`$.

After taking a subsequence, write $`s=\lim r/a^2`$, $`A=\lim a/u^{1/5}>0`$, and take $`k`$ constant. The expression for $`k`$ gives $`k=(9/8)A^5s(s^2+64)`$. Dividing the two square identities by $`u^{6/5}`$ after first dividing by $`192a^2`$ gives

```math
\lim\frac{q^2}{u^{6/5}}=\frac{A(9s-16)}{24},
\qquad
\lim\frac{v^2}{u^{6/5}}=\frac{A(9s+16)}{24}.
```

The terms involving $`r(r\pm 8a^2)`$ tend to zero under this scaling. In particular $`s\geq16/9`$, and the tenth power of the limiting normalized span is

```math
\frac{8k}{9\cdot24^5}\frac{(9s+16)^5}{s(s^2+64)}.
```

The second factor is increasing for $`s\geq16/9`$. The numerator of its logarithmic derivative, after multiplying by the positive denominator, is $`18s^3-48s^2+2304s-1024`$. This is positive for $`s\geq8/3`$ by grouping the cubic and quadratic terms. On $`16/9\leq s\leq8/3`$ the negative quadratic term has absolute value at most $`48(8/3)^2`$, less than the linear and constant terms combined. Substituting $`s=16/9`$ and $`k\geq60`$ proves the bound on every finite subsequential limiting span, and hence the stated lower limit.

The quotient method starts from [Garaev, Garayev and Konyagin, §8](https://arxiv.org/abs/2602.08807v2). Compare the analysis of the small quotient in [A second-order Sidon interval for fourth powers](https://hexagonmath.org/2611.01437v1) for the pure quartic. The extra constant term in $`P`$ and the divisibility exclusions here use the perturbed equation.
